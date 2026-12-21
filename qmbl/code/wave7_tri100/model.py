"""QMBL 100-site triangular torus, standalone double-precision Flax state."""

import flax.linen as nn
import jax
import jax.numpy as j
import numpy as np


def geometry():
    x, y = np.divmod(np.arange(100), 10)
    dx, dy = x[None] - x[:, None], y[None] - y[:, None]
    dist = np.minimum.reduce(
        [
            i * i + i * k + k * k
            for i in (dx - 10, dx, dx + 10)
            for k in (dy - 10, dy, dy + 10)
        ]
    )
    shells = (dist[None] == np.unique(dist)[1:, None, None]).astype(float)
    return shells, (-x - y) % 10 * 10 + x


def stripe():
    x, y = np.divmod(np.arange(100), 10)
    h = np.zeros((100, 100))
    for dx, dy, sign in ((1, 0, 1.0), (0, 1, (-1.0) ** x), (-1, 1, (-1.0) ** x)):
        h[np.arange(100), (x + dx) % 10 * 10 + (y + dy) % 10] = -sign
    _, r = geometry()
    u = np.linalg.eigh(h + h.T)[1][:, :50]
    u = np.stack([u, u[r]])
    groups = (
        np.arange(100, dtype=np.int32)
        .reshape(5, 2, 10)
        .transpose(1, 0, 2)
        .reshape(2, 50)
    )
    a = u[:, groups]
    return jax.tree.map(
        j.asarray,
        dict(
            u=u,
            g=a[:, ::-1] @ np.linalg.inv(a),
            groups=groups,
            d0=np.linalg.det(a).prod(-1),
        ),
    )


def tr(x):
    return j.swapaxes(x, -1, -2)


def chart(x, table):
    # The oriented stripe substitution uses k<=25 exchanged rows per spin.
    groups = table["groups"]
    x = j.where((x[:, groups[0]] < 0).sum(1, keepdims=True) > 25, -x, x)
    wrong = (x[:, groups] > 0) != j.array([True, False])[None, :, None]
    # Stable partition on a single bit.
    rank = j.cumsum(wrong, axis=-1, dtype=j.int32)
    ix = j.arange(50, dtype=j.int32)
    pos = j.where(wrong, rank - 1, ix - rank + rank[..., -1:])
    p = (
        j.zeros_like(pos)
        .at[j.arange(x.shape[0])[:, None, None], j.arange(2)[None, :, None], pos]
        .set(ix)
    )
    count = j.sum(wrong[:, 0], axis=1, dtype=j.int32)
    mask = j.arange(50, dtype=j.int32) < count[:, None]
    sites = j.take_along_axis(groups[None], p, axis=-1)
    ids = j.where(mask[:, None], sites[:, ::-1], sites).reshape(-1, 100)
    v = table["g"][
        :,
        j.arange(2, dtype=j.int32)[None, :, None, None],
        p[:, ::-1, :, None],
        p[:, :, None, :],
    ].transpose(1, 0, 2, 3, 4)
    m = mask[:, None, None, :, None]
    eye = j.eye(50)
    top = j.where(m[..., :25, :], v[..., :25, :], eye[:25])
    other = j.where(m, eye, v)
    # Solve P.T X = L.T directly. A single Schur complement product remains.
    lu, piv, perm = jax.lax.linalg.lu(tr(top[..., :25]))
    odd = j.sum(piv != j.arange(25, dtype=j.int32), (-2, -1), dtype=j.int32)
    sign = j.where((odd + count[:, None] + 1) & 1, -1.0, 1.0)
    det = sign * table["d0"] * j.prod(j.diagonal(lu, axis1=-2, axis2=-1), axis=(-1, -2))
    solve = jax.lax.linalg.triangular_solve
    rhs = j.take_along_axis(tr(other[..., :25]), perm[..., None], axis=-2)
    lower = solve(lu, rhs, left_side=True, lower=True, unit_diagonal=True)
    left = tr(solve(lu, lower, left_side=True, lower=False))
    ratios = j.concatenate((left, other[..., 25:] - left @ top[..., 25:]), axis=-1)
    # Regular determinants already carry both stripe-permutation signs.
    parity = j.where((count + 1 + j.sum(p * mask[:, None], axis=(1, 2))) & 1, -1.0, 1.0)
    # Keep virtual-by-occupied layout through the repair worklists.
    return x, ids, parity, det, ratios


ACTIVE = (
    (0, 1, 2)
    + tuple(3 + 13 * i + s for i in range(3) for s in range(12))
    + (42, 43, 44, 56)
)


def sum2(x):
    return j.sum(x, axis=(-1, -2))


def cross(x, y):
    q = x @ tr(y)
    return sum2(q * tr(q))


def powers(det, ab, z, shared, field, js):
    """D, KD, K²D, three [K,J]D columns and H2 D in each twist."""
    a, b = tr(ab[..., 0, :, :]), ab[..., 1, :, :]
    r = -a * b
    zr = z * r
    first = 201 + js[..., 0] - 70 + 0.125 * (js[..., 1] + 10) + sum2(zr)
    # Collect all spin changes on a site before contracting with the fields.
    row = j.concatenate((-2 * zr.sum(-1), 2 * zr.sum(-2)), axis=-1)
    one = sum2(j.where(z == 2, zr, 0))
    two = sum2(j.where(z == 0.25, zr, 0))
    comm = (row[..., None, :] * field).sum(-1) - 4 * j.stack(
        (one, two, j.zeros_like(two)), axis=-1
    )
    second = (
        first**2
        + cross(z, r)
        - cross(z * a, b)
        - cross(z * b, a)
        + sum2(shared * r + z * z)
        + comm[..., 0]
        + 0.125 * comm[..., 1]
    )
    h2 = js[..., 1] + 10 + 8 * two
    return det[..., None] * j.concatenate(
        (j.stack((j.ones_like(first), first, second), axis=-1), comm, h2[..., None]),
        axis=-1,
    )


def lift(det, ab):
    # Perturb the occupied row with the largest inverse leverage by adding
    # ±0.2 times one virtual row. The two signs are independent across spins.
    # All occupied minors are bilinear in these shifts, including K²D.
    k = j.argmax(j.abs(ab).reshape(2, -1), axis=1)
    s = j.arange(2)
    i, l = k // 50, k % 50
    q = ab[s, i, l]
    shift = j.array([[0.2, 0.2], [0.2, -0.2], [-0.2, 0.2], [-0.2, -0.2]]) * (
        j.abs(q) >= 1e5
    )
    rat = 1 + shift * q
    outer = ab[s, :, l][:, :, None] * ab[s, i, :][:, None, :]
    return det * j.prod(rat, axis=1), ab[None] - (shift / rat)[..., None, None] * outer[
        None
    ]


def singular(mats, sign, features):
    # SVD at an exact node or when a single lift leaves a bad second pivot.
    # Two replacements per spin imply degree <= 4 in the continuation.
    u, s, vh = j.linalg.svd(mats, full_matrices=False)
    t = j.array([-2.0, -1.0, 1.0, 2.0, 3.0])
    small = (j.arange(50) >= 48) & (s < 0.05)
    st = j.where(small, s + 0.2 * t[:, None, None], j.maximum(s, 1e-13))
    det = sign * j.prod(j.linalg.det(u) * j.linalg.det(vh)) * j.prod(st, axis=(-2, -1))
    inv = ((mats[::-1] @ tr(vh))[None] / st[:, :, None, :]) @ tr(u)[None]
    vals = powers(det, inv, *features)
    return j.where(
        j.min(s[:, -3]) < 1e-13, 0.0, j.array([-0.1, 0.5, 1.0, -0.5, 0.1]) @ vals
    )


def basis(x, table):
    x, ids, parity, det, ab = chart(x, table)
    u, d = ids[:, :50], ids[:, 50:]
    shells = geometry()[0][:12]
    edge = 2 * shells[0] + 0.25 * shells[1]
    z = j.asarray(edge)[u[:, :, None], d[:, None, :]]
    shared = j.asarray(edge @ edge)[u[:, :, None], d[:, None, :]]
    # Integer spin fields are exact in fp32. Determinants, residuals and
    # wavefunction coefficients stay fp64 throughout.
    f = (x.astype(j.float32) @ j.asarray(shells.reshape(-1, 100).T, j.float32)).reshape(
        -1, 12, 100
    )
    js = 0.5 * (x[:, None].astype(j.float32) * f).sum(-1).astype(j.float64) + j.array(
        [70.0, -10.0] + [0.0] * 10
    )
    field = j.take_along_axis(f[:, :3], ids[:, None], axis=-1).astype(j.float64)
    vals = powers(det, ab, z[:, None], shared[:, None], field[:, None], js[:, None])
    size = j.max(j.abs(ab), axis=(-1, -2, -3))
    bad = ~((size < 1e5) & j.isfinite(det) & (det != 0))

    # Two worklists keep control flow flat when NetKet vmaps a Jacobian
    # inside shard_map. Each worklist is empty on most physical batches.
    mild = bad & (size < 1e6) & j.isfinite(det) & (det != 0)
    hard = bad & ~mild

    def repair(_, state):
        todo, rest, out = state
        k = j.argmax(todo)
        i, s = k // 2, k % 2
        feat = (z[i], shared[i], field[i], js[i])
        ds, qs = lift(det[i, s], ab[i, s])
        good = (j.max(j.abs(qs)) < 1e5) & j.all(j.isfinite(ds) & (ds != 0))
        row = powers(ds, qs, *feat).mean(0)
        return todo.at[k].set(False), rest.at[k].set(~good), out.at[i, s].set(row)

    def continue_at_node(_, state):
        todo, out = state
        k = j.argmax(todo)
        i, s = k // 2, k % 2
        mats = table["u"][s, ids[i]].reshape(2, 50, 50)
        feat = (z[i], shared[i], field[i], js[i])
        row = singular(mats, parity[i], feat)
        return todo.at[k].set(False), out.at[i, s].set(row)

    _, rest, vals = jax.lax.fori_loop(
        0, mild.sum(), repair, (mild.ravel(), hard.ravel(), vals)
    )
    _, vals = jax.lax.fori_loop(0, rest.sum(), continue_at_node, (rest, vals))
    v = vals[:, 0] - vals[:, 1]
    dressed = (js[:, None] * v[:, :3, None]).reshape(-1, 36)
    return j.concatenate((v[:, :3], dressed, v[:, 3:]), axis=1)


class Doublet(nn.Module):
    @nn.compact
    def __call__(self, x):
        if not jax.config.x64_enabled:
            raise ValueError("tri100 requires JAX x64")
        table = self.variable("fixed", "stripe", stripe).value
        z = x.reshape(-1, 100).astype(j.float64)
        # Verifier initialization uses a dummy all-up row.
        z = j.where(
            z.sum(1, keepdims=True) == 0, z, j.where(j.arange(100) % 2, 1.0, -1.0)
        )
        v = jax.lax.stop_gradient(basis(z, table))
        c = self.param(
            "coeff",
            lambda key: j.array([1.0, -0.125, 0.003] + [0.0] * (len(ACTIVE) - 3)),
        )
        psi = v @ c
        return (
            j.log(j.maximum(j.abs(psi), 1e-80)) + 1j * j.where(psi < 0, j.pi, 0.0)
        ).reshape(x.shape[:-1])


def build(instance):
    if (
        instance["model"],
        instance["lattice"],
        instance["n_sites"],
        instance["boundary"],
        instance["params"]["J2"],
    ) != ("J1J2", "triangular", 100, "P", 0.125):
        raise ValueError("wrong problem for triangular 10x10 J1-J2 state")
    return Doublet()
