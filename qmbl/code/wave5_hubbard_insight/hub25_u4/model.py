"""Three imaginary-time layers and a signed two-spin response on 8x8, Nf=25.

Self-contained Flax entry point. Uses the Wave 5 Gen-4 orbital transport,
Gen-5 exchange contractions and Wave 3 doublon/holon cost differences.
The closed shell permits tying the pairing function over C4v orbits.
"""

import flax.linen as nn
import jax
import jax.numpy as jnp
import jax.scipy.linalg as jl
from jax.flatten_util import ravel_pytree
import numpy as np

XY = np.indices((8, 8)).reshape(2, -1).T
K = XY * (np.pi / 4)
EPS = -2 * np.cos(K).sum(1)
FERMI = (np.sort(EPS)[24] + np.sort(EPS)[25]) / 2
OCC = EPS < FERMI
assert OCC.sum() == 25
KEYS = [tuple(sorted(np.minimum(x, 8 - x))) for x in XY]
SHELLS = sorted(set(KEYS) - {(0, 0)}, key=lambda a: (sum(t * t for t in a), a)) + [
    (0, 0)
]
ORBIT = np.array([SHELLS.index(k) for k in KEYS], np.int32)
REL = ((XY[:, None] - XY) % 8) @ [8, 1]
SHELL = ORBIT[REL]
NN = ((XY[:, None] + np.array([[1, 0], [-1, 0], [0, 1], [0, -1]])) % 8) @ [8, 1]
TIMES = (0.0, 0.3, 0.9)
NORB = 232


def seed():
    # Small tail outside the closed shell keeps the initial pairing full rank.
    w = OCC + 0.003 / (5 + EPS)
    v = np.cos(XY @ K.T) @ w / np.linalg.norm(w)
    return np.array([np.mean(v[ORBIT == i]) for i in range(15)])


def filters():
    table = np.cos(XY @ K.T)

    def filt(t, v):
        if not t:
            return np.eye(64)
        return (table @ np.exp(-t * np.maximum(0, v)))[REL] / 64

    return [(filt(t, EPS - FERMI), filt(t, FERMI - EPS)) for t in TIMES]


def _dh(x, neighbors, g):
    # Cost change on a bond i -> j. On the square lattice (L >= 4)
    # the two sets of three other neighbors are disjoint.
    d, h = x[0] * x[1], (1 - x[0]) * (1 - x[1])
    nd = d[neighbors].sum(-1, dtype=jnp.int32)
    nh = h[neighbors].sum(-1, dtype=jnp.int32)
    gd, gh = jnp.pad(g, ((0, 0), (0, 2)))
    old = d * gd[nh] + h * gh[nd]
    # Change in cost at a neighboring site when a D or H is added/removed.
    add_d = h * (gh[nd + 1] - gh[nd])
    del_d = h * (gh[nd - 1] - gh[nd])
    add_h = d * (gd[nh + 1] - gd[nh])
    del_h = d * (gd[nh - 1] - gd[nh])

    def total(a):
        return a[neighbors].sum(-1)

    remove = jnp.where(d, total(del_d), total(add_h)) - old
    insert = jnp.where(h, total(del_h), total(add_d)) - old

    def change(i, j):
        # Exclude the other endpoint and evaluate both new center costs.
        left = remove[i] - jnp.where(d[i], del_d[j], add_h[j])
        right = insert[j] - jnp.where(h[j], del_h[i], add_d[i])
        return (
            left
            + right
            + (1 - d[i]) * gh[nd[i] + 1 - h[j]]
            + (1 - h[j]) * gd[nh[j] + 1 - d[i]]
        )

    return old.sum(), change


def banks(p, x, swap=-1):
    shell, nn1 = jnp.asarray(SHELL), jnp.asarray(NN)

    def field(k):
        return jnp.pad(p[k], (0, 1))[shell]

    vn, vs = field("v_nn_shell"), field("v_ss_shell")
    g, dh = p["g_gutzwiller"][0], p["g_dh"]
    f = p["f_r"][shell]
    gate = p["gate"]
    layers = p["second"], p["third"]
    ids = jnp.arange(64)
    spin = jnp.arange(2)[:, None, None]

    def single(row):
        y = row.reshape(2, 64)
        pos = jax.vmap(lambda a: jnp.nonzero(a, size=25)[0])(y)
        if swap >= 0:
            pos = pos.at[swap, :2].set(pos[swap, 1::-1])
        q, m = y.sum(0) - 0.78125, y[0] - y[1]
        density, mag = vn @ q, vs @ m
        cost, change = _dh(y, nn1, dh)
        logj = 0.5 * (q @ density + m @ mag) - g * (y[0] @ y[1]) - cost
        i = pos[:, :, None]
        j = nn1[pos]
        a, b = y[1 - spin, i], y[1 - spin, j]
        sign = 1 - 2 * spin
        delta = (
            density[j]
            - density[i]
            + sign * (mag[j] - mag[i])
            - vn[i, j]
            - vs[i, j]
            - g * (b - a)
            - change(i, j)
        )
        # Environment excludes the two endpoints on this bond.
        charge, moment = q[nn1].sum(-1), m[nn1].sum(-1)
        c = gate[a, b]
        tau = (
            c[..., 0]
            + c[..., 1] * (charge[i] - q[j])
            + c[..., 2] * (charge[j] - q[i])
            + sign * (c[..., 3] * (moment[i] - m[j]) + c[..., 4] * (moment[j] - m[i]))
        )
        w = (1 - y[spin, j]) * tau * jnp.exp(delta)
        orbitals = jax.nn.one_hot(pos, 64, dtype=jnp.float64)
        first = orbitals.at[spin, jnp.arange(25)[None, :, None], j].add(w)
        # Residual propagation on all sites, including vacant intermediates.
        # The field transports the quadratic + Gutzwiller part only.
        # Blocks that do not describe physical hops are learned messages.
        r, t = ids[:, None], nn1
        site = 2 * y + y[::-1]
        potential = density + sign[:, 0] * mag - g * y[::-1]
        transport = jnp.exp(potential[:, t] - potential[:, :, None])
        bank = first
        for second in layers:
            h = second[site[:, :, None], site[:, t]]
            weight = (
                h[..., 0]
                + h[..., 1] * (charge[r] - q[t])
                + h[..., 2] * (charge[t] - q[r])
                + sign
                * (h[..., 3] * (moment[r] - m[t]) + h[..., 4] * (moment[t] - m[r]))
            )
            weight *= transport
            transfer = jnp.zeros((2, 64, 64), dtype=weight.dtype)
            transfer = transfer.at[spin, r, t].set(weight)
            bank = bank + bank @ transfer
        left, right = bank

        return left, right, logj

    l, r, lj = jax.vmap(single)(x)
    return l, r, f, lj


def anchor_log(p, x):
    l, r, f, lj = banks(p, x.astype(jnp.int32))
    sign, logabs = jnp.linalg.slogdet((l @ f) @ jnp.swapaxes(r, 1, 2))
    return logabs + lj + 1j * jnp.where(sign < 0, jnp.pi, 0.0)


def make_variables(base, w, mean):
    """Store the anchor as immutable state, with only linear weights in params."""
    n = len(w)
    return {
        "anchor": {"stack": base, "mean": np.asarray(mean[:n])},
        "params": {
            "orbital": np.asarray(w[:NORB]),
            "response": np.asarray(w[NORB:n]).reshape(len(TIMES), 10, 15),
        },
    }


def branch(l, r, dl, dr, f, df, tables, weights, c, density, mag, doub, hol):
    # M=LFR^T. Reuse the unfiltered contractions for all orbital
    # derivatives. This also avoids dividing by the signed sum of branches.
    lf = l @ f
    m = lf @ r.T
    lu, piv = jl.lu_factor(m)
    det = jnp.prod(jnp.diag(lu)) * jnp.where(
        (piv != jnp.arange(25)).sum() % 2, -1.0, 1.0
    )
    inv = jl.lu_solve((lu, piv), jnp.eye(25, dtype=m.dtype))
    for k, (p, q, bf, fbt, bfb) in enumerate(tables):
        a, b = bf @ r.T, lf if k == 0 else l @ fbt
        u, v = a @ inv, inv @ b
        w = (inv @ p).T @ q
        if k == 0:
            c = c + (u.T * dl).sum() + (v * dr).sum() + (w * df).sum()
        # Rank-one mixed derivative, including the same-site crossing.
        A, C = u @ p, v.T @ q
        left, right = jnp.diag(A), jnp.diag(C)
        z = bfb - u @ b
        pair = left[:, None] * right + w * z
        exch = A.T * C + w * z.T
        same = left[:, None] * left + right[:, None] * right - A * A.T - C * C.T
        h = weights[k]
        direct = (
            h[0]
            + h[5] * (doub[:, None] + doub)
            + h[6] * (hol[:, None] + hol)
            + h[7] * (mag[:, None] - mag)
            + h[8] * (doub[:, None] * hol + hol[:, None] * doub)
            + h[9] * mag[:, None] * mag
        )
        c = (
            c
            + (
                direct * pair
                + h[1] * exch
                + h[2] * same
                + h[3] * (left + right)[:, None] * density
                + h[4] * (left - right)[:, None] * mag
            ).sum()
        )
    return det * c


class Closed(nn.Module):
    @nn.compact
    def __call__(self, x, swap=-1):
        anchor = self.get_variable("anchor", "stack")
        mean = self.get_variable("anchor", "mean")
        _, unpack = ravel_pytree(anchor)
        d = self.param("orbital", nn.initializers.zeros, (NORB,), jnp.float64)
        alpha = self.param(
            "response", nn.initializers.zeros, (len(TIMES), 10, 15), jnp.float64
        )
        c = 1.0 - d @ mean[:NORB] - alpha.ravel() @ mean[NORB:]
        weights = alpha[:, :, jnp.asarray(SHELL)]
        rows = x.astype(jnp.int32).reshape(-1, 128)
        primal, tangent = jax.jvp(
            lambda p: banks(p, rows, swap), (anchor,), (unpack(d),)
        )
        left, right, f, lj = primal
        dl, dr, df, dj = tangent
        tables = [(None, f, f, f)]
        for g, b in filters()[1:]:
            b = jnp.asarray(b)
            bf = b @ f
            tables.append((g, bf, f @ b.T, bf @ b.T))

        def signed(l, r, a, b, j, row):
            m, n = row.reshape(2, 64)
            density, mag, doub, hol = m + n - 0.78125, m - n, m * n, (1 - m) * (1 - n)
            ls = []
            for g, bf, fbt, bfb in tables:
                p, q = (l, r) if g is None else (l @ g, r @ g)
                ls.append((p, q, bf, fbt, bfb))
            return branch(
                l, r, a, b, f, df, ls, weights, c + j, density, mag, doub, hol
            )

        amp = jax.vmap(signed)(left, right, dl, dr, dj, rows)
        z = (
            lj
            + jnp.log(jnp.maximum(abs(amp), 1e-90))
            + 1j * jnp.where(amp < 0, jnp.pi, 0.0)
        )
        return z.reshape(x.shape[:-1])


def build(instance):
    if (
        instance["instance_id"] != "Hubbard/square_64_P_25_4"
        or instance["params"]["Nf"] != 25
        or instance["params"]["U"] != 4
        or instance["n_sites"] != 64
        or instance["boundary"] != "P"
    ):
        raise ValueError("Requires square 8x8 periodic Hubbard at Nf=25, U/t=4")
    return Closed()
