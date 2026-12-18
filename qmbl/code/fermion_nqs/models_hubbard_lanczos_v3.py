"""Real balanced square Hubbard AGP. Use x64 and the Stage A parameter names.

Keep electron labels fixed through both moves. Sorting the final rows and
columns would contribute precisely the Jordan-Wigner permutation, so each
labelled hop has coefficient -t. No division by intermediate amplitudes.
"""

import flax.linen as nn
import jax
import jax.numpy as jnp
import jax.scipy.linalg as jl
from models_v2 import fermion_spec_v2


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


def _one(x, f, vn, vs, g, dh, neighbors, nf, u, shift, order, repair=False):
    x = x.reshape(2, -1).astype(jnp.int32)
    pos = jax.vmap(lambda y: jnp.nonzero(y, size=nf)[0])(x)
    dn, up = pos
    rows, cols = f[:, up], f[dn, :]
    mat = rows[dn]
    charge = x.sum(0) - 2.0 * nf / x.shape[1]
    spin = x[0] - x[1]
    density_field, spin_field = vn @ charge, vs @ spin
    doubles = x[0] @ x[1]
    cost, change = _dh(x, neighbors, dh)
    logj = 0.5 * (charge @ density_field + spin @ spin_field) - g * doubles - cost
    diag = u * doubles - shift
    # Each spin has nf labelled electrons with four possible destinations.
    labels = jnp.arange(2 * nf * 4, dtype=jnp.int32) // 4
    s, k = labels // nf, labels % nf
    z = 1 - 2 * s
    i = pos[s, k]
    j = neighbors[pos].ravel()
    dd = x[1 - s, j] - x[1 - s, i]
    field = density_field[j] - density_field[i] + z * (spin_field[j] - spin_field[i])
    delta = field - vn[i, j] - vs[i, j] - g * dd - change(i, j)
    w = jnp.where(x[s, j], 0.0, jnp.exp(delta))

    if order == 2:

        def next_moves(a, b, c, slot, sign):
            y = x.at[c, a].set(0).at[c, b].set(1)
            moved = pos.at[c, slot].set(b)
            src = moved[s, k]
            dst = neighbors[moved].ravel()
            # Update both linear fields once, then O(1) per candidate.
            q = density_field + vn[b] - vn[a]
            m = spin_field + sign * (vs[b] - vs[a])
            _, local = _dh(y, neighbors, dh)
            dj = (
                q[dst]
                - q[src]
                + z * (m[dst] - m[src])
                - vn[src, dst]
                - vs[src, dst]
                - g * (y[1 - s, dst] - y[1 - s, src])
                - local(src, dst)
            )
            return dst, jnp.where(y[s, dst], 0.0, jnp.exp(dj))

        dst, w2 = jax.vmap(next_moves)(i, j, s, k, z)

    def powers(center):
        lu, piv = jl.lu_factor(center)
        det = jnp.prod(jnp.diag(lu)) * jnp.where(
            (piv != jnp.arange(nf)).sum() % 2, -1.0, 1.0
        )
        inv = jl.lu_solve((lu, piv), jnp.eye(nf))
        bad = ~(jnp.max(jnp.abs(inv)) < 1.0e5)
        r = jnp.stack([rows @ inv, (inv @ cols).T])
        single = r[s, j, k]
        first = diag - w @ single
        if order == 1:
            return jnp.array([det, det * first]), bad

        # Two rows or two columns use a 2x2 minor. A repeated label uses
        # just its final destination. Mixed replacements have an extra
        # intersection term from the Schur complement of the original AGP.
        a, b = s[:, None], k[:, None]
        second = r[s, dst, k]
        same = single[:, None] * second - r[a, j[:, None], k] * r[a, dst, b]
        same = jnp.where(b == k, second, same)
        residual = f - r[0] @ cols
        mixed = single[:, None] * single + jnp.where(
            a == 0,
            inv[k, b] * residual[j[:, None], j],
            inv[b, k] * residual[j, j[:, None]],
        )
        pair = jnp.where(a == s, same, mixed)
        two = diag * first + w @ ((w2 * pair).sum(-1) - (diag + u * dd) * single)
        return jnp.array([det, det * first, det * two]), bad

    if repair:
        # Interpolate *amplitudes* at nodes. Perturb only the original
        # center, holding all replacement rows, columns and crossings
        # fixed. Every contributing determinant has degree <= order in t.
        left, sv, right = jnp.linalg.svd(mat, full_matrices=False)
        mask = (jnp.arange(nf) >= nf - order) & (sv < 0.05)
        direction = (left * mask) @ right
        ts = jnp.array([-1.0, 1.0]) if order == 1 else jnp.array([-1.0, 1.0, 2.0])
        weights = (
            jnp.array([0.5, 0.5]) if order == 1 else jnp.array([1 / 3, 1.0, -1 / 3])
        )
        vals = jax.vmap(lambda t: powers(mat + 0.25 * t * direction)[0])(ts)
        nullity = (sv < 1.0e-13).sum()
        return jnp.where(jnp.arange(order + 1) < nullity, 0.0, weights @ vals)
    vals, bad = powers(mat)
    return vals, logj, bad


class HubbardLanczos(nn.Module):
    spec: dict
    u: float
    order: int

    @nn.compact
    def __call__(self, x, basis=False):
        spec = self.spec
        n, nf = spec["n_sites"], spec["n_f"]
        rel = jnp.asarray(spec["rel_idx"])
        shell = jnp.asarray(spec["shell_of"])[rel]

        def param(name, size):
            return self.param(name, nn.initializers.zeros, size, jnp.float64)

        def interaction(name):
            return jnp.pad(param(name, (spec["n_shells"],)), (0, 1))[shell]

        fr = self.param("f_r", lambda key: jnp.array(spec["f_init"]))
        f = (0.5 * (fr + fr[jnp.asarray(spec["neg_idx"])]))[rel]
        args = (
            f,
            interaction("v_nn_shell"),
            interaction("v_ss_shell"),
            param("g_gutzwiller", (1,))[0],
            param("g_dh", (2, 4)),
            jnp.asarray(spec["nn"]),
            nf,
            self.u,
            param("shift", (1,))[0],
            self.order,
        )
        alpha = param("alpha", (self.order,))
        xb = x.reshape((-1, 2 * n))
        vals, logj, bad = jax.vmap(lambda row: _one(row, *args))(xb)

        def fix(_, carry):
            pending, out = carry
            i = jnp.argmax(pending)
            value = _one(xb[i], *args, repair=True)
            return pending.at[i].set(False), out.at[i].set(value)

        _, vals = jax.lax.fori_loop(0, bad.sum(), fix, (bad, vals))
        if basis:
            return vals, logj
        amp = vals[:, 0] + vals[:, 1:] @ alpha
        return (
            logj + jnp.log(jnp.abs(amp)) + 1j * jnp.where(amp < 0, jnp.pi, 0.0)
        ).reshape(x.shape[:-1])


def _build(instance, order):
    spec = fermion_spec_v2(instance)
    p = instance["params"]
    if (
        instance["lattice"] != "square"
        or spec["n_sites"] < 16
        or spec["n_f"] <= order
        or p.get("t1", 1) != 1
        or any(p.get(k, 0) for k in ("t2", "V1", "V2"))
    ):
        raise ValueError(
            "Expected L>=4 periodic square Hubbard with t1=1 only and Nf>order"
        )
    return HubbardLanczos(spec, float(p["U"]), order)


def build_one_ls(instance):
    return _build(instance, 1)


def build_two_ls(instance):
    return _build(instance, 2)
