"""Target 5, real x64. Keep particle labels through every hop as in v3.

D7 spans 1,K,K²,b,b²,bK,[K,b]. The cubic stack also includes K³ and
(exp(R)-1) P2, with P2 a frozen quadratic on the same base (stack.py).
The fitted stack can itself carry an outer exp(R). No sampled paths here.
"""

import flax.linen as nn
import jax
import jax.numpy as jnp
import jax.scipy.linalg as jl
from models_hubbard_lanczos_v3 import _build, _dh


def _outer(x, nn1, nn2):
    d, h = x[0] * x[1], (1 - x[0]) * (1 - x[1])
    s = x[0] - x[1]
    q = x[0] + x[1] - x.mean() * 2
    return jnp.array(
        [
            d.sum() - 4,
            (d * (h[nn1].sum(1) == 0)).sum(),
            (h * (d[nn1].sum(1) == 0)).sum(),
            s @ s[nn1].sum(1) / 2.0,
            q @ q[nn1].sum(1) / 2.0,
            s @ s[nn2].sum(1) / 2.0,
        ],
        dtype=jnp.float64,
    )


def _one(x, f, vn, vs, g, dh, neighbors, nn2, nf, u, shift, order, repair=False):
    x = x.reshape(2, -1).astype(jnp.int32)
    pos = jax.vmap(lambda y: jnp.nonzero(y, size=nf)[0].astype(jnp.int32))(x)
    dn, up = pos
    rows, cols = f[:, up], f[dn, :]
    mat = rows[dn]
    q, m = x.sum(0) - 2.0 * nf / x.shape[1], x[0] - x[1]
    density, spin = vn @ q, vs @ m
    doubles = x[0] @ x[1]
    b = doubles - 4.0
    diag = u * doubles - shift
    size = nf * 8
    ids = jnp.arange(size, dtype=jnp.int32)
    labels = ids // 4
    s = labels // nf
    i = pos.ravel()[labels]
    j = neighbors[pos].ravel()

    def moves(y, src, dst, species, charge_field, spin_field):
        cost, change = _dh(y, neighbors, dh)
        dd = y[1 - species, dst] - y[1 - species, src]
        delta = (
            charge_field[dst]
            - charge_field[src]
            + (1 - 2 * species) * (spin_field[dst] - spin_field[src])
            - vn[src, dst]
            - vs[src, dst]
            - g * dd
            - change(src, dst)
        )
        return cost, dd, jnp.where(y[species, dst], 0.0, -jnp.exp(delta))

    cost, dd, w = moves(x, i, j, s, density, spin)
    logj = 0.5 * (q @ density + m @ spin) - g * doubles - cost
    dy = diag + u * dd

    def after(a):
        y = x.at[s[a], i[a]].set(0).at[s[a], j[a]].set(1)
        src = jnp.where(labels == labels[a], j[a], i)
        dst = neighbors[src, ids % 4]
        _, dd2, w2 = moves(
            y,
            src,
            dst,
            s,
            density + vn[j[a]] - vn[i[a]],
            spin + (1 - 2 * s[a]) * (vs[j[a]] - vs[i[a]]),
        )
        return src, dst, dd2, w2

    src, dst, dd2, w2 = jax.vmap(after)(ids)
    a1 = labels[:, None]
    legal = x[s, j] == 0
    if order == 3:
        # Pack only legal two-hop prefixes. For disjoint prefixes reserve
        # two bridge slots plus the suffix of the initial legal move list.
        dependent = (a1 == labels) | ((s[:, None] == s) & (dst == i[:, None]))
        valid = legal[:, None] & (w2 != 0) & (dependent | (ids[:, None] < ids))
        initial = jnp.nonzero(legal, size=size)[0].astype(jnp.int32)
        rank = jnp.cumsum(legal, dtype=jnp.int32)
        width, block = 64, 256
        lengths = jnp.where(dependent, size, rank[-1] - rank + 2)
        ends = jnp.cumsum(
            jnp.where(valid, (lengths + width - 1) // width, 0), dtype=jnp.int32
        )

    def powers(center):
        lu, piv = jl.lu_factor(center)
        det = jnp.prod(jnp.diag(lu)) * jnp.where(
            (piv != jnp.arange(nf)).sum() % 2, -1.0, 1.0
        )
        inv = jl.lu_solve((lu, piv), jnp.eye(nf))
        bad = ~(jnp.max(jnp.abs(inv)) < 1.0e5)
        r = jnp.stack([rows @ inv, (inv @ cols).T])
        residual = f - r[0] @ cols

        def entry(l, p, k, t):
            # Generalized minor. Row replacements couple to column
            # replacements by the Schur residual, reverse by -inverse.
            return jnp.where(
                l // nf == k // nf,
                # Column replacements have the transposed orientation.
                jnp.where(l < nf, r[0, p, k % nf], r[1, t, l % nf]),
                jnp.where(l < nf, residual[p, t], -inv[l % nf, k % nf]),
            )

        single = r[s, j, labels % nf]
        t = w * single
        last = r[s, dst, labels % nf]
        pair = jnp.where(
            a1 == labels,
            last,
            single[:, None] * last
            - entry(a1, j[:, None], labels, dst) * entry(labels, dst, a1, j[:, None]),
        )
        tt = w[:, None] * w2 * pair
        one = diag + t.sum()
        two = diag * one + t @ dy + tt.sum()
        comm = t @ dd
        vec = [1.0, one, two, b, b * b, b * one, comm]
        # Exact K action on all columns except the highest power.
        actions = [
            one,
            two,
            0.0,
            b * one + comm,
            b * b * one + 2 * b * comm + t @ (dd * dd),
            b * two + (t * dy + tt.sum(1)) @ dd,
            diag * comm + (tt * dd2).sum(),
        ]

        if order == 3:

            def tile(index):
                flat = jnp.searchsorted(ends, index, side="right").astype(jnp.int32)
                a, c = flat // size, flat % size
                offset = index - jnp.where(flat == 0, 0, ends[flat - 1])
                slot = offset * width + jnp.arange(width, dtype=jnp.int32)
                dep = dependent[a, c]
                l, p, k, t2 = labels[a], j[a], labels[c], dst[a, c]
                ia, ic = i[a], src[a, c]
                y = x.at[s[a], ia].set(0).at[s[a], p].set(1)
                y = y.at[s[c], ic].set(0).at[s[c], t2].set(1)
                # A connected third hop following a disjoint pair can
                # touch both only via p -> ic or t2 -> ia (same spin).
                bridge = ~dep & (slot < 2)
                idx = jnp.where(dep, slot, initial[rank[c] + slot - 2])
                h = jnp.where(bridge, jnp.where(slot == 0, l, k), labels[idx])
                species = h // nf
                start = jnp.where(h == k, t2, jnp.where(h == l, p, i[idx]))
                dest = jnp.where(
                    bridge, jnp.where(slot == 0, ic, ia), neighbors[start, idx % 4]
                )
                ok_bridge = (s[a] == s[c]) & (neighbors[start] == dest[:, None]).any(1)
                ok = (slot < lengths[a, c]) & jnp.where(
                    bridge, ok_bridge, dep | ((h != l) & (h != k))
                )

                def touches(z, left, right):
                    return (species == s[z]) & (
                        (start == left)
                        | (start == right)
                        | (dest == left)
                        | (dest == right)
                    )

                linked = touches(a, ia, p) | touches(c, ic, t2)
                # Three isolated edges: 6 permutations. One ordered pair
                # plus spectator: 3 insertions. Two independent first
                # edges joined by a bridge: 2. Otherwise retain order.
                mult = jnp.where(dep, jnp.where(linked, 1, 3), jnp.where(bridge, 2, 6))
                _, _, w3 = moves(
                    y,
                    start,
                    dest,
                    species,
                    density + vn[p] - vn[ia] + vn[t2] - vn[ic],
                    spin
                    + (1 - 2 * s[a]) * (vs[p] - vs[ia])
                    + (1 - 2 * s[c]) * (vs[t2] - vs[ic]),
                )
                # Delete superseded labels by replacing their rows with
                # identity rows before expanding the 3 x 3 determinant.
                keep1, keep2 = (l != k) & (l != h), k != h
                aa = jnp.where(keep1, single[a], 1.0)
                ab = jnp.where(keep1, entry(l, p, k, t2), 0.0)
                ac = jnp.where(keep1, entry(l, p, h, dest), 0.0)
                ba = jnp.where(keep2, entry(k, t2, l, p), 0.0)
                bb = jnp.where(keep2, last[a, c], 1.0)
                bc = jnp.where(keep2, entry(k, t2, h, dest), 0.0)
                ca, cb, cc = (
                    entry(h, dest, l, p),
                    entry(h, dest, k, t2),
                    r[species, dest, h % nf],
                )
                minor = (
                    (aa * bb - ab * ba) * cc
                    + (ab * bc - ac * bb) * ca
                    + (ac * ba - aa * bc) * cb
                )
                return w[a] * w2[a, c] * jnp.where(ok, mult * w3 * minor, 0.0).sum()

            def accumulate(step, total):
                idx = step * block + jnp.arange(block, dtype=jnp.int32)
                terms = jax.vmap(tile)(jnp.minimum(idx, jnp.maximum(ends[-1] - 1, 0)))
                return total + jnp.where(idx < ends[-1], terms, 0.0).sum()

            # Dynamic trip count, static microbatch workspace even under
            # symbolic outer vmap. No history or O(hops^3) array.
            ttt = jax.lax.fori_loop(0, (ends[-1] + block - 1) // block, accumulate, 0.0)
            three = (
                diag * two
                + t @ (dy * dy)
                + (tt * (2 * dy[:, None] + u * dd2)).sum()
                + ttt
            )
            vec.append(three)
            actions[2] = three

        return det * jnp.array(vec + actions), bad

    if repair:
        # Rank <= order perturbation of untouched entries only. Interpolate
        # amplitudes (never log ratios) through a singular center.
        left, sv, right = jnp.linalg.svd(mat, full_matrices=False)
        mask = (jnp.arange(nf) >= nf - order) & (sv < 0.05)
        direction = (left * mask) @ right

        vals = (
            jnp.array([2.0, 2.0, -0.5, -0.5])
            / 3
            @ jax.lax.map(
                lambda t: powers(mat + t * direction)[0],
                jnp.array([0.25, -0.25, 0.5, -0.5]),
            )
        )
        degrees = (
            [0, 1, 2, 0, 0, 1, 1] + ([3] if order == 3 else []) + [1, 2, 3, 1, 1, 2, 2]
        )
        return jnp.where(jnp.array(degrees) < (sv < 1.0e-13).sum(), 0.0, vals)

    vals, bad = powers(mat)
    return vals, logj, bad, _outer(x, neighbors, nn2)


class HubbardV4(nn.Module):
    spec: dict
    u: float
    order: int

    @nn.compact
    def __call__(self, x, basis=False):
        spec = self.spec

        def param(name, n):
            return self.param(name, nn.initializers.zeros, n, jnp.float64)

        rel = jnp.asarray(spec["rel_idx"])
        shell = jnp.asarray(spec["shell_of"])[rel]

        def interaction(name):
            return jnp.pad(param(name, (spec["n_shells"],)), (0, 1))[shell]

        fr = self.param("f_r", lambda key: jnp.array(spec["f_init"]))
        f = (0.5 * (fr + fr[jnp.asarray(spec["neg_idx"])]))[rel]
        args = (
            f,
            interaction("v_nn_shell"),
            interaction("v_ss_shell"),
            self.param(
                "g_gutzwiller", nn.initializers.constant(1.25), (1,), jnp.float64
            )[0],
            param("g_dh", (2, 4)),
            jnp.asarray(spec["nn"], jnp.int32),
            jnp.asarray(spec["nnn"], jnp.int32),
            spec["n_f"],
            self.u,
            param("shift", (1,))[0],
            self.order,
        )
        xb = x.reshape(-1, 2 * spec["n_sites"])
        vals, lj, bad, features = jax.vmap(lambda row: _one(row, *args))(xb)

        def fix(_, carry):
            pending, out = carry
            idx = jnp.argmax(pending)
            value = _one(xb[idx], *args, repair=True)
            return pending.at[idx].set(False), out.at[idx].set(value)

        _, vals = jax.lax.fori_loop(0, bad.sum(), fix, (bad, vals))
        raw, actions = vals[:, :-7], vals[:, -7:]
        outer = param("outer", (6,))
        coeff = self.param("coeff", lambda key: jnp.eye(7 if self.order == 2 else 9)[0])
        if self.order == 3:
            quad = param("quad", (3,))
            tilt = param("tilt", (6,))
            center = param("center", (6,))
            extra = (raw[:, :3] @ quad) * jnp.expm1((features - center) @ tilt)
            raw = jnp.column_stack((raw, extra))
        if basis:
            return raw, lj, features, actions
        amp = raw @ coeff
        return (
            lj
            + features @ outer
            + jnp.log(jnp.abs(amp))
            + 1j * jnp.where(amp < 0, jnp.pi, 0.0)
        ).reshape(x.shape[:-1])


def _model(inst, order):
    v3 = _build(inst, order)
    return HubbardV4(v3.spec, v3.u, order)


def build_v4_two(inst):
    return _model(inst, 2)


def build_v4_three(inst):
    return _model(inst, 3)
