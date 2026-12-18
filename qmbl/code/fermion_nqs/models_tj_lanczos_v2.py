"""Projected real singlet AGP, two shell Jastrows and exact K=H-shift powers.

Use x64. Each undirected bond has at most one legal swap. Keep original
electron labels throughout. Sorting rows and columns at the end would
supply the hop parities. Exchange has one additional minus sign from
anticommuting S+ S- into two same-spin hops. No intermediate inverses.
"""

import math

import flax.linen as nn
import jax
import jax.numpy as jnp
import jax.scipy.linalg as jl
import numpy as np
from flax.core import FrozenDict

if __package__:
    from .models_v1 import fermion_spec_v1
else:
    from models_v1 import fermion_spec_v1


def _det4(a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p):
    # Six complementary minors, avoiding a batched 4x4 factorization.
    return (
        (a * f - b * e) * (k * p - l * o)
        - (a * g - c * e) * (j * p - l * n)
        + (a * h - d * e) * (j * o - k * n)
        + (b * g - c * f) * (i * p - l * m)
        - (b * h - d * f) * (i * o - k * m)
        + (c * h - d * g) * (i * n - j * m)
    )


def _one(x, F, vn, vs, bonds, nf, half_j, shift, order, repair=False):
    x = x.reshape(2, -1).astype(jnp.int32)
    dn, up = jax.vmap(lambda z: jnp.nonzero(z, size=nf)[0])(x)
    rows, cols = F[:, up], F[dn, :]
    mat = rows[dn]
    q = x[0] + x[1] - 2.0 * nf / F.shape[0]
    s = x[0] - x[1]
    v, u = vn @ q, vs @ s
    logj = 0.5 * (q @ v + s @ u)
    if order == 0:
        sign, logabs = jnp.linalg.slogdet(mat)
        return logj + logabs + 1j * jnp.where(sign < 0, jnp.pi, 0.0)

    i, j = bonds
    # Signed 1-based labels, zero for holes.
    labels = (x[0] * x[0].cumsum() - x[1] * x[1].cumsum()).astype(jnp.int32)

    def moves(tags, field_n, field_s):
        a, b = tags[i], tags[j]
        sa, sb = jnp.sign(a), jnp.sign(b)
        dq, ds = abs(sa) - abs(sb), sa - sb
        exchange = sa * sb < 0
        change = dq * (field_n[j] - field_n[i] - dq * vn[i, j]) + ds * (
            field_s[j] - field_s[i] - ds * vs[i, j]
        )
        weight = jnp.where(
            sa == sb, 0.0, jnp.where(exchange, -half_j, -1.0) * jnp.exp(change)
        )
        # For each spin return its old slot (-1 if absent) and destination.
        r = jnp.maximum(jnp.maximum(a, b), 0) - 1
        c = jnp.maximum(jnp.maximum(-a, -b), 0) - 1
        return (r, jnp.where(a > 0, j, i), c, jnp.where(a < 0, j, i)), weight, exchange

    (r, y, c, z), w, ex = moves(labels, v, u)
    diag_j = -half_j * ex.sum()
    diag = diag_j - shift
    if order == 2:

        def after(a, b):
            tags = labels.at[a].set(labels[b]).at[b].set(labels[a])
            vv = v + (q[a] - q[b]) * (vn[b] - vn[a])
            uu = u + (s[a] - s[b]) * (vs[b] - vs[a])
            second, weight, exchange = moves(tags, vv, uu)
            return second, weight, -half_j * exchange.sum() - shift

        (rr, yy, cc, zz), ww, diag2 = jax.vmap(after)(i, j)

    def powers(center):
        lu, piv = jl.lu_factor(center)
        det = jnp.prod(jnp.diag(lu)) * jnp.where(
            (piv != jnp.arange(nf)).sum() % 2, -1.0, 1.0
        )
        inv = jl.lu_solve((lu, piv), jnp.eye(nf))
        bad = ~(jnp.max(jnp.abs(inv)) < 1.0e4)
        R, C = rows @ inv, inv @ cols
        B = F - R @ cols
        # Simultaneous row and column replacement ratio is a minor of
        # [[R, B], [-inv, C]]. Embed missing labels with identity entries.
        single = jnp.where(r >= 0, R[y, r], 1.0) * jnp.where(
            c >= 0, C[c, z], 1.0
        ) + jnp.where((r >= 0) & (c >= 0), B[y, z] * inv[c, r], 0.0)
        first = diag + w @ single
        exchange = diag_j + (w * ex) @ single
        values = [det, det * first]
        if order == 2:
            # Repeated labels use only their last replacement. For each
            # inactive index set its row to the corresponding unit vector.
            a, b, d, e = (t[:, None] for t in (r, y, c, z))
            ar, ac = (a >= 0) & (a != rr), (d >= 0) & (d != cc)
            br, bc = rr >= 0, cc >= 0
            pair = _det4(
                jnp.where(ar, R[b, a], 1.0),
                ar * B[b, e],
                ar * R[b, rr],
                ar * B[b, zz],
                -ac.astype(inv.dtype) * inv[d, a],
                jnp.where(ac, C[d, e], 1.0),
                -ac.astype(inv.dtype) * inv[d, rr],
                ac * C[d, zz],
                br * R[yy, a],
                br * B[yy, e],
                jnp.where(br, R[yy, rr], 1.0),
                br * B[yy, zz],
                -bc.astype(inv.dtype) * inv[cc, a],
                bc * C[cc, e],
                -bc.astype(inv.dtype) * inv[cc, rr],
                jnp.where(bc, C[cc, zz], 1.0),
            )
            values.append(
                det * (diag * first + w @ (diag2 * single + (ww * pair).sum(-1)))
            )
        # Optional independent V_J direction includes diagonal AND exchange.
        return jnp.stack([*values, det * exchange]), bad

    if repair:
        # At a node shift at most 2*order singular directions. With fixed
        # replacement rows/columns each determinant has degree <= 2*order.
        left, sv, right = jnp.linalg.svd(mat, full_matrices=False)
        mask = (jnp.arange(nf) >= nf - 2 * order) & (sv < 0.05)
        direction = (left * mask) @ right
        t = (
            jnp.array([-1.0, 1.0, 2.0])
            if order == 1
            else jnp.array([-2.0, -1.0, 1.0, 2.0, 3.0])
        )
        weights = (
            jnp.array([1 / 3, 1.0, -1 / 3])
            if order == 1
            else jnp.array([-0.1, 0.5, 1.0, -0.5, 0.1])
        )

        def interpolate(_):
            vals = jax.vmap(lambda h: powers(mat + 0.2 * h * direction)[0])(t)
            degrees = jnp.array([*range(order + 1), 1])
            return jnp.where(2 * degrees < nullity, 0.0, weights @ vals)

        nullity = (sv < 1.0e-13).sum()
        return jax.lax.cond(
            nullity > 2 * order, lambda _: jnp.zeros(order + 2), interpolate, None
        )
    vals, bad = powers(mat)
    return vals, logj, bad


class TJLanczos(nn.Module):
    spec: dict
    order: int

    @nn.compact
    def __call__(self, x, basis=False, extended=False):
        spec = self.spec
        n = spec["n_sites"]

        def param(name, k):
            return self.param(name, nn.initializers.zeros, (k,), jnp.float64)

        def interaction(name):
            return jnp.pad(param(name, spec["shells"]), (0, 1))[
                jnp.asarray(spec["shell"])
            ]

        fr = self.param("f_r", lambda key: jnp.asarray(spec["f_init"]))
        F = (0.5 * (fr + fr[jnp.asarray(spec["neg"])]))[jnp.asarray(spec["rel_idx"])]
        shift = param("shift", 1)[0] if self.order else 0.0
        args = (
            F,
            interaction("v_nn_shell"),
            interaction("v_ss_shell"),
            jnp.asarray(spec["bonds"]),
            spec["n_f"],
            spec["half_j"],
            shift,
            self.order,
        )
        xb = x.reshape(-1, 2 * n)
        result = jax.vmap(lambda row: _one(row, *args))(xb)
        if not self.order:
            return result.reshape(x.shape[:-1])
        alpha = param("alpha", self.order)
        beta = param("beta", 1)[0]
        vals, logj, bad = result

        def fix(_, state):
            pending, out = state
            k = jnp.argmax(pending)
            return pending.at[k].set(False), out.at[k].set(
                _one(xb[k], *args, repair=True)
            )

        _, vals = jax.lax.fori_loop(0, bad.sum(), fix, (bad, vals))
        if basis:
            return (vals if extended else vals[:, :-1]), logj
        amp = vals[:, 0] + vals[:, 1:-1] @ alpha + beta * vals[:, -1]
        return (
            logj + jnp.log(abs(amp)) + 1j * jnp.where(amp < 0, jnp.pi, 0.0)
        ).reshape(x.shape[:-1])


def _build(instance, order):
    p = instance["params"]
    n = int(instance["n_sites"])
    L = math.isqrt(n)
    if (
        instance["model"] != "tJ"
        or instance["lattice"] != "square"
        or L * L != n
        or L < 3
        or instance.get("boundary", "P") != "P"
        or not p.get("nn_term")
        or p.get("t", 1) != 1
        or p.get("t2")
        or p.get("t3")
        or not 0 < p["N_up"] <= n // 2
    ):
        raise ValueError("Expected balanced NN t-J on a periodic LxL square, L>=3")
    spec = fermion_spec_v1(instance)
    nn = np.asarray(spec["nn"])
    bonds = np.array([(i, j) for i in range(n) for j in nn[i] if i < j], np.int32)
    rel = np.asarray(spec["rel_idx"])
    xy = np.indices((L, L)).reshape(2, -1).T
    keys = [tuple(sorted(k)) for k in np.minimum(xy, L - xy)]
    shells = sorted(set(keys[1:]))
    index = np.array([-1] + [shells.index(k) for k in keys[1:]])
    return TJLanczos(
        FrozenDict(
            n_sites=n,
            n_f=spec["n_f"],
            rel_idx=spec["rel_idx"],
            neg=tuple(rel[0]),
            f_init=tuple(row[0] for row in spec["F0_phys"]),
            bonds=tuple(map(tuple, bonds.T)),
            half_j=0.5 * float(p["J"]),
            shell=tuple(map(tuple, index[rel])),
            shells=len(shells),
        ),
        order,
    )


def build_base(instance):
    return _build(instance, 0)


def build_one_ls(instance):
    return _build(instance, 1)


def build_two_ls(instance):
    return _build(instance, 2)
