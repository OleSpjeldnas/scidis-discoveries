"""Continuum open H10. Standalone FP64 QMBL adapter, jax:model.py:build."""

import itertools
import jax

import jax.numpy as jnp
import numpy as np


def _det5(matrix):
    # Polynomial Laplace expansion, including at singular component matrices.
    # No host LAPACK calls in the portable second-order export.
    pairs = list(itertools.combinations(range(5), 2))
    lo, hi = np.asarray(pairs).T
    terms = [
        (
            pairs.index(p[:2]),
            p[2],
            pairs.index(p[3:]),
            (-1) ** sum(p[i] > p[j] for i, j in pairs),
        )
        for p in itertools.permutations(range(5))
        if p[:2] in pairs and p[3:] in pairs
    ]
    left, mid, right, sign = np.asarray(terms).T

    def minors(x, y):
        return x[..., lo] * y[..., hi] - x[..., hi] * y[..., lo]

    a, b, c, d, e = jnp.moveaxis(matrix, -2, 0)
    return (
        minors(a, b)[..., left] * c[..., mid] * minors(d, e)[..., right] * sign
    ).sum(-1)


def build(instance):
    spacing = instance["params"]["R"]
    if (
        spacing not in (2.8, 3.2, 3.6)
        or instance["instance_id"] != f"Hchain/chain_10_O_R{spacing:g}_none"
        or instance["params"] != dict(R=spacing, basis="none", N_up=5, N_dn=5)
    ):
        raise ValueError("expected stretched continuum H10, 5+5 electrons")
    i, j = np.triu_indices(10, 1)
    same = i // 5 == j // 5
    edge = np.eye(10)[i] - np.eye(10)[j]
    pool = np.concatenate(
        [abs(edge) * same[:, None], abs(edge) * (~same)[:, None]], axis=1
    )
    neighbor = (abs(edge) @ abs(edge).T > 0) & ~np.eye(45, dtype=bool)
    nuclei = spacing * np.arange(10)

    def distances(r):
        z = r[..., 2:3] - nuclei
        return z * z + (r[..., :2] ** 2).sum(-1, keepdims=True), z

    def apply(p, x):
        r = x.reshape((-1, 10, 3))
        d2, _ = distances(r)
        dr = r[:, i] - r[:, j]
        rr = (dr * dr).sum(-1)
        t = jnp.sqrt(rr)
        # Physical, spin-independent cusp. With the soft atomic radial
        # below, the on-site factor reconstructs exp(-d) at initialization.
        jas = (jnp.sqrt(d2 + 0.16) - jnp.sqrt(d2)).sum((1, 2))
        b = 0.25 + p["range"][0] ** 2
        jas -= (0.5 / (b * (1 + b * t))).sum(1)

        # H4 v3 isolated-contact contraction. Competing endpoint shifts
        # vanish quartically. The unlike dipole needs +1/4, not +1/2.
        def inverse(y):
            return 1 / jnp.where(y == 0, 1e-80, y)

        near = inverse(d2).sum(-1)
        other = near[:, i] + near[:, j] + inverse(rr) @ neighbor.astype(float)
        shift = (~same) * t / (1 + 12 * t) ** 4 / (1 + 0.2 * rr * other) ** 2
        r = r - 0.125 * (edge.T @ (dr * shift[..., None]))
        d2, z = distances(r)
        s = jnp.sqrt(d2 + 0.16)
        # Smooth charge to the left of each cut minus the nuclear charge.
        # Separated holes and doublons pay on every intervening bond.
        cuts = spacing * (np.arange(9) + 0.5)
        excess = 0.5 * jnp.tanh((cuts - r[..., 2:3]) * 0.95).sum(1) + np.arange(
            4, -5, -1
        )
        penalty = p["charge"] ** 2
        jas -= (excess**2 * jnp.concatenate([penalty, penalty[3::-1]])).sum(-1)
        f = jnp.exp(0.4 - s)
        dr = r[:, i] - r[:, j]
        rr = (dr * dr).sum(-1)
        a = 0.25 + p["range"][1] ** 2
        jas += (0.25 * same / (a * (1 + a * jnp.sqrt(rr)))).sum(1)
        v = 1 / (0.6 + jnp.sqrt(rr + 0.16))
        w = 1 / jnp.sqrt(1 + (r[..., :2] ** 2).sum(-1))
        dot = (r[:, i, :2] * r[:, j, :2]).sum(-1) * w[:, i] * w[:, j]
        three = (f[:, i] * f[:, j]).sum(-1)
        u = (dr[..., 2] * v) ** 2
        pair = jnp.stack(
            (v, v * v, v**4, dot, u, three, w[:, i] + w[:, j], w[:, i] * w[:, j]), -1
        )
        c = p["jastrow"][same.astype(int)]
        jas += (v * (pair * (c[:, :8] + v[..., None] * c[:, 8:])).sum(-1)).sum(1)
        # Fold each mirrored site pair into even and odd features.
        orient = jnp.tanh((r[..., 2:3] - 4.5 * spacing) / spacing)
        base = jnp.stack([f, f * f, f * z / s, jnp.exp(0.65 * (0.4 - s))], -1)
        left = base[:, :, :5]
        right = base[:, :, 9:4:-1] * np.array([1, 1, -1, 1])
        h = jnp.concatenate(
            [
                (left + right).reshape((-1, 10, 20)),
                (left - right).reshape((-1, 10, 20)) * orient,
            ],
            -1,
        )
        for k in range(3):
            q = jnp.tanh(pair @ p[f"q{k}"] + p[f"qb{k}"])
            pair = q if k == 0 else (q + pair) * 0.7071067811865476
            msg = (pool.T @ (pair * v[..., None])).reshape((-1, 2, 10, 16))
            odd = edge.T @ (pair * (dr[..., 2] * v * v)[..., None])
            inp = jnp.concatenate((h, msg[:, 0], msg[:, 1], odd * orient), -1)
            y = jnp.tanh(inp @ p[f"h{k}"] + p[f"hb{k}"])
            h = y if k == 0 else (y + h) * 0.7071067811865476
            if k < 2:
                feedback = h @ p[f"feedback{k}"]
                pair = pair + feedback[:, i] + feedback[:, j]
        jas += (h @ p["one"]).sum(-1)
        # Pull a positive common scale out of every electron row, adding
        # it back in log space. The signed residual stays polynomial.
        log_scale = 0.8 * (0.4 - jax.lax.stop_gradient(s).min(-1, keepdims=True))
        jas += log_scale.sum((1, 2))
        corr = (h @ p["bf"]).reshape((-1, 10, 4, 5, 2))
        corr = jnp.concatenate([corr, corr[:, :, :, ::-1] * np.array([1, -1])], 3)
        corr = corr[..., 0] + corr[..., 1] * (z / s)[:, :, None, :]
        site = (
            jnp.exp(0.4 - s - log_scale)[:, :, None, :]
            + corr * jnp.exp(0.8 * (0.4 - s) - log_scale)[:, :, None, :]
        )
        site = site.swapaxes(1, 2)
        g = p["geminal"]
        g = 0.5 * (g + g.swapaxes(-1, -2))
        g = 0.5 * (g + g[:, ::-1, ::-1])
        matrix = (site[:, :, :5] @ g) @ site[:, :, 5:].swapaxes(-1, -2)
        psi = _det5(matrix) @ p["mix"]
        return jas + jnp.log(jnp.abs(psi)) + 1j * jnp.where(psi < 0, jnp.pi, 0.0)

    return apply
