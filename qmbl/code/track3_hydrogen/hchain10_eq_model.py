"""Continuum open H10. Standalone FP64 QMBL adapter, jax:model.py:build."""

import itertools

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


def radial(x, spacing, xp):
    """Shared smooth Slater basis for the HF projection and learned orbitals."""
    z = x[..., 2:3] - spacing * xp.arange(10)
    rho2 = (x[..., :2] ** 2).sum(-1, keepdims=True)
    d2 = rho2 + z * z
    s = xp.sqrt(d2 + 0.16)
    f = xp.exp(0.4 - s)
    phi = xp.concatenate((f, f * f, f * z / s, xp.exp(0.65 * (0.4 - s))), -1)
    return d2, s, f, phi


def build(instance):
    spacing = instance["params"]["R"]
    if (
        spacing not in (1.2, 1.4, 1.6, 1.8, 2, 2.4, 2.8, 3.2, 3.6)
        or instance["instance_id"] != f"Hchain/chain_10_O_R{spacing:g}_none"
        or instance["params"] != dict(R=spacing, basis="none", N_up=5, N_dn=5)
    ):
        raise ValueError("expected open continuum H10, 5+5 electrons")
    i, j = np.triu_indices(10, 1)
    same = i // 5 == j // 5
    edge = np.eye(10)[i] - np.eye(10)[j]
    pool = np.concatenate(
        [abs(edge) * same[:, None], abs(edge) * (~same)[:, None]], axis=1
    )
    # Orbital columns ordered by their localized HF centres. Nonzero floor
    # retains long-range corrections, while every matrix entry still decays.
    weights = 0.08 + np.exp(
        -0.45 * (np.arange(10)[:, None] - 2 * np.arange(5) - 0.5) ** 2
    )

    def apply(p, x):
        r = x.reshape((-1, 10, 3))
        d2, s, f, phi = radial(r, spacing, jnp)
        d = jnp.sqrt(d2)
        # Subtract the asymptotic constants to avoid a large log offset.
        jas = (0.5 / (1 + 2 * d)).sum((1, 2))
        dr = r[:, i] - r[:, j]
        rr = (dr * dr).sum(-1)
        t = jnp.sqrt(rr)
        b = 0.25 + p["range"][(~same).astype(int)] ** 2
        jas -= ((0.5 - 0.25 * same) / (b * (1 + b * t))).sum(1)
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
        h = phi
        for k in range(3):
            # Symmetric pair features, odd longitudinal messages, separate
            # same/opposite spin channels. Only the cusp uses unsmoothed r_ij.
            q = jnp.tanh(pair @ p[f"q{k}"] + p[f"qb{k}"])
            pair = q if k == 0 else (q + pair) * 0.7071067811865476
            msg = (pool.T @ (pair * v[..., None])).reshape((-1, 2, 10, 16))
            odd = edge.T @ (pair * (dr[..., 2] * v * v)[..., None])
            inp = jnp.concatenate((h, msg[:, 0], msg[:, 1], odd), -1)
            y = jnp.tanh(inp @ p[f"h{k}"] + p[f"hb{k}"])
            h = y if k == 0 else (y + h) * 0.7071067811865476
            if k < 2:
                feedback = h @ p[f"feedback{k}"]
                pair = pair + feedback[:, i] + feedback[:, j]
        jas += (h @ p["one"]).sum(-1)
        # Batch x electron x determinant x orbital.
        rows = (phi @ p["mo"]).reshape((-1, 10, 16, 5))
        rows += (h @ p["bf"]).reshape((-1, 10, 16, 5)) * (f @ weights)[:, :, None, :]
        a = rows.reshape((-1, 2, 5, 16, 5)).swapaxes(2, 3)
        parts = _det5(a)
        psi = (parts[:, 0] * parts[:, 1]) @ p["mix"]
        return jas + jnp.log(jnp.abs(psi)) + 1j * jnp.where(psi < 0, jnp.pi, 0.0)

    return apply
