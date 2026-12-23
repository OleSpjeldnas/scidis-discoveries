"""Periodic closed-shell Gamma electron gas with RPA-initialized Jastrow and backflow.
Derived from wave1_sweep/model_rs.py. Coordinates are in bohr.
"""
from functools import lru_cache
import itertools
import math
import numpy as np
import jax.numpy as jnp
import flax.linen as nn


@lru_cache(None)
def basis(size, dim):
    norm = lambda a: sum(x * x for x in a)
    grid = sorted(itertools.product(range(-5, 6), repeat=dim), key=norm)
    occ = grid[:size]
    ef = norm(occ[-1])
    if ef == norm(grid[len(occ)]):
        raise ValueError("Need closed shells")
    ev = sorted(set(map(norm, grid[len(occ) :])))[1]
    virt = [v for v in grid if ef < norm(v) <= ev]
    stars = sorted(set(map(norm, grid)))[1:9]
    g = [x for x in grid if norm(x) in stars and x > (0,) * dim]
    labels = [stars.index(norm(x)) for x in g]
    direct, exchange = [], []
    for i, h in enumerate(occ):
        for a, p in enumerate(virt):
            q = tuple(x - y for x, y in zip(p, h))
            if q < (0,) * dim:
                continue
            for j, k in enumerate(occ):
                r = tuple(x - y for x, y in zip(k, q))
                if r not in virt:
                    continue
                b = virt.index(r)
                gap = norm(p) + norm(r) - norm(h) - norm(k)
                if gap > 8:
                    continue
                pair = tuple(sorted([(norm(h), norm(p)), (norm(k), norm(r))]))
                com = norm(tuple(x + y for x, y in zip(h, k)))
                key = (pair, com, norm(q))
                direct.append((key, (i, a, j, b)))
                if norm(q) < norm(tuple(x - y for x, y in zip(p, k))):
                    exchange.append((key, (i, a, j, b)))

    def pack(processes):
        keys = sorted(set(key for key, _ in processes))
        groups = np.array([keys.index(key) for key, _ in processes], np.int32)
        idx = np.array([row for _, row in processes], np.int32).reshape(-1, 4).T
        return idx, groups, np.sqrt(np.bincount(groups))

    return np.array(occ), np.array(virt), np.array(g), np.array(labels), pack(direct), pack(exchange)


def pair_fields(r_tilde, p, k_tilde, d, rs, spins):
    n = r_tilde.shape[1]
    opp = (spins == 2) & ((np.arange(n)[:, None] < n // 2) != (np.arange(n) < n // 2))
    phase = (r_tilde[:, :, None] - r_tilde[:, None, :]) * k_tilde
    v = jnp.sin(phase) / k_tilde
    s = jnp.sum((2.0 * jnp.sin(phase / 2.0) / k_tilde) ** 2, -1)
    u = 1.0 / (1.0 + s / (1.1 ** 2))

    def field(weights):
        return jnp.sum(weights[..., None] * v, axis=2)

    a, b, c = p["bf"][:, opp.astype(int)]
    shift = field(u * (a + u * (b + u * c)))
    f = field(u ** 2)
    t = field((u ** 2) * opp)
    gram = jnp.stack([jnp.sum(h, (1, 2)) for h in (f * f, f * t, t * t, shift * shift)])
    strength = p["transport"][opp.astype(int)] * (u ** 2)
    shift = shift + jnp.sum(strength[..., None] * (f[:, :, None] - f[:, None, :]), axis=2)

    # Off-diagonal distances for exact Kato cusp in physical bohr (r_phys = rs * r_tilde)
    i, j = np.triu_indices(n, 1)
    sp = opp[i, j].astype(int)
    br = 1.1
    s_u = s[:, i, j]
    cusp = 1.0 / (d + 1.0 - 2.0 * sp)
    y = s_u / (br * br + s_u)
    a0, a1, a2 = p["poly"][:, sp]
    amp = math.sqrt(2 * rs) / 0.956 if d == 2 else math.sqrt(3 * rs) / 3
    core = (amp / (4 * rs * cusp)) ** (2 / 3 if d == 2 else 0.5)
    short = (-amp * (s_u + core**2)**(-0.25 if d == 2 else -0.5)
             - cusp * rs * core * jnp.exp(-jnp.sqrt(s_u) / core)
             + y * (a0 + y * (a1 + y * a2)))
    return r_tilde + shift, jnp.sum(short + p["offset"], 1) + p["gram"] @ gram


def response(R, packed, weights, same):
    (i, a, j, b), group, mult = packed
    if not len(group):
        return 0.0
    if same:
        terms = R[:, :, i, a] * R[:, :, j, b] - R[:, :, i, b] * R[:, :, j, a]
        values = jnp.sum(terms, axis=1)
    else:
        values = R[:, 0, i, a] * R[:, 1, j, b]
    return jnp.real(values) @ (weights / mult)[group]


class ContinuumRS(nn.Module):
    n: int
    dim: int = 2
    rs: float = 1.0
    spins: int = 2

    @nn.compact
    def __call__(self, x):
        n, d, rs = self.n, self.dim, float(self.rs)
        vol_tilde = n * (np.pi if d == 2 else 4.0 * np.pi / 3.0)
        k_tilde = 2.0 * np.pi / (vol_tilde ** (1.0 / d))
        occ, virt, g, labels, ud, ss = basis(n // self.spins, d)

        def param(name, shape, val=0.0):
            return self.param(name, lambda key, size: jnp.full(size, val, jnp.float64), shape)

        p = {key: param(key, shape) for key, shape in
             [("bf", (3, 2)), ("poly", (3, 2)), ("gram", (4,)), ("transport", (2,))]}
        # Constant log normalization per pair, reducing FD cancellation.
        p["offset"] = param("offset", ())
        r_tilde = x.reshape(x.shape[0], n, d) / rs
        z_tilde, jastrow = pair_fields(r_tilde, p, k_tilde, d, rs, self.spins)

        rho = jnp.exp(1j * (r_tilde @ (k_tilde * g.T))).reshape(x.shape[0], self.spins, n // self.spins, len(g)).sum(2)
        w = param("shell", (2, 8))[:, labels] / n
        jastrow += jnp.sum(rho.real**2 + rho.imag**2, 1) @ w[0]
        if self.spins == 2:
            jastrow += 2 * jnp.real(rho[:, 0] * jnp.conj(rho[:, 1])) @ w[1]

        z_tilde = z_tilde.reshape(x.shape[0], self.spins, n // self.spins, d)
        M = jnp.exp(1j * (z_tilde @ (k_tilde * occ.T)))
        sign, log = jnp.linalg.slogdet(M)
        # Conjugate pairs each supply a constant factor i up to a real sign.
        signed = jnp.real((sign[:, 0] * sign[:, 1] if self.spins == 2 else sign[:, 0]) * (1j ** ((len(occ)//2)*self.spins)))
        V = jnp.exp(1j * (z_tilde @ (k_tilde * virt.T)))
        R = jnp.linalg.solve(M, V)
        corr = 1.0 + response(R, ss, param("exchange", ss[2].shape), True)
        if self.spins == 2:
            corr += response(R, ud, param("direct", ud[2].shape), False)
        signed *= corr
        return (log.sum(1) + jastrow + jnp.log(jnp.abs(signed))
                + 1j * jnp.where(signed < 0, np.pi, 0.0))


def build(inst):
    p = inst["params"]
    dim = {"HEG2D": 2, "HEG3D": 3}[inst["model"]]
    if (inst["lattice"] != {2: "square", 3: "sc"}[dim] or p["N_dn"] not in (0, p["N_up"])
            or p.get("twist", "Gamma") != "Gamma" or inst["boundary"] != "P"):
        raise ValueError("Requires fully polarized or balanced periodic square or simple cubic Gamma")
    return ContinuumRS(p["N_up"] + p["N_dn"], dim, float(p["rs"]), 2 if p["N_dn"] else 1)
