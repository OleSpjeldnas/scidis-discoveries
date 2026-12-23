"""Slater-Jastrow-backflow + 2p2h state for large closed-shell Gamma electron gases (2D square, 3D sc).

Coordinates are r/rs. Relative to wave1_sweep/model_rs.py:
  * reciprocal Jastrow stars reach a fixed physical cutoff (KCUT kF) instead of a fixed count of 8, and
    `initial` sets them from the RPA (Gaskell) dispersion minus the Fourier transform of the short-range part;
  * backflow has the same reciprocal stars (long-range, collective) next to the real-space channels;
  * orbitals carry momentum-dependent amplitudes and angular/p-wave backflow (from astra_3dfnet), in physical k.
Kato cusps are exact in bohr, only primitives with symbolic-batch vjp_order=2 rules are used.
"""
from functools import lru_cache
import itertools
import numpy as np
import jax
import jax.numpy as jnp
import flax.linen as nn

KCUT = {2: 2.4, 3: 1.9}          # Jastrow/backflow stars up to KCUT * kF
VIRT = {2: (2, 8), 3: (1, 4)}    # virtual shells and largest integer kinetic gap of the double replacements
W2 = 1.1 ** 2


def norm(a):
    return sum(x * x for x in a)


def kunit(n, d):
    return 2 * np.pi / (n * (np.pi if d == 2 else 4 * np.pi / 3)) ** (1 / d)


@lru_cache(None)
def basis(n, dim):
    grid = sorted(itertools.product(range(-7, 8), repeat=dim), key=norm)
    occ = grid[:n // 2]
    ef = norm(occ[-1])
    if ef == norm(grid[len(occ)]):
        raise ValueError("Need closed shells")
    nv, gmax = VIRT[dim]
    ev = sorted({norm(v) for v in grid[len(occ):]})[nv - 1]
    virt = [v for v in grid if ef < norm(v) <= ev]
    kf = np.sqrt(2) if dim == 2 else (9 * np.pi / 4) ** (1 / 3)
    nmax = (KCUT[dim] * kf / kunit(n, dim)) ** 2
    stars = [s for s in sorted({norm(v) for v in grid}) if 0 < s <= min(nmax, 49)]
    g = [v for v in grid if norm(v) in stars and v > (0,) * dim]
    labels = [stars.index(norm(v)) for v in g]
    direct, exchange = [], []
    vi = {v: a for a, v in enumerate(virt)}
    for (i, h), (a, p) in itertools.product(enumerate(occ), enumerate(virt)):
        q = tuple(x - y for x, y in zip(p, h))
        if q < (0,) * dim:
            continue
        for j, k in enumerate(occ):
            r = tuple(x - y for x, y in zip(k, q))
            if r not in vi or norm(p) + norm(r) - norm(h) - norm(k) > gmax:
                continue
            pair = tuple(sorted([(norm(h), norm(p)), (norm(k), norm(r))]))
            key = (pair, norm(tuple(x + y for x, y in zip(h, k))), norm(q))
            direct.append((key, (i, a, j, vi[r])))
            if norm(q) < norm(tuple(x - y for x, y in zip(p, k))):
                exchange.append((key, (i, a, j, vi[r])))

    def pack(processes):
        keys = sorted({key for key, _ in processes})
        groups = np.array([keys.index(key) for key, _ in processes], np.int32)
        idx = np.array([row for _, row in processes], np.int32).reshape(-1, 4).T
        return idx, groups, np.sqrt(np.bincount(groups, minlength=len(keys)))

    return np.array(occ), np.array(virt), np.array(g), np.array(labels), pack(direct), pack(exchange)


def short_range(s, sp, p, d, rs):
    """Pair term: slope -cusp in bohr at contact, then a cubic in s/(b^2+s)."""
    b = p["range"][sp]
    y = s / (b * b + s)
    a0, a1, a2 = p["poly"][:, sp]
    return -rs / (d + 1 - 2 * sp) * b * b / (b + jnp.sqrt(s)) + y * (a0 + y * (a1 + y * a2))


def pair_fields(r, p, k, d, rs):
    n = r.shape[1]
    opp = (np.arange(n)[:, None] < n // 2) != (np.arange(n) < n // 2)
    oi = opp.astype(int)
    phase = (r[:, :, None] - r[:, None, :]) * k
    v = jnp.sin(phase) / k
    chord = (2 * jnp.sin(phase / 2) / k) ** 2
    s = jnp.sum(chord, -1)
    u = 1 / (1 + s / W2)

    def field(w):
        return jnp.sum(w[..., None] * v, axis=2)

    def radial(name):
        a, b, c = p[name][:, oi]
        return u * (a + u * (b + u * c))
    shift = field(radial("bf"))
    f, t = field(u ** 2), field(u ** 2 * opp)
    h, z = field(u ** 3), field(u ** 3 * opp)
    gram = [f * f, f * t, t * t, shift * shift, f * h, f * z, t * h, t * z, h * h, h * z, z * z]
    gram = jnp.stack([jnp.sum(q, (1, 2)) for q in gram], -1)
    w = p["transport"][oi] * u ** 2
    shift = shift + jnp.sum(w[..., None] * (f[:, :, None] - f[:, None, :]), axis=2)
    traceless = chord - s[..., None] / d
    shift = shift + jnp.sum(radial("angular")[..., None] * traceless * v, axis=2)
    # |r| r changes the l = 1 opposite-spin behaviour only; self pairs are masked before the root.
    distance = jnp.sqrt(s + np.eye(n))
    shift = shift + field(opp * distance * u ** 3 * (p["pwave"][0] + p["pwave"][1] * u ** 2))
    amp = jnp.sum(radial("axial")[..., None] * traceless, axis=2)
    amp = amp + jnp.sum(radial("scalar") * (1 - np.eye(n)), axis=2)[..., None]
    amp = amp + p["force2"][0] * f * f + p["force2"][1] * f * t + p["force2"][2] * t * t
    i, j = np.triu_indices(n, 1)
    return shift, amp, jnp.sum(short_range(s[:, i, j], oi[i, j], p, d, rs), 1) + gram @ p["gram"]


def response(R, packed, weights, same):
    (i, a, j, b), group, mult = packed
    if same:
        values = jnp.sum(R[:, :, i, a] * R[:, :, j, b] - R[:, :, i, b] * R[:, :, j, a], axis=1)
    else:
        values = R[:, 0, i, a] * R[:, 1, j, b]
    return jnp.real(values) @ (weights / mult)[group]


def shapes(n, d):
    _, _, _, labels, ud, ss = basis(n, d)
    ns = int(labels.max()) + 1
    return dict(bf=(3, 2), poly=(3, 2), gram=(11,), transport=(2,), angular=(3, 2), pwave=(2,), axial=(3, 2),
                scalar=(3, 2), force2=(3,), range=(2,), shell=(2, ns), flow=(2, ns),
                direct=ud[2].shape, exchange=ss[2].shape)


class LargeN(nn.Module):
    n: int
    dim: int
    rs: float

    @nn.compact
    def __call__(self, x):
        n, d, rs = self.n, self.dim, self.rs
        k = kunit(n, d)
        occ, virt, g, labels, ud, ss = basis(n, d)
        p = {name: self.param(name, lambda _, size, val: jnp.full(size, val, jnp.float64), size,
                              1.1 if name == "range" else 0.0) for name, size in shapes(n, d).items()}
        r = x.reshape(x.shape[0], n, d) / rs
        shift, amp, jastrow = pair_fields(r, p, k, d, rs)

        q = k * g
        wave = jnp.exp(1j * (r @ q.T)).reshape(x.shape[0], 2, n // 2, len(g))
        rho = wave.sum(2)
        up, dn = rho[:, 0], rho[:, 1]
        w = p["shell"][:, labels] / n
        jastrow = jastrow + (up.real ** 2 + up.imag ** 2 + dn.real ** 2 + dn.imag ** 2) @ w[0]
        jastrow = jastrow + 2 * jnp.real(up * jnp.conj(dn)) @ w[1]
        # Collective backflow: gradient of the density-density form, per star and spin channel.
        c = p["flow"][:, labels] / n
        source = jnp.stack([up * c[0] + dn * c[1], dn * c[0] + up * c[1]], 1)[:, :, None]
        collective = jnp.imag(wave * jnp.conj(source)) @ (q / np.linalg.norm(q, axis=1, keepdims=True))

        z = (r + shift).reshape(x.shape[0], 2, n // 2, d) + collective
        amp = amp.reshape(x.shape[0], 2, n // 2, d)

        def orbitals(m):
            return jnp.exp(1j * (z @ (k * m.T))) * (1 + amp @ ((k * m.T) ** 2))
        M = orbitals(occ)
        sign, log = jnp.linalg.slogdet(M)
        signed = jnp.real(sign[:, 0] * sign[:, 1])       # closed shells: constant phases cancel between spins
        R = jnp.linalg.solve(M, orbitals(virt))
        corr = 1 + response(R, ud, p["direct"], False) + response(R, ss, p["exchange"], True)
        signed = signed * corr
        return (log.sum(1) + jastrow + jnp.log(jnp.abs(signed))
                + 1j * jnp.where(signed < 0, np.pi, 0.0))


def rpa_target(n, d, rs):
    """Gaskell coefficient of |rho_q|^2/n per star direction, from the closed-shell free structure factor."""
    occ, _, g, _, _, _ = basis(n, d)
    q = kunit(n, d) * np.linalg.norm(g, axis=1)
    filled = set(map(tuple, occ))
    s0 = np.array([sum(tuple(o + v) not in filled for o in occ) for v in g]) / len(occ)
    # 2 m v_q density / q^2 with density in units of rs: 2D 4 rs/q^3, 3D 6 rs/q^4 (times 2 in S^-2).
    ratio = 8 * rs / q ** 3 if d == 2 else 12 * rs / q ** 4
    return -0.5 * (np.sqrt(s0 ** -2.0 + ratio) - 1 / s0)


def short_transform(p, n, d, rs):
    """n * Fourier coefficients of the short-range pair term at every g, for equal and opposite spins."""
    k, _, g = kunit(n, d), None, basis(n, d)[2]
    m = {2: 512, 3: 128}[d]
    t = (2 * np.sin(np.pi * np.arange(m) / m) / k) ** 2
    s = sum(np.meshgrid(*[t] * d, indexing="ij"))
    return np.stack([n * np.fft.fftn(np.asarray(short_range(jnp.asarray(s), sp, p, d, rs)),
                                     norm="forward").real[tuple(g.T)] for sp in (0, 1)])


def initial(n, d, rs, donor=None):
    """RPA start. donor: intensive real-space parameters of a smaller fitted cell, optional."""
    p = {name: np.full(size, 1.1 if name == "range" else 0.0) for name, size in shapes(n, d).items()}
    for name, value in (donor or {}).items():
        assert p[name].shape == np.shape(value), name
        p[name] = np.array(value, float)
    labels = basis(n, d)[3]
    rest = rpa_target(n, d, rs) - short_transform(p, n, d, rs)
    p["shell"] = np.array([[row[labels == i].mean() for i in range(labels.max() + 1)] for row in rest])
    return {"params": {name: jnp.asarray(value) for name, value in p.items()}}


def build(inst):
    p = inst["params"]
    dim = {"HEG2D": 2, "HEG3D": 3}[inst["model"]]
    if (inst["lattice"] != {2: "square", 3: "sc"}[dim] or p["N_up"] != p["N_dn"]
            or p.get("twist", "Gamma") != "Gamma" or inst["boundary"] != "P"):
        raise ValueError("Requires unpolarized periodic square or simple cubic Gamma")
    return LargeN(2 * p["N_up"], dim, float(p["rs"]))
