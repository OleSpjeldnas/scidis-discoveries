"""Projected singlet backflow with signed, filtered spin response.

Adapted from the Wave 5 hub25_u4 closed-shell implementation. The physical
sector is exactly 25 down, 25 up, 14 holes on the square torus.
"""
import flax.linen as nn
import jax
import jax.numpy as jnp
import jax.scipy.linalg as jl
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
TIMES = (0.0, 0.55)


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


def banks(p, x, swap=-1):
    p = jax.tree.map(jnp.asarray, p)
    shell, nn1 = jnp.asarray(SHELL), jnp.asarray(NN)

    def field(k):
        return jnp.pad(p[k], (0, 1))[shell]

    vn, vs = field("v_nn_shell"), field("v_ss_shell")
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
        logj = 0.5 * (q @ density + m @ mag)
        i = pos[:, :, None]
        j = nn1[pos]
        sign = 1 - 2 * spin
        delta = (
            density[j]
            - density[i]
            + sign * (mag[j] - mag[i])
            - vn[i, j]
            - vs[i, j]
        )
        # Environment excludes the two endpoints on this bond.
        charge, moment = q[nn1].sum(-1), m[nn1].sum(-1)
        c = gate
        tau = (
            c[..., 0]
            + c[..., 1] * (charge[i] - q[j])
            + c[..., 2] * (charge[j] - q[i])
            + sign * (c[..., 3] * (moment[i] - m[j]) + c[..., 4] * (moment[j] - m[i]))
        )
        w = (1 - y[0, j] - y[1, j]) * tau * jnp.exp(delta)
        orbitals = jax.nn.one_hot(pos, 64, dtype=jnp.float64)
        first = orbitals.at[spin, jnp.arange(25)[None, :, None], j].add(w)
        # Residual propagation on all sites, including vacant intermediates.
        # The field transports the quadratic fields only.
        # Blocks that do not describe physical hops are learned messages.
        r, t = ids[:, None], nn1
        site = 2 * y + y[::-1]
        potential = density + sign[:, 0] * mag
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


def branch(l, r, f, tables, weights, c, density, mag, near, hol):
    # One determinant and inverse serve both filters.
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
            + h[5] * (near[:, None] + near)
            + h[6] * (hol[:, None] + hol)
            + h[7] * (mag[:, None] - mag)
            + h[8] * (near[:, None] * hol + hol[:, None] * near)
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
        # Fit the nonlinear anchor directly, also in the second SR stage.
        p = self.param("stack", lambda key: initial_stack())
        mean = self.variable("anchor", "mean", lambda: jnp.zeros((len(TIMES), 10, 15)))
        alpha = self.param("response", nn.initializers.zeros, (len(TIMES), 10, 15), jnp.float64)
        c = 1.0 - jnp.sum(alpha * mean.value)
        weights = jnp.asarray(alpha)[:, :, jnp.asarray(SHELL)]
        raw = x.reshape(-1, 128)
        rows = raw.astype(jnp.int32)
        left, right, f, lj = banks(p, rows, swap)
        tables = [(None, f, f, f)]
        for g, b in filters()[1:]:
            b = jnp.asarray(b)
            bf = b @ f
            tables.append((g, bf, f @ b.T, bf @ b.T))

        def signed(l, r, row):
            m, n = row.reshape(2, 64)
            density, mag, hol = m + n - 0.78125, m - n, 1 - m - n
            near = hol[jnp.asarray(NN)].sum(-1) - 0.875
            ls = []
            for g, bf, fbt, bfb in tables:
                p, q = (l, r) if g is None else (l @ g, r @ g)
                ls.append((p, q, bf, fbt, bfb))
            return branch(
                l, r, f, ls, weights, c, density, mag, near, hol
            )

        amp = jax.vmap(signed)(left, right, rows)
        z = (
            lj
            + jnp.log(jnp.maximum(abs(amp), 1e-90))
            + 1j * jnp.where(amp < 0, jnp.pi, 0.0)
        )
        # The operator and sampler both preserve the sector. Explicitly
        # project off-sector queries too, including non-binary inputs.
        y = rows.reshape(-1, 2, 64)
        legal = (jnp.all((raw == 0) | (raw == 1), axis=-1)
                 & jnp.all(y.sum(2) == 25, axis=-1)
                 & jnp.all(y.sum(1) <= 1, axis=-1))
        return jnp.where(legal, z, -jnp.inf + 0j).reshape(x.shape[:-1])


def initial_stack():
    p = dict(f_r=seed(), gate=np.array([0.085, 0., 0., 0., 0.]),
             v_nn_shell=np.zeros(14), v_ss_shell=np.zeros(14),
             second=np.zeros((3, 3, 5)), third=np.zeros((3, 3, 5)))
    p["second"][:, :, 0] = [[0.02, 0.01, 0.01], [0.01, 0., 0.], [0.012, 0.003, 0.]]
    p["third"][:, :, 0] = [[0.008, -0.004, 0.], [0.01, 0., 0.], [0.012, 0.002, 0.]]
    return jax.tree.map(jnp.asarray, p)


def build(instance):
    if (instance["instance_id"] != "tJ/square_64_P_h14_J0.2"
            or instance["model"] != "tJ" or instance["lattice"] != "square"
            or instance["n_sites"] != 64 or instance["boundary"] != "P"
            or instance["params"] != dict(N_up=25, N_dn=25, t=1, J=0.2, nn_term=True)):
        raise ValueError("Expected 8x8 periodic t-J, 25+25, J=0.2 incl. density term")
    return Closed()
