"""Wave 7 three-position spin-corrected stripe. Periodic 12 x 12 Hubbard, 63+63 at U/t=8.

Standalone Flax evaluation in fp64. The reference pairing matrix lives in
the frozen anchor. No training modules, paths or eigensolvers are needed.
"""

import flax.linen as nn
import jax
import jax.numpy as jnp
import jax.scipy.linalg as jl
import numpy as np
from jax.flatten_util import ravel_pytree

CHUNK = 256


def geometry():
    size = np.array([12, 12])
    xy = np.indices(size).reshape(2, -1).T
    around = (xy[:, None] + np.array([[1, 0], [-1, 0], [0, 1], [0, -1]])) % size
    delta = np.abs(xy[:, None] - xy)
    a, b = np.minimum(delta, size - delta).transpose(2, 0, 1)
    # The onsite entry goes last. Keep the two axes distinct.
    shell = (7 * a + b - 1) % 49
    x, y = xy.T
    af = (-1.0) ** (x + y)
    charge = np.cos(np.pi * np.arange(4)[:, None] * y / 6)
    z = np.vstack([charge, af * charge])
    # A unit translation along x negates the staggered fields, transposing F.
    # Both mirrors fix the chosen cosine origin.
    parity = np.repeat([1, -1], 4)[:, None, None]
    modulation = 0.5 * (z[:, :, None] + parity * z[:, None, :])
    return around @ [12, 1], shell.astype(np.int32), modulation


def filters():
    xy = np.indices((12, 12)).reshape(2, -1).T
    k = xy * (2 * np.pi / np.array([12, 12]))
    e = -2 * np.cos(k).sum(1)
    e -= np.sort(e)[62]
    cos = np.cos((xy[:, None] - xy) @ k.T) / 144
    return [np.eye(144), np.eye(144)], [
        cos @ np.exp(-0.3 * np.maximum(0, v)) for v in (e, -e)
    ]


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


def fields(p, x, swap, reference):
    neighbors, shells, modulation = geometry()
    nn1 = jnp.asarray(neighbors, jnp.int32)
    vn = jnp.pad(p["v_nn_shell"], (0, 1))[shells]
    vs = jnp.pad(p["v_ss_shell"], (0, 1))[shells]
    g, dh = p["g_gutzwiller"][0], p["g_dh"]
    gate, layers = p["gate"], (p["second"], p["third"])
    ids = jnp.arange(144)
    spin = jnp.arange(2)[:, None, None]

    def single(row):
        y = row.reshape(2, 144)
        pos = jax.vmap(lambda a: jnp.nonzero(a, size=63)[0])(y)
        if swap >= 0:
            pos = pos.at[swap, :2].set(pos[swap, 1::-1])
        q, m = y.sum(0) - 0.875, y[0] - y[1]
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
        orbitals = jax.nn.one_hot(pos, 144, dtype=jnp.float64)
        first = orbitals.at[spin, jnp.arange(63)[None, :, None], j].add(w)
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
            # Gather the four incoming edges instead of multiplying by a
            # dense 144 x 144 matrix. Opposite direction d has index d ^ 1.
            origin = neighbors
            back = np.arange(4) ^ 1
            incoming = weight[:, origin, back]
            bank = bank + (bank[:, :, origin] * incoming[:, None]).sum(-1)
        return bank, logj

    banks, logs = jax.vmap(single)(x)
    f = reference + jnp.sum(p["f_r"][:, shells] * jnp.asarray(modulation), axis=0)
    return banks, f, logs


def branch(l, r, dl, dr, f, df, tables, weights, c, density, mag, doub, hol):
    # M=LFR^T. Reuse the unfiltered contractions for all three determinant
    # derivatives. This also avoids dividing by the signed sum of branches.
    lf = l @ f
    m = lf @ r.T
    lu, piv = jl.lu_factor(m)
    det = jnp.prod(jnp.diag(lu)) * jnp.where(
        (piv != jnp.arange(63)).sum() % 2, -1.0, 1.0
    )
    inv = jl.lu_solve((lu, piv), jnp.eye(63, dtype=m.dtype))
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


class Projected(nn.Module):
    @nn.compact
    def __call__(self, x, swap=-1):
        anchor = self.get_variable("anchor", "stack")
        intercept = self.get_variable("anchor", "intercept")
        d = self.param("orbital", nn.initializers.zeros, (677,), jnp.float64)
        alpha = self.param("response", nn.initializers.zeros, (2, 10, 49), jnp.float64)
        c = intercept
        weights = alpha[:, :, geometry()[1]]
        rows = x.astype(jnp.int32).reshape(-1, 288)
        n = rows.shape[0]

        def evaluate(block):
            return self._block(block, swap, anchor, d, weights, c)

        def chunked():
            # Repeat a valid configuration for the padded tail. A single
            # 256-row contraction needs 2.32 GiB of CPU XLA scratch, so
            # process the two halves sequentially within each scan step.
            def step(carry, i):
                indices = jnp.minimum(i * CHUNK + jnp.arange(CHUNK), n - 1)
                halves = rows[indices].reshape(2, CHUNK // 2, 288)
                return carry, jax.lax.map(evaluate, halves)

            count = (n + CHUNK - 1) // CHUNK
            _, blocks = jax.lax.scan(step, None, jnp.arange(count))
            return blocks.reshape(-1)[jnp.arange(n)]

        if isinstance(n, int):
            z = evaluate(rows) if n <= CHUNK else chunked()
        else:
            # Leave the decision to specialization of the exported batch.
            z = jax.lax.cond(jnp.asarray(n) <= CHUNK, lambda: evaluate(rows), chunked)
        return z.reshape(x.shape[:-1])

    def _block(self, rows, swap, anchor, d, weights, c):
        _, unpack = ravel_pytree(anchor)
        primal, tangent = jax.jvp(
            lambda p: fields(p, rows, swap, self.get_variable("anchor", "reference")),
            (anchor,),
            (unpack(d),),
        )
        banks, f, lj = primal
        db, df, dj = tangent
        g, b = map(jnp.asarray, filters()[1])
        # Translate the pair field, keeping the electron indices fixed. This
        # includes the Fock permutation sign without sorting across a seam.
        shift = np.roll(np.arange(144).reshape(12, 12), -1, axis=1).ravel()
        shift2 = shift[shift]
        ax, ay = np.indices((12, 12)).reshape(2, 144)
        frame = (-1.)**(ax+ay) * np.cos(np.pi*(ay+.5)/6)
        axes = jnp.asarray(np.stack([frame, frame[shift]]))
        kappa = self.get_variable("anchor", "spin_power")

        def phases(q):
            return (q, q[shift[:, None], shift[None, :]], q[shift2[:, None], shift2[None, :]])
        bf = b @ f
        tables = tuple(zip(phases(f), phases(df), phases(bf), phases(f @ b.T), phases(bf @ b.T)))

        def signed(bank, vel, j, row):
            m, n = row.reshape(2, 144)
            density, mag, doub, hol = m + n - 0.875, m - n, m * n, (1 - m) * (1 - n)
            l, r = bank
            p, q = bank @ g
            def term(table):
                f0, df0, bf0, fbt0, bfb0 = table
                forward = [(l, r, f0, f0, f0), (p, q, bf0, fbt0, bfb0)]
                reverse = [(r, l, f0, f0, f0), (q, p, bf0, fbt0, bfb0)]
                return branch(
                    l, r, vel[0], vel[1], f0, df0, forward, weights, c + j, density, mag, doub, hol
                ) + branch(
                    r, l, vel[1], vel[0], f0, df0, reverse, weights, c + j, density, -mag, doub, hol
                )

            a0, a1, a2 = map(term, tables)
            j0, j1 = jnp.exp(kappa * (axes @ mag)**2)
            return j0 * (a0 + a1) + j1 * (a1 + a2)

        amp = jax.vmap(signed)(banks, db, dj, rows)
        z = (
            lj
            + jnp.log(jnp.maximum(abs(amp), 1e-90))
            + 1j * jnp.where(amp < 0, jnp.pi, 0.0)
        )
        return z


def build(instance):
    if (
        instance["instance_id"] != "Hubbard/square_144_P_63_8"
        or instance["model"] != "Hubbard"
        or instance["lattice"] != "square"
        or instance["params"] != {"Nf": 63, "U": 8}
        or instance["n_sites"] != 144
        or instance["boundary"] != "P"
    ):
        raise ValueError("Expected the periodic 12x12 Hubbard 63+63 instance at U/t=8")
    return Projected()
