"""Variable-depth residual orbital backflow on the 8x8 square torus, x64."""
import numpy as np
import sys
from pathlib import Path

import flax.linen as nn
import jax
import jax.numpy as jnp

root = Path(__file__).resolve().parent.parents[1]
sys.path[:0] = [str(root / "wave4_hubbard64"), str(root / "fermion_nqs")]
import hubbard
from models_hubbard_lanczos_v3 import _dh


class Response(nn.Module):
    spec: dict
    u: int
    depth: int = 3

    @nn.compact
    def __call__(self, x, swap=-1, mode="log"):
        sp = self.spec
        rel = jnp.asarray(sp["rel_idx"], jnp.int32)
        nn1 = jnp.asarray(sp["nn"], jnp.int32)
        shell = jnp.asarray(sp["shell_of"])[rel]

        def param(name, shape):
            return self.param(name, nn.initializers.zeros, shape, jnp.float64)

        def interaction(name):
            return jnp.pad(param(name, (sp["n_shells"],)), (0, 1))[shell]

        vn, vs = interaction("v_nn_shell"), interaction("v_ss_shell")
        g = param("g_gutzwiller", (1,))[0]
        dh = param("g_dh", (2, 4))
        even, odd = hubbard.seed(True)
        ids = jnp.arange(64)
        stagger = 1 - 2 * ((ids // 8 + ids % 8) % 2)

        def symmetric(name, initial):
            a = jnp.asarray(initial) + param(name, (64,))
            return (a[rel] + a[rel.T]) / 2

        f = symmetric("f_r", even) + (stagger[:, None] - stagger) * symmetric("staggered", odd)
        gate = param("gate", (2, 2, 5))
        assert self.depth in (2, 3, 4)
        layers = [param(name, (4, 4, 5)) for name in NAMES[:self.depth-1]]
        spin = jnp.arange(2)[:, None, None]

        if mode != "banks":
            tables = filters()
            basis = jax.nn.one_hot(jnp.where(shell < 0, 14, shell), 15, dtype=jnp.float64).reshape(4096, 15)
            if mode == "log":
                alpha = param("response", (4, 15))

        def single(row):
            y = row.reshape(2, 64)
            pos = jax.vmap(lambda a: jnp.nonzero(a, size=28)[0])(y)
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
            delta = (density[j] - density[i] + sign * (mag[j] - mag[i])
                     - vn[i, j] - vs[i, j] - g * (b-a) - change(i, j))
            # Environment excludes the two endpoints on this bond.
            charge, moment = q[nn1].sum(-1), m[nn1].sum(-1)
            c = gate[a, b]
            tau = (c[..., 0] + c[..., 1]*(charge[i]-q[j]) + c[..., 2]*(charge[j]-q[i])
                   + sign*(c[..., 3]*(moment[i]-m[j]) + c[..., 4]*(moment[j]-m[i])))
            w = (1-y[spin, j]) * tau * jnp.exp(delta)
            orbitals = jax.nn.one_hot(pos, 64, dtype=jnp.float64)
            first = orbitals.at[spin, jnp.arange(28)[None, :, None], j].add(w)
            # Residual propagation on all sites, including vacant intermediates.
            # The field transports the quadratic + Gutzwiller part only.
            # Blocks that do not describe physical hops are learned messages.
            r, t = ids[:, None], nn1
            site = 2*y + y[::-1]
            potential = density + sign[:, 0]*mag - g*y[::-1]
            transport = jnp.exp(potential[:, t] - potential[:, :, None])
            bank = first
            for second in layers:
                h = second[site[:, :, None], site[:, t]]
                weight = (h[..., 0] + h[..., 1]*(charge[r]-q[t])
                          + h[..., 2]*(charge[t]-q[r])
                          + sign*(h[..., 3]*(moment[r]-m[t])
                                  + h[..., 4]*(moment[t]-m[r])))
                weight *= transport
                transfer = jnp.zeros((2, 64, 64), dtype=weight.dtype)
                transfer = transfer.at[spin, r, t].set(weight)
                bank = bank + bank @ transfer
            left, right = bank
            if mode == "banks":
                return left, right, f
            d1, a1 = terms(left, right, f, tables, basis)
            d2, a2 = terms(right, left, f, tables, basis)
            if mode == "terms":
                return ((a1+a2)/(d1+d2)).ravel()
            amp = d1+d2 + jnp.sum(alpha*(a1+a2))
            return logj + jnp.log(jnp.maximum(abs(amp), 1e-90)) + 1j*jnp.where(amp < 0, jnp.pi, 0.)

        z = jax.vmap(single)(x.astype(jnp.int32).reshape(-1, 128))
        return z.reshape(x.shape[:-1]) if mode == "log" else z


NAMES = ("second", "third", "fourth")


def filters():
    xy = np.indices((8, 8)).reshape(2, -1).T
    k = xy*(2*np.pi/8)
    e = -2*np.cos(k).sum(1)
    def op(w):
        return (np.cos((xy[:, None]-xy) @ k.T) @ w)/64
    return [tuple(jnp.asarray(op(np.exp(-t*np.maximum(0, v)))) for v in (e,-e))
            for t in (0, .3, .9, 2.5)]


def mixed(left, right, f, inv, g, b):
    p, q = left @ g, right @ g
    a = b @ f @ right.T
    c = left @ f @ b.T
    u, v = a @ inv, inv @ c
    w = q.T @ (inv @ p)
    return ((u * p.T).sum(1)[:, None] * (v * q).sum(0)
            + w.T * (b @ f @ b.T - u @ c))


def terms(left, right, f, tables, basis):
    m = left @ f @ right.T
    det, inv = jnp.linalg.det(m), jnp.linalg.inv(m)
    vals = jnp.stack([mixed(left, right, f, inv, g, b).ravel() for g,b in tables])
    return det, det * (vals @ basis)


def build(instance):
    base = hubbard.build(instance)
    return Response(base.spec, base.u)
