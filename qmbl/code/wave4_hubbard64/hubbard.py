"""Spin-even AF pairing in the balanced 28+28 sector. Use JAX x64."""

import sys
from pathlib import Path

import flax.linen as nn
import jax
import jax.numpy as jnp
import numpy as np
from flax.core import freeze

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "fermion_nqs"))
from models_hubbard_lanczos_v3 import _dh, _one
from models_v1 import _square_geometry
from models_v2 import fermion_spec_v2


def seed(af):
    _, _, _, xy, k = _square_geometry(8, 8)
    e = -2 * np.cos(k).sum(axis=1)
    w = (e < -1e-8).astype(float)
    w[[4, 11, 61]] = 1
    w += 0.003 / (5 + e)
    # Rotate occupied momenta towards k+Q with opposite signs for opposite spins.
    t = np.where(abs(e) < 1e-8, 0.55, 0.28 / (np.hypot(e, 0.28) + abs(e))) * af
    c = np.cos(xy @ k.T)
    s = (-1.0) ** xy.sum(1)
    norm = np.linalg.norm(w)
    weight = w / (norm * (1 + t * t))
    even = c @ weight - s * (c @ (weight * t * t))
    return even, c @ (weight * t)


class Pair(nn.Module):
    spec: dict
    u: int
    af: bool = True
    order: int = 2
    legacy_af: bool = False

    @nn.compact
    def __call__(self, x, basis=False):
        sp = self.spec
        z = jnp.asarray(x, dtype=jnp.int32).reshape(-1, 128)
        rel = jnp.asarray(sp["rel_idx"], jnp.int32)
        nn1 = jnp.asarray(sp["nn"], jnp.int32)
        shell = jnp.asarray(sp["shell_of"])[rel]

        def param(name, shape, val=0.0):
            p = self.param(name, nn.initializers.constant(val), shape, jnp.float64)
            return jax.lax.stop_gradient(p) if self.order else p

        def interaction(name):
            return jnp.pad(param(name, (sp["n_shells"],)), (0, 1))[shell]

        vn, vs = interaction("v_nn_shell"), interaction("v_ss_shell")
        g = param("g_gutzwiller", (1,), 0.85 if self.u == 4 else 1.55)[0]
        dh = param("g_dh", (2, 4))
        even, odd = seed(self.af)
        correction = param("f_r", (64,))
        fr = jnp.asarray(even) + correction
        f = (fr[rel] + fr[rel.T]) / 2
        if self.legacy_af:
            from wave3.hubbard import seeds

            legacy = dict(seeds())["AF"]
            f = (
                jnp.asarray(legacy / np.sqrt(np.mean(legacy**2)))
                + (correction[rel] + correction[rel.T]) / 2
            )
        elif self.af:
            ids = jnp.arange(64)
            s = 1 - 2 * ((ids // 8 + ids % 8) % 2)
            a = jnp.asarray(odd) + param("staggered", (64,))
            f += (s[:, None] - s) * (a[rel] + a[rel.T]) / 2

        if self.order == 0:

            def single(row):
                dn, up = row.reshape(2, 64)
                i, j = (jnp.nonzero(t, size=28)[0] for t in (dn, up))
                amp = jnp.linalg.det(f[i[:, None], j])
                if self.af:
                    amp += jnp.linalg.det(f[j[:, None], i])
                q, m = dn + up - 0.875, dn - up
                cost, _ = _dh(row.reshape(2, 64), nn1, dh)
                return amp, 0.5 * (q @ vn @ q + m @ vs @ m) - g * (dn @ up) - cost

            amp, lj = jax.vmap(single)(z)
        else:
            shift = -63.0 if self.u == 4 else -48.0
            n = z.shape[0]
            width = jax.core.min_dim(n, 64)

            def branch(rows, matrix):
                args = (
                    matrix,
                    vn,
                    vs,
                    g,
                    dh,
                    nn1,
                    28,
                    float(self.u),
                    shift,
                    self.order,
                )
                vals, lj, bad = jax.vmap(lambda row: _one(row, *args))(rows)

                def repair(_, carry):
                    pending, out = carry
                    i = jnp.argmax(pending)
                    val = _one(rows[i], *args, repair=True)
                    return pending.at[i].set(False), out.at[i].set(val)

                fixed = jax.lax.fori_loop(0, bad.sum(), repair, (bad, vals))[1]
                return jax.lax.stop_gradient(fixed), lj

            def block(index):
                rows = z[(64 * index + jnp.arange(width)) % n]
                vals, lj = branch(rows, f)
                if self.af:
                    vals += branch(rows, f.T)[0]
                return vals, lj

            blocks, logs = jax.lax.map(block, jnp.arange((n + 63) // 64))
            vals = blocks.reshape(-1, self.order + 1)[jnp.arange(n)]
            lj = logs.ravel()[jnp.arange(n)]
            if basis:
                return vals, lj
            alpha = self.param(
                "alpha", nn.initializers.zeros, (self.order,), jnp.float64
            )
            amp = vals[:, 0] + vals[:, 1:] @ alpha
        return (
            lj
            + jnp.log(jnp.maximum(abs(amp), 1e-90))
            + 1j * jnp.where(amp < 0, jnp.pi, 0.0)
        ).reshape(x.shape[:-1])


def build(instance):
    u = instance["params"]["U"]
    if u not in (4, 8) or instance["instance_id"] != f"Hubbard/square_64_P_28_{u}":
        raise ValueError("Expected 8x8 periodic Hubbard 28+28 at U=4 or U=8")
    return Pair(freeze(fermion_spec_v2(instance)), u)
