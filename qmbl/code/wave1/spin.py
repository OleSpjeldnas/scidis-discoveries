"""Spin states in verifier site order."""
import sys
from pathlib import Path

from flax import linen as nn
import jax.numpy as jnp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from spin_nqs.models import build_model as honeycomb


class Square(nn.Module):
    width: int = 12
    depth: int = 4

    @nn.compact
    def __call__(self, x):
        side = int(x.shape[-1] ** 0.5)
        s = x.astype(jnp.float64).reshape(-1, side, side, 1)

        def pair(a, axis):
            return (jnp.roll(a, 1, axis) + jnp.roll(a, -1, axis)) * 0.5

        # D4 orbits of a 3x3 stencil. No biases, so all hidden fields are
        # odd under spin flip. Multiplying by s gives an even scalar field.
        h = s
        features = []
        for layer in range(self.depth):
            vertical = pair(h, 1)
            axial = 0.5 * (vertical + pair(h, 2))
            diagonal = pair(vertical, 2)
            stencil = jnp.concatenate([h, axial, diagonal], axis=-1)
            update = nn.Dense(self.width, use_bias=False, param_dtype=jnp.float64)(stencil)
            h = jnp.tanh(update) + (h if layer else 0)
            features.append((s * h).sum(axis=(1, 2)))
        pooled = jnp.concatenate(features, axis=-1)
        amp = nn.Dense(1, use_bias=False, param_dtype=jnp.float64,
                       kernel_init=nn.initializers.normal(0.005))(pooled)
        i = jnp.arange(side)
        b = (i[:, None] + i[None, :]) % 2
        down = ((s[..., 0] < 0) * b).sum(axis=(1, 2))
        return (amp[:, 0] + 1j * jnp.pi * (down % 2)).reshape(x.shape[:-1])


def square(instance):
    if instance["lattice"] != "square" or instance["n_sites"] != 256:
        raise ValueError("Expected a 16x16 square")
    return Square()
