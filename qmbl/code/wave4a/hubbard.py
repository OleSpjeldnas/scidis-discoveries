"""T5 v4 with bounded workspace for the verifier's unchunked repeat probes."""

import sys
from pathlib import Path

import flax.linen as nn
import jax
import jax.numpy as jnp
import numpy as np
from flax.core import freeze

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "fermion_nqs"))
from models_hubbard_lanczos_v4 import build_v4_three, build_v4_two
from models_v1 import _square_geometry


class Bounded(nn.Module):
    core: nn.Module

    @nn.compact
    def __call__(self, x):
        core = self.core.clone(parent=None)
        z = x.reshape(-1, 128)
        weights = self.variable(
            "params", "tree", lambda: core.init(jax.random.key(0), z[:1])["params"]
        ).value
        n = z.shape[0]
        width = 128 if core.order == 2 else 64
        offsets = jnp.arange(jax.core.min_dim(n, width))

        def block(i):
            rows = z[(i * width + offsets) % n]
            return core.apply({"params": weights}, rows)

        values = jax.lax.map(block, jnp.arange((n + width - 1) // width))
        return values.ravel()[jnp.arange(n)].reshape(x.shape[:-1])


def two(inst):
    core = build_v4_two(inst)
    return Bounded(core.clone(spec=freeze(core.spec)))


def three(inst):
    assert inst["instance_id"] == "Hubbard/square_64_P_25_4"
    core = build_v4_three(inst)
    return Bounded(core.clone(spec=freeze(core.spec)))


def starts(inst, v):
    nf = inst["params"]["Nf"]
    _, _, _, xy, k = _square_geometry(8, 8)
    e = -2 * np.cos(k).sum(1)
    level = np.sort(e)[nf - 1]
    shell = np.isclose(e, level)
    filled = e < level - 1e-8
    assert (filled.sum(), shell.sum(), nf) in [(13, 8, 14), (21, 4, 25)]
    if nf == 25:
        assert np.isclose(np.sort(e)[nf] - level, 2 - np.sqrt(2))
        yield "closed", v
        return
    assert np.isclose(level, -np.sqrt(2))
    yield "regularized_d", v
    # One pair coherently distributed over the star of k, including -k.
    for name, weight in [("A1", 1.0), ("B1", np.cos(k[:, 0]) - np.cos(k[:, 1]))]:
        fr = np.cos(xy @ k.T) @ (filled + 0.15 * shell * weight + 0.003 / (5 + e))
        fr = jnp.asarray(fr / np.sqrt(np.mean(fr**2)))
        yield name, {"params": dict(v["params"], f_r=fr)}
