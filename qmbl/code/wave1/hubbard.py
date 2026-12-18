"""Particle-hole image of the complete pilot quadratic evaluator."""
from pathlib import Path
import sys

import jax.numpy as jnp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "fermion_nqs"))
from models_hubbard_lanczos_v3 import HubbardLanczos, build_two_ls


def parity(source):
    # C |0> = |full>, C c_i^dag C^-1 = eta_i c_i. Annihilate occupied
    # modes in descending order. All i lower modes are still occupied.
    n = source.shape[-1] // 2
    side = int(n**0.5)
    mode = jnp.arange(2 * n)
    site = mode % n
    negative = (mode + site // side + site % side) & 1
    return (source.astype(jnp.int32) @ negative) & 1


class Partner(HubbardLanczos):
    def __call__(self, x):
        source = 1 - x
        logpsi = super().__call__(source)
        minus = (logpsi.imag != 0) ^ (parity(source) != 0)
        return logpsi.real + 1j * jnp.where(minus, jnp.pi, 0.0)


def build_partner(instance):
    if (instance["n_sites"], instance["params"]) != (36, {"U": 4, "Nf": 24}):
        raise ValueError("Expected Hubbard 36 with 24+24 at U=4")
    source = dict(instance, params=dict(instance["params"], Nf=12))
    base = build_two_ls(source)
    return Partner(base.spec, base.u, base.order)
