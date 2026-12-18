"""Self-contained Flax/JAX Spin NQS models for QMBL Open Problems (Targets 2 & 3).

Supports:
- Heisenberg/honeycomb-7x7_98_P (and Heisenberg/square_16_P ed-gate):
    Real positive-amplitude LatticeViT (or PeriodicResNet control) x exact bipartite Marshall sign.
- J1J2/triangular_64_P_0.125 (and J1J2/square_16_P_0.5, J1J2/triangular_36_P_0.125 ed-gates):
    Complex-readout LatticeViT (or PeriodicResNet control) with exact Z2 spin-flip parity.

QMBL verifier entry points:
- `build_model(instance)` -> primary LatticeViT configured for `instance`
- `build_control(instance)` -> capable PeriodicResNet control configured for `instance`

All models return `complex128` log psi(x) of shape `x.shape[:-1]` for `int8` spin configs `x` in {-1, +1}.
"""

from __future__ import annotations

import math
import re
from typing import Tuple

import flax.linen as nn
import jax
import jax.numpy as jnp
import numpy as np


def log_cosh(z: jnp.ndarray) -> jnp.ndarray:
    """Numerically stable log(cosh(z)) for real or complex arrays."""
    z_pos = jnp.where(jnp.real(z) < 0, -z, z)
    return z_pos + jnp.log1p(jnp.exp(-2.0 * z_pos)) - jnp.log(2.0)


def complex_logaddexp(a: jnp.ndarray, b: jnp.ndarray) -> jnp.ndarray:
    """Numerically stable log(exp(a) + exp(b)) for complex arrays."""
    ra, rb = jnp.real(a), jnp.real(b)
    m = jnp.maximum(ra, rb)
    # Handle -inf gracefully
    m_safe = jnp.where(jnp.isfinite(m), m, 0.0)
    return m_safe + jnp.log(jnp.exp(a - m_safe) + jnp.exp(b - m_safe))


def lattice_spec(instance: dict) -> dict:
    """Extract Bravais grid (lx, ly, n_basis), bipartite Marshall mask, and spin-flip parity."""
    model = instance["model"]
    lattice = instance["lattice"]
    n_sites = int(instance["n_sites"])

    if lattice.startswith("honeycomb"):
        m = re.match(r"honeycomb-(\d+)x(\d+)", lattice)
        if m:
            lx, ly = int(m.group(1)), int(m.group(2))
        else:
            side = int(round(math.sqrt(n_sites // 2)))
            lx, ly = side, side
        n_basis = 2
        assert lx * ly * n_basis == n_sites, f"Mismatch {lx}*{ly}*{n_basis} != {n_sites}"
        # In verifier's frustrated_cluster('honeycomb'): i = cell * 2 + sublattice (0=A, 1=B)
        b_mask = np.array([i % 2 == 1 for i in range(n_sites)], dtype=np.float64)
        use_marshall = True
        complex_readout = (model != "Heisenberg")
    elif lattice in ("square", "triangular"):
        L = int(round(math.sqrt(n_sites)))
        assert L * L == n_sites, f"Expected LxL lattice, got n_sites={n_sites}"
        lx, ly, n_basis = L, L, 1
        # In verifier's square/triangular LxL order: i = x * L + y
        # For even L (e.g. 4, 6, 8), checkerboard Marshall sign is periodic with N_B = N/2
        # and flips 2/3 of triangular NN bonds (pure gauge prior; complex readout learns the rest).
        b_mask = np.array([((i // L) + (i % L)) % 2 == 1 for i in range(n_sites)], dtype=np.float64)
        use_marshall = (L % 2 == 0)
        complex_readout = (model != "Heisenberg") or (lattice == "triangular")
    else:
        raise ValueError(f"Unsupported lattice {lattice!r} for spin_nqs")

    # S=0 singlet spin-flip parity is (-1)^(N/2).
    # When Marshall sign (-1)^(n_B_down) is factored out, under x -> -x:
    #   n_B_down -> N_B - n_B_down, so Marshall picks up (-1)^(N_B).
    # For bipartite lattices with N_B = N/2, Marshall ALREADY carries (-1)^(N/2),
    # so the remaining positive amplitude phi(x) ALWAYS has +1 parity: phi(-x) = +phi(x)!
    # Without Marshall sign, psi(-x) = (-1)^(N/2) psi(x).
    if use_marshall:
        phi_flip_sign = 1.0
    else:
        phi_flip_sign = 1.0 if ((n_sites // 2) % 2 == 0) else -1.0

    return {
        "lx": lx,
        "ly": ly,
        "n_basis": n_basis,
        "n_sites": n_sites,
        "b_mask": tuple(float(v) for v in b_mask),
        "use_marshall": use_marshall,
        "phi_flip_sign": phi_flip_sign,
        "complex_readout": complex_readout,
    }


def _relative_index_table(lx: int, ly: int) -> np.ndarray:
    """Return (T, T) table mapping token pair (i, j) -> relative displacement index in 0..T-1."""
    T = lx * ly
    coords = [(i // ly, i % ly) for i in range(T)]
    table = np.zeros((T, T), dtype=np.int32)
    for i, (xi, yi) in enumerate(coords):
        for j, (xj, yj) in enumerate(coords):
            dx = (xi - xj) % lx
            dy = (yi - yj) % ly
            table[i, j] = dx * ly + dy
    return table


class FactoredAttentionBlock(nn.Module):
    """Pre-LN translation-equivariant Factored-Attention Transformer block."""

    d_model: int
    n_heads: int
    lx: int
    ly: int
    mlp_ratio: int = 2

    @nn.compact
    def __call__(self, h: jnp.ndarray) -> jnp.ndarray:
        # h: (B, T, d_model), T = lx * ly
        T = self.lx * self.ly
        head_dim = self.d_model // self.n_heads
        assert head_dim * self.n_heads == self.d_model

        rel_idx = jnp.asarray(_relative_index_table(self.lx, self.ly))  # (T, T)

        y = nn.LayerNorm(dtype=jnp.float64, param_dtype=jnp.float64)(h)
        v = nn.Dense(self.d_model, dtype=jnp.float64, param_dtype=jnp.float64)(y)
        v = v.reshape(v.shape[0], T, self.n_heads, head_dim)  # (B, T, H, D)

        # Translation-equivariant factored attention weights: (H, T_rel)
        attn_rel = self.param(
            "attn_rel",
            nn.initializers.normal(stddev=1.0 / math.sqrt(T)),
            (self.n_heads, T),
            jnp.float64,
        )
        # Gather (H, T, T) where W[h, i, j] = attn_rel[h, rel_idx[i, j]]
        W = attn_rel[:, rel_idx]  # (H, T, T)
        out = jnp.einsum("hij,bjhd->bihd", W, v)
        out = out.reshape(h.shape[0], T, self.d_model)
        out = nn.Dense(self.d_model, dtype=jnp.float64, param_dtype=jnp.float64)(out)
        h = h + out

        # Pre-LN MLP
        y = nn.LayerNorm(dtype=jnp.float64, param_dtype=jnp.float64)(h)
        y = nn.Dense(self.d_model * self.mlp_ratio, dtype=jnp.float64, param_dtype=jnp.float64)(y)
        y = jax.nn.gelu(y)
        y = nn.Dense(self.d_model, dtype=jnp.float64, param_dtype=jnp.float64)(y)
        return h + y


class LatticeViT(nn.Module):
    """Translation-invariant Factored-Attention ViT for 2D periodic spin lattices."""

    lx: int
    ly: int
    n_basis: int
    b_mask: Tuple[float, ...]
    use_marshall: bool = True
    complex_readout: bool = False
    phi_flip_sign: float = 1.0
    d_model: int = 48
    n_heads: int = 6
    n_layers: int = 3
    d_readout: int = 48

    def _eval_backbone(self, xf: jnp.ndarray) -> jnp.ndarray:
        # xf: (B, n_sites) float64 in {-1, +1}
        B = xf.shape[0]
        T = self.lx * self.ly
        tokens = xf.reshape(B, T, self.n_basis)
        h = nn.Dense(
            self.d_model,
            dtype=jnp.float64,
            param_dtype=jnp.float64,
            name="embed",
        )(tokens)
        for layer_idx in range(self.n_layers):
            h = FactoredAttentionBlock(
                d_model=self.d_model,
                n_heads=self.n_heads,
                lx=self.lx,
                ly=self.ly,
                name=f"block_{layer_idx}",
            )(h)
        h = nn.LayerNorm(dtype=jnp.float64, param_dtype=jnp.float64, name="norm_out")(h)

        if self.complex_readout:
            # Pole-free separated amplitude + phase readout (smooth complex128, no log_cosh branch cuts)
            z_amp = nn.Dense(
                self.d_readout,
                dtype=jnp.float64,
                param_dtype=jnp.float64,
                name="head_amp",
            )(h)
            log_amp = jnp.sum(log_cosh(z_amp), axis=(1, 2)) / math.sqrt(T)

            z_ph = nn.Dense(
                self.d_readout,
                dtype=jnp.float64,
                param_dtype=jnp.float64,
                name="head_phase_1",
            )(h)
            z_ph = jnp.tanh(z_ph)
            ph = nn.Dense(
                1,
                dtype=jnp.float64,
                param_dtype=jnp.float64,
                kernel_init=nn.initializers.normal(stddev=0.5 / math.sqrt(self.d_readout)),
                name="head_phase_2",
            )(z_ph)
            phase = jnp.sum(ph, axis=(1, 2)) / math.sqrt(T)
            return log_amp + 1j * phase
        else:
            # Real log-cosh readout (strictly positive amplitude before Marshall sign)
            z = nn.Dense(
                self.d_readout,
                dtype=jnp.float64,
                param_dtype=jnp.float64,
                name="head_real",
            )(h)
            return (jnp.sum(log_cosh(z), axis=(1, 2)) / math.sqrt(T)).astype(jnp.complex128)

    @nn.compact
    def __call__(self, x: jnp.ndarray) -> jnp.ndarray:
        orig_shape = x.shape[:-1]
        n_sites = self.lx * self.ly * self.n_basis
        xf = x.reshape(-1, n_sites).astype(jnp.float64)

        # Symmetrize over Z2 spin-flip x -> -x in a single batched forward pass
        B = xf.shape[0]
        f_both = self._eval_backbone(jnp.concatenate([xf, -xf], axis=0))
        f_pos, f_neg = f_both[:B], f_both[B:]
        if self.phi_flip_sign > 0:
            log_phi = complex_logaddexp(f_pos, f_neg) - jnp.log(2.0)
        else:
            log_phi = complex_logaddexp(f_pos, f_neg + 1j * jnp.pi) - jnp.log(2.0)

        if self.use_marshall:
            b_mask = jnp.asarray(self.b_mask, dtype=jnp.float64)
            # n_B_down = sum_{i in B} (1 - x_i) / 2
            n_b_down = jnp.rint(jnp.sum(0.5 * (1.0 - xf) * b_mask[None, :], axis=-1)).astype(jnp.int32)
            marshall_phase = jnp.where((n_b_down & 1) == 1, jnp.pi, 0.0)
            log_psi = log_phi + 1j * marshall_phase
        else:
            log_psi = log_phi

        return log_psi.astype(jnp.complex128).reshape(orig_shape)


class PeriodicResNet(nn.Module):
    """Capable control: 2D periodic convolutional ResNet with the same symmetry & Marshall sign."""

    lx: int
    ly: int
    n_basis: int
    b_mask: Tuple[float, ...]
    use_marshall: bool = True
    complex_readout: bool = False
    phi_flip_sign: float = 1.0
    channels: int = 32
    n_blocks: int = 3

    def _eval_backbone(self, xf: jnp.ndarray) -> jnp.ndarray:
        B = xf.shape[0]
        grid = xf.reshape(B, self.lx, self.ly, self.n_basis)
        h = nn.Conv(
            self.channels,
            kernel_size=(3, 3),
            padding="CIRCULAR",
            dtype=jnp.float64,
            param_dtype=jnp.float64,
            name="conv_in",
        )(grid)
        for i in range(self.n_blocks):
            y = nn.LayerNorm(dtype=jnp.float64, param_dtype=jnp.float64, name=f"ln_{i}_a")(h)
            y = jax.nn.gelu(y)
            y = nn.Conv(
                self.channels,
                kernel_size=(3, 3),
                padding="CIRCULAR",
                dtype=jnp.float64,
                param_dtype=jnp.float64,
                name=f"conv_{i}_a",
            )(y)
            y = nn.LayerNorm(dtype=jnp.float64, param_dtype=jnp.float64, name=f"ln_{i}_b")(y)
            y = jax.nn.gelu(y)
            y = nn.Conv(
                self.channels,
                kernel_size=(3, 3),
                padding="CIRCULAR",
                dtype=jnp.float64,
                param_dtype=jnp.float64,
                name=f"conv_{i}_b",
            )(y)
            h = h + y
        h = nn.LayerNorm(dtype=jnp.float64, param_dtype=jnp.float64, name="ln_out")(h)
        T = self.lx * self.ly
        h_flat = h.reshape(B, T, self.channels)
        if self.complex_readout:
            z_amp = nn.Dense(
                self.channels,
                dtype=jnp.float64,
                param_dtype=jnp.float64,
                name="head_amp",
            )(h_flat)
            log_amp = jnp.sum(log_cosh(z_amp), axis=(1, 2)) / math.sqrt(T)

            z_ph = nn.Dense(
                self.channels,
                dtype=jnp.float64,
                param_dtype=jnp.float64,
                name="head_phase_1",
            )(h_flat)
            z_ph = jnp.tanh(z_ph)
            ph = nn.Dense(
                1,
                dtype=jnp.float64,
                param_dtype=jnp.float64,
                kernel_init=nn.initializers.normal(stddev=0.5 / math.sqrt(self.channels)),
                name="head_phase_2",
            )(z_ph)
            phase = jnp.sum(ph, axis=(1, 2)) / math.sqrt(T)
            return log_amp + 1j * phase
        else:
            z = nn.Dense(
                self.channels,
                dtype=jnp.float64,
                param_dtype=jnp.float64,
                name="head_real",
            )(h_flat)
            return (jnp.sum(log_cosh(z), axis=(1, 2)) / math.sqrt(T)).astype(jnp.complex128)

    @nn.compact
    def __call__(self, x: jnp.ndarray) -> jnp.ndarray:
        orig_shape = x.shape[:-1]
        n_sites = self.lx * self.ly * self.n_basis
        xf = x.reshape(-1, n_sites).astype(jnp.float64)
        B = xf.shape[0]
        f_both = self._eval_backbone(jnp.concatenate([xf, -xf], axis=0))
        f_pos, f_neg = f_both[:B], f_both[B:]
        if self.phi_flip_sign > 0:
            log_phi = complex_logaddexp(f_pos, f_neg) - jnp.log(2.0)
        else:
            log_phi = complex_logaddexp(f_pos, f_neg + 1j * jnp.pi) - jnp.log(2.0)

        if self.use_marshall:
            b_mask = jnp.asarray(self.b_mask, dtype=jnp.float64)
            n_b_down = jnp.rint(jnp.sum(0.5 * (1.0 - xf) * b_mask[None, :], axis=-1)).astype(jnp.int32)
            marshall_phase = jnp.where((n_b_down & 1) == 1, jnp.pi, 0.0)
            log_psi = log_phi + 1j * marshall_phase
        else:
            log_psi = log_phi
        return log_psi.astype(jnp.complex128).reshape(orig_shape)


def build_model(instance: dict) -> LatticeViT:
    """Primary QMBL entry point: Factored-Attention LatticeViT."""
    spec = lattice_spec(instance)
    n_sites = spec["n_sites"]
    # Scale capacity smoothly for small ed-gate instances vs full targets
    if n_sites <= 16:
        d_model, n_heads, n_layers, d_readout = 24, 4, 2, 24
    elif n_sites <= 36:
        d_model, n_heads, n_layers, d_readout = 36, 6, 3, 36
    else:
        d_model, n_heads, n_layers, d_readout = 48, 6, 4, 48
    return LatticeViT(
        lx=spec["lx"],
        ly=spec["ly"],
        n_basis=spec["n_basis"],
        b_mask=spec["b_mask"],
        use_marshall=spec["use_marshall"],
        complex_readout=spec["complex_readout"],
        phi_flip_sign=spec["phi_flip_sign"],
        d_model=d_model,
        n_heads=n_heads,
        n_layers=n_layers,
        d_readout=d_readout,
    )


def build_control(instance: dict) -> PeriodicResNet:
    """Capable control QMBL entry point: 2D Periodic ResNet."""
    spec = lattice_spec(instance)
    n_sites = spec["n_sites"]
    if n_sites <= 16:
        channels, n_blocks = 16, 2
    else:
        channels, n_blocks = 32, 3
    return PeriodicResNet(
        lx=spec["lx"],
        ly=spec["ly"],
        n_basis=spec["n_basis"],
        b_mask=spec["b_mask"],
        use_marshall=spec["use_marshall"],
        complex_readout=spec["complex_readout"],
        phi_flip_sign=spec["phi_flip_sign"],
        channels=channels,
        n_blocks=n_blocks,
    )
