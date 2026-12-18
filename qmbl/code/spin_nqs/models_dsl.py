"""DSLBackflowNQS: Gutzwiller-Projected Dirac Spin Liquid + Neural Backflow + Neural Jastrow
for Frustrated Triangular J1-J2 Antiferromagnets (QMBL Target 3: J1J2/triangular_64_P_0.125).

Grounded in the 16-site exact-ED Oracle Phase-Amplitude Decomposition (`t3_oracle_16_results.json`):
- Pure NQS (v0 Complex LatticeViT) failed to learn non-Marshall phases (edge_phase_mismatch = 0.7692,
  identical to bare checkerboard Marshall), and removing the sign prior caused classical stripe collapse.
- Bare closed-shell 0/pi-flux Dirac Spin Liquid (DSL) starts at E/site = -0.511423 (overlap = 0.3479,
  edge_phase_mismatch = 0.5388), and adding a positive neural Jastrow already beat v0 (-0.527451 vs -0.525561).
- Bare DSL has 3.23% missing support weight (exact nodal zeros) that a multiplicative Jastrow cannot lift.
- Configuration-dependent spinon orbital backflow (`Phi_sigma(x) = U0 + dPhi_sigma(x)`, zero-initialized)
  directly deforms the DSL nodal surface, lifting nodal zeros while starting at the exact DSL state at step 0.
- Strictly real wavefunction (matching the real-symmetric J1-J2 Hamiltonian), exported as complex128
  log_psi = log|psi| + i * pi * I(sign < 0) for full QMBL verifier compatibility.
"""

from __future__ import annotations

import math
from typing import Tuple

import flax.linen as nn
import jax
import jax.numpy as jnp
import numpy as np


# ------------------------------------------------------------------ triangular geometry & DSL orbitals

TRI_NN_DIRS = ((1, 0), (-1, 0), (0, 1), (0, -1), (-1, 1), (1, -1))
TRI_NNN_DIRS = ((1, 1), (-1, -1), (-1, 2), (1, -2), (-2, 1), (2, -1))


def _triangular_geometry(L: int):
    """Return (nn_idx, nnn_idx, rel_idx) for periodic L x L triangular lattice."""
    N = L * L
    nn_idx = np.zeros((N, 6), dtype=np.int32)
    nnn_idx = np.zeros((N, 6), dtype=np.int32)
    rel_idx = np.zeros((N, N), dtype=np.int32)

    for x in range(L):
        for y in range(L):
            i = x * L + y
            for k, (dx, dy) in enumerate(TRI_NN_DIRS):
                nn_idx[i, k] = ((x + dx) % L) * L + ((y + dy) % L)
            for k, (dx, dy) in enumerate(TRI_NNN_DIRS):
                nnn_idx[i, k] = ((x + dx) % L) * L + ((y + dy) % L)
            for x2 in range(L):
                for y2 in range(L):
                    j = x2 * L + y2
                    rel_idx[i, j] = ((x - x2) % L) * L + ((y - y2) % L)
    return nn_idx, nnn_idx, rel_idx


def _build_dsl_hopping(L: int, bc_x: float, bc_y: float) -> np.ndarray:
    """0/pi-flux triangular parton hopping Hamiltonian on L x L torus."""
    N = L * L
    H_mf = np.zeros((N, N), dtype=np.float64)
    for x in range(L):
        for y in range(L):
            i = x * L + y
            for dx, dy, base_sign in (
                (1, 0, 1.0),
                (0, 1, (-1.0) ** x),
                (-1, 1, (-1.0) ** x),
            ):
                nx, ny = x + dx, y + dy
                s = base_sign
                if nx < 0 or nx >= L:
                    s *= bc_x
                if ny < 0 or ny >= L:
                    s *= bc_y
                j = (nx % L) * L + (ny % L)
                H_mf[i, j] -= s
                H_mf[j, i] -= s
    return H_mf


def compute_closed_shell_dsl_orbitals(L: int, n_det: int = 1) -> np.ndarray:
    """Return occupied spinon orbital matrices U0 of shape (n_det, N, N//2).

    Selects closed-shell boundary-condition sectors in canonical order:
    AP/P (Iqbal et al.), P/AP, AP/AP, P/P.
    """
    N = L * L
    nf = N // 2
    sector_order = (
        ("AP/P", -1.0, 1.0),
        ("P/AP", 1.0, -1.0),
        ("AP/AP", -1.0, -1.0),
        ("P/P", 1.0, 1.0),
    )
    closed = []
    for _label, bx, by in sector_order:
        H_mf = _build_dsl_hopping(L, bx, by)
        w, v = np.linalg.eigh(H_mf)
        gap = float(w[nf] - w[nf - 1])
        if gap > 1e-4:
            closed.append(v[:, :nf].astype(np.float64))
    if not closed:
        raise ValueError(f"No closed-shell 0/pi-flux DSL sector found for L={L}")
    if n_det <= len(closed):
        return np.stack(closed[:n_det], axis=0)
    # Pad extra determinants by repeating closed sectors
    out = [closed[k % len(closed)] for k in range(n_det)]
    return np.stack(out, axis=0)


def dsl_spec(instance: dict, n_det: int = 1) -> dict:
    """Extract triangular lattice geometry and closed-shell DSL orbitals from a QMBL instance."""
    n_sites = int(instance["n_sites"])
    L = int(round(n_sites ** 0.5))
    if L * L != n_sites or L % 2 != 0:
        raise ValueError(f"DSLBackflowNQS requires an even LxL triangular lattice, got n_sites={n_sites}")
    nn_idx, nnn_idx, rel_idx = _triangular_geometry(L)
    U0 = compute_closed_shell_dsl_orbitals(L, n_det=n_det)
    return {
        "n_sites": n_sites,
        "L": L,
        "nn_idx": tuple(tuple(int(v) for v in row) for row in nn_idx),
        "nnn_idx": tuple(tuple(int(v) for v in row) for row in nnn_idx),
        "rel_idx": tuple(tuple(int(v) for v in row) for row in rel_idx),
        "U0": tuple(tuple(tuple(float(x) for x in row) for row in mat) for mat in U0),
    }


# ------------------------------------------------------------------ math helpers

def log_cosh(z: jnp.ndarray) -> jnp.ndarray:
    az = jnp.abs(z)
    return az + jnp.log1p(jnp.exp(-2.0 * az)) - jnp.log(2.0)


@jax.custom_jvp
def safe_slogdet(A: jnp.ndarray) -> Tuple[jnp.ndarray, jnp.ndarray]:
    """Numerically safe slogdet whose derivatives never produce NaNs on singular matrices.

    Defined via custom_jvp (not custom_vjp) so it supports both forward mode
    (NetKet on-the-fly MinSR/SRt uses jax.jvp) and reverse mode (JAX transposes
    the linear tangent rule). Tangent: d logabs = tr(A^{-1} dA), d sign = 0;
    both are zeroed for (near-)singular matrices.
    """
    return jnp.linalg.slogdet(A)


@safe_slogdet.defjvp
def _safe_slogdet_jvp(primals, tangents):
    (A,) = primals
    (dA,) = tangents
    sign, logabs = jnp.linalg.slogdet(A)
    n = A.shape[-1]
    ok = jnp.isfinite(logabs) & (sign != 0.0) & (logabs > -60.0)
    eye = jnp.broadcast_to(jnp.eye(n, dtype=A.dtype), A.shape)
    A_safe = jnp.where(ok[..., None, None], A, eye)
    inv_T = jnp.swapaxes(jnp.linalg.inv(A_safe), -1, -2)
    # Mask depends only on primals, so the tangent map stays linear in dA (transposable).
    inv_T = jnp.where(ok[..., None, None] & jnp.isfinite(inv_T), inv_T, 0.0)
    d_logabs = jnp.sum(inv_T * dA, axis=(-2, -1))
    return (sign, logabs), (jnp.zeros_like(sign), d_logabs)


def signed_logsumexp(log_abs: jnp.ndarray, weights: jnp.ndarray, axis: int = -1) -> jnp.ndarray:
    """Compute log(sum_k weights_k * exp(log_abs_k)) returning complex128 (smooth through weight=0)."""
    max_val = jnp.max(log_abs, axis=axis, keepdims=True)
    max_val = jnp.where(jnp.isfinite(max_val), max_val, 0.0)
    scaled = weights * jnp.exp(log_abs - max_val)
    total = jnp.sum(scaled, axis=axis)
    abs_total = jnp.abs(total)
    safe_abs = jnp.maximum(abs_total, 1e-30)
    log_mag = jnp.squeeze(max_val, axis=axis) + jnp.log(safe_abs)
    phase = jnp.where(total < 0.0, jnp.pi, 0.0)
    return log_mag.astype(jnp.complex128) + 1j * phase.astype(jnp.complex128)


def _spin_indices(x: jnp.ndarray, nf: int) -> Tuple[jnp.ndarray, jnp.ndarray, jnp.ndarray]:
    """Return (up_idx, dn_idx, jw_sign) for x in {-1, +1} of shape (B, N)."""
    up_idx = jax.vmap(lambda row: jnp.nonzero(row > 0, size=nf)[0])(x)
    dn_idx = jax.vmap(lambda row: jnp.nonzero(row < 0, size=nf)[0])(x)
    parity = jnp.sum(up_idx, axis=-1) & 1
    jw_sign = jnp.where(parity == 1, -1.0, 1.0)
    return up_idx, dn_idx, jw_sign


# ------------------------------------------------------------------ Triangular Graph ResNet

class PeriodicTriGraphBlock(nn.Module):
    """Translation- and C6-equivariant Graph ResNet block on the periodic triangular lattice."""

    channels: int
    nn_idx: Tuple[Tuple[int, ...], ...]
    nnn_idx: Tuple[Tuple[int, ...], ...]

    @nn.compact
    def __call__(self, h: jnp.ndarray) -> jnp.ndarray:
        nn_idx = jnp.asarray(self.nn_idx, dtype=jnp.int32)
        nnn_idx = jnp.asarray(self.nnn_idx, dtype=jnp.int32)

        y = nn.LayerNorm(dtype=jnp.float64, param_dtype=jnp.float64)(h)
        y = jax.nn.gelu(y)

        h_nn = jnp.mean(y[:, nn_idx, :], axis=2)
        h_nnn = jnp.mean(y[:, nnn_idx, :], axis=2)
        h_glob = jnp.broadcast_to(jnp.mean(y, axis=1, keepdims=True), y.shape)

        cat = jnp.concatenate([y, h_nn, h_nnn, h_glob], axis=-1)
        out = nn.Dense(self.channels, dtype=jnp.float64, param_dtype=jnp.float64)(cat)
        out = nn.LayerNorm(dtype=jnp.float64, param_dtype=jnp.float64)(out)
        out = jax.nn.gelu(out)
        out = nn.Dense(
            self.channels,
            dtype=jnp.float64,
            param_dtype=jnp.float64,
            kernel_init=nn.initializers.normal(stddev=0.05 / math.sqrt(self.channels)),
        )(out)
        return h + out


# ------------------------------------------------------------------ DSLBackflowNQS

class DSLBackflowNQS(nn.Module):
    """Gutzwiller-projected 0/pi-flux Dirac Spin Liquid + Neural Backflow + Neural Jastrow."""

    n_sites: int
    nn_idx: Tuple[Tuple[int, ...], ...]
    nnn_idx: Tuple[Tuple[int, ...], ...]
    rel_idx: Tuple[Tuple[int, ...], ...]
    U0_init: Tuple[Tuple[Tuple[float, ...], ...], ...]
    channels: int = 32
    n_layers: int = 3
    n_det: int = 1
    bf_rank: int = 8
    use_backflow: bool = True

    @nn.compact
    def __call__(self, x: jnp.ndarray) -> jnp.ndarray:
        orig_shape = x.shape[:-1]
        N = self.n_sites
        nf = N // 2
        xb = x.reshape(-1, N)
        B = xb.shape[0]
        xf = xb.astype(jnp.float64)

        nn_idx = jnp.asarray(self.nn_idx, dtype=jnp.int32)
        nnn_idx = jnp.asarray(self.nnn_idx, dtype=jnp.int32)
        rel_idx = jnp.asarray(self.rel_idx, dtype=jnp.int32)

        # Local spin + NN/NNN correlation features: (B, N, 5)
        x_nn_mean = jnp.mean(xf[:, nn_idx], axis=2)
        x_nnn_mean = jnp.mean(xf[:, nnn_idx], axis=2)
        corr_nn = xf * x_nn_mean
        corr_nnn = xf * x_nnn_mean
        feats = jnp.stack([xf, x_nn_mean, x_nnn_mean, corr_nn, corr_nnn], axis=-1)

        # Triangular Graph ResNet backbone
        h = nn.Dense(self.channels, dtype=jnp.float64, param_dtype=jnp.float64, name="in_proj")(feats)
        for i in range(self.n_layers):
            h = PeriodicTriGraphBlock(
                channels=self.channels,
                nn_idx=self.nn_idx,
                nnn_idx=self.nnn_idx,
                name=f"gblock_{i}",
            )(h)
        h = nn.LayerNorm(dtype=jnp.float64, param_dtype=jnp.float64, name="norm_out")(h)

        # Spinon occupied site indices + exact Jordan-Wigner permutation sign
        up_idx, dn_idx, jw_sign = _spin_indices(xb, nf)

        # Base DSL orbitals U0: (K, N, nf), initialized to exact closed-shell 0/pi-flux eigenstates
        U0_arr = jnp.asarray(self.U0_init, dtype=jnp.float64)
        U0 = self.param("U0", lambda _k, _s, _d: U0_arr, (self.n_det, N, nf), jnp.float64)

        if self.use_backflow and self.bf_rank > 0:
            # Zero-initialized low-rank configuration-dependent orbital backflow:
            # dPhi_sigma[b, k, i, m] = sum_r u_sigma[b, i, k, r] * W_bf[k, r, m] / sqrt(r)
            u_up = nn.Dense(
                self.n_det * self.bf_rank,
                dtype=jnp.float64,
                param_dtype=jnp.float64,
                kernel_init=nn.initializers.zeros,
                bias_init=nn.initializers.zeros,
                name="bf_u_up",
            )(h).reshape(B, N, self.n_det, self.bf_rank)
            u_dn = nn.Dense(
                self.n_det * self.bf_rank,
                dtype=jnp.float64,
                param_dtype=jnp.float64,
                kernel_init=nn.initializers.zeros,
                bias_init=nn.initializers.zeros,
                name="bf_u_dn",
            )(h).reshape(B, N, self.n_det, self.bf_rank)
            W_bf = self.param(
                "bf_W",
                nn.initializers.normal(stddev=0.1 / math.sqrt(nf)),
                (self.n_det, self.bf_rank, nf),
                jnp.float64,
            )

            def eval_dets(i_up, i_dn, uu, ud):
                U_up = U0[:, i_up, :] + jnp.einsum("ikr,krm->kim", uu[i_up], W_bf) / math.sqrt(self.bf_rank)
                U_dn = U0[:, i_dn, :] + jnp.einsum("ikr,krm->kim", ud[i_dn], W_bf) / math.sqrt(self.bf_rank)
                s_up, l_up = safe_slogdet(U_up)
                s_dn, l_dn = safe_slogdet(U_dn)
                return s_up * s_dn, l_up + l_dn

            signs, logabs = jax.vmap(eval_dets)(up_idx, dn_idx, u_up, u_dn)  # (B, K)
        else:
            def eval_dets_static(i_up, i_dn):
                s_up, l_up = safe_slogdet(U0[:, i_up, :])
                s_dn, l_dn = safe_slogdet(U0[:, i_dn, :])
                return s_up * s_dn, l_up + l_dn

            signs, logabs = jax.vmap(eval_dets_static)(up_idx, dn_idx)  # (B, K)

        signs = signs * jw_sign[:, None]

        if self.n_det == 1:
            sign0 = signs[:, 0]
            logabs0 = logabs[:, 0]
            # Handle exact nodal zeros cleanly (slogdet returns sign=0, logabs=-inf)
            safe_log = jnp.where(jnp.isfinite(logabs0), logabs0, -69.0)
            phase0 = jnp.where(sign0 < 0.0, jnp.pi, 0.0)
            log_det = safe_log.astype(jnp.complex128) + 1j * phase0.astype(jnp.complex128)
        else:
            def _det_w_init(key, shape, dtype=jnp.float64):
                w = jnp.zeros(shape, dtype=dtype)
                return w.at[0].set(1.0)
            det_w = self.param("det_weights", _det_w_init, (self.n_det,), jnp.float64)
            eff_weights = signs * det_w[None, :]
            log_det = signed_logsumexp(logabs, eff_weights, axis=-1)

        # Translation-invariant two-body spin-spin Jastrow (zero-initialized)
        v_ss_vec = self.param("v_ss_vec", nn.initializers.zeros, (N,), jnp.float64)
        V_ss = v_ss_vec[rel_idx]
        j_2body = 0.5 * jnp.einsum("bi,ij,bj->b", xf, V_ss, xf)

        # Neural Jastrow head (zero-initialized output weight so step 0 is exact DSL)
        j_hidden = nn.Dense(self.channels, dtype=jnp.float64, param_dtype=jnp.float64, name="jastrow_h")(h)
        j_act = log_cosh(j_hidden)
        j_w = self.param("jastrow_w", nn.initializers.zeros, (self.channels,), jnp.float64)
        j_neural = jnp.einsum("bnc,c->b", j_act, j_w) / math.sqrt(N)

        out = log_det + (j_2body + j_neural).astype(jnp.complex128)
        return out.astype(jnp.complex128).reshape(orig_shape)


# ------------------------------------------------------------------ QMBL Verifier Entry Points

def build_model(instance: dict) -> DSLBackflowNQS:
    """Primary QMBL entry point for Target 3 (J1J2/triangular_64_P_0.125): 3-sector C3 DSL + Backflow."""
    n_sites = int(instance["n_sites"])
    n_det = 3
    spec = dsl_spec(instance, n_det=n_det)
    if n_sites <= 20:
        channels, n_layers, bf_rank = 24, 2, 6
    else:
        channels, n_layers, bf_rank = 32, 3, 8
    return DSLBackflowNQS(
        n_sites=n_sites,
        nn_idx=spec["nn_idx"],
        nnn_idx=spec["nnn_idx"],
        rel_idx=spec["rel_idx"],
        U0_init=spec["U0"],
        channels=channels,
        n_layers=n_layers,
        n_det=n_det,
        bf_rank=bf_rank,
        use_backflow=True,
    )


def build_single_dsl(instance: dict) -> DSLBackflowNQS:
    """Single-sector (AP/P) DSL + Backflow + Neural Jastrow variant."""
    n_sites = int(instance["n_sites"])
    spec = dsl_spec(instance, n_det=1)
    if n_sites <= 20:
        channels, n_layers, bf_rank = 24, 2, 6
    else:
        channels, n_layers, bf_rank = 32, 3, 8
    return DSLBackflowNQS(
        n_sites=n_sites,
        nn_idx=spec["nn_idx"],
        nnn_idx=spec["nnn_idx"],
        rel_idx=spec["rel_idx"],
        U0_init=spec["U0"],
        channels=channels,
        n_layers=n_layers,
        n_det=1,
        bf_rank=bf_rank,
        use_backflow=True,
    )
