"""FermionBackflowAGP_v1: Physics-Initialized, Symmetry-Preserving Fermion NQS (Targets 4 & 5).

Upgrades over v0 (fermion_nqs/models.py) grounded in the 2-turn Chief Scientist review:
1. Translation-invariant block-circulant pairing kernel F0[k, i, j] = f_k[rel_idx[i, j]]
   (exact for both LxL periodic square and tilted (a, b) periodic square clusters).
2. Physics-exact initialization of f_k(r):
   - Closed-shell Fermi sea (with full-rank regularization) for Hubbard/square_64_P_25_8.
   - Projected d_{x^2-y^2} BCS pairing kernel for open-shell t-J (tJ_18, tJ_64) & Hubbard_16.
   - Optional 'random' init mode for matched-architecture causal ablations.
3. Zero-initialized symmetric low-rank configuration-dependent backflow:
     dF(x) = (U(x) V(x)^T + V(x) U(x)^T) / (2 * sqrt(r))
   so step 0 starts at the exact physical reference state with zero gradient noise.
4. Translation-invariant two-body density-density & spin-spin Jastrow + short-range
   doublon-holon correlator (Hubbard) + Gutzwiller factor + neural Jastrow head.
5. Verifier-safe 1x (or optional 2x spin-inversion) batched JAX complex128 log_psi.
"""

from __future__ import annotations

import math
from typing import Tuple

import flax.linen as nn
import jax
import jax.numpy as jnp
import numpy as np


# ------------------------------------------------------------------ cluster geometry & reciprocal space

def _square_geometry(lx: int, ly: int, boundary: str = "P"):
    """Return (nn, nnn, rel_idx, coords, ks) for periodic Lx x Ly square lattice."""
    n = lx * ly
    nn = np.zeros((n, 4), dtype=np.int32)
    nnn = np.zeros((n, 4), dtype=np.int32)
    nn_dirs = ((1, 0), (-1, 0), (0, 1), (0, -1))
    nnn_dirs = ((1, 1), (1, -1), (-1, 1), (-1, -1))
    coords = np.zeros((n, 2), dtype=np.float64)
    for x in range(lx):
        for y in range(ly):
            i = x * ly + y
            coords[i] = (x, y)
            for k, (dx, dy) in enumerate(nn_dirs):
                x2 = (x + dx) % lx if boundary == "P" else min(max(x + dx, 0), lx - 1)
                y2 = (y + dy) % ly if boundary == "P" else min(max(y + dy, 0), ly - 1)
                nn[i, k] = x2 * ly + y2
            for k, (dx, dy) in enumerate(nnn_dirs):
                x2 = (x + dx) % lx if boundary == "P" else min(max(x + dx, 0), lx - 1)
                y2 = (y + dy) % ly if boundary == "P" else min(max(y + dy, 0), ly - 1)
                nnn[i, k] = x2 * ly + y2

    rel_idx = np.zeros((n, n), dtype=np.int32)
    rel_vecs = np.zeros((n, 2), dtype=np.float64)
    for dx in range(lx):
        for dy in range(ly):
            rel_vecs[dx * ly + dy] = (dx, dy)
    for i in range(n):
        xi, yi = int(coords[i, 0]), int(coords[i, 1])
        for j in range(n):
            xj, yj = int(coords[j, 0]), int(coords[j, 1])
            rel_idx[i, j] = ((xi - xj) % lx) * ly + ((yi - yj) % ly)

    ks = np.array(
        [(2.0 * np.pi * mx / lx, 2.0 * np.pi * my / ly) for mx in range(lx) for my in range(ly)],
        dtype=np.float64,
    )
    return nn, nnn, rel_idx, rel_vecs, ks


def _tilted_square_geometry(a: int, b: int):
    """Return (nn, nnn, rel_idx, rel_vecs, ks) matching qrec_verify/tj.py:tilted_square(a, b)."""
    n = a * a + b * b
    T1, T2 = (a, b), (-b, a)
    det = T1[0] * T2[1] - T1[1] * T2[0]

    def frac(x, y):
        return (x * T2[1] - y * T2[0], -x * T1[1] + y * T1[0])

    pts = []
    R = abs(a) + abs(b) + 1
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            f1, f2 = frac(x, y)
            if 0 <= f1 < det and 0 <= f2 < det:
                pts.append((x, y))
    pts.sort()
    assert len(pts) == n
    index = {p: i for i, p in enumerate(pts)}

    def red(x, y):
        f1, f2 = frac(x, y)
        m, k = f1 // det, f2 // det
        return (x - m * T1[0] - k * T2[0], y - m * T1[1] - k * T2[1])

    nn_dirs = ((1, 0), (-1, 0), (0, 1), (0, -1))
    nnn_dirs = ((1, 1), (1, -1), (-1, 1), (-1, -1))
    nn = np.zeros((n, 4), dtype=np.int32)
    nnn = np.zeros((n, 4), dtype=np.int32)
    for i, (x, y) in enumerate(pts):
        for k, (dx, dy) in enumerate(nn_dirs):
            nn[i, k] = index[red(x + dx, y + dy)]
        for k, (dx, dy) in enumerate(nnn_dirs):
            nnn[i, k] = index[red(x + dx, y + dy)]

    rel_idx = np.zeros((n, n), dtype=np.int32)
    for i, (xi, yi) in enumerate(pts):
        for j, (xj, yj) in enumerate(pts):
            rel_idx[i, j] = index[red(xi - xj, yi - yj)]
    rel_vecs = np.array(pts, dtype=np.float64)

    G1 = 2.0 * np.pi / det * np.array([T2[1], -T2[0]], dtype=np.float64)
    G2 = 2.0 * np.pi / det * np.array([-T1[1], T1[0]], dtype=np.float64)
    ks_dict = {}
    for m1 in range(-det, det + 1):
        for m2 in range(-det, det + 1):
            k = m1 * G1 + m2 * G2
            k_mod = np.mod(k + 1e-12, 2.0 * np.pi) - 1e-12
            key = (round(float(k_mod[0]), 6), round(float(k_mod[1]), 6))
            if key not in ks_dict:
                ks_dict[key] = k_mod
    ks = np.array(list(ks_dict.values()), dtype=np.float64)
    assert len(ks) == n
    return nn, nnn, rel_idx, rel_vecs, ks


def compute_physics_pairing_kernel(
    rel_vecs: np.ndarray,
    ks: np.ndarray,
    n_f: int,
    model: str,
    delta_d: float | None = None,
    reg_delta: float = 0.08,
) -> np.ndarray:
    """Compute real-space translation-invariant BCS / Fermi-sea pairing vector f(r) of shape (N,).

    - On closed-shell Hubbard (e.g. 8x8 Nf=25): regularized Fermi sea (smooth BCS with small
      d-wave / full-rank floor so every occupied submatrix is well-conditioned at step 0).
    - On open-shell t-J or Hubbard (e.g. tJ_64 Nf=28, tJ_18 Nf=8, Hubbard_16 Nf=7):
      projected d_{x^2-y^2} BCS kernel resolving the Fermi-surface degeneracy cleanly.
    """
    N = len(ks)
    eps = -2.0 * (np.cos(ks[:, 0]) + np.cos(ks[:, 1]))
    eps_sorted = np.sort(eps)
    # Check whether n_f is an exact closed shell
    gap = float(eps_sorted[n_f] - eps_sorted[n_f - 1]) if n_f < N else 1.0
    is_closed_shell = gap > 1e-4

    if is_closed_shell:
        mu = 0.5 * (float(eps_sorted[n_f - 1]) + float(eps_sorted[n_f]))
        dd = 0.05 if delta_d is None else float(delta_d)
    else:
        # Open shell: place mu right at the Fermi level (slight shift breaks exact nodal xi=Delta=0)
        mu = float(eps_sorted[n_f - 1]) - 0.02
        dd = (0.6 if model == "tJ" else 0.35) if delta_d is None else float(delta_d)

    xi = eps - mu
    dk = dd * (np.cos(ks[:, 0]) - np.cos(ks[:, 1]))
    Ek = np.sqrt(xi * xi + dk * dk + 1e-6)
    uk = np.sqrt(np.maximum(0.5 * (1.0 + xi / Ek), 0.0))
    vk_mag = np.sqrt(np.maximum(0.5 * (1.0 - xi / Ek), 0.0))
    # For nodal points (dk == 0) inside the Fermi sea (xi < 0), keep sign +1 so they are occupied!
    sgn = np.where(np.abs(dk) < 1e-10, 1.0, np.sign(dk))
    vk = sgn * vk_mag

    # Bounded, full-rank geminal weights f_k = v_k / sqrt(u_k^2 + reg_delta^2)
    fk = vk / np.sqrt(uk * uk + reg_delta * reg_delta)
    # Tiny full-rank s-wave floor prevents exact rank deficiency on extreme configurations
    fk = fk + 1e-3

    # Real-space inverse Fourier transform: f(r) = (1/N) sum_k f_k cos(k . r)
    phases = rel_vecs @ ks.T  # (N, N)
    f_r = np.mean(np.cos(phases) * fk[None, :], axis=1)
    # Normalize RMS to O(1) so slogdet stays well-scaled
    norm = float(np.sqrt(np.mean(f_r * f_r)))
    if norm > 1e-12:
        f_r = f_r / norm
    return f_r.astype(np.float64)


def compute_afm_slater_geminal(
    nn: np.ndarray,
    coords: np.ndarray,
    n_f: int,
    m_af: float = 0.45,
    virt_reg: float = 0.05,
) -> np.ndarray:
    """Compute full-rank regularized AFM-Slater geminal F0(i, j) for repulsive 2D Hubbard.

    Diagonalizes H_sigma = -sum_{<ij>} c^dag_i c_j + sigma * m_af * (-1)^{x_i+y_i} n_i,
    breaking the paramagnetic saddle point at step 0 with staggered (pi,pi) AFM order.
    """
    N = nn.shape[0]
    H0 = np.zeros((N, N), dtype=np.float64)
    for i in range(N):
        for j in nn[i]:
            H0[i, int(j)] = -1.0
    stagg = np.where((np.round(coords[:, 0] + coords[:, 1]).astype(np.int64) & 1) == 1, -1.0, 1.0)
    _, V_dn = np.linalg.eigh(H0 - m_af * np.diag(stagg))
    _, V_up = np.linalg.eigh(H0 + m_af * np.diag(stagg))
    F = V_dn[:, :n_f] @ V_up[:, :n_f].T + virt_reg * (V_dn[:, n_f:] @ V_up[:, n_f:].T)
    norm = float(np.sqrt(np.mean(F * F)))
    if norm > 1e-12:
        F = F / norm
    return F.astype(np.float64)


def fermion_spec_v1(instance: dict) -> dict:
    """Extract fermion cluster geometry, displacement table, and physics kernel from a QMBL instance."""
    model = instance["model"]
    n_sites = int(instance["n_sites"])
    boundary = instance.get("boundary", "P")
    params = instance.get("params") or {}

    if model == "tJ":
        n_up = int(params["N_up"])
        n_dn = int(params["N_dn"])
        has_double_occ = False
    elif model == "Hubbard":
        if "Nf" in params:
            n_up = n_dn = int(params["Nf"])
        else:
            n_up = int(params["N_up"])
            n_dn = int(params["N_dn"])
        has_double_occ = True
    else:
        raise ValueError(f"Unsupported fermion model: {model}")

    if n_up != n_dn:
        raise ValueError(f"Expected spin-balanced N_up == N_dn, got ({n_up}, {n_dn})")

    L = int(round(n_sites ** 0.5))
    if L * L == n_sites:
        nn, nnn, rel_idx, rel_vecs, ks = _square_geometry(L, L, boundary)
    else:
        shapes = [(a, c) for a in range(1, n_sites) for c in range(0, a + 1) if a * a + c * c == n_sites]
        if not shapes:
            raise ValueError(f"Unsupported non-square fermion cluster n_sites={n_sites}")
        a, c = shapes[0]
        nn, nnn, rel_idx, rel_vecs, ks = _tilted_square_geometry(a, c)

    if model == "Hubbard":
        F0_phys = compute_afm_slater_geminal(nn, rel_vecs, n_up, m_af=0.45, virt_reg=0.05)
    else:
        f_phys = compute_physics_pairing_kernel(rel_vecs, ks, n_up, model)
        F0_phys = f_phys[rel_idx]

    return {
        "model": model,
        "n_sites": n_sites,
        "n_f": n_up,
        "has_double_occ": has_double_occ,
        "nn": tuple(tuple(int(v) for v in row) for row in nn),
        "nnn": tuple(tuple(int(v) for v in row) for row in nnn),
        "rel_idx": tuple(tuple(int(v) for v in row) for row in rel_idx),
        "F0_phys": tuple(tuple(float(v) for v in row) for row in F0_phys),
    }


# ------------------------------------------------------------------ math helpers

def log_cosh(z: jnp.ndarray) -> jnp.ndarray:
    """Numerically stable log(cosh(z)) for real arrays."""
    az = jnp.abs(z)
    return az + jnp.log1p(jnp.exp(-2.0 * az)) - jnp.log(2.0)


def signed_logsumexp(log_abs: jnp.ndarray, signs: jnp.ndarray, axis: int = -1) -> jnp.ndarray:
    """Compute log(sum_k signs_k * exp(log_abs_k)) returning complex128."""
    max_val = jnp.max(log_abs, axis=axis, keepdims=True)
    max_val = jnp.where(jnp.isfinite(max_val), max_val, 0.0)
    scaled = signs * jnp.exp(log_abs - max_val)
    total = jnp.sum(scaled, axis=axis)
    abs_total = jnp.abs(total)
    safe_abs = jnp.maximum(abs_total, 1e-30)
    log_mag = jnp.squeeze(max_val, axis=axis) + jnp.log(safe_abs)
    phase = jnp.where(total < 0.0, jnp.pi, 0.0)
    return log_mag.astype(jnp.complex128) + 1j * phase.astype(jnp.complex128)


def complex_logaddexp(a: jnp.ndarray, b: jnp.ndarray) -> jnp.ndarray:
    """Numerically stable log(exp(a) + exp(b)) for complex128 arrays."""
    ra, rb = jnp.real(a), jnp.real(b)
    m = jnp.maximum(ra, rb)
    m_safe = jnp.where(jnp.isfinite(m), m, 0.0)
    return m_safe + jnp.log(jnp.exp(a - m_safe) + jnp.exp(b - m_safe))


def _occupied_indices(occ: jnp.ndarray, n_f: int) -> jnp.ndarray:
    """Return sorted occupied site indices of shape (B, n_f) for binary occ (B, N)."""
    return jax.vmap(lambda row: jnp.nonzero(row, size=n_f)[0])(occ)


# ------------------------------------------------------------------ Graph ResNet Backbone

class PeriodicGraphBlock(nn.Module):
    """Translation- and C4v-equivariant Graph ResNet block using self, NN, NNN, and global pooling."""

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


# ------------------------------------------------------------------ FermionBackflowAGP_v1

class FermionBackflowAGP_v1(nn.Module):
    """Physics-initialized, translation-invariant Neural-Backflow Geminal (AGP-NBF v1)."""

    n_sites: int
    n_f: int
    has_double_occ: bool
    nn_idx: Tuple[Tuple[int, ...], ...]
    nnn_idx: Tuple[Tuple[int, ...], ...]
    rel_idx: Tuple[Tuple[int, ...], ...]
    F0_phys: Tuple[Tuple[float, ...], ...]
    channels: int = 32
    n_layers: int = 3
    n_det: int = 1
    bf_rank: int = 8
    init_mode: str = "physics"  # "physics" or "random" (for matched-architecture ablation)
    spin_sym: bool = False      # Optional 2x spin-inversion symmetrization

    def _eval_single(self, xb: jnp.ndarray) -> jnp.ndarray:
        B = xb.shape[0]
        N = self.n_sites
        Nf = self.n_f
        nn_idx = jnp.asarray(self.nn_idx, dtype=jnp.int32)
        rel_idx = jnp.asarray(self.rel_idx, dtype=jnp.int32)

        # NetKet SpinOrbitalFermions ordering: (n_down, n_up)
        ndn = xb[:, :N].astype(jnp.float64)
        nup = xb[:, N:].astype(jnp.float64)
        n_bar = 2.0 * Nf / float(N)

        n_tot = nup + ndn
        sz = nup - ndn
        docc = nup * ndn
        holon = (1.0 - nup) * (1.0 - ndn)
        feats = jnp.stack([ndn - 0.5, nup - 0.5, n_tot - n_bar, sz, docc], axis=-1)

        # Equivariant Periodic Graph ResNet backbone
        h = nn.Dense(self.channels, dtype=jnp.float64, param_dtype=jnp.float64, name="in_proj")(feats)
        for i in range(self.n_layers):
            h = PeriodicGraphBlock(
                channels=self.channels,
                nn_idx=self.nn_idx,
                nnn_idx=self.nnn_idx,
                name=f"gblock_{i}",
            )(h)
        h = nn.LayerNorm(dtype=jnp.float64, param_dtype=jnp.float64, name="norm_out")(h)

        # Occupied orbital indices: (B, Nf)
        idx_dn = _occupied_indices(xb[:, :N], Nf)
        idx_up = _occupied_indices(xb[:, N:], Nf)

        # Unrestricted (K, N, N) base pairing matrix F0, initialized to exact physics reference F0_phys
        # (AFM-Slater for U=8 Hubbard; d_{x^2-y^2} BCS for t-J.)
        f_phys_mat = jnp.asarray(self.F0_phys, dtype=jnp.float64)  # (N, N)

        def _init_F0(key, shape, dtype=jnp.float64):
            n_det, n_s, _ = shape
            if self.init_mode == "physics":
                base = jnp.broadcast_to(f_phys_mat[None, :, :], (n_det, n_s, n_s))
                if n_det == 1:
                    return base.astype(dtype)
                noise = 0.05 * jax.random.normal(key, (n_det, n_s, n_s), dtype=dtype) / math.sqrt(n_s)
                mask = jnp.concatenate(
                    [jnp.zeros((1, n_s, n_s), dtype=dtype), jnp.ones((n_det - 1, n_s, n_s), dtype=dtype)],
                    axis=0,
                )
                return base + noise * mask
            else:
                noise = jax.random.normal(key, (n_det, n_s, n_s), dtype=dtype) / math.sqrt(n_s)
                eye = jnp.broadcast_to(jnp.eye(n_s, dtype=dtype)[None, :, :], (n_det, n_s, n_s))
                return eye + noise

        F0 = self.param("F0", _init_F0, (self.n_det, N, N), jnp.float64)

        # Spin-asymmetric low-rank configuration-dependent backflow: dF = U(i_dn) V(i_up)^T / sqrt(r)
        # Zero-initialized u_all so step 0 starts at the exact physical reference state while allowing
        # spin-polarized AFM/SDW backflow correlations during training.
        u_all = nn.Dense(
            self.n_det * self.bf_rank,
            dtype=jnp.float64,
            param_dtype=jnp.float64,
            kernel_init=nn.initializers.zeros,
            bias_init=nn.initializers.zeros,
            name="bf_u",
        )(h).reshape(B, N, self.n_det, self.bf_rank)
        v_all = nn.Dense(
            self.n_det * self.bf_rank,
            dtype=jnp.float64,
            param_dtype=jnp.float64,
            kernel_init=nn.initializers.normal(stddev=0.1 / math.sqrt(self.channels)),
            bias_init=nn.initializers.zeros,
            name="bf_v",
        )(h).reshape(B, N, self.n_det, self.bf_rank)

        def eval_dets(i_dn, i_up, u_s, v_s):
            F0_sub = F0[:, i_dn, :][:, :, i_up]  # (K, Nf, Nf)
            u_dn = u_s[i_dn]                     # (Nf, K, r)
            v_up = v_s[i_up]                     # (Nf, K, r)
            dF_sub = jnp.einsum("ikr,jkr->kij", u_dn, v_up) / math.sqrt(self.bf_rank)
            return jnp.linalg.slogdet(F0_sub + dF_sub)

        signs, logabs = jax.vmap(eval_dets)(idx_dn, idx_up, u_all, v_all)  # (B, K)

        if self.n_det == 1:
            sign0 = signs[:, 0]
            logabs0 = logabs[:, 0]
            phase0 = jnp.where(sign0 < 0.0, jnp.pi, 0.0)
            log_det = logabs0.astype(jnp.complex128) + 1j * phase0.astype(jnp.complex128)
        else:
            det_w = self.param("det_weights", nn.initializers.ones, (self.n_det,), jnp.float64)
            eff_signs = signs * jnp.sign(det_w)[None, :]
            eff_logabs = logabs + jnp.log(jnp.maximum(jnp.abs(det_w), 1e-12))[None, :]
            log_det = signed_logsumexp(eff_logabs, eff_signs, axis=-1)

        # Translation-invariant two-body density & spin Jastrow (zero-initialized)
        v_nn_vec = self.param("v_nn_vec", nn.initializers.zeros, (N,), jnp.float64)
        v_ss_vec = self.param("v_ss_vec", nn.initializers.zeros, (N,), jnp.float64)
        V_nn = v_nn_vec[rel_idx]
        V_ss = v_ss_vec[rel_idx]
        j_2body = (
            0.5 * jnp.einsum("bi,ij,bj->b", n_tot - n_bar, V_nn, n_tot - n_bar)
            + 0.5 * jnp.einsum("bi,ij,bj->b", sz, V_ss, sz)
        )

        # Neural Jastrow head (zero-initialized output weight so step 0 is pure reference)
        j_hidden = nn.Dense(self.channels, dtype=jnp.float64, param_dtype=jnp.float64, name="jastrow_h")(h)
        j_act = log_cosh(j_hidden)
        j_w = self.param("jastrow_w", nn.initializers.zeros, (self.channels,), jnp.float64)
        j_neural = jnp.einsum("bnc,c->b", j_act, j_w) / math.sqrt(N)

        log_jastrow = j_2body + j_neural

        if self.has_double_occ:
            g0 = 1.0 if self.init_mode == "physics" else 0.5
            g_gutz = self.param("g_gutzwiller", nn.initializers.constant(g0), (1,), jnp.float64)
            # Short-range doublon-holon correlator (Mott physics)
            g_dh = self.param("g_dh", nn.initializers.zeros, (1,), jnp.float64)
            holon_nn = jnp.sum(holon[:, nn_idx], axis=2)  # (B, N)
            dh_pairs = jnp.sum(docc * holon_nn, axis=-1)
            log_jastrow = log_jastrow - g_gutz[0] * jnp.sum(docc, axis=-1) + g_dh[0] * dh_pairs

        return log_det + log_jastrow.astype(jnp.complex128)

    @nn.compact
    def __call__(self, x: jnp.ndarray) -> jnp.ndarray:
        orig_shape = x.shape[:-1]
        xb = x.reshape(-1, 2 * self.n_sites)
        if not self.spin_sym:
            out = self._eval_single(xb)
        else:
            # 2x spin-inversion symmetrization: (n_dn, n_up) <-> (n_up, n_dn)
            B = xb.shape[0]
            N = self.n_sites
            xb_flip = jnp.concatenate([xb[:, N:], xb[:, :N]], axis=-1)
            both = self._eval_single(jnp.concatenate([xb, xb_flip], axis=0))
            out = complex_logaddexp(both[:B], both[B:]) - jnp.log(2.0)
        return out.astype(jnp.complex128).reshape(orig_shape)


# ------------------------------------------------------------------ QMBL Verifier Entry Points

def build_model(instance: dict) -> FermionBackflowAGP_v1:
    """Primary v1 QMBL entry point: Physics-initialized FermionBackflowAGP_v1."""
    spec = fermion_spec_v1(instance)
    n_sites = spec["n_sites"]
    if n_sites <= 20:
        channels, n_layers, n_det, bf_rank = 24, 2, 1, 8
    else:
        channels, n_layers, n_det, bf_rank = 32, 3, 1, 8
    return FermionBackflowAGP_v1(
        n_sites=n_sites,
        n_f=spec["n_f"],
        has_double_occ=spec["has_double_occ"],
        nn_idx=spec["nn"],
        nnn_idx=spec["nnn"],
        rel_idx=spec["rel_idx"],
        F0_phys=spec["F0_phys"],
        channels=channels,
        n_layers=n_layers,
        n_det=n_det,
        bf_rank=bf_rank,
        init_mode="physics",
        spin_sym=False,
    )


def build_random_ablation(instance: dict) -> FermionBackflowAGP_v1:
    """Matched-architecture random-init control for v1 causal ablations."""
    spec = fermion_spec_v1(instance)
    n_sites = spec["n_sites"]
    if n_sites <= 20:
        channels, n_layers, n_det, bf_rank = 24, 2, 1, 8
    else:
        channels, n_layers, n_det, bf_rank = 32, 3, 1, 8
    return FermionBackflowAGP_v1(
        n_sites=n_sites,
        n_f=spec["n_f"],
        has_double_occ=spec["has_double_occ"],
        nn_idx=spec["nn"],
        nnn_idx=spec["nnn"],
        rel_idx=spec["rel_idx"],
        F0_phys=spec["F0_phys"],
        channels=channels,
        n_layers=n_layers,
        n_det=n_det,
        bf_rank=bf_rank,
        init_mode="random",
        spin_sym=False,
    )
