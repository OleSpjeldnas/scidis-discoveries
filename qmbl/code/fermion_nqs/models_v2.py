"""FermionHubbard_v2: closed-shell Fermi-sea AGP + bounded Jastrows + optional neural backflow (Target 5).

v2 fixes for Hubbard/square_64_P_25_8 (8x8 PBC, N_up = N_dn = 25, U = 8). The v1 module
(models_v1.py) is left untouched; Target 4 (t-J) keeps using it.

1. Reference state: N_up = N_dn = 25 is a closed shell on the 8x8 torus (gap 0.586 t). The
   pairing function is the paramagnetic Fermi sea f(r) = sum_{k in FS} cos(k . r), so
   det F[i_dn, i_up] = det Phi[i_dn] * det Phi[i_up] exactly at step 0 (no virt_reg admixture,
   no AFM symmetry breaking).
2. Translation-invariant, inversion-symmetric (singlet) pairing f(r): N = 64 parameters.
3. Bounded correlation factors: Gutzwiller g * D (warm-started), C4v-shell density-density and
   spin-spin Jastrows (r != 0), isolated-doublon / isolated-holon counts (each in [0, N]).
4. Optional neural part (neural=True, Stage B): equivariant graph ResNet feeding a zero-initialised
   symmetric low-rank backflow dF_ij(x) = (u_i v_j + v_i u_j) / (2 sqrt(r)) and a zero-initialised
   neural Jastrow, so the Stage-A optimum is reproduced exactly when the neural part is switched on.
5. Optional 2x spin-flip projection (spin_sym=True).

Verifier entry points: build_model (neural, no projection), build_model_spinsym (neural + spin-flip
projection), build_stage_a (physical parameters only; training warm-up).
"""

from __future__ import annotations

import math
from typing import Tuple

import flax.linen as nn
import jax
import jax.numpy as jnp
import numpy as np

from models_v1 import (
    PeriodicGraphBlock,
    _occupied_indices,
    _square_geometry,
    complex_logaddexp,
    compute_physics_pairing_kernel,
    log_cosh,
)


# ------------------------------------------------------------------ spec

def _fermi_sea_pairing(rel_vecs: np.ndarray, ks: np.ndarray, n_f: int) -> np.ndarray | None:
    """f(r) = sum_{k in FS} cos(k . r) / norm for a closed shell; None if n_f is an open shell."""
    eps = -2.0 * (np.cos(ks[:, 0]) + np.cos(ks[:, 1]))
    order = np.argsort(eps, kind="stable")
    if n_f >= len(eps) or eps[order[n_f]] - eps[order[n_f - 1]] < 1e-6:
        return None
    occ = order[:n_f]
    f_r = np.cos(rel_vecs @ ks[occ].T).sum(axis=1)
    return f_r / np.sqrt(np.mean(f_r * f_r))


def fermion_spec_v2(instance: dict) -> dict:
    """Geometry, symmetry tables and the closed-shell Fermi-sea pairing for an L x L Hubbard instance."""
    if instance["model"] != "Hubbard":
        raise ValueError("models_v2 targets the Hubbard model (t-J stays on models_v1)")
    n_sites = int(instance["n_sites"])
    params = instance.get("params") or {}
    if "Nf" in params:
        n_up = n_dn = int(params["Nf"])
    else:
        n_up, n_dn = int(params["N_up"]), int(params["N_dn"])
    if n_up != n_dn:
        raise ValueError(f"Expected spin-balanced N_up == N_dn, got ({n_up}, {n_dn})")
    L = int(round(n_sites ** 0.5))
    if L * L != n_sites or instance.get("boundary", "P") != "P":
        raise ValueError("models_v2 supports periodic L x L square clusters only")

    nn_, nnn_, rel_idx, rel_vecs, ks = _square_geometry(L, L, "P")
    f_r = _fermi_sea_pairing(rel_vecs, ks, n_up)
    if f_r is None:  # open shell: fall back to the regularised d-wave BCS kernel
        f_r = compute_physics_pairing_kernel(rel_vecs, ks, n_up, "Hubbard")

    # Inversion partner of each displacement and C4v shells (excluding r = 0)
    dxy = rel_vecs.astype(np.int64)
    neg = np.array([((-dx) % L) * L + ((-dy) % L) for dx, dy in dxy], dtype=np.int32)
    keys = [tuple(sorted((min(dx, L - dx), min(dy, L - dy)))) for dx, dy in dxy]
    shell_keys = sorted(set(keys) - {(0, 0)}, key=lambda k: (k[0] ** 2 + k[1] ** 2, k))
    shell_of = np.array([shell_keys.index(k) if k != (0, 0) else -1 for k in keys], dtype=np.int32)

    return {
        "n_sites": n_sites,
        "n_f": n_up,
        "nn": tuple(tuple(int(v) for v in row) for row in nn_),
        "nnn": tuple(tuple(int(v) for v in row) for row in nnn_),
        "rel_idx": tuple(tuple(int(v) for v in row) for row in rel_idx),
        "neg_idx": tuple(int(v) for v in neg),
        "shell_of": tuple(int(v) for v in shell_of),
        "n_shells": len(shell_keys),
        "f_init": tuple(float(v) for v in f_r),
    }


# ------------------------------------------------------------------ model

class FermionHubbard_v2(nn.Module):
    """Translation-invariant Fermi-sea AGP x (Gutzwiller, shell Jastrows, doublon-holon) [x neural backflow]."""

    n_sites: int
    n_f: int
    nn_idx: Tuple[Tuple[int, ...], ...]
    nnn_idx: Tuple[Tuple[int, ...], ...]
    rel_idx: Tuple[Tuple[int, ...], ...]
    neg_idx: Tuple[int, ...]
    shell_of: Tuple[int, ...]
    n_shells: int
    f_init: Tuple[float, ...]
    g_init: float = 1.25
    neural: bool = True
    channels: int = 32
    n_layers: int = 3
    bf_rank: int = 8
    spin_sym: bool = False

    def _eval_single(self, xb: jnp.ndarray) -> jnp.ndarray:
        B = xb.shape[0]
        N, Nf = self.n_sites, self.n_f
        nn_idx = jnp.asarray(self.nn_idx, dtype=jnp.int32)
        rel_idx = jnp.asarray(self.rel_idx, dtype=jnp.int32)
        neg_idx = jnp.asarray(self.neg_idx, dtype=jnp.int32)
        shell_of = np.asarray(self.shell_of, dtype=np.int32)

        # NetKet SpinOrbitalFermions ordering: (n_down, n_up)
        ndn = xb[:, :N].astype(jnp.float64)
        nup = xb[:, N:].astype(jnp.float64)
        n_bar = 2.0 * Nf / float(N)
        n_tot = nup + ndn
        sz = nup - ndn
        docc = nup * ndn
        holon = (1.0 - nup) * (1.0 - ndn)

        idx_dn = _occupied_indices(xb[:, :N], Nf)
        idx_up = _occupied_indices(xb[:, N:], Nf)

        # Inversion-symmetric (singlet) translation-invariant pairing f(r)
        f_raw = jnp.asarray(self.param("f_r", lambda k, s: jnp.asarray(self.f_init, dtype=jnp.float64), (N,)))
        f_sym = 0.5 * (f_raw + f_raw[neg_idx])
        F0 = f_sym[rel_idx]  # (N, N), symmetric

        if self.neural:
            feats = jnp.stack([ndn - 0.5, nup - 0.5, n_tot - n_bar, sz, docc], axis=-1)
            h = nn.Dense(self.channels, dtype=jnp.float64, param_dtype=jnp.float64, name="in_proj")(feats)
            for i in range(self.n_layers):
                h = PeriodicGraphBlock(
                    channels=self.channels, nn_idx=self.nn_idx, nnn_idx=self.nnn_idx, name=f"gblock_{i}"
                )(h)
            h = nn.LayerNorm(dtype=jnp.float64, param_dtype=jnp.float64, name="norm_out")(h)
            u_all = nn.Dense(
                self.bf_rank, dtype=jnp.float64, param_dtype=jnp.float64,
                kernel_init=nn.initializers.zeros, bias_init=nn.initializers.zeros, name="bf_u",
            )(h)
            v_all = nn.Dense(
                self.bf_rank, dtype=jnp.float64, param_dtype=jnp.float64,
                kernel_init=nn.initializers.normal(stddev=0.1 / math.sqrt(self.channels)),
                bias_init=nn.initializers.zeros, name="bf_v",
            )(h)

            def eval_det(i_dn, i_up, u_s, v_s):
                sub = F0[i_dn, :][:, i_up]
                dF = (u_s[i_dn] @ v_s[i_up].T + v_s[i_dn] @ u_s[i_up].T) / (2.0 * math.sqrt(self.bf_rank))
                return jnp.linalg.slogdet(sub + dF)

            sign, logabs = jax.vmap(eval_det)(idx_dn, idx_up, u_all, v_all)
        else:
            sign, logabs = jax.vmap(lambda a, b: jnp.linalg.slogdet(F0[a, :][:, b]))(idx_dn, idx_up)

        log_det = logabs.astype(jnp.complex128) + 1j * jnp.where(sign < 0.0, jnp.pi, 0.0).astype(jnp.complex128)

        # Gutzwiller (warm-started) + C4v-shell density/spin Jastrows (r != 0)
        g_gutz = self.param("g_gutzwiller", nn.initializers.constant(self.g_init), (1,), jnp.float64)
        v_nn_sh = jnp.asarray(self.param("v_nn_shell", nn.initializers.zeros, (self.n_shells,), jnp.float64))
        v_ss_sh = jnp.asarray(self.param("v_ss_shell", nn.initializers.zeros, (self.n_shells,), jnp.float64))
        mask = jnp.asarray(shell_of >= 0, dtype=jnp.float64)
        sidx = jnp.asarray(np.maximum(shell_of, 0), dtype=jnp.int32)
        V_nn = (v_nn_sh[sidx] * mask)[rel_idx]
        V_ss = (v_ss_sh[sidx] * mask)[rel_idx]
        dn_ = n_tot - n_bar
        j_2body = 0.5 * jnp.einsum("bi,ij,bj->b", dn_, V_nn, dn_) + 0.5 * jnp.einsum("bi,ij,bj->b", sz, V_ss, sz)

        # Bounded doublon-holon factor resolved by neighbour count: a doublon with k holon neighbours
        # (a holon with k doublon neighbours) gets -g_dh[0, k] (-g_dh[1, k]), k = 0..3. k = 0 is the
        # isolated doublon / holon; k = 4 is dropped (a constant over k duplicates the Gutzwiller term).
        g_dh = jnp.asarray(self.param("g_dh", nn.initializers.zeros, (2, 4), jnp.float64))
        n_h_nb = jnp.sum(holon[:, nn_idx], axis=2).astype(jnp.int32)
        n_d_nb = jnp.sum(docc[:, nn_idx], axis=2).astype(jnp.int32)
        w_d = jnp.concatenate([g_dh[0], jnp.zeros((1,), jnp.float64)])[n_h_nb]
        w_h = jnp.concatenate([g_dh[1], jnp.zeros((1,), jnp.float64)])[n_d_nb]
        dh_term = jnp.sum(docc * w_d + holon * w_h, axis=-1)

        log_j = j_2body - g_gutz[0] * jnp.sum(docc, axis=-1) - dh_term

        if self.neural:
            j_hidden = nn.Dense(self.channels, dtype=jnp.float64, param_dtype=jnp.float64, name="jastrow_h")(h)
            j_w = self.param("jastrow_w", nn.initializers.zeros, (self.channels,), jnp.float64)
            log_j = log_j + jnp.einsum("bnc,c->b", log_cosh(j_hidden), j_w) / math.sqrt(N)

        return log_det + log_j.astype(jnp.complex128)

    @nn.compact
    def __call__(self, x: jnp.ndarray) -> jnp.ndarray:
        orig_shape = x.shape[:-1]
        xb = x.reshape(-1, 2 * self.n_sites)
        if not self.spin_sym:
            out = self._eval_single(xb)
        else:
            B, N = xb.shape[0], self.n_sites
            xb_flip = jnp.concatenate([xb[:, N:], xb[:, :N]], axis=-1)
            both = self._eval_single(jnp.concatenate([xb, xb_flip], axis=0))
            out = complex_logaddexp(both[:B], both[B:]) - jnp.log(2.0)
        return out.astype(jnp.complex128).reshape(orig_shape)


PHYSICAL_PARAMS = ("f_r", "g_gutzwiller", "v_nn_shell", "v_ss_shell", "g_dh")


def _build(instance: dict, neural: bool, spin_sym: bool) -> FermionHubbard_v2:
    spec = fermion_spec_v2(instance)
    small = spec["n_sites"] <= 20
    return FermionHubbard_v2(
        n_sites=spec["n_sites"],
        n_f=spec["n_f"],
        nn_idx=spec["nn"],
        nnn_idx=spec["nnn"],
        rel_idx=spec["rel_idx"],
        neg_idx=spec["neg_idx"],
        shell_of=spec["shell_of"],
        n_shells=spec["n_shells"],
        f_init=spec["f_init"],
        neural=neural,
        channels=24 if small else 32,
        n_layers=2 if small else 3,
        bf_rank=8,
        spin_sym=spin_sym,
    )


# ------------------------------------------------------------------ QMBL verifier entry points

def build_model(instance: dict) -> FermionHubbard_v2:
    """Primary v2 entry point (Stage B/C architecture, no spin projection)."""
    return _build(instance, neural=True, spin_sym=False)


def build_model_spinsym(instance: dict) -> FermionHubbard_v2:
    """Same parameters as build_model, with the 2x spin-flip projection."""
    return _build(instance, neural=True, spin_sym=True)


def build_stage_a(instance: dict) -> FermionHubbard_v2:
    """Stage A: physical parameters only (f(r), Gutzwiller, shell Jastrows, doublon-holon)."""
    return _build(instance, neural=False, spin_sym=False)
