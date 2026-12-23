"""Pure-JAX MPS wavefunction evaluator for QMBL fermion instances (Hchain/Hsheet).

Usage with QMBL verifier:
    --state jax:mps_jax.py:build --params state.npz

Expects `state.npz` containing array `A` of shape `(N, 4, chi, chi)` (float64 or complex128),
representing a dense zero-padded MPS in chain order `0..N-1` with local basis
`[0: empty, 1: up, 2: down, 3: up+down]`, where boundary bonds `chi_0 = 1` and `chi_N = 1`
live at index 0 of axis 2 (site 0) and axis 3 (site N-1).

Input `x` has shape `(..., 2 * N)` in NetKet `SpinOrbitalFermions` order:
`x[..., :N]` = spin-down occupations, `x[..., N:]` = spin-up occupations.
"""

import jax
import jax.numpy as jnp


def build():
    MAX_CHUNK = 16384

    def _eval_batch(A_gemm, chi, n_sites, xf_chunk):
        n_dn = jnp.rint(xf_chunk[:, :n_sites]).astype(jnp.int32)
        n_up = jnp.rint(xf_chunk[:, n_sites:]).astype(jnp.int32)

        # Local basis index: 0=empty, 1=up, 2=dn, 3=up+dn
        occ_idx = n_up + 2 * n_dn  # (B, N)

        # Fermion sign between chain order (0_up, 0_dn, 1_up, 1_dn, ...) and
        # NetKet SpinOrbitalFermions order (0_dn, ..., (N-1)_dn, 0_up, ..., (N-1)_up):
        # inversions = sum_{i <= j} n_{i,up} * n_{j,dn} = sum_j n_{j,dn} * cumsum(n_up)_j
        inv = jnp.sum(n_dn * jnp.cumsum(n_up, axis=1), axis=1)
        fermion_phase = jnp.where((inv & 1) == 1, jnp.pi, 0.0)

        # Sequential MPS contraction with per-site rescaling for numerical stability.
        # Compute v @ A_k for all 4 local states at once via a single BLAS GEMM:
        # (B, chi) @ (chi, 4 * chi) -> (B, 4, chi), then gather s_k.
        # This avoids allocating (B, chi, chi) and cuts memory by chi/4 (16x at chi=64).
        batch_size = xf_chunk.shape[0]
        v0 = jnp.zeros((batch_size, chi), dtype=A_gemm.dtype).at[:, 0].set(1.0)
        log_scale0 = jnp.zeros((batch_size,), dtype=jnp.float64)

        def step(carry, inputs):
            v, log_scale = carry
            A_k_mat, s_k = inputs  # A_k_mat: (chi, 4*chi), s_k: (B,)
            all_next = (v @ A_k_mat).reshape(batch_size, 4, chi)
            v_next = jnp.take_along_axis(all_next, s_k[:, None, None], axis=1)[:, 0, :]
            nrm = jnp.linalg.norm(v_next, axis=1)
            safe_nrm = jnp.where(nrm > 0.0, nrm, 1.0)
            v_next = v_next / safe_nrm[:, None]
            log_scale = log_scale + jnp.where(nrm > 0.0, jnp.log(safe_nrm), 0.0)
            return (v_next, log_scale), None

        (v_final, log_scale), _ = jax.lax.scan(
            step, (v0, log_scale0), (A_gemm, occ_idx.T)
        )
        amp = v_final[:, 0]
        abs_amp = jnp.abs(amp)
        # Floor exact zeros at -150.0 (amp ~ 7e-66) instead of -inf so
        # qrec_verify's `np.exp(lp - l0)` never hits `-inf - (-inf) = NaN`
        # and Metropolis `exp(2*(lp - l0))` never overflows float64 (max exp ~ 709).
        safe_abs = jnp.where(abs_amp > 0.0, abs_amp, 1.0)
        log_abs = jnp.where(abs_amp > 0.0, jnp.maximum(log_scale + jnp.log(safe_abs), -150.0), -150.0)
        amp_phase = jnp.angle(amp.astype(jnp.complex128))
        return log_abs.astype(jnp.complex128) + 1j * (amp_phase + fermion_phase)

    def apply_fn(params, x):
        A = jnp.asarray(params["A"])  # (N, 4, chi, chi)
        n_sites = A.shape[0]
        chi = A.shape[2]

        orig_shape = x.shape[:-1]
        xf = x.reshape(-1, 2 * n_sites)
        A_gemm = jnp.transpose(A, (0, 2, 1, 3)).reshape(n_sites, chi, 4 * chi)

        batch_size = xf.shape[0]
        # Internal mini-batching for large concrete batches (e.g. Hchain has ~30,821
        # connected configs per sample, so even chunk_size=16 yields ~493k configs).
        # Keeping each chunk <= 16384 bounds peak intermediate memory to ~34 MB.
        # Symbolic batch dims (during jax.export) take the direct branch cleanly.
        if isinstance(batch_size, int) and batch_size > MAX_CHUNK:
            rem = batch_size % MAX_CHUNK
            pad = (MAX_CHUNK - rem) % MAX_CHUNK
            if pad:
                xf_pad = jnp.pad(xf, ((0, pad), (0, 0)), mode="edge")
            else:
                xf_pad = xf
            chunks = xf_pad.reshape(-1, MAX_CHUNK, 2 * n_sites)

            def scan_chunk(_, chunk):
                return None, _eval_batch(A_gemm, chi, n_sites, chunk)

            _, out_chunks = jax.lax.scan(scan_chunk, None, chunks)
            log_psi = out_chunks.reshape(-1)[:batch_size]
        else:
            log_psi = _eval_batch(A_gemm, chi, n_sites, xf)

        return log_psi.reshape(orig_shape)

    return apply_fn
