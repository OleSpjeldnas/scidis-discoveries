import NoisyGmeThm1.Graph
import NoisyGmeThm1.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorem 1 (self-contained, `c = log₂ 5`)

This module formalizes §7 of the accompanying proof:
1. Visibility threshold `p₀ = 3 / √10` (`p₀² = 9/10`, `1/(d+1) < p₀ < 1` for all `d ≥ 2`).
2. Auxiliary inequality `3 t³ ≤ (4/3)^{t/2}` for every power of two `t = 2^s ≥ 128`.
3. Parameter rule `(C)`: `k² (5^r + 2) 3^{2^r} < 10 · 4^{2^r}`, existence and minimality of `r(k)`,
   and `m(k) = 5^{r(k)} + 2`.
4. Degree bound `δ_max(G_n) ≤ 15 · max(128, 4 log_{4/3} |G_n|)^{log₂ 5} + 5`.
5. **Theorem 1**: explicit connected sequence `G_n = G(n + 2, m(n + 2))` with `|G_n| → ∞`,
   the degree bound above, and `σ_d(G_n, p)` both a valid density matrix and GME for every
   `d ≥ 2`, every `p ∈ [p₀, 1]`, and every `n ≥ 1`.
6. Nonvacuity witnesses:
   - `witness_cliqueChain_3_3`: `G(3, 3)` is connected, `|V| = 9`, `δ_max = 8`.
   - `witness_rParam_3`: `r(3) = 5`, `m(3) = 3127` (matching the certificate in `proof.md` §7).
-/

open scoped Matrix ComplexOrder BigOperators
open Matrix Filter

namespace NoisyGmeThm1
set_option maxHeartbeats 600000
/-- The explicit graph sequence `G_n := G(n + 2, m(n + 2))`. -/
noncomputable abbrev Gseq (n : ℕ) : SimpleGraph (GVert (n + 2) (mParam (n + 2))) :=
  cliqueChain (n + 2) (mParam (n + 2))

/-- Exact degree bound of Theorem 1:
`δ_max(G(k, m(k))) ≤ 15 · max(128, 4 log_{4/3} |G(k, m(k))|)^{log₂ 5} + 5`. -/
theorem maxDegree_bound {k : ℕ} (hk : 3 ≤ k) :
    ((cliqueChain k (mParam k)).maxDegree : ℝ) ≤
      15 * (max 128 (4 * Real.log ((Fintype.card (GVert k (mParam k)) : ℕ) : ℝ) /
        Real.log (4 / 3))) ^ (Real.log 5 / Real.log 2) + 5 := by
  have hr1 : 1 ≤ rParam k := rParam_pos k
  have hm3 : 3 ≤ mParam k := by
    unfold mParam
    have : 1 ≤ 5 ^ rParam k := Nat.one_le_pow _ _ (by omega)
    omega
  rw [cliqueChain_maxDegree hk hm3, card_GVert]
  have hdeg : ((3 * mParam k - 1 : ℕ) : ℝ) = 15 * (5 : ℝ) ^ (rParam k - 1) + 5 := by
    unfold mParam
    have h5r : 5 ^ rParam k = 5 * 5 ^ (rParam k - 1) := by
      conv_lhs => rw [show rParam k = (rParam k - 1) + 1 by omega, pow_succ]
      ring
    rw [h5r]
    have : 3 * (5 * 5 ^ (rParam k - 1) + 2) - 1 = 15 * 5 ^ (rParam k - 1) + 5 := by omega
    rw [this]; push_cast; ring
  rw [hdeg]
  have hrpow_eq : (5 : ℝ) ^ (rParam k - 1) =
      (((2 ^ (rParam k - 1) : ℕ) : ℝ)) ^ (Real.log 5 / Real.log 2) := by
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_def_of_pos (by positivity), Real.log_pow,
      show ↑(rParam k - 1) * Real.log 2 * (Real.log 5 / Real.log 2) =
        ↑(rParam k - 1) * Real.log 5 by field_simp,
      ← Real.log_pow, Real.exp_log (by positivity)]
  rw [hrpow_eq]
  have hexp_nn : 0 ≤ Real.log 5 / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have ht_le := tParam_le_max hk
  gcongr

/-! ## 4. Theorem 1 (headline statement) -/

private theorem gme_exists_protocol {V : Type} [Fintype V] [LinearOrder V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    (hN : 2 ≤ Fintype.card V) (σ : Matrix (∀ v, H v) (∀ v, H v) ℂ)
    (err : ℝ) (he : err < 1 / (Fintype.card V : ℝ))
    (hproto : ∀ pr : {pr : V × V // pr.1 < pr.2},
      ∃ Λ : Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ]
            Matrix (∀ v, pairSpace pr.1.1 pr.1.2 v) (∀ v, pairSpace pr.1.1 pr.1.2 v) ℂ,
        IsLOCC Λ ∧ 1 - err ≤ bellFid (pairOut (ne_of_lt pr.2) (Λ σ))) :
    GME σ := by
  choose Λ hlocc hfid using hproto
  exact gme_of_pairFid_gt hN Λ hlocc (fun pr => lt_of_lt_of_le (sub_lt_sub_left he 1) (hfid pr))

private theorem err_lt {k : ℕ} (hk : 3 ≤ k) :
    ((k : ℝ) - 1) * epsConc (9/10) (rParam k) < 1 / (Fintype.card (GVert k (mParam k)) : ℝ) := by
  rw [card_GVert, Nat.cast_mul]
  let ρ := rParam k
  let m := mParam k
  have hm3 : 3 ≤ m := Nat.add_le_add_right (Nat.one_le_pow _ _ (by decide)) 2
  have heps := epsConc_nine_tenths ρ
  have hcond := rParam_spec k
  have hcond_r : (k : ℝ) ^ 2 * (m : ℝ) * (3 : ℝ) ^ (2 ^ ρ) < 10 * (4 : ℝ) ^ (2 ^ ρ) := by
    change k ^ 2 * m * 3 ^ (2 ^ ρ) < 10 * 4 ^ (2 ^ ρ) at hcond
    exact_mod_cast hcond
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (2 ^ ρ) := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hlt1 : (3 / 4 : ℝ) ^ (2 ^ ρ) / 10 < 1 / ((k : ℝ) ^ 2 * (m : ℝ)) := by
    rw [div_pow, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hlt2 : ((k : ℝ) - 1) * epsConc (9 / 10) ρ < 1 / ((k : ℝ) * (m : ℝ)) := by
    calc ((k : ℝ) - 1) * epsConc (9 / 10) ρ
        ≤ ((k : ℝ) - 1) * ((3 / 4 : ℝ) ^ (2 ^ ρ) / 10) := by gcongr
      _ < ((k : ℝ) - 1) * (1 / ((k : ℝ) ^ 2 * (m : ℝ))) := by gcongr
      _ = ((k : ℝ) - 1) / ((k : ℝ) ^ 2 * (m : ℝ)) := by ring
      _ < (k : ℝ) / ((k : ℝ) ^ 2 * (m : ℝ)) := by gcongr; linarith
      _ = 1 / ((k : ℝ) * (m : ℝ)) := by field_simp
  exact hlt2

private theorem protocol_gme {k d ρ : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d) (hρ : 1 ≤ ρ)
    {p : ℝ} (hp0 : p0 ≤ p) (hp1 : p ≤ 1)
    (herr : ((k : ℝ) - 1) * epsConc (9/10) ρ < 1 / (Fintype.card (GVert k (5 ^ ρ + 2)) : ℝ)) :
    IsDensity (networkState (cliqueChain k (5 ^ ρ + 2)) d p) ∧
    GME (networkState (cliqueChain k (5 ^ ρ + 2)) d p) := by
  have hm3 : 3 ≤ 5 ^ ρ + 2 := Nat.add_le_add_right (Nat.one_le_pow _ _ (by decide)) 2
  have hN : 2 ≤ Fintype.card (GVert k (5 ^ ρ + 2)) := by
    rw [card_GVert]
    nlinarith
  exact ⟨networkState_isDensity _ (d := d) (by omega) (le_trans p0_pos.le hp0) hp1,
    gme_exists_protocol (H := netSpace (cliqueChain k (5 ^ ρ + 2)) d) hN
      (networkState (cliqueChain k (5 ^ ρ + 2)) d p) _ herr
      (fun pr => lemma_6_2 (k := k) (ρ := ρ) (by omega) hρ hd hp0 hp1
        (i := pr.1.1) (j := pr.1.2) (ne_of_lt pr.2))⟩

/-- For every `k ≥ 3`, `d ≥ 2`, and `p ∈ [p₀, 1]`, the network state `σ_d(G(k, m(k)), p)` is a
valid density matrix and is genuinely multipartite entangled (GME). -/
theorem cliqueChain_mParam_gme {k d : ℕ} (hk : 3 ≤ k) (hd : 2 ≤ d)
    {p : ℝ} (hp0 : p0 ≤ p) (hp1 : p ≤ 1) :
    IsDensity (networkState (cliqueChain k (mParam k)) d p) ∧
    GME (networkState (cliqueChain k (mParam k)) d p) := by
  exact protocol_gme hk hd (rParam_pos k) hp0 hp1 (err_lt hk)

/-- **Theorem 1 (self-contained, `c = log₂ 5`).**
The explicit graph sequence `G_n = G(n + 2, m(n + 2))` (`n ≥ 1`) satisfies:
1. every `G_n` is connected;
2. `|G_n| → ∞`;
3. `δ_max(G_n) ≤ 15 · max(128, 4 log_{4/3} |G_n|)^{log₂ 5} + 5`;
4. for every local dimension `d ≥ 2`, `1/(d+1) < p₀ < 1`;
5. for every `d ≥ 2`, every `p ∈ [p₀, 1]`, and every `n ≥ 1`, `σ_d(G_n, p)` is a valid density
   matrix and is genuinely multipartite entangled (GME). -/
theorem theorem_1 :
    (∀ n : ℕ, 1 ≤ n → (Gseq n).Connected) ∧
    Tendsto (fun n : ℕ => Fintype.card (GVert (n + 2) (mParam (n + 2)))) atTop atTop ∧
    (∀ n : ℕ, 1 ≤ n →
      ((Gseq n).maxDegree : ℝ) ≤
        15 * (max 128 (4 * Real.log ((Fintype.card (GVert (n + 2) (mParam (n + 2))) : ℕ) : ℝ) /
          Real.log (4 / 3))) ^ (Real.log 5 / Real.log 2) + 5) ∧
    (∀ d : ℕ, 2 ≤ d → 1 / ((d : ℝ) + 1) < p0 ∧ p0 < 1) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ p : ℝ, p0 ≤ p → p ≤ 1 → ∀ n : ℕ, 1 ≤ n →
      IsDensity (networkState (Gseq n) d p) ∧ GME (networkState (Gseq n) d p)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hm : 1 ≤ mParam (n + 2) := by unfold mParam; exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _)
    exact cliqueChain_connected (by omega) hm
  · refine tendsto_atTop_mono (fun n => ?_) (show Tendsto (fun n : ℕ => n + 2) atTop atTop from tendsto_atTop_mono (fun n => Nat.le_add_right n 2) tendsto_id)
    rw [card_GVert]
    have hm : 1 ≤ mParam (n + 2) := by unfold mParam; exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _)
    exact Nat.le_mul_of_pos_right (n + 2) hm
  · intro n hn
    exact maxDegree_bound (k := n + 2) (by omega)
  · intro d hd
    exact ⟨inv_succ_lt_p0 hd, p0_lt_one⟩
  · intro d hd p hp0 hp1 n hn
    exact cliqueChain_mParam_gme (k := n + 2) (by omega) hd hp0 hp1

/-! ## 5. Nonvacuity witnesses -/

/-- Sanity check: `G(3, 3)` is connected with `9` vertices and maximum degree `8`. -/
theorem witness_cliqueChain_3_3 :
    (cliqueChain 3 3).Connected ∧
    Fintype.card (GVert 3 3) = 9 ∧
    (cliqueChain 3 3).maxDegree = 8 :=
  ⟨cliqueChain_connected (by omega) (by omega), by rw [card_GVert],
    by rw [cliqueChain_maxDegree (by omega) (by omega)]⟩

/-- Certificate cross-check: `r(3) = 5` and `m(3) = 3127` (matches `proof.md` §7). -/
theorem witness_rParam_3 : rParam 3 = 5 ∧ mParam 3 = 3127 := by
  have h5 : condC 3 5 := by unfold condC; norm_num
  have hlt : ∀ r : ℕ, 1 ≤ r → r < 5 → ¬ condC 3 r := by
    intro r hr1 hr5; interval_cases r <;> (unfold condC; norm_num)
  have heq : rParam 3 = 5 := by
    apply le_antisymm
    · exact Nat.find_min' (exists_condC 3) ⟨by omega, h5⟩
    · by_contra hcontra
      push_neg at hcontra
      exact hlt (rParam 3) (rParam_pos 3) hcontra (rParam_spec 3)
  exact ⟨heq, by simp [mParam, heq]⟩

end NoisyGmeThm1
