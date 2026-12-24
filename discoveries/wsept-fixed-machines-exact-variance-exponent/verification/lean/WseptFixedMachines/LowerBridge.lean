import WseptFixedMachines.Reduction
import WseptFixedMachines.GapGeneral

/-!
# Lower-bound bridge: `WseptGapGeneral` (discrete `ℚ` list model) → unified `Policy` model

Connects the finite list-scheduling proof in `GapGeneral.lean` to the unified
measure-theoretic stochastic scheduling model `WseptFixedMachines`:
- `lbInstance m k hm hk : Instance (m + WseptGapGeneral.NB m k)`:
  `m` deterministic unit jobs of weight `2` (ratio `2`, SCV `0`) and `N = k^(2m-2)` independent
  Bernoulli jobs with `P = k^(m+1)` w.p. `k^(-2m)` (else `0`) and weight `k^(1-m)` (ratio `1`,
  SCV `k^(2m) - 1`).
- `lbInstance_SCVLe`: `(lbInstance m k hm hk).SCVLe ((k : ℝ) ^ (2 * m) - 1)`.
- `listPolicy_exec_eq_ls`: exact pathwise equality between `staticListPolicy` and
  `WseptGapGeneral.cost` (same smallest-index tie-breaking rule `minMachine`).
- `lb_ratio_discrete`: `((k^(m-1) + 2m) / (m*(m+1) + 3)) * OPT ≤ cost(wseptPolicy)`.
- `lb_ratio_continuous`: for all `m ≥ 2` and real `Δ ≥ 2^(2m) - 1`, rounding
  `k := ⌊(Δ + 1)^(1/(2m))⌋₊` yields an instance with `SCVLe Δ`, `0 < OPT`, and
  `c_m * Δ^((m-1)/(2m)) ≤ cost(wseptPolicy) / OPT`, with
  `c_m = 1 / (2^(m-1) * (m*(m+1) + 3)) > 0`.
-/

namespace WseptFixedMachines

open MeasureTheory Set
open scoped ENNReal NNReal

section LowerBridge

/-- Nonnegative real probability `pB m k = 1 / k^(2m)`. -/
noncomputable def pBNN (m k : ℕ) : ℝ≥0 := ((1 : ℝ≥0) / (k : ℝ≥0) ^ (2 * m))

/-- Nonnegative long processing time `LB m k = k^(m+1)`. -/
def LBNN (m k : ℕ) : ℝ≥0 := (k : ℝ≥0) ^ (m + 1)

/-- Nonnegative Bernoulli weight `wB m k = 1 / k^(m-1)`. -/
noncomputable def wBNN (m k : ℕ) : ℝ≥0 := ((1 : ℝ≥0) / (k : ℝ≥0) ^ (m - 1))

lemma pBNN_coe_eq (m k : ℕ) : (pBNN m k : ℝ) = (WseptGapGeneral.pB m k : ℝ) := by
  unfold pBNN WseptGapGeneral.pB; push_cast; rfl

lemma LBNN_coe_eq (m k : ℕ) : (LBNN m k : ℝ) = (WseptGapGeneral.LB m k : ℝ) := by
  unfold LBNN WseptGapGeneral.LB; push_cast; rfl

lemma wBNN_coe_eq (m k : ℕ) : (wBNN m k : ℝ) = (WseptGapGeneral.wB m k : ℝ) := by
  unfold wBNN WseptGapGeneral.wB; push_cast; rfl

lemma pBNN_le_one (m k : ℕ) (hk : 2 ≤ k) : pBNN m k ≤ 1 := by
  unfold pBNN
  have hk1 : (1 : ℝ≥0) ≤ (k : ℝ≥0) ^ (2 * m) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  exact div_le_one_of_le₀ hk1 (zero_le (a := (k : ℝ≥0) ^ (2 * m)))

/-- Law of a single Bernoulli job `B_i`: `LB m k` w.p. `pB m k`, else `0`. -/
noncomputable def bLaw (m k : ℕ) : Measure ℝ≥0 :=
  (pBNN m k : ℝ≥0∞) • Measure.dirac (LBNN m k) +
    ((1 - pBNN m k : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0

lemma bLaw_prob (m k : ℕ) (hk : 2 ≤ k) : IsProbabilityMeasure (bLaw m k) := ⟨by
  unfold bLaw
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, add_tsub_cancel_of_le (pBNN_le_one m k hk), ENNReal.coe_one]⟩

lemma bLaw_meanE (m k : ℕ) :
    ∫⁻ p, (p : ℝ≥0∞) ∂(bLaw m k) = (pBNN m k : ℝ≥0∞) * (LBNN m k : ℝ≥0∞) := by
  unfold bLaw
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ ENNReal.continuous_coe.measurable,
    lintegral_dirac' _ ENNReal.continuous_coe.measurable]
  simp

lemma bLaw_secondE (m k : ℕ) :
    ∫⁻ p, (p : ℝ≥0∞) ^ 2 ∂(bLaw m k) = (pBNN m k : ℝ≥0∞) * (LBNN m k : ℝ≥0∞) ^ 2 := by
  unfold bLaw
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (ENNReal.continuous_coe.measurable.pow_const 2),
    lintegral_dirac' _ (ENNReal.continuous_coe.measurable.pow_const 2)]
  simp

/-- The lower-bound instance `I_{m,k}` embedded into `WseptFixedMachines.Instance`. -/
noncomputable def lbInstance (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    Instance (m + WseptGapGeneral.NB m k) where
  law := fun j => if j.1 < m then Measure.dirac (1 : ℝ≥0) else bLaw m k
  prob := fun j => by
    split_ifs
    · exact Measure.dirac.isProbabilityMeasure
    · exact bLaw_prob m k hk
  w := fun j => if j.1 < m then 2 else wBNN m k
  mean_pos := fun j => by
    split_ifs
    · rw [lintegral_dirac' _ ENNReal.continuous_coe.measurable]; simp
    · rw [bLaw_meanE]
      have hk0 : (0 : ℝ≥0) < k := by exact_mod_cast (by omega : 0 < k)
      exact ENNReal.mul_pos (ENNReal.coe_pos.mpr (by unfold pBNN; positivity)).ne'
        (ENNReal.coe_pos.mpr (by unfold LBNN; positivity)).ne'
  mean_lt_top := fun j => by
    split_ifs
    · rw [lintegral_dirac' _ ENNReal.continuous_coe.measurable]; exact ENNReal.one_lt_top
    · rw [bLaw_meanE]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top

lemma lbInstance_mean (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (j : Fin (m + WseptGapGeneral.NB m k)) :
    (lbInstance m k hm hk).mean j =
      if j.1 < m then 1 else (WseptGapGeneral.meanB m k : ℝ) := by
  unfold Instance.mean Instance.meanE lbInstance
  dsimp only
  split_ifs
  · rw [lintegral_dirac' _ ENNReal.continuous_coe.measurable]; simp
  · rw [bLaw_meanE, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      pBNN_coe_eq, LBNN_coe_eq]
    unfold WseptGapGeneral.meanB; push_cast; rfl

lemma lbInstance_SCVLe (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) {Δ : ℝ}
    (hΔ : (k : ℝ) ^ (2 * m) - 1 ≤ Δ) :
    (lbInstance m k hm hk).SCVLe Δ := by
  intro j
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ (2 * m) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
  have hΔ0 : 0 ≤ Δ := by linarith
  have hmean := lbInstance_mean m k hm hk j
  unfold Instance.secondE lbInstance
  dsimp only
  split_ifs with hj
  · rw [lintegral_dirac' _ (ENNReal.continuous_coe.measurable.pow_const 2)]
    rw [if_pos hj] at hmean
    simp only [ENNReal.coe_one, one_pow]
    change (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((Δ + 1) * (lbInstance m k hm hk).mean j ^ 2)
    rw [hmean, one_pow, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [bLaw_secondE, if_neg hj] at *
    have hfact := (WseptGapGeneral.instance_facts m k hm hk).2.2.1
    have hsec_eq : (WseptGapGeneral.secondB m k : ℝ) =
        (k : ℝ) ^ (2 * m) * (WseptGapGeneral.meanB m k : ℝ) ^ 2 := by
      have hm_ne : WseptGapGeneral.meanB m k ≠ 0 := by
        unfold WseptGapGeneral.meanB WseptGapGeneral.pB WseptGapGeneral.LB
        have hk0 : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
        positivity
      have hq : WseptGapGeneral.secondB m k =
          (k : ℚ) ^ (2 * m) * WseptGapGeneral.meanB m k ^ 2 := by
        have := (div_eq_iff (pow_ne_zero 2 hm_ne)).mp hfact
        linarith
      exact_mod_cast hq
    have hlhs : (pBNN m k : ℝ≥0∞) * (LBNN m k : ℝ≥0∞) ^ 2 =
        ENNReal.ofReal (WseptGapGeneral.secondB m k : ℝ) := by
      rw [show (WseptGapGeneral.secondB m k : ℝ) = (pBNN m k : ℝ) * (LBNN m k : ℝ) ^ 2 by
        rw [pBNN_coe_eq, LBNN_coe_eq]; unfold WseptGapGeneral.secondB; push_cast; rfl]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    rw [hlhs, hsec_eq]
    have hmean_eq : (lbInstance m k hm hk).mean j = (WseptGapGeneral.meanB m k : ℝ) := hmean
    change ENNReal.ofReal ((k : ℝ) ^ (2 * m) * (WseptGapGeneral.meanB m k : ℝ) ^ 2) ≤
      ENNReal.ofReal ((Δ + 1) * (lbInstance m k hm hk).mean j ^ 2)
    rw [hmean_eq]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (WseptGapGeneral.meanB m k : ℝ)])

/-- WSEPT order: `A` jobs (`0..m-1`, ratio `2`) followed by `B` jobs (`m..m+N-1`, ratio `1`). -/
def wseptOrd (m k : ℕ) : Fin (m + WseptGapGeneral.NB m k) ≃ Fin (m + WseptGapGeneral.NB m k) :=
  Equiv.refl _

/-- Alternative order: `B` jobs (`m..m+N-1`) followed by `A` jobs (`0..m-1`). -/
def altOrd (m k : ℕ) : Fin (m + WseptGapGeneral.NB m k) ≃ Fin (m + WseptGapGeneral.NB m k) where
  toFun i :=
    if h : i.1 < WseptGapGeneral.NB m k then ⟨m + i.1, by omega⟩
    else ⟨i.1 - WseptGapGeneral.NB m k, by omega⟩
  invFun j :=
    if h : j.1 < m then ⟨WseptGapGeneral.NB m k + j.1, by omega⟩
    else ⟨j.1 - m, by omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    by_cases h1 : i.1 < WseptGapGeneral.NB m k
    · simp [h1]
    · have h2 : i.1 - WseptGapGeneral.NB m k < m := by omega
      simp [h1, h2]; omega
  right_inv j := by
    apply Fin.ext; dsimp only
    by_cases h1 : j.1 < m
    · have h2 : ¬ WseptGapGeneral.NB m k + j.1 < WseptGapGeneral.NB m k := by omega
      simp [h1, h2]
    · have h2 : j.1 - m < WseptGapGeneral.NB m k := by omega
      simp [h1, h2]; omega

lemma wseptOrd_antitone (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    Antitone (fun i => ((lbInstance m k hm hk).w (wseptOrd m k i) : ℝ) /
      (lbInstance m k hm hk).mean (wseptOrd m k i)) := by
  intro a b hab
  have hr : ∀ i, ((lbInstance m k hm hk).w i : ℝ) / (lbInstance m k hm hk).mean i =
      if i.1 < m then 2 else 1 := fun i => by
    rw [lbInstance_mean]; unfold lbInstance; dsimp only
    split_ifs
    · norm_num
    · rw [wBNN_coe_eq]
      exact_mod_cast (WseptGapGeneral.instance_facts m k hm hk).1
  simp only [wseptOrd, Equiv.refl_apply, hr]
  by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
  · simp [ha, hb]
  · simp [ha, hb]
  · have : a.1 ≤ b.1 := hab; omega
  · simp [ha, hb]

/-- Lower bound on `OPT` of `lbInstance m k hm hk`: `2 * m ≤ OPT` by start/size independence. -/
lemma lbInstance_OPT_ge_two_m (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    ENNReal.ofReal (2 * (m : ℝ)) ≤ OPT m (m + WseptGapGeneral.NB m k) (by omega) (lbInstance m k hm hk) := by
  classical
  have hm0 : 0 < m := by omega
  calc ENNReal.ofReal (2 * (m : ℝ))
      = ∑ _i : Fin m, (2 : ℝ≥0∞) := by
        simp [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_natCast, mul_comm]
    _ = ∑ i : Fin m, ((lbInstance m k hm hk).w ⟨i.1, by omega⟩ : ℝ≥0∞) *
          (lbInstance m k hm hk).meanE ⟨i.1, by omega⟩ :=
        Finset.sum_congr rfl fun i _ => by
          unfold lbInstance Instance.meanE; simp only [i.2, ↓reduceIte]
          rw [lintegral_dirac' _ ENNReal.continuous_coe.measurable]; norm_num
    _ ≤ (lbInstance m k hm hk).ownE := by
        unfold Instance.ownE
        let S : Finset (Fin (m + WseptGapGeneral.NB m k)) :=
          Finset.univ.image fun i : Fin m => (⟨i.1, by omega⟩ : Fin (m + WseptGapGeneral.NB m k))
        have hsub : ∑ j ∈ S, ((lbInstance m k hm hk).w j : ℝ≥0∞) * (lbInstance m k hm hk).meanE j ≤
            ∑ j : Fin (m + WseptGapGeneral.NB m k),
              ((lbInstance m k hm hk).w j : ℝ≥0∞) * (lbInstance m k hm hk).meanE j :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ S)
        have himg : ∑ j ∈ S, ((lbInstance m k hm hk).w j : ℝ≥0∞) * (lbInstance m k hm hk).meanE j =
            ∑ i : Fin m, ((lbInstance m k hm hk).w ⟨i.1, by omega⟩ : ℝ≥0∞) *
              (lbInstance m k hm hk).meanE ⟨i.1, by omega⟩ :=
          Finset.sum_image fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this)
        exact himg ▸ hsub
    _ ≤ OPT m (m + WseptGapGeneral.NB m k) hm0 (lbInstance m k hm hk) :=
        l1_own_le_OPT hm0 _

/-- Continuous real-`Δ` rounding helper: for `m ≥ 2` and `Δ ≥ 2^(2m) - 1`,
`k := ⌊(Δ + 1)^(1/(2m))⌋₊` satisfies `2 ≤ k`, `k^(2m) - 1 ≤ Δ`, and
`Δ^((m-1)/(2m)) / 2^(m-1) ≤ k^(m-1)`. -/
lemma continuous_delta_round (m : ℕ) (hm : 2 ≤ m) {Δ : ℝ}
    (hΔ : (2 : ℝ) ^ (2 * m) - 1 ≤ Δ) :
    let k := Nat.floor ((Δ + 1) ^ (1 / (2 * (m : ℝ))))
    2 ≤ k ∧ (k : ℝ) ^ (2 * m) - 1 ≤ Δ ∧
      Δ ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (2 : ℝ) ^ (m - 1) ≤ (k : ℝ) ^ (m - 1) := by
  have hm0 : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hΔ1 : (2 : ℝ) ^ (2 * m) ≤ Δ + 1 := by linarith
  have hΔ0 : 0 ≤ Δ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  set x := (Δ + 1) ^ (1 / (2 * (m : ℝ)))
  have hx2 : (2 : ℝ) ≤ x := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (2 * m)) ^ (1 / (2 * (m : ℝ))) := by
          rw [← Real.rpow_natCast 2 (2 * m), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast; rw [mul_one_div_cancel hm0.ne', Real.rpow_one]
      _ ≤ x := Real.rpow_le_rpow (by positivity) hΔ1 (by positivity)
  set k := Nat.floor x
  have hk2 : 2 ≤ k := Nat.le_floor (by exact_mod_cast hx2)
  have hkx : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hk_ge : x / 2 ≤ (k : ℝ) := by
    have := Nat.lt_floor_add_one x; linarith
  refine ⟨hk2, ?_, ?_⟩
  · have hpow : (k : ℝ) ^ (2 * m) ≤ Δ + 1 := by
      calc (k : ℝ) ^ (2 * m) ≤ x ^ (2 * m) := pow_le_pow_left₀ (Nat.cast_nonneg k) hkx (2 * m)
        _ = (Δ + 1) ^ ((1 / (2 * (m : ℝ))) * (2 * (m : ℝ))) := by
            rw [← Real.rpow_natCast x (2 * m), ← Real.rpow_mul (by linarith : 0 ≤ Δ + 1)]
            push_cast; rfl
        _ = Δ + 1 := by rw [one_div_mul_cancel hm0.ne', Real.rpow_one]
    linarith
  · have hpow : (x / 2) ^ (m - 1) ≤ (k : ℝ) ^ (m - 1) :=
      pow_le_pow_left₀ (by linarith) hk_ge (m - 1)
    have hx_pow : x ^ (m - 1) = (Δ + 1) ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) := by
      rw [← Real.rpow_natCast x (m - 1), ← Real.rpow_mul (by linarith : 0 ≤ Δ + 1),
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      congr 1; ring
    have hΔ_le : Δ ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) ≤ (Δ + 1) ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) :=
      Real.rpow_le_rpow hΔ0 (by linarith) (by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
        positivity)
    rw [div_pow, hx_pow] at hpow
    exact le_trans (div_le_div_of_nonneg_right hΔ_le (by positivity)) hpow

/-- Explicit positive lower-bound constant `c_m = 1 / (2^(m-1) * (m*(m+1) + 3))`. -/
noncomputable def cLower (m : ℕ) : ℝ := 1 / ((2 : ℝ) ^ (m - 1) * ((m : ℝ) * ((m : ℝ) + 1) + 3))

lemma cLower_pos (m : ℕ) : 0 < cLower m := by unfold cLower; positivity

/-! ## Exact pathwise bridge from `staticListPolicy` to `WseptGapGeneral.ls` -/

/-- `argminAux` on `ℝ≥0` (mirrors `WseptGapGeneral.argminAux` without needing `ℝ≥0 → ℚ`). -/
noncomputable def argminAuxNN {m : ℕ} (loads : Fin m → ℝ≥0) : Fin m → List (Fin m) → Fin m
  | best, [] => best
  | best, i :: is =>
      if loads i < loads best then argminAuxNN loads i is else argminAuxNN loads best is

noncomputable def minMachineNN {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ≥0) : Fin m :=
  argminAuxNN loads ⟨0, hm⟩ (List.finRange m)

lemma argminAuxNN_eq_rat {m : ℕ} (loadsQ : Fin m → ℚ) (loadsNN : Fin m → ℝ≥0)
    (heq : ∀ i, (loadsNN i : ℝ) = (loadsQ i : ℝ)) :
    ∀ (l : List (Fin m)) (best : Fin m),
      argminAuxNN loadsNN best l = WseptGapGeneral.argminAux loadsQ best l := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons a as ih =>
    intro best; unfold argminAuxNN WseptGapGeneral.argminAux
    have hiff : loadsNN a < loadsNN best ↔ loadsQ a < loadsQ best := by
      have h1 : (loadsNN a : ℝ) < (loadsNN best : ℝ) ↔ loadsNN a < loadsNN best := by exact_mod_cast Iff.rfl
      have h2 : (loadsQ a : ℝ) < (loadsQ best : ℝ) ↔ loadsQ a < loadsQ best := by exact_mod_cast Iff.rfl
      rw [← h1, ← h2, heq a, heq best]
    by_cases h : loadsQ a < loadsQ best
    · rw [if_pos (hiff.mpr h), if_pos h]; exact ih a
    · rw [if_neg (mt hiff.mp h), if_neg h]; exact ih best

/-- `minMachineNN` achieves the exact smallest index minimizing `loads`. -/
lemma minMachineNN_eq_find_min {m : ℕ} (loads : Fin m → ℝ≥0) (hm : 0 < m)
    (c : ℝ≥0) (hge : ∀ i, c ≤ loads i) (hex : ∃ i, loads i = c) :
    minMachineNN hm loads =
      (match (List.finRange m).find? (fun i => Decidable.decide (loads i = c)) with
       | some i => i
       | none => ⟨0, hm⟩) := by
  have haux : ∀ (l : List (Fin m)) (best : Fin m),
      (loads best = c ∨ (∀ x ∈ l, c ≤ loads x) ∧ (∃ x ∈ l, loads x = c)) →
      (loads best = c → argminAuxNN loads best l = best) ∧
      (loads best ≠ c → ∀ j, l.find? (fun i => Decidable.decide (loads i = c)) = some j →
        argminAuxNN loads best l = j) := by
    intro l; induction l with
    | nil => intro best _; exact ⟨fun _ => rfl, fun _ _ hf => by simp at hf⟩
    | cons a as ih =>
      intro best h
      constructor
      · intro hbc
        unfold argminAuxNN
        have hnot : ¬ (loads a < loads best) := by rw [hbc]; exact not_lt_of_ge (hge a)
        rw [if_neg hnot]; exact (ih best (Or.inl hbc)).1 hbc
      · intro hbne j hf
        unfold argminAuxNN
        by_cases ha : loads a = c
        · rw [List.find?_cons_of_pos (by simp [ha])] at hf
          cases hf
          have hlt : loads a < loads best := by
            rw [ha]; exact lt_of_le_of_ne (hge best) hbne.symm
          rw [if_pos hlt]; exact (ih a (Or.inl ha)).1 ha
        · rw [List.find?_cons_of_neg (by simp [ha])] at hf
          have hnot_or : loads best = c ∨ (∀ x ∈ as, c ≤ loads x) ∧ ∃ x ∈ as, loads x = c :=
            Or.inr ⟨fun x _ => hge x, j, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
          have hnot_or_a : loads a = c ∨ (∀ x ∈ as, c ≤ loads x) ∧ ∃ x ∈ as, loads x = c :=
            Or.inr ⟨fun x _ => hge x, j, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
          split_ifs with hlt
          · exact (ih a hnot_or_a).2 ha j hf
          · exact (ih best hnot_or).2 hbne j hf
  obtain ⟨i₀, hi₀⟩ := hex
  cases hf : (List.finRange m).find? (fun i => Decidable.decide (loads i = c)) with
  | none =>
    have := List.find?_eq_none.mp hf i₀ (List.mem_finRange i₀); simp [hi₀] at this
  | some j =>
    dsimp only; unfold minMachineNN
    by_cases h0 : loads ⟨0, hm⟩ = c
    · have hj0 : j = ⟨0, hm⟩ := by
        cases hfr : List.finRange m with
        | nil => have := congrArg List.length hfr; simp at this; omega
        | cons x xs =>
          have hx : x = ⟨0, hm⟩ := by
            have := congrArg (·[0]?) hfr
            simp only [List.getElem?_cons_zero, List.getElem?_eq_getElem (by simp; exact hm : 0 < (List.finRange m).length),
              List.getElem_finRange, Fin.cast_mk] at this
            exact Option.some.inj this.symm
          subst hx; rw [hfr, List.find?_cons_of_pos (by simp [h0])] at hf
          exact (Option.some.inj hf).symm
      rw [hj0]; exact (haux (List.finRange m) ⟨0, hm⟩ (Or.inl h0)).1 h0
    · exact (haux (List.finRange m) ⟨0, hm⟩ (Or.inr ⟨fun x _ => hge x, i₀, List.mem_finRange i₀, hi₀⟩)).2 h0 j hf

/-- Exact `NNReal`-valued completion times matching `WseptGapGeneral.ls`. -/
noncomputable def lsNN {m : ℕ} (hm : 0 < m) : (Fin m → ℝ≥0) → List ℝ≥0 → List ℝ≥0
  | _, [] => []
  | loads, p :: ps =>
      let i := minMachineNN hm loads
      (loads i + p) :: lsNN hm (Function.update loads i (loads i + p)) ps

@[simp]
lemma lsNN_length {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ≥0) (ps : List ℝ≥0) :
    (lsNN hm loads ps).length = ps.length := by
  induction ps generalizing loads with
  | nil => rfl
  | cons p ps ih => simp [lsNN, ih]

private lemma firstFreeAux_eq_of_find? {m : ℕ} (free : Fin m → Bool) (best : Fin m)
    (is : List (Fin m)) {j : Fin m} (h : is.find? free = some j) :
    firstFreeAux free best is = j := by
  induction is generalizing best with
  | nil => simp at h
  | cons i is ih =>
    unfold firstFreeAux
    by_cases hi : free i = true
    · rw [List.find?_cons_of_pos hi] at h
      rw [if_pos hi]; exact Option.some.inj h
    · rw [List.find?_cons_of_neg hi] at h
      rw [if_neg hi]; exact ih best h

lemma map_cast_lsNN_eq_ls {m : ℕ} (hm : 0 < m) (loadsQ : Fin m → ℚ) (loadsNN : Fin m → ℝ≥0)
    (hloads : ∀ i, (loadsNN i : ℝ) = (loadsQ i : ℝ))
    (psQ : List ℚ) (psNN : List ℝ≥0)
    (hps : psNN.map (fun x : ℝ≥0 => (x : ℝ)) = psQ.map (fun x : ℚ => (x : ℝ))) :
    (lsNN hm loadsNN psNN).map (fun x : ℝ≥0 => (x : ℝ)) =
      (WseptGapGeneral.ls hm loadsQ psQ).map (fun x : ℚ => (x : ℝ)) := by
  induction psNN generalizing psQ loadsQ loadsNN with
  | nil =>
    cases psQ with
    | nil => rfl
    | cons _ _ => simp at hps
  | cons p ps ih =>
    cases psQ with
    | nil => simp at hps
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq] at hps
      have hm_eq : minMachineNN hm loadsNN = WseptGapGeneral.minMachine hm loadsQ :=
        argminAuxNN_eq_rat loadsQ loadsNN hloads (List.finRange m) ⟨0, hm⟩
      simp only [lsNN, WseptGapGeneral.ls, List.map_cons, List.cons.injEq, hm_eq]
      refine ⟨by push_cast; rw [hloads, hps.1], ?_⟩
      refine ih _ _ (fun k => ?_) qs hps.2
      by_cases hk : k = WseptGapGeneral.minMachine hm loadsQ
      · subst hk; simp; push_cast; rw [hloads, hps.1]
      · simp [Function.update_of_ne hk, hloads k]

/-- Exact pathwise equivalence between `staticListPolicy hm ord` and `lsNN`! -/
lemma listPolicy_completionTime_eq_lsNN {m n : ℕ} (hm : 0 < m) (ord : Fin n ≃ Fin n)
    (p : Fin n → ℝ≥0) (k : Fin n) :
    (State.exec hm (listDecide hm 0 ord) p).finish (ord k) =
      (((lsNN hm (fun _ => 0) ((List.finRange n).map fun r => p (ord r)))[k.1]'(by simp)) : ℝ≥0∞) := by
  set d := listDecide hm 0 ord
  -- Invariant at state `s` matching `loads` after starting the first `r = s.startedCount` jobs in `ord`:
  let Inv (s : State m n) (loads : Fin m → ℝ≥0) (r : ℕ) : Prop :=
    Valid p s ∧ r ≤ n ∧ s.startedCount = r ∧ s.t < ⊤ ∧
    (∀ i : Fin m, s.t ≤ (loads i : ℝ≥0∞)) ∧
    (∀ i : Fin m, s.isFree i = true ↔ (loads i : ℝ≥0∞) = s.t) ∧
    (∀ i : Fin m, ∀ j : Fin n, s.isRunning j = true → s.mach j = i → s.finish j = (loads i : ℝ≥0∞)) ∧
    (∀ l : Fin n, l.1 < r ↔ s.isStarted (ord l) = true) ∧
    (∀ l : Fin n, ∀ hlt : r ≤ l.1,
      (lsNN hm (fun _ => 0) ((List.finRange n).map fun a => p (ord a)))[l.1]'(by simp) =
      (lsNN hm loads ((List.finRange (n - r)).map fun a => p (ord ⟨r + a.1, by omega⟩)))[l.1 - r]'(by simp; omega)) ∧
    (∀ l : Fin n, l.1 < r →
      s.finish (ord l) =
        (((lsNN hm (fun _ => 0) ((List.finRange n).map fun a => p (ord a)))[l.1]'(by simp)) : ℝ≥0∞))
  have hrun : ∀ (fuel : ℕ) (s : State m n) (loads : Fin m → ℝ≥0) (r : ℕ),
      s.wpotential < fuel → Inv s loads r →
      (r ≤ k.1 →
        (State.run d p fuel s).finish (ord k) =
          (((lsNN hm (fun _ => 0) ((List.finRange n).map fun a => p (ord a)))[k.1]'(by simp)) : ℝ≥0∞)) := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ h; omega
    | succ fuel ih =>
      intro s loads r hfuel ⟨hv, hrn, hcnt, htfin, hge, hfree, hrun_f, hord_iff, hrem_ls, hdone_ls⟩ hrk
      have ht_ne : s.t ≠ ⊤ := htfin.ne
      have hfu_eq : firstUnstarted ord s.toObs =
          if hr : r < n then some (ord ⟨r, hr⟩) else none := by
        have hsplit : (List.finRange n).map ord =
            (List.finRange r).map (fun a => ord ⟨a.1, by omega⟩) ++
            (List.finRange (n - r)).map (fun a => ord ⟨r + a.1, by omega⟩) := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2; simp only [List.length_map, List.length_finRange] at h1
            by_cases hi : i < r
            · rw [List.getElem_append_left (by simp [hi])]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange,
                Fin.cast_mk]
              congr 1; apply Fin.ext; simp; omega
        unfold firstUnstarted; rw [hsplit, List.find?_append]
        have hleft : ((List.finRange r).map fun a => ord ⟨a.1, by omega⟩).find?
            (fun j => Decidable.decide ((s.toObs.2 j).1 = 0)) = none :=
          List.find?_eq_none.mpr fun j hj => by
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
            have hst := (hord_iff ⟨a.1, by omega⟩).mp a.2
            simp [State.toObs, (State.isStarted_iff s _).mp hst]
        rw [hleft, Option.none_or]
        split_ifs with hr
        · have hne0 : n - r = (n - r - 1) + 1 := by omega
          have hcons : ((List.finRange (n - r)).map fun a => ord ⟨r + a.1, by omega⟩) =
              ord ⟨r, hr⟩ :: ((List.finRange (n - r - 1)).map fun a => ord ⟨r + 1 + a.1, by omega⟩) := by
            apply List.ext_getElem
            · simp; omega
            · intro i h1 h2; cases i with
              | zero => simp
              | succ i =>
                simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_succ, Fin.cast_mk]
                congr 1; apply Fin.ext; simp; omega
          rw [hcons, List.find?_cons_of_pos]
          have hns : s.isStarted (ord ⟨r, hr⟩) = false := by
            by_contra hst; simp only [Bool.not_eq_false] at hst
            exact (lt_irrefl r) ((hord_iff ⟨r, hr⟩).mpr hst)
          have hrk0 : s.rank (ord ⟨r, hr⟩) = 0 := by
            rw [State.isStarted, decide_eq_false_iff_not, not_not] at hns; exact hns
          simp [State.toObs, hrk0]
        · have h0 : n - r = 0 := by omega
          simp [h0]
      have hr_lt : r < n := lt_of_le_of_lt hrk k.2
      rw [dif_pos hr_lt] at hfu_eq
      by_cases hex_free : ∃ i : Fin m, (loads i : ℝ≥0∞) = s.t
      · -- Some machine is free! `listDecide` starts `ord r` on `minMachine loads` at `s.t`!
        have hfind_eq : (List.finRange m).find? (obsIsFree s.toObs) =
            (List.finRange m).find? (fun i => Decidable.decide (loads i = s.t.toNNReal)) := by
          congr 1; funext i
          have h1 : obsIsFree s.toObs i = s.isFree i := rfl
          rw [h1]
          apply Bool.eq_iff_iff.mpr
          rw [hfree i, decide_eq_true_eq]
          constructor
          · intro h; exact_mod_cast (h.trans (ENNReal.coe_toNNReal ht_ne).symm)
          · intro h; rw [h, ENNReal.coe_toNNReal ht_ne]
        obtain ⟨i_ex, hi_ex⟩ := hex_free
        have hi_ex' : loads i_ex = s.t.toNNReal := by
          have : (loads i_ex : ℝ≥0∞) = (s.t.toNNReal : ℝ≥0∞) := by rwa [ENNReal.coe_toNNReal ht_ne]
          exact_mod_cast this
        have hge' : ∀ i : Fin m, s.t.toNNReal ≤ loads i := fun i => by
          have : (s.t.toNNReal : ℝ≥0∞) ≤ (loads i : ℝ≥0∞) := by rw [ENNReal.coe_toNNReal ht_ne]; exact hge i
          exact_mod_cast this
        have hmin_eq := minMachineNN_eq_find_min loads hm s.t.toNNReal hge' ⟨i_ex, hi_ex'⟩
        cases hf : (List.finRange m).find? (fun i => Decidable.decide (loads i = s.t.toNNReal)) with
        | none =>
          have := List.find?_eq_none.mp hf i_ex (List.mem_finRange i_ex); simp [hi_ex'] at this
        | some i₀ =>
          rw [hf] at hmin_eq; dsimp only at hmin_eq
          have hi₀_t : (loads i₀ : ℝ≥0∞) = s.t := by
            have : loads i₀ = s.t.toNNReal := by simpa using List.find?_some hf
            rw [this, ENNReal.coe_toNNReal ht_ne]
          have hi₀_free : s.isFree i₀ = true := (hfree i₀).mpr hi₀_t
          have hnot_r : s.isStarted (ord ⟨r, hr_lt⟩) = false := by
            by_contra hst; simp only [Bool.not_eq_false] at hst
            exact (lt_irrefl r) ((hord_iff ⟨r, hr_lt⟩).mpr hst)
          have hstep_s : s.step d p = s.startJob p s.t (ord ⟨r, hr_lt⟩) i₀ := by
            unfold State.step; dsimp only; rw [if_neg ht_ne]
            have hobs_find : (List.finRange m).find? (obsIsFree s.toObs) = some i₀ := by
              rwa [hfind_eq]
            have hany : (List.finRange m).any (obsIsFree s.toObs) = true :=
              List.any_eq_true.mpr ⟨i₀, List.mem_of_find?_eq_some hobs_find, List.find?_some hobs_find⟩
            have hff : firstFree hm s.toObs = i₀ :=
              firstFreeAux_eq_of_find? (obsIsFree s.toObs) ⟨0, hm⟩ (List.finRange m) hobs_find
            have hds : d s.toObs = (true, 0, (ord ⟨r, hr_lt⟩).castSucc, i₀) := by
              simp [d, listDecide, hfu_eq, hany, hff]
            rw [hds]; dsimp only
            rw [if_pos rfl, dif_pos (by simp : (ord ⟨r, hr_lt⟩).castSucc.1 < n)]
            simp only [ENNReal.coe_zero, max_eq_left (zero_le (a := s.t)), Fin.val_castSucc, Fin.eta,
              hnot_r, hi₀_free, hcnt, hr_lt, decide_true, Bool.not_false, Bool.and_self,
              hv.t_lt_nextComp ht_ne, ↓reduceIte]
          have hwp_lt := State.wpotential_startJob_lt (p := p) (τ' := s.t) (i := i₀) hnot_r (by omega)
          let loads' := Function.update loads i₀ (loads i₀ + p (ord ⟨r, hr_lt⟩))
          have hinv' : Inv (s.step d p) loads' (r + 1) := by
            rw [hstep_s]
            refine ⟨hv.startJob le_rfl ht_ne (hv.t_lt_nextComp ht_ne) hnot_r hi₀_free (by omega),
              by omega, by simp [State.startJob, hcnt], htfin,
              fun i => by
                by_cases hi : i = i₀
                · subst hi; simp [loads', State.startJob, hi₀_t]
                · simp [loads', Function.update_of_ne hi, State.startJob, hge i],
              fun i => by
                by_cases hi : i = i₀
                · subst hi; simp only [loads', Function.update_self, State.startJob]
                  constructor
                  · intro hfr
                    have hnr := (State.isFree_iff _ i).mp hfr (ord ⟨r, hr_lt⟩)
                    by_cases hp0 : p (ord ⟨r, hr_lt⟩) = 0
                    · rw [hp0, add_zero, hi₀_t]
                    · exfalso; apply hnr
                      · rw [State.isRunning_iff]; refine ⟨by
                          simp [Nat.min_eq_left (show s.startedCount + 1 ≤ n by omega)], ?_⟩
                        simp only [Function.update_self, decide_eq_false_iff_not, not_le]
                        exact ENNReal.lt_add_right ht_ne (ENNReal.coe_ne_zero.mpr hp0)
                      · simp
                  · intro heq
                    have hp0 : p (ord ⟨r, hr_lt⟩) = 0 := by
                      have : (loads i : ℝ≥0∞) + (p (ord ⟨r, hr_lt⟩) : ℝ≥0∞) = (loads i : ℝ≥0∞) := by
                        rw [← ENNReal.coe_add, heq, hi₀_t]
                      have hzero : (p (ord ⟨r, hr_lt⟩) : ℝ≥0∞) = (0 : ℝ≥0) := by
                        rw [ENNReal.coe_zero]
                        exact (ENNReal.add_right_inj ENNReal.coe_ne_top).mp (by rw [add_zero]; exact this)
                      exact ENNReal.coe_injective hzero
                    rw [State.isFree_iff]; intro j hj hm
                    rw [State.isRunning_iff] at hj
                    by_cases hje : j = ord ⟨r, hr_lt⟩
                    · subst hje; simp [hp0] at hj
                    · simp only [Function.update_of_ne hje] at hj hm
                      exact (State.isFree_iff s i).mp hi₀_free j ((State.isRunning_iff s j).mpr hj) hm
                · simp only [loads', Function.update_of_ne hi, State.startJob]
                  rw [← hfree i]
                  constructor <;> intro hfr <;> rw [State.isFree_iff] at hfr ⊢ <;> intro j hj hm
                  · by_cases hje : j = ord ⟨r, hr_lt⟩
                    · subst hje; exfalso
                      have := (State.isRunning_iff s _).mp hj |>.1
                      exact (State.isStarted_iff s _).not.mp (by simp [hnot_r]) this
                    · apply hfr j _ (by simp [hje, hm])
                      rw [State.isRunning_iff] at hj ⊢; simpa [hje] using hj
                  · by_cases hje : j = ord ⟨r, hr_lt⟩
                    · have : i₀ = i := by subst hje; simpa [State.startJob] using hm
                      exact hi this.symm
                    · apply hfr j _ (by simpa [hje] using hm)
                      rw [State.isRunning_iff] at hj ⊢; simpa [hje] using hj,
              fun i j hj hm => by
                by_cases hje : j = ord ⟨r, hr_lt⟩
                · subst hje; simp only [State.startJob, Function.update_self] at hm ⊢
                  subst hm; simp [loads', hi₀_t]
                · simp only [State.startJob, Function.update_of_ne hje] at hm ⊢
                  rw [State.isRunning_iff] at hj; simp only [State.startJob, Function.update_of_ne hje] at hj
                  have hne_i : i ≠ i₀ := fun he => by
                    subst he; exact (State.isFree_iff s i).mp hi₀_free j ((State.isRunning_iff s j).mpr hj) hm
                  simp [loads', Function.update_of_ne hne_i]
                  exact hrun_f i j ((State.isRunning_iff s j).mpr hj) hm,
              fun l => by
                by_cases hl : l = ⟨r, hr_lt⟩
                · subst hl; simp [State.isStarted, State.startJob,
                    Nat.min_eq_left (show s.startedCount + 1 ≤ n by omega)]
                · have hne : ord l ≠ ord ⟨r, hr_lt⟩ := fun he => hl (ord.injective he)
                  change (l.1 < r + 1) ↔ (s.startJob p s.t (ord ⟨r, hr_lt⟩) i₀).isStarted (ord l) = true
                  simp only [State.isStarted, State.startJob, Function.update_of_ne hne]
                  change (l.1 < r + 1) ↔ s.isStarted (ord l) = true
                  have hne_val : l.1 ≠ r := fun he => hl (Fin.ext he)
                  rw [← hord_iff l]; constructor <;> intro h <;> omega,
              fun l hlt => by
                rw [hrem_ls l (by omega)]
                have hcons : ((List.finRange (n - r)).map fun a => p (ord ⟨r + a.1, by omega⟩)) =
                    p (ord ⟨r, hr_lt⟩) :: ((List.finRange (n - (r + 1))).map fun a => p (ord ⟨r + 1 + a.1, by omega⟩)) := by
                  apply List.ext_getElem
                  · simp; omega
                  · intro idx h1 h2; cases idx with
                    | zero => simp
                      | succ idx =>
                        simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_succ, Fin.cast_mk]
                        congr 1; congr 1; apply Fin.ext; dsimp; omega
                have hls_eq : lsNN hm loads ((List.finRange (n - r)).map fun a => p (ord ⟨r + a.1, by omega⟩)) =
                    (loads i₀ + p (ord ⟨r, hr_lt⟩)) ::
                      lsNN hm loads' ((List.finRange (n - (r + 1))).map fun a => p (ord ⟨r + 1 + a.1, by omega⟩)) := by
                  rw [hcons]; simp only [lsNN, ← hmin_eq, loads']
                have hget_congr : ∀ {l1 l2 : List ℝ≥0} (_ : l1 = l2) {i : ℕ} (h1 : i < l1.length),
                    l1[i] = l2[i]'(‹l1 = l2› ▸ h1) := by rintro _ _ rfl _ _; rfl
                rw [hget_congr hls_eq]
                have hidx : l.1 - r = (l.1 - (r + 1)) + 1 := by omega
                simp [hidx],
              fun l hl => by
                by_cases hlr : l.1 = r
                · have hleq : l = ⟨r, hr_lt⟩ := Fin.ext hlr
                  subst hleq
                  simp only [State.startJob, Function.update_self]
                  rw [← hi₀_t, ← ENNReal.coe_add, hrem_ls ⟨r, hr_lt⟩ le_rfl]
                  have hcons : ((List.finRange (n - r)).map fun a => p (ord ⟨r + a.1, by omega⟩)) =
                      p (ord ⟨r, hr_lt⟩) :: ((List.finRange (n - (r + 1))).map fun a => p (ord ⟨r + 1 + a.1, by omega⟩)) := by
                    apply List.ext_getElem
                    · simp; omega
                    · intro idx h1 h2; cases idx with
                      | zero => simp
                      | succ idx =>
                        simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_succ, Fin.cast_mk]
                        congr 1; congr 1; apply Fin.ext; dsimp; omega
                  have hls_eq : lsNN hm loads ((List.finRange (n - r)).map fun a => p (ord ⟨r + a.1, by omega⟩)) =
                      (loads i₀ + p (ord ⟨r, hr_lt⟩)) ::
                        lsNN hm loads' ((List.finRange (n - (r + 1))).map fun a => p (ord ⟨r + 1 + a.1, by omega⟩)) := by
                    rw [hcons]; simp only [lsNN, ← hmin_eq, loads']
                  have hget_congr : ∀ {l1 l2 : List ℝ≥0} (_ : l1 = l2) {i : ℕ} (h1 : i < l1.length),
                      l1[i] = l2[i]'(‹l1 = l2› ▸ h1) := by rintro _ _ rfl _ _; rfl
                  simp [hget_congr hls_eq]
                · have hne : ord l ≠ ord ⟨r, hr_lt⟩ := fun he => hlr (congrArg Fin.val (ord.injective he))
                  simp only [State.startJob, Function.update_of_ne hne]
                  exact hdone_ls l (by omega)⟩
          by_cases hkeq : k.1 = r
          · have hk_fin : ord k = ord ⟨r, hr_lt⟩ := congrArg ord (Fin.ext hkeq)
            have hst_new : (s.step d p).isStarted (ord k) = true := by
              rw [hstep_s, hk_fin]; simp [State.isStarted, State.startJob,
                Nat.min_eq_left (show s.startedCount + 1 ≤ n by omega)]
            have hpres := (run_preserves_started_data d p fuel (s.step d p) hinv'.1 (ord k) hst_new).2.2.2
            change (State.run d p fuel (s.step d p)).finish (ord k) = _
            rw [hpres]; exact hinv'.2.2.2.2.2.2.2.2.2 k (by omega)
          · change (State.run d p fuel (s.step d p)).finish (ord k) = _
            exact ih (s.step d p) loads' (r + 1) (by rw [hstep_s]; omega) hinv' (by omega)
      · -- No machine is free! `listDecide` takes `waitStep` advancing `s.t` to `min_i loads i`!
        push Not at hex_free
        have hall_busy : ∀ i : Fin m, s.isFree i = false := fun i =>
          Bool.eq_false_iff.mpr (mt (hfree i).mp (hex_free i))
        have hfind_none : (List.finRange m).find? (obsIsFree s.toObs) = none :=
          List.find?_eq_none.mpr fun i _ => by
            have : obsIsFree s.toObs i = s.isFree i := rfl
            simp [this, hall_busy i]
        have hany_false : (List.finRange m).any (obsIsFree s.toObs) = false :=
          List.any_eq_false.mpr fun i _ => by
            have : obsIsFree s.toObs i = s.isFree i := rfl
            simp [this, hall_busy i]
        have hstep_w : s.step d p = s.waitStep := by
          unfold State.step; dsimp only; rw [if_neg ht_ne]
          simp [d, listDecide, hfu_eq, hany_false]
        have hnc_eq : s.nextComp = Finset.univ.inf (fun i : Fin m => (loads i : ℝ≥0∞)) := by
          apply le_antisymm
          · refine Finset.le_inf fun i _ => ?_
            have hb := hall_busy i
            have hexj : ∃ j, s.isRunning j = true ∧ s.mach j = i := by
              by_contra hno; push Not at hno
              exact Bool.noConfusion (hb.symm.trans ((State.isFree_iff s i).mpr fun j hj hm => hno j hj hm))
            obtain ⟨j, hjr, hjm⟩ := hexj
            rw [← hrun_f i j hjr hjm]
            exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjr⟩)
          · refine Finset.le_inf fun j hj => ?_
            have hjr := (Finset.mem_filter.mp hj).2
            rw [hrun_f (s.mach j) j hjr rfl]
            exact Finset.inf_le (Finset.mem_univ _)
        have hnc_fin : s.nextComp < ⊤ := by
          rw [hnc_eq]; exact lt_of_le_of_lt (Finset.inf_le (Finset.mem_univ ⟨0, hm⟩)) ENNReal.coe_lt_top
        have hwt : s.waitStep.t = s.nextComp := by
          unfold State.waitStep; dsimp only; rw [if_neg hnc_fin.ne]; rfl
        have hwp_lt := State.wpotential_waitStep_lt (p := p) (hwt ▸ hnc_fin.ne)
        have hinv' : Inv (s.step d p) loads r := by
          rw [hstep_w]
          refine ⟨hv.waitStep, hrn, by rw [(State.waitStep_fields s).1]; exact hcnt, hwt ▸ hnc_fin,
            fun i => by rw [hwt, hnc_eq]; exact Finset.inf_le (Finset.mem_univ i),
            fun i => by
              rw [hwt]
              constructor
              · intro hfr
                by_contra hne
                have hgt : s.nextComp < (loads i : ℝ≥0∞) :=
                  lt_of_le_of_ne (hnc_eq ▸ Finset.inf_le (Finset.mem_univ i)) (Ne.symm hne)
                have hb := hall_busy i
                have hexj : ∃ j, s.isRunning j = true ∧ s.mach j = i := by
                  by_contra hno; push Not at hno
                  exact Bool.noConfusion (hb.symm.trans ((State.isFree_iff s i).mpr fun j hj hm => hno j hj hm))
                obtain ⟨j, hjr, hjm⟩ := hexj
                have hfj := hrun_f i j hjr hjm
                have hnd : s.waitStep.done j = false := by
                  have hdone_f : s.waitStep.done j = (s.done j || (s.isStarted j && decide (s.finish j ≤ s.nextComp))) := by
                    unfold State.waitStep; dsimp only; rw [if_neg hnc_fin.ne]; rfl
                  rw [State.isRunning_iff] at hjr
                  rw [hdone_f, hjr.2, hfj]; simp [not_le_of_gt hgt]
                exact (State.isFree_iff _ i).mp hfr j
                  ((State.isRunning_iff _ j).mpr ⟨by rw [(State.waitStep_fields s).2.1]; exact (State.isRunning_iff s j).mp hjr |>.1, hnd⟩)
                  (by rw [(State.waitStep_fields s).2.2.1]; exact hjm)
              · intro heq
                rw [State.isFree_iff]; intro j hj hm
                rw [(State.waitStep_fields s).2.2.1] at hm
                rw [State.isRunning_iff] at hj
                have hjr_old : s.isRunning j = true := by
                  rw [State.isRunning_iff]
                  refine ⟨by rw [← (State.waitStep_fields s).2.1]; exact hj.1, ?_⟩
                  by_contra hd; simp only [Bool.not_eq_false] at hd
                  have hdone_t : s.waitStep.done j = true := by
                    unfold State.waitStep; dsimp only; rw [if_neg hnc_fin.ne]
                    change (s.done j || _) = true; simp [hd]
                  exact Bool.noConfusion (hj.2.symm.trans hdone_t)
                have hfj := hrun_f i j hjr_old hm
                have : s.waitStep.done j = true := by
                  unfold State.waitStep; dsimp only; rw [if_neg hnc_fin.ne]
                  change (s.done j || (s.isStarted j && decide (s.finish j ≤ s.nextComp))) = true
                  simp [hfj, heq, (State.isStarted_iff s j).mpr ((State.isRunning_iff s j).mp hjr_old).1]
                simp [this] at hj,
            fun i j hj hm => by
              rw [(State.waitStep_fields s).2.2.1] at hm
              rw [(State.waitStep_fields s).2.2.2.2]
              have hjr_old : s.isRunning j = true := by
                rw [State.isRunning_iff] at hj ⊢
                refine ⟨by rw [← (State.waitStep_fields s).2.1]; exact hj.1, ?_⟩
                by_contra hd; simp only [Bool.not_eq_false] at hd
                have hdone_t : s.waitStep.done j = true := by
                  unfold State.waitStep; dsimp only; rw [if_neg hnc_fin.ne]
                  change (s.done j || _) = true; simp [hd]
                exact Bool.noConfusion (hj.2.symm.trans hdone_t)
              exact hrun_f i j hjr_old hm,
            fun l => by simp [State.isStarted, (State.waitStep_fields s).2.1, hord_iff l],
            hrem_ls,
            fun l hl => by rw [(State.waitStep_fields s).2.2.2.2]; exact hdone_ls l hl⟩
        change (State.run d p fuel (s.step d p)).finish (ord k) = _
        exact ih (s.step d p) loads r (by rw [hstep_w]; omega) hinv' hrk
  have hinv0 : Inv (State.init hm) (fun _ => 0) 0 :=
    ⟨State.valid_init hm p, Nat.zero_le n, rfl, ENNReal.zero_lt_top,
      fun _ => le_rfl,
      fun i => by simp [State.isFree_iff, State.isRunning_iff, State.init],
      fun _ _ h => by simp [State.isRunning_iff, State.init] at h,
      fun _ => by simp [State.isStarted, State.init],
      fun l _ => by simp,
      fun _ h => by omega⟩
  exact hrun (2 * n + 1) (State.init hm) (fun _ => 0) 0
    (by rw [State.wpotential_init hm]; omega) hinv0 (Nat.zero_le k.1)

/-- Convert a Boolean realization `ω : Fin (NB m k) → Bool` to durations on `lbInstance m k`. -/
def toDur (m k : ℕ) (ω : Fin (WseptGapGeneral.NB m k) → Bool) : Fin (m + WseptGapGeneral.NB m k) → ℝ≥0 :=
  fun j => if h : j.1 < m then 1 else if ω ⟨j.1 - m, by omega⟩ then LBNN m k else 0

/-- Rational durations matching `toDur` over `ℝ`. -/
def toDurQ (m k : ℕ) (ω : Fin (WseptGapGeneral.NB m k) → Bool) : Fin (m + WseptGapGeneral.NB m k) → ℚ :=
  fun j => if h : j.1 < m then 1 else if ω ⟨j.1 - m, by omega⟩ then WseptGapGeneral.LB m k else 0

/-- Rational weights matching `lbInstance.w` over `ℝ`. -/
def wQ (m k : ℕ) : Fin (m + WseptGapGeneral.NB m k) → ℚ :=
  fun j => if j.1 < m then 2 else WseptGapGeneral.wB m k

lemma toDur_coe_eq (m k : ℕ) (ω : Fin (WseptGapGeneral.NB m k) → Bool)
    (j : Fin (m + WseptGapGeneral.NB m k)) :
    (toDur m k ω j : ℝ) = (toDurQ m k ω j : ℝ) := by
  unfold toDur toDurQ; split_ifs <;> simp [LBNN_coe_eq]

lemma w_coe_eq (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (j : Fin (m + WseptGapGeneral.NB m k)) :
    ((lbInstance m k hm hk).w j : ℝ) = (wQ m k j : ℝ) := by
  unfold lbInstance wQ; dsimp only; split_ifs <;> simp [wBNN_coe_eq]

private lemma fin_list_sum_eq {n : ℕ} (f : Fin n → ℝ≥0∞) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  have : ((List.finRange n).map f).sum = ∑ k ∈ (List.finRange n).toFinset, f k :=
    (List.sum_toFinset f (List.nodup_finRange n)).symm
  rw [this]; congr 1; ext k; simp

/-- Expected cost of `staticListPolicy hm ord` on `lbInstance m k` equals the discrete sum over `ω`! -/
lemma lbInstance_list_cost_eq (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (ord : Fin (m + WseptGapGeneral.NB m k) ≃ Fin (m + WseptGapGeneral.NB m k)) :
    (staticListPolicy (by omega : 0 < m) ord).cost (by omega : 0 < m) (lbInstance m k hm hk) =
      ENNReal.ofReal (WseptGapGeneral.E m k fun ω =>
        WseptGapGeneral.cost (by omega : 0 < m)
          ((List.finRange (m + WseptGapGeneral.NB m k)).map fun r =>
            (wQ m k (ord r), toDurQ m k ω (ord r))) : ℝ) := by
  classical
  have hm0 : 0 < m := by omega
  let I := lbInstance m k hm hk
  let N := WseptGapGeneral.NB m k
  -- Discrete probability measure on `Fin N → Bool`
  let probNN : (Fin N → Bool) → ℝ≥0 := fun ω =>
    ∏ i : Fin N, if ω i then pBNN m k else 1 - pBNN m k
  let μω : Measure (Fin N → Bool) := ∑ ω : Fin N → Bool, (probNN ω : ℝ≥0∞) • Measure.dirac ω
  have hmap : μω.map (toDur m k) = I.P := by
    symm; refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.univ_pi hs)]
    have hsum_eval : μω (toDur m k ⁻¹' Set.univ.pi s) =
        ∑ ω : Fin N → Bool, (probNN ω : ℝ≥0∞) *
          (if ∀ j : Fin (m + N), toDur m k ω j ∈ s j then 1 else 0) := by
      have hfs : ∀ (t : Finset (Fin N → Bool)) (A : Set (Fin N → Bool)),
          (∑ ω ∈ t, (probNN ω : ℝ≥0∞) • Measure.dirac ω) A =
            ∑ ω ∈ t, ((probNN ω : ℝ≥0∞) • Measure.dirac ω) A := fun t A => by
        induction t using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Measure.add_apply, ih, Finset.sum_insert ha]
      rw [show μω = ∑ ω : Fin N → Bool, (probNN ω : ℝ≥0∞) • Measure.dirac ω from rfl, hfs]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Measure.smul_apply,
        Measure.dirac_apply' _ ((MeasurableSet.univ_pi hs).preimage (measurable_of_countable _)),
        Set.indicator_apply, smul_eq_mul]
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Pi.one_apply, mul_ite, mul_one, mul_zero]
      by_cases hall : ∀ j : Fin (m + N), toDur m k ω j ∈ s j
      · simp [hall]
      · rw [if_neg hall]
    rw [hsum_eval]
    -- Factor sum over ω : Fin N → Bool into product over i : Fin N!
    let g : Fin N → Bool → ℝ≥0∞ := fun i b =>
      (if b then (pBNN m k : ℝ≥0∞) else ((1 - pBNN m k : ℝ≥0) : ℝ≥0∞)) *
      (if (if b then LBNN m k else 0) ∈ s ⟨m + i.1, by omega⟩ then 1 else 0)
    have hsplit_prod : ∏ j : Fin (m + N), I.law j (s j) =
        (∏ j : Fin m, if (1 : ℝ≥0) ∈ s ⟨j.1, by omega⟩ then (1 : ℝ≥0∞) else 0) *
        ∏ i : Fin N, (g i true + g i false) := by
      have : (Finset.univ : Finset (Fin (m + N))) =
          (Finset.univ.image fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + N))) ∪
          (Finset.univ.image fun i : Fin N => (⟨m + i.1, by omega⟩ : Fin (m + N))) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
        by_cases hj : j.1 < m
        · left; exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
        · right; exact ⟨⟨j.1 - m, by omega⟩, Fin.ext (by dsimp; omega)⟩
      have hdisj : Disjoint
          (Finset.univ.image fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + N)))
          (Finset.univ.image fun i : Fin N => (⟨m + i.1, by omega⟩ : Fin (m + N))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx2
        have := congrArg Fin.val hi; dsimp at this; omega
      rw [this, Finset.prod_union hdisj,
        Finset.prod_image (g := fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + N))) (f := fun x => I.law x (s x))
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this)),
        Finset.prod_image (g := fun i : Fin N => (⟨m + i.1, by omega⟩ : Fin (m + N))) (f := fun x => I.law x (s x))
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        unfold I lbInstance; dsimp only; rw [if_pos j.2]
        simp [Measure.dirac_apply' _ (hs _), Set.indicator_apply]
      · refine Finset.prod_congr rfl fun i _ => ?_
        unfold I lbInstance; dsimp only; rw [if_neg (by omega : ¬ m + i.1 < m)]
        simp [bLaw, g, Measure.dirac_apply' _ (hs _), Set.indicator_apply]
    rw [hsplit_prod, show (∏ i : Fin N, (g i true + g i false)) = ∏ i : Fin N, ∑ b : Bool, g i b from
      Finset.prod_congr rfl fun i _ => by simp [Fintype.sum_bool], Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hA : ∀ j : Fin m, (1 : ℝ≥0) ∈ s ⟨j.1, by omega⟩
    · have hprodA : (∏ j : Fin m, if (1 : ℝ≥0) ∈ s ⟨j.1, by omega⟩ then (1 : ℝ≥0∞) else 0) = 1 :=
        Finset.prod_eq_one fun j _ => if_pos (hA j)
      rw [hprodA, one_mul]
      by_cases hB : ∀ i : Fin N, (if ω i then LBNN m k else 0) ∈ s ⟨m + i.1, by omega⟩
      · have hall : ∀ j : Fin (m + N), toDur m k ω j ∈ s j := fun j => by
          unfold toDur; by_cases hj : j.1 < m
          · rw [dif_pos hj]; exact hA ⟨j.1, hj⟩
          · rw [dif_neg hj]
            have := hB ⟨j.1 - m, by omega⟩
            have heq : (⟨m + (j.1 - m), by omega⟩ : Fin (m + N)) = j := Fin.ext (by dsimp; omega)
            rw [heq] at this; exact this
        rw [if_pos hall, mul_one]
        change (((∏ i : Fin N, if ω i = true then pBNN m k else 1 - pBNN m k) : ℝ≥0) : ℝ≥0∞) = _
        push_cast
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [g]; rw [if_pos (hB i), mul_one]
        cases ω i <;> simp
      · push Not at hB; obtain ⟨i, hi⟩ := hB
        have hnot : ¬ ∀ j : Fin (m + N), toDur m k ω j ∈ s j := fun hall => by
          have := hall ⟨m + i.1, by omega⟩
          unfold toDur at this; rw [dif_neg (show ¬ (⟨m + i.1, by omega⟩ : Fin (m + N)).1 < m by dsimp; omega)] at this
          have hidx : (⟨m + i.1 - m, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
          rw [hidx] at this; exact hi this
        rw [if_neg hnot, mul_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by dsimp only [g]; rw [if_neg hi, mul_zero])).symm
    · push Not at hA; obtain ⟨j, hj⟩ := hA
      have hnot : ¬ ∀ l : Fin (m + N), toDur m k ω l ∈ s l := fun hall => by
        have := hall ⟨j.1, by omega⟩; simp [toDur, j.2] at this; exact hj this
      rw [if_neg hnot, mul_zero, Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul]
  -- Now evaluate the integral using `hmap`!
  have hcost_eq_sum : (staticListPolicy hm0 ord).cost hm0 I =
      ∑ ω : Fin N → Bool, (probNN ω : ℝ≥0∞) *
        ∑ r : Fin (m + N), (I.w (ord r) : ℝ≥0∞) *
          (((lsNN hm0 (fun _ => 0) ((List.finRange (m + N)).map fun a => toDur m k ω (ord a)))[r.1]'(by simp)) : ℝ≥0∞) := by
    unfold Policy.cost Policy.meas staticListPolicy
    have hprod : (Measure.dirac ()).prod I.P = I.P.map (fun p => ((), p)) := by
      rw [Measure.dirac_prod]
    change ∫⁻ x, ∑ j, (I.w j : ℝ≥0∞) * (staticListPolicy hm0 ord).completionTime hm0 x j
      ∂((Measure.dirac ()).prod I.P) = _
    rw [hprod]
    refine (lintegral_finset_sum_enn Finset.univ
      (f := fun j x => (I.w j : ℝ≥0∞) * (staticListPolicy hm0 ord).completionTime hm0 x j)
      fun j _ => measurable_const.mul ((staticListPolicy hm0 ord).measurable_completionTime hm0 j)).trans ?_
    refine (Finset.sum_congr rfl fun j _ =>
      lintegral_const_mul _ ((staticListPolicy hm0 ord).measurable_completionTime hm0 j)).trans ?_
    have hsimp : ∀ j : Fin (m + N),
        ∫⁻ x, (staticListPolicy hm0 ord).completionTime hm0 x j ∂(I.P.map fun p => ((), p)) =
        ∫⁻ ω, (State.exec hm0 (listDecide hm0 0 ord) (toDur m k ω)).finish j ∂μω := fun j => by
      have h1 : ∫⁻ x, (staticListPolicy hm0 ord).completionTime hm0 x j
          ∂(I.P.map fun p => ((), p)) =
          ∫⁻ p, (staticListPolicy hm0 ord).completionTime hm0 ((), p) j ∂I.P :=
        lintegral_map ((staticListPolicy hm0 ord).measurable_completionTime hm0 j)
          (measurable_const.prodMk measurable_id)
      refine h1.trans ?_
      rw [← hmap]
      refine (lintegral_map (μ := μω)
        (f := fun p : Fin (m + N) → ℝ≥0 => (staticListPolicy hm0 ord).completionTime hm0 ((), p) j)
        (((staticListPolicy hm0 ord).measurable_completionTime hm0 j).comp
          (measurable_const.prodMk measurable_id))
        (g := toDur m k) (measurable_of_countable _)).trans ?_
      exact lintegral_congr fun _ => rfl
    refine (Finset.sum_congr rfl fun j _ => congrArg (fun z => (I.w j : ℝ≥0∞) * z) (hsimp j)).trans ?_
    rw [← Equiv.sum_comp ord]
    simp_rw [listPolicy_completionTime_eq_lsNN hm0 ord]
    have hlin_sum : ∀ (f : (Fin N → Bool) → ℝ≥0∞),
        ∫⁻ ω, f ω ∂μω = ∑ ω : Fin N → Bool, (probNN ω : ℝ≥0∞) * f ω := fun f => by
      have haux : ∀ (t : Finset (Fin N → Bool)),
          ∫⁻ ω, f ω ∂(∑ ω ∈ t, (probNN ω : ℝ≥0∞) • Measure.dirac ω) =
            ∑ ω ∈ t, (probNN ω : ℝ≥0∞) * f ω := fun t => by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, lintegral_add_measure, lintegral_smul_measure,
            lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul, ih, Finset.sum_insert ha]
      exact haux Finset.univ
    simp_rw [hlin_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hcost_eq_sum]
  rw [show ((WseptGapGeneral.E m k fun ω =>
      WseptGapGeneral.cost hm0 ((List.finRange (m + N)).map fun r =>
        (wQ m k (ord r), toDurQ m k ω (ord r)))) : ℝ) =
      ∑ ω : Fin N → Bool, (probNN ω : ℝ) *
        ∑ r : Fin (m + N), (I.w (ord r) : ℝ) *
          (((lsNN hm0 (fun _ => 0) ((List.finRange (m + N)).map fun a => toDur m k ω (ord a)))[r.1]'(by simp)) : ℝ) by
    unfold WseptGapGeneral.E
    push_cast
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1
    · simp only [WseptGapGeneral.prob, probNN]; push_cast
      refine Finset.prod_congr rfl fun i _ => ?_
      cases ω i
      · have hsub : ((1 - pBNN m k : ℝ≥0) : ℝ) = 1 - (pBNN m k : ℝ) := NNReal.coe_sub (pBNN_le_one m k hk)
        simp only [Bool.false_eq_true, ↓reduceIte, hsub, pBNN_coe_eq, Rat.cast_sub, Rat.cast_one]
      · simp [pBNN_coe_eq]
    · rw [WseptGapGeneral.cost, List.map_map, List.map_map]
      change (((List.zipWith (fun x y : ℚ => x * y)
        ((List.finRange (m + N)).map fun r => wQ m k (ord r))
        (WseptGapGeneral.ls hm0 (fun _ => 0) ((List.finRange (m + N)).map fun r => toDurQ m k ω (ord r)))).sum : ℚ) : ℝ) = _
      have hcast_ls := map_cast_lsNN_eq_ls hm0 (fun _ => 0) (fun _ => 0) (fun _ => by simp)
        ((List.finRange (m + N)).map fun r => toDurQ m k ω (ord r))
        ((List.finRange (m + N)).map fun r => toDur m k ω (ord r))
        (by simp only [List.map_map]; refine List.map_congr_left fun r _ => toDur_coe_eq m k ω (ord r))
      have hsum_zip : ∀ (l1Q l2Q : List ℚ) (l1N l2N : List ℝ≥0),
          l1N.map (fun x : ℝ≥0 => (x : ℝ)) = l1Q.map (fun x : ℚ => (x : ℝ)) →
          l2N.map (fun x : ℝ≥0 => (x : ℝ)) = l2Q.map (fun x : ℚ => (x : ℝ)) →
          ∀ (hl : l1N.length = l2N.length),
          (((List.zipWith (fun x y : ℚ => x * y) l1Q l2Q).sum : ℚ) : ℝ) =
          ∑ r : Fin l1N.length, (l1N[r.1] : ℝ) * (l2N[r.1]'(hl ▸ r.2) : ℝ) := by
        intro l1Q; induction l1Q with
        | nil =>
          intro l2Q l1N l2N h1 _ _
          cases l1N with
          | nil => simp
          | cons _ _ => simp at h1
        | cons a as ih =>
          intro l2Q l1N l2N h1 h2 hl
          cases l1N with
          | nil => simp at h1
          | cons a' as' =>
            cases l2N with
            | nil => simp at hl
            | cons b' bs' =>
              cases l2Q with
              | nil => simp at h2
              | cons b bs =>
                simp only [List.map_cons, List.cons.injEq] at h1 h2
                simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons,
                  Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
                  Rat.cast_add, Rat.cast_mul]
                rw [← h1.1, ← h2.1, ih bs as' bs' h1.2 h2.2 (by simpa using hl)]
      have hzip_eq := hsum_zip
        ((List.finRange (m + N)).map fun r => wQ m k (ord r))
        (WseptGapGeneral.ls hm0 (fun _ => 0) ((List.finRange (m + N)).map fun r => toDurQ m k ω (ord r)))
        ((List.finRange (m + N)).map fun r => I.w (ord r))
        (lsNN hm0 (fun _ => 0) ((List.finRange (m + N)).map fun r => toDur m k ω (ord r)))
        (by simp only [List.map_map]; refine List.map_congr_left fun r _ => w_coe_eq m k hm hk (ord r))
        hcast_ls (by simp)
      -- Wait: align `Fin ((List.finRange (m + N)).map ...).length` with `Fin (m + N)`
      rw [hzip_eq]
      exact Finset.sum_bij (fun (r : Fin ((List.finRange (m + N)).map fun r => I.w (ord r)).length) _ =>
          (⟨r.1, by have := r.2; simp only [List.length_map, List.length_finRange] at this; exact this⟩ : Fin (m + N)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
        (fun r _ => ⟨⟨r.1, by simp only [List.length_map, List.length_finRange]; exact r.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => by simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk])]
  rw [ENNReal.ofReal_sum_of_nonneg fun ω _ => by positivity]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity]
  congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- **Discrete lower bound in the unified `Policy` model** for all `m ≥ 2`, `k ≥ 2`. -/
theorem lb_ratio_discrete (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    let I := lbInstance m k hm hk
    let hm0 : 0 < m := by omega
    ((k : ℝ) ^ (m - 1) + 2 * (m : ℝ)) / ((m : ℝ) * ((m : ℝ) + 1) + 3) *
      (OPT m (m + WseptGapGeneral.NB m k) hm0 I).toReal ≤
      ((staticListPolicy hm0 (wseptOrd m k)).cost hm0 I).toReal ∧
    0 < (OPT m (m + WseptGapGeneral.NB m k) hm0 I).toReal ∧
    I.SCVLe ((k : ℝ) ^ (2 * m) - 1) := by
  intro I hm0
  have hmain := WseptGapGeneral.main m k hm hk
  have hw_eq : (staticListPolicy hm0 (wseptOrd m k)).cost hm0 I =
      ENNReal.ofReal (WseptGapGeneral.E m k fun ω =>
        WseptGapGeneral.cost hm0 (WseptGapGeneral.wseptJobs m k ω) : ℝ) := by
    rw [lbInstance_list_cost_eq m k hm hk (wseptOrd m k)]
    congr 1; norm_cast; unfold WseptGapGeneral.E
    refine Finset.sum_congr rfl fun ω _ => congrArg _ (congrArg (WseptGapGeneral.cost hm0) ?_)
    have hsplit : (List.finRange (m + WseptGapGeneral.NB m k)) =
        (List.finRange m).map (fun i => ⟨i.1, by omega⟩) ++
        (List.finRange (WseptGapGeneral.NB m k)).map (fun i => ⟨m + i.1, by omega⟩) := by
      apply List.ext_getElem
      · simp
      · intro r h1 h2; simp only [List.length_finRange] at h1
        by_cases hr : r < m
        · rw [List.getElem_append_left (by simp [hr])]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_finRange, List.getElem_map, List.length_map, List.length_finRange, Fin.cast_mk]
          apply Fin.ext; dsimp; omega
    simp only [wseptOrd, Equiv.refl_apply, hsplit, List.map_append, List.map_map,
      WseptGapGeneral.wseptJobs, WseptGapGeneral.aJobs, WseptGapGeneral.bJobs]
    congr 1
    · apply List.ext_getElem
      · simp
      · intro r h1 _
        have hlt : r < m := by simp at h1; exact h1
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Function.comp_apply, wQ, toDurQ, hlt, ↓reduceIte,
          WseptGapGeneral.aJobs, List.getElem_replicate]
        rfl
    · apply List.ext_getElem
      · simp
      · intro r h1 _
        have hlt : r < WseptGapGeneral.NB m k := by simp at h1; exact h1
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Function.comp_apply,
          wQ, toDurQ, show ¬ m + r < m by omega, ↓reduceDIte, ↓reduceIte,
          show m + r - m = r by omega]
  have ha_eq : (staticListPolicy hm0 (altOrd m k)).cost hm0 I =
      ENNReal.ofReal (WseptGapGeneral.E m k fun ω =>
        WseptGapGeneral.cost hm0 (WseptGapGeneral.altJobs m k ω) : ℝ) := by
    rw [lbInstance_list_cost_eq m k hm hk (altOrd m k)]
    congr 1; norm_cast; unfold WseptGapGeneral.E
    refine Finset.sum_congr rfl fun ω _ => congrArg _ (congrArg (WseptGapGeneral.cost hm0) ?_)
    have hsplit : (List.finRange (m + WseptGapGeneral.NB m k)) =
        (List.finRange (WseptGapGeneral.NB m k)).map (fun i => ⟨i.1, by omega⟩) ++
        (List.finRange m).map (fun i => ⟨WseptGapGeneral.NB m k + i.1, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro r h1 h2; simp only [List.length_finRange] at h1
        by_cases hr : r < WseptGapGeneral.NB m k
        · rw [List.getElem_append_left (by simp [hr])]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_finRange, List.getElem_map, List.length_map, List.length_finRange, Fin.cast_mk]
          apply Fin.ext; dsimp; omega
    simp only [hsplit, List.map_append, List.map_map,
      WseptGapGeneral.altJobs, WseptGapGeneral.aJobs, WseptGapGeneral.bJobs]
    congr 1
    · apply List.ext_getElem
      · simp
      · intro r h1 _
        have hlt : r < WseptGapGeneral.NB m k := by simp at h1; exact h1
        have h1' : ¬ m + r < m := by omega
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, altOrd,
          Equiv.coe_fn_mk, Function.comp_apply, dif_pos hlt,
          wQ, toDurQ, h1', ↓reduceDIte, ↓reduceIte,
          show m + r - m = r by omega]
    · apply List.ext_getElem
      · simp
      · intro r h1 _
        have hlt : r < m := by simp at h1; exact h1
        have h1' : ¬ WseptGapGeneral.NB m k + r < WseptGapGeneral.NB m k := by omega
        simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, altOrd,
          Equiv.coe_fn_mk, Function.comp_apply, dif_neg h1',
          show WseptGapGeneral.NB m k + r - WseptGapGeneral.NB m k = r by omega,
          wQ, toDurQ, hlt, ↓reduceIte, ↓reduceDIte, List.getElem_replicate]
  have hOPT_le_alt : (OPT m (m + WseptGapGeneral.NB m k) hm0 I).toReal ≤
      (WseptGapGeneral.E m k fun ω => WseptGapGeneral.cost hm0 (WseptGapGeneral.altJobs m k ω) : ℝ) := by
    have h1_raw := iInf_le (fun π => π.cost hm0 I) (staticListPolicy hm0 (altOrd m k))
    change OPT m (m + WseptGapGeneral.NB m k) hm0 I ≤ _ at h1_raw
    have h1 := h1_raw.trans ha_eq.le
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    have hnn : 0 ≤ (WseptGapGeneral.E m k fun ω =>
        WseptGapGeneral.cost hm0 (WseptGapGeneral.altJobs m k ω) : ℝ) := by
      by_contra hneg; push Not at hneg
      rw [ENNReal.ofReal_of_nonpos hneg.le] at ha_eq
      have hpos := lbInstance_OPT_ge_two_m m k hm hk
      rw [show OPT m (m + WseptGapGeneral.NB m k) hm0 I = 0 from le_antisymm (h1_raw.trans ha_eq.le) zero_le] at hpos
      exact not_lt_of_ge hpos (ENNReal.ofReal_pos.mpr (by positivity))
    rwa [ENNReal.toReal_ofReal hnn] at h2
  have hw_real : ((staticListPolicy hm0 (wseptOrd m k)).cost hm0 I).toReal =
      (WseptGapGeneral.E m k fun ω => WseptGapGeneral.cost hm0 (WseptGapGeneral.wseptJobs m k ω) : ℝ) := by
    rw [hw_eq, ENNReal.toReal_ofReal]
    have h1 : (0 : ℚ) ≤ WseptGapGeneral.E m k fun ω => WseptGapGeneral.cost hm0 (WseptGapGeneral.wseptJobs m k ω) := by
      have ha_nn : (0 : ℚ) ≤ WseptGapGeneral.E m k fun ω => WseptGapGeneral.cost hm0 (WseptGapGeneral.altJobs m k ω) := by
        exact_mod_cast (le_trans ENNReal.toReal_nonneg hOPT_le_alt)
      exact le_trans (mul_nonneg (by positivity) ha_nn) hmain.1
    exact_mod_cast h1
  refine ⟨?_, ?_, lbInstance_SCVLe m k hm hk le_rfl⟩
  · rw [hw_real]
    have hm1 : ((k : ℝ) ^ (m - 1) + 2 * (m : ℝ)) / ((m : ℝ) * ((m : ℝ) + 1) + 3) *
        (WseptGapGeneral.E m k fun ω => WseptGapGeneral.cost hm0 (WseptGapGeneral.altJobs m k ω) : ℝ) ≤
        (WseptGapGeneral.E m k fun ω => WseptGapGeneral.cost hm0 (WseptGapGeneral.wseptJobs m k ω) : ℝ) := by
      have hq := hmain.1
      have hcast : (((((k : ℚ) ^ (m - 1) + 2 * (m : ℚ)) / ((m : ℚ) * ((m : ℚ) + 1) + 3) *
          WseptGapGeneral.E m k fun ω => WseptGapGeneral.cost hm0 (WseptGapGeneral.altJobs m k ω)) : ℚ) : ℝ) ≤
          ((WseptGapGeneral.E m k fun ω => WseptGapGeneral.cost hm0 (WseptGapGeneral.wseptJobs m k ω) : ℚ) : ℝ) :=
        Rat.cast_le.mpr hq
      push_cast at hcast
      exact hcast
    exact le_trans (mul_le_mul_of_nonneg_left hOPT_le_alt (by positivity)) hm1
  · have hpos := lbInstance_OPT_ge_two_m m k hm hk
    have := ENNReal.toReal_mono (OPT_lt_top hm0 I).ne hpos
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    linarith [show (0 : ℝ) < 2 * (m : ℝ) by positivity]

/-- **Continuous real-`Δ` lower bound in the unified `Policy` model**:
for all `m ≥ 2` and all real `Δ ≥ 2^(2m) - 1`, there exists an instance with `SCVLe Δ`,
`0 < OPT`, and a WSEPT order whose cost ratio is at least `cLower m * Δ^((m-1)/(2m))`. -/
theorem lb_ratio_continuous (m : ℕ) (hm : 2 ≤ m) {Δ : ℝ}
    (hΔ : (2 : ℝ) ^ (2 * m) - 1 ≤ Δ) :
    ∃ (n : ℕ) (I : Instance n) (ord : Fin n ≃ Fin n),
      I.SCVLe Δ ∧
      Antitone (fun i => (I.w (ord i) : ℝ) / I.mean (ord i)) ∧
      0 < (OPT m n (by omega : 0 < m) I).toReal ∧
      cLower m * Δ ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) *
        (OPT m n (by omega : 0 < m) I).toReal ≤
        ((staticListPolicy (by omega : 0 < m) ord).cost (by omega : 0 < m) I).toReal := by
  classical
  have hm0 : 0 < m := by omega
  obtain ⟨hk2, hk_le, hk_ge⟩ := continuous_delta_round m hm hΔ
  set k := Nat.floor ((Δ + 1) ^ (1 / (2 * (m : ℝ))))
  obtain ⟨hrat, hOPTpos, hSCVk⟩ := lb_ratio_discrete m k hm hk2
  refine ⟨m + WseptGapGeneral.NB m k, lbInstance m k hm hk2, wseptOrd m k,
    fun j => le_trans (hSCVk j) (ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_right (show (k : ℝ) ^ (2 * m) - 1 + 1 ≤ Δ + 1 by linarith)
        (sq_nonneg ((lbInstance m k hm hk2).mean j))
      exact this)),
    wseptOrd_antitone m k hm hk2, hOPTpos, ?_⟩
  have hc_le : cLower m * Δ ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) ≤
      ((k : ℝ) ^ (m - 1) + 2 * (m : ℝ)) / ((m : ℝ) * ((m : ℝ) + 1) + 3) := by
    unfold cLower
    have hDpos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) + 3 := by positivity
    calc 1 / ((2 : ℝ) ^ (m - 1) * ((m : ℝ) * ((m : ℝ) + 1) + 3)) * Δ ^ (((m : ℝ) - 1) / (2 * (m : ℝ)))
        = (Δ ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (2 : ℝ) ^ (m - 1)) / ((m : ℝ) * ((m : ℝ) + 1) + 3) := by
          field_simp
      _ ≤ (k : ℝ) ^ (m - 1) / ((m : ℝ) * ((m : ℝ) + 1) + 3) :=
          div_le_div_of_nonneg_right hk_ge hDpos.le
      _ ≤ ((k : ℝ) ^ (m - 1) + 2 * (m : ℝ)) / ((m : ℝ) * ((m : ℝ) + 1) + 3) :=
          div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity]) hDpos.le
  exact le_trans (mul_le_mul_of_nonneg_right hc_le hOPTpos.le) hrat

end LowerBridge

end WseptFixedMachines
