import CubeRootScheduling.Upper.Defs
import CubeRootScheduling.Opt
import CubeRootScheduling.Upper.Alg
import CubeRootScheduling.Upper.Consistency
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

namespace CubeRootScheduling.Upper

open scoped BigOperators Classical

noncomputable section

/-!
# Robustness Bound for the Two-Regime Dyadic Random-Probing Scheduler

We prove that for every `R ≥ 16`, every `n : ℕ`, and all positive vectors `y, p : Fin n → ℝ`,
the two-regime dyadic random-probing scheduler `dyadicProbeScheduler R hR` achieves:
`expectedCost (dyadicProbeScheduler R hR) n y p ≤ 100 * (R : ℝ) * optCost n p`.
-/

/-! ## Section 1: Monotonicity of `kOf`, `mOf`, `AOf`, and Pre-Mismatch Time Bound -/

lemma kOf_mono {n : ℕ} (y' : Fin n → ℝ) {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    kOf y' T₁ ≤ kOf y' T₂ := by
  unfold kOf
  exact Finset.card_le_card (fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    linarith)

lemma mOf_antitone {n : ℕ} (y' : Fin n → ℝ) {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    mOf y' T₂ ≤ mOf y' T₁ := by
  unfold mOf
  have hk := kOf_mono y' h
  omega

lemma AOf_mono {n : ℕ} (hn : 1 ≤ n) {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (h12 : T₁ ≤ T₂) (hT₂ : T₂ ≤ prefixSum y' n) :
    AOf y' T₁ ≤ AOf y' T₂ := by
  unfold AOf
  set k₁ := kOf y' T₁
  set k₂ := kOf y' T₂
  have hk12 : k₁ ≤ k₂ := kOf_mono y' h12
  have hk2_lt : k₂ < n := kOf_lt_n hy hT₂ hn
  have hk1_lt : k₁ < n := lt_of_le_of_lt hk12 hk2_lt
  obtain ⟨hlo1, hhi1⟩ := kOf_spec hy hT₁ (le_trans h12 hT₂) hn
  obtain ⟨hlo2, hhi2⟩ := kOf_spec hy (lt_of_lt_of_le hT₁ h12) hT₂ hn
  set x₁ : Fin (k₁ + 1) → ℝ := fun i =>
    if h : i.1 < k₁ ∧ i.1 < n then y' ⟨i.1, h.2⟩ else eOf y' T₁
  set x₂ : Fin (k₂ + 1) → ℝ := fun i =>
    if h : i.1 < k₂ ∧ i.1 < n then y' ⟨i.1, h.2⟩ else eOf y' T₂
  let f : Fin (k₁ + 1) → Fin (k₂ + 1) := fun i => ⟨i.1, by omega⟩
  have hf_inj : Function.Injective f := fun a b hab => Fin.ext (Fin.mk.inj hab)
  have hx1_nn : ∀ i, 0 ≤ x₁ i := fun i => by
    dsimp [x₁]; split_ifs
    · exact le_of_lt (hy _)
    · dsimp [eOf]; linarith
  have hx2_nn : ∀ i, 0 ≤ x₂ i := fun i => by
    dsimp [x₂]; split_ifs
    · exact le_of_lt (hy _)
    · dsimp [eOf]; linarith
  have hle : ∀ i : Fin (k₁ + 1), x₁ i ≤ x₂ (f i) := by
    intro i
    dsimp [x₁, x₂, f]
    by_cases hi : i.1 < k₁
    · have h1 : i.1 < k₁ ∧ i.1 < n := ⟨hi, by omega⟩
      have h2 : i.1 < k₂ ∧ i.1 < n := ⟨by omega, by omega⟩
      simp [h1, h2]
    · have hik : i.1 = k₁ := by omega
      have hnot1 : ¬ (i.1 < k₁ ∧ i.1 < n) := by omega
      simp only [hnot1, ↓reduceDIte]
      by_cases heq : k₁ = k₂
      · have hnot2 : ¬ (i.1 < k₂ ∧ i.1 < n) := by omega
        simp only [hnot2, ↓reduceDIte, eOf]
        have : kOf y' T₁ = kOf y' T₂ := heq
        rw [this]; linarith
      · have h2 : i.1 < k₂ ∧ i.1 < n := ⟨by omega, by omega⟩
        simp only [h2]
        dsimp [eOf]
        have hs := prefixSum_succ y' hk1_lt
        have heq_y : y' ⟨i.1, h2.2⟩ = y' ⟨k₁, hk1_lt⟩ := by congr 1; exact Fin.ext hik
        rw [heq_y]
        linarith
  calc optCost (k₁ + 1) x₁
      ≤ optCost (k₁ + 1) (x₂ ∘ f) := optCost_mono hle
    _ ≤ optCost (k₂ + 1) x₂ := optCost_subset_le f hf_inj hx2_nn

lemma AOf_le_optCost_and_T_le {n : ℕ} (hn : 1 ≤ n) {y' p' : Fin n → ℝ}
    (hy : ∀ j, 0 < y' j) (hp : ∀ j, 0 < p' j)
    {K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n) {T : ℝ}
    (hTK_lo : prefixSum y' K ≤ T) (hTn : T ≤ prefixSum y' n)
    (hTK_hi : ∀ hK : K < n, T ≤ prefixSum y' (K + 1) ∧ T - prefixSum y' K ≤ p' ⟨K, hK⟩)
    (hagree : ∀ j : Fin n, j.1 < K → p' j = y' j) :
    AOf y' T ≤ optCost n p' ∧ T ≤ optCost n p' ∧ n - K ≤ mOf y' T + 1 := by
  have hT0 : 0 < T := by
    have h1 : 0 < prefixSum y' K := by
      have h0 : y' ⟨0, by omega⟩ = prefixSum y' 1 := by
        rw [prefixSum_succ y' (by omega), prefixSum_zero, zero_add]
      have hle := prefixSum_mono hy hK1 hKn
      linarith [hy ⟨0, by omega⟩]
    linarith
  set k := kOf y' T
  have hk_lt : k < n := kOf_lt_n hy hTn hn
  obtain ⟨hlo, hhi⟩ := kOf_spec hy hT0 hTn hn
  have hk_cases : (k < K) ∨ (∃ hK : K < n, k = K) := by
    by_cases hlt : T = prefixSum y' K
    · left
      by_contra hge
      push Not at hge
      have h1 := prefixSum_mono hy hge (le_of_lt hk_lt)
      linarith
    · have hgt : prefixSum y' K < T := lt_of_le_of_ne hTK_lo (Ne.symm hlt)
      have hK_lt : K < n := by
        by_contra hge
        have hEq : K = n := by omega
        subst hEq; linarith
      right
      refine ⟨hK_lt, kOf_eq_of_bounds hy hK_lt hgt (hTK_hi hK_lt).1⟩
  have hm_bound : n - K ≤ mOf y' T + 1 := by
    unfold mOf
    rcases hk_cases with hlt | ⟨hK_lt, heq⟩ <;> omega
  set x : Fin (k + 1) → ℝ := fun i =>
    if h : i.1 < k ∧ i.1 < n then y' ⟨i.1, h.2⟩ else eOf y' T
  have hx_nn : ∀ i, 0 ≤ x i := fun i => by
    dsimp [x]; split_ifs
    · exact le_of_lt (hy _)
    · dsimp [eOf]; linarith
  let f : Fin (k + 1) → Fin n := fun i => ⟨i.1, by omega⟩
  have hf_inj : Function.Injective f := fun a b hab => Fin.ext (Fin.mk.inj hab)
  have hx_le_p : ∀ i : Fin (k + 1), x i ≤ p' (f i) := by
    intro i
    dsimp [x, f]
    split_ifs with h
    · have hiK : i.1 < K := by rcases hk_cases with hlt | ⟨_, heq⟩ <;> omega
      rw [hagree ⟨i.1, h.2⟩ hiK]
    · have hik : i.1 = k := by omega
      have hfeq : (⟨i.1, by omega⟩ : Fin n) = ⟨k, hk_lt⟩ := Fin.ext hik
      rw [hfeq]
      rcases hk_cases with hlt | ⟨hK_lt, heq⟩
      · rw [hagree ⟨k, hk_lt⟩ hlt]
        dsimp [eOf]
        have hs := prefixSum_succ y' hk_lt
        linarith
      · have hpeq : p' ⟨k, hk_lt⟩ = p' ⟨K, hK_lt⟩ := by congr 1; exact Fin.ext heq
        rw [hpeq]
        dsimp [eOf]
        have : prefixSum y' (kOf y' T) = prefixSum y' K := by rw [show kOf y' T = K from heq]
        rw [this]
        exact (hTK_hi hK_lt).2
  have hA_le : AOf y' T ≤ optCost n p' := by
    unfold AOf
    calc optCost (k + 1) x
        ≤ optCost (k + 1) (p' ∘ f) := optCost_mono hx_le_p
      _ ≤ optCost n p' := optCost_subset_le f hf_inj (fun j => le_of_lt (hp j))
  have hx_sum : ∑ i : Fin (k + 1), x i = T := by
    rw [Fin.sum_univ_castSucc]
    have hlast : x (Fin.last k) = eOf y' T := by simp [x]
    rw [hlast]
    have hpre : ∑ i : Fin k, x i.castSucc = prefixSum y' k := by
      unfold prefixSum
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro i _; simp [i.2]
      · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩
      · intro i _
        have hi : i.1 < k ∧ i.1 < n := ⟨i.2, by omega⟩
        simp [x, hi]
    rw [hpre]; dsimp [eOf]; ring
  have hT_le : T ≤ optCost n p' := by
    calc T = ∑ i : Fin (k + 1), x i := hx_sum.symm
      _ ≤ optCost (k + 1) x := sum_le_optCost hx_nn
      _ = AOf y' T := rfl
      _ ≤ optCost n p' := hA_le
  exact ⟨hA_le, hT_le, hm_bound⟩

/-- Pre-mismatch wall-clock time bound: for `R ≥ 16` and `T ≥ y' 0`,
    `T + (step1.duration - y' 0) + ∑_{2^ℓ ≤ T} 2 * tau R y' ℓ ≤ 2 * T`. -/
lemma pre_mismatch_time_le_two_mul {n : ℕ} (hn : 2 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (u₁ u₂ : Fin (n - 1))
    {T : ℝ} (hT : y' ⟨0, by omega⟩ ≤ T) :
    T + ((regime1Step hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂).1.duration - y' ⟨0, by omega⟩) +
      ∑ ℓ ∈ (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ ≤ T), 2 * tau R y' ℓ ≤
      2 * T := by
  have hy0 : 0 < y' ⟨0, by omega⟩ := hy ⟨0, by omega⟩
  have hT0 : 0 < T := lt_of_lt_of_le hy0 hT
  have hR16 : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hstep1 : (regime1Step hn R hR y' hy0 u₁ u₂).1.duration - y' ⟨0, by omega⟩ ≤ (1 / 64) * T := by
    have hsub := regime1Step_duration_sub_le hn R hR y' hy0 u₁ u₂
    split_ifs at hsub with hsmall
    · linarith
    · have hn16 : (16 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        have : 16 ≤ n - 1 := by omega
        exact_mod_cast this
      have hprod : (256 : ℝ) ≤ (R : ℝ) * ((n - 1 : ℕ) : ℝ) := by nlinarith
      have hcoef : 4 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 1 / 64 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      calc (regime1Step hn R hR y' hy0 u₁ u₂).1.duration - y' ⟨0, by omega⟩
          ≤ (4 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))) * y' ⟨0, by omega⟩ := hsub
        _ ≤ (1 / 64) * y' ⟨0, by omega⟩ := mul_le_mul_of_nonneg_right hcoef (le_of_lt hy0)
        _ ≤ (1 / 64) * T := mul_le_mul_of_nonneg_left hT (by norm_num)
  set S := (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ ≤ T)
  have hterm : ∀ ℓ ∈ S, 2 * tau R y' ℓ ≤ (1 / 16) * (2 : ℝ) ^ ℓ := by
    intro ℓ hℓ
    have hmem := (mem_activeScales (by omega) R hy).mp (Finset.mem_filter.mp hℓ).1
    have hm16 : (16 : ℝ) ≤ (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) := by
      have : 16 ≤ mOf y' ((2 : ℝ) ^ ℓ) := le_trans hR hmem.2.2.1
      exact_mod_cast this
    have hprod : (256 : ℝ) ≤ (R : ℝ) * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) := by nlinarith
    have h2pos : 0 < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) ℓ
    unfold tau
    have hrew : 2 * (8 * (2 : ℝ) ^ ℓ / ((R : ℝ) * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ))) =
        (16 / ((R : ℝ) * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ))) * (2 : ℝ) ^ ℓ := by ring
    rw [hrew]
    have hcoef : 16 / ((R : ℝ) * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact mul_le_mul_of_nonneg_right hcoef (le_of_lt h2pos)
  set ℓ_max : ℤ := ⌊Real.logb 2 T⌋
  have hmax : ∀ ℓ ∈ S, ℓ ≤ ℓ_max := by
    intro ℓ hℓ
    have hle : (2 : ℝ) ^ ℓ ≤ T := (Finset.mem_filter.mp hℓ).2
    have hlog : (ℓ : ℝ) ≤ Real.logb 2 T := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hT0]
      simpa [Real.rpow_intCast] using hle
    exact Int.le_floor.mpr hlog
  have h2max : (2 : ℝ) ^ ℓ_max ≤ T := by
    have hfl : (ℓ_max : ℝ) ≤ Real.logb 2 T := Int.floor_le _
    rw [Real.le_logb_iff_rpow_le (by norm_num) hT0] at hfl
    simpa [Real.rpow_intCast] using hfl
  have hsum : ∑ ℓ ∈ S, 2 * tau R y' ℓ ≤ (1 / 8) * T := by
    calc ∑ ℓ ∈ S, 2 * tau R y' ℓ
        ≤ ∑ ℓ ∈ S, (1 / 16) * (2 : ℝ) ^ ℓ := Finset.sum_le_sum hterm
      _ = (1 / 16) * ∑ ℓ ∈ S, (2 : ℝ) ^ ℓ := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 16) * (2 * (2 : ℝ) ^ ℓ_max) :=
          mul_le_mul_of_nonneg_left (sum_zpow_two_le hmax) (by norm_num)
      _ ≤ (1 / 16) * (2 * T) := by linarith
      _ = (1 / 8) * T := by ring
  linarith

/-! ## Section 2: Regime 1 Actual Duration & Algebraic Pairing Expectation Bound -/

/-- Actual duration executed by `regime1Step` on true job sizes `p'`. -/
def regime1ActualDur {n : ℕ} (hn : 2 ≤ n) (R : ℕ) (hR : 16 ≤ R) (y' : Fin n → ℝ)
    (hy0 : 0 < y' ⟨0, by omega⟩) (u₁ u₂ : Fin (n - 1)) (p' : Fin n → ℝ) : ℝ :=
  let step := (regime1Step hn R hR y' hy0 u₁ u₂).1
  let A := Finset.univ.filter (fun j : Fin n => 0 < step.rate j)
  if hA : A.Nonempty then
    min step.duration (A.inf' hA (fun j => p' j / step.rate j))
  else step.duration

lemma regime1ActualDur_le_step {n : ℕ} (hn : 2 ≤ n) (R : ℕ) (hR : 16 ≤ R) (y' : Fin n → ℝ)
    (hy0 : 0 < y' ⟨0, by omega⟩) (u₁ u₂ : Fin (n - 1)) (p' : Fin n → ℝ) :
    regime1ActualDur hn R hR y' hy0 u₁ u₂ p' ≤ (regime1Step hn R hR y' hy0 u₁ u₂).1.duration := by
  unfold regime1ActualDur
  dsimp only
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma regime1ActualDur_pos {n : ℕ} (hn : 2 ≤ n) (R : ℕ) (hR : 16 ≤ R) (y' : Fin n → ℝ)
    (hy0 : 0 < y' ⟨0, by omega⟩) (u₁ u₂ : Fin (n - 1)) {p' : Fin n → ℝ} (hp : ∀ j, 0 < p' j) :
    0 < regime1ActualDur hn R hR y' hy0 u₁ u₂ p' := by
  unfold regime1ActualDur
  dsimp only
  split_ifs with hA
  · refine lt_min (regime1Step hn R hR y' hy0 u₁ u₂).1.duration_pos ?_
    rw [Finset.lt_inf'_iff hA]
    intro j hj
    exact div_pos (hp j) (Finset.mem_filter.mp hj).2
  · exact (regime1Step hn R hR y' hy0 u₁ u₂).1.duration_pos

/-- Pointwise bound on `n * regime1ActualDur` via the two random probes `u₁, u₂`. -/
lemma mul_regime1ActualDur_le {n : ℕ} (hn : 2 ≤ n) (R : ℕ) (hR : 16 ≤ R) (y' : Fin n → ℝ)
    (hy0 : 0 < y' ⟨0, by omega⟩) (u₁ u₂ : Fin (n - 1)) {p' : Fin n → ℝ} (hp : ∀ j, 0 < p' j) :
    (n : ℝ) * regime1ActualDur hn R hR y' hy0 u₁ u₂ p' ≤
      if n - 1 < R then
        (R : ℝ) * optCost n p'
      else
        (5 / 4 : ℝ) * (R : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 2 *
          min (p' ⟨u₁.1 + 1, by omega⟩) (p' ⟨u₂.1 + 1, by omega⟩) := by
  split_ifs with hsmall
  · have hstep_eq : (regime1Step hn R hR y' hy0 u₁ u₂).1 =
        unitJobStep ⟨0, by omega⟩ (y' ⟨0, by omega⟩) hy0 (some ⟨0, by omega⟩) := by
      unfold regime1Step; simp [hsmall]
    have hdur_le : regime1ActualDur hn R hR y' hy0 u₁ u₂ p' ≤ p' ⟨0, by omega⟩ := by
      unfold regime1ActualDur
      dsimp only
      set step := (regime1Step hn R hR y' hy0 u₁ u₂).1
      set A := Finset.univ.filter (fun j : Fin n => 0 < step.rate j)
      have h0r : step.rate ⟨0, by omega⟩ = 1 := by simp [step, hstep_eq, unitJobStep]
      have h0A : (⟨0, by omega⟩ : Fin n) ∈ A := by simp [A, h0r]
      have hA : A.Nonempty := ⟨⟨0, by omega⟩, h0A⟩
      simp only [hA, ↓reduceDIte]
      calc min step.duration (A.inf' hA (fun j => p' j / step.rate j))
          ≤ A.inf' hA (fun j => p' j / step.rate j) := min_le_right _ _
        _ ≤ p' ⟨0, by omega⟩ / step.rate ⟨0, by omega⟩ := Finset.inf'_le _ h0A
        _ = p' ⟨0, by omega⟩ := by rw [h0r, div_one]
    have hp0_le : p' ⟨0, by omega⟩ ≤ optCost n p' := by
      calc p' ⟨0, by omega⟩
          ≤ ∑ j : Fin n, p' j :=
            Finset.single_le_sum (fun j _ => le_of_lt (hp j)) (Finset.mem_univ _)
        _ ≤ optCost n p' := sum_le_optCost (fun j => le_of_lt (hp j))
    have hnR : (n : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : n ≤ R)
    calc (n : ℝ) * regime1ActualDur hn R hR y' hy0 u₁ u₂ p'
        ≤ (n : ℝ) * p' ⟨0, by omega⟩ := mul_le_mul_of_nonneg_left hdur_le (Nat.cast_nonneg n)
      _ ≤ (R : ℝ) * p' ⟨0, by omega⟩ := mul_le_mul_of_nonneg_right hnR (le_of_lt (hp _))
      _ ≤ (R : ℝ) * optCost n p' := mul_le_mul_of_nonneg_left hp0_le (Nat.cast_nonneg R)
  · set step := (regime1Step hn R hR y' hy0 u₁ u₂).1
    set A := Finset.univ.filter (fun j : Fin n => 0 < step.rate j)
    set α₀ : ℝ := 1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast this
    have hα_pos : 0 < α₀ := div_pos one_pos (mul_pos hR_pos hnm1_pos)
    set j₁ : Fin n := ⟨u₁.1 + 1, by omega⟩
    set j₂ : Fin n := ⟨u₂.1 + 1, by omega⟩
    have hr_ge1 : α₀ ≤ step.rate j₁ := by
      dsimp only [step, regime1Step]
      simp only [hsmall, ↓reduceDIte, j₁]
      have hne0 : ¬ (u₁.1 + 1 = 0) := by omega
      simp only [hne0, ↓reduceIte, zero_add]
      split_ifs <;> linarith
    have hr_ge2 : α₀ ≤ step.rate j₂ := by
      dsimp only [step, regime1Step]
      simp only [hsmall, ↓reduceDIte, j₂]
      have hne0 : ¬ (u₂.1 + 1 = 0) := by omega
      simp only [hne0, ↓reduceIte, zero_add]
      split_ifs <;> linarith
    have hj1A : j₁ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hα_pos hr_ge1⟩
    have hj2A : j₂ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hα_pos hr_ge2⟩
    have hA : A.Nonempty := ⟨j₁, hj1A⟩
    have hle1 : regime1ActualDur hn R hR y' hy0 u₁ u₂ p' ≤ (R : ℝ) * ((n - 1 : ℕ) : ℝ) * p' j₁ := by
      change (if hA' : A.Nonempty then min step.duration (A.inf' hA' fun j => p' j / step.rate j)
        else step.duration) ≤ _
      rw [dif_pos hA]
      calc min step.duration (A.inf' hA (fun j => p' j / step.rate j))
          ≤ p' j₁ / step.rate j₁ := le_trans (min_le_right _ _) (Finset.inf'_le _ hj1A)
        _ ≤ p' j₁ / α₀ := div_le_div_of_nonneg_left (le_of_lt (hp j₁)) hα_pos hr_ge1
        _ = (R : ℝ) * ((n - 1 : ℕ) : ℝ) * p' j₁ := by
            dsimp [α₀]; field_simp [ne_of_gt hR_pos, ne_of_gt hnm1_pos]
    have hle2 : regime1ActualDur hn R hR y' hy0 u₁ u₂ p' ≤ (R : ℝ) * ((n - 1 : ℕ) : ℝ) * p' j₂ := by
      change (if hA' : A.Nonempty then min step.duration (A.inf' hA' fun j => p' j / step.rate j)
        else step.duration) ≤ _
      rw [dif_pos hA]
      calc min step.duration (A.inf' hA (fun j => p' j / step.rate j))
          ≤ p' j₂ / step.rate j₂ := le_trans (min_le_right _ _) (Finset.inf'_le _ hj2A)
        _ ≤ p' j₂ / α₀ := div_le_div_of_nonneg_left (le_of_lt (hp j₂)) hα_pos hr_ge2
        _ = (R : ℝ) * ((n - 1 : ℕ) : ℝ) * p' j₂ := by
            dsimp [α₀]; field_simp [ne_of_gt hR_pos, ne_of_gt hnm1_pos]
    have hdur_min : regime1ActualDur hn R hR y' hy0 u₁ u₂ p' ≤
        (R : ℝ) * ((n - 1 : ℕ) : ℝ) * min (p' j₁) (p' j₂) := by
      rw [mul_min_of_nonneg _ _ (mul_nonneg (le_of_lt hR_pos) (le_of_lt hnm1_pos))]
      exact le_min hle1 hle2
    have hn_le : (n : ℝ) ≤ (5 / 4 : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      have h17 : 17 ≤ n := by omega
      have hnat : 4 * n ≤ 5 * (n - 1) := by omega
      have hreal : (4 : ℝ) * (n : ℝ) ≤ 5 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hmin_nn : 0 ≤ (R : ℝ) * ((n - 1 : ℕ) : ℝ) * min (p' j₁) (p' j₂) :=
      mul_nonneg (mul_nonneg (le_of_lt hR_pos) (le_of_lt hnm1_pos))
        (le_min (le_of_lt (hp j₁)) (le_of_lt (hp j₂)))
    calc (n : ℝ) * regime1ActualDur hn R hR y' hy0 u₁ u₂ p'
        ≤ (n : ℝ) * ((R : ℝ) * ((n - 1 : ℕ) : ℝ) * min (p' j₁) (p' j₂)) :=
          mul_le_mul_of_nonneg_left hdur_min (Nat.cast_nonneg n)
      _ ≤ ((5 / 4 : ℝ) * ((n - 1 : ℕ) : ℝ)) *
            ((R : ℝ) * ((n - 1 : ℕ) : ℝ) * min (p' j₁) (p' j₂)) :=
          mul_le_mul_of_nonneg_right hn_le hmin_nn
      _ = (5 / 4 : ℝ) * (R : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 2 * min (p' j₁) (p' j₂) := by ring

/-- Average of `n * regime1ActualDur` over uniform `(u₁, u₂) ∈ Fin (n - 1) × Fin (n - 1)`
    is at most `(5 / 2) * R * optCost n p'`. -/
lemma avg_mul_regime1ActualDur_le {n : ℕ} (hn : 2 ≤ n) (R : ℕ) (hR : 16 ≤ R) (y' : Fin n → ℝ)
    (hy0 : 0 < y' ⟨0, by omega⟩) {p' : Fin n → ℝ} (hp : ∀ j, 0 < p' j) :
    (∑ u : Fin (n - 1) × Fin (n - 1),
        (n : ℝ) * regime1ActualDur hn R hR y' hy0 u.1 u.2 p') /
      (Fintype.card (Fin (n - 1) × Fin (n - 1)) : ℝ) ≤
      (5 / 2 : ℝ) * (R : ℝ) * optCost n p' := by
  have hcard : (Fintype.card (Fin (n - 1) × Fin (n - 1)) : ℝ) = ((n - 1 : ℕ) : ℝ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hcard_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) ^ 2 := sq_pos_of_pos hnm1_pos
  rw [hcard, div_le_iff₀ hcard_pos]
  by_cases hsmall : n - 1 < R
  · calc ∑ u : Fin (n - 1) × Fin (n - 1), (n : ℝ) * regime1ActualDur hn R hR y' hy0 u.1 u.2 p'
        ≤ ∑ _u : Fin (n - 1) × Fin (n - 1), (R : ℝ) * optCost n p' := by
          refine Finset.sum_le_sum fun u _ => ?_
          have h := mul_regime1ActualDur_le hn R hR y' hy0 u.1 u.2 hp
          simpa [hsmall] using h
      _ = ((n - 1 : ℕ) : ℝ) ^ 2 * ((R : ℝ) * optCost n p') := by
          simp [Finset.sum_const, nsmul_eq_mul, sq]
      _ ≤ (5 / 2 : ℝ) * (R : ℝ) * optCost n p' * ((n - 1 : ℕ) : ℝ) ^ 2 := by
          have hopt : 0 ≤ optCost n p' := optCost_nonneg (fun j => le_of_lt (hp j))
          have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
          have hprod : 0 ≤ (R : ℝ) * optCost n p' := mul_nonneg hRnn hopt
          nlinarith
  · have hsum_min : ∑ u : Fin (n - 1) × Fin (n - 1),
        min (p' ⟨u.1.1 + 1, by omega⟩) (p' ⟨u.2.1 + 1, by omega⟩) ≤ 2 * optCost n p' := by
      let f : Fin (n - 1) → Fin n := fun u => ⟨u.1 + 1, by omega⟩
      have hf : Function.Injective f := fun a b hab => Fin.ext (by
        have h := Fin.mk.inj hab; omega)
      rw [Fintype.sum_prod_type]
      calc ∑ u₁ : Fin (n - 1), ∑ u₂ : Fin (n - 1), min (p' (f u₁)) (p' (f u₂))
          ≤ ∑ u₁ : Fin (n - 1), ∑ j : Fin n, min (p' (f u₁)) (p' j) := by
            refine Finset.sum_le_sum fun u₁ _ => ?_
            rw [← Finset.sum_image (f := fun j => min (p' (f u₁)) (p' j)) (g := f)
              (fun a _ b _ hab => hf hab)]
            exact Finset.sum_le_univ_sum_of_nonneg (fun j => le_min (le_of_lt (hp _)) (le_of_lt (hp j)))
        _ = ∑ i ∈ Finset.univ.image f, ∑ j : Fin n, min (p' i) (p' j) := by
            rw [Finset.sum_image (fun a _ b _ hab => hf hab)]
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, min (p' i) (p' j) :=
            Finset.sum_le_univ_sum_of_nonneg (fun i =>
              Finset.sum_nonneg fun j _ => le_min (le_of_lt (hp i)) (le_of_lt (hp j)))
        _ ≤ 2 * optCost n p' := sum_min_le_two_optCost (fun j => le_of_lt (hp j))
    calc ∑ u : Fin (n - 1) × Fin (n - 1), (n : ℝ) * regime1ActualDur hn R hR y' hy0 u.1 u.2 p'
        ≤ ∑ u : Fin (n - 1) × Fin (n - 1),
            (5 / 4 : ℝ) * (R : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 2 *
              min (p' ⟨u.1.1 + 1, by omega⟩) (p' ⟨u.2.1 + 1, by omega⟩) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have h := mul_regime1ActualDur_le hn R hR y' hy0 u.1 u.2 hp
          simpa [hsmall] using h
      _ = (5 / 4 : ℝ) * (R : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 2 *
            ∑ u : Fin (n - 1) × Fin (n - 1),
              min (p' ⟨u.1.1 + 1, by omega⟩) (p' ⟨u.2.1 + 1, by omega⟩) := by
          rw [← Finset.mul_sum]
      _ ≤ (5 / 4 : ℝ) * (R : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 2 * (2 * optCost n p') :=
          mul_le_mul_of_nonneg_left hsum_min (by positivity)
      _ = (5 / 2 : ℝ) * (R : ℝ) * optCost n p' * ((n - 1 : ℕ) : ℝ) ^ 2 := by ring

/-! ## Section 3: `execPlanPrefix` Composition & Structural Abort Lemma -/

lemma execPlanPrefix_append_of_matches {n : ℕ} (s₁ s₂ : List (PlanStep n)) (w p : Fin n → ℝ)
    (hm : PlanMatchesPrefix s₁ w p) :
    execPlanPrefix (s₁ ++ s₂) w p =
      planToSchedule s₁ ++
        execPlanPrefix s₂ (fun j => w j + totalWork (planToSchedule s₁) j) p := by
  induction s₁ generalizing w with
  | nil => simp [planToSchedule]
  | cons step rest ih =>
    obtain ⟨hle, hnoearly, hchk, hrest⟩ := hm
    set A := Finset.univ.filter (fun j : Fin n => 0 < step.rate j)
    have hnotbad : ¬ ∃ j ∈ A, p j ≤ w j := by
      rintro ⟨j, hjA, hle'⟩
      have hr : 0 < step.rate j := (Finset.mem_filter.mp hjA).2
      have h1 := hle j hr
      have hmul : 0 < step.duration * step.rate j := mul_pos step.duration_pos hr
      linarith
    have ht_eq : (if hA : A.Nonempty then
        min step.duration (A.inf' hA (fun j => (p j - w j) / step.rate j))
        else step.duration) = step.duration := by
      split_ifs with hA
      · apply min_eq_left
        rw [Finset.le_inf'_iff hA]
        intro j hjA
        have hr : 0 < step.rate j := (Finset.mem_filter.mp hjA).2
        rw [le_div_iff₀ hr]
        linarith [hle j hr]
      · rfl
    have hnotmis : ¬ ((step.duration < step.duration) ∨
        (∃ j ∈ A, w j + step.duration * step.rate j = p j ∧ some j ≠ step.checkJob) ∨
        (match step.checkJob with | none => False | some k => w k + step.duration * step.rate k < p k)) := by
      push Not
      refine ⟨le_rfl, ?_, ?_⟩
      · intro j hjA heq
        exact hnoearly j (Finset.mem_filter.mp hjA).2 heq
      · cases hck : step.checkJob with
        | none => exact id
        | some k =>
          dsimp only
          rw [hck] at hchk
          exact not_lt.mpr (by linarith [hchk])
    rw [List.cons_append, execPlanPrefix]
    dsimp only
    simp only [show (Finset.univ.filter fun j : Fin n => 0 < step.rate j) = A from rfl,
      hnotbad, ↓reduceDIte]
    simp only [ht_eq]
    have hite : ∀ (P : Prop) [Decidable P] (a b c : Schedule n),
        ¬ P → b = c → (if P then a else b) = c := by
      intro P _ a b c hP hbc
      simp [hP, hbc]
    refine hite _ _ _ _ hnotmis ?_
    simp only [planToSchedule_cons, List.cons_append]
    congr 1
    rw [ih (fun j => w j + step.duration * step.rate j) hrest]
    congr 2
    ext j
    simp only [totalWork_cons]
    ring

lemma execPlanPrefix_append_of_not_matches {n : ℕ} (s₁ s₂ : List (PlanStep n)) (w p : Fin n → ℝ)
    (hchk_pos : ∀ s ∈ s₁, ∀ k, s.checkJob = some k → 0 < s.rate k)
    (hnm : ¬ PlanMatchesPrefix s₁ w p) :
    execPlanPrefix (s₁ ++ s₂) w p = execPlanPrefix s₁ w p := by
  induction s₁ generalizing w with
  | nil => exact (hnm trivial).elim
  | cons step rest ih =>
    set A := Finset.univ.filter (fun j : Fin n => 0 < step.rate j)
    by_cases hbad : ∃ j ∈ A, p j ≤ w j
    · rw [List.cons_append, execPlanPrefix, execPlanPrefix]
      dsimp only
      simp only [show (Finset.univ.filter fun j : Fin n => 0 < step.rate j) = A from rfl,
        hbad, ↓reduceDIte]
    · set t_step : ℝ :=
        if hA : A.Nonempty then
          min step.duration (A.inf' hA (fun j => (p j - w j) / step.rate j))
        else step.duration
      set w' : Fin n → ℝ := fun j => w j + t_step * step.rate j
      set mis : Prop := (t_step < step.duration) ∨
        (∃ j ∈ A, w' j = p j ∧ some j ≠ step.checkJob) ∨
        (match step.checkJob with | none => False | some k => w' k < p k)
      by_cases hmis : mis
      · rw [List.cons_append, execPlanPrefix, execPlanPrefix]
        dsimp only
        simp only [show (Finset.univ.filter fun j : Fin n => 0 < step.rate j) = A from rfl,
          hbad, ↓reduceDIte]
        change (if mis then _ else _) = (if mis then _ else _)
        simp only [hmis, ↓reduceIte]
      · have hnotlt : ¬ (t_step < step.duration) := fun h => hmis (Or.inl h)
        have ht_le : t_step ≤ step.duration := by
          dsimp [t_step]; split_ifs
          · exact min_le_left _ _
          · exact le_rfl
        have ht_eq : t_step = step.duration := le_antisymm ht_le (not_lt.mp hnotlt)
        have hle : ∀ j, 0 < step.rate j → w j + step.duration * step.rate j ≤ p j := by
          intro j hr
          have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hr⟩
          have hA : A.Nonempty := ⟨j, hjA⟩
          have h1 : step.duration ≤ (p j - w j) / step.rate j := by
            rw [← ht_eq]; dsimp [t_step]; simp only [hA, ↓reduceDIte]
            exact le_trans (min_le_right _ _) (Finset.inf'_le _ hjA)
          have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hr)
          rw [div_mul_cancel₀ _ (ne_of_gt hr)] at hmul
          linarith
        have hnoearly : ∀ j, 0 < step.rate j →
            w j + step.duration * step.rate j = p j → some j = step.checkJob := by
          intro j hr heq
          by_contra hne
          apply hmis
          refine Or.inr (Or.inl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hr⟩, ?_, hne⟩)
          dsimp [w']; rw [ht_eq]; exact heq
        have hchk : match step.checkJob with
            | none => True
            | some k => w k + step.duration * step.rate k = p k := by
          cases hck : step.checkJob with
          | none => trivial
          | some k =>
            have hrk : 0 < step.rate k := hchk_pos step (by simp) k hck
            have hle_k := hle k hrk
            have hnotlt_k : ¬ (w' k < p k) := by
              intro hlt; apply hmis; right; right; rw [hck]; exact hlt
            dsimp [w'] at hnotlt_k; rw [ht_eq] at hnotlt_k
            linarith
        have hrest_nm : ¬ PlanMatchesPrefix rest (fun j => w j + step.duration * step.rate j) p := by
          intro hr; exact hnm ⟨hle, hnoearly, hchk, hr⟩
        rw [List.cons_append, execPlanPrefix, execPlanPrefix]
        dsimp only
        simp only [show (Finset.univ.filter fun j : Fin n => 0 < step.rate j) = A from rfl,
          hbad, ↓reduceDIte]
        change (if mis then _ else _) = (if mis then _ else _)
        simp only [hmis, ↓reduceIte]
        congr 1
        have hw'_eq : w' = fun j => w j + step.duration * step.rate j := by
          ext j; dsimp [w']; rw [ht_eq]
        change execPlanPrefix (rest ++ s₂) w' p = execPlanPrefix rest w' p
        rw [hw'_eq]
        exact ih _ (fun s hs => hchk_pos s (by simp [hs])) hrest_nm

lemma topUpStep_checkJob_pos {n : ℕ} (v : Fin n) (target : ℝ) (w : Fin n → ℝ) :
    ∀ s ∈ (topUpStep v target w).1, ∀ k, s.checkJob = some k → 0 < s.rate k := by
  intro s hs k hck
  unfold topUpStep at hs
  split_ifs at hs
  · simp only [List.mem_singleton] at hs
    subst hs; simp [unitJobStep] at hck
  · simp at hs

lemma topUpStep_execPlanPrefix_dur_le {n : ℕ} (v : Fin n) (target : ℝ) (w p : Fin n → ℝ)
    (hwv : w v < p v) :
    totalDuration (execPlanPrefix (topUpStep v target w).1 w p) ≤
      max 0 (min target (p v) - w v) := by
  unfold topUpStep
  split_ifs with h
  · set step := unitJobStep v (target - w v) (by linarith) none
    set A := Finset.univ.filter (fun j : Fin n => 0 < step.rate j)
    have hA_eq : A = {v} := by
      ext j
      by_cases hj : j = v <;> simp [A, step, unitJobStep, hj]
    have hnotbad : ¬ ∃ j ∈ A, p j ≤ w j := by
      rw [hA_eq]; rintro ⟨j, hj, hle⟩
      simp only [Finset.mem_singleton] at hj; subst hj; linarith
    have hA_ne : A.Nonempty := by rw [hA_eq]; exact ⟨v, by simp⟩
    have hinf : A.inf' hA_ne (fun j => (p j - w j) / step.rate j) = p v - w v := by
      have h1 : A.inf' hA_ne (fun j => (p j - w j) / step.rate j) =
          ({v} : Finset (Fin n)).inf' (by simp) (fun j => (p j - w j) / step.rate j) := by
        congr 1
      rw [h1, Finset.inf'_singleton]
      simp [step, unitJobStep]
    have ht : (if hA : A.Nonempty then
        min step.duration (A.inf' hA (fun j => (p j - w j) / step.rate j))
        else step.duration) = min (target - w v) (p v - w v) := by
      simp only [hA_ne, ↓reduceDIte, hinf]; rfl
    rw [execPlanPrefix]; dsimp only
    simp only [show (Finset.univ.filter fun j : Fin n => 0 < step.rate j) = A from rfl,
      hnotbad, ↓reduceDIte, ht]
    split_ifs <;>
      simp only [totalDuration_cons, execPlanPrefix, totalDuration_nil, add_zero] <;>
      rw [min_sub_sub_right] <;>
      exact le_max_right _ _
  · simp only [execPlanPrefix, totalDuration_nil]
    exact le_max_left _ _

lemma topUpStep_matchesPrefix_iff {n : ℕ} (v : Fin n) (target : ℝ) (w p : Fin n → ℝ)
    (hwv : w v < target) :
    PlanMatchesPrefix (topUpStep v target w).1 w p ↔ target < p v := by
  constructor
  · intro hm
    unfold topUpStep at hm
    simp only [hwv, ↓reduceDIte, PlanMatchesPrefix, unitJobStep] at hm
    obtain ⟨hle, hne, _, _⟩ := hm
    have hr : (0 : ℝ) < (if v = v then (1 : ℝ) else 0) := by simp
    have h1 := hle v hr
    simp only [↓reduceIte, mul_one, add_sub_cancel] at h1
    have h2 : target ≠ p v := by
      intro heq
      have hc := hne v hr (by simp [heq])
      simp at hc
    exact lt_of_le_of_ne h1 h2
  · intro hlt
    exact topUpStep_matchesPrefix v target w p hlt

lemma buildInteriorScales_checkJob_pos {n : ℕ} (R : ℕ) (y' : Fin n → ℝ)
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})
    (jk : Fin n) (L : List {ℓ : ℤ // ℓ ∈ activeScales R y'}) (w : Fin n → ℝ) :
    ∀ s ∈ (buildInteriorScales R y' probes jk L w).1, ∀ k, s.checkJob = some k → 0 < s.rate k := by
  induction L generalizing w with
  | nil => simp [buildInteriorScales]
  | cons ℓ rest ih =>
    intro s hs k hck
    unfold buildInteriorScales at hs
    simp only [List.mem_append] at hs
    rcases hs with ((hs0 | hs1) | hs2) | hsrest
    · exact topUpStep_checkJob_pos _ _ _ s hs0 k hck
    · exact topUpStep_checkJob_pos _ _ _ s hs1 k hck
    · exact topUpStep_checkJob_pos _ _ _ s hs2 k hck
    · exact ih _ s hsrest k hck

lemma buildBoundaryScales_checkJob_pos {n : ℕ} (R : ℕ) (y' : Fin n → ℝ)
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})
    (L : List {ℓ : ℤ // ℓ ∈ activeScales R y'}) (w : Fin n → ℝ) :
    ∀ s ∈ (buildBoundaryScales R y' probes L w).1, ∀ k, s.checkJob = some k → 0 < s.rate k := by
  induction L generalizing w with
  | nil => simp [buildBoundaryScales]
  | cons ℓ rest ih =>
    intro s hs k hck
    unfold buildBoundaryScales at hs
    simp only [List.mem_append] at hs
    rcases hs with (hs1 | hs2) | hsrest
    · exact topUpStep_checkJob_pos _ _ _ s hs1 k hck
    · exact topUpStep_checkJob_pos _ _ _ s hs2 k hck
    · exact ih _ s hsrest k hck

/-- Structural abort / completion lemma for `buildInteriorScales`. -/
lemma buildInteriorScales_abort_or_match {n : ℕ} (hn : 1 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' p' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hmono : Monotone y') (hp : ∀ j, 0 < p' j)
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})
    (jk : Fin n) (L : List {ℓ : ℤ // ℓ ∈ activeScales R y'})
    (hL_int : ∀ ℓ ∈ L, prefixSum y' jk.1 < (2 : ℝ) ^ ℓ.1 ∧ (2 : ℝ) ^ ℓ.1 < prefixSum y' (jk.1 + 1))
    (hL_sorted : L.Pairwise (fun a b => a.1 ≤ b.1))
    (w : Fin n → ℝ) (w0_jk : ℝ) (hw0_nn : 0 ≤ w0_jk) (hw_jk_ge : w0_jk ≤ w jk)
    (hw_jk_le_start : ∀ ℓ ∈ L, w jk ≤ max w0_jk ((2 : ℝ) ^ ℓ.1 - prefixSum y' jk.1))
    (hw_nn : ∀ j, 0 ≤ w j)
    (hw_lt : ∀ j : Fin n, jk.1 ≤ j.1 → w j < p' j) :
    let res := buildInteriorScales R y' probes jk L w
    (PlanMatchesPrefix res.1 w p' ∧
     (∀ j, res.2 j = w j + totalWork (planToSchedule res.1) j) ∧
     (∀ j, 0 ≤ res.2 j) ∧
     (∀ j : Fin n, jk.1 ≤ j.1 → res.2 j < p' j) ∧
     (∀ ℓ ∈ L, (2 : ℝ) ^ ℓ.1 - prefixSum y' jk.1 < p' jk ∧
       tau R y' ℓ.1 < p' (probes ℓ).1.1 ∧ tau R y' ℓ.1 < p' (probes ℓ).2.1) ∧
     totalDuration (planToSchedule res.1) ≤
       (res.2 jk - w jk) + (L.map (fun ℓ => 2 * tau R y' ℓ.1)).sum)
    ∨
    (¬ PlanMatchesPrefix res.1 w p' ∧
     ∃ T : ℝ,
       prefixSum y' jk.1 < T ∧ T < prefixSum y' (jk.1 + 1) ∧
       T - prefixSum y' jk.1 ≤ p' jk ∧
       ((∃ ℓ' ∈ L, T = (2 : ℝ) ^ ℓ'.1) ∨ w jk < T - prefixSum y' jk.1) ∧
       totalDuration (execPlanPrefix res.1 w p') ≤
         (T - prefixSum y' jk.1 - (w jk - w0_jk)) +
           ((L.filter (fun ℓ => decide ((2 : ℝ) ^ ℓ.1 ≤ T))).map (fun ℓ => 2 * tau R y' ℓ.1)).sum ∧
       ∀ ℓ ∈ L, (2 : ℝ) ^ ℓ.1 < T →
         tau R y' ℓ.1 < p' (probes ℓ).1.1 ∧ tau R y' ℓ.1 < p' (probes ℓ).2.1) := by
  induction L generalizing w with
  | nil =>
    left
    simp only [buildInteriorScales, planToSchedule_nil, totalWork_nil, add_zero,
      totalDuration_nil, List.map_nil, List.sum_nil, sub_self, PlanMatchesPrefix,
      List.not_mem_nil, false_implies, implies_true, true_and]
    exact ⟨hw_nn, hw_lt, le_rfl⟩
  | cons ℓ rest ih =>
    have hℓ_int := hL_int ℓ (by simp)
    have hrest_int : ∀ ℓ' ∈ rest,
        prefixSum y' jk.1 < (2 : ℝ) ^ ℓ'.1 ∧ (2 : ℝ) ^ ℓ'.1 < prefixSum y' (jk.1 + 1) :=
      fun ℓ' hℓ' => hL_int ℓ' (by simp [hℓ'])
    obtain ⟨hℓ_le_rest, hrest_sorted⟩ := List.pairwise_cons.mp hL_sorted
    set e_target : ℝ := (2 : ℝ) ^ ℓ.1 - prefixSum y' jk.1
    have he_pos : 0 < e_target := by dsimp [e_target]; linarith [hℓ_int.1]
    have hw_jk_le_e : w jk ≤ max w0_jk e_target := hw_jk_le_start ℓ (by simp)
    set τ : ℝ := tau R y' ℓ.1
    have hτ_nn : 0 ≤ τ := by dsimp [τ, tau]; positivity
    set p1 := (probes ℓ).1.1
    set p2 := (probes ℓ).2.1
    have hℓ_mem := (mem_activeScales hn R hy).mp ℓ.2
    have hk_le : jk.1 ≤ kOf y' ((2 : ℝ) ^ ℓ.1) :=
      kOf_ge_of_prefixSum_lt hn hy (zpow_pos (by norm_num) ℓ.1) hℓ_mem.2.1 hℓ_int.1
    have hp1_gt : jk.1 < p1.1 := by
      have hS := (probes ℓ).1.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS; omega
    have hp2_gt : jk.1 < p2.1 := by
      have hS := (probes ℓ).2.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS; omega
    have hp1_ne : p1 ≠ jk := fun h => by rw [h] at hp1_gt; omega
    have hp2_ne : p2 ≠ jk := fun h => by rw [h] at hp2_gt; omega
    set s0 := (topUpStep jk e_target w).1
    set w0 := (topUpStep jk e_target w).2
    set s1 := (topUpStep p1 τ w0).1
    set w1 := (topUpStep p1 τ w0).2
    set s2 := (topUpStep p2 τ w1).1
    set w2 := (topUpStep p2 τ w1).2
    have hw0_work : ∀ j, w0 j = w j + totalWork (planToSchedule s0) j := topUpStep_work_eq_plan jk e_target w
    have hw1_work : ∀ j, w1 j = w0 j + totalWork (planToSchedule s1) j := topUpStep_work_eq_plan p1 τ w0
    have hw2_work : ∀ j, w2 j = w1 j + totalWork (planToSchedule s2) j := topUpStep_work_eq_plan p2 τ w1
    have hres_eq : (buildInteriorScales R y' probes jk (ℓ :: rest) w).1 =
        s0 ++ s1 ++ s2 ++ (buildInteriorScales R y' probes jk rest w2).1 := rfl
    have hres2_eq : (buildInteriorScales R y' probes jk (ℓ :: rest) w).2 =
        (buildInteriorScales R y' probes jk rest w2).2 := rfl
    -- Step 0: does s0 match?
    by_cases hm0 : PlanMatchesPrefix s0 w p'
    · have he_lt_p : e_target < p' jk := by
        by_cases hwe : w jk < e_target
        · exact (topUpStep_matchesPrefix_iff jk e_target w p' hwe).mp hm0
        · exact lt_of_le_of_lt (not_lt.mp hwe) (hw_lt jk le_rfl)
      have hw0_nn : ∀ j, 0 ≤ w0 j := fun j => by
        dsimp [w0]; rw [topUpStep_work_val]; split_ifs
        · exact le_trans (hw_nn jk) (le_max_left _ _)
        · exact hw_nn j
      have hw0_lt : ∀ j : Fin n, jk.1 ≤ j.1 → w0 j < p' j := fun j hj => by
        dsimp [w0]; rw [topUpStep_work_val]; split_ifs with h
        · rw [h]; exact max_lt (hw_lt jk le_rfl) he_lt_p
        · exact hw_lt j hj
      have hs0_dur : totalDuration (planToSchedule s0) = w0 jk - w jk :=
        topUpStep_duration_eq_sub jk e_target w
      have hw0_jk_le : w0 jk ≤ max w0_jk e_target := by
        dsimp [w0]; rw [topUpStep_work_val]; simp only [↓reduceIte]
        exact max_le hw_jk_le_e (le_max_right _ _)
      have hw0_jk_sub : w0 jk - w0_jk ≤ e_target := by
        rcases le_max_iff.mp hw0_jk_le with h1 | h2 <;> linarith
      -- Step 1: does s1 match?
      by_cases hm1 : PlanMatchesPrefix s1 w0 p'
      · have hτ_lt_p1 : τ < p' p1 := by
          by_cases h1 : w0 p1 < τ
          · exact (topUpStep_matchesPrefix_iff p1 τ w0 p' h1).mp hm1
          · exact lt_of_le_of_lt (not_lt.mp h1) (hw0_lt p1 (le_of_lt hp1_gt))
        have hw1_nn : ∀ j, 0 ≤ w1 j := fun j => by
          dsimp [w1]; rw [topUpStep_work_val]; split_ifs
          · exact le_trans (hw0_nn p1) (le_max_left _ _)
          · exact hw0_nn j
        have hw1_lt : ∀ j : Fin n, jk.1 ≤ j.1 → w1 j < p' j := fun j hj => by
          dsimp [w1]; rw [topUpStep_work_val]; split_ifs with h
          · subst h; exact max_lt (hw0_lt p1 (le_of_lt hp1_gt)) hτ_lt_p1
          · exact hw0_lt j hj
        have hs1_dur : totalDuration (planToSchedule s1) ≤ τ :=
          topUpStep_duration_le_target p1 τ w0 (hw0_nn p1) hτ_nn
        -- Step 2: does s2 match?
        by_cases hm2 : PlanMatchesPrefix s2 w1 p'
        · have hτ_lt_p2 : τ < p' p2 := by
            by_cases h2 : w1 p2 < τ
            · exact (topUpStep_matchesPrefix_iff p2 τ w1 p' h2).mp hm2
            · exact lt_of_le_of_lt (not_lt.mp h2) (hw1_lt p2 (le_of_lt hp2_gt))
          have hw2_nn : ∀ j, 0 ≤ w2 j := fun j => by
            dsimp [w2]; rw [topUpStep_work_val]; split_ifs
            · exact le_trans (hw1_nn p2) (le_max_left _ _)
            · exact hw1_nn j
          have hw2_lt : ∀ j : Fin n, jk.1 ≤ j.1 → w2 j < p' j := fun j hj => by
            dsimp [w2]; rw [topUpStep_work_val]; split_ifs with h
            · subst h; exact max_lt (hw1_lt p2 (le_of_lt hp2_gt)) hτ_lt_p2
            · exact hw1_lt j hj
          have hs2_dur : totalDuration (planToSchedule s2) ≤ τ :=
            topUpStep_duration_le_target p2 τ w1 (hw1_nn p2) hτ_nn
          have hw2_jk : w2 jk = w0 jk := by
            have h2 : w2 jk = w1 jk := by dsimp [w2]; rw [topUpStep_work_val]; simp [hp2_ne.symm]
            have h1 : w1 jk = w0 jk := by dsimp [w1]; rw [topUpStep_work_val]; simp [hp1_ne.symm]
            rw [h2, h1]
          have hw2_ge : w0_jk ≤ w2 jk := by
            rw [hw2_jk]; dsimp [w0]; rw [topUpStep_work_val]; simp only [↓reduceIte]
            exact le_trans hw_jk_ge (le_max_left _ _)
          have hw2_le_rest : ∀ ℓ' ∈ rest,
              w2 jk ≤ max w0_jk ((2 : ℝ) ^ ℓ'.1 - prefixSum y' jk.1) := by
            intro ℓ' hℓ'
            have hle' : ℓ.1 ≤ ℓ'.1 := hℓ_le_rest ℓ' hℓ'
            have h2le : (2 : ℝ) ^ ℓ.1 ≤ (2 : ℝ) ^ ℓ'.1 :=
              zpow_le_zpow_right₀ (by norm_num) hle'
            rw [hw2_jk]
            exact le_trans hw0_jk_le (max_le_max_left w0_jk (by dsimp [e_target]; linarith))
          have hpre012 : PlanMatchesPrefix (s0 ++ s1 ++ s2) w p' := by
            rw [planMatchesPrefix_append, planMatchesPrefix_append]
            have hfn0 : (fun j => w j + totalWork (planToSchedule s0) j) = w0 :=
              funext fun j => (hw0_work j).symm
            have hfn1 : (fun j => w j + totalWork (planToSchedule (s0 ++ s1)) j) = w1 := by
              ext j; rw [planToSchedule_append, totalWork_append, hw1_work, hw0_work]; ring
            exact ⟨⟨hm0, by rwa [hfn0]⟩, by rwa [hfn1]⟩
          have hwork012 : ∀ j, w2 j = w j + totalWork (planToSchedule (s0 ++ s1 ++ s2)) j := by
            intro j
            rw [planToSchedule_append, planToSchedule_append, totalWork_append, totalWork_append,
              hw2_work, hw1_work, hw0_work]; ring
          have hfn012 : (fun j => w j + totalWork (planToSchedule (s0 ++ s1 ++ s2)) j) = w2 :=
            funext fun j => (hwork012 j).symm
          rcases ih hrest_int hrest_sorted w2 hw2_ge hw2_le_rest hw2_nn hw2_lt with
            ⟨hm_r, hwork_r, hnn_r, hlt_r, hscales_r, hdur_r⟩ |
            ⟨hnm_r, T, hT_lo, hT_hi, hTp, hT_src, hdur_r, hscales_r⟩
          · left
            refine ⟨?_, ?_, hnn_r, hlt_r, ?_, ?_⟩
            · rw [hres_eq, planMatchesPrefix_append, hfn012]; exact ⟨hpre012, hm_r⟩
            · intro j
              rw [hres2_eq, hres_eq, planToSchedule_append, totalWork_append, hwork_r, hwork012]
              ring
            · intro ℓ' hℓ'
              simp only [List.mem_cons] at hℓ'
              rcases hℓ' with rfl | hmem
              · exact ⟨he_lt_p, hτ_lt_p1, hτ_lt_p2⟩
              · exact hscales_r ℓ' hmem
            · rw [hres_eq, hres2_eq, planToSchedule_append, planToSchedule_append,
                planToSchedule_append, totalDuration_append, totalDuration_append,
                totalDuration_append, List.map_cons, List.sum_cons]
              rw [hw2_jk] at hdur_r
              dsimp [τ] at hs1_dur hs2_dur
              linarith
          · right
            have hnm : ¬ PlanMatchesPrefix (s0 ++ s1 ++ s2 ++ (buildInteriorScales R y' probes jk rest w2).1) w p' := by
              intro hm; rw [planMatchesPrefix_append, hfn012] at hm; exact hnm_r hm.2
            have hw2_ge_e : e_target ≤ w2 jk := by
              rw [hw2_jk]; dsimp [w0]; rw [topUpStep_work_val]; simp only [↓reduceIte]
              exact le_max_right _ _
            have hw2_ge_w : w jk ≤ w2 jk := by
              rw [hw2_jk]; dsimp [w0]; rw [topUpStep_work_val]; simp only [↓reduceIte]
              exact le_max_left _ _
            have h2ℓ_le_T : (2 : ℝ) ^ ℓ.1 ≤ T := by
              rcases hT_src with ⟨ℓ', hmem, hTeq⟩ | hlt
              · rw [hTeq]
                exact zpow_le_zpow_right₀ (by norm_num) (hℓ_le_rest ℓ' hmem)
              · dsimp [e_target] at hw2_ge_e; linarith
            have hT_src' : (∃ ℓ' ∈ ℓ :: rest, T = (2 : ℝ) ^ ℓ'.1) ∨ w jk < T - prefixSum y' jk.1 := by
              rcases hT_src with ⟨ℓ', hmem, hTeq⟩ | hlt
              · exact Or.inl ⟨ℓ', by simp [hmem], hTeq⟩
              · exact Or.inr (lt_of_le_of_lt hw2_ge_w hlt)
            refine ⟨hnm, T, hT_lo, hT_hi, hTp, hT_src', ?_, ?_⟩
            · rw [hres_eq, execPlanPrefix_append_of_matches _ _ w p' hpre012, hfn012,
                totalDuration_append, planToSchedule_append, planToSchedule_append,
                totalDuration_append, totalDuration_append]
              rw [hw2_jk] at hdur_r
              have hfilt : (((ℓ :: rest).filter (fun ℓ' => decide ((2 : ℝ) ^ ℓ'.1 ≤ T))).map
                  (fun ℓ' => 2 * tau R y' ℓ'.1)).sum =
                  2 * τ + ((rest.filter (fun ℓ' => decide ((2 : ℝ) ^ ℓ'.1 ≤ T))).map
                    (fun ℓ' => 2 * tau R y' ℓ'.1)).sum := by
                simp only [List.filter_cons, h2ℓ_le_T, decide_true, ↓reduceIte, List.map_cons,
                  List.sum_cons, τ]
              rw [hfilt]
              dsimp [τ] at hs1_dur hs2_dur
              linarith
            · intro ℓ' hℓ' hlt
              simp only [List.mem_cons] at hℓ'
              rcases hℓ' with rfl | hmem
              · exact ⟨hτ_lt_p1, hτ_lt_p2⟩
              · exact hscales_r ℓ' hmem hlt
        · -- s2 aborts! T = 2^ℓ
          right
          have hpre01 : PlanMatchesPrefix (s0 ++ s1) w p' := by
            rw [planMatchesPrefix_append]
            refine ⟨hm0, ?_⟩
            have hfn : (fun j => w j + totalWork (planToSchedule s0) j) = w0 :=
              funext fun j => (hw0_work j).symm
            rwa [hfn]
          have hnm : ¬ PlanMatchesPrefix (s0 ++ s1 ++ s2 ++ (buildInteriorScales R y' probes jk rest w2).1) w p' := by
            intro hm
            rw [planMatchesPrefix_append, planMatchesPrefix_append] at hm
            have hfn : (fun j => w j + totalWork (planToSchedule (s0 ++ s1)) j) = w1 := by
              ext j; rw [planToSchedule_append, totalWork_append, hw1_work, hw0_work]; ring
            rw [hfn] at hm
            exact hm2 hm.1.2
          refine ⟨hnm, (2 : ℝ) ^ ℓ.1, hℓ_int.1, hℓ_int.2, le_of_lt he_lt_p,
            Or.inl ⟨ℓ, by simp, rfl⟩, ?_, ?_⟩
          · rw [hres_eq]
            have hwork01 : (fun j => w j + totalWork (planToSchedule (s0 ++ s1)) j) = w1 := by
              ext j; rw [planToSchedule_append, totalWork_append, hw1_work, hw0_work]; ring
            have hnm2 : ¬ PlanMatchesPrefix (s0 ++ s1 ++ s2) w p' := by
              intro hm; rw [planMatchesPrefix_append] at hm; rw [hwork01] at hm; exact hm2 hm.2
            have hchk012 : ∀ s ∈ s0 ++ s1 ++ s2, ∀ k, s.checkJob = some k → 0 < s.rate k := by
              intro s hs k hck; simp only [List.mem_append] at hs
              rcases hs with (h | h) | h
              · exact topUpStep_checkJob_pos _ _ _ s h k hck
              · exact topUpStep_checkJob_pos _ _ _ s h k hck
              · exact topUpStep_checkJob_pos _ _ _ s h k hck
            rw [execPlanPrefix_append_of_not_matches _ _ w p' hchk012 hnm2,
              execPlanPrefix_append_of_matches _ _ w p' hpre01, hwork01,
              totalDuration_append, planToSchedule_append, totalDuration_append]
            have hs2_pre := topUpStep_execPlanPrefix_dur_le p2 τ w1 p' (hw1_lt p2 (le_of_lt hp2_gt))
            have hs2_le_τ : totalDuration (execPlanPrefix s2 w1 p') ≤ τ := by
              have h1 : min τ (p' p2) ≤ τ := min_le_left _ _
              have h2 : max 0 (min τ (p' p2) - w1 p2) ≤ τ := max_le hτ_nn (by linarith [hw1_nn p2])
              exact le_trans hs2_pre h2
            have hfilt : 2 * τ ≤ (((ℓ :: rest).filter (fun ℓ' => decide ((2 : ℝ) ^ ℓ'.1 ≤ (2 : ℝ) ^ ℓ.1))).map
                (fun ℓ' => 2 * tau R y' ℓ'.1)).sum := by
              simp only [List.filter_cons, le_refl, decide_true, ↓reduceIte, List.map_cons,
                List.sum_cons]
              have hnn : 0 ≤ (((rest.filter (fun ℓ' => decide ((2 : ℝ) ^ ℓ'.1 ≤ (2 : ℝ) ^ ℓ.1))).map
                  (fun ℓ' => 2 * tau R y' ℓ'.1)).sum) :=
                List.sum_nonneg (fun x hx => by
                  simp only [List.mem_map] at hx; rcases hx with ⟨ℓ', _, rfl⟩
                  dsimp [tau]; positivity)
              dsimp [τ]; linarith
            linarith
          · intro ℓ' hℓ' hlt
            simp only [List.mem_cons] at hℓ'
            rcases hℓ' with rfl | hmem
            · exact (lt_irrefl _ hlt).elim
            · have hle' : ℓ.1 ≤ ℓ'.1 := hℓ_le_rest ℓ' hmem
              have h2le : (2 : ℝ) ^ ℓ.1 ≤ (2 : ℝ) ^ ℓ'.1 := zpow_le_zpow_right₀ (by norm_num) hle'
              linarith
      · -- s1 aborts! T = 2^ℓ
        right
        have hwork0 : (fun j => w j + totalWork (planToSchedule s0) j) = w0 :=
          funext fun j => (hw0_work j).symm
        have hnm : ¬ PlanMatchesPrefix (s0 ++ s1 ++ s2 ++ (buildInteriorScales R y' probes jk rest w2).1) w p' := by
          intro hm
          rw [planMatchesPrefix_append, planMatchesPrefix_append, planMatchesPrefix_append, hwork0] at hm
          exact hm1 hm.1.1.2
        refine ⟨hnm, (2 : ℝ) ^ ℓ.1, hℓ_int.1, hℓ_int.2, le_of_lt he_lt_p,
            Or.inl ⟨ℓ, by simp, rfl⟩, ?_, ?_⟩
        · rw [hres_eq]
          have hnm1 : ¬ PlanMatchesPrefix (s0 ++ s1) w p' := by
            intro hm; rw [planMatchesPrefix_append, hwork0] at hm; exact hm1 hm.2
          have hchk01 : ∀ s ∈ s0 ++ s1, ∀ k, s.checkJob = some k → 0 < s.rate k := by
            intro s hs k hck; simp only [List.mem_append] at hs
            rcases hs with h | h
            · exact topUpStep_checkJob_pos _ _ _ s h k hck
            · exact topUpStep_checkJob_pos _ _ _ s h k hck
          have hassoc : s0 ++ s1 ++ s2 ++ (buildInteriorScales R y' probes jk rest w2).1 =
              (s0 ++ s1) ++ (s2 ++ (buildInteriorScales R y' probes jk rest w2).1) := by simp [List.append_assoc]
          rw [hassoc, execPlanPrefix_append_of_not_matches _ _ w p' hchk01 hnm1,
            execPlanPrefix_append_of_matches _ _ w p' hm0, hwork0, totalDuration_append]
          have hs1_pre := topUpStep_execPlanPrefix_dur_le p1 τ w0 p' (hw0_lt p1 (le_of_lt hp1_gt))
          have hs1_le_τ : totalDuration (execPlanPrefix s1 w0 p') ≤ τ := by
            have h1 : min τ (p' p1) ≤ τ := min_le_left _ _
            have h2 : max 0 (min τ (p' p1) - w0 p1) ≤ τ := max_le hτ_nn (by linarith [hw0_nn p1])
            exact le_trans hs1_pre h2
          have hfilt : 2 * τ ≤ (((ℓ :: rest).filter (fun ℓ' => decide ((2 : ℝ) ^ ℓ'.1 ≤ (2 : ℝ) ^ ℓ.1))).map
              (fun ℓ' => 2 * tau R y' ℓ'.1)).sum := by
            simp only [List.filter_cons, le_refl, decide_true, ↓reduceIte, List.map_cons,
              List.sum_cons]
            have hnn : 0 ≤ (((rest.filter (fun ℓ' => decide ((2 : ℝ) ^ ℓ'.1 ≤ (2 : ℝ) ^ ℓ.1))).map
                (fun ℓ' => 2 * tau R y' ℓ'.1)).sum) :=
              List.sum_nonneg (fun x hx => by
                simp only [List.mem_map] at hx; rcases hx with ⟨ℓ', _, rfl⟩
                dsimp [tau]; positivity)
            dsimp [τ]; linarith
          linarith
        · intro ℓ' hℓ' hlt
          simp only [List.mem_cons] at hℓ'
          rcases hℓ' with rfl | hmem
          · exact (lt_irrefl _ hlt).elim
          · have hle' : ℓ.1 ≤ ℓ'.1 := hℓ_le_rest ℓ' hmem
            have h2le : (2 : ℝ) ^ ℓ.1 ≤ (2 : ℝ) ^ ℓ'.1 := zpow_le_zpow_right₀ (by norm_num) hle'
            linarith
    · -- s0 aborts! So w jk < p' jk ≤ e_target. Set T = prefixSum y' jk.1 + p' jk.
      right
      have hwe : w jk < e_target := by
        by_contra hge
        have : s0 = [] := by dsimp [s0, topUpStep]; simp [hge]
        exact hm0 (by rw [this]; trivial)
      have hp_le_e : p' jk ≤ e_target := by
        by_contra hgt
        exact hm0 (topUpStep_matchesPrefix jk e_target w p' (not_le.mp hgt))
      have hnm : ¬ PlanMatchesPrefix (s0 ++ s1 ++ s2 ++ (buildInteriorScales R y' probes jk rest w2).1) w p' := by
        intro hm
        rw [planMatchesPrefix_append, planMatchesPrefix_append, planMatchesPrefix_append] at hm
        exact hm0 hm.1.1.1
      set T : ℝ := prefixSum y' jk.1 + p' jk
      have hT_lo : prefixSum y' jk.1 < T := by dsimp [T]; linarith [hp jk]
      have hT_lt_2 : T < prefixSum y' (jk.1 + 1) := by
        dsimp [T, e_target] at hp_le_e ⊢; linarith [hℓ_int.2]
      refine ⟨hnm, T, hT_lo, hT_lt_2, by dsimp [T]; linarith,
        Or.inr (by dsimp [T]; linarith [hw_lt jk le_rfl]), ?_, ?_⟩
      · rw [hres_eq]
        have hassoc : s0 ++ s1 ++ s2 ++ (buildInteriorScales R y' probes jk rest w2).1 =
            s0 ++ (s1 ++ s2 ++ (buildInteriorScales R y' probes jk rest w2).1) := by simp [List.append_assoc]
        rw [hassoc, execPlanPrefix_append_of_not_matches _ _ w p' (topUpStep_checkJob_pos _ _ _) hm0]
        have hs0_pre := topUpStep_execPlanPrefix_dur_le jk e_target w p' (hw_lt jk le_rfl)
        rw [min_eq_right hp_le_e, max_eq_right (by linarith [hw_lt jk le_rfl])] at hs0_pre
        have hsum_nn : 0 ≤ (((ℓ :: rest).filter (fun ℓ' => decide ((2 : ℝ) ^ ℓ'.1 ≤ T))).map
            (fun ℓ' => 2 * tau R y' ℓ'.1)).sum :=
          List.sum_nonneg (fun x hx => by
            simp only [List.mem_map] at hx; rcases hx with ⟨ℓ', _, rfl⟩
            dsimp [tau]; positivity)
        dsimp [T]; linarith
      · intro ℓ' hℓ' hlt
        simp only [List.mem_cons] at hℓ'
        rcases hℓ' with rfl | hmem
        · dsimp [T, e_target] at hp_le_e hlt; linarith
        · have hle' : ℓ.1 ≤ ℓ'.1 := hℓ_le_rest ℓ' hmem
          have h2le : (2 : ℝ) ^ ℓ.1 ≤ (2 : ℝ) ^ ℓ'.1 := zpow_le_zpow_right₀ (by norm_num) hle'
          dsimp [T, e_target] at hp_le_e hlt; linarith

lemma buildInteriorScales_work_lt_y' {n : ℕ} (hn : 1 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hmono : Monotone y')
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})
    (jk : Fin n) (L : List {ℓ : ℤ // ℓ ∈ activeScales R y'})
    (hL_int : ∀ ℓ ∈ L, prefixSum y' jk.1 < (2 : ℝ) ^ ℓ.1 ∧ (2 : ℝ) ^ ℓ.1 < prefixSum y' (jk.1 + 1))
    (w : Fin n → ℝ) (hw_y : ∀ j : Fin n, jk.1 ≤ j.1 → w j < y' j) :
    ∀ j : Fin n, jk.1 ≤ j.1 → (buildInteriorScales R y' probes jk L w).2 j < y' j := by
  induction L generalizing w with
  | nil => exact hw_y
  | cons ℓ rest ih =>
    have hℓ_int := hL_int ℓ (by simp)
    have hrest_int : ∀ ℓ' ∈ rest,
        prefixSum y' jk.1 < (2 : ℝ) ^ ℓ'.1 ∧ (2 : ℝ) ^ ℓ'.1 < prefixSum y' (jk.1 + 1) :=
      fun ℓ' hℓ' => hL_int ℓ' (by simp [hℓ'])
    set e_target : ℝ := (2 : ℝ) ^ ℓ.1 - prefixSum y' jk.1
    have he_lt_y : e_target < y' jk := by
      have hs := prefixSum_succ y' jk.2
      dsimp [e_target]; linarith [hℓ_int.2]
    set p1 := (probes ℓ).1.1
    set p2 := (probes ℓ).2.1
    have hτ1 : tau R y' ℓ.1 < y' p1 := by
      have hS := (probes ℓ).1.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact tau_lt_y' hn hR hy hmono ℓ.2 (le_of_lt hS)
    have hτ2 : tau R y' ℓ.1 < y' p2 := by
      have hS := (probes ℓ).2.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact tau_lt_y' hn hR hy hmono ℓ.2 (le_of_lt hS)
    set w0 := (topUpStep jk e_target w).2
    set w1 := (topUpStep p1 (tau R y' ℓ.1) w0).2
    set w2 := (topUpStep p2 (tau R y' ℓ.1) w1).2
    have hw0_y : ∀ j : Fin n, jk.1 ≤ j.1 → w0 j < y' j := fun j hj => by
      dsimp [w0]; rw [topUpStep_work_val]; split_ifs with h
      · rw [h]; exact max_lt (hw_y jk le_rfl) he_lt_y
      · exact hw_y j hj
    have hw1_y : ∀ j : Fin n, jk.1 ≤ j.1 → w1 j < y' j := fun j hj => by
      dsimp [w1]; rw [topUpStep_work_val]; split_ifs with h
      · rw [h]; exact max_lt (hw0_y p1 (by rw [← h]; exact hj)) hτ1
      · exact hw0_y j hj
    have hw2_y : ∀ j : Fin n, jk.1 ≤ j.1 → w2 j < y' j := fun j hj => by
      dsimp [w2]; rw [topUpStep_work_val]; split_ifs with h
      · rw [h]; exact max_lt (hw1_y p2 (by rw [← h]; exact hj)) hτ2
      · exact hw1_y j hj
    exact ih hrest_int w2 hw2_y

lemma buildBoundaryScales_work_lt_y' {n : ℕ} (hn : 1 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hmono : Monotone y')
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})
    (k : ℕ) (L : List {ℓ : ℤ // ℓ ∈ activeScales R y'})
    (w : Fin n → ℝ) (hw_y : ∀ j : Fin n, k + 1 ≤ j.1 → w j < y' j) :
    ∀ j : Fin n, k + 1 ≤ j.1 → (buildBoundaryScales R y' probes L w).2 j < y' j := by
  induction L generalizing w with
  | nil => exact hw_y
  | cons ℓ rest ih =>
    set p1 := (probes ℓ).1.1
    set p2 := (probes ℓ).2.1
    have hτ1 : tau R y' ℓ.1 < y' p1 := by
      have hS := (probes ℓ).1.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact tau_lt_y' hn hR hy hmono ℓ.2 (le_of_lt hS)
    have hτ2 : tau R y' ℓ.1 < y' p2 := by
      have hS := (probes ℓ).2.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact tau_lt_y' hn hR hy hmono ℓ.2 (le_of_lt hS)
    set w1 := (topUpStep p1 (tau R y' ℓ.1) w).2
    set w2 := (topUpStep p2 (tau R y' ℓ.1) w1).2
    have hw1_y : ∀ j : Fin n, k + 1 ≤ j.1 → w1 j < y' j := fun j hj => by
      dsimp [w1]; rw [topUpStep_work_val]; split_ifs with h
      · rw [h]; exact max_lt (hw_y p1 (by rw [← h]; exact hj)) hτ1
      · exact hw_y j hj
    have hw2_y : ∀ j : Fin n, k + 1 ≤ j.1 → w2 j < y' j := fun j hj => by
      dsimp [w2]; rw [topUpStep_work_val]; split_ifs with h
      · rw [h]; exact max_lt (hw1_y p2 (by rw [← h]; exact hj)) hτ2
      · exact hw1_y j hj
    exact ih w2 hw2_y

lemma buildBoundaryScales_abort_or_match {n : ℕ} (hn : 2 ≤ n) (R : ℕ)
    {y' p' : Fin n → ℝ} (hy : ∀ j, 0 < y' j)
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})
    (k : ℕ) (hk : k < n) (L : List {ℓ : ℤ // ℓ ∈ activeScales R y'})
    (hL_bnd : ∀ ℓ ∈ L, (2 : ℝ) ^ ℓ.1 = prefixSum y' (k + 1))
    (w : Fin n → ℝ)
    (hw_nn : ∀ j, 0 ≤ w j)
    (hw_lt : ∀ j : Fin n, k + 1 ≤ j.1 → w j < p' j) :
    let res := buildBoundaryScales R y' probes L w
    (PlanMatchesPrefix res.1 w p' ∧
     (∀ j, res.2 j = w j + totalWork (planToSchedule res.1) j) ∧
     (∀ j, 0 ≤ res.2 j) ∧
     (∀ j : Fin n, k + 1 ≤ j.1 → res.2 j < p' j) ∧
     (∀ ℓ ∈ L, tau R y' ℓ.1 < p' (probes ℓ).1.1 ∧ tau R y' ℓ.1 < p' (probes ℓ).2.1) ∧
     totalDuration (planToSchedule res.1) ≤ (L.map (fun ℓ => 2 * tau R y' ℓ.1)).sum)
    ∨
    (¬ PlanMatchesPrefix res.1 w p' ∧
     totalDuration (execPlanPrefix res.1 w p') ≤ (L.map (fun ℓ => 2 * tau R y' ℓ.1)).sum) := by
  induction L generalizing w with
  | nil =>
    left
    simp only [buildBoundaryScales, planToSchedule_nil, totalWork_nil, add_zero,
      totalDuration_nil, List.map_nil, List.sum_nil, PlanMatchesPrefix,
      List.not_mem_nil, false_implies, implies_true, true_and]
    exact ⟨hw_nn, hw_lt, le_rfl⟩
  | cons ℓ rest ih =>
    have hℓ_bnd := hL_bnd ℓ (by simp)
    have hrest_bnd : ∀ ℓ' ∈ rest, (2 : ℝ) ^ ℓ'.1 = prefixSum y' (k + 1) :=
      fun ℓ' hℓ' => hL_bnd ℓ' (by simp [hℓ'])
    set τ : ℝ := tau R y' ℓ.1
    have hτ_nn : 0 ≤ τ := by dsimp [τ, tau]; positivity
    set p1 := (probes ℓ).1.1
    set p2 := (probes ℓ).2.1
    have hk_eq : kOf y' ((2 : ℝ) ^ ℓ.1) = k := by
      rw [hℓ_bnd]
      have hlo : prefixSum y' k < prefixSum y' (k + 1) := by
        rw [prefixSum_succ y' hk]; linarith [hy ⟨k, hk⟩]
      exact kOf_eq_of_bounds hy hk hlo le_rfl
    have hp1_ge : k + 1 ≤ p1.1 := by
      have hS := (probes ℓ).1.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      omega
    have hp2_ge : k + 1 ≤ p2.1 := by
      have hS := (probes ℓ).2.2
      simp only [SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      omega
    set s1 := (topUpStep p1 τ w).1
    set w1 := (topUpStep p1 τ w).2
    set s2 := (topUpStep p2 τ w1).1
    set w2 := (topUpStep p2 τ w1).2
    have hw1_work : ∀ j, w1 j = w j + totalWork (planToSchedule s1) j := topUpStep_work_eq_plan p1 τ w
    have hw2_work : ∀ j, w2 j = w1 j + totalWork (planToSchedule s2) j := topUpStep_work_eq_plan p2 τ w1
    have hres_eq : (buildBoundaryScales R y' probes (ℓ :: rest) w).1 =
        s1 ++ s2 ++ (buildBoundaryScales R y' probes rest w2).1 := rfl
    have hres2_eq : (buildBoundaryScales R y' probes (ℓ :: rest) w).2 =
        (buildBoundaryScales R y' probes rest w2).2 := rfl
    have hsum_rest_nn : 0 ≤ (rest.map (fun ℓ' => 2 * tau R y' ℓ'.1)).sum :=
      List.sum_nonneg (fun x hx => by
        simp only [List.mem_map] at hx; rcases hx with ⟨ℓ', _, rfl⟩
        dsimp [tau]; positivity)
    by_cases hm1 : PlanMatchesPrefix s1 w p'
    · have hτ_lt_p1 : τ < p' p1 := by
        by_cases h1 : w p1 < τ
        · exact (topUpStep_matchesPrefix_iff p1 τ w p' h1).mp hm1
        · exact lt_of_le_of_lt (not_lt.mp h1) (hw_lt p1 hp1_ge)
      have hw1_nn : ∀ j, 0 ≤ w1 j := fun j => by
        dsimp [w1]; rw [topUpStep_work_val]; split_ifs
        · exact le_trans (hw_nn p1) (le_max_left _ _)
        · exact hw_nn j
      have hw1_lt : ∀ j : Fin n, k + 1 ≤ j.1 → w1 j < p' j := fun j hj => by
        dsimp [w1]; rw [topUpStep_work_val]; split_ifs with h
        · subst h; exact max_lt (hw_lt p1 hp1_ge) hτ_lt_p1
        · exact hw_lt j hj
      have hs1_dur : totalDuration (planToSchedule s1) ≤ τ :=
        topUpStep_duration_le_target p1 τ w (hw_nn p1) hτ_nn
      by_cases hm2 : PlanMatchesPrefix s2 w1 p'
      · have hτ_lt_p2 : τ < p' p2 := by
          by_cases h2 : w1 p2 < τ
          · exact (topUpStep_matchesPrefix_iff p2 τ w1 p' h2).mp hm2
          · exact lt_of_le_of_lt (not_lt.mp h2) (hw1_lt p2 hp2_ge)
        have hw2_nn : ∀ j, 0 ≤ w2 j := fun j => by
          dsimp [w2]; rw [topUpStep_work_val]; split_ifs
          · exact le_trans (hw1_nn p2) (le_max_left _ _)
          · exact hw1_nn j
        have hw2_lt : ∀ j : Fin n, k + 1 ≤ j.1 → w2 j < p' j := fun j hj => by
          dsimp [w2]; rw [topUpStep_work_val]; split_ifs with h
          · subst h; exact max_lt (hw1_lt p2 hp2_ge) hτ_lt_p2
          · exact hw1_lt j hj
        have hs2_dur : totalDuration (planToSchedule s2) ≤ τ :=
          topUpStep_duration_le_target p2 τ w1 (hw1_nn p2) hτ_nn
        have hpre12 : PlanMatchesPrefix (s1 ++ s2) w p' := by
          rw [planMatchesPrefix_append]
          have hfn1 : (fun j => w j + totalWork (planToSchedule s1) j) = w1 :=
            funext fun j => (hw1_work j).symm
          exact ⟨hm1, by rwa [hfn1]⟩
        have hwork12 : ∀ j, w2 j = w j + totalWork (planToSchedule (s1 ++ s2)) j := by
          intro j
          rw [planToSchedule_append, totalWork_append, hw2_work, hw1_work]; ring
        have hfn12 : (fun j => w j + totalWork (planToSchedule (s1 ++ s2)) j) = w2 :=
          funext fun j => (hwork12 j).symm
        rcases ih hrest_bnd w2 hw2_nn hw2_lt with
          ⟨hm_r, hwork_r, hnn_r, hlt_r, hscales_r, hdur_r⟩ | ⟨hnm_r, hdur_r⟩
        · left
          refine ⟨?_, ?_, hnn_r, hlt_r, ?_, ?_⟩
          · rw [hres_eq, planMatchesPrefix_append, hfn12]; exact ⟨hpre12, hm_r⟩
          · intro j
            rw [hres2_eq, hres_eq, planToSchedule_append, totalWork_append, hwork_r, hwork12]
            ring
          · intro ℓ' hℓ'
            simp only [List.mem_cons] at hℓ'
            rcases hℓ' with rfl | hmem
            · exact ⟨hτ_lt_p1, hτ_lt_p2⟩
            · exact hscales_r ℓ' hmem
          · rw [hres_eq, planToSchedule_append, planToSchedule_append,
              totalDuration_append, totalDuration_append, List.map_cons, List.sum_cons]
            dsimp [τ] at hs1_dur hs2_dur
            linarith
        · right
          refine ⟨?_, ?_⟩
          · intro hm
            rw [hres_eq, planMatchesPrefix_append, hfn12] at hm
            exact hnm_r hm.2
          · rw [hres_eq, execPlanPrefix_append_of_matches _ _ w p' hpre12, hfn12,
              totalDuration_append, planToSchedule_append, totalDuration_append,
              List.map_cons, List.sum_cons]
            dsimp [τ] at hs1_dur hs2_dur
            linarith
      · right
        have hfn1 : (fun j => w j + totalWork (planToSchedule s1) j) = w1 :=
          funext fun j => (hw1_work j).symm
        have hnm12 : ¬ PlanMatchesPrefix (s1 ++ s2) w p' := by
          intro hm; rw [planMatchesPrefix_append, hfn1] at hm; exact hm2 hm.2
        have hchk12 : ∀ s ∈ s1 ++ s2, ∀ j, s.checkJob = some j → 0 < s.rate j := by
          intro s hs j hck; simp only [List.mem_append] at hs
          rcases hs with h | h
          · exact topUpStep_checkJob_pos _ _ _ s h j hck
          · exact topUpStep_checkJob_pos _ _ _ s h j hck
        refine ⟨?_, ?_⟩
        · intro hm; rw [hres_eq, planMatchesPrefix_append] at hm; exact hnm12 hm.1
        · rw [hres_eq, execPlanPrefix_append_of_not_matches _ _ w p' hchk12 hnm12,
            execPlanPrefix_append_of_matches _ _ w p' hm1, hfn1, totalDuration_append,
            List.map_cons, List.sum_cons]
          have hs2_pre := topUpStep_execPlanPrefix_dur_le p2 τ w1 p' (hw1_lt p2 hp2_ge)
          have hs2_le : totalDuration (execPlanPrefix s2 w1 p') ≤ τ := by
            have h1 : min τ (p' p2) ≤ τ := min_le_left _ _
            exact le_trans hs2_pre (max_le hτ_nn (by linarith [hw1_nn p2]))
          dsimp [τ] at hs1_dur hs2_le
          linarith
    · right
      have hassoc : (buildBoundaryScales R y' probes (ℓ :: rest) w).1 =
          s1 ++ (s2 ++ (buildBoundaryScales R y' probes rest w2).1) := by
        rw [hres_eq, List.append_assoc]
      refine ⟨?_, ?_⟩
      · intro hm; rw [hassoc, planMatchesPrefix_append] at hm; exact hm1 hm.1
      · rw [hassoc, execPlanPrefix_append_of_not_matches _ _ w p' (topUpStep_checkJob_pos _ _ _) hm1,
          List.map_cons, List.sum_cons]
        have hs1_pre := topUpStep_execPlanPrefix_dur_le p1 τ w p' (hw_lt p1 hp1_ge)
        have hs1_le : totalDuration (execPlanPrefix s1 w p') ≤ τ := by
          have h1 : min τ (p' p1) ≤ τ := min_le_left _ _
          exact le_trans hs1_pre (max_le hτ_nn (by linarith [hw_nn p1]))
        dsimp [τ] at hs1_le
        linarith

lemma sortedScalesWhere_mem_iff {n : ℕ} (R : ℕ) (y' : Fin n → ℝ)
    (P : ℤ → Prop) [DecidablePred P] (ℓ : {ℓ : ℤ // ℓ ∈ activeScales R y'}) :
    ℓ ∈ sortedScalesWhere R y' P ↔ P ℓ.1 := by
  unfold sortedScalesWhere
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, heq⟩
    have h1 : a = ℓ.1 := congrArg Subtype.val heq
    rw [← h1]
    exact (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp ha)).2
  · intro hP
    refine ⟨ℓ.1, (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨ℓ.2, hP⟩), Subtype.ext rfl⟩

lemma sortedScalesWhere_pairwise {n : ℕ} (R : ℕ) (y' : Fin n → ℝ)
    (P : ℤ → Prop) [DecidablePred P] :
    (sortedScalesWhere R y' P).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold sortedScalesWhere
  set L := ((activeScales R y').filter P).sort (· ≤ ·)
  have hpw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have h1 : (L.attach.map (fun x => (⟨x.1, (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp x.2)).1⟩ :
      {ℓ : ℤ // ℓ ∈ activeScales R y'}))).map Subtype.val = L := by
    rw [List.map_map]; simp
  rw [← List.pairwise_map (f := Subtype.val), h1]
  exact hpw

lemma sortedScalesWhere_sum_eq {n : ℕ} (R : ℕ) (y' : Fin n → ℝ)
    (P : ℤ → Prop) [DecidablePred P] (f : ℤ → ℝ) :
    ((sortedScalesWhere R y' P).map (fun ℓ => f ℓ.1)).sum =
      ∑ ℓ ∈ (activeScales R y').filter P, f ℓ := by
  unfold sortedScalesWhere
  rw [List.map_map]
  have hcomp : ((fun (ℓ : {ℓ : ℤ // ℓ ∈ activeScales R y'}) => f ℓ.1) ∘
      fun x : {x // x ∈ ((activeScales R y').filter P).sort (· ≤ ·)} =>
        (⟨x.1, (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp x.2)).1⟩ :
          {ℓ : ℤ // ℓ ∈ activeScales R y'})) = fun x => f x.1 := rfl
  rw [hcomp]
  have hmap : ((((activeScales R y').filter P).sort (· ≤ ·)).attach.map (fun x => f x.1)) =
      (((activeScales R y').filter P).sort (· ≤ ·)).map f := by
    rw [show (fun x : {x // x ∈ ((activeScales R y').filter P).sort (· ≤ ·)} => f x.1) =
        f ∘ Subtype.val from rfl, ← List.map_map]
    simp
  rw [hmap, ← List.sum_toFinset _ (Finset.sort_nodup _ _)]
  congr 1
  ext ℓ
  simp

lemma sortedScalesWhere_filter_sum_eq {n : ℕ} (R : ℕ) (y' : Fin n → ℝ)
    (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] (f : ℤ → ℝ) :
    (((sortedScalesWhere R y' P).filter (fun ℓ => decide (Q ℓ.1))).map (fun ℓ => f ℓ.1)).sum =
      ∑ ℓ ∈ (activeScales R y').filter (fun ℓ => P ℓ ∧ Q ℓ), f ℓ := by
  set L := ((activeScales R y').filter P).sort (· ≤ ·)
  have hval : ((sortedScalesWhere R y' P).filter (fun ℓ => decide (Q ℓ.1))).map Subtype.val =
      L.filter (fun ℓ => decide (Q ℓ)) := by
    unfold sortedScalesWhere
    rw [List.filter_map, List.map_map]
    change (L.attach.filter ((fun ℓ => decide (Q ℓ)) ∘ Subtype.val)).map Subtype.val =
      L.filter (fun ℓ => decide (Q ℓ))
    rw [← List.filter_map]
    simp
  have hmap : (((sortedScalesWhere R y' P).filter (fun ℓ => decide (Q ℓ.1))).map (fun ℓ => f ℓ.1)) =
      (L.filter (fun ℓ => decide (Q ℓ))).map f := by
    rw [← hval, List.map_map]; rfl
  rw [hmap]
  have hnd : (L.filter (fun ℓ => decide (Q ℓ))).Nodup := (Finset.sort_nodup _ _).filter _
  rw [← List.sum_toFinset _ hnd]
  congr 1
  ext ℓ
  simp [L, and_assoc]

lemma finishStep_execPlanPrefix_dur_le {n : ℕ} (jk : Fin n) (target : ℝ) (w p : Fin n → ℝ)
    (hwt : w jk < target) (hwp : w jk < p jk) :
    totalDuration (execPlanPrefix [unitJobStep jk (target - w jk) (by linarith) (some jk)] w p) =
      min target (p jk) - w jk := by
  set step := unitJobStep jk (target - w jk) (by linarith) (some jk)
  set A := Finset.univ.filter (fun j : Fin n => 0 < step.rate j)
  have hA_eq : A = {jk} := by
    ext j; by_cases hj : j = jk <;> simp [A, step, unitJobStep, hj]
  have hnotbad : ¬ ∃ j ∈ A, p j ≤ w j := by
    rw [hA_eq]; rintro ⟨j, hj, hle⟩
    simp only [Finset.mem_singleton] at hj; subst hj; linarith
  have hA_ne : A.Nonempty := by rw [hA_eq]; exact ⟨jk, by simp⟩
  have hinf : A.inf' hA_ne (fun j => (p j - w j) / step.rate j) = p jk - w jk := by
    have h1 : A.inf' hA_ne (fun j => (p j - w j) / step.rate j) =
        ({jk} : Finset (Fin n)).inf' (by simp) (fun j => (p j - w j) / step.rate j) := by congr 1
    rw [h1, Finset.inf'_singleton]; simp [step, unitJobStep]
  have ht : (if hA : A.Nonempty then
      min step.duration (A.inf' hA (fun j => (p j - w j) / step.rate j))
      else step.duration) = min (target - w jk) (p jk - w jk) := by
    simp only [hA_ne, ↓reduceDIte, hinf]; rfl
  rw [execPlanPrefix]; dsimp only
  simp only [show (Finset.univ.filter fun j : Fin n => 0 < step.rate j) = A from rfl,
    hnotbad, ↓reduceDIte, ht]
  split_ifs <;>
    simp only [totalDuration_cons, execPlanPrefix, totalDuration_nil, add_zero] <;>
    rw [min_sub_sub_right]

lemma buildRegime2From_abort_or_match {n : ℕ} (hn : 2 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' p' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hmono : Monotone y') (hp : ∀ j, 0 < p' j)
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))}) :
    ∀ (d : ℕ) (k : ℕ) (hk : k + d = n) (w : Fin n → ℝ),
      (∀ j, 0 ≤ w j) →
      (∀ j : Fin n, k ≤ j.1 → w j < p' j) →
      (∀ j : Fin n, k ≤ j.1 → w j < y' j) →
      let res := buildRegime2From R y' probes k w
      (PlanMatchesPrefix res.1 w p' ∧
       (∀ j : Fin n, k ≤ j.1 → p' j = y' j) ∧
       (∀ j : Fin n, k ≤ j.1 →
          ∃ s_pre s_suf, res.1 = s_pre ++ s_suf ∧ PlanMatchesPrefix s_pre w p' ∧
            y' j ≤ w j + totalWork (planToSchedule s_pre) j ∧
            totalDuration (planToSchedule s_pre) ≤
              (prefixSum y' (j.1 + 1) - prefixSum y' k) +
                ∑ ℓ ∈ (activeScales R y').filter
                  (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ prefixSum y' (j.1 + 1)),
                  2 * tau R y' ℓ))
      ∨
      (∃ K : ℕ, ∃ T : ℝ,
        k ≤ K ∧ K ≤ n ∧
        prefixSum y' K ≤ T ∧ T ≤ prefixSum y' n ∧
        (∀ hK : K < n, T ≤ prefixSum y' (K + 1) ∧ T - prefixSum y' K ≤ p' ⟨K, hK⟩) ∧
        (∀ j : Fin n, k ≤ j.1 → j.1 < K → p' j = y' j) ∧
        (∀ j : Fin n, k ≤ j.1 → j.1 < K →
          ∃ s_pre s_suf, res.1 = s_pre ++ s_suf ∧ PlanMatchesPrefix s_pre w p' ∧
            y' j ≤ w j + totalWork (planToSchedule s_pre) j ∧
            totalDuration (planToSchedule s_pre) ≤
              (prefixSum y' (j.1 + 1) - prefixSum y' k) +
                ∑ ℓ ∈ (activeScales R y').filter
                  (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ prefixSum y' (j.1 + 1)),
                  2 * tau R y' ℓ) ∧
        totalDuration (execPlanPrefix res.1 w p') ≤
          (T - prefixSum y' k) +
            ∑ ℓ ∈ (activeScales R y').filter
              (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ T), 2 * tau R y' ℓ ∧
        (∀ ℓ : activeScales R y', prefixSum y' k < (2 : ℝ) ^ ℓ.1 → (2 : ℝ) ^ ℓ.1 < T →
          tau R y' ℓ.1 < p' (probes ℓ).1.1 ∧ tau R y' ℓ.1 < p' (probes ℓ).2.1)) := by
  intro d
  induction d with
  | zero =>
    intro k hk w _ _ _
    left
    have hkn : ¬ k < n := by omega
    rw [buildRegime2From]
    simp only [hkn, ↓reduceDIte, PlanMatchesPrefix, true_and]
    exact ⟨fun j hj => by omega, fun j hj => by omega⟩
  | succ d ih =>
    intro k hk w hw_nn hw_lt hw_y
    have hk_lt : k < n := by omega
    set jk : Fin n := ⟨k, hk_lt⟩
    set interior := sortedScalesWhere R y' (fun ℓ =>
      prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1))
    set s_int := (buildInteriorScales R y' probes jk interior w).1
    set w_int := (buildInteriorScales R y' probes jk interior w).2
    have h_int_spec : ∀ ℓ ∈ interior,
        prefixSum y' jk.1 < (2 : ℝ) ^ ℓ.1 ∧ (2 : ℝ) ^ ℓ.1 < prefixSum y' (jk.1 + 1) :=
      fun ℓ hℓ => (sortedScalesWhere_mem_iff R y' _ ℓ).mp hℓ
    have h_int_pw := sortedScalesWhere_pairwise R y' (fun ℓ =>
      prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1))
    have hw_int_y : ∀ j : Fin n, jk.1 ≤ j.1 → w_int j < y' j :=
      buildInteriorScales_work_lt_y' (by omega) hR hy hmono probes jk interior h_int_spec w hw_y
    have hrem : w_int jk < y' jk := hw_int_y jk le_rfl
    set s_fin : List (PlanStep n) := [unitJobStep jk (y' jk - w_int jk) (by linarith) (some jk)]
    set w_fin : Fin n → ℝ := fun j => if j = jk then y' jk else w_int j
    set boundary := sortedScalesWhere R y' (fun ℓ => (2 : ℝ) ^ ℓ = prefixSum y' (k + 1))
    set s_bnd := (buildBoundaryScales R y' probes boundary w_fin).1
    set w_bnd := (buildBoundaryScales R y' probes boundary w_fin).2
    set s_rest := (buildRegime2From R y' probes (k + 1) w_bnd).1
    have hres_eq : (buildRegime2From R y' probes k w).1 = s_int ++ s_fin ++ s_bnd ++ s_rest := by
      conv_lhs => rw [buildRegime2From]
      dsimp only [s_int, w_int, s_fin, w_fin, s_bnd, w_bnd, s_rest, jk, interior, boundary] at hrem ⊢
      simp only [hk_lt, ↓reduceDIte, hrem]
    have hsum_int : (interior.map (fun ℓ => 2 * tau R y' ℓ.1)).sum =
        ∑ ℓ ∈ (activeScales R y').filter
          (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1)),
          2 * tau R y' ℓ :=
      sortedScalesWhere_sum_eq R y' _ (fun ℓ => 2 * tau R y' ℓ)
    have hsum_bnd : (boundary.map (fun ℓ => 2 * tau R y' ℓ.1)).sum =
        ∑ ℓ ∈ (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ = prefixSum y' (k + 1)),
          2 * tau R y' ℓ :=
      sortedScalesWhere_sum_eq R y' _ (fun ℓ => 2 * tau R y' ℓ)
    have hsum_int_bnd :
        (∑ ℓ ∈ (activeScales R y').filter
            (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1)),
            2 * tau R y' ℓ) +
        (∑ ℓ ∈ (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ = prefixSum y' (k + 1)),
            2 * tau R y' ℓ) =
        ∑ ℓ ∈ (activeScales R y').filter
            (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ prefixSum y' (k + 1)),
            2 * tau R y' ℓ := by
      rw [← Finset.sum_union]
      · congr 1; ext ℓ
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hA, hlo, hhi⟩ | ⟨hA, heq⟩)
          · exact ⟨hA, hlo, le_of_lt hhi⟩
          · refine ⟨hA, ?_, le_of_eq heq⟩
            rw [heq, prefixSum_succ y' hk_lt]; linarith [hy jk]
        · rintro ⟨hA, hlo, hle⟩
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hA, hlo, hlt⟩
          · exact Or.inr ⟨hA, heq⟩
      · rw [Finset.disjoint_left]
        intro ℓ h1 h2
        simp only [Finset.mem_filter] at h1 h2
        linarith
    have hsum_split : ∀ (T : ℝ), prefixSum y' (k + 1) ≤ T →
        (∑ ℓ ∈ (activeScales R y').filter
            (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ prefixSum y' (k + 1)),
            2 * tau R y' ℓ) +
        (∑ ℓ ∈ (activeScales R y').filter
            (fun ℓ => prefixSum y' (k + 1) < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ T),
            2 * tau R y' ℓ) =
        ∑ ℓ ∈ (activeScales R y').filter
            (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ T),
            2 * tau R y' ℓ := by
      intro T hT
      rw [← Finset.sum_union]
      · congr 1; ext ℓ
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hA, hlo, hhi⟩ | ⟨hA, hlo, hhi⟩)
          · exact ⟨hA, hlo, le_trans hhi hT⟩
          · refine ⟨hA, ?_, hhi⟩
            have hlt : prefixSum y' k < prefixSum y' (k + 1) := by
              rw [prefixSum_succ y' hk_lt]; linarith [hy jk]
            linarith
        · rintro ⟨hA, hlo, hhi⟩
          by_cases hle : (2 : ℝ) ^ ℓ ≤ prefixSum y' (k + 1)
          · exact Or.inl ⟨hA, hlo, hle⟩
          · exact Or.inr ⟨hA, not_le.mp hle, hhi⟩
      · rw [Finset.disjoint_left]
        intro ℓ h1 h2
        simp only [Finset.mem_filter] at h1 h2
        linarith
    -- Analyze buildInteriorScales
    rcases buildInteriorScales_abort_or_match (by omega) hR hy hmono hp probes jk interior h_int_spec h_int_pw
        w (w jk) (hw_nn jk) le_rfl (fun _ _ => le_max_left _ _) hw_nn hw_lt with
      ⟨hm_int, hwork_int, hnn_int, hlt_int, hscales_int, hdur_int⟩ |
      ⟨hnm_int, T, hT_lo, hT_hi, hTp, _, hdur_int, hscales_int⟩
    · -- s_int matched! Now analyze s_fin.
      have hfn_int : (fun j => w j + totalWork (planToSchedule s_int) j) = w_int :=
        funext fun j => (hwork_int j).symm
      by_cases hm_fin : PlanMatchesPrefix s_fin w_int p'
      · -- s_fin matched! So p' jk = y' jk.
        have hp_jk_eq : p' jk = y' jk := by
          dsimp [s_fin, PlanMatchesPrefix, unitJobStep] at hm_fin
          have hchk := hm_fin.2.2.1
          simp only [↓reduceIte, mul_one, add_sub_cancel] at hchk
          exact hchk.symm
        have hwork_fin : ∀ j, w_fin j = w_int j + totalWork (planToSchedule s_fin) j := by
          intro j
          simp only [w_fin, s_fin, planToSchedule_cons, planToSchedule_nil,
            totalWork_cons, totalWork_nil, add_zero, unitJobStep]
          by_cases hj : j = jk
          · subst hj; simp
          · simp [hj]
        have hfn_fin : (fun j => w_int j + totalWork (planToSchedule s_fin) j) = w_fin :=
          funext fun j => (hwork_fin j).symm
        have hpre_if : PlanMatchesPrefix (s_int ++ s_fin) w p' := by
          rw [planMatchesPrefix_append, hfn_int]; exact ⟨hm_int, hm_fin⟩
        have hwork_if : ∀ j, w_fin j = w j + totalWork (planToSchedule (s_int ++ s_fin)) j := by
          intro j
          have hi := hwork_int j
          change w_int j = w j + totalWork (planToSchedule s_int) j at hi
          rw [planToSchedule_append, totalWork_append, hwork_fin, hi]; ring
        have hfn_if : (fun j => w j + totalWork (planToSchedule (s_int ++ s_fin)) j) = w_fin :=
          funext fun j => (hwork_if j).symm
        have hdur_if : totalDuration (planToSchedule (s_int ++ s_fin)) ≤
            (prefixSum y' (k + 1) - prefixSum y' k) +
              ∑ ℓ ∈ (activeScales R y').filter
                (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ prefixSum y' (k + 1)),
                2 * tau R y' ℓ := by
          rw [planToSchedule_append, totalDuration_append]
          have hdur_f : totalDuration (planToSchedule s_fin) = y' jk - w_int jk := by
            simp [s_fin, unitJobStep]
          have hsub_nn : 0 ≤ ∑ ℓ ∈ (activeScales R y').filter
              (fun ℓ => (2 : ℝ) ^ ℓ = prefixSum y' (k + 1)), 2 * tau R y' ℓ :=
            Finset.sum_nonneg fun ℓ _ => by dsimp [tau]; positivity
          have hps := prefixSum_succ y' hk_lt
          rw [hsum_int] at hdur_int
          linarith [hw_nn jk, hsum_int_bnd]
        have hnn_fin : ∀ j, 0 ≤ w_fin j := fun j => by
          dsimp [w_fin]; split_ifs
          · exact le_of_lt (hy jk)
          · exact hnn_int j
        have hlt_fin : ∀ j : Fin n, k + 1 ≤ j.1 → w_fin j < p' j := fun j hj => by
          dsimp [w_fin]; split_ifs with h
          · rw [h] at hj; dsimp [jk] at hj; omega
          · exact hlt_int j (by dsimp [jk]; omega)
        have hy_fin : ∀ j : Fin n, k + 1 ≤ j.1 → w_fin j < y' j := fun j hj => by
          dsimp [w_fin]; split_ifs with h
          · rw [h] at hj; dsimp [jk] at hj; omega
          · exact hw_int_y j (by dsimp [jk]; omega)
        have h_bnd_spec : ∀ ℓ ∈ boundary, (2 : ℝ) ^ ℓ.1 = prefixSum y' (k + 1) :=
          fun ℓ hℓ => (sortedScalesWhere_mem_iff R y' _ ℓ).mp hℓ
        -- Analyze buildBoundaryScales
        rcases buildBoundaryScales_abort_or_match hn R hy probes k hk_lt boundary h_bnd_spec
            w_fin hnn_fin hlt_fin with
          ⟨hm_bnd, hwork_bnd, hnn_bnd, hlt_bnd, hscales_bnd, hdur_bnd⟩ | ⟨hnm_bnd, hdur_bnd⟩
        · -- s_bnd matched! Recurse on k + 1.
          have hpre_ifb : PlanMatchesPrefix (s_int ++ s_fin ++ s_bnd) w p' := by
            rw [planMatchesPrefix_append, hfn_if]; exact ⟨hpre_if, hm_bnd⟩
          have hwork_ifb : ∀ j, w_bnd j = w j + totalWork (planToSchedule (s_int ++ s_fin ++ s_bnd)) j := by
            intro j
            have hb := hwork_bnd j
            change w_bnd j = w_fin j + totalWork (planToSchedule s_bnd) j at hb
            rw [planToSchedule_append, totalWork_append, hb, hwork_if]; ring
          have hfn_ifb : (fun j => w j + totalWork (planToSchedule (s_int ++ s_fin ++ s_bnd)) j) = w_bnd :=
            funext fun j => (hwork_ifb j).symm
          have hdur_ifb : totalDuration (planToSchedule (s_int ++ s_fin ++ s_bnd)) ≤
              (prefixSum y' (k + 1) - prefixSum y' k) +
                ∑ ℓ ∈ (activeScales R y').filter
                  (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ prefixSum y' (k + 1)),
                  2 * tau R y' ℓ := by
            rw [planToSchedule_append, totalDuration_append, planToSchedule_append,
              totalDuration_append]
            have hdur_f : totalDuration (planToSchedule s_fin) = y' jk - w_int jk := by
              simp [s_fin, unitJobStep]
            have hps := prefixSum_succ y' hk_lt
            rw [hsum_int] at hdur_int
            rw [hsum_bnd] at hdur_bnd
            linarith [hw_nn jk, hsum_int_bnd]
          have hy_bnd : ∀ j : Fin n, k + 1 ≤ j.1 → w_bnd j < y' j :=
            buildBoundaryScales_work_lt_y' (by omega) hR hy hmono probes k boundary w_fin hy_fin
          rcases ih (k + 1) (by omega) w_bnd hnn_bnd hlt_bnd hy_bnd with
            ⟨hm_rest, hp_rest, hpre_rest⟩ |
            ⟨K, T, hK_lo, hK_hi, hT_lo, hT_hi, hTK, hp_rest, hpre_rest, hdur_rest, hscales_rest⟩
          · left
            refine ⟨?_, ?_, ?_⟩
            · rw [hres_eq, planMatchesPrefix_append, hfn_ifb]; exact ⟨hpre_ifb, hm_rest⟩
            · intro j hj
              by_cases hjk : j.1 = k
              · have : j = jk := Fin.ext hjk; rw [this, hp_jk_eq]
              · exact hp_rest j (by omega)
            · intro j hj
              by_cases hjk : j.1 = k
              · have hjeq : j = jk := Fin.ext hjk
                refine ⟨s_int ++ s_fin, s_bnd ++ s_rest, ?_, hpre_if, ?_, ?_⟩
                · rw [hres_eq]; simp [List.append_assoc]
                · rw [hjeq, ← hwork_if]; simp [w_fin]
                · rw [hjk]; exact hdur_if
              · obtain ⟨sp, ss, hs_eq, hmp, hwp, hdp⟩ := hpre_rest j (by omega)
                change s_rest = sp ++ ss at hs_eq
                refine ⟨s_int ++ s_fin ++ s_bnd ++ sp, ss, ?_, ?_, ?_, ?_⟩
                · rw [hres_eq, hs_eq]; simp [List.append_assoc]
                · rw [planMatchesPrefix_append, hfn_ifb]; exact ⟨hpre_ifb, hmp⟩
                · rw [planToSchedule_append, totalWork_append, ← add_assoc, ← hwork_ifb]; exact hwp
                · rw [planToSchedule_append, totalDuration_append]
                  have hleP : prefixSum y' (k + 1) ≤ prefixSum y' (j.1 + 1) :=
                    prefixSum_mono hy (by omega) (by omega)
                  have hsp := hsum_split (prefixSum y' (j.1 + 1)) hleP
                  linarith
          · right
            refine ⟨K, T, by omega, hK_hi, hT_lo, hT_hi, hTK, ?_, ?_, ?_, ?_⟩
            · intro j hj1 hj2
              by_cases hjk : j.1 = k
              · have : j = jk := Fin.ext hjk; rw [this, hp_jk_eq]
              · exact hp_rest j (by omega) hj2
            · intro j hj1 hj2
              by_cases hjk : j.1 = k
              · have hjeq : j = jk := Fin.ext hjk
                refine ⟨s_int ++ s_fin, s_bnd ++ s_rest, ?_, hpre_if, ?_, ?_⟩
                · rw [hres_eq]; simp [List.append_assoc]
                · rw [hjeq, ← hwork_if]; simp [w_fin]
                · rw [hjk]; exact hdur_if
              · obtain ⟨sp, ss, hs_eq, hmp, hwp, hdp⟩ := hpre_rest j (by omega) hj2
                change s_rest = sp ++ ss at hs_eq
                refine ⟨s_int ++ s_fin ++ s_bnd ++ sp, ss, ?_, ?_, ?_, ?_⟩
                · rw [hres_eq, hs_eq]; simp [List.append_assoc]
                · rw [planMatchesPrefix_append, hfn_ifb]; exact ⟨hpre_ifb, hmp⟩
                · rw [planToSchedule_append, totalWork_append, ← add_assoc, ← hwork_ifb]; exact hwp
                · rw [planToSchedule_append, totalDuration_append]
                  have hleP : prefixSum y' (k + 1) ≤ prefixSum y' (j.1 + 1) :=
                    prefixSum_mono hy (by omega) (by omega)
                  have hsp := hsum_split (prefixSum y' (j.1 + 1)) hleP
                  linarith
            · rw [hres_eq, execPlanPrefix_append_of_matches _ _ w p' hpre_ifb, hfn_ifb,
                totalDuration_append]
              have hleT : prefixSum y' (k + 1) ≤ T :=
                le_trans (prefixSum_mono hy hK_lo hK_hi) hT_lo
              have hsp := hsum_split T hleT
              linarith
            · intro ℓ hlo hhi
              rcases lt_trichotomy ((2 : ℝ) ^ ℓ.1) (prefixSum y' (k + 1)) with hlt | heq | hgt
              · have hmem : ℓ ∈ interior := (sortedScalesWhere_mem_iff R y' _ ℓ).mpr ⟨hlo, hlt⟩
                exact (hscales_int ℓ hmem).2
              · have hmem : ℓ ∈ boundary := (sortedScalesWhere_mem_iff R y' _ ℓ).mpr heq
                exact hscales_bnd ℓ hmem
              · exact hscales_rest ℓ hgt hhi
        · -- s_bnd aborts! Set K = k + 1, T = prefixSum y' (k + 1).
          right
          have hnm_ifb : ¬ PlanMatchesPrefix (s_int ++ s_fin ++ s_bnd) w p' := by
            intro hm; rw [planMatchesPrefix_append, hfn_if] at hm; exact hnm_bnd hm.2
          have hchk_ifb : ∀ s ∈ s_int ++ s_fin ++ s_bnd, ∀ j, s.checkJob = some j → 0 < s.rate j := by
            intro s hs j hck; simp only [List.mem_append] at hs
            rcases hs with (h | h) | h
            · exact buildInteriorScales_checkJob_pos _ _ _ _ _ _ s h j hck
            · simp only [s_fin, List.mem_singleton] at h; subst h
              simp only [unitJobStep] at hck ⊢
              have : j = jk := Option.some.inj hck.symm
              subst this; simp
            · exact buildBoundaryScales_checkJob_pos _ _ _ _ _ s h j hck
          refine ⟨k + 1, prefixSum y' (k + 1), by omega, by omega, le_rfl,
            prefixSum_mono hy (by omega) le_rfl, ?_, ?_, ?_, ?_, ?_⟩
          · intro hK_lt
            refine ⟨prefixSum_mono hy (by omega) (by omega), ?_⟩
            linarith [hp ⟨k + 1, hK_lt⟩]
          · intro j hj1 hj2
            have : j = jk := Fin.ext (by dsimp [jk]; omega)
            rw [this, hp_jk_eq]
          · intro j hj1 hj2
            have hjeq : j = jk := Fin.ext (by dsimp [jk]; omega)
            refine ⟨s_int ++ s_fin, s_bnd ++ s_rest, ?_, hpre_if, ?_, ?_⟩
            · rw [hres_eq]; simp [List.append_assoc]
            · rw [hjeq, ← hwork_if]; simp [w_fin]
            · have : j.1 = k := by omega
              rw [this]; exact hdur_if
          · rw [hres_eq, execPlanPrefix_append_of_not_matches _ _ w p' hchk_ifb hnm_ifb,
              execPlanPrefix_append_of_matches _ _ w p' hpre_if, hfn_if, totalDuration_append,
              planToSchedule_append, totalDuration_append]
            have hdur_f : totalDuration (planToSchedule s_fin) = y' jk - w_int jk := by
              simp [s_fin, unitJobStep]
            have hps := prefixSum_succ y' hk_lt
            rw [hsum_int] at hdur_int
            rw [hsum_bnd] at hdur_bnd
            linarith [hw_nn jk, hsum_int_bnd]
          · intro ℓ hlo hhi
            have hmem : ℓ ∈ interior := (sortedScalesWhere_mem_iff R y' _ ℓ).mpr ⟨hlo, hhi⟩
            exact (hscales_int ℓ hmem).2
      · -- s_fin aborts! Set K = k, T = prefixSum y' k + min (y' jk) (p' jk).
        right
        set T : ℝ := prefixSum y' k + min (y' jk) (p' jk)
        have hT_lo : prefixSum y' k ≤ T := by
          dsimp [T]; linarith [le_min (le_of_lt (hy jk)) (le_of_lt (hp jk))]
        have hT_le_succ : T ≤ prefixSum y' (k + 1) := by
          rw [prefixSum_succ y' hk_lt]; dsimp [T]; linarith [min_le_left (y' jk) (p' jk)]
        have hT_hi : T ≤ prefixSum y' n :=
          le_trans hT_le_succ (prefixSum_mono hy (by omega) le_rfl)
        have hnm_if : ¬ PlanMatchesPrefix (s_int ++ s_fin) w p' := by
          intro hm; rw [planMatchesPrefix_append, hfn_int] at hm; exact hm_fin hm.2
        have hchk_if : ∀ s ∈ s_int ++ s_fin, ∀ j, s.checkJob = some j → 0 < s.rate j := by
          intro s hs j hck; simp only [List.mem_append] at hs
          rcases hs with h | h
          · exact buildInteriorScales_checkJob_pos _ _ _ _ _ _ s h j hck
          · simp only [s_fin, List.mem_singleton] at h; subst h
            simp only [unitJobStep] at hck ⊢
            have : j = jk := Option.some.inj hck.symm
            subst this; simp
        refine ⟨k, T, le_rfl, le_of_lt hk_lt, hT_lo, hT_hi, ?_,
          fun _ hj1 hj2 => by omega, fun _ hj1 hj2 => by omega, ?_, ?_⟩
        · intro _
          exact ⟨hT_le_succ, by dsimp [T]; linarith [min_le_right (y' jk) (p' jk)]⟩
        · have hassoc : (buildRegime2From R y' probes k w).1 =
              (s_int ++ s_fin) ++ (s_bnd ++ s_rest) := by
            rw [hres_eq]; simp [List.append_assoc]
          rw [hassoc, execPlanPrefix_append_of_not_matches _ _ w p' hchk_if hnm_if,
            execPlanPrefix_append_of_matches _ _ w p' hm_int, hfn_int, totalDuration_append]
          have hdur_f := finishStep_execPlanPrefix_dur_le jk (y' jk) w_int p' hrem (hlt_int jk le_rfl)
          rw [hsum_int] at hdur_int
          have hsub : (activeScales R y').filter
              (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1)) ⊆
              (activeScales R y').filter
              (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ T) := by
            intro ℓ hℓ
            simp only [Finset.mem_filter] at hℓ ⊢
            refine ⟨hℓ.1, hℓ.2.1, ?_⟩
            have hmem : (⟨ℓ, hℓ.1⟩ : {ℓ : ℤ // ℓ ∈ activeScales R y'}) ∈ interior :=
              (sortedScalesWhere_mem_iff R y' _ ⟨ℓ, hℓ.1⟩).mpr hℓ.2
            have hlt_p := (hscales_int ⟨ℓ, hℓ.1⟩ hmem).1
            have hps := prefixSum_succ y' hk_lt
            dsimp [T]
            have h1 : (2 : ℝ) ^ ℓ - prefixSum y' k ≤ min (y' jk) (p' jk) :=
              le_min (by linarith [hℓ.2.2]) (le_of_lt hlt_p)
            linarith
          have hsum_le : ∑ ℓ ∈ (activeScales R y').filter
                (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1)),
                2 * tau R y' ℓ ≤
              ∑ ℓ ∈ (activeScales R y').filter
                (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ T),
                2 * tau R y' ℓ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ℓ _ _ => by dsimp [tau]; positivity)
          dsimp [T] at hsum_le ⊢
          linarith [hw_nn jk]
        · intro ℓ hlo hhi
          have hmem : ℓ ∈ interior :=
            (sortedScalesWhere_mem_iff R y' _ ℓ).mpr ⟨hlo, lt_of_lt_of_le hhi hT_le_succ⟩
          exact (hscales_int ℓ hmem).2
    · -- s_int aborts! Set K = k, T = T.
      right
      have hT_hi_n : T ≤ prefixSum y' n :=
        le_trans (le_of_lt hT_hi) (prefixSum_mono hy (by omega) le_rfl)
      have hassoc : (buildRegime2From R y' probes k w).1 =
          s_int ++ (s_fin ++ s_bnd ++ s_rest) := by
        rw [hres_eq]; simp [List.append_assoc]
      refine ⟨k, T, le_rfl, le_of_lt hk_lt, le_of_lt hT_lo, hT_hi_n, ?_,
        fun _ hj1 hj2 => by omega, fun _ hj1 hj2 => by omega, ?_, ?_⟩
      · intro _; exact ⟨le_of_lt hT_hi, hTp⟩
      · rw [hassoc, execPlanPrefix_append_of_not_matches _ _ w p'
          (buildInteriorScales_checkJob_pos _ _ _ _ _ _) hnm_int]
        have hfilt := sortedScalesWhere_filter_sum_eq R y'
          (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1))
          (fun ℓ => (2 : ℝ) ^ ℓ ≤ T) (fun ℓ => 2 * tau R y' ℓ)
        rw [hfilt] at hdur_int
        have hsub : (activeScales R y').filter
            (fun ℓ => (prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1)) ∧
              (2 : ℝ) ^ ℓ ≤ T) ⊆
            (activeScales R y').filter
            (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ T) := by
          intro ℓ hℓ; simp only [Finset.mem_filter] at hℓ ⊢
          exact ⟨hℓ.1, hℓ.2.1.1, hℓ.2.2⟩
        have hsum_le : ∑ ℓ ∈ (activeScales R y').filter
              (fun ℓ => (prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1)) ∧
                (2 : ℝ) ^ ℓ ≤ T), 2 * tau R y' ℓ ≤
            ∑ ℓ ∈ (activeScales R y').filter
              (fun ℓ => prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ T), 2 * tau R y' ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ℓ _ _ => by dsimp [tau]; positivity)
        linarith
      · intro ℓ hlo hhi
        have hmem : ℓ ∈ interior :=
          (sortedScalesWhere_mem_iff R y' _ ℓ).mpr ⟨hlo, lt_trans hhi hT_hi⟩
        exact hscales_int ℓ hmem hhi

/-! ## Section 4: Safe/Bad Scales, Probabilistic Decay & Main Robustness Theorem -/

/-- Helper: `completionTime (execPlan steps 0 p') p' j ≤ totalDuration pre + completionTime (rr rem) rem j`. -/
lemma completionTime_execPlan_le_pre_add_rr {n : ℕ} (steps : List (PlanStep n))
    {p' : Fin n → ℝ} (hp : ∀ j, 0 < p' j) (j : Fin n) :
    let pre := execPlanPrefix steps (fun _ => 0) p'
    let rem := fun i => max 0 (p' i - totalWork pre i)
    completionTime (execPlan steps (fun _ => 0) p') p' j ≤
      totalDuration pre + completionTime (roundRobinSchedule rem) rem j := by
  rw [execPlan_eq_prefix_append_rr]
  set pre := execPlanPrefix steps (fun _ => 0) p'
  set rem : Fin n → ℝ := fun i => max 0 (p' i - totalWork pre i)
  have hrem_eq : (fun i => max 0 (p' i - (0 + totalWork pre i))) = rem := by
    ext i; simp [rem]
  rw [hrem_eq]
  have hrem_nn : ∀ i, 0 ≤ rem i := fun i => le_max_left _ _
  by_cases hcomp : p' j ≤ totalWork pre j
  · rw [completionTime_append_of_le pre (roundRobinSchedule rem) p' j (hp j) hcomp]
    have h1 := completionTime_le_totalDuration pre p' j hcomp
    have h2 := completionTime_nonneg (roundRobinSchedule rem) rem j
    linarith
  · have hgt : totalWork pre j < p' j := not_le.mp hcomp
    have hcomp_all : p' j ≤ totalWork (pre ++ roundRobinSchedule rem) j := by
      rw [totalWork_append, totalWork_roundRobinSchedule hrem_nn j]
      dsimp [rem]
      have : max 0 (p' j - totalWork pre j) = p' j - totalWork pre j :=
        max_eq_right (by linarith)
      linarith
    rw [completionTime_append_of_gt pre (roundRobinSchedule rem) p' j hgt hcomp_all]
    have hct_eq : completionTime (roundRobinSchedule rem) (fun i => p' i - totalWork pre i) j =
        completionTime (roundRobinSchedule rem) rem j := by
      unfold completionTime
      have hj : p' j - totalWork pre j = rem j := by
        dsimp [rem]; rw [max_eq_right (by linarith)]
      simp only [hj]
    rw [hct_eq]

/-- Helper: `sum_{j < K} prefixSum y' (j + 1) ≤ optCost n p'` when `y'` is monotone and agrees with `p'` on `< K`. -/
lemma sum_prefixSum_lt_K_le_optCost {n : ℕ} {y' p' : Fin n → ℝ}
    (hmono : Monotone y') (hp : ∀ j, 0 < p' j)
    {K : ℕ} (hKn : K ≤ n) (hagree : ∀ j : Fin n, j.1 < K → p' j = y' j) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < K), prefixSum y' (j.1 + 1) ≤
      optCost n p' := by
  let f : Fin K → Fin n := fun i => ⟨i.1, by omega⟩
  have hf_inj : Function.Injective f := fun a b hab => Fin.ext (Fin.mk.inj hab)
  have hmono_f : Monotone (y' ∘ f) := fun a b hab => hmono (Fin.le_iff_val_le_val.mpr hab)
  have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < K), prefixSum y' (j.1 + 1) =
      optCost K (y' ∘ f) := by
    rw [optCost_eq_spt_of_monotone hmono_f]
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < K), prefixSum y' (j.1 + 1) =
        ∑ i : Fin K, prefixSum y' (i.1 + 1) := by
      refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro i _; exact ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have hpre_eq : ∀ i : Fin K, prefixSum y' (i.1 + 1) = prefixSum (y' ∘ f) (i.1 + 1) := by
      intro i
      unfold prefixSum
      refine Finset.sum_bij (fun j hj => ⟨j.1, by
        have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        exact ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Fin.ext rfl⟩
      · intro _ _; rfl
    simp_rw [hpre_eq]
    unfold prefixSum
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun j : Fin K => i.1 < j.1 + 1)).card = K - i.1 := by
      have hbij2 : (Finset.univ.filter (fun j : Fin K => i.1 < j.1 + 1)).card =
          (Finset.Ico i.1 K).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_Ico.mpr ⟨by omega, j.2⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro m hm; rw [Finset.mem_Ico] at hm
          exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
      rw [hbij2, Nat.card_Ico]
    rw [hcard]
  have hfn_eq : y' ∘ f = p' ∘ f := funext fun i => (hagree (f i) i.2).symm
  rw [hsum_eq, hfn_eq]
  exact optCost_subset_le f hf_inj (fun j => le_of_lt (hp j))

/-- Regime 1 step work on `j ≥ 1` is `< y' j` when `y'` is monotone and `R ≥ 16`. -/
lemma regime1Step_work_lt_y' {n : ℕ} (hn : 2 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hmono : Monotone y')
    (u₁ u₂ : Fin (n - 1)) (j : Fin n) (hj : 1 ≤ j.1) :
    (regime1Step hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂).2 j < y' j := by
  have hy0 : 0 < y' ⟨0, by omega⟩ := hy ⟨0, by omega⟩
  have hy0_le : y' ⟨0, by omega⟩ ≤ y' j := hmono (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  unfold regime1Step
  split_ifs with hsmall
  · have hne : j.1 ≠ 0 := by omega
    simp [hne, hy j]
  · set α₀ : ℝ := 1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))
    have hR16 : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hn16 : (16 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      have : 16 ≤ n - 1 := by omega
      exact_mod_cast this
    have hprod : (256 : ℝ) ≤ (R : ℝ) * ((n - 1 : ℕ) : ℝ) := by nlinarith
    have hα_pos : 0 < α₀ := by dsimp [α₀]; positivity
    have hα_le : α₀ ≤ 1 / 256 := by
      dsimp [α₀]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hne : j.1 ≠ 0 := by omega
    dsimp only
    have hr_le : ((if j.1 = 0 then 1 - 2 * α₀ else 0) +
        (if j = ⟨u₁.1 + 1, by omega⟩ then α₀ else 0) +
        (if j = ⟨u₂.1 + 1, by omega⟩ then α₀ else 0)) ≤ 2 * α₀ := by
      simp only [hne, ↓reduceIte, zero_add]
      split_ifs <;> linarith
    have hd_pos : 0 < y' ⟨0, by omega⟩ / (1 - 2 * α₀) := div_pos hy0 (by linarith)
    have h1 : y' ⟨0, by omega⟩ / (1 - 2 * α₀) *
        ((if j.1 = 0 then 1 - 2 * α₀ else 0) +
          (if j = ⟨u₁.1 + 1, by omega⟩ then α₀ else 0) +
          (if j = ⟨u₂.1 + 1, by omega⟩ then α₀ else 0)) ≤
        y' ⟨0, by omega⟩ / (1 - 2 * α₀) * (2 * α₀) :=
      mul_le_mul_of_nonneg_left hr_le (le_of_lt hd_pos)
    have h2 : y' ⟨0, by omega⟩ / (1 - 2 * α₀) * (2 * α₀) < y' ⟨0, by omega⟩ := by
      have : 2 * α₀ < 1 - 2 * α₀ := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

/-- Detectable set `D_ℓ = {j ∈ S_ℓ | p' j ≤ τ_ℓ}` at scale `ℓ`. -/
def detectableSet {n : ℕ} (R : ℕ) (y' p' : Fin n → ℝ) (ℓ : ℤ) : Finset (Fin n) :=
  (SOf y' ((2 : ℝ) ^ ℓ)).filter (fun j => p' j ≤ tau R y' ℓ)

/-- Bad scales: active scales `ℓ` where `|D_ℓ| > m_ℓ / 2`. -/
def badScales {n : ℕ} (R : ℕ) (y' p' : Fin n → ℝ) : Finset ℤ :=
  (activeScales R y').filter (fun ℓ =>
    (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) < 2 * ((detectableSet R y' p' ℓ).card : ℝ))

/-- Safe active scale bound: if `ℓ ∈ activeScales \ badScales`, then `m_ℓ * 2^ℓ ≤ R * optCost n p'`. -/
lemma safe_active_scale_bound {n : ℕ} (hn : 1 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' p' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hp : ∀ j, 0 < p' j)
    {ℓ : ℤ} (hact : ℓ ∈ activeScales R y') (hnotbad : ℓ ∉ badScales R y' p') :
    (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * (2 : ℝ) ^ ℓ ≤ (R : ℝ) * optCost n p' := by
  have hmem := (mem_activeScales hn R hy).mp hact
  have hm_ge_R : R ≤ mOf y' ((2 : ℝ) ^ ℓ) := hmem.2.2.1
  have hm_pos : (0 : ℝ) < (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) := by
    have : 0 < mOf y' ((2 : ℝ) ^ ℓ) := by omega
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hnot : ¬ ((mOf y' ((2 : ℝ) ^ ℓ) : ℝ) < 2 * ((detectableSet R y' p' ℓ).card : ℝ)) := by
    intro hlt; exact hnotbad (Finset.mem_filter.mpr ⟨hact, hlt⟩)
  have hD_le : 2 * ((detectableSet R y' p' ℓ).card : ℝ) ≤ (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) :=
    not_lt.mp hnot
  set G : Finset (Fin n) := (SOf y' ((2 : ℝ) ^ ℓ)) \ (detectableSet R y' p' ℓ)
  have hsub : detectableSet R y' p' ℓ ⊆ SOf y' ((2 : ℝ) ^ ℓ) := Finset.filter_subset _ _
  have hGcard_nat : G.card = mOf y' ((2 : ℝ) ^ ℓ) - (detectableSet R y' p' ℓ).card := by
    rw [Finset.card_sdiff_of_subset hsub, card_SOf]
  have hD_le_m_nat : (detectableSet R y' p' ℓ).card ≤ mOf y' ((2 : ℝ) ^ ℓ) := by
    rw [← card_SOf]; exact Finset.card_le_card hsub
  have hGcard_ge : (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) / 2 ≤ (G.card : ℝ) := by
    rw [hGcard_nat, Nat.cast_sub hD_le_m_nat]; linarith
  have hpack := packing_lower_bound_sq (fun j => le_of_lt (hp j)) G
    (by dsimp [tau]; positivity : 0 ≤ tau R y' ℓ) (fun j hj => by
      simp only [G, detectableSet, Finset.mem_sdiff, Finset.mem_filter] at hj
      have : ¬ p' j ≤ tau R y' ℓ := fun h => hj.2 ⟨hj.1, h⟩
      exact le_of_lt (not_le.mp this))
  have hsq : ((mOf y' ((2 : ℝ) ^ ℓ) : ℝ) / 2) ^ 2 ≤ (G.card : ℝ) ^ 2 := by nlinarith
  have hτ_nn : 0 ≤ tau R y' ℓ := by dsimp [tau]; positivity
  have h1 : ((mOf y' ((2 : ℝ) ^ ℓ) : ℝ) / 2) ^ 2 / 2 * tau R y' ℓ ≤ optCost n p' := by
    have h2 : ((mOf y' ((2 : ℝ) ^ ℓ) : ℝ) / 2) ^ 2 / 2 * tau R y' ℓ ≤
        (G.card : ℝ) ^ 2 / 2 * tau R y' ℓ :=
      mul_le_mul_of_nonneg_right (by linarith) hτ_nn
    linarith
  have hsimp : ((mOf y' ((2 : ℝ) ^ ℓ) : ℝ) / 2) ^ 2 / 2 * tau R y' ℓ =
      (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * (2 : ℝ) ^ ℓ / (R : ℝ) := by
    unfold tau
    field_simp [ne_of_gt hm_pos, ne_of_gt hR_pos]
    ring
  rw [hsimp, div_le_iff₀ hR_pos] at h1
  linarith

/-- Any integer `ℓ ∉ badScales` with `2^ℓ ≤ T` satisfies
    `(mOf y' T + 1) * 2^ℓ ≤ n * t_step1 + 2 * R * optCost n p'`. -/
lemma nonbad_scale_bound {n : ℕ} (hn : 2 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' p' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hp : ∀ j, 0 < p' j)
    {t_step1 T : ℝ} (ht1_ge : y' ⟨0, by omega⟩ ≤ t_step1)
    (hTn : T ≤ prefixSum y' n) (hA_le : AOf y' T ≤ optCost n p') (hT_le : T ≤ optCost n p')
    {ℓ : ℤ} (h2ℓ_le_T : (2 : ℝ) ^ ℓ ≤ T) (hnotbad : ℓ ∉ badScales R y' p') :
    ((mOf y' T : ℝ) + 1) * (2 : ℝ) ^ ℓ ≤ (n : ℝ) * t_step1 + 2 * (R : ℝ) * optCost n p' := by
  have hopt_nn : 0 ≤ optCost n p' := optCost_nonneg (fun j => le_of_lt (hp j))
  have h2ℓ_pos : 0 < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) ℓ
  have hR_ge_1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have ht1_nn : 0 ≤ t_step1 := le_trans (le_of_lt (hy ⟨0, by omega⟩)) ht1_ge
  have hm_le_n : (mOf y' T : ℝ) + 1 ≤ (n : ℝ) := by
    unfold mOf
    have : n - 1 - kOf y' T + 1 ≤ n := by omega
    exact_mod_cast this
  by_cases hbase : (2 : ℝ) ^ ℓ ≤ y' ⟨0, by omega⟩
  · have h1 : ((mOf y' T : ℝ) + 1) * (2 : ℝ) ^ ℓ ≤ (n : ℝ) * t_step1 := by
      calc ((mOf y' T : ℝ) + 1) * (2 : ℝ) ^ ℓ
          ≤ (n : ℝ) * (2 : ℝ) ^ ℓ := mul_le_mul_of_nonneg_right hm_le_n (le_of_lt h2ℓ_pos)
        _ ≤ (n : ℝ) * t_step1 := mul_le_mul_of_nonneg_left (le_trans hbase ht1_ge) (Nat.cast_nonneg n)
    have h2 : 0 ≤ 2 * (R : ℝ) * optCost n p' := by positivity
    linarith
  · have hy0_lt : y' ⟨0, by omega⟩ < (2 : ℝ) ^ ℓ := not_le.mp hbase
    have h2ℓ_le_n : (2 : ℝ) ^ ℓ ≤ prefixSum y' n := le_trans h2ℓ_le_T hTn
    have hm_anti : (mOf y' T : ℝ) ≤ (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) := by
      exact_mod_cast mOf_antitone y' h2ℓ_le_T
    have hm2ℓ_le : (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * (2 : ℝ) ^ ℓ ≤ (R : ℝ) * optCost n p' := by
      by_cases hact : ℓ ∈ activeScales R y'
      · exact safe_active_scale_bound (by omega) hR hy hp hact hnotbad
      · rw [mem_activeScales (by omega) R hy] at hact
        push Not at hact
        by_cases hmR : mOf y' ((2 : ℝ) ^ ℓ) < R
        · have hmR' : (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_of_lt hmR
          calc (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * (2 : ℝ) ^ ℓ
              ≤ (R : ℝ) * (2 : ℝ) ^ ℓ := mul_le_mul_of_nonneg_right hmR' (le_of_lt h2ℓ_pos)
            _ ≤ (R : ℝ) * T := mul_le_mul_of_nonneg_left h2ℓ_le_T (Nat.cast_nonneg R)
            _ ≤ (R : ℝ) * optCost n p' := mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg R)
        · have hlt := hact hy0_lt h2ℓ_le_n (not_lt.mp hmR)
          have hA_mono := AOf_mono (by omega) hy h2ℓ_pos h2ℓ_le_T hTn
          have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
          calc (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * (2 : ℝ) ^ ℓ
              ≤ (R : ℝ) * AOf y' ((2 : ℝ) ^ ℓ) := le_of_lt hlt
            _ ≤ (R : ℝ) * AOf y' T := mul_le_mul_of_nonneg_left hA_mono hR_nn
            _ ≤ (R : ℝ) * optCost n p' := mul_le_mul_of_nonneg_left hA_le hR_nn
    have h1 : (2 : ℝ) ^ ℓ ≤ (R : ℝ) * optCost n p' := by nlinarith
    have h2 : (mOf y' T : ℝ) * (2 : ℝ) ^ ℓ ≤ (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * (2 : ℝ) ^ ℓ :=
      mul_le_mul_of_nonneg_right hm_anti (le_of_lt h2ℓ_pos)
    have h3 : 0 ≤ (n : ℝ) * t_step1 := by positivity
    linarith

/-- Finite geometric sum `∑ i : Fin s, (1 / 2 : ℝ) ^ i.1 ≤ 2`. -/
lemma sum_half_pow_le_two (s : ℕ) :
    ∑ i : Fin s, (1 / 2 : ℝ) ^ i.1 ≤ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsum : ∑ i : Fin (s + 1), (1 / 2 : ℝ) ^ i.1 =
        2 * (1 - (1 / 2 : ℝ) ^ (s + 1)) := by
      clear ih
      induction s with
      | zero => norm_num
      | succ s ih2 =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih2]
        ring
    rw [hsum]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ (s + 1) := by positivity
    linarith

set_option maxHeartbeats 800000 in
/-- For fixed `(u₁, u₂)`, averaging `totalCompletionTime` over all `probes` satisfies
    `avg_probes ≤ 4 * optCost n p' + 20 * n * regime1ActualDur + 40 * R * optCost n p'`. -/
lemma dyadicPlan_avg_probes_le {n : ℕ} (hn : 2 ≤ n) {R : ℕ} (hR : 16 ≤ R)
    {y' p' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (hmono : Monotone y') (hp : ∀ j, 0 < p' j)
    (u₁ u₂ : Fin (n - 1)) :
    let ProbeSpace := (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))}
    (∑ probes : ProbeSpace,
      totalCompletionTime
        (execPlan (dyadicPlan hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂ probes) (fun _ => 0) p') p') ≤
      (Fintype.card ProbeSpace : ℝ) *
        (4 * optCost n p' +
          20 * ((n : ℝ) * regime1ActualDur hn R hR y' (hy ⟨0, by omega⟩) u₁ u₂ p') +
          40 * (R : ℝ) * optCost n p') := by
  intro ProbeSpace
  have hy0 : 0 < y' ⟨0, by omega⟩ := hy ⟨0, by omega⟩
  set step1 := (regime1Step hn R hR y' hy0 u₁ u₂).1
  set w1 := (regime1Step hn R hR y' hy0 u₁ u₂).2
  set t1 := regime1ActualDur hn R hR y' hy0 u₁ u₂ p'
  have ht1_pos : 0 < t1 := regime1ActualDur_pos hn R hR y' hy0 u₁ u₂ hp
  have hopt_nn : 0 ≤ optCost n p' := optCost_nonneg (fun j => le_of_lt (hp j))
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card ProbeSpace : ℝ) := Nat.cast_nonneg _
  -- Check whether step1 matches p'
  by_cases hm1 : PlanMatchesPrefix [step1] (fun _ => 0) p'
  · -- Case 2: step1 matches!
    have hstep1_dur_eq : t1 = step1.duration := by
      obtain ⟨hle, _, _, _⟩ := hm1
      dsimp [t1, regime1ActualDur]
      set A := Finset.univ.filter (fun j : Fin n => 0 < step1.rate j)
      split_ifs with hA
      · apply min_eq_left
        rw [Finset.le_inf'_iff hA]
        intro j hjA
        have hr : 0 < step1.rate j := (Finset.mem_filter.mp hjA).2
        rw [le_div_iff₀ hr]
        have h := hle j hr
        dsimp at h; linarith
      · rfl
    have hy0_le_t1 : y' ⟨0, by omega⟩ ≤ t1 := by
      rw [hstep1_dur_eq]
      dsimp [step1, regime1Step]
      split_ifs with hs
      · simp [unitJobStep]
      · set α₀ : ℝ := 1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))
        have hR16 : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
        have hn16 : (16 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          have : 16 ≤ n - 1 := by omega
          exact_mod_cast this
        have hα_pos : 0 < α₀ := by dsimp [α₀]; positivity
        have h2α_lt : 2 * α₀ < 1 := by
          dsimp [α₀]; rw [mul_one_div, div_lt_one (by nlinarith)]; nlinarith
        rw [le_div_iff₀ (by linarith)]
        nlinarith
    have hwork1 : ∀ j, w1 j = 0 + totalWork (planToSchedule [step1]) j := by
      intro j
      simp only [zero_add, planToSchedule_cons, planToSchedule_nil, totalWork_cons,
        totalWork_nil, add_zero]
      dsimp [w1, step1, regime1Step]
      split_ifs
      · by_cases hj : j.1 = 0
        · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj
          simp [unitJobStep, hj, hjeq]
        · have hne : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
          simp [unitJobStep, hj, hne]
      · rfl
    have hfn1 : (fun j => (0 : ℝ) + totalWork (planToSchedule [step1]) j) = w1 :=
      funext fun j => (hwork1 j).symm
    have hp0_eq : p' ⟨0, by omega⟩ = y' ⟨0, by omega⟩ := by
      obtain ⟨_, _, hchk, _⟩ := hm1
      have hck : step1.checkJob = some ⟨0, by omega⟩ := by
        dsimp [step1, regime1Step]; split_ifs <;> rfl
      rw [hck] at hchk
      have hw10 : w1 ⟨0, by omega⟩ = y' ⟨0, by omega⟩ := by
        dsimp [w1, regime1Step]
        split_ifs with hsmall
        · simp
        · set α₀ : ℝ := 1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))
          have hR16 : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          have hn16 : (16 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
            have : 16 ≤ n - 1 := by omega
            exact_mod_cast this
          have h2α_ne : 1 - 2 * α₀ ≠ 0 := by
            dsimp [α₀]
            have hlt : 2 * (1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))) < 1 := by
              rw [mul_one_div, div_lt_one (by nlinarith)]; nlinarith
            linarith
          have hne1 : (⟨0, by omega⟩ : Fin n) ≠ ⟨u₁.1 + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨0, by omega⟩ : Fin n) ≠ ⟨u₂.1 + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne1, hne2, ↓reduceIte, add_zero]
          exact div_mul_cancel₀ _ h2α_ne
      have h0 : w1 ⟨0, by omega⟩ = 0 + step1.duration * step1.rate ⟨0, by omega⟩ := by
        simpa [planToSchedule_cons, planToSchedule_nil, totalWork_cons, totalWork_nil] using
          hwork1 ⟨0, by omega⟩
      dsimp at hchk
      linarith
    have hw1_nn : ∀ j, 0 ≤ w1 j := fun j => by
      rw [hwork1 j]; simp only [zero_add, planToSchedule_cons, planToSchedule_nil,
        totalWork_cons, totalWork_nil, add_zero]
      exact mul_nonneg (le_of_lt step1.duration_pos) (step1.rate_nonneg j)
    have hw1_lt : ∀ j : Fin n, 1 ≤ j.1 → w1 j < p' j := by
      intro j hj
      obtain ⟨hle, hne, _, _⟩ := hm1
      have hck : step1.checkJob = some ⟨0, by omega⟩ := by
        dsimp [step1, regime1Step]; split_ifs <;> rfl
      have hwj : w1 j = 0 + step1.duration * step1.rate j := by
        simpa [planToSchedule_cons, planToSchedule_nil, totalWork_cons, totalWork_nil] using hwork1 j
      rw [hwj]
      by_cases hr : 0 < step1.rate j
      · have h1 := hle j hr
        have h2 : 0 + step1.duration * step1.rate j ≠ p' j := by
          intro heq
          have h3 := hne j hr heq
          rw [hck] at h3
          have h4 := congrArg Fin.val (Option.some.inj h3)
          dsimp at h4; omega
        exact lt_of_le_of_ne h1 h2
      · have hr0 : step1.rate j = 0 := le_antisymm (not_lt.mp hr) (step1.rate_nonneg j)
        rw [hr0]; linarith [hp j]
    have hw1_y : ∀ j : Fin n, 1 ≤ j.1 → w1 j < y' j :=
      regime1Step_work_lt_y' hn hR hy hmono u₁ u₂
    -- Set up the sorted list of bad scales and the bad-scale survival events E_i
    set B_list : List ℤ := (badScales R y' p').sort (· ≤ ·)
    set s : ℕ := B_list.length
    have hB_nd : B_list.Nodup := Finset.sort_nodup _ _
    have hB_pw : B_list.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hB_mem : ∀ i : Fin s, B_list[i] ∈ badScales R y' p' := fun i =>
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.2)
    have hB_act : ∀ i : Fin s, B_list[i] ∈ activeScales R y' := fun i =>
      (Finset.mem_filter.mp (hB_mem i)).1
    let badIdx : Fin s → activeScales R y' := fun i => ⟨B_list[i], hB_act i⟩
    have hbadIdx_inj : Function.Injective badIdx := by
      intro i₁ i₂ h
      have hval : B_list[i₁.1] = B_list[i₂.1] := congrArg Subtype.val h
      exact Fin.ext ((List.Nodup.getElem_inj_iff hB_nd).mp hval)
    have hB_strictMono : ∀ (i j : Fin s), i.1 < j.1 → B_list[i] < B_list[j] := by
      intro i j hij
      have hle : B_list[i] ≤ B_list[j] := List.pairwise_iff_getElem.mp hB_pw i.1 j.1 i.2 j.2 hij
      have hne : B_list[i] ≠ B_list[j] := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hB_nd).mp heq
        omega
      exact lt_of_le_of_ne hle hne
    let E : Fin s → ProbeSpace → Prop := fun i probes =>
      ∀ j : Fin s, j.1 < i.1 →
        tau R y' (badIdx j).1 < p' (probes (badIdx j)).1.1 ∧
        tau R y' (badIdx j).1 < p' (probes (badIdx j)).2.1
    -- Pointwise bound for every probes : ProbeSpace
    have hpoint : ∀ probes : ProbeSpace,
        totalCompletionTime
          (execPlan (dyadicPlan hn R hR y' hy0 u₁ u₂ probes) (fun _ => 0) p') p' ≤
          4 * optCost n p' +
          2 * ((2 * ((n : ℝ) * t1) + 4 * (R : ℝ) * optCost n p') +
            ∑ i : Fin s, if E i probes then
              4 * (2 : ℝ) ^ i.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p') else 0) := by
      intro probes
      set steps := dyadicPlan hn R hR y' hy0 u₁ u₂ probes
      set steps2 := (buildRegime2From R y' probes 1 w1).1
      have hsteps_eq : steps = [step1] ++ steps2 := rfl
      have hsum_E_nn : 0 ≤ ∑ i : Fin s, if E i probes then
          4 * (2 : ℝ) ^ i.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p') else 0 :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
      have hbase_nn : 0 ≤ 2 * ((n : ℝ) * t1) + 4 * (R : ℝ) * optCost n p' := by positivity
      -- Helper: bound completionTime for j < K
      have hpre_K_sum : ∀ (K : ℕ) (hK1 : 1 ≤ K) (hKn : K ≤ n)
          (hagree : ∀ j : Fin n, j.1 < K → p' j = y' j)
          (hpre_jobs : ∀ j : Fin n, 1 ≤ j.1 → j.1 < K →
            ∃ s_pre s_suf, steps2 = s_pre ++ s_suf ∧ PlanMatchesPrefix s_pre w1 p' ∧
              y' j ≤ w1 j + totalWork (planToSchedule s_pre) j ∧
              totalDuration (planToSchedule s_pre) ≤
                (prefixSum y' (j.1 + 1) - prefixSum y' 1) +
                  ∑ ℓ ∈ (activeScales R y').filter
                    (fun ℓ => prefixSum y' 1 < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ prefixSum y' (j.1 + 1)),
                    2 * tau R y' ℓ),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < K),
            completionTime (execPlan steps (fun _ => 0) p') p' j ≤ 2 * optCost n p' := by
        intro K hK1 hKn hagree hpre_jobs
        have hper : ∀ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < K),
            completionTime (execPlan steps (fun _ => 0) p') p' j ≤ 2 * prefixSum y' (j.1 + 1) := by
          intro j hj
          have hjK : j.1 < K := (Finset.mem_filter.mp hj).2
          have hpre1 : prefixSum y' 1 = y' ⟨0, by omega⟩ := by
            rw [prefixSum_succ y' (by omega), prefixSum_zero, zero_add]
          by_cases hj0 : j.1 = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [hjeq, execPlan_eq_prefix_append_rr]
            rw [hsteps_eq, execPlanPrefix_append_of_matches [step1] steps2 (fun _ => 0) p' hm1,
              List.append_assoc]
            have hcomp0 : p' ⟨0, by omega⟩ ≤ totalWork (planToSchedule [step1]) ⟨0, by omega⟩ := by
              rw [hp0_eq]
              have h1 := hwork1 ⟨0, by omega⟩
              have hw10 : w1 ⟨0, by omega⟩ = y' ⟨0, by omega⟩ := by
                have h := hwork1 ⟨0, by omega⟩
                obtain ⟨_, _, hchk, _⟩ := hm1
                have hck : step1.checkJob = some ⟨0, by omega⟩ := by
                  dsimp [step1, regime1Step]; split_ifs <;> rfl
                rw [hck] at hchk
                simp only [zero_add, planToSchedule_cons, planToSchedule_nil,
                  totalWork_cons, totalWork_nil, add_zero] at h
                dsimp at hchk; linarith
              linarith
            rw [completionTime_append_of_le (planToSchedule [step1]) _ p' ⟨0, by omega⟩
              (hp _) hcomp0]
            have hle := completionTime_le_totalDuration (planToSchedule [step1]) p' ⟨0, by omega⟩ hcomp0
            have hdur : totalDuration (planToSchedule [step1]) = step1.duration := by simp
            have h2 := pre_mismatch_time_le_two_mul hn hR hy u₁ u₂ (le_rfl : y' ⟨0, by omega⟩ ≤ y' ⟨0, by omega⟩)
            have hsnn : 0 ≤ ∑ ℓ ∈ (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ ≤ y' ⟨0, by omega⟩),
                2 * tau R y' ℓ := Finset.sum_nonneg fun ℓ _ => by dsimp [tau]; positivity
            dsimp only
            rw [hpre1]
            linarith
          · obtain ⟨s_pre, s_suf, hs2_eq, hm_pre, hwork_j, hdur_j⟩ := hpre_jobs j (by omega) hjK
            have hpre_full : PlanMatchesPrefix ([step1] ++ s_pre) (fun _ => 0) p' := by
              rw [planMatchesPrefix_append, hfn1]; exact ⟨hm1, hm_pre⟩
            have hsteps_split : steps = ([step1] ++ s_pre) ++ s_suf := by
              rw [hsteps_eq, hs2_eq, List.append_assoc]
            rw [execPlan_eq_prefix_append_rr, hsteps_split,
              execPlanPrefix_append_of_matches _ _ (fun _ => 0) p' hpre_full,
              List.append_assoc]
            have hcomp_j : p' j ≤ totalWork (planToSchedule ([step1] ++ s_pre)) j := by
              rw [hagree j hjK, planToSchedule_append, totalWork_append]
              have h1 := hwork1 j
              linarith
            rw [completionTime_append_of_le (planToSchedule ([step1] ++ s_pre)) _ p' j (hp j) hcomp_j]
            have hle := completionTime_le_totalDuration (planToSchedule ([step1] ++ s_pre)) p' j hcomp_j
            have hdur : totalDuration (planToSchedule ([step1] ++ s_pre)) =
                step1.duration + totalDuration (planToSchedule s_pre) := by
              rw [planToSchedule_append, totalDuration_append]; simp
            have hsub : (activeScales R y').filter
                (fun ℓ => prefixSum y' 1 < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ prefixSum y' (j.1 + 1)) ⊆
                (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ ≤ prefixSum y' (j.1 + 1)) := by
              intro ℓ hℓ; simp only [Finset.mem_filter] at hℓ ⊢; exact ⟨hℓ.1, hℓ.2.2⟩
            have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ℓ => 2 * tau R y' ℓ)
              hsub (fun ℓ _ _ => by unfold tau; positivity)
            have hy0_le_Pj : y' ⟨0, by omega⟩ ≤ prefixSum y' (j.1 + 1) := by
              rw [← hpre1]; exact prefixSum_mono hy (by omega) (by omega)
            have h2 := pre_mismatch_time_le_two_mul hn hR hy u₁ u₂ hy0_le_Pj
            rw [hpre1] at hdur_j hsum_le
            linarith
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < K),
              completionTime (execPlan steps (fun _ => 0) p') p' j
            ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < K),
              2 * prefixSum y' (j.1 + 1) := Finset.sum_le_sum hper
          _ = 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < K),
              prefixSum y' (j.1 + 1) := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * optCost n p' :=
              mul_le_mul_of_nonneg_left (sum_prefixSum_lt_K_le_optCost hmono hp hKn hagree) (by norm_num)
      -- Now apply buildRegime2From_abort_or_match at k = 1
      rcases buildRegime2From_abort_or_match hn hR hy hmono hp probes (n - 1) 1 (by omega)
          w1 hw1_nn hw1_lt hw1_y with
        ⟨hm2, hp2, hpre2⟩ |
        ⟨K, T, hK_lo, hK_hi, hT_lo, hT_hi, hTK, hp2, hpre2, hdur2, hscales2⟩
      · -- Complete match! All n jobs satisfy j.1 < n.
        have hagree : ∀ j : Fin n, j.1 < n → p' j = y' j := fun j _ => by
          by_cases hj0 : j.1 = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this, hp0_eq]
          · exact hp2 j (by omega)
        have hfilt_univ : Finset.univ.filter (fun j : Fin n => j.1 < n) = Finset.univ := by
          ext j; simp [j.2]
        have hcost := hpre_K_sum n (by omega) le_rfl hagree (fun j hj1 _ => hpre2 j hj1)
        rw [hfilt_univ] at hcost
        change ∑ j : Fin n, completionTime (execPlan steps (fun _ => 0) p') p' j ≤ _
        linarith
      · -- Abort at (K, T)!
        have hagree : ∀ j : Fin n, j.1 < K → p' j = y' j := fun j hjK => by
          by_cases hj0 : j.1 = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this, hp0_eq]
          · exact hp2 j (by omega) hjK
        obtain ⟨hA_le, hT_le, hm_bound⟩ :=
          AOf_le_optCost_and_T_le (by omega) hy hp hK_lo hK_hi hT_lo hT_hi hTK hagree
        have hpre1 : prefixSum y' 1 = y' ⟨0, by omega⟩ := by
          rw [prefixSum_succ y' (by omega), prefixSum_zero, zero_add]
        have hy0_le_T : y' ⟨0, by omega⟩ ≤ T := by
          rw [← hpre1]; exact le_trans (prefixSum_mono hy hK_lo hK_hi) hT_lo
        have hT_pos : 0 < T := lt_of_lt_of_le hy0 hy0_le_T
        -- Pre-mismatch duration ≤ 2 * T
        have hdur_pre : totalDuration (execPlanPrefix steps (fun _ => 0) p') ≤ 2 * T := by
          rw [hsteps_eq, execPlanPrefix_append_of_matches [step1] steps2 (fun _ => 0) p' hm1,
            hfn1, totalDuration_append]
          have hdur1 : totalDuration (planToSchedule [step1]) = step1.duration := by simp
          have hsub : (activeScales R y').filter
              (fun ℓ => prefixSum y' 1 < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ ≤ T) ⊆
              (activeScales R y').filter (fun ℓ => (2 : ℝ) ^ ℓ ≤ T) := by
            intro ℓ hℓ; simp only [Finset.mem_filter] at hℓ ⊢; exact ⟨hℓ.1, hℓ.2.2⟩
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ℓ => 2 * tau R y' ℓ)
            hsub (fun ℓ _ _ => by unfold tau; positivity)
          have h2 := pre_mismatch_time_le_two_mul hn hR hy u₁ u₂ hy0_le_T
          change totalDuration (execPlanPrefix steps2 w1 p') ≤ _ at hdur2
          rw [hpre1] at hdur2 hsum_le
          linarith
        -- Split totalCompletionTime into j < K and j ≥ K
        have hcost_split :
            totalCompletionTime (execPlan steps (fun _ => 0) p') p' ≤
              4 * optCost n p' + 2 * (((mOf y' T : ℝ) + 1) * T) := by
          unfold totalCompletionTime
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < K)]
          have h1 := hpre_K_sum K hK_lo hK_hi hagree hpre2
          set pre := execPlanPrefix steps (fun _ => 0) p'
          set rem : Fin n → ℝ := fun i => max 0 (p' i - totalWork pre i)
          have hrem_nn : ∀ i, 0 ≤ rem i := fun i => le_max_left _ _
          have hrem_le : ∀ i, rem i ≤ p' i := fun i =>
            max_le (le_of_lt (hp i)) (by linarith [totalWork_nonneg pre i])
          have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < K),
              completionTime (execPlan steps (fun _ => 0) p') p' j ≤
              ((n - K : ℕ) : ℝ) * totalDuration pre + 2 * optCost n p' := by
            calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < K),
                  completionTime (execPlan steps (fun _ => 0) p') p' j
                ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < K),
                    (totalDuration pre + completionTime (roundRobinSchedule rem) rem j) :=
                  Finset.sum_le_sum fun j _ => completionTime_execPlan_le_pre_add_rr steps hp j
              _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < K), totalDuration pre +
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.1 < K),
                    completionTime (roundRobinSchedule rem) rem j :=
                  Finset.sum_add_distrib
              _ ≤ ((n - K : ℕ) : ℝ) * totalDuration pre +
                  ∑ j : Fin n, completionTime (roundRobinSchedule rem) rem j := by
                  have hcard : (Finset.univ.filter (fun j : Fin n => ¬ j.1 < K)).card = n - K := by
                    have hbij : (Finset.univ.filter (fun j : Fin n => ¬ j.1 < K)).card =
                        (Finset.Ico K n).card := by
                      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
                      · intro j hj; rw [Finset.mem_filter] at hj
                        exact Finset.mem_Ico.mpr ⟨by omega, j.2⟩
                      · intro a _ b _ h; exact Fin.ext h
                      · intro m hm; rw [Finset.mem_Ico] at hm
                        exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
                    rw [hbij, Nat.card_Ico]
                  rw [Finset.sum_const, hcard, nsmul_eq_mul]
                  exact add_le_add le_rfl
                    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun i _ _ => completionTime_nonneg _ _ i))
              _ ≤ ((n - K : ℕ) : ℝ) * totalDuration pre + 2 * optCost n rem := by
                  have hrr := totalCompletionTime_roundRobinSchedule_le hrem_nn
                  unfold totalCompletionTime at hrr
                  linarith
              _ ≤ ((n - K : ℕ) : ℝ) * totalDuration pre + 2 * optCost n p' := by
                  linarith [optCost_mono hrem_le]
          have hnm : ((n - K : ℕ) : ℝ) ≤ (mOf y' T : ℝ) + 1 := by exact_mod_cast hm_bound
          have h3 : ((n - K : ℕ) : ℝ) * totalDuration pre ≤ 2 * (((mOf y' T : ℝ) + 1) * T) := by
            calc ((n - K : ℕ) : ℝ) * totalDuration pre
                ≤ ((mOf y' T : ℝ) + 1) * totalDuration pre :=
                  mul_le_mul_of_nonneg_right hnm (totalDuration_nonneg pre)
              _ ≤ ((mOf y' T : ℝ) + 1) * (2 * T) :=
                  mul_le_mul_of_nonneg_left hdur_pre (by positivity)
              _ = 2 * (((mOf y' T : ℝ) + 1) * T) := by ring
          linarith
        -- Now bound (mOf y' T + 1) * T via ℓ₀ = ⌊log₂ T⌋
        set ℓ₀ : ℤ := ⌊Real.logb 2 T⌋
        have h2ℓ₀_le : (2 : ℝ) ^ ℓ₀ ≤ T := by
          have hfl : (ℓ₀ : ℝ) ≤ Real.logb 2 T := Int.floor_le _
          rw [Real.le_logb_iff_rpow_le (by norm_num) hT_pos] at hfl
          simpa [Real.rpow_intCast] using hfl
        have hT_lt_2 : T < 2 * (2 : ℝ) ^ ℓ₀ := by
          have hlt : Real.logb 2 T < (ℓ₀ : ℝ) + 1 := Int.lt_floor_add_one _
          rw [Real.logb_lt_iff_lt_rpow (by norm_num) hT_pos] at hlt
          have hpow : (2 : ℝ) ^ ((ℓ₀ : ℝ) + 1) = 2 * (2 : ℝ) ^ ℓ₀ := by
            rw [Real.rpow_add (by norm_num), Real.rpow_intCast, Real.rpow_one]; ring
          linarith
        have hmT_le : ((mOf y' T : ℝ) + 1) * T ≤
            (2 * ((n : ℝ) * t1) + 4 * (R : ℝ) * optCost n p') +
            ∑ i : Fin s, if E i probes then
              4 * (2 : ℝ) ^ i.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p') else 0 := by
          by_cases hbad0 : ℓ₀ ∈ badScales R y' p'
          · -- ℓ₀ is in B_list at some index i₀ : Fin s
            have hmem_L : ℓ₀ ∈ B_list := (Finset.mem_sort (· ≤ ·)).mpr hbad0
            obtain ⟨i₀_nat, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp hmem_L
            set i₀ : Fin s := ⟨i₀_nat, hi₀_lt⟩
            -- Pigeonhole: among {ℓ₀ - (r + 1) | r < i₀ + 1}, at least one is ∉ badScales
            have hex_nonbad : ∃ r : ℕ, r ≤ i₀.1 ∧ ℓ₀ - ((r : ℤ) + 1) ∉ badScales R y' p' := by
              by_contra hall
              push Not at hall
              set S_neg : Finset ℤ := (Finset.range (i₀.1 + 1)).image (fun r : ℕ => ℓ₀ - ((r : ℤ) + 1))
              have hS_sub : S_neg ⊆ (badScales R y' p').filter (fun ℓ => ℓ < ℓ₀) := by
                intro x hx
                simp only [S_neg, Finset.mem_image, Finset.mem_range] at hx
                rcases hx with ⟨r, hr, rfl⟩
                exact Finset.mem_filter.mpr ⟨hall r (by omega), by omega⟩
              have hS_card : S_neg.card = i₀.1 + 1 := by
                rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]
              have hfilt_card : ((badScales R y' p').filter (fun ℓ => ℓ < ℓ₀)).card ≤ i₀.1 := by
                have hsub_img : (badScales R y' p').filter (fun ℓ => ℓ < ℓ₀) ⊆
                    (Finset.range i₀.1).image (fun j => B_list[j]!) := by
                  intro x hx
                  simp only [Finset.mem_filter] at hx
                  have hxm : x ∈ B_list := (Finset.mem_sort (· ≤ ·)).mpr hx.1
                  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hxm
                  have hj_lt_i₀ : j < i₀.1 := by
                    by_contra hge
                    push Not at hge
                    rcases eq_or_lt_of_le hge with heq | hgt
                    · subst heq; linarith [hi₀_eq, hj_eq]
                    · have := hB_strictMono i₀ ⟨j, hj_lt⟩ hgt
                      dsimp [i₀] at this
                      linarith [hi₀_eq, hj_eq, hx.2]
                  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt_i₀, by
                    simp [hj_lt, hj_eq]⟩
                calc ((badScales R y' p').filter (fun ℓ => ℓ < ℓ₀)).card
                    ≤ ((Finset.range i₀.1).image (fun j => B_list[j]!)).card :=
                      Finset.card_le_card hsub_img
                  _ ≤ (Finset.range i₀.1).card := Finset.card_image_le
                  _ = i₀.1 := Finset.card_range i₀.1
              have hle := Finset.card_le_card hS_sub
              omega
            obtain ⟨r, hr_le, hℓ'_notbad⟩ := hex_nonbad
            set ℓ' : ℤ := ℓ₀ - ((r : ℤ) + 1)
            have h2ℓ'_le_T : (2 : ℝ) ^ ℓ' ≤ T :=
              le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega : ℓ' ≤ ℓ₀)) h2ℓ₀_le
            have hnb := nonbad_scale_bound hn hR hy hp hy0_le_t1 hT_hi hA_le hT_le h2ℓ'_le_T hℓ'_notbad
            have hT_le_4 : T ≤ 4 * (2 : ℝ) ^ i₀.1 * (2 : ℝ) ^ ℓ' := by
              have hpow1 : (2 : ℝ) ^ ℓ₀ = (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ ℓ' := by
                have heq : ℓ₀ = ((r + 1 : ℕ) : ℤ) + ℓ' := by dsimp [ℓ']; omega
                conv_lhs => rw [heq]
                rw [zpow_add₀ (by norm_num), zpow_natCast]
              have hpow2 : (2 : ℝ) ^ (r + 1) ≤ 2 * (2 : ℝ) ^ i₀.1 := by
                rw [pow_succ']
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hr_le) (by norm_num)
              have h2ℓ'_pos : 0 < (2 : ℝ) ^ ℓ' := zpow_pos (by norm_num) ℓ'
              nlinarith
            have hEi₀ : E i₀ probes := by
              intro j hj
              have hBj_lt : B_list[j] < ℓ₀ := by
                have := hB_strictMono j i₀ hj
                rw [← hi₀_eq]
                exact this
              have h2Bj_lt_T : (2 : ℝ) ^ (badIdx j).1 < T :=
                lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num) hBj_lt) h2ℓ₀_le
              have h2Bj_gt : prefixSum y' 1 < (2 : ℝ) ^ (badIdx j).1 := by
                rw [hpre1]; exact ((mem_activeScales (by omega) R hy).mp (badIdx j).2).1
              exact hscales2 (badIdx j) h2Bj_gt h2Bj_lt_T
            have hterm_le : ((mOf y' T : ℝ) + 1) * T ≤
                if E i₀ probes then
                  4 * (2 : ℝ) ^ i₀.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p') else 0 := by
              rw [if_pos hEi₀]
              calc ((mOf y' T : ℝ) + 1) * T
                  ≤ ((mOf y' T : ℝ) + 1) * (4 * (2 : ℝ) ^ i₀.1 * (2 : ℝ) ^ ℓ') :=
                    mul_le_mul_of_nonneg_left hT_le_4 (by positivity)
                _ = 4 * (2 : ℝ) ^ i₀.1 * (((mOf y' T : ℝ) + 1) * (2 : ℝ) ^ ℓ') := by ring
                _ ≤ 4 * (2 : ℝ) ^ i₀.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p') :=
                    mul_le_mul_of_nonneg_left hnb (by positivity)
            have hsingle : (if E i₀ probes then
                  4 * (2 : ℝ) ^ i₀.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p') else 0) ≤
                ∑ i : Fin s, if E i probes then
                  4 * (2 : ℝ) ^ i.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p') else 0 :=
              Finset.single_le_sum (f := fun i : Fin s =>
                if E i probes then 4 * (2 : ℝ) ^ i.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p') else 0)
                (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ i₀)
            linarith
          · -- ℓ₀ ∉ badScales
            have hnb := nonbad_scale_bound hn hR hy hp hy0_le_t1 hT_hi hA_le hT_le h2ℓ₀_le hbad0
            have h1 : ((mOf y' T : ℝ) + 1) * T ≤ 2 * (((mOf y' T : ℝ) + 1) * (2 : ℝ) ^ ℓ₀) := by
              have h2 : ((mOf y' T : ℝ) + 1) * T ≤ ((mOf y' T : ℝ) + 1) * (2 * (2 : ℝ) ^ ℓ₀) :=
                mul_le_mul_of_nonneg_left (le_of_lt hT_lt_2) (by positivity)
              linarith
            linarith
        linarith
    -- Now sum hpoint over all probes : ProbeSpace and bound each E_i via Fintype.card_piFinset
    have hprob_E : ∀ i : Fin s,
        ((Finset.univ.filter (fun probes : ProbeSpace => E i probes)).card : ℝ) ≤
          (1 / 4 : ℝ) ^ i.1 * (Fintype.card ProbeSpace : ℝ) := by
      intro i
      set Ti : Finset (activeScales R y') :=
        (Finset.univ.filter (fun j : Fin s => j.1 < i.1)).image badIdx
      have hTi_card : Ti.card = i.1 := by
        rw [Finset.card_image_of_injective _ hbadIdx_inj]
        have hbij : (Finset.univ.filter (fun j : Fin s => j.1 < i.1)).card =
            (Finset.range i.1).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm
            have hmi : m < i.1 := Finset.mem_range.mp hm
            exact ⟨⟨m, lt_trans hmi i.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi⟩, rfl⟩
        rw [hbij, Finset.card_range]
      let F : (ℓ : activeScales R y') →
          Finset ({j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
            {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))}) := fun ℓ =>
        if ℓ ∈ Ti then
          Finset.univ.filter (fun pr => tau R y' ℓ.1 < p' pr.1.1 ∧ tau R y' ℓ.1 < p' pr.2.1)
        else
          Finset.univ
      have hset_eq : Finset.univ.filter (fun probes : ProbeSpace => E i probes) =
          Fintype.piFinset F := by
        ext probes
        dsimp only [ProbeSpace] at probes ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · intro hE ℓ
          dsimp [F]
          split_ifs with hℓ
          · simp only [Ti, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
            rcases hℓ with ⟨j, hji, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE j hji⟩
          · exact Finset.mem_univ _
        · intro hpi j hji
          have hmem : badIdx j ∈ Ti :=
            Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, rfl⟩
          have h1 := hpi (badIdx j)
          dsimp [F] at h1
          rw [if_pos hmem] at h1
          exact (Finset.mem_filter.mp h1).2
      rw [hset_eq, Fintype.card_piFinset, Fintype.card_pi]
      push_cast
      have hfactor : ∀ ℓ : activeScales R y',
          ((F ℓ).card : ℝ) ≤
            (if ℓ ∈ Ti then (1 / 4 : ℝ) else 1) *
              (Fintype.card ({j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
                {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))}) : ℝ) := by
        intro ℓ
        dsimp [F]
        split_ifs with hℓ
        · simp only [Ti, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
          rcases hℓ with ⟨j, _, rfl⟩
          have hbad_j := hB_mem j
          have hm_lt : (mOf y' ((2 : ℝ) ^ (badIdx j).1) : ℝ) <
              2 * ((detectableSet R y' p' (badIdx j).1).card : ℝ) :=
            (Finset.mem_filter.mp hbad_j).2
          set S := SOf y' ((2 : ℝ) ^ (badIdx j).1)
          set good : Finset {v : Fin n // v ∈ S} :=
            Finset.univ.filter (fun v => tau R y' (badIdx j).1 < p' v.1)
          have hprod_eq : Finset.univ.filter (fun pr : {v : Fin n // v ∈ S} × {v : Fin n // v ∈ S} =>
              tau R y' (badIdx j).1 < p' pr.1.1 ∧ tau R y' (badIdx j).1 < p' pr.2.1) =
              good ×ˢ good := by
            ext pr; simp [good]
          rw [hprod_eq, Finset.card_product, Fintype.card_prod]
          have hcard_sub : Fintype.card {v : Fin n // v ∈ S} = mOf y' ((2 : ℝ) ^ (badIdx j).1) := by
            rw [Fintype.card_coe, card_SOf]
          have hgood_card : good.card = mOf y' ((2 : ℝ) ^ (badIdx j).1) -
              (detectableSet R y' p' (badIdx j).1).card := by
            have hbij : good.card = (S \ detectableSet R y' p' (badIdx j).1).card := by
              refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
              · intro v hv
                have hlt := (Finset.mem_filter.mp hv).2
                exact Finset.mem_sdiff.mpr ⟨v.2, fun h => by
                  have hle := (Finset.mem_filter.mp h).2; linarith⟩
              · intro a _ b _ h; exact Subtype.ext h
              · intro v hv
                simp only [Finset.mem_sdiff, detectableSet, Finset.mem_filter] at hv
                have hlt : tau R y' (badIdx j).1 < p' v := not_le.mp (fun h => hv.2 ⟨hv.1, h⟩)
                exact ⟨⟨v, hv.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
            rw [hbij]
            dsimp only [S, detectableSet]
            rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), card_SOf]
          have hD_le_m : (detectableSet R y' p' (badIdx j).1).card ≤
              mOf y' ((2 : ℝ) ^ (badIdx j).1) := by
            rw [← card_SOf]; exact Finset.card_le_card (Finset.filter_subset _ _)
          have hgood_le : (good.card : ℝ) ≤ (mOf y' ((2 : ℝ) ^ (badIdx j).1) : ℝ) / 2 := by
            rw [hgood_card, Nat.cast_sub hD_le_m]; linarith
          rw [hcard_sub]
          push_cast
          have hgnn : (0 : ℝ) ≤ (good.card : ℝ) := Nat.cast_nonneg _
          nlinarith
        · simp [Finset.card_univ]
      calc ∏ ℓ : activeScales R y', ((F ℓ).card : ℝ)
          ≤ ∏ ℓ : activeScales R y',
              ((if ℓ ∈ Ti then (1 / 4 : ℝ) else 1) *
                (Fintype.card ({j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
                  {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))}) : ℝ)) := by
            gcongr with ℓ _
            exact hfactor ℓ
        _ = (∏ ℓ : activeScales R y', if ℓ ∈ Ti then (1 / 4 : ℝ) else 1) *
            ∏ ℓ : activeScales R y',
              (Fintype.card ({j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
                {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))}) : ℝ) :=
            Finset.prod_mul_distrib
        _ = (1 / 4 : ℝ) ^ i.1 *
            ∏ ℓ : activeScales R y',
              (Fintype.card ({j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
                {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))}) : ℝ) := by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            have : (Finset.univ.filter (fun ℓ : activeScales R y' => ℓ ∈ Ti)).card = i.1 := by
              rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hTi_card]
            rw [this]
    -- Sum hpoint over all probes
    calc ∑ probes : ProbeSpace,
          totalCompletionTime
            (execPlan (dyadicPlan hn R hR y' hy0 u₁ u₂ probes) (fun _ => 0) p') p'
        ≤ ∑ probes : ProbeSpace,
            (4 * optCost n p' +
              2 * ((2 * ((n : ℝ) * t1) + 4 * (R : ℝ) * optCost n p') +
                ∑ i : Fin s, if E i probes then
                  4 * (2 : ℝ) ^ i.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p') else 0)) :=
          Finset.sum_le_sum fun probes _ => hpoint probes
      _ = (Fintype.card ProbeSpace : ℝ) *
            (4 * optCost n p' + 4 * ((n : ℝ) * t1) + 8 * (R : ℝ) * optCost n p') +
          2 * ∑ i : Fin s,
            ((Finset.univ.filter (fun probes : ProbeSpace => E i probes)).card : ℝ) *
              (4 * (2 : ℝ) ^ i.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p')) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          have hcomm : ∑ probes : ProbeSpace,
              ∑ i : Fin s,
                (if E i probes then
                  4 * (2 : ℝ) ^ i.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p') else 0) =
              ∑ i : Fin s,
                ((Finset.univ.filter (fun probes : ProbeSpace => E i probes)).card : ℝ) *
                  (4 * (2 : ℝ) ^ i.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p')) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hcomm]
          ring
      _ ≤ (Fintype.card ProbeSpace : ℝ) *
            (4 * optCost n p' + 4 * ((n : ℝ) * t1) + 8 * (R : ℝ) * optCost n p') +
          2 * ∑ i : Fin s,
            ((1 / 4 : ℝ) ^ i.1 * (Fintype.card ProbeSpace : ℝ)) *
              (4 * (2 : ℝ) ^ i.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p')) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
            (by norm_num))
          exact mul_le_mul_of_nonneg_right (hprob_E i) (by positivity)
      _ = (Fintype.card ProbeSpace : ℝ) *
            (4 * optCost n p' + 4 * ((n : ℝ) * t1) + 8 * (R : ℝ) * optCost n p') +
          (Fintype.card ProbeSpace : ℝ) * (8 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p')) *
            ∑ i : Fin s, (1 / 2 : ℝ) ^ i.1 := by
          have hterm : ∀ i : Fin s,
              ((1 / 4 : ℝ) ^ i.1 * (Fintype.card ProbeSpace : ℝ)) *
                (4 * (2 : ℝ) ^ i.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p')) =
              (Fintype.card ProbeSpace : ℝ) * (4 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p')) *
                (1 / 2 : ℝ) ^ i.1 := by
            intro i
            have hpow : (1 / 4 : ℝ) ^ i.1 * (2 : ℝ) ^ i.1 = (1 / 2 : ℝ) ^ i.1 := by
              rw [← mul_pow]; norm_num
            calc ((1 / 4 : ℝ) ^ i.1 * (Fintype.card ProbeSpace : ℝ)) *
                  (4 * (2 : ℝ) ^ i.1 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p'))
                = (Fintype.card ProbeSpace : ℝ) * (4 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p')) *
                  ((1 / 4 : ℝ) ^ i.1 * (2 : ℝ) ^ i.1) := by ring
              _ = _ := by rw [hpow]
          simp_rw [hterm]
          rw [← Finset.mul_sum]
          ring
      _ ≤ (Fintype.card ProbeSpace : ℝ) *
            (4 * optCost n p' + 4 * ((n : ℝ) * t1) + 8 * (R : ℝ) * optCost n p') +
          (Fintype.card ProbeSpace : ℝ) * (8 * ((n : ℝ) * t1 + 2 * (R : ℝ) * optCost n p')) * 2 := by
          gcongr
          exact sum_half_pow_le_two s
      _ = (Fintype.card ProbeSpace : ℝ) *
            (4 * optCost n p' + 20 * ((n : ℝ) * t1) + 40 * (R : ℝ) * optCost n p') := by ring
  · -- Case 1: step1 mismatches! Every probe gives cost ≤ n * t1 + 2 * optCost n p'.
    have hchk1 : ∀ s ∈ ([step1] : List (PlanStep n)), ∀ k, s.checkJob = some k → 0 < s.rate k := by
      intro s hs k hck
      simp only [List.mem_singleton] at hs; subst hs
      have hck0 : step1.checkJob = some ⟨0, by omega⟩ := by
        dsimp [step1, regime1Step]; split_ifs <;> rfl
      rw [hck0] at hck
      have hk0 : k = ⟨0, by omega⟩ := Option.some.inj hck.symm
      subst hk0
      dsimp [step1, regime1Step]
      split_ifs with hsmall
      · simp [unitJobStep]
      · set α₀ : ℝ := 1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))
        have hR16 : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
        have hn16 : (16 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
          have : 16 ≤ n - 1 := by omega
          exact_mod_cast this
        have h2α_lt : 2 * α₀ < 1 := by
          dsimp [α₀]; rw [mul_one_div, div_lt_one (by nlinarith)]; nlinarith
        have hα_nn : 0 ≤ α₀ := by dsimp [α₀]; positivity
        dsimp only; simp only [↓reduceIte]; split_ifs <;> linarith
    have hdur1 : totalDuration (execPlanPrefix [step1] (fun _ => 0) p') = t1 := by
      set A := Finset.univ.filter (fun j : Fin n => 0 < step1.rate j)
      have hnotbad : ¬ ∃ j ∈ A, p' j ≤ 0 := by
        rintro ⟨j, _, hle⟩; linarith [hp j]
      set t := if hA : A.Nonempty then min step1.duration (A.inf' hA (fun j => p' j / step1.rate j))
        else step1.duration
      have ht_eq : t = t1 := rfl
      rw [execPlanPrefix]; dsimp only
      simp only [show (Finset.univ.filter fun j : Fin n => 0 < step1.rate j) = A from rfl,
        hnotbad, ↓reduceDIte, sub_zero]
      have hite : ∀ (P : Prop) [Decidable P] (a b : Schedule n),
          totalDuration a = t1 → totalDuration b = t1 →
          totalDuration (if P then a else b) = t1 := by
        intro P _ a b ha hb; split_ifs <;> assumption
      exact hite _ _ _ (by simp; rfl) (by simp [execPlanPrefix]; rfl)
    have hpt1 : ∀ probes : ProbeSpace,
        totalCompletionTime
          (execPlan (dyadicPlan hn R hR y' hy0 u₁ u₂ probes) (fun _ => 0) p') p' ≤
          (n : ℝ) * t1 + 2 * optCost n p' := by
      intro probes
      set steps := dyadicPlan hn R hR y' hy0 u₁ u₂ probes
      have hpre_eq : execPlanPrefix steps (fun _ => 0) p' = execPlanPrefix [step1] (fun _ => 0) p' :=
        execPlanPrefix_append_of_not_matches [step1] _ (fun _ => 0) p' hchk1 hm1
      set pre := execPlanPrefix steps (fun _ => 0) p'
      set rem : Fin n → ℝ := fun i => max 0 (p' i - totalWork pre i)
      have hrem_nn : ∀ i, 0 ≤ rem i := fun i => le_max_left _ _
      have hrem_le : ∀ i, rem i ≤ p' i := fun i =>
        max_le (le_of_lt (hp i)) (by linarith [totalWork_nonneg pre i])
      unfold totalCompletionTime
      calc ∑ j : Fin n, completionTime (execPlan steps (fun _ => 0) p') p' j
          ≤ ∑ j : Fin n, (totalDuration pre + completionTime (roundRobinSchedule rem) rem j) :=
            Finset.sum_le_sum fun j _ => completionTime_execPlan_le_pre_add_rr steps hp j
        _ = (n : ℝ) * totalDuration pre +
            totalCompletionTime (roundRobinSchedule rem) rem := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; rfl
        _ ≤ (n : ℝ) * t1 + 2 * optCost n rem := by
            rw [show totalDuration pre = t1 by rw [show pre = execPlanPrefix [step1] (fun _ => 0) p' from hpre_eq, hdur1]]
            linarith [totalCompletionTime_roundRobinSchedule_le hrem_nn]
        _ ≤ (n : ℝ) * t1 + 2 * optCost n p' := by linarith [optCost_mono hrem_le]
    calc ∑ probes : ProbeSpace,
          totalCompletionTime
            (execPlan (dyadicPlan hn R hR y' hy0 u₁ u₂ probes) (fun _ => 0) p') p'
        ≤ ∑ _probes : ProbeSpace, ((n : ℝ) * t1 + 2 * optCost n p') :=
          Finset.sum_le_sum fun probes _ => hpt1 probes
      _ = (Fintype.card ProbeSpace : ℝ) * ((n : ℝ) * t1 + 2 * optCost n p') := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card ProbeSpace : ℝ) *
            (4 * optCost n p' + 20 * ((n : ℝ) * t1) + 40 * (R : ℝ) * optCost n p') := by
          have h1 : 0 ≤ (n : ℝ) * t1 := by positivity
          have h2 : 0 ≤ (R : ℝ) * optCost n p' := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) hcard_nn

/-- Main Robustness Theorem: for every `R ≥ 16`, `n : ℕ`, positive predictions `y`, and
    positive true job sizes `p`, the two-regime dyadic random-probing scheduler has
    expected total completion time at most `100 * R * optCost n p`. -/
theorem dyadicProbeScheduler_robustness (R : ℕ) (hR : 16 ≤ R) (n : ℕ)
    (y p : Fin n → ℝ) (hy : ∀ j, 0 < y j) (hp : ∀ j, 0 < p j) :
    expectedCost (dyadicProbeScheduler R hR) n y p ≤ 100 * (R : ℝ) * optCost n p := by
  have hopt_nn : 0 ≤ optCost n p := optCost_nonneg (fun j => le_of_lt (hp j))
  have hR16 : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  by_cases hn : n ≤ 1
  · unfold expectedCost
    have : Nonempty ((dyadicProbeScheduler R hR).Ω n y) :=
      (dyadicProbeScheduler R hR).nonemptyΩ n y
    have hcard_pos : (0 : ℝ) < (Fintype.card ((dyadicProbeScheduler R hR).Ω n y) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hcard_pos]
    calc ∑ ω : (dyadicProbeScheduler R hR).Ω n y,
            totalCompletionTime ((dyadicProbeScheduler R hR).run n y ω p) p
        ≤ ∑ _ω : (dyadicProbeScheduler R hR).Ω n y, (2 * optCost n p) := by
          refine Finset.sum_le_sum fun ω _ => ?_
          dsimp only [dyadicProbeScheduler, dyadicRun]
          simp only [hn, ↓reduceDIte]
          exact totalCompletionTime_roundRobinSchedule_le (fun j => le_of_lt (hp j))
      _ = (Fintype.card ((dyadicProbeScheduler R hR).Ω n y) : ℝ) * (2 * optCost n p) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 100 * (R : ℝ) * optCost n p *
            (Fintype.card ((dyadicProbeScheduler R hR).Ω n y) : ℝ) := by
          have h2 : 2 * optCost n p ≤ 100 * (R : ℝ) * optCost n p := by nlinarith
          nlinarith
  · have hn2 : 2 ≤ n := by omega
    set σ := Tuple.sort y
    set y' := y ∘ σ
    set p' := p ∘ σ
    have hy' : ∀ j, 0 < y' j := fun j => hy (σ j)
    have hp' : ∀ j, 0 < p' j := fun j => hp (σ j)
    have hmono : Monotone y' := Tuple.monotone_sort y
    have hy0 : 0 < y' ⟨0, by omega⟩ := hy' ⟨0, by omega⟩
    set ProbeSpace := (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))}
    have hω_eq : DyadicOmega R n y = ((Fin (n - 1) × Fin (n - 1)) × ProbeSpace) := by
      unfold DyadicOmega; simp [hn, y', σ, ProbeSpace]
    have hopt_eq : optCost n p' = optCost n p := optCost_perm p σ
    -- Rewrite expectedCost via the equivalence DyadicOmega R n y ≃ (Fin (n-1) × Fin (n-1)) × ProbeSpace
    let e : DyadicOmega R n y ≃ (Fin (n - 1) × Fin (n - 1)) × ProbeSpace := Equiv.cast hω_eq
    have hrun_eq : ∀ ω : DyadicOmega R n y,
        totalCompletionTime ((dyadicProbeScheduler R hR).run n y ω p) p =
        totalCompletionTime
          (execPlan (dyadicPlan hn2 R hR y' hy0 (e ω).1.1 (e ω).1.2 (e ω).2) (fun _ => 0) p') p' := by
      intro ω
      have hy0' : 0 < (y ∘ Tuple.sort y) ⟨0, by omega⟩ := hy0
      dsimp only [dyadicProbeScheduler, dyadicRun]
      simp only [hn, hy0', ↓reduceDIte]
      rw [totalCompletionTime_reindex]
      rfl
    unfold expectedCost
    have hne : Nonempty ((dyadicProbeScheduler R hR).Ω n y) :=
      (dyadicProbeScheduler R hR).nonemptyΩ n y
    have hcard_pos : (0 : ℝ) < (Fintype.card ((dyadicProbeScheduler R hR).Ω n y) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hcard_pos]
    have hcard_e : Fintype.card ((dyadicProbeScheduler R hR).Ω n y) =
        (n - 1) * (n - 1) * Fintype.card ProbeSpace := by
      change Fintype.card (DyadicOmega R n y) = _
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    have hsum_e : ∑ ω : (dyadicProbeScheduler R hR).Ω n y,
          totalCompletionTime ((dyadicProbeScheduler R hR).run n y ω p) p =
        ∑ u : Fin (n - 1) × Fin (n - 1), ∑ probes : ProbeSpace,
          totalCompletionTime
            (execPlan (dyadicPlan hn2 R hR y' hy0 u.1 u.2 probes) (fun _ => 0) p') p' := by
      change ∑ ω : DyadicOmega R n y,
          totalCompletionTime ((dyadicProbeScheduler R hR).run n y ω p) p = _
      simp_rw [hrun_eq]
      rw [Fintype.sum_equiv e _ (fun x => totalCompletionTime
        (execPlan (dyadicPlan hn2 R hR y' hy0 x.1.1 x.1.2 x.2) (fun _ => 0) p') p') (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
    rw [hsum_e, hcard_e]
    have havg1 := avg_mul_regime1ActualDur_le hn2 R hR y' hy0 hp'
    have havg1_sum : ∑ u : Fin (n - 1) × Fin (n - 1),
        (n : ℝ) * regime1ActualDur hn2 R hR y' hy0 u.1 u.2 p' ≤
        (5 / 2 : ℝ) * (R : ℝ) * optCost n p' * ((n - 1 : ℕ) : ℝ) ^ 2 := by
      have hcard_u : (Fintype.card (Fin (n - 1) × Fin (n - 1)) : ℝ) = ((n - 1 : ℕ) : ℝ) ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      have hcard_u_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) ^ 2 := by
        have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        positivity
      rw [hcard_u, div_le_iff₀ hcard_u_pos] at havg1
      exact havg1
    have hcardP_nn : (0 : ℝ) ≤ (Fintype.card ProbeSpace : ℝ) := Nat.cast_nonneg _
    have hopt'_nn : 0 ≤ optCost n p' := optCost_nonneg (fun j => le_of_lt (hp' j))
    calc ∑ u : Fin (n - 1) × Fin (n - 1), ∑ probes : ProbeSpace,
            totalCompletionTime
              (execPlan (dyadicPlan hn2 R hR y' hy0 u.1 u.2 probes) (fun _ => 0) p') p'
        ≤ ∑ u : Fin (n - 1) × Fin (n - 1),
            (Fintype.card ProbeSpace : ℝ) *
              (4 * optCost n p' +
                20 * ((n : ℝ) * regime1ActualDur hn2 R hR y' hy0 u.1 u.2 p') +
                40 * (R : ℝ) * optCost n p') :=
          Finset.sum_le_sum fun u _ => dyadicPlan_avg_probes_le hn2 hR hy' hmono hp' u.1 u.2
      _ = (Fintype.card ProbeSpace : ℝ) *
            (((n - 1 : ℕ) : ℝ) ^ 2 * (4 * optCost n p' + 40 * (R : ℝ) * optCost n p') +
              20 * ∑ u : Fin (n - 1) × Fin (n - 1),
                (n : ℝ) * regime1ActualDur hn2 R hR y' hy0 u.1 u.2 p') := by
          rw [← Finset.mul_sum]
          congr 1
          have h1 : ∀ u : Fin (n - 1) × Fin (n - 1),
              4 * optCost n p' +
                20 * ((n : ℝ) * regime1ActualDur hn2 R hR y' hy0 u.1 u.2 p') +
                40 * (R : ℝ) * optCost n p' =
              (4 * optCost n p' + 40 * (R : ℝ) * optCost n p') +
                20 * ((n : ℝ) * regime1ActualDur hn2 R hR y' hy0 u.1 u.2 p') := fun _ => by ring
          simp_rw [h1]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          push_cast
          ring
      _ ≤ (Fintype.card ProbeSpace : ℝ) *
            (((n - 1 : ℕ) : ℝ) ^ 2 * (4 * optCost n p' + 40 * (R : ℝ) * optCost n p') +
              20 * ((5 / 2 : ℝ) * (R : ℝ) * optCost n p' * ((n - 1 : ℕ) : ℝ) ^ 2)) := by
          gcongr
      _ = (4 + 90 * (R : ℝ)) * optCost n p' *
            (((n - 1 : ℕ) : ℝ) ^ 2 * (Fintype.card ProbeSpace : ℝ)) := by ring
      _ ≤ 100 * (R : ℝ) * optCost n p *
            (((n - 1) * (n - 1) * Fintype.card ProbeSpace : ℕ) : ℝ) := by
          rw [hopt_eq]
          push_cast
          have hcoef : (4 + 90 * (R : ℝ)) * optCost n p ≤ 100 * (R : ℝ) * optCost n p := by
            nlinarith
          have hfac : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 * (Fintype.card ProbeSpace : ℝ) := by
            positivity
          have hsq : (((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) * (Fintype.card ProbeSpace : ℝ)) =
              ((n - 1 : ℕ) : ℝ) ^ 2 * (Fintype.card ProbeSpace : ℝ) := by ring
          rw [hsq]
          exact mul_le_mul_of_nonneg_right hcoef hfac

end

end CubeRootScheduling.Upper
