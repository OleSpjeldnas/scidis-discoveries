import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Computability.Halting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# Core dynamical interface for the three-step predictive control proof

This module formalizes §1 of `bridge.md`: given a continuous nonnegatively homogeneous
function `φ : (Fin 3 → ℝ) → ℝ` satisfying the peak, active, monotonicity, equality,
and forward-simulation axioms with respect to a planar system `(U, D)`, the induced map
`T(x, y, z) = (y, z, φ(x, y, z))` is Lyapunov stable and satisfies:

  `IsGAS T ↔ ¬ ∃ a, ∀ n, D (U^[n] a)`.

Both the Lyapunov bound (via a finite backward induction) and the reverse survivor
construction (via Cantor's intersection theorem on compact invariant sets, without
diagonalization or bi-infinite sequences) are proved directly.
-/

namespace ScalarMpc

/-- State space `ℝ³`, equipped with Mathlib's sup norm `‖v‖ = max_i |v i|`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Squared Euclidean norm on `ℝ³`. -/
def euclNormSq (v : Vec3) : ℝ :=
  (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2

/-- Euclidean norm `‖v‖₂` on `ℝ³`. -/
noncomputable def euclNorm (v : Vec3) : ℝ :=
  Real.sqrt (euclNormSq v)

/-- The invariant linear functional `w(x, y, z) = x - y - z`. -/
def w (v : Vec3) : ℝ :=
  v 0 - v 1 - v 2

/-- The shift-and-feedback map `T(x, y, z) = (y, z, φ(x, y, z))`. -/
def step (φ : Vec3 → ℝ) (v : Vec3) : Vec3 :=
  ![v 1, v 2, φ v]

/-- Three-step map `R = T³`. -/
def R (φ : Vec3 → ℝ) : Vec3 → Vec3 :=
  (step φ)^[3]

/-- Global asymptotic stability matching `problem.md` (Euclidean norm, both conditions). -/
def IsGAS (T : Vec3 → Vec3) : Prop :=
  (∀ x : Vec3, Filter.Tendsto (fun k => T^[k] x) Filter.atTop (nhds 0)) ∧
  (∀ ε > 0, ∃ δ > 0, ∀ x : Vec3, euclNorm x < δ → ∀ k : ℕ, euclNorm (T^[k] x) < ε)

/-- Compact cube `Q = [-3λ, 1]³`. -/
def Q (lam : ℝ) : Set Vec3 :=
  {v | ∀ i : Fin 3, -3 * lam ≤ v i ∧ v i ≤ 1}

section Norms

lemma euclNormSq_nonneg (v : Vec3) : 0 ≤ euclNormSq v := by
  unfold euclNormSq
  positivity

lemma euclNorm_nonneg (v : Vec3) : 0 ≤ euclNorm v :=
  Real.sqrt_nonneg _

lemma norm_le_euclNorm (v : Vec3) : ‖v‖ ≤ euclNorm v := by
  have h : ∀ i : Fin 3, ‖v i‖ ≤ euclNorm v := by
    intro i
    rw [Real.norm_eq_abs, euclNorm, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    fin_cases i <;> simp [euclNormSq] <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  exact (pi_norm_le_iff_of_nonneg (euclNorm_nonneg v)).2 h

lemma euclNorm_le_two_norm (v : Vec3) : euclNorm v ≤ 2 * ‖v‖ := by
  have hnn : 0 ≤ 2 * ‖v‖ := by positivity
  rw [euclNorm, ← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have h0 : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
    have := norm_le_pi_norm v 0
    rw [Real.norm_eq_abs] at this
    nlinarith [sq_abs (v 0), abs_nonneg (v 0), norm_nonneg v]
  have h1 : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := by
    have := norm_le_pi_norm v 1
    rw [Real.norm_eq_abs] at this
    nlinarith [sq_abs (v 1), abs_nonneg (v 1), norm_nonneg v]
  have h2 : (v 2) ^ 2 ≤ ‖v‖ ^ 2 := by
    have := norm_le_pi_norm v 2
    rw [Real.norm_eq_abs] at this
    nlinarith [sq_abs (v 2), abs_nonneg (v 2), norm_nonneg v]
  unfold euclNormSq
  nlinarith [sq_nonneg ‖v‖]

lemma abs_w_le_three_norm (v : Vec3) : |w v| ≤ 3 * ‖v‖ := by
  have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
  have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
  have h2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2
  unfold w
  have ha : |v 0 - v 1 - v 2| ≤ |v 0| + |v 1| + |v 2| := by
    calc |v 0 - v 1 - v 2|
        ≤ |v 0 - v 1| + |v 2| := abs_sub _ _
      _ ≤ |v 0| + |v 1| + |v 2| := by linarith [abs_sub (v 0) (v 1)]
  linarith

lemma w_smul (c : ℝ) (v : Vec3) : w (c • v) = c * w v := by
  simp [w, Pi.smul_apply, smul_eq_mul]
  ring

lemma w_continuous : Continuous w := by
  unfold w
  continuity

lemma step_continuous {φ : Vec3 → ℝ} (hcont : Continuous φ) : Continuous (step φ) := by
  refine continuous_pi ?_
  intro i
  fin_cases i
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact hcont

lemma R_continuous {φ : Vec3 → ℝ} (hcont : Continuous φ) : Continuous (R φ) :=
  (step_continuous hcont).iterate 3

lemma step_smul {φ : Vec3 → ℝ} (hhom : ∀ t : ℝ, 0 ≤ t → ∀ v, φ (t • v) = t * φ v)
    {t : ℝ} (ht : 0 ≤ t) (v : Vec3) :
    step φ (t • v) = t • step φ v := by
  ext i
  fin_cases i <;> simp [step, hhom t ht v]

lemma step_iterate_smul {φ : Vec3 → ℝ} (hhom : ∀ t : ℝ, 0 ≤ t → ∀ v, φ (t • v) = t * φ v)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) (v : Vec3) :
    (step φ)^[k] (t • v) = t • (step φ)^[k] v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_smul hhom ht]

lemma R_smul {φ : Vec3 → ℝ} (hhom : ∀ t : ℝ, 0 ≤ t → ∀ v, φ (t • v) = t * φ v)
    {t : ℝ} (ht : 0 ≤ t) (v : Vec3) :
    R φ (t • v) = t • R φ v :=
  step_iterate_smul hhom ht 3 v

/-- Scalar trajectory `x_k = (T^k v₀)_0`. -/
def traj (φ : Vec3 → ℝ) (v₀ : Vec3) (k : ℕ) : ℝ :=
  ((step φ)^[k] v₀) 0

lemma step_iterate_coord1 (φ : Vec3 → ℝ) (v₀ : Vec3) (k : ℕ) :
    ((step φ)^[k] v₀) 1 = traj φ v₀ (k + 1) := by
  simp [traj, Function.iterate_succ_apply', step]

lemma step_iterate_coord2 (φ : Vec3 → ℝ) (v₀ : Vec3) (k : ℕ) :
    ((step φ)^[k] v₀) 2 = traj φ v₀ (k + 2) := by
  have h1 : ((step φ)^[k + 1] v₀) 1 = ((step φ)^[k] v₀) 2 := by
    simp [Function.iterate_succ_apply', step]
  rw [← h1, step_iterate_coord1]

lemma step_iterate_eq_traj (φ : Vec3 → ℝ) (v₀ : Vec3) (k : ℕ) :
    (step φ)^[k] v₀ = ![traj φ v₀ k, traj φ v₀ (k + 1), traj φ v₀ (k + 2)] := by
  ext i
  fin_cases i
  · rfl
  · exact step_iterate_coord1 φ v₀ k
  · exact step_iterate_coord2 φ v₀ k

lemma traj_add_three (φ : Vec3 → ℝ) (v₀ : Vec3) (k : ℕ) :
    traj φ v₀ (k + 3) = φ ((step φ)^[k] v₀) := by
  have h1 : ((step φ)^[k + 1] v₀) 2 = φ ((step φ)^[k] v₀) := by
    simp [Function.iterate_succ_apply', step]
  rw [← h1, step_iterate_coord2]

lemma traj_smul {φ : Vec3 → ℝ} (hhom : ∀ t : ℝ, 0 ≤ t → ∀ v, φ (t • v) = t * φ v)
    {t : ℝ} (ht : 0 ≤ t) (v₀ : Vec3) (k : ℕ) :
    traj φ (t • v₀) k = t * traj φ v₀ k := by
  simp [traj, step_iterate_smul hhom ht k v₀]

lemma R_step_iterate (φ : Vec3 → ℝ) (v₀ : Vec3) (k : ℕ) :
    R φ ((step φ)^[k] v₀) = (step φ)^[k + 3] v₀ := by
  unfold R
  rw [← Function.iterate_add_apply, Nat.add_comm]

lemma step_iterate_norm_le {φ : Vec3 → ℝ} {L : ℝ} (hL1 : 1 ≤ L)
    (hbound : ∀ v, ‖step φ v‖ ≤ L * ‖v‖) (k : ℕ) (v : Vec3) :
    ‖(step φ)^[k] v‖ ≤ L ^ k * ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc ‖step φ ((step φ)^[k] v)‖
        ≤ L * ‖(step φ)^[k] v‖ := hbound _
      _ ≤ L * (L ^ k * ‖v‖) := by
          exact mul_le_mul_of_nonneg_left ih (by linarith)
      _ = L ^ (k + 1) * ‖v‖ := by ring

end Norms

/-- Interface data bundling the hypotheses of `bridge.md` §1. -/
structure CoreSystem (α : Type*) where
  φ : Vec3 → ℝ
  η : ℝ
  lam : ℝ
  L : ℝ
  U : α → α
  D : α → Prop
  active : Vec3 → Prop
  dec : Vec3 → α
  enc : α → Vec3
  hη_pos : 0 < η
  hη_lt : η < 1 / 4
  hlam_pos : 0 < lam
  h6lam_lt : 6 * lam < η
  hL_ge : 1 ≤ L
  hcont : Continuous φ
  hhom : ∀ t : ℝ, 0 ≤ t → ∀ v, φ (t • v) = t * φ v
  hbound : ∀ v, ‖step φ v‖ ≤ L * ‖v‖
  hlower : ∀ v, -lam * (v 0 + v 1 + v 2) ≤ φ v
  hpeak : ∀ v ∈ Q lam, 1 ≤ φ v → 1 - η ≤ w v
  hactive : ∀ v ∈ Q lam, 1 - 2 * η ≤ φ v → active v
  hmono : ∀ v, active v → w (R φ v) ≤ w v
  heq : ∀ v, active v → w (R φ v) = w v → 0 < w v → D (dec v) ∧ dec (R φ v) = U (dec v)
  hfwd : ∀ a, D a → w (enc a) = 1 ∧ R φ (enc a) = enc (U a)

namespace CoreSystem

variable {α : Type*} (S : CoreSystem α)

/-- A survivor of the planar guarded system `(U, D)`. -/
def HasSurvivor : Prop :=
  ∃ a : α, ∀ n : ℕ, S.D (S.U^[n] a)

lemma h_pos : 0 < 1 - S.η := by linarith [S.hη_lt]

lemma neg_three_lam_gt_neg_one : -1 < -3 * S.lam := by
  linarith [S.h6lam_lt, S.hη_lt]

lemma neg_three_lam_le_one : -3 * S.lam ≤ 1 := by
  nlinarith [S.hlam_pos]

lemma traj_ge_neg_three_lam {v₀ : Vec3} {n : ℕ}
    (hle : ∀ i ≤ n, traj S.φ v₀ i ≤ 1) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    -3 * S.lam ≤ traj S.φ v₀ k := by
  have h1 : k = (k - 3) + 3 := by omega
  rw [h1, traj_add_three]
  have hlow := S.hlower ((step S.φ)^[k - 3] v₀)
  have c0 : ((step S.φ)^[k - 3] v₀) 0 ≤ 1 := hle (k - 3) (by omega)
  have c1 : ((step S.φ)^[k - 3] v₀) 1 ≤ 1 := by
    rw [step_iterate_coord1]; exact hle (k - 3 + 1) (by omega)
  have c2 : ((step S.φ)^[k - 3] v₀) 2 ≤ 1 := by
    rw [step_iterate_coord2]; exact hle (k - 3 + 2) (by omega)
  nlinarith [S.hlam_pos]

lemma step_mem_Q_of_traj_le_one {v₀ : Vec3} {n : ℕ}
    (hle : ∀ i ≤ n, traj S.φ v₀ i ≤ 1) {j : ℕ} (hj3 : 3 ≤ j) (hj2 : j + 2 ≤ n) :
    (step S.φ)^[j] v₀ ∈ Q S.lam := by
  intro i
  fin_cases i
  · change -3 * S.lam ≤ traj S.φ v₀ j ∧ traj S.φ v₀ j ≤ 1
    exact ⟨S.traj_ge_neg_three_lam hle hj3 (by omega), hle j (by omega)⟩
  · change -3 * S.lam ≤ ((step S.φ)^[j] v₀) 1 ∧ ((step S.φ)^[j] v₀) 1 ≤ 1
    rw [step_iterate_coord1]
    exact ⟨S.traj_ge_neg_three_lam hle (by omega) (by omega), hle (j + 1) (by omega)⟩
  · change -3 * S.lam ≤ ((step S.φ)^[j] v₀) 2 ∧ ((step S.φ)^[j] v₀) 2 ≤ 1
    rw [step_iterate_coord2]
    exact ⟨S.traj_ge_neg_three_lam hle (by omega) (by omega), hle (j + 2) (by omega)⟩

/-- Backward induction for normalized prefixes with `n ≥ 6`. -/
lemma w_backward_induction {v₀ : Vec3} {n : ℕ}
    (hle : ∀ i ≤ n, traj S.φ v₀ i ≤ 1)
    {i : ℕ} (hi3 : 3 ≤ i) (hi2 : i + 2 ≤ n)
    (hw : 1 - S.η ≤ w ((step S.φ)^[i] v₀)) :
    ∃ j : ℕ, 3 ≤ j ∧ j ≤ 5 ∧ j + 2 ≤ n ∧ 1 - S.η ≤ w ((step S.φ)^[j] v₀) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h5 : i ≤ 5
    · exact ⟨i, hi3, h5, hi2, hw⟩
    · have hi6 : 6 ≤ i := by omega
      have hx1 : -3 * S.lam ≤ traj S.φ v₀ (i + 1) :=
        S.traj_ge_neg_three_lam hle (by omega) (by omega)
      have hx2 : -3 * S.lam ≤ traj S.φ v₀ (i + 2) :=
        S.traj_ge_neg_three_lam hle (by omega) (by omega)
      have hxi : 1 - 2 * S.η ≤ traj S.φ v₀ i := by
        have hweq : w ((step S.φ)^[i] v₀) =
            traj S.φ v₀ i - traj S.φ v₀ (i + 1) - traj S.φ v₀ (i + 2) := by
          simp [w, step_iterate_eq_traj]
        linarith [S.h6lam_lt, S.hη_pos]
      have hφ : 1 - 2 * S.η ≤ S.φ ((step S.φ)^[i - 3] v₀) := by
        have hi_eq : i = (i - 3) + 3 := by omega
        rw [← traj_add_three S.φ v₀ (i - 3), ← hi_eq]
        exact hxi
      have hmemQ : (step S.φ)^[i - 3] v₀ ∈ Q S.lam :=
        S.step_mem_Q_of_traj_le_one hle (by omega) (by omega)
      have hact : S.active ((step S.φ)^[i - 3] v₀) := S.hactive _ hmemQ hφ
      have hmono := S.hmono _ hact
      have hR : R S.φ ((step S.φ)^[i - 3] v₀) = (step S.φ)^[i] v₀ := by
        rw [R_step_iterate]
        have : i - 3 + 3 = i := by omega
        rw [this]
      rw [hR] at hmono
      exact ih (i - 3) (by omega) (by omega) (by omega) (le_trans hw hmono)

/-- Prefix maximum bound: `|x_k| ≤ (3 / (1 - η)) * L^7 * ‖v₀‖` for every `k`. -/
theorem traj_abs_bound (v₀ : Vec3) (k : ℕ) :
    |traj S.φ v₀ k| ≤ (3 / (1 - S.η)) * S.L ^ 7 * ‖v₀‖ := by
  have hh : 0 < 1 - S.η := S.h_pos
  have hLpos : 0 < S.L := by linarith [S.hL_ge]
  have hcoef_ge_one : 1 ≤ 3 / (1 - S.η) := by
    rw [le_div_iff₀ hh]
    linarith [S.hη_pos, S.hη_lt]
  have hL7_ge : 1 ≤ S.L ^ 7 := one_le_pow₀ S.hL_ge
  by_cases hk5 : k ≤ 5
  · have htr : |traj S.φ v₀ k| ≤ S.L ^ k * ‖v₀‖ := by
      have h0 : |traj S.φ v₀ k| ≤ ‖(step S.φ)^[k] v₀‖ := by
        simpa [traj, Real.norm_eq_abs] using norm_le_pi_norm ((step S.φ)^[k] v₀) 0
      exact le_trans h0 (step_iterate_norm_le S.hL_ge S.hbound k v₀)
    have hpow : S.L ^ k ≤ S.L ^ 7 := pow_le_pow_right₀ S.hL_ge (by omega)
    calc |traj S.φ v₀ k|
        ≤ S.L ^ k * ‖v₀‖ := htr
      _ ≤ S.L ^ 7 * ‖v₀‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ (3 / (1 - S.η)) * S.L ^ 7 * ‖v₀‖ := by
          have : 0 ≤ S.L ^ 7 * ‖v₀‖ := by positivity
          calc S.L ^ 7 * ‖v₀‖ = 1 * (S.L ^ 7 * ‖v₀‖) := by ring
            _ ≤ (3 / (1 - S.η)) * (S.L ^ 7 * ‖v₀‖) := mul_le_mul_of_nonneg_right hcoef_ge_one this
            _ = (3 / (1 - S.η)) * S.L ^ 7 * ‖v₀‖ := by ring
  · -- `k ≥ 6`: take prefix `0 .. k`
    let s : Finset ℕ := Finset.range (k + 1)
    have hs_ne : s.Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
    obtain ⟨m, hm_mem, hm_max⟩ := s.exists_max_image (fun i => |traj S.φ v₀ i|) hs_ne
    let M : ℝ := |traj S.φ v₀ m|
    have hm_le : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm_mem)
    have hk_le_M : |traj S.φ v₀ k| ≤ M := hm_max k (Finset.mem_range.2 (by omega))
    have hM_nn : 0 ≤ M := abs_nonneg _
    by_cases hM0 : M = 0
    · have : |traj S.φ v₀ k| ≤ 0 := by linarith
      have hrhs : 0 ≤ (3 / (1 - S.η)) * S.L ^ 7 * ‖v₀‖ := by positivity
      linarith
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
      let v' : Vec3 := M⁻¹ • v₀
      have hv'_abs : ∀ i ≤ k, |traj S.φ v' i| ≤ 1 := by
        intro i hi
        rw [traj_smul S.hhom (inv_nonneg.2 hM_nn), abs_mul, abs_of_pos (inv_pos.2 hM_pos)]
        have hiM : |traj S.φ v₀ i| ≤ M := hm_max i (Finset.mem_range.2 (by omega))
        calc M⁻¹ * |traj S.φ v₀ i| ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hiM (inv_nonneg.2 hM_nn)
          _ = 1 := inv_mul_cancel₀ hM0
      have hv'_le : ∀ i ≤ k, traj S.φ v' i ≤ 1 := fun i hi => (abs_le.1 (hv'_abs i hi)).2
      have hM_bound : M ≤ (3 / (1 - S.η)) * S.L ^ 7 * ‖v₀‖ := by
        by_cases hm_lt6 : m < 6
        · have htr : M ≤ S.L ^ m * ‖v₀‖ := by
            have h0 : |traj S.φ v₀ m| ≤ ‖(step S.φ)^[m] v₀‖ := by
              simpa [traj, Real.norm_eq_abs] using norm_le_pi_norm ((step S.φ)^[m] v₀) 0
            exact le_trans h0 (step_iterate_norm_le S.hL_ge S.hbound m v₀)
          have hpow : S.L ^ m ≤ S.L ^ 7 := pow_le_pow_right₀ S.hL_ge (by omega)
          calc M ≤ S.L ^ m * ‖v₀‖ := htr
            _ ≤ S.L ^ 7 * ‖v₀‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
            _ ≤ (3 / (1 - S.η)) * S.L ^ 7 * ‖v₀‖ := by
                have : 0 ≤ S.L ^ 7 * ‖v₀‖ := by positivity
                calc S.L ^ 7 * ‖v₀‖ = 1 * (S.L ^ 7 * ‖v₀‖) := by ring
                  _ ≤ (3 / (1 - S.η)) * (S.L ^ 7 * ‖v₀‖) := mul_le_mul_of_nonneg_right hcoef_ge_one this
                  _ = (3 / (1 - S.η)) * S.L ^ 7 * ‖v₀‖ := by ring
        · have hm6 : 6 ≤ m := by omega
          have hm_abs_one : |traj S.φ v' m| = 1 := by
            rw [traj_smul S.hhom (inv_nonneg.2 hM_nn), abs_mul, abs_of_pos (inv_pos.2 hM_pos)]
            exact inv_mul_cancel₀ hM0
          have hm_ge : -3 * S.lam ≤ traj S.φ v' m :=
            S.traj_ge_neg_three_lam hv'_le (by omega) hm_le
          have hm_one : traj S.φ v' m = 1 := by
            rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.1 hm_abs_one with hpos | hneg
            · exact hpos
            · linarith [S.neg_three_lam_gt_neg_one]
          have hmemQ : (step S.φ)^[m - 3] v' ∈ Q S.lam :=
            S.step_mem_Q_of_traj_le_one hv'_le (by omega) (by omega)
          have hφ_one : 1 ≤ S.φ ((step S.φ)^[m - 3] v') := by
            have : m = (m - 3) + 3 := by omega
            rw [← traj_add_three S.φ v' (m - 3), ← this, hm_one]
          have hw_m3 : 1 - S.η ≤ w ((step S.φ)^[m - 3] v') := S.hpeak _ hmemQ hφ_one
          obtain ⟨j, hj3, hj5, hj2, hwj⟩ :=
            S.w_backward_induction hv'_le (by omega) (by omega) hw_m3
          have hw_bound : 1 - S.η ≤ 3 * ‖(step S.φ)^[j] v'‖ :=
            le_trans hwj (le_trans (le_abs_self _) (abs_w_le_three_norm _))
          have hnorm_j : ‖(step S.φ)^[j] v'‖ = M⁻¹ * ‖(step S.φ)^[j] v₀‖ := by
            rw [step_iterate_smul S.hhom (inv_nonneg.2 hM_nn), norm_smul,
              Real.norm_eq_abs, abs_of_pos (inv_pos.2 hM_pos)]
          rw [hnorm_j] at hw_bound
          have hj_le : ‖(step S.φ)^[j] v₀‖ ≤ S.L ^ 7 * ‖v₀‖ := by
            have h1 := step_iterate_norm_le S.hL_ge S.hbound j v₀
            have hpow : S.L ^ j ≤ S.L ^ 7 := pow_le_pow_right₀ S.hL_ge (by omega)
            exact le_trans h1 (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
          have h1 : (1 - S.η) * M ≤ 3 * ‖(step S.φ)^[j] v₀‖ := by
            have := mul_le_mul_of_nonneg_left hw_bound hM_nn
            have hcancel : M * (3 * (M⁻¹ * ‖(step S.φ)^[j] v₀‖)) = 3 * ‖(step S.φ)^[j] v₀‖ := by
              field_simp
            linarith
          have h2 : M ≤ (3 / (1 - S.η)) * ‖(step S.φ)^[j] v₀‖ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hh]
            linarith
          calc M ≤ (3 / (1 - S.η)) * ‖(step S.φ)^[j] v₀‖ := h2
            _ ≤ (3 / (1 - S.η)) * (S.L ^ 7 * ‖v₀‖) :=
                mul_le_mul_of_nonneg_left hj_le (by positivity)
            _ = (3 / (1 - S.η)) * S.L ^ 7 * ‖v₀‖ := by ring
      exact le_trans hk_le_M hM_bound

/-- Uniform sup-norm bound on all iterates. -/
theorem step_iterate_uniform_bound (v₀ : Vec3) (k : ℕ) :
    ‖(step S.φ)^[k] v₀‖ ≤ (3 / (1 - S.η)) * S.L ^ 7 * ‖v₀‖ := by
  refine (pi_norm_le_iff_of_nonneg ?_).2 ?_
  · have := S.h_pos; have := S.hL_ge; positivity
  · intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact S.traj_abs_bound v₀ k
    · change |((step S.φ)^[k] v₀) 1| ≤ _
      rw [step_iterate_coord1]
      exact S.traj_abs_bound v₀ (k + 1)
    · change |((step S.φ)^[k] v₀) 2| ≤ _
      rw [step_iterate_coord2]
      exact S.traj_abs_bound v₀ (k + 2)

/-- Lyapunov stability in the Euclidean norm (all `k ≥ 0`). -/
theorem lyapunov_stable :
    ∀ ε > 0, ∃ δ > 0, ∀ x : Vec3, euclNorm x < δ → ∀ k : ℕ, euclNorm ((step S.φ)^[k] x) < ε := by
  intro ε hε
  have hh : 0 < 1 - S.η := S.h_pos
  have hL : 0 < S.L ^ 7 := by have := S.hL_ge; positivity
  refine ⟨ε * (1 - S.η) / (6 * S.L ^ 7), by positivity, ?_⟩
  intro x hx k
  have h1 : euclNorm ((step S.φ)^[k] x) ≤ 2 * ‖(step S.φ)^[k] x‖ := euclNorm_le_two_norm _
  have h2 : ‖(step S.φ)^[k] x‖ ≤ (3 / (1 - S.η)) * S.L ^ 7 * ‖x‖ :=
    S.step_iterate_uniform_bound x k
  have h3 : ‖x‖ ≤ euclNorm x := norm_le_euclNorm x
  have hC : 0 < (6 * S.L ^ 7) / (1 - S.η) := by positivity
  calc euclNorm ((step S.φ)^[k] x)
      ≤ 2 * ‖(step S.φ)^[k] x‖ := h1
    _ ≤ 2 * ((3 / (1 - S.η)) * S.L ^ 7 * ‖x‖) := by linarith
    _ = ((6 * S.L ^ 7) / (1 - S.η)) * ‖x‖ := by ring
    _ ≤ ((6 * S.L ^ 7) / (1 - S.η)) * euclNorm x := by exact mul_le_mul_of_nonneg_left h3 hC.le
    _ < ((6 * S.L ^ 7) / (1 - S.η)) * (ε * (1 - S.η) / (6 * S.L ^ 7)) :=
        mul_lt_mul_of_pos_left hx hC
    _ = ε := by have := S.hL_ge; field_simp

/-- Forward direction: a survivor produces a non-decaying orbit, so GAS fails. -/
theorem not_isGAS_of_hasSurvivor (hsurv : S.HasSurvivor) : ¬ IsGAS (step S.φ) := by
  intro hgas
  obtain ⟨a, ha⟩ := hsurv
  have hRiter : ∀ n : ℕ, (R S.φ)^[n] (S.enc a) = S.enc (S.U^[n] a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, (S.hfwd _ (ha n)).2, Function.iterate_succ_apply']
  have hnorm_ge : ∀ n : ℕ, (1 / 3 : ℝ) ≤ ‖(step S.φ)^[3 * n] (S.enc a)‖ := by
    intro n
    have hpow : (step S.φ)^[3 * n] (S.enc a) = (R S.φ)^[n] (S.enc a) := by
      unfold R
      rw [← Function.iterate_mul]
    rw [hpow, hRiter n]
    have hw1 : w (S.enc (S.U^[n] a)) = 1 := (S.hfwd _ (ha n)).1
    have h3 := abs_w_le_three_norm (S.enc (S.U^[n] a))
    rw [hw1, abs_one] at h3
    linarith
  have htend := (hgas.1 (S.enc a)).norm
  have hev : ∀ᶠ k in Filter.atTop, ‖(step S.φ)^[k] (S.enc a)‖ < 1 / 3 := by
    have := Metric.tendsto_atTop.1 htend (1 / 3) (by norm_num)
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := this
    refine ⟨N, fun k hk => ?_⟩
    have := hN k hk
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hbad := hN (3 * N) (by omega)
  linarith [hnorm_ge N]

/-- Reverse direction: failure of GAS yields a survivor via compact invariant sets. -/
theorem hasSurvivor_of_not_isGAS (hngas : ¬ IsGAS (step S.φ)) : S.HasSurvivor := by
  have hnot_att : ¬ ∀ x : Vec3, Filter.Tendsto (fun k => (step S.φ)^[k] x) Filter.atTop (nhds 0) :=
    fun hatt => hngas ⟨hatt, S.lyapunov_stable⟩
  push Not at hnot_att
  obtain ⟨v₀, hnv₀⟩ := hnot_att
  -- Extract ε > 0 with arbitrarily late orbit points of sup-norm ≥ ε
  have hfreq : ∃ ε > 0, ∀ N : ℕ, ∃ k ≥ N, ε ≤ ‖(step S.φ)^[k] v₀‖ := by
    rw [Metric.tendsto_atTop] at hnv₀
    push Not at hnv₀
    obtain ⟨ε₀, hε₀, hN⟩ := hnv₀
    refine ⟨ε₀, hε₀, fun N => ?_⟩
    obtain ⟨k, hk, hdist⟩ := hN N
    refine ⟨k, hk, ?_⟩
    simpa [dist_zero_right] using hdist
  obtain ⟨ε, hε, hlate⟩ := hfreq
  let T := step S.φ
  have hTcont : Continuous T := step_continuous S.hcont
  -- Step 1: Closure of orbit is compact and forward invariant
  let C₀ : Set Vec3 := closure (Set.range (fun k => T^[k] v₀))
  have hC₀_bound : C₀ ⊆ Metric.closedBall (0 : Vec3) ((3 / (1 - S.η)) * S.L ^ 7 * ‖v₀‖) := by
    apply closure_minimal
    · rintro _ ⟨k, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact S.step_iterate_uniform_bound v₀ k
    · exact Metric.isClosed_closedBall
  have hC₀_compact : IsCompact C₀ :=
    (isCompact_closedBall (0 : Vec3) _).of_isClosed_subset isClosed_closure hC₀_bound
  have hC₀_inv : T '' C₀ ⊆ C₀ := by
    have hsub : T '' Set.range (fun k => T^[k] v₀) ⊆ Set.range (fun k => T^[k] v₀) := by
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k + 1, by simp [Function.iterate_succ_apply']⟩
    exact (image_closure_subset_closure_image hTcont).trans (closure_mono hsub)
  -- Decreasing compact sets `Sn n = T^[n] '' C₀`
  let Sn : ℕ → Set Vec3 := fun n => T^[n] '' C₀
  have hSn_compact : ∀ n, IsCompact (Sn n) := fun n => hC₀_compact.image (hTcont.iterate n)
  have hSn_closed : ∀ n, IsClosed (Sn n) := fun n => (hSn_compact n).isClosed
  have hSn_succ : ∀ n, Sn (n + 1) = T '' Sn n := by
    intro n
    simp [Sn, Function.iterate_succ_apply', Set.image_image]
  have hSn_anti : Antitone Sn := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    induction n with
    | zero => simpa [Sn] using hC₀_inv
    | succ n ih =>
      rw [hSn_succ (n + 1)]
      exact (Set.image_mono ih).trans_eq (hSn_succ n).symm
  let Ω : Set Vec3 := ⋂ n, Sn n
  have hΩ_compact : IsCompact Ω :=
    (hSn_compact 0).of_isClosed_subset (isClosed_iInter hSn_closed) (Set.iInter_subset Sn 0)
  -- Ω contains a point of norm ≥ ε
  have hΩ_big : ∃ p ∈ Ω, ε ≤ ‖p‖ := by
    let E : ℕ → Set Vec3 := fun n => Sn n ∩ {v | ε ≤ ‖v‖}
    have hE_closed : ∀ n, IsClosed (E n) := fun n =>
      (hSn_closed n).inter (isClosed_le continuous_const continuous_norm)
    have hE_compact : ∀ n, IsCompact (E n) := fun n =>
      (hSn_compact n).of_isClosed_subset (hE_closed n) Set.inter_subset_left
    have hE_anti : ∀ n, E (n + 1) ⊆ E n := fun n =>
      Set.inter_subset_inter_left _ (hSn_anti (Nat.le_succ n))
    have hE_ne : ∀ n, (E n).Nonempty := by
      intro n
      obtain ⟨k, hk, hknorm⟩ := hlate n
      refine ⟨T^[k] v₀, ?_, hknorm⟩
      refine ⟨T^[k - n] v₀, subset_closure ⟨k - n, rfl⟩, ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hk]
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      E hE_anti hE_ne (hE_compact 0) hE_closed
    exact ⟨p, Set.mem_iInter.2 fun n => (Set.mem_iInter.1 hp n).1, (Set.mem_iInter.1 hp 0).2⟩
  obtain ⟨p_big, hp_big_mem, hp_big_norm⟩ := hΩ_big
  -- Step 2: `T '' Ω = Ω`
  have hTΩ : T '' Ω = Ω := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [Set.mem_iInter]
      intro n
      cases n with
      | zero =>
        have hx0 : x ∈ C₀ := by simpa [Sn] using Set.mem_iInter.1 hx 0
        simpa [Sn] using hC₀_inv ⟨x, hx0, rfl⟩
      | succ n =>
        rw [hSn_succ n]
        exact ⟨x, Set.mem_iInter.1 hx n, rfl⟩
    · intro b hb
      let F : ℕ → Set Vec3 := fun n => Sn n ∩ T ⁻¹' {b}
      have hF_closed : ∀ n, IsClosed (F n) := fun n =>
        (hSn_closed n).inter (isClosed_singleton.preimage hTcont)
      have hF_compact : ∀ n, IsCompact (F n) := fun n =>
        (hSn_compact n).of_isClosed_subset (hF_closed n) Set.inter_subset_left
      have hF_anti : ∀ n, F (n + 1) ⊆ F n := fun n =>
        Set.inter_subset_inter_left _ (hSn_anti (Nat.le_succ n))
      have hF_ne : ∀ n, (F n).Nonempty := by
        intro n
        have hb' : b ∈ Sn (n + 1) := Set.mem_iInter.1 hb (n + 1)
        rw [hSn_succ n] at hb'
        obtain ⟨x, hx, hxb⟩ := hb'
        exact ⟨x, hx, hxb⟩
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        F hF_anti hF_ne (hF_compact 0) hF_closed
      exact ⟨x, Set.mem_iInter.2 fun n => (Set.mem_iInter.1 hx n).1, (Set.mem_iInter.1 hx 0).2⟩
  -- Normalize Ω by its maximum sup-norm μ ≥ ε > 0
  have hΩ_ne : Ω.Nonempty := ⟨p_big, hp_big_mem⟩
  obtain ⟨p_max, hp_max_mem, hp_max⟩ := hΩ_compact.exists_isMaxOn hΩ_ne continuous_norm.continuousOn
  let μ : ℝ := ‖p_max‖
  have hμ_ge : ε ≤ μ := hp_big_norm.trans (hp_max hp_big_mem)
  have hμ_pos : 0 < μ := lt_of_lt_of_le hε hμ_ge
  let V : Set Vec3 := (fun x => μ⁻¹ • x) '' Ω
  have hV_compact : IsCompact V := hΩ_compact.image (continuous_id.const_smul μ⁻¹)
  have hV_norm_le : ∀ v ∈ V, ‖v‖ ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hμ_pos)]
    calc μ⁻¹ * ‖x‖ ≤ μ⁻¹ * μ := mul_le_mul_of_nonneg_left (hp_max hx) (inv_nonneg.2 hμ_pos.le)
      _ = 1 := inv_mul_cancel₀ hμ_pos.ne'
  have hV_max_mem : μ⁻¹ • p_max ∈ V := ⟨p_max, hp_max_mem, rfl⟩
  have hV_max_norm : ‖μ⁻¹ • p_max‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hμ_pos)]
    exact inv_mul_cancel₀ hμ_pos.ne'
  have hTV : T '' V = V := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      dsimp only
      change step S.φ (μ⁻¹ • x) ∈ V
      rw [step_smul S.hhom (inv_nonneg.2 hμ_pos.le)]
      have hTx : T x ∈ Ω := hTΩ ▸ ⟨x, hx, rfl⟩
      exact ⟨T x, hTx, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [← hTΩ] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨μ⁻¹ • x, ⟨x, hx, rfl⟩, ?_⟩
      exact step_smul S.hhom (inv_nonneg.2 hμ_pos.le) x
  have hRV : R S.φ '' V = V := by
    have hT_pre : ∀ n : ℕ, T^[n] '' V = V := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hcomp : T^[n + 1] '' V = T '' (T^[n] '' V) := by
          ext y
          simp [Function.iterate_succ_apply', Set.mem_image]
        rw [hcomp, ih, hTV]
    exact hT_pre 3
  -- Helper: every coordinate of v ∈ V is φ of some preimage in V
  have hcoord_eq_phi : ∀ v ∈ V, ∀ i : Fin 3, ∃ u ∈ V, v i = S.φ u := by
    intro v hv i
    fin_cases i
    · have hv' : v ∈ R S.φ '' V := hRV.symm ▸ hv
      obtain ⟨u, hu, hRu⟩ := hv'
      refine ⟨u, hu, ?_⟩
      have := congrFun hRu 0
      change (R S.φ u) 0 = v 0 at this
      have h0 : (R S.φ u) 0 = S.φ u := by
        simpa [R, traj] using traj_add_three S.φ u 0
      exact this.symm.trans h0
    · have hv' : v ∈ T^[2] '' V := by
        have h2 : T^[2] '' V = V := by
          have : T^[2] '' V = T '' (T '' V) := by
            ext y
            simp [Function.iterate_succ_apply', Set.mem_image]
          rw [this, hTV, hTV]
        exact h2.symm ▸ hv
      obtain ⟨u, hu, hTu⟩ := hv'
      refine ⟨u, hu, ?_⟩
      have := congrFun hTu.symm 1
      simpa [T, step, Function.iterate_succ_apply'] using this
    · have hv' : v ∈ T '' V := hTV.symm ▸ hv
      obtain ⟨u, hu, hTu⟩ := hv'
      refine ⟨u, hu, ?_⟩
      have := congrFun hTu.symm 2
      simpa [T, step] using this
  -- Step 3: `V ⊆ Q lam`
  have hVQ : V ⊆ Q S.lam := by
    intro v hv i
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu, hui⟩ := hcoord_eq_phi v hv i
      rw [hui]
      have hlow := S.hlower u
      have c0 : u 0 ≤ 1 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm u 0).trans (hV_norm_le u hu))
      have c1 : u 1 ≤ 1 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm u 1).trans (hV_norm_le u hu))
      have c2 : u 2 ≤ 1 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm u 2).trans (hV_norm_le u hu))
      nlinarith [S.hlam_pos]
    · exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm v i).trans (hV_norm_le v hv))
  -- Maximize w on V: max value c ≥ 1 - η
  have hV_ne : V.Nonempty := ⟨μ⁻¹ • p_max, hV_max_mem⟩
  obtain ⟨v_wmax, hv_wmax_mem, hv_wmax⟩ := hV_compact.exists_isMaxOn hV_ne w_continuous.continuousOn
  let c : ℝ := w v_wmax
  have hc_ge : 1 - S.η ≤ c := by
    let p := μ⁻¹ • p_max
    have hp_norm : ‖p‖ = 1 := hV_max_norm
    have hex_i : ∃ i : Fin 3, |p i| = 1 := by
      by_contra h
      push Not at h
      have hlt : ∀ i : Fin 3, |p i| < 1 := fun i =>
        lt_of_le_of_ne (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm p i).trans hp_norm.le) (h i)
      have hsup : ‖p‖ < 1 := (pi_norm_lt_iff (by norm_num)).2 (by intro i; simpa [Real.norm_eq_abs] using hlt i)
      linarith
    obtain ⟨i, hi⟩ := hex_i
    have hpi_one : p i = 1 := by
      have hge := (hVQ hV_max_mem i).1
      rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.1 hi with hpos | hneg
      · exact hpos
      · linarith [S.neg_three_lam_gt_neg_one]
    obtain ⟨u, hu, hui⟩ := hcoord_eq_phi p hV_max_mem i
    have hφ_one : 1 ≤ S.φ u := by linarith
    have hw_u : 1 - S.η ≤ w u := S.hpeak u (hVQ hu) hφ_one
    exact hw_u.trans (hv_wmax hu)
  -- Step 4: `K = {v ∈ V | w v = c}` satisfies `K ⊆ R '' K`
  let K : Set Vec3 := V ∩ {v | w v = c}
  have hK_closed : IsClosed K := hV_compact.isClosed.inter (isClosed_eq w_continuous continuous_const)
  have hK_compact : IsCompact K := hV_compact.of_isClosed_subset hK_closed Set.inter_subset_left
  have hK_ne : K.Nonempty := ⟨v_wmax, hv_wmax_mem, rfl⟩
  have hK_active : ∀ u ∈ V, ∀ b ∈ K, R S.φ u = b → S.active u := by
    intro u hu b hb hRu
    have hb0 : b 0 = S.φ u := by
      have := congrFun hRu.symm 0
      have h0 : (R S.φ u) 0 = S.φ u := by simpa [R, traj] using traj_add_three S.φ u 0
      exact this.trans h0
    have hb1 : -3 * S.lam ≤ b 1 := (hVQ hb.1 1).1
    have hb2 : -3 * S.lam ≤ b 2 := (hVQ hb.1 2).1
    have hbw : b 0 - b 1 - b 2 = c := hb.2
    have hφ_ge : 1 - 2 * S.η ≤ S.φ u := by linarith [S.h6lam_lt]
    exact S.hactive u (hVQ hu) hφ_ge
  have hK_sub : K ⊆ R S.φ '' K := by
    intro b hb
    have hbV : b ∈ R S.φ '' V := hRV.symm ▸ hb.1
    obtain ⟨u, hu, hRu⟩ := hbV
    have hact : S.active u := hK_active u hu b hb hRu
    have hmono := S.hmono u hact
    rw [hRu] at hmono
    have hbw : w b = c := hb.2
    have huw_le : w u ≤ c := hv_wmax hu
    have huw : w u = c := le_antisymm huw_le (by linarith)
    exact ⟨u, ⟨hu, huw⟩, hRu⟩
  -- Step 5: Nested compact sets `Kn 0 = K`, `Kn (n+1) = K ∩ R⁻¹(Kn n)`
  let Kn : ℕ → Set Vec3 := fun n => Nat.rec K (fun _ prev => K ∩ R S.φ ⁻¹' prev) n
  have hKn_sub_K : ∀ n, Kn n ⊆ K := by
    intro n
    cases n with
    | zero => exact Set.Subset.rfl
    | succ n => exact Set.inter_subset_left
  have hKn_anti : ∀ n, Kn (n + 1) ⊆ Kn n := by
    intro n
    induction n with
    | zero => exact Set.inter_subset_left
    | succ n ih => exact Set.inter_subset_inter_right K (Set.preimage_mono ih)
  have hKn_closed : ∀ n, IsClosed (Kn n) := by
    intro n
    induction n with
    | zero => exact hK_closed
    | succ n ih => exact hK_closed.inter (ih.preimage (R_continuous S.hcont))
  have hKn_ne : ∀ n, (Kn n).Nonempty := by
    intro n
    induction n with
    | zero => exact hK_ne
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨u, hu, hRu⟩ := hK_sub (hKn_sub_K n hb)
      exact ⟨u, hu, by simpa [hRu] using hb⟩
  obtain ⟨v_surv, hv_surv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    Kn hKn_anti hKn_ne hK_compact hKn_closed
  -- `R^[n] v_surv ∈ K` for all `n`
  have hR_in_K : ∀ n : ℕ, (R S.φ)^[n] v_surv ∈ K := by
    have hmem : ∀ n m : ℕ, (R S.φ)^[n] v_surv ∈ Kn m := by
      intro n
      induction n with
      | zero => exact fun m => Set.mem_iInter.1 hv_surv m
      | succ n ih =>
        intro m
        rw [Function.iterate_succ_apply']
        exact (ih (m + 1)).2
    exact fun n => hKn_sub_K 0 (hmem n 0)
  -- At every step n, D (dec (R^[n] v_surv)) and dec (R^[n+1] v_surv) = U (dec (R^[n] v_surv))
  have hstep : ∀ n : ℕ, S.D (S.dec ((R S.φ)^[n] v_surv)) ∧
      S.dec ((R S.φ)^[n + 1] v_surv) = S.U (S.dec ((R S.φ)^[n] v_surv)) := by
    intro n
    have hn : (R S.φ)^[n] v_surv ∈ K := hR_in_K n
    have hn1 : (R S.φ)^[n + 1] v_surv ∈ K := hR_in_K (n + 1)
    have hRn : R S.φ ((R S.φ)^[n] v_surv) = (R S.φ)^[n + 1] v_surv := by
      rw [Function.iterate_succ_apply']
    have hact : S.active ((R S.φ)^[n] v_surv) :=
      hK_active _ hn.1 _ hn1 hRn
    have hweq : w (R S.φ ((R S.φ)^[n] v_surv)) = w ((R S.φ)^[n] v_surv) := by
      rw [hRn, hn1.2, hn.2]
    have hwpos : 0 < w ((R S.φ)^[n] v_surv) := by
      rw [hn.2]; linarith [S.h_pos]
    simpa [hRn] using S.heq _ hact hweq hwpos
  refine ⟨S.dec v_surv, fun n => ?_⟩
  have hdec_eq : S.dec ((R S.φ)^[n] v_surv) = S.U^[n] (S.dec v_surv) := by
    induction n with
    | zero => simp
    | succ n ih => rw [(hstep n).2, ih, Function.iterate_succ_apply']
  rw [← hdec_eq]
  exact (hstep n).1

/-- Main equivalence of the core dynamical interface. -/
theorem isGAS_iff_no_survivor : IsGAS (step S.φ) ↔ ¬ S.HasSurvivor :=
  ⟨fun hgas hsurv => S.not_isGAS_of_hasSurvivor hsurv hgas,
   fun hns => by
     by_contra hngas
     exact hns (S.hasSurvivor_of_not_isGAS hngas)⟩

end CoreSystem

end ScalarMpc
