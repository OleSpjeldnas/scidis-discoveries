import Switch.SchemeDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # Numerical parameters of the batching scheme (Sections 3.1 and 3.2) -/

open scoped BigOperators

namespace Switch
namespace LevelsAux

/-! ## Geometric sums -/

lemma geom_Ico (a m : ℕ) (h : a ≤ m) :
    ∑ i ∈ Finset.Ico a m, (3 / 4 : ℝ) ^ i = 4 * ((3 / 4) ^ a - (3 / 4) ^ m) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih => rw [Finset.sum_Ico_succ_top h, ih, pow_succ]; ring

lemma geom_Ico_le (j m : ℕ) (h : j < m) :
    ∑ i ∈ Finset.Ico (j + 1) m, (3 / 4 : ℝ) ^ i ≤ 3 * (3 / 4) ^ j := by
  rw [geom_Ico _ _ h, pow_succ]
  have : (0:ℝ) < (3 / 4) ^ m := by positivity
  linarith

lemma geom_rev (m : ℕ) :
    ∑ j ∈ Finset.range m, (3 / 4 : ℝ) ^ (m - j) = 3 * (1 - (3 / 4) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [ih, pow_succ]; ring

lemma lin_geom (l : ℕ) : (1 + l : ℝ) * (8 / 9) ^ l ≤ 3.61 := by
  rcases Nat.lt_or_ge l 8 with h | h
  · interval_cases l <;> norm_num
  · induction l, h using Nat.le_induction with
    | base => norm_num
    | succ l h ih =>
      have hl : (8:ℝ) ≤ l := by exact_mod_cast h
      have hp : (0:ℝ) < (8 / 9) ^ l := by positivity
      refine le_trans ?_ ih
      rw [pow_succ]; push_cast
      nlinarith

lemma lin_half (l : ℕ) : (1 + l : ℝ) / 2 ^ l ≤ (1.9 * (3 / 4) ^ l) ^ 2 := by
  have h := lin_geom l
  have hp : (0:ℝ) < (9 / 16) ^ l := by positivity
  have e1 : (1.9 * (3 / 4 : ℝ) ^ l) ^ 2 = 3.61 * (9 / 16) ^ l := by
    rw [mul_pow, ← pow_mul, mul_comm l 2, pow_mul]; norm_num
  have e2 : (1 + l : ℝ) / 2 ^ l = (1 + l) * (8 / 9) ^ l * (9 / 16) ^ l := by
    rw [mul_assoc, ← mul_pow, div_eq_mul_inv, ← inv_pow]; norm_num
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h hp.le

lemma lin_one (l : ℕ) : (1 + l : ℝ) / 2 ^ l ≤ 1 := by
  rw [div_le_one (by positivity)]
  have : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self
  have h : ((l + 1 : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h; linarith

lemma half_le (j : ℕ) : 1 / (2:ℝ) ^ j ≤ ((3 / 4) ^ j) ^ 2 := by
  rw [← pow_mul, mul_comm j 2, pow_mul, ← one_div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) j

/-! ## The squares of the margins -/

/-- `x_j²` with `b = 2^h`, `p = 2^j`, `l = m - j`. -/
noncomputable def X (La κ t b p l : ℝ) : ℝ := 5000 * (b * p * t) * (La + l) / κ

section
variable {La κ t b : ℝ}

lemma X_core (hLa : 1 ≤ La) (hκ : 0 < κ) (ht : 0 < t) (hb : 0 < b)
    (hB : 2 * 10 ^ 8 * La ≤ b * κ) {p l : ℝ} (hp : 0 < p) (hl : 0 ≤ l) :
    X La κ t b p l ≤ b ^ 2 * p * t * (1 + l) / 40000 := by
  unfold X
  rw [div_le_iff₀ hκ]
  have h1 : La + l ≤ La * (1 + l) := by nlinarith
  have h2 : 40000 * 5000 * (La + l) ≤ b * κ * (1 + l) := by nlinarith
  have h3 : 0 < b * p * t := by positivity
  have := mul_le_mul_of_nonneg_left h2 h3.le
  nlinarith

lemma X_ge (hLa : 1 ≤ La) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (ht : 0 < t) (hb : 0 < b)
    {p l : ℝ} (hp : 0 < p) (hl : 0 ≤ l) : 5000 * (b * p * t) ≤ X La κ t b p l := by
  unfold X
  rw [le_div_iff₀ hκ]
  have h3 : 0 < b * p * t := by positivity
  have : κ ≤ La + l := by linarith
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 5000 * (b * p * t))
  linarith
end

/-- The existence of the two powers of two. -/
lemma exists_pow (y : ℝ) (hy : 1 < y) : ∃ k : ℕ, 1 ≤ k ∧ y ≤ 2 ^ k ∧ (2:ℝ) ^ k < 2 * y := by
  classical
  have hex : ∃ k : ℕ, y ≤ 2 ^ k := (pow_unbounded_of_one_lt y one_lt_two).imp fun _ h => h.le
  have h1 := Nat.find_spec hex
  have h2 := fun k => Nat.find_min hex (m := k)
  generalize Nat.find hex = k at h1 h2
  cases k with
  | zero => simp at h1; linarith
  | succ k =>
    have := h2 k (Nat.lt_succ_self k)
    push Not at this
    exact ⟨k + 1, by omega, h1, by rw [pow_succ]; linarith⟩

/-- All properties of the parameters used below. -/
structure Par (La κ : ℝ) (τ h m : ℕ) : Prop where
  La1 : 1 ≤ La
  k0 : 0 < κ
  k1 : κ ≤ 1
  t8 : 8 ≤ τ
  m1 : 1 ≤ m
  b1 : 2 * 10 ^ 8 * La ≤ 2 ^ h * κ
  b2 : 2 ^ h * κ < 4 * 10 ^ 8 * La
  p1 : τ ≤ 2 ^ m
  p2 : 2 ^ m < 2 * τ

lemma exists_par {La κ : ℝ} {τ : ℕ} (h1 : 1 ≤ La) (h2 : 0 < κ) (h3 : κ ≤ 1) (h4 : 8 ≤ τ) :
    ∃ h m, Par La κ τ h m := by
  have ht : (8:ℝ) ≤ τ := by exact_mod_cast h4
  obtain ⟨m, hm, a1, a2⟩ := exists_pow (τ:ℝ) (by linarith)
  have hy : 1 < 2 * 10 ^ 8 * La / κ := by rw [lt_div_iff₀ h2]; linarith
  obtain ⟨h, _, b1, b2⟩ := exists_pow _ hy
  refine ⟨h, m, h1, h2, h3, h4, hm, ?_, ?_, by exact_mod_cast a1, by exact_mod_cast a2⟩
  · rwa [div_le_iff₀ h2] at b1
  · rw [← mul_div_assoc, lt_div_iff₀ h2] at b2; linarith

section
variable {La κ : ℝ} {τ h m : ℕ}

/-- `x_j²`. -/
noncomputable def Y (La κ : ℝ) (τ h m j : ℕ) : ℝ := X La κ τ (2 ^ h) (2 ^ j) (m - j : ℝ)

/-- `Δ_j`. -/
noncomputable def Dlt (La κ : ℝ) (τ h m j : ℕ) : ℕ := ⌈Real.sqrt (Y La κ τ h m j)⌉₊

/-- `c_j`. -/
noncomputable def cc (La κ : ℝ) (τ h m j : ℕ) : ℕ := (2 * Dlt La κ τ h m j + (2 ^ j - 1)) / 2 ^ j

lemma sub_nn {j : ℕ} (hj : j < m) : (1:ℝ) ≤ (m:ℝ) - j := by
  have : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hj
  push_cast at this; linarith

namespace Par
variable (P : Par La κ τ h m)
include P

lemma tR : (8:ℝ) ≤ τ := by exact_mod_cast P.t8

lemma p1R : (τ:ℝ) ≤ 2 ^ m := by exact_mod_cast P.p1

lemma p2R : (2:ℝ) ^ m < 2 * τ := by exact_mod_cast P.p2

lemma pow_lt {j : ℕ} (hj : j < m) : 2 ^ j < τ := by
  have h1 : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hj
  have h2 := P.p2
  rw [pow_succ] at h1; omega

lemma m_lt : m < 2 * τ := lt_trans Nat.lt_two_pow_self P.p2

lemma b_big : (2:ℝ) * 10 ^ 8 ≤ 2 ^ h := by
  have h1 := P.b1; have h2 := P.La1; have h3 := P.k1
  have : (0:ℝ) < 2 ^ h := by positivity
  nlinarith

lemma Y_ge {j : ℕ} (hj : j < m) : 5000 * ((2:ℝ) ^ h * 2 ^ j * τ) ≤ Y La κ τ h m j :=
  X_ge P.La1 P.k0 P.k1 (by linarith [P.tR]) (by positivity) (by positivity)
    (by linarith [sub_nn hj])

lemma Y_le {j : ℕ} (hj : j < m) :
    Y La κ τ h m j ≤ ((2:ℝ) ^ h) ^ 2 * 2 ^ j * τ * (1 + ((m:ℝ) - j)) / 40000 :=
  X_core P.La1 P.k0 (by linarith [P.tR]) (by positivity) P.b1 (by positivity)
    (by linarith [sub_nn hj])

lemma pow4_le {j : ℕ} (hj : j < m) : ((2:ℝ) ^ j) ^ 2 ≤ Y La κ τ h m j := by
  refine le_trans ?_ (P.Y_ge hj)
  have h1 : (2:ℝ) ^ j ≤ τ := by exact_mod_cast (P.pow_lt hj).le
  have h2 : (0:ℝ) < 2 ^ j := by positivity
  have h3 := P.b_big
  have h4 : (2:ℝ) ^ j * 2 ^ j ≤ 2 ^ j * τ := mul_le_mul_of_nonneg_left h1 h2.le
  have h5 : (0:ℝ) < 2 ^ j * τ := by have := P.tR; positivity
  nlinarith

lemma Y_big {j : ℕ} (hj : j < m) : (100:ℝ) ^ 2 ≤ Y La κ τ h m j := by
  refine le_trans ?_ (P.Y_ge hj)
  have h2 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h3 := P.b_big
  have h4 := P.tR
  have h5 : (1:ℝ) ≤ 2 ^ j * τ := by nlinarith
  nlinarith

lemma x_big {j : ℕ} (hj : j < m) : 100 ≤ Real.sqrt (Y La κ τ h m j) :=
  Real.le_sqrt_of_sq_le (P.Y_big hj)

/-- `Δ_j ≤ 1.01 x_j`. -/
lemma D_le {j : ℕ} (hj : j < m) :
    (Dlt La κ τ h m j : ℝ) ≤ 1.01 * Real.sqrt (Y La κ τ h m j) := by
  have h1 := P.x_big hj
  have h2 := Nat.ceil_lt_add_one (Real.sqrt_nonneg (Y La κ τ h m j))
  unfold Dlt
  linarith

lemma pow_le_D {j : ℕ} (hj : j < m) : 2 ^ j ≤ Dlt La κ τ h m j := by
  have h1 : (2:ℝ) ^ j ≤ Real.sqrt (Y La κ τ h m j) := Real.le_sqrt_of_sq_le (P.pow4_le hj)
  have h2 := h1.trans (Nat.le_ceil _)
  unfold Dlt
  exact_mod_cast h2

lemma D_sq {j : ℕ} (hj : j < m) : Y La κ τ h m j ≤ (Dlt La κ τ h m j : ℝ) ^ 2 := by
  have h0 : 0 ≤ Y La κ τ h m j := le_trans (by norm_num) (P.Y_big hj)
  calc Y La κ τ h m j = Real.sqrt (Y La κ τ h m j) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2

/-! ### Sizes relative to `S = 2^(h+m)` -/

lemma Y_leS {j : ℕ} (hj : j < m) :
    Y La κ τ h m j ≤ ((2:ℝ) ^ (h + m) / 200) ^ 2 * ((1 + (m - j : ℕ)) / 2 ^ (m - j)) := by
  refine (P.Y_le hj).trans ?_
  have e : (2:ℝ) ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← pow_add]; congr 1; omega
  have hc : ((m - j : ℕ) : ℝ) = (m:ℝ) - j := Nat.cast_sub hj.le
  have h1 := P.p1R
  have hl := sub_nn hj
  rw [pow_add, hc]
  have h2 : ((2:ℝ) ^ h * 2 ^ m / 200) ^ 2 * ((1 + ((m:ℝ) - j)) / 2 ^ (m - j)) =
      ((2:ℝ) ^ h) ^ 2 * 2 ^ j * 2 ^ m * (1 + ((m:ℝ) - j)) / 40000 := by
    rw [e]; field_simp; ring
  rw [h2]
  have : (0:ℝ) ≤ 1 + ((m:ℝ) - j) := by linarith
  gcongr

lemma D_small {j : ℕ} (hj : j < m) : (Dlt La κ τ h m j : ℝ) ≤ 2 ^ (h + m) / 100 := by
  have h1 : Real.sqrt (Y La κ τ h m j) ≤ 2 ^ (h + m) / 200 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine (P.Y_leS hj).trans ?_
    exact mul_le_of_le_one_right (by positivity) (lin_one _)
  have h2 := P.D_le hj
  have : (0:ℝ) < 2 ^ (h + m) := by positivity
  linarith

lemma D_geom {j : ℕ} (hj : j < m) :
    (Dlt La κ τ h m j : ℝ) ≤ 2 ^ (h + m) / 100 * (3 / 4) ^ (m - j) := by
  have h1 : Real.sqrt (Y La κ τ h m j) ≤ 2 ^ (h + m) / 200 * (1.9 * (3 / 4) ^ (m - j)) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow]
    exact (P.Y_leS hj).trans (mul_le_mul_of_nonneg_left (lin_half _) (by positivity))
  have h2 := P.D_le hj
  have : (0:ℝ) < 2 ^ (h + m) / 100 * (3 / 4) ^ (m - j) := by positivity
  linarith

lemma D_sum : ∑ j ∈ Finset.range m, (Dlt La κ τ h m j : ℝ) ≤ 6 * 2 ^ (h + m) / 100 := by
  have h1 : ∑ j ∈ Finset.range m, (Dlt La κ τ h m j : ℝ) ≤
      ∑ j ∈ Finset.range m, (2:ℝ) ^ (h + m) / 100 * (3 / 4) ^ (m - j) :=
    Finset.sum_le_sum fun j hj => P.D_geom (Finset.mem_range.1 hj)
  rw [← Finset.mul_sum, geom_rev] at h1
  have h2 : (0:ℝ) < 2 ^ (h + m) := by positivity
  have h3 : (0:ℝ) < (3 / 4) ^ m := by positivity
  nlinarith

/-! ### Sizes relative to the 0-block -/

lemma D_block {j : ℕ} (hj : j < m) :
    (Dlt La κ τ h m j : ℝ) ≤ 2 ^ j * (2 ^ h * τ * (3 / 4) ^ j / 100) := by
  have ht := P.tR
  have h1 : Real.sqrt (Y La κ τ h m j) ≤ 1.5 * (2 ^ j * (2 ^ h * τ * (3 / 4) ^ j / 200)) := by
    rw [Real.sqrt_le_left (by positivity)]
    refine (P.Y_le hj).trans ?_
    have hm : (1 + ((m:ℝ) - j)) ≤ 2 * τ := by
      have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((2 * τ : ℕ) : ℝ) := by exact_mod_cast P.m_lt
      push_cast at h1
      have : (0:ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hh := half_le j
    have s1 : ((2:ℝ) ^ h) ^ 2 * 2 ^ j * τ * (1 + ((m:ℝ) - j)) / 40000 ≤
        ((2:ℝ) ^ h) ^ 2 * 2 ^ j * τ * (2 * τ) / 40000 := by gcongr
    have s2 : ((2:ℝ) ^ h) ^ 2 * 2 ^ j * τ * (2 * τ) / 40000 =
        2 * ((2:ℝ) ^ j * (2 ^ h * τ) / 200) ^ 2 * (1 / 2 ^ j) := by field_simp; ring
    have s3 := mul_le_mul_of_nonneg_left hh
      (by positivity : (0:ℝ) ≤ 2 * ((2:ℝ) ^ j * (2 ^ h * τ) / 200) ^ 2)
    have s4 : (0:ℝ) ≤ ((2:ℝ) ^ j * (2 ^ h * τ) / 200) ^ 2 * ((3 / 4) ^ j) ^ 2 := by positivity
    have s5 : (1.5 * ((2:ℝ) ^ j * (2 ^ h * τ * (3 / 4) ^ j / 200))) ^ 2 =
        2.25 * (((2:ℝ) ^ j * (2 ^ h * τ) / 200) ^ 2 * ((3 / 4) ^ j) ^ 2) := by
      rw [show (2.25:ℝ) = 1.5 ^ 2 by norm_num]; ring
    rw [s5]
    linarith
  have h2 := P.D_le hj
  have : (0:ℝ) < 2 ^ j * (2 ^ h * τ * (3 / 4) ^ j / 100) := by positivity
  linarith

/-! ### The marks -/

omit P in
lemma c_lo (j : ℕ) : 2 * Dlt La κ τ h m j ≤ 2 ^ j * cc La κ τ h m j := by
  unfold cc
  have h0 : 0 < 2 ^ j := by positivity
  have h1 := Nat.div_add_mod (2 * Dlt La κ τ h m j + (2 ^ j - 1)) (2 ^ j)
  have h2 := Nat.mod_lt (2 * Dlt La κ τ h m j + (2 ^ j - 1)) h0
  omega

lemma c_hi {j : ℕ} (hj : j < m) : 2 ^ j * cc La κ τ h m j ≤ 3 * Dlt La κ τ h m j := by
  have h1 := Nat.mul_div_le (2 * Dlt La κ τ h m j + (2 ^ j - 1)) (2 ^ j)
  have h2 := P.pow_le_D hj
  unfold cc
  omega

lemma c_hiR {j : ℕ} (hj : j < m) :
    (2:ℝ) ^ j * cc La κ τ h m j ≤ 3 * Dlt La κ τ h m j := by exact_mod_cast P.c_hi hj

lemma c_block {j : ℕ} (hj : j < m) :
    (cc La κ τ h m j : ℝ) ≤ 3 / 100 * (2 ^ h * τ) * (3 / 4) ^ j := by
  have h1 := P.c_hiR hj
  have h2 := P.D_block hj
  have h0 : (0:ℝ) < 2 ^ j := by positivity
  refine le_of_mul_le_mul_left ?_ h0
  linarith

lemma c_sumR {j : ℕ} (hj : j < m) :
    4 * ∑ i ∈ Finset.Ico (j + 1) m, (cc La κ τ h m i : ℝ) ≤ 2 ^ h * τ := by
  have h1 : ∑ i ∈ Finset.Ico (j + 1) m, (cc La κ τ h m i : ℝ) ≤
      ∑ i ∈ Finset.Ico (j + 1) m, 3 / 100 * ((2:ℝ) ^ h * τ) * (3 / 4) ^ i :=
    Finset.sum_le_sum fun i hi => P.c_block (Finset.mem_Ico.1 hi).2
  rw [← Finset.mul_sum] at h1
  have h2 := geom_Ico_le j m hj
  have h3 : (3 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h4 : (0:ℝ) < 2 ^ h * τ := by have := P.tR; positivity
  have h5 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num)))
    (by positivity : 0 ≤ 3 / 100 * ((2:ℝ) ^ h * τ))
  linarith

lemma c_sum {j : ℕ} (hj : j < m) :
    4 * ∑ i ∈ Finset.Ico (j + 1) m, cc La κ τ h m i ≤ 2 ^ h * τ := by
  have := P.c_sumR hj
  exact_mod_cast this

lemma D_half {j : ℕ} (hj : j < m) : 4 * Dlt La κ τ h m j ≤ 2 ^ j * (2 ^ h * τ) := by
  have h1 := P.D_block hj
  have h3 : (3 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h4 : (0:ℝ) < 2 ^ j * (2 ^ h * τ) := by have := P.tR; positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4.le
  have : 4 * (Dlt La κ τ h m j : ℝ) ≤ 2 ^ j * (2 ^ h * τ) := by linarith
  exact_mod_cast this

/-! ### Comparison of levels -/

lemma Y_step {j s : ℕ} (hj : j + s < m) : Y La κ τ h m (j + s) ≤ 2 ^ s * Y La κ τ h m j := by
  have h0 := sub_nn hj
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have h1 := P.La1
  have hk := P.k0
  have ht := P.tR
  unfold Y X
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hk, pow_add]
  have : 5000 * ((2:ℝ) ^ h * (2 ^ j * 2 ^ s) * τ) * (La + ((m:ℝ) - (j + s : ℕ))) ≤
      5000 * ((2:ℝ) ^ h * (2 ^ j * 2 ^ s) * τ) * (La + ((m:ℝ) - j)) := by
    push_cast at h0 ⊢
    gcongr
    linarith
  linarith

lemma x_step {j s : ℕ} (hj : j + s < m) :
    Real.sqrt (Y La κ τ h m (j + s)) ≤ 2 ^ s * (3 / 4) ^ s * Real.sqrt (Y La κ τ h m j) := by
  have h0 : 0 ≤ Y La κ τ h m j := le_trans (by norm_num) (P.Y_big (by omega : j < m))
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt h0]
  refine (P.Y_step hj).trans (mul_le_mul_of_nonneg_right ?_ h0)
  rw [← mul_pow, ← pow_mul, mul_comm s 2, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) s

lemma c_step {j i : ℕ} (hji : j ≤ i) (hi : i < m) :
    (2:ℝ) ^ j * cc La κ τ h m i ≤
      3.03 * Real.sqrt (Y La κ τ h m j) / (3 / 4) ^ j * (3 / 4) ^ i := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hji
  have h1 := P.c_hiR hi
  have h2 := P.D_le hi
  have h3 := P.x_step hi
  have h0 : (0:ℝ) < 2 ^ s := by positivity
  refine le_of_mul_le_mul_left ?_ h0
  have e : (3.03 * Real.sqrt (Y La κ τ h m j) / (3 / 4) ^ j * (3 / 4) ^ (j + s) : ℝ) =
      3.03 * Real.sqrt (Y La κ τ h m j) * (3 / 4) ^ s := by
    rw [pow_add]; field_simp
  rw [e]
  rw [pow_add] at h1
  linarith

lemma gap {j : ℕ} (hj : j < m) :
    2 ^ j * ∑ i ∈ Finset.Ico (j + 1) m, cc La κ τ h m i ≤ 15 * Dlt La κ τ h m j := by
  have h1 : ∑ i ∈ Finset.Ico (j + 1) m, (2:ℝ) ^ j * cc La κ τ h m i ≤
      ∑ i ∈ Finset.Ico (j + 1) m,
        3.03 * Real.sqrt (Y La κ τ h m j) / (3 / 4) ^ j * (3 / 4) ^ i :=
    Finset.sum_le_sum fun i hi => by
      have := Finset.mem_Ico.1 hi
      exact P.c_step (by omega) this.2
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
  have hx := P.x_big hj
  have h2 := mul_le_mul_of_nonneg_left (geom_Ico_le j m hj)
    (by positivity : 0 ≤ 3.03 * Real.sqrt (Y La κ τ h m j) / (3 / 4) ^ j)
  have e : 3.03 * Real.sqrt (Y La κ τ h m j) / (3 / 4) ^ j * (3 * (3 / 4) ^ j) =
      9.09 * Real.sqrt (Y La κ τ h m j) := by field_simp; norm_num
  rw [e] at h2
  have h3 : Real.sqrt (Y La κ τ h m j) ≤ Dlt La κ τ h m j := Nat.le_ceil _
  have h4 : (2:ℝ) ^ j * ∑ i ∈ Finset.Ico (j + 1) m, (cc La κ τ h m i : ℝ) ≤
      15 * Dlt La κ τ h m j := by linarith
  exact_mod_cast h4

lemma D_mono {j : ℕ} (hj : j + 1 < m) : Dlt La κ τ h m j ≤ Dlt La κ τ h m (j + 1) := by
  refine Nat.ceil_mono (Real.sqrt_le_sqrt ?_)
  have h0 := sub_nn hj
  have h1 := P.La1
  have hk := P.k0
  have ht := P.tR
  unfold Y X
  rw [div_le_div_iff_of_pos_right hk, pow_succ]
  push_cast at h0 ⊢
  have h2 : La + ((m:ℝ) - j) ≤ 2 * (La + ((m:ℝ) - (j + 1))) := by linarith
  have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5000 * ((2:ℝ) ^ h * 2 ^ j * τ))
  linarith

lemma var : ((2 ^ (h + m) * τ : ℕ) : ℝ) ≤ κ * (2 ^ (h + m) / 1000) ^ 2 := by
  have h1 := P.b1; have h2 := P.La1; have h3 := P.p1R; have ht := P.tR; have hk := P.k0
  push_cast
  have h4 : (10:ℝ) ^ 6 * τ ≤ κ * 2 ^ (h + m) := by
    rw [pow_add]
    have : (10:ℝ) ^ 6 ≤ 2 ^ h * κ := by linarith
    have := mul_le_mul this h3 (by positivity) (by positivity)
    linarith
  have := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 2 ^ (h + m))
  linarith

lemma size : (2:ℝ) ^ (h + m) ≤ 10 ^ 9 * La * τ / κ := by
  have h1 := P.b2; have h2 := P.La1; have h3 := P.p2R; have ht := P.tR; have hk := P.k0
  rw [le_div_iff₀ hk, pow_add]
  have := mul_le_mul h1.le h3.le (by positivity) (by positivity)
  have h5 : 0 < La * τ := by positivity
  linarith

/-- The parameters. -/
noncomputable def levels : Levels La κ τ where
  h := h
  m := m
  hm := P.m1
  Dl := Dlt La κ τ h m
  c := cc La κ τ h m
  marks_fit := by have := P.c_sum (j := 0) P.m1; simp only [zero_add] at this; omega
  c_lo j _ _ := c_lo j
  c_hi j _ hj := P.c_hi hj
  Dl_mono j hj := P.D_mono hj
  Dl_zero := by
    have h1 := P.c_sum (j := 0) P.m1
    have h2 := P.D_half (j := 0) P.m1
    simp only [zero_add, pow_zero, one_mul] at h1 h2
    omega
  Dl_le j hj := by
    have h1 := P.c_sum hj
    have h2 := P.D_half hj
    have h3 : 2 ^ h * τ ≤ 4 * (2 ^ h * τ - ∑ i ∈ Finset.Ico (j + 1) m, cc La κ τ h m i) := by omega
    have h4 := Nat.mul_le_mul_left (2 ^ j) h3
    rw [Nat.mul_left_comm (2 ^ j) 4] at h4
    omega
  Dl_sq j hj := by
    refine le_trans (le_of_eq ?_) (P.D_sq hj)
    unfold Y X
    push_cast
    rw [pow_add]
  Dl_small j hj := P.D_small hj
  Dl_sum := P.D_sum
  tau_le := P.p1
  gap j hj := P.gap hj
  var := P.var
  size := P.size

end Par
end
end LevelsAux

theorem levels : LevelsStatement := by
  intro La κ τ h1 h2 h3 h4
  obtain ⟨h, m, P⟩ := LevelsAux.exists_par h1 h2 h3 h4
  exact ⟨P.levels⟩

end Switch
