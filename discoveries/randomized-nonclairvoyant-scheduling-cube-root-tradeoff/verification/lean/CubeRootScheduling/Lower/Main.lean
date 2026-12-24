import CubeRootScheduling.Opt
import CubeRootScheduling.Lower.GeneralDefs
import CubeRootScheduling.Lower.LowerBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CubeRootScheduling.Lower

noncomputable section

/-!
# Main Theorems: Unconditional `Ω(ε^{-1/3})` Randomized Lower Bounds

This module proves the unconditional measure-theoretic `Ω(ε^{-1/3})` randomized lower bound
for continuous-time preemptive single-machine non-clairvoyant scheduling with untrusted
size predictions against an oblivious adversary:

1. `randomized_nonclairvoyant_lower_bound_general`: for any `GeneralCausalRandomizedScheduler`.
2. `randomized_nonclairvoyant_lower_bound_measurable_rates`: for any `MeasurableRateCausalScheduler`.
-/

private lemma rpow_neg_third_cube {a : ℝ} (ha : 0 < a) :
    (a ^ (-(1 : ℝ) / 3)) ^ 3 = 1 / a := by
  rw [← Real.rpow_natCast (a ^ (-(1 : ℝ) / 3)) 3, ← Real.rpow_mul (le_of_lt ha)]
  have hexp : (-(1 : ℝ) / 3) * (3 : ℕ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one, one_div]

theorem randomized_nonclairvoyant_lower_bound_general
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 256)
    (A : GeneralCausalRandomizedScheduler)
    (hcons : ∀ (n : ℕ) (y : Fin n → ℝ), (∀ j, 0 < y j) →
      expectedCost A n y y ≤ ENNReal.ofReal ((1 + ε) * optCost n y)) :
    ∃ (n : ℕ) (y p : Fin n → ℝ),
      1 ≤ n ∧ (∀ j, 0 < y j) ∧ (∀ j, 0 < p j) ∧
      ENNReal.ofReal ((1 / 10 : ℝ) * ε ^ (-(1 : ℝ) / 3) * optCost n p) ≤
        expectedCost A n y p := by
  have h4ε_pos : 0 < 4 * ε := by linarith
  set x : ℝ := (4 * ε) ^ (-(1 : ℝ) / 3)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos h4ε_pos _
  have hx_cube : x ^ 3 = 1 / (4 * ε) := rpow_neg_third_cube h4ε_pos
  have hx4 : 4 < x := by
    by_contra hle
    push Not at hle
    have hcube_le : x ^ 3 ≤ 64 := by
      have h := pow_le_pow_left₀ (le_of_lt hx_pos) hle 3
      norm_num at h
      exact h
    have h64_lt : (64 : ℝ) < 1 / (4 * ε) := by
      rw [lt_div_iff₀ h4ε_pos]
      linarith
    linarith
  set m : ℕ := Nat.floor x
  have hm4 : 4 ≤ m := Nat.le_floor (le_of_lt hx4)
  have hm1 : 1 ≤ m := by omega
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le (le_of_lt hx_pos)
  have hx_lt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hm3 : (m : ℝ) ^ 3 ≤ 1 / (4 * ε) := by
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hpow : (m : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hm_nonneg hm_le_x 3
    linarith
  have hlb := expectedCost_stairP_ge hm4 hε0 hm3 A
    (hcons (m + 1) (stairY m) (stairY_pos m))
  refine ⟨m + 1, stairY m, stairP m, by omega, stairY_pos m, stairP_pos hm1, ?_⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlb
  have hopt_le : optCost (m + 1) (stairP m) ≤ 3 := optCost_stairP_le hm1
  have hε_rpow_pos : 0 < ε ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hε0 _
  set a : ℝ := (3 / 5 : ℝ) * ε ^ (-(1 : ℝ) / 3)
  have ha_pos : 0 < a := by positivity
  have ha_le_x : a ≤ x := by
    have ha_cube : a ^ 3 = 27 / (125 * ε) := by
      have h1 : a ^ 3 = (27 / 125 : ℝ) * (ε ^ (-(1 : ℝ) / 3)) ^ 3 := by
        dsimp [a]
        ring
      rw [h1, rpow_neg_third_cube hε0]
      ring
    have hcube_le : a ^ 3 ≤ x ^ 3 := by
      rw [ha_cube, hx_cube]
      have h125 : 0 < 125 * ε := by linarith
      rw [div_le_div_iff₀ h125 h4ε_pos]
      linarith
    by_contra hlt
    push Not at hlt
    have hpow : x ^ 3 < a ^ 3 := pow_lt_pow_left₀ hlt (le_of_lt hx_pos) (by norm_num : 3 ≠ 0)
    linarith
  have hstep1 : (1 / 10 : ℝ) * ε ^ (-(1 : ℝ) / 3) * optCost (m + 1) (stairP m) ≤ a / 2 := by
    have hmul : (1 / 10 : ℝ) * ε ^ (-(1 : ℝ) / 3) * optCost (m + 1) (stairP m) ≤
        (1 / 10 : ℝ) * ε ^ (-(1 : ℝ) / 3) * 3 :=
      mul_le_mul_of_nonneg_left hopt_le (by positivity)
    have heq : (1 / 10 : ℝ) * ε ^ (-(1 : ℝ) / 3) * 3 = a / 2 := by
      dsimp [a]
      ring
    linarith
  linarith

theorem randomized_nonclairvoyant_lower_bound_measurable_rates
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 256)
    (A : MeasurableRateCausalScheduler)
    (hcons : ∀ (n : ℕ) (y : Fin n → ℝ), (∀ j, 0 < y j) →
      expectedRateCost A n y y ≤ ENNReal.ofReal ((1 + ε) * optCost n y)) :
    ∃ (n : ℕ) (y p : Fin n → ℝ),
      1 ≤ n ∧ (∀ j, 0 < y j) ∧ (∀ j, 0 < p j) ∧
      ENNReal.ofReal ((1 / 10 : ℝ) * ε ^ (-(1 : ℝ) / 3) * optCost n p) ≤
        expectedRateCost A n y p := by
  exact randomized_nonclairvoyant_lower_bound_general ε hε0 hε1 A.toGeneral
    (fun n y hy => by simpa [expectedRateCost_eq_expectedCost] using hcons n y hy)

end

end CubeRootScheduling.Lower
