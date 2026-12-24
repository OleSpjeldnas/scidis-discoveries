import CubeRootScheduling.Upper.Defs
import CubeRootScheduling.Opt
import CubeRootScheduling.Upper.Alg
import CubeRootScheduling.Upper.Consistency
import CubeRootScheduling.Upper.Robustness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

namespace CubeRootScheduling.Upper

open scoped BigOperators

/-!
# Main Cube-Root Consistency–Robustness Tradeoff Theorem

This module instantiates the two-regime dyadic random-probing scheduler `dyadicProbeScheduler R`
with `R = max 16 ⌈(512 / ε)^(1/3)⌉` and proves:
1. `cubeRootScheduler_explicit_bounds`: for every `0 < ε ≤ 1/8`, the scheduler achieves
   `(1 + ε)`-consistency and `1000 * ε^(-1/3)`-robustness.
2. `randomized_nonclairvoyant_scheduling_cube_root_tradeoff`: existential statement breaking
   the deterministic `Ω(ε^(-1/2))` barrier with `γ = 1/6` (exponent `-1/2 + 1/6 = -1/3`).
-/

/-- The parameter `R(ε) = max 16 ⌈(512 / ε)^(1/3)⌉` used by the cube-root scheduler. -/
noncomputable def R_of_eps (ε : ℝ) : ℕ :=
  max 16 (Nat.ceil ((512 / ε) ^ ((1 : ℝ) / 3)))

lemma R_of_eps_ge_16 (ε : ℝ) : 16 ≤ R_of_eps ε :=
  le_max_left 16 _

/-- The randomized causal non-clairvoyant scheduler achieving `(1 + ε)`-consistency and
    `O(ε^(-1/3))`-robustness. -/
noncomputable def cubeRootScheduler (ε : ℝ) : CausalRandomizedScheduler :=
  dyadicProbeScheduler (R_of_eps ε) (R_of_eps_ge_16 ε)

/-- Explicit consistency and robustness bounds for `cubeRootScheduler ε` when `0 < ε ≤ 1/8`. -/
theorem cubeRootScheduler_explicit_bounds (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8) :
    (∀ (n : ℕ) (y : Fin n → ℝ), (∀ j, 0 < y j) →
      expectedCost (cubeRootScheduler ε) n y y ≤ (1 + ε) * optCost n y) ∧
    (∀ (n : ℕ) (y p : Fin n → ℝ), (∀ j, 0 < y j) → (∀ j, 0 < p j) →
      expectedCost (cubeRootScheduler ε) n y p ≤
        1000 * ε ^ (-(1 : ℝ) / 3) * optCost n p) := by
  set R := R_of_eps ε
  have hR16 : 16 ≤ R := R_of_eps_ge_16 ε
  set x : ℝ := (512 / ε) ^ ((1 : ℝ) / 3)
  have hx_nn : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hx_cube : x ^ (3 : ℕ) = 512 / ε := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h16_le_x : (16 : ℝ) ≤ x := by
    have h4096 : (16 : ℝ) ^ (3 : ℕ) ≤ x ^ (3 : ℕ) := by
      rw [hx_cube, le_div_iff₀ hε0]
      linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hx_nn (by norm_num : 3 ≠ 0)).mp h4096
  have hx_eq : x = 8 * ε ^ (-(1 : ℝ) / 3) := by
    set u : ℝ := 8 * ε ^ (-(1 : ℝ) / 3)
    have hu_nn : 0 ≤ u := mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hε0) _)
    have hu_cube : u ^ (3 : ℕ) = 512 / ε := by
      dsimp [u]
      rw [mul_pow]
      have h8 : (8 : ℝ) ^ (3 : ℕ) = 512 := by norm_num
      have hεc : (ε ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) = ε⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε0)]
        have hneg1 : (-(1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = -1 := by norm_num
        rw [hneg1, Real.rpow_neg_one]
      rw [h8, hεc, div_eq_mul_inv]
    exact (pow_left_inj₀ hx_nn hu_nn (by norm_num : 3 ≠ 0)).mp (by rw [hx_cube, hu_cube])
  have hx_le_R : x ≤ (R : ℝ) := by
    have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have h2 : (Nat.ceil x : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast le_max_right 16 (Nat.ceil x)
    linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR16
    linarith
  constructor
  · intro n y hy
    have hcons := dyadicProbeScheduler_consistency R hR16 n y hy
    have hopt_nn : 0 ≤ optCost n y := optCost_nonneg (fun j => le_of_lt (hy j))
    have h512_le : 512 / (R : ℝ) ^ 3 ≤ ε := by
      have hcube : 512 / ε ≤ (R : ℝ) ^ 3 := by
        rw [← hx_cube]
        exact pow_le_pow_left₀ hx_nn hx_le_R 3
      rw [div_le_iff₀ hε0] at hcube
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hcoef : 1 + 512 / (R : ℝ) ^ 3 ≤ 1 + ε := by linarith
    calc expectedCost (cubeRootScheduler ε) n y y
        ≤ (1 + 512 / (R : ℝ) ^ 3) * optCost n y := hcons
      _ ≤ (1 + ε) * optCost n y := mul_le_mul_of_nonneg_right hcoef hopt_nn
  · intro n y p hy hp
    have hrob := dyadicProbeScheduler_robustness R hR16 n y p hy hp
    have hopt_nn : 0 ≤ optCost n p := optCost_nonneg (fun j => le_of_lt (hp j))
    have h16_le_ceil : 16 ≤ Nat.ceil x := by
      have h1 : (16 : ℝ) ≤ (Nat.ceil x : ℝ) := le_trans h16_le_x (Nat.le_ceil x)
      exact_mod_cast h1
    have hR_eq : R = Nat.ceil x := max_eq_right h16_le_ceil
    have hR_lt : (R : ℝ) < x + 1 := by
      rw [hR_eq]
      exact Nat.ceil_lt_add_one hx_nn
    have hcoef : 100 * (R : ℝ) ≤ 1000 * ε ^ (-(1 : ℝ) / 3) := by
      have h1 : (R : ℝ) ≤ (17 / 16 : ℝ) * x := by linarith
      rw [hx_eq] at h1
      have hpow_nn : 0 ≤ ε ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt hε0) _
      linarith
    calc expectedCost (cubeRootScheduler ε) n y p
        ≤ 100 * (R : ℝ) * optCost n p := hrob
      _ ≤ 1000 * ε ^ (-(1 : ℝ) / 3) * optCost n p :=
          mul_le_mul_of_nonneg_right hcoef hopt_nn

/-- Main Theorem: Randomized non-clairvoyant scheduling with predictions achieves a
    `(1 + ε)`-consistency vs. `O(ε^(-1/3))`-robustness tradeoff, strictly beating the
    deterministic `Ω(ε^(-1/2))` lower bound with `γ = 1/6`. -/
theorem randomized_nonclairvoyant_scheduling_cube_root_tradeoff :
    ∃ (ε₀ γ C : ℝ) (alg : ℝ → CausalRandomizedScheduler),
      0 < ε₀ ∧ 0 < γ ∧ 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        (∀ (n : ℕ) (y : Fin n → ℝ), (∀ j, 0 < y j) →
          expectedCost (alg ε) n y y ≤ (1 + ε) * optCost n y) ∧
        (∀ (n : ℕ) (y p : Fin n → ℝ), (∀ j, 0 < y j) → (∀ j, 0 < p j) →
          expectedCost (alg ε) n y p ≤
            C * ε ^ (-(1 : ℝ) / 2 + γ) * optCost n p) := by
  refine ⟨1 / 8, 1 / 6, 1000, cubeRootScheduler, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ε hε0 hε1
  have hexp : -(1 : ℝ) / 2 + 1 / 6 = -(1 : ℝ) / 3 := by norm_num
  rw [hexp]
  exact cubeRootScheduler_explicit_bounds ε hε0 hε1

end CubeRootScheduling.Upper
