import OptimalConvergenceRates.MarkovInequality.MarkovFirstDerivativeProof
import OptimalConvergenceRates.MarkovInequality.ChebyshevEndpoint
import OptimalConvergenceRates.Chebyshev.ChebyshevGrowth

/-!
# Univariate tools on affine intervals

(T1) Markov's inequality on `[α, β]` and its increment form; (T2) Chebyshev extrapolation
with the constant `exp 6`.
-/

noncomputable section

namespace PutinarCornerLB

open Polynomial OptimalConvergenceRates

/-- (T1) Markov's inequality on an interval `[α, β]`. -/
theorem markov_affine (p : ℝ[X]) (d : ℕ) (hdeg : p.natDegree ≤ d) {α β M : ℝ} (hαβ : α < β)
    (hM : 0 ≤ M) (hp : ∀ x, α ≤ x → x ≤ β → |p.eval x| ≤ M) (x : ℝ) (hx1 : α ≤ x)
    (hx2 : x ≤ β) :
    |p.derivative.eval x| ≤ (d : ℝ) ^ 2 * (2 / (β - α)) * M := by
  set c := (α + β) / 2 with hc
  set h := (β - α) / 2 with hhdef
  have hh : 0 < h := by rw [hhdef]; linarith
  set q : ℝ[X] := p.comp (C c + C h * X) with hqdef
  have hq_eval : ∀ t, q.eval t = p.eval (c + h * t) := by intro t; simp [q]
  have hlin : (C c + C h * X : ℝ[X]).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    rw [natDegree_C]
    exact max_le (Nat.zero_le _) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  have hqdeg : q.natDegree ≤ d := by
    calc q.natDegree ≤ p.natDegree * (C c + C h * X).natDegree := natDegree_comp_le
      _ ≤ d * 1 := Nat.mul_le_mul hdeg hlin
      _ = d := by ring
  have hqb : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → |q.eval t| ≤ M := by
    intro t ht1 ht2
    rw [hq_eval]
    apply hp
    · rw [hc, hhdef]; nlinarith
    · rw [hc, hhdef]; nlinarith
  set t := (x - c) / h with htdef
  have ht : c + h * t = x := by rw [htdef]; field_simp; ring
  have ht1 : -1 ≤ t := by
    rw [htdef, le_div_iff₀ hh, hc, hhdef]; linarith
  have ht2 : t ≤ 1 := by
    rw [htdef, div_le_iff₀ hh, hc, hhdef]; linarith
  have hmk := univariate_markov_first_derivative_inside_bound q d hqdeg M hM hqb t ht1 ht2
  have hder : q.derivative.eval t = p.derivative.eval x * h := by
    rw [hqdef, derivative_comp]
    simp only [eval_mul, eval_comp, eval_add, eval_C, eval_X, derivative_add, derivative_C,
      derivative_mul, derivative_X, zero_add, zero_mul, mul_one]
    rw [ht]; ring
  rw [hder, abs_mul, abs_of_pos hh] at hmk
  have h2 : (2 / (β - α)) = 1 / h := by rw [hhdef]; field_simp
  rw [h2, show (d : ℝ) ^ 2 * (1 / h) * M = (d : ℝ) ^ 2 * M / h by ring, le_div_iff₀ hh]
  exact hmk

/-- (T1) increment form of Markov's inequality on `[α, β]`. -/
theorem markov_affine_incr (p : ℝ[X]) (d : ℕ) (hdeg : p.natDegree ≤ d) {α β M : ℝ}
    (hαβ : α < β) (hM : 0 ≤ M) (hp : ∀ x, α ≤ x → x ≤ β → |p.eval x| ≤ M) (x y : ℝ)
    (hx1 : α ≤ x) (hx2 : x ≤ β) (hy1 : α ≤ y) (hy2 : y ≤ β) :
    |p.eval x - p.eval y| ≤ (d : ℝ) ^ 2 * (2 / (β - α)) * M * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => p.eval t) (f' := fun t => p.derivative.eval t) (s := Set.Icc α β)
    (C := (d : ℝ) ^ 2 * (2 / (β - α)) * M) (x := y) (y := x)
    (fun t _ => (p.hasDerivAt t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact markov_affine p d hdeg hαβ hM hp t ht.1 ht.2)
    (convex_Icc α β) ⟨hy1, hy2⟩ ⟨hx1, hx2⟩
  simpa [Real.norm_eq_abs] using this

/-- (T2) Chebyshev extrapolation to the left of `[a, b]` at the `d⁻²` scale. -/
theorem cheb_extend (h : ℝ[X]) (d : ℕ) (hd : 2 ≤ d) (hdeg : h.natDegree ≤ d) {a b M : ℝ}
    (hab : a < b) (hb : ∀ t, a ≤ t → t ≤ b → |h.eval t| ≤ M) (u : ℝ)
    (hu1 : a - (b - a) / (d : ℝ) ^ 2 ≤ u) (hu2 : u ≤ b) :
    |h.eval u| ≤ Real.exp 6 * M := by
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  apply affine_chebyshev_extrapolate 1 (Real.exp 6) M a b u one_pos (Real.exp_pos 6)
    (Real.one_le_exp (by norm_num)) hab d hd h hdeg hb
  · intro y hy
    apply chebyshevT_abs_le_exp_six_near_one d hd y
    have : 2 * 1 / (d : ℝ) ^ 2 ≤ 4 / (d : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ hd2.le; norm_num
    linarith
  · constructor
    · simpa using hu1
    · have : 0 ≤ 1 * (b - a) / (d : ℝ) ^ 2 := by
        apply div_nonneg _ hd2.le; linarith
      linarith

end PutinarCornerLB
