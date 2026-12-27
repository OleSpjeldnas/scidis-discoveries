import UniformPhaseLift.Prob
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.Trigonometric

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace UniformPhaseLift

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

/-- Moment data of a mask law, carried by a bounded coordinate `v` on a probability space. -/
structure Law (ν : Measure X) (v : X → ℂ) (M : ℝ) (κ : ℂ) : Prop where
  one_le : 1 ≤ M
  meas : Measurable v
  bd : ∀ x, ‖v x‖ ≤ M
  symm : ∀ f : ℂ → ℝ, Measurable f → ∫ x, f (-(v x)) ∂ν = ∫ x, f (v x) ∂ν
  two : ∫ x, ‖v x‖ ^ 2 ∂ν = 1
  four : ∫ x, ‖v x‖ ^ 4 ∂ν = 2
  pseudo : ∀ g : ℂ, ∫ x, (g * v x ^ 2).re ∂ν = (g * κ).re
  kle : ‖κ‖ ≤ 1

variable {ν : Measure X} [IsProbabilityMeasure ν] {v : X → ℂ} {M : ℝ} {κ : ℂ}

/-- The random linear form `∑ i ∈ s, v (x i) * w i`. -/
def lin (v : X → ℂ) (s : Finset ι) (w : ι → ℂ) (x : ι → X) : ℂ := ∑ i ∈ s, v (x i) * w i

omit [Fintype ι] [MeasurableSpace X] in
lemma lin_update {s : Finset ι} {j : ι} (hj : j ∉ s) (w : ι → ℂ) (x : ι → X) (u : X) :
    lin v (insert j s) w (Function.update x j u) = v u * w j + lin v s w x := by
  unfold lin
  rw [Finset.sum_insert hj]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := by rintro rfl; exact hj hi
    rw [Function.update_of_ne hij]

omit [Fintype ι] [DecidableEq ι] in
lemma measurable_lin (hv : Measurable v) (s : Finset ι) (w : ι → ℂ) : Measurable (lin v s w) := by
  unfold lin
  exact Finset.measurable_sum _ fun i _ => (hv.comp (measurable_pi_apply i)).mul_const _

omit [Fintype ι] [DecidableEq ι] in
lemma norm_lin_le (h : Law ν v M κ) (s : Finset ι) (w : ι → ℂ) (x : ι → X) :
    ‖lin v s w x‖ ≤ ∑ i ∈ s, M * ‖w i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h.bd _) (norm_nonneg _)

/-- Characteristic function of the real part. -/
noncomputable def chi (ν : Measure X) (v : X → ℂ) (w : ℂ) : ℝ := ∫ x, Real.cos ((v x * w).re) ∂ν

lemma abs_chi_le (w : ℂ) : |chi ν v w| ≤ 1 :=
  abs_integral_le_of_bdd fun _ => Real.abs_cos_le_one _

lemma integral_cos_add (h : Law ν v M κ) (a : ℝ) (w : ℂ) :
    ∫ x, Real.cos (a + (v x * w).re) ∂ν = Real.cos a * chi ν v w := by
  have hv := h.meas
  have hs : ∫ x, Real.sin ((v x * w).re) ∂ν = 0 := by
    have := h.symm (fun z => Real.sin ((z * w).re)) (by fun_prop)
    simp only [neg_mul, Complex.neg_re, Real.sin_neg, integral_neg] at this
    linarith
  have i1 : Integrable (fun x => Real.cos ((v x * w).re)) ν :=
    integrable_of_bdd (by fun_prop) ⟨1, fun _ => Real.abs_cos_le_one _⟩
  have i2 : Integrable (fun x => Real.sin ((v x * w).re)) ν :=
    integrable_of_bdd (by fun_prop) ⟨1, fun _ => Real.abs_sin_le_one _⟩
  have e : ∀ x, Real.cos (a + (v x * w).re)
      = Real.cos a * Real.cos ((v x * w).re) - Real.sin a * Real.sin ((v x * w).re) :=
    fun x => Real.cos_add _ _
  calc _ = ∫ x, (Real.cos a * Real.cos ((v x * w).re) - Real.sin a * Real.sin ((v x * w).re)) ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall e)
    _ = Real.cos a * ∫ x, Real.cos ((v x * w).re) ∂ν
        - Real.sin a * ∫ x, Real.sin ((v x * w).re) ∂ν := by
        rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    _ = _ := by rw [hs]; simp [chi]

theorem integral_cos_lin (h : Law ν v M κ) (w : ι → ℂ) (s : Finset ι) :
    ∀ a : ℝ, ∫ x, Real.cos (a + (lin v s w x).re) ∂(P ι ν) = Real.cos a * ∏ i ∈ s, chi ν v (w i) := by
  induction s using Finset.induction_on with
  | empty => intro a; simp [lin]
  | insert j s hj ih =>
    intro a
    have hm := measurable_lin h.meas (insert j s) w
    rw [← integral_update ν j (by fun_prop) ⟨1, fun _ => Real.abs_cos_le_one _⟩]
    simp_rw [lin_update hj, Complex.add_re]
    have : ∀ x : ι → X, ∫ u, Real.cos (a + ((v u * w j).re + (lin v s w x).re)) ∂ν
        = Real.cos (a + (lin v s w x).re) * chi ν v (w j) := by
      intro x
      rw [← integral_cos_add h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      show Real.cos (a + ((v u * w j).re + (lin v s w x).re))
        = Real.cos (a + (lin v s w x).re + (v u * w j).re)
      rw [add_comm (v u * w j).re, ← add_assoc]
    simp_rw [this]
    rw [integral_mul_const, ih a, Finset.prod_insert hj]; ring

lemma abs_cos_sub (t : ℝ) : |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 4 / 2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
  rw [abs_of_nonneg (by linarith)]
  by_cases ht : |t| ≤ 1
  · have h2 := (abs_le.1 (Real.cos_bound ht)).2
    have h3 : |t| ^ 4 = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [h3] at h2
    nlinarith [show 0 ≤ t ^ 4 by positivity]
  · have h2 : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    nlinarith [Real.cos_le_one t]

lemma abs_exp_neg_sub {u : ℝ} (hu : 0 ≤ u) : |Real.exp (-u) - (1 - u)| ≤ u ^ 2 := by
  have h1 := Real.add_one_le_exp (-u)
  rw [abs_of_nonneg (by linarith)]
  have h2 : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp u])
  have h3 : 1 / (1 + u) ≤ 1 - u + u ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hu 3]
  linarith

/-- Half the variance of `Re (v w)`. -/
noncomputable def hvar (κ w : ℂ) : ℝ := ‖w‖ ^ 2 / 4 + (κ * w ^ 2).re / 4

lemma re_sq (z : ℂ) : z.re ^ 2 = ‖z‖ ^ 2 / 2 + (z ^ 2).re / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]; ring

lemma hvar_nonneg (h : Law ν v M κ) (w : ℂ) : 0 ≤ hvar κ w := by
  have h1 : |(κ * w ^ 2).re| ≤ ‖w‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) h.kle
  unfold hvar; linarith [(abs_le.1 h1).1]

lemma hvar_le (h : Law ν v M κ) (w : ℂ) : hvar κ w ≤ ‖w‖ ^ 2 / 2 := by
  have h1 : |(κ * w ^ 2).re| ≤ ‖w‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) h.kle
  unfold hvar; linarith [(abs_le.1 h1).2]

lemma integral_re_sq (h : Law ν v M κ) (w : ℂ) : ∫ x, (v x * w).re ^ 2 ∂ν = 2 * hvar κ w := by
  have hv := h.meas
  have hb : ∀ x, ‖v x‖ ^ 2 ≤ M ^ 2 := fun x => pow_le_pow_left₀ (norm_nonneg _) (h.bd x) 2
  have e : ∀ x, (v x * w).re ^ 2 = ‖w‖ ^ 2 / 2 * ‖v x‖ ^ 2 + (w ^ 2 / 2 * v x ^ 2).re := by
    intro x
    rw [re_sq, norm_mul]
    have : w ^ 2 / 2 * v x ^ 2 = ((1 / 2 : ℝ) : ℂ) * (v x * w) ^ 2 := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]; ring
  simp_rw [e]
  rw [integral_add, integral_const_mul, h.two, h.pseudo]
  · unfold hvar
    have : w ^ 2 / 2 * κ = ((1 / 2 : ℝ) : ℂ) * (κ * w ^ 2) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]; ring
  · exact (integrable_of_bdd (by fun_prop) ⟨M ^ 2, fun x => by
      rw [abs_of_nonneg (by positivity)]; exact hb x⟩).const_mul _
  · refine integrable_of_bdd (by fun_prop) ⟨‖w ^ 2 / 2‖ * M ^ 2, fun x => ?_⟩
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

lemma chi_approx (h : Law ν v M κ) (w : ℂ) :
    |chi ν v w - Real.exp (-hvar κ w)| ≤ M ^ 4 * ‖w‖ ^ 4 := by
  have hv := h.meas
  have hM : 1 ≤ M ^ 4 := one_le_pow₀ h.one_le
  have ht : ∀ x, |(v x * w).re| ≤ M * ‖w‖ := fun x => (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h.bd x) (norm_nonneg _))
  have hsq : Integrable (fun x => (v x * w).re ^ 2) ν :=
    integrable_of_bdd (by fun_prop) ⟨(M * ‖w‖) ^ 2, fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ht x) 2⟩
  have hc : Integrable (fun x => Real.cos (v x * w).re) ν :=
    integrable_of_bdd (by fun_prop) ⟨1, fun _ => Real.abs_cos_le_one _⟩
  have h1 : |chi ν v w - (1 - hvar κ w)| ≤ (M * ‖w‖) ^ 4 / 2 := by
    have e : chi ν v w - (1 - hvar κ w)
        = ∫ x, (Real.cos (v x * w).re - (1 - (v x * w).re ^ 2 / 2)) ∂ν := by
      have i3 : Integrable (fun x => 1 - (v x * w).re ^ 2 / 2) ν :=
        (integrable_const _).sub (hsq.div_const 2)
      have e3 : ∫ x, (1 - (v x * w).re ^ 2 / 2) ∂ν = 1 - hvar κ w := by
        rw [integral_sub (integrable_const _) (hsq.div_const 2), integral_div, integral_re_sq h]
        simp
      rw [integral_sub hc i3, e3]; rfl
    rw [e]
    refine abs_integral_le_of_bdd fun x => (abs_cos_sub _).trans ?_
    have : (v x * w).re ^ 4 ≤ (M * ‖w‖) ^ 4 := by
      rw [← abs_of_nonneg (show 0 ≤ (v x * w).re ^ 4 by positivity), abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (ht x) 4
    linarith
  have h2 := abs_exp_neg_sub (hvar_nonneg h w)
  have h3 : hvar κ w ^ 2 ≤ ‖w‖ ^ 4 / 4 := by
    have := pow_le_pow_left₀ (hvar_nonneg h w) (hvar_le h w) 2
    calc _ ≤ _ := this
      _ = _ := by ring
  have h4 : |chi ν v w - Real.exp (-hvar κ w)| ≤ (M * ‖w‖) ^ 4 / 2 + ‖w‖ ^ 4 / 4 := by
    have := abs_sub_le (chi ν v w) (1 - hvar κ w) (Real.exp (-hvar κ w))
    rw [abs_sub_comm (1 - hvar κ w)] at this
    linarith
  have h5 : 0 ≤ ‖w‖ ^ 4 := by positivity
  rw [mul_pow] at h4
  nlinarith

lemma abs_prod_sub_prod {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : f j * ∏ i ∈ s, f i - g j * ∏ i ∈ s, g i
        = (f j - g j) * ∏ i ∈ s, f i + g j * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hf i
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg j)).trans ih

lemma abs_exp_neg_sub_exp_neg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.add_one_le_exp (-(b - a))
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [h2]; nlinarith [Real.exp_pos (-a)]

/-- One block of coordinates acts like a circular Gaussian, up to fourth powers and the pseudo-variance. -/
theorem prod_chi_approx {α : Type*} [DecidableEq α] (h : Law ν v M κ) (s : Finset α) (w : α → ℂ) :
    |∏ i ∈ s, chi ν v (w i) - Real.exp (-(∑ i ∈ s, ‖w i‖ ^ 2) / 4)|
      ≤ M ^ 4 * ∑ i ∈ s, ‖w i‖ ^ 4 + ‖κ‖ * ‖∑ i ∈ s, w i ^ 2‖ / 4 := by
  have h1 := abs_prod_sub_prod s (fun i => chi ν v (w i)) (fun i => Real.exp (-hvar κ (w i)))
    (fun i => abs_chi_le _) (fun i => by
      rw [Real.abs_exp]; exact Real.exp_le_one_iff.2 (by linarith [hvar_nonneg h (w i)]))
  have h2 : ∑ i ∈ s, |chi ν v (w i) - Real.exp (-hvar κ (w i))| ≤ M ^ 4 * ∑ i ∈ s, ‖w i‖ ^ 4 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => chi_approx h _
  have h3 : ∏ i ∈ s, Real.exp (-hvar κ (w i)) = Real.exp (-∑ i ∈ s, hvar κ (w i)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have h4 := abs_exp_neg_sub_exp_neg (a := ∑ i ∈ s, hvar κ (w i)) (b := (∑ i ∈ s, ‖w i‖ ^ 2) / 4)
    (Finset.sum_nonneg fun i _ => hvar_nonneg h _) (by positivity)
  have h5 : ∑ i ∈ s, hvar κ (w i) - (∑ i ∈ s, ‖w i‖ ^ 2) / 4 = (κ * ∑ i ∈ s, w i ^ 2).re / 4 := by
    unfold hvar
    rw [Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum, Finset.sum_div, Finset.sum_div]; ring
  have h6 : |(κ * ∑ i ∈ s, w i ^ 2).re / 4| ≤ ‖κ‖ * ‖∑ i ∈ s, w i ^ 2‖ / 4 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    refine div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
    rw [norm_mul]
  rw [h5] at h4; rw [h3] at h1
  have := abs_sub_le (∏ i ∈ s, chi ν v (w i)) (Real.exp (-∑ i ∈ s, hvar κ (w i)))
    (Real.exp (-((∑ i ∈ s, ‖w i‖ ^ 2) / 4)))
  rw [neg_div]
  linarith

end UniformPhaseLift
