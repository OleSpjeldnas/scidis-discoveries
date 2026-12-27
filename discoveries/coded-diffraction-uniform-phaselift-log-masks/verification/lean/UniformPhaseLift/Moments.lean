import UniformPhaseLift.Law
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace UniformPhaseLift

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
variable {ν : Measure X} [IsProbabilityMeasure ν] {v : X → ℂ} {M : ℝ} {κ : ℂ}

/-- Second and fourth order integrals of one entry against polynomials with odd part removed. -/
lemma integral_even (h : Law ν v M κ) {f : ℂ → ℝ} (hf : Continuous f) (A B C : ℝ) (g : ℂ)
    (hev : ∀ z, (f z + f (-z)) / 2 = A + B * ‖z‖ ^ 2 + C * ‖z‖ ^ 4 + (g * z ^ 2).re) :
    ∫ x, f (v x) ∂ν = A + B + 2 * C + (g * κ).re := by
  have hv := h.meas
  have hcb : ∀ φ : ℂ → ℝ, Continuous φ → Integrable (fun x => φ (v x)) ν := by
    intro φ hφ
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn hφ.continuousOn
    exact integrable_of_bdd (hφ.measurable.comp hv)
      ⟨K, fun x => hK (v x) (by simpa using h.bd x)⟩
  have h1 := h.symm f hf.measurable
  have i1 := hcb f hf
  have i2 := hcb (fun z => f (-z)) (by fun_prop)
  have j1 := hcb (fun z => ‖z‖ ^ 2) (by fun_prop)
  have j2 := hcb (fun z => ‖z‖ ^ 4) (by fun_prop)
  have j3 := hcb (fun z => (g * z ^ 2).re) (by fun_prop)
  have h2 : ∫ x, (f (v x) + f (-(v x))) / 2 ∂ν = ∫ x, f (v x) ∂ν := by
    rw [integral_div, integral_add i1 i2, h1]; ring
  rw [← h2]
  simp_rw [hev]
  have k1 : Integrable (fun x => A + B * ‖v x‖ ^ 2) ν := (integrable_const _).add (j1.const_mul _)
  have k2 : Integrable (fun x => A + B * ‖v x‖ ^ 2 + C * ‖v x‖ ^ 4) ν := k1.add (j2.const_mul _)
  rw [integral_add k2 j3, integral_add k1 (j2.const_mul _),
    integral_add (integrable_const _) (j1.const_mul _), integral_const_mul, integral_const_mul,
    h.two, h.four, h.pseudo]
  simp; ring

/-- Resampling identity for a continuous function of finitely many linear forms. -/
lemma integral_lin2_insert (h : Law ν v M κ) {F : ℂ → ℂ → ℝ} (hF : Continuous fun p : ℂ × ℂ => F p.1 p.2)
    {s : Finset ι} {j : ι} (hj : j ∉ s) (c e : ι → ℂ) :
    ∫ x, F (lin v (insert j s) c x) (lin v (insert j s) e x) ∂(P ι ν)
      = ∫ x, ∫ u, F (v u * c j + lin v s c x) (v u * e j + lin v s e x) ∂ν ∂(P ι ν) := by
  have hm : Measurable fun x : ι → X => F (lin v (insert j s) c x) (lin v (insert j s) e x) :=
    hF.measurable.comp ((measurable_lin h.meas _ _).prodMk (measurable_lin h.meas _ _))
  have hb : Bdd fun x : ι → X => F (lin v (insert j s) c x) (lin v (insert j s) e x) := by
    obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : ℂ) (∑ i ∈ insert j s, M * ‖c i‖)).prod
      (isCompact_closedBall (0 : ℂ) (∑ i ∈ insert j s, M * ‖e i‖))).exists_bound_of_continuousOn
      hF.continuousOn
    exact ⟨K, fun x => hK (_, _) ⟨mem_closedBall_zero_iff.2 (norm_lin_le h _ _ x), mem_closedBall_zero_iff.2 (norm_lin_le h _ _ x)⟩⟩
  rw [← integral_update ν j hm hb]
  simp_rw [lin_update hj]

lemma integrable_lin2 (h : Law ν v M κ) {F : ℂ → ℂ → ℝ} (hF : Continuous fun p : ℂ × ℂ => F p.1 p.2)
    (s : Finset ι) (c e : ι → ℂ) :
    Integrable (fun x => F (lin v s c x) (lin v s e x)) (P ι ν) := by
  refine integrable_of_bdd
    (hF.measurable.comp ((measurable_lin h.meas _ _).prodMk (measurable_lin h.meas _ _))) ?_
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : ℂ) (∑ i ∈ s, M * ‖c i‖)).prod
    (isCompact_closedBall (0 : ℂ) (∑ i ∈ s, M * ‖e i‖))).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨K, fun x => hK (_, _) ⟨mem_closedBall_zero_iff.2 (norm_lin_le h _ _ x), mem_closedBall_zero_iff.2 (norm_lin_le h _ _ x)⟩⟩

theorem second_moment (h : Law ν v M κ) (c : ι → ℂ) (s : Finset ι) :
    ∫ x, ‖lin v s c x‖ ^ 2 ∂(P ι ν) = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [lin]
  | insert j s hj ih =>
    rw [integral_lin2_insert h (F := fun a _ => ‖a‖ ^ 2) (by fun_prop) hj c c]
    have : ∀ x : ι → X, ∫ u, ‖v u * c j + lin v s c x‖ ^ 2 ∂ν
        = ‖lin v s c x‖ ^ 2 + ‖c j‖ ^ 2 := by
      intro x
      rw [integral_even h (f := fun z => ‖z * c j + lin v s c x‖ ^ 2) (by fun_prop)
        (‖lin v s c x‖ ^ 2) (‖c j‖ ^ 2) 0 0]
      · simp
      · intro z
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, zero_mul, Complex.zero_re]
        ring
    simp_rw [this]
    rw [integral_add (integrable_lin2 h (F := fun a _ => ‖a‖ ^ 2) (by fun_prop) s c c)
      (integrable_const _), ih, Finset.sum_insert hj]
    simp; ring

theorem mixed_moment (h : Law ν v M κ) (c e : ι → ℂ) (g : ℂ) (s : Finset ι) :
    ∫ x, (g * (lin v s c x * lin v s e x)).re ∂(P ι ν) = (g * (κ * ∑ i ∈ s, c i * e i)).re := by
  induction s using Finset.induction_on with
  | empty => simp [lin]
  | insert j s hj ih =>
    rw [integral_lin2_insert h (F := fun a b => (g * (a * b)).re) (by fun_prop) hj c e]
    have : ∀ x : ι → X, ∫ u, (g * ((v u * c j + lin v s c x) * (v u * e j + lin v s e x))).re ∂ν
        = (g * (lin v s c x * lin v s e x)).re + (g * (c j * e j) * κ).re := by
      intro x
      rw [integral_even h (f := fun z => (g * ((z * c j + lin v s c x) * (z * e j + lin v s e x))).re)
        (by fun_prop) ((g * (lin v s c x * lin v s e x)).re) 0 0 (g * (c j * e j))]
      · simp
      · intro z
        simp only [Complex.add_re, Complex.add_im, pow_two,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, zero_mul]
        ring
    simp_rw [this]
    rw [integral_add (integrable_lin2 h (F := fun a b => (g * (a * b)).re) (by fun_prop) s c e)
      (integrable_const _), ih, Finset.sum_insert hj]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← Complex.add_re]; congr 1; ring

theorem cross_moment (h : Law ν v M κ) (c e : ι → ℂ) (g : ℂ) (s : Finset ι) :
    ∫ x, (g * (lin v s c x * star (lin v s e x))).re ∂(P ι ν)
      = (g * ∑ i ∈ s, c i * star (e i)).re := by
  induction s using Finset.induction_on with
  | empty => simp [lin]
  | insert j s hj ih =>
    rw [integral_lin2_insert h (F := fun a b => (g * (a * star b)).re) (by fun_prop) hj c e]
    have : ∀ x : ι → X, ∫ u, (g * ((v u * c j + lin v s c x) * star (v u * e j + lin v s e x))).re ∂ν
        = (g * (lin v s c x * star (lin v s e x))).re + (g * (c j * star (e j))).re := by
      intro x
      rw [integral_even h
        (f := fun z => (g * ((z * c j + lin v s c x) * star (z * e j + lin v s e x))).re)
        (by fun_prop) ((g * (lin v s c x * star (lin v s e x))).re) ((g * (c j * star (e j))).re) 0 0]
      · simp
      · intro z
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, zero_mul, Complex.zero_re]
        ring
    simp_rw [this]
    rw [integral_add (integrable_lin2 h (F := fun a b => (g * (a * star b)).re) (by fun_prop) s c e)
      (integrable_const _), ih, Finset.sum_insert hj]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← Complex.add_re]; congr 1; ring

/-- The fourth-moment formula, for every fixed row. -/
theorem fourth_moment (h : Law ν v M κ) (c e : ι → ℂ) (s : Finset ι) :
    ∫ x, ‖lin v s c x‖ ^ 2 * ‖lin v s e x‖ ^ 2 ∂(P ι ν)
      = (∑ i ∈ s, ‖c i‖ ^ 2) * (∑ i ∈ s, ‖e i‖ ^ 2) + ‖∑ i ∈ s, c i * star (e i)‖ ^ 2
        + ‖κ‖ ^ 2 * (‖∑ i ∈ s, c i * e i‖ ^ 2 - ∑ i ∈ s, ‖c i * e i‖ ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp [lin]
  | insert j s hj ih =>
    rw [integral_lin2_insert h (F := fun a b => ‖a‖ ^ 2 * ‖b‖ ^ 2) (by fun_prop) hj c e]
    have : ∀ x : ι → X, ∫ u, ‖v u * c j + lin v s c x‖ ^ 2 * ‖v u * e j + lin v s e x‖ ^ 2 ∂ν
        = ‖lin v s c x‖ ^ 2 * ‖lin v s e x‖ ^ 2
          + (‖e j‖ ^ 2 * ‖lin v s c x‖ ^ 2 + ‖c j‖ ^ 2 * ‖lin v s e x‖ ^ 2)
          + ((2 * star (c j) * e j) * (lin v s c x * star (lin v s e x))).re
          + ((2 * star (c j) * star (e j) * star κ) * (lin v s c x * lin v s e x)).re
          + 2 * (‖c j‖ ^ 2 * ‖e j‖ ^ 2) := by
      intro x
      rw [integral_even h
        (f := fun z => ‖z * c j + lin v s c x‖ ^ 2 * ‖z * e j + lin v s e x‖ ^ 2) (by fun_prop)
        (‖lin v s c x‖ ^ 2 * ‖lin v s e x‖ ^ 2)
        (‖e j‖ ^ 2 * ‖lin v s c x‖ ^ 2 + ‖c j‖ ^ 2 * ‖lin v s e x‖ ^ 2
          + ((2 * star (c j) * e j) * (lin v s c x * star (lin v s e x))).re)
        (‖c j‖ ^ 2 * ‖e j‖ ^ 2)
        (2 * c j * e j * star (lin v s c x * lin v s e x))]
      · have : ((2 * c j * e j * star (lin v s c x * lin v s e x)) * κ).re
            = ((2 * star (c j) * star (e j) * star κ) * (lin v s c x * lin v s e x)).re := by
          rw [← Complex.conj_re]
          congr 1
          simp only [Complex.star_def, map_mul, Complex.conj_conj, map_ofNat]; ring
        rw [this]; ring
      · intro z
        have h4 : ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
        rw [h4]
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, pow_two z, Complex.re_ofNat,
          Complex.im_ofNat,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]
        ring
    simp_rw [this]
    have i1 := integrable_lin2 h (F := fun a b => ‖a‖ ^ 2 * ‖b‖ ^ 2) (by fun_prop) s c e
    have i2 := (integrable_lin2 h (F := fun a _ => ‖a‖ ^ 2) (by fun_prop) s c e).const_mul (‖e j‖ ^ 2)
    have i3 := (integrable_lin2 h (F := fun _ b => ‖b‖ ^ 2) (by fun_prop) s c e).const_mul (‖c j‖ ^ 2)
    have i4 := integrable_lin2 h
      (F := fun a b => ((2 * star (c j) * e j) * (a * star b)).re) (by fun_prop) s c e
    have i5 := integrable_lin2 h
      (F := fun a b => ((2 * star (c j) * star (e j) * star κ) * (a * b)).re) (by fun_prop) s c e
    have i23 := i2.add i3
    have i123 := i1.add i23
    have i1234 := i123.add i4
    have i12345 := i1234.add i5
    rw [integral_add (by exact i12345) (integrable_const _), integral_add (by exact i1234) i5,
      integral_add (by exact i123) i4, integral_add i1 (by exact i23), integral_add i2 i3,
      integral_const_mul, integral_const_mul, ih, second_moment h, second_moment h,
      cross_moment h, mixed_moment h]
    simp only [Finset.sum_insert hj, integral_const, probReal_univ, smul_eq_mul, one_mul]
    generalize (∑ i ∈ s, c i * star (e i)) = p
    generalize (∑ i ∈ s, c i * e i) = q
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.mul_re, Complex.mul_im]
    ring

lemma integral_cosh_lin (h : Law ν v M κ) (w : ι → ℂ) (s : Finset ι) :
    ∫ x, Real.cosh (lin v s w x).re ∂(P ι ν) ≤ Real.exp (M ^ 2 * (∑ i ∈ s, ‖w i‖ ^ 2) / 2) := by
  induction s using Finset.induction_on with
  | empty => simp [lin]
  | insert j s hj ih =>
    rw [integral_lin2_insert h (F := fun a _ => Real.cosh a.re)
      (by have := Real.continuous_cosh; fun_prop) hj w w]
    have hpt : ∀ x : ι → X, ∫ u, Real.cosh (v u * w j + lin v s w x).re ∂ν
        ≤ Real.exp (M ^ 2 * ‖w j‖ ^ 2 / 2) * Real.cosh (lin v s w x).re := by
      intro x
      set t := (lin v s w x).re
      have hv := h.meas
      have hc : Measurable Real.cosh := Real.continuous_cosh.measurable
      have hsym := h.symm (fun z => Real.cosh ((z * w j).re + t)) (by fun_prop)
      have hle : ∀ u, |(v u * w j).re| ≤ M * ‖w j‖ := fun u => (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h.bd u) (norm_nonneg _))
      have hbc : ∀ u, Real.cosh (v u * w j).re ≤ Real.exp (M ^ 2 * ‖w j‖ ^ 2 / 2) := fun u => by
        refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)
        have := pow_le_pow_left₀ (abs_nonneg _) (hle u) 2
        rw [sq_abs, mul_pow] at this; linarith
      have hB : ∀ (σ : ℝ), |σ| = 1 → Integrable (fun u => Real.cosh (σ * (v u * w j).re + t)) ν := by
        intro σ hσ
        refine integrable_of_bdd (by fun_prop) ⟨Real.cosh (M * ‖w j‖ + |t|), fun u => ?_⟩
        rw [abs_of_pos (Real.cosh_pos _), Real.cosh_le_cosh]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, hσ, one_mul, abs_of_nonneg (a := M * ‖w j‖ + |t|)
          (by have := (abs_nonneg _).trans (hle u); positivity)]
        linarith [hle u]
      have i1 := hB 1 (by simp)
      have i2 := hB (-1) (by simp)
      simp only [one_mul, neg_mul] at i1 i2
      have e1 : ∫ u, Real.cosh (v u * w j + lin v s w x).re ∂ν
          = ∫ u, (Real.cosh ((v u * w j).re + t) + Real.cosh (-(v u * w j).re + t)) / 2 ∂ν := by
        rw [integral_div, integral_add i1 i2]
        simp only [neg_mul, Complex.neg_re] at hsym
        rw [hsym]; simp [Complex.add_re, t]
      rw [e1]
      have e2 : ∀ u, (Real.cosh ((v u * w j).re + t) + Real.cosh (-(v u * w j).re + t)) / 2
          = Real.cosh (v u * w j).re * Real.cosh t := by
        intro u; rw [Real.cosh_add, Real.cosh_add, Real.cosh_neg, Real.sinh_neg]; ring
      simp_rw [e2]
      rw [integral_mul_const]
      refine mul_le_mul_of_nonneg_right ?_ (Real.cosh_pos _).le
      have i3 : Integrable (fun u => Real.cosh (v u * w j).re) ν :=
        integrable_of_bdd (by fun_prop) ⟨_, fun u => by
          rw [abs_of_pos (Real.cosh_pos _)]; exact hbc u⟩
      calc _ ≤ ∫ _u, Real.exp (M ^ 2 * ‖w j‖ ^ 2 / 2) ∂ν :=
            integral_mono i3 (integrable_const _) hbc
        _ = _ := by simp
    have hcc : Continuous fun p : ℂ × ℂ => Real.cosh p.1.re :=
      Real.continuous_cosh.comp (by fun_prop)
    have hI := integrable_lin2 h (F := fun a _ => Real.cosh a.re) hcc s w w
    calc _ ≤ ∫ x, Real.exp (M ^ 2 * ‖w j‖ ^ 2 / 2) * Real.cosh (lin v s w x).re ∂(P ι ν) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
            integral_nonneg fun u => (Real.cosh_pos _).le) (hI.const_mul _)
            (Filter.Eventually.of_forall hpt)
      _ ≤ Real.exp (M ^ 2 * ‖w j‖ ^ 2 / 2) * Real.exp (M ^ 2 * (∑ i ∈ s, ‖w i‖ ^ 2) / 2) := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, Finset.sum_insert hj]; congr 1; ring

lemma pow_six_le_cosh (t : ℝ) : t ^ 6 ≤ 1440 * Real.cosh t := by
  have h1 := Real.pow_div_factorial_le_exp (x := |t|) (abs_nonneg t) 6
  have h2 : Real.exp |t| ≤ 2 * Real.cosh t := by
    rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|t|)]
  have h3 : |t| ^ 6 = t ^ 6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [h3] at h1
  have h4 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h4, div_le_iff₀ (by norm_num)] at h1
  linarith

end UniformPhaseLift
