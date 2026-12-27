import UniformPhaseLift.Model

/-!
# Non-vacuity

An explicit admissible law, valid for every `n` and every `M ≥ √2`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace UniformPhaseLift

/-- Weighted five point law: `0` with mass `1/2`, and `a, -a, b, -b` with mass `1/8` each. -/
noncomputable def five (a b : ℂ) : Measure ℂ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + ((1 / 8 : ℝ≥0∞) • Measure.dirac a
    + ((1 / 8 : ℝ≥0∞) • Measure.dirac (-a) + ((1 / 8 : ℝ≥0∞) • Measure.dirac b
    + (1 / 8 : ℝ≥0∞) • Measure.dirac (-b))))

/-- The erasure / quaternary law: mass `1/2` at `0` and `1/8` at each of `√2 · {1, -1, i, -i}`. -/
noncomputable def quat : Measure ℂ := five ((√2 : ℝ) : ℂ) (((√2 : ℝ) : ℂ) * Complex.I)

lemma integral_five {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : ℂ → F)
    (a b : ℂ) : ∫ z, f z ∂(five a b) = (1 / 2 : ℝ) • f 0 + ((1 / 8 : ℝ) • f a + ((1 / 8 : ℝ) • f (-a)
      + ((1 / 8 : ℝ) • f b + (1 / 8 : ℝ) • f (-b)))) := by
  have h2 : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  have h8 : (1 / 8 : ℝ≥0∞) ≠ ∞ := by simp
  have t2 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
  have t8 : (1 / 8 : ℝ≥0∞).toReal = 1 / 8 := by simp
  unfold five
  generalize (1 / 2 : ℝ≥0∞) = c2 at *
  generalize (1 / 8 : ℝ≥0∞) = c8 at *
  have hi : ∀ (c : ℝ≥0∞) (p : ℂ), c ≠ ∞ → Integrable f (c • Measure.dirac p) := fun c p hc =>
    (integrable_dirac (by simp)).smul_measure hc
  have i4 := (hi c8 b h8).add_measure (hi c8 (-b) h8)
  have i3 := (hi c8 (-a) h8).add_measure i4
  have i2 := (hi c8 a h8).add_measure i3
  rw [integral_add_measure (hi c2 0 h2) i2, integral_add_measure (hi c8 a h8) i3,
    integral_add_measure (hi c8 (-a) h8) i4, integral_add_measure (hi c8 b h8) (hi c8 (-b) h8)]
  simp only [integral_smul_measure, integral_dirac, t2, t8]

lemma five_prob (a b : ℂ) : IsProbabilityMeasure (five a b) := by
  refine ⟨?_⟩
  have h : (five a b) univ = 1 / 2 + (1 / 8 + (1 / 8 + (1 / 8 + 1 / 8))) := by
    simp [five]
  rw [h, ← ENNReal.toReal_eq_one_iff, ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_add (by simp) (by simp)]
  norm_num

lemma five_symm (a b : ℂ) : (five a b).map (fun z => -z) = five a b := by
  have hneg : Measurable fun z : ℂ => -z := measurable_neg
  have hd : ∀ (c : ℝ≥0∞) (p : ℂ), (c • Measure.dirac p).map (fun z : ℂ => -z) = c • Measure.dirac (-p) := by
    intro c p
    rw [Measure.map_smul, Measure.map_dirac' hneg]
    exact hneg.aemeasurable
  unfold five
  rw [Measure.map_add _ _ hneg, Measure.map_add _ _ hneg, Measure.map_add _ _ hneg, Measure.map_add _ _ hneg,
    hd, hd, hd, hd, hd, neg_zero, neg_neg, neg_neg]
  rw [← add_assoc (_ • Measure.dirac (-a)), add_comm (_ • Measure.dirac (-a)),
    add_comm (_ • Measure.dirac (-b))]
  simp only [add_assoc, add_comm, add_left_comm]

/-- `quat` is admissible for every `n` and every `M ≥ √2`. -/
theorem quat_admissible (n : ℕ) {M : ℝ} (hM : √2 ≤ M) : Admissible n M quat := by
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : (√2 : ℝ) ^ 4 = 4 := by
    rw [show (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 by ring, hs]; norm_num
  have h0 : (0 : ℝ) ≤ M := (Real.sqrt_nonneg 2).trans hM
  have ha : ‖((√2 : ℝ) : ℂ)‖ = √2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have hb : ‖((√2 : ℝ) : ℂ) * Complex.I‖ = √2 := by rw [norm_mul, Complex.norm_I, mul_one, ha]
  have hab : (((√2 : ℝ) : ℂ) * Complex.I) ^ 2 = -((√2 : ℝ) : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq]; ring
  unfold quat
  generalize ((√2 : ℝ) : ℂ) * Complex.I = b at *
  generalize ((√2 : ℝ) : ℂ) = a at *
  refine ⟨five_prob a b, five_symm a b, ?_, ?_, ?_, ?_, fun _ => ?_⟩
  · rw [integral_five]; simp
  · rw [integral_five]
    simp only [norm_neg, ha, hb, norm_zero, hs, smul_eq_mul]; norm_num
  · rw [integral_five]
    simp only [norm_neg, ha, hb, norm_zero, hs4, smul_eq_mul]; norm_num
  · have hd : ∀ (c : ℝ≥0∞) (p : ℂ), ‖p‖ ≤ M → ∀ᵐ z ∂(c • Measure.dirac p), ‖z‖ ≤ M := by
      intro c p hp
      refine Measure.ae_smul_measure ?_ c
      rw [ae_dirac_iff (measurableSet_le measurable_norm measurable_const)]; exact hp
    unfold five
    simp only [ae_add_measure_iff]
    exact ⟨hd _ _ (by simpa using h0), hd _ _ (ha.trans_le hM), hd _ _ (by rw [norm_neg]; exact ha.trans_le hM),
      hd _ _ (hb.trans_le hM), hd _ _ (by rw [norm_neg]; exact hb.trans_le hM)⟩
  · rw [integral_five]
    simp only [neg_sq, hab]; simp

/-- **Non-vacuity.** One law is admissible for every `n` and every `M ≥ √2`. -/
theorem nonvacuity_witness : ∃ μ : Measure ℂ, ∀ (n : ℕ) (M : ℝ), √2 ≤ M → Admissible n M μ :=
  ⟨quat, fun n _ hM => quat_admissible n hM⟩

end UniformPhaseLift
