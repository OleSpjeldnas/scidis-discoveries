import UniformPhaseLift.Block
import UniformPhaseLift.Moments

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace UniformPhaseLift

/-- Bounded trigonometric surrogate for `‖w‖^2`. -/
noncomputable def qt (s : ℝ) (w : ℂ) : ℝ := 2 * s ^ 2 * (2 - Real.cos (w.re / s) - Real.cos (w.im / s))

lemma qt_nonneg (s : ℝ) (w : ℂ) : 0 ≤ qt s w := by
  unfold qt
  have := Real.cos_le_one (w.re / s); have := Real.cos_le_one (w.im / s)
  exact mul_nonneg (by positivity) (by linarith)

lemma qt_le (s : ℝ) (w : ℂ) : qt s w ≤ 8 * s ^ 2 := by
  unfold qt
  have := Real.neg_one_le_cos (w.re / s); have := Real.neg_one_le_cos (w.im / s)
  nlinarith [sq_nonneg s]

lemma qt_le_sq {s : ℝ} (hs : 0 < s) (w : ℂ) : qt s w ≤ ‖w‖ ^ 2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := w.re / s)
  have h2 := Real.one_sub_sq_div_two_le_cos (x := w.im / s)
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold qt
  calc _ ≤ 2 * s ^ 2 * ((w.re / s) ^ 2 / 2 + (w.im / s) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp

lemma sq_sub_qt_le {s : ℝ} (hs : 0 < s) (w : ℂ) : ‖w‖ ^ 2 - qt s w ≤ ‖w‖ ^ 4 / s ^ 2 := by
  have h1 := (abs_le.1 (abs_cos_sub (w.re / s))).2
  have h2 := (abs_le.1 (abs_cos_sub (w.im / s))).2
  have e : ‖w‖ ^ 4 = (w.re ^ 2 + w.im ^ 2) ^ 2 := by
    rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e, Complex.sq_norm, Complex.normSq_apply]
  have h3 : w.re * w.re + w.im * w.im - qt s w
      = 2 * s ^ 2 * ((Real.cos (w.re / s) - (1 - (w.re / s) ^ 2 / 2))
        + (Real.cos (w.im / s) - (1 - (w.im / s) ^ 2 / 2))) := by
    unfold qt; field_simp; ring
  rw [h3]
  calc _ ≤ 2 * s ^ 2 * ((w.re / s) ^ 4 / 2 + (w.im / s) ^ 4 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (w.re ^ 4 + w.im ^ 4) / s ^ 2 := by field_simp
    _ ≤ _ := by gcongr; nlinarith [mul_nonneg (sq_nonneg w.re) (sq_nonneg w.im)]

variable {X : Type*} {v : X → ℂ} {L n : ℕ}

lemma S_smul (c : ℂ) (y : Fin n → ℂ) (A : Finset (Fin n)) (x : Fin L × Fin n → X) (l : Fin L) (k : Fin n) :
    S v (fun j => c * y j) A x l k = c * S v y A x l k := by
  unfold S; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

lemma S_add (y u : Fin n → ℂ) (A : Finset (Fin n)) (x : Fin L × Fin n → X) (l : Fin L) (k : Fin n) :
    S v (fun j => y j + u j) A x l k = S v y A x l k + S v u A x l k := by
  unfold S; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring

lemma S_sub (y u : Fin n → ℂ) (A : Finset (Fin n)) (x : Fin L × Fin n → X) (l : Fin L) (k : Fin n) :
    S v (fun j => y j - u j) A x l k = S v y A x l k - S v u A x l k := by
  unfold S; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring

/-- the vectors whose real parts give `Re ŷ / s` and `Im ŷ / s`. -/
noncomputable def ra (s : ℝ) (y : Fin n → ℂ) : Fin n → ℂ := fun j => ((1 / s : ℝ) : ℂ) * y j
noncomputable def ia (s : ℝ) (y : Fin n → ℂ) : Fin n → ℂ := fun j => (((1 / s : ℝ) : ℂ) * -Complex.I) * y j

lemma re_ra (s : ℝ) (y : Fin n → ℂ) (x : Fin L × Fin n → X) (l : Fin L) (k : Fin n) :
    (S v (ra s y) Finset.univ x l k).re = (S v y Finset.univ x l k).re / s := by
  unfold ra; rw [S_smul, Complex.re_ofReal_mul]; ring

lemma re_ia (s : ℝ) (y : Fin n → ℂ) (x : Fin L × Fin n → X) (l : Fin L) (k : Fin n) :
    (S v (ia s y) Finset.univ x l k).re = (S v y Finset.univ x l k).im / s := by
  unfold ia; rw [S_smul, mul_assoc, Complex.re_ofReal_mul]; simp; ring

/-- `d` satisfies the uniform law at accuracy `δ` for energies up to `ρ`. -/
def Unif [MeasurableSpace X] (ν : Measure X) (v : X → ℂ) (ρ δ : ℝ) (d : Fin L × Fin n → X) : Prop :=
  ∀ y : Fin n → ℂ, ∑ j, ‖y j‖ ^ 2 ≤ ρ →
    |cav v y Finset.univ d - ∫ x, cav (L := L) v y Finset.univ x ∂(P (Fin L × Fin n) ν)| ≤ δ

/-- Average of `qt s ŷ`. -/
noncomputable def Q1 (v : X → ℂ) (s : ℝ) (y : Fin n → ℂ) (x : Fin L × Fin n → X) : ℝ :=
  avg fun l k => qt s (S v y Finset.univ x l k)

/-- Average of `qt s ŷ * qt r û`. -/
noncomputable def Q2 (v : X → ℂ) (s r : ℝ) (y u : Fin n → ℂ) (x : Fin L × Fin n → X) : ℝ :=
  avg fun l k => qt s (S v y Finset.univ x l k) * qt r (S v u Finset.univ x l k)

/-- average of a product of two cosines. -/
noncomputable def cc (v : X → ℂ) (y u : Fin n → ℂ) (x : Fin L × Fin n → X) : ℝ :=
  (cav v (fun j => y j + u j) Finset.univ x + cav v (fun j => y j - u j) Finset.univ x) / 2

lemma cc_eq (y u : Fin n → ℂ) (x : Fin L × Fin n → X) :
    cc v y u x = avg fun l k => Real.cos (S v y Finset.univ x l k).re * Real.cos (S v u Finset.univ x l k).re := by
  unfold cc cav
  rw [← avg_add, div_eq_inv_mul, ← avg_const_mul]
  have : ∀ l k, (2 : ℝ)⁻¹ * (Real.cos (S v (fun j => y j + u j) Finset.univ x l k).re
      + Real.cos (S v (fun j => y j - u j) Finset.univ x l k).re)
      = Real.cos (S v y Finset.univ x l k).re * Real.cos (S v u Finset.univ x l k).re := by
    intro l k
    rw [S_add, S_sub, Complex.add_re, Complex.sub_re, Real.cos_add, Real.cos_sub]; ring
  simp only [this]

lemma Q1_eq (hL : 0 < L) (hn : 0 < n) (s : ℝ) (y : Fin n → ℂ) (x : Fin L × Fin n → X) :
    Q1 v s y x = 2 * s ^ 2 * (2 - cav v (ra s y) Finset.univ x - cav v (ia s y) Finset.univ x) := by
  unfold Q1 qt cav
  simp only [re_ra, re_ia]
  rw [avg_const_mul, avg_sub, avg_sub, avg_const hL hn]

lemma Q2_eq (hL : 0 < L) (hn : 0 < n) (s r : ℝ) (y u : Fin n → ℂ) (x : Fin L × Fin n → X) :
    Q2 v s r y u x = 4 * s ^ 2 * r ^ 2 * (4 - 2 * cav v (ra s y) Finset.univ x - 2 * cav v (ia s y) Finset.univ x
      - 2 * cav v (ra r u) Finset.univ x - 2 * cav v (ia r u) Finset.univ x
      + cc v (ra s y) (ra r u) x + cc v (ra s y) (ia r u) x + cc v (ia s y) (ra r u) x
      + cc v (ia s y) (ia r u) x) := by
  rw [cc_eq, cc_eq, cc_eq, cc_eq]
  unfold Q2 qt cav
  simp only [re_ra, re_ia]
  simp only [← avg_const_mul]
  nth_rewrite 2 [← avg_const hL hn (4 : ℝ)]
  simp only [← avg_sub, ← avg_add, ← avg_const_mul]
  congr 1; ext l k; ring

lemma mass_ra {s : ℝ} (hs : 1 ≤ s) {y : Fin n → ℂ} (hy : ∑ j, ‖y j‖ ^ 2 = 1) : ∑ j, ‖ra s y j‖ ^ 2 ≤ 1 := by
  unfold ra
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, hy, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_one]
  exact pow_le_one₀ (by positivity) (by rw [div_le_one (by linarith)]; exact hs)

lemma mass_ia {s : ℝ} (hs : 1 ≤ s) {y : Fin n → ℂ} (hy : ∑ j, ‖y j‖ ^ 2 = 1) : ∑ j, ‖ia s y j‖ ^ 2 ≤ 1 := by
  unfold ia
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, hy, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_one,
    norm_neg, Complex.norm_I]
  exact pow_le_one₀ (by positivity) (by rw [div_le_one (by linarith)]; exact hs)

lemma mass_add {y u : Fin n → ℂ} (hy : ∑ j, ‖y j‖ ^ 2 ≤ 1) (hu : ∑ j, ‖u j‖ ^ 2 ≤ 1) :
    ∑ j, ‖y j + u j‖ ^ 2 ≤ 4 ∧ ∑ j, ‖y j - u j‖ ^ 2 ≤ 4 := by
  have key : ∀ a b c : ℝ, 0 ≤ c → c ≤ a + b → c ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    intro a b c hc h
    have := pow_le_pow_left₀ hc h 2
    nlinarith [sq_nonneg (a - b)]
  have e : ∑ j, (2 * ‖y j‖ ^ 2 + 2 * ‖u j‖ ^ 2) ≤ 4 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
  exact ⟨(Finset.sum_le_sum fun j _ => key _ _ _ (norm_nonneg _) (norm_add_le _ _)).trans e,
    (Finset.sum_le_sum fun j _ => key _ _ _ (norm_nonneg _) (norm_sub_le _ _)).trans e⟩

variable [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {M : ℝ} {κ : ℂ}

lemma integrable_cav (hv : Measurable v) (y : Fin n → ℂ) :
    Integrable (cav (L := L) v y Finset.univ) (P (Fin L × Fin n) ν) :=
  integrable_of_bdd (measurable_cav hv _ _) ⟨1, fun x => abs_cav_le _ _ _⟩

lemma Q1_close (hv : Measurable v) (hL : 0 < L) (hn : 0 < n) {s δ : ℝ} (hs : 1 ≤ s) {d : Fin L × Fin n → X}
    (hd : Unif ν v 4 δ d) {y : Fin n → ℂ} (hy : ∑ j, ‖y j‖ ^ 2 = 1) :
    |Q1 v s y d - ∫ x, Q1 (L := L) v s y x ∂(P (Fin L × Fin n) ν)| ≤ 4 * s ^ 2 * δ := by
  have h1 := hd _ ((mass_ra hs hy).trans (by norm_num))
  have h2 := hd _ ((mass_ia hs hy).trans (by norm_num))
  have i1 := integrable_cav (L := L) (ν := ν) hv (ra s y)
  have i2 := integrable_cav (L := L) (ν := ν) hv (ia s y)
  simp_rw [Q1_eq hL hn]
  have i3 : Integrable (fun x => 2 - cav (L := L) v (ra s y) Finset.univ x) (P (Fin L × Fin n) ν) :=
    (integrable_const _).sub i1
  rw [integral_const_mul, integral_sub i3 i2, integral_sub (integrable_const _) i1]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s ^ 2)]
  have : 4 * s ^ 2 * δ = 2 * s ^ 2 * (2 * δ) := by ring
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma cc_close (hv : Measurable v) {δ : ℝ} {d : Fin L × Fin n → X}
    (hd : Unif ν v 4 δ d) {y u : Fin n → ℂ} (hy : ∑ j, ‖y j‖ ^ 2 ≤ 1) (hu : ∑ j, ‖u j‖ ^ 2 ≤ 1) :
    |cc v y u d - ∫ x', cc (L := L) v y u x' ∂(P (Fin L × Fin n) ν)| ≤ δ := by
  obtain ⟨h1, h2⟩ := mass_add hy hu
  have h1 := hd _ h1
  have h2 := hd _ h2
  unfold cc
  rw [integral_div, integral_add (integrable_cav hv _) (integrable_cav hv _)]
  rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma integrable_cc (hv : Measurable v) (y u : Fin n → ℂ) :
    Integrable (cc (L := L) v y u) (P (Fin L × Fin n) ν) :=
  ((integrable_cav hv _).add (integrable_cav hv _)).div_const 2

lemma Q2_close (hv : Measurable v) (hL : 0 < L) (hn : 0 < n) {s r δ : ℝ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    {d : Fin L × Fin n → X} (hd : Unif ν v 4 δ d) {y u : Fin n → ℂ} (hy : ∑ j, ‖y j‖ ^ 2 = 1)
    (hu : ∑ j, ‖u j‖ ^ 2 = 1) :
    |Q2 v s r y u d - ∫ x, Q2 (L := L) v s r y u x ∂(P (Fin L × Fin n) ν)| ≤ 48 * s ^ 2 * r ^ 2 * δ := by
  have a1 := mass_ra hs hy; have a2 := mass_ia hs hy; have a3 := mass_ra hr hu; have a4 := mass_ia hr hu
  have h1 := hd _ (a1.trans (by norm_num)); have h2 := hd _ (a2.trans (by norm_num))
  have h3 := hd _ (a3.trans (by norm_num)); have h4 := hd _ (a4.trans (by norm_num))
  have k1 := cc_close hv hd a1 a3; have k2 := cc_close hv hd a1 a4
  have k3 := cc_close hv hd a2 a3; have k4 := cc_close hv hd a2 a4
  have i1 := (integrable_cav (L := L) (ν := ν) hv (ra s y)).const_mul 2
  have i2 := (integrable_cav (L := L) (ν := ν) hv (ia s y)).const_mul 2
  have i3 := (integrable_cav (L := L) (ν := ν) hv (ra r u)).const_mul 2
  have i4 := (integrable_cav (L := L) (ν := ν) hv (ia r u)).const_mul 2
  have j1 := integrable_cc (L := L) (ν := ν) hv (ra s y) (ra r u)
  have j2 := integrable_cc (L := L) (ν := ν) hv (ra s y) (ia r u)
  have j3 := integrable_cc (L := L) (ν := ν) hv (ia s y) (ra r u)
  have j4 := integrable_cc (L := L) (ν := ν) hv (ia s y) (ia r u)
  simp_rw [Q2_eq hL hn]
  have m1 := (integrable_const (μ := P (Fin L × Fin n) ν) (4 : ℝ)).sub i1
  have m2 := m1.sub i2; have m3 := m2.sub i3; have m4 := m3.sub i4
  have m5 := m4.add j1; have m6 := m5.add j2; have m7 := m6.add j3
  rw [integral_const_mul, integral_add (by exact m7) j4, integral_add (by exact m6) j3,
    integral_add (by exact m5) j2, integral_add (by exact m4) j1, integral_sub (by exact m3) i4,
    integral_sub (by exact m2) i3, integral_sub (by exact m1) i2, integral_sub (integrable_const _) i1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * s ^ 2 * r ^ 2)]
  have : 48 * s ^ 2 * r ^ 2 * δ = 4 * s ^ 2 * r ^ 2 * (12 * δ) := by ring
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, k1.1, k1.2, k2.1, k2.2, k3.1,
    k3.2, k4.1, k4.2]

/-- integrals of averages of continuous functions of two transforms. -/
lemma integral_avg (h : Law ν v M κ) {F : ℂ → ℂ → ℝ} (hF : Continuous fun p : ℂ × ℂ => F p.1 p.2)
    (y u : Fin n → ℂ) :
    Integrable (fun x : Fin L × Fin n → X =>
        avg fun l k => F (S v y Finset.univ x l k) (S v u Finset.univ x l k)) (P (Fin L × Fin n) ν) ∧
    ∫ x : Fin L × Fin n → X, (avg fun l k => F (S v y Finset.univ x l k) (S v u Finset.univ x l k))
        ∂(P (Fin L × Fin n) ν)
      = avg fun l k => ∫ x : Fin L × Fin n → X,
          F (S v y Finset.univ x l k) (S v u Finset.univ x l k) ∂(P (Fin L × Fin n) ν) := by
  have hi : ∀ l k, Integrable (fun x : Fin L × Fin n → X =>
      F (S v y Finset.univ x l k) (S v u Finset.univ x l k)) (P (Fin L × Fin n) ν) := by
    intro l k
    simp_rw [S_eq_lin]
    exact integrable_lin2 h hF _ _ _
  constructor
  · unfold avg
    exact (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => hi l k).div_const _
  · unfold avg
    rw [integral_div, integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => hi l k]
    congr 1
    exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun k _ => hi l k

/-- The averaged fourth moment is isotropic: `‖y‖²‖u‖² + |⟨u, y⟩|²`. -/
theorem avg_fourth (h : Law ν v M κ) (hκ : Even n → κ = 0) (hL : 0 < L) (hn : 0 < n) (y u : Fin n → ℂ) :
    ∫ x : Fin L × Fin n → X, (avg fun l k => ‖S v y Finset.univ x l k‖ ^ 2 * ‖S v u Finset.univ x l k‖ ^ 2)
        ∂(P (Fin L × Fin n) ν)
      = (∑ j, ‖y j‖ ^ 2) * (∑ j, ‖u j‖ ^ 2) + ‖∑ j, y j * star (u j)‖ ^ 2 := by
  rw [(integral_avg h (F := fun a b => ‖a‖ ^ 2 * ‖b‖ ^ 2) (by fun_prop) y u).2]
  have h1 : ∀ (l : Fin L) k, ∫ x : Fin L × Fin n → X,
      ‖S v y Finset.univ x l k‖ ^ 2 * ‖S v u Finset.univ x l k‖ ^ 2 ∂(P (Fin L × Fin n) ν)
      = ((∑ j, ‖y j‖ ^ 2) * (∑ j, ‖u j‖ ^ 2) + ‖∑ j, y j * star (u j)‖ ^ 2)
        + ‖κ‖ ^ 2 * (‖∑ j, E n j k ^ 2 * (y j * u j)‖ ^ 2 - ∑ j, ‖y j * u j‖ ^ 2) := by
    intro l k
    simp_rw [S_eq_lin]
    rw [fourth_moment h]
    simp only [Finset.sum_product, Finset.sum_singleton]
    have e1 : ∀ j, E n j k * y j * star (E n j k * u j) = y j * star (u j) := by
      intro j
      have : E n j k * star (E n j k) = 1 := by
        have h2 : E n j k * star (E n j k) = ((Complex.normSq (E n j k) : ℝ) : ℂ) := Complex.mul_conj _
        rw [h2, Complex.normSq_eq_norm_sq, norm_E]; simp
      rw [star_mul']; linear_combination (y j * star (u j)) * this
    have e2 : ∀ j, E n j k * y j * (E n j k * u j) = E n j k ^ 2 * (y j * u j) := fun j => by ring
    simp only [e1, e2, norm_mul, norm_pow, norm_E, one_mul, one_pow]
  simp_rw [h1]
  rw [avg_add, avg_const hL hn, avg_const_mul, avg_sub, avg_const hL hn]
  rcases Nat.even_or_odd n with he | ho
  · rw [hκ he]; simp
  · have h5 := parseval hn 2 (fun j j' h => not_dvd_two ho j j' h) Finset.univ (fun j => y j * u j)
    have h6 : (avg fun (_ : Fin L) k => ‖∑ j, E n j k ^ 2 * (y j * u j)‖ ^ 2) = ∑ j, ‖y j * u j‖ ^ 2 := by
      unfold avg
      simp only [h5]
      have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h6]; ring

/-- Sixth moment of each entry of the transform of a unit vector. -/
lemma sixth_moment (h : Law ν v M κ) {y : Fin n → ℂ} (hy : ∑ j, ‖y j‖ ^ 2 = 1) (l : Fin L) (k : Fin n) :
    ∫ x : Fin L × Fin n → X, ‖S v y Finset.univ x l k‖ ^ 6 ∂(P (Fin L × Fin n) ν)
      ≤ 11520 * Real.exp (M ^ 2 / 2) := by
  have hcosh := Real.continuous_cosh
  have key : ∀ w : Fin n → ℂ, ∑ j, ‖w j‖ ^ 2 = 1 →
      ∫ x : Fin L × Fin n → X, Real.cosh (S v w Finset.univ x l k).re ∂(P (Fin L × Fin n) ν)
        ≤ Real.exp (M ^ 2 / 2) := by
    intro w hw
    simp_rw [S_eq_lin]
    refine (integral_cosh_lin h _ _).trans (le_of_eq ?_)
    simp [norm_E, hw]
  have hi : ∀ w : Fin n → ℂ, Integrable (fun x : Fin L × Fin n → X =>
      Real.cosh (S v w Finset.univ x l k).re) (P (Fin L × Fin n) ν) := by
    intro w
    simp_rw [S_eq_lin]
    exact integrable_lin2 h (F := fun a _ => Real.cosh a.re)
      (hcosh.comp (Complex.continuous_re.comp continuous_fst)) _ _ (fun _ => 0)
  have hw : ∑ j, ‖-Complex.I * y j‖ ^ 2 = 1 := by simpa using hy
  have h1 := key y hy
  have h2 := key (fun j => -Complex.I * y j) hw
  have i1 := hi y
  have i2 := hi (fun j => -Complex.I * y j)
  have hpt : ∀ x : Fin L × Fin n → X, ‖S v y Finset.univ x l k‖ ^ 6
      ≤ 5760 * Real.cosh (S v y Finset.univ x l k).re
        + 5760 * Real.cosh (S v (fun j => -Complex.I * y j) Finset.univ x l k).re := by
    intro x
    set w := S v y Finset.univ x l k
    have e1 : (S v (fun j => -Complex.I * y j) Finset.univ x l k).re = w.im := by rw [S_smul]; simp [w]
    rw [e1]
    have e2 : ‖w‖ ^ 6 = (w.re ^ 2 + w.im ^ 2) ^ 3 := by
      rw [show ‖w‖ ^ 6 = (‖w‖ ^ 2) ^ 3 by ring, Complex.sq_norm, Complex.normSq_apply]; ring
    have a1 := pow_six_le_cosh w.re
    have a2 := pow_six_le_cosh w.im
    rw [e2]
    have a3 : (w.re ^ 2 + w.im ^ 2) ^ 3 ≤ 4 * (w.re ^ 6 + w.im ^ 6) := by
      have h0 : 0 ≤ w.re ^ 2 := sq_nonneg _
      have h0' : 0 ≤ w.im ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg (add_nonneg h0 h0') (sq_nonneg (w.re ^ 2 - w.im ^ 2))]
    linarith
  calc _ ≤ ∫ x : Fin L × Fin n → X, (5760 * Real.cosh (S v y Finset.univ x l k).re
        + 5760 * Real.cosh (S v (fun j => -Complex.I * y j) Finset.univ x l k).re) ∂(P (Fin L × Fin n) ν) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
          ((i1.const_mul _).add (i2.const_mul _)) (Filter.Eventually.of_forall hpt)
    _ ≤ _ := by
        rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
        linarith

lemma continuous_qt (s : ℝ) : Continuous (qt s) := by unfold qt; fun_prop

lemma mean_Q2_le (h : Law ν v M κ) (hκ : Even n → κ = 0) (hL : 0 < L) (hn : 0 < n) {s r : ℝ} (hs : 0 < s)
    (hr : 0 < r) {y u : Fin n → ℂ} (hy : ∑ j, ‖y j‖ ^ 2 = 1) (hu : ∑ j, ‖u j‖ ^ 2 = 1)
    (hyu : ∑ j, y j * star (u j) = 0) : ∫ x, Q2 (L := L) v s r y u x ∂(P (Fin L × Fin n) ν) ≤ 1 := by
  have h1 := avg_fourth (L := L) h hκ hL hn y u
  rw [hy, hu, hyu] at h1
  have c1 := continuous_qt s; have c2 := continuous_qt r
  have i1 : Integrable (Q2 (L := L) v s r y u) (P (Fin L × Fin n) ν) :=
    (integral_avg (L := L) h (F := fun a b => qt s a * qt r b)
      ((c1.comp continuous_fst).mul (c2.comp continuous_snd)) y u).1
  have i2 := (integral_avg (L := L) h (F := fun a b => ‖a‖ ^ 2 * ‖b‖ ^ 2) (by fun_prop) y u).1
  have h3 : ∀ x : Fin L × Fin n → X, Q2 v s r y u x
      ≤ avg fun l k => ‖S v y Finset.univ x l k‖ ^ 2 * ‖S v u Finset.univ x l k‖ ^ 2 :=
    fun x => avg_mono fun l k =>
      mul_le_mul (qt_le_sq hs _) (qt_le_sq hr _) (qt_nonneg _ _) (sq_nonneg _)
  have h4 := integral_mono i1 i2 h3
  rw [h1] at h4
  simpa using h4

lemma mean_Q2_ge (h : Law ν v M κ) (hκ : Even n → κ = 0) (hL : 0 < L) (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {y : Fin n → ℂ} (hy : ∑ j, ‖y j‖ ^ 2 = 1) :
    2 - 2 * (11520 * Real.exp (M ^ 2 / 2)) / s ^ 2 ≤ ∫ x, Q2 (L := L) v s s y y x ∂(P (Fin L × Fin n) ν) := by
  have h1 := avg_fourth (L := L) h hκ hL hn y y
  have hyy : ∑ j, y j * star (y j) = 1 := by
    have e : ∀ j, y j * star (y j) = ((‖y j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [← Complex.normSq_eq_norm_sq]; exact Complex.mul_conj _
    simp_rw [e]; rw [← Complex.ofReal_sum, hy]; simp
  rw [hy, hyy] at h1
  have c1 := continuous_qt s
  have i1 : Integrable (Q2 (L := L) v s s y y) (P (Fin L × Fin n) ν) :=
    (integral_avg (L := L) h (F := fun a b => qt s a * qt s b)
      ((c1.comp continuous_fst).mul (c1.comp continuous_snd)) y y).1
  have i2 := (integral_avg (L := L) h (F := fun a b => ‖a‖ ^ 2 * ‖b‖ ^ 2) (by fun_prop) y y).1
  obtain ⟨i3, e3⟩ := integral_avg (L := L) h (F := fun a _ => ‖a‖ ^ 6) (by fun_prop) y y
  have h6 : ∫ x : Fin L × Fin n → X, (avg fun l k => ‖S v y Finset.univ x l k‖ ^ 6) ∂(P (Fin L × Fin n) ν)
      ≤ 11520 * Real.exp (M ^ 2 / 2) := by
    rw [e3]
    exact (avg_mono fun l k => sixth_moment h hy l k).trans (le_of_eq (avg_const hL hn _))
  have hpt : ∀ x : Fin L × Fin n → X,
      (avg fun l k => ‖S v y Finset.univ x l k‖ ^ 2 * ‖S v y Finset.univ x l k‖ ^ 2)
        - 2 / s ^ 2 * (avg fun l k => ‖S v y Finset.univ x l k‖ ^ 6)
      ≤ Q2 v s s y y x := by
    intro x
    rw [← avg_const_mul, ← avg_sub]
    refine avg_mono fun l k => ?_
    set w := S v y Finset.univ x l k
    have a1 := sq_sub_qt_le hs w
    have a2 := qt_nonneg s w
    have a3 : 0 ≤ ‖w‖ ^ 2 := by positivity
    have a4 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 * ‖w‖ ^ 2 by positivity)
    have e : 2 * ‖w‖ ^ 2 * (‖w‖ ^ 4 / s ^ 2) = 2 / s ^ 2 * ‖w‖ ^ 6 := by ring
    nlinarith [sq_nonneg (‖w‖ ^ 2 - qt s w)]
  have h7 := integral_mono (i2.sub (i3.const_mul (2 / s ^ 2))) i1 hpt
  have h8 : ∫ x : Fin L × Fin n → X,
      ((avg fun l k => ‖S v y Finset.univ x l k‖ ^ 2 * ‖S v y Finset.univ x l k‖ ^ 2)
        - 2 / s ^ 2 * (avg fun l k => ‖S v y Finset.univ x l k‖ ^ 6)) ∂(P (Fin L × Fin n) ν)
      = 2 - 2 / s ^ 2 * ∫ x : Fin L × Fin n → X,
          (avg fun l k => ‖S v y Finset.univ x l k‖ ^ 6) ∂(P (Fin L × Fin n) ν) := by
    rw [integral_sub i2 (i3.const_mul _), h1, integral_const_mul]; norm_num
  have h9 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 / s ^ 2 by positivity)
  have h10 : 2 / s ^ 2 * (11520 * Real.exp (M ^ 2 / 2)) = 2 * (11520 * Real.exp (M ^ 2 / 2)) / s ^ 2 := by ring
  rw [h10] at h9
  refine le_trans ?_ h7
  refine le_trans ?_ (le_of_eq h8.symm)
  linarith

lemma mean_Q1_ge (h : Law ν v M κ) (hκ : Even n → κ = 0) (hL : 0 < L) (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {u : Fin n → ℂ} (hu : ∑ j, ‖u j‖ ^ 2 = 1) :
    1 - 2 / r ^ 2 ≤ ∫ x, Q1 (L := L) v r u x ∂(P (Fin L × Fin n) ν) := by
  have h1 := avg_fourth (L := L) h hκ hL hn u u
  have huu : ∑ j, u j * star (u j) = 1 := by
    have e : ∀ j, u j * star (u j) = ((‖u j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [← Complex.normSq_eq_norm_sq]; exact Complex.mul_conj _
    simp_rw [e]; rw [← Complex.ofReal_sum, hu]; simp
  rw [hu, huu] at h1
  have c1 := continuous_qt r
  have i1 : Integrable (Q1 (L := L) v r u) (P (Fin L × Fin n) ν) :=
    (integral_avg (L := L) h (F := fun a _ => qt r a) (c1.comp continuous_fst) u u).1
  have i2 := (integral_avg (L := L) h (F := fun a b => ‖a‖ ^ 2 * ‖b‖ ^ 2) (by fun_prop) u u).1
  obtain ⟨i3, e3⟩ := integral_avg (L := L) h (F := fun a _ => ‖a‖ ^ 2) (by fun_prop) u u
  have h2 : ∫ x : Fin L × Fin n → X, (avg fun l k => ‖S v u Finset.univ x l k‖ ^ 2) ∂(P (Fin L × Fin n) ν) = 1 := by
    rw [e3]
    have : ∀ (l : Fin L) k, ∫ x : Fin L × Fin n → X, ‖S v u Finset.univ x l k‖ ^ 2 ∂(P (Fin L × Fin n) ν) = 1 := by
      intro l k
      simp_rw [S_eq_lin]
      rw [second_moment h]
      simp [norm_E, hu]
    simp only [this]; exact avg_const hL hn _
  have hpt : ∀ x : Fin L × Fin n → X, (avg fun l k => ‖S v u Finset.univ x l k‖ ^ 2)
        - 1 / r ^ 2 * (avg fun l k => ‖S v u Finset.univ x l k‖ ^ 2 * ‖S v u Finset.univ x l k‖ ^ 2)
      ≤ Q1 v r u x := by
    intro x
    rw [← avg_const_mul, ← avg_sub]
    refine avg_mono fun l k => ?_
    have a1 := sq_sub_qt_le hr (S v u Finset.univ x l k)
    have e : ‖S v u Finset.univ x l k‖ ^ 4 / r ^ 2
        = 1 / r ^ 2 * (‖S v u Finset.univ x l k‖ ^ 2 * ‖S v u Finset.univ x l k‖ ^ 2) := by ring
    linarith
  have h7 := integral_mono (i3.sub (i2.const_mul (1 / r ^ 2))) i1 hpt
  refine le_trans (le_of_eq ?_) h7
  have h8 : ∫ x : Fin L × Fin n → X, ((avg fun l k => ‖S v u Finset.univ x l k‖ ^ 2)
        - 1 / r ^ 2 * (avg fun l k => ‖S v u Finset.univ x l k‖ ^ 2 * ‖S v u Finset.univ x l k‖ ^ 2))
        ∂(P (Fin L × Fin n) ν) = 1 - 2 / r ^ 2 := by
    rw [integral_sub i3 (i2.const_mul _), h2, integral_const_mul, h1]; norm_num; ring
  exact h8.symm

end UniformPhaseLift
