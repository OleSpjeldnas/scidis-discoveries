import UniformPhaseLift.LinAlg
import UniformPhaseLift.Final

/-!
# Statement of the affirmative branch

Coded diffraction patterns with random masks: the admissible laws, the lifted operator, calibrated PhaseLift
uniqueness, and the main theorem.
-/

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal ComplexOrder

namespace UniformPhaseLift

/-- Admissible mask laws for `(n, M)`. -/
structure Admissible (n : ℕ) (M : ℝ) (μ : Measure ℂ) : Prop where
  prob : IsProbabilityMeasure μ
  symm : μ.map (fun z => -z) = μ
  mean : ∫ z, z ∂μ = 0
  second : ∫ z, ‖z‖ ^ 2 ∂μ = 1
  fourth : ∫ z, ‖z‖ ^ 4 ∂μ = 2
  bounded : ∀ᵐ z ∂μ, ‖z‖ ≤ M
  pseudo : Even n → ∫ z, z ^ 2 ∂μ = 0

/-- `f_k (j) = exp (2πi jk/n)`. -/
noncomputable def fvec (n : ℕ) (k : Fin n) : Fin n → ℂ :=
  fun j => Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / n)

/-- `D_l = diag (d_{l,0}, …, d_{l,n-1})`. -/
def mask {L n : ℕ} (d : Fin L × Fin n → ℂ) (l : Fin L) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j => d (l, j)

/-- `A(Z)_{l,k} = f_k^* D_l Z D_l^* f_k`. -/
noncomputable def lifted {L n : ℕ} (d : Fin L × Fin n → ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) (l : Fin L)
    (k : Fin n) : ℂ :=
  star (fvec n k) ⬝ᵥ ((mask d l * Z * (mask d l)ᴴ) *ᵥ fvec n k)

/-- For every unit `x`, the only PSD `Z` with trace one and `A(Z) = A(x x^*)` is `x x^*`. -/
def UniformUniqueness {L n : ℕ} (d : Fin L × Fin n → ℂ) : Prop :=
  ∀ x : Fin n → ℂ, ∑ j, ‖x j‖ ^ 2 = 1 →
    {Z : Matrix (Fin n) (Fin n) ℂ | Z.PosSemidef ∧ Z.trace = 1 ∧
      ∀ l k, lifted d Z l k = lifted d (vecMulVec x (star x)) l k} = {vecMulVec x (star x)}

lemma star_E (n : ℕ) (j k : Fin n) : star (E n j k) = fvec n k j := by
  rw [E, fvec, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
  ring

/-- Row vectors of the lifted operator. -/
noncomputable def row {L n : ℕ} (d : Fin L × Fin n → ℂ) (r : Fin L × Fin n) : Fin n → ℂ :=
  fun j => star (d (r.1, j) * E n j r.2)

lemma lifted_eq {L n : ℕ} (d : Fin L × Fin n → ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) (l : Fin L) (k : Fin n) :
    lifted d Z l k = star (row d (l, k)) ⬝ᵥ (Z *ᵥ row d (l, k)) := by
  have h1 : (mask d l)ᴴ *ᵥ fvec n k = row d (l, k) := by
    ext j
    simp only [mask, diagonal_conjTranspose, mulVec_diagonal, row, star_mul', star_E, Pi.star_apply]
  have h2 : star (fvec n k) ᵥ* mask d l = star (row d (l, k)) := by
    rw [← h1, star_mulVec, conjTranspose_conjTranspose]
  unfold lifted
  rw [← mulVec_mulVec, ← mulVec_mulVec, h1, dotProduct_mulVec, h2]

lemma ip_row {X : Type*} {L n : ℕ} (v : X → ℂ) (x : Fin L × Fin n → X) (u : Fin n → ℂ) (l : Fin L) (k : Fin n) :
    ip (row (fun p => v (x p)) (l, k)) u = S v u Finset.univ x l k := by
  rw [ip_eq]; unfold S row
  exact Finset.sum_congr rfl fun j _ => by rw [star_star]; ring

/-- **Theorem (affirmative branch).** For every `M ≥ √2` there is `C > 0` depending only on `M` such that for all
`n ≥ 2`, `ω ≥ 1`, `L ≥ C ω log n` and every admissible mask law, with probability at least `1 - n^{-ω}`
calibrated PhaseLift recovers all unit signals simultaneously. The probability is that of a measurable event
contained in the uniqueness event. -/
theorem uniform_phaselift :
    ∀ M : ℝ, √2 ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ ω : ℝ, 1 ≤ ω → ∀ L : ℕ, C * ω * Real.log n ≤ L →
        ∀ μ : Measure ℂ, Admissible n M μ →
          ∃ G : Set (Fin L × Fin n → ℂ), MeasurableSet G ∧ G ⊆ {d | UniformUniqueness d} ∧
            1 - (n : ℝ) ^ (-ω) ≤ (Measure.pi (fun _ : Fin L × Fin n => μ)).real G := by
  classical
  intro M hM2
  have hM : 1 ≤ M := (Real.one_le_sqrt.2 (by norm_num)).trans hM2
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨C, hC, s, hmain⟩ := uniform_separation hM
  refine ⟨C, hC, ?_⟩
  intro n hn ω hω L hL μ hμ
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨hLp, hmain⟩ := hmain n hn ω hω L hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLp
  have := hμ.prob
  -- pass to the closed disc
  let X := Metric.closedBall (0 : ℂ) M
  let v : X → ℂ := Subtype.val
  have hball : MeasurableSet (Metric.closedBall (0 : ℂ) M) := Metric.isClosed_closedBall.measurableSet
  set ν : Measure X := μ.comap Subtype.val with hν
  have hmap : ν.map v = μ := by
    rw [hν, map_comap_subtype_coe hball]
    exact Measure.restrict_eq_self_of_ae_mem (hμ.bounded.mono fun z hz => by simpa using hz)
  have hvm : Measurable v := measurable_subtype_coe
  have hνp : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have h1 : μ univ = 1 := measure_univ
    rw [← hmap, Measure.map_apply hvm MeasurableSet.univ] at h1
    exact h1
  have hint : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℂ → F), AEStronglyMeasurable f μ →
      ∫ x, f (v x) ∂ν = ∫ z, f z ∂μ := by
    intro F _ _ f hf
    rw [← hmap] at hf
    conv_rhs => rw [← hmap]
    exact (integral_map hvm.aemeasurable hf).symm
  have hsq : Integrable (fun x => v x ^ 2) ν := by
    refine Integrable.of_bound (hvm.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2) 2
  set κ : ℂ := ∫ x, v x ^ 2 ∂ν with hκdef
  have hlaw : Law ν v M κ := by
    refine ⟨hM, hvm, fun x => mem_closedBall_zero_iff.1 x.2, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      rw [hint f hf.aestronglyMeasurable, hint (fun z => f (-z)) (hf.comp measurable_neg).aestronglyMeasurable]
      conv_rhs => rw [← hμ.symm]
      rw [integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable]
    · rw [hint (fun z => ‖z‖ ^ 2) (by fun_prop)]; exact hμ.second
    · rw [hint (fun z => ‖z‖ ^ 4) (by fun_prop)]; exact hμ.fourth
    · intro g
      have h1 := integral_re (𝕜 := ℂ) (hsq.const_mul g)
      simp only [RCLike.re_eq_complex_re] at h1
      rw [h1, integral_const_mul]
    · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [norm_pow]
      rw [hint (fun z => ‖z‖ ^ 2) (by fun_prop)]; exact hμ.second
  have hκ : Even n → κ = 0 := by
    intro he
    rw [hκdef, hint (fun z => z ^ 2) (by fun_prop)]; exact hμ.pseudo he
  obtain ⟨B, hBm, hBP, hB⟩ := hmain X ν v κ hlaw continuous_subtype_val hκ
  -- a measurable retraction onto the disc
  let ρ : ℂ → X := fun z => if h : z ∈ Metric.closedBall (0 : ℂ) M then ⟨z, h⟩ else ⟨0, Metric.mem_closedBall_self hM0⟩
  have hρ : Measurable ρ :=
    Measurable.dite (f := fun z : Metric.closedBall (0 : ℂ) M => z) measurable_id measurable_const hball
  have hρv : ∀ x : X, ρ (v x) = x := fun x => by
    have : v x ∈ Metric.closedBall (0 : ℂ) M := x.2
    exact dite_eq_left this
  have hvρ : ∀ z ∈ Metric.closedBall (0 : ℂ) M, v (ρ z) = z := fun z hz => by
    exact congrArg v (dite_eq_left hz)
  let R : (Fin L × Fin n → ℂ) → (Fin L × Fin n → X) := fun d p => ρ (d p)
  have hR : Measurable R := measurable_pi_iff.2 fun p => hρ.comp (measurable_pi_apply p)
  let G : Set (Fin L × Fin n → ℂ) := (Set.pi univ fun _ => Metric.closedBall (0 : ℂ) M) ∩ R ⁻¹' Bᶜ
  have hG : MeasurableSet G := (MeasurableSet.univ_pi fun _ => hball).inter (hR hBm.compl)
  refine ⟨G, hG, ?_, ?_⟩
  · rintro d ⟨hd1, hd2⟩ x hx
    have hdv : (fun p => v (R d p)) = d := funext fun p => hvρ _ (hd1 p (mem_univ p))
    ext Z
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hZ, htr, hA⟩
      refine unique_of_separating (row d) ?_ x Z hx hZ htr fun r => ?_
      · intro y hy
        obtain ⟨h1, h2⟩ := hB (R d) hd2 y hy
        have hw : (0 : ℝ) < L * n := by positivity
        have hrow : ∀ u l k, ip (row d (l, k)) u = S v u Finset.univ (R d) l k := by
          intro u l k
          rw [← ip_row, hdv]
        have hform : ∀ u, ∑ r : Fin L × Fin n, qt s (S v y Finset.univ (R d) r.1 r.2) / (L * n)
              * ‖ip (row d r) u‖ ^ 2
            = avg fun l k => qt s (S v y Finset.univ (R d) l k) * ‖S v u Finset.univ (R d) l k‖ ^ 2 := by
          intro u
          rw [Fintype.sum_prod_type]
          unfold avg
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun k _ => by rw [hrow]; ring
        refine ⟨fun r => qt s (S v y Finset.univ (R d) r.1 r.2) / (L * n),
          fun r => div_nonneg (qt_nonneg _ _) hw.le, ?_, ?_⟩
        · rw [hform]; exact h1
        · intro u hu hyu
          rw [hform]
          refine h2 u hu ?_
          have h3 : star (ip y u) = 0 := by rw [hyu, star_zero]
          rw [ip_conj, ip_eq] at h3
          rw [← h3]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      · have := hA r.1 r.2
        rwa [lifted_eq, lifted_eq] at this
    · rintro rfl
      refine ⟨posSemidef_vecMulVec_self_star x, ?_, fun _ _ => rfl⟩
      rw [trace_vecMulVec, dotProduct]
      have e : ∀ j, x j * star x j = ((‖x j‖ ^ 2 : ℝ) : ℂ) := fun j => by
        rw [← Complex.normSq_eq_norm_sq]; exact Complex.mul_conj _
      simp_rw [e]
      rw [← Complex.ofReal_sum, hx]; simp
  · have hpi : (P (Fin L × Fin n) ν).map (fun x p => v (x p)) = Measure.pi (fun _ : Fin L × Fin n => μ) := by
      have : ∀ _ : Fin L × Fin n, SigmaFinite (ν.map v) := fun _ => by rw [hmap]; infer_instance
      have := Measure.pi_map_pi (μ := fun _ : Fin L × Fin n => ν) (f := fun _ => v) fun _ => hvm.aemeasurable
      rw [this]; simp only [hmap]
    have hVm : Measurable fun (x : Fin L × Fin n → X) p => v (x p) :=
      measurable_pi_iff.2 fun p => hvm.comp (measurable_pi_apply p)
    have hpre : (fun (x : Fin L × Fin n → X) p => v (x p)) ⁻¹' G = Bᶜ := by
      ext x
      have h1 : R (fun p => v (x p)) = x := funext fun p => hρv _
      simp only [G, mem_preimage, mem_inter_iff, h1]
      exact ⟨fun h => h.2, fun h => ⟨fun p _ => (x p).2, h⟩⟩
    rw [← hpi, map_measureReal_apply hVm hG, hpre, probReal_compl_eq_one_sub hBm]
    have h2 : (P (Fin L × Fin n) ν).real B ≤ (n : ℝ) ^ (-ω) := by
      rw [Real.rpow_def_of_pos hnr]
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBP
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h3
      refine h3.trans (le_of_eq ?_)
      congr 1; ring
    linarith

end UniformPhaseLift
