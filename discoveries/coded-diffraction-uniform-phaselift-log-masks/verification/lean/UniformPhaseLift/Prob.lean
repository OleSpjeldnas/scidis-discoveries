import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Finite product measures: resampling a block, McDiarmid's inequality, Hamming enlargement. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace UniformPhaseLift

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

/-- `x` on the block `T`, `w` off it. -/
def merge (T : Finset ι) (w x : ι → X) : ι → X := fun i => if i ∈ T then x i else w i

omit [Fintype ι] [MeasurableSpace X] in
@[simp] lemma merge_mem {T : Finset ι} {w x : ι → X} {i : ι} (h : i ∈ T) : merge T w x i = x i := by
  simp [merge, h]

omit [Fintype ι] [MeasurableSpace X] in
@[simp] lemma merge_not_mem {T : Finset ι} {w x : ι → X} {i : ι} (h : i ∉ T) :
    merge T w x i = w i := by simp [merge, h]

omit [Fintype ι] in
lemma measurable_merge (T : Finset ι) :
    Measurable (fun p : (ι → X) × (ι → X) => merge T p.1 p.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i ∈ T
  · simp only [merge, h, ite_true]; exact (measurable_pi_apply i).comp measurable_snd
  · simp only [merge, h, ite_false]; exact (measurable_pi_apply i).comp measurable_fst

variable (ν : Measure X) [IsProbabilityMeasure ν]

/-- The product law. -/
noncomputable abbrev P (ι : Type*) [Fintype ι] (ν : Measure X) : Measure (ι → X) :=
  Measure.pi (fun _ : ι => ν)

lemma measurePreserving_merge (T : Finset ι) :
    MeasurePreserving (fun p : (ι → X) × (ι → X) => merge T p.1 p.2)
      ((P ι ν).prod (P ι ν)) (P ι ν) := by
  refine ⟨measurable_merge T, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_merge T) (MeasurableSet.univ_pi hs)]
  have : (fun p : (ι → X) × (ι → X) => merge T p.1 p.2) ⁻¹' (Set.pi univ s)
      = (Set.pi univ fun i => if i ∈ T then univ else s i) ×ˢ
        (Set.pi univ fun i => if i ∈ T then s i else univ) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases hi : i ∈ T <;> simp [hi]
      · simpa [hi] using h i
      · simpa [hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ T
      · simpa [hi] using h2 i
      · simpa [hi] using h1 i
  rw [this, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T <;> simp [hi]

/-- Bounded measurable functions. -/
def Bdd {Ω : Type*} (f : Ω → ℝ) : Prop := ∃ B, ∀ x, |f x| ≤ B

lemma integrable_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hb : Bdd f) : Integrable f μ := by
  obtain ⟨B, hB⟩ := hb
  exact Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

lemma integral_merge (T : Finset ι) {f : (ι → X) → ℝ} (hf : Measurable f) (hb : Bdd f) :
    ∫ w, ∫ x, f (merge T w x) ∂(P ι ν) ∂(P ι ν) = ∫ x, f x ∂(P ι ν) := by
  have hmp := measurePreserving_merge (ι := ι) ν T
  have hi : Integrable (fun p : (ι → X) × (ι → X) => f (merge T p.1 p.2))
      ((P ι ν).prod (P ι ν)) :=
    integrable_of_bdd (hf.comp (measurable_merge T)) (by obtain ⟨B, h⟩ := hb; exact ⟨B, fun _ => h _⟩)
  rw [← integral_prod _ hi]
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

/-- If every section over the block `T` has probability at most `ε`, so has the event. -/
lemma measure_le_of_sections (T : Finset ι) {B : Set (ι → X)} (hB : MeasurableSet B) {ε : ℝ≥0∞}
    (h : ∀ w, P ι ν {x | merge T w x ∈ B} ≤ ε) : P ι ν B ≤ ε := by
  have hmp := measurePreserving_merge (ι := ι) ν T
  rw [← hmp.measure_preimage hB.nullMeasurableSet, Measure.prod_apply (hmp.measurable hB)]
  calc _ ≤ ∫⁻ _, ε ∂(P ι ν) := lintegral_mono fun w => h w
    _ = ε := by simp

omit [Fintype ι] [MeasurableSpace X] in
lemma merge_singleton (j : ι) (w x : ι → X) : merge {j} w x = Function.update w j (x j) := by
  ext i; by_cases h : i = j
  · subst h; simp
  · simp [merge, h]

lemma integral_update (j : ι) {f : (ι → X) → ℝ} (hf : Measurable f) (hb : Bdd f) :
    ∫ w, ∫ v, f (Function.update w j v) ∂ν ∂(P ι ν) = ∫ x, f x ∂(P ι ν) := by
  rw [← integral_merge ν {j} hf hb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [merge_singleton]
  have hev := (measurePreserving_eval (fun _ : ι => ν) j)
  have hm : Measurable fun v => f (Function.update w j v) := hf.comp (measurable_update w)
  have h1 := integral_map (μ := P ι ν) hev.measurable.aemeasurable
    (f := fun v => f (Function.update w j v)) hm.aestronglyMeasurable
  rw [hev.map_eq] at h1
  exact h1

omit [MeasurableSpace X] [Fintype ι] in
lemma const_of_update_inv [Finite ι] {f : (ι → X) → ℝ} (h : ∀ x j v, f (Function.update x j v) = f x)
    (x y : ι → X) : f x = f y := by
  classical
  have := Fintype.ofFinite ι
  have : ∀ s : Finset ι, f (merge s x y) = f x := by
    intro s
    induction s using Finset.induction_on with
    | empty => congr 1
    | insert a s ha ih =>
      rw [← ih, ← h (merge s x y) a (y a)]
      congr 1; ext i
      by_cases hi : i = a
      · subst hi; simp
      · by_cases his : i ∈ s <;> simp [merge, hi, his]
  rw [← this Finset.univ]; congr 1; ext i; simp

lemma measurable_integral_update (j : ι) {f : (ι → X) → ℝ} (hf : Measurable f) :
    Measurable fun x => ∫ v, f (Function.update x j v) ∂ν := by
  have : Measurable fun p : (ι → X) × X => f (Function.update p.1 j p.2) :=
    hf.comp measurable_update'
  exact (this.stronglyMeasurable.integral_prod_right').measurable

lemma abs_integral_le_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
    (Filter.Eventually.of_forall fun x => by simpa using hB x)
  simpa using this

lemma mgf_mcdiarmid (c : ι → ℝ) (t : ℝ) (s : Finset ι) :
    ∀ f : (ι → X) → ℝ, Measurable f → Bdd f →
      (∀ x j v v', |f (Function.update x j v) - f (Function.update x j v')| ≤ c j) →
      (∀ j ∉ s, ∀ x v, f (Function.update x j v) = f x) →
      ∫ x, Real.exp (t * (f x - ∫ y, f y ∂(P ι ν))) ∂(P ι ν)
        ≤ Real.exp (t ^ 2 * (∑ j ∈ s, c j ^ 2) / 8) := by
  induction s using Finset.induction_on with
  | empty =>
    intro f hf hb _ hinv
    have hne : Nonempty (ι → X) := nonempty_of_isProbabilityMeasure (P ι ν)
    obtain ⟨x0⟩ := hne
    have hc : ∀ x, f x = f x0 := fun x =>
      const_of_update_inv (fun x j v => hinv j (by simp) x v) x x0
    simp [hc]
  | insert a s ha ih =>
    intro f hf hb hd hinv
    obtain ⟨B, hB⟩ := hb
    set g : (ι → X) → ℝ := fun x => ∫ v, f (Function.update x a v) ∂ν with hg
    have hgm : Measurable g := measurable_integral_update ν a hf
    have hgB : ∀ x, |g x| ≤ B := fun x => abs_integral_le_of_bdd fun v => hB _
    have hEg : ∫ y, g y ∂(P ι ν) = ∫ y, f y ∂(P ι ν) := integral_update ν a hf ⟨B, hB⟩
    have hsec : ∀ x : ι → X, Measurable fun v => f (Function.update x a v) :=
      fun x => hf.comp (measurable_update x)
    have hgd : ∀ x j v v', |g (Function.update x j v) - g (Function.update x j v')| ≤ c j := by
      intro x j v v'
      by_cases hja : j = a
      · subst hja
        simp only [hg, Function.update_idem, sub_self, abs_zero]
        exact (abs_nonneg _).trans (hd x j v v')
      · simp only [hg]
        rw [← integral_sub (integrable_of_bdd (hsec _) ⟨B, fun _ => hB _⟩)
          (integrable_of_bdd (hsec _) ⟨B, fun _ => hB _⟩)]
        refine abs_integral_le_of_bdd fun u => ?_
        rw [Function.update_comm hja, Function.update_comm hja]
        exact hd _ _ _ _
    have hginv : ∀ j ∉ s, ∀ x v, g (Function.update x j v) = g x := by
      intro j hj x v
      by_cases hja : j = a
      · subst hja; simp [hg]
      · simp only [hg]
        congr 1; ext u
        rw [Function.update_comm hja]
        exact hinv j (by simp [hja, hj]) _ _
    have hmain := ih g hgm ⟨B, hgB⟩ hgd hginv
    set m := ∫ y, f y ∂(P ι ν) with hm
    rw [hEg] at hmain
    have hbexp : Bdd fun x => Real.exp (t * (f x - m)) := by
      refine ⟨Real.exp (|t| * (B + |m|)), fun x => ?_⟩
      rw [Real.abs_exp]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hB x])) (abs_nonneg _)
    have hmexp : Measurable fun x => Real.exp (t * (f x - m)) := by fun_prop
    rw [← integral_update ν a hmexp hbexp]
    have hpt : ∀ x, ∫ v, Real.exp (t * (f (Function.update x a v) - m)) ∂ν
        ≤ Real.exp (t ^ 2 * c a ^ 2 / 8) * Real.exp (t * (g x - m)) := by
      intro x
      obtain ⟨v0⟩ := nonempty_of_isProbabilityMeasure ν
      set φ : X → ℝ := fun v => f (Function.update x a v)
      have hbd : BddBelow (range φ) := ⟨-B, by rintro _ ⟨v, rfl⟩; exact (abs_le.1 (hB _)).1⟩
      have : Nonempty X := ⟨v0⟩
      have hIcc : ∀ᵐ v ∂ν, φ v ∈ Icc (⨅ v, φ v) ((⨅ v, φ v) + c a) := by
        refine Filter.Eventually.of_forall fun v => ⟨ciInf_le hbd v, ?_⟩
        have : φ v - c a ≤ ⨅ v, φ v := le_ciInf fun v' => by
          have := (abs_le.1 (hd x a v v')).2
          simp only [φ]; linarith
        linarith
      have hsg := hasSubgaussianMGF_of_mem_Icc (hsec x).aemeasurable hIcc
      have := hsg.mgf_le t
      simp only [mgf] at this
      have he : ∀ v, Real.exp (t * (φ v - m))
          = Real.exp (t * (φ v - ∫ v, φ v ∂ν)) * Real.exp (t * (g x - m)) := by
        intro v; rw [← Real.exp_add]; congr 1; simp only [hg, φ]; ring
      simp only [φ] at he this ⊢
      simp_rw [he]
      rw [integral_mul_const]
      refine mul_le_mul_of_nonneg_right (this.trans (Real.exp_le_exp.2 (le_of_eq ?_)))
        (Real.exp_pos _).le
      simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm,
        Real.norm_eq_abs, NNReal.coe_ofNat, div_pow, sq_abs]
      ring
    have hbexpg : Bdd fun x => Real.exp (t * (g x - m)) := by
      refine ⟨Real.exp (|t| * (B + |m|)), fun x => ?_⟩
      rw [Real.abs_exp]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hgB x])) (abs_nonneg _)
    calc _ ≤ ∫ x, Real.exp (t ^ 2 * c a ^ 2 / 8) * Real.exp (t * (g x - m)) ∂(P ι ν) := by
          refine integral_mono (integrable_of_bdd (measurable_integral_update ν a hmexp) ?_)
            ((integrable_of_bdd (by fun_prop) hbexpg).const_mul _) hpt
          obtain ⟨B', h'⟩ := hbexp
          exact ⟨B', fun x => abs_integral_le_of_bdd fun v => h' _⟩
      _ ≤ Real.exp (t ^ 2 * c a ^ 2 / 8) * Real.exp (t ^ 2 * (∑ j ∈ s, c j ^ 2) / 8) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, Finset.sum_insert ha]; congr 1; ring

/-- McDiarmid's inequality (one-sided), with any positive upper bound `V` for the variance proxy. -/
theorem mcdiarmid {f : (ι → X) → ℝ} (hf : Measurable f) (hb : Bdd f) {c : ι → ℝ} {V t : ℝ}
    (hd : ∀ x j v v', |f (Function.update x j v) - f (Function.update x j v')| ≤ c j)
    (hV : ∑ j, c j ^ 2 ≤ V) (hV0 : 0 < V) (ht : 0 ≤ t) :
    P ι ν {x | t ≤ f x - ∫ y, f y ∂(P ι ν)} ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / V)) := by
  have h := mgf_mcdiarmid ν c (4 * t / V) Finset.univ f hf hb hd (by simp)
  set m := ∫ y, f y ∂(P ι ν) with hm
  have hbexp : Bdd fun x => Real.exp (4 * t / V * (f x - m)) := by
    obtain ⟨B, hB⟩ := hb
    refine ⟨Real.exp (|4 * t / V| * (B + |m|)), fun x => ?_⟩
    rw [Real.abs_exp]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hB x])) (abs_nonneg _)
  have hch := measure_ge_le_exp_mul_mgf (μ := P ι ν) (X := fun x => f x - m) (t := 4 * t / V) t
    (by positivity) (integrable_of_bdd (by fun_prop) hbexp)
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le]
  refine hch.trans ?_
  calc _ ≤ Real.exp (-(4 * t / V) * t) * Real.exp ((4 * t / V) ^ 2 * V / 8) := by
        refine mul_le_mul_of_nonneg_left (h.trans (Real.exp_le_exp.2 ?_)) (Real.exp_pos _).le
        gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; field_simp; ring

theorem mcdiarmid_two {f : (ι → X) → ℝ} (hf : Measurable f) (hb : Bdd f) {c : ι → ℝ} {V t : ℝ}
    (hd : ∀ x j v v', |f (Function.update x j v) - f (Function.update x j v')| ≤ c j)
    (hV : ∑ j, c j ^ 2 ≤ V) (hV0 : 0 < V) (ht : 0 ≤ t) :
    P ι ν {x | t ≤ |f x - ∫ y, f y ∂(P ι ν)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / V)) := by
  have h1 := mcdiarmid ν hf hb hd hV hV0 ht
  have h2 := mcdiarmid ν (f := fun x => - f x) hf.neg
    (by obtain ⟨B, h⟩ := hb; exact ⟨B, by simpa using h⟩) (c := c)
    (fun x j v v' => by rw [← abs_neg]; convert hd x j v v' using 2; ring) hV hV0 ht
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h1 h2))
  intro x hx
  rcases le_abs.1 (show t ≤ |f x - ∫ y, f y ∂(P ι ν)| from hx) with h | h
  · exact Or.inl h
  · right
    show t ≤ -f x - ∫ y, -f y ∂(P ι ν)
    rw [integral_neg]; linarith

end UniformPhaseLift
