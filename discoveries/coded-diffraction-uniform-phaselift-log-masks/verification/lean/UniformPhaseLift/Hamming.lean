import UniformPhaseLift.Prob
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace UniformPhaseLift

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

open scoped Classical in
/-- Number of coordinates of `T` where `x` and `a` differ. -/
noncomputable def ndiff {ι X : Type*} (T : Finset ι) (x a : ι → X) : ℕ :=
  (T.filter fun i => x i ≠ a i).card

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace X] in
lemma ndiff_le_card (T : Finset ι) (x a : ι → X) : ndiff T x a ≤ T.card := by
  classical
  unfold ndiff; exact Finset.card_filter_le _ _

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace X] in
lemma ndiff_le_iff (T : Finset ι) (x a : ι → X) (m : ℕ) :
    ndiff T x a ≤ m ↔ ∃ S ∈ T.powerset.filter (fun S => S.card ≤ m), ∀ i ∈ T, i ∉ S → x i = a i := by
  classical
  constructor
  · intro h
    refine ⟨T.filter fun i => x i ≠ a i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.filter_subset, true_and]
      exact h
    · intro i hi hn
      by_contra hne
      exact hn (Finset.mem_filter.2 ⟨hi, hne⟩)
  · rintro ⟨S, hS, h⟩
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    refine (Finset.card_le_card ?_).trans hS.2
    intro i hi
    simp only [Finset.mem_filter] at hi
    by_contra hn
    exact hi.2 (h i hi.1 hn)

variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
lemma isClosed_ndiff (T : Finset ι) (m : ℕ) :
    IsClosed {p : (ι → X) × (ι → X) | ndiff T p.1 p.2 ≤ m} := by
  have : {p : (ι → X) × (ι → X) | ndiff T p.1 p.2 ≤ m}
      = ⋃ S ∈ (T.powerset.filter (fun S => S.card ≤ m) : Finset (Finset ι)),
          {p | ∀ i ∈ T, i ∉ S → p.1 i = p.2 i} := by
    ext p
    simp only [mem_ofPred_eq, ndiff_le_iff, mem_iUnion, exists_prop]
  rw [this]
  refine isClosed_biUnion_finset fun S _ => ?_
  simp only [ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd)

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X] in
lemma isClosed_enlarge (T : Finset ι) {A : Set (ι → X)} (hA : IsClosed A) (m : ℕ) :
    IsClosed {x | ∃ a ∈ A, ndiff T x a ≤ m} := by
  have h : IsCompact ({p : (ι → X) × (ι → X) | ndiff T p.1 p.2 ≤ m} ∩ {p | p.2 ∈ A}) :=
    ((isClosed_ndiff T m).inter (hA.preimage continuous_snd)).isCompact
  have h2 := (h.image continuous_fst).isClosed
  convert h2 using 1
  ext x
  simp only [mem_ofPred_eq, mem_image, mem_inter_iff, Prod.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h2, h1⟩, fun ⟨a, h1, h2⟩ => ⟨a, h2, h1⟩⟩

variable (ν : Measure X) [IsProbabilityMeasure ν]

/-- If a closed set has probability at least one half, all but an `exp (-H)` fraction of points are within
Hamming distance `2 √(V H)` of it, where `V` bounds the number of active coordinates. -/
theorem hamming_enlarge (T : Finset ι) {A : Set (ι → X)} (hA : IsClosed A)
    (hhalf : ENNReal.ofReal (1 / 2) ≤ P ι ν A) {V H : ℝ} (hV0 : 0 < V) (hTV : (T.card : ℝ) ≤ V) (hH : 1 ≤ H) :
    P ι ν {x | ¬ ∃ a ∈ A, (ndiff T x a : ℝ) ≤ 2 * √(V * H)} ≤ ENNReal.ofReal (Real.exp (-H)) := by
  classical
  have hne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at hhalf
    have : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := by simp
    exact absurd hhalf (not_le.2 this)
  set ρ : (ι → X) → ℕ := fun x => sInf {m | ∃ a ∈ A, ndiff T x a = m} with hρ
  have hset : ∀ x, {m | ∃ a ∈ A, ndiff T x a = m}.Nonempty := fun x => by
    obtain ⟨a, ha⟩ := hne; exact ⟨_, a, ha, rfl⟩
  have hatt : ∀ x, ∃ a ∈ A, ndiff T x a = ρ x := fun x => Nat.sInf_mem (hset x)
  have hle : ∀ x, ∀ a ∈ A, ρ x ≤ ndiff T x a := fun x a ha => Nat.sInf_le ⟨a, ha, rfl⟩
  have hmeas : Measurable ρ := by
    refine measurable_of_Iic fun m => ?_
    have : ρ ⁻¹' Iic m = {x | ∃ a ∈ A, ndiff T x a ≤ m} := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
      constructor
      · intro h; obtain ⟨a, ha, h'⟩ := hatt x; exact ⟨a, ha, h'.trans_le h⟩
      · rintro ⟨a, ha, h⟩; exact (hle x a ha).trans h
    rw [this]; exact (isClosed_enlarge T hA m).measurableSet
  set f : (ι → X) → ℝ := fun x => (ρ x : ℝ) with hf
  have hfm : Measurable f := measurable_from_nat.comp hmeas
  have hfb : Bdd f := ⟨T.card, fun x => by
    obtain ⟨a, _, h⟩ := hatt x
    simp only [hf, Nat.abs_cast, ← h]; exact_mod_cast ndiff_le_card T x a⟩
  set c : ι → ℝ := fun j => if j ∈ T then 1 else 0 with hc
  have hone : ∀ x j v v', f (Function.update x j v) - f (Function.update x j v') ≤ c j := by
    intro x j v v'
    obtain ⟨a, ha, h⟩ := hatt (Function.update x j v')
    have h1 := hle (Function.update x j v) a ha
    have h2 : (ndiff T (Function.update x j v) a : ℝ) ≤ ndiff T (Function.update x j v') a + c j := by
      by_cases hj : j ∈ T
      · simp only [hc, hj, ite_true]
        have : ndiff T (Function.update x j v) a ≤ ndiff T (Function.update x j v') a + 1 := by
          refine (Finset.card_le_card (t := insert j (T.filter fun i => Function.update x j v' i ≠ a i))
            ?_).trans (Finset.card_insert_le _ _)
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_insert] at hi ⊢
          by_cases hij : i = j
          · exact Or.inl hij
          · right; simpa [Function.update_of_ne hij] using hi
        exact_mod_cast this
      · simp only [hc, hj, ite_false, add_zero]
        have : ndiff T (Function.update x j v) a = ndiff T (Function.update x j v') a := by
          unfold ndiff
          congr 1
          refine Finset.filter_congr fun i hi => ?_
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          simp [Function.update_of_ne hij]
        rw [this]
    have h1' : (ρ (Function.update x j v) : ℝ) ≤ ndiff T (Function.update x j v) a := by exact_mod_cast h1
    simp only [hf, ← h]; linarith
  have hd : ∀ x j v v', |f (Function.update x j v) - f (Function.update x j v')| ≤ c j :=
    fun x j v v' => abs_sub_le_iff.2 ⟨hone x j v v', hone x j v' v⟩
  have hsum : ∑ j, c j ^ 2 ≤ V := by
    refine le_trans (le_of_eq ?_) hTV
    simp [hc, Finset.sum_ite_mem]
  set m := ∫ y, f y ∂(P ι ν) with hm
  have hm0 : 0 ≤ m := integral_nonneg fun x => Nat.cast_nonneg _
  -- the mean is at most `0.6 √V`
  have hmean : 2 * m ^ 2 / V ≤ Real.log 2 := by
    have h1 := mcdiarmid ν (f := fun x => - f x) hfm.neg
      (by obtain ⟨B, h⟩ := hfb; exact ⟨B, by simpa using h⟩) (c := c)
      (fun x j v v' => by rw [← abs_neg]; convert hd x j v v' using 2; ring) hsum hV0 hm0
    have h2 : A ⊆ {x | m ≤ -f x - ∫ y, -f y ∂(P ι ν)} := by
      intro x hx
      have h0 : ρ x = 0 := by
        have := hle x x hx
        simpa [ndiff] using this
      simp only [mem_ofPred_eq, integral_neg, hf, h0]
      simp [hm, hf]
    have h3 := (hhalf.trans (measure_mono h2)).trans h1
    rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h3
    have h4 := Real.log_le_log (by norm_num) h3
    rw [Real.log_exp, one_div, Real.log_inv] at h4
    have : -2 * m ^ 2 / V = -(2 * m ^ 2 / V) := by ring
    linarith
  have hm2 : m ≤ 0.6 * √V := by
    have : m ^ 2 ≤ (0.6 * √V) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hV0.le]
      rw [div_le_iff₀ hV0] at hmean
      nlinarith [Real.log_two_lt_d9]
    exact (abs_le_of_sq_le_sq' this (by positivity)).2
  have hs0 : 0 ≤ √(V * H) := Real.sqrt_nonneg _
  have hVH : √V ≤ √(V * H) := Real.sqrt_le_sqrt (by nlinarith)
  have hfin := mcdiarmid ν hfm hfb hd hsum hV0 (t := √(V * H)) hs0
  refine (measure_mono ?_).trans (hfin.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  · intro x hx
    simp only [mem_ofPred_eq, not_exists, not_and, not_le] at hx ⊢
    obtain ⟨a, ha, h⟩ := hatt x
    have := hx a ha
    rw [h] at this
    simp only [hf]; simp only [hf] at hm2 hm
    have hm' : ∫ y, (ρ y : ℝ) ∂(P ι ν) ≤ 0.6 * √V := by rw [← hm]; exact hm2
    linarith
  · rw [Real.sq_sqrt (by positivity)]
    rw [div_le_iff₀ hV0]; nlinarith

end UniformPhaseLift
