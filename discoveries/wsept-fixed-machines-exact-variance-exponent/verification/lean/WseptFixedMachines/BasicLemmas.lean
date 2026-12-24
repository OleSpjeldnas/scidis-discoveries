import WseptFixedMachines.Policy
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Basic scheduling lemmas: start/size independence, removal monotonicity, and tail-integral identities

- **Coordinate independence on `Measure.pi`**: `measure_prod_pi_inter_coord`,
  `setLIntegral_prod_pi_coord`.
- **Start/size independence**:
  - `l1_lintegral_mul_start_le`: `∫⁻_{S_j ≤ s} f(P_j) = ℙ(S_j ≤ s) * ∫⁻ f(P_j)`.
  - `l1_completion_expectation`: `E[C_j] = E[S_j] + μ_j`.
  - `l1_own_le_cost`, `l1_own_le_OPT`, `OPT_lt_top`, `OPT_pos_of_exists_w_pos`,
    `ae_all_started_of_cost_lt_top`.
- **Removal monotonicity**:
  - `subInstance`, `liftPolicy` (exact censored replay simulation using independent copies of
    removed jobs as idling!), `OPT_sub_le`.
- **R (equal-ratio reduction)**:
  - `listPolicy_prefix_eq`, `exists_wsept_order`, `wsept_cost_eq_abel`, `abel_le_OPT`.
- **Tail-integral identities**:
  - `Q_tstar_le_one`, `one_lt_Q_of_lt_tstar`, `integral_tailProb_Ioc`, `integral_Q_eq_sum_mean`,
    `Q_integrableOn`, `integral_uQ_eq_half_sum_second`, `uQ_integrableOn`, `integral_uQ_le_scv`.
-/

namespace WseptFixedMachines

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ## Coordinate independence on `ν ⊗ Measure.pi law` -/

section CoordIndep

variable {Ξ : Type*} [MeasurableSpace Ξ] {n : ℕ}

/-- Set `A ⊆ Ξ × (Fin n → ℝ≥0)` depends only on `ξ` and coordinates `k ∈ S`. -/
def SetDependsOn (S : Finset (Fin n)) (A : Set (Ξ × (Fin n → ℝ≥0))) : Prop :=
  ∀ ξ p₁ p₂, AgreeOn S p₁ p₂ → ((ξ, p₁) ∈ A ↔ (ξ, p₂) ∈ A)

lemma SetDependsOn.mono {S T : Finset (Fin n)} {A : Set (Ξ × (Fin n → ℝ≥0))}
    (h : SetDependsOn S A) (hST : S ⊆ T) : SetDependsOn T A :=
  fun ξ p₁ p₂ hag => h ξ p₁ p₂ fun k hk => hag k (hST hk)

lemma SetDependsOn.inter {S : Finset (Fin n)} {A B : Set (Ξ × (Fin n → ℝ≥0))}
    (hA : SetDependsOn S A) (hB : SetDependsOn S B) : SetDependsOn S (A ∩ B) :=
  fun ξ p₁ p₂ hag => and_congr (hA ξ p₁ p₂ hag) (hB ξ p₁ p₂ hag)

lemma SetDependsOn.univ {S : Finset (Fin n)} :
    SetDependsOn S (Set.univ : Set (Ξ × (Fin n → ℝ≥0))) :=
  fun _ _ _ _ => Iff.rfl

lemma lintegral_finset_sum_enn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- Factoring a single coordinate `j ∉ S` out of a set Lebesgue integral on `ν ⊗ Measure.pi law`. -/
theorem setLIntegral_prod_pi_coord (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (law : Fin n → Measure ℝ≥0) [∀ k, IsProbabilityMeasure (law k)]
    {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S)
    {A : Set (Ξ × (Fin n → ℝ≥0))} (hAm : MeasurableSet A) (hAd : SetDependsOn S A)
    {f : ℝ≥0 → ℝ≥0∞} (hfm : Measurable f) :
    ∫⁻ x in A, f (x.2 j) ∂(ν.prod (Measure.pi law)) =
      (ν.prod (Measure.pi law)) A * ∫⁻ y, f y ∂(law j) := by
  cases n with
  | zero => exact j.elim0
  | succ n' =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => ℝ≥0) j
    have hmp := measurePreserving_piFinSuccAbove law j
    let ψ : Ξ × (Fin (n' + 1) → ℝ≥0) ≃ᵐ (Ξ × (Fin n' → ℝ≥0)) × ℝ≥0 :=
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ξ) e).trans
        ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl Ξ) MeasurableEquiv.prodComm).trans
          (MeasurableEquiv.prodAssoc).symm)
    let μ' : Measure (Ξ × (Fin n' → ℝ≥0)) := ν.prod (Measure.pi fun k => law (j.succAbove k))
    have hψ : MeasurePreserving ψ (ν.prod (Measure.pi law)) (μ'.prod (law j)) := by
      refine (MeasurePreserving.prod (MeasurePreserving.id ν) hmp).trans ?_
      refine (MeasurePreserving.prod (MeasurePreserving.id ν) Measure.measurePreserving_swap).trans ?_
      exact (measurePreserving_prodAssoc _ _ _).symm
    have hψ_fst : ∀ x, (ψ x).1 = (x.1, j.removeNth x.2) := fun _ => rfl
    have hψ_snd : ∀ x, (ψ x).2 = x.2 j := fun _ => rfl
    -- Project A onto A' ⊆ Ξ × (Fin n' → ℝ≥0) using default 0 at coordinate j
    let A' : Set (Ξ × (Fin n' → ℝ≥0)) := {z | (z.1, j.insertNth 0 z.2) ∈ A}
    have hA'm : MeasurableSet A' := by
      have hcont : Measurable (fun z : Ξ × (Fin n' → ℝ≥0) => (z.1, j.insertNth (α := fun _ => ℝ≥0) (0 : ℝ≥0) z.2)) :=
        measurable_fst.prodMk (Measurable.of_eval fun k => by
          by_cases hk : k = j
          · subst hk; simp [Fin.insertNth_apply_same]
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
            simp only [Fin.insertNth_apply_succAbove]
            exact (measurable_pi_apply l).comp measurable_snd)
      exact hAm.preimage hcont
    have hpre : ψ ⁻¹' (A' ×ˢ Set.univ) = A := by
      ext ⟨ξ, p⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, hψ_fst, A', Set.mem_ofPred_eq]
      refine hAd ξ (j.insertNth 0 (j.removeNth p)) p ?_
      intro k hk
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
      simp [Fin.insertNth_apply_succAbove, Fin.removeNth]
    have hmeasA : (ν.prod (Measure.pi law)) A = μ' A' := by
      rw [← hpre, hψ.measure_preimage (hA'm.prod MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod, measure_univ, mul_one]
    have hlint : ∫⁻ x in A, f (x.2 j) ∂(ν.prod (Measure.pi law)) =
        ∫⁻ w in A' ×ˢ Set.univ, f w.2 ∂(μ'.prod (law j)) := by
      rw [← lintegral_indicator hAm, ← lintegral_indicator (hA'm.prod MeasurableSet.univ)]
      have heq : A.indicator (fun x : Ξ × (Fin (n' + 1) → ℝ≥0) => f (x.2 j)) =
          ((A' ×ˢ Set.univ).indicator (fun w : (Ξ × (Fin n' → ℝ≥0)) × ℝ≥0 => f w.2)) ∘ ψ := by
        funext x; dsimp [Function.comp]
        have hx : x ∈ A ↔ ψ x ∈ A' ×ˢ Set.univ := by rw [← hpre]; rfl
        by_cases h : x ∈ A
        · simp [h, hx.mp h, hψ_snd]
        · simp [h, (hx.not).mp h]
      rw [heq]
      exact hψ.lintegral_comp ((hfm.comp measurable_snd).indicator (hA'm.prod MeasurableSet.univ))
    rw [hlint, hmeasA, ← lintegral_indicator (hA'm.prod MeasurableSet.univ)]
    rw [lintegral_prod (fun w => (A' ×ˢ Set.univ).indicator (fun w => f w.2) w)
      ((hfm.comp measurable_snd).indicator (hA'm.prod MeasurableSet.univ)).aemeasurable]
    have hinner : ∀ z : Ξ × (Fin n' → ℝ≥0),
        ∫⁻ y, (A' ×ˢ Set.univ).indicator (fun w : (Ξ × (Fin n' → ℝ≥0)) × ℝ≥0 => f w.2) (z, y) ∂(law j) =
        A'.indicator (fun _ => ∫⁻ y, f y ∂(law j)) z := by
      intro z; by_cases hz : z ∈ A'
      · simp [hz]
      · simp [hz]
    simp_rw [hinner]
    rw [lintegral_indicator hA'm, setLIntegral_const, mul_comm]

/-- Specialization of `setLIntegral_prod_pi_coord` to the event `{x.2 j ∈ B}`. -/
theorem measure_prod_pi_inter_coord (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (law : Fin n → Measure ℝ≥0) [∀ k, IsProbabilityMeasure (law k)]
    {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S)
    {A : Set (Ξ × (Fin n → ℝ≥0))} (hAm : MeasurableSet A) (hAd : SetDependsOn S A)
    {B : Set ℝ≥0} (hBm : MeasurableSet B) :
    (ν.prod (Measure.pi law)) (A ∩ {x | x.2 j ∈ B}) =
      (ν.prod (Measure.pi law)) A * law j B := by
  have h := setLIntegral_prod_pi_coord ν law hj hAm hAd
    (measurable_const.indicator hBm : Measurable (B.indicator (fun _ : ℝ≥0 => (1 : ℝ≥0∞))))
  have hL : ∫⁻ x in A, B.indicator (fun _ : ℝ≥0 => (1 : ℝ≥0∞)) (x.2 j) ∂(ν.prod (Measure.pi law)) =
      (ν.prod (Measure.pi law)) (A ∩ {x | x.2 j ∈ B}) := by
    rw [← lintegral_indicator hAm]
    have heq : A.indicator (fun x : Ξ × (Fin n → ℝ≥0) => B.indicator (fun _ => (1 : ℝ≥0∞)) (x.2 j)) =
        (A ∩ {x | x.2 j ∈ B}).indicator 1 := by
      funext x
      by_cases h1 : x ∈ A <;> by_cases h2 : x.2 j ∈ B <;> simp [h1, h2]
    rw [heq]
    exact lintegral_indicator_one (hAm.inter (hBm.preimage ((measurable_pi_apply j).comp measurable_snd)))
  have hR : ∫⁻ y, B.indicator (fun _ : ℝ≥0 => (1 : ℝ≥0∞)) y ∂(law j) = law j B :=
    lintegral_indicator_one hBm
  rw [hL, hR] at h; exact h

/-- Single-coordinate marginal expectation on `ν ⊗ Measure.pi law`. -/
lemma lintegral_prod_pi_coord (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (law : Fin n → Measure ℝ≥0) [∀ k, IsProbabilityMeasure (law k)]
    (j : Fin n) {f : ℝ≥0 → ℝ≥0∞} (hfm : Measurable f) :
    ∫⁻ x, f (x.2 j) ∂(ν.prod (Measure.pi law)) = ∫⁻ y, f y ∂(law j) := by
  have h := setLIntegral_prod_pi_coord ν law (S := ∅) (j := j) (Finset.notMem_empty j)
    MeasurableSet.univ SetDependsOn.univ hfm
  simpa using h

end CoordIndep

/-! ## Start/size independence and basic `OPT` bounds -/

section StartSizeIndependence

variable {m n : ℕ}

/-- **Start/size independence (general measurable function form)**: for every admissible policy `π`, job `j`,
time `s : ℝ≥0∞`, and measurable `f : ℝ≥0 → ℝ≥0∞`, `P_j` is independent of `{S_j ≤ s}`. -/
theorem l1_lintegral_mul_start_le (hm : 0 < m) (I : Instance n) (π : Policy m n)
    (j : Fin n) (s : ℝ≥0∞) {f : ℝ≥0 → ℝ≥0∞} (hfm : Measurable f) :
    ∫⁻ x in {x | π.startTime hm x j ≤ s}, f (x.2 j) ∂(π.meas I) =
      (π.meas I) {x | π.startTime hm x j ≤ s} * ∫⁻ y, f y ∂(I.law j) := by
  by_cases hs : s = ⊤
  · subst hs
    have hset : {x : π.Ξ × (Fin n → ℝ≥0) | π.startTime hm x j ≤ ⊤} = Set.univ := by
      ext x; simp
    rw [hset, setLIntegral_univ, measure_univ, one_mul]
    exact lintegral_prod_pi_coord π.ν I.law j hfm
  · -- Partition `{S_j ≤ s}` by `(r, S)` where `r = rank j - 1 < n` and `S = startedSet(startState r)`.
    let idx : Finset (Fin n × Finset (Fin n)) :=
      Finset.univ.filter fun p => j ∉ p.2 ∧ p.2.card = p.1.1
    let A : Fin n × Finset (Fin n) → Set (π.Ξ × (Fin n → ℝ≥0)) := fun p =>
      {x | ∃ s₀, State.startState hm (π.decide x.1) x.2 p.1.1 = some s₀ ∧ s₀.startedSet = p.2} ∩
      {x | ∃ s₀ s' τ' i, State.startState hm (π.decide x.1) x.2 p.1.1 = some s₀ ∧
        State.findNextStart (π.decide x.1) (n + 1) s₀ = some (s', τ', j, i)} ∩
      {x | ∃ s₀ s' τ' j' i, State.startState hm (π.decide x.1) x.2 p.1.1 = some s₀ ∧
        State.findNextStart (π.decide x.1) (n + 1) s₀ = some (s', τ', j', i) ∧ τ' ≤ s}
    have hAm : ∀ p, MeasurableSet (A p) := fun p =>
      ((π.measurable_startState_startedSet hm p.1.1 p.2).inter
        (π.measurable_nextStartJob hm p.1.1 j)).inter
        (π.measurable_nextStartTime_le hm p.1.1 s)
    have hAd : ∀ p, SetDependsOn p.2 (A p) := by
      intro p ξ p₁ p₂ hag
      have hdir : ∀ (q₁ q₂ : Fin n → ℝ≥0), AgreeOn p.2 q₁ q₂ → (ξ, q₁) ∈ A p → (ξ, q₂) ∈ A p := by
        intro q₁ q₂ hq ⟨⟨⟨s₀, hs₀, hset⟩, ⟨s₁, s', τ', i, hs₁, hfn⟩⟩, ⟨s₂, s₂', τ₂, j₂, i₂, hs₂, hfn₂, hle⟩⟩
        rw [hs₀] at hs₁ hs₂; cases hs₁; cases hs₂
        rw [hfn] at hfn₂; cases hfn₂
        have hs₀' := State.startState_nonanticipatory hm (π.decide ξ) hs₀ (by rwa [hset])
        exact ⟨⟨⟨s₀, hs₀', hset⟩, ⟨s₀, s', τ', i, hs₀', hfn⟩⟩, ⟨s₀, s', τ', j, i, hs₀', hfn, hle⟩⟩
      exact ⟨hdir p₁ p₂ hag, hdir p₂ p₁ (fun k hk => (hag k hk).symm)⟩
    have hunion : {x : π.Ξ × (Fin n → ℝ≥0) | π.startTime hm x j ≤ s} = ⋃ p ∈ idx, A p := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_iUnion, idx, Finset.mem_filter, Finset.mem_univ,
        true_and, A, Set.mem_inter_iff]
      constructor
      · intro hle
        have hlt : π.startTime hm x j < ⊤ := lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hs)
        obtain ⟨s₀, s', τ', i, hs₀, hfn, hnot, hτ, _, hrlt⟩ :=
          State.startState_of_rank hm (π.decide x.1) x.2 hlt
        have hcard := (State.startState_spec hm (π.decide x.1) x.2 hs₀).2.2.1
        refine ⟨(⟨_, hrlt⟩, s₀.startedSet), ⟨hnot, hcard⟩,
          ⟨⟨s₀, hs₀, rfl⟩, ⟨s₀, s', τ', i, hs₀, hfn⟩⟩,
          ⟨s₀, s', τ', j, i, hs₀, hfn, by rw [hτ]; exact hle⟩⟩
      · rintro ⟨⟨r, S⟩, _, ⟨⟨s₀, hs₀, _⟩, ⟨s₁, s', τ', i, hs₁, hfn⟩⟩,
          ⟨s₂, s₂', τ₂, j₂, i₂, hs₂, hfn₂, hle⟩⟩
        rw [hs₀] at hs₁ hs₂; cases hs₁; cases hs₂
        rw [hfn] at hfn₂; cases hfn₂
        obtain ⟨hv₀, _, _, _, _, _, heq₀⟩ := State.startState_spec hm (π.decide x.1) x.2 hs₀
        obtain ⟨hv', _, _, _, _, _, _, _, htle, hτne, hτlt, hnot, hfree, hcnt⟩ :=
          State.findNextStart_spec hv₀ hfn
        have hrun := State.findNextStart_run_eq (decideFn := π.decide x.1) hv₀
          (State.card_running_lt s₀) (State.startState_spec hm (π.decide x.1) x.2 hs₀).2.2.2.2.choose_spec.1
        rw [hfn] at hrun
        obtain ⟨f', _, heq'⟩ := hrun
        have hvnew := hv'.startJob htle hτne hτlt hnot hfree hcnt
        have hrk_ne : (s'.startJob x.2 τ' j i).rank j ≠ 0 := by
          change Function.update s'.rank j _ j ≠ 0
          rw [Function.update_self]; intro h; have := congrArg Fin.val h
          simp [Nat.min_eq_left hcnt] at this
        have hpres := State.run_preserves_started (decideFn := π.decide x.1) hvnew (f := f') j hrk_ne
        have hst_eq : π.startTime hm x j = τ' := by
          change (State.exec hm (π.decide x.1) x.2).start j = τ'
          rw [(State.startState_spec hm (π.decide x.1) x.2 hs₀).2.2.2.2.choose_spec.2, heq', hpres.2.1]
          change Function.update s'.start j τ' j = τ'; simp
        rwa [hst_eq]
    have hdisj : Set.PairwiseDisjoint (↑idx : Set (Fin n × Finset (Fin n))) A := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx1 hx2
      apply hne
      obtain ⟨⟨⟨s1, hs1, hset1⟩, ⟨s1', s1'', τ1, i1, hs1', hfn1⟩⟩, _⟩ := hx1
      obtain ⟨⟨⟨s2, hs2, hset2⟩, ⟨s2', s2'', τ2, i2, hs2', hfn2⟩⟩, _⟩ := hx2
      rw [hs1] at hs1'; cases hs1'
      rw [hs2] at hs2'; cases hs2'
      -- Both r₁ + 1 and r₂ + 1 equal exec.rank j!
      have hrank : ∀ r s₀ s' τ' i,
          State.startState hm (π.decide x.1) x.2 r = some s₀ →
          State.findNextStart (π.decide x.1) (n + 1) s₀ = some (s', τ', j, i) →
          ((State.exec hm (π.decide x.1) x.2).rank j : ℕ) = r + 1 := by
        intro r s₀ s' τ' i hs₀ hfn
        obtain ⟨hv₀, hcnt₀, _, _, f₀, hf₀, heq₀⟩ := State.startState_spec hm (π.decide x.1) x.2 hs₀
        obtain ⟨hv', _, hcnt', _, _, _, _, _, htle, hτne, hτlt, hnot, hfree, hcnt⟩ :=
          State.findNextStart_spec hv₀ hfn
        have hrun := State.findNextStart_run_eq (decideFn := π.decide x.1) hv₀
          (State.card_running_lt s₀) hf₀
        rw [hfn] at hrun; obtain ⟨f', _, heq'⟩ := hrun
        have hvnew := hv'.startJob htle hτne hτlt hnot hfree hcnt
        have hnr : (s'.startJob x.2 τ' j i).rank j = ⟨r + 1, by omega⟩ := by
          have hmin : min (s'.startedCount + 1) n = r + 1 := by
            rw [hcnt', hcnt₀]; exact Nat.min_eq_left (by omega)
          change Function.update s'.rank j _ j = _
          rw [Function.update_self]; apply Fin.ext; simp [hmin]
        have hne0 : (s'.startJob x.2 τ' j i).rank j ≠ 0 := by
          rw [hnr]; intro h; have := congrArg Fin.val h; simp at this
        have hpres := State.run_preserves_started (decideFn := π.decide x.1) hvnew (f := f') j hne0
        rw [heq₀, heq', hpres.1, hnr]
      have hr1 := hrank p₁.1.1 s1 s1'' τ1 i1 hs1 hfn1
      have hr2 := hrank p₂.1.1 s2 s2'' τ2 i2 hs2 hfn2
      have hp1eq : p₁.1 = p₂.1 := Fin.ext (by omega)
      have hs_eq : s1 = s2 := by rw [hp1eq] at hs1; rw [hs1] at hs2; exact Option.some.inj hs2
      exact Prod.ext hp1eq (hset1.symm.trans (by rw [hs_eq, hset2]))
    rw [hunion, lintegral_biUnion_finset hdisj (fun p _ => hAm p),
      measure_biUnion_finset hdisj (fun p _ => hAm p), Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hjnot : j ∉ p.2 := (Finset.mem_filter.mp hp).2.1
    exact setLIntegral_prod_pi_coord π.ν I.law hjnot (hAm p) (hAd p) hfm

lemma l1_lintegral_P_start_le (hm : 0 < m) (I : Instance n) (π : Policy m n)
    (j : Fin n) (s : ℝ≥0∞) :
    ∫⁻ x in {x | π.startTime hm x j ≤ s}, (x.2 j : ℝ≥0∞) ∂(π.meas I) =
      (π.meas I) {x | π.startTime hm x j ≤ s} * I.meanE j :=
  l1_lintegral_mul_start_le hm I π j s ENNReal.continuous_coe.measurable

lemma l1_lintegral_trunc_start_le (hm : 0 < m) (I : Instance n) (π : Policy m n)
    (j : Fin n) (s t : ℝ≥0∞) :
    ∫⁻ x in {x | π.startTime hm x j ≤ s}, min (x.2 j : ℝ≥0∞) t ∂(π.meas I) =
      (π.meas I) {x | π.startTime hm x j ≤ s} * ∫⁻ y, min (y : ℝ≥0∞) t ∂(I.law j) :=
  l1_lintegral_mul_start_le hm I π j s (ENNReal.continuous_coe.measurable.min measurable_const)

lemma l1_completion_expectation (hm : 0 < m) (I : Instance n) (π : Policy m n) (j : Fin n) :
    ∫⁻ x, π.completionTime hm x j ∂(π.meas I) =
      (∫⁻ x, π.startTime hm x j ∂(π.meas I)) + I.meanE j := by
  simp_rw [Policy.completionTime_eq]
  rw [lintegral_add_left (π.measurable_startTime hm j)]
  congr 1
  exact lintegral_prod_pi_coord π.ν I.law j ENNReal.continuous_coe.measurable

lemma policy_cost_eq_own_add_wait (hm : 0 < m) (I : Instance n) (π : Policy m n) :
    π.cost hm I = I.ownE + ∑ j, (I.w j : ℝ≥0∞) * ∫⁻ x, π.startTime hm x j ∂(π.meas I) := by
  unfold Policy.cost Instance.ownE
  rw [lintegral_finset_sum_enn Finset.univ fun j _ => (π.measurable_completionTime hm j).const_mul _]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_const_mul _ (π.measurable_completionTime hm j), l1_completion_expectation, mul_add,
    add_comm]

theorem l1_own_le_cost (hm : 0 < m) (I : Instance n) (π : Policy m n) :
    I.ownE ≤ π.cost hm I := by
  rw [policy_cost_eq_own_add_wait]; exact le_self_add

theorem l1_own_le_OPT (hm : 0 < m) (I : Instance n) :
    I.ownE ≤ OPT m n hm I :=
  le_iInf fun π => l1_own_le_cost hm I π

lemma OPT_pos_of_exists_w_pos (hm : 0 < m) (I : Instance n) (h : ∃ j, 0 < I.w j) :
    0 < OPT m n hm I := by
  obtain ⟨j, hj⟩ := h
  refine lt_of_lt_of_le ?_ (l1_own_le_OPT hm I)
  exact lt_of_lt_of_le
    (ENNReal.mul_pos (ENNReal.coe_pos.mpr hj).ne' (I.mean_pos j).ne')
    (Finset.single_le_sum (f := fun k => (I.w k : ℝ≥0∞) * I.meanE k)
      (fun _ _ => zero_le) (Finset.mem_univ j))

lemma OPT_eqRatio_pos (hm : 0 < m) (I : Instance n) (hn : 0 < n) :
    0 < OPT m n hm I.eqRatio :=
  OPT_pos_of_exists_w_pos hm I.eqRatio ⟨⟨0, hn⟩, by
    change 0 < (I.meanE ⟨0, hn⟩).toNNReal
    exact ENNReal.toNNReal_pos (I.mean_pos ⟨0, hn⟩).ne' (I.mean_lt_top ⟨0, hn⟩).ne⟩

lemma OPT_eq_zero_of_zero_jobs (hm : 0 < m) (I : Instance 0) :
    OPT m 0 hm I = 0 := by
  let π : Policy m 0 := staticListPolicy hm (Equiv.refl (Fin 0))
  refine le_antisymm ?_ zero_le
  calc OPT m 0 hm I ≤ π.cost hm I := iInf_le _ π
    _ = 0 := by simp [Policy.cost]

/-- Every non-idling static list policy has finite expected cost, so `OPT < ⊤`. -/
lemma listPolicy_cost_lt_top (hm : 0 < m) (I : Instance n) (ord : Fin n ≃ Fin n) :
    (staticListPolicy hm ord).cost hm I < ⊤ := by
  have hle : ∀ (p : Fin n → ℝ≥0) (j : Fin n),
      (State.exec hm (listDecide hm 0 ord) p).start j ≤ ∑ k : Fin n, (p k : ℝ≥0∞) := by
    intro p
    let doneSum (s : State m n) : ℝ≥0∞ :=
      ∑ l ∈ Finset.univ.filter (fun l => s.rank l ≠ 0 ∧ s.done l = true), (p l : ℝ≥0∞)
    have hdoneSum_mono : ∀ (s₁ s₂ : State m n),
        (∀ l, s₁.rank l ≠ 0 → s₁.done l = true → s₂.rank l ≠ 0 ∧ s₂.done l = true) →
        doneSum s₁ ≤ doneSum s₂ := fun s₁ s₂ h =>
      Finset.sum_le_sum_of_subset fun l hl => by
        rw [Finset.mem_filter] at hl ⊢; exact ⟨Finset.mem_univ l, h l hl.2.1 hl.2.2⟩
    have hinv : ∀ (k : ℕ) (s : State m n), Valid p s →
        (s.t ≠ ⊤ → s.t ≤ doneSum s) →
        (∀ r, s.rank r ≠ 0 → s.start r ≤ doneSum s) →
        ∀ r, (State.run (listDecide hm 0 ord) p k s).rank r ≠ 0 →
          (State.run (listDecide hm 0 ord) p k s).start r ≤ ∑ l : Fin n, (p l : ℝ≥0∞) := by
      intro k; induction k with
      | zero =>
        intro s _ _ hs r hr
        exact le_trans (hs r hr) (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      | succ k ih =>
        intro s hv ht_le hs_le
        have hwait : (s.waitStep.t ≠ ⊤ → s.waitStep.t ≤ doneSum s.waitStep) ∧
            (∀ r, s.waitStep.rank r ≠ 0 → s.waitStep.start r ≤ doneSum s.waitStep) := by
          have hf := State.waitStep_fields s
          have hmono : doneSum s ≤ doneSum s.waitStep := by
            apply hdoneSum_mono; intro l h1 h2
            rw [hf.2.1]
            unfold State.waitStep; dsimp only; split_ifs
            · exact ⟨h1, h2⟩
            · exact ⟨h1, by simp [State.advanceTo, h2]⟩
          refine ⟨fun hwt => ?_, fun r hr => by rw [hf.2.1] at hr; rw [hf.2.2.2.1]; exact le_trans (hs_le r hr) hmono⟩
          unfold State.waitStep at hwt ⊢; dsimp only at hwt ⊢
          by_cases hc : s.nextComp = ⊤
          · simp [hc] at hwt
          · simp only [hc, ↓reduceIte] at hwt ⊢
            have hne : (Finset.univ.filter fun l => s.isRunning l).Nonempty := by
              by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
              simp [State.nextComp, hemp] at hc
            obtain ⟨l₀, hl₀, hmin⟩ := Finset.exists_mem_eq_inf _ hne s.finish
            have hl₀_run := (State.isRunning_iff s l₀).mp (Finset.mem_filter.mp hl₀).2
            have hst_ne : s.t ≠ ⊤ := by
              intro ht; have := hv.t_lt_finish_of_running (Finset.mem_filter.mp hl₀).2
              rw [ht] at this; exact not_top_lt this
            have hl₀_not : l₀ ∉ Finset.univ.filter (fun l => s.rank l ≠ 0 ∧ s.done l = true) := by
              simp [hl₀_run.2]
            have hsub : insert l₀ (Finset.univ.filter (fun l => s.rank l ≠ 0 ∧ s.done l = true)) ⊆
                Finset.univ.filter (fun l => (s.advanceTo s.nextComp).rank l ≠ 0 ∧
                  (s.advanceTo s.nextComp).done l = true) := by
              intro l hl; rw [Finset.mem_insert, Finset.mem_filter] at hl; rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ l, ?_⟩
              rcases hl with rfl | ⟨_, h1, h2⟩
              · refine ⟨hl₀_run.1, ?_⟩
                have hst : s.isStarted l = true := (State.isStarted_iff s l).mpr hl₀_run.1
                change (s.done l || (s.isStarted l && Decidable.decide (s.finish l ≤ s.nextComp))) = true
                simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hst, true_and]
                exact Or.inr hmin.symm.le
              · exact ⟨h1, by simp [State.advanceTo, h2]⟩
            calc (s.advanceTo s.nextComp).t = s.finish l₀ := hmin
              _ = s.start l₀ + (p l₀ : ℝ≥0∞) := hv.finish_eq l₀
              _ ≤ doneSum s + (p l₀ : ℝ≥0∞) :=
                  add_le_add_left (le_trans (hv.start_le_t l₀ hl₀_run.1) (ht_le hst_ne)) _
              _ = ∑ l ∈ insert l₀ (Finset.univ.filter (fun l => s.rank l ≠ 0 ∧ s.done l = true)),
                    (p l : ℝ≥0∞) := by rw [Finset.sum_insert hl₀_not, add_comm]
              _ ≤ doneSum (s.advanceTo s.nextComp) := Finset.sum_le_sum_of_subset hsub
        apply ih (State.step (listDecide hm 0 ord) p s) hv.step
        · unfold State.step; dsimp only
          by_cases ht : s.t = ⊤
          · simp [ht]
          · simp only [ht, ↓reduceIte]
            by_cases hd : (listDecide hm 0 ord s.toObs).1 = true
            · simp only [hd, ↓reduceIte]
              by_cases hjn : (listDecide hm 0 ord s.toObs).2.2.1.1 < n
              · simp only [hjn, ↓reduceDIte]
                by_cases hok : (!s.isStarted ⟨_, hjn⟩ &&
                    s.isFree (listDecide hm 0 ord s.toObs).2.2.2 && decide (s.startedCount < n)) = true
                · simp only [hok, ↓reduceIte]
                  by_cases hlt : max s.t ((listDecide hm 0 ord s.toObs).2.1 : ℝ≥0∞) < s.nextComp
                  · simp only [hlt, ↓reduceIte]; intro _
                    have hd0 : (listDecide hm 0 ord s.toObs).2.1 = 0 := by
                      have h1 := hd; unfold listDecide at h1 ⊢
                      cases hfu : firstUnstarted ord s.toObs with
                      | none => simp [hfu] at h1
                      | some j₀ =>
                        simp only [hfu] at h1 ⊢
                        by_cases ha : (List.finRange m).any (obsIsFree s.toObs) = true <;>
                          simp [ha] at h1 ⊢
                    change max s.t ((listDecide hm 0 ord s.toObs).2.1 : ℝ≥0∞) ≤ _
                    rw [hd0, ENNReal.coe_zero, max_eq_left zero_le]
                    refine le_trans (ht_le ht) (hdoneSum_mono s _ fun l h1 h2 => ?_)
                    have hne : l ≠ ⟨(listDecide hm 0 ord s.toObs).2.2.1.1, hjn⟩ := by
                      intro heq; subst heq
                      simp only [Bool.and_eq_true, Bool.not_eq_true', State.isStarted,
                        decide_eq_false_iff_not, not_not] at hok
                      exact h1 hok.1.1
                    exact ⟨by change Function.update s.rank _ _ l ≠ 0; rwa [Function.update_of_ne hne],
                           by change Function.update s.done _ _ l = true; rwa [Function.update_of_ne hne]⟩
                  · simp only [hlt, ↓reduceIte]; exact hwait.1
                · simp only [hok, ↓reduceIte]; exact hwait.1
              · simp only [hjn, ↓reduceDIte]; exact hwait.1
            · simp only [hd, ↓reduceIte]; exact hwait.1
        · intro r hr
          unfold State.step at hr ⊢; dsimp only at hr ⊢
          by_cases ht : s.t = ⊤
          · simp only [ht, ↓reduceIte] at hr ⊢; exact hs_le r hr
          · simp only [ht, ↓reduceIte] at hr ⊢
            by_cases hd : (listDecide hm 0 ord s.toObs).1 = true
            · simp only [hd, ↓reduceIte] at hr ⊢
              by_cases hjn : (listDecide hm 0 ord s.toObs).2.2.1.1 < n
              · simp only [hjn, ↓reduceDIte] at hr ⊢
                by_cases hok : (!s.isStarted ⟨_, hjn⟩ &&
                    s.isFree (listDecide hm 0 ord s.toObs).2.2.2 && decide (s.startedCount < n)) = true
                · simp only [hok, ↓reduceIte] at hr ⊢
                  by_cases hlt : max s.t ((listDecide hm 0 ord s.toObs).2.1 : ℝ≥0∞) < s.nextComp
                  · simp only [hlt, ↓reduceIte] at hr ⊢
                    have hmono : doneSum s ≤ doneSum (s.startJob p
                        (max s.t ((listDecide hm 0 ord s.toObs).2.1 : ℝ≥0∞))
                        ⟨(listDecide hm 0 ord s.toObs).2.2.1.1, hjn⟩
                        (listDecide hm 0 ord s.toObs).2.2.2) :=
                      hdoneSum_mono s _ fun l h1 h2 => by
                        have hne : l ≠ ⟨(listDecide hm 0 ord s.toObs).2.2.1.1, hjn⟩ := by
                          intro heq; subst heq
                          simp only [Bool.and_eq_true, Bool.not_eq_true', State.isStarted,
                            decide_eq_false_iff_not, not_not] at hok
                          exact h1 hok.1.1
                        exact ⟨by change Function.update s.rank _ _ l ≠ 0; rwa [Function.update_of_ne hne],
                               by change Function.update s.done _ _ l = true; rwa [Function.update_of_ne hne]⟩
                    by_cases hreq : r = ⟨(listDecide hm 0 ord s.toObs).2.2.1.1, hjn⟩
                    · subst hreq
                      change Function.update s.start _ _ _ ≤ _
                      rw [Function.update_self]
                      have hd0 : (listDecide hm 0 ord s.toObs).2.1 = 0 := by
                        have h1 := hd; unfold listDecide at h1 ⊢
                        cases hfu : firstUnstarted ord s.toObs with
                        | none => simp [hfu] at h1
                        | some j₀ =>
                          simp only [hfu] at h1 ⊢
                          by_cases ha : (List.finRange m).any (obsIsFree s.toObs) = true <;>
                            simp [ha] at h1 ⊢
                      rw [hd0, ENNReal.coe_zero, max_eq_left zero_le] at hmono ⊢
                      exact le_trans (ht_le ht) hmono
                    · rw [show (s.startJob _ _ _ _).rank r = s.rank r from Function.update_of_ne hreq _ _] at hr
                      change Function.update s.start _ _ r ≤ _
                      rw [Function.update_of_ne hreq]; exact le_trans (hs_le r hr) hmono
                  · simp only [hlt, ↓reduceIte] at hr ⊢; exact hwait.2 r hr
                · simp only [hok, ↓reduceIte] at hr ⊢; exact hwait.2 r hr
              · simp only [hjn, ↓reduceDIte] at hr ⊢; exact hwait.2 r hr
            · simp only [hd, ↓reduceIte] at hr ⊢; exact hwait.2 r hr
    intro j
    have hall := listPolicy_all_started hm 0 ord p j
    have hrk := ((Valid.exec hm (listDecide hm 0 ord) p).start_eq_top_iff j).not.mp hall.ne
    exact hinv (2 * n + 1) (State.init hm) (State.valid_init hm p)
      (fun _ => by simp [State.init, doneSum]) (by simp [State.init]) j hrk
  rw [policy_cost_eq_own_add_wait]
  refine ENNReal.add_lt_top.mpr ⟨I.ownE_lt_top, ENNReal.sum_lt_top.mpr fun j _ => ?_⟩
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
  calc ∫⁻ x, (staticListPolicy hm ord).startTime hm x j ∂((staticListPolicy hm ord).meas I)
      ≤ ∫⁻ x, (∑ k : Fin n, (x.2 k : ℝ≥0∞)) ∂((staticListPolicy hm ord).meas I) :=
        lintegral_mono fun x => hle x.2 j
    _ = ∑ k : Fin n, I.meanE k := by
        have hsum := lintegral_finset_sum_enn
          (μ := (staticListPolicy hm ord).meas I)
          (s := Finset.univ)
          (f := fun k x => (x.2 k : ℝ≥0∞))
          (fun k _ => ENNReal.continuous_coe.measurable.comp ((measurable_pi_apply k).comp measurable_snd))
        rw [hsum]
        exact Finset.sum_congr rfl fun k _ =>
          lintegral_prod_pi_coord _ I.law k ENNReal.continuous_coe.measurable
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun k _ => I.mean_lt_top k

lemma OPT_lt_top (hm : 0 < m) (I : Instance n) : OPT m n hm I < ⊤ :=
  lt_of_le_of_lt (iInf_le _ (staticListPolicy hm (Equiv.refl (Fin n))))
    (listPolicy_cost_lt_top hm I (Equiv.refl (Fin n)))

/-- Under equal-ratio weights (`w_j = μ_j > 0`), any finite-cost policy starts all jobs a.s. -/
lemma ae_all_started_of_cost_lt_top (hm : 0 < m) (I : Instance n) (π : Policy m n)
    (hfin : π.cost hm I.eqRatio < ⊤) :
    ∀ᵐ x ∂(π.meas I.eqRatio), ∀ j : Fin n, π.startTime hm x j < ⊤ := by
  rw [ae_all_iff]
  intro j
  have hle : (I.eqRatio.w j : ℝ≥0∞) * ∫⁻ x, π.startTime hm x j ∂(π.meas I.eqRatio) ≤
      π.cost hm I.eqRatio := by
    rw [policy_cost_eq_own_add_wait]
    calc (I.eqRatio.w j : ℝ≥0∞) * ∫⁻ x, π.startTime hm x j ∂(π.meas I.eqRatio)
        ≤ ∑ k : Fin n, (I.eqRatio.w k : ℝ≥0∞) * ∫⁻ x, π.startTime hm x k ∂(π.meas I.eqRatio) :=
          Finset.single_le_sum (f := fun k => (I.eqRatio.w k : ℝ≥0∞) * ∫⁻ x, π.startTime hm x k ∂(π.meas I.eqRatio))
            (fun _ _ => zero_le) (Finset.mem_univ j)
      _ ≤ I.eqRatio.ownE +
          ∑ k : Fin n, (I.eqRatio.w k : ℝ≥0∞) * ∫⁻ x, π.startTime hm x k ∂(π.meas I.eqRatio) :=
          le_add_self
  have hwpos : (I.eqRatio.w j : ℝ≥0∞) ≠ 0 := by
    rw [I.eqRatio_w_coe]; exact (I.mean_pos j).ne'
  have hint : ∫⁻ x, π.startTime hm x j ∂(π.meas I.eqRatio) < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hwpos] at hle
    exact hfin.ne (top_le_iff.mp hle)
  exact ae_lt_top (π.measurable_startTime hm j) hint.ne

end StartSizeIndependence

/-! ## Tail-integral identities and right-continuity of `Q` -/

section TailIntegrals

variable {n : ℕ} (I : Instance n)

/-- Right-continuity of `q_j(u) = P(P_j > u)`. -/
lemma tailProb_rightContinuous (j : Fin n) (u : ℝ) :
    Filter.Tendsto (fun k : ℕ => I.tailProb j (u + 1 / ((k : ℝ) + 1)))
      Filter.atTop (nhds (I.tailProb j u)) := by
  let E : ℕ → Set ℝ≥0 := fun k => {p | u + 1 / ((k : ℝ) + 1) < (p : ℝ)}
  have hmono : Monotone E := fun a b hab p hp => by
    dsimp [E] at hp ⊢
    have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hle : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le ha (by exact_mod_cast Nat.add_le_add_right hab 1)
    exact lt_of_le_of_lt (by linarith) hp
  have hiUnion : (⋃ k : ℕ, E k) = {p : ℝ≥0 | u < (p : ℝ)} := by
    ext p; simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact lt_trans (lt_add_of_pos_right u (by positivity)) hk
    · intro hp
      have hpos : 0 < (p : ℝ) - u := by linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ((p : ℝ) - u))
      refine ⟨k, ?_⟩
      have hk1 : 1 / ((p : ℝ) - u) < (k : ℝ) + 1 := by linarith
      have hlt : 1 / ((k : ℝ) + 1) < (p : ℝ) - u := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp hk1
        nlinarith
      linarith
  have ht := tendsto_measure_iUnion_atTop (μ := I.law j) hmono
  rw [hiUnion] at ht
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht

lemma Q_rightContinuous (u : ℝ) :
    Filter.Tendsto (fun k : ℕ => I.Q (u + 1 / ((k : ℝ) + 1))) Filter.atTop (nhds (I.Q u)) :=
  tendsto_finset_sum_real Finset.univ fun j _ => tailProb_rightContinuous I j u

/-- `{u ≥ 0 | Q_I(u) ≤ 1}` is nonempty (by Markov: `Q_I(∑ μ_j) ≤ 1`). -/
lemma tstar_set_nonempty : {u : ℝ | 0 ≤ u ∧ I.Q u ≤ 1}.Nonempty := by
  let S := ∑ j : Fin n, I.mean j
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => I.mean_nonneg j
  refine ⟨S, hS0, ?_⟩
  by_cases hSz : S = 0
  · have hn : n = 0 := by
      by_contra hne
      have hpos : 0 < S := Finset.sum_pos (fun j _ => I.mean_pos' j)
        ⟨⟨0, Nat.pos_of_ne_zero hne⟩, Finset.mem_univ _⟩
      linarith
    subst hn; simp [Instance.Q]
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
    have hmarkov : ∀ j : Fin n, I.tailProb j S ≤ I.mean j / S := fun j => by
      have hB : MeasurableSet {p : ℝ≥0 | S < (p : ℝ)} :=
        measurableSet_lt measurable_const NNReal.continuous_coe.measurable
      have h1 : ENNReal.ofReal (S * I.tailProb j S) ≤ I.meanE j :=
        calc ENNReal.ofReal (S * I.tailProb j S)
            = ENNReal.ofReal S * I.law j {p : ℝ≥0 | S < (p : ℝ)} := by
              rw [ENNReal.ofReal_mul hSpos.le]; congr 1
              exact ENNReal.ofReal_toReal (measure_ne_top _ _)
          _ = ∫⁻ p in {p : ℝ≥0 | S < (p : ℝ)}, ENNReal.ofReal S ∂(I.law j) :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ p in {p : ℝ≥0 | S < (p : ℝ)}, (p : ℝ≥0∞) ∂(I.law j) :=
              setLIntegral_mono' hB fun p hp => by
                rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hp.le
          _ ≤ I.meanE j := setLIntegral_le_lintegral _ _
      have h2 : S * I.tailProb j S ≤ I.mean j := by
        rw [← ENNReal.toReal_ofReal (mul_nonneg hSpos.le (I.tailProb_nonneg j S))]
        exact ENNReal.toReal_mono (I.mean_lt_top j).ne h1
      rwa [le_div_iff₀ hSpos, mul_comm]
    calc I.Q S = ∑ j, I.tailProb j S := rfl
      _ ≤ ∑ j, I.mean j / S := Finset.sum_le_sum fun j _ => hmarkov j
      _ = (∑ j, I.mean j) / S := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self hSpos.ne'

lemma tstar_nonneg : 0 ≤ I.tstar :=
  le_csInf (tstar_set_nonempty I) fun _ hu => hu.1

lemma Q_tstar_le_one : I.Q I.tstar ≤ 1 := by
  have hle : ∀ k : ℕ, I.Q (I.tstar + 1 / ((k : ℝ) + 1)) ≤ 1 := fun k => by
    have hlt : I.tstar < I.tstar + 1 / ((k : ℝ) + 1) := by
      have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨u, ⟨_, huQ⟩, hult⟩ := exists_lt_of_csInf_lt (tstar_set_nonempty I) hlt
    exact le_trans (I.Q_antitone hult.le) huQ
  exact le_of_tendsto (Q_rightContinuous I I.tstar) (Filter.Eventually.of_forall hle)

lemma Q_le_one_of_tstar_le {u : ℝ} (hu : I.tstar ≤ u) : I.Q u ≤ 1 :=
  le_trans (I.Q_antitone hu) (Q_tstar_le_one I)

lemma one_lt_Q_of_lt_tstar {u : ℝ} (hu0 : 0 ≤ u) (hult : u < I.tstar) : 1 < I.Q u := by
  by_contra hle; push Not at hle
  have hbdd : BddBelow {x : ℝ | 0 ≤ x ∧ I.Q x ≤ 1} := ⟨0, fun _ h => h.1⟩
  have hcs : I.tstar ≤ u := csInf_le hbdd ⟨hu0, hle⟩
  linarith

/-- Tonelli identity for truncated expectation: `E[min(P_j, t)] = ∫_{(0, t]} q_j(u) du`. -/
lemma lintegral_trunc_eq_tailProb (j : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ y, min (y : ℝ≥0∞) (ENNReal.ofReal t) ∂(I.law j) =
      ∫⁻ u in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (I.tailProb j u) := by
  have hpoint : ∀ y : ℝ≥0,
      min (y : ℝ≥0∞) (ENNReal.ofReal t) =
        ∫⁻ u in Set.Ioc (0 : ℝ) t,
          ({u : ℝ | u < (y : ℝ)}).indicator (fun _ => (1 : ℝ≥0∞)) u := fun y => by
    have hm : MeasurableSet {u : ℝ | u < (y : ℝ)} := measurableSet_lt measurable_id measurable_const
    rw [lintegral_indicator hm, setLIntegral_one, Measure.restrict_apply hm]
    have heq : {u : ℝ | u < (y : ℝ)} ∩ Set.Ioc 0 t =
        if (y : ℝ) ≤ t then Set.Ioo 0 (y : ℝ) else Set.Ioc 0 t := by
      ext u; split_ifs with hyt
      · simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioc, Set.mem_Ioo]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans h2.le hyt⟩⟩
      · push_neg at hyt
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioc]
        exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt h.2 hyt, h⟩⟩
    rw [heq]; split_ifs with hyt
    · rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal,
        min_eq_left (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hyt)]
    · push_neg at hyt
      rw [Real.volume_Ioc, sub_zero,
        min_eq_right (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hyt.le)]
  have hS : MeasurableSet {p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)} :=
    measurableSet_lt measurable_snd (NNReal.continuous_coe.measurable.comp measurable_fst)
  calc ∫⁻ y, min (y : ℝ≥0∞) (ENNReal.ofReal t) ∂(I.law j)
      = ∫⁻ y, (∫⁻ u in Set.Ioc (0 : ℝ) t,
          ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator (fun _ => (1 : ℝ≥0∞)) (y, u)) ∂(I.law j) :=
        lintegral_congr hpoint
    _ = ∫⁻ u in Set.Ioc (0 : ℝ) t, (∫⁻ y,
          ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator (fun _ => (1 : ℝ≥0∞)) (y, u) ∂(I.law j)) :=
        lintegral_lintegral_swap (μ := I.law j) (ν := volume.restrict (Set.Ioc (0 : ℝ) t))
          (f := fun y u => ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator (fun _ => (1 : ℝ≥0∞)) (y, u))
          (measurable_const.indicator hS).aemeasurable
    _ = ∫⁻ u in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (I.tailProb j u) :=
        lintegral_congr fun u => by
          have heq : (fun y : ℝ≥0 => ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator
              (fun _ => (1 : ℝ≥0∞)) (y, u)) = ({y : ℝ≥0 | u < (y : ℝ)}).indicator 1 := by
            funext y; by_cases h : u < (y : ℝ) <;> simp [h]
          rw [heq, lintegral_indicator_one (measurableSet_lt measurable_const NNReal.continuous_coe.measurable)]
          exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- Tonelli identity for mean: `∫_{(0, ∞)} q_j(u) du = μ_j`. -/
lemma lintegral_tailProb_Ioi (j : Fin n) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (I.tailProb j u) = I.meanE j := by
  have hpoint : ∀ y : ℝ≥0,
      (y : ℝ≥0∞) = ∫⁻ u in Set.Ioi (0 : ℝ),
        ({u : ℝ | u < (y : ℝ)}).indicator (fun _ => (1 : ℝ≥0∞)) u := fun y => by
    have hm : MeasurableSet {u : ℝ | u < (y : ℝ)} := measurableSet_lt measurable_id measurable_const
    rw [lintegral_indicator hm, setLIntegral_one, Measure.restrict_apply hm]
    have heq : {u : ℝ | u < (y : ℝ)} ∩ Set.Ioi 0 = Set.Ioo 0 (y : ℝ) := by ext u; simp [and_comm]
    rw [heq, Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal]
  have hS : MeasurableSet {p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)} :=
    measurableSet_lt measurable_snd (NNReal.continuous_coe.measurable.comp measurable_fst)
  calc ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (I.tailProb j u)
      = ∫⁻ u in Set.Ioi (0 : ℝ), (∫⁻ y,
          ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator (fun _ => (1 : ℝ≥0∞)) (y, u) ∂(I.law j)) :=
        lintegral_congr fun u => by
          have heq : (fun y : ℝ≥0 => ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator
              (fun _ => (1 : ℝ≥0∞)) (y, u)) = ({y : ℝ≥0 | u < (y : ℝ)}).indicator 1 := by
            funext y; by_cases h : u < (y : ℝ) <;> simp [h]
          rw [heq, lintegral_indicator_one (measurableSet_lt measurable_const NNReal.continuous_coe.measurable)]
          exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    _ = ∫⁻ y, (∫⁻ u in Set.Ioi (0 : ℝ),
          ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator (fun _ => (1 : ℝ≥0∞)) (y, u)) ∂(I.law j) :=
        (lintegral_lintegral_swap (μ := I.law j) (ν := volume.restrict (Set.Ioi (0 : ℝ)))
          (f := fun y u => ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator (fun _ => (1 : ℝ≥0∞)) (y, u))
          (measurable_const.indicator hS).aemeasurable).symm
    _ = I.meanE j := lintegral_congr fun y => (hpoint y).symm

lemma Q_integrableOn : IntegrableOn I.Q (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable I.Q (volume.restrict (Set.Ioi 0)) :=
    (I.Q_antitone.measurable).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hlin : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (I.Q u) < ⊤ := by
    have heq : (fun u => ENNReal.ofReal (I.Q u)) = fun u => ∑ j : Fin n, ENNReal.ofReal (I.tailProb j u) := by
      funext u; exact ENNReal.ofReal_sum_of_nonneg fun j _ => I.tailProb_nonneg j u
    rw [heq, lintegral_finset_sum_enn (f := fun j u => ENNReal.ofReal (I.tailProb j u)) Finset.univ
      fun j _ => ENNReal.measurable_ofReal.comp (I.tailProb_antitone j).measurable]
    simp_rw [lintegral_tailProb_Ioi]
    exact ENNReal.sum_lt_top.mpr fun j _ => I.mean_lt_top j
  have heq_norm : (fun u => ‖I.Q u‖ₑ) = fun u => ENNReal.ofReal (I.Q u) := by
    funext u; exact Real.eNorm_eq_ofReal (I.Q_nonneg u)
  rw [hasFiniteIntegral_iff_eNorm, heq_norm]; exact hlin

lemma integral_Q_eq_sum_mean : ∫ u in Set.Ioi (0 : ℝ), I.Q u = ∑ j : Fin n, I.mean j := by
  have hof : ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), I.Q u) = ∑ j : Fin n, I.meanE j := by
    rw [ofReal_integral_eq_lintegral_ofReal (Q_integrableOn I) (Filter.Eventually.of_forall I.Q_nonneg)]
    have heq : (fun u => ENNReal.ofReal (I.Q u)) = fun u => ∑ j : Fin n, ENNReal.ofReal (I.tailProb j u) := by
      funext u; exact ENNReal.ofReal_sum_of_nonneg fun j _ => I.tailProb_nonneg j u
    rw [heq, lintegral_finset_sum_enn (f := fun j u => ENNReal.ofReal (I.tailProb j u)) Finset.univ
      fun j _ => ENNReal.measurable_ofReal.comp (I.tailProb_antitone j).measurable]
    simp_rw [lintegral_tailProb_Ioi]
  have := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun u _ => I.Q_nonneg u),
    ENNReal.toReal_sum fun j _ => (show I.meanE j < ⊤ from I.mean_lt_top j).ne] at this
  exact this

/-- Tonelli identity for second moment: `∫_{(0, ∞)} u q_j(u) du = E[P_j^2] / 2`. -/
lemma lintegral_u_tailProb_Ioi (j : Fin n) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u * I.tailProb j u) = I.secondE j / 2 := by
  have hpoint : ∀ y : ℝ≥0,
      ∫⁻ u in Set.Ioi (0 : ℝ),
        ({u : ℝ | u < (y : ℝ)}).indicator (fun u => ENNReal.ofReal u) u = (y : ℝ≥0∞) ^ 2 / 2 := by
    intro y
    have hm : MeasurableSet {u : ℝ | u < (y : ℝ)} := measurableSet_lt measurable_id measurable_const
    rw [lintegral_indicator hm, Measure.restrict_restrict hm]
    have heq : {u : ℝ | u < (y : ℝ)} ∩ Set.Ioi 0 = Set.Ioo 0 (y : ℝ) := by ext u; simp [and_comm]
    rw [heq, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint : IntegrableOn (fun u : ℝ => u) (Set.Ioc 0 (y : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le y.coe_nonneg).mp
        (continuous_id.intervalIntegrable 0 (y : ℝ))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => hu.1.le),
      ← intervalIntegral.integral_of_le y.coe_nonneg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x ^ 2 / 2) (f' := fun x : ℝ => x)
        (fun x _ => by simpa using (hasDerivAt_pow 2 x).div_const 2)
        (continuous_id.intervalIntegrable 0 (y : ℝ)),
      zero_pow two_ne_zero, zero_div, sub_zero,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_pow y.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_ofNat]
  have hS : MeasurableSet {p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)} :=
    measurableSet_lt measurable_snd (NNReal.continuous_coe.measurable.comp measurable_fst)
  have hf : Measurable (fun p : ℝ≥0 × ℝ =>
      ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator (fun p => ENNReal.ofReal p.2) p) :=
    (ENNReal.continuous_ofReal.measurable.comp measurable_snd).indicator hS
  calc ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u * I.tailProb j u)
      = ∫⁻ u in Set.Ioi (0 : ℝ), (∫⁻ y,
          ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator (fun p => ENNReal.ofReal p.2) (y, u) ∂(I.law j)) :=
        lintegral_congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          rw [ENNReal.ofReal_mul (le_of_lt hu)]
          change ENNReal.ofReal u * ENNReal.ofReal ((I.law j {p : ℝ≥0 | u < (p : ℝ)}).toReal) = _
          rw [ENNReal.ofReal_toReal (measure_ne_top (I.law j) _)]
          have heq : (fun y : ℝ≥0 => ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator
              (fun p => ENNReal.ofReal p.2) (y, u)) = ({y : ℝ≥0 | u < (y : ℝ)}).indicator (fun _ => ENNReal.ofReal u) := by
            funext y; by_cases h : u < (y : ℝ) <;> simp [h]
          rw [heq, lintegral_indicator (measurableSet_lt measurable_const NNReal.continuous_coe.measurable),
            setLIntegral_const])
    _ = ∫⁻ y, (∫⁻ u in Set.Ioi (0 : ℝ),
          ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator (fun p => ENNReal.ofReal p.2) (y, u)) ∂(I.law j) :=
        (lintegral_lintegral_swap (μ := I.law j) (ν := volume.restrict (Set.Ioi (0 : ℝ)))
          (f := fun y u => ({p : ℝ≥0 × ℝ | p.2 < (p.1 : ℝ)}).indicator (fun p => ENNReal.ofReal p.2) (y, u))
          hf.aemeasurable).symm
    _ = ∫⁻ y, (y : ℝ≥0∞) ^ 2 / 2 ∂(I.law j) := lintegral_congr hpoint
    _ = I.secondE j / 2 := by
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const _ ((ENNReal.continuous_coe.measurable).pow_const 2)]
        rfl

lemma uQ_integrableOn {Δ : ℝ} (hSCV : I.SCVLe Δ) :
    IntegrableOn (fun u => u * I.Q u) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun u => u * I.Q u) (volume.restrict (Set.Ioi 0)) :=
    (measurable_id.mul I.Q_antitone.measurable).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hnorm : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)), ‖u * I.Q u‖ₑ = ENNReal.ofReal (u * I.Q u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact Real.eNorm_eq_ofReal (mul_nonneg hu.le (I.Q_nonneg u))
  rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hnorm]
  have heq : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
      ENNReal.ofReal (u * I.Q u) = ∑ j : Fin n, ENNReal.ofReal (u * I.tailProb j u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change ENNReal.ofReal (u * ∑ j, I.tailProb j u) = _
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hu.le (I.tailProb_nonneg j u)]
  rw [lintegral_congr_ae heq, lintegral_finset_sum_enn (f := fun j u => ENNReal.ofReal (u * I.tailProb j u))
    Finset.univ fun j _ => ENNReal.measurable_ofReal.comp (measurable_id.mul (I.tailProb_antitone j).measurable)]
  simp_rw [lintegral_u_tailProb_Ioi]
  exact ENNReal.sum_lt_top.mpr fun j _ =>
    ENNReal.div_lt_top (I.secondE_lt_top_of_SCVLe hSCV j).ne two_ne_zero

lemma integral_uQ_eq_half_sum_second {Δ : ℝ} (hSCV : I.SCVLe Δ) :
    ∫ u in Set.Ioi (0 : ℝ), u * I.Q u = (∑ j : Fin n, I.second j) / 2 := by
  have hof : ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), u * I.Q u) = ∑ j : Fin n, I.secondE j / 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal (uQ_integrableOn I hSCV)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg hu.le (I.Q_nonneg u))]
    have heq : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
        ENNReal.ofReal (u * I.Q u) = ∑ j : Fin n, ENNReal.ofReal (u * I.tailProb j u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      change ENNReal.ofReal (u * ∑ j, I.tailProb j u) = _
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hu.le (I.tailProb_nonneg j u)]
    rw [lintegral_congr_ae heq, lintegral_finset_sum_enn (f := fun j u => ENNReal.ofReal (u * I.tailProb j u))
      Finset.univ fun j _ => ENNReal.measurable_ofReal.comp (measurable_id.mul (I.tailProb_antitone j).measurable)]
    simp_rw [lintegral_u_tailProb_Ioi]
  have := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg hu.le (I.Q_nonneg u)),
    ENNReal.toReal_sum fun j _ => (ENNReal.div_lt_top (I.secondE_lt_top_of_SCVLe hSCV j).ne two_ne_zero).ne] at this
  rw [this, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_div]; simp [Instance.second]

lemma integral_uQ_le_scv {m : ℕ} (hm : 0 < m) {Δ : ℝ} (hΔ : 0 ≤ Δ) (hSCV : I.SCVLe Δ) :
    ∫ u in Set.Ioi (0 : ℝ), u * I.Q u ≤ (Δ + 1) * (OPT m n hm I.eqRatio).toReal / 2 := by
  rw [integral_uQ_eq_half_sum_second I hSCV]
  have hown : I.eqRatio.own ≤ (OPT m n hm I.eqRatio).toReal := by
    rw [← I.eqRatio.ownE_toReal]
    exact ENNReal.toReal_mono (OPT_lt_top hm I.eqRatio).ne (l1_own_le_OPT hm I.eqRatio)
  have hsum : ∑ j : Fin n, I.second j ≤ (Δ + 1) * I.eqRatio.own := by
    unfold Instance.own; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      have := I.second_le_of_SCVLe hΔ hSCV j
      change I.second j ≤ (Δ + 1) * ((I.eqRatio.w j : ℝ) * I.mean j)
      rw [I.eqRatio_w_real]; nlinarith
  have hΔ1 : 0 ≤ Δ + 1 := by linarith
  nlinarith

end TailIntegrals

end WseptFixedMachines
