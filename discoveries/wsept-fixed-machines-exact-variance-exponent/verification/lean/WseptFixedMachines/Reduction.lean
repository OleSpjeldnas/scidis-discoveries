import WseptFixedMachines.BasicLemmas
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Removal monotonicity and the equal-ratio reduction

- **Removal monotonicity (`OPT_sub_le`)**: for any injection `emb : Fin n' ↪ Fin n`,
  `OPT m n' hm (subInstance I emb) ≤ OPT m n hm I`.
  Proved faithfully for the full censored, adaptive, randomized, idling policy class `Policy m n`
  by explicit replay simulation (`liftPolicy`): removed jobs are simulated using independent copies
  of their processing times inside the policy's randomization seed `Ξ' = π.Ξ × (Fin n → ℝ≥0)`.
- **R (`listPolicy_prefix_eq`, `exists_wsept_order`, `wsept_cost_eq_abel`, `abel_le_OPT`)**:
  - Prefix invariance of static list scheduling (`listPolicy_prefix_eq`).
  - Existence of a nonincreasing `w_j / μ_j` order (`exists_wsept_order`).
  - Exact Abel-summation decomposition of WSEPT cost and lower bound on `OPT` by removal monotonicity.
-/

namespace WseptFixedMachines

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ## Sub-instances and inverse embedding lookup -/

section SubInstance

variable {m n n' : ℕ}

/-- Restriction of instance `I` to a subset of jobs given by an injection `emb : Fin n' ↪ Fin n`. -/
def subInstance (I : Instance n) (emb : Fin n' ↪ Fin n) : Instance n' where
  law := fun j' => I.law (emb j')
  prob := fun j' => I.prob (emb j')
  w := fun j' => I.w (emb j')
  mean_pos := fun j' => I.mean_pos (emb j')
  mean_lt_top := fun j' => I.mean_lt_top (emb j')

lemma subInstance_eqRatio (I : Instance n) (emb : Fin n' ↪ Fin n) :
    (subInstance I emb).eqRatio = subInstance I.eqRatio emb := rfl

lemma subInstance_SCVLe (I : Instance n) (emb : Fin n' ↪ Fin n) {Δ : ℝ} (h : I.SCVLe Δ) :
    (subInstance I emb).SCVLe Δ := fun j' => h (emb j')

/-- Computable partial inverse of `emb : Fin n' ↪ Fin n`. -/
def findReal (emb : Fin n' ↪ Fin n) (j : Fin n) : Option (Fin n') :=
  (List.finRange n').find? fun j' => Decidable.decide (emb j' = j)

lemma findReal_eq_some_iff (emb : Fin n' ↪ Fin n) (j : Fin n) (j' : Fin n') :
    findReal emb j = some j' ↔ emb j' = j := by
  constructor
  · intro h; simpa using List.find?_some h
  · intro heq
    cases hf : findReal emb j with
    | none =>
      unfold findReal at hf
      have := List.find?_eq_none.mp hf j' (List.mem_finRange j')
      simp [heq] at this
    | some j'' =>
      have h1 : emb j'' = j := by simpa using List.find?_some hf
      exact congrArg some (emb.injective (h1.trans heq.symm))

lemma findReal_emb (emb : Fin n' ↪ Fin n) (j' : Fin n') :
    findReal emb (emb j') = some j' := (findReal_eq_some_iff emb (emb j') j').mpr rfl

/-- Combine simulated full vector `p_sim` and real vector `p_real` along `emb`. -/
def combineP (emb : Fin n' ↪ Fin n) (p_sim : Fin n → ℝ≥0) (p_real : Fin n' → ℝ≥0)
    (j : Fin n) : ℝ≥0 :=
  match findReal emb j with
  | some j' => p_real j'
  | none => p_sim j

lemma combineP_emb (emb : Fin n' ↪ Fin n) (p_sim : Fin n → ℝ≥0) (p_real : Fin n' → ℝ≥0)
    (j' : Fin n') : combineP emb p_sim p_real (emb j') = p_real j' := by
  simp [combineP, findReal_emb]

lemma measurable_combineP (emb : Fin n' ↪ Fin n) :
    Measurable (fun q : (Fin n → ℝ≥0) × (Fin n' → ℝ≥0) => combineP emb q.1 q.2) :=
  Measurable.of_eval fun j => by
    unfold combineP
    cases findReal emb j with
    | none => exact (measurable_pi_apply j).comp measurable_fst
    | some j' => exact (measurable_pi_apply j').comp measurable_snd

/-- `combineP` pushes `I.P ⊗ (subInstance I emb).P` forward to `I.P`! -/
lemma map_combineP_eq (I : Instance n) (emb : Fin n' ↪ Fin n) :
    (I.P.prod (subInstance I emb).P).map (fun q => combineP emb q.1 q.2) = I.P := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_combineP emb) (MeasurableSet.univ_pi hs)]
  let S1 : Finset (Fin n) := Finset.univ.filter fun j => (findReal emb j).isNone
  let s1 : Fin n → Set ℝ≥0 := fun j => if j ∈ S1 then s j else Set.univ
  let s2 : Fin n' → Set ℝ≥0 := fun j' => s (emb j')
  have hpre : (fun q : (Fin n → ℝ≥0) × (Fin n' → ℝ≥0) => combineP emb q.1 q.2) ⁻¹'
      Set.univ.pi s = (Set.univ.pi s1) ×ˢ (Set.univ.pi s2) := by
    ext ⟨p1, p2⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      combineP, s1, s2, S1, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun j => ?_, fun j' => by have := h (emb j'); rwa [findReal_emb] at this⟩
      split_ifs with hnone
      · have := h j; rwa [Option.isNone_iff_eq_none.mp hnone] at this
      · trivial
    · rintro ⟨h1, h2⟩ j
      cases hf : findReal emb j with
      | none => have := h1 j; simp [hf] at this; exact this
      | some j' =>
        have heq := (findReal_eq_some_iff emb j j').mp hf
        rw [← heq]; exact h2 j'
  rw [hpre, Measure.prod_prod, Instance.P, Instance.P, Measure.pi_pi, Measure.pi_pi]
  have hprod1 : ∏ j : Fin n, I.law j (s1 j) = ∏ j ∈ S1, I.law j (s j) := by
    rw [← Finset.prod_subset (Finset.subset_univ S1)]
    · exact Finset.prod_congr rfl fun j hj => by simp [s1, hj]
    · intro j _ hj; simp [s1, hj]
  have hprod2 : ∏ j' : Fin n', (subInstance I emb).law j' (s2 j') =
      ∏ j ∈ S1ᶜ, I.law j (s j) := by
    refine Finset.prod_bij (fun j' _ => emb j')
      (fun j' _ => by simp [S1, findReal_emb])
      (fun _ _ _ _ h => emb.injective h)
      (fun j hj => by
        simp only [Finset.mem_compl, S1, Finset.mem_filter, Finset.mem_univ, true_and,
          Option.isNone_iff_eq_none] at hj
        cases hf : findReal emb j with
        | none => exact absurd hf hj
        | some j' => exact ⟨j', Finset.mem_univ j', (findReal_eq_some_iff emb j j').mp hf⟩)
      (fun _ _ => rfl)
  rw [hprod1, hprod2, Finset.prod_mul_prod_compl]

end SubInstance

/-! ## Removal monotonicity via censored replay simulation -/

section RemovalMonotonicity

variable {m n n' : ℕ}

/-- `startJob` with `ℝ≥0∞` processing times (used internally for replay with `⊤` censoring). -/
noncomputable def simStartJob (s : State m n) (fp : Fin n → ℝ≥0∞) (τ' : ℝ≥0∞)
    (j : Fin n) (i : Fin m) : State m n :=
  let c := τ' + fp j
  let r : Fin (n + 1) := ⟨min (s.startedCount + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  { t := τ'
    startedCount := s.startedCount + 1
    rank := Function.update s.rank j r
    done := Function.update s.done j (Decidable.decide (c ≤ τ'))
    mach := Function.update s.mach j i
    start := Function.update s.start j τ'
    finish := Function.update s.finish j c }

lemma simStartJob_eq_startJob (s : State m n) (p : Fin n → ℝ≥0) (τ' : ℝ≥0∞)
    (j : Fin n) (i : Fin m) :
    simStartJob s (fun k => (p k : ℝ≥0∞)) τ' j i = s.startJob p τ' j i := rfl

/-- Censored duration vector visible from real observation `obs'` and simulated vector `p_sim`. -/
noncomputable def fakeP (emb : Fin n' ↪ Fin n) (p_sim : Fin n → ℝ≥0) (obs' : Obs m n')
    (j : Fin n) : ℝ≥0∞ :=
  match findReal emb j with
  | some j' => if (obs'.2 j').2.1 then (obs'.2 j').2.2.2.2 - (obs'.2 j').2.2.2.1 else ⊤
  | none => (p_sim j : ℝ≥0∞)

/-- Replay simulator for `liftPolicy`: steps `decideFn` using `fp` until either `decideFn`
requests an unstarted real job `j'` (emits `startAt τ' j' i`) or terminates (emits `wait`). -/
noncomputable def replay (hm : 0 < m) (emb : Fin n' ↪ Fin n) (decideFn : Obs m n → Dec m n)
    (fp : Fin n → ℝ≥0∞) (obs' : Obs m n') : ℕ → State m n → Dec m n'
  | 0, _ => (false, 0, 0, ⟨0, hm⟩)
  | k + 1, s =>
    if s.t = ⊤ then (false, 0, 0, ⟨0, hm⟩)
    else
      let d := decideFn s.toObs
      if d.1 then
        if hjn : d.2.2.1.1 < n then
          let τ' := max s.t (d.2.1 : ℝ≥0∞)
          let j : Fin n := ⟨d.2.2.1.1, hjn⟩
          let i := d.2.2.2
          if !s.isStarted j && s.isFree i && Decidable.decide (s.startedCount < n) then
            if τ' < s.nextComp then
              match findReal emb j with
              | some j' =>
                if (obs'.2 j').1 = 0 then (true, τ'.toNNReal, j'.castSucc, i)
                else replay hm emb decideFn fp obs' k (simStartJob s fp τ' j i)
              | none => replay hm emb decideFn fp obs' k (simStartJob s fp τ' j i)
            else replay hm emb decideFn fp obs' k s.waitStep
          else replay hm emb decideFn fp obs' k s.waitStep
        else replay hm emb decideFn fp obs' k s.waitStep
      else replay hm emb decideFn fp obs' k s.waitStep

lemma measurable_simStartJob {α : Type*} [MeasurableSpace α]
    {s : α → State m n} {fp : α → Fin n → ℝ≥0∞} {τ' : α → ℝ≥0∞} {j : α → Fin n} {i : α → Fin m}
    (hs : Measurable s) (hfp : Measurable fp) (hτ' : Measurable τ') (hj : Measurable j)
    (hi : Measurable i) :
    Measurable (fun a => simStartJob (s a) (fp a) (τ' a) (j a) (i a)) := by
  have hfpj : Measurable (fun a => fp a (j a)) := by
    have eq : (fun a => fp a (j a)) = fun a =>
        Finset.univ.sum fun k : Fin n => if j a = k then fp a k else 0 := by funext a; simp
    rw [eq]
    exact Finset.measurable_sum _ fun k _ =>
      Measurable.ite (measurableSet_eq_fun hj measurable_const)
        ((measurable_pi_apply k).comp hfp) measurable_const
  have hc := hτ'.add hfpj
  have hcnt := State.measurable_startedCount.comp hs
  have hrnew : Measurable (fun a =>
      (⟨min ((s a).startedCount + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (n + 1))) :=
    (measurable_of_countable (fun c : ℕ =>
      (⟨min (c + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (n + 1)))).comp hcnt
  have hdone_new : Measurable (fun a => Decidable.decide (τ' a + fp a (j a) ≤ τ' a)) := by
    have eq : (fun a => Decidable.decide (τ' a + fp a (j a) ≤ τ' a)) =
        fun a => if τ' a + fp a (j a) ≤ τ' a then true else false := by
      funext a; by_cases h : τ' a + fp a (j a) ≤ τ' a <;> simp [h]
    rw [eq]; exact Measurable.ite (measurableSet_le hc hτ') measurable_const measurable_const
  rw [State.measurable_iff]
  have heq : (fun a => (simStartJob (s a) (fp a) (τ' a) (j a) (i a)).toTuple) =
      fun a => (τ' a, (s a).startedCount + 1,
        Function.update (s a).rank (j a) ⟨min ((s a).startedCount + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
        Function.update (s a).done (j a) (Decidable.decide (τ' a + fp a (j a) ≤ τ' a)),
        Function.update (s a).mach (j a) (i a),
        Function.update (s a).start (j a) (τ' a),
        Function.update (s a).finish (j a) (τ' a + fp a (j a))) := rfl
  rw [heq]
  exact hτ'.prodMk <| ((measurable_of_countable (· + 1)).comp hcnt).prodMk <|
    (measurable_update_fin (State.measurable_rank.comp hs) hj hrnew).prodMk <|
    (measurable_update_fin (State.measurable_done.comp hs) hj hdone_new).prodMk <|
    (measurable_update_fin (State.measurable_mach.comp hs) hj hi).prodMk <|
    (measurable_update_fin (State.measurable_start.comp hs) hj hτ').prodMk
      (measurable_update_fin (State.measurable_finish.comp hs) hj hc)

lemma measurable_fakeP (emb : Fin n' ↪ Fin n) :
    Measurable (fun q : (Fin n → ℝ≥0) × Obs m n' => fakeP emb q.1 q.2) :=
  Measurable.of_eval fun j => by
    unfold fakeP
    cases findReal emb j with
    | none => exact ENNReal.continuous_coe.measurable.comp ((measurable_pi_apply j).comp measurable_fst)
    | some j' =>
      have hj := (measurable_pi_apply j').comp
        (measurable_snd.comp (measurable_snd : Measurable (fun q : (Fin n → ℝ≥0) × Obs m n' => q.2)))
      have hdone := measurable_fst.comp (measurable_snd.comp hj)
      have hst := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hj)))
      have hfn := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hj)))
      exact Measurable.ite (measurableSet_eq_fun hdone measurable_const)
        (hfn.sub hst) measurable_const

private lemma replay_succ (hm : 0 < m) (emb : Fin n' ↪ Fin n) (decideFn : Obs m n → Dec m n)
    (fp : Fin n → ℝ≥0∞) (obs' : Obs m n') (k : ℕ) (s : State m n) :
    replay hm emb decideFn fp obs' (k + 1) s =
      if s.t = ⊤ then (false, 0, 0, ⟨0, hm⟩)
      else
        let d := decideFn s.toObs
        if d.1 then
          if hjn : d.2.2.1.1 < n then
            let τ' := max s.t (d.2.1 : ℝ≥0∞)
            let j : Fin n := ⟨d.2.2.1.1, hjn⟩
            if !s.isStarted j && s.isFree d.2.2.2 && Decidable.decide (s.startedCount < n) then
              if τ' < s.nextComp then
                match findReal emb j with
                | some j' =>
                  if (obs'.2 j').1 = 0 then (true, τ'.toNNReal, j'.castSucc, d.2.2.2)
                  else replay hm emb decideFn fp obs' k (simStartJob s fp τ' j d.2.2.2)
                | none => replay hm emb decideFn fp obs' k (simStartJob s fp τ' j d.2.2.2)
              else replay hm emb decideFn fp obs' k s.waitStep
            else replay hm emb decideFn fp obs' k s.waitStep
          else replay hm emb decideFn fp obs' k s.waitStep
        else replay hm emb decideFn fp obs' k s.waitStep := rfl

lemma measurable_replay (hm : 0 < m) (emb : Fin n' ↪ Fin n) (π : Policy m n) (k : ℕ) :
    ∀ {α : Type*} [MeasurableSpace α] {ξ : α → π.Ξ} {fp : α → Fin n → ℝ≥0∞}
      {obs' : α → Obs m n'} {s : α → State m n},
      Measurable ξ → Measurable fp → Measurable obs' → Measurable s →
      Measurable (fun a => replay hm emb (π.decide (ξ a)) (fp a) (obs' a) k (s a)) := by
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _; exact measurable_const
  | succ k ih =>
    intro α _ ξ fp obs' s hξ hfp hobs hs
    obtain ⟨_, hτ', hjc, hi, ht, hG⟩ := π.measurable_guard hξ hs
    have hwait := ih hξ hfp hobs (State.measurable_waitStep hs)
    by_cases hn : n = 0
    · have eq : (fun a => replay hm emb (π.decide (ξ a)) (fp a) (obs' a) (k + 1) (s a)) =
          fun a => if (s a).t = ⊤ then (false, 0, 0, ⟨0, hm⟩)
            else replay hm emb (π.decide (ξ a)) (fp a) (obs' a) k (s a).waitStep := by
        funext a; rw [replay_succ]; dsimp only
        by_cases h1 : (s a).t = ⊤
        · rw [if_pos h1, if_pos h1]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : (π.decide (ξ a) (s a).toObs).1 = true
          · rw [if_pos h2, dif_neg (by omega)]
          · rw [if_neg h2]
      rw [eq]; exact Measurable.ite ht measurable_const hwait
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      let jFn : α → Fin n := fun a =>
        if h : (π.decide (ξ a) (s a).toObs).2.2.1.1 < n then ⟨_, h⟩ else ⟨0, hpos⟩
      have hjFn : Measurable jFn :=
        (measurable_of_countable (fun r : Fin (n + 1) =>
          if h : r.1 < n then (⟨r.1, h⟩ : Fin n) else ⟨0, hpos⟩)).comp hjc
      have hsim := ih hξ hfp hobs (measurable_simStartJob hs hfp hτ' hjFn hi)
      let emit : α → Dec m n' := fun a =>
        match findReal emb (jFn a) with
        | some j' =>
          if ((obs' a).2 j').1 = 0 then
            (true, (max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞)).toNNReal,
              j'.castSucc, (π.decide (ξ a) (s a).toObs).2.2.2)
          else replay hm emb (π.decide (ξ a)) (fp a) (obs' a) k
            (simStartJob (s a) (fp a) (max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞))
              (jFn a) (π.decide (ξ a) (s a).toObs).2.2.2)
        | none => replay hm emb (π.decide (ξ a)) (fp a) (obs' a) k
            (simStartJob (s a) (fp a) (max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞))
              (jFn a) (π.decide (ξ a) (s a).toObs).2.2.2)
      have hemit : Measurable emit := by
        have hsum : ∀ (S : Finset (Fin n)), Measurable (fun a =>
            if jFn a ∈ S then emit a else (false, 0, 0, ⟨0, hm⟩)) := by
          intro S; classical
          induction S using Finset.induction_on with
          | empty => simp [measurable_const]
          | insert j S hjS ihS =>
            have hbranch : Measurable (fun a =>
                match findReal emb j with
                | some j' =>
                  if ((obs' a).2 j').1 = 0 then
                    (true, (max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞)).toNNReal,
                      j'.castSucc, (π.decide (ξ a) (s a).toObs).2.2.2)
                  else replay hm emb (π.decide (ξ a)) (fp a) (obs' a) k
                    (simStartJob (s a) (fp a) (max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞))
                      (jFn a) (π.decide (ξ a) (s a).toObs).2.2.2)
                | none => replay hm emb (π.decide (ξ a)) (fp a) (obs' a) k
                    (simStartJob (s a) (fp a) (max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞))
                      (jFn a) (π.decide (ξ a) (s a).toObs).2.2.2)) := by
              cases findReal emb j with
              | none => exact hsim
              | some j' =>
                have hrk := measurable_fst.comp ((measurable_pi_apply j').comp (measurable_snd.comp hobs))
                have hdec : Measurable (fun a =>
                    (true, (max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞)).toNNReal,
                      j'.castSucc, (π.decide (ξ a) (s a).toObs).2.2.2)) :=
                  measurable_const.prodMk ((ENNReal.measurable_toNNReal.comp hτ').prodMk
                    (measurable_const.prodMk hi))
                exact Measurable.ite (measurableSet_eq_fun hrk measurable_const) hdec hsim
            have eq : (fun a => if jFn a ∈ insert j S then emit a else (false, 0, 0, ⟨0, hm⟩)) =
                fun a => if jFn a = j then
                  (match findReal emb j with
                  | some j' =>
                    if ((obs' a).2 j').1 = 0 then
                      (true, (max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞)).toNNReal,
                        j'.castSucc, (π.decide (ξ a) (s a).toObs).2.2.2)
                    else replay hm emb (π.decide (ξ a)) (fp a) (obs' a) k
                      (simStartJob (s a) (fp a) (max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞))
                        (jFn a) (π.decide (ξ a) (s a).toObs).2.2.2)
                  | none => replay hm emb (π.decide (ξ a)) (fp a) (obs' a) k
                      (simStartJob (s a) (fp a) (max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞))
                        (jFn a) (π.decide (ξ a) (s a).toObs).2.2.2))
                else if jFn a ∈ S then emit a else (false, 0, 0, ⟨0, hm⟩) := by
              funext a; by_cases h : jFn a = j
              · simp [h, emit]
              · simp [h]
            rw [eq]; exact Measurable.ite (measurableSet_eq_fun hjFn measurable_const) hbranch ihS
        simpa using hsum Finset.univ
      have eq : (fun a => replay hm emb (π.decide (ξ a)) (fp a) (obs' a) (k + 1) (s a)) =
          fun a => if (s a).t = ⊤ then (false, 0, 0, ⟨0, hm⟩)
            else if (π.decide (ξ a) (s a).toObs).1 = true ∧
              ∃ hjn : (π.decide (ξ a) (s a).toObs).2.2.1.1 < n,
                !(s a).isStarted ⟨(π.decide (ξ a) (s a).toObs).2.2.1.1, hjn⟩ = true ∧
                (s a).isFree (π.decide (ξ a) (s a).toObs).2.2.2 = true ∧ (s a).startedCount < n ∧
                max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞) < (s a).nextComp
            then emit a
            else replay hm emb (π.decide (ξ a)) (fp a) (obs' a) k (s a).waitStep := by
        funext a; rw [replay_succ]; dsimp only
        by_cases h1 : (s a).t = ⊤
        · rw [if_pos h1, if_pos h1]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : (π.decide (ξ a) (s a).toObs).1 = true
          · rw [if_pos h2]
            by_cases hjn : (π.decide (ξ a) (s a).toObs).2.2.1.1 < n
            · rw [dif_pos hjn]
              by_cases h3 : !(s a).isStarted ⟨_, hjn⟩ = true ∧
                  (s a).isFree (π.decide (ξ a) (s a).toObs).2.2.2 = true ∧
                  (s a).startedCount < n ∧
                  max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞) < (s a).nextComp
              · have hok : (!(s a).isStarted ⟨_, hjn⟩ &&
                    (s a).isFree (π.decide (ξ a) (s a).toObs).2.2.2 &&
                    Decidable.decide ((s a).startedCount < n)) = true :=
                  Bool.and_eq_true _ _ |>.mpr ⟨Bool.and_eq_true _ _ |>.mpr ⟨h3.1, h3.2.1⟩, decide_eq_true h3.2.2.1⟩
                rw [if_pos hok, if_pos h3.2.2.2, if_pos ⟨h2, hjn, h3⟩]
                simp [emit, jFn, hjn]
              · rw [if_neg (show ¬ ((π.decide (ξ a) (s a).toObs).1 = true ∧ ∃ hjn' : _, _) from fun ⟨_, hjn', h'⟩ => h3 h')]
                by_cases hok : (!(s a).isStarted ⟨_, hjn⟩ &&
                    (s a).isFree (π.decide (ξ a) (s a).toObs).2.2.2 &&
                    Decidable.decide ((s a).startedCount < n)) = true
                · rw [if_pos hok]
                  by_cases hlt : max (s a).t ((π.decide (ξ a) (s a).toObs).2.1 : ℝ≥0∞) < (s a).nextComp
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                    exact absurd ⟨hok.1.1, hok.1.2, hok.2, hlt⟩ h3
                  · rw [if_neg hlt]
                · rw [if_neg hok]
            · rw [dif_neg hjn, if_neg (fun ⟨_, hjn', _⟩ => hjn hjn')]
          · rw [if_neg h2, if_neg (fun ⟨h2', _⟩ => h2 h2')]
      rw [eq]; exact Measurable.ite ht measurable_const (Measurable.ite hG hemit hwait)

/-- The simulated policy on `subInstance I emb` induced by any full policy `π : Policy m n`. -/
noncomputable def liftPolicy (hm : 0 < m) (I : Instance n) (emb : Fin n' ↪ Fin n)
    (π : Policy m n) : Policy m n' where
  Ξ := π.Ξ × (Fin n → ℝ≥0)
  ν := π.ν.prod I.P
  decide := fun ξp obs' => replay hm emb (π.decide ξp.1) (fakeP emb ξp.2 obs') obs' (2 * n + 1) (State.init hm)
  measurable_decide :=
    measurable_replay hm emb π (2 * n + 1)
      (measurable_fst.comp measurable_fst)
      ((measurable_fakeP emb).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      measurable_snd measurable_const

/-! ### Simulation correctness of `liftPolicy` -/

private lemma waitStep_t_eq (s : State m n) : s.waitStep.t = s.nextComp := by
  unfold State.waitStep; dsimp only; split_ifs with h <;> simp [h, State.advanceTo]

/-- Minimal invariant ensuring `waitStep` and `simStartJob` never move time backwards. -/
private def InvT (s : State m n) : Prop :=
  ∀ j : Fin n, s.isRunning j = true → s.t ≤ s.finish j

private lemma InvT.t_le_nextComp {s : State m n} (h : InvT s) : s.t ≤ s.nextComp :=
  Finset.le_inf fun j hj => h j (Finset.mem_filter.mp hj).2

private lemma InvT.waitStep {s : State m n} (h : InvT s) : InvT s.waitStep := by
  intro j hj
  unfold State.waitStep at hj ⊢; dsimp only at hj ⊢
  by_cases hc : s.nextComp = ⊤
  · simp only [hc, ↓reduceIte] at hj ⊢
    rw [State.isRunning_iff] at hj
    have hle := h.t_le_nextComp
    have hfn : s.nextComp ≤ s.finish j :=
      Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        rw [State.isRunning_iff]; exact hj⟩)
    rw [hc] at hfn; exact hfn
  · simp only [hc, ↓reduceIte] at hj ⊢
    rw [State.isRunning_iff] at hj
    have hnd : (s.done j || (s.isStarted j && decide (s.finish j ≤ s.nextComp))) = false := hj.2
    have hst : s.isStarted j = true := (State.isStarted_iff s j).mpr hj.1
    rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hnd
    have hnot_le : ¬ s.finish j ≤ s.nextComp := by
      rcases hnd.2 with h1 | h2
      · rw [hst] at h1; exact Bool.noConfusion h1
      · exact of_decide_eq_false h2
    exact (lt_of_not_ge hnot_le).le

private lemma InvT.simStartJob {s : State m n} (h : InvT s) (fp : Fin n → ℝ≥0∞)
    {τ' : ℝ≥0∞} {j : Fin n} {i : Fin m}
    (hlt : τ' < s.nextComp) : InvT (simStartJob s fp τ' j i) := by
  intro k hk
  by_cases hkj : k = j
  · subst hkj
    change τ' ≤ Function.update s.finish k (τ' + fp k) k
    rw [Function.update_self]; exact le_self_add
  · rw [State.isRunning_iff] at hk
    have hkr : s.isRunning k = true := by
      rw [State.isRunning_iff]
      refine ⟨fun h0 => hk.1 ?_, ?_⟩
      · change Function.update s.rank j _ k = 0; rw [Function.update_of_ne hkj]; exact h0
      · have hd := hk.2
        change Function.update s.done j _ k = false at hd
        rwa [Function.update_of_ne hkj] at hd
    have hfn : s.nextComp ≤ s.finish k :=
      Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkr⟩)
    change τ' ≤ Function.update s.finish j (τ' + fp j) k
    rw [Function.update_of_ne hkj]; exact le_trans hlt.le hfn

/-- `replay` only ever emits start times `≥ s.t` (or `false`). -/
private lemma replay_ge (hm : 0 < m) (emb : Fin n' ↪ Fin n) (decideFn : Obs m n → Dec m n)
    (fp : Fin n → ℝ≥0∞) (obs' : Obs m n') :
    ∀ (k : ℕ) (s : State m n) (c : ℝ≥0∞), InvT s → c ≤ s.t → c < ⊤ →
      let d := replay hm emb decideFn fp obs' k s
      d.1 = false ∨ c ≤ (d.2.1 : ℝ≥0∞) := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _; exact Or.inl rfl
  | succ k ih =>
    intro s c hinv hc hctop
    rw [replay_succ]; dsimp only
    split_ifs with ht hd hjn hok hlt
    · exact Or.inl rfl
    · have hτ : max s.t ((decideFn s.toObs).2.1 : ℝ≥0∞) < ⊤ :=
        max_lt_iff.mpr ⟨(lt_top_iff_ne_top.mpr ht), ENNReal.coe_lt_top⟩
      cases hf : findReal emb ⟨(decideFn s.toObs).2.2.1.1, hjn⟩ with
      | none =>
        exact ih _ c (hinv.simStartJob fp hlt) (le_trans hc (le_max_left _ _)) hctop
      | some j' =>
        dsimp only
        split_ifs
        · right
          rw [ENNReal.coe_toNNReal hτ.ne]
          exact le_trans hc (le_max_left _ _)
        · exact ih _ c (hinv.simStartJob fp hlt) (le_trans hc (le_max_left _ _)) hctop
    · exact ih _ c hinv.waitStep (le_trans hc (by rw [waitStep_t_eq]; exact hinv.t_le_nextComp)) hctop
    · exact ih _ c hinv.waitStep (le_trans hc (by rw [waitStep_t_eq]; exact hinv.t_le_nextComp)) hctop
    · exact ih _ c hinv.waitStep (le_trans hc (by rw [waitStep_t_eq]; exact hinv.t_le_nextComp)) hctop
    · exact ih _ c hinv.waitStep (le_trans hc (by rw [waitStep_t_eq]; exact hinv.t_le_nextComp)) hctop

lemma nextComp_le_finish_of_running {s : State m n} {j : Fin n}
    (hj : s.isStarted j = true) (hd : s.done j = false) :
    s.nextComp ≤ s.finish j := by
  unfold State.nextComp
  exact Finset.inf_le (by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ j, by simp [State.isRunning, hj, hd]⟩)

/-- Next time at which `State.step decideFn p s` acts (`⊤` when halted). -/
private noncomputable def nextEventTime (decideFn : Obs m n → Dec m n) (s : State m n) : ℝ≥0∞ :=
  if s.t = ⊤ then ⊤
  else
    let d := decideFn s.toObs
    if d.1 then
      if hjn : d.2.2.1.1 < n then
        let τ' := max s.t (d.2.1 : ℝ≥0∞)
        let j : Fin n := ⟨d.2.2.1.1, hjn⟩
        if !s.isStarted j && s.isFree d.2.2.2 && Decidable.decide (s.startedCount < n) then
          if τ' < s.nextComp then τ' else s.nextComp
        else s.nextComp
      else s.nextComp
    else s.nextComp

private lemma t_le_nextEventTime {p : Fin n → ℝ≥0} (decideFn : Obs m n → Dec m n) {s : State m n}
    (hs : Valid p s) : s.t ≤ nextEventTime decideFn s := by
  unfold nextEventTime; dsimp only
  split_ifs with ht hd hjn hok hlt
  · exact le_top
  · exact le_max_left _ _
  · exact le_trans (by
      exact le_of_lt (by
        by_contra hge; push Not at hge
        have : s.nextComp ≤ s.t := hge
        have hnc := hs.t_lt_nextComp ht
        exact not_lt_of_ge this hnc)) (le_refl _)
  · exact (hs.t_lt_nextComp ht).le
  · exact (hs.t_lt_nextComp ht).le
  · exact (hs.t_lt_nextComp ht).le

/-- Replay step relation: `s_sim` (run with `fp`) matches `s_full` (run with `p_full`),
except unfinished real jobs in `s'` have `finish = ⊤` in `s_sim`. -/
private structure SameUpTo (emb : Fin n' ↪ Fin n) (p_sim : Fin n → ℝ≥0) (p_real : Fin n' → ℝ≥0)
    (s' : State m n') (s_sim s_full : State m n) : Prop where
  valid_full : Valid (combineP emb p_sim p_real) s_full
  t_eq : s_sim.t = s_full.t
  cnt_eq : s_sim.startedCount = s_full.startedCount
  rank_eq : s_sim.rank = s_full.rank
  mach_eq : s_sim.mach = s_full.mach
  start_eq : s_sim.start = s_full.start
  real_sub : ∀ j' : Fin n', s_full.isStarted (emb j') = true → s'.isStarted j' = true
  real_data : ∀ j' : Fin n', s_full.isStarted (emb j') = true →
    s'.mach j' = s_full.mach (emb j') ∧
    s'.start j' = s_full.start (emb j') ∧
    s'.finish j' = s_full.finish (emb j')
  job_agree : ∀ j : Fin n,
    match findReal emb j with
    | some j' =>
      if s_full.isStarted j = true ∧ s'.isStarted j' = true ∧ s'.done j' = false then
        s_sim.finish j = ⊤ ∧ s_sim.done j = false ∧ s_full.done j = false ∧
          s_full.finish j = s'.finish j' ∧ s'.nextComp ≤ s_full.finish j
      else s_sim.finish j = s_full.finish j ∧ s_sim.done j = s_full.done j
    | none => s_sim.finish j = s_full.finish j ∧ s_sim.done j = s_full.done j

private lemma SameUpTo.isStarted_eq {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {s' : State m n'} {s_sim s_full : State m n}
    (h : SameUpTo emb p_sim p_real s' s_sim s_full) (j : Fin n) :
    s_sim.isStarted j = s_full.isStarted j := by
  simp [State.isStarted, h.rank_eq]

private lemma SameUpTo.done_eq {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {s' : State m n'} {s_sim s_full : State m n}
    (h : SameUpTo emb p_sim p_real s' s_sim s_full) (j : Fin n) :
    s_sim.done j = s_full.done j := by
  have hj := h.job_agree j
  cases hf : findReal emb j with
  | none => simp only [hf] at hj; exact hj.2
  | some j' =>
    simp only [hf] at hj; split_ifs at hj
    · exact hj.2.1.trans hj.2.2.1.symm
    · exact hj.2

private lemma SameUpTo.toObs_eq {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {s' : State m n'} {s_sim s_full : State m n}
    (h : SameUpTo emb p_sim p_real s' s_sim s_full) :
    s_sim.toObs = s_full.toObs := by
  refine Prod.ext h.t_eq (funext fun j => ?_)
  have hfd : s_sim.done j = true → s_sim.finish j = s_full.finish j := by
    have hj := h.job_agree j
    cases hf : findReal emb j with
    | none => simp only [hf] at hj; exact fun _ => hj.1
    | some j' =>
      simp only [hf] at hj; split_ifs at hj
      · exact fun hd => by simp [hj.2.1] at hd
      · exact fun _ => hj.1
  simp only [State.toObs, congrFun h.rank_eq j, congrFun h.mach_eq j, congrFun h.start_eq j, h.done_eq j]
  by_cases hd : s_full.done j = true
  · simp [hd, hfd (h.done_eq j ▸ hd)]
  · simp [hd]

private lemma SameUpTo.isFree_eq {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {s' : State m n'} {s_sim s_full : State m n}
    (h : SameUpTo emb p_sim p_real s' s_sim s_full) (i : Fin m) :
    s_sim.isFree i = s_full.isFree i := by
  unfold State.isFree State.isRunning; congr 1; funext j
  rw [h.isStarted_eq j, h.done_eq j, h.mach_eq]

private lemma SameUpTo.running_eq {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {s' : State m n'} {s_sim s_full : State m n}
    (h : SameUpTo emb p_sim p_real s' s_sim s_full) :
    (Finset.univ.filter fun j => s_sim.isRunning j = true) = (Finset.univ.filter fun j => s_full.isRunning j = true) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, State.isRunning_iff, h.rank_eq, h.done_eq j]

private lemma SameUpTo.wpotential_eq {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {s' : State m n'} {s_sim s_full : State m n}
    (h : SameUpTo emb p_sim p_real s' s_sim s_full) :
    s_sim.wpotential = s_full.wpotential := by
  simp [State.wpotential, h.cnt_eq, h.running_eq]

private lemma SameUpTo.nextComp_min_eq {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {s' : State m n'} {s_sim s_full : State m n}
    (h : SameUpTo emb p_sim p_real s' s_sim s_full) :
    min s_sim.nextComp s'.nextComp = min s_full.nextComp s'.nextComp := by
  unfold State.nextComp; rw [h.running_eq]
  have hfold : ∀ (S : Finset (Fin n)),
      min (S.inf s_sim.finish) s'.nextComp = min (S.inf s_full.finish) s'.nextComp := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | insert j S _ ih =>
      simp only [Finset.inf_insert]
      change min (min (s_sim.finish j) (S.inf s_sim.finish)) s'.nextComp =
        min (min (s_full.finish j) (S.inf s_full.finish)) s'.nextComp
      have hassoc : ∀ a b c : ℝ≥0∞, min (min a b) c = min (min a c) (min b c) := fun a b c =>
        le_antisymm
          (le_min (le_min (le_trans (min_le_left _ _) (min_le_left _ _)) (min_le_right _ _))
            (le_min (le_trans (min_le_left _ _) (min_le_right _ _)) (min_le_right _ _)))
          (le_min (le_min (le_trans (min_le_left _ _) (min_le_left _ _))
              (le_trans (min_le_right _ _) (min_le_left _ _)))
            (le_trans (min_le_left _ _) (min_le_right _ _)))
      rw [hassoc (s_sim.finish j), hassoc (s_full.finish j), ih]
      have hterm : min (s_sim.finish j) s'.nextComp = min (s_full.finish j) s'.nextComp := by
        have hj := h.job_agree j
        cases hf : findReal emb j with
        | none => simp only [hf] at hj; rw [hj.1]
        | some j' =>
          simp only [hf] at hj; split_ifs at hj
          · rw [hj.1, min_eq_right (le_top : s'.nextComp ≤ ⊤), min_eq_right hj.2.2.2.2]
          · rw [hj.1]
      rw [hterm]
  exact hfold (Finset.univ.filter fun j => s_full.isRunning j = true)

private lemma SameUpTo.invT {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {s' : State m n'} {s_sim s_full : State m n}
    (h : SameUpTo emb p_sim p_real s' s_sim s_full) : InvT s_sim := by
  intro j hj
  have hrf : s_full.isRunning j = true := by
    rw [State.isRunning_iff] at hj ⊢; rwa [← h.rank_eq, ← h.done_eq j]
  have hf_ge : s_full.t ≤ s_full.finish j := h.valid_full.t_lt_finish_of_running hrf |>.le
  have hle : s_full.finish j ≤ s_sim.finish j := by
    have hj' := h.job_agree j
    cases hf : findReal emb j with
    | none => simp only [hf] at hj'; exact hj'.1.symm.le
    | some j' =>
      simp only [hf] at hj'; split_ifs at hj'
      · rw [hj'.1]; exact le_top
      · exact hj'.1.symm.le
  exact le_trans (h.t_eq.symm ▸ hf_ge) hle

private lemma SameUpTo.lt_nextComp_iff {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {s' : State m n'} {s_sim s_full : State m n}
    (h : SameUpTo emb p_sim p_real s' s_sim s_full) {τ : ℝ≥0∞} (hτ : τ < s'.nextComp) :
    τ < s_sim.nextComp ↔ τ < s_full.nextComp := by
  rw [show (τ < s_sim.nextComp) ↔ (τ < min s_sim.nextComp s'.nextComp) from (lt_min_iff.trans (and_iff_left hτ)).symm,
    h.nextComp_min_eq, lt_min_iff, and_iff_left hτ]

private lemma SameUpTo.nextComp_eq_of_lt {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {s' : State m n'} {s_sim s_full : State m n}
    (h : SameUpTo emb p_sim p_real s' s_sim s_full) (hlt : s_full.nextComp < s'.nextComp) :
    s_sim.nextComp = s_full.nextComp := by
  have hm := h.nextComp_min_eq
  rw [min_eq_left hlt.le] at hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · rw [min_eq_left (le_trans h1.le hlt.le)] at hm; exact hne hm
  · exact not_lt_of_ge hm.le (lt_min h2 hlt)

private lemma SameUpTo.waitStep {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {s' : State m n'} {s_sim s_full : State m n}
    (h : SameUpTo emb p_sim p_real s' s_sim s_full) (hlt : s_full.nextComp < s'.nextComp) :
    SameUpTo emb p_sim p_real s' s_sim.waitStep s_full.waitStep := by
  have hnc := h.nextComp_eq_of_lt hlt
  have hne_top : s_full.nextComp ≠ ⊤ := (lt_of_lt_of_le hlt le_top).ne
  have hne_top_s : s_sim.nextComp ≠ ⊤ := hnc ▸ hne_top
  have hfs := State.waitStep_fields s_sim
  have hff := State.waitStep_fields s_full
  have ht_eq : s_sim.waitStep.t = s_full.waitStep.t := by rw [waitStep_t_eq, waitStep_t_eq, hnc]
  have hd_sim : ∀ j, s_sim.waitStep.done j =
      (s_sim.done j || (s_sim.isStarted j && decide (s_sim.finish j ≤ s_sim.nextComp))) := fun j => by
    unfold State.waitStep; dsimp only; rw [if_neg hne_top_s]; rfl
  have hd_full : ∀ j, s_full.waitStep.done j =
      (s_full.done j || (s_full.isStarted j && decide (s_full.finish j ≤ s_full.nextComp))) := fun j => by
    unfold State.waitStep; dsimp only; rw [if_neg hne_top]; rfl
  refine ⟨h.valid_full.waitStep, ht_eq, by rw [hfs.1, hff.1, h.cnt_eq],
    by rw [hfs.2.1, hff.2.1, h.rank_eq], by rw [hfs.2.2.1, hff.2.2.1, h.mach_eq],
    by rw [hfs.2.2.2.1, hff.2.2.2.1, h.start_eq],
    fun j' hj' => h.real_sub j' (by simpa [State.isStarted, hff.2.1] using hj'),
    fun j' hj' => by
      have := h.real_data j' (by simpa [State.isStarted, hff.2.1] using hj')
      simpa [hff.2.2.1, hff.2.2.2.1, hff.2.2.2.2] using this,
    fun j => ?_⟩
  have hj := h.job_agree j
  cases hf : findReal emb j with
  | none =>
    simp only [hf] at hj ⊢
    refine ⟨by rw [hfs.2.2.2.2, hff.2.2.2.2, hj.1], ?_⟩
    rw [hd_sim j, hd_full j, hj.1, hj.2, h.isStarted_eq j, hnc]
  | some j' =>
    simp only [hf] at hj ⊢
    rw [show s_full.waitStep.isStarted j = s_full.isStarted j by simp [State.isStarted, hff.2.1]]
    split_ifs with hc
    · rw [if_pos hc] at hj
      have hfd_sim : s_sim.waitStep.done j = false := by
        rw [hd_sim j, hj.2.1, hj.1]; simp [not_le_of_gt (lt_of_lt_of_le (hnc ▸ hlt) le_top)]
      have hfd_full : s_full.waitStep.done j = false := by
        rw [hd_full j, hj.2.2.1]; simp [not_le_of_gt (lt_of_lt_of_le hlt hj.2.2.2.2)]
      exact ⟨by rw [hfs.2.2.2.2, hj.1], hfd_sim, hfd_full,
        by rw [hff.2.2.2.2, hj.2.2.2.1], by rw [hff.2.2.2.2]; exact hj.2.2.2.2⟩
    · rw [if_neg hc] at hj
      refine ⟨by rw [hfs.2.2.2.2, hff.2.2.2.2, hj.1], ?_⟩
      rw [hd_sim j, hd_full j, hj.1, hj.2, h.isStarted_eq j, hnc]

private lemma SameUpTo.startStep {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {s' : State m n'} {s_sim s_full : State m n}
    (hs' : Valid p_real s') (h : SameUpTo emb p_sim p_real s' s_sim s_full)
    (τ' : ℝ≥0∞) (j : Fin n) (i : Fin m)
    (hj_new : s_full.isStarted j = false) (hi_free : s_full.isFree i = true)
    (hcnt : s_full.startedCount < n) (hτ_lt : τ' < s_full.nextComp)
    (hτ_ge : s_full.t ≤ τ') (hτ_fin : τ' < ⊤)
    (hreal : ∀ j', findReal emb j = some j' →
      s'.isStarted j' = true ∧ s'.mach j' = i ∧ s'.start j' = τ' ∧
      (s'.done j' = false → s'.nextComp ≤ s'.finish j')) :
    SameUpTo emb p_sim p_real s'
      (simStartJob s_sim (fakeP emb p_sim s'.toObs) τ' j i)
      (s_full.startJob (combineP emb p_sim p_real) τ' j i) := by
  set p_full := combineP emb p_sim p_real
  set fp := fakeP emb p_sim s'.toObs
  have hst_j' : ∀ j', findReal emb j = some j' → s'.finish j' = τ' + (p_real j' : ℝ≥0∞) := fun j' hf => by
    rw [hs'.finish_eq j', (hreal j' hf).2.2.1]
  have hcnt_eq : (simStartJob s_sim fp τ' j i).startedCount = (s_full.startJob p_full τ' j i).startedCount := by
    simp [simStartJob, State.startJob, h.cnt_eq]
  refine ⟨h.valid_full.startJob hτ_ge hτ_fin.ne hτ_lt hj_new hi_free hcnt,
    rfl, hcnt_eq,
    by simp [simStartJob, State.startJob, h.rank_eq, h.cnt_eq],
    by simp [simStartJob, State.startJob, h.mach_eq],
    by simp [simStartJob, State.startJob, h.start_eq],
    fun j' hj' => by
      by_cases heq : emb j' = j
      · exact (hreal j' ((findReal_eq_some_iff emb j j').mpr heq)).1
      · have : s_full.isStarted (emb j') = true := by
          simpa [State.isStarted, State.startJob, Function.update_of_ne heq] using hj'
        exact h.real_sub j' this,
    fun j' hj' => by
      by_cases heq : emb j' = j
      · have hf := (findReal_eq_some_iff emb j j').mpr heq
        obtain ⟨_, hm, hst, _⟩ := hreal j' hf
        have hfn := hst_j' j' hf
        have hpf : p_full j = p_real j' := by rw [← heq]; exact combineP_emb emb p_sim p_real j'
        simp only [State.startJob, heq, Function.update_self, hpf]
        exact ⟨hm, hst, hfn⟩
      · have hst' : s_full.isStarted (emb j') = true := by
          simpa [State.isStarted, State.startJob, Function.update_of_ne heq] using hj'
        simpa [State.startJob, Function.update_of_ne heq] using h.real_data j' hst',
    fun k => ?_⟩
  by_cases hkj : k = j
  · subst hkj
    have hst_new : (s_full.startJob p_full τ' k i).isStarted k = true := by
      simp only [State.isStarted, State.startJob, Function.update_self, decide_eq_true_eq]
      intro h0
      have hv : min (s_full.startedCount + 1) n = 0 := congrArg Fin.val h0
      exact absurd hv (Nat.pos_iff_ne_zero.mp (Nat.lt_min.mpr ⟨Nat.succ_pos _, by omega⟩))
    cases hf : findReal emb k with
    | none =>
      simp only [hf, simStartJob, State.startJob, Function.update_self]
      have hfp_eq : fp k = (p_full k : ℝ≥0∞) := by simp [fp, fakeP, p_full, combineP, hf]
      rw [hfp_eq]; exact ⟨rfl, rfl⟩
    | some j' =>
      obtain ⟨hsj', _, _, hnc_le⟩ := hreal j' hf
      have hfn_eq := hst_j' j' hf
      have hpf : p_full k = p_real j' := by
        have := (findReal_eq_some_iff emb k j').mp hf
        rw [← this]; exact combineP_emb emb p_sim p_real j'
      simp only [hf, hst_new, hsj', true_and]
      by_cases hd : s'.done j' = false
      · rw [if_pos hd]
        have hfp_top : fp k = ⊤ := by simp [fp, fakeP, hf, State.toObs, hd]
        have hfinish_full : (s_full.startJob p_full τ' k i).finish k = s'.finish j' := by
          simp [State.startJob, hpf, hfn_eq]
        have hdone_full : (s_full.startJob p_full τ' k i).done k = false := by
          simp only [State.startJob, Function.update_self, hpf, decide_eq_false_iff_not, not_le]
          have : s'.start j' < s'.finish j' := by
            have hnotd : ¬ (s'.rank j' ≠ 0 ∧ s'.finish j' ≤ s'.t) :=
              mt (hs'.done_iff j').mpr (by simp [hd])
            have hgt : s'.t < s'.finish j' :=
              lt_of_not_ge fun hle => hnotd ⟨(State.isStarted_iff s' j').mp hsj', hle⟩
            exact lt_of_le_of_lt (hs'.start_le_t j' ((State.isStarted_iff s' j').mp hsj')) hgt
          rw [← hfn_eq, ← (hreal j' hf).2.2.1]; exact this
        have hfinish_sim : (simStartJob s_sim fp τ' k i).finish k = ⊤ := by
          simp [simStartJob, hfp_top]
        have hdone_sim : (simStartJob s_sim fp τ' k i).done k = false := by
          simp [simStartJob, hfp_top, hτ_fin.ne]
        exact ⟨hfinish_sim, hdone_sim, hdone_full, hfinish_full, hfinish_full.symm ▸ hnc_le hd⟩
      · rw [if_neg hd]
        simp only [Bool.not_eq_false] at hd
        have hfp_eq : fp k = (p_real j' : ℝ≥0∞) := by
          simp only [fp, fakeP, hf, State.toObs, hd, ↓reduceIte]
          rw [hs'.finish_eq j']
          exact ENNReal.add_sub_cancel_left ((hs'.start_eq_top_iff j').not.mpr
            ((State.isStarted_iff s' j').mp hsj'))
        simp [simStartJob, State.startJob, hfp_eq, hpf]
  · have hstep_k :
        (simStartJob s_sim fp τ' j i).finish k = s_sim.finish k ∧
        (simStartJob s_sim fp τ' j i).done k = s_sim.done k ∧
        (s_full.startJob p_full τ' j i).finish k = s_full.finish k ∧
        (s_full.startJob p_full τ' j i).done k = s_full.done k ∧
        (s_full.startJob p_full τ' j i).isStarted k = s_full.isStarted k :=
      ⟨by simp [simStartJob, Function.update_of_ne hkj],
       by simp [simStartJob, Function.update_of_ne hkj],
       by simp [State.startJob, Function.update_of_ne hkj],
       by simp [State.startJob, Function.update_of_ne hkj],
       by simp [State.isStarted, State.startJob, Function.update_of_ne hkj]⟩
    have := h.job_agree k
    cases hf : findReal emb k with
    | none =>
      simp only [hf] at this ⊢
      rw [hstep_k.1, hstep_k.2.1, hstep_k.2.2.1, hstep_k.2.2.2.1]; exact this
    | some j' =>
      simp only [hf] at this ⊢
      rw [hstep_k.1, hstep_k.2.1, hstep_k.2.2.1, hstep_k.2.2.2.1, hstep_k.2.2.2.2]; exact this

/-- Full outer simulation invariant between real state `s'` and full state `s_full`. -/
private structure SimOuter (hm : 0 < m) (emb : Fin n' ↪ Fin n) (p_sim : Fin n → ℝ≥0) (p_real : Fin n' → ℝ≥0)
    (decideFn : Obs m n → Dec m n) (s' : State m n') (s_full : State m n) : Prop where
  valid_s' : Valid p_real s'
  valid_full : Valid (combineP emb p_sim p_real) s_full
  started_iff : ∀ j' : Fin n', s'.isStarted j' = s_full.isStarted (emb j')
  data_eq : ∀ j' : Fin n', s'.isStarted j' = true →
    s'.mach j' = s_full.mach (emb j') ∧
    s'.start j' = s_full.start (emb j') ∧
    s'.finish j' = s_full.finish (emb j')
  t_le_next : s'.t ≤ nextEventTime decideFn s_full
  t_lt_nc : s'.nextComp < ⊤ → s_full.t < s'.nextComp

private lemma SimOuter.nextComp_ge {hm : 0 < m} {emb : Fin n' ↪ Fin n} {p_sim : Fin n → ℝ≥0} {p_real : Fin n' → ℝ≥0}
    {decideFn : Obs m n → Dec m n} {s' : State m n'} {s_full : State m n}
    (h : SimOuter hm emb p_sim p_real decideFn s' s_full) :
    s_full.nextComp ≤ s'.nextComp := by
  unfold State.nextComp
  refine Finset.le_inf fun j' hj' => ?_
  have hj's := (State.isRunning_iff s' j').mp (Finset.mem_filter.mp hj').2
  have hfn_lt : s'.finish j' < ⊤ := by
    rw [h.valid_s'.finish_eq j']
    exact ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr ((h.valid_s'.start_eq_top_iff j').not.mpr hj's.1), ENNReal.coe_lt_top⟩
  have hnc_lt : s'.nextComp < ⊤ := lt_of_le_of_lt (Finset.inf_le hj') hfn_lt
  have ht_lt : s_full.t < s'.nextComp := h.t_lt_nc hnc_lt
  have hst' : s'.isStarted j' = true := (State.isStarted_iff s' j').mpr hj's.1
  have hstf : s_full.isStarted (emb j') = true := (h.started_iff j').symm.trans hst'
  have hfn := (h.data_eq j' hst').2.2
  have hrun_f : s_full.done (emb j') = false := by
    by_contra hd; simp only [Bool.not_eq_false] at hd
    have hle : s_full.finish (emb j') ≤ s_full.t := ((h.valid_full.done_iff (emb j')).mp hd).2
    have hnc_le_f : s'.nextComp ≤ s'.finish j' := Finset.inf_le hj'
    exact not_lt_of_ge hle (lt_of_lt_of_le ht_lt (hfn ▸ hnc_le_f))
  rw [hfn]
  exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (State.isRunning_iff s_full _).mpr ⟨(State.isStarted_iff s_full _).mp hstf, hrun_f⟩⟩)

/-- Helper: `State.run` composes over addition. -/
lemma run_add (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0) :
    ∀ (a b : ℕ) (s : State m n),
      State.run decideFn p (a + b) s = State.run decideFn p b (State.run decideFn p a s) := by
  intro a; induction a with
  | zero => intro b s; simp [State.run]
  | succ a ih =>
    intro b s
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ih b (s.step decideFn p)

/-- Helper: `State.run` preserves started status, machine, start, and finish. -/
lemma run_preserves_started_data (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0) :
    ∀ (r : ℕ) (s : State m n), Valid p s → ∀ j : Fin n, s.isStarted j = true →
      (State.run decideFn p r s).isStarted j = true ∧
      (State.run decideFn p r s).mach j = s.mach j ∧
      (State.run decideFn p r s).start j = s.start j ∧
      (State.run decideFn p r s).finish j = s.finish j := by
  intro r; induction r with
  | zero => intro _ _ _ h; exact ⟨h, rfl, rfl, rfl⟩
  | succ r ih =>
    intro s hs j hj
    have hwf := State.waitStep_fields s
    have hwait : s.waitStep.isStarted j = true ∧ s.waitStep.mach j = s.mach j ∧
        s.waitStep.start j = s.start j ∧ s.waitStep.finish j = s.finish j :=
      ⟨by simpa [State.isStarted, hwf.2.1] using hj, hwf.2.2.1 ▸ rfl, hwf.2.2.2.1 ▸ rfl, hwf.2.2.2.2 ▸ rfl⟩
    have h1 : (s.step decideFn p).isStarted j = true ∧
        (s.step decideFn p).mach j = s.mach j ∧
        (s.step decideFn p).start j = s.start j ∧
        (s.step decideFn p).finish j = s.finish j := by
      unfold State.step; dsimp only; split_ifs with h1 h2 h3 h4 h5
      · exact ⟨hj, rfl, rfl, rfl⟩
      · have hne : j ≠ ⟨_, h3⟩ := fun he => by
          subst he; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
          rw [hj] at h4; exact Bool.noConfusion h4.1.1
        simp [State.isStarted, State.startJob, Function.update_of_ne hne,
          (State.isStarted_iff s j).mp hj]
      · exact hwait
      · exact hwait
      · exact hwait
      · exact hwait
    obtain ⟨a, b, c, d⟩ := ih (s.step decideFn p) hs.step j h1.1
    exact ⟨a, b.trans h1.2.1, c.trans h1.2.2.1, d.trans h1.2.2.2⟩

/-- Helper: `startedSet.card = startedCount` under `Valid`. -/
lemma valid_startedSet_card {p : Fin n → ℝ≥0} {s : State m n} (hs : Valid p s) :
    s.startedSet.card = s.startedCount := hs.startedCount_eq.symm

/-- Helper: `State.run` fixes any halted state (`s.t = ⊤`). -/
private lemma run_of_t_top (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0) :
    ∀ (r : ℕ) (s : State m n), s.t = ⊤ → State.run decideFn p r s = s := by
  intro r; induction r with
  | zero => intro _ _; rfl
  | succ r ih =>
    intro s ht
    have hs : s.step decideFn p = s := by unfold State.step; simp [ht]
    change State.run decideFn p r (s.step decideFn p) = s
    rw [hs]; exact ih s ht

/-- Helper: `nextEventTime = s.nextComp` when `s.step = s.waitStep`. -/
private lemma nextEventTime_of_waitStep (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0)
    {s : State m n} (ht : s.t ≠ ⊤) (hw : s.step decideFn p = s.waitStep) :
    nextEventTime decideFn s = s.nextComp := by
  unfold nextEventTime; dsimp only; rw [if_neg ht]
  split_ifs with hd hjn hok hτlt <;> try rfl
  unfold State.step at hw; dsimp only at hw
  rw [if_neg ht, if_pos hd, dif_pos hjn, if_pos hok, if_pos hτlt] at hw
  have h1 := congrArg State.startedCount hw
  have hwf := (State.waitStep_fields s).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [hwf] at h1; simp [State.startJob] at h1

private lemma nextEventTime_of_startJob (decideFn : Obs m n → Dec m n) (p : Fin n → ℝ≥0)
    {s : State m n} {τ' : ℝ≥0∞} {j : Fin n} {i : Fin m}
    (ht : s.t ≠ ⊤) (hs : s.step decideFn p = s.startJob p τ' j i)
    (hcnt : s.startedCount < n) :
    nextEventTime decideFn s = τ' := by
  unfold nextEventTime; dsimp only; rw [if_neg ht]
  have hnot_w : s.step decideFn p ≠ s.waitStep := fun hw => by
    have h1 := congrArg State.startedCount (hs.symm.trans hw)
    rw [(State.waitStep_fields s).1] at h1; simp [State.startJob] at h1
  unfold State.step at hs hnot_w; dsimp only at hs hnot_w
  rw [if_neg ht] at hs hnot_w
  split_ifs at hs hnot_w ⊢
  · exact congrArg State.t hs
  · exact absurd rfl hnot_w
  · exact absurd rfl hnot_w
  · exact absurd rfl hnot_w
  · exact absurd rfl hnot_w

/-- The outcome of `replay` starting from `(s_sim, s_full)` matching `s'`. -/
private inductive ReplayOutcome (hm : 0 < m) (emb : Fin n' ↪ Fin n) (p_sim : Fin n → ℝ≥0)
    (p_real : Fin n' → ℝ≥0) (decideFn : Obs m n → Dec m n) (s' : State m n') (d' : Dec m n') : Prop
  | startReal (s_end : State m n) (τ' : ℝ≥0∞) (j' : Fin n') (i : Fin m)
      (hsim : SimOuter hm emb p_sim p_real decideFn s' s_end)
      (hτ_ge : s_end.t ≤ τ') (hτ_lt : τ' < s_end.nextComp) (hτ_fin : τ' < ⊤)
      (hj_new : s'.isStarted j' = false) (hi_free : s_end.isFree i = true)
      (hcnt : s_end.startedCount < n)
      (hd' : d' = (true, τ'.toNNReal, j'.castSucc, i))
      (hstep : s_end.step decideFn (combineP emb p_sim p_real) =
        s_end.startJob (combineP emb p_sim p_real) τ' (emb j') i)
      (hreach : ∃ r_to, State.run decideFn (combineP emb p_sim p_real) r_to (State.init hm) = s_end)
      (hrun : ∃ r, State.run decideFn (combineP emb p_sim p_real) r s_end =
        State.exec hm decideFn (combineP emb p_sim p_real))
  | doWait (s_end : State m n)
      (hsim : SimOuter hm emb p_sim p_real decideFn s' s_end)
      (hwait : d'.1 = false ∨ s'.nextComp ≤ (d'.2.1 : ℝ≥0∞))
      (heq_nc : s'.nextComp = s_end.nextComp)
      (hstep : s_end.t = ⊤ ∨ s_end.step decideFn (combineP emb p_sim p_real) = s_end.waitStep)
      (hreach : ∃ r_to, State.run decideFn (combineP emb p_sim p_real) r_to (State.init hm) = s_end)
      (hrun : ∃ r, State.run decideFn (combineP emb p_sim p_real) r s_end =
        State.exec hm decideFn (combineP emb p_sim p_real))

/-- Phase 2 of `replay`: once all already-started real jobs of `s'` have been replayed,
`replay` advances through fake jobs until stopping at `ReplayOutcome`. -/
private lemma replay_phase2 (hm : 0 < m) (emb : Fin n' ↪ Fin n)
    (p_sim : Fin n → ℝ≥0) (p_real : Fin n' → ℝ≥0) (decideFn : Obs m n → Dec m n)
    (s' : State m n') (hs' : Valid p_real s') :
    ∀ (k : ℕ) (s_sim s_full : State m n) (r_to r_rem : ℕ),
      s_full.wpotential < k →
      SameUpTo emb p_sim p_real s' s_sim s_full →
      (∀ j' : Fin n', s'.isStarted j' = s_full.isStarted (emb j')) →
      s'.t ≤ nextEventTime decideFn s_full →
      (s'.nextComp < ⊤ → s_full.t < s'.nextComp) →
      State.run decideFn (combineP emb p_sim p_real) r_to (State.init hm) = s_full →
      State.run decideFn (combineP emb p_sim p_real) r_rem s_full =
        State.exec hm decideFn (combineP emb p_sim p_real) →
      ReplayOutcome hm emb p_sim p_real decideFn s'
        (replay hm emb decideFn (fakeP emb p_sim s'.toObs) s'.toObs k s_sim) := by
  set p_full := combineP emb p_sim p_real
  set fp := fakeP emb p_sim s'.toObs
  intro k; induction k with
  | zero => intro _ s_full _ _ hk; omega
  | succ k ih =>
    intro s_sim s_full r_to r_rem hk hsame hiff htnext htlnc hto hexec
    have hsimO : SimOuter hm emb p_sim p_real decideFn s' s_full :=
      ⟨hs', hsame.valid_full, hiff, fun j' hj' => hsame.real_data j' ((hiff j').symm.trans hj'),
        htnext, htlnc⟩
    have hnc_le : s_full.nextComp ≤ s'.nextComp := hsimO.nextComp_ge
    unfold replay; dsimp only
    by_cases ht : s_full.t = ⊤
    · rw [if_pos (hsame.t_eq.trans ht)]
      have hnc_top : s'.nextComp = ⊤ := by
        by_contra hne
        have := htlnc (lt_top_iff_ne_top.mpr hne)
        rw [ht] at this; exact not_lt_of_ge le_top this
      have hfull_nc_top : s_full.nextComp = ⊤ :=
        top_le_iff.mp (Finset.le_inf fun j hj => by
          simp only [State.isRunning_iff, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have := (hsame.valid_full.done_iff j).mpr ⟨hj.1, by rw [ht]; exact le_top⟩
          simp [this] at hj)
      exact ReplayOutcome.doWait s_full hsimO (Or.inl rfl) (hnc_top.trans hfull_nc_top.symm)
        (Or.inl ht) ⟨r_to, hto⟩ ⟨r_rem, hexec⟩
    · rw [if_neg (hsame.t_eq ▸ ht), hsame.toObs_eq]
      have hwait_case :
          (s_full.step decideFn p_full = s_full.waitStep) →
          ReplayOutcome hm emb p_sim p_real decideFn s'
            (replay hm emb decideFn fp s'.toObs k s_sim.waitStep) := by
        intro hst_w
        have hnc_fin_wait : s_full.waitStep.t ≠ ⊤ → s_full.waitStep.wpotential < s_full.wpotential :=
          fun hwt => State.wpotential_waitStep_lt (p := p_full) hwt
        have hrem' : ∃ r', State.run decideFn p_full r' s_full.waitStep =
            State.exec hm decideFn p_full := by
          cases r_rem with
          | zero =>
            have he := State.exec_halt hm decideFn p_full
            change s_full = _ at hexec; rw [← hexec] at he; exact absurd he ht
          | succ r' =>
            refine ⟨r', ?_⟩
            have : State.run decideFn p_full (r' + 1) s_full =
                State.run decideFn p_full r' (s_full.step decideFn p_full) := rfl
            rw [this, hst_w] at hexec; exact hexec
        obtain ⟨r', hr'⟩ := hrem'
        have hto' : State.run decideFn p_full (r_to + 1) (State.init hm) = s_full.waitStep := by
          rw [run_add, hto]; exact hst_w
        by_cases hlt_nc : s_full.nextComp < s'.nextComp
        · have hwp_lt : s_full.waitStep.wpotential < s_full.wpotential :=
            hnc_fin_wait (by rw [waitStep_t_eq]; exact (lt_of_lt_of_le hlt_nc le_top).ne)
          have hne_t : s'.t ≤ s_full.nextComp := by
            have := htnext; unfold nextEventTime at this; dsimp only at this
            rw [if_neg ht] at this
            split_ifs at this <;> try exact this
            rename_i hd hjn hok hτlt
            unfold State.step at hst_w; dsimp only at hst_w
            rw [if_neg ht, if_pos hd, dif_pos hjn, if_pos hok, if_pos hτlt] at hst_w
            have h1 := congrArg State.startedCount hst_w
            rw [(State.waitStep_fields s_full).1] at h1
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            simp [State.startJob] at h1
          have hnt' : s'.t ≤ nextEventTime decideFn s_full.waitStep :=
            le_trans hne_t (le_trans (waitStep_t_eq s_full).ge (t_le_nextEventTime decideFn hsame.valid_full.waitStep))
          have htlnc' : s'.nextComp < ⊤ → s_full.waitStep.t < s'.nextComp := fun _ =>
            (waitStep_t_eq s_full).symm ▸ hlt_nc
          exact ih s_sim.waitStep s_full.waitStep (r_to + 1) r' (by omega)
            (hsame.waitStep hlt_nc)
            (fun j' => by rw [hiff j']; simp [State.isStarted, (State.waitStep_fields s_full).2.1])
            hnt' htlnc' hto' hr'
        · push Not at hlt_nc
          have heq_nc : s'.nextComp = s_full.nextComp := le_antisymm hlt_nc hnc_le
          have hnc_sim : s'.nextComp ≤ s_sim.nextComp := by
            have hm := hsame.nextComp_min_eq
            rw [heq_nc, min_eq_left le_rfl] at hm
            by_contra hlt'; push Not at hlt'
            have hle1 : min s_sim.nextComp s_full.nextComp ≤ s_sim.nextComp := min_le_left _ _
            have hle2 : s_full.nextComp ≤ s_sim.nextComp := hm.symm ▸ hle1
            exact not_lt_of_ge (heq_nc ▸ hle2) hlt'
          by_cases hnc_fin : s'.nextComp < ⊤
          · have hge := replay_ge hm emb decideFn fp s'.toObs k s_sim.waitStep s'.nextComp
              hsame.invT.waitStep (le_trans hnc_sim (waitStep_t_eq s_sim).ge) hnc_fin
            exact ReplayOutcome.doWait s_full hsimO hge heq_nc (Or.inr hst_w) ⟨r_to, hto⟩ ⟨r_rem, hexec⟩
          · rw [not_lt, top_le_iff] at hnc_fin
            have hsim_top : s_sim.waitStep.t = ⊤ :=
              top_le_iff.mp (le_trans (hnc_fin ▸ hnc_sim) (waitStep_t_eq s_sim).ge)
            have hfalse : (replay hm emb decideFn fp s'.toObs k s_sim.waitStep).1 = false := by
              cases k with
              | zero => rfl
              | succ k' => rw [replay_succ]; dsimp only; rw [if_pos hsim_top]
            exact ReplayOutcome.doWait s_full hsimO (Or.inl hfalse) heq_nc (Or.inr hst_w) ⟨r_to, hto⟩ ⟨r_rem, hexec⟩
      by_cases hd : (decideFn s_full.toObs).1 = true
      · rw [if_pos hd]
        by_cases hjn : (decideFn s_full.toObs).2.2.1.1 < n
        · rw [dif_pos hjn]
          set j : Fin n := ⟨(decideFn s_full.toObs).2.2.1.1, hjn⟩
          set i : Fin m := (decideFn s_full.toObs).2.2.2
          set τ' : ℝ≥0∞ := max s_full.t ((decideFn s_full.toObs).2.1 : ℝ≥0∞)
          have hτ_eq : max s_sim.t ((decideFn s_full.toObs).2.1 : ℝ≥0∞) = τ' := by rw [hsame.t_eq]
          rw [hτ_eq]
          have hok_eq : (!s_sim.isStarted j && s_sim.isFree i && Decidable.decide (s_sim.startedCount < n)) =
              (!s_full.isStarted j && s_full.isFree i && Decidable.decide (s_full.startedCount < n)) := by
            rw [hsame.isStarted_eq j, hsame.isFree_eq i, hsame.cnt_eq]
          rw [hok_eq]
          by_cases hok : (!s_full.isStarted j && s_full.isFree i && Decidable.decide (s_full.startedCount < n)) = true
          · rw [if_pos hok]
            have hok_b : (!s_full.isStarted j && s_full.isFree i && Decidable.decide (s_full.startedCount < n)) = true := hok
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
            have hτ_fin : τ' < ⊤ := max_lt_iff.mpr ⟨(lt_top_iff_ne_top.mpr ht), ENNReal.coe_lt_top⟩
            have hτ_ge : s_full.t ≤ τ' := le_max_left _ _
            by_cases hτ_lt : τ' < s_full.nextComp
            · have hτ_lt_s' : τ' < s'.nextComp := lt_of_lt_of_le hτ_lt hnc_le
              have hτ_lt_sim : τ' < s_sim.nextComp := (hsame.lt_nextComp_iff hτ_lt_s').mpr hτ_lt
              rw [if_pos hτ_lt_sim]
              have hstep_s : s_full.step decideFn p_full = s_full.startJob p_full τ' j i := by
                unfold State.step; dsimp only
                rw [if_neg ht, if_pos hd, dif_pos hjn, if_pos hok_b, if_pos hτ_lt]
              cases hf : findReal emb j with
              | some j' =>
                have hemb : emb j' = j := (findReal_eq_some_iff emb j j').mp hf
                have hnew' : s'.isStarted j' = false := by rw [hiff j', hemb]; exact hok.1.1
                have hrk0 : (s'.toObs.2 j').1 = 0 := by
                  simp only [State.toObs, Fin.val_eq_zero_iff]
                  exact not_not.mp ((State.isStarted_iff s' j').not.mp (by simp [hnew']))
                change ReplayOutcome hm emb p_sim p_real decideFn s'
                  (if (s'.toObs.2 j').1 = 0 then (true, τ'.toNNReal, j'.castSucc, i) else _)
                rw [if_pos hrk0]
                refine ReplayOutcome.startReal s_full τ' j' i hsimO hτ_ge hτ_lt hτ_fin hnew'
                  (hsame.isFree_eq i ▸ hok.1.2) hok.2 rfl (hemb ▸ hstep_s) ⟨r_to, hto⟩ ⟨r_rem, hexec⟩
              | none =>
                have hiff' : ∀ j' : Fin n', s'.isStarted j' = (s_full.startJob p_full τ' j i).isStarted (emb j') := by
                  intro j'
                  have hne : emb j' ≠ j := fun heq => by
                    have := findReal_emb emb j'; rw [heq, hf] at this; cases this
                  rw [hiff j']; simp [State.isStarted, State.startJob, Function.update_of_ne hne]
                have hsame' := hsame.startStep hs' τ' j i hok.1.1 hok.1.2 hok.2 hτ_lt hτ_ge hτ_fin
                  (fun j' hf' => by rw [hf] at hf'; cases hf')
                have hwp_lt : (s_full.startJob p_full τ' j i).wpotential < s_full.wpotential :=
                  State.wpotential_startJob_lt hok.1.1 hok.2
                have hrem' : ∃ r', State.run decideFn p_full r' (s_full.startJob p_full τ' j i) =
                    State.exec hm decideFn p_full := by
                  cases r_rem with
                  | zero =>
                    have he := State.exec_halt hm decideFn p_full
                    change s_full = _ at hexec; rw [← hexec] at he; exact absurd he ht
                  | succ r' =>
                    refine ⟨r', ?_⟩
                    have : State.run decideFn p_full (r' + 1) s_full =
                        State.run decideFn p_full r' (s_full.step decideFn p_full) := rfl
                    rw [this, hstep_s] at hexec; exact hexec
                obtain ⟨r', hr'⟩ := hrem'
                have hto' : State.run decideFn p_full (r_to + 1) (State.init hm) =
                    s_full.startJob p_full τ' j i := by rw [run_add, hto]; exact hstep_s
                have hne_t : s'.t ≤ τ' := by
                  have := htnext
                  rwa [nextEventTime_of_startJob decideFn p_full ht hstep_s hok.2] at this
                exact ih _ _ (r_to + 1) r' (Nat.lt_of_lt_of_le hwp_lt (Nat.lt_succ_iff.mp hk)) hsame' hiff'
                  (le_trans hne_t (t_le_nextEventTime decideFn hsame'.valid_full))
                  (fun _ => hτ_lt_s') hto' hr'
            · by_cases hτ_sim : τ' < s_sim.nextComp
              · rw [if_pos hτ_sim]
                have hnc_le_τ : s'.nextComp ≤ τ' := by
                  by_contra hlt'; push Not at hlt'
                  exact hτ_lt ((hsame.lt_nextComp_iff hlt').mp hτ_sim)
                have hs'_le_full : s'.nextComp ≤ s_full.nextComp := by
                  by_contra hlt_f; push Not at hlt_f
                  exact hτ_lt ((hsame.nextComp_eq_of_lt hlt_f) ▸ hτ_sim)
                have heq_nc : s'.nextComp = s_full.nextComp := le_antisymm hs'_le_full hnc_le
                have hst_w : s_full.step decideFn p_full = s_full.waitStep := by
                  unfold State.step; dsimp only
                  rw [if_neg ht, if_pos hd, dif_pos hjn, if_pos hok_b, if_neg hτ_lt]
                cases hf : findReal emb j with
                | some j' =>
                  have hemb : emb j' = j := (findReal_eq_some_iff emb j j').mp hf
                  have hnew' : s'.isStarted j' = false := by rw [hiff j', hemb]; exact hok.1.1
                  have hrk0 : (s'.toObs.2 j').1 = 0 := by
                    simp only [State.toObs, Fin.val_eq_zero_iff]
                    exact not_not.mp ((State.isStarted_iff s' j').not.mp (by simp [hnew']))
                  change ReplayOutcome hm emb p_sim p_real decideFn s'
                    (if (s'.toObs.2 j').1 = 0 then (true, τ'.toNNReal, j'.castSucc, i) else _)
                  rw [if_pos hrk0]
                  refine ReplayOutcome.doWait s_full hsimO
                    (Or.inr (by change s'.nextComp ≤ (τ'.toNNReal : ℝ≥0∞); rwa [ENNReal.coe_toNNReal hτ_fin.ne]))
                    heq_nc (Or.inr hst_w) ⟨r_to, hto⟩ ⟨r_rem, hexec⟩
                | none =>
                  have hnc_fin : s'.nextComp < ⊤ := lt_of_le_of_lt hnc_le_τ hτ_fin
                  have hge := replay_ge hm emb decideFn fp s'.toObs k
                    (simStartJob s_sim fp τ' j i) s'.nextComp
                    (hsame.invT.simStartJob fp hτ_sim) hnc_le_τ hnc_fin
                  exact ReplayOutcome.doWait s_full hsimO hge heq_nc (Or.inr hst_w) ⟨r_to, hto⟩ ⟨r_rem, hexec⟩
              · rw [if_neg hτ_sim]
                exact hwait_case (by
                  unfold State.step; dsimp only
                  rw [if_neg ht, if_pos hd, dif_pos hjn, if_pos hok_b, if_neg hτ_lt])
          · rw [if_neg hok]
            exact hwait_case (by
              unfold State.step; dsimp only
              rw [if_neg ht, if_pos hd, dif_pos hjn, if_neg hok])
        · rw [dif_neg hjn]
          exact hwait_case (by unfold State.step; dsimp only; rw [if_neg ht, if_pos hd, dif_neg hjn])
      · rw [if_neg hd]
        exact hwait_case (by unfold State.step; dsimp only; rw [if_neg ht, if_neg hd])

/-- Phase 1 of `replay`: walk from `(s_sim, s_full)` to `s_mid` (in `r_to` steps, `s_mid.t < ⊤`),
then invoke `replay_phase2`. -/
private lemma replay_phase1 (hm : 0 < m) (emb : Fin n' ↪ Fin n)
    (p_sim : Fin n → ℝ≥0) (p_real : Fin n' → ℝ≥0) (decideFn : Obs m n → Dec m n)
    (s' : State m n') (hs' : Valid p_real s') (s_mid : State m n)
    (hsim_mid : SimOuter hm emb p_sim p_real decideFn s' s_mid)
    (hmid_run : ∃ r_rem, State.run decideFn (combineP emb p_sim p_real) r_rem s_mid =
      State.exec hm decideFn (combineP emb p_sim p_real))
    (hmid_fin : s_mid.t < ⊤) :
    ∀ (r_to r_so_far k : ℕ) (s_sim s_full : State m n),
      s_full.wpotential < k →
      State.run decideFn (combineP emb p_sim p_real) r_so_far (State.init hm) = s_full →
      State.run decideFn (combineP emb p_sim p_real) r_to s_full = s_mid →
      SameUpTo emb p_sim p_real s' s_sim s_full →
      ReplayOutcome hm emb p_sim p_real decideFn s'
        (replay hm emb decideFn (fakeP emb p_sim s'.toObs) s'.toObs k s_sim) := by
  set p_full := combineP emb p_sim p_real
  set fp := fakeP emb p_sim s'.toObs
  intro r_to; induction r_to with
  | zero =>
    intro r_so_far k s_sim s_full hk hsf hto hsame
    change s_full = s_mid at hto; subst hto
    obtain ⟨r_rem, hrem⟩ := hmid_run
    exact replay_phase2 hm emb p_sim p_real decideFn s' hs' k s_sim s_full r_so_far r_rem hk hsame
      hsim_mid.started_iff hsim_mid.t_le_next hsim_mid.t_lt_nc hsf hrem
  | succ r_to ih =>
    intro r_so_far k s_sim s_full hk hsf hto hsame
    cases k with
    | zero => omega
    | succ k' =>
      have hstep_t_le : ∀ {s : State m n}, Valid p_full s → s.t ≤ (s.step decideFn p_full).t := by
        intro s hs; unfold State.step; dsimp only
        split_ifs with ht hd hjn hok hlt
        · exact le_rfl
        · exact le_max_left _ _
        · rw [waitStep_t_eq]; exact (hs.t_lt_nextComp ht).le
        · rw [waitStep_t_eq]; exact (hs.t_lt_nextComp ht).le
        · rw [waitStep_t_eq]; exact (hs.t_lt_nextComp ht).le
        · rw [waitStep_t_eq]; exact (hs.t_lt_nextComp ht).le
      have hrun_mono : ∀ (r : ℕ) (s : State m n), Valid p_full s →
          s.t ≤ (State.run decideFn p_full r s).t := fun r => by
        induction r with
        | zero => intro _ _; exact le_rfl
        | succ r ihr =>
          intro s hs; exact le_trans (hstep_t_le hs) (ihr _ hs.step)
      have hnext_eq : State.run decideFn p_full r_to (s_full.step decideFn p_full) = s_mid := hto
      have hsf_step : State.run decideFn p_full (r_so_far + 1) (State.init hm) =
          s_full.step decideFn p_full := by rw [run_add, hsf]; rfl
      have hstep_t_le_mid : (s_full.step decideFn p_full).t ≤ s_mid.t := by
        have h1 := hrun_mono r_to (s_full.step decideFn p_full) (Valid.step (decideFn := decideFn) hsame.valid_full)
        exact hnext_eq ▸ h1
      have ht_le_mid : s_full.t ≤ s_mid.t :=
        le_trans (hstep_t_le hsame.valid_full) hstep_t_le_mid
      have ht_ne : s_full.t ≠ ⊤ := (lt_of_le_of_lt ht_le_mid hmid_fin).ne
      have hsub_mid : ∀ j' : Fin n',
          (s_full.step decideFn p_full).isStarted (emb j') = true → s'.isStarted j' = true := by
        intro j' hj'
        have hp := run_preserves_started_data decideFn p_full r_to _ hsame.valid_full.step (emb j') hj'
        rw [hnext_eq] at hp
        exact (hsim_mid.started_iff j').trans hp.1
      have hlt_nc_of_t : ∀ x : ℝ≥0∞, x ≤ s_mid.t → x < s'.nextComp := fun x hx => by
        by_cases hnc : s'.nextComp < ⊤
        · exact lt_of_le_of_lt hx (hsim_mid.t_lt_nc hnc)
        · rw [not_lt, top_le_iff] at hnc; rw [hnc]; exact lt_of_le_of_lt hx hmid_fin
      unfold replay; dsimp only
      rw [if_neg (hsame.t_eq ▸ ht_ne), hsame.toObs_eq]
      have hwait_case :
          (s_full.step decideFn p_full = s_full.waitStep) →
          ReplayOutcome hm emb p_sim p_real decideFn s'
            (replay hm emb decideFn fp s'.toObs k' s_sim.waitStep) := by
        intro hst_w
        have hnc_le_mid : s_full.nextComp ≤ s_mid.t := by
          rw [hst_w] at hstep_t_le_mid
          exact le_trans (waitStep_t_eq s_full).ge hstep_t_le_mid
        have hnc_fin : s_full.waitStep.t ≠ ⊤ := by
          rw [waitStep_t_eq]; exact (lt_of_le_of_lt hnc_le_mid hmid_fin).ne
        have hwp_lt := State.wpotential_waitStep_lt (p := p_full) hnc_fin
        have hnc_lt : s_full.nextComp < s'.nextComp := hlt_nc_of_t _ hnc_le_mid
        exact ih (r_so_far + 1) k' s_sim.waitStep s_full.waitStep (by omega)
          (hst_w ▸ hsf_step) (hst_w ▸ hnext_eq) (hsame.waitStep hnc_lt)
      by_cases hd : (decideFn s_full.toObs).1 = true
      · rw [if_pos hd]
        by_cases hjn : (decideFn s_full.toObs).2.2.1.1 < n
        · rw [dif_pos hjn]
          set j : Fin n := ⟨(decideFn s_full.toObs).2.2.1.1, hjn⟩
          set i : Fin m := (decideFn s_full.toObs).2.2.2
          set τ' : ℝ≥0∞ := max s_full.t ((decideFn s_full.toObs).2.1 : ℝ≥0∞)
          rw [hsame.t_eq, hsame.isStarted_eq j, hsame.isFree_eq i, hsame.cnt_eq]
          by_cases hok : (!s_full.isStarted j && s_full.isFree i && Decidable.decide (s_full.startedCount < n)) = true
          · rw [if_pos hok]
            have hok_b : (!s_full.isStarted j && s_full.isFree i && Decidable.decide (s_full.startedCount < n)) = true := hok
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
            have hτ_fin : τ' < ⊤ := max_lt_iff.mpr ⟨(lt_top_iff_ne_top.mpr ht_ne), ENNReal.coe_lt_top⟩
            have hτ_ge : s_full.t ≤ τ' := le_max_left _ _
            by_cases hτ_lt : τ' < s_full.nextComp
            · have hstep_s : s_full.step decideFn p_full = s_full.startJob p_full τ' j i := by
                unfold State.step; dsimp only
                rw [if_neg ht_ne, if_pos hd, dif_pos hjn, if_pos hok_b, if_pos hτ_lt]
              have hτ_le_mid : τ' ≤ s_mid.t := by rw [hstep_s] at hstep_t_le_mid; exact hstep_t_le_mid
              have hτ_lt_s' : τ' < s'.nextComp := hlt_nc_of_t τ' hτ_le_mid
              rw [if_pos ((hsame.lt_nextComp_iff hτ_lt_s').mpr hτ_lt)]
              have hwp_lt := State.wpotential_startJob_lt (p := p_full) (τ' := τ') (i := i) hok.1.1 hok.2
              have hsame' := hsame.startStep hs' τ' j i hok.1.1 hok.1.2 hok.2 hτ_lt hτ_ge hτ_fin
                fun j' hf => by
                  have hemb : emb j' = j := (findReal_eq_some_iff emb j j').mp hf
                  have hst_new : (s_full.step decideFn p_full).isStarted (emb j') = true := by
                    rw [hstep_s, hemb]
                    simp only [State.isStarted, State.startJob, Function.update_self, decide_eq_true_eq]
                    intro h0
                    exact absurd (congrArg Fin.val h0)
                      (Nat.pos_iff_ne_zero.mp (Nat.lt_min.mpr ⟨Nat.succ_pos _, by omega⟩))
                  have hsj' : s'.isStarted j' = true := hsub_mid j' hst_new
                  have hdata_mid := hsim_mid.data_eq j' hsj'
                  have hp := run_preserves_started_data decideFn p_full r_to _ hsame.valid_full.step (emb j') hst_new
                  rw [hnext_eq] at hp
                  have hms : s'.mach j' = i := by
                    rw [hdata_mid.1, hp.2.1, hstep_s, hemb]; simp [State.startJob]
                  have hst_eq : s'.start j' = τ' := by
                    rw [hdata_mid.2.1, hp.2.2.1, hstep_s, hemb]; simp [State.startJob]
                  exact ⟨hsj', hms, hst_eq, fun hd => nextComp_le_finish_of_running hsj' hd⟩
              cases hf : findReal emb j with
              | none => exact ih (r_so_far + 1) k' _ _ (Nat.lt_of_lt_of_le hwp_lt (Nat.lt_succ_iff.mp hk)) (hstep_s ▸ hsf_step) (hstep_s ▸ hnext_eq) hsame'
              | some j' =>
                have hemb : emb j' = j := (findReal_eq_some_iff emb j j').mp hf
                have hsj' : s'.isStarted j' = true := hsub_mid j' (by
                  rw [hstep_s, hemb]
                  simp only [State.isStarted, State.startJob, Function.update_self, decide_eq_true_eq]
                  intro h0
                  exact absurd (congrArg Fin.val h0)
                    (Nat.pos_iff_ne_zero.mp (Nat.lt_min.mpr ⟨Nat.succ_pos _, by omega⟩)))
                change ReplayOutcome hm emb p_sim p_real decideFn s'
                  (if (s'.toObs.2 j').1 = 0 then _ else _)
                rw [if_neg (by simpa [State.toObs] using (State.isStarted_iff s' j').mp hsj')]
                exact ih (r_so_far + 1) k' _ _ (Nat.lt_of_lt_of_le hwp_lt (Nat.lt_succ_iff.mp hk)) (hstep_s ▸ hsf_step) (hstep_s ▸ hnext_eq) hsame'
            · have hst_w : s_full.step decideFn p_full = s_full.waitStep := by
                unfold State.step; dsimp only
                rw [if_neg ht_ne, if_pos hd, dif_pos hjn, if_pos hok_b, if_neg hτ_lt]
              have hnc_le_mid : s_full.nextComp ≤ s_mid.t := by
                rw [hst_w] at hstep_t_le_mid; exact le_trans (waitStep_t_eq s_full).ge hstep_t_le_mid
              have hnc_lt_s' : s_full.nextComp < s'.nextComp := hlt_nc_of_t _ hnc_le_mid
              have hτ_nlt_sim : ¬ τ' < s_sim.nextComp := by
                rw [hsame.nextComp_eq_of_lt hnc_lt_s']; exact hτ_lt
              rw [if_neg hτ_nlt_sim]
              exact hwait_case hst_w
          · rw [if_neg hok]
            exact hwait_case (by
              unfold State.step; dsimp only
              rw [if_neg ht_ne, if_pos hd, dif_pos hjn, if_neg hok])
        · rw [dif_neg hjn]
          exact hwait_case (by unfold State.step; dsimp only; rw [if_neg ht_ne, if_pos hd, dif_neg hjn])
      · rw [if_neg hd]
        exact hwait_case (by unfold State.step; dsimp only; rw [if_neg ht_ne, if_neg hd])



/-- **Pathwise simulation theorem**: for every `(ξ, p_sim, p_real)`, the lifted policy's
completion time on every real job `j'` equals `π`'s completion time on `emb j'`! -/
lemma liftPolicy_completionTime_eq (hm : 0 < m) (I : Instance n) (emb : Fin n' ↪ Fin n)
    (π : Policy m n) (ξ : π.Ξ) (p_sim : Fin n → ℝ≥0) (p_real : Fin n' → ℝ≥0) (j' : Fin n') :
    (liftPolicy hm I emb π).completionTime hm ((ξ, p_sim), p_real) j' =
      π.completionTime hm (ξ, combineP emb p_sim p_real) (emb j') := by
  set p_full := combineP emb p_sim p_real
  set d_full := π.decide ξ
  set d_real := (liftPolicy hm I emb π).decide (ξ, p_sim)
  set s_exec := State.exec hm d_full p_full
  have hsame_init : ∀ s' : State m n', Valid p_real s' →
      SameUpTo emb p_sim p_real s' (State.init hm) (State.init hm) := fun s' _ =>
    ⟨State.valid_init hm p_full, rfl, rfl, rfl, rfl, rfl,
      fun _ h => by simp [State.isStarted, State.init] at h,
      fun _ h => by simp [State.isStarted, State.init] at h,
      fun j => by cases findReal emb j <;> simp [State.init, State.isStarted]⟩
  have hmain : ∀ (r' : ℕ) (s' : State m n') (s_mid : State m n) (r_to r_rem : ℕ),
      Valid p_real s' →
      State.run d_full p_full r_to (State.init hm) = s_mid →
      State.run d_full p_full r_rem s_mid = s_exec →
      SimOuter hm emb p_sim p_real d_full s' s_mid →
      (s_mid.t = ⊤ ↔ s'.t = ⊤) →
      ∃ (s_mid' : State m n) (r_to' r_rem' : ℕ),
        State.run d_full p_full r_to' (State.init hm) = s_mid' ∧
        State.run d_full p_full r_rem' s_mid' = s_exec ∧
        SimOuter hm emb p_sim p_real d_full (State.run d_real p_real r' s') s_mid' ∧
        (s_mid'.t = ⊤ ↔ (State.run d_real p_real r' s').t = ⊤) := by
    intro r'; induction r' with
    | zero =>
      intro s' s_mid r_to r_rem _ hto hrem hsim hh
      exact ⟨s_mid, r_to, r_rem, hto, hrem, hsim, hh⟩
    | succ r' ih =>
      intro s' s_mid r_to r_rem hs' hto hrem hsim hh
      by_cases hmid_top : s_mid.t = ⊤
      · have hs'_top : s'.t = ⊤ := hh.mp hmid_top
        have hstep_s' : s'.step d_real p_real = s' := by unfold State.step; simp [hs'_top]
        change ∃ sm a b, _ ∧ _ ∧ _ ∧ _
        rw [show State.run d_real p_real (r' + 1) s' = State.run d_real p_real r' (s'.step d_real p_real) from rfl,
          hstep_s']
        exact ih s' s_mid r_to r_rem hs' hto hrem hsim hh
      · have hmid_fin : s_mid.t < ⊤ := lt_top_iff_ne_top.mpr hmid_top
        have hwp : (State.init hm : State m n).wpotential < 2 * n + 1 := by
          simp [State.wpotential, State.init, State.isRunning_iff]
        have hout := replay_phase1 hm emb p_sim p_real d_full s' hs' s_mid hsim ⟨r_rem, hrem⟩
          hmid_fin r_to 0 (2 * n + 1) (State.init hm) (State.init hm) hwp rfl hto (hsame_init s' hs')
        rcases hout with
          ⟨s_end, τ', j₀', i₀, hsimE, hτ_ge, hτ_lt, hτ_fin, hj₀_new, hi₀_free, hcnt, hd', hstep_e,
            ⟨r_to', hto'⟩, r_rem', hrem'⟩ |
          ⟨s_end, hsimE, hwait, heq_nc, hstep_e, ⟨r_to', hto'⟩, r_rem', hrem'⟩
        · have hτ_lt_s' : τ' < s'.nextComp := lt_of_lt_of_le hτ_lt hsimE.nextComp_ge
          have ht_le_τ : s'.t ≤ τ' := by
            have := hsimE.t_le_next
            rwa [nextEventTime_of_startJob d_full p_full (lt_of_le_of_lt hτ_ge hτ_fin).ne hstep_e hcnt] at this
          have hfree_s' : s'.isFree i₀ = true := by
            by_contra hnf; simp only [Bool.not_eq_true] at hnf
            unfold State.isFree at hnf
            simp only [List.all_eq_false, List.mem_finRange, true_and] at hnf
            obtain ⟨k', hk'⟩ := hnf
            have hk_st : s'.isStarted k' = true := by
              by_contra hns; simp only [Bool.not_eq_true] at hns
              simp [State.isRunning, hns] at hk'
            have hk_nd : s'.done k' = false := by
              by_contra hd; simp only [Bool.not_eq_false] at hd
              simp [State.isRunning, hd] at hk'
            have hk_m : s'.mach k' = i₀ := by
              by_contra hnm; simp [State.isRunning, hk_st, hk_nd, hnm] at hk'
            have hk_f_st : s_end.isStarted (emb k') = true := (hsimE.started_iff k').symm.trans hk_st
            have hk_data := hsimE.data_eq k' hk_st
            have hk_f_nd : s_end.done (emb k') = false := by
              by_contra hd; simp only [Bool.not_eq_false] at hd
              have hle := ((hsimE.valid_full.done_iff (emb k')).mp hd).2
              have hfn_k_lt : s'.finish k' < ⊤ := by
                rw [hs'.finish_eq k']
                exact ENNReal.add_lt_top.mpr
                  ⟨lt_top_iff_ne_top.mpr ((hs'.start_eq_top_iff k').not.mpr ((State.isStarted_iff s' k').mp hk_st)),
                   ENNReal.coe_lt_top⟩
              have hnc_lt : s'.nextComp < ⊤ :=
                lt_of_le_of_lt (nextComp_le_finish_of_running hk_st hk_nd) hfn_k_lt
              exact not_lt_of_ge hle (lt_of_lt_of_le (hsimE.t_lt_nc hnc_lt)
                (hk_data.2.2 ▸ nextComp_le_finish_of_running hk_st hk_nd))
            unfold State.isFree at hi₀_free
            have := (List.all_eq_true.mp hi₀_free) (emb k') (List.mem_finRange _)
            simp [State.isRunning, hk_f_st, hk_f_nd, hk_data.1.symm.trans hk_m] at this
          have hcnt_s' : s'.startedCount < n' := by
            have := Finset.card_lt_card (s := s'.startedSet) (t := Finset.univ)
              (Finset.ssubset_univ_iff.mpr fun heq => by
                have := (State.mem_startedSet_iff s' j₀').mp (heq ▸ Finset.mem_univ j₀')
                exact (State.isStarted_iff s' j₀').not.mp (by simp [hj₀_new]) this)
            rw [Finset.card_univ, Fintype.card_fin, valid_startedSet_card hs'] at this
            exact this
          have ht_s' : s'.t ≠ ⊤ := (lt_of_le_of_lt ht_le_τ hτ_fin).ne
          have hstep_s' : s'.step d_real p_real = s'.startJob p_real τ' j₀' i₀ := by
            unfold State.step; dsimp only; rw [if_neg ht_s']
            have hd_eq : d_real s'.toObs = (true, τ'.toNNReal, j₀'.castSucc, i₀) := hd'
            simp only [hd_eq, ↓reduceIte, Fin.val_castSucc, dif_pos j₀'.isLt]
            have hmax : max s'.t ((τ'.toNNReal : ℝ≥0) : ℝ≥0∞) = τ' := by
              rw [ENNReal.coe_toNNReal hτ_fin.ne, max_eq_right ht_le_τ]
            rw [hmax, if_pos (by simp [hj₀_new, hfree_s', hcnt_s']), if_pos hτ_lt_s']
          set s_end' := s_end.startJob p_full τ' (emb j₀') i₀
          have hrem'' : ∃ r'', State.run d_full p_full r'' s_end' = s_exec := by
            cases r_rem' with
            | zero =>
              have htop := State.exec_halt hm d_full p_full
              change s_end = State.exec hm d_full p_full at hrem'
              rw [← hrem'] at htop
              exact absurd htop (lt_of_le_of_lt hτ_ge hτ_fin).ne
            | succ r'' =>
              refine ⟨r'', ?_⟩
              have : State.run d_full p_full (r'' + 1) s_end =
                  State.run d_full p_full r'' (s_end.step d_full p_full) := rfl
              rw [this, hstep_e] at hrem'; exact hrem'
          obtain ⟨r'', hr''⟩ := hrem''
          have hst_new_s' := hs'.startJob ht_le_τ hτ_fin.ne hτ_lt_s' hj₀_new hfree_s' hcnt_s'
          have hst_new_e := hsimE.valid_full.startJob hτ_ge hτ_fin.ne hτ_lt
            ((hsimE.started_iff j₀').symm.trans hj₀_new) hi₀_free hcnt
          have hsim' : SimOuter hm emb p_sim p_real d_full (s'.startJob p_real τ' j₀' i₀) s_end' :=
            ⟨hst_new_s', hst_new_e,
              fun k' => by
                by_cases hk : k' = j₀'
                · subst hk
                  have h1 : (s'.startJob p_real τ' k' i₀).isStarted k' = true := by
                    simp only [State.isStarted, State.startJob, Function.update_self, decide_eq_true_eq]
                    intro h0; exact absurd (congrArg Fin.val h0)
                      (Nat.pos_iff_ne_zero.mp (Nat.lt_min.mpr ⟨Nat.succ_pos _, by omega⟩))
                  have h2 : (s_end.startJob p_full τ' (emb k') i₀).isStarted (emb k') = true := by
                    simp only [State.isStarted, State.startJob, Function.update_self, decide_eq_true_eq]
                    intro h0; exact absurd (congrArg Fin.val h0)
                      (Nat.pos_iff_ne_zero.mp (Nat.lt_min.mpr ⟨Nat.succ_pos _, by omega⟩))
                  exact h1.trans h2.symm
                · have hne : emb k' ≠ emb j₀' := fun he => hk (emb.injective he)
                  simp only [s_end', State.isStarted, State.startJob, Function.update_of_ne hk, Function.update_of_ne hne]
                  exact hsimE.started_iff k',
              fun k' hk' => by
                by_cases hk : k' = j₀'
                · subst hk; simp [s_end', State.startJob, p_full, combineP_emb]
                · have hne : emb k' ≠ emb j₀' := fun he => hk (emb.injective he)
                  have hk_old : s'.isStarted k' = true := by
                    simpa [State.isStarted, State.startJob, Function.update_of_ne hk] using hk'
                  have hd := hsimE.data_eq k' hk_old
                  simp only [s_end', State.startJob, Function.update_of_ne hk, Function.update_of_ne hne]
                  exact ⟨hd.1, hd.2.1, hd.2.2⟩,
              t_le_nextEventTime d_full hst_new_e,
              fun _ => hst_new_s'.t_lt_nextComp hτ_fin.ne⟩
          change ∃ sm a b, _ ∧ _ ∧ _ ∧ _
          rw [show State.run d_real p_real (r' + 1) s' = State.run d_real p_real r' (s'.step d_real p_real) from rfl,
            hstep_s']
          exact ih _ s_end' (r_to' + 1) r'' hst_new_s'
            (by rw [run_add, hto']; change s_end.step d_full p_full = s_end'; exact hstep_e)
            hr'' hsim' (by simp [s_end', State.startJob, hτ_fin.ne])
        · have hstep_s' : s'.step d_real p_real = s'.waitStep := by
            unfold State.step; dsimp only
            by_cases ht_s' : s'.t = ⊤
            · rw [if_pos ht_s']
              have hnc_top : s'.nextComp = ⊤ := top_le_iff.mp (Finset.le_inf fun j hj => by
                have hjr := (State.isRunning_iff s' j).mp (Finset.mem_filter.mp hj).2
                have := (hs'.done_iff j).mpr ⟨hjr.1, by rw [ht_s']; exact le_top⟩
                simp [this] at hjr)
              cases s' with
              | mk t cnt rk dn mc st fn =>
                simp only at ht_s'; subst ht_s'
                simp only [State.waitStep, State.advanceTo, hnc_top, ↓reduceIte]
            · rw [if_neg ht_s']
              split_ifs with hd_s' hjn_s' hok_s' hτlt_s' <;> try rfl
              rcases hwait with hfalse | hge
              · change (d_real s'.toObs).1 = false at hfalse
                rw [hfalse] at hd_s'; exact Bool.noConfusion hd_s'
              · change s'.nextComp ≤ ((d_real s'.toObs).2.1 : ℝ≥0∞) at hge
                exact absurd (lt_of_le_of_lt (le_trans hge (le_max_right _ _)) hτlt_s') (lt_irrefl _)
          change ∃ sm a b, _ ∧ _ ∧ _ ∧ _
          rw [show State.run d_real p_real (r' + 1) s' = State.run d_real p_real r' (s'.step d_real p_real) from rfl,
            hstep_s']
          by_cases hnc_top : s'.nextComp = ⊤
          · have hsw_top : s'.waitStep.t = ⊤ := by simp [State.waitStep, State.advanceTo, hnc_top]
            have hse_nc_top : s_end.nextComp = ⊤ := heq_nc.symm.trans hnc_top
            set s_end' := s_end.waitStep
            have hse'_top : s_end'.t = ⊤ := by simp [s_end', State.waitStep, State.advanceTo, hse_nc_top]
            have hsim' : SimOuter hm emb p_sim p_real d_full s'.waitStep s_end' :=
              ⟨hs'.waitStep, hsimE.valid_full.waitStep,
                fun j' => by
                  simp only [s_end', State.isStarted, (State.waitStep_fields s').2.1, (State.waitStep_fields s_end).2.1]
                  exact hsimE.started_iff j',
                fun j' hj' => by
                  have hwf' := State.waitStep_fields s'
                  have hwf := State.waitStep_fields s_end
                  have hd := hsimE.data_eq j' (by simpa [State.isStarted, hwf'.2.1] using hj')
                  simp only [s_end', hwf'.2.2.1, hwf'.2.2.2.1, hwf'.2.2.2.2, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2]
                  exact ⟨hd.1, hd.2.1, hd.2.2⟩,
                by rw [hsw_top]; unfold nextEventTime; simp [hse'_top],
                fun hnc => by
                  have htop_nc : s'.waitStep.nextComp = ⊤ :=
                    top_le_iff.mp (Finset.le_inf fun j hj => by
                      have hjr := (State.isRunning_iff _ j).mp (Finset.mem_filter.mp hj).2
                      have := (hs'.waitStep.done_iff j).mpr ⟨hjr.1, by rw [hsw_top]; exact le_top⟩
                      simp [this] at hjr)
                  exact absurd htop_nc hnc.ne⟩
            rcases hstep_e with hse_top | hse_w
            · have hse_eq : s_end' = s_end := by
                have hdi := hsimE.valid_full.done_iff
                cases s_end with
                | mk t cnt rk dn mc st fn =>
                  simp only at hse_top; subst hse_top
                  simp only [s_end', State.waitStep, State.advanceTo, hse_nc_top, ↓reduceIte]
              exact ih _ s_end r_to' r_rem' hs'.waitStep hto' hrem' (hse_eq ▸ hsim') (by simp [hse_top, hsw_top])
            · have hrem'' : ∃ r'', State.run d_full p_full r'' s_end' = s_exec := by
                cases r_rem' with
                | zero =>
                  have htop := State.exec_halt hm d_full p_full
                  change s_end = State.exec hm d_full p_full at hrem'; rw [← hrem'] at htop
                  have : s_end' = s_end := by rw [← hse_w]; unfold State.step; simp [htop]
                  exact ⟨0, this.trans hrem'⟩
                | succ r'' =>
                  refine ⟨r'', ?_⟩
                  have : State.run d_full p_full (r'' + 1) s_end =
                      State.run d_full p_full r'' (s_end.step d_full p_full) := rfl
                  rw [this, hse_w] at hrem'; exact hrem'
              obtain ⟨r'', hr''⟩ := hrem''
              exact ih _ s_end' (r_to' + 1) r'' hs'.waitStep
                (by rw [run_add, hto']; change s_end.step d_full p_full = s_end'; exact hse_w)
                hr'' hsim' (by simp [hse'_top, hsw_top])
          · have hnc_fin : s'.nextComp < ⊤ := lt_top_iff_ne_top.mpr hnc_top
            have hse_t_lt : s_end.t < s'.nextComp := hsimE.t_lt_nc hnc_fin
            have hse_ne_top : s_end.t ≠ ⊤ := (lt_trans hse_t_lt hnc_fin).ne
            have hse_w : s_end.step d_full p_full = s_end.waitStep :=
              hstep_e.resolve_left hse_ne_top
            have hne_eq : nextEventTime d_full s_end = s'.nextComp :=
              (nextEventTime_of_waitStep d_full p_full hse_ne_top hse_w).trans heq_nc.symm
            have hsw_t : s'.waitStep.t = s'.nextComp := waitStep_t_eq s'
            have hsim' : SimOuter hm emb p_sim p_real d_full s'.waitStep s_end :=
              ⟨hs'.waitStep, hsimE.valid_full,
                fun j' => by simp only [State.isStarted, (State.waitStep_fields s').2.1]; exact hsimE.started_iff j',
                fun j' hj' => by
                  have hwf' := State.waitStep_fields s'
                  simp only [hwf'.2.2.1, hwf'.2.2.2.1, hwf'.2.2.2.2]
                  exact hsimE.data_eq j' (by simpa [State.isStarted, hwf'.2.1] using hj'),
                by rw [hsw_t, hne_eq],
                fun _ => lt_trans hse_t_lt (by rw [← hsw_t]; exact hs'.waitStep.t_lt_nextComp (by rwa [hsw_t]))⟩
            exact ih _ s_end r_to' r_rem' hs'.waitStep hto' hrem' hsim' (by simp [hse_ne_top, hsw_t, hnc_top])
  obtain ⟨s_mid', r_to', r_rem', hto', hrem', hsim', hh'⟩ :=
    hmain (2 * n' + 1) (State.init hm) (State.init hm) 0 (2 * n + 1)
      (State.valid_init hm p_real) rfl rfl
      ⟨State.valid_init hm p_real, State.valid_init hm p_full,
        fun _ => rfl, fun _ h => by simp [State.isStarted, State.init] at h,
        by change (0 : ℝ≥0∞) ≤ _; exact zero_le,
        fun _ => by change (0 : ℝ≥0∞) < _; exact (State.valid_init hm p_real).t_lt_nextComp (by simp [State.init])⟩
      (by simp [State.init])
  have hs'_exec_top : (State.exec hm d_real p_real).t = ⊤ := State.exec_halt hm d_real p_real
  have hs_mid'_top : s_mid'.t = ⊤ := hh'.mpr hs'_exec_top
  have hmid_eq_exec : s_mid' = s_exec := by
    rw [← hrem']; exact (run_of_t_top d_full p_full r_rem' s_mid' hs_mid'_top).symm
  rw [hmid_eq_exec] at hsim'
  rw [Policy.completionTime_eq, Policy.completionTime_eq]
  have hf1 := (Valid.exec hm d_real p_real).finish_eq j'
  have hf2 := (Valid.exec hm d_full p_full).finish_eq (emb j')
  have h1 : (liftPolicy hm I emb π).startTime hm ((ξ, p_sim), p_real) j' + (((ξ, p_sim), p_real).2 j' : ℝ≥0∞) =
      (State.exec hm d_real p_real).finish j' := hf1.symm
  have h2 : π.startTime hm (ξ, p_full) (emb j') + ((ξ, p_full).2 (emb j') : ℝ≥0∞) =
      s_exec.finish (emb j') := hf2.symm
  rw [h1, h2]
  by_cases hst' : (State.exec hm d_real p_real).isStarted j' = true
  · exact (hsim'.data_eq j' hst').2.2
  · simp only [Bool.not_eq_true] at hst'
    have hnsf : s_exec.isStarted (emb j') = false := (hsim'.started_iff j').symm.trans hst'
    have ht1 : (State.exec hm d_real p_real).start j' = ⊤ :=
      (Valid.exec hm d_real p_real).start_eq_top_iff j' |>.mpr
        (not_not.mp ((State.isStarted_iff _ _).not.mp (by simp [hst'])))
    have ht2 : s_exec.start (emb j') = ⊤ :=
      (Valid.exec hm d_full p_full).start_eq_top_iff (emb j') |>.mpr
        (by
          have : ¬ s_exec.rank (emb j') ≠ 0 := (State.isStarted_iff s_exec (emb j')).not.mp (by simp [hnsf])
          exact not_not.mp this)
    rw [hf1, hf2, ht1, ht2, top_add, top_add]

/-- **Removal monotonicity** for the full adaptive, randomized, idling,
censored-observation policy class `Policy m n`. -/
theorem OPT_sub_le (hm : 0 < m) (I : Instance n) (emb : Fin n' ↪ Fin n) :
    OPT m n' hm (subInstance I emb) ≤ OPT m n hm I := by
  refine le_iInf fun π => ?_
  calc OPT m n' hm (subInstance I emb)
      ≤ (liftPolicy hm I emb π).cost hm (subInstance I emb) := iInf_le _ _
    _ = ∑ j' : Fin n', ((I.w (emb j') : ℝ≥0∞) *
          ∫⁻ x, π.completionTime hm (x.1.1, combineP emb x.1.2 x.2) (emb j')
            ∂((π.ν.prod I.P).prod (subInstance I emb).P)) := by
        change ∫⁻ x, (∑ j' : Fin n', (I.w (emb j') : ℝ≥0∞) *
          (liftPolicy hm I emb π).completionTime hm x j')
          ∂((π.ν.prod I.P).prod (subInstance I emb).P) = _
        exact (lintegral_finset_sum_enn Finset.univ
          (μ := (π.ν.prod I.P).prod (subInstance I emb).P)
          (f := fun j' x => (I.w (emb j') : ℝ≥0∞) * (liftPolicy hm I emb π).completionTime hm x j')
          (fun j' _ => measurable_const.mul ((liftPolicy hm I emb π).measurable_completionTime hm j'))).trans
          (Finset.sum_congr rfl fun j' _ => by
            have hmul : ∫⁻ x, (I.w (emb j') : ℝ≥0∞) * (liftPolicy hm I emb π).completionTime hm x j'
                ∂((π.ν.prod I.P).prod (subInstance I emb).P) =
              (I.w (emb j') : ℝ≥0∞) * ∫⁻ x, (liftPolicy hm I emb π).completionTime hm x j'
                ∂((π.ν.prod I.P).prod (subInstance I emb).P) :=
              lintegral_const_mul _ ((liftPolicy hm I emb π).measurable_completionTime hm j')
            exact hmul.trans (congrArg _ (lintegral_congr fun x =>
              liftPolicy_completionTime_eq hm I emb π x.1.1 x.1.2 x.2 j')))
    _ = ∑ j' : Fin n', ((I.w (emb j') : ℝ≥0∞) *
          ∫⁻ x, π.completionTime hm x (emb j') ∂(π.meas I)) := by
        refine Finset.sum_congr rfl fun j' _ => congrArg _ ?_
        have hmp : MeasurePreserving
            (fun q : (π.Ξ × (Fin n → ℝ≥0)) × (Fin n' → ℝ≥0) => (q.1.1, combineP emb q.1.2 q.2))
            ((π.ν.prod I.P).prod (subInstance I emb).P) (π.ν.prod I.P) := by
          have hassoc := (MeasureTheory.measurePreserving_prodAssoc π.ν I.P (subInstance I emb).P)
          have hmap : MeasurePreserving (fun q : (Fin n → ℝ≥0) × (Fin n' → ℝ≥0) => combineP emb q.1 q.2)
              (I.P.prod (subInstance I emb).P) I.P :=
            ⟨measurable_combineP emb, map_combineP_eq I emb⟩
          exact ((MeasurePreserving.id π.ν).prod hmap).comp hassoc
        exact hmp.lintegral_comp (π.measurable_completionTime hm (emb j'))
    _ ≤ π.cost hm I := by
        unfold Policy.cost
        rw [lintegral_finset_sum_enn Finset.univ (f := fun j x => (I.w j : ℝ≥0∞) * π.completionTime hm x j)
          (fun j _ => measurable_const.mul (π.measurable_completionTime hm j))]
        have hmul : ∀ j : Fin n, ∫⁻ x, (I.w j : ℝ≥0∞) * π.completionTime hm x j ∂(π.meas I) =
            (I.w j : ℝ≥0∞) * ∫⁻ x, π.completionTime hm x j ∂(π.meas I) := fun j =>
          lintegral_const_mul _ (π.measurable_completionTime hm j)
        simp_rw [hmul]
        have hsub : ∑ j' : Fin n', (I.w (emb j') : ℝ≥0∞) *
              ∫⁻ x, π.completionTime hm x (emb j') ∂(π.meas I) =
            ∑ j ∈ Finset.univ.image emb, (I.w j : ℝ≥0∞) *
              ∫⁻ x, π.completionTime hm x j ∂(π.meas I) :=
          (Finset.sum_image (f := fun j => (I.w j : ℝ≥0∞) *
            ∫⁻ x, π.completionTime hm x j ∂(π.meas I))
            fun _ _ _ _ h => emb.injective h).symm
        rw [hsub]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end RemovalMonotonicity

/-! ## Lemma R: equal-ratio reduction via prefix invariance and Abel summation -/

section R

variable {m n : ℕ}

/-- Existence of a nonincreasing `w_j / μ_j` permutation of `Fin n`. -/
lemma exists_wsept_order (I : Instance n) :
    ∃ ord : Fin n ≃ Fin n, Antitone (fun k => (I.w (ord k) : ℝ) / I.mean (ord k)) := by
  let r : Fin n → ℝ := fun j => (I.w j : ℝ) / I.mean j
  let ord : Fin n ≃ Fin n := Tuple.sort (fun j => OrderDual.toDual (r j))
  refine ⟨ord, ?_⟩
  intro a b hab
  have := Tuple.monotone_sort (fun j => OrderDual.toDual (r j)) hab
  exact this

/-- Prefix-index embedding of the first `t` jobs in order `ord`. -/
def prefixEmb (ord : Fin n ≃ Fin n) (t : ℕ) (ht : t ≤ n) : Fin t ↪ Fin n :=
  ⟨fun k => ord ⟨k.1, Nat.lt_of_lt_of_le k.2 ht⟩, fun a b hab => by
    have h1 : (⟨a.1, Nat.lt_of_lt_of_le a.2 ht⟩ : Fin n) = ⟨b.1, Nat.lt_of_lt_of_le b.2 ht⟩ :=
      ord.injective hab
    exact Fin.ext (Fin.mk.inj h1)⟩

/-- **Abel summation identity** for the cost of `staticListPolicy hm ord` along any
nonincreasing ratio order `r_k = w_{ord k} / μ_{ord k}`. -/
lemma wsept_cost_eq_abel (hm : 0 < m) (I : Instance n) (ord : Fin n ≃ Fin n)
    (hanti : Antitone (fun k => (I.w (ord k) : ℝ) / I.mean (ord k))) :
    let r : ℕ → ℝ := fun k => if hk : k < n then (I.w (ord ⟨k, hk⟩) : ℝ) / I.mean (ord ⟨k, hk⟩) else 0
    (staticListPolicy hm ord).cost hm I =
      ∑ t ∈ Finset.Icc 1 n,
        ENNReal.ofReal (r (t - 1) - r t) *
          (if ht : t ≤ n then
            ∑ k : Fin t, I.meanE (ord ⟨k.1, Nat.lt_of_lt_of_le k.2 ht⟩) *
              ∫⁻ x, (staticListPolicy hm ord).startTime hm x (ord ⟨k.1, Nat.lt_of_lt_of_le k.2 ht⟩)
                ∂((staticListPolicy hm ord).meas I) +
              (subInstance I (prefixEmb ord t ht)).eqRatio.ownE
          else 0) := by
  intro r
  have hr_nn : ∀ k, 0 ≤ r k := fun k => by
    dsimp only [r]; split_ifs with hk
    · exact div_nonneg (I.w _).coe_nonneg (I.mean_nonneg _)
    · exact le_rfl
  have htel : ∀ (k : Fin n),
      (r k.1 : ℝ) = ∑ t ∈ Finset.Icc (k.1 + 1) n, (r (t - 1) - r t) := fun k => by
    have : ∀ (a b : ℕ), a ≤ b →
        ∑ t ∈ Finset.Icc (a + 1) b, (r (t - 1) - r t) = r a - r b := by
      intro a b hab; induction b with
      | zero =>
        have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
        subst ha0; simp
      | succ b ih =>
        by_cases h : a ≤ b
        · have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
            constructor
            · intro ⟨h1, h2⟩; rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨Nat.succ_le_succ h, le_rfl⟩
              · exact ⟨h1, Nat.le_succ_of_le h2⟩
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih h, Nat.add_sub_cancel]
          ring
        · simp [show a = b + 1 by omega]
    have h := this k.1 n k.2.le
    have hrn : r n = 0 := by simp [r]
    linarith
  have hd_nn : ∀ t ∈ Finset.Icc 1 n, 0 ≤ r (t - 1) - r t := by
    intro t ht; simp only [Finset.mem_Icc] at ht
    dsimp only [r]
    rw [dif_pos (by omega)]
    by_cases htn : t < n
    · rw [dif_pos htn]
      exact sub_nonneg.mpr (hanti (show (⟨t - 1, by omega⟩ : Fin n) ≤ ⟨t, htn⟩ from Fin.mk_le_mk.mpr (Nat.sub_le t 1)))
    · rw [dif_neg htn, sub_zero]
      exact div_nonneg (I.w _).coe_nonneg (I.mean_nonneg _)
  have hcost_ord : (staticListPolicy hm ord).cost hm I =
      ∑ k : Fin n, ENNReal.ofReal (r k.1) *
        (I.meanE (ord k) *
          ∫⁻ x, (staticListPolicy hm ord).completionTime hm x (ord k)
            ∂((staticListPolicy hm ord).meas I)) := by
    unfold Policy.cost
    rw [lintegral_finset_sum_enn Finset.univ (f := fun j x => (I.w j : ℝ≥0∞) *
      (staticListPolicy hm ord).completionTime hm x j)
      (fun j _ => measurable_const.mul ((staticListPolicy hm ord).measurable_completionTime hm j))]
    have hmul : ∀ j : Fin n,
        ∫⁻ x, (I.w j : ℝ≥0∞) * (staticListPolicy hm ord).completionTime hm x j
          ∂((staticListPolicy hm ord).meas I) =
        (I.w j : ℝ≥0∞) * ∫⁻ x, (staticListPolicy hm ord).completionTime hm x j
          ∂((staticListPolicy hm ord).meas I) := fun j =>
      lintegral_const_mul _ ((staticListPolicy hm ord).measurable_completionTime hm j)
    simp_rw [hmul]
    rw [← Equiv.sum_comp ord]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]; congr 1
    dsimp only [r]; rw [dif_pos k.2]
    have hμpos : 0 < I.mean (ord k) := by
      have h1 := I.mean_pos (ord k)
      have h2 := I.mean_lt_top (ord k)
      exact ENNReal.toReal_pos h1.ne' h2.ne
    rw [← I.ofReal_mean (ord k), ← ENNReal.ofReal_mul (div_nonneg (I.w _).coe_nonneg hμpos.le),
      div_mul_cancel₀ _ hμpos.ne', ENNReal.ofReal_coe_nnreal]
  rw [hcost_ord]
  have hcomp_eq : ∀ k : Fin n,
      I.meanE (ord k) *
        ∫⁻ x, (staticListPolicy hm ord).completionTime hm x (ord k)
          ∂((staticListPolicy hm ord).meas I) =
      I.meanE (ord k) *
        ∫⁻ x, (staticListPolicy hm ord).startTime hm x (ord k)
          ∂((staticListPolicy hm ord).meas I) +
      I.meanE (ord k) * I.meanE (ord k) := fun k => by
    rw [← mul_add, l1_completion_expectation hm I (staticListPolicy hm ord) (ord k)]
  simp_rw [hcomp_eq]
  calc ∑ k : Fin n, ENNReal.ofReal (r k.1) *
          (I.meanE (ord k) *
            ∫⁻ x, (staticListPolicy hm ord).startTime hm x (ord k)
              ∂((staticListPolicy hm ord).meas I) + I.meanE (ord k) * I.meanE (ord k))
      = ∑ k : Fin n, ∑ t ∈ Finset.Icc 1 n,
          if k.1 < t then
            ENNReal.ofReal (r (t - 1) - r t) *
              (I.meanE (ord k) *
                ∫⁻ x, (staticListPolicy hm ord).startTime hm x (ord k)
                  ∂((staticListPolicy hm ord).meas I) + I.meanE (ord k) * I.meanE (ord k))
          else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [htel k, ENNReal.ofReal_sum_of_nonneg (fun t ht => hd_nn t (by
              simp only [Finset.mem_Icc] at ht ⊢; omega)), Finset.sum_mul]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
          fun _ _ => rfl
    _ = ∑ t ∈ Finset.Icc 1 n, ENNReal.ofReal (r (t - 1) - r t) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < t),
            (I.meanE (ord k) *
              ∫⁻ x, (staticListPolicy hm ord).startTime hm x (ord k)
                ∂((staticListPolicy hm ord).meas I) + I.meanE (ord k) * I.meanE (ord k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htn : t ≤ n := (Finset.mem_Icc.mp ht).2
        rw [dif_pos htn]; congr 1
        rw [Finset.sum_add_distrib]
        have hbij : ∀ (g : Fin n → ℝ≥0∞),
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < t), g k =
            ∑ k : Fin t, g ⟨k.1, by omega⟩ := fun g =>
          Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
            (fun k _ => ⟨⟨k.1, by omega⟩, by simp, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij, hbij]
        congr 1
        unfold Instance.ownE Instance.eqRatio subInstance prefixEmb
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only
        exact congrArg (· * I.meanE (ord ⟨k.1, Nat.lt_of_lt_of_le k.2 htn⟩))
          (ENNReal.coe_toNNReal (I.mean_lt_top _).ne).symm

/-- **Prefix invariance of static list scheduling**: on the first `t` jobs in order `ord`,
`staticListPolicy hm ord` has the exact same start times as `staticListPolicy hm (Equiv.refl (Fin t))`
on the sub-instance `subInstance I (prefixEmb ord t ht)`. -/
lemma listPolicy_prefix_eq (hm : 0 < m) (ord : Fin n ≃ Fin n)
    (t : ℕ) (ht : t ≤ n) (p : Fin n → ℝ≥0) (k : Fin t) :
    (State.exec hm (listDecide hm 0 ord) p).start (ord ⟨k.1, Nat.lt_of_lt_of_le k.2 ht⟩) =
      (State.exec hm (listDecide hm 0 (Equiv.refl (Fin t)))
        (fun j : Fin t => p (ord ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩))).start k := by
  let emb : Fin t ↪ Fin n := prefixEmb ord t ht
  let p' : Fin t → ℝ≥0 := fun j => p (emb j)
  let d_full := listDecide hm 0 ord
  let d_sub := listDecide hm 0 (Equiv.refl (Fin t))
  let Match (s : State m n) (s' : State m t) : Prop :=
    Valid p s ∧ Valid p' s' ∧ s.t = s'.t ∧ s.startedCount = s'.startedCount ∧
    (∀ j : Fin t, s.rank (emb j) = (s'.rank j).castLE (by omega) ∧
      s.done (emb j) = s'.done j ∧ s.mach (emb j) = s'.mach j ∧
      s.start (emb j) = s'.start j ∧ s.finish (emb j) = s'.finish j) ∧
    (∀ j : Fin n, (∀ j' : Fin t, emb j' ≠ j) → s.rank j = 0)
  have hobs_free : ∀ {s s'}, Match s s' → ∀ i : Fin m,
      obsIsFree s.toObs i = obsIsFree s'.toObs i := by
    intro s s' ⟨_, _, _, _, hdata, htail⟩ i
    apply Bool.eq_iff_iff.mpr
    unfold obsIsFree
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    have hjob : ∀ j' : Fin t,
        (!(decide ((s.toObs.2 (emb j')).1 ≠ 0) && !(s.toObs.2 (emb j')).2.1 &&
            Decidable.decide ((s.toObs.2 (emb j')).2.2.1 = i))) =
        (!(decide ((s'.toObs.2 j').1 ≠ 0) && !(s'.toObs.2 j').2.1 &&
            Decidable.decide ((s'.toObs.2 j').2.2.1 = i))) := by
      intro j'; have hd := hdata j'
      have hne : decide ((s.rank (emb j')).1 ≠ 0) = decide ((s'.rank j').1 ≠ 0) :=
        decide_eq_decide.mpr (by rw [congrArg Fin.val hd.1]; rfl)
      change (!(decide ((s.rank (emb j')).1 ≠ 0) && !(s.done (emb j')) && decide (s.mach (emb j') = i))) =
        (!(decide ((s'.rank j').1 ≠ 0) && !(s'.done j') && decide (s'.mach j' = i)))
      rw [hne, hd.2.1, hd.2.2.1]
    constructor
    · intro h j'; exact (hjob j').symm.trans (h (emb j'))
    · intro h j
      by_cases hex : ∃ j' : Fin t, emb j' = j
      · obtain ⟨j', rfl⟩ := hex; exact (hjob j').trans (h j')
      · push Not at hex; simp [State.toObs, htail j hex]
  have hnext_eq : ∀ {s s'}, Match s s' → s.nextComp = s'.nextComp := by
    intro s s' ⟨_, _, _, _, hdata, htail⟩
    apply le_antisymm
    · unfold State.nextComp; refine Finset.le_inf fun j' hj' => ?_
      have hs' := (State.isRunning_iff s' j').mp (Finset.mem_filter.mp hj').2
      have hd := hdata j'
      rw [← hd.2.2.2.2]
      refine Finset.inf_le (by
        simp only [State.isRunning_iff, Finset.mem_filter, Finset.mem_univ, true_and, hd.1, hd.2.1]
        exact ⟨fun h0 => hs'.1 (Fin.ext (by have := congrArg Fin.val h0; simpa using this)), hs'.2⟩)
    · unfold State.nextComp; refine Finset.le_inf fun j hj => ?_
      have hs := (State.isRunning_iff s j).mp (Finset.mem_filter.mp hj).2
      have hex : ∃ j' : Fin t, emb j' = j := by
        by_contra hno; push Not at hno; exact hs.1 (htail j hno)
      obtain ⟨j', rfl⟩ := hex
      have hd := hdata j'
      rw [hd.2.2.2.2]
      refine Finset.inf_le (by
        simp only [State.isRunning_iff, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h0 => hs.1 (by rw [hd.1, h0]; rfl), hd.2.1 ▸ hs.2⟩)
  have hfu : ∀ {s s'}, Match s s' → s'.startedCount < t →
      firstUnstarted ord s.toObs = (firstUnstarted (Equiv.refl (Fin t)) s'.toObs).map emb := by
    intro s s' ⟨_, hvs', _, _, hdata, _⟩ hcnt_lt
    have haux : ∀ (l : List (Fin t)),
        ((l.map emb).find? (fun j => Decidable.decide ((s.toObs.2 j).1 = 0))) =
        (l.find? (fun j' => Decidable.decide ((s'.toObs.2 j').1 = 0))).map emb := fun l => by
      induction l with
      | nil => rfl
      | cons a as ih =>
        have ha : ((s.toObs.2 (emb a)).1 = 0) ↔ ((s'.toObs.2 a).1 = 0) := by
          change s.rank (emb a) = 0 ↔ s'.rank a = 0
          rw [(hdata a).1]; exact ⟨fun h0 => Fin.ext (by simpa using congrArg Fin.val h0),
            fun h0 => Fin.ext (by simpa using congrArg Fin.val h0)⟩
        by_cases h : (s'.toObs.2 a).1 = 0
        · simp [List.find?_cons_of_pos, ha.mpr h, h]
        · simp [List.find?_cons_of_neg, mt ha.mp h, h, ih]
    have hsplit : (List.finRange n).map ord =
        (List.finRange t).map emb ++ ((List.finRange (n - t)).map fun a => ord ⟨t + a.1, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.length_map, List.length_finRange] at h1
        by_cases hi : i < t
        · rw [List.getElem_append_left (by simp [hi])]; simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          rfl
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange,
            Fin.cast_mk]
          congr 1; apply Fin.ext; simp; omega
    simp only [firstUnstarted, Equiv.refl_apply, List.map_id']
    rw [hsplit, List.find?_append, haux]
    cases hf : (List.finRange t).find? (fun j' => Decidable.decide ((s'.toObs.2 j').1 = 0)) with
    | some j' =>
      rw [Option.map_some, Option.some_or]
      rw [show (List.finRange t).map (Equiv.refl (Fin t)) = List.finRange t by simp, hf]
      rfl
    | none =>
      exfalso
      have hlt_card : s'.startedSet.card < (Finset.univ : Finset (Fin t)).card := by
        rw [valid_startedSet_card hvs', Finset.card_univ, Fintype.card_fin]; exact hcnt_lt
      obtain ⟨j', _, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      have hr0 : (s'.toObs.2 j').1 = 0 := by
        simp [State.toObs]; exact not_not.mp ((State.mem_startedSet_iff s' j').not.mp hj')
      have := List.find?_eq_none.mp hf j' (List.mem_finRange j')
      simp [hr0] at this
  have hstep : ∀ {s s'}, Match s s' →
      (s'.startedCount = t) ∨ Match (s.step d_full p) (s'.step d_sub p') := by
    intro s s' hm_rel
    by_cases hfull : s'.startedCount = t
    · exact Or.inl hfull
    · right
      obtain ⟨hvs, hvs', hteq, hcnteq, hdata, htail⟩ := hm_rel
      have hcnt_lt : s'.startedCount < t := lt_of_le_of_ne (by
        rw [← valid_startedSet_card hvs']
        exact le_trans (Finset.card_le_univ _) (by simp)) hfull
      have hnc := hnext_eq ⟨hvs, hvs', hteq, hcnteq, hdata, htail⟩
      have hfu_eq := hfu ⟨hvs, hvs', hteq, hcnteq, hdata, htail⟩ hcnt_lt
      have hfree_eq : ∀ i, obsIsFree s.toObs i = obsIsFree s'.toObs i :=
        hobs_free ⟨hvs, hvs', hteq, hcnteq, hdata, htail⟩
      have hff_eq : (List.finRange m).find? (obsIsFree s.toObs) =
          (List.finRange m).find? (obsIsFree s'.toObs) := by
        congr 1; funext i; exact hfree_eq i
      by_cases htop : s'.t = ⊤
      · have hs_top : s.t = ⊤ := hteq.trans htop
        simp [State.step, htop, hs_top]
        exact ⟨hvs, hvs', hteq, hcnteq, hdata, htail⟩
      · have hs_ntop : s.t ≠ ⊤ := hteq ▸ htop
        have hwait_match : Match s.waitStep s'.waitStep := by
          have hfs := State.waitStep_fields s
          have hfs' := State.waitStep_fields s'
          refine ⟨hvs.waitStep, hvs'.waitStep, by rw [waitStep_t_eq, waitStep_t_eq, hnc],
            by rw [hfs.1, hfs'.1, hcnteq], fun j => ?_,
            fun j hne => by rw [hfs.2.1]; exact htail j hne⟩
          have hd := hdata j
          refine ⟨by rw [hfs.2.1, hfs'.2.1, hd.1], ?_,
            by rw [hfs.2.2.1, hfs'.2.2.1, hd.2.2.1],
            by rw [hfs.2.2.2.1, hfs'.2.2.2.1, hd.2.2.2.1],
            by rw [hfs.2.2.2.2, hfs'.2.2.2.2, hd.2.2.2.2]⟩
          unfold State.waitStep; dsimp only; rw [hnc]
          split_ifs with hct
          · exact hd.2.1
          · change (s.done (emb j) || (s.isStarted (emb j) && decide (s.finish (emb j) ≤ s'.nextComp))) =
              (s'.done j || (s'.isStarted j && decide (s'.finish j ≤ s'.nextComp)))
            have hst_eq : s.isStarted (emb j) = s'.isStarted j := by
              unfold State.isStarted; rw [hd.1]
              have hiff0 : s'.rank j ≠ 0 ↔ Fin.castLE (Nat.succ_le_succ ht) (s'.rank j) ≠ 0 := by
                constructor <;> intro h0 hc <;> exact h0 (Fin.ext (by simpa using congrArg Fin.val hc))
              exact decide_eq_decide.mpr hiff0.symm
            rw [hd.2.1, hd.2.2.2.2, hst_eq]
        unfold State.step; dsimp only; rw [if_neg hs_ntop, if_neg htop]
        cases hf : firstUnstarted (Equiv.refl (Fin t)) s'.toObs with
        | none =>
          have hlt_card : s'.startedSet.card < (Finset.univ : Finset (Fin t)).card := by
            rw [valid_startedSet_card hvs', Finset.card_univ, Fintype.card_fin]; exact hcnt_lt
          obtain ⟨j', _, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
          have hr0 : s'.rank j' = 0 := by
            exact not_not.mp ((State.mem_startedSet_iff s' j').not.mp hj')
          unfold firstUnstarted at hf; rw [show (List.finRange t).map (Equiv.refl (Fin t)) = List.finRange t by simp] at hf
          have := List.find?_eq_none.mp hf j' (List.mem_finRange j')
          exact absurd (decide_eq_true (show (s'.toObs.2 j').1 = 0 by simp [State.toObs, hr0])) this
        | some j₀' =>
          have hf_full : firstUnstarted ord s.toObs = some (emb j₀') := by rw [hfu_eq, hf]; rfl
          have hany_eq : (List.finRange m).any (obsIsFree s.toObs) = (List.finRange m).any (obsIsFree s'.toObs) := by
            congr 1; funext i; exact hfree_eq i
          have hff_aux_eq : firstFree hm s.toObs = firstFree hm s'.toObs := by
            unfold firstFree; congr 1; funext i; exact hfree_eq i
          have hd_sub : d_sub s'.toObs =
              if (List.finRange m).any (obsIsFree s'.toObs) then (true, 0, j₀'.castSucc, firstFree hm s'.toObs)
              else (false, 0, 0, ⟨0, hm⟩) := by
            unfold d_sub listDecide; rw [hf]
          have hd_full : d_full s.toObs =
              if (List.finRange m).any (obsIsFree s'.toObs) then (true, 0, (emb j₀').castSucc, firstFree hm s'.toObs)
              else (false, 0, 0, ⟨0, hm⟩) := by
            unfold d_full listDecide; rw [hf_full, hany_eq, hff_aux_eq]
          rw [hd_full, hd_sub]
          by_cases hany : (List.finRange m).any (obsIsFree s'.toObs) = true
          · rw [if_pos hany, if_pos hany]
            set i := firstFree hm s'.toObs
            have hff_spec : ∀ (free : Fin m → Bool) (l : List (Fin m)) (best : Fin m),
                l.any free = true → free (firstFreeAux free best l) = true := fun free l => by
              induction l with
              | nil => intro _ h; simp at h
              | cons a as ih =>
                intro best h; unfold firstFreeAux
                by_cases ha : free a = true
                · rw [if_pos ha]; exact ha
                · rw [if_neg ha]
                  simp only [List.any_cons, ha, Bool.false_or] at h
                  exact ih best h
            have hobs_i' : obsIsFree s'.toObs i = true := hff_spec (obsIsFree s'.toObs) (List.finRange m) ⟨0, hm⟩ hany
            dsimp only
            rw [if_pos rfl, if_pos rfl, Fin.val_castSucc, Fin.val_castSucc, dif_pos (emb j₀').isLt, dif_pos j₀'.isLt]
            have hnot' : s'.isStarted j₀' = false := by
              unfold firstUnstarted at hf; rw [show (List.finRange t).map (Equiv.refl (Fin t)) = List.finRange t by simp] at hf
              have hdec : Decidable.decide ((s'.toObs.2 j₀').1 = 0) = true :=
                @List.find?_some _ (fun j => Decidable.decide ((s'.toObs.2 j).1 = 0)) j₀' (List.finRange t) hf
              have hr0 : s'.rank j₀' = 0 := Fin.ext (of_decide_eq_true hdec)
              simp [State.isStarted, hr0]
            have hnot : s.isStarted (emb j₀') = false := by
              unfold State.isStarted; rw [(hdata j₀').1]
              have hr0 : s'.rank j₀' = 0 := by
                unfold State.isStarted at hnot'; simp only [decide_eq_false_iff_not, not_not] at hnot'; exact hnot'
              simp [hr0]
            have hfree_i' : s'.isFree i = true := by
              have h1 : obsIsFree s'.toObs i = true := hobs_i'
              unfold obsIsFree at h1; unfold State.isFree
              simp only [List.all_eq_true] at h1 ⊢
              intro j _; rw [State.isRunning, State.isStarted]
              have hj := h1 j (List.mem_finRange j)
              dsimp only [State.toObs] at hj
              by_cases hr0 : s'.rank j = 0
              · simp [hr0]
              · by_cases hd1 : s'.done j = true
                · simp [hd1]
                · exact hj
            have hfree_i : s.isFree i = true := by
              have h1 : obsIsFree s.toObs i = true := (hfree_eq i).trans hobs_i'
              unfold obsIsFree at h1; unfold State.isFree
              simp only [List.all_eq_true] at h1 ⊢
              intro j _; rw [State.isRunning, State.isStarted]
              have hj := h1 j (List.mem_finRange j)
              dsimp only [State.toObs] at hj
              by_cases hr0 : s.rank j = 0
              · simp [hr0]
              · by_cases hd1 : s.done j = true
                · simp [hd1]
                · exact hj
            have hcnt_n : s.startedCount < n := by omega
            have hmax : max s.t ((0 : ℝ≥0) : ℝ≥0∞) = s.t := by simp
            have hmax' : max s'.t ((0 : ℝ≥0) : ℝ≥0∞) = s'.t := by simp
            have hok1 : (!s.isStarted (emb j₀') && s.isFree i && Decidable.decide (s.startedCount < n)) = true := by
              simp [hnot, hfree_i, hcnt_n]
            have hok2 : (!s'.isStarted j₀' && s'.isFree i && Decidable.decide (s'.startedCount < t)) = true := by
              simp [hnot', hfree_i', hcnt_lt]
            rw [if_pos hok1, if_pos hok2, hmax, hmax', hnc, hteq]
            have hlt_nc : s'.t < s'.nextComp := hvs'.t_lt_nextComp htop
            rw [if_pos hlt_nc, if_pos hlt_nc]
            refine ⟨hvs.startJob hteq.le (lt_top_iff_ne_top.mpr htop).ne (by rw [hnc]; exact hlt_nc) hnot hfree_i hcnt_n,
              hvs'.startJob le_rfl (lt_top_iff_ne_top.mpr htop).ne hlt_nc hnot' hfree_i' hcnt_lt,
              rfl, by simp [State.startJob, hcnteq], fun j => ?_, fun j hne => ?_⟩
            · by_cases hjj : j = j₀'
              · subst hjj; simp only [State.startJob, Function.update_self, hcnteq]
                exact ⟨Fin.ext (by
                  change min (s'.startedCount + 1) n = min (s'.startedCount + 1) t
                  omega), rfl, trivial, trivial, rfl⟩
              · have hne : emb j ≠ emb j₀' := fun he => hjj (emb.injective he)
                simpa [State.startJob, Function.update_of_ne hjj, Function.update_of_ne hne] using hdata j
            · change Function.update s.rank (emb j₀') _ j = 0
              rw [Function.update_of_ne (hne j₀').symm]; exact htail j hne
          · rw [if_neg hany, if_neg hany]; exact hwait_match
  have hrun : ∀ (r : ℕ) (s : State m n) (s' : State m t),
      Match s s' →
      (State.run d_full p r s).start (emb k) = (State.run d_sub p' r s').start k := by
    intro r; induction r with
    | zero => intro s s' hm_rel; exact (hm_rel.2.2.2.2.1 k).2.2.2.1
    | succ r ih =>
      intro s s' hm_rel
      rcases hstep hm_rel with hfull | hnext
      · have hst' : s'.isStarted k = true := by
          by_contra hns; simp only [Bool.not_eq_true] at hns
          have := Finset.card_lt_card (s := s'.startedSet) (t := Finset.univ)
            (Finset.ssubset_univ_iff.mpr fun heq => by
              have := (State.mem_startedSet_iff s' k).mp (heq ▸ Finset.mem_univ k)
              exact (State.isStarted_iff s' k).not.mp (by simp [hns]) this)
          rw [Finset.card_univ, Fintype.card_fin, valid_startedSet_card hm_rel.2.1, hfull] at this; omega
        have hst : s.isStarted (emb k) = true := by
          simp [State.isStarted, (hm_rel.2.2.2.2.1 k).1, Fin.ext_iff, (State.isStarted_iff s' k).mp hst']
        have hp1 := (run_preserves_started_data d_full p (r + 1) s hm_rel.1 (emb k) hst).2.2.1
        have hp2 := (run_preserves_started_data d_sub p' (r + 1) s' hm_rel.2.1 k hst').2.2.1
        rw [hp1, hp2]; exact (hm_rel.2.2.2.2.1 k).2.2.2.1
      · exact ih _ _ hnext
  have hmatch0 : Match (State.init hm) (State.init hm) :=
    ⟨State.valid_init hm p, State.valid_init hm p', rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  have hres := hrun (2 * t + 1) (State.init hm) (State.init hm) hmatch0
  have hv_t : Valid p (State.run d_full p (2 * t + 1) (State.init hm)) := by
    have hrun_v : ∀ r (s : State m n), Valid p s → Valid p (State.run d_full p r s) := fun r => by
      induction r with
      | zero => intro _ h; exact h
      | succ r ihr => intro _ h; exact ihr _ h.step
    exact hrun_v _ _ (State.valid_init hm p)
  have hst_full : (State.run d_full p (2 * t + 1) (State.init hm)).isStarted (emb k) = true := by
    have hlt : (State.run d_full p (2 * t + 1) (State.init hm)).start (emb k) < ⊤ := by
      rw [hres]; exact listPolicy_all_started hm 0 (Equiv.refl (Fin t)) p' k
    exact (State.isStarted_iff _ _).mpr ((hv_t.start_eq_top_iff (emb k)).not.mp hlt.ne)
  have heq_run : State.exec hm d_full p =
      State.run d_full p ((2 * n + 1) - (2 * t + 1)) (State.run d_full p (2 * t + 1) (State.init hm)) := by
    unfold State.exec
    rw [← run_add, show (2 * t + 1) + ((2 * n + 1) - (2 * t + 1)) = 2 * n + 1 by omega]
  rw [heq_run]
  exact ((run_preserves_started_data d_full p _ _ hv_t (emb k) hst_full).2.2.1).trans hres

/-- **Prefix-sum form of Abel identity** combining `wsept_cost_eq_abel` and `listPolicy_prefix_eq`. -/
lemma wsept_cost_eq_prefix_sum (hm : 0 < m) (I : Instance n) (ord : Fin n ≃ Fin n)
    (hanti : Antitone (fun k => (I.w (ord k) : ℝ) / I.mean (ord k))) :
    let r : ℕ → ℝ := fun k => if hk : k < n then (I.w (ord ⟨k, hk⟩) : ℝ) / I.mean (ord ⟨k, hk⟩) else 0
    (staticListPolicy hm ord).cost hm I =
      ∑ t ∈ Finset.Icc 1 n,
        ENNReal.ofReal (r (t - 1) - r t) *
          (if ht : t ≤ n then
            (staticListPolicy hm (Equiv.refl (Fin t))).cost hm (subInstance I (prefixEmb ord t ht)).eqRatio
          else 0) := by
  intro r
  rw [wsept_cost_eq_abel hm I ord hanti]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htn : t ≤ n := (Finset.mem_Icc.mp ht).2
  rw [dif_pos htn, dif_pos htn]
  refine congrArg (ENNReal.ofReal (r (t - 1) - r t) * ·) ?_
  rw [policy_cost_eq_own_add_wait]
  rw [add_comm ((subInstance I (prefixEmb ord t htn)).eqRatio.ownE)]
  refine congrArg (· + (subInstance I (prefixEmb ord t htn)).eqRatio.ownE) ?_
  let emb := prefixEmb ord t htn
  have hpi : MeasurePreserving (fun p : Fin n → ℝ≥0 => fun j : Fin t => p (emb j))
      I.P (subInstance I emb).P := by
    refine ⟨Measurable.of_eval fun j => measurable_pi_apply (emb j), ?_⟩
    symm; refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (Measurable.of_eval fun j => measurable_pi_apply (emb j))
      (MeasurableSet.univ_pi hs)]
    let sfull : Fin n → Set ℝ≥0 := fun j =>
      match findReal emb j with
      | some j' => s j'
      | none => Set.univ
    have hpre : (fun p : Fin n → ℝ≥0 => fun j : Fin t => p (emb j)) ⁻¹' Set.univ.pi s =
        Set.univ.pi sfull := by
      ext p; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, sfull]
      constructor
      · intro h j; cases hf : findReal emb j with
        | none => trivial
        | some j' => rw [← (findReal_eq_some_iff emb j j').mp hf]; exact h j'
      · intro h j'; have := h (emb j'); rwa [findReal_emb] at this
    rw [hpre, Instance.P, Measure.pi_pi]
    let Simg : Finset (Fin n) := Finset.univ.image emb
    rw [← Finset.prod_subset (Finset.subset_univ Simg)]
    · exact (Finset.prod_image (f := fun j => I.law j (sfull j)) fun _ _ _ _ h => emb.injective h).trans
        (Finset.prod_congr rfl fun j' _ => by
          have hsj : sfull (emb j') = s j' := by simp [sfull, findReal_emb]
          exact congrArg (I.law (emb j')) hsj)
    · intro j _ hj
      have hnone : findReal emb j = none := by
        cases hf : findReal emb j with
        | none => rfl
        | some j' =>
          exfalso; apply hj
          exact Finset.mem_image.mpr ⟨j', Finset.mem_univ j', (findReal_eq_some_iff emb j j').mp hf⟩
      simp [sfull, hnone]
  have hmp : MeasurePreserving
      (fun x : Unit × (Fin n → ℝ≥0) => ((), fun j : Fin t => x.2 (emb j)))
      ((Measure.dirac ()).prod I.P)
      ((Measure.dirac ()).prod (subInstance I emb).P) :=
    (MeasurePreserving.id (Measure.dirac ())).prod hpi
  refine Finset.sum_congr rfl fun k _ => ?_
  have hw : ((subInstance I emb).eqRatio.w k : ℝ≥0∞) = I.meanE (ord ⟨k.1, Nat.lt_of_lt_of_le k.2 htn⟩) :=
    ENNReal.coe_toNNReal (I.mean_lt_top _).ne
  rw [hw]
  refine congrArg (I.meanE (ord ⟨k.1, Nat.lt_of_lt_of_le k.2 htn⟩) * ·) ?_
  have h1 : ∫⁻ x, (staticListPolicy hm ord).startTime hm x (ord ⟨k.1, Nat.lt_of_lt_of_le k.2 htn⟩)
      ∂((Measure.dirac ()).prod I.P) =
      ∫⁻ x, (staticListPolicy hm (Equiv.refl (Fin t))).startTime hm
        ((), fun j : Fin t => x.2 (emb j)) k ∂((Measure.dirac ()).prod I.P) :=
    lintegral_congr fun x => by
      change (State.exec hm (listDecide hm 0 ord) x.2).start (ord ⟨k.1, Nat.lt_of_lt_of_le k.2 htn⟩) =
        (State.exec hm (listDecide hm 0 (Equiv.refl (Fin t))) (fun j : Fin t => x.2 (emb j))).start k
      exact listPolicy_prefix_eq hm ord t htn x.2 k
  exact h1.trans (hmp.lintegral_comp ((staticListPolicy hm (Equiv.refl (Fin t))).measurable_startTime hm k))

end R

end WseptFixedMachines
