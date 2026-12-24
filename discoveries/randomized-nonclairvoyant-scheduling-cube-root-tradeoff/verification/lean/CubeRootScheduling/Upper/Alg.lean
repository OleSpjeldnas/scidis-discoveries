import CubeRootScheduling.Upper.Defs
import CubeRootScheduling.Opt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace CubeRootScheduling.Upper

open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Round-Robin Scheduler -/

/-- Set of jobs with strictly positive remaining work. -/
def activeSet {n : ℕ} (rem : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => 0 < rem j)

lemma mem_activeSet {n : ℕ} {rem : Fin n → ℝ} {j : Fin n} :
    j ∈ activeSet rem ↔ 0 < rem j := by
  simp [activeSet]

/-- Auxiliary fuel-bounded Round-Robin schedule builder. -/
def roundRobinAux {n : ℕ} : ℕ → (Fin n → ℝ) → Schedule n
  | 0, _ => []
  | fuel + 1, rem =>
    let A := activeSet rem
    if hA : A.Nonempty then
      let δ := A.inf' hA rem
      let hδ : 0 < δ := (Finset.lt_inf'_iff hA).mpr (fun j hj => (mem_activeSet.mp hj))
      let hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
      let P : Piece n := {
        duration := (A.card : ℝ) * δ
        duration_pos := mul_pos hcard hδ
        rate := fun j => if j ∈ A then 1 / (A.card : ℝ) else 0
        rate_nonneg := fun j => by split_ifs <;> positivity
        rate_sum_le := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          rw [mul_one_div_cancel (ne_of_gt hcard)]
      }
      let rem' : Fin n → ℝ := fun j => if j ∈ A then rem j - δ else 0
      P :: roundRobinAux fuel rem'
    else
      []

/-- Round-Robin schedule on remaining job sizes `rem : Fin n → ℝ`. -/
def roundRobinSchedule {n : ℕ} (rem : Fin n → ℝ) : Schedule n :=
  roundRobinAux n rem

lemma activeSet_card_step_lt {n : ℕ} {rem : Fin n → ℝ} (hA : (activeSet rem).Nonempty) :
    (activeSet (fun j => if j ∈ activeSet rem then rem j - (activeSet rem).inf' hA rem else 0)).card <
      (activeSet rem).card := by
  set A := activeSet rem
  set δ := A.inf' hA rem
  set rem' : Fin n → ℝ := fun j => if j ∈ A then rem j - δ else 0
  have hsub : activeSet rem' ⊂ A := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro j hj
      rw [mem_activeSet] at hj
      by_contra hnot
      simp [rem', hnot] at hj
    · obtain ⟨j₀, hj₀A, hj₀eq⟩ := Finset.exists_mem_eq_inf' hA rem
      intro heq
      have hj₀' : j₀ ∈ activeSet rem' := heq.symm ▸ hj₀A
      rw [mem_activeSet] at hj₀'
      simp [rem', hj₀A] at hj₀'
      linarith [hj₀eq]
  exact Finset.card_lt_card hsub

lemma totalWork_roundRobinAux {n : ℕ} (fuel : ℕ) {rem : Fin n → ℝ}
    (hrem : ∀ j, 0 ≤ rem j) (hfuel : (activeSet rem).card ≤ fuel) (j : Fin n) :
    totalWork (roundRobinAux fuel rem) j = rem j := by
  induction fuel generalizing rem with
  | zero =>
    have hcard0 : (activeSet rem).card = 0 := Nat.eq_zero_of_le_zero hfuel
    have hempty : activeSet rem = ∅ := Finset.card_eq_zero.mp hcard0
    have hnot : j ∉ activeSet rem := by simp [hempty]
    rw [mem_activeSet] at hnot
    have hj0 : rem j = 0 := le_antisymm (not_lt.mp hnot) (hrem j)
    simp [roundRobinAux, hj0]
  | succ f ih =>
    unfold roundRobinAux
    dsimp only
    split_ifs with hA
    · set A := activeSet rem
      set δ := A.inf' hA rem
      set rem' : Fin n → ℝ := fun i => if i ∈ A then rem i - δ else 0
      have hrem' : ∀ i, 0 ≤ rem' i := by
        intro i
        dsimp [rem']
        split_ifs with hi
        · linarith [Finset.inf'_le rem hi]
        · exact le_rfl
      have hfuel' : (activeSet rem').card ≤ f := by
        have hlt := activeSet_card_step_lt hA
        change (activeSet rem').card < A.card at hlt
        omega
      rw [totalWork_cons, ih hrem' hfuel']
      have hcard : (A.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hA.card_pos)
      by_cases hj : j ∈ A
      · have hj' : j ∈ activeSet rem := hj
        simp only [hj, hj', ↓reduceIte, rem']
        change (A.card : ℝ) * δ * (1 / (A.card : ℝ)) + (rem j - δ) = rem j
        field_simp [hcard]
        ring
      · have hj' : j ∉ activeSet rem := hj
        simp only [hj, hj', ↓reduceIte, rem', mul_zero, add_zero]
        rw [mem_activeSet] at hj'
        exact (le_antisymm (not_lt.mp hj') (hrem j)).symm
    · have hjnot : j ∉ activeSet rem := fun hj => hA ⟨j, hj⟩
      rw [mem_activeSet] at hjnot
      have hj0 : rem j = 0 := le_antisymm (not_lt.mp hjnot) (hrem j)
      simp [hj0]

lemma totalWork_roundRobinSchedule {n : ℕ} {rem : Fin n → ℝ} (hrem : ∀ j, 0 ≤ rem j) (j : Fin n) :
    totalWork (roundRobinSchedule rem) j = rem j := by
  apply totalWork_roundRobinAux n hrem
  calc (activeSet rem).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

lemma completesAll_roundRobinSchedule {n : ℕ} {rem : Fin n → ℝ} (hrem : ∀ j, 0 ≤ rem j) :
    CompletesAll (roundRobinSchedule rem) rem := fun j => by
  rw [totalWork_roundRobinSchedule hrem j]

lemma completionTime_roundRobinAux {n : ℕ} (fuel : ℕ) {rem : Fin n → ℝ}
    (hrem : ∀ j, 0 ≤ rem j) (hfuel : (activeSet rem).card ≤ fuel) (j : Fin n) :
    completionTime (roundRobinAux fuel rem) rem j = ∑ i : Fin n, min (rem i) (rem j) := by
  induction fuel generalizing rem with
  | zero =>
    have hcard0 : (activeSet rem).card = 0 := Nat.eq_zero_of_le_zero hfuel
    have hempty : activeSet rem = ∅ := Finset.card_eq_zero.mp hcard0
    have hall0 : ∀ i, rem i = 0 := fun i => by
      have hi : i ∉ activeSet rem := by simp [hempty]
      rw [mem_activeSet] at hi
      exact le_antisymm (not_lt.mp hi) (hrem i)
    simp only [roundRobinAux, hall0, min_self, Finset.sum_const_zero]
    apply le_antisymm
    · exact completionTime_le_of_elapsedAt_ge [] rem j le_rfl (by simp [hall0 j])
    · exact completionTime_nonneg _ _ _
  | succ f ih =>
    unfold roundRobinAux
    dsimp only
    split_ifs with hA
    · set A := activeSet rem
      set δ := A.inf' hA rem
      have hδ : 0 < δ := (Finset.lt_inf'_iff hA).mpr (fun i hi => mem_activeSet.mp hi)
      have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
      have hcard_ne : (A.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
      set P : Piece n := {
        duration := (A.card : ℝ) * δ
        duration_pos := mul_pos hcard_pos hδ
        rate := fun i => if i ∈ A then 1 / (A.card : ℝ) else 0
        rate_nonneg := fun i => by split_ifs <;> positivity
        rate_sum_le := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          rw [mul_one_div_cancel hcard_ne]
      }
      set rem' : Fin n → ℝ := fun i => if i ∈ A then rem i - δ else 0
      have hrem' : ∀ i, 0 ≤ rem' i := by
        intro i; dsimp [rem']
        split_ifs with hi
        · linarith [Finset.inf'_le rem hi]
        · exact le_rfl
      have hfuel' : (activeSet rem').card ≤ f := by
        have hlt := activeSet_card_step_lt hA
        change (activeSet rem').card < A.card at hlt
        omega
      by_cases hj : j ∈ A
      · have hj_ge : δ ≤ rem j := Finset.inf'_le rem hj
        have hj_pos : 0 < rem j := mem_activeSet.mp hj
        have hPwork : totalWork [P] j = δ := by
          simp only [totalWork_cons, totalWork_nil, add_zero, P, hj, ↓reduceIte]
          field_simp [hcard_ne]
        rcases hj_ge.eq_or_lt with hjeq | hjgt
        · -- Job j finishes at the end of P
          have hcompP : rem j ≤ totalWork [P] j := by rw [hPwork, hjeq]
          have hct := completionTime_append_of_le [P] (roundRobinAux f rem') rem j hj_pos hcompP
          simp only [List.singleton_append] at hct
          rw [hct]
          have hctP : completionTime [P] rem j = (A.card : ℝ) * δ := by
            apply le_antisymm
            · exact completionTime_le_totalDuration [P] rem j hcompP |>.trans_eq (by simp [P])
            · by_contra hlt
              push Not at hlt
              have he := elapsedAt_completionTime_ge [P] rem j hcompP
              have hnn := completionTime_nonneg [P] rem j
              have hle : completionTime [P] rem j ≤ P.duration := le_of_lt hlt
              have hpos : 0 < completionTime [P] rem j := completionTime_pos [P] rem j hj_pos hcompP
              have hnot0 : ¬ completionTime [P] rem j ≤ 0 := not_le.mpr hpos
              simp only [elapsedAt, hnot0, hle, ↓reduceIte, P, hj] at he
              have : completionTime [P] rem j * (1 / (A.card : ℝ)) < ((A.card : ℝ) * δ) * (1 / (A.card : ℝ)) :=
                mul_lt_mul_of_pos_right hlt (by positivity)
              have hsimp : ((A.card : ℝ) * δ) * (1 / (A.card : ℝ)) = δ := by field_simp [hcard_ne]
              linarith
          rw [hctP]
          have hsum : ∑ i : Fin n, min (rem i) (rem j) = ∑ i ∈ A, δ := by
            rw [← Finset.sum_subset (Finset.subset_univ A)]
            · refine Finset.sum_congr rfl fun i hi => ?_
              rw [← hjeq]
              exact min_eq_right (Finset.inf'_le rem hi)
            · intro i _ hi
              rw [mem_activeSet] at hi
              have hi0 : rem i = 0 := le_antisymm (not_lt.mp hi) (hrem i)
              rw [hi0, min_eq_left (le_of_lt hj_pos)]
          rw [hsum, Finset.sum_const, nsmul_eq_mul]
        · -- Job j continues into roundRobinAux f rem'
          have hcompAll : rem j ≤ totalWork ([P] ++ roundRobinAux f rem') j := by
            rw [totalWork_append, hPwork, totalWork_roundRobinAux f hrem' hfuel' j]
            simp [rem', hj]
          have hct := completionTime_append_of_gt [P] (roundRobinAux f rem') rem j
            (by rw [hPwork]; exact hjgt) hcompAll
          simp only [List.singleton_append] at hct
          rw [hct]
          have hrem_eq : (fun i => rem i - totalWork [P] i) = rem' := by
            ext i
            by_cases hi : i ∈ A
            · simp only [totalWork_cons, totalWork_nil, add_zero, P, hi, ↓reduceIte, rem']
              field_simp [hcard_ne]
            · simp only [totalWork_cons, totalWork_nil, add_zero, P, hi, ↓reduceIte, mul_zero,
                sub_zero, rem']
              rw [mem_activeSet] at hi
              exact le_antisymm (not_lt.mp hi) (hrem i)
          rw [hrem_eq, ih hrem' hfuel']
          simp only [totalDuration_cons, totalDuration_nil, add_zero, P]
          have hsum : (A.card : ℝ) * δ + ∑ i : Fin n, min (rem' i) (rem' j) =
              ∑ i : Fin n, min (rem i) (rem j) := by
            have h1 : (A.card : ℝ) * δ = ∑ i : Fin n, (if i ∈ A then δ else 0) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
            rw [h1, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ A
            · simp only [hi, hj, ↓reduceIte, rem']
              rw [min_sub_sub_right]
              ring
            · simp only [hi, hj, ↓reduceIte, rem', zero_add]
              rw [mem_activeSet] at hi
              have hi0 : rem i = 0 := le_antisymm (not_lt.mp hi) (hrem i)
              rw [hi0, min_eq_left (by linarith), min_eq_left (le_of_lt hj_pos)]
          exact hsum
      · -- j ∉ A so rem j = 0
        rw [mem_activeSet] at hj
        have hj0 : rem j = 0 := le_antisymm (not_lt.mp hj) (hrem j)
        have hct0 : completionTime (P :: roundRobinAux f rem') rem j = 0 := by
          apply le_antisymm
          · exact completionTime_le_of_elapsedAt_ge _ _ _ le_rfl (by simp [hj0])
          · exact completionTime_nonneg _ _ _
        rw [hct0, hj0]
        symm
        exact Finset.sum_eq_zero fun i _ => min_eq_right (hrem i)
    · have hall0 : ∀ i, rem i = 0 := fun i => by
        have hi : i ∉ activeSet rem := fun h => hA ⟨i, h⟩
        rw [mem_activeSet] at hi
        exact le_antisymm (not_lt.mp hi) (hrem i)
      simp only [hall0, min_self, Finset.sum_const_zero]
      apply le_antisymm
      · exact completionTime_le_of_elapsedAt_ge [] rem j le_rfl (by simp [hall0 j])
      · exact completionTime_nonneg _ _ _

lemma completionTime_roundRobinSchedule {n : ℕ} {rem : Fin n → ℝ} (hrem : ∀ j, 0 ≤ rem j)
    (j : Fin n) :
    completionTime (roundRobinSchedule rem) rem j = ∑ i : Fin n, min (rem i) (rem j) := by
  apply completionTime_roundRobinAux n hrem _ j
  calc (activeSet rem).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

theorem totalCompletionTime_roundRobinSchedule {n : ℕ} {rem : Fin n → ℝ}
    (hrem : ∀ j, 0 ≤ rem j) :
    totalCompletionTime (roundRobinSchedule rem) rem =
      ∑ i : Fin n, ∑ j : Fin n, min (rem i) (rem j) := by
  unfold totalCompletionTime
  simp_rw [completionTime_roundRobinSchedule hrem]
  rw [Finset.sum_comm]

theorem totalCompletionTime_roundRobinSchedule_le {n : ℕ} {rem : Fin n → ℝ}
    (hrem : ∀ j, 0 ≤ rem j) :
    totalCompletionTime (roundRobinSchedule rem) rem ≤ 2 * optCost n rem := by
  rw [totalCompletionTime_roundRobinSchedule hrem]
  exact sum_min_le_two_optCost hrem

/-- Non-clairvoyant causality for fuel-bounded Round-Robin on non-negative remaining sizes. -/
lemma causal_roundRobinAux {n : ℕ} (fuel : ℕ) :
    ∀ (rem rem' : Fin n → ℝ), (∀ j, 0 ≤ rem j) → (∀ j, 0 ≤ rem' j) →
      (activeSet rem).card ≤ fuel → (activeSet rem').card ≤ fuel →
      ∀ t : ℝ, 0 ≤ t →
        (∀ j, (completionTime (roundRobinAux fuel rem) rem j ≤ t → rem' j = rem j) ∧
              (t < completionTime (roundRobinAux fuel rem) rem j →
                elapsedAt (roundRobinAux fuel rem) j t < rem' j)) →
        ∀ s : ℝ, 0 ≤ s → s < t →
          rateAt (roundRobinAux fuel rem) s = rateAt (roundRobinAux fuel rem') s := by
  induction fuel with
  | zero =>
    intro rem rem' _ _ _ _ t _ _ s _ _
    simp [roundRobinAux]
  | succ f ih =>
    intro rem rem' hrem hrem' hfuel hfuel' t ht hagree s hs0 hst
    have ht_pos : 0 < t := lt_of_le_of_lt hs0 hst
    -- Step 1: activeSet rem = activeSet rem'
    have hA_eq : activeSet rem = activeSet rem' := by
      ext j
      simp only [mem_activeSet]
      constructor
      · intro hj_pos
        by_cases hc : completionTime (roundRobinAux (f + 1) rem) rem j ≤ t
        · rw [(hagree j).1 hc]; exact hj_pos
        · have hlt := (hagree j).2 (not_le.mp hc)
          exact lt_of_le_of_lt (elapsedAt_nonneg _ _ _) hlt
      · intro hj'_pos
        by_contra hnot
        have hj0 : rem j = 0 := le_antisymm (not_lt.mp hnot) (hrem j)
        have hc0 : completionTime (roundRobinAux (f + 1) rem) rem j ≤ t := by
          calc completionTime (roundRobinAux (f + 1) rem) rem j
              ≤ 0 := completionTime_le_of_elapsedAt_ge _ _ _ le_rfl (by simp [hj0])
            _ ≤ t := ht
        have heq := (hagree j).1 hc0
        linarith
    unfold roundRobinAux
    by_cases hA : (activeSet rem).Nonempty
    · have hA' : (activeSet rem').Nonempty := hA_eq ▸ hA
      simp only [hA, hA', ↓reduceDIte]
      set A := activeSet rem
      set δ := A.inf' hA rem
      set δ' := (activeSet rem').inf' hA' rem'
      have hδ : 0 < δ := (Finset.lt_inf'_iff hA).mpr (fun j hj => mem_activeSet.mp hj)
      have hδ' : 0 < δ' := (Finset.lt_inf'_iff hA').mpr (fun j hj => mem_activeSet.mp hj)
      have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
      have hcard_ne : (A.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
      set d := (A.card : ℝ) * δ
      set d' := ((activeSet rem').card : ℝ) * δ'
      have hrate_eq : (fun j => if j ∈ A then 1 / (A.card : ℝ) else 0) =
          (fun j => if j ∈ activeSet rem' then 1 / ((activeSet rem').card : ℝ) else 0) := by
        rw [hA_eq]
      set P : Piece n := {
        duration := d
        duration_pos := mul_pos hcard_pos hδ
        rate := fun j => if j ∈ A then 1 / (A.card : ℝ) else 0
        rate_nonneg := fun j => by split_ifs <;> positivity
        rate_sum_le := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          rw [mul_one_div_cancel hcard_ne]
      }
      set P' : Piece n := {
        duration := d'
        duration_pos := mul_pos (Nat.cast_pos.mpr hA'.card_pos) hδ'
        rate := fun j => if j ∈ activeSet rem' then 1 / ((activeSet rem').card : ℝ) else 0
        rate_nonneg := fun j => by split_ifs <;> positivity
        rate_sum_le := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          rw [mul_one_div_cancel (ne_of_gt (Nat.cast_pos.mpr hA'.card_pos))]
      }
      set rem1 : Fin n → ℝ := fun j => if j ∈ A then rem j - δ else 0
      set rem1' : Fin n → ℝ := fun j => if j ∈ activeSet rem' then rem' j - δ' else 0
      have hS_eq : roundRobinAux (f + 1) rem = P :: roundRobinAux f rem1 := by
        rw [roundRobinAux]; dsimp only
        have hA'0 : (activeSet rem).Nonempty := hA
        simp only [hA'0, ↓reduceDIte]
        rfl
      have hct_ge_d : ∀ j ∈ A, d ≤ completionTime (P :: roundRobinAux f rem1) rem j := by
        intro j hj
        rw [← hS_eq, completionTime_roundRobinAux (f + 1) hrem hfuel j]
        have h1 : d = ∑ _i ∈ A, δ := by simp [d, Finset.sum_const, nsmul_eq_mul]
        rw [h1]
        calc ∑ _i ∈ A, δ ≤ ∑ i ∈ A, min (rem i) (rem j) :=
              Finset.sum_le_sum fun i hi => le_min (Finset.inf'_le rem hi) (Finset.inf'_le rem hj)
          _ ≤ ∑ i : Fin n, min (rem i) (rem j) :=
              Finset.sum_le_univ_sum_of_nonneg (fun i => le_min (hrem i) (hrem j))
      by_cases htd : t < d
      · -- Case 1: t < d. Show t < d' so both are in their first piece.
        have htd' : t < d' := by
          have hlt_all : ∀ j ∈ activeSet rem', t / (A.card : ℝ) < rem' j := by
            intro j hj'
            have hj : j ∈ A := hA_eq.symm ▸ hj'
            have hct_gt : t < completionTime (roundRobinAux (f + 1) rem) rem j := by
              rw [hS_eq]; exact lt_of_lt_of_le htd (hct_ge_d j hj)
            have he := (hagree j).2 hct_gt
            rw [hS_eq] at he
            have hnot0 : ¬ t ≤ 0 := not_le.mpr ht_pos
            have hle : t ≤ P.duration := le_of_lt htd
            simp only [elapsedAt, hnot0, hle, ↓reduceIte, P, hj] at he
            have hdiv : t * (1 / (A.card : ℝ)) = t / (A.card : ℝ) := by ring
            rwa [hdiv] at he
          have hδ'_gt : t / (A.card : ℝ) < δ' := (Finset.lt_inf'_iff hA').mpr hlt_all
          have hmul := mul_lt_mul_of_pos_left hδ'_gt hcard_pos
          have hsimp : (A.card : ℝ) * (t / (A.card : ℝ)) = t := mul_div_cancel₀ t hcard_ne
          have hd'_eq : d' = (A.card : ℝ) * δ' := by simp [d', hA_eq]
          linarith
        have hsnot0 : ¬ s < 0 := not_lt.mpr hs0
        have hsd : s < P.duration := lt_trans hst htd
        have hsd' : s < P'.duration := lt_trans hst htd'
        change rateAt (P :: roundRobinAux f rem1) s = rateAt (P' :: roundRobinAux f rem1') s
        simp only [rateAt, hsnot0, hsd, hsd', ↓reduceIte]
        exact hrate_eq
      · -- Case 2: d ≤ t. Show δ' = δ and d' = d.
        push Not at htd
        have hδ'_ge : δ ≤ δ' := by
          rw [Finset.le_inf'_iff hA']
          intro j hj'
          have hj : j ∈ A := hA_eq.symm ▸ hj'
          by_cases hc : completionTime (roundRobinAux (f + 1) rem) rem j ≤ t
          · rw [(hagree j).1 hc]; exact Finset.inf'_le rem hj
          · have he := (hagree j).2 (not_le.mp hc)
            have hle : elapsedAt (roundRobinAux (f + 1) rem) j d ≤
                elapsedAt (roundRobinAux (f + 1) rem) j t := elapsedAt_mono _ _ htd
            rw [hS_eq] at hle he
            have hleft : elapsedAt (P :: roundRobinAux f rem1) j d = δ := by
              have hnot0 : ¬ d ≤ 0 := not_le.mpr (mul_pos hcard_pos hδ)
              simp only [elapsedAt, hnot0, le_rfl, ↓reduceIte, P, hj]
              dsimp [d]; field_simp [hcard_ne]
            linarith
        obtain ⟨j₀, hj₀A, hj₀eq⟩ := Finset.exists_mem_eq_inf' hA rem
        have hj₀ct : completionTime (roundRobinAux (f + 1) rem) rem j₀ = d := by
          rw [completionTime_roundRobinAux (f + 1) hrem hfuel j₀]
          have hsum : ∑ i : Fin n, min (rem i) (rem j₀) = ∑ i ∈ A, δ := by
            rw [← Finset.sum_subset (Finset.subset_univ A)]
            · refine Finset.sum_congr rfl fun i hi => ?_
              rw [← hj₀eq]; exact min_eq_right (Finset.inf'_le rem hi)
            · intro i _ hi
              rw [mem_activeSet] at hi
              have hi0 : rem i = 0 := le_antisymm (not_lt.mp hi) (hrem i)
              rw [hi0, min_eq_left (hrem j₀)]
          rw [hsum, Finset.sum_const, nsmul_eq_mul]
        have hj₀_eq' : rem' j₀ = δ := by
          rw [(hagree j₀).1 (hj₀ct.le.trans htd), ← hj₀eq]
        have hδ'_le : δ' ≤ δ := by
          rw [← hj₀_eq']
          exact Finset.inf'_le rem' (hA_eq ▸ hj₀A)
        have hδ_eq : δ' = δ := le_antisymm hδ'_le hδ'_ge
        have hd_eq : d' = d := by simp [d, d', hA_eq, hδ_eq]
        have hsnot0 : ¬ s < 0 := not_lt.mpr hs0
        change rateAt (P :: roundRobinAux f rem1) s = rateAt (P' :: roundRobinAux f rem1') s
        by_cases hsd : s < d
        · have hsdP : s < P.duration := hsd
          have hsd' : s < P'.duration := by rw [show P'.duration = d' from rfl, hd_eq]; exact hsd
          simp only [rateAt, hsnot0, hsdP, hsd', ↓reduceIte]
          exact hrate_eq
        · have hsdP : ¬ s < P.duration := hsd
          have hsd' : ¬ s < P'.duration := by
            rw [show P'.duration = d' from rfl, hd_eq]; exact hsd
          simp only [rateAt, hsnot0, hsdP, hsd', ↓reduceIte]
          have hrem1 : ∀ j, 0 ≤ rem1 j := by
            intro j; dsimp [rem1]; split_ifs with hj
            · linarith [Finset.inf'_le rem hj]
            · exact le_rfl
          have hrem1' : ∀ j, 0 ≤ rem1' j := by
            intro j; dsimp [rem1']; split_ifs with hj
            · linarith [Finset.inf'_le rem' hj]
            · exact le_rfl
          have hfuel1 : (activeSet rem1).card ≤ f := by
            have hlt := activeSet_card_step_lt hA
            change (activeSet rem1).card < A.card at hlt; omega
          have hfuel1' : (activeSet rem1').card ≤ f := by
            have hlt := activeSet_card_step_lt hA'
            change (activeSet rem1').card < (activeSet rem').card at hlt; omega
          have hsubP : s - P.duration = s - d := rfl
          have hsub_eq : s - P'.duration = s - d := by
            change s - d' = s - d; rw [hd_eq]
          rw [hsubP, hsub_eq]
          apply ih rem1 rem1' hrem1 hrem1' hfuel1 hfuel1' (t - d) (by linarith) _ (s - d)
            (by linarith) (by linarith)
          intro j
          by_cases hj : j ∈ A
          · have hj' : j ∈ activeSet rem' := hA_eq ▸ hj
            have hPwork : totalWork [P] j = δ := by
              simp only [totalWork_cons, totalWork_nil, add_zero, P, hj, ↓reduceIte]
              dsimp [d]; field_simp [hcard_ne]
            have hrem_sub : (fun i => rem i - totalWork [P] i) = rem1 := by
              ext i
              by_cases hi : i ∈ A
              · simp only [totalWork_cons, totalWork_nil, add_zero, P, hi, ↓reduceIte, rem1]
                dsimp [d]; field_simp [hcard_ne]
              · simp only [totalWork_cons, totalWork_nil, add_zero, P, hi, ↓reduceIte, mul_zero,
                  sub_zero, rem1]
                rw [mem_activeSet] at hi
                exact le_antisymm (not_lt.mp hi) (hrem i)
            rcases (Finset.inf'_le rem hj).eq_or_lt with hjeq | hjgt
            · -- rem j = δ, so rem1 j = 0 and rem' j = rem j = δ, so rem1' j = 0
              have hjct : completionTime (roundRobinAux (f + 1) rem) rem j = d := by
                rw [completionTime_roundRobinAux (f + 1) hrem hfuel j]
                have hsum : ∑ i : Fin n, min (rem i) (rem j) = ∑ i ∈ A, δ := by
                  rw [← Finset.sum_subset (Finset.subset_univ A)]
                  · refine Finset.sum_congr rfl fun i hi => ?_
                    rw [← hjeq]; exact min_eq_right (Finset.inf'_le rem hi)
                  · intro i _ hi
                    rw [mem_activeSet] at hi
                    have hi0 : rem i = 0 := le_antisymm (not_lt.mp hi) (hrem i)
                    rw [hi0, min_eq_left (hrem j)]
                rw [hsum, Finset.sum_const, nsmul_eq_mul]
              have hrem'j : rem' j = δ := by
                rw [(hagree j).1 (hjct.le.trans htd), ← hjeq]
              have hr1 : rem1 j = 0 := by dsimp [rem1]; rw [if_pos hj]; linarith [hjeq]
              have hr1' : rem1' j = 0 := by simp [rem1', hj', hrem'j, hδ_eq]
              constructor
              · intro _; rw [hr1, hr1']
              · intro hlt
                have hc0 : completionTime (roundRobinAux f rem1) rem1 j ≤ 0 :=
                  completionTime_le_of_elapsedAt_ge _ _ _ le_rfl (by simp [hr1])
                linarith
            · -- rem j > δ
              have hcompAll : rem j ≤ totalWork ([P] ++ roundRobinAux f rem1) j := by
                rw [totalWork_append, hPwork, totalWork_roundRobinAux f hrem1 hfuel1 j]
                simp [rem1, hj]
              have hct_split : completionTime (roundRobinAux (f + 1) rem) rem j =
                  d + completionTime (roundRobinAux f rem1) rem1 j := by
                rw [hS_eq]
                have h := completionTime_append_of_gt [P] (roundRobinAux f rem1) rem j
                  (by rw [hPwork]; exact hjgt) hcompAll
                simp only [List.singleton_append, totalDuration_cons, totalDuration_nil,
                  add_zero, hrem_sub] at h
                exact h
              have hel_split : elapsedAt (roundRobinAux (f + 1) rem) j t =
                  δ + elapsedAt (roundRobinAux f rem1) j (t - d) := by
                rw [hS_eq]
                have h := elapsedAt_append_right [P] (roundRobinAux f rem1) j
                  (by simp [P]; exact htd)
                simp only [List.singleton_append, totalDuration_cons, totalDuration_nil,
                  add_zero, hPwork] at h
                exact h
              constructor
              · intro hc
                have heq := (hagree j).1 (by linarith)
                simp [rem1, rem1', hj, hj', heq, hδ_eq]
              · intro hlt
                have he := (hagree j).2 (by linarith)
                rw [hel_split] at he
                simp only [rem1', hj', ↓reduceIte, hδ_eq]
                linarith
          · have hj' : j ∉ activeSet rem' := fun h => hj (hA_eq.symm ▸ h)
            have hr1 : rem1 j = 0 := by simp [rem1, hj]
            have hr1' : rem1' j = 0 := by simp [rem1', hj']
            constructor
            · intro _; rw [hr1, hr1']
            · intro hlt
              have hc0 : completionTime (roundRobinAux f rem1) rem1 j ≤ 0 :=
                completionTime_le_of_elapsedAt_ge _ _ _ le_rfl (by simp [hr1])
              linarith
    · have hA' : ¬ (activeSet rem').Nonempty := by rwa [← hA_eq]
      simp [hA, hA']

lemma isCausalAt_roundRobinSchedule {n : ℕ} (y : Fin n → ℝ) :
    IsCausalAt y (fun p => roundRobinSchedule p) := by
  intro p p' hp hp' t ht hagree s hs0 hst j
  have h := causal_roundRobinAux n p p' (fun i => le_of_lt (hp i)) (fun i => le_of_lt (hp' i))
    (by calc (activeSet p).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n)
    (by calc (activeSet p').card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n)
    t ht hagree s hs0 hst
  exact congrFun h j

/-! ## Section 2: Generic Causal Plan Executor with Abort-to-Round-Robin -/

/-- A single nominal planned step before any mismatch occurs. -/
structure PlanStep (n : ℕ) where
  duration : ℝ
  duration_pos : 0 < duration
  rate : Fin n → ℝ
  rate_nonneg : ∀ j, 0 ≤ rate j
  rate_sum_le : ∑ j, rate j ≤ 1
  checkJob : Option (Fin n)

/-- Execute a nominal plan starting from accumulated work `w` on true sizes `p`,
    aborting immediately to Round-Robin upon any early completion or late `checkJob`. -/
def execPlan {n : ℕ} : List (PlanStep n) → (Fin n → ℝ) → (Fin n → ℝ) → Schedule n
  | [], w, p => roundRobinSchedule (fun j => max 0 (p j - w j))
  | step :: rest, w, p =>
    let A := Finset.univ.filter (fun j => 0 < step.rate j)
    if hbad : ∃ j ∈ A, p j ≤ w j then
      roundRobinSchedule (fun j => max 0 (p j - w j))
    else
      let t_step : ℝ :=
        if hA : A.Nonempty then
          min step.duration (A.inf' hA (fun j => (p j - w j) / step.rate j))
        else step.duration
      have ht_pos : 0 < t_step := by
        dsimp [t_step]
        split_ifs with hA
        · refine lt_min step.duration_pos ?_
          rw [Finset.lt_inf'_iff hA]
          intro j hj
          have hr : 0 < step.rate j := (Finset.mem_filter.mp hj).2
          have hpw : w j < p j := not_le.mp (fun h => hbad ⟨j, hj, h⟩)
          exact div_pos (by linarith) hr
        · exact step.duration_pos
      let P : Piece n := {
        duration := t_step
        duration_pos := ht_pos
        rate := step.rate
        rate_nonneg := step.rate_nonneg
        rate_sum_le := step.rate_sum_le
      }
      let w' : Fin n → ℝ := fun j => w j + t_step * step.rate j
      if (t_step < step.duration) ∨
         (∃ j ∈ A, w' j = p j ∧ some j ≠ step.checkJob) ∨
         (match step.checkJob with | none => False | some k => w' k < p k) then
        P :: roundRobinSchedule (fun j => max 0 (p j - w' j))
      else
        P :: execPlan rest w' p

/-- The pre-abort prefix of `execPlan` (pieces executed before switching to Round-Robin). -/
def execPlanPrefix {n : ℕ} : List (PlanStep n) → (Fin n → ℝ) → (Fin n → ℝ) → Schedule n
  | [], _, _ => []
  | step :: rest, w, p =>
    let A := Finset.univ.filter (fun j => 0 < step.rate j)
    if hbad : ∃ j ∈ A, p j ≤ w j then
      []
    else
      let t_step : ℝ :=
        if hA : A.Nonempty then
          min step.duration (A.inf' hA (fun j => (p j - w j) / step.rate j))
        else step.duration
      have ht_pos : 0 < t_step := by
        dsimp [t_step]
        split_ifs with hA
        · refine lt_min step.duration_pos ?_
          rw [Finset.lt_inf'_iff hA]
          intro j hj
          have hr : 0 < step.rate j := (Finset.mem_filter.mp hj).2
          have hpw : w j < p j := not_le.mp (fun h => hbad ⟨j, hj, h⟩)
          exact div_pos (by linarith) hr
        · exact step.duration_pos
      let P : Piece n := {
        duration := t_step
        duration_pos := ht_pos
        rate := step.rate
        rate_nonneg := step.rate_nonneg
        rate_sum_le := step.rate_sum_le
      }
      let w' : Fin n → ℝ := fun j => w j + t_step * step.rate j
      if (t_step < step.duration) ∨
         (∃ j ∈ A, w' j = p j ∧ some j ≠ step.checkJob) ∨
         (match step.checkJob with | none => False | some k => w' k < p k) then
        [P]
      else
        P :: execPlanPrefix rest w' p

lemma execPlan_eq_prefix_append_rr {n : ℕ} (steps : List (PlanStep n)) (w p : Fin n → ℝ) :
    execPlan steps w p =
      execPlanPrefix steps w p ++
        roundRobinSchedule (fun j => max 0 (p j - (w j + totalWork (execPlanPrefix steps w p) j))) := by
  induction steps generalizing w with
  | nil => simp [execPlan, execPlanPrefix]
  | cons step rest ih =>
    set A := Finset.univ.filter (fun j => 0 < step.rate j)
    by_cases hbad : ∃ j ∈ A, p j ≤ w j
    · rw [execPlan, execPlanPrefix]; dsimp only
      simp only [show (Finset.univ.filter fun j => 0 < step.rate j) = A from rfl,
        hbad, ↓reduceDIte, List.nil_append, totalWork_nil, add_zero]
    · set t_step : ℝ :=
        if hA : A.Nonempty then
          min step.duration (A.inf' hA (fun j => (p j - w j) / step.rate j))
        else step.duration
      set w' : Fin n → ℝ := fun j => w j + t_step * step.rate j
      set mis : Prop := (t_step < step.duration) ∨
        (∃ j ∈ A, w' j = p j ∧ some j ≠ step.checkJob) ∨
        (match step.checkJob with | none => False | some k => w' k < p k)
      rw [execPlan, execPlanPrefix]; dsimp only
      simp only [show (Finset.univ.filter fun j => 0 < step.rate j) = A from rfl, hbad, ↓reduceDIte]
      by_cases hm : mis
      · change (if mis then _ else _) = (if mis then _ else _) ++
          roundRobinSchedule (fun j => max 0 (p j - (w j + totalWork (if mis then _ else _) j)))
        simp only [hm, ↓reduceIte, List.singleton_append, totalWork_cons, totalWork_nil, add_zero]
      · change (if mis then _ else _) = (if mis then _ else _) ++
          roundRobinSchedule (fun j => max 0 (p j - (w j + totalWork (if mis then _ else _) j)))
        simp only [hm, ↓reduceIte, List.cons_append, totalWork_cons]
        congr 1
        rw [ih]
        congr 2
        ext j
        ring_nf

lemma totalWork_execPlanPrefix_le {n : ℕ} (steps : List (PlanStep n)) {w p : Fin n → ℝ}
    (hwp : ∀ j, w j ≤ p j) (j : Fin n) :
    w j + totalWork (execPlanPrefix steps w p) j ≤ p j := by
  induction steps generalizing w with
  | nil => simpa [execPlanPrefix] using hwp j
  | cons step rest ih =>
    set A := Finset.univ.filter (fun i => 0 < step.rate i)
    by_cases hbad : ∃ i ∈ A, p i ≤ w i
    · rw [execPlanPrefix]; dsimp only
      simp only [show (Finset.univ.filter fun i => 0 < step.rate i) = A from rfl,
        hbad, ↓reduceDIte, totalWork_nil, add_zero]
      exact hwp j
    · set t_step : ℝ :=
        if hA : A.Nonempty then
          min step.duration (A.inf' hA (fun i => (p i - w i) / step.rate i))
        else step.duration
      set w' : Fin n → ℝ := fun i => w i + t_step * step.rate i
      set mis : Prop := (t_step < step.duration) ∨
        (∃ i ∈ A, w' i = p i ∧ some i ≠ step.checkJob) ∨
        (match step.checkJob with | none => False | some k => w' k < p k)
      have hw' : ∀ i, w' i ≤ p i := by
        intro i; dsimp [w']
        by_cases hr : 0 < step.rate i
        · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr⟩
          have hA : A.Nonempty := ⟨i, hiA⟩
          have hle : t_step ≤ (p i - w i) / step.rate i := by
            dsimp [t_step]; simp only [hA, ↓reduceDIte]
            exact le_trans (min_le_right _ _) (Finset.inf'_le _ hiA)
          have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hr)
          rw [div_mul_cancel₀ _ (ne_of_gt hr)] at hmul
          linarith
        · have hr0 : step.rate i = 0 := le_antisymm (not_lt.mp hr) (step.rate_nonneg i)
          simp only [hr0, mul_zero, add_zero]
          exact hwp i
      rw [execPlanPrefix]; dsimp only
      simp only [show (Finset.univ.filter fun i => 0 < step.rate i) = A from rfl, hbad, ↓reduceDIte]
      by_cases hm : mis
      · change w j + totalWork (if mis then _ else _) j ≤ p j
        simp only [hm, ↓reduceIte, totalWork_cons, totalWork_nil, add_zero]
        exact hw' j
      · change w j + totalWork (if mis then _ else _) j ≤ p j
        simp only [hm, ↓reduceIte, totalWork_cons]
        have hih := ih hw'
        dsimp [w'] at hih
        linarith

lemma totalWork_execPlan {n : ℕ} (steps : List (PlanStep n)) {w p : Fin n → ℝ}
    (hwp : ∀ j, w j ≤ p j) (j : Fin n) :
    totalWork (execPlan steps w p) j = p j - w j := by
  rw [execPlan_eq_prefix_append_rr, totalWork_append,
    totalWork_roundRobinSchedule (fun i => le_max_left _ _)]
  have hle := totalWork_execPlanPrefix_le steps hwp j
  rw [max_eq_right (by linarith)]
  ring

lemma completesAll_execPlan {n : ℕ} (steps : List (PlanStep n)) {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) :
    CompletesAll (execPlan steps (fun _ => 0) p) p := fun j => by
  rw [totalWork_execPlan steps hp j, sub_zero]

/-- Upper bound on total completion time of `execPlan` via its pre-abort prefix and Round-Robin. -/
theorem totalCompletionTime_execPlan_le_prefix {n : ℕ} (steps : List (PlanStep n))
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j) :
    totalCompletionTime (execPlan steps (fun _ => 0) p) p ≤
      ∑ j : Fin n,
        (if totalWork (execPlanPrefix steps (fun _ => 0) p) j = p j then
          completionTime (execPlanPrefix steps (fun _ => 0) p) p j
         else
          totalDuration (execPlanPrefix steps (fun _ => 0) p)) +
      2 * optCost n p := by
  set S_pre := execPlanPrefix steps (fun _ => 0) p
  set rem : Fin n → ℝ := fun j => p j - totalWork S_pre j
  have hrem_nn : ∀ j, 0 ≤ rem j := fun j => by
    have h := totalWork_execPlanPrefix_le steps (fun i => le_of_lt (hp i)) j
    simp only [zero_add] at h; dsimp [rem]; linarith
  have hS_eq : execPlan steps (fun _ => 0) p = S_pre ++ roundRobinSchedule rem := by
    rw [execPlan_eq_prefix_append_rr]
    congr 2; ext j
    simp only [zero_add]
    exact max_eq_right (hrem_nn j)
  have hcomp : CompletesAll (S_pre ++ roundRobinSchedule rem) p := by
    rw [← hS_eq]; exact completesAll_execPlan steps (fun i => le_of_lt (hp i))
  have hct_le : ∀ j : Fin n, completionTime (S_pre ++ roundRobinSchedule rem) p j ≤
      (if totalWork S_pre j = p j then completionTime S_pre p j else totalDuration S_pre) +
        completionTime (roundRobinSchedule rem) rem j := by
    intro j
    rcases (hrem_nn j).eq_or_lt with heq | hgt
    · have hweq : totalWork S_pre j = p j := by dsimp [rem] at heq; linarith
      simp only [hweq, ↓reduceIte]
      rw [completionTime_append_of_le S_pre _ p j (hp j) (le_of_eq hweq.symm)]
      linarith [completionTime_nonneg (roundRobinSchedule rem) rem j]
    · have hne : totalWork S_pre j ≠ p j := by dsimp [rem] at hgt; linarith
      simp only [hne, ↓reduceIte]
      rw [completionTime_append_of_gt S_pre _ p j (by dsimp [rem] at hgt; linarith) (hcomp j)]
  calc totalCompletionTime (execPlan steps (fun _ => 0) p) p
      = ∑ j : Fin n, completionTime (S_pre ++ roundRobinSchedule rem) p j := by
        rw [hS_eq]; rfl
    _ ≤ ∑ j : Fin n, ((if totalWork S_pre j = p j then completionTime S_pre p j
          else totalDuration S_pre) + completionTime (roundRobinSchedule rem) rem j) :=
        Finset.sum_le_sum fun j _ => hct_le j
    _ = ∑ j : Fin n, (if totalWork S_pre j = p j then completionTime S_pre p j
          else totalDuration S_pre) + totalCompletionTime (roundRobinSchedule rem) rem := by
        rw [Finset.sum_add_distrib]; rfl
    _ ≤ ∑ j : Fin n, (if totalWork S_pre j = p j then completionTime S_pre p j
          else totalDuration S_pre) + 2 * optCost n rem := by
        linarith [totalCompletionTime_roundRobinSchedule_le hrem_nn]
    _ ≤ ∑ j : Fin n, (if totalWork S_pre j = p j then completionTime S_pre p j
          else totalDuration S_pre) + 2 * optCost n p := by
        have hmono : optCost n rem ≤ optCost n p := optCost_mono fun j => by
          dsimp [rem]; linarith [totalWork_nonneg S_pre j]
        linarith

theorem totalCompletionTime_execPlan_le_mul {n : ℕ} (steps : List (PlanStep n))
    {p : Fin n → ℝ} (hp : ∀ j, 0 < p j) :
    totalCompletionTime (execPlan steps (fun _ => 0) p) p ≤
      (n : ℝ) * totalDuration (execPlanPrefix steps (fun _ => 0) p) + 2 * optCost n p := by
  have h := totalCompletionTime_execPlan_le_prefix steps hp
  have hsum : ∑ j : Fin n,
      (if totalWork (execPlanPrefix steps (fun _ => 0) p) j = p j then
        completionTime (execPlanPrefix steps (fun _ => 0) p) p j
       else
        totalDuration (execPlanPrefix steps (fun _ => 0) p)) ≤
      (n : ℝ) * totalDuration (execPlanPrefix steps (fun _ => 0) p) := by
    calc _ ≤ ∑ _j : Fin n, totalDuration (execPlanPrefix steps (fun _ => 0) p) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with heq
          · exact completionTime_le_totalDuration _ _ _ (le_of_eq heq.symm)
          · exact le_rfl
      _ = (n : ℝ) * totalDuration (execPlanPrefix steps (fun _ => 0) p) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Causality of `execPlan` for any list of planned steps. -/
lemma causal_execPlan {n : ℕ} (steps : List (PlanStep n)) :
    ∀ (w p p' : Fin n → ℝ), (∀ j, w j ≤ p j) → (∀ j, w j ≤ p' j) →
      ∀ t : ℝ, 0 ≤ t →
        (∀ j, (completionTime (execPlan steps w p) (fun i => p i - w i) j ≤ t → p' j = p j) ∧
              (t < completionTime (execPlan steps w p) (fun i => p i - w i) j →
                w j + elapsedAt (execPlan steps w p) j t < p' j)) →
        ∀ s : ℝ, 0 ≤ s → s < t →
          rateAt (execPlan steps w p) s = rateAt (execPlan steps w p') s := by
  induction steps with
  | nil =>
    intro w p p' hwp hwp' t ht hagree s hs0 hst
    have hrem : (fun j => max 0 (p j - w j)) = (fun j => p j - w j) := by
      ext j; exact max_eq_right (by linarith [hwp j])
    have hrem' : (fun j => max 0 (p' j - w j)) = (fun j => p' j - w j) := by
      ext j; exact max_eq_right (by linarith [hwp' j])
    simp only [execPlan, hrem, hrem'] at hagree ⊢
    apply causal_roundRobinAux n (fun j => p j - w j) (fun j => p' j - w j)
      (fun j => by linarith [hwp j]) (fun j => by linarith [hwp' j])
      (by calc (activeSet _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := Fintype.card_fin n)
      (by calc (activeSet _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := Fintype.card_fin n)
      t ht _ s hs0 hst
    intro j
    constructor
    · intro hc; rw [(hagree j).1 hc]
    · intro hlt; have := (hagree j).2 hlt; dsimp [roundRobinSchedule] at this; linarith
  | cons step rest ih =>
    intro w p p' hwp hwp' t ht hagree s hs0 hst
    have ht_pos : 0 < t := lt_of_le_of_lt hs0 hst
    set A := Finset.univ.filter (fun j => 0 < step.rate j)
    have hbad_iff : (∃ j ∈ A, p j ≤ w j) ↔ (∃ j ∈ A, p' j ≤ w j) := by
      constructor
      · rintro ⟨j, hjA, hjle⟩
        have hj0 : p j - w j = 0 := by linarith [hwp j]
        have hc0 : completionTime (execPlan (step :: rest) w p) (fun i => p i - w i) j ≤ t := by
          calc completionTime (execPlan (step :: rest) w p) (fun i => p i - w i) j
              ≤ 0 := completionTime_le_of_elapsedAt_ge _ _ _ le_rfl (by simp [hj0])
            _ ≤ t := ht
        exact ⟨j, hjA, by rw [(hagree j).1 hc0]; exact hjle⟩
      · rintro ⟨j, hjA, hj'le⟩
        by_contra hnot
        push Not at hnot
        have hlt : w j < p j := hnot j hjA
        by_cases hc : completionTime (execPlan (step :: rest) w p) (fun i => p i - w i) j ≤ t
        · have heq := (hagree j).1 hc; linarith
        · have he := (hagree j).2 (not_le.mp hc)
          have hnn := elapsedAt_nonneg (execPlan (step :: rest) w p) j t
          linarith
    by_cases hbad : ∃ j ∈ A, p j ≤ w j
    · have hbad' : ∃ j ∈ A, p' j ≤ w j := hbad_iff.mp hbad
      have hrem : (fun j => max 0 (p j - w j)) = (fun j => p j - w j) := by
        ext j; exact max_eq_right (by linarith [hwp j])
      have hrem' : (fun j => max 0 (p' j - w j)) = (fun j => p' j - w j) := by
        ext j; exact max_eq_right (by linarith [hwp' j])
      have hS : execPlan (step :: rest) w p = roundRobinSchedule (fun j => p j - w j) := by
        rw [execPlan]; dsimp only
        simp only [show (Finset.univ.filter fun j => 0 < step.rate j) = A from rfl,
          hbad, ↓reduceDIte, hrem]
      have hS' : execPlan (step :: rest) w p' = roundRobinSchedule (fun j => p' j - w j) := by
        rw [execPlan]; dsimp only
        simp only [show (Finset.univ.filter fun j => 0 < step.rate j) = A from rfl,
          hbad', ↓reduceDIte, hrem']
      rw [hS, hS']
      rw [hS] at hagree
      apply causal_roundRobinAux n (fun j => p j - w j) (fun j => p' j - w j)
        (fun j => by linarith [hwp j]) (fun j => by linarith [hwp' j])
        (by calc (activeSet _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              _ = n := Fintype.card_fin n)
        (by calc (activeSet _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
              _ = n := Fintype.card_fin n)
        t ht _ s hs0 hst
      intro j
      exact ⟨fun hc => by rw [(hagree j).1 hc], fun hlt => by
        have := (hagree j).2 hlt; dsimp [roundRobinSchedule] at this; linarith⟩
    · have hbad' : ¬ ∃ j ∈ A, p' j ≤ w j := fun h => hbad (hbad_iff.mpr h)
      set t_step : ℝ :=
        if hA : A.Nonempty then
          min step.duration (A.inf' hA (fun j => (p j - w j) / step.rate j))
        else step.duration
      set t'_step : ℝ :=
        if hA : A.Nonempty then
          min step.duration (A.inf' hA (fun j => (p' j - w j) / step.rate j))
        else step.duration
      have ht_step_pos : 0 < t_step := by
        dsimp [t_step]; split_ifs with hA
        · refine lt_min step.duration_pos ((Finset.lt_inf'_iff hA).mpr fun j hj => ?_)
          exact div_pos (by linarith [not_le.mp (fun h => hbad ⟨j, hj, h⟩)]) (Finset.mem_filter.mp hj).2
        · exact step.duration_pos
      have ht'_step_pos : 0 < t'_step := by
        dsimp [t'_step]; split_ifs with hA
        · refine lt_min step.duration_pos ((Finset.lt_inf'_iff hA).mpr fun j hj => ?_)
          exact div_pos (by linarith [not_le.mp (fun h => hbad' ⟨j, hj, h⟩)]) (Finset.mem_filter.mp hj).2
        · exact step.duration_pos
      set P : Piece n := ⟨t_step, ht_step_pos, step.rate, step.rate_nonneg, step.rate_sum_le⟩
      set P' : Piece n := ⟨t'_step, ht'_step_pos, step.rate, step.rate_nonneg, step.rate_sum_le⟩
      set w1 : Fin n → ℝ := fun j => w j + t_step * step.rate j
      set w1' : Fin n → ℝ := fun j => w j + t'_step * step.rate j
      set mis : Prop := (t_step < step.duration) ∨
        (∃ j ∈ A, w1 j = p j ∧ some j ≠ step.checkJob) ∨
        (match step.checkJob with | none => False | some k => w1 k < p k)
      set mis' : Prop := (t'_step < step.duration) ∨
        (∃ j ∈ A, w1' j = p' j ∧ some j ≠ step.checkJob) ∨
        (match step.checkJob with | none => False | some k => w1' k < p' k)
      set tail : Schedule n := if mis then roundRobinSchedule (fun j => max 0 (p j - w1 j))
        else execPlan rest w1 p
      set tail' : Schedule n := if mis' then roundRobinSchedule (fun j => max 0 (p' j - w1' j))
        else execPlan rest w1' p'
      have hS : execPlan (step :: rest) w p = P :: tail := by
        rw [execPlan]; dsimp only
        simp only [show (Finset.univ.filter fun j => 0 < step.rate j) = A from rfl, hbad, ↓reduceDIte]
        by_cases hm : mis
        · change (if mis then _ else _) = P :: (if mis then _ else _)
          simp only [hm, ↓reduceIte]; rfl
        · change (if mis then _ else _) = P :: (if mis then _ else _)
          simp only [hm, ↓reduceIte]; rfl
      have hS' : execPlan (step :: rest) w p' = P' :: tail' := by
        rw [execPlan]; dsimp only
        simp only [show (Finset.univ.filter fun j => 0 < step.rate j) = A from rfl, hbad', ↓reduceDIte]
        by_cases hm' : mis'
        · change (if mis' then _ else _) = P' :: (if mis' then _ else _)
          simp only [hm', ↓reduceIte]; rfl
        · change (if mis' then _ else _) = P' :: (if mis' then _ else _)
          simp only [hm', ↓reduceIte]; rfl
      have hw1_le : ∀ j, w1 j ≤ p j := by
        intro j; dsimp [w1]
        by_cases hr : 0 < step.rate j
        · have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hr⟩
          have hA : A.Nonempty := ⟨j, hjA⟩
          have hle : t_step ≤ (p j - w j) / step.rate j := by
            dsimp [t_step]; simp only [hA, ↓reduceDIte]
            exact le_trans (min_le_right _ _) (Finset.inf'_le _ hjA)
          have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hr)
          rw [div_mul_cancel₀ _ (ne_of_gt hr)] at hmul; linarith
        · have hr0 : step.rate j = 0 := le_antisymm (not_lt.mp hr) (step.rate_nonneg j)
          rw [hr0, mul_zero, add_zero]; exact hwp j
      have hw1'_le : ∀ j, w1' j ≤ p' j := by
        intro j; dsimp [w1']
        by_cases hr : 0 < step.rate j
        · have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hr⟩
          have hA : A.Nonempty := ⟨j, hjA⟩
          have hle : t'_step ≤ (p' j - w j) / step.rate j := by
            dsimp [t'_step]; simp only [hA, ↓reduceDIte]
            exact le_trans (min_le_right _ _) (Finset.inf'_le _ hjA)
          have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hr)
          rw [div_mul_cancel₀ _ (ne_of_gt hr)] at hmul; linarith
        · have hr0 : step.rate j = 0 := le_antisymm (not_lt.mp hr) (step.rate_nonneg j)
          rw [hr0, mul_zero, add_zero]; exact hwp' j
      have hcomp_S : ∀ j, p j - w j ≤ totalWork (P :: tail) j := fun j => by
        rw [← hS, totalWork_execPlan (step :: rest) hwp j]
      by_cases htt : t ≤ t_step
      · -- Case 1: t ≤ t_step. Show t ≤ t'_step so s < t_step and s < t'_step.
        have htt' : t ≤ t'_step := by
          dsimp [t'_step]
          split_ifs with hA
          · refine le_min (le_trans htt (by dsimp [t_step]; simp [hA])) ?_
            rw [Finset.le_inf'_iff hA]
            intro j hjA
            have hr : 0 < step.rate j := (Finset.mem_filter.mp hjA).2
            rw [le_div_iff₀ hr]
            by_cases hc : completionTime (execPlan (step :: rest) w p) (fun i => p i - w i) j ≤ t
            · rw [(hagree j).1 hc]
              have hle : t * step.rate j ≤ t_step * step.rate j :=
                mul_le_mul_of_nonneg_right htt (le_of_lt hr)
              linarith [hw1_le j]
            · have he := (hagree j).2 (not_le.mp hc)
              rw [hS] at he
              have hnot0 : ¬ t ≤ 0 := not_le.mpr ht_pos
              simp only [elapsedAt, hnot0, htt, ↓reduceIte, P] at he
              linarith
          · exact le_trans htt (by dsimp [t_step]; simp [hA])
        rw [hS, hS']
        have hsnot0 : ¬ s < 0 := not_lt.mpr hs0
        have hsP : s < P.duration := lt_of_lt_of_le hst htt
        have hsP' : s < P'.duration := lt_of_lt_of_le hst htt'
        simp only [rateAt, hsnot0, hsP, hsP', ↓reduceIte, P, P']
      · -- Case 2: t_step < t. Show t'_step = t_step and mis ↔ mis'.
        push Not at htt
        -- For any j ∈ A: if w1 j = p j then p' j = p j; if w1 j < p j then w1 j < p' j.
        have hA_eq_p : ∀ j, w1 j = p j → p' j = p j := by
          intro j hjeq
          have hc : completionTime (execPlan (step :: rest) w p) (fun i => p i - w i) j ≤ t_step := by
            rw [hS]
            apply completionTime_le_of_elapsedAt_ge _ _ _ (le_of_lt ht_step_pos)
            have hnot0 : ¬ t_step ≤ 0 := not_le.mpr ht_step_pos
            simp only [elapsedAt, hnot0, le_rfl, ↓reduceIte, P]
            dsimp [w1] at hjeq; linarith
          exact (hagree j).1 (le_trans hc (le_of_lt htt))
        have hA_lt_p : ∀ j, w1 j < p j → w1 j < p' j := by
          intro j hjlt
          by_cases hc : completionTime (execPlan (step :: rest) w p) (fun i => p i - w i) j ≤ t
          · rw [(hagree j).1 hc]; exact hjlt
          · have he := (hagree j).2 (not_le.mp hc)
            have hmono := elapsedAt_mono (execPlan (step :: rest) w p) j (le_of_lt htt)
            rw [hS] at hmono he
            have hleft : elapsedAt (P :: tail) j t_step = t_step * step.rate j := by
              have hnot0 : ¬ t_step ≤ 0 := not_le.mpr ht_step_pos
              simp only [elapsedAt, hnot0, le_rfl, ↓reduceIte, P]
            dsimp [w1]; linarith
        have ht_eq : t'_step = t_step := by
          dsimp [t_step, t'_step]
          split_ifs with hA
          · apply le_antisymm
            · by_cases hlt : t_step < step.duration
              · -- Some j ∈ A attains t_step
                have hinf_lt : A.inf' hA (fun j => (p j - w j) / step.rate j) < step.duration := by
                  dsimp [t_step] at hlt; simp only [hA, ↓reduceDIte] at hlt
                  rcases min_lt_iff.mp hlt with h | h
                  · exact absurd h (lt_irrefl _)
                  · exact h
                obtain ⟨j₀, hj₀A, hj₀eq⟩ := Finset.exists_mem_eq_inf' hA (fun j => (p j - w j) / step.rate j)
                have ht_j0 : t_step = (p j₀ - w j₀) / step.rate j₀ := by
                  dsimp [t_step]; simp only [hA, ↓reduceDIte]
                  rw [min_eq_right (le_of_lt hinf_lt), hj₀eq]
                have hr0 : 0 < step.rate j₀ := (Finset.mem_filter.mp hj₀A).2
                have hw1_j0 : w1 j₀ = p j₀ := by
                  dsimp [w1]; rw [ht_j0, div_mul_cancel₀ _ (ne_of_gt hr0)]; ring
                have hp'_j0 : p' j₀ = p j₀ := hA_eq_p j₀ hw1_j0
                calc min step.duration (A.inf' hA (fun j => (p' j - w j) / step.rate j))
                    ≤ (p' j₀ - w j₀) / step.rate j₀ := le_trans (min_le_right _ _) (Finset.inf'_le _ hj₀A)
                  _ = t_step := by rw [hp'_j0, ← ht_j0]
                  _ = min step.duration (A.inf' hA (fun j => (p j - w j) / step.rate j)) := by
                      dsimp [t_step]; simp [hA]
              · have hts : t_step = step.duration := by
                  dsimp [t_step] at hlt ⊢; simp only [hA, ↓reduceDIte] at hlt ⊢
                  exact le_antisymm (min_le_left _ _) (not_lt.mp hlt)
                calc min step.duration (A.inf' hA (fun j => (p' j - w j) / step.rate j))
                    ≤ step.duration := min_le_left _ _
                  _ = t_step := hts.symm
                  _ = min step.duration (A.inf' hA (fun j => (p j - w j) / step.rate j)) := by
                      dsimp [t_step]; simp [hA]
            · refine le_min (min_le_left _ _) ?_
              rw [Finset.le_inf'_iff hA]
              intro j hjA
              have hr : 0 < step.rate j := (Finset.mem_filter.mp hjA).2
              rw [le_div_iff₀ hr]
              rcases (hw1_le j).eq_or_lt with heq | hlt
              · rw [hA_eq_p j heq]; dsimp [w1] at heq; dsimp [t_step] at heq; simp only [hA, ↓reduceDIte] at heq; linarith
              · have hlt' := hA_lt_p j hlt; dsimp [w1] at hlt'; dsimp [t_step] at hlt'; simp only [hA, ↓reduceDIte] at hlt'; linarith
          · rfl
        have hw1_eq : w1' = w1 := by ext j; simp [w1, w1', ht_eq]
        have hmis_iff : mis ↔ mis' := by
          dsimp [mis, mis']
          rw [ht_eq, hw1_eq]
          refine or_congr Iff.rfl (or_congr ?_ ?_)
          · constructor
            · rintro ⟨j, hjA, heq, hne⟩
              exact ⟨j, hjA, by rw [hA_eq_p j heq]; exact heq, hne⟩
            · rintro ⟨j, hjA, heq', hne⟩
              refine ⟨j, hjA, ?_, hne⟩
              rcases (hw1_le j).eq_or_lt with heq | hlt
              · exact heq
              · linarith [hA_lt_p j hlt]
          · cases hck : step.checkJob with
            | none => exact Iff.rfl
            | some k =>
              constructor
              · intro hlt; exact hA_lt_p k hlt
              · intro hlt'
                dsimp only at hlt' ⊢
                rcases (hw1_le k).eq_or_lt with heq | hlt
                · rw [hA_eq_p k heq] at hlt'; linarith
                · exact hlt
        rw [hS, hS']
        have hsnot0 : ¬ s < 0 := not_lt.mpr hs0
        by_cases hsp : s < t_step
        · have hspP : s < P.duration := hsp
          have hsp' : s < P'.duration := by change s < t'_step; rw [ht_eq]; exact hsp
          simp only [rateAt, hsnot0, hspP, hsp', ↓reduceIte, P, P']
        · have hspP : ¬ s < P.duration := hsp
          have hsp' : ¬ s < P'.duration := by change ¬ s < t'_step; rw [ht_eq]; exact hsp
          simp only [rateAt, hsnot0, hspP, hsp', ↓reduceIte]
          have hsubP : s - P.duration = s - t_step := rfl
          have hsub : s - P'.duration = s - t_step := by change s - t'_step = s - t_step; rw [ht_eq]
          rw [hsubP, hsub]
          -- Transfer hagree to tail at (t - t_step)
          have htail_agree : ∀ j,
              (completionTime tail (fun i => p i - w1 i) j ≤ t - t_step → p' j = p j) ∧
              (t - t_step < completionTime tail (fun i => p i - w1 i) j →
                w1 j + elapsedAt tail j (t - t_step) < p' j) := by
            intro j
            have hPwork : totalWork [P] j = t_step * step.rate j := by
              simp [totalWork_cons, P]
            have hsub_w : (fun i => (p i - w i) - totalWork [P] i) = (fun i => p i - w1 i) := by
              ext i; simp [totalWork_cons, P, w1]; ring
            rcases (hw1_le j).eq_or_lt with heq | hgt
            · have hp'j := hA_eq_p j heq
              constructor
              · intro _; exact hp'j
              · intro hlt
                have hc0 : completionTime tail (fun i => p i - w1 i) j ≤ 0 :=
                  completionTime_le_of_elapsedAt_ge _ _ _ le_rfl (by simp [heq])
                linarith
            · have hct_split : completionTime (execPlan (step :: rest) w p) (fun i => p i - w i) j =
                  t_step + completionTime tail (fun i => p i - w1 i) j := by
                rw [hS]
                have h := completionTime_append_of_gt [P] tail (fun i => p i - w i) j
                  (by rw [hPwork]; dsimp [w1] at hgt; linarith) (by simpa using hcomp_S j)
                simp only [List.singleton_append, totalDuration_cons, totalDuration_nil,
                  add_zero, hsub_w] at h
                exact h
              have hel_split : elapsedAt (execPlan (step :: rest) w p) j t =
                  t_step * step.rate j + elapsedAt tail j (t - t_step) := by
                rw [hS]
                have h := elapsedAt_append_right [P] tail j (by simp [P]; exact le_of_lt htt)
                simp only [List.singleton_append, totalDuration_cons, totalDuration_nil,
                  add_zero, hPwork] at h
                exact h
              constructor
              · intro hc; exact (hagree j).1 (by linarith)
              · intro hlt
                have he := (hagree j).2 (by linarith)
                rw [hel_split] at he; dsimp [w1]; linarith
          by_cases hm : mis
          · have hm' : mis' := hmis_iff.mp hm
            have hrem1 : (fun j => max 0 (p j - w1 j)) = (fun j => p j - w1 j) := by
              ext j; exact max_eq_right (by linarith [hw1_le j])
            have hrem1' : (fun j => max 0 (p' j - w1' j)) = (fun j => p' j - w1' j) := by
              ext j; exact max_eq_right (by linarith [hw1'_le j])
            have ht1 : tail = roundRobinSchedule (fun j => p j - w1 j) := by
              dsimp [tail]; simp only [hm, ↓reduceIte, hrem1]
            have ht1' : tail' = roundRobinSchedule (fun j => p' j - w1 j) := by
              dsimp [tail']; rw [if_pos hm', hrem1', hw1_eq]
            rw [ht1, ht1']
            rw [ht1] at htail_agree
            apply causal_roundRobinAux n (fun j => p j - w1 j) (fun j => p' j - w1 j)
              (fun j => by linarith [hw1_le j]) (fun j => by linarith [hw1_eq ▸ hw1'_le j])
              (by calc (activeSet _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
                    _ = n := Fintype.card_fin n)
              (by calc (activeSet _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
                    _ = n := Fintype.card_fin n)
              (t - t_step) (by linarith) _ (s - t_step) (by linarith) (by linarith)
            intro j
            exact ⟨fun hc => by rw [(htail_agree j).1 hc], fun hlt => by
              have := (htail_agree j).2 hlt; dsimp [roundRobinSchedule] at this; linarith⟩
          · have hm' : ¬ mis' := fun h => hm (hmis_iff.mpr h)
            have ht1 : tail = execPlan rest w1 p := by dsimp [tail]; simp [hm]
            have ht1' : tail' = execPlan rest w1 p' := by dsimp [tail']; simp [hm', hw1_eq]
            rw [ht1, ht1']
            rw [ht1] at htail_agree
            exact ih w1 p p' hw1_le (hw1_eq ▸ hw1'_le) (t - t_step) (by linarith)
              htail_agree (s - t_step) (by linarith) (by linarith)

lemma isCausalAt_execPlan {n : ℕ} (y : Fin n → ℝ) (steps : List (PlanStep n)) :
    IsCausalAt y (fun p => execPlan steps (fun _ => 0) p) := by
  intro p p' hp hp' t ht hagree s hs0 hst j
  have h := causal_execPlan steps (fun _ => 0) p p' (fun i => le_of_lt (hp i))
    (fun i => le_of_lt (hp' i)) t ht (by simpa using hagree) s hs0 hst
  exact congrFun h j

/-! ## Section 3: Dyadic Scale Geometry -/

/-- Prefix sum `P k = ∑_{j < k} y' j`. -/
def prefixSum {n : ℕ} (y' : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), y' j

@[simp] lemma prefixSum_zero {n : ℕ} (y' : Fin n → ℝ) : prefixSum y' 0 = 0 := by
  simp [prefixSum]

lemma prefixSum_succ {n : ℕ} (y' : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    prefixSum y' (k + 1) = prefixSum y' k + y' ⟨k, hk⟩ := by
  unfold prefixSum
  have hunion : Finset.univ.filter (fun j : Fin n => j.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin n => j.1 < k)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [hunion, Finset.sum_insert (by simp)]
  ring

lemma prefixSum_n {n : ℕ} (y' : Fin n → ℝ) : prefixSum y' n = ∑ j : Fin n, y' j := by
  unfold prefixSum
  have h : Finset.univ.filter (fun j : Fin n => j.1 < n) = Finset.univ := by
    ext j; simp [j.2]
  rw [h]

lemma prefixSum_strictMono {n : ℕ} {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j)
    {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk2 : k₂ ≤ n) :
    prefixSum y' k₁ < prefixSum y' k₂ := by
  induction k₂ with
  | zero => omega
  | succ m ih =>
    rw [prefixSum_succ y' (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h12) with hlt | heq
    · linarith [ih hlt (by omega), hy ⟨m, by omega⟩]
    · subst heq; linarith [hy ⟨k₁, by omega⟩]

lemma prefixSum_mono {n : ℕ} {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk2 : k₂ ≤ n) :
    prefixSum y' k₁ ≤ prefixSum y' k₂ := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (prefixSum_strictMono hy hlt hk2)

/-- Index `k(T) ∈ {0, ..., n - 1}` with `P k(T) < T ≤ P (k(T) + 1)` for `T ∈ (0, P n]`. -/
def kOf {n : ℕ} (y' : Fin n → ℝ) (T : ℝ) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => prefixSum y' (j.1 + 1) < T)).card

lemma kOf_lt_n {n : ℕ} {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) {T : ℝ}
    (hTn : T ≤ prefixSum y' n) (hn : 1 ≤ n) :
    kOf y' T < n := by
  unfold kOf
  have hnot : (⟨n - 1, by omega⟩ : Fin n) ∉
      Finset.univ.filter (fun j : Fin n => prefixSum y' (j.1 + 1) < T) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1]; exact hTn
  have hss : Finset.univ.filter (fun j : Fin n => prefixSum y' (j.1 + 1) < T) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun h => hnot (h.symm ▸ Finset.mem_univ _)⟩
  simpa using Finset.card_lt_card hss

lemma filter_kOf_eq {n : ℕ} {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) (T : ℝ) :
    Finset.univ.filter (fun j : Fin n => prefixSum y' (j.1 + 1) < T) =
      Finset.univ.filter (fun j : Fin n => j.1 < kOf y' T) := by
  set F := Finset.univ.filter (fun j : Fin n => prefixSum y' (j.1 + 1) < T)
  have hdown : ∀ j₁ j₂ : Fin n, j₁.1 < j₂.1 → j₂ ∈ F → j₁ ∈ F := by
    intro j₁ j₂ h12 hj₂
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hj₂ ⊢
    exact lt_trans (prefixSum_strictMono hy (by omega) (by omega)) hj₂
  -- Show F = {j | j.1 < F.card}
  have hle : ∀ j ∈ F, j.1 < F.card := by
    intro j hj
    have hsub : Finset.univ.filter (fun i : Fin n => i.1 ≤ j.1) ⊆ F := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi.eq_or_lt with heq | hlt
      · exact Fin.ext heq ▸ hj
      · exact hdown i j hlt hj
    have hcard : (Finset.univ.filter (fun i : Fin n => i.1 ≤ j.1)).card = j.1 + 1 := by
      have hbij : (Finset.univ.filter (fun i : Fin n => i.1 ≤ j.1)).card =
          (Finset.range (j.1 + 1)).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
      rw [hbij, Finset.card_range]
    have hle' := Finset.card_le_card hsub
    omega
  have hsub1 : F ⊆ Finset.univ.filter (fun j : Fin n => j.1 < F.card) := by
    intro j hj; simp [hle j hj]
  have hcard2 : (Finset.univ.filter (fun j : Fin n => j.1 < F.card)).card = F.card := by
    have hFc : F.card ≤ n := by
      calc F.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    have hbij : (Finset.univ.filter (fun j : Fin n => j.1 < F.card)).card =
        (Finset.range F.card).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
    rw [hbij, Finset.card_range]
  have hk : kOf y' T = F.card := rfl
  rw [hk]
  exact Finset.eq_of_subset_of_card_le hsub1 (by rw [hcard2])

lemma kOf_spec {n : ℕ} {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) {T : ℝ}
    (hT0 : 0 < T) (hTn : T ≤ prefixSum y' n) (hn : 1 ≤ n) :
    prefixSum y' (kOf y' T) < T ∧ T ≤ prefixSum y' (kOf y' T + 1) := by
  have hklt := kOf_lt_n hy hTn hn
  have hfeq := filter_kOf_eq hy T
  constructor
  · cases hk : kOf y' T with
    | zero => simpa using hT0
    | succ m =>
      have hmem : (⟨m, by omega⟩ : Fin n) ∈
          Finset.univ.filter (fun j : Fin n => j.1 < kOf y' T) := by
        simp [hk]
      rw [← hfeq, Finset.mem_filter] at hmem
      exact hmem.2
  · have hnot : (⟨kOf y' T, hklt⟩ : Fin n) ∉
        Finset.univ.filter (fun j : Fin n => j.1 < kOf y' T) := by simp
    rw [← hfeq, Finset.mem_filter] at hnot
    simpa using hnot

lemma kOf_eq_of_bounds {n : ℕ} {y' : Fin n → ℝ} (hy : ∀ j, 0 < y' j) {T : ℝ} {k : ℕ}
    (hk : k < n) (hlo : prefixSum y' k < T) (hhi : T ≤ prefixSum y' (k + 1)) :
    kOf y' T = k := by
  have hT0 : 0 < T := by
    calc (0 : ℝ) = prefixSum y' 0 := (prefixSum_zero y').symm
      _ ≤ prefixSum y' k := prefixSum_mono hy (Nat.zero_le k) (by omega)
      _ < T := hlo
  have hTn : T ≤ prefixSum y' n :=
    le_trans hhi (prefixSum_mono hy (by omega) le_rfl)
  obtain ⟨h1, h2⟩ := kOf_spec hy hT0 hTn (by omega)
  have hklt := kOf_lt_n hy hTn (by omega)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := prefixSum_mono hy (show kOf y' T + 1 ≤ k by omega) (by omega)
    linarith
  · have := prefixSum_mono hy (show k + 1 ≤ kOf y' T by omega) (by omega)
    linarith

/-- Remaining work `e(T) = T - P k(T)` on job `k(T)` at nominal progress `T`. -/
def eOf {n : ℕ} (y' : Fin n → ℝ) (T : ℝ) : ℝ :=
  T - prefixSum y' (kOf y' T)

/-- Tail job set `S(T) = {j : Fin n | k(T) + 1 ≤ j.1}`. -/
def SOf {n : ℕ} (y' : Fin n → ℝ) (T : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => kOf y' T + 1 ≤ j.1)

/-- Tail job count `m(T) = n - 1 - k(T)`. -/
def mOf {n : ℕ} (y' : Fin n → ℝ) (T : ℝ) : ℕ :=
  n - 1 - kOf y' T

lemma card_SOf {n : ℕ} (y' : Fin n → ℝ) (T : ℝ) :
    (SOf y' T).card = mOf y' T := by
  unfold SOf mOf
  have hbij : (Finset.univ.filter (fun j : Fin n => kOf y' T + 1 ≤ j.1)).card =
      (Finset.Ico (kOf y' T + 1) n).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Ico.mpr ⟨hj, j.2⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro m hm; rw [Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm.1, rfl⟩
  rw [hbij, Nat.card_Ico]
  omega

/-- Partial SPT cost `A(T) = optCost (k(T) + 1) (y'_0, ..., y'_{k(T)-1}, e(T))`. -/
def AOf {n : ℕ} (y' : Fin n → ℝ) (T : ℝ) : ℝ :=
  optCost (kOf y' T + 1) (fun i : Fin (kOf y' T + 1) =>
    if h : i.1 < kOf y' T ∧ i.1 < n then y' ⟨i.1, h.2⟩ else eOf y' T)

/-- Active dyadic scales `ℓ : ℤ` for parameter `R` and sorted predictions `y'`. -/
def activeScales {n : ℕ} (R : ℕ) (y' : Fin n → ℝ) : Finset ℤ :=
  if hn : 1 ≤ n then
    let lo : ℤ := ⌊Real.logb 2 (y' ⟨0, by omega⟩)⌋
    let hi : ℤ := ⌈Real.logb 2 (prefixSum y' n)⌉
    (Finset.Icc lo hi).filter (fun ℓ =>
      y' ⟨0, by omega⟩ < (2 : ℝ) ^ ℓ ∧
      (2 : ℝ) ^ ℓ ≤ prefixSum y' n ∧
      R ≤ mOf y' ((2 : ℝ) ^ ℓ) ∧
      (R : ℝ) * AOf y' ((2 : ℝ) ^ ℓ) ≤ (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * (2 : ℝ) ^ ℓ)
  else
    ∅

lemma mem_activeScales {n : ℕ} (hn : 1 ≤ n) (R : ℕ) {y' : Fin n → ℝ}
    (hy : ∀ j, 0 < y' j) {ℓ : ℤ} :
    ℓ ∈ activeScales R y' ↔
      y' ⟨0, by omega⟩ < (2 : ℝ) ^ ℓ ∧
      (2 : ℝ) ^ ℓ ≤ prefixSum y' n ∧
      R ≤ mOf y' ((2 : ℝ) ^ ℓ) ∧
      (R : ℝ) * AOf y' ((2 : ℝ) ^ ℓ) ≤ (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * (2 : ℝ) ^ ℓ := by
  unfold activeScales
  simp only [hn, ↓reduceDIte, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · have hlog : Real.logb 2 (y' ⟨0, by omega⟩) < (ℓ : ℝ) := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (hy ⟨0, by omega⟩)]
        simpa [Real.rpow_intCast] using h.1
      exact Int.floor_le_iff.mpr (by push_cast; linarith)
    · have hPn : 0 < prefixSum y' n := lt_of_lt_of_le (lt_trans (hy ⟨0, by omega⟩) h.1) h.2.1
      have hlog : (ℓ : ℝ) ≤ Real.logb 2 (prefixSum y' n) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hPn]
        simpa [Real.rpow_intCast] using h.2.1
      exact Int.le_ceil_iff.mpr (by push_cast; linarith)

/-- Probe target `τ_ℓ = 8 * 2^ℓ / (R * m_ℓ)` at scale `ℓ`. -/
def tau {n : ℕ} (R : ℕ) (y' : Fin n → ℝ) (ℓ : ℤ) : ℝ :=
  8 * (2 : ℝ) ^ ℓ / ((R : ℝ) * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ))

/-- Key quadratic inequality for `A(T)`: `T^2 ≤ 2 * y'_{k(T)} * A(T)`. -/
lemma sq_le_two_mul_y_mul_AOf {n : ℕ} (hn : 1 ≤ n) {y' : Fin n → ℝ}
    (hy : ∀ j, 0 < y' j) (hmono : Monotone y') {T : ℝ}
    (hT0 : 0 < T) (hTn : T ≤ prefixSum y' n) :
    T ^ 2 ≤ 2 * y' ⟨kOf y' T, kOf_lt_n hy hTn hn⟩ * AOf y' T := by
  set k := kOf y' T
  have hklt : k < n := kOf_lt_n hy hTn hn
  obtain ⟨hlo, hhi⟩ := kOf_spec hy hT0 hTn hn
  set x : Fin (k + 1) → ℝ := fun i =>
    if h : i.1 < k ∧ i.1 < n then y' ⟨i.1, h.2⟩ else eOf y' T
  have hx_nn : ∀ i, 0 ≤ x i := by
    intro i; dsimp [x]; split_ifs with h
    · exact le_of_lt (hy _)
    · dsimp [eOf]; linarith
  have hx_le : ∀ i, x i ≤ y' ⟨k, hklt⟩ := by
    intro i; dsimp [x]; split_ifs with h
    · exact hmono (Fin.le_iff_val_le_val.mpr (le_of_lt h.1))
    · dsimp [eOf]
      have hs := prefixSum_succ y' hklt
      linarith
  have hx_sum : ∑ i : Fin (k + 1), x i = T := by
    rw [Fin.sum_univ_castSucc]
    have hlast : x (Fin.last k) = eOf y' T := by simp [x]
    rw [hlast]
    have hpre : ∑ i : Fin k, x i.castSucc = prefixSum y' k := by
      unfold prefixSum
      refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro i _; simp [i.2]
      · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩
      · intro i _
        have hi : i.1 < k ∧ i.1 < n := ⟨i.2, by omega⟩
        simp [x, hi]
    rw [hpre]; dsimp [eOf]; ring
  have hmul : T ^ 2 ≤ y' ⟨k, hklt⟩ * ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), min (x i) (x j) := by
    have hsq : T ^ 2 = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x i * x j := by
      rw [sq, ← hx_sum, Finset.sum_mul_sum]
    rw [hsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases le_total (x i) (x j) with hij | hji
    · rw [min_eq_left hij]
      calc x i * x j ≤ x i * y' ⟨k, hklt⟩ := mul_le_mul_of_nonneg_left (hx_le j) (hx_nn i)
        _ = y' ⟨k, hklt⟩ * x i := mul_comm _ _
    · rw [min_eq_right hji]
      exact mul_le_mul_of_nonneg_right (hx_le i) (hx_nn j)
  have h2A : ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), min (x i) (x j) ≤ 2 * AOf y' T :=
    sum_min_le_two_optCost hx_nn
  have hyk : 0 < y' ⟨k, hklt⟩ := hy _
  nlinarith

/-- At any active scale `ℓ`, `R * 2^ℓ ≤ 2 * m_ℓ * y'_{k_ℓ}`. -/
lemma activeScale_R_mul_two_pow_le {n : ℕ} (hn : 1 ≤ n) {R : ℕ} {y' : Fin n → ℝ}
    (hy : ∀ j, 0 < y' j) (hmono : Monotone y') {ℓ : ℤ} (hℓ : ℓ ∈ activeScales R y') :
    (R : ℝ) * (2 : ℝ) ^ ℓ ≤
      2 * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) *
        y' ⟨kOf y' ((2 : ℝ) ^ ℓ), kOf_lt_n hy ((mem_activeScales hn R hy).mp hℓ).2.1 hn⟩ := by
  have hmem := (mem_activeScales hn R hy).mp hℓ
  have hT0 : 0 < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) ℓ
  have hsq := sq_le_two_mul_y_mul_AOf hn hy hmono hT0 hmem.2.1
  have hact := hmem.2.2.2
  have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hyk : 0 < y' ⟨kOf y' ((2 : ℝ) ^ ℓ), kOf_lt_n hy hmem.2.1 hn⟩ := hy _
  have h1 : (R : ℝ) * ((2 : ℝ) ^ ℓ) ^ 2 ≤
      2 * y' ⟨kOf y' ((2 : ℝ) ^ ℓ), kOf_lt_n hy hmem.2.1 hn⟩ *
        ((mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * (2 : ℝ) ^ ℓ) := by
    calc (R : ℝ) * ((2 : ℝ) ^ ℓ) ^ 2
        ≤ (R : ℝ) * (2 * y' ⟨kOf y' ((2 : ℝ) ^ ℓ), kOf_lt_n hy hmem.2.1 hn⟩ *
            AOf y' ((2 : ℝ) ^ ℓ)) := mul_le_mul_of_nonneg_left hsq hRnn
      _ = 2 * y' ⟨kOf y' ((2 : ℝ) ^ ℓ), kOf_lt_n hy hmem.2.1 hn⟩ *
            ((R : ℝ) * AOf y' ((2 : ℝ) ^ ℓ)) := by ring
      _ ≤ 2 * y' ⟨kOf y' ((2 : ℝ) ^ ℓ), kOf_lt_n hy hmem.2.1 hn⟩ *
            ((mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * (2 : ℝ) ^ ℓ) :=
          mul_le_mul_of_nonneg_left hact (by linarith)
  nlinarith

/-- At any active scale `ℓ` (with `R ≥ 16`), `τ_ℓ ≤ (16 / R^2) * y'_j < y'_j` for all `j ∈ S_ℓ`
    and also for `j = k_ℓ`. -/
lemma tau_le_mul_y' {n : ℕ} (hn : 1 ≤ n) {R : ℕ} (hR : 16 ≤ R) {y' : Fin n → ℝ}
    (hy : ∀ j, 0 < y' j) (hmono : Monotone y') {ℓ : ℤ} (hℓ : ℓ ∈ activeScales R y')
    {j : Fin n} (hj : kOf y' ((2 : ℝ) ^ ℓ) ≤ j.1) :
    tau R y' ℓ ≤ (16 / (R : ℝ) ^ 2) * y' j := by
  have hmem := (mem_activeScales hn R hy).mp hℓ
  have hkey := activeScale_R_mul_two_pow_le hn hy hmono hℓ
  have hm_ge : (R : ℝ) ≤ (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) := by exact_mod_cast hmem.2.2.1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) := lt_of_lt_of_le hR_pos hm_ge
  have hy_le : y' ⟨kOf y' ((2 : ℝ) ^ ℓ), kOf_lt_n hy hmem.2.1 hn⟩ ≤ y' j :=
    hmono (Fin.le_iff_val_le_val.mpr hj)
  unfold tau
  rw [div_le_iff₀ (mul_pos hR_pos hm_pos)]
  have h1 : (R : ℝ) * (2 : ℝ) ^ ℓ ≤ 2 * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * y' j := by
    calc (R : ℝ) * (2 : ℝ) ^ ℓ
        ≤ 2 * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) *
            y' ⟨kOf y' ((2 : ℝ) ^ ℓ), kOf_lt_n hy hmem.2.1 hn⟩ := hkey
      _ ≤ 2 * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * y' j :=
          mul_le_mul_of_nonneg_left hy_le (by positivity)
  have hR_ne : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
  have hgoal : 16 / (R : ℝ) ^ 2 * y' j * ((R : ℝ) * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ)) =
      (16 / (R : ℝ)) * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * y' j := by
    field_simp [hR_ne]
  rw [hgoal]
  have h2 : 8 * (2 : ℝ) ^ ℓ = (8 / (R : ℝ)) * ((R : ℝ) * (2 : ℝ) ^ ℓ) := by
    field_simp [hR_ne]
  rw [h2]
  calc (8 / (R : ℝ)) * ((R : ℝ) * (2 : ℝ) ^ ℓ)
      ≤ (8 / (R : ℝ)) * (2 * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * y' j) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (16 / (R : ℝ)) * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * y' j := by ring

lemma tau_lt_y' {n : ℕ} (hn : 1 ≤ n) {R : ℕ} (hR : 16 ≤ R) {y' : Fin n → ℝ}
    (hy : ∀ j, 0 < y' j) (hmono : Monotone y') {ℓ : ℤ} (hℓ : ℓ ∈ activeScales R y')
    {j : Fin n} (hj : kOf y' ((2 : ℝ) ^ ℓ) ≤ j.1) :
    tau R y' ℓ < y' j := by
  have h1 := tau_le_mul_y' hn hR hy hmono hℓ hj
  have hR_real : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hcoef : 16 / (R : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hyj : 0 < y' j := hy j
  nlinarith

/-- At any active scale `ℓ`, `R^2 * 2^ℓ ≤ 4 * optCost n y'`. -/
lemma activeScale_two_pow_le_optCost {n : ℕ} (hn : 1 ≤ n) {R : ℕ} {y' : Fin n → ℝ}
    (hy : ∀ j, 0 < y' j) (hmono : Monotone y') {ℓ : ℤ} (hℓ : ℓ ∈ activeScales R y') :
    (R : ℝ) ^ 2 * (2 : ℝ) ^ ℓ ≤ 4 * optCost n y' := by
  have hmem := (mem_activeScales hn R hy).mp hℓ
  have hkey := activeScale_R_mul_two_pow_le hn hy hmono hℓ
  set k := kOf y' ((2 : ℝ) ^ ℓ)
  have hklt : k < n := kOf_lt_n hy hmem.2.1 hn
  set S := SOf y' ((2 : ℝ) ^ ℓ)
  have hpack := packing_lower_bound_sq (fun j => le_of_lt (hy j)) S
    (le_of_lt (hy ⟨k, hklt⟩)) (fun j hj => by
      simp only [S, SOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hmono (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))
  rw [card_SOf] at hpack
  have hm_ge : (R : ℝ) ≤ (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) := by exact_mod_cast hmem.2.2.1
  have hT0 : 0 < (2 : ℝ) ^ ℓ := zpow_pos (by norm_num) ℓ
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  calc (R : ℝ) ^ 2 * (2 : ℝ) ^ ℓ
      = (R : ℝ) * ((R : ℝ) * (2 : ℝ) ^ ℓ) := by ring
    _ ≤ (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * ((R : ℝ) * (2 : ℝ) ^ ℓ) :=
        mul_le_mul_of_nonneg_right hm_ge (mul_nonneg hR_nn (le_of_lt hT0))
    _ ≤ (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * (2 * (mOf y' ((2 : ℝ) ^ ℓ) : ℝ) * y' ⟨k, hklt⟩) :=
        mul_le_mul_of_nonneg_left hkey (Nat.cast_nonneg _)
    _ = 4 * ((mOf y' ((2 : ℝ) ^ ℓ) : ℝ) ^ 2 / 2 * y' ⟨k, hklt⟩) := by ring
    _ ≤ 4 * optCost n y' := by linarith

/-! ## Section 4: Two-Regime Dyadic Random-Probing Algorithm -/

/-- Uniform sample space `Ω_R n y` for the two-regime dyadic random-probing scheduler. -/
def DyadicOmega (R : ℕ) (n : ℕ) (y : Fin n → ℝ) : Type :=
  if n ≤ 1 then
    PUnit
  else
    let y' := y ∘ Tuple.sort y
    (Fin (n - 1) × Fin (n - 1)) ×
      ((ℓ : activeScales R y') →
        {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
        {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})

instance instFintypeDyadicOmega (R : ℕ) (n : ℕ) (y : Fin n → ℝ) :
    Fintype (DyadicOmega R n y) := by
  unfold DyadicOmega
  split_ifs
  · infer_instance
  · infer_instance

lemma nonempty_dyadicOmega (R : ℕ) (hR : 16 ≤ R) (n : ℕ) (y : Fin n → ℝ) :
    Nonempty (DyadicOmega R n y) := by
  unfold DyadicOmega
  split_ifs with hn
  · exact ⟨PUnit.unit⟩
  · have hnm1 : 0 < n - 1 := by omega
    have hS : ∀ ℓ : activeScales R (y ∘ Tuple.sort y),
        Nonempty {j : Fin n // j ∈ SOf (y ∘ Tuple.sort y) ((2 : ℝ) ^ (ℓ : ℤ))} := by
      intro ℓ
      have hℓ := ℓ.2
      unfold activeScales at hℓ
      have hn1 : 1 ≤ n := by omega
      simp only [hn1, ↓reduceDIte, Finset.mem_filter] at hℓ
      have hcard : 1 ≤ (SOf (y ∘ Tuple.sort y) ((2 : ℝ) ^ (ℓ : ℤ))).card := by
        rw [card_SOf]; omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (SOf (y ∘ Tuple.sort y) ((2 : ℝ) ^ (ℓ : ℤ))).card)
      exact ⟨⟨j, hj⟩⟩
    exact ⟨((⟨0, hnm1⟩, ⟨0, hnm1⟩), fun ℓ => (Classical.choice (hS ℓ), Classical.choice (hS ℓ)))⟩

/-- Single-job unit-rate planned step. -/
def unitJobStep {n : ℕ} (j : Fin n) (d : ℝ) (hd : 0 < d) (chk : Option (Fin n)) : PlanStep n where
  duration := d
  duration_pos := hd
  rate := fun i => if i = j then 1 else 0
  rate_nonneg := fun i => by split_ifs <;> norm_num
  rate_sum_le := by simp
  checkJob := chk

/-- Top up job `v` to target `target` at rate `1` if `w v < target`. -/
def topUpStep {n : ℕ} (v : Fin n) (target : ℝ) (w : Fin n → ℝ) :
    List (PlanStep n) × (Fin n → ℝ) :=
  if h : w v < target then
    ([unitJobStep v (target - w v) (by linarith) none],
     fun j => if j = v then target else w j)
  else
    ([], w)

/-- Process a list of active scales `ℓs` (with `P k < 2^ℓ < P (k + 1)`) during job `k`'s phase. -/
def buildInteriorScales {n : ℕ} (R : ℕ) (y' : Fin n → ℝ)
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})
    (k : Fin n) :
    List {ℓ : ℤ // ℓ ∈ activeScales R y'} → (Fin n → ℝ) →
      List (PlanStep n) × (Fin n → ℝ)
  | [], w => ([], w)
  | ℓ :: rest, w =>
    let e_target := (2 : ℝ) ^ (ℓ : ℤ) - prefixSum y' k.1
    let (s0, w0) := topUpStep k e_target w
    let τ := tau R y' ℓ.1
    let (s1, w1) := topUpStep (probes ℓ).1.1 τ w0
    let (s2, w2) := topUpStep (probes ℓ).2.1 τ w1
    let (srest, wfinal) := buildInteriorScales R y' probes k rest w2
    (s0 ++ s1 ++ s2 ++ srest, wfinal)

/-- Process a list of boundary active scales `ℓs` (with `2^ℓ = P (k + 1)`) right after job `k`. -/
def buildBoundaryScales {n : ℕ} (R : ℕ) (y' : Fin n → ℝ)
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))}) :
    List {ℓ : ℤ // ℓ ∈ activeScales R y'} → (Fin n → ℝ) →
      List (PlanStep n) × (Fin n → ℝ)
  | [], w => ([], w)
  | ℓ :: rest, w =>
    let τ := tau R y' ℓ.1
    let (s1, w1) := topUpStep (probes ℓ).1.1 τ w
    let (s2, w2) := topUpStep (probes ℓ).2.1 τ w1
    let (srest, wfinal) := buildBoundaryScales R y' probes rest w2
    (s1 ++ s2 ++ srest, wfinal)

/-- Sorted list of active scales satisfying a decidable predicate `P : ℤ → Prop`. -/
def sortedScalesWhere {n : ℕ} (R : ℕ) (y' : Fin n → ℝ) (P : ℤ → Prop) [DecidablePred P] :
    List {ℓ : ℤ // ℓ ∈ activeScales R y'} :=
  let L := ((activeScales R y').filter P).sort (· ≤ ·)
  L.attach.map (fun x => ⟨x.1, (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp x.2)).1⟩)

/-- Regime 1 step for `n ≥ 2` and `y' > 0`. -/
def regime1Step {n : ℕ} (hn : 2 ≤ n) (R : ℕ) (hR : 16 ≤ R) (y' : Fin n → ℝ)
    (hy0 : 0 < y' ⟨0, by omega⟩) (u₁ u₂ : Fin (n - 1)) :
    PlanStep n × (Fin n → ℝ) :=
  if hsmall : n - 1 < R then
    let step := unitJobStep ⟨0, by omega⟩ (y' ⟨0, by omega⟩) hy0 (some ⟨0, by omega⟩)
    let w1 : Fin n → ℝ := fun j => if j.1 = 0 then y' ⟨0, by omega⟩ else 0
    (step, w1)
  else
    let α₀ : ℝ := 1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))
    have hα_pos : 0 < α₀ := by
      have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
      have hnpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        have : 1 ≤ n - 1 := by omega
        exact_mod_cast (by omega : 0 < n - 1)
      exact div_pos one_pos (mul_pos hRpos hnpos)
    have h2α_lt : 2 * α₀ < 1 := by
      have hR16 : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hn16 : (16 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        have : 16 ≤ n - 1 := by omega
        exact_mod_cast this
      have hprod : (256 : ℝ) ≤ (R : ℝ) * ((n - 1 : ℕ) : ℝ) := by nlinarith
      dsimp [α₀]
      rw [mul_one_div, div_lt_one (by linarith)]
      linarith
    let j₁ : Fin n := ⟨u₁.1 + 1, by omega⟩
    let j₂ : Fin n := ⟨u₂.1 + 1, by omega⟩
    let r : Fin n → ℝ := fun j =>
      (if j.1 = 0 then 1 - 2 * α₀ else 0) +
      (if j = j₁ then α₀ else 0) +
      (if j = j₂ then α₀ else 0)
    have hr_nn : ∀ j, 0 ≤ r j := fun j => by
      dsimp [r]; split_ifs <;> linarith
    have hr_sum : ∑ j : Fin n, r j ≤ 1 := by
      dsimp [r]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h0 : ∑ j : Fin n, (if j.1 = 0 then 1 - 2 * α₀ else 0) = 1 - 2 * α₀ := by
        have : (fun j : Fin n => if j.1 = 0 then 1 - 2 * α₀ else 0) =
            (fun j : Fin n => if j = ⟨0, by omega⟩ then 1 - 2 * α₀ else 0) := by
          ext j; simp [Fin.ext_iff]
        rw [this, Finset.sum_ite_eq']; simp
      have h1 : ∑ j : Fin n, (if j = j₁ then α₀ else 0) = α₀ := by
        rw [Finset.sum_ite_eq']; simp
      have h2 : ∑ j : Fin n, (if j = j₂ then α₀ else 0) = α₀ := by
        rw [Finset.sum_ite_eq']; simp
      linarith
    let d₀ : ℝ := y' ⟨0, by omega⟩ / (1 - 2 * α₀)
    have hd₀ : 0 < d₀ := div_pos hy0 (by linarith)
    let step : PlanStep n := {
      duration := d₀
      duration_pos := hd₀
      rate := r
      rate_nonneg := hr_nn
      rate_sum_le := hr_sum
      checkJob := some ⟨0, by omega⟩
    }
    (step, fun j => d₀ * r j)

/-- Build Regime 2 steps for jobs `k, k + 1, ..., n - 1` (with `1 ≤ k`). -/
def buildRegime2From {n : ℕ} (R : ℕ) (y' : Fin n → ℝ)
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))}) :
    (k : ℕ) → (w : Fin n → ℝ) → List (PlanStep n) × (Fin n → ℝ)
  | k, w =>
    if hk : k < n then
      let jk : Fin n := ⟨k, hk⟩
      let interior := sortedScalesWhere R y' (fun ℓ =>
        prefixSum y' k < (2 : ℝ) ^ ℓ ∧ (2 : ℝ) ^ ℓ < prefixSum y' (k + 1))
      let (s_int, w_int) := buildInteriorScales R y' probes jk interior w
      let (s_fin, w_fin) :=
        if hrem : w_int jk < y' jk then
          ([unitJobStep jk (y' jk - w_int jk) (by linarith) (some jk)],
           fun j => if j = jk then y' jk else w_int j)
        else
          ([], w_int)
      let boundary := sortedScalesWhere R y' (fun ℓ => (2 : ℝ) ^ ℓ = prefixSum y' (k + 1))
      let (s_bnd, w_bnd) := buildBoundaryScales R y' probes boundary w_fin
      let (s_rest, w_final) := buildRegime2From R y' probes (k + 1) w_bnd
      (s_int ++ s_fin ++ s_bnd ++ s_rest, w_final)
    else
      ([], w)
termination_by k _ => n - k

/-- Full nominal plan (in sorted coordinates) for `n ≥ 2` and `y' > 0`. -/
def dyadicPlan {n : ℕ} (hn : 2 ≤ n) (R : ℕ) (hR : 16 ≤ R) (y' : Fin n → ℝ)
    (hy0 : 0 < y' ⟨0, by omega⟩)
    (u₁ u₂ : Fin (n - 1))
    (probes : (ℓ : activeScales R y') →
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
      {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))}) :
    List (PlanStep n) :=
  let (step1, w1) := regime1Step hn R hR y' hy0 u₁ u₂
  let (steps2, _) := buildRegime2From R y' probes 1 w1
  step1 :: steps2

/-- Execution of the two-regime dyadic random-probing scheduler on `(n, y, ω, p)`. -/
def dyadicRun (R : ℕ) (hR : 16 ≤ R) (n : ℕ) (y : Fin n → ℝ) (ω : DyadicOmega R n y)
    (p : Fin n → ℝ) : Schedule n :=
  if hn : n ≤ 1 then
    roundRobinSchedule p
  else
    let σ := Tuple.sort y
    let y' := y ∘ σ
    if hy0 : 0 < y' ⟨0, by omega⟩ then
      have hω : DyadicOmega R n y =
          ((Fin (n - 1) × Fin (n - 1)) ×
            ((ℓ : activeScales R y') →
              {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))} ×
              {j : Fin n // j ∈ SOf y' ((2 : ℝ) ^ (ℓ : ℤ))})) := by
        unfold DyadicOmega; simp [hn, y', σ]
      let ω' := cast hω ω
      let steps := dyadicPlan (by omega) R hR y' hy0 ω'.1.1 ω'.1.2 ω'.2
      reindexSchedule σ (execPlan steps (fun _ => 0) (p ∘ σ))
    else
      roundRobinSchedule p

/-- The Two-Regime Dyadic Random-Probing Causal Randomized Scheduler for parameter `R ≥ 16`. -/
def dyadicProbeScheduler (R : ℕ) (hR : 16 ≤ R) : CausalRandomizedScheduler where
  Ω := DyadicOmega R
  fintypeΩ := instFintypeDyadicOmega R
  nonemptyΩ := nonempty_dyadicOmega R hR
  run := dyadicRun R hR
  completes := by
    intro n y ω p hy hp
    dsimp only [dyadicRun]
    split_ifs with hn hy0
    · exact completesAll_roundRobinSchedule (fun j => le_of_lt (hp j))
    · exact completesAll_reindex (Tuple.sort y) _ p
        (completesAll_execPlan _ (fun j => le_of_lt (hp _)))
    · exact completesAll_roundRobinSchedule (fun j => le_of_lt (hp j))
  causal := by
    intro n y ω hy
    by_cases hn : n ≤ 1
    · have hfn : dyadicRun R hR n y ω = roundRobinSchedule := by
        funext p; dsimp only [dyadicRun]; simp only [hn, ↓reduceDIte]
      rw [hfn]
      exact isCausalAt_roundRobinSchedule y
    · by_cases hy0 : 0 < (y ∘ Tuple.sort y) ⟨0, by omega⟩
      · have hω : DyadicOmega R n y =
            ((Fin (n - 1) × Fin (n - 1)) ×
              ((ℓ : activeScales R (y ∘ Tuple.sort y)) →
                {j : Fin n // j ∈ SOf (y ∘ Tuple.sort y) ((2 : ℝ) ^ (ℓ : ℤ))} ×
                {j : Fin n // j ∈ SOf (y ∘ Tuple.sort y) ((2 : ℝ) ^ (ℓ : ℤ))})) := by
          unfold DyadicOmega; simp [hn]
        let ω' := cast hω ω
        let steps := dyadicPlan (by omega) R hR (y ∘ Tuple.sort y) hy0 ω'.1.1 ω'.1.2 ω'.2
        have hfn : dyadicRun R hR n y ω = fun p =>
            reindexSchedule (Tuple.sort y) (execPlan steps (fun _ => 0) (p ∘ Tuple.sort y)) := by
          funext p; dsimp only [dyadicRun]; simp only [hn, hy0, ↓reduceDIte]; rfl
        rw [hfn]
        exact isCausalAt_reindex (Tuple.sort y) y _ (isCausalAt_execPlan _ _)
      · have hfn : dyadicRun R hR n y ω = roundRobinSchedule := by
          funext p; dsimp only [dyadicRun]; simp only [hn, hy0, ↓reduceDIte]
        rw [hfn]
        exact isCausalAt_roundRobinSchedule y

/-! ## Section 5: Nominal Plan Properties (for Consistency & Robustness) -/

lemma topUpStep_rate_sum {n : ℕ} (v : Fin n) (target : ℝ) (w : Fin n → ℝ) :
    ∀ s ∈ (topUpStep v target w).1, ∑ j : Fin n, s.rate j = 1 := by
  intro s hs
  unfold topUpStep at hs
  split_ifs at hs
  · simp only [List.mem_singleton] at hs
    subst hs; simp [unitJobStep]
  · simp at hs

lemma topUpStep_work_eq {n : ℕ} (v : Fin n) (target : ℝ) (w : Fin n → ℝ) (j : Fin n) :
    (topUpStep v target w).2 j =
      w j + ((topUpStep v target w).1.map (fun s => s.duration * s.rate j)).sum := by
  unfold topUpStep
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, unitJobStep]
    by_cases hj : j = v
    · subst hj; simp
    · simp [hj]
  · simp

lemma topUpStep_duration_le {n : ℕ} (v : Fin n) (target : ℝ) (w : Fin n → ℝ)
    (hw : 0 ≤ w v) :
    ((topUpStep v target w).1.map (fun s => s.duration)).sum ≤ max 0 target := by
  unfold topUpStep
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, unitJobStep]
    have : target ≤ max 0 target := le_max_right _ _
    linarith
  · simp

lemma unitJobStep_rate_sum {n : ℕ} (j : Fin n) (d : ℝ) (hd : 0 < d) (chk : Option (Fin n)) :
    ∑ i : Fin n, (unitJobStep j d hd chk).rate i = 1 := by
  simp [unitJobStep]

/-- Every step in `regime1Step` has rate sum `1`. -/
lemma regime1Step_rate_sum {n : ℕ} (hn : 2 ≤ n) (R : ℕ) (hR : 16 ≤ R) (y' : Fin n → ℝ)
    (hy0 : 0 < y' ⟨0, by omega⟩) (u₁ u₂ : Fin (n - 1)) :
    ∑ j : Fin n, (regime1Step hn R hR y' hy0 u₁ u₂).1.rate j = 1 := by
  unfold regime1Step
  split_ifs with hsmall
  · simp [unitJobStep]
  · dsimp only
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h0 : ∑ j : Fin n, (if j.1 = 0 then 1 - 2 * (1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))) else 0) =
        1 - 2 * (1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))) := by
      have : (fun j : Fin n => if j.1 = 0 then 1 - 2 * (1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))) else 0) =
          (fun j : Fin n => if j = ⟨0, by omega⟩ then 1 - 2 * (1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))) else 0) := by
        ext j; simp [Fin.ext_iff]
      rw [this, Finset.sum_ite_eq']; simp
    have h1 : ∑ j : Fin n, (if j = (⟨u₁.1 + 1, by omega⟩ : Fin n) then
        1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0) = 1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_ite_eq']; simp
    have h2 : ∑ j : Fin n, (if j = (⟨u₂.1 + 1, by omega⟩ : Fin n) then
        1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0) = 1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_ite_eq']; simp
    linarith

/-- Regime 1 work on job `0` is `y' 0`, and on every `j ≠ 0` is strictly less than `y' 0`
    (hence `< y' j` for monotone `y'`). -/
lemma regime1Step_work_zero {n : ℕ} (hn : 2 ≤ n) (R : ℕ) (hR : 16 ≤ R) (y' : Fin n → ℝ)
    (hy0 : 0 < y' ⟨0, by omega⟩) (u₁ u₂ : Fin (n - 1)) :
    (regime1Step hn R hR y' hy0 u₁ u₂).2 ⟨0, by omega⟩ = y' ⟨0, by omega⟩ := by
  unfold regime1Step
  split_ifs with hsmall
  · simp
  · dsimp only
    have hne1 : (⟨0, by omega⟩ : Fin n) ≠ ⟨u₁.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
    have hne2 : (⟨0, by omega⟩ : Fin n) ≠ ⟨u₂.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
    simp only [hne1, hne2, ↓reduceIte, add_zero]
    have hR16 : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hn16 : (16 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      have : 16 ≤ n - 1 := by omega
      exact_mod_cast this
    have hpos : 0 < 1 - 2 * (1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))) := by
      have : (256 : ℝ) ≤ (R : ℝ) * ((n - 1 : ℕ) : ℝ) := by nlinarith
      rw [mul_one_div, sub_pos, div_lt_one (by linarith)]; linarith
    exact div_mul_cancel₀ _ (ne_of_gt hpos)

lemma regime1Step_work_pos_lt {n : ℕ} (hn : 2 ≤ n) (R : ℕ) (hR : 16 ≤ R) (y' : Fin n → ℝ)
    (hy0 : 0 < y' ⟨0, by omega⟩) (u₁ u₂ : Fin (n - 1)) {j : Fin n} (hj : j.1 ≠ 0) :
    (regime1Step hn R hR y' hy0 u₁ u₂).2 j < y' ⟨0, by omega⟩ := by
  unfold regime1Step
  split_ifs with hsmall
  · simp [hj, hy0]
  · dsimp only
    set α₀ : ℝ := 1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))
    have hR16 : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hn16 : (16 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      have : 16 ≤ n - 1 := by omega
      exact_mod_cast this
    have hprod : (256 : ℝ) ≤ (R : ℝ) * ((n - 1 : ℕ) : ℝ) := by nlinarith
    have hα_pos : 0 < α₀ := div_pos one_pos (by linarith)
    have h2α : 2 * α₀ ≤ 1 / 128 := by
      dsimp [α₀]; rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hden : 0 < 1 - 2 * α₀ := by linarith
    have hr_le : ((if j.1 = 0 then 1 - 2 * α₀ else 0) +
        (if j = (⟨u₁.1 + 1, by omega⟩ : Fin n) then α₀ else 0) +
        (if j = (⟨u₂.1 + 1, by omega⟩ : Fin n) then α₀ else 0)) ≤ 2 * α₀ := by
      simp only [hj, ↓reduceIte, zero_add]
      split_ifs <;> linarith
    calc y' ⟨0, by omega⟩ / (1 - 2 * α₀) *
          ((if j.1 = 0 then 1 - 2 * α₀ else 0) +
           (if j = (⟨u₁.1 + 1, by omega⟩ : Fin n) then α₀ else 0) +
           (if j = (⟨u₂.1 + 1, by omega⟩ : Fin n) then α₀ else 0))
        ≤ y' ⟨0, by omega⟩ / (1 - 2 * α₀) * (2 * α₀) :=
          mul_le_mul_of_nonneg_left hr_le (div_nonneg (le_of_lt hy0) (le_of_lt hden))
      _ < y' ⟨0, by omega⟩ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
          nlinarith

lemma regime1Step_duration_sub_le {n : ℕ} (hn : 2 ≤ n) (R : ℕ) (hR : 16 ≤ R) (y' : Fin n → ℝ)
    (hy0 : 0 < y' ⟨0, by omega⟩) (u₁ u₂ : Fin (n - 1)) :
    (regime1Step hn R hR y' hy0 u₁ u₂).1.duration - y' ⟨0, by omega⟩ ≤
      if n - 1 < R then 0 else (4 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))) * y' ⟨0, by omega⟩ := by
  unfold regime1Step
  split_ifs with hsmall
  · simp [unitJobStep]
  · dsimp only
    set α₀ : ℝ := 1 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ))
    have hR16 : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hn16 : (16 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      have : 16 ≤ n - 1 := by omega
      exact_mod_cast this
    have hprod : (256 : ℝ) ≤ (R : ℝ) * ((n - 1 : ℕ) : ℝ) := by nlinarith
    have h2α : 2 * α₀ ≤ 1 / 2 := by
      dsimp [α₀]; rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hden : 1 / 2 ≤ 1 - 2 * α₀ := by linarith
    have hdiff : y' ⟨0, by omega⟩ / (1 - 2 * α₀) - y' ⟨0, by omega⟩ =
        (2 * α₀ / (1 - 2 * α₀)) * y' ⟨0, by omega⟩ := by
      field_simp [ne_of_gt (by linarith : 0 < 1 - 2 * α₀)]
      ring
    rw [hdiff]
    have hcoef : 2 * α₀ / (1 - 2 * α₀) ≤ 4 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
      rw [div_le_iff₀ (by linarith)]
      have h4 : 4 / ((R : ℝ) * ((n - 1 : ℕ) : ℝ)) = 4 * α₀ := by dsimp [α₀]; ring
      rw [h4]
      have hα_nn : 0 ≤ α₀ := div_nonneg zero_le_one (by linarith)
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoef (le_of_lt hy0)

/-- When a nominal plan `steps` satisfies the no-mismatch invariant on `p`, `execPlan` executes
    every step at its full planned duration and never aborts! -/
def PlanMatches {n : ℕ} : List (PlanStep n) → (Fin n → ℝ) → (Fin n → ℝ) → Prop
  | [], w, p => ∀ j, w j = p j
  | step :: rest, w, p =>
    let w' : Fin n → ℝ := fun j => w j + step.duration * step.rate j
    (∀ j, 0 < step.rate j → w' j ≤ p j) ∧
    (∀ j, 0 < step.rate j → w' j = p j → some j = step.checkJob) ∧
    (match step.checkJob with | none => True | some k => w' k = p k) ∧
    PlanMatches rest w' p

lemma execPlan_of_planMatches {n : ℕ} (steps : List (PlanStep n)) (w p : Fin n → ℝ)
    (hmatch : PlanMatches steps w p) :
    execPlan steps w p = steps.map (fun s => ⟨s.duration, s.duration_pos, s.rate, s.rate_nonneg, s.rate_sum_le⟩) := by
  induction steps generalizing w with
  | nil =>
    unfold execPlan roundRobinSchedule
    have h0 : (fun j => max 0 (p j - w j)) = fun _ => 0 := by
      ext j; simp [hmatch j]
    rw [h0]
    cases n with
    | zero => simp [roundRobinAux]
    | succ m =>
      unfold roundRobinAux
      have hempty : ¬ (activeSet (fun _ : Fin (m + 1) => (0 : ℝ))).Nonempty := by
        rintro ⟨j, hj⟩; simp [mem_activeSet] at hj
      simp [hempty]
  | cons step rest ih =>
    obtain ⟨hle, hnoearly, hchk, hrest⟩ := hmatch
    set A := Finset.univ.filter (fun j => 0 < step.rate j)
    have hnotbad : ¬ ∃ j ∈ A, p j ≤ w j := by
      rintro ⟨j, hjA, hle'⟩
      have hr : 0 < step.rate j := (Finset.mem_filter.mp hjA).2
      have h1 := hle j hr
      have hmul : 0 < step.duration * step.rate j := mul_pos step.duration_pos hr
      linarith
    have ht_eq : (if hA : A.Nonempty then
        min step.duration (A.inf' hA (fun j => (p j - w j) / step.rate j))
        else step.duration) = step.duration := by
      split_ifs with hA
      · apply min_eq_left
        rw [Finset.le_inf'_iff hA]
        intro j hjA
        have hr : 0 < step.rate j := (Finset.mem_filter.mp hjA).2
        rw [le_div_iff₀ hr]
        linarith [hle j hr]
      · rfl
    have hnotmis : ¬ ((step.duration < step.duration) ∨
        (∃ j ∈ A, w j + step.duration * step.rate j = p j ∧ some j ≠ step.checkJob) ∨
        (match step.checkJob with | none => False | some k => w k + step.duration * step.rate k < p k)) := by
      push Not
      refine ⟨le_rfl, ?_, ?_⟩
      · intro j hjA heq
        exact hnoearly j (Finset.mem_filter.mp hjA).2 heq
      · cases hck : step.checkJob with
        | none => exact id
        | some k =>
          dsimp only
          rw [hck] at hchk
          exact not_lt.mpr (le_of_eq hchk.symm)
    rw [execPlan]
    dsimp only
    simp only [show (Finset.univ.filter fun j => 0 < step.rate j) = A from rfl, hnotbad, ↓reduceDIte]
    simp only [ht_eq, hnotmis, ↓reduceIte]
    simp only [List.map_cons]
    congr 1
    exact ih (fun j => w j + step.duration * step.rate j) hrest

/-- Sum of `2^ℓ` over any finite set of integers `S` is at most `2 * 2^{ℓ_max}` if `∀ ℓ ∈ S, ℓ ≤ ℓ_max`. -/
lemma sum_zpow_two_le {S : Finset ℤ} {ℓ_max : ℤ} (hmax : ∀ ℓ ∈ S, ℓ ≤ ℓ_max) :
    ∑ ℓ ∈ S, (2 : ℝ) ^ ℓ ≤ 2 * (2 : ℝ) ^ ℓ_max := by
  by_cases hne : S.Nonempty
  · set ℓ_min := S.min' hne
    have hsub : S ⊆ Finset.Icc ℓ_min ℓ_max := by
      intro ℓ hℓ
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le S ℓ hℓ, hmax ℓ hℓ⟩
    have hle : ∑ ℓ ∈ S, (2 : ℝ) ^ ℓ ≤ ∑ ℓ ∈ Finset.Icc ℓ_min ℓ_max, (2 : ℝ) ^ ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ℓ _ _ => le_of_lt (zpow_pos (by norm_num) ℓ))
    have hgeom : ∑ ℓ ∈ Finset.Icc ℓ_min ℓ_max, (2 : ℝ) ^ ℓ =
        2 * (2 : ℝ) ^ ℓ_max - (2 : ℝ) ^ ℓ_min := by
      have hml : ℓ_min ≤ ℓ_max := hmax ℓ_min (Finset.min'_mem S hne)
      set m : ℕ := (ℓ_max - ℓ_min).toNat
      have hm : ℓ_max = ℓ_min + (m : ℤ) := by omega
      rw [hm]
      induction m with
      | zero => simp; ring
      | succ k ih =>
        have hIcc : Finset.Icc ℓ_min (ℓ_min + ((k + 1 : ℕ) : ℤ)) =
            insert (ℓ_min + ((k + 1 : ℕ) : ℤ)) (Finset.Icc ℓ_min (ℓ_min + (k : ℤ))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        have hstep : (2 : ℝ) ^ (ℓ_min + ((k + 1 : ℕ) : ℤ)) =
            2 * (2 : ℝ) ^ (ℓ_min + (k : ℤ)) := by
          have : ℓ_min + ((k + 1 : ℕ) : ℤ) = (ℓ_min + (k : ℤ)) + 1 := by omega
          rw [this, zpow_add_one₀ (by norm_num)]; ring
        linarith
    have hpos : 0 < (2 : ℝ) ^ ℓ_min := zpow_pos (by norm_num) ℓ_min
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

end

end CubeRootScheduling.Upper
