import UnaryPinwheelScheduling.BoolCycleToCalendar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Section 2 Soundness & Full Equivalence: CNF directed cycle ↔ Prescribed-calendar Daily schedule

Completes the full bidirectional equivalence for `calendarOfCNF R` (from
`BoolCycleToCalendar.lean`), reusing `clauseTest_sound` from `CalendarGadget.lean`:

* `calendarOfCNF_sound`:
  `(∃ P, 1 ≤ P ∧ Nonempty (PeriodicCalendarSchedule (calendarOfCNF R) P)) → HasBoolCycle R`.
* `hasBoolCycle_iff_calendar_feasible`:
  `HasBoolCycle R ↔ ∃ P, 1 ≤ P ∧ Nonempty (PeriodicCalendarSchedule (calendarOfCNF R) P)`.
-/

namespace UnaryPinwheel

/-! ## Range decomposition and gap lemmas -/

def inVarRange {N : ℕ} (v : Fin N) (h : ℕ) : Prop :=
  dipHour (negLit v) ≤ h ∧ h ≤ normalHour (posLit v)

def inTopRange (N : ℕ) (h : ℕ) : Prop := topU N ≤ h

def inLitSubrange {N : ℕ} (lit : Fin (2 * N)) (h : ℕ) : Prop :=
  dipHour lit ≤ h ∧ h ≤ normalHour lit

lemma lit_var_eq_div {N : ℕ} (lit : Fin (2 * N)) :
    lit = negLit ⟨lit.val / 2, by omega⟩ ∨ lit = posLit ⟨lit.val / 2, by omega⟩ := by
  by_cases h : lit.val % 2 = 0
  · left; exact Fin.ext (by simp; omega)
  · right; exact Fin.ext (by simp; omega)

lemma inVarRange_disjoint {N : ℕ} {u v : Fin N} (hne : u ≠ v) {h₁ h₂ : ℕ}
    (hu : inVarRange u h₁) (hv : inVarRange v h₂) :
    h₁ + 8 ≤ h₂ ∨ h₂ + 8 ≤ h₁ := by
  unfold inVarRange at hu hv
  have hneq : u.val ≠ v.val := fun e => hne (Fin.ext e)
  have du := dipHour_add_two (negLit u)
  have dv := dipHour_add_two (negLit v)
  unfold normalHour at hu hv du dv; simp only [val_negLit, val_posLit] at hu hv du dv
  omega

lemma inVarRange_top_gap {N : ℕ} (v : Fin N) {h₁ h₂ : ℕ}
    (hv : inVarRange v h₁) (ht : inTopRange N h₂) :
    h₁ + 10 ≤ h₂ := by
  unfold inVarRange at hv; unfold inTopRange at ht
  have := normalHour_lt_topU (posLit v); omega

lemma inLitSubrange_gap {N : ℕ} {l₁ l₂ : Fin (2 * N)} (hne : l₁ ≠ l₂) {h₁ h₂ : ℕ}
    (hsub1 : inLitSubrange l₁ h₁) (hsub2 : inLitSubrange l₂ h₂) :
    h₁ + 8 ≤ h₂ ∨ h₂ + 8 ≤ h₁ := by
  unfold inLitSubrange at hsub1 hsub2
  have d1 := dipHour_add_two l₁
  have d2 := dipHour_add_two l₂
  rcases normalHour_gap hne with g | g <;> omega

lemma inLitSubrange_of_inVarRange_normal {N : ℕ} {v : Fin N} {h : ℕ}
    (hm : h ∈ normalSet N) (hv : inVarRange v h) :
    h = normalHour (negLit v) ∨ h = normalHour (posLit v) := by
  rw [mem_normalSet_iff] at hm; obtain ⟨i, rfl⟩ := hm
  have dv := dipHour_add_two (negLit v)
  unfold inVarRange at hv; unfold normalHour at hv dv; simp only [val_negLit, val_posLit] at hv dv
  by_cases he : i.val % 2 = 0
  · left; exact congrArg normalHour (Fin.ext (by simp; omega))
  · right; exact congrArg normalHour (Fin.ext (by simp; omega))

lemma normalHour_inVarRange {N : ℕ} (lit : Fin (2 * N)) :
    inVarRange ⟨lit.val / 2, Nat.div_lt_of_lt_mul lit.isLt⟩ (normalHour lit) := by
  have dv := dipHour_add_two (negLit ⟨lit.val / 2, Nat.div_lt_of_lt_mul lit.isLt⟩)
  unfold inVarRange normalHour at dv ⊢
  simp only [val_negLit, val_posLit] at dv ⊢
  exact ⟨by omega, by omega⟩

lemma dipHour_inVarRange {N : ℕ} (lit : Fin (2 * N)) :
    inVarRange ⟨lit.val / 2, Nat.div_lt_of_lt_mul lit.isLt⟩ (dipHour lit) := by
  have d := dipHour_add_two lit
  have dv := dipHour_add_two (negLit ⟨lit.val / 2, Nat.div_lt_of_lt_mul lit.isLt⟩)
  unfold inVarRange normalHour at d dv ⊢
  simp only [val_negLit, val_posLit] at d dv ⊢
  exact ⟨by omega, by omega⟩

lemma normalSet_subset_ranges {N : ℕ} {h : ℕ} (hm : h ∈ normalSet N) :
    ∃ v : Fin N, inVarRange v h := by
  rw [mem_normalSet_iff] at hm; obtain ⟨lit, rfl⟩ := hm
  exact ⟨⟨lit.val / 2, by omega⟩, normalHour_inVarRange lit⟩

lemma mem_baseRow_cases {N h : ℕ} (hh : h ∈ baseRow N) :
    h ∈ normalSet N ∨ h = topU N ∨ h = topV N := by
  simpa only [baseRow, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] using hh

lemma topV_eq_add_ten (N : ℕ) : topV N = topU N + 10 := rfl

lemma test_rowAt_eq {N : ℕ} (cl : Clause N) (k : ℕ) (hk : k ≤ cl.lits.length + 3) :
    (CalendarSeg.test cl).rowAt k =
      if k = 0 ∨ k = cl.lits.length + 3 then baseRow N
      else if h : k ≤ cl.lits.length then
        normalSet N ∪ {dipHour (cl.lits.get ⟨k - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩),
          (clauseExtraRow cl k).2}
      else if k = cl.lits.length + 1 then
        normalSet N ∪ {topU N, (clauseExtraRow cl k).2}
      else normalSet N ∪ {topU N + bigL N + 1, topU N + bigL N + 2} := by
  unfold CalendarSeg.rowAt CalendarSeg.len CalendarSeg.rows clauseTestRows
  by_cases hlt : k < cl.lits.length + 3
  · simp only [hlt, ↓reduceDIte]
    by_cases h0 : k = 0 <;> simp [h0, show k ≠ cl.lits.length + 3 by omega]
  · have hkeq : k = cl.lits.length + 3 := by omega
    simp [hkeq]

lemma mem_rowAt_in_range_or_top {N : ℕ} (seg : CalendarSeg N) (t : ℕ) {h : ℕ}
    (hh : h ∈ seg.rowAt t) : (∃ v : Fin N, inVarRange v h) ∨ inTopRange N h := by
  have hbase : ∀ x ∈ baseRow N, (∃ v : Fin N, inVarRange v x) ∨ inTopRange N x := by
    intro x hx
    rcases mem_baseRow_cases hx with hn | rfl | rfl
    · exact Or.inl (normalSet_subset_ranges hn)
    · exact Or.inr (le_refl _)
    · exact Or.inr (by unfold inTopRange; have := topV_eq_add_ten N; omega)
  cases seg with
  | pad =>
      unfold CalendarSeg.rowAt CalendarSeg.len CalendarSeg.rows at hh
      split_ifs at hh with ht
      · have ht0 : t = 0 := by change t < 1 at ht; omega
        subst ht0; exact hbase h hh
      · exact hbase h hh
  | update v =>
      by_cases ht : t < 20
      · have hrow : (CalendarSeg.update v).rowAt t =
            ((normalSet N).erase (normalHour (posLit v))) ∪ {updateUpper v t, topU N, topV N} := by
          simp [CalendarSeg.rowAt, CalendarSeg.len, CalendarSeg.rows, updateRows, ht]
        rw [hrow] at hh
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with ⟨_, hn⟩ | rfl | rfl | rfl
        · exact Or.inl (normalSet_subset_ranges hn)
        · have hb := updateUpper_bounds v t ht
          have dv := dipHour_add_two (negLit v)
          exact Or.inl ⟨v, by omega, hb.2⟩
        · exact Or.inr (le_refl _)
        · exact Or.inr (by unfold inTopRange; have := topV_eq_add_ten N; omega)
      · unfold CalendarSeg.rowAt CalendarSeg.len at hh
        simp only [show ¬(t < 20) by omega, ↓reduceDIte] at hh
        exact hbase h hh
  | test cl =>
      by_cases hle : t ≤ cl.lits.length + 3
      · rw [test_rowAt_eq cl t hle] at hh
        by_cases h0 : t = 0 ∨ t = cl.lits.length + 3
        · simp only [h0, ↓reduceIte] at hh; exact hbase h hh
        · simp only [h0, ↓reduceIte] at hh
          by_cases hlit : t ≤ cl.lits.length
          · simp only [hlit, ↓reduceDIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hh
            rcases hh with hn | rfl | rfl
            · exact Or.inl (normalSet_subset_ranges hn)
            · exact Or.inl ⟨_, dipHour_inVarRange _⟩
            · exact Or.inr (by unfold inTopRange; have := high_gt_topU cl t (by omega) (by omega); omega)
          · simp only [hlit, ↓reduceDIte] at hh
            by_cases hterm : t = cl.lits.length + 1
            · simp only [hterm, ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hh
              rcases hh with hn | rfl | rfl
              · exact Or.inl (normalSet_subset_ranges hn)
              · exact Or.inr (le_refl _)
              · exact Or.inr (by unfold inTopRange; have := high_gt_topU cl (cl.lits.length + 1) (by omega) le_rfl; omega)
            · simp only [hterm, ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hh
              rcases hh with hn | rfl | rfl
              · exact Or.inl (normalSet_subset_ranges hn)
              · exact Or.inr (by unfold inTopRange; omega)
              · exact Or.inr (by unfold inTopRange; omega)
      · unfold CalendarSeg.rowAt CalendarSeg.len at hh
        simp only [show ¬(t < cl.lits.length + 3) by omega, ↓reduceDIte] at hh
        exact hbase h hh

lemma seg_row0_eq_baseRow {N : ℕ} (seg : CalendarSeg N) : seg.rowAt 0 = baseRow N := by
  cases seg with
  | pad => simp [CalendarSeg.rowAt, CalendarSeg.len, CalendarSeg.rows]
  | test cl => simp [CalendarSeg.rowAt, CalendarSeg.len, CalendarSeg.rows, clauseTestRows]
  | update v =>
      simp only [CalendarSeg.rowAt, CalendarSeg.len, show (0 : ℕ) < 20 by omega, ↓reduceDIte,
        CalendarSeg.rows, updateRows, List.getElem_map, List.getElem_range, updateUpper_zero]
      ext h
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, baseRow]
      constructor
      · rintro (⟨_, hn⟩ | rfl | rfl | rfl)
        · exact Or.inl hn
        · exact Or.inl (mem_normalSet_iff.mpr ⟨posLit v, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (hn | rfl | rfl)
        · by_cases heq : h = normalHour (posLit v)
          · exact Or.inr (Or.inl heq)
          · exact Or.inl ⟨heq, hn⟩
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))

lemma seg_rows_in_range_or_top {N : ℕ} (segs : List (CalendarSeg N)) (t : ℕ)
    (ht : t < segListLen segs) {h : ℕ}
    (hh : h ∈ (segListRows segs)[t]'(by rw [length_segListRows]; exact ht)) :
    (∃ v : Fin N, inVarRange v h) ∨ inTopRange N h := by
  induction segs generalizing t with
  | nil => simp [segListLen] at ht
  | cons seg rest ih =>
      simp only [segListRows, List.flatMap_cons] at hh
      by_cases hlt : t < seg.len
      · rw [List.getElem_append_left (by rw [seg.length_rows]; exact hlt)] at hh
        exact mem_rowAt_in_range_or_top seg t (by simp [CalendarSeg.rowAt, hlt]; exact hh)
      · rw [List.getElem_append_right (by rw [seg.length_rows]; omega)] at hh
        have hidx : t - seg.rows.length = t - seg.len := by rw [seg.length_rows]
        have hsub : t - seg.len < segListLen rest := by
          change t < seg.len + segListLen rest at ht; omega
        exact ih (t - seg.len) hsub (by simpa only [segListRows, hidx] using hh)

lemma mem_segListRows_at_offset {N : ℕ} (s₁ s₂ s₃ : List (CalendarSeg N)) (k : ℕ)
    (hk : k < segListLen s₂) :
    (segListRows (s₁ ++ s₂ ++ s₃))[segListLen s₁ + k]'(by
      rw [length_segListRows]; simp only [segListLen_append]; omega) =
    (segListRows s₂)[k]'(by rw [length_segListRows]; exact hk) := by
  have hl1 : (s₁.flatMap CalendarSeg.rows).length = segListLen s₁ := length_segListRows s₁
  have hl2 : (s₂.flatMap CalendarSeg.rows).length = segListLen s₂ := length_segListRows s₂
  simp only [segListRows, List.flatMap_append]
  rw [List.getElem_append_left (by rw [List.length_append, hl1, hl2]; omega)]
  rw [List.getElem_append_right (by rw [hl1]; omega)]
  simp only [hl1, Nat.add_sub_cancel_left]

lemma segListRows_row_eq_seg_rowAt {N : ℕ} (s₁ : List (CalendarSeg N)) (seg : CalendarSeg N)
    (s₃ : List (CalendarSeg N)) (k : ℕ) (hk : k < seg.len) :
    (segListRows (s₁ ++ [seg] ++ s₃))[segListLen s₁ + k]'(by
      rw [length_segListRows]; simp only [segListLen_append]; simp [segListLen]; omega) =
    seg.rowAt k := by
  have h := mem_segListRows_at_offset s₁ [seg] s₃ k (by simp [segListLen, hk])
  rw [h]; simp [segListRows, CalendarSeg.rowAt, hk]

lemma split_of_mem {α : Type} {l : List α} {x : α} (hmem : x ∈ l) :
    ∃ l₁ l₂, l = l₁ ++ [x] ++ l₂ := by
  induction l with
  | nil => cases hmem
  | cons a as ih =>
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact ⟨[], as, rfl⟩
      · obtain ⟨l₁, l₂, rfl⟩ := ih hm
        exact ⟨a :: l₁, l₂, by simp⟩

lemma calendarSegsOfCNF_head {r s : ℕ} (R : CNFRelation r s) :
    ∃ rest, calendarSegsOfCNF R = .test (varTestClause ⟨0, R.hpos⟩) :: rest := by
  have hfin_head : ∀ (n : ℕ) (hn : 0 < n), ∃ vs, List.finRange n = ⟨0, hn⟩ :: vs := by
    intro n hn
    cases n with
    | zero => omega
    | succ m => exact ⟨(List.finRange m).map Fin.succ, List.finRange_succ⟩
  obtain ⟨vs, hvs⟩ := hfin_head (cnfN r s) R.hpos
  have hs1 : stage1Segs (cnfN r s) =
      .test (varTestClause ⟨0, R.hpos⟩) :: vs.map (fun v => .test (varTestClause v)) := by
    unfold stage1Segs; rw [hvs]; rfl
  unfold calendarSegsOfCNF calendarBodySegs
  rw [hs1]
  split_ifs
  · exact ⟨List.map (fun v => .test (varTestClause v)) vs ++ stage2Segs R ++ stage3Segs r s ++
      stage4Segs r s ++ stage5Segs r s ++ [.pad], by simp only [List.cons_append]⟩
  · exact ⟨List.map (fun v => .test (varTestClause v)) vs ++ stage2Segs R ++ stage3Segs r s ++
      stage4Segs r s ++ stage5Segs r s ++ [.pad] ++ [.pad], by simp only [List.cons_append]⟩

lemma calendarOfCNF_row_in_range_or_top {r s : ℕ} (R : CNFRelation r s) (t : Fin (calendarOfCNF R).M)
    {h : ℕ} (hh : h ∈ (calendarOfCNF R).rows t) :
    (∃ v : Fin (cnfN r s), inVarRange v h) ∨ inTopRange (cnfN r s) h :=
  seg_rows_in_range_or_top (calendarSegsOfCNF R) t.val t.isLt hh

lemma calendarOfCNF_row_zero {r s : ℕ} (R : CNFRelation r s) :
    (calendarOfCNF R).rows ⟨0, by have := (calendarOfCNF R).hM_ge3; omega⟩ = baseRow (cnfN r s) := by
  obtain ⟨rest, hcons⟩ := calendarSegsOfCNF_head R
  have hpos : 0 < segListLen (calendarSegsOfCNF R) := by
    change 0 < (calendarOfCNF R).M; have := (calendarOfCNF R).hM_ge3; omega
  have hrow : (segListRows (calendarSegsOfCNF R))[0]'(by rw [length_segListRows]; exact hpos) = baseRow (cnfN r s) := by
    simp only [hcons, segListRows, List.flatMap_cons]
    rw [List.getElem_append_left (by simp [CalendarSeg.rows, clauseTestRows])]
    simp [CalendarSeg.rows, clauseTestRows]
  exact hrow

lemma calendarOfCNF_row_one_top_unique {r s : ℕ} (R : CNFRelation r s) {h : ℕ}
    (hh : h ∈ (calendarOfCNF R).rows ⟨1, by have := (calendarOfCNF R).hM_ge3; omega⟩)
    (htop : inTopRange (cnfN r s) h) :
    h = topV (cnfN r s) + bigL (cnfN r s) + 1 := by
  let cl0 := varTestClause (⟨0, R.hpos⟩ : Fin (cnfN r s))
  obtain ⟨rest, hcons⟩ := calendarSegsOfCNF_head R
  have h1lt : 1 < segListLen (calendarSegsOfCNF R) := by
    change 1 < (calendarOfCNF R).M; have := (calendarOfCNF R).hM_ge3; omega
  have hmem : h ∈ (segListRows (calendarSegsOfCNF R))[1]'(by rw [length_segListRows]; exact h1lt) := hh
  simp only [hcons, segListRows, List.flatMap_cons] at hmem
  rw [List.getElem_append_left (by simp [CalendarSeg.rows, clauseTestRows, varTestClause])] at hmem
  have h1eq := test_rowAt_eq cl0 1 (by simp [cl0, varTestClause])
  change h ∈ (CalendarSeg.test cl0).rowAt 1 at hmem
  rw [h1eq] at hmem
  simp only [show ¬((1 : ℕ) = 0 ∨ 1 = cl0.lits.length + 3) by simp [cl0, varTestClause], ↓reduceIte,
    show 1 ≤ cl0.lits.length by simp [cl0, varTestClause], ↓reduceDIte,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hn | rfl | rfl
  · rw [mem_normalSet_iff] at hn; obtain ⟨i, rfl⟩ := hn
    have := normalHour_lt_topU i; unfold inTopRange at htop; omega
  · have d := dipHour_add_two (cl0.lits.get ⟨0, by simp [cl0, varTestClause]⟩)
    have u := normalHour_lt_topU (cl0.lits.get ⟨0, by simp [cl0, varTestClause]⟩)
    have hidx : (⟨1 - 1, by simp [cl0, varTestClause]⟩ : Fin cl0.lits.length) = ⟨0, by simp [cl0, varTestClause]⟩ :=
      Fin.ext rfl
    rw [hidx] at htop; unfold inTopRange at htop; omega
  · have := clause_high_eq cl0 1 le_rfl (by simp [cl0, varTestClause])
    simpa using this

/-! ## Modular arithmetic & cycle helpers -/

lemma add_mul_mod_eq {a b k : ℕ} : (a + k * b) % b = a % b := by
  rw [mul_comm k b, Nat.add_mul_mod_self_left]

lemma next_mod_succ {T a b : ℕ} (_hT : 0 < T) :
    ((a + b) % T + 1) % T = (a + (b + 1)) % T := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

lemma no_down_jump_cycle {T : ℕ} (hT : 0 < T) (f : Fin T → ℕ) (U gap : ℕ) (hgap_gt : 2 < gap)
    (hasc : ∀ t : Fin T, f ⟨(t.val + 1) % T, Nat.mod_lt _ hT⟩ ≤ f t + 2)
    (hgap : ∀ t : Fin T, f t < U → f t + gap ≤ U)
    (t₀ : Fin T) (hhi : U ≤ f t₀) :
    ∀ t : Fin T, U ≤ f t := by
  have hprev : ∀ t : Fin T, U ≤ f ⟨(t.val + 1) % T, Nat.mod_lt _ hT⟩ → U ≤ f t := by
    intro t hnext
    by_contra hlt; push Not at hlt
    have hg := hgap t hlt; have hs := hasc t; omega
  have hind : ∀ k : ℕ, U ≤ f ⟨(t₀.val + T - k % T) % T, Nat.mod_lt _ hT⟩ := by
    intro k; induction k with
    | zero => simpa [Nat.mod_eq_of_lt t₀.isLt] using hhi
    | succ k ih =>
        apply hprev
        have hk0 : k % T < T := Nat.mod_lt _ hT
        have hidx : ((t₀.val + T - (k + 1) % T) % T + 1) % T = (t₀.val + T - k % T) % T := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          by_cases hwrap : k % T + 1 < T
          · have h1 : (k + 1) % T = k % T + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < T), Nat.mod_eq_of_lt hwrap]
            rw [h1]; exact congrArg (· % T) (by omega)
          · have hkeq : k % T + 1 = T := by omega
            have h1 : (k + 1) % T = 0 := by
              have hdiv : k + 1 = (k % T + 1) + (k / T) * T := by
                have := Nat.div_add_mod k T; linarith
              rw [hdiv, hkeq, add_mul_mod_eq, Nat.mod_self]
            rw [h1, Nat.sub_zero, show t₀.val + T + 1 = (t₀.val + 1) + T by omega, Nat.add_mod_right]
            exact congrArg (· % T) (by omega)
        have hfin : (⟨((t₀.val + T - (k + 1) % T) % T + 1) % T, Nat.mod_lt _ hT⟩ : Fin T) =
            ⟨(t₀.val + T - k % T) % T, Nat.mod_lt _ hT⟩ := Fin.ext hidx
        rw [hfin]; exact ih
  intro t
  let k := (t₀.val + T - t.val) % T
  have hspec := hind k
  have hk_eq : (t₀.val + T - k % T) % T = t.val := by
    have ht_lt : t.val < T := t.isLt
    have ht0_lt : t₀.val < T := t₀.isLt
    have hk_mod : k % T = k := Nat.mod_eq_of_lt (Nat.mod_lt _ hT)
    rw [hk_mod]
    have hk_def : k = (t₀.val + T - t.val) % T := rfl
    by_cases hle : t.val ≤ t₀.val
    · have hk_val : k = t₀.val - t.val := by
        rw [hk_def, show t₀.val + T - t.val = (t₀.val - t.val) + T by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      rw [hk_val, show t₀.val + T - (t₀.val - t.val) = t.val + T by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt ht_lt]
    · have hk_val : k = t₀.val + T - t.val := by
        rw [hk_def, Nat.mod_eq_of_lt (by omega)]
      rw [hk_val, show t₀.val + T - (t₀.val + T - t.val) = t.val by omega, Nat.mod_eq_of_lt ht_lt]
  have hfin : (⟨(t₀.val + T - k % T) % T, Nat.mod_lt _ hT⟩ : Fin T) = t := Fin.ext hk_eq
  rwa [hfin] at hspec

/-! ## Range isolation for memory jobs and top-job surjectivity -/

lemma schedule_surj_row {r s P : ℕ} (R : CNFRelation r s)
    (sched : PeriodicCalendarSchedule (calendarOfCNF R) P)
    (t : Fin (P * (calendarOfCNF R).M)) {x : ℕ}
    (hx : x ∈ (calendarOfCNF R).rows ⟨t.val % (calendarOfCNF R).M,
      Nat.mod_lt _ (by have := (calendarOfCNF R).hM_ge3; omega)⟩) :
    ∃ j : Fin (calendarOfCNF R).rowSize, sched.pos j t = x := by
  let cal := calendarOfCNF R
  let tM : Fin cal.M := ⟨t.val % cal.M, Nat.mod_lt _ (by have := cal.hM_ge3; omega)⟩
  let img := Finset.univ.image (fun j : Fin cal.rowSize => sched.pos j t)
  have hsub : img ⊆ cal.rows tM := by
    intro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact sched.hin_row j t
  have hcard : img.card = (cal.rows tM).card := by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ heq => sched.hdistinct t j₁ j₂ heq),
        Finset.card_fin, cal.hrow_card tM]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  rw [← heq] at hx; obtain ⟨j, _, hjx⟩ := Finset.mem_image.mp hx; exact ⟨j, hjx⟩

lemma mem_ascent_le_two {N : ℕ} (j : Fin (2 * N + 2)) (hj : j.val < 2 * N) :
    calendarAscents N j ≤ 2 := by
  unfold calendarAscents; split_ifs <;> omega

lemma mem_jobs_stay_below_top {r s P : ℕ} (R : CNFRelation r s)
    (sched : PeriodicCalendarSchedule (calendarOfCNF R) P)
    (j : Fin (calendarOfCNF R).rowSize) (hj : j.val < 2 * cnfN r s)
    (t : Fin (P * (calendarOfCNF R).M)) :
    ¬inTopRange (cnfN r s) (sched.pos j t) := by
  let cal := calendarOfCNF R
  have hM_pos : 0 < cal.M := by have := cal.hM_ge3; omega
  have hT_pos : 0 < P * cal.M := Nat.mul_pos sched.hP hM_pos
  have hasc2 : ∀ τ : Fin (P * cal.M),
      sched.pos j ⟨(τ.val + 1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ ≤ sched.pos j τ + 2 :=
    fun τ => (sched.hascent j τ).trans (Nat.add_le_add_left (mem_ascent_le_two j hj) _)
  have hgap : ∀ τ : Fin (P * cal.M), sched.pos j τ < topU (cnfN r s) →
      sched.pos j τ + 10 ≤ topU (cnfN r s) := by
    intro τ hlt
    rcases calendarOfCNF_row_in_range_or_top R ⟨τ.val % cal.M, Nat.mod_lt _ hM_pos⟩ (sched.hin_row j τ) with
      ⟨v, hv⟩ | ht
    · exact inVarRange_top_gap v hv (le_refl _)
    · unfold inTopRange at ht; omega
  intro htop
  have hall := no_down_jump_cycle hT_pos (sched.pos j) (topU (cnfN r s)) 10 (by omega) hasc2 hgap t htop
  have h1_lt : 1 < P * cal.M := by have := cal.hM_ge3; have := sched.hP; nlinarith
  have h0_row : sched.pos j ⟨0, hT_pos⟩ ∈ baseRow (cnfN r s) := by
    have hr := sched.hin_row j ⟨0, hT_pos⟩
    simpa [Nat.zero_mod, calendarOfCNF_row_zero R] using hr
  have h0_le : sched.pos j ⟨0, hT_pos⟩ ≤ topV (cnfN r s) := by
    rcases mem_baseRow_cases h0_row with hn | heq | heq
    · rw [mem_normalSet_iff] at hn; obtain ⟨i, hi⟩ := hn
      have := normalHour_lt_topU i; have := hall ⟨0, hT_pos⟩; omega
    · rw [heq]; have := topV_eq_add_ten (cnfN r s); omega
    · rw [heq]
  have h1_row : sched.pos j ⟨1, h1_lt⟩ ∈ cal.rows ⟨1, by have := cal.hM_ge3; omega⟩ := by
    have hr := sched.hin_row j ⟨1, h1_lt⟩
    have hm1 : 1 % cal.M = 1 := Nat.mod_eq_of_lt (by have := cal.hM_ge3; omega)
    rw [show (⟨1 % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) = ⟨1, by have := cal.hM_ge3; omega⟩ from Fin.ext hm1] at hr
    exact hr
  have h1_eq := calendarOfCNF_row_one_top_unique R h1_row (hall ⟨1, h1_lt⟩)
  have hstep := hasc2 ⟨0, hT_pos⟩
  have hmod1 : (0 + 1) % (P * cal.M) = 1 := Nat.mod_eq_of_lt h1_lt
  rw [show (⟨(0 + 1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ : Fin (P * cal.M)) = ⟨1, h1_lt⟩ from Fin.ext hmod1] at hstep
  have hlt_L := topV_lt_bigL (cnfN r s)
  have htv := topV_eq_add_ten (cnfN r s)
  have := h0_le; omega

lemma mem_jobs_stay_in_varRange {r s P : ℕ} (R : CNFRelation r s)
    (sched : PeriodicCalendarSchedule (calendarOfCNF R) P)
    (j : Fin (calendarOfCNF R).rowSize) (hj : j.val < 2 * cnfN r s)
    (v : Fin (cnfN r s)) (t₀ : Fin (P * (calendarOfCNF R).M))
    (hv0 : inVarRange v (sched.pos j t₀)) :
    ∀ t : Fin (P * (calendarOfCNF R).M), inVarRange v (sched.pos j t) := by
  let cal := calendarOfCNF R
  have hM_pos : 0 < cal.M := by have := cal.hM_ge3; omega
  have hT_pos : 0 < P * cal.M := Nat.mul_pos sched.hP hM_pos
  have hasc2 : ∀ τ : Fin (P * cal.M),
      sched.pos j ⟨(τ.val + 1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ ≤ sched.pos j τ + 2 :=
    fun τ => (sched.hascent j τ).trans (Nat.add_le_add_left (mem_ascent_le_two j hj) _)
  have hvar : ∀ t : Fin (P * cal.M), ∃ u : Fin (cnfN r s), inVarRange u (sched.pos j t) := by
    intro t
    rcases calendarOfCNF_row_in_range_or_top R ⟨t.val % cal.M, Nat.mod_lt _ hM_pos⟩ (sched.hin_row j t) with
      hu | ht
    · exact hu
    · exact (mem_jobs_stay_below_top R sched j hj t ht).elim
  have hgap_neg : ∀ τ : Fin (P * cal.M), sched.pos j τ < dipHour (negLit v) →
      sched.pos j τ + 8 ≤ dipHour (negLit v) := by
    intro τ hlt
    obtain ⟨w, hw⟩ := hvar τ
    by_cases hwv : w = v
    · rw [hwv] at hw; have := hw.1; omega
    · have hlt_ne : w.val ≠ v.val := fun e => hwv (Fin.ext e)
      have dw := dipHour_add_two (negLit w)
      have dv := dipHour_add_two (negLit v)
      have hw1 := hw.1; have hw2 := hw.2
      unfold normalHour at hw1 hw2 dw dv hlt; simp only [val_negLit, val_posLit] at hw1 hw2 dw dv hlt
      omega
  have hge_all := no_down_jump_cycle hT_pos (sched.pos j) (dipHour (negLit v)) 8 (by omega) hasc2 hgap_neg t₀ hv0.1
  have hstep_var : ∀ t : Fin (P * cal.M), inVarRange v (sched.pos j t) →
      inVarRange v (sched.pos j ⟨(t.val + 1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩) := by
    intro t hvt
    have hnext_ge := hge_all ⟨(t.val + 1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩
    have hnext_le := (hasc2 t).trans (Nat.add_le_add_right hvt.2 2)
    obtain ⟨u, hut⟩ := hvar ⟨(t.val + 1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩
    by_cases huv : u = v
    · rwa [← huv]
    · exfalso
      have hneq : u.val ≠ v.val := fun e => huv (Fin.ext e)
      have du := dipHour_add_two (negLit u)
      have dv := dipHour_add_two (negLit v)
      have hu1 := hut.1; have hu2 := hut.2
      unfold normalHour at hu1 hu2 du dv hnext_ge hnext_le; simp only [val_negLit, val_posLit] at hu1 hu2 du dv hnext_ge hnext_le
      omega
  intro t
  have hind : ∀ k : ℕ, inVarRange v (sched.pos j ⟨(t₀.val + k) % (P * cal.M), Nat.mod_lt _ hT_pos⟩) := by
    intro k; induction k with
    | zero =>
        have h0 : (⟨(t₀.val + 0) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ : Fin (P * cal.M)) = t₀ :=
          Fin.ext (by dsimp only; rw [add_zero, Nat.mod_eq_of_lt t₀.isLt])
        rwa [h0]
    | succ k ih =>
        have h := hstep_var ⟨(t₀.val + k) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ ih
        have hfin : (⟨((t₀.val + k) % (P * cal.M) + 1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ : Fin (P * cal.M)) =
            ⟨(t₀.val + (k + 1)) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ := Fin.ext (next_mod_succ hT_pos)
        rwa [hfin] at h
  let k := (t.val + P * cal.M - t₀.val) % (P * cal.M)
  have h := hind k
  have hidx : (t₀.val + k) % (P * cal.M) = t.val := by
    dsimp only [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : t₀.val + (t.val + P * cal.M - t₀.val) = t.val + P * cal.M := by
      have ht0_lt : t₀.val < P * cal.M := t₀.isLt; omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  have hfin : (⟨(t₀.val + k) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ : Fin (P * cal.M)) = t := Fin.ext hidx
  rwa [hfin] at h

lemma top_jobs_occupy_topRange {r s P : ℕ} (R : CNFRelation r s)
    (sched : PeriodicCalendarSchedule (calendarOfCNF R) P)
    (t : Fin (P * (calendarOfCNF R).M)) {h : ℕ}
    (hh : h ∈ (calendarOfCNF R).rows ⟨t.val % (calendarOfCNF R).M,
      Nat.mod_lt _ (by have := (calendarOfCNF R).hM_ge3; omega)⟩)
    (hge : topU (cnfN r s) ≤ h) :
    sched.pos ⟨2 * cnfN r s, by change 2 * cnfN r s < 2 * cnfN r s + 2; omega⟩ t = h ∨
    sched.pos ⟨2 * cnfN r s + 1, by change 2 * cnfN r s + 1 < 2 * cnfN r s + 2; omega⟩ t = h := by
  obtain ⟨j, hjx⟩ := schedule_surj_row R sched t hh
  by_cases hlt : j.val < 2 * cnfN r s
  · exact (mem_jobs_stay_below_top R sched j hlt t (hjx.symm ▸ hge)).elim
  · have hcases : j.val = 2 * cnfN r s ∨ j.val = 2 * cnfN r s + 1 := by
      have := j.isLt; change j.val < 2 * cnfN r s + 2 at this; omega
    rcases hcases with hA | hB
    · left; rwa [show (⟨2 * cnfN r s, by change 2 * cnfN r s < 2 * cnfN r s + 2; omega⟩ :
        Fin (calendarOfCNF R).rowSize) = j from Fin.ext hA.symm]
    · right; rwa [show (⟨2 * cnfN r s + 1, by change 2 * cnfN r s + 1 < 2 * cnfN r s + 2; omega⟩ :
        Fin (calendarOfCNF R).rowSize) = j from Fin.ext hB.symm]

/-! ## Row lookup helper for a segment inside `calendarSegsOfCNF R` -/

lemma row_at_seg_offset {r s P : ℕ} (R : CNFRelation r s)
    (p : Fin P) (s₁ s₃ : List (CalendarSeg (cnfN r s))) (seg : CalendarSeg (cnfN r s))
    (hsplit : calendarSegsOfCNF R = s₁ ++ [seg] ++ s₃) (k : ℕ) (hk : k ≤ seg.len) :
    let cal := calendarOfCNF R
    let hM_pos : 0 < cal.M := by have := cal.hM_ge3; omega
    cal.rows ⟨(p.val * cal.M + segListLen s₁ + k) % cal.M, Nat.mod_lt _ hM_pos⟩ =
      if k < seg.len then seg.rowAt k else baseRow (cnfN r s) := by
  intro cal hM_pos
  have hlen : cal.M = segListLen s₁ + seg.len + segListLen s₃ := by
    have := congrArg segListLen hsplit; simp only [segListLen_append] at this
    simpa [cal, calendarOfCNF, segListLen] using this
  have hmod : (p.val * cal.M + segListLen s₁ + k) % cal.M = (segListLen s₁ + k) % cal.M := by
    rw [show p.val * cal.M + segListLen s₁ + k = (segListLen s₁ + k) + p.val * cal.M by ring,
        add_mul_mod_eq]
  rw [show (⟨(p.val * cal.M + segListLen s₁ + k) % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
      ⟨(segListLen s₁ + k) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hmod]
  by_cases hklt : k < seg.len
  · simp only [hklt, ↓reduceIte]
    have hlt_M : segListLen s₁ + k < cal.M := by omega
    rw [show (⟨(segListLen s₁ + k) % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
        ⟨segListLen s₁ + k, hlt_M⟩ from Fin.ext (Nat.mod_eq_of_lt hlt_M)]
    have hrw := segListRows_row_eq_seg_rowAt s₁ seg s₃ k hklt
    change (segListRows (calendarSegsOfCNF R))[segListLen s₁ + k]'(by
      rw [length_segListRows]; exact hlt_M) = seg.rowAt k
    simpa only [hsplit] using hrw
  · simp only [hklt, ↓reduceIte]
    have hkeq : k = seg.len := by omega
    rw [hkeq]
    by_cases hs3 : s₃ = []
    · subst hs3
      have hsum : segListLen s₁ + seg.len = cal.M := by
        have h0 : segListLen ([] : List (CalendarSeg (cnfN r s))) = 0 := rfl
        rw [h0] at hlen; omega
      have hm0 : (segListLen s₁ + seg.len) % cal.M = 0 := by rw [hsum, Nat.mod_self]
      rw [show (⟨(segListLen s₁ + seg.len) % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
          ⟨0, hM_pos⟩ from Fin.ext hm0]
      exact calendarOfCNF_row_zero R
    · cases s₃ with
      | nil => exact (hs3 rfl).elim
      | cons nxt rst =>
          have hpos_nxt : 0 < nxt.len := by cases nxt <;> simp [CalendarSeg.len]
          have hlt_M : segListLen s₁ + seg.len < cal.M := by
            have hcons : segListLen (nxt :: rst) = nxt.len + segListLen rst := rfl
            omega
          rw [show (⟨(segListLen s₁ + seg.len) % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
              ⟨segListLen s₁ + seg.len, hlt_M⟩ from Fin.ext (Nat.mod_eq_of_lt hlt_M)]
          have hrw := segListRows_row_eq_seg_rowAt (s₁ ++ [seg]) nxt rst 0 hpos_nxt
          rw [seg_row0_eq_baseRow] at hrw
          have hlen1 : segListLen (s₁ ++ [seg]) = segListLen s₁ + seg.len := by
            simp [segListLen]
          have hlt_eq : segListLen (s₁ ++ [seg]) + 0 = segListLen s₁ + seg.len := by omega
          have hrow_eq : (segListRows (calendarSegsOfCNF R))[segListLen s₁ + seg.len]'(by
              rw [length_segListRows]; exact hlt_M) =
            (segListRows ((s₁ ++ [seg]) ++ [nxt] ++ rst))[segListLen (s₁ ++ [seg]) + 0]'(by
              rw [length_segListRows]
              have hlen_eq : segListLen ((s₁ ++ [seg]) ++ [nxt] ++ rst) = cal.M := by
                have := congrArg segListLen hsplit; simpa [cal, calendarOfCNF] using this.symm
              omega) := by
            congr 1
            · rw [hsplit]; simp
            · exact hlt_eq.symm
          exact hrow_eq.trans hrw

/-- **Forward preservation of `negLit v`**: since `negLit v` is the lowest literal in
    `inVarRange v`, a memory job starting in `inLitSubrange (negLit v)` cannot jump UP
    to `posLit v` (gap ≥ 8 > 2) across any rows where `inVarRange v` only contains normal
    and dip hours. -/
lemma mem_job_stays_in_negLit_fwd {r s P : ℕ} (R : CNFRelation r s)
    (sched : PeriodicCalendarSchedule (calendarOfCNF R) P)
    (j : Fin (calendarOfCNF R).rowSize) (hj : j.val < 2 * cnfN r s)
    (v : Fin (cnfN r s)) (hv_all : ∀ t, inVarRange v (sched.pos j t))
    (t₀ : Fin (P * (calendarOfCNF R).M)) (len : ℕ)
    (hl₀ : inLitSubrange (negLit v) (sched.pos j t₀))
    (hrows : ∀ m : ℕ, 1 ≤ m → m ≤ len →
      ∀ x ∈ (calendarOfCNF R).rows ⟨(t₀.val + m) % (calendarOfCNF R).M,
        Nat.mod_lt _ (by have := (calendarOfCNF R).hM_ge3; omega)⟩,
      inVarRange v x →
      x ∈ normalSet (cnfN r s) ∨ (∃ l' : Fin (2 * cnfN r s), x = dipHour l') ∨ inTopRange (cnfN r s) x) :
    let hT_pos : 0 < P * (calendarOfCNF R).M :=
      Nat.mul_pos sched.hP (by have := (calendarOfCNF R).hM_ge3; omega)
    ∀ m ≤ len, inLitSubrange (negLit v) (sched.pos j ⟨(t₀.val + m) % (P * (calendarOfCNF R).M), Nat.mod_lt _ hT_pos⟩) := by
  intro hT_pos m
  induction m with
  | zero =>
      intro _
      have h0 : (⟨(t₀.val + 0) % (P * (calendarOfCNF R).M), Nat.mod_lt _ hT_pos⟩ : Fin (P * (calendarOfCNF R).M)) = t₀ :=
        Fin.ext (by dsimp only; rw [add_zero, Nat.mod_eq_of_lt t₀.isLt])
      rwa [h0]
  | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      let tm : Fin (P * (calendarOfCNF R).M) := ⟨(t₀.val + m) % (P * (calendarOfCNF R).M), Nat.mod_lt _ hT_pos⟩
      let tm1 : Fin (P * (calendarOfCNF R).M) := ⟨(t₀.val + (m + 1)) % (P * (calendarOfCNF R).M), Nat.mod_lt _ hT_pos⟩
      have hstep := (sched.hascent j tm).trans (Nat.add_le_add_left (mem_ascent_le_two j hj) _)
      have hnext : (⟨(tm.val + 1) % (P * (calendarOfCNF R).M), Nat.mod_lt _ hT_pos⟩ :
          Fin (P * (calendarOfCNF R).M)) = tm1 := Fin.ext (next_mod_succ hT_pos)
      rw [hnext] at hstep
      have hmod : tm1.val % (calendarOfCNF R).M = (t₀.val + (m + 1)) % (calendarOfCNF R).M :=
        Nat.mod_mod_of_dvd _ (dvd_mul_left (calendarOfCNF R).M P)
      have hrm := sched.hin_row j tm1
      rw [show (⟨tm1.val % (calendarOfCNF R).M, Nat.mod_lt _ (by have := (calendarOfCNF R).hM_ge3; omega)⟩ :
          Fin (calendarOfCNF R).M) = ⟨(t₀.val + (m + 1)) % (calendarOfCNF R).M,
            Nat.mod_lt _ (by have := (calendarOfCNF R).hM_ge3; omega)⟩ from Fin.ext hmod] at hrm
      have hl'_ex : ∃ l' : Fin (2 * cnfN r s), inLitSubrange l' (sched.pos j tm1) := by
        rcases hrows (m + 1) (by omega) hm _ hrm (hv_all tm1) with hn | ⟨l', hl'⟩ | ht
        · obtain ⟨l', hl'⟩ := mem_normalSet_iff.mp hn
          exact ⟨l', by rw [← hl']; unfold inLitSubrange; have := dipHour_add_two l'; omega⟩
        · exact ⟨l', by rw [hl']; unfold inLitSubrange; have := dipHour_add_two l'; omega⟩
        · exact (mem_jobs_stay_below_top R sched j hj tm1 ht).elim
      obtain ⟨l', hl'⟩ := hl'_ex
      by_cases heq : l' = negLit v
      · rwa [← heq]
      · exfalso
        have hv1 := hv_all tm1
        have hpos_eq : l' = posLit v := by
          have d1 := dipHour_add_two l'
          have dv := dipHour_add_two (negLit v)
          have h1 := hl'.1; have h2 := hl'.2; have ha := hv1.1; have hb := hv1.2
          have hne_l : l'.val ≠ (negLit v).val := fun e => heq (Fin.ext e)
          unfold normalHour at d1 dv h1 h2 ha hb; simp only [val_negLit, val_posLit] at d1 dv h1 h2 ha hb hne_l
          exact Fin.ext (by simp only [val_posLit]; omega)
        rw [hpos_eq] at hl'
        have dp := dipHour_add_two (posLit v)
        have hadd := normalHour_posLit_eq_negLit_add v
        have hp2 : sched.pos j tm ≤ normalHour (negLit v) := hprev.2
        have h1 : dipHour (posLit v) ≤ sched.pos j tm1 := hl'.1
        omega

/-- **Backward preservation of `posLit v`**: since `posLit v` is the highest literal in
    `inVarRange v`, a memory job ending in `inLitSubrange (posLit v)` cannot have jumped
    UP from `negLit v` (gap ≥ 8 > 2) across any rows where `inVarRange v` only contains
    normal and dip hours. -/
lemma mem_job_stays_in_posLit_back {r s P : ℕ} (R : CNFRelation r s)
    (sched : PeriodicCalendarSchedule (calendarOfCNF R) P)
    (j : Fin (calendarOfCNF R).rowSize) (hj : j.val < 2 * cnfN r s)
    (v : Fin (cnfN r s)) (hv_all : ∀ t, inVarRange v (sched.pos j t))
    (t₀ len : ℕ) (hT_pos : 0 < P * (calendarOfCNF R).M)
    (hl_end : inLitSubrange (posLit v) (sched.pos j ⟨(t₀ + len) % (P * (calendarOfCNF R).M), Nat.mod_lt _ hT_pos⟩))
    (hrows : ∀ m : ℕ, m < len →
      ∀ x ∈ (calendarOfCNF R).rows ⟨(t₀ + m) % (calendarOfCNF R).M,
        Nat.mod_lt _ (by have := (calendarOfCNF R).hM_ge3; omega)⟩,
      inVarRange v x →
      x ∈ normalSet (cnfN r s) ∨ (∃ l' : Fin (2 * cnfN r s), x = dipHour l') ∨ inTopRange (cnfN r s) x) :
    ∀ k ≤ len, inLitSubrange (posLit v) (sched.pos j ⟨(t₀ + (len - k)) % (P * (calendarOfCNF R).M), Nat.mod_lt _ hT_pos⟩) := by
  intro k
  induction k with
  | zero =>
      intro _; simpa only [Nat.sub_zero] using hl_end
  | succ k ih =>
      intro hk
      have hnxt := ih (by omega)
      let m := len - (k + 1)
      let tm : Fin (P * (calendarOfCNF R).M) := ⟨(t₀ + m) % (P * (calendarOfCNF R).M), Nat.mod_lt _ hT_pos⟩
      let tm1 : Fin (P * (calendarOfCNF R).M) := ⟨(t₀ + (len - k)) % (P * (calendarOfCNF R).M), Nat.mod_lt _ hT_pos⟩
      have hstep := (sched.hascent j tm).trans (Nat.add_le_add_left (mem_ascent_le_two j hj) _)
      have hnext : (⟨(tm.val + 1) % (P * (calendarOfCNF R).M), Nat.mod_lt _ hT_pos⟩ :
          Fin (P * (calendarOfCNF R).M)) = tm1 := Fin.ext (by
        dsimp only [tm, tm1, m]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact congrArg (· % _) (by omega))
      rw [hnext] at hstep
      have hmod : tm.val % (calendarOfCNF R).M = (t₀ + m) % (calendarOfCNF R).M :=
        Nat.mod_mod_of_dvd _ (dvd_mul_left (calendarOfCNF R).M P)
      have hrm := sched.hin_row j tm
      rw [show (⟨tm.val % (calendarOfCNF R).M, Nat.mod_lt _ (by have := (calendarOfCNF R).hM_ge3; omega)⟩ :
          Fin (calendarOfCNF R).M) = ⟨(t₀ + m) % (calendarOfCNF R).M,
            Nat.mod_lt _ (by have := (calendarOfCNF R).hM_ge3; omega)⟩ from Fin.ext hmod] at hrm
      have hl'_ex : ∃ l' : Fin (2 * cnfN r s), inLitSubrange l' (sched.pos j tm) := by
        rcases hrows m (by dsimp only [m]; omega) _ hrm (hv_all tm) with hn | ⟨l', hl'⟩ | ht
        · obtain ⟨l', hl'⟩ := mem_normalSet_iff.mp hn
          exact ⟨l', by rw [← hl']; unfold inLitSubrange; have := dipHour_add_two l'; omega⟩
        · exact ⟨l', by rw [hl']; unfold inLitSubrange; have := dipHour_add_two l'; omega⟩
        · exact (mem_jobs_stay_below_top R sched j hj tm ht).elim
      obtain ⟨l', hl'⟩ := hl'_ex
      by_cases heq : l' = posLit v
      · rwa [← heq]
      · exfalso
        have hv1 := hv_all tm
        have hneg_eq : l' = negLit v := by
          have d1 := dipHour_add_two l'
          have dv := dipHour_add_two (negLit v)
          have h1 := hl'.1; have h2 := hl'.2; have ha := hv1.1; have hb := hv1.2
          have hne_l : l'.val ≠ (posLit v).val := fun e => heq (Fin.ext e)
          unfold normalHour at d1 dv h1 h2 ha hb; simp only [val_negLit, val_posLit] at d1 dv h1 h2 ha hb hne_l
          exact Fin.ext (by simp only [val_negLit]; omega)
        rw [hneg_eq] at hl'
        have dp := dipHour_add_two (posLit v)
        have hadd := normalHour_posLit_eq_negLit_add v
        have hm2 : sched.pos j tm ≤ normalHour (negLit v) := hl'.2
        have hn1 : dipHour (posLit v) ≤ sched.pos j tm1 := hnxt.1
        omega

/-- **Two-job pigeonhole preservation**: across any interval `[t₀, t₀ + len]` whose start
    and end rows are `baseRow (cnfN r s)` and whose interior rows only contain normal or dip
    hours inside `inVarRange v`, EVERY memory job of variable `v` stays inside its starting
    literal subrange `inLitSubrange l₀` for the entire interval! -/
lemma var_job_stays_in_litSubrange {r s P : ℕ} (R : CNFRelation r s)
    (sched : PeriodicCalendarSchedule (calendarOfCNF R) P)
    (j : Fin (calendarOfCNF R).rowSize) (hj : j.val < 2 * cnfN r s)
    (v : Fin (cnfN r s)) (hv_all : ∀ t, inVarRange v (sched.pos j t))
    (t₀ len : ℕ) (hT_pos : 0 < P * (calendarOfCNF R).M)
    (hbase_s : (calendarOfCNF R).rows ⟨t₀ % (calendarOfCNF R).M,
      Nat.mod_lt _ (by have := (calendarOfCNF R).hM_ge3; omega)⟩ = baseRow (cnfN r s))
    (hbase_e : (calendarOfCNF R).rows ⟨(t₀ + len) % (calendarOfCNF R).M,
      Nat.mod_lt _ (by have := (calendarOfCNF R).hM_ge3; omega)⟩ = baseRow (cnfN r s))
    (hrows : ∀ m : ℕ, m ≤ len →
      ∀ x ∈ (calendarOfCNF R).rows ⟨(t₀ + m) % (calendarOfCNF R).M,
        Nat.mod_lt _ (by have := (calendarOfCNF R).hM_ge3; omega)⟩,
      inVarRange v x →
      x ∈ normalSet (cnfN r s) ∨ (∃ l' : Fin (2 * cnfN r s), x = dipHour l') ∨ inTopRange (cnfN r s) x)
    (l₀ : Fin (2 * cnfN r s))
    (hl₀ : sched.pos j ⟨t₀ % (P * (calendarOfCNF R).M), Nat.mod_lt _ hT_pos⟩ = normalHour l₀) :
    ∀ m ≤ len, inLitSubrange l₀ (sched.pos j ⟨(t₀ + m) % (P * (calendarOfCNF R).M), Nat.mod_lt _ hT_pos⟩) := by
  let cal := calendarOfCNF R
  let N := cnfN r s
  have hM_pos : 0 < cal.M := by have := cal.hM_ge3; omega
  let ts : Fin (P * cal.M) := ⟨t₀ % (P * cal.M), Nat.mod_lt _ hT_pos⟩
  let te : Fin (P * cal.M) := ⟨(t₀ + len) % (P * cal.M), Nat.mod_lt _ hT_pos⟩
  have hts_mod : ts.val % cal.M = t₀ % cal.M := Nat.mod_mod_of_dvd _ (dvd_mul_left cal.M P)
  have hte_mod : te.val % cal.M = (t₀ + len) % cal.M := Nat.mod_mod_of_dvd _ (dvd_mul_left cal.M P)
  have hrow_ts : ∀ m, (ts.val + m) % cal.M = (t₀ + m) % cal.M := fun m => by
    rw [Nat.add_mod, hts_mod, ← Nat.add_mod]
  have hmod_ts : ∀ m, (ts.val + m) % (P * cal.M) = (t₀ + m) % (P * cal.M) := fun m => by
    dsimp only [ts]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hv_l0 : (⟨l₀.val / 2, Nat.div_lt_of_lt_mul l₀.isLt⟩ : Fin N) = v := by
    have h1 := hv_all ts; rw [hl₀] at h1
    have h2 := normalHour_inVarRange l₀
    by_contra hne; rcases inVarRange_disjoint hne h2 h1 with g | g <;> omega
  rcases lit_var_eq_div l₀ with hneg | hpos
  · have hneg' : l₀ = negLit v := by rw [← hv_l0]; exact hneg
    rw [hneg'] at hl₀ ⊢
    intro m hm
    have hfwd := mem_job_stays_in_negLit_fwd R sched j hj v hv_all ts len
      (by rw [hl₀]; unfold inLitSubrange; have := dipHour_add_two (negLit v); omega)
      (fun k _ hk x hx hxv => by
        rw [show (⟨(ts.val + k) % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
            ⟨(t₀ + k) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext (hrow_ts k)] at hx
        exact hrows k hk x hx hxv) m hm
    rwa [show (⟨(ts.val + m) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ : Fin (P * cal.M)) =
        ⟨(t₀ + m) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ from Fin.ext (hmod_ts m)] at hfwd
  · have hpos' : l₀ = posLit v := by rw [← hv_l0]; exact hpos
    rw [hpos'] at hl₀ ⊢
    -- Grab the other memory job j₁ starting at normalHour (negLit v).
    have hneg_in : normalHour (negLit v) ∈ cal.rows ⟨ts.val % cal.M, Nat.mod_lt _ hM_pos⟩ := by
      rw [show (⟨ts.val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
          ⟨t₀ % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hts_mod, hbase_s, baseRow]
      exact Finset.mem_union_left _ (mem_normalSet_iff.mpr ⟨negLit v, rfl⟩)
    obtain ⟨j₁, hj₁_pos⟩ := schedule_surj_row R sched ts hneg_in
    have hj₁_ne : j₁ ≠ j := fun heq => by
      rw [heq, hl₀] at hj₁_pos
      have := normalHour_posLit_eq_negLit_add v; omega
    have hj₁_lt : j₁.val < 2 * N := by
      by_contra hge
      have hsub := mem_baseRow_cases (by
        have hr := sched.hin_row j₁ ts
        rwa [show (⟨ts.val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
            ⟨t₀ % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hts_mod, hbase_s] at hr)
      have htop_pair : ∀ x ∈ cal.rows ⟨ts.val % cal.M, Nat.mod_lt _ hM_pos⟩,
          topU N ≤ x → x = sched.pos ⟨2 * N, by change 2 * N < 2 * N + 2; omega⟩ ts ∨
          x = sched.pos ⟨2 * N + 1, by change 2 * N + 1 < 2 * N + 2; omega⟩ ts := by
        intro x hx hge'
        rcases top_jobs_occupy_topRange R sched ts hx hge' with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hu_mem : topU N ∈ cal.rows ⟨ts.val % cal.M, Nat.mod_lt _ hM_pos⟩ := by
        rw [show (⟨ts.val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
            ⟨t₀ % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hts_mod, hbase_s]
        change topU N ∈ normalSet N ∪ {topU N, topV N}; simp
      have hv_mem : topV N ∈ cal.rows ⟨ts.val % cal.M, Nat.mod_lt _ hM_pos⟩ := by
        rw [show (⟨ts.val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
            ⟨t₀ % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hts_mod, hbase_s]
        change topV N ∈ normalSet N ∪ {topU N, topV N}; simp
      have hA := htop_pair (topU N) hu_mem (le_refl _)
      have hB := htop_pair (topV N) hv_mem (by have := topV_eq_add_ten N; omega)
      have hj1_cases : j₁ = ⟨2 * N, by change 2 * N < 2 * N + 2; omega⟩ ∨
          j₁ = ⟨2 * N + 1, by change 2 * N + 1 < 2 * N + 2; omega⟩ := by
        have hlt := j₁.isLt; change j₁.val < 2 * N + 2 at hlt
        by_cases hA' : j₁.val = 2 * N
        · exact Or.inl (Fin.ext hA')
        · exact Or.inr (Fin.ext (by dsimp only; omega))
      have hlt_u := normalHour_lt_topU (negLit v)
      have hne_uv : topU N ≠ topV N := by have := topV_eq_add_ten N; omega
      have hne_u : normalHour (negLit v) < topU N := by
        have h := normalHour_lt_topU (negLit v); change normalHour (negLit v) + 10 ≤ topU N at h; omega
      rcases hA with ha | ha <;> rcases hB with hb | hb
      · exact hne_uv (ha.trans hb.symm)
      · rcases hj1_cases with h1 | h1
        · rw [h1] at hj₁_pos; have he : topU N = normalHour (negLit v) := ha.trans hj₁_pos; omega
        · rw [h1] at hj₁_pos; have he : topV N = normalHour (negLit v) := hb.trans hj₁_pos
          have := topV_eq_add_ten N; omega
      · rcases hj1_cases with h1 | h1
        · rw [h1] at hj₁_pos; have he : topV N = normalHour (negLit v) := hb.trans hj₁_pos
          have := topV_eq_add_ten N; omega
        · rw [h1] at hj₁_pos; have he : topU N = normalHour (negLit v) := ha.trans hj₁_pos; omega
      · exact hne_uv (ha.trans hb.symm)
    have hj₁_var := mem_jobs_stay_in_varRange R sched j₁ hj₁_lt v ts (hj₁_pos.symm ▸ by
      have dv := dipHour_add_two (negLit v); have hadd := normalHour_posLit_eq_negLit_add v
      exact ⟨by omega, by omega⟩)
    have hj₁_end_sub := mem_job_stays_in_negLit_fwd R sched j₁ hj₁_lt v hj₁_var ts len
      (by rw [hj₁_pos]; unfold inLitSubrange; have := dipHour_add_two (negLit v); omega)
      (fun k _ hk x hx hxv => by
        rw [show (⟨(ts.val + k) % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
            ⟨(t₀ + k) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext (hrow_ts k)] at hx
        exact hrows k hk x hx hxv) len le_rfl
    rw [show (⟨(ts.val + len) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ : Fin (P * cal.M)) = te from
        Fin.ext (hmod_ts len)] at hj₁_end_sub
    have hj₁_end : sched.pos j₁ te = normalHour (negLit v) := by
      have hr := sched.hin_row j₁ te
      rw [show (⟨te.val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
          ⟨(t₀ + len) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hte_mod, hbase_e] at hr
      rcases mem_baseRow_cases hr with hn | heq | heq
      · rcases inLitSubrange_of_inVarRange_normal hn (hj₁_var te) with hneg1 | hpos1
        · exact hneg1
        · rw [hpos1] at hj₁_end_sub; unfold inLitSubrange at hj₁_end_sub
          have := normalHour_posLit_eq_negLit_add v; omega
      · exact (mem_jobs_stay_below_top R sched j₁ hj₁_lt te (heq.symm ▸ le_refl _)).elim
      · exact (mem_jobs_stay_below_top R sched j₁ hj₁_lt te
          (by unfold inTopRange; rw [heq]; have := topV_eq_add_ten (cnfN r s); omega)).elim
    have hj_end : sched.pos j te = normalHour (posLit v) := by
      have hr := sched.hin_row j te
      rw [show (⟨te.val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
          ⟨(t₀ + len) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hte_mod, hbase_e] at hr
      rcases mem_baseRow_cases hr with hn | heq | heq
      · rcases inLitSubrange_of_inVarRange_normal hn (hv_all te) with hneg1 | hpos1
        · exact (hj₁_ne (sched.hdistinct te j₁ j (hj₁_end.trans hneg1.symm))).elim
        · exact hpos1
      · exact (mem_jobs_stay_below_top R sched j hj te (heq.symm ▸ le_refl _)).elim
      · exact (mem_jobs_stay_below_top R sched j hj te
          (by unfold inTopRange; rw [heq]; have := topV_eq_add_ten (cnfN r s); omega)).elim
    intro m hm
    have hback := mem_job_stays_in_posLit_back R sched j hj v hv_all t₀ len hT_pos
      (by rw [hj_end]; unfold inLitSubrange; have := dipHour_add_two (posLit v); omega)
      (fun k hk x hx hxv => hrows k hk.le x hx hxv) (len - m) (by omega)
    rwa [show len - (len - m) = m by omega] at hback

lemma test_row_classify {N : ℕ} (cl : Clause N) (m : ℕ) (hm : m ≤ cl.lits.length + 3) {x : ℕ}
    (hx : x ∈ (CalendarSeg.test cl).rowAt m) :
    x ∈ normalSet N ∨ (∃ l' : Fin (2 * N), x = dipHour l') ∨ inTopRange N x := by
  rw [test_rowAt_eq cl m hm] at hx
  by_cases h0 : m = 0 ∨ m = cl.lits.length + 3
  · simp only [h0, ↓reduceIte] at hx
    rcases mem_baseRow_cases hx with hn | rfl | rfl
    · exact Or.inl hn
    · exact Or.inr (Or.inr (le_refl _))
    · exact Or.inr (Or.inr (by unfold inTopRange; have := topV_eq_add_ten N; omega))
  · simp only [h0, ↓reduceIte] at hx
    by_cases hlit : m ≤ cl.lits.length
    · simp only [hlit, ↓reduceDIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hn | rfl | rfl
      · exact Or.inl hn
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inr (Or.inr (by unfold inTopRange; have := high_gt_topU cl m (by omega) (by omega); omega))
    · simp only [hlit, ↓reduceDIte] at hx
      by_cases hterm : m = cl.lits.length + 1
      · simp only [hterm, ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hn | rfl | rfl
        · exact Or.inl hn
        · exact Or.inr (Or.inr (le_refl _))
        · exact Or.inr (Or.inr (by unfold inTopRange; have := high_gt_topU cl (cl.lits.length + 1) (by omega) le_rfl; omega))
      · simp only [hterm, ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hn | rfl | rfl
        · exact Or.inl hn
        · exact Or.inr (Or.inr (by unfold inTopRange; omega))
        · exact Or.inr (Or.inr (by unfold inTopRange; omega))

/-! ## Every `test cl` segment induces a `ClauseABTrace cl` and forces a fast-job dip -/

lemma clauseSeg_forces_fast_dip {r s P : ℕ} (R : CNFRelation r s)
    (sched : PeriodicCalendarSchedule (calendarOfCNF R) P)
    (p : Fin P) (s₁ s₃ : List (CalendarSeg (cnfN r s))) (cl : Clause (cnfN r s))
    (hsplit : calendarSegsOfCNF R = s₁ ++ [.test cl] ++ s₃) :
    let cal := calendarOfCNF R
    let N := cnfN r s
    let hT_pos : 0 < P * cal.M := Nat.mul_pos sched.hP (by have := cal.hM_ge3; omega)
    let t₀ := p.val * cal.M + segListLen s₁
    ∃ (idx : Fin cl.lits.length) (j : Fin cal.rowSize),
      N ≤ j.val ∧ j.val < 2 * N ∧
      sched.pos j ⟨(t₀ + idx.val + 1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ = dipHour (cl.lits.get idx) := by
  intro cal N hT_pos t₀
  have hM_pos : 0 < cal.M := by have := cal.hM_ge3; omega
  have hrow_at : ∀ k ≤ cl.lits.length + 3,
      cal.rows ⟨(t₀ + k) % cal.M, Nat.mod_lt _ hM_pos⟩ = (CalendarSeg.test cl).rowAt k := by
    intro k hk
    have h := row_at_seg_offset R p s₁ s₃ (.test cl) hsplit k hk
    by_cases hlt : k < cl.lits.length + 3
    · simpa only [CalendarSeg.len, hlt, ↓reduceIte] using h
    · have hkeq : k = cl.lits.length + 3 := by omega
      subst hkeq
      have hlen_t : (CalendarSeg.test cl).len = cl.lits.length + 3 := rfl
      have hrow_end : (CalendarSeg.test cl).rowAt (cl.lits.length + 3) = baseRow N := by
        simp [CalendarSeg.rowAt, CalendarSeg.len]; rfl
      rw [hrow_end]
      have h' : cal.rows ⟨(t₀ + (cl.lits.length + 3)) % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow (cnfN r s) := by
        simp only [CalendarSeg.len, lt_irrefl, ↓reduceIte] at h
        exact h
      exact h'.trans rfl
  let timeOf (k : Fin (cl.lits.length + 4)) : Fin (P * cal.M) :=
    ⟨(t₀ + k.val) % (P * cal.M), Nat.mod_lt _ hT_pos⟩
  have hmod_time : ∀ k : Fin (cl.lits.length + 4),
      (timeOf k).val % cal.M = (t₀ + k.val) % cal.M :=
    fun k => Nat.mod_mod_of_dvd _ (dvd_mul_left cal.M P)
  have hmem_test : ∀ (j : Fin cal.rowSize) (k : Fin (cl.lits.length + 4)),
      sched.pos j (timeOf k) ∈ (CalendarSeg.test cl).rowAt k.val := by
    intro j k
    have hr := sched.hin_row j (timeOf k)
    rw [show (⟨(timeOf k).val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
        ⟨(t₀ + k.val) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext (hmod_time k),
        hrow_at k.val (by omega)] at hr
    exact hr
  let jA : Fin cal.rowSize := ⟨2 * N, by change 2 * N < 2 * N + 2; omega⟩
  let jB : Fin cal.rowSize := ⟨2 * N + 1, by change 2 * N + 1 < 2 * N + 2; omega⟩
  let dipped : Fin cl.lits.length → Bool := fun idx =>
    let k : Fin (cl.lits.length + 4) := ⟨idx.val + 1, by omega⟩
    let lit := cl.lits.get idx
    decide (sched.pos jA (timeOf k) = normalHour lit ∨ sched.pos jB (timeOf k) = normalHour lit)
  have hpair_top : ∀ (k : Fin (cl.lits.length + 4)) (low high : ℕ),
      low ≠ high → topU N ≤ low → topU N ≤ high →
      (CalendarSeg.test cl).rowAt k.val = normalSet N ∪ {low, high} →
      (sched.pos jA (timeOf k) = low ∧ sched.pos jB (timeOf k) = high) ∨
      (sched.pos jA (timeOf k) = high ∧ sched.pos jB (timeOf k) = low) := by
    intro k low high hne hlo hhi hreq
    have hrow_k : cal.rows ⟨(timeOf k).val % cal.M, Nat.mod_lt _ hM_pos⟩ = normalSet N ∪ {low, high} := by
      rw [show (⟨(timeOf k).val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
          ⟨(t₀ + k.val) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext (hmod_time k),
          hrow_at k.val (by omega), hreq]
    have h1 := top_jobs_occupy_topRange R sched (timeOf k) (by rw [hrow_k]; simp) hlo
    have h2 := top_jobs_occupy_topRange R sched (timeOf k) (by rw [hrow_k]; simp) hhi
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hne (h1.symm.trans h2)).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact (hne (h1.symm.trans h2)).elim
  have h0_pair : (sched.pos jA (timeOf ⟨0, by omega⟩) = topU N ∧
      sched.pos jB (timeOf ⟨0, by omega⟩) = topV N) ∨
      (sched.pos jA (timeOf ⟨0, by omega⟩) = topV N ∧
      sched.pos jB (timeOf ⟨0, by omega⟩) = topU N) :=
    hpair_top ⟨0, by omega⟩ (topU N) (topV N) (by have := topV_eq_add_ten N; omega) (le_refl _)
      (by have := topV_eq_add_ten N; omega) (by rw [test_rowAt_eq cl 0 (by omega)]; rfl)
  have hoccupy : ∀ k : Fin (cl.lits.length + 4),
      let (low, high) :=
        if k.val = 0 ∨ k.val = cl.lits.length + 3 then (topU N, topV N)
        else if h : k.val ≤ cl.lits.length then
          let idx : Fin cl.lits.length := ⟨k.val - 1, by
            have := List.length_pos_of_ne_nil cl.hne; omega⟩
          (if dipped idx then normalHour (cl.lits.get idx) else dipHour (cl.lits.get idx),
           (clauseExtraRow cl k.val).2)
        else if k.val = cl.lits.length + 1 then (topU N, (clauseExtraRow cl k.val).2)
        else (topU N + bigL N + 1, topU N + bigL N + 2)
      (sched.pos jA (timeOf k) = low ∧ sched.pos jB (timeOf k) = high) ∨
      (sched.pos jA (timeOf k) = high ∧ sched.pos jB (timeOf k) = low) := by
    intro k
    by_cases h0 : k.val = 0 ∨ k.val = cl.lits.length + 3
    · simp only [h0, ↓reduceIte]
      exact hpair_top k (topU N) (topV N) (by have := topV_eq_add_ten N; omega) (le_refl _)
        (by have := topV_eq_add_ten N; omega) (by rw [test_rowAt_eq cl k.val (by omega)]; simp only [h0, ↓reduceIte]; rfl)
    · simp only [h0, ↓reduceIte]
      by_cases hle : k.val ≤ cl.lits.length
      · simp only [hle, ↓reduceDIte]
        let idx : Fin cl.lits.length := ⟨k.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩
        let lit := cl.lits.get idx
        have hhi_gt := high_gt_topU cl k.val (by omega) (by omega)
        have hrow_k : cal.rows ⟨(timeOf k).val % cal.M, Nat.mod_lt _ hM_pos⟩ =
            normalSet N ∪ {dipHour lit, (clauseExtraRow cl k.val).2} := by
          rw [show (⟨(timeOf k).val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
              ⟨(t₀ + k.val) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext (hmod_time k),
              hrow_at k.val (by omega), test_rowAt_eq cl k.val (by omega)]
          simp only [h0, ↓reduceIte, hle, ↓reduceDIte]; rfl
        have htop_high := top_jobs_occupy_topRange R sched (timeOf k) (h := (clauseExtraRow cl k.val).2)
          (by rw [hrow_k]; exact Finset.mem_union_right _ (by simp))
          (by have := high_gt_topU cl k.val (by omega) (by omega); omega)
        have hAB_ne : sched.pos jA (timeOf k) ≠ sched.pos jB (timeOf k) := fun e => by
          have := congrArg Fin.val (sched.hdistinct (timeOf k) jA jB e); simp [jA, jB] at this
        have hnorm_or_dip : ∀ j : Fin cal.rowSize, j = jA ∨ j = jB →
            sched.pos j (timeOf k) ≠ (clauseExtraRow cl k.val).2 →
            sched.pos j (timeOf k) = normalHour lit ∨ sched.pos j (timeOf k) = dipHour lit := by
          intro j hj hne_h
          have hjm : sched.pos j (timeOf k) ∈ normalSet N ∪ {dipHour lit, (clauseExtraRow cl k.val).2} := by
            have hr := hmem_test j k; rw [test_rowAt_eq cl k.val (by omega)] at hr
            simp only [h0, ↓reduceIte, hle, ↓reduceDIte] at hr; exact hr
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hjm
          rcases hjm with hn | hdip | hhi
          · left
            obtain ⟨l', hl'⟩ := mem_normalSet_iff.mp hn
            by_contra hne_lit
            have hl'_ne : l' ≠ lit := fun e => hne_lit (by rw [← hl', e])
            have hrow0 : cal.rows ⟨(timeOf ⟨0, by omega⟩).val % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N := by
              rw [show (⟨(timeOf ⟨0, by omega⟩).val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
                  ⟨(t₀ + 0) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext (hmod_time ⟨0, by omega⟩),
                  hrow_at 0 (by omega), test_rowAt_eq cl 0 (by omega)]
              simp only [true_or, ↓reduceIte]; rfl
            obtain ⟨j₀, hj₀_pos⟩ := schedule_surj_row R sched (timeOf ⟨0, by omega⟩) (by
              rw [hrow0, baseRow]; exact Finset.mem_union_left _ (mem_normalSet_iff.mpr ⟨l', rfl⟩))
            have hj₀_mem : j₀.val < 2 * N := by
              by_contra hge
              have hcases : j₀ = jA ∨ j₀ = jB := by
                have := j₀.isLt; change j₀.val < 2 * N + 2 at this
                by_cases hA : j₀.val = 2 * N
                · exact Or.inl (Fin.ext hA)
                · exact Or.inr (Fin.ext (by dsimp only [jB]; omega))
              have hlt_u : normalHour l' < topU N := by
                have h := normalHour_lt_topU l'; omega
              have hv : topV N = topU N + 10 := topV_eq_add_ten N
              rcases hcases with rfl | rfl <;> rcases h0_pair with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
                (try rw [ha] at hj₀_pos) <;> (try rw [hb] at hj₀_pos) <;> omega
            have hrow_end : cal.rows ⟨(t₀ + (cl.lits.length + 3)) % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N := by
              have h := hrow_at (cl.lits.length + 3) le_rfl
              rw [h, test_rowAt_eq cl (cl.lits.length + 3) le_rfl]
              simp only [or_true, ↓reduceIte]; rfl
            let w : Fin N := ⟨l'.val / 2, Nat.div_lt_of_lt_mul l'.isLt⟩
            have hj₀_var := mem_jobs_stay_in_varRange R sched j₀ hj₀_mem w (timeOf ⟨0, by omega⟩)
              (by rw [hj₀_pos]; exact normalHour_inVarRange l')
            have hrow_s' : cal.rows ⟨t₀ % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N := by
              have h := hrow_at 0 (by omega)
              simp only [add_zero] at h
              rw [h, test_rowAt_eq cl 0 (by omega)]
              simp only [true_or, ↓reduceIte]; rfl
            have hstay := var_job_stays_in_litSubrange R sched j₀ hj₀_mem w hj₀_var
              t₀ (cl.lits.length + 3) hT_pos hrow_s' hrow_end
              (fun m hm x hx _ => by
                rw [hrow_at m hm] at hx
                exact test_row_classify cl m hm hx)
              l' (by
                have ht0_eq : (⟨t₀ % (P * cal.M), Nat.mod_lt _ hT_pos⟩ : Fin (P * cal.M)) = timeOf ⟨0, by omega⟩ :=
                  Fin.ext (by dsimp only [timeOf]; rw [add_zero])
                rwa [ht0_eq]) k.val (by omega)
            have htk_eq : (⟨(t₀ + k.val) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ : Fin (P * cal.M)) = timeOf k := rfl
            rw [htk_eq] at hstay
            have hj₀_k := hmem_test j₀ k
            rw [test_rowAt_eq cl k.val (by omega)] at hj₀_k
            simp only [h0, ↓reduceIte, hle, ↓reduceDIte, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton] at hj₀_k
            have hj₀_eq : sched.pos j₀ (timeOf k) = normalHour l' := by
              rcases hj₀_k with hnj | hdj | hhj
              · obtain ⟨l'', hl''⟩ := mem_normalSet_iff.mp hnj
                by_cases heq : l'' = l'
                · rw [← hl'', heq]
                · have hsub1 : inLitSubrange l'' (sched.pos j₀ (timeOf k)) := by
                    rw [← hl'']; unfold inLitSubrange; have := dipHour_add_two l''; omega
                  have hg := inLitSubrange_gap heq hsub1 hstay
                  have := dipHour_add_two l''; have := hstay.1; have := hstay.2
                  rcases hg with g | g <;> omega
              · have hdj' : sched.pos j₀ (timeOf k) = dipHour lit := hdj
                have hsub1 : inLitSubrange lit (sched.pos j₀ (timeOf k)) := by
                  rw [hdj']; unfold inLitSubrange; have := dipHour_add_two lit; omega
                have hg := inLitSubrange_gap hl'_ne.symm hsub1 hstay
                have := dipHour_add_two lit; have := hstay.1; have := hstay.2
                rcases hg with g | g <;> omega
              · exact (mem_jobs_stay_below_top R sched j₀ hj₀_mem (timeOf k)
                  (by
                    change topU (cnfN r s) ≤ sched.pos j₀ (timeOf k)
                    rw [hhj]
                    have := high_gt_topU cl k.val (by omega) (by omega)
                    omega)).elim
            have hsame := sched.hdistinct (timeOf k) j₀ j (hj₀_eq.trans hl')
            rcases hj with rfl | rfl <;> (have := congrArg Fin.val hsame; simp [jA, jB] at this; omega)
          · right; exact hdip
          · exact (hne_h hhi).elim
        have hfin_k : (⟨idx.val + 1, by omega⟩ : Fin (cl.lits.length + 4)) = k := Fin.ext (by dsimp only [idx]; omega)
        rcases htop_high with hAh | hBh
        · have hB_nd := hnorm_or_dip jB (Or.inr rfl) (hAh ▸ hAB_ne.symm)
          by_cases hd : dipped idx = true
          · rw [ite_eq_left hd]; right; refine ⟨hAh, ?_⟩
            have hd' : sched.pos jA (timeOf ⟨idx.val + 1, by omega⟩) = normalHour lit ∨
                sched.pos jB (timeOf ⟨idx.val + 1, by omega⟩) = normalHour lit := of_decide_eq_true hd
            rw [hfin_k] at hd'
            rcases hd' with hA_n | hB_n
            · have h1 := normalHour_lt_topU lit
              have h2 := high_gt_topU cl k.val (by omega) (by omega)
              have heq : (clauseExtraRow cl k.val).2 = normalHour lit := hAh.symm.trans hA_n
              omega
            · exact hB_n
          · rw [ite_eq_right hd]; right; refine ⟨hAh, ?_⟩
            rcases hB_nd with hB_n | hB_d
            · exfalso; exact hd (decide_eq_true (by rw [hfin_k]; exact Or.inr hB_n))
            · exact hB_d
        · have hA_nd := hnorm_or_dip jA (Or.inl rfl) (hBh ▸ hAB_ne)
          by_cases hd : dipped idx = true
          · rw [ite_eq_left hd]; left; refine ⟨?_, hBh⟩
            have hd' : sched.pos jA (timeOf ⟨idx.val + 1, by omega⟩) = normalHour lit ∨
                sched.pos jB (timeOf ⟨idx.val + 1, by omega⟩) = normalHour lit := of_decide_eq_true hd
            rw [hfin_k] at hd'
            rcases hd' with hA_n | hB_n
            · exact hA_n
            · have h1 := normalHour_lt_topU lit
              have h2 := high_gt_topU cl k.val (by omega) (by omega)
              have heq : (clauseExtraRow cl k.val).2 = normalHour lit := hBh.symm.trans hB_n
              omega
          · rw [ite_eq_right hd]; left; refine ⟨?_, hBh⟩
            rcases hA_nd with hA_n | hA_d
            · exfalso; exact hd (decide_eq_true (by rw [hfin_k]; exact Or.inl hA_n))
            · exact hA_d
      · simp only [hle, ↓reduceDIte]
        by_cases hterm : k.val = cl.lits.length + 1
        · simp only [hterm, ↓reduceIte]
          have hhi : topU N + 10 < (clauseExtraRow cl (cl.lits.length + 1)).2 :=
            high_gt_topU cl (cl.lits.length + 1) (by omega) le_rfl
          have hkpos := List.length_pos_of_ne_nil cl.hne
          exact hpair_top k (topU N) (clauseExtraRow cl (cl.lits.length + 1)).2
            (by omega) (le_refl _) (by omega) (by
              rw [test_rowAt_eq cl k.val (by omega), hterm]
              simp only [show ¬(cl.lits.length + 1 = 0 ∨ cl.lits.length + 1 = cl.lits.length + 3) by omega,
                ↓reduceIte, show ¬(cl.lits.length + 1 ≤ cl.lits.length) by omega, ↓reduceDIte]; rfl)
        · simp only [hterm, ↓reduceIte]
          exact hpair_top k (topU N + bigL N + 1) (topU N + bigL N + 2) (by omega) (by omega) (by omega) (by
            rw [test_rowAt_eq cl k.val (by omega)]
            simp only [h0, ↓reduceIte, hle, ↓reduceDIte, hterm]; rfl)
  let tr : ClauseABTrace cl := {
    dipped := dipped
    a := fun k => sched.pos jA (timeOf k)
    b := fun k => sched.pos jB (timeOf k)
    hoccupy := hoccupy
    hstep := fun k => by
      have hnext : (⟨((timeOf ⟨k.val, by omega⟩).val + 1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ :
          Fin (P * cal.M)) = timeOf ⟨k.val + 1, by omega⟩ := Fin.ext (next_mod_succ hT_pos)
      have hA := sched.hascent jA (timeOf ⟨k.val, by omega⟩)
      have hB := sched.hascent jB (timeOf ⟨k.val, by omega⟩)
      rw [hnext] at hA hB
      have haA : cal.ascents jA = bigL N := by
        change calendarAscents N jA = bigL N; unfold calendarAscents; simp only [jA]
        simp [show ¬(2 * N < N) by have := Nat.le_of_lt R.hpos; omega]
      have haB : cal.ascents jB = bigL N + 1 := by
        change calendarAscents N jB = bigL N + 1; unfold calendarAscents; simp only [jB]
        simp [show ¬(2 * N + 1 < N) by omega, show ¬(2 * N + 1 < 2 * N) by omega]
      exact ⟨by rwa [haA] at hA, by rwa [haB] at hB⟩ }
  obtain ⟨idx, hidx_dip⟩ := clauseTest_sound cl tr
  let lit := cl.lits.get idx
  let k : Fin (cl.lits.length + 4) := ⟨idx.val + 1, by omega⟩
  have hdip_in_row : dipHour lit ∈ cal.rows ⟨(timeOf k).val % cal.M, Nat.mod_lt _ hM_pos⟩ := by
    rw [show (⟨(timeOf k).val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
        ⟨(t₀ + k.val) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext (hmod_time k),
        hrow_at k.val (by omega), test_rowAt_eq cl k.val (by omega)]
    have h0k : ¬(k.val = 0 ∨ k.val = cl.lits.length + 3) := by have := idx.isLt; dsimp only [k]; omega
    have hlek : k.val ≤ cl.lits.length := by have := idx.isLt; dsimp only [k]; omega
    simp only [h0k, ↓reduceIte, hlek, ↓reduceDIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    have hfin : (⟨k.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩ : Fin cl.lits.length) = idx :=
      Fin.ext (by dsimp only [k]; omega)
    exact Or.inr (Or.inl (by rw [hfin]))
  obtain ⟨j, hj_dip⟩ := schedule_surj_row R sched (timeOf k) hdip_in_row
  have hj_lt : j.val < 2 * N := by
    by_contra hge
    have hocc_k := hoccupy k
    have h0k : ¬(k.val = 0 ∨ k.val = cl.lits.length + 3) := by have := idx.isLt; dsimp only [k]; omega
    have hlek : k.val ≤ cl.lits.length := by have := idx.isLt; dsimp only [k]; omega
    simp only [h0k, ↓reduceIte, hlek, ↓reduceDIte] at hocc_k
    have hfin : (⟨k.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩ : Fin cl.lits.length) = idx :=
      Fin.ext (by dsimp only [k]; omega)
    have hj_cases : j = jA ∨ j = jB := by
      have hlt := j.isLt; change j.val < 2 * N + 2 at hlt
      by_cases hA : j.val = 2 * N
      · exact Or.inl (Fin.ext hA)
      · exact Or.inr (Fin.ext (by dsimp only [jB]; omega))
    have hd_lt_n := dipHour_add_two lit
    have hd_lt_u := normalHour_lt_topU lit
    have hh_gt := high_gt_topU cl k.val (by dsimp only [k]; omega) (by dsimp only [k]; omega)
    have hidx_dip' : dipped idx = true := hidx_dip
    have hocc_k' : (sched.pos jA (timeOf k) = normalHour lit ∧ sched.pos jB (timeOf k) = (clauseExtraRow cl k.val).2) ∨
        (sched.pos jA (timeOf k) = (clauseExtraRow cl k.val).2 ∧ sched.pos jB (timeOf k) = normalHour lit) := by
      rw [hfin] at hocc_k
      dsimp only [lit]
      rwa [hidx_dip', ite_eq_left rfl] at hocc_k
    rcases hj_cases with rfl | rfl <;> rcases hocc_k' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha] at hj_dip; omega
    · rw [ha] at hj_dip; omega
    · rw [hb] at hj_dip; omega
    · rw [hb] at hj_dip; omega
  have hj_fast : N ≤ j.val := by
    by_contra hslow
    have ha1 : (calendarOfCNF R).ascents j ≤ 1 := by
      change calendarAscents N j ≤ 1; unfold calendarAscents; split_ifs <;> omega
    have hstep : sched.pos j (timeOf ⟨k.val + 1, by have := idx.isLt; dsimp only [k]; omega⟩) ≤ dipHour lit + 1 := by
      have hs := sched.hascent j (timeOf k)
      have hnext : (⟨((timeOf k).val + 1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ :
          Fin (P * cal.M)) = timeOf ⟨k.val + 1, by have := idx.isLt; dsimp only [k]; omega⟩ := Fin.ext (next_mod_succ hT_pos)
      rw [hnext, hj_dip] at hs
      omega
    have hrow_s' : cal.rows ⟨t₀ % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N := by
      have h := hrow_at 0 (by omega); simp only [add_zero] at h
      rw [h, test_rowAt_eq cl 0 (by omega)]; simp only [true_or, ↓reduceIte]; rfl
    have hrow_e' : cal.rows ⟨(t₀ + (cl.lits.length + 3)) % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N := by
      have h := hrow_at (cl.lits.length + 3) le_rfl
      rw [h, test_rowAt_eq cl (cl.lits.length + 3) le_rfl]; simp only [or_true, ↓reduceIte]; rfl
    let w : Fin N := ⟨lit.val / 2, Nat.div_lt_of_lt_mul lit.isLt⟩
    have hj_var : ∀ τ, inVarRange w (sched.pos j τ) :=
      mem_jobs_stay_in_varRange R sched j hj_lt w (timeOf k) (by rw [hj_dip]; exact dipHour_inVarRange lit)
    have hts_var := hj_var (timeOf ⟨0, by omega⟩)
    have hts_row : sched.pos j (timeOf ⟨0, by omega⟩) ∈ baseRow N := by
      have h := hmem_test j ⟨0, by omega⟩
      rw [test_rowAt_eq cl 0 (by omega)] at h; simp only [true_or, ↓reduceIte] at h; exact h
    have hts_lit : ∃ l₀ : Fin (2 * N), sched.pos j (timeOf ⟨0, by omega⟩) = normalHour l₀ := by
      rcases mem_baseRow_cases hts_row with hn | heq | heq
      · obtain ⟨l₀, hl₀⟩ := mem_normalSet_iff.mp hn; exact ⟨l₀, hl₀.symm⟩
      · exact (mem_jobs_stay_below_top R sched j hj_lt (timeOf ⟨0, by omega⟩)
          (by change topU N ≤ sched.pos j (timeOf ⟨0, by omega⟩); rw [heq])).elim
      · exact (mem_jobs_stay_below_top R sched j hj_lt (timeOf ⟨0, by omega⟩)
          (by change topU N ≤ sched.pos j (timeOf ⟨0, by omega⟩); rw [heq]
              have := topV_eq_add_ten N; omega)).elim
    obtain ⟨l₀, hl₀⟩ := hts_lit
    have hstay_j : ∀ (m : ℕ) (hm : m ≤ cl.lits.length + 3),
        inLitSubrange l₀ (sched.pos j (timeOf ⟨m, by omega⟩)) := fun m hm => by
      have h := var_job_stays_in_litSubrange R sched j hj_lt w hj_var t₀ (cl.lits.length + 3)
        hT_pos hrow_s' hrow_e' (fun q hq x hx _ => by rw [hrow_at q hq] at hx; exact test_row_classify cl q hq hx)
        l₀ (by
          have ht0_eq : (⟨t₀ % (P * cal.M), Nat.mod_lt _ hT_pos⟩ : Fin (P * cal.M)) = timeOf ⟨0, by omega⟩ :=
            Fin.ext (by dsimp only [timeOf]; rw [add_zero])
          rwa [ht0_eq]) m hm
      exact h
    have hl₀_eq : l₀ = lit := by
      by_contra hne
      have hk_sub := hstay_j k.val (by have := idx.isLt; dsimp only [k]; omega)
      rw [hj_dip] at hk_sub
      have hlit_sub : inLitSubrange lit (dipHour lit) := by
        unfold inLitSubrange; have := dipHour_add_two lit; omega
      rcases inLitSubrange_gap hne hk_sub hlit_sub with g | g <;> omega
    subst hl₀_eq
    have hnext_sub := hstay_j (k.val + 1) (by have := idx.isLt; dsimp only [k]; omega)
    have hr_next := hmem_test j ⟨k.val + 1, by have := idx.isLt; dsimp only [k]; omega⟩
    rw [test_rowAt_eq cl (k.val + 1) (by have := idx.isLt; dsimp only [k]; omega)] at hr_next
    have h0n : ¬(k.val + 1 = 0 ∨ k.val + 1 = cl.lits.length + 3) := by have := idx.isLt; dsimp only [k]; omega
    simp only [h0n, ↓reduceIte] at hr_next
    have hd_add := dipHour_add_two lit
    have hd_lt_u := normalHour_lt_topU lit
    by_cases hlen_next : k.val + 1 ≤ cl.lits.length
    · simp only [hlen_next, ↓reduceDIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr_next
      rcases hr_next with hn | hdip' | hhi'
      · obtain ⟨l', hl'⟩ := mem_normalSet_iff.mp hn
        by_cases heq : l' = lit
        · rw [← hl', heq] at hstep; omega
        · have hl'_sub : inLitSubrange l' (sched.pos j (timeOf ⟨k.val + 1, by have := idx.isLt; dsimp only [k]; omega⟩)) := by
            rw [← hl']; unfold inLitSubrange; have := dipHour_add_two l'; omega
          rcases inLitSubrange_gap heq hl'_sub hnext_sub with g | g <;> omega
      · have hidx_ne : (⟨k.val + 1 - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩ : Fin cl.lits.length) ≠ idx :=
          fun e => by have := congrArg Fin.val e; dsimp only [k] at this; omega
        let lit' := cl.lits.get ⟨k.val + 1 - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩
        have hl'_ne : lit' ≠ lit :=
          fun e => hidx_ne ((List.nodup_iff_injective_get.mp cl.hnodup) e)
        have hl'_sub : inLitSubrange lit'
            (sched.pos j (timeOf ⟨k.val + 1, by have := idx.isLt; dsimp only [k]; omega⟩)) := by
          have hd' : sched.pos j (timeOf ⟨k.val + 1, by have := idx.isLt; dsimp only [k]; omega⟩) = dipHour lit' := hdip'
          rw [hd']; unfold inLitSubrange; have := dipHour_add_two lit'; omega
        rcases inLitSubrange_gap hl'_ne hl'_sub hnext_sub with g | g <;> omega
      · have hhi := high_gt_topU cl (k.val + 1) (by omega) (by omega)
        have hs := hnext_sub.2; rw [hhi'] at hs; omega
    · have hterm_n : k.val + 1 = cl.lits.length + 1 := by
        have hlt_i := idx.isLt; have hk_eq : k.val = idx.val + 1 := rfl; omega
      have htk_eq : (⟨k.val + 1, by have := idx.isLt; dsimp only [k]; omega⟩ : Fin (cl.lits.length + 4)) =
          ⟨cl.lits.length + 1, by omega⟩ := Fin.ext hterm_n
      rw [htk_eq] at hstep hnext_sub
      simp only [hterm_n, ↓reduceIte, show ¬(cl.lits.length + 1 ≤ cl.lits.length) by omega,
        ↓reduceDIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr_next
      rcases hr_next with hn | hu | hhi'
      · obtain ⟨l', hl'⟩ := mem_normalSet_iff.mp hn
        by_cases heq : l' = lit
        · rw [← hl', heq] at hstep; omega
        · have hl'_sub : inLitSubrange l' (sched.pos j (timeOf ⟨cl.lits.length + 1, by omega⟩)) := by
            rw [← hl']; unfold inLitSubrange; have := dipHour_add_two l'; omega
          rcases inLitSubrange_gap heq hl'_sub hnext_sub with g | g <;> omega
      · have hs := hnext_sub.2; rw [hu] at hs; omega
      · have hhi := high_gt_topU cl (cl.lits.length + 1) (by omega) le_rfl
        have hs := hnext_sub.2; rw [hhi'] at hs; omega
  exact ⟨idx, j, hj_fast, hj_lt, by
    simpa only [timeOf, k, add_assoc] using hj_dip⟩

/-! ## Soundness & Full Section 2 Equivalence -/

theorem calendarOfCNF_sound {r s P : ℕ} (R : CNFRelation r s) (hP : 1 ≤ P)
    (sched : PeriodicCalendarSchedule (calendarOfCNF R) P) : HasBoolCycle R := by
  let cal := calendarOfCNF R
  let N := cnfN r s
  have hM_pos : 0 < cal.M := by have := cal.hM_ge3; omega
  have hT_pos : 0 < P * cal.M := Nat.mul_pos hP hM_pos
  -- Step 1: every memory job stays in one variable range for all time.
  have hmem_var : ∀ j : Fin cal.rowSize, j.val < 2 * N →
      ∃ v : Fin N, ∀ t : Fin (P * cal.M), inVarRange v (sched.pos j t) := by
    intro j hj
    have hr0 := sched.hin_row j ⟨0, hT_pos⟩
    simp only [Nat.zero_mod, calendarOfCNF_row_zero R] at hr0
    rcases mem_baseRow_cases hr0 with hn | heq | heq
    · obtain ⟨v, hv⟩ := normalSet_subset_ranges hn
      exact ⟨v, mem_jobs_stay_in_varRange R sched j hj v ⟨0, hT_pos⟩ hv⟩
    · exact (mem_jobs_stay_below_top R sched j hj ⟨0, hT_pos⟩ (heq.symm ▸ le_refl _)).elim
    · exact (mem_jobs_stay_below_top R sched j hj ⟨0, hT_pos⟩
        (by unfold inTopRange; have := topV_eq_add_ten (cnfN r s); rw [heq]; omega)).elim
  choose varOf hvarOf using fun j : Fin (2 * N) =>
    hmem_var ⟨j.val, by change j.val < 2 * N + 2; omega⟩ j.isLt
  -- Step 2: phase one forces a fast job in every variable range → bijection fast jobs ↔ Fin N.
  have hfast_surj : Function.Surjective (fun i : Fin N => varOf ⟨N + i.val, by omega⟩) := by
    intro v
    have hv_mem : (CalendarSeg.test (varTestClause v) : CalendarSeg N) ∈ calendarSegsOfCNF R := by
      have h1 : (CalendarSeg.test (varTestClause v) : CalendarSeg N) ∈ stage1Segs N :=
        List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
      have hb : (CalendarSeg.test (varTestClause v) : CalendarSeg N) ∈ calendarBodySegs R := by
        unfold calendarBodySegs
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ h1))))
      unfold calendarSegsOfCNF; split_ifs
      · exact hb
      · exact List.mem_append_left _ hb
    obtain ⟨s₁, s₃, hsplit⟩ := split_of_mem hv_mem
    obtain ⟨idx, j, hlo, hhi, hdip⟩ :=
      clauseSeg_forces_fast_dip R sched ⟨0, by omega⟩ s₁ s₃ (varTestClause v) hsplit
    have hidx_v : (⟨((varTestClause v).lits.get idx).val / 2,
        Nat.div_lt_of_lt_mul ((varTestClause v).lits.get idx).isLt⟩ : Fin N) = v := by
      have hlt2 : idx.val < 2 := by have := idx.isLt; simp [varTestClause] at this; exact this
      apply Fin.ext; dsimp only
      interval_cases h : idx.val
      · have hlit : (varTestClause v).lits.get idx = negLit v := by
          have : idx = ⟨0, by simp [varTestClause]⟩ := Fin.ext h
          rw [this]; rfl
        rw [hlit]; simp
      · have hlit : (varTestClause v).lits.get idx = posLit v := by
          have : idx = ⟨1, by simp [varTestClause]⟩ := Fin.ext h
          rw [this]; rfl
        rw [hlit]; simp; omega
    refine ⟨⟨j.val - N, by omega⟩, ?_⟩
    dsimp only
    have hj_eq : (⟨N + (j.val - N), by omega⟩ : Fin (2 * N)) = ⟨j.val, hhi⟩ := Fin.ext (by dsimp only; omega)
    rw [hj_eq]
    have hv1 := hvarOf ⟨j.val, hhi⟩ ⟨(0 * cal.M + segListLen s₁ + idx.val + 1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩
    rw [hdip] at hv1
    have hv2 := hidx_v ▸ dipHour_inVarRange ((varTestClause v).lits.get idx)
    by_contra hne
    rcases inVarRange_disjoint hne hv1 hv2 with g | g <;> omega
  have hfast_bij : Function.Bijective (fun i : Fin N => varOf ⟨N + i.val, by omega⟩) :=
    ⟨Finite.injective_iff_surjective.mpr hfast_surj, hfast_surj⟩
  let fastIdx : Fin N → Fin cal.rowSize := fun v =>
    let i := Function.surjInv hfast_surj v
    ⟨N + i.val, by change N + i.val < 2 * N + 2; omega⟩
  have hfastIdx_lt : ∀ v, (fastIdx v).val < 2 * N := fun v => by dsimp only [fastIdx]; omega
  have hfastIdx_var : ∀ v t, inVarRange v (sched.pos (fastIdx v) t) := fun v t => by
    have h := hvarOf ⟨N + (Function.surjInv hfast_surj v).val, by omega⟩ t
    have hv : varOf ⟨N + (Function.surjInv hfast_surj v).val, by omega⟩ = v := Function.surjInv_eq hfast_surj v
    rw [hv] at h; exact h
  have hfastIdx_uniq : ∀ (v : Fin N) (j : Fin cal.rowSize), N ≤ j.val → j.val < 2 * N →
      inVarRange v (sched.pos j ⟨0, hT_pos⟩) → j = fastIdx v := by
    intro v j hlo hhi hvj
    have h1 := hvarOf ⟨j.val, hhi⟩ ⟨0, hT_pos⟩
    have hv_eq : varOf ⟨j.val, hhi⟩ = v := by
      by_contra hne
      have h1' : inVarRange (varOf ⟨j.val, hhi⟩) (sched.pos j ⟨0, hT_pos⟩) := h1
      rcases inVarRange_disjoint hne h1' hvj with g | g
      · have := hvj.1; have := h1'.1; omega
      · have := h1'.1; have := hvj.1; omega
    have hv_eq' : (fun i : Fin N => varOf ⟨N + i.val, by omega⟩) ⟨j.val - N, by omega⟩ =
        (fun i : Fin N => varOf ⟨N + i.val, by omega⟩) (Function.surjInv hfast_surj v) := by
      dsimp only
      rw [show (⟨N + (j.val - N), by omega⟩ : Fin (2 * N)) = ⟨j.val, hhi⟩ from Fin.ext (by dsimp only; omega),
          hv_eq, Function.surjInv_eq hfast_surj v]
    have hi_eq := hfast_bij.1 hv_eq'
    exact Fin.ext (by have := congrArg Fin.val hi_eq; dsimp only [fastIdx] at this ⊢; omega)
  -- Decoded assignment at any time t: true iff fastIdx v sits at posLit v.
  let assignAt (t : Fin (P * cal.M)) (v : Fin N) : Bool :=
    decide (sched.pos (fastIdx v) t = normalHour (posLit v))
  have hfast_at_base : ∀ (t : Fin (P * cal.M)) (v : Fin N),
      cal.rows ⟨t.val % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N →
      sched.pos (fastIdx v) t =
        if assignAt t v then normalHour (posLit v) else normalHour (negLit v) := by
    intro t v hbase
    have hr := sched.hin_row (fastIdx v) t
    rw [hbase] at hr
    rcases mem_baseRow_cases hr with hn | heq | heq
    · rcases inLitSubrange_of_inVarRange_normal hn (hfastIdx_var v t) with hneg | hpos
      · have hne : normalHour (negLit v) ≠ normalHour (posLit v) := by
          have := normalHour_posLit_eq_negLit_add v; omega
        simp [assignAt, hneg, hne]
      · simp [assignAt, hpos]
    · exact (mem_jobs_stay_below_top R sched (fastIdx v) (hfastIdx_lt v) t (heq.symm ▸ le_refl _)).elim
    · exact (mem_jobs_stay_below_top R sched (fastIdx v) (hfastIdx_lt v) t
        (by unfold inTopRange; rw [heq]; change topU (cnfN r s) ≤ topV (cnfN r s); have := topV_eq_add_ten (cnfN r s); omega)).elim
  -- Single non-update segment preserves assignAt v!
  have hseg_preserves : ∀ (p : Fin P) (s₁ s₃ : List (CalendarSeg N)) (seg : CalendarSeg N)
      (hsplit : calendarSegsOfCNF R = s₁ ++ [seg] ++ s₃) (v : Fin N),
      (∀ u, seg = .update u → u ≠ v) →
      assignAt ⟨(p.val * cal.M + segListLen s₁ + seg.len) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ v =
      assignAt ⟨(p.val * cal.M + segListLen s₁) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ v := by
    intro p s₁ s₃ seg hsplit v hnot_upd
    let t_s : Fin (P * cal.M) := ⟨(p.val * cal.M + segListLen s₁) % (P * cal.M), Nat.mod_lt _ hT_pos⟩
    let t_e : Fin (P * cal.M) := ⟨(p.val * cal.M + segListLen s₁ + seg.len) % (P * cal.M), Nat.mod_lt _ hT_pos⟩
    have hpos_seg : 0 < seg.len := by cases seg <;> simp [CalendarSeg.len]
    have hbase_s : cal.rows ⟨t_s.val % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N := by
      have hm : t_s.val % cal.M = (p.val * cal.M + segListLen s₁ + 0) % cal.M := by
        dsimp only [t_s]; rw [Nat.mod_mod_of_dvd _ (dvd_mul_left cal.M P), add_zero]
      rw [show (⟨t_s.val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
          ⟨(p.val * cal.M + segListLen s₁ + 0) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hm,
          row_at_seg_offset R p s₁ s₃ seg hsplit 0 hpos_seg.le]
      simp only [hpos_seg, ↓reduceIte, seg_row0_eq_baseRow]; rfl
    have hbase_e : cal.rows ⟨t_e.val % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N := by
      have hm : t_e.val % cal.M = (p.val * cal.M + segListLen s₁ + seg.len) % cal.M :=
        Nat.mod_mod_of_dvd _ (dvd_mul_left cal.M P)
      rw [show (⟨t_e.val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
          ⟨(p.val * cal.M + segListLen s₁ + seg.len) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hm,
          row_at_seg_offset R p s₁ s₃ seg hsplit seg.len le_rfl]
      simp only [lt_irrefl, ↓reduceIte]; rfl
    have hrows_cls : ∀ m : ℕ, m ≤ seg.len →
        ∀ x ∈ cal.rows ⟨(p.val * cal.M + segListLen s₁ + m) % cal.M, Nat.mod_lt _ hM_pos⟩,
        inVarRange v x →
        x ∈ normalSet N ∨ (∃ l' : Fin (2 * N), x = dipHour l') ∨ inTopRange N x := by
      intro m hm x hx hxv
      rw [row_at_seg_offset R p s₁ s₃ seg hsplit m hm] at hx
      by_cases hmlt : m < seg.len
      · simp only [hmlt, ↓reduceIte] at hx
        cases seg with
        | pad =>
            have hm0 : m = 0 := by change m < 1 at hmlt; omega
            subst hm0; rw [seg_row0_eq_baseRow] at hx
            rcases mem_baseRow_cases hx with hn | rfl | rfl
            · exact Or.inl hn
            · exact Or.inr (Or.inr (le_refl _))
            · exact Or.inr (Or.inr (by unfold inTopRange; change topU (cnfN r s) ≤ topV (cnfN r s); have := topV_eq_add_ten (cnfN r s); omega))
        | test cl => exact test_row_classify cl m (by change m < cl.lits.length + 3 at hmlt; omega) hx
        | update u =>
            have huv : u ≠ v := hnot_upd u rfl
            have hm20 : m < 20 := hmlt
            have hrow : (CalendarSeg.update u).rowAt m =
                ((normalSet N).erase (normalHour (posLit u))) ∪ {updateUpper u m, topU N, topV N} := by
              simp [CalendarSeg.rowAt, CalendarSeg.len, CalendarSeg.rows, updateRows, hm20]
            rw [hrow] at hx
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with ⟨_, hn⟩ | rfl | rfl | rfl
            · exact Or.inl hn
            · have hb := updateUpper_bounds u m hm20
              have du := dipHour_add_two (negLit u)
              exfalso; rcases inVarRange_disjoint huv ⟨by omega, hb.2⟩ hxv with g | g <;> omega
            · exact Or.inr (Or.inr (le_refl _))
            · exact Or.inr (Or.inr (by unfold inTopRange; change topU (cnfN r s) ≤ topV (cnfN r s); have := topV_eq_add_ten (cnfN r s); omega))
      · simp only [hmlt, ↓reduceIte] at hx
        rcases mem_baseRow_cases hx with hn | rfl | rfl
        · exact Or.inl hn
        · exact Or.inr (Or.inr (le_refl _))
        · exact Or.inr (Or.inr (by unfold inTopRange; change topU (cnfN r s) ≤ topV (cnfN r s); have := topV_eq_add_ten (cnfN r s); omega))
    have hs_eq := hfast_at_base t_s v hbase_s
    have he_eq := hfast_at_base t_e v hbase_e
    have hbase_s0 : cal.rows ⟨(p.val * cal.M + segListLen s₁) % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N := by
      have hm : (p.val * cal.M + segListLen s₁) % cal.M = t_s.val % cal.M := by
        dsimp only [t_s]; exact (Nat.mod_mod_of_dvd _ (dvd_mul_left cal.M P)).symm
      rw [show (⟨(p.val * cal.M + segListLen s₁) % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
          ⟨t_s.val % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hm]
      exact hbase_s
    have hbase_e0 : cal.rows ⟨(p.val * cal.M + segListLen s₁ + seg.len) % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N := by
      have hm : (p.val * cal.M + segListLen s₁ + seg.len) % cal.M = t_e.val % cal.M := by
        dsimp only [t_e]; exact (Nat.mod_mod_of_dvd _ (dvd_mul_left cal.M P)).symm
      rw [show (⟨(p.val * cal.M + segListLen s₁ + seg.len) % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
          ⟨t_e.val % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hm]
      exact hbase_e
    cases hval : assignAt t_s v
    · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hs_eq
      have hst := var_job_stays_in_litSubrange R sched (fastIdx v) (hfastIdx_lt v) v (hfastIdx_var v)
        (p.val * cal.M + segListLen s₁) seg.len hT_pos hbase_s0 hbase_e0 hrows_cls (negLit v) hs_eq seg.len le_rfl
      change inLitSubrange (negLit v) (sched.pos (fastIdx v) t_e) at hst
      rw [he_eq] at hst
      cases hve : assignAt t_e v
      · rfl
      · simp only [hve, ↓reduceIte] at hst; unfold inLitSubrange at hst
        have := normalHour_posLit_eq_negLit_add v; have := dipHour_add_two (negLit v); omega
    · simp only [hval, ↓reduceIte] at hs_eq
      have hst := var_job_stays_in_litSubrange R sched (fastIdx v) (hfastIdx_lt v) v (hfastIdx_var v)
        (p.val * cal.M + segListLen s₁) seg.len hT_pos hbase_s0 hbase_e0 hrows_cls (posLit v) hs_eq seg.len le_rfl
      change inLitSubrange (posLit v) (sched.pos (fastIdx v) t_e) at hst
      rw [he_eq] at hst
      cases hve : assignAt t_e v
      · simp only [hve, Bool.false_eq_true, ↓reduceIte] at hst; unfold inLitSubrange at hst
        have := normalHour_posLit_eq_negLit_add v; have := dipHour_add_two (posLit v); omega
      · rfl
  -- Extend preservation to any sublist not containing `update v`.
  have hsegList_preserves : ∀ (p : Fin P) (pre mid post : List (CalendarSeg N))
      (hsplit : calendarSegsOfCNF R = pre ++ mid ++ post) (v : Fin N),
      CalendarSeg.update v ∉ mid →
      assignAt ⟨(p.val * cal.M + segListLen pre + segListLen mid) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ v =
      assignAt ⟨(p.val * cal.M + segListLen pre) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ v := by
    intro p pre mid post hsplit v hnotin
    induction mid generalizing pre with
    | nil => simp [segListLen]
    | cons seg rest ih =>
        have hseg_ne : ∀ u, seg = .update u → u ≠ v := fun u heq huv =>
          hnotin (by rw [heq, huv]; simp)
        have h1 := hseg_preserves p pre (rest ++ post) seg
          (by rw [hsplit]; simp) v hseg_ne
        have h2 := ih (pre ++ [seg]) (by rw [hsplit]; simp) (fun hm => hnotin (List.mem_cons_of_mem _ hm))
        have hlen1 : segListLen (pre ++ [seg]) = segListLen pre + seg.len := by
          simp [segListLen]
        have hlen2 : segListLen (seg :: rest) = seg.len + segListLen rest := by
          simp [segListLen]
        rw [hlen2, show p.val * cal.M + segListLen pre + (seg.len + segListLen rest) =
            p.val * cal.M + (segListLen pre + seg.len) + segListLen rest by omega]
        rw [← hlen1, h2, hlen1, ← add_assoc, h1]
  -- Any `test cl` segment enforces `evalClause (assignAt t_s) cl`.
  have htest_eval : ∀ (p : Fin P) (s₁ s₃ : List (CalendarSeg N)) (cl : Clause N)
      (hsplit : calendarSegsOfCNF R = s₁ ++ [.test cl] ++ s₃),
      evalClause (assignAt ⟨(p.val * cal.M + segListLen s₁) % (P * cal.M), Nat.mod_lt _ hT_pos⟩) cl := by
    intro p s₁ s₃ cl hsplit
    let t_s : Fin (P * cal.M) := ⟨(p.val * cal.M + segListLen s₁) % (P * cal.M), Nat.mod_lt _ hT_pos⟩
    obtain ⟨idx, j, hlo, hhi, hdip⟩ := clauseSeg_forces_fast_dip R sched p s₁ s₃ cl hsplit
    let lit := cl.lits.get idx
    let v : Fin N := ⟨lit.val / 2, by omega⟩
    let td : Fin (P * cal.M) := ⟨(p.val * cal.M + segListLen s₁ + idx.val + 1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩
    have hj_fast : j = fastIdx v := by
      have hvd := hvarOf ⟨j.val, hhi⟩ td
      rw [hdip] at hvd
      have hv_lit := dipHour_inVarRange lit
      have hveq : varOf ⟨j.val, hhi⟩ = v := by
        by_contra hne
        have hvd' : inVarRange (varOf ⟨j.val, hhi⟩) (dipHour lit) := hvd
        have hvl' : inVarRange v (dipHour lit) := hv_lit
        rcases inVarRange_disjoint hne hvd' hvl' with g | g
        · have := hvd'.1; have := hvl'.1; omega
        · have := hvl'.1; have := hvd'.1; omega
      exact hfastIdx_uniq v j hlo hhi (hveq ▸ hvarOf ⟨j.val, hhi⟩ ⟨0, hT_pos⟩)
    rw [hj_fast] at hdip
    have hbase_s : cal.rows ⟨t_s.val % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N := by
      have hm : t_s.val % cal.M = (p.val * cal.M + segListLen s₁ + 0) % cal.M := by
        dsimp only [t_s]; rw [Nat.mod_mod_of_dvd _ (dvd_mul_left cal.M P), add_zero]
      rw [show (⟨t_s.val % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
          ⟨(p.val * cal.M + segListLen s₁ + 0) % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hm,
          row_at_seg_offset R p s₁ s₃ (.test cl) hsplit 0 (by simp [CalendarSeg.len])]
      simp only [CalendarSeg.len, show 0 < cl.lits.length + 3 by omega, ↓reduceIte, seg_row0_eq_baseRow]; rfl
    have hbase_s0 : cal.rows ⟨(p.val * cal.M + segListLen s₁) % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N := by
      have hm : (p.val * cal.M + segListLen s₁) % cal.M = t_s.val % cal.M := by
        dsimp only [t_s]; exact (Nat.mod_mod_of_dvd _ (dvd_mul_left cal.M P)).symm
      rw [show (⟨(p.val * cal.M + segListLen s₁) % cal.M, Nat.mod_lt _ hM_pos⟩ : Fin cal.M) =
          ⟨t_s.val % cal.M, Nat.mod_lt _ hM_pos⟩ from Fin.ext hm]
      exact hbase_s
    have hbase_e0 : cal.rows ⟨(p.val * cal.M + segListLen s₁ + (cl.lits.length + 3)) % cal.M, Nat.mod_lt _ hM_pos⟩ = baseRow N := by
      have h := row_at_seg_offset R p s₁ s₃ (.test cl) hsplit (cl.lits.length + 3) (by simp [CalendarSeg.len])
      rw [h]; simp only [CalendarSeg.len, lt_irrefl, ↓reduceIte]; rfl
    have hs_val := hfast_at_base t_s v hbase_s
    have hstay_fast : ∀ l₀ : Fin (2 * N), sched.pos (fastIdx v) t_s = normalHour l₀ →
        inLitSubrange l₀ (sched.pos (fastIdx v) td) := fun l₀ hl₀ => by
      have h := var_job_stays_in_litSubrange R sched (fastIdx v) (hfastIdx_lt v) v (hfastIdx_var v)
        (p.val * cal.M + segListLen s₁) (cl.lits.length + 3) hT_pos hbase_s0 hbase_e0
        (fun m hm x hx _ => by
          rw [row_at_seg_offset R p s₁ s₃ (.test cl) hsplit m (by simp [CalendarSeg.len]; exact hm)] at hx
          by_cases hmlt : m < cl.lits.length + 3
          · simp only [CalendarSeg.len, hmlt, ↓reduceIte] at hx
            exact test_row_classify cl m hm hx
          · simp only [CalendarSeg.len, hmlt, ↓reduceIte] at hx
            rcases mem_baseRow_cases hx with hn | rfl | rfl
            · exact Or.inl hn
            · exact Or.inr (Or.inr (le_refl _))
            · exact Or.inr (Or.inr (by unfold inTopRange; have := topV_eq_add_ten (cnfN r s); omega)))
        l₀ hl₀ (idx.val + 1) (by have := idx.isLt; omega)
      have htd_eq : (⟨(p.val * cal.M + segListLen s₁ + (idx.val + 1)) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ :
          Fin (P * cal.M)) = td := Fin.ext (by dsimp only [td]; exact congrArg (· % _) (by omega))
      rwa [htd_eq] at h
    refine ⟨idx, ?_⟩
    have hv_def : (⟨lit.val / 2, Nat.div_lt_of_lt_mul lit.isLt⟩ : Fin N) = v := rfl
    have hdip_td : sched.pos (fastIdx v) td = dipHour lit := hdip
    rcases lit_var_eq_div lit with hlit | hlit
    · change evalLit (assignAt t_s) lit = true
      rw [hlit, hv_def, evalLit_negLit]
      cases hv : assignAt t_s v
      · rfl
      · simp only [hv, ↓reduceIte] at hs_val
        have hst := hstay_fast (posLit v) hs_val
        rw [hdip_td] at hst; unfold inLitSubrange at hst
        have hlit' : lit = negLit v := by rw [← hv_def]; exact hlit
        rw [hlit'] at hst
        have := normalHour_posLit_eq_negLit_add v; have := dipHour_add_two (posLit v)
        have := dipHour_add_two (negLit v); omega
    · change evalLit (assignAt t_s) lit = true
      rw [hlit, hv_def, evalLit_posLit]
      cases hv : assignAt t_s v
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hs_val
        have hst := hstay_fast (negLit v) hs_val
        rw [hdip_td] at hst; unfold inLitSubrange at hst
        have hlit' : lit = posLit v := by rw [← hv_def]; exact hlit
        rw [hlit'] at hst
        have := normalHour_posLit_eq_negLit_add v; have := dipHour_add_two (posLit v)
        have := dipHour_add_two (negLit v); omega
      · rfl
  -- Step 3: extract the Boolean cycle from phase two start times!
  let tailPad : List (CalendarSeg N) :=
    if (segListLen (calendarBodySegs R)) % 2 = 1 then [] else [.pad]
  have hfull : calendarSegsOfCNF R =
      stage1Segs N ++ stage2Segs R ++ stage3Segs r s ++ stage4Segs r s ++ stage5Segs r s ++ [.pad] ++ tailPad := by
    unfold calendarSegsOfCNF tailPad
    by_cases hodd : (segListLen (calendarBodySegs R)) % 2 = 1
    · simp only [hodd, ↓reduceIte, List.append_nil]; rfl
    · simp only [hodd, ↓reduceIte]; rfl
  let segmentLength1 := segListLen (stage1Segs N)
  let segmentLength2 := segListLen (stage2Segs R)
  let segmentLength3 := segListLen (stage3Segs r s)
  let tStage2 (p : Fin P) : Fin (P * cal.M) :=
    ⟨(p.val * cal.M + segmentLength1) % (P * cal.M), Nat.mod_lt _ hT_pos⟩
  let xs : Fin P → Fin r → Bool := fun p i =>
    assignAt (tStage2 p) ⟨i.val, by unfold N cnfN; omega⟩
  let ys : Fin P → Fin r → Bool := fun p i =>
    assignAt (tStage2 p) ⟨r + i.val, by unfold N cnfN; omega⟩
  let zs : Fin P → Fin s → Bool := fun p j =>
    assignAt (tStage2 p) ⟨r + r + j.val, by unfold N cnfN; omega⟩
  have hpack : ∀ p, assignAt (tStage2 p) = packXYZ (xs p) (ys p) (zs p) := by
    intro p; funext v; unfold packXYZ
    by_cases h1 : v.val < r
    · simp only [h1, ↓reduceDIte, xs]
    · by_cases h2 : v.val < r + r
      · simp only [h1, h2, ↓reduceDIte, ys]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · simp only [h1, h2, ↓reduceDIte, zs]
        congr 1; exact Fin.ext (by dsimp only; omega)
  have hstage2 : ∀ p : Fin P, evalCNF R (packXYZ (xs p) (ys p) (zs p)) := by
    intro p cl hcl
    rw [← hpack p]
    obtain ⟨c1, c2, hcsplit⟩ := split_of_mem hcl
    have hsplit_seg : calendarSegsOfCNF R =
        (stage1Segs N ++ c1.map .test) ++ [.test cl] ++
        (c2.map .test ++ stage3Segs r s ++ stage4Segs r s ++ stage5Segs r s ++ [.pad] ++ tailPad) := by
      rw [hfull]; unfold stage2Segs; rw [hcsplit]; simp
    have hev := htest_eval p _ _ cl hsplit_seg
    have hagree : assignAt ⟨(p.val * cal.M + segListLen (stage1Segs N ++ c1.map .test)) % (P * cal.M),
        Nat.mod_lt _ hT_pos⟩ = assignAt (tStage2 p) := by
      funext v
      have hnotin : CalendarSeg.update v ∉ c1.map .test := fun hm => by
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hm; cases heq
      have h := hsegList_preserves p (stage1Segs N) (c1.map .test)
        ([.test cl] ++ c2.map .test ++ stage3Segs r s ++ stage4Segs r s ++ stage5Segs r s ++ [.pad] ++ tailPad)
        (by rw [hsplit_seg]; simp) v hnotin
      simpa only [segListLen_append, add_assoc] using h
    rwa [hagree] at hev
  have hys_eq_next : ∀ p : Fin P, ys p = xs ⟨(p.val + 1) % P, Nat.mod_lt _ (by omega)⟩ := by
    intro p; funext i
    let xv : Fin N := ⟨i.val, by unfold N cnfN; omega⟩
    let yv : Fin N := ⟨r + i.val, by unfold N cnfN; omega⟩
    let tStage4 : Fin (P * cal.M) :=
      ⟨(p.val * cal.M + (segmentLength1 + segmentLength2 + segmentLength3)) % (P * cal.M), Nat.mod_lt _ hT_pos⟩
    have hno_u_s23 : CalendarSeg.update yv ∉ (stage2Segs R ++ stage3Segs r s) := by
      intro hm; rcases List.mem_append.mp hm with h2 | h3
      · obtain ⟨_, _, heq⟩ := List.mem_map.mp h2; cases heq
      · obtain ⟨k, _, heq⟩ := List.mem_map.mp h3
        injection heq with hv; have := congrArg Fin.val hv; dsimp only [yv] at this; have := k.isLt; omega
    have hy_pres : assignAt tStage4 yv = assignAt (tStage2 p) yv := by
      have h := hsegList_preserves p (stage1Segs N) (stage2Segs R ++ stage3Segs r s)
        (stage4Segs r s ++ stage5Segs r s ++ [.pad] ++ tailPad) (by rw [hfull]; simp) yv hno_u_s23
      simpa only [tStage4, tStage2, segmentLength1, segmentLength2, segmentLength3, segListLen_append, add_assoc] using h
    have hxy : assignAt tStage4 xv = assignAt tStage4 yv := by
      let cl1 := impClause (negLit xv) (posLit yv) (by
        intro h; have := congrArg Fin.val h; simp [xv, yv] at this; omega)
      let cl2 := impClause (posLit xv) (negLit yv) (by
        intro h; have := congrArg Fin.val h; simp [xv, yv] at this; omega)
      let pairFn (j : Fin r) : List (CalendarSeg N) :=
        let xj : Fin N := ⟨j.val, by unfold N cnfN; omega⟩
        let yj : Fin N := ⟨r + j.val, by unfold N cnfN; omega⟩
        [.test (impClause (negLit xj) (posLit yj) (by
            intro h; have := congrArg Fin.val h; simp [xj, yj] at this; omega)),
         .test (impClause (posLit xj) (negLit yj) (by
            intro h; have := congrArg Fin.val h; simp [xj, yj] at this; omega))]
      obtain ⟨f1, f2, hfsplit⟩ := split_of_mem (List.mem_finRange i)
      have hs4_eq : stage4Segs r s = f1.flatMap pairFn ++ [.test cl1, .test cl2] ++ f2.flatMap pairFn := by
        unfold stage4Segs; rw [hfsplit]; simp [pairFn, cl1, cl2, xv, yv]
      have hsplit1 : calendarSegsOfCNF R =
          (stage1Segs N ++ stage2Segs R ++ stage3Segs r s ++ f1.flatMap pairFn) ++ [.test cl1] ++
          ([.test cl2] ++ f2.flatMap pairFn ++ stage5Segs r s ++ [.pad] ++ tailPad) := by
        rw [hfull, hs4_eq]; simp
      have hsplit2 : calendarSegsOfCNF R =
          (stage1Segs N ++ stage2Segs R ++ stage3Segs r s ++ f1.flatMap pairFn ++ [.test cl1]) ++ [.test cl2] ++
          (f2.flatMap pairFn ++ stage5Segs r s ++ [.pad] ++ tailPad) := by
        rw [hfull, hs4_eq]; simp
      have hev1 := htest_eval p _ _ cl1 hsplit1
      have hev2 := htest_eval p _ _ cl2 hsplit2
      have hno_u_f1 : ∀ u, CalendarSeg.update u ∉ f1.flatMap pairFn := fun u hm => by
        obtain ⟨_, _, hpm⟩ := List.mem_flatMap.mp hm; simp [pairFn] at hpm
      have hno_u_f1c : ∀ u, CalendarSeg.update u ∉ (f1.flatMap pairFn ++ [.test cl1]) := fun u hm => by
        rcases List.mem_append.mp hm with h | h
        · exact hno_u_f1 u h
        · simp at h
      have hpres1 : ∀ u, assignAt ⟨(p.val * cal.M + segListLen (stage1Segs N ++ stage2Segs R ++ stage3Segs r s ++ f1.flatMap pairFn)) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ u =
          assignAt tStage4 u := fun u => by
        have h := hsegList_preserves p (stage1Segs N ++ stage2Segs R ++ stage3Segs r s) (f1.flatMap pairFn)
          ([.test cl1, .test cl2] ++ f2.flatMap pairFn ++ stage5Segs r s ++ [.pad] ++ tailPad)
          (by rw [hfull, hs4_eq]; simp) u (hno_u_f1 u)
        simpa only [tStage4, segmentLength1, segmentLength2, segmentLength3, segListLen_append, add_assoc] using h
      have hpres2 : ∀ u, assignAt ⟨(p.val * cal.M + segListLen (stage1Segs N ++ stage2Segs R ++ stage3Segs r s ++ f1.flatMap pairFn ++ [.test cl1])) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ u =
          assignAt tStage4 u := fun u => by
        have h := hsegList_preserves p (stage1Segs N ++ stage2Segs R ++ stage3Segs r s) (f1.flatMap pairFn ++ [.test cl1])
          ([.test cl2] ++ f2.flatMap pairFn ++ stage5Segs r s ++ [.pad] ++ tailPad)
          (by rw [hfull, hs4_eq]; simp) u (hno_u_f1c u)
        simpa only [tStage4, segmentLength1, segmentLength2, segmentLength3, segListLen_append, add_assoc] using h
      have hfun1 : assignAt ⟨(p.val * cal.M + segListLen (stage1Segs N ++ stage2Segs R ++ stage3Segs r s ++ f1.flatMap pairFn)) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ =
          assignAt tStage4 := funext hpres1
      have hfun2 : assignAt ⟨(p.val * cal.M + segListLen (stage1Segs N ++ stage2Segs R ++ stage3Segs r s ++ f1.flatMap pairFn ++ [.test cl1])) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ =
          assignAt tStage4 := funext hpres2
      rw [hfun1] at hev1
      rw [hfun2] at hev2
      have hc1 : evalLit (assignAt tStage4) (negLit xv) = true ∨ evalLit (assignAt tStage4) (posLit yv) = true := by
        obtain ⟨j, hj⟩ := hev1
        have hlt2 : j.val < 2 := by have := j.isLt; simp [cl1, impClause] at this; exact this
        interval_cases hjv : j.val
        · left; have : j = ⟨0, by simp [cl1, impClause]⟩ := Fin.ext hjv; rw [this] at hj; exact hj
        · right; have : j = ⟨1, by simp [cl1, impClause]⟩ := Fin.ext hjv; rw [this] at hj; exact hj
      have hc2 : evalLit (assignAt tStage4) (posLit xv) = true ∨ evalLit (assignAt tStage4) (negLit yv) = true := by
        obtain ⟨j, hj⟩ := hev2
        have hlt2 : j.val < 2 := by have := j.isLt; simp [cl2, impClause] at this; exact this
        interval_cases hjv : j.val
        · left; have : j = ⟨0, by simp [cl2, impClause]⟩ := Fin.ext hjv; rw [this] at hj; exact hj
        · right; have : j = ⟨1, by simp [cl2, impClause]⟩ := Fin.ext hjv; rw [this] at hj; exact hj
      rw [evalLit_negLit, evalLit_posLit] at hc1
      rw [evalLit_posLit, evalLit_negLit] at hc2
      cases hx : assignAt tStage4 xv <;> cases hy : assignAt tStage4 yv <;> simp_all
    let p_next : Fin P := ⟨(p.val + 1) % P, Nat.mod_lt _ (by omega)⟩
    have hno_u_s45 : CalendarSeg.update xv ∉ (stage4Segs r s ++ stage5Segs r s ++ [.pad] ++ tailPad) := by
      intro hm
      rcases List.mem_append.mp hm with h45p | ht
      · rcases List.mem_append.mp h45p with h45 | hp
        · rcases List.mem_append.mp h45 with h4 | h5
          · unfold stage4Segs at h4; obtain ⟨_, _, hpm⟩ := List.mem_flatMap.mp h4; simp at hpm
          · obtain ⟨k, _, heq⟩ := List.mem_map.mp h5
            injection heq with hv; have := congrArg Fin.val hv; dsimp only [xv] at this; have := i.isLt; omega
        · simp at hp
      · unfold tailPad at ht; split_ifs at ht <;> simp at ht
    have hx_end : assignAt ⟨((p.val + 1) * cal.M) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ xv =
        assignAt tStage4 xv := by
      have h := hsegList_preserves p (stage1Segs N ++ stage2Segs R ++ stage3Segs r s)
        (stage4Segs r s ++ stage5Segs r s ++ [.pad] ++ tailPad) [] (by rw [hfull]; simp) xv hno_u_s45
      have hlen_full : cal.M = segListLen (stage1Segs N ++ stage2Segs R ++ stage3Segs r s) +
          segListLen (stage4Segs r s ++ stage5Segs r s ++ [.pad] ++ tailPad) := by
        have := congrArg segListLen hfull
        change cal.M = segListLen _ at this
        rw [this]; simp only [segListLen_append]; omega
      have heq_t : p.val * cal.M + segListLen (stage1Segs N ++ stage2Segs R ++ stage3Segs r s) +
          segListLen (stage4Segs r s ++ stage5Segs r s ++ [.pad] ++ tailPad) = (p.val + 1) * cal.M := by
        have hmul : (p.val + 1) * cal.M = p.val * cal.M + cal.M := by ring
        rw [hmul]; omega
      have ht1 : (⟨(p.val * cal.M + segListLen (stage1Segs N ++ stage2Segs R ++ stage3Segs r s) +
            segListLen (stage4Segs r s ++ stage5Segs r s ++ [.pad] ++ tailPad)) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ :
            Fin (P * cal.M)) =
          ⟨((p.val + 1) * cal.M) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ := Fin.ext (congrArg (· % _) heq_t)
      have ht2 : (⟨(p.val * cal.M + segListLen (stage1Segs N ++ stage2Segs R ++ stage3Segs r s)) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ :
            Fin (P * cal.M)) = tStage4 := Fin.ext (by
        dsimp only [tStage4, segmentLength1, segmentLength2, segmentLength3]; simp only [segListLen_append])
      rw [ht1, ht2] at h; exact h
    have hno_u_s1 : CalendarSeg.update xv ∉ stage1Segs N := fun hm => by
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hm; cases heq
    have hx_next : assignAt (tStage2 p_next) xv =
        assignAt ⟨((p.val + 1) * cal.M) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ xv := by
      have h := hsegList_preserves p_next [] (stage1Segs N)
        (stage2Segs R ++ stage3Segs r s ++ stage4Segs r s ++ stage5Segs r s ++ [.pad] ++ tailPad)
        (by rw [hfull]; simp) xv hno_u_s1
      have hpmod : (p_next.val * cal.M) % (P * cal.M) = ((p.val + 1) * cal.M) % (P * cal.M) := by
        dsimp only [p_next]
        by_cases hlast : p.val + 1 = P
        · simp [hlast]
        · rw [Nat.mod_eq_of_lt (show p.val + 1 < P by have := p.isLt; omega)]
      have ht1 : (⟨(p_next.val * cal.M + segListLen ([] : List (CalendarSeg N)) + segListLen (stage1Segs N)) % (P * cal.M),
            Nat.mod_lt _ hT_pos⟩ : Fin (P * cal.M)) = tStage2 p_next := Fin.ext (by
        dsimp only [tStage2, segmentLength1]; simp only [segListLen, List.map_nil, List.sum_nil, add_zero])
      have ht2 : (⟨(p_next.val * cal.M + segListLen ([] : List (CalendarSeg N))) % (P * cal.M),
            Nat.mod_lt _ hT_pos⟩ : Fin (P * cal.M)) =
          ⟨((p.val + 1) * cal.M) % (P * cal.M), Nat.mod_lt _ hT_pos⟩ := Fin.ext (by
        simp only [segListLen, List.map_nil, List.sum_nil, add_zero, hpmod])
      rw [ht1, ht2] at h; exact h
    change assignAt (tStage2 p) yv = assignAt (tStage2 p_next) xv
    rw [← hy_pres, ← hxy, ← hx_end, ← hx_next]
  refine ⟨P, hP, xs, fun p => ⟨zs p, ?_⟩⟩
  rw [← hys_eq_next p]
  exact hstage2 p

/-- **Full Section 2 Equivalence**: a CNF relation has a directed cycle of length `≥ 1`
    if and only if its explicit odd-length prescribed calendar `calendarOfCNF R` admits
    a periodic daily schedule. -/
theorem hasBoolCycle_iff_calendar_feasible {r s : ℕ} (R : CNFRelation r s) :
    HasBoolCycle R ↔ ∃ P : ℕ, 1 ≤ P ∧ Nonempty (PeriodicCalendarSchedule (calendarOfCNF R) P) :=
  ⟨calendarOfCNF_complete R, fun ⟨_, hP, ⟨sched⟩⟩ => calendarOfCNF_sound R hP sched⟩

end UnaryPinwheel

#print axioms UnaryPinwheel.calendarOfCNF_sound
#print axioms UnaryPinwheel.hasBoolCycle_iff_calendar_feasible
