import UnaryPinwheelScheduling.CalendarGadget
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2 reduction: CNF directed cycle → Prescribed-calendar Daily schedule

Connects `CalendarGadget.lean` (`Clause`, `clauseExtraRow`, `ClauseABTrace`,
`clauseTest_sound`, `clauseTest_complete`) into a clean, segment-modular formalization
for a Boolean transition relation.

* `CNFRelation r s`: CNF relation on `x : Fin r → Bool`, `y : Fin r → Bool`,
  `z : Fin s → Bool` (`N = r + r + s ≥ 1`), with nonempty duplicate-free clauses.
* `PrescribedCalendar` & `PeriodicCalendarSchedule`: exact daily (`b = 1`) calendar
  model with odd period `M ≥ 3`, constant row size `2N + 2`, and `width = topU N + bigL N + 3`.
* `CalendarSeg N`: typed segments (`test cl`, `update v`, `pad`), each starting on
  `baseRow N` and obeying exact transition relation `seg.trans`.
* `seg_pad_complete`, `seg_update_complete`, `seg_test_complete`, `seg_complete`,
  and `segList_complete`: explicit completeness connecting `clauseTest_complete` and
  the 20-step variable swap over arbitrary lists of segments.
* `calendarOfCNF R`: explicit deterministic 5-stage odd-length calendar (`M ≥ 3`).
* `calendarOfCNF_complete`:
  `HasBoolCycle R → ∃ P, 1 ≤ P ∧ Nonempty (PeriodicCalendarSchedule (calendarOfCNF R) P)`.
* `calendarOfCNF_size_bounds`: explicit linear bounds on `M`, `rowSize`, and `width`.
* `seg_test_forces_fast_literal`: connects `clauseTest_sound` directly to `evalClause`.
-/

namespace UnaryPinwheel

/-! ## Boolean CNF transition relation and directed cycles -/

abbrev cnfN (r s : ℕ) : ℕ := r + r + s

structure CNFRelation (r s : ℕ) where
  hpos : 1 ≤ cnfN r s
  clauses : List (Clause (cnfN r s))

def negLit {N : ℕ} (v : Fin N) : Fin (2 * N) := ⟨2 * v.val, by omega⟩
def posLit {N : ℕ} (v : Fin N) : Fin (2 * N) := ⟨2 * v.val + 1, by omega⟩

@[simp] lemma val_negLit {N : ℕ} (v : Fin N) : (negLit v).val = 2 * v.val := rfl
@[simp] lemma val_posLit {N : ℕ} (v : Fin N) : (posLit v).val = 2 * v.val + 1 := rfl

def evalLit {N : ℕ} (assign : Fin N → Bool) (lit : Fin (2 * N)) : Bool :=
  if lit.val % 2 = 1 then assign ⟨lit.val / 2, by omega⟩
  else !(assign ⟨lit.val / 2, by omega⟩)

lemma evalLit_negLit {N : ℕ} (assign : Fin N → Bool) (v : Fin N) :
    evalLit assign (negLit v) = !(assign v) := by
  unfold evalLit; simp [show (2 * v.val) % 2 = 0 by omega, show (2 * v.val) / 2 = v.val by omega]

lemma evalLit_posLit {N : ℕ} (assign : Fin N → Bool) (v : Fin N) :
    evalLit assign (posLit v) = assign v := by
  unfold evalLit; simp [show (2 * v.val + 1) % 2 = 1 by omega, show (2 * v.val + 1) / 2 = v.val by omega]

def packXYZ {r s : ℕ} (x y : Fin r → Bool) (z : Fin s → Bool) : Fin (cnfN r s) → Bool :=
  fun v =>
    if h1 : v.val < r then x ⟨v.val, h1⟩
    else if h2 : v.val < r + r then y ⟨v.val - r, by omega⟩
    else z ⟨v.val - (r + r), by have hv := v.isLt; unfold cnfN at hv; omega⟩

def evalClause {N : ℕ} (assign : Fin N → Bool) (cl : Clause N) : Prop :=
  ∃ j : Fin cl.lits.length, evalLit assign (cl.lits.get j) = true

def evalCNF {r s : ℕ} (R : CNFRelation r s) (assign : Fin (cnfN r s) → Bool) : Prop :=
  ∀ cl ∈ R.clauses, evalClause assign cl

def boolArc {r s : ℕ} (R : CNFRelation r s) (x y : Fin r → Bool) : Prop :=
  ∃ z : Fin s → Bool, evalCNF R (packXYZ x y z)

def HasBoolCycle {r s : ℕ} (R : CNFRelation r s) : Prop :=
  ∃ (P : ℕ) (hP : 1 ≤ P) (xs : Fin P → Fin r → Bool),
    ∀ p : Fin P, boolArc R (xs p) (xs ⟨(p.val + 1) % P, Nat.mod_lt _ (by omega)⟩)

/-! ## Prescribed-calendar Daily instance and periodic schedules -/

structure PrescribedCalendar where
  width : ℕ
  rowSize : ℕ
  M : ℕ
  hM_odd : M % 2 = 1
  hM_ge3 : 3 ≤ M
  rows : Fin M → Finset ℕ
  hrow_card : ∀ t : Fin M, (rows t).card = rowSize
  hrow_lt : ∀ t : Fin M, ∀ h ∈ rows t, h < width
  ascents : Fin rowSize → ℕ

structure PeriodicCalendarSchedule (cal : PrescribedCalendar) (P : ℕ) where
  hP : 1 ≤ P
  pos : Fin cal.rowSize → Fin (P * cal.M) → ℕ
  hin_row : ∀ j t, pos j t ∈ cal.rows ⟨t.val % cal.M, Nat.mod_lt _ (by have := cal.hM_ge3; omega)⟩
  hdistinct : ∀ t j₁ j₂, pos j₁ t = pos j₂ t → j₁ = j₂
  hascent : ∀ j t,
    pos j ⟨(t.val + 1) % (P * cal.M), Nat.mod_lt _ (Nat.mul_pos hP (by have := cal.hM_ge3; omega))⟩ ≤
      pos j t + cal.ascents j

/-! ## Normal hours, base row, clause rows, update rows -/

def normalSet (N : ℕ) : Finset ℕ :=
  Finset.univ.image (normalHour (N := N))

lemma mem_normalSet_iff {N h : ℕ} :
    h ∈ normalSet N ↔ ∃ i : Fin (2 * N), normalHour i = h := by simp [normalSet]

lemma normalHour_injective {N : ℕ} : Function.Injective (normalHour (N := N)) := by
  intro i j hij; unfold normalHour at hij; exact Fin.ext (by omega)

lemma card_normalSet (N : ℕ) : (normalSet N).card = 2 * N := by
  rw [normalSet, Finset.card_image_of_injective _ normalHour_injective, Finset.card_fin]

lemma normalHour_posLit_eq_negLit_add {N : ℕ} (v : Fin N) :
    normalHour (posLit v) = normalHour (negLit v) + 10 := by
  unfold normalHour; simp; omega

lemma dipHour_not_mem_normalSet {N : ℕ} (i : Fin (2 * N)) : dipHour i ∉ normalSet N := by
  rw [mem_normalSet_iff]; rintro ⟨j, hj⟩
  have := dipHour_add_two i
  by_cases hji : j = i
  · subst hji; omega
  · rcases normalHour_gap hji with h | h <;> omega

lemma topU_not_mem_normalSet (N : ℕ) : topU N ∉ normalSet N := by
  rw [mem_normalSet_iff]; rintro ⟨i, hi⟩; have := normalHour_lt_topU i; omega

lemma topV_not_mem_normalSet (N : ℕ) : topV N ∉ normalSet N := by
  rw [mem_normalSet_iff]; rintro ⟨i, hi⟩; have := normalHour_lt_topU i; unfold topV at *; omega

lemma high_gt_topU {N : ℕ} (cl : Clause N) (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ cl.lits.length + 1) :
    topU N + 10 < (clauseExtraRow cl t).2 := by
  rw [clause_high_eq cl t ht1 ht2]; split_ifs
  · have := topU_lt_bigL N; unfold topV; omega
  · have := topU_lt_bigL N; omega

lemma high_not_mem_normalSet {N : ℕ} (cl : Clause N) (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ cl.lits.length + 1) :
    (clauseExtraRow cl t).2 ∉ normalSet N := by
  rw [mem_normalSet_iff]; rintro ⟨i, hi⟩
  have := normalHour_lt_topU i; have := high_gt_topU cl t ht1 ht2; omega

def baseRow (N : ℕ) : Finset ℕ := normalSet N ∪ {topU N, topV N}

lemma card_baseRow (N : ℕ) : (baseRow N).card = 2 * N + 2 := by
  have hdisj : Disjoint (normalSet N) {topU N, topV N} := by
    rw [Finset.disjoint_left]; intro x hx hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact topU_not_mem_normalSet N hx
    · exact topV_not_mem_normalSet N hx
  rw [baseRow, Finset.card_union_of_disjoint hdisj, card_normalSet,
    Finset.card_pair (by unfold topV; omega)]

def clauseTestRows {N : ℕ} (cl : Clause N) : List (Finset ℕ) :=
  let k := cl.lits.length
  (List.range (k + 3)).map fun t =>
    if t = 0 then baseRow N
    else if h : t ≤ k then
      normalSet N ∪ {dipHour (cl.lits.get ⟨t - 1, by
        have := List.length_pos_of_ne_nil cl.hne; omega⟩), (clauseExtraRow cl t).2}
    else if t = k + 1 then
      normalSet N ∪ {topU N, (clauseExtraRow cl t).2}
    else
      normalSet N ∪ {topU N + bigL N + 1, topU N + bigL N + 2}

lemma length_clauseTestRows {N : ℕ} (cl : Clause N) :
    (clauseTestRows cl).length = cl.lits.length + 3 := by simp [clauseTestRows]

lemma card_mem_clauseTestRows {N : ℕ} (cl : Clause N) {row : Finset ℕ}
    (hmem : row ∈ clauseTestRows cl) : row.card = 2 * N + 2 := by
  unfold clauseTestRows at hmem
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
  have ht_lt : t < cl.lits.length + 3 := List.mem_range.mp ht
  by_cases h0 : t = 0
  · simp [h0, card_baseRow]
  · simp only [h0, ↓reduceIte]
    by_cases hle : t ≤ cl.lits.length
    · simp only [hle, ↓reduceDIte]
      let lit := cl.lits.get ⟨t - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩
      have hne_pair : dipHour lit ≠ (clauseExtraRow cl t).2 := by
        have := normalHour_lt_topU lit; have := dipHour_add_two lit
        have := high_gt_topU cl t (by omega) (by omega); omega
      have hdisj : Disjoint (normalSet N) {dipHour lit, (clauseExtraRow cl t).2} := by
        rw [Finset.disjoint_left]; intro x hx hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact dipHour_not_mem_normalSet _ hx
        · exact high_not_mem_normalSet cl t (by omega) (by omega) hx
      rw [Finset.card_union_of_disjoint hdisj, card_normalSet, Finset.card_pair hne_pair]
    · simp only [hle, ↓reduceDIte]
      by_cases hterm : t = cl.lits.length + 1
      · simp only [hterm, ↓reduceIte]
        have hhigh := high_gt_topU cl (cl.lits.length + 1) (by omega) le_rfl
        have hdisj : Disjoint (normalSet N) {topU N, (clauseExtraRow cl (cl.lits.length + 1)).2} := by
          rw [Finset.disjoint_left]; intro x hx hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact topU_not_mem_normalSet N hx
          · exact high_not_mem_normalSet cl (cl.lits.length + 1) (by omega) le_rfl hx
        rw [Finset.card_union_of_disjoint hdisj, card_normalSet, Finset.card_pair (by omega)]
      · simp only [hterm, ↓reduceIte]
        have hdisj : Disjoint (normalSet N) {topU N + bigL N + 1, topU N + bigL N + 2} := by
          rw [Finset.disjoint_left]; intro x hx hp
          rw [mem_normalSet_iff] at hx; obtain ⟨i, rfl⟩ := hx
          have := normalHour_lt_topU i
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega
        rw [Finset.card_union_of_disjoint hdisj, card_normalSet, Finset.card_pair (by omega)]

def updateUpper {N : ℕ} (v : Fin N) (t : ℕ) : ℕ :=
  if t ≤ 9 then normalHour (negLit v) + 10 - t
  else if t = 10 then normalHour (negLit v) + 1
  else normalHour (negLit v) + (t - 10)

lemma updateUpper_bounds {N : ℕ} (v : Fin N) (t : ℕ) (ht : t < 20) :
    normalHour (negLit v) < updateUpper v t ∧ updateUpper v t ≤ normalHour (posLit v) := by
  have := normalHour_posLit_eq_negLit_add v
  unfold updateUpper; split_ifs <;> omega

lemma updateUpper_zero {N : ℕ} (v : Fin N) : updateUpper v 0 = normalHour (posLit v) := by
  rw [normalHour_posLit_eq_negLit_add]; simp [updateUpper]

lemma updateUpper_20 {N : ℕ} (v : Fin N) : updateUpper v 20 = normalHour (posLit v) := by
  rw [normalHour_posLit_eq_negLit_add]; simp [updateUpper]

lemma updateUpper_step_le {N : ℕ} (v : Fin N) (t : ℕ) :
    updateUpper v (t + 1) ≤ updateUpper v t + 1 := by
  unfold updateUpper; split_ifs <;> omega

def updateRows {N : ℕ} (v : Fin N) : List (Finset ℕ) :=
  (List.range 20).map fun t =>
    ((normalSet N).erase (normalHour (posLit v))) ∪ {updateUpper v t, topU N, topV N}

lemma length_updateRows {N : ℕ} (v : Fin N) : (updateRows v).length = 20 := by simp [updateRows]

lemma card_mem_updateRows {N : ℕ} (v : Fin N) {row : Finset ℕ}
    (hmem : row ∈ updateRows v) : row.card = 2 * N + 2 := by
  unfold updateRows at hmem
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
  have hb := updateUpper_bounds v t (List.mem_range.mp ht)
  have hup_not_mem : updateUpper v t ∉ (normalSet N).erase (normalHour (posLit v)) := by
    intro hmem'
    have hmem_n := (Finset.mem_erase.mp hmem').2
    rw [mem_normalSet_iff] at hmem_n; obtain ⟨i, hi⟩ := hmem_n
    have hne : i ≠ posLit v := fun heq => (Finset.mem_erase.mp hmem').1 (heq ▸ hi).symm
    have hlo : normalHour (negLit v) < normalHour i := by omega
    have hhi : normalHour i ≤ normalHour (posLit v) := by omega
    unfold normalHour at hlo hhi; simp at hlo hhi
    exact hne (Fin.ext (by simp; omega))
  have hdisj : Disjoint ((normalSet N).erase (normalHour (posLit v)))
      {updateUpper v t, topU N, topV N} := by
    rw [Finset.disjoint_left]; intro x hx hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hup_not_mem hx
    · exact topU_not_mem_normalSet N (Finset.mem_erase.mp hx).2
    · exact topV_not_mem_normalSet N (Finset.mem_erase.mp hx).2
  have her_card : ((normalSet N).erase (normalHour (posLit v))).card = 2 * N - 1 := by
    rw [Finset.card_erase_of_mem (mem_normalSet_iff.mpr ⟨posLit v, rfl⟩), card_normalSet]
  have hpos_lt_u := normalHour_lt_topU (posLit v)
  have hpair_card : ({updateUpper v t, topU N, topV N} : Finset ℕ).card = 3 := by
    simp [Finset.card_insert_of_notMem, show updateUpper v t ≠ topU N by omega,
      show updateUpper v t ≠ topV N by unfold topV; omega,
      show topU N ≠ topV N by unfold topV; omega]
  rw [Finset.card_union_of_disjoint hdisj, her_card, hpair_card]
  have := v.isLt; omega

/-! ## Typed calendar segments -/

inductive CalendarSeg (N : ℕ) : Type
  | test (cl : Clause N) : CalendarSeg N
  | update (v : Fin N) : CalendarSeg N
  | pad : CalendarSeg N

def CalendarSeg.len {N : ℕ} : CalendarSeg N → ℕ
  | .test cl => cl.lits.length + 3
  | .update _ => 20
  | .pad => 1

def CalendarSeg.rows {N : ℕ} : CalendarSeg N → List (Finset ℕ)
  | .test cl => clauseTestRows cl
  | .update v => updateRows v
  | .pad => [baseRow N]

lemma CalendarSeg.length_rows {N : ℕ} (seg : CalendarSeg N) : seg.rows.length = seg.len := by
  cases seg with
  | test cl => exact length_clauseTestRows cl
  | update v => exact length_updateRows v
  | pad => rfl

def CalendarSeg.trans {N : ℕ} : CalendarSeg N → (Fin N → Bool) → (Fin N → Bool) → Prop
  | .test cl, a, a' => a' = a ∧ evalClause a cl
  | .update v, a, a' => ∀ u : Fin N, u ≠ v → a' u = a u
  | .pad, a, a' => a' = a

def CalendarSeg.rowAt {N : ℕ} (seg : CalendarSeg N) (t : ℕ) : Finset ℕ :=
  if h : t < seg.len then seg.rows[t]'(by rw [seg.length_rows]; exact h)
  else baseRow N

lemma CalendarSeg.mem_rowAt_bounds {N : ℕ} (seg : CalendarSeg N) (t : ℕ) :
    (seg.rowAt t).card = 2 * N + 2 ∧ ∀ h ∈ seg.rowAt t, h < topV N + bigL N + 2 := by
  have hbase : (baseRow N).card = 2 * N + 2 ∧ ∀ h ∈ baseRow N, h < topV N + bigL N + 2 := by
    refine ⟨card_baseRow N, fun h hh => ?_⟩
    simp only [baseRow, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with hn | rfl | rfl
    · rw [mem_normalSet_iff] at hn; obtain ⟨i, rfl⟩ := hn
      have := normalHour_lt_topU i; have : topV N = topU N + 10 := rfl; omega
    · have : topV N = topU N + 10 := rfl; omega
    · have := topV_lt_bigL N; omega
  unfold CalendarSeg.rowAt
  split_ifs with ht
  · cases seg with
    | pad =>
        have ht0 : t = 0 := by simp [CalendarSeg.len] at ht; omega
        subst ht0; simpa [CalendarSeg.rows] using hbase
    | update v =>
        have ht20 : t < 20 := ht
        have hmem : (CalendarSeg.update v).rows[t]'(by rw [CalendarSeg.length_rows]; exact ht) ∈ updateRows v :=
          List.getElem_mem _
        refine ⟨card_mem_updateRows v hmem, fun h hh => ?_⟩
        simp only [CalendarSeg.rows, updateRows, List.getElem_map, List.getElem_range,
          Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with ⟨_, hn⟩ | rfl | rfl | rfl
        · rw [mem_normalSet_iff] at hn; obtain ⟨i, rfl⟩ := hn
          have := normalHour_lt_topU i; have : topV N = topU N + 10 := rfl; omega
        · have := (updateUpper_bounds v t ht20).2; have := normalHour_lt_topU (posLit v)
          have : topV N = topU N + 10 := rfl; omega
        · have : topV N = topU N + 10 := rfl; omega
        · have := topV_lt_bigL N; omega
    | test cl =>
        have htk : t < cl.lits.length + 3 := ht
        have hmem : (CalendarSeg.test cl).rows[t]'(by rw [CalendarSeg.length_rows]; exact ht) ∈ clauseTestRows cl :=
          List.getElem_mem _
        refine ⟨card_mem_clauseTestRows cl hmem, fun h hh => ?_⟩
        simp only [CalendarSeg.rows, clauseTestRows, List.getElem_map, List.getElem_range] at hh
        by_cases h0 : t = 0
        · simp only [h0, ↓reduceIte] at hh; exact hbase.2 h hh
        · simp only [h0, ↓reduceIte] at hh
          by_cases hle : t ≤ cl.lits.length
          · simp only [hle, ↓reduceDIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hh
            rcases hh with hn | rfl | rfl
            · rw [mem_normalSet_iff] at hn; obtain ⟨i, rfl⟩ := hn
              have := normalHour_lt_topU i; have : topV N = topU N + 10 := rfl; omega
            · have := normalHour_lt_topU (cl.lits.get ⟨t - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩)
              have := dipHour_add_two (cl.lits.get ⟨t - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩)
              have : topV N = topU N + 10 := rfl; omega
            · rw [clause_high_eq cl t (by omega) (by omega)]; split_ifs
              · omega
              · have := normalHour_lt_topU (cl.lits.get ⟨t - 2, by omega⟩)
                have := dipHour_add_two (cl.lits.get ⟨t - 2, by omega⟩)
                have : topV N = topU N + 10 := rfl; omega
          · simp only [hle, ↓reduceDIte] at hh
            by_cases hterm : t = cl.lits.length + 1
            · simp only [hterm, ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hh
              rcases hh with hn | rfl | rfl
              · rw [mem_normalSet_iff] at hn; obtain ⟨i, rfl⟩ := hn
                have := normalHour_lt_topU i; have : topV N = topU N + 10 := rfl; omega
              · have : topV N = topU N + 10 := rfl; omega
              · rw [clause_high_eq cl (cl.lits.length + 1) (by omega) le_rfl]; split_ifs
                · omega
                · have := normalHour_lt_topU (cl.lits.get ⟨cl.lits.length + 1 - 2, by omega⟩)
                  have := dipHour_add_two (cl.lits.get ⟨cl.lits.length + 1 - 2, by omega⟩)
                  have : topV N = topU N + 10 := rfl; omega
            · simp only [hterm, ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hh
              rcases hh with hn | rfl | rfl
              · rw [mem_normalSet_iff] at hn; obtain ⟨i, rfl⟩ := hn
                have := normalHour_lt_topU i; have : topV N = topU N + 10 := rfl; omega
              · have : topV N = topU N + 10 := rfl; omega
              · have : topV N = topU N + 10 := rfl; omega
  · exact hbase

/-! ## Memory-job positions and standard base-row layout -/

def memPos {N : ℕ} (assign : Fin N → Bool) (v : Fin N) (isFast : Bool) : ℕ :=
  if assign v == isFast then normalHour (posLit v) else normalHour (negLit v)

lemma memPos_eq_lit {N : ℕ} (assign : Fin N → Bool) (lit : Fin (2 * N)) :
    memPos assign ⟨lit.val / 2, by omega⟩ true = normalHour lit ↔ evalLit assign lit = true := by
  let v : Fin N := ⟨lit.val / 2, by omega⟩
  have hne : normalHour (posLit v) ≠ normalHour (negLit v) := by
    unfold normalHour; simp
  by_cases hodd : lit.val % 2 = 1
  · have hlit : lit = posLit v := Fin.ext (by simp [v]; omega)
    rw [hlit, evalLit_posLit]
    unfold memPos
    have hdiv : (⟨(2 * v.val + 1) / 2, by omega⟩ : Fin N) = v := Fin.ext (by dsimp only; omega)
    simp only [val_posLit, hdiv]
    cases hv : assign v <;> simp [hne.symm]
  · have hlit : lit = negLit v := Fin.ext (by simp [v]; omega)
    rw [hlit, evalLit_negLit]
    unfold memPos
    have hdiv : (⟨(2 * v.val) / 2, by omega⟩ : Fin N) = v := Fin.ext (by dsimp only; omega)
    simp only [val_negLit, hdiv]
    cases hv : assign v <;> simp [hne]

lemma memPos_inj {N : ℕ} (assign : Fin N → Bool) (v₁ v₂ : Fin N) (f₁ f₂ : Bool)
    (heq : memPos assign v₁ f₁ = memPos assign v₂ f₂) : v₁ = v₂ ∧ f₁ = f₂ := by
  unfold memPos at heq
  have hlt : ∀ a b : Fin N, normalHour (posLit a) ≠ normalHour (negLit b) := fun a b h => by
    unfold normalHour at h; simp at h; omega
  have hpp : ∀ a b : Fin N, normalHour (posLit a) = normalHour (posLit b) → a = b := fun a b h => by
    unfold normalHour at h; simp at h; exact Fin.ext (by omega)
  have hnn : ∀ a b : Fin N, normalHour (negLit a) = normalHour (negLit b) → a = b := fun a b h => by
    unfold normalHour at h; simp at h; exact Fin.ext (by omega)
  split_ifs at heq with h1 h2
  · have hv := hpp v₁ v₂ heq; subst hv
    exact ⟨rfl, by cases assign v₁ <;> cases f₁ <;> cases f₂ <;> simp_all⟩
  · exact (hlt v₁ v₂ heq).elim
  · exact (hlt v₂ v₁ heq.symm).elim
  · have hv := hnn v₁ v₂ heq; subst hv
    exact ⟨rfl, by cases assign v₁ <;> cases f₁ <;> cases f₂ <;> simp_all⟩

lemma memPos_lt_topU {N : ℕ} (assign : Fin N → Bool) (v : Fin N) (f : Bool) :
    memPos assign v f < topU N := by
  unfold memPos; split_ifs
  · have := normalHour_lt_topU (posLit v); omega
  · have := normalHour_lt_topU (negLit v); omega

lemma memPos_in_normalSet {N : ℕ} (assign : Fin N → Bool) (v : Fin N) (f : Bool) :
    memPos assign v f ∈ normalSet N := by
  unfold memPos; split_ifs <;> simp [mem_normalSet_iff]

def calendarAscents (N : ℕ) (j : Fin (2 * N + 2)) : ℕ :=
  if j.val < N then 1
  else if j.val < 2 * N then 2
  else if j.val = 2 * N then bigL N
  else bigL N + 1

def stdPos {N : ℕ} (assign : Fin N → Bool) (j : Fin (2 * N + 2)) : ℕ :=
  if h1 : j.val < N then memPos assign ⟨j.val, h1⟩ false
  else if h2 : j.val < 2 * N then memPos assign ⟨j.val - N, by omega⟩ true
  else if j.val = 2 * N then topU N
  else topV N

lemma stdPos_in_baseRow {N : ℕ} (assign : Fin N → Bool) (j : Fin (2 * N + 2)) :
    stdPos assign j ∈ baseRow N := by
  dsimp only [stdPos]
  split_ifs
  · exact Finset.mem_union_left _ (memPos_in_normalSet assign _ _)
  · exact Finset.mem_union_left _ (memPos_in_normalSet assign _ _)
  · simp [baseRow]
  · simp [baseRow]

lemma stdPos_injective {N : ℕ} (assign : Fin N → Bool) : Function.Injective (stdPos assign) := by
  intro j₁ j₂ heq
  dsimp only [stdPos] at heq
  by_cases h1 : j₁.val < N <;> by_cases h2 : j₂.val < N
  · simp only [h1, h2, ↓reduceDIte] at heq
    have hv := (memPos_inj assign _ _ _ _ heq).1
    exact Fin.ext (by have := congrArg Fin.val hv; dsimp only at this; exact this)
  · by_cases h2' : j₂.val < 2 * N
    · simp only [h1, h2, h2', ↓reduceDIte] at heq
      cases (memPos_inj assign _ _ _ _ heq).2
    · simp only [h1, h2, h2', ↓reduceDIte] at heq
      have := memPos_lt_topU assign ⟨j₁.val, h1⟩ false
      split_ifs at heq <;> unfold topV at * <;> omega
  · by_cases h1' : j₁.val < 2 * N
    · simp only [h1, h1', h2, ↓reduceDIte] at heq
      cases (memPos_inj assign _ _ _ _ heq).2
    · simp only [h1, h1', h2, ↓reduceDIte] at heq
      have := memPos_lt_topU assign ⟨j₂.val, h2⟩ false
      split_ifs at heq <;> unfold topV at * <;> omega
  · by_cases h1' : j₁.val < 2 * N <;> by_cases h2' : j₂.val < 2 * N
    · simp only [h1, h1', h2, h2', ↓reduceDIte] at heq
      have hv := (memPos_inj assign _ _ _ _ heq).1
      exact Fin.ext (by have := congrArg Fin.val hv; dsimp only at this; omega)
    · simp only [h1, h1', h2, h2', ↓reduceDIte] at heq
      have := memPos_lt_topU assign ⟨j₁.val - N, by omega⟩ true
      split_ifs at heq <;> unfold topV at * <;> omega
    · simp only [h1, h1', h2, h2', ↓reduceDIte] at heq
      have := memPos_lt_topU assign ⟨j₂.val - N, by omega⟩ true
      split_ifs at heq <;> unfold topV at * <;> omega
    · simp only [h1, h1', h2, h2', ↓reduceDIte] at heq
      split_ifs at heq <;> unfold topV at * <;> omega

/-! ## Per-segment completeness (split cleanly for fast checking) -/

theorem seg_pad_complete {N : ℕ} (a : Fin N → Bool) :
    ∃ pos : Fin (2 * N + 2) → Fin ((CalendarSeg.pad : CalendarSeg N).len + 1) → ℕ,
      (∀ j, pos j ⟨0, by simp [CalendarSeg.len]⟩ = stdPos a j) ∧
      (∀ j, pos j ⟨(CalendarSeg.pad : CalendarSeg N).len, by omega⟩ = stdPos a j) ∧
      (∀ t j, pos j t ∈ (CalendarSeg.pad : CalendarSeg N).rowAt t.val) ∧
      (∀ t j₁ j₂, pos j₁ t = pos j₂ t → j₁ = j₂) ∧
      (∀ j (t : Fin (CalendarSeg.pad : CalendarSeg N).len),
        pos j ⟨t.val + 1, by omega⟩ ≤ pos j ⟨t.val, by omega⟩ + calendarAscents N j) := by
  refine ⟨fun j _ => stdPos a j, fun _ => rfl, fun _ => rfl, ?_, fun _ _ _ h => stdPos_injective a h,
    fun _ _ => Nat.le_add_right _ _⟩
  intro t j
  unfold CalendarSeg.rowAt CalendarSeg.len CalendarSeg.rows
  split_ifs with ht
  · have ht0 : t.val = 0 := by change t.val < 1 at ht; omega
    simp [ht0, stdPos_in_baseRow]
  · exact stdPos_in_baseRow a j

theorem seg_update_complete {N : ℕ} (v : Fin N) (a a' : Fin N → Bool)
    (htrans : ∀ u : Fin N, u ≠ v → a' u = a u) :
    ∃ pos : Fin (2 * N + 2) → Fin 21 → ℕ,
      (∀ j, pos j ⟨0, by omega⟩ = stdPos a j) ∧
      (∀ j, pos j ⟨20, by omega⟩ = stdPos a' j) ∧
      (∀ t j, pos j t ∈ (CalendarSeg.update v).rowAt t.val) ∧
      (∀ t j₁ j₂, pos j₁ t = pos j₂ t → j₁ = j₂) ∧
      (∀ j (t : Fin 20),
        pos j ⟨t.val + 1, by omega⟩ ≤ pos j ⟨t.val, by omega⟩ + calendarAscents N j) := by
  let posAt (t : ℕ) (useUpper : Bool) : ℕ :=
    if useUpper then updateUpper v t else normalHour (negLit v)
  let pos : Fin (2 * N + 2) → Fin 21 → ℕ := fun j t =>
    if h1 : j.val < N then
      if j.val = v.val then posAt t.val (if t.val ≤ 9 then !(a v) else !(a' v))
      else memPos a ⟨j.val, h1⟩ false
    else if h2 : j.val < 2 * N then
      if j.val - N = v.val then posAt t.val (if t.val ≤ 9 then a v else a' v)
      else memPos a ⟨j.val - N, by omega⟩ true
    else if j.val = 2 * N then topU N
    else topV N
  have hrow_upd : ∀ (t : ℕ), t < 20 →
      (CalendarSeg.update v).rowAt t =
        ((normalSet N).erase (normalHour (posLit v))) ∪ {updateUpper v t, topU N, topV N} := by
    intro t ht; simp [CalendarSeg.rowAt, CalendarSeg.len, CalendarSeg.rows, updateRows, ht]
  have hmem_var : ∀ (t : Fin 21) (b : Bool), posAt t.val b ∈ (CalendarSeg.update v).rowAt t.val := by
    intro t b
    unfold posAt
    by_cases h20 : t.val < 20
    · rw [hrow_upd t.val h20]
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Or.inl ⟨by unfold normalHour; simp, mem_normalSet_iff.mpr ⟨negLit v, rfl⟩⟩
      · simp
    · have ht20 : t.val = 20 := by omega
      simp only [CalendarSeg.rowAt, CalendarSeg.len, CalendarSeg.rows, ht20, updateUpper_20, baseRow]
      change (if b = true then normalHour (posLit v) else normalHour (negLit v)) ∈ normalSet N ∪ {topU N, topV N}
      cases b <;> simp [mem_normalSet_iff]
  have hpos_var_eq : ∀ (asg : Fin N → Bool) (f : Bool) (t : ℕ), (t = 0 ∨ t = 20) →
      posAt t (if f then asg v else !(asg v)) = memPos asg v f := by
    intro asg f t ht
    unfold posAt memPos
    have hup : updateUpper v t = normalHour (posLit v) := by
      rcases ht with rfl | rfl <;> [exact updateUpper_zero v; exact updateUpper_20 v]
    rw [hup]; cases asg v <;> cases f <;> simp
  have hrange_var : ∀ (t : Fin 21) (b : Bool),
      normalHour (negLit v) ≤ posAt t.val b ∧ posAt t.val b ≤ normalHour (posLit v) := by
    intro t b; unfold posAt; split_ifs
    · by_cases h20 : t.val < 20
      · exact ⟨(updateUpper_bounds v t.val h20).1.le, (updateUpper_bounds v t.val h20).2⟩
      · have ht20 : t.val = 20 := by omega
        rw [ht20, updateUpper_20]; have := normalHour_posLit_eq_negLit_add v; omega
    · have := normalHour_posLit_eq_negLit_add v; omega
  have hdiff_var : ∀ (t : Fin 21) (b₁ b₂ : Bool), b₁ ≠ b₂ → posAt t.val b₁ ≠ posAt t.val b₂ := by
    intro t b₁ b₂ hne
    have hgt : normalHour (negLit v) < updateUpper v t.val := by
      by_cases h20 : t.val < 20
      · exact (updateUpper_bounds v t.val h20).1
      · have ht20 : t.val = 20 := by omega
        rw [ht20, updateUpper_20]; have := normalHour_posLit_eq_negLit_add v; omega
    unfold posAt; cases b₁ <;> cases b₂ <;> simp_all <;> omega
  have hne_other : ∀ (t : Fin 21) (b : Bool) (u : Fin N) (f : Bool), u ≠ v →
      posAt t.val b ≠ memPos a u f := by
    intro t b u f hne heq
    have hr := hrange_var t b
    have huv : u.val ≠ v.val := fun e => hne (Fin.ext e)
    unfold memPos at heq
    split_ifs at heq <;> unfold normalHour at hr heq <;> simp at hr heq <;> omega
  refine ⟨pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only [pos, stdPos]
    by_cases h1 : j.val < N
    · simp only [h1, ↓reduceDIte]
      by_cases hv : j.val = v.val
      · simp only [hv, ↓reduceIte, show (0 : ℕ) ≤ 9 by omega]
        have hfv : (⟨v.val, by omega⟩ : Fin N) = v := Fin.ext rfl
        rw [hfv]; exact hpos_var_eq a false 0 (Or.inl rfl)
      · simp [hv]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val < 2 * N
      · simp only [h2, ↓reduceDIte]
        by_cases hv : j.val - N = v.val
        · simp only [hv, ↓reduceIte, show (0 : ℕ) ≤ 9 by omega]
          have hfv : (⟨v.val, by omega⟩ : Fin N) = v := Fin.ext rfl
          rw [hfv]; exact hpos_var_eq a true 0 (Or.inl rfl)
        · simp [hv]
      · simp [h2]
  · intro j; dsimp only [pos, stdPos]
    by_cases h1 : j.val < N
    · simp only [h1, ↓reduceDIte]
      by_cases hv : j.val = v.val
      · simp only [hv, ↓reduceIte, show ¬((20 : ℕ) ≤ 9) by omega]
        have hfv : (⟨v.val, by omega⟩ : Fin N) = v := Fin.ext rfl
        rw [hfv]; exact hpos_var_eq a' false 20 (Or.inr rfl)
      · simp only [hv, ↓reduceIte]
        simp [memPos, htrans ⟨j.val, h1⟩ (fun h => hv (congrArg Fin.val h))]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val < 2 * N
      · simp only [h2, ↓reduceDIte]
        by_cases hv : j.val - N = v.val
        · simp only [hv, ↓reduceIte, show ¬((20 : ℕ) ≤ 9) by omega]
          have hfv : (⟨v.val, by omega⟩ : Fin N) = v := Fin.ext rfl
          rw [hfv]; exact hpos_var_eq a' true 20 (Or.inr rfl)
        · simp only [hv, ↓reduceIte]
          simp [memPos, htrans ⟨j.val - N, by omega⟩ (fun h => hv (congrArg Fin.val h))]
      · simp [h2]
  · intro t j
    have hmem_other : ∀ (u : Fin N) (f : Bool), u ≠ v →
        memPos a u f ∈ (CalendarSeg.update v).rowAt t.val := by
      intro u f hne
      have hne_pos : memPos a u f ≠ normalHour (posLit v) := by
        unfold memPos; split_ifs <;> unfold normalHour <;> simp <;>
          exact fun h => hne (Fin.ext (by omega))
      by_cases h20 : t.val < 20
      · rw [hrow_upd t.val h20]
        simp only [Finset.mem_union, Finset.mem_erase]
        exact Or.inl ⟨hne_pos, memPos_in_normalSet a u f⟩
      · simp only [CalendarSeg.rowAt, CalendarSeg.len, h20, ↓reduceDIte,
          baseRow, Finset.mem_union]
        exact Or.inl (memPos_in_normalSet a u f)
    dsimp only [pos]
    by_cases h1 : j.val < N
    · simp only [h1, ↓reduceDIte]; by_cases hv : j.val = v.val
      · simp only [hv, ↓reduceIte]; exact hmem_var t _
      · simp only [hv, ↓reduceIte]; exact hmem_other _ _ (fun h => hv (congrArg Fin.val h))
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val < 2 * N
      · simp only [h2, ↓reduceDIte]; by_cases hv : j.val - N = v.val
        · simp only [hv, ↓reduceIte]; exact hmem_var t _
        · simp only [hv, ↓reduceIte]; exact hmem_other _ _ (fun h => hv (congrArg Fin.val h))
      · simp only [h2, ↓reduceDIte]
        unfold CalendarSeg.rowAt CalendarSeg.len CalendarSeg.rows updateRows
        by_cases h20 : t.val < 20 <;> split_ifs <;> simp [baseRow]
  · intro t j₁ j₂ heq
    have hlt_top : ∀ b, posAt t.val b < topU N := fun b => by
      have := (hrange_var t b).2; have := normalHour_lt_topU (posLit v); omega
    have hclass : ∀ j : Fin (2 * N + 2),
        (∃ h1 : j.val < N, j.val = v.val ∧ pos j t = posAt t.val (if t.val ≤ 9 then !(a v) else !(a' v))) ∨
        (∃ _ : ¬j.val < N, ∃ h2 : j.val < 2 * N, j.val - N = v.val ∧ pos j t = posAt t.val (if t.val ≤ 9 then a v else a' v)) ∨
        (∃ h1 : j.val < N, j.val ≠ v.val ∧ pos j t = memPos a ⟨j.val, h1⟩ false) ∨
        (∃ h1 : ¬j.val < N, ∃ h2 : j.val < 2 * N, j.val - N ≠ v.val ∧ pos j t = memPos a ⟨j.val - N, by omega⟩ true) ∨
        (j.val = 2 * N ∧ pos j t = topU N) ∨
        (j.val = 2 * N + 1 ∧ pos j t = topV N) := by
      intro j; dsimp only [pos]
      by_cases h1 : j.val < N
      · by_cases hv : j.val = v.val
        · exact Or.inl ⟨h1, hv, by simp [hv]⟩
        · exact Or.inr (Or.inr (Or.inl ⟨h1, hv, by simp [h1, hv]⟩))
      · by_cases h2 : j.val < 2 * N
        · by_cases hv : j.val - N = v.val
          · exact Or.inr (Or.inl ⟨h1, h2, hv, by simp [h1, h2, hv]⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hv, by simp [h1, h2, hv]⟩)))
        · by_cases h2N : j.val = 2 * N
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2N, by
              have hne_lt : ¬(2 * N < N) := by have := v.isLt; omega
              simp only [h2N, hne_lt, show ¬(2 * N < 2 * N) by omega, ↓reduceDIte, ↓reduceIte]⟩))))
          · have h2N1 : j.val = 2 * N + 1 := by have := j.isLt; omega
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2N1, ?_⟩))))
            have hne_lt : ¬(2 * N + 1 < N) := by omega
            have hne_2lt : ¬(2 * N + 1 < 2 * N) := by omega
            simp only [h2N1, hne_lt, hne_2lt, show 2 * N + 1 ≠ 2 * N by omega, ↓reduceDIte, ↓reduceIte]
    rcases hclass j₁ with ⟨h1, hv1, e1⟩ | ⟨h1, h2, hv1, e1⟩ | ⟨h1, hv1, e1⟩ | ⟨h1, h2, hv1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rcases hclass j₂ with ⟨g1, gv2, e2⟩ | ⟨g1, g2, gv2, e2⟩ | ⟨g1, gv2, e2⟩ | ⟨g1, g2, gv2, e2⟩ | ⟨g1, e2⟩ | ⟨g1, e2⟩ <;>
    rw [e1, e2] at heq
    · exact Fin.ext (by omega)
    · exact (hdiff_var t _ _ (by split_ifs <;> cases a v <;> cases a' v <;> simp) heq).elim
    · exact (hne_other t _ ⟨j₂.val, g1⟩ false (fun h => gv2 (congrArg Fin.val h)) heq).elim
    · exact (hne_other t _ ⟨j₂.val - N, by omega⟩ true (fun h => gv2 (congrArg Fin.val h)) heq).elim
    · have := hlt_top (if t.val ≤ 9 then !(a v) else !(a' v)); omega
    · have := hlt_top (if t.val ≤ 9 then !(a v) else !(a' v)); unfold topV at heq; omega
    · exact (hdiff_var t _ _ (by split_ifs <;> cases a v <;> cases a' v <;> simp) heq).elim
    · exact Fin.ext (by omega)
    · exact (hne_other t _ ⟨j₂.val, g1⟩ false (fun h => gv2 (congrArg Fin.val h)) heq).elim
    · exact (hne_other t _ ⟨j₂.val - N, by omega⟩ true (fun h => gv2 (congrArg Fin.val h)) heq).elim
    · have := hlt_top (if t.val ≤ 9 then a v else a' v); omega
    · have := hlt_top (if t.val ≤ 9 then a v else a' v); unfold topV at heq; omega
    · exact (hne_other t _ ⟨j₁.val, h1⟩ false (fun h => hv1 (congrArg Fin.val h)) heq.symm).elim
    · exact (hne_other t _ ⟨j₁.val, h1⟩ false (fun h => hv1 (congrArg Fin.val h)) heq.symm).elim
    · have hv := (memPos_inj a _ _ _ _ heq).1; exact Fin.ext (by have := congrArg Fin.val hv; dsimp only at this; exact this)
    · cases (memPos_inj a _ _ _ _ heq).2
    · have := memPos_lt_topU a ⟨j₁.val, h1⟩ false; omega
    · have := memPos_lt_topU a ⟨j₁.val, h1⟩ false; unfold topV at heq; omega
    · exact (hne_other t _ ⟨j₁.val - N, by omega⟩ true (fun h => hv1 (congrArg Fin.val h)) heq.symm).elim
    · exact (hne_other t _ ⟨j₁.val - N, by omega⟩ true (fun h => hv1 (congrArg Fin.val h)) heq.symm).elim
    · cases (memPos_inj a _ _ _ _ heq).2
    · have hv := (memPos_inj a _ _ _ _ heq).1; exact Fin.ext (by have := congrArg Fin.val hv; dsimp only at this; omega)
    · have := memPos_lt_topU a ⟨j₁.val - N, by omega⟩ true; omega
    · have := memPos_lt_topU a ⟨j₁.val - N, by omega⟩ true; unfold topV at heq; omega
    · have := hlt_top (if t.val ≤ 9 then !(a v) else !(a' v)); omega
    · have := hlt_top (if t.val ≤ 9 then a v else a' v); omega
    · have := memPos_lt_topU a ⟨j₂.val, g1⟩ false; omega
    · have := memPos_lt_topU a ⟨j₂.val - N, by omega⟩ true; omega
    · exact Fin.ext (by omega)
    · unfold topV at heq; omega
    · have := hlt_top (if t.val ≤ 9 then !(a v) else !(a' v)); unfold topV at heq; omega
    · have := hlt_top (if t.val ≤ 9 then a v else a' v); unfold topV at heq; omega
    · have := memPos_lt_topU a ⟨j₂.val, g1⟩ false; unfold topV at heq; omega
    · have := memPos_lt_topU a ⟨j₂.val - N, by omega⟩ true; unfold topV at heq; omega
    · unfold topV at heq; omega
    · exact Fin.ext (by omega)
  · intro j t
    have hstep_b : ∀ (b₁ b₂ : Bool), (t.val = 9 ∨ b₁ = b₂) →
        posAt (t.val + 1) b₂ ≤ posAt t.val b₁ + 1 := by
      intro b₁ b₂ hcond
      rcases hcond with h9 | rfl
      · unfold posAt updateUpper; simp only [h9]
        cases b₁ <;> cases b₂ <;> simp; omega
      · unfold posAt; cases b₁
        · simp
        · simp only [↓reduceIte]; exact updateUpper_step_le v t.val
    dsimp only [pos, calendarAscents]
    by_cases h1 : j.val < N
    · simp only [h1, ↓reduceDIte, ↓reduceIte]
      by_cases hv : j.val = v.val
      · simp only [hv, ↓reduceIte]
        apply hstep_b; by_cases h9 : t.val = 9
        · exact Or.inl h9
        · right; by_cases hle : t.val ≤ 9
          · simp [hle, show t.val + 1 ≤ 9 by omega]
          · simp [hle, show ¬(t.val + 1 ≤ 9) by omega]
      · simp [hv]
    · simp only [h1, ↓reduceDIte, ↓reduceIte]
      by_cases h2 : j.val < 2 * N
      · simp only [h2, ↓reduceDIte, ↓reduceIte]
        by_cases hv : j.val - N = v.val
        · simp only [hv, ↓reduceIte]
          have hle := hstep_b (if t.val ≤ 9 then a v else a' v) (if t.val + 1 ≤ 9 then a v else a' v)
            (by by_cases h9 : t.val = 9
                · exact Or.inl h9
                · right; by_cases hle : t.val ≤ 9
                  · simp [hle, show t.val + 1 ≤ 9 by omega]
                  · simp [hle, show ¬(t.val + 1 ≤ 9) by omega])
          omega
        · simp [hv]
      · simp [h2]

theorem seg_test_complete {N : ℕ} (cl : Clause N) (a : Fin N → Bool) (heval : evalClause a cl) :
    ∃ pos : Fin (2 * N + 2) → Fin (cl.lits.length + 4) → ℕ,
      (∀ j, pos j ⟨0, by omega⟩ = stdPos a j) ∧
      (∀ j, pos j ⟨cl.lits.length + 3, by omega⟩ = stdPos a j) ∧
      (∀ t j, pos j t ∈ (CalendarSeg.test cl).rowAt t.val) ∧
      (∀ t j₁ j₂, pos j₁ t = pos j₂ t → j₁ = j₂) ∧
      (∀ j (t : Fin (cl.lits.length + 3)),
        pos j ⟨t.val + 1, by omega⟩ ≤ pos j ⟨t.val, by omega⟩ + calendarAscents N j) := by
  obtain ⟨j₀, hj₀⟩ := heval
  obtain ⟨tr, hdipped, hA0, hB0, hAend, hBend⟩ := clauseTest_complete cl j₀
  let dipLit : Fin (2 * N) := cl.lits.get j₀
  let dipVar : Fin N := ⟨dipLit.val / 2, by omega⟩
  have hfast_at_dip : memPos a dipVar true = normalHour dipLit :=
    (memPos_eq_lit a dipLit).mpr hj₀
  let pos : Fin (2 * N + 2) → Fin (cl.lits.length + 4) → ℕ := fun j t =>
    if h1 : j.val < N then memPos a ⟨j.val, h1⟩ false
    else if h2 : j.val < 2 * N then
      let v : Fin N := ⟨j.val - N, by omega⟩
      if t.val = j₀.val + 1 ∧ v = dipVar then dipHour dipLit else memPos a v true
    else if j.val = 2 * N then tr.a t else tr.b t
  let lowOf (t : Fin (cl.lits.length + 4)) : ℕ :=
    if t.val = 0 ∨ t.val = cl.lits.length + 3 then topU N
    else if h : t.val ≤ cl.lits.length then
      if t.val = j₀.val + 1 then normalHour dipLit
      else dipHour (cl.lits.get ⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩)
    else if t.val = cl.lits.length + 1 then topU N
    else topU N + bigL N + 1
  let highOf (t : Fin (cl.lits.length + 4)) : ℕ :=
    if t.val = 0 ∨ t.val = cl.lits.length + 3 then topV N
    else if t.val ≤ cl.lits.length + 1 then (clauseExtraRow cl t.val).2
    else topU N + bigL N + 2
  have hrow_AB : ∀ t, (tr.a t = lowOf t ∧ tr.b t = highOf t) ∨ (tr.a t = highOf t ∧ tr.b t = lowOf t) := by
    intro t
    have hocc := tr.hoccupy t
    rw [hdipped] at hocc
    dsimp only [lowOf, highOf]
    by_cases h0 : t.val = 0 ∨ t.val = cl.lits.length + 3
    · have ht0 : t = 0 ∨ t.val = cl.lits.length + 3 := by
        rcases h0 with h | h; exact Or.inl (Fin.ext h); exact Or.inr h
      simp only [h0, ↓reduceIte] at hocc ⊢
      exact by simpa only [ht0, ↓reduceIte] using hocc
    · have ht0 : ¬(t = 0 ∨ t.val = cl.lits.length + 3) := by
        rintro (h | h); exact h0 (Or.inl (congrArg Fin.val h)); exact h0 (Or.inr h)
      simp only [h0, ↓reduceIte] at hocc ⊢
      by_cases hle : t.val ≤ cl.lits.length
      · simp only [hle, ↓reduceDIte, show t.val ≤ cl.lits.length + 1 by omega, ↓reduceIte] at hocc ⊢
        by_cases hj : t.val = j₀.val + 1
        · have hfin : (⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩ : Fin cl.lits.length) = j₀ :=
            Fin.ext (by dsimp only; omega)
          have hdip_eq : (if decide ((⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩ : Fin cl.lits.length) = j₀) = true
              then normalHour (cl.lits.get ⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩)
              else dipHour (cl.lits.get ⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩)) = normalHour dipLit := by
            rw [hfin]; simp [dipLit]
          rw [hdip_eq] at hocc
          simpa only [hj, ↓reduceIte] using hocc
        · have hne : (⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩ : Fin cl.lits.length) ≠ j₀ :=
            fun h => hj (by have := congrArg Fin.val h; dsimp only at this; omega)
          simpa only [hj, hne, decide_false, Bool.false_eq_true, ↓reduceIte, List.get_eq_getElem] using hocc
      · simp only [hle, ↓reduceDIte] at hocc ⊢
        by_cases ht : t.val = cl.lits.length + 1
        · simpa only [ht, le_refl, ↓reduceIte] using hocc
        · simpa only [ht, show ¬(t.val ≤ cl.lits.length + 1) by omega, ↓reduceIte] using hocc
  have hlow_lt_high : ∀ t, lowOf t < highOf t := by
    intro t; dsimp only [lowOf, highOf]
    by_cases h0 : t.val = 0 ∨ t.val = cl.lits.length + 3
    · simp only [h0, ↓reduceIte]; unfold topV; omega
    · simp only [h0, ↓reduceIte]
      by_cases hle : t.val ≤ cl.lits.length
      · simp only [hle, ↓reduceDIte, show t.val ≤ cl.lits.length + 1 by omega, ↓reduceIte]
        have hgt := high_gt_topU cl t.val (by omega) (by omega)
        split_ifs
        · have := normalHour_lt_topU dipLit; omega
        · have := normalHour_lt_topU (cl.lits.get ⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩)
          have := dipHour_add_two (cl.lits.get ⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩); omega
      · simp only [hle, ↓reduceDIte]
        by_cases ht : t.val = cl.lits.length + 1
        · simp only [ht, ↓reduceIte, le_rfl]
          have := high_gt_topU cl (cl.lits.length + 1) (by omega) le_rfl; omega
        · simp only [ht, show ¬(t.val ≤ cl.lits.length + 1) by omega, ↓reduceIte]; omega
  have hmem_ne_AB : ∀ t (j : Fin (2 * N + 2)), j.val < 2 * N → pos j t ≠ tr.a t ∧ pos j t ≠ tr.b t := by
    intro t j hj
    have hnot_pair : ∀ x, (x = lowOf t ∨ x = highOf t) → pos j t ≠ x := by
      intro x hx
      have hlt_u : pos j t < topU N := by
        dsimp only [pos]; split_ifs
        · exact memPos_lt_topU a _ _
        · have := normalHour_lt_topU dipLit; have := dipHour_add_two dipLit; omega
        · exact memPos_lt_topU a _ _
      rcases hx with rfl | rfl
      · dsimp only [lowOf]
        by_cases h0 : t.val = 0 ∨ t.val = cl.lits.length + 3
        · simp only [h0, ↓reduceIte]; omega
        · simp only [h0, ↓reduceIte]
          by_cases hle : t.val ≤ cl.lits.length
          · simp only [hle, ↓reduceDIte]
            by_cases hj0 : t.val = j₀.val + 1
            · simp only [hj0, ↓reduceIte]
              dsimp only [pos]
              have hfin : (⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩ : Fin cl.lits.length) = j₀ :=
                Fin.ext (by dsimp only; omega)
              by_cases a1 : j.val < N
              · simp only [a1, ↓reduceDIte]
                intro h; cases (memPos_inj a _ dipVar false true (h.trans hfast_at_dip.symm)).2
              · simp only [a1, hj, ↓reduceDIte]
                by_cases a3 : t.val = j₀.val + 1 ∧ (⟨j.val - N, by omega⟩ : Fin N) = dipVar
                · simp only [a3, and_self, ↓reduceIte]
                  intro h; exact dipHour_not_mem_normalSet dipLit (h ▸ mem_normalSet_iff.mpr ⟨dipLit, rfl⟩)
                · simp only [a3, ↓reduceIte]
                  intro h; exact a3 ⟨hj0, (memPos_inj a _ dipVar true true (h.trans hfast_at_dip.symm)).1⟩
            · simp only [hj0, ↓reduceIte]
              have hdn := dipHour_not_mem_normalSet (cl.lits.get ⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩)
              dsimp only [pos]
              by_cases a1 : j.val < N
              · simp only [a1, ↓reduceDIte]
                intro h; exact hdn (h ▸ memPos_in_normalSet a _ _)
              · simp only [a1, hj, ↓reduceDIte, hj0, false_and, ↓reduceIte]
                intro h; exact hdn (h ▸ memPos_in_normalSet a _ _)
          · simp only [hle, ↓reduceDIte]; split_ifs <;> omega
      · dsimp only [highOf]
        by_cases h0 : t.val = 0 ∨ t.val = cl.lits.length + 3
        · simp only [h0, ↓reduceIte]; unfold topV; omega
        · simp only [h0, ↓reduceIte]
          by_cases hle : t.val ≤ cl.lits.length + 1
          · simp only [hle, ↓reduceIte]; have := high_gt_topU cl t.val (by omega) hle; omega
          · simp only [hle, ↓reduceIte]; omega
    rcases hrow_AB t with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact ⟨hnot_pair _ (Or.inl hA), hnot_pair _ (Or.inr hB)⟩
    · exact ⟨hnot_pair _ (Or.inr hA), hnot_pair _ (Or.inl hB)⟩
  refine ⟨pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only [pos, stdPos]
    by_cases h1 : j.val < N
    · simp [h1]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val < 2 * N
      · simp [h2]
      · simp only [h2, ↓reduceDIte]
        by_cases h2N : j.val = 2 * N <;> simp only [h2N, ↓reduceIte]
        · exact hA0
        · exact hB0
  · intro j; dsimp only [pos, stdPos]
    by_cases h1 : j.val < N
    · simp [h1]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val < 2 * N
      · simp [h2, show cl.lits.length + 3 ≠ j₀.val + 1 by have := j₀.isLt; omega]
      · simp only [h2, ↓reduceDIte]
        by_cases h2N : j.val = 2 * N <;> simp [h2N, hAend, hBend]
  · intro t j
    have hrow_eq : (CalendarSeg.test cl).rowAt t.val =
        if t.val = 0 ∨ t.val = cl.lits.length + 3 then baseRow N
        else if h : t.val ≤ cl.lits.length then
          normalSet N ∪ {dipHour (cl.lits.get ⟨t.val - 1, by
            have := List.length_pos_of_ne_nil cl.hne; omega⟩), (clauseExtraRow cl t.val).2}
        else if t.val = cl.lits.length + 1 then
          normalSet N ∪ {topU N, (clauseExtraRow cl t.val).2}
        else normalSet N ∪ {topU N + bigL N + 1, topU N + bigL N + 2} := by
      unfold CalendarSeg.rowAt CalendarSeg.len CalendarSeg.rows clauseTestRows
      by_cases hlt : t.val < cl.lits.length + 3
      · simp only [hlt, ↓reduceDIte]
        by_cases h0 : t.val = 0 <;> simp [h0, show t.val ≠ cl.lits.length + 3 by omega]
      · have ht_eq : t.val = cl.lits.length + 3 := by omega
        simp [ht_eq]
    rw [hrow_eq]; dsimp only [pos]
    have hnorm_in : ∀ (v : Fin N) (f : Bool),
        memPos a v f ∈
          (if t.val = 0 ∨ t.val = cl.lits.length + 3 then baseRow N
           else if h : t.val ≤ cl.lits.length then
             normalSet N ∪ {dipHour (cl.lits.get ⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩), (clauseExtraRow cl t.val).2}
           else if t.val = cl.lits.length + 1 then
             normalSet N ∪ {topU N, (clauseExtraRow cl t.val).2}
           else normalSet N ∪ {topU N + bigL N + 1, topU N + bigL N + 2}) := by
      intro v f; split_ifs
      · exact Finset.mem_union_left _ (memPos_in_normalSet a v f)
      · exact Finset.mem_union_left _ (memPos_in_normalSet a v f)
      · exact Finset.mem_union_left _ (memPos_in_normalSet a v f)
      · exact Finset.mem_union_left _ (memPos_in_normalSet a v f)
    by_cases h1 : j.val < N
    · simp only [h1, ↓reduceDIte]; exact hnorm_in _ _
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val < 2 * N
      · simp only [h2, ↓reduceDIte]
        by_cases hdip : t.val = j₀.val + 1 ∧ (⟨j.val - N, by omega⟩ : Fin N) = dipVar
        · simp only [hdip, and_self, ↓reduceIte]
          have h0 : ¬(j₀.val + 1 = 0 ∨ j₀.val + 1 = cl.lits.length + 3) := by have := j₀.isLt; omega
          have hle : j₀.val + 1 ≤ cl.lits.length := by have := j₀.isLt; omega
          have hfin : (⟨j₀.val + 1 - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩ : Fin cl.lits.length) = j₀ :=
            Fin.ext (by dsimp only; omega)
          have hget : cl.lits.get ⟨j₀.val + 1 - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩ = dipLit :=
            congrArg cl.lits.get hfin
          simp only [h0, ↓reduceIte, hle, ↓reduceDIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inl (congrArg dipHour hget.symm))
        · simp only [hdip, ↓reduceIte]; exact hnorm_in _ _
      · simp only [h2, ↓reduceDIte]
        have hpair_in : ∀ x, (x = lowOf t ∨ x = highOf t) →
            x ∈ (if t.val = 0 ∨ t.val = cl.lits.length + 3 then baseRow N
                 else if h : t.val ≤ cl.lits.length then
                   normalSet N ∪ {dipHour (cl.lits.get ⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩), (clauseExtraRow cl t.val).2}
                 else if t.val = cl.lits.length + 1 then
                   normalSet N ∪ {topU N, (clauseExtraRow cl t.val).2}
                 else normalSet N ∪ {topU N + bigL N + 1, topU N + bigL N + 2}) := by
          intro x hx; rcases hx with rfl | rfl
          · dsimp only [lowOf]
            by_cases h0 : t.val = 0 ∨ t.val = cl.lits.length + 3
            · have h0' : t = 0 ∨ t.val = cl.lits.length + 3 := by
                rcases h0 with h | h; exact Or.inl (Fin.ext h); exact Or.inr h
              simp [h0', baseRow]
            · have h0' : ¬(t = 0 ∨ t.val = cl.lits.length + 3) := by
                rintro (h | h); exact h0 (Or.inl (congrArg Fin.val h)); exact h0 (Or.inr h)
              simp only [h0, ↓reduceIte]
              by_cases hle : t.val ≤ cl.lits.length
              · simp only [hle, ↓reduceDIte]
                by_cases hj0 : t.val = j₀.val + 1
                · simp [hj0, mem_normalSet_iff]
                · simp [hj0]
              · simp only [hle, ↓reduceDIte]
                by_cases ht : t.val = cl.lits.length + 1 <;> simp [ht]
          · dsimp only [highOf]
            by_cases h0 : t.val = 0 ∨ t.val = cl.lits.length + 3
            · have h0' : t = 0 ∨ t.val = cl.lits.length + 3 := by
                rcases h0 with h | h; exact Or.inl (Fin.ext h); exact Or.inr h
              simp [h0', baseRow]
            · have h0' : ¬(t = 0 ∨ t.val = cl.lits.length + 3) := by
                rintro (h | h); exact h0 (Or.inl (congrArg Fin.val h)); exact h0 (Or.inr h)
              simp only [h0, ↓reduceIte]
              by_cases hle : t.val ≤ cl.lits.length
              · simp [hle, show t.val ≤ cl.lits.length + 1 by omega]
              · simp only [hle, ↓reduceDIte]
                by_cases ht : t.val = cl.lits.length + 1
                · simp [ht]
                · simp [ht, show ¬(t.val ≤ cl.lits.length + 1) by omega]
        rcases hrow_AB t with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> by_cases h2N : j.val = 2 * N <;> simp only [h2N, ↓reduceIte]
        · exact hpair_in _ (Or.inl hA)
        · exact hpair_in _ (Or.inr hB)
        · exact hpair_in _ (Or.inr hA)
        · exact hpair_in _ (Or.inl hB)
  · intro t j₁ j₂ heq
    have hAB_ne : tr.a t ≠ tr.b t := by
      have hlt := hlow_lt_high t
      rcases hrow_AB t with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rw [hA, hB] <;> omega
    by_cases h1 : j₁.val < 2 * N <;> by_cases h2 : j₂.val < 2 * N
    · have hd_iff : ∀ j : Fin (2 * N + 2), j.val < 2 * N →
          (pos j t = dipHour dipLit ↔ t.val = j₀.val + 1 ∧ ¬j.val < N ∧ j.val - N = dipVar.val) := by
        intro j hj; dsimp only [pos]; constructor
        · intro h
          by_cases a1 : j.val < N
          · simp only [a1, ↓reduceDIte] at h
            exact (dipHour_not_mem_normalSet dipLit (h ▸ memPos_in_normalSet a _ _)).elim
          · simp only [a1, hj, ↓reduceDIte] at h
            by_cases a3 : t.val = j₀.val + 1 ∧ (⟨j.val - N, by omega⟩ : Fin N) = dipVar
            · exact ⟨a3.1, a1, congrArg Fin.val a3.2⟩
            · simp only [a3, ↓reduceIte] at h
              exact (dipHour_not_mem_normalSet dipLit (h ▸ memPos_in_normalSet a _ _)).elim
        · rintro ⟨htj, hnl, hdv⟩
          have hv : (⟨j.val - N, by omega⟩ : Fin N) = dipVar := Fin.ext hdv
          simp [hnl, hj, htj, hv]
      by_cases hdip1 : pos j₁ t = dipHour dipLit
      · have p1 := (hd_iff j₁ h1).mp hdip1
        have p2 := (hd_iff j₂ h2).mp (heq.symm.trans hdip1)
        exact Fin.ext (by omega)
      · have hdip2 : pos j₂ t ≠ dipHour dipLit := fun h => hdip1 (heq.trans h)
        have hpos_std : ∀ j : Fin (2 * N + 2), j.val < 2 * N → pos j t ≠ dipHour dipLit → pos j t = stdPos a j := by
          intro j hj hnd; dsimp only [pos, stdPos]
          by_cases a1 : j.val < N
          · simp [a1]
          · simp only [a1, hj, ↓reduceDIte] at hnd ⊢
            by_cases a3 : t.val = j₀.val + 1 ∧ (⟨j.val - N, by omega⟩ : Fin N) = dipVar
            · exact (hnd (by dsimp only [pos]; simp [a1, hj, a3])).elim
            · simp [a3]
        exact stdPos_injective a ((hpos_std j₁ h1 hdip1).symm.trans (heq.trans (hpos_std j₂ h2 hdip2)))
    · have ⟨hA, hB⟩ := hmem_ne_AB t j₁ h1
      dsimp only [pos] at heq; simp only [h2, show ¬j₂.val < N by omega, ↓reduceDIte] at heq
      by_cases h2N : j₂.val = 2 * N <;> simp only [h2N, ↓reduceIte] at heq
      · exact (hA heq).elim
      · exact (hB heq).elim
    · have ⟨hA, hB⟩ := hmem_ne_AB t j₂ h2
      dsimp only [pos] at heq; simp only [h1, show ¬j₁.val < N by omega, ↓reduceDIte] at heq
      by_cases h2N : j₁.val = 2 * N <;> simp only [h2N, ↓reduceIte] at heq
      · exact (hA heq.symm).elim
      · exact (hB heq.symm).elim
    · dsimp only [pos] at heq
      simp only [h1, h2, show ¬j₁.val < N by omega, show ¬j₂.val < N by omega, ↓reduceDIte] at heq
      by_cases hA1 : j₁.val = 2 * N <;> by_cases hA2 : j₂.val = 2 * N
      · exact Fin.ext (by omega)
      · simp only [hA1, hA2, ↓reduceIte] at heq; exact (hAB_ne heq).elim
      · simp only [hA1, hA2, ↓reduceIte] at heq; exact (hAB_ne heq.symm).elim
      · exact Fin.ext (by omega)
  · intro j t; dsimp only [pos, calendarAscents]
    by_cases h1 : j.val < N
    · simp [h1]
    · simp only [h1, ↓reduceDIte, ↓reduceIte]
      by_cases h2 : j.val < 2 * N
      · simp only [h2, ↓reduceDIte, ↓reduceIte]
        have := dipHour_add_two dipLit
        by_cases hstep : t.val + 1 = j₀.val + 1 ∧ (⟨j.val - N, by omega⟩ : Fin N) = dipVar
        · have htne : t.val ≠ j₀.val + 1 := by omega
          simp only [hstep, and_self, htne, false_and, ↓reduceIte]
          rw [hfast_at_dip]; omega
        · simp only [hstep, ↓reduceIte]
          by_cases hprev : t.val = j₀.val + 1 ∧ (⟨j.val - N, by omega⟩ : Fin N) = dipVar
          · simp only [hprev, and_self, ↓reduceIte]; rw [hfast_at_dip]; omega
          · simp only [hprev, ↓reduceIte]; omega
      · simp only [h2, ↓reduceDIte, ↓reduceIte]
        have hst := tr.hstep t
        by_cases h2N : j.val = 2 * N <;> simp only [h2N, ↓reduceIte]
        · exact hst.1
        · exact hst.2

theorem seg_complete {N : ℕ} (seg : CalendarSeg N) (a a' : Fin N → Bool)
    (htrans : seg.trans a a') :
    ∃ pos : Fin (2 * N + 2) → Fin (seg.len + 1) → ℕ,
      (∀ j, pos j ⟨0, by omega⟩ = stdPos a j) ∧
      (∀ j, pos j ⟨seg.len, by omega⟩ = stdPos a' j) ∧
      (∀ t j, pos j t ∈ seg.rowAt t.val) ∧
      (∀ t j₁ j₂, pos j₁ t = pos j₂ t → j₁ = j₂) ∧
      (∀ j (t : Fin seg.len),
        pos j ⟨t.val + 1, by omega⟩ ≤ pos j ⟨t.val, by omega⟩ + calendarAscents N j) := by
  cases seg with
  | pad =>
      change a' = a at htrans
      rw [htrans]
      exact seg_pad_complete a
  | update v =>
      exact seg_update_complete v a a' htrans
  | test cl =>
      obtain ⟨ha_eq, heval⟩ := htrans
      rw [ha_eq]
      exact seg_test_complete cl a heval

/-! ## Composition over segment lists -/

def segListLen {N : ℕ} (segs : List (CalendarSeg N)) : ℕ :=
  (segs.map CalendarSeg.len).sum

def segListRows {N : ℕ} (segs : List (CalendarSeg N)) : List (Finset ℕ) :=
  segs.flatMap CalendarSeg.rows

lemma segListLen_append {N : ℕ} (s₁ s₂ : List (CalendarSeg N)) :
    segListLen (s₁ ++ s₂) = segListLen s₁ + segListLen s₂ := by
  simp [segListLen]

lemma length_segListRows {N : ℕ} (segs : List (CalendarSeg N)) :
    (segListRows segs).length = segListLen segs := by
  induction segs with
  | nil => simp [segListRows, segListLen]
  | cons seg rest ih =>
      simp only [segListRows, segListLen, List.flatMap_cons, List.length_append,
        List.map_cons, List.sum_cons, seg.length_rows]
      exact congrArg (seg.len + ·) ih

def segListTrans {N : ℕ} : List (CalendarSeg N) → (Fin N → Bool) → (Fin N → Bool) → Prop
  | [], a, a' => a' = a
  | seg :: rest, a, a' => ∃ mid, seg.trans a mid ∧ segListTrans rest mid a'

lemma segListTrans_append {N : ℕ} (s₁ s₂ : List (CalendarSeg N)) (a a' : Fin N → Bool) :
    segListTrans (s₁ ++ s₂) a a' ↔ ∃ mid, segListTrans s₁ a mid ∧ segListTrans s₂ mid a' := by
  induction s₁ generalizing a with
  | nil => simp [segListTrans]
  | cons seg rest ih =>
      simp only [List.cons_append, segListTrans, ih]
      exact ⟨fun ⟨m1, h1, m2, h2, h3⟩ => ⟨m2, ⟨m1, h1, h2⟩, h3⟩,
             fun ⟨m2, ⟨m1, h1, h2⟩, h3⟩ => ⟨m1, h1, m2, h2, h3⟩⟩

theorem segList_complete {N : ℕ} (segs : List (CalendarSeg N)) (a a' : Fin N → Bool)
    (htrans : segListTrans segs a a') :
    ∃ pos : Fin (2 * N + 2) → Fin (segListLen segs + 1) → ℕ,
      (∀ j, pos j ⟨0, by omega⟩ = stdPos a j) ∧
      (∀ j, pos j ⟨segListLen segs, by omega⟩ = stdPos a' j) ∧
      (∀ t : Fin (segListLen segs), ∀ j,
        pos j ⟨t.val, by omega⟩ ∈ (segListRows segs)[t.val]'(by rw [length_segListRows]; exact t.isLt)) ∧
      (∀ t : Fin (segListLen segs), ∀ j₁ j₂,
        pos j₁ ⟨t.val, by omega⟩ = pos j₂ ⟨t.val, by omega⟩ → j₁ = j₂) ∧
      (∀ j (t : Fin (segListLen segs)),
        pos j ⟨t.val + 1, by omega⟩ ≤ pos j ⟨t.val, by omega⟩ + calendarAscents N j) := by
  induction segs generalizing a with
  | nil =>
      change a' = a at htrans
      rw [htrans]
      exact ⟨fun j _ => stdPos a j, fun _ => rfl, fun _ => rfl,
        fun t => (Nat.not_lt_zero _ t.isLt).elim,
        fun t => (Nat.not_lt_zero _ t.isLt).elim,
        fun _ t => (Nat.not_lt_zero _ t.isLt).elim⟩
  | cons seg rest ih =>
      obtain ⟨mid, h1, h2⟩ := htrans
      obtain ⟨p1, hp1_0, hp1_end, hp1_row, hp1_dist, hp1_asc⟩ := seg_complete seg a mid h1
      obtain ⟨p2, hp2_0, hp2_end, hp2_row, hp2_dist, hp2_asc⟩ := ih mid h2
      let segmentLength1 := seg.len
      let segmentLength2 := segListLen rest
      have hlen_eq : segListLen (seg :: rest) = segmentLength1 + segmentLength2 := by simp [segListLen, segmentLength1, segmentLength2]
      let pos : Fin (2 * N + 2) → Fin (segListLen (seg :: rest) + 1) → ℕ := fun j t =>
        if h : t.val < segmentLength1 then p1 j ⟨t.val, by omega⟩
        else p2 j ⟨t.val - segmentLength1, by omega⟩
      refine ⟨pos, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hL1 : 0 < segmentLength1
        · simp only [pos, hL1, ↓reduceDIte]; exact hp1_0 j
        · have h0 : segmentLength1 = 0 := by omega
          have hfin2 : (⟨0 - segmentLength1, by omega⟩ : Fin (segmentLength2 + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hfin1 : (⟨segmentLength1, by omega⟩ : Fin (segmentLength1 + 1)) = ⟨0, by omega⟩ := Fin.ext h0
          simp only [pos, hL1, ↓reduceDIte]
          rw [hfin2, hp2_0 j, ← hp1_end j, hfin1, hp1_0 j]
      · intro j
        simp only [pos, show ¬(segListLen (seg :: rest) < segmentLength1) by omega, ↓reduceDIte]
        have hfin : (⟨segListLen (seg :: rest) - segmentLength1, by omega⟩ : Fin (segmentLength2 + 1)) = ⟨segmentLength2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]; exact hp2_end j
      · intro t j
        simp only [pos, segListRows, List.flatMap_cons]
        by_cases hlt : t.val < segmentLength1
        · simp only [hlt, ↓reduceDIte]
          rw [List.getElem_append_left (by rw [seg.length_rows]; exact hlt)]
          have hr := hp1_row ⟨t.val, by omega⟩ j
          simp only [CalendarSeg.rowAt, show t.val < seg.len from hlt, ↓reduceDIte] at hr
          exact hr
        · simp only [hlt, ↓reduceDIte]
          rw [List.getElem_append_right (by rw [seg.length_rows]; omega)]
          have hr := hp2_row ⟨t.val - segmentLength1, by omega⟩ j
          have hidx : t.val - seg.rows.length = t.val - segmentLength1 := by rw [seg.length_rows]
          simpa only [segListRows, hidx] using hr
      · intro t j₁ j₂ heq
        dsimp only [pos] at heq
        by_cases hlt : t.val < segmentLength1
        · simp only [hlt, ↓reduceDIte] at heq; exact hp1_dist ⟨t.val, by omega⟩ j₁ j₂ heq
        · simp only [hlt, ↓reduceDIte] at heq; exact hp2_dist ⟨t.val - segmentLength1, by omega⟩ j₁ j₂ heq
      · intro j t
        dsimp only [pos]
        by_cases hlt : t.val < segmentLength1
        · simp only [hlt, ↓reduceDIte]
          by_cases hlt' : t.val + 1 < segmentLength1
          · simp only [hlt', ↓reduceDIte]; exact hp1_asc j ⟨t.val, hlt⟩
          · have hteq : t.val + 1 = segmentLength1 := by omega
            simp only [hteq, lt_irrefl, ↓reduceDIte, Nat.sub_self]
            rw [hp2_0 j, ← hp1_end j]
            simpa only [hteq] using hp1_asc j ⟨t.val, hlt⟩
        · simp only [hlt, show ¬(t.val + 1 < segmentLength1) by omega, ↓reduceDIte]
          have hsub : t.val + 1 - segmentLength1 = (t.val - segmentLength1) + 1 := by omega
          simpa only [hsub] using hp2_asc j ⟨t.val - segmentLength1, by omega⟩

/-! ## Explicit 5-stage calendar for a CNF relation -/

def varTestClause {N : ℕ} (v : Fin N) : Clause N where
  lits := [negLit v, posLit v]
  hne := List.cons_ne_nil _ _
  hnodup := by
    rw [List.nodup_cons]
    refine ⟨?_, List.nodup_singleton _⟩
    simp only [List.mem_singleton]
    intro heq; have := congrArg Fin.val heq; simp at this

def impClause {N : ℕ} (a b : Fin (2 * N)) (hne : a ≠ b) : Clause N where
  lits := [a, b]
  hne := List.cons_ne_nil _ _
  hnodup := by simp [hne]

def stage1Segs (N : ℕ) : List (CalendarSeg N) :=
  (List.finRange N).map (fun v => .test (varTestClause v))

def stage2Segs {r s : ℕ} (R : CNFRelation r s) : List (CalendarSeg (cnfN r s)) :=
  R.clauses.map .test

def stage3Segs (r s : ℕ) : List (CalendarSeg (cnfN r s)) :=
  (List.finRange r).map (fun i => .update ⟨i.val, by unfold cnfN; omega⟩)

def stage4Segs (r s : ℕ) : List (CalendarSeg (cnfN r s)) :=
  (List.finRange r).flatMap fun i =>
    let xv : Fin (cnfN r s) := ⟨i.val, by unfold cnfN; omega⟩
    let yv : Fin (cnfN r s) := ⟨r + i.val, by unfold cnfN; omega⟩
    [.test (impClause (negLit xv) (posLit yv) (by
        intro h; have := congrArg Fin.val h; simp [xv, yv] at this; omega)),
     .test (impClause (posLit xv) (negLit yv) (by
        intro h; have := congrArg Fin.val h; simp [xv, yv] at this; omega))]

def stage5Segs (r s : ℕ) : List (CalendarSeg (cnfN r s)) :=
  (List.finRange (r + s)).map (fun j => .update ⟨r + j.val, by unfold cnfN; omega⟩)

def calendarBodySegs {r s : ℕ} (R : CNFRelation r s) : List (CalendarSeg (cnfN r s)) :=
  stage1Segs (cnfN r s) ++ stage2Segs R ++ stage3Segs r s ++ stage4Segs r s ++ stage5Segs r s ++ [.pad]

def calendarSegsOfCNF {r s : ℕ} (R : CNFRelation r s) : List (CalendarSeg (cnfN r s)) :=
  if (segListLen (calendarBodySegs R)) % 2 = 1 then calendarBodySegs R
  else calendarBodySegs R ++ [.pad]

lemma calendarSegsOfCNF_len_odd {r s : ℕ} (R : CNFRelation r s) :
    (segListLen (calendarSegsOfCNF R)) % 2 = 1 := by
  unfold calendarSegsOfCNF
  split_ifs with h
  · exact h
  · rw [segListLen_append]
    have hp : segListLen ([.pad] : List (CalendarSeg (cnfN r s))) = 1 := rfl
    rw [hp]; omega

lemma calendarSegsOfCNF_len_ge3 {r s : ℕ} (R : CNFRelation r s) :
    3 ≤ segListLen (calendarSegsOfCNF R) := by
  have h1 : 5 ≤ segListLen (stage1Segs (cnfN r s)) := by
    have hpos : 0 < cnfN r s := R.hpos
    have haux : ∀ (l : List (Fin (cnfN r s))),
        ⟨0, hpos⟩ ∈ l → 5 ≤ segListLen (l.map (fun v => .test (varTestClause v))) := by
      intro l hl; induction l with
      | nil => cases hl
      | cons x xs ih =>
          simp only [List.map_cons, segListLen, List.sum_cons]
          rcases List.mem_cons.mp hl with rfl | hm
          · simp [CalendarSeg.len, varTestClause]
          · have := ih hm; simp only [segListLen] at this; omega
    exact haux _ (List.mem_finRange _)
  have hb : 5 ≤ segListLen (calendarBodySegs R) := by
    unfold calendarBodySegs; simp only [segListLen_append]; omega
  unfold calendarSegsOfCNF
  split_ifs
  · omega
  · rw [segListLen_append]; change 3 ≤ segListLen (calendarBodySegs R) + 1; omega

lemma segListRows_bounds {N : ℕ} (segs : List (CalendarSeg N)) {row : Finset ℕ}
    (hmem : row ∈ segListRows segs) :
    row.card = 2 * N + 2 ∧ ∀ h ∈ row, h < topV N + bigL N + 2 := by
  unfold segListRows at hmem
  obtain ⟨seg, _, hsr⟩ := List.mem_flatMap.mp hmem
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hsr
  have ht_len : t < seg.len := by rwa [seg.length_rows] at ht
  have := seg.mem_rowAt_bounds t
  simpa [CalendarSeg.rowAt, ht_len] using this

def calendarOfCNF {r s : ℕ} (R : CNFRelation r s) : PrescribedCalendar where
  width := topV (cnfN r s) + bigL (cnfN r s) + 2
  rowSize := 2 * cnfN r s + 2
  M := segListLen (calendarSegsOfCNF R)
  hM_odd := calendarSegsOfCNF_len_odd R
  hM_ge3 := calendarSegsOfCNF_len_ge3 R
  rows t := (segListRows (calendarSegsOfCNF R))[t.val]'(by
    rw [length_segListRows]; exact t.isLt)
  hrow_card t := (segListRows_bounds _ (List.getElem_mem _)).1
  hrow_lt t h hh := (segListRows_bounds _ (List.getElem_mem _)).2 h hh
  ascents := calendarAscents (cnfN r s)

/-! ## Completeness: HasBoolCycle → PeriodicCalendarSchedule -/

lemma segListTrans_stage1 {N : ℕ} (a : Fin N → Bool) :
    segListTrans (stage1Segs N) a a := by
  unfold stage1Segs
  have haux : ∀ l : List (Fin N), segListTrans (l.map (fun v => .test (varTestClause v))) a a := by
    intro l; induction l with
    | nil => rfl
    | cons v vs ih =>
        refine ⟨a, ⟨rfl, ?_⟩, ih⟩
        cases hv : a v
        · exact ⟨⟨0, by simp [varTestClause]⟩, by simp [varTestClause, evalLit_negLit, hv]⟩
        · exact ⟨⟨1, by simp [varTestClause]⟩, by simp [varTestClause, evalLit_posLit, hv]⟩
  exact haux _

lemma segListTrans_stage2 {r s : ℕ} (R : CNFRelation r s) (a : Fin (cnfN r s) → Bool)
    (heval : evalCNF R a) : segListTrans (stage2Segs R) a a := by
  unfold stage2Segs
  have haux : ∀ l : List (Clause (cnfN r s)),
      (∀ cl ∈ l, evalClause a cl) → segListTrans (l.map .test) a a := by
    intro l hl; induction l with
    | nil => rfl
    | cons cl cls ih =>
        exact ⟨a, ⟨rfl, hl cl (List.mem_cons_self ..)⟩,
          ih fun c hc => hl c (List.mem_cons_of_mem cl hc)⟩
  exact haux R.clauses heval

lemma segListTrans_updates {N : ℕ} (vs : List (Fin N)) (a a' : Fin N → Bool)
    (hagree : ∀ u : Fin N, u ∉ vs → a' u = a u) :
    segListTrans (vs.map .update) a a' := by
  induction vs generalizing a with
  | nil => funext u; exact hagree u (by simp)
  | cons v vs ih =>
      let mid : Fin N → Bool := Function.update a v (a' v)
      refine ⟨mid, fun u hu => Function.update_of_ne hu _ _, ih mid fun u hu => ?_⟩
      by_cases huv : u = v
      · subst huv; simp [mid]
      · simp only [mid, Function.update_of_ne huv]
        exact hagree u (by simp [huv, hu])

lemma segListTrans_stage4 {r s : ℕ} (x : Fin r → Bool) (z : Fin s → Bool) :
    segListTrans (stage4Segs r s) (packXYZ x x z) (packXYZ x x z) := by
  unfold stage4Segs
  have haux : ∀ l : List (Fin r),
      segListTrans (l.flatMap fun i =>
        let xv : Fin (cnfN r s) := ⟨i.val, by unfold cnfN; omega⟩
        let yv : Fin (cnfN r s) := ⟨r + i.val, by unfold cnfN; omega⟩
        [.test (impClause (negLit xv) (posLit yv) (by
            intro h; have := congrArg Fin.val h; simp [xv, yv] at this; omega)),
         .test (impClause (posLit xv) (negLit yv) (by
            intro h; have := congrArg Fin.val h; simp [xv, yv] at this; omega))])
        (packXYZ x x z) (packXYZ x x z) := by
    intro l; induction l with
    | nil => rfl
    | cons i is ih =>
        have hxeq : packXYZ x x z ⟨i.val, by unfold cnfN; omega⟩ = x i := by
          simp [packXYZ, i.isLt]
        have hyeq : packXYZ x x z ⟨r + i.val, by unfold cnfN; omega⟩ = x i := by
          simp [packXYZ, show ¬(r + i.val < r) by omega, show r + i.val < r + r by omega]
        refine ⟨packXYZ x x z, ⟨rfl, ?_⟩, packXYZ x x z, ⟨rfl, ?_⟩, ih⟩
        · cases hx : x i
          · exact ⟨⟨0, by simp [impClause]⟩, by simp [impClause, evalLit_negLit, hxeq, hx]⟩
          · exact ⟨⟨1, by simp [impClause]⟩, by simp [impClause, evalLit_posLit, hyeq, hx]⟩
        · cases hx : x i
          · exact ⟨⟨1, by simp [impClause]⟩, by simp [impClause, evalLit_negLit, hyeq, hx]⟩
          · exact ⟨⟨0, by simp [impClause]⟩, by simp [impClause, evalLit_posLit, hxeq, hx]⟩
  exact haux _

lemma segListTrans_one_iter {r s : ℕ} (R : CNFRelation r s)
    (x y y' : Fin r → Bool) (z z' : Fin s → Bool)
    (heval : evalCNF R (packXYZ x y z)) :
    segListTrans (calendarSegsOfCNF R) (packXYZ x y z) (packXYZ y y' z') := by
  have h1 := segListTrans_stage1 (packXYZ x y z)
  have h2 := segListTrans_stage2 R (packXYZ x y z) heval
  have h3 : segListTrans (stage3Segs r s) (packXYZ x y z) (packXYZ y y z) := by
    have h := segListTrans_updates
      (vs := (List.finRange r).map (fun i => (⟨i.val, by unfold cnfN; omega⟩ : Fin (cnfN r s))))
      (packXYZ x y z) (packXYZ y y z) (fun u hu => by
        have hge : ¬u.val < r := fun hlt =>
          hu (List.mem_map.mpr ⟨⟨u.val, hlt⟩, List.mem_finRange _, rfl⟩)
        simp [packXYZ, hge])
    unfold stage3Segs
    rw [List.map_map] at h
    exact h
  have h4 := segListTrans_stage4 y z
  have h5 : segListTrans (stage5Segs r s) (packXYZ y y z) (packXYZ y y' z') := by
    have h := segListTrans_updates
      (vs := (List.finRange (r + s)).map (fun j => (⟨r + j.val, by unfold cnfN; omega⟩ : Fin (cnfN r s))))
      (packXYZ y y z) (packXYZ y y' z') (fun u hu => by
        have hlt : u.val < r := by
          by_contra hge
          exact hu (List.mem_map.mpr ⟨⟨u.val - r, by have hv := u.isLt; unfold cnfN at hv; omega⟩,
            List.mem_finRange _, Fin.ext (by dsimp only; omega)⟩)
        simp [packXYZ, hlt])
    unfold stage5Segs
    rw [List.map_map] at h
    exact h
  have hbody : segListTrans (calendarBodySegs R) (packXYZ x y z) (packXYZ y y' z') := by
    unfold calendarBodySegs
    rw [segListTrans_append]; refine ⟨packXYZ y y' z', ?_, ⟨packXYZ y y' z', rfl, rfl⟩⟩
    rw [segListTrans_append]; refine ⟨packXYZ y y z, ?_, h5⟩
    rw [segListTrans_append]; refine ⟨packXYZ y y z, ?_, h4⟩
    rw [segListTrans_append]; refine ⟨packXYZ x y z, ?_, h3⟩
    rw [segListTrans_append]; exact ⟨packXYZ x y z, h1, h2⟩
  unfold calendarSegsOfCNF
  split_ifs
  · exact hbody
  · rw [segListTrans_append]; exact ⟨packXYZ y y' z', hbody, ⟨packXYZ y y' z', rfl, rfl⟩⟩

lemma segListLen_replicate {N : ℕ} (k : ℕ) (segs : List (CalendarSeg N)) :
    segListLen ((List.replicate k segs).flatten) = k * segListLen segs := by
  induction k with
  | zero => simp [segListLen]
  | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, segListLen_append, ih, Nat.succ_mul, add_comm]

lemma getElem_segListRows_replicate {N : ℕ} (segs : List (CalendarSeg N))
    (hpos : 0 < segListLen segs) (k idx : ℕ) (hidx : idx < k * segListLen segs) :
    (segListRows ((List.replicate k segs).flatten))[idx]'(by
      rw [length_segListRows, segListLen_replicate]; exact hidx) =
    (segListRows segs)[idx % segListLen segs]'(by
      rw [length_segListRows]; exact Nat.mod_lt _ hpos) := by
  induction k generalizing idx with
  | zero => simp at hidx
  | succ n ih =>
      have hM : (segs.flatMap CalendarSeg.rows).length = segListLen segs := length_segListRows segs
      simp only [List.replicate_succ, List.flatten_cons, segListRows, List.flatMap_append]
      by_cases hlt : idx < segListLen segs
      · rw [List.getElem_append_left (by rw [hM]; exact hlt)]
        simp [Nat.mod_eq_of_lt hlt]
      · rw [List.getElem_append_right (by rw [hM]; omega)]
        have hrec := ih (idx - segListLen segs) (by rw [Nat.succ_mul] at hidx; omega)
        have hmod : (idx - segListLen segs) % segListLen segs = idx % segListLen segs := by
          have hrew : idx = (idx - segListLen segs) + segListLen segs := by omega
          conv_rhs => rw [hrew]
          rw [Nat.add_mod_right]
        simpa only [segListRows, hM, hmod] using hrec

/-- **Full Section 2 completeness**: every positive-length directed cycle in `R`
    produces a periodic schedule for `calendarOfCNF R`. -/
theorem calendarOfCNF_complete {r s : ℕ} (R : CNFRelation r s) (hcyc : HasBoolCycle R) :
    ∃ P : ℕ, 1 ≤ P ∧ Nonempty (PeriodicCalendarSchedule (calendarOfCNF R) P) := by
  obtain ⟨P, hP, xs, harcs⟩ := hcyc
  choose zs hzs using harcs
  let assignAt : Fin P → Fin (cnfN r s) → Bool := fun p =>
    packXYZ (xs p) (xs ⟨(p.val + 1) % P, Nat.mod_lt _ (by omega)⟩) (zs p)
  let segsP : List (CalendarSeg (cnfN r s)) :=
    (List.replicate P (calendarSegsOfCNF R)).flatten
  have htrans_P : segListTrans segsP (assignAt ⟨0, by omega⟩) (assignAt ⟨0, by omega⟩) := by
    have haux : ∀ k : ℕ, k ≤ P →
        segListTrans ((List.replicate k (calendarSegsOfCNF R)).flatten)
          (assignAt ⟨(P - k) % P, Nat.mod_lt _ (by omega)⟩) (assignAt ⟨0, by omega⟩) := by
      intro k; induction k with
      | zero => intro _; simp [segListTrans]
      | succ k ih =>
          intro hk
          rw [List.replicate_succ, List.flatten_cons, segListTrans_append]
          let p : Fin P := ⟨(P - (k + 1)) % P, Nat.mod_lt _ (by omega)⟩
          have hnext : (⟨(p.val + 1) % P, Nat.mod_lt _ (by omega)⟩ : Fin P) =
              ⟨(P - k) % P, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by
              dsimp only [p]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              exact congrArg (· % P) (by omega))
          refine ⟨assignAt ⟨(P - k) % P, Nat.mod_lt _ (by omega)⟩, ?_, ih (by omega)⟩
          rw [← hnext]
          exact segListTrans_one_iter R _ _ _ _ _ (hzs p)
    simpa [segsP] using haux P le_rfl
  obtain ⟨pos, hp0, hpend, hprow, hpdist, hpasc⟩ :=
    segList_complete segsP (assignAt ⟨0, by omega⟩) (assignAt ⟨0, by omega⟩) htrans_P
  have hlenP : segListLen segsP = P * (calendarOfCNF R).M :=
    segListLen_replicate P (calendarSegsOfCNF R)
  have hM_pos : 0 < (calendarOfCNF R).M := by have := (calendarOfCNF R).hM_ge3; omega
  refine ⟨P, hP, ⟨{
    hP := hP
    pos := fun j t => pos j ⟨t.val, by omega⟩
    hin_row := fun j t => by
      have hr := hprow ⟨t.val, by omega⟩ j
      have hre := getElem_segListRows_replicate (calendarSegsOfCNF R) hM_pos P t.val t.isLt
      change pos j ⟨t.val, by omega⟩ ∈
        (segListRows (calendarSegsOfCNF R))[t.val % segListLen (calendarSegsOfCNF R)]'(by
          rw [length_segListRows]; exact Nat.mod_lt _ hM_pos)
      rwa [← hre]
    hdistinct := fun t j₁ j₂ heq => hpdist ⟨t.val, by omega⟩ j₁ j₂ heq
    hascent := fun j t => by
      by_cases hlast : t.val + 1 = P * (calendarOfCNF R).M
      · have hmod : (t.val + 1) % (P * (calendarOfCNF R).M) = 0 := by rw [hlast, Nat.mod_self]
        simp only [hmod]
        rw [hp0 j, ← hpend j]
        have hfin : (⟨segListLen segsP, by omega⟩ : Fin (segListLen segsP + 1)) =
            ⟨t.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hfin]
        exact hpasc j ⟨t.val, by omega⟩
      · have hmod : (t.val + 1) % (P * (calendarOfCNF R).M) = t.val + 1 :=
          Nat.mod_eq_of_lt (by have := t.isLt; omega)
        simp only [hmod]
        exact hpasc j ⟨t.val, by omega⟩ }⟩⟩

/-- **Explicit linear-size bounds** for `calendarOfCNF R`. -/
theorem calendarOfCNF_size_bounds {r s : ℕ} (R : CNFRelation r s) :
    let cal := calendarOfCNF R
    let N := cnfN r s
    cal.M % 2 = 1 ∧ 3 ≤ cal.M ∧ cal.rowSize = 2 * N + 2 ∧ cal.width = topV N + bigL N + 2 ∧
    cal.M ≤ N * 5 + (R.clauses.map (fun cl => cl.lits.length + 3)).sum + r * 20 + r * 10 + (r + s) * 20 + 2 := by
  refine ⟨calendarSegsOfCNF_len_odd R, calendarSegsOfCNF_len_ge3 R, rfl, rfl, ?_⟩
  have hsum_le : ∀ {α : Type} (l : List α) (f : α → CalendarSeg (cnfN r s)) (c : ℕ),
      (∀ x ∈ l, (f x).len ≤ c) → segListLen (l.map f) ≤ l.length * c := by
    intro α l f c hf; induction l with
    | nil => simp [segListLen]
    | cons x xs ih =>
        simp only [List.map_cons, segListLen, List.sum_cons, List.length_cons]
        have h1 := hf x (List.mem_cons_self ..)
        have h2 := ih fun y hy => hf y (List.mem_cons_of_mem x hy)
        have : (xs.length + 1) * c = c + xs.length * c := by ring
        simp only [segListLen] at h2; omega
  have hflat_le : ∀ {α : Type} (l : List α) (f : α → List (CalendarSeg (cnfN r s))) (c : ℕ),
      (∀ x ∈ l, segListLen (f x) ≤ c) → segListLen (l.flatMap f) ≤ l.length * c := by
    intro α l f c hf; induction l with
    | nil => simp [segListLen]
    | cons x xs ih =>
        rw [List.flatMap_cons, segListLen_append, List.length_cons]
        have h1 := hf x (List.mem_cons_self ..)
        have h2 := ih fun y hy => hf y (List.mem_cons_of_mem x hy)
        have : (xs.length + 1) * c = c + xs.length * c := by ring
        omega
  have hs1 : segListLen (stage1Segs (cnfN r s)) ≤ cnfN r s * 5 := by
    simpa [stage1Segs] using hsum_le (List.finRange (cnfN r s)) (fun v => .test (varTestClause v)) 5
      (fun _ _ => by simp [CalendarSeg.len, varTestClause])
  have hs2 : segListLen (stage2Segs R) = (R.clauses.map (fun cl => cl.lits.length + 3)).sum := by
    unfold stage2Segs segListLen
    rw [List.map_map]; rfl
  have hs3 : segListLen (stage3Segs r s) ≤ r * 20 := by
    simpa [stage3Segs] using hsum_le (List.finRange r) (fun i => .update ⟨i.val, by unfold cnfN; omega⟩) 20
      (fun _ _ => by simp [CalendarSeg.len])
  have hs4 : segListLen (stage4Segs r s) ≤ r * 10 := by
    simpa [stage4Segs] using hflat_le (List.finRange r) (fun i =>
      let xv : Fin (cnfN r s) := ⟨i.val, by unfold cnfN; omega⟩
      let yv : Fin (cnfN r s) := ⟨r + i.val, by unfold cnfN; omega⟩
      [.test (impClause (negLit xv) (posLit yv) (by
          intro h; have := congrArg Fin.val h; simp [xv, yv] at this; omega)),
       .test (impClause (posLit xv) (negLit yv) (by
          intro h; have := congrArg Fin.val h; simp [xv, yv] at this; omega))]) 10
      (fun _ _ => by simp [segListLen, CalendarSeg.len, impClause])
  have hs5 : segListLen (stage5Segs r s) ≤ (r + s) * 20 := by
    simpa [stage5Segs] using hsum_le (List.finRange (r + s)) (fun j => .update ⟨r + j.val, by unfold cnfN; omega⟩) 20
      (fun _ _ => by simp [CalendarSeg.len])
  have hbody : segListLen (calendarBodySegs R) ≤
      cnfN r s * 5 + (R.clauses.map (fun cl => cl.lits.length + 3)).sum + r * 20 + r * 10 + (r + s) * 20 + 1 := by
    unfold calendarBodySegs
    simp only [segListLen_append]
    have hp : segListLen ([.pad] : List (CalendarSeg (cnfN r s))) = 1 := rfl
    omega
  unfold calendarOfCNF calendarSegsOfCNF
  dsimp only
  split_ifs
  · omega
  · rw [segListLen_append]
    have hp : segListLen ([.pad] : List (CalendarSeg (cnfN r s))) = 1 := rfl
    omega

/-- **Clause-segment soundness hook**: connects `clauseTest_sound` directly to `evalClause`. -/
theorem seg_test_forces_fast_literal {N : ℕ} (cl : Clause N) (tr : ClauseABTrace cl)
    (assign : Fin N → Bool)
    (hdip_fast : ∀ j : Fin cl.lits.length, tr.dipped j = true →
      evalLit assign (cl.lits.get j) = true) :
    evalClause assign cl := by
  obtain ⟨j, hj⟩ := clauseTest_sound cl tr
  exact ⟨j, hdip_fast j hj⟩

end UnaryPinwheel

#print axioms UnaryPinwheel.seg_complete
#print axioms UnaryPinwheel.segList_complete
#print axioms UnaryPinwheel.calendarOfCNF_complete
#print axioms UnaryPinwheel.calendarOfCNF_size_bounds
#print axioms UnaryPinwheel.seg_test_forces_fast_literal
