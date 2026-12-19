import DLDefs

/-! # Canonical Event Grid, Per-Bin Span Bounds, and `L_1`-Work Bound

Sections 1–3 copied from `datacenter-dvbp-beyond-any-fit-barrier/DVBPWindow.lean` (unused
`insertSorted` integral lemmas and the half-unit window section removed); the `L_1`-work lower
bound is restated for the scale-free instance predicate. -/

namespace DVBP

private theorem natCast_le_natCast {n m : Nat} (h : n ≤ m) : (n : Rat) ≤ (m : Rat) := by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; grind
private theorem isActive_eq_true_iff {d : Nat} (r : Job d) (t : Rat) : r.isActive t = true ↔ r.arrival ≤ t ∧ t < r.departure := by exact decide_eq_true_iff
private theorem isActive_eq_false_iff {d : Nat} (r : Job d) (t : Rat) : r.isActive t = false ↔ ¬ (r.arrival ≤ t ∧ t < r.departure) := by exact decide_eq_false_iff_not
private theorem listSum_nil {α : Type} (f : α → Rat) : listSum [] f = 0 := by rfl
private theorem listSum_cons {α : Type} (x : α) (xs : List α) (f : α → Rat) : listSum (x :: xs) f = f x + listSum xs f := by rfl
private theorem listSum_zero {α : Type} (xs : List α) : listSum xs (fun _ => 0) = 0 := by induction xs <;> simp only [listSum_nil, listSum_cons, *] <;> grind
private theorem listSum_const {α : Type} (xs : List α) (c : Rat) : listSum xs (fun _ => c) = c * (xs.length : Rat) := by
  induction xs <;> simp only [listSum_nil, listSum_cons, List.length_nil, List.length_cons, *] <;> grind
private theorem listSum_add {α : Type} (xs : List α) (f g : α → Rat) : listSum xs (fun x => f x + g x) = listSum xs f + listSum xs g := by
  induction xs <;> simp only [listSum_nil, listSum_cons, *] <;> grind
private theorem listSum_const_mul {α : Type} (xs : List α) (c : Rat) (f : α → Rat) : listSum xs (fun x => c * f x) = c * listSum xs f := by
  induction xs <;> simp only [listSum_nil, listSum_cons, *] <;> grind
private theorem listSum_mul_const {α : Type} (xs : List α) (f : α → Rat) (c : Rat) : listSum xs (fun x => f x * c) = listSum xs f * c := by
  induction xs <;> simp only [listSum_nil, listSum_cons, *] <;> grind
private theorem listSum_append {α : Type} (xs ys : List α) (f : α → Rat) : listSum (xs ++ ys) f = listSum xs f + listSum ys f := by
  induction xs <;> simp only [List.nil_append, List.cons_append, listSum_nil, listSum_cons, *] <;> grind
private theorem listSum_map {α β : Type} (xs : List α) (g : α → β) (f : β → Rat) : listSum (xs.map g) f = listSum xs (fun x => f (g x)) := by
  induction xs <;> simp only [List.map_nil, List.map_cons, listSum_nil, listSum_cons, *]
private theorem listSum_congr {α : Type} (xs : List α) {f g : α → Rat} (h : ∀ x ∈ xs, f x = g x) : listSum xs f = listSum xs g := by
  induction xs with | nil => rfl | cons x _ ih => simp only [listSum_cons]; rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]
private theorem listSum_le_listSum {α : Type} (xs : List α) {f g : α → Rat} (h : ∀ x ∈ xs, f x ≤ g x) : listSum xs f ≤ listSum xs g := by
  induction xs with | nil => exact Rat.le_refl | cons x _ ih => simp only [listSum_cons]; have := h x (.head _); have := ih (fun y hy => h y (.tail _ hy)); grind
private theorem listSum_nonneg {α : Type} (xs : List α) {f : α → Rat} (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ listSum xs f := by
  have hle := listSum_le_listSum xs (f := fun _ => 0) h; rw [listSum_zero] at hle; exact hle
private theorem listSum_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    listSum xs (fun x => listSum ys (fun y => f x y)) = listSum ys (fun y => listSum xs (fun x => f x y)) := by
  induction xs with | nil => simp only [listSum_nil, listSum_zero] | cons _ _ ih => simp only [listSum_cons, ih, ← listSum_add]
private theorem listSum_le_of_nodup_subset {α : Type} (s bins : List α) (f : α → Rat)
    (hs : s.Nodup) (hsub : ∀ x ∈ s, x ∈ bins) (hf : ∀ x, 0 ≤ f x) : listSum s f ≤ listSum bins f := by
  induction s generalizing bins with
  | nil => simp only [listSum_nil]; exact listSum_nonneg bins (fun x _ => hf x)
  | cons x s' ih =>
    rcases List.nodup_cons.mp hs with ⟨hx_notin, hs'⟩
    obtain ⟨b1, b2, rfl⟩ := List.mem_iff_append.mp (hsub x (.head _))
    have hsub' : ∀ y ∈ s', y ∈ b1 ++ b2 := fun y hy => by
      rcases List.mem_append.mp (hsub y (.tail _ hy)) with h1 | h2; · exact List.mem_append_left b2 h1
      rcases List.mem_cons.mp h2 with rfl | h2'; · exact False.elim (hx_notin hy)
      exact List.mem_append_right b1 h2'
    have hih := ih (b1 ++ b2) hs' hsub'; simp only [listSum_cons, listSum_append] at hih ⊢; grind
private theorem le_listSum_ite_beq_of_mem {α : Type} [BEq α] [LawfulBEq α]
    (s : List α) (x : α) (v : Rat) (hx : x ∈ s) (hv : 0 ≤ v) :
    v ≤ listSum s (fun b => if x == b then v else 0) := by
  induction s with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listSum_cons]; by_cases hxy : x = y
    · subst hxy; simp only [beq_self_eq_true, ↓reduceIte]
      have := listSum_nonneg ys (f := fun b => if x == b then v else 0) (fun _ _ => by split <;> grind); grind
    · have hx_ys : x ∈ ys := by cases hx with | head => exact False.elim (hxy rfl) | tail _ h => exact h
      have := ih hx_ys; simp only [beq_false_of_ne hxy, Bool.false_eq_true, ↓reduceIte]; grind

/-! ## 1. Canonical Grid & Step-Function Constancy -/

def StrictlySorted : List Rat → Prop | [] => True | [_] => True | a :: b :: rest => a < b ∧ StrictlySorted (b :: rest)
def AdjacentInGrid (a b : Rat) : List Rat → Prop
  | [] => False | [_] => False | x :: y :: rest => (a = x ∧ b = y) ∨ AdjacentInGrid a b (y :: rest)

theorem strictlySorted_iff_pairwise (pts : List Rat) : StrictlySorted pts ↔ pts.Pairwise (· < ·) := by
  induction pts with
  | nil => simp [StrictlySorted]
  | cons a rest ih =>
    rcases rest with _ | ⟨b, tl⟩; · simp [StrictlySorted]
    simp only [StrictlySorted, ih, List.pairwise_cons, List.mem_cons]
    refine ⟨fun ⟨hab, hpw⟩ => ⟨fun z hz => ?_, hpw⟩, fun ⟨hall, hpw⟩ => ⟨hall b (Or.inl rfl), hpw⟩⟩
    rcases hz with rfl | hz; · exact hab
    have := hpw.1 z hz; grind
theorem mem_insertSorted (x z : Rat) (pts : List Rat) : z ∈ insertSorted x pts ↔ z = x ∨ z ∈ pts := by
  induction pts with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]; split; · simp [List.mem_cons]
    split
    · rename_i _ heq; have hxy := eq_of_beq heq; subst hxy; simp only [List.mem_cons]; grind
    · simp only [List.mem_cons, ih]; grind
theorem insertSorted_strictlySorted (x : Rat) (pts : List Rat) (hs : StrictlySorted pts) :
    StrictlySorted (insertSorted x pts) := by
  rw [strictlySorted_iff_pairwise] at hs ⊢
  induction pts with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    rcases List.pairwise_cons.mp hs with ⟨hy, hys⟩; simp only [insertSorted]; split
    · rename_i hxy; rw [List.pairwise_cons]; refine ⟨fun z hz => ?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      rcases List.mem_cons.mp hz with rfl | hz; · exact hxy
      have := hy z hz; grind
    · split; · exact List.pairwise_cons.mpr ⟨hy, hys⟩
      rename_i hnlt hne; have hxy_ne : x ≠ y := fun h => by simp [h] at hne
      rw [List.pairwise_cons]; refine ⟨fun z hz => ?_, ih hys⟩
      rcases (mem_insertSorted x z ys).mp hz with rfl | hz; · grind
      exact hy z hz
theorem canonicalGrid_strictlySorted {d : Nat} (R : List (Job d)) : StrictlySorted (canonicalGrid R) := by
  induction R with | nil => simp [canonicalGrid, StrictlySorted] | cons r _ ih => exact insertSorted_strictlySorted r.arrival _ (insertSorted_strictlySorted r.departure _ ih)
theorem mem_canonicalGrid_of_mem {d : Nat} {R : List (Job d)} {r : Job d} (hr : r ∈ R) :
    r.arrival ∈ canonicalGrid R ∧ r.departure ∈ canonicalGrid R := by
  induction R with | nil => cases hr | cons _ _ ih => simp only [canonicalGrid, mem_insertSorted]; cases hr with | head => exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩ | tail _ h => exact ⟨Or.inr (Or.inr (ih h).1), Or.inr (Or.inr (ih h).2)⟩
theorem arrival_mem_canonicalGrid {d : Nat} {R : List (Job d)} {r : Job d} (hr : r ∈ R) : r.arrival ∈ canonicalGrid R := by exact (mem_canonicalGrid_of_mem hr).1
theorem departure_mem_canonicalGrid {d : Nat} {R : List (Job d)} {r : Job d} (hr : r ∈ R) : r.departure ∈ canonicalGrid R := by exact (mem_canonicalGrid_of_mem hr).2
theorem head_le_of_strictlySorted {pts : List Rat} (hs : StrictlySorted pts) (hne : pts ≠ []) {z : Rat} (hz : z ∈ pts) : pts.head hne ≤ z := by
  rcases pts with _ | ⟨a, rest⟩; · exact False.elim (hne rfl)
  have hpw := List.pairwise_cons.mp ((strictlySorted_iff_pairwise (a :: rest)).mp hs)
  simp only [List.head_cons]; cases hz with | head => grind | tail _ h => have := hpw.1 z h; grind
theorem le_getLast_of_strictlySorted {pts : List Rat} (hs : StrictlySorted pts) (hne : pts ≠ []) {z : Rat} (hz : z ∈ pts) : z ≤ pts.getLast hne := by
  induction pts generalizing z with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    rcases rest with _ | ⟨b, tl⟩; · simp only [List.getLast_singleton]; cases hz with | head => grind | tail _ h => cases h
    have hne' : b :: tl ≠ [] := List.cons_ne_nil b tl; simp only [List.getLast_cons hne']
    cases hz with | head => have := ih hs.2 hne' (.head _); have := hs.1; grind | tail _ h => exact ih hs.2 hne' h
private theorem adjacentInGrid_props {a b : Rat} {pts : List Rat} (hs : StrictlySorted pts)
    (hadj : AdjacentInGrid a b pts) : a ∈ pts ∧ b ∈ pts ∧ a < b ∧ ∀ z ∈ pts, z ≤ a ∨ b ≤ z := by
  induction pts with
  | nil => cases hadj
  | cons x rest ih =>
    rcases rest with _ | ⟨y, tl⟩; · cases hadj
    have hpw := List.pairwise_cons.mp ((strictlySorted_iff_pairwise (x :: y :: tl)).mp hs)
    rcases hadj with ⟨rfl, rfl⟩ | hadj'
    · refine ⟨.head _, .tail _ (.head _), hs.1, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | h1; · exact Or.inl (by grind)
      rcases List.mem_cons.mp h1 with rfl | h2; · exact Or.inr (by grind)
      have := (List.pairwise_cons.mp hpw.2).1 z h2; exact Or.inr (by grind)
    · rcases ih hs.2 hadj' with ⟨ha, hb, hlt, hall⟩; refine ⟨.tail _ ha, .tail _ hb, hlt, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | h1; · have := hpw.1 a ha; exact Or.inl (by grind)
      exact hall z h1
theorem adjacentInGrid_lt {a b : Rat} {pts : List Rat} (hs : StrictlySorted pts) (hadj : AdjacentInGrid a b pts) : a < b := by exact (adjacentInGrid_props hs hadj).2.2.1
theorem not_between_of_adjacentInGrid {a b z : Rat} {pts : List Rat} (hs : StrictlySorted pts) (hadj : AdjacentInGrid a b pts) (hz : z ∈ pts) : z ≤ a ∨ b ≤ z := by exact (adjacentInGrid_props hs hadj).2.2.2 z hz
theorem activeAt_const_on_canonical_cell {d : Nat} {R : List (Job d)} {a b : Rat}
    (hadj : AdjacentInGrid a b (canonicalGrid R)) {r : Job d} (hr : r ∈ R) {t : Rat} (ht : a ≤ t ∧ t < b) : r.activeAt t ↔ r.activeAt a := by
  have hs := canonicalGrid_strictlySorted R
  have := not_between_of_adjacentInGrid hs hadj (arrival_mem_canonicalGrid hr)
  have := not_between_of_adjacentInGrid hs hadj (departure_mem_canonicalGrid hr)
  simp only [Job.activeAt]; grind
theorem isActive_const_on_canonical_cell {d : Nat} {R : List (Job d)} {a b : Rat}
    (hadj : AdjacentInGrid a b (canonicalGrid R)) {r : Job d} (hr : r ∈ R) {t : Rat} (ht : a ≤ t ∧ t < b) : r.isActive t = r.isActive a := by
  simp only [Job.isActive, activeAt_const_on_canonical_cell hadj hr ht]
/-! ## Elementary Cells and Interval Clamping -/

def gridCells : List Rat → List (Rat × Rat) | [] => [] | [_] => [] | a :: b :: rest => (a, b) :: gridCells (b :: rest)
def overlapLen (a b L U : Rat) : Rat := max 0 (min b U - max a L)
private def clampRat (L U x : Rat) : Rat := min U (max L x)
theorem mem_gridCells_iff (a b : Rat) (pts : List Rat) : (a, b) ∈ gridCells pts ↔ AdjacentInGrid a b pts := by
  induction pts with | nil => simp [gridCells, AdjacentInGrid] | cons _ rest ih => rcases rest with _ | ⟨_, _⟩ <;> simp [gridCells, AdjacentInGrid, ih]
theorem stepIntegralOn_eq_cells (pts : List Rat) (f : Rat → Rat) :
    stepIntegralOn pts f = listSum (gridCells pts) (fun p => f p.1 * (p.2 - p.1)) := by
  induction pts with | nil => rfl | cons _ rest ih => rcases rest with _ | ⟨_, _⟩ <;> simp [stepIntegralOn, gridCells, listSum_nil, listSum_cons, ih]
private theorem overlapLen_nonneg (a b L U : Rat) : 0 ≤ overlapLen a b L U := by simp only [overlapLen, Rat.max_def]; grind
private theorem overlapLen_eq_clamp_sub {a b L U : Rat} (hab : a ≤ b) (hLU : L ≤ U) :
    overlapLen a b L U = clampRat L U b - clampRat L U a := by simp only [overlapLen, clampRat, Rat.min_def, Rat.max_def]; grind
private theorem listSum_overlapLen_eq_clamp (pts : List Rat) (hs : StrictlySorted pts)
    (hne : pts ≠ []) {L U : Rat} (hLU : L ≤ U) :
    listSum (gridCells pts) (fun p => overlapLen p.1 p.2 L U) = clampRat L U (pts.getLast hne) - clampRat L U (pts.head hne) := by
  induction pts with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    rcases rest with _ | ⟨b, tl⟩; · simp only [gridCells, listSum_nil, List.head_cons, List.getLast_singleton]; grind
    rcases hs with ⟨_, hs'⟩; have hne' : b :: tl ≠ [] := List.cons_ne_nil b tl
    simp only [gridCells, listSum_cons, List.head_cons, List.getLast_cons hne']
    rw [overlapLen_eq_clamp_sub (by grind) hLU, ih hs' hne']; grind

/-! ## 2. Per-Bin Span Decomposition & Pool Additivity of `totalUsageTime` -/

def binActiveAt {d : Nat} (R : List (Job d)) (assign : Fin R.length → Nat) (b : Nat) (t : Rat) : Bool :=
  (List.finRange R.length).any (fun k => assign k == b && (R[k]).isActive t)
private theorem mem_dedupNat (b : Nat) (xs : List Nat) : b ∈ dedupNat xs ↔ b ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [dedupNat]; split; · rename_i hc; have hx := List.contains_iff_mem.mp hc; simp only [ih, List.mem_cons] at hx ⊢; grind
    simp only [List.mem_cons, ih]
theorem activeBinsAt_nodup {d : Nat} (R : List (Job d)) (assign : Fin R.length → Nat) (t : Rat) :
    (activeBinsAt R assign t).Nodup := by
  unfold activeBinsAt; generalize (List.finRange R.length).filterMap _ = xs
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [dedupNat]; split; · exact ih
    rename_i hc; exact List.nodup_cons.mpr ⟨fun hm => hc (List.contains_iff_mem.mpr hm), ih⟩
theorem mem_activeBinsAt_iff {d : Nat} (R : List (Job d)) (assign : Fin R.length → Nat)
    (b : Nat) (t : Rat) : b ∈ activeBinsAt R assign t ↔ binActiveAt R assign b t = true := by
  simp only [activeBinsAt, mem_dedupNat, List.mem_filterMap, List.mem_finRange, true_and,
    binActiveAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨k, hact⟩ => ?_, fun ⟨k, hkb, hk⟩ => ⟨k, by rw [← hkb]; simp only [hk, ↓reduceIte]⟩⟩
  cases hk : (R[k]).isActive t
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hact; cases hact
  · simp only [hk, ↓reduceIte] at hact; injection hact with hkb; exact ⟨k, hkb, hk⟩
private theorem mem_activeBinsAt_of_isActive {d : Nat} {R : List (Job d)} (assign : Fin R.length → Nat)
    {k : Fin R.length} {t : Rat} (hk : (R[k]).isActive t = true) : assign k ∈ activeBinsAt R assign t := by
  rw [mem_activeBinsAt_iff]; simp only [binActiveAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨k, List.mem_finRange k, rfl, hk⟩
theorem totalUsageTime_le_sum_bins {d : Nat} (R : List (Job d)) (assign : Fin R.length → Nat) (bins : List Nat)
    (hbins : ∀ k : Fin R.length, (R[k]).arrival < (R[k]).departure → assign k ∈ bins) :
    totalUsageTime R assign ≤ listSum bins (fun b =>
      stepIntegralOn (canonicalGrid R) (fun t => if binActiveAt R assign b t then 1 else 0)) := by
  simp only [totalUsageTime, stepIntegralOn_eq_cells]; rw [listSum_comm]
  apply listSum_le_listSum; rintro ⟨a, b⟩ hp
  have hab := adjacentInGrid_lt (canonicalGrid_strictlySorted R) ((mem_gridCells_iff a b _).mp hp)
  rw [listSum_mul_const]; apply Rat.mul_le_mul_of_nonneg_right _ (by grind)
  have hB_eq : (activeBinCount R assign a : Rat) =
      listSum (activeBinsAt R assign a) (fun x => if binActiveAt R assign x a then (1 : Rat) else 0) := by
    rw [listSum_congr (activeBinsAt R assign a) (g := fun _ => 1), listSum_const]
    · simp only [activeBinCount]; grind
    · intro x hx; rw [(mem_activeBinsAt_iff R assign x a).mp hx]; simp
  rw [hB_eq]; apply listSum_le_of_nodup_subset _ bins _ (activeBinsAt_nodup R assign a)
  · intro x hx; have hact := (mem_activeBinsAt_iff R assign x a).mp hx
    simp only [binActiveAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, isActive_eq_true_iff] at hact
    rcases hact with ⟨k, _, hkx, _, _⟩; rw [← hkx]; exact hbins k (by grind)
  · intro x; split <;> grind
theorem totalUsageTime_le_sum_bins_all {d : Nat} (R : List (Job d)) (assign : Fin R.length → Nat)
    (bins : List Nat) (hbins : ∀ k : Fin R.length, assign k ∈ bins) :
    totalUsageTime R assign ≤ listSum bins (fun b =>
      stepIntegralOn (canonicalGrid R) (fun t => if binActiveAt R assign b t then 1 else 0)) := by
  exact totalUsageTime_le_sum_bins R assign bins (fun k _ => hbins k)
theorem binIntegral_le_span {d : Nat} (R : List (Job d)) (assign : Fin R.length → Nat)
    (b : Nat) (tMin tMax : Rat) (hle : tMin ≤ tMax)
    (hspan : ∀ k : Fin R.length, assign k = b → tMin ≤ (R[k]).arrival ∧ (R[k]).departure ≤ tMax) :
    stepIntegralOn (canonicalGrid R) (fun t => if binActiveAt R assign b t then 1 else 0) ≤ tMax - tMin := by
  have hs := canonicalGrid_strictlySorted R; rw [stepIntegralOn_eq_cells]
  refine Rat.le_trans (listSum_le_listSum (gridCells (canonicalGrid R)) (g := fun p => overlapLen p.1 p.2 tMin tMax) ?_) ?_
  · rintro ⟨u, v⟩ hp; have hadj := (mem_gridCells_iff u v _).mp hp; have := adjacentInGrid_lt hs hadj
    cases hact : binActiveAt R assign b u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : (0 : Rat) * (v - u) = 0 := by grind
      rw [h0]; exact overlapLen_nonneg u v tMin tMax
    · simp only [↓reduceIte]
      rcases (by simpa only [binActiveAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        isActive_eq_true_iff] using hact) with ⟨k, _, hkb, _, _⟩
      rcases hspan k hkb with ⟨_, _⟩; have hr : R[k] ∈ R := by simp [List.getElem_mem]
      have := not_between_of_adjacentInGrid hs hadj (departure_mem_canonicalGrid hr)
      simp only [overlapLen, Rat.min_def, Rat.max_def]; grind
  · rcases hgrid : canonicalGrid R with _ | ⟨a, rest⟩; · simp only [gridCells, listSum_nil]; grind
    rw [listSum_overlapLen_eq_clamp (a :: rest) (hgrid ▸ hs) (List.cons_ne_nil a rest) hle]
    simp only [clampRat, Rat.min_def, Rat.max_def]; grind
theorem singleton_binIntegral_le_duration {d : Nat} (R : List (Job d)) (assign : Fin R.length → Nat)
    (b : Nat) (k0 : Fin R.length) (hdur : 0 ≤ (R[k0]).duration)
    (huniq : ∀ k : Fin R.length, assign k = b → k = k0) :
    stepIntegralOn (canonicalGrid R) (fun t => if binActiveAt R assign b t then 1 else 0) ≤ (R[k0]).duration := by
  simp only [Job.duration] at hdur ⊢
  apply binIntegral_le_span R assign b (R[k0]).arrival (R[k0]).departure (by grind)
  intro k hk; have hkk0 := huniq k hk; subst hkk0; exact ⟨by grind, by grind⟩

/-! ## 3. Fundamental `L_1`-Work Lower Bound -/

def totalL1Work {d : Nat} (R : List (Job d)) : Rat :=
  listSum (List.finRange R.length) (fun k => (R[k]).l1Norm * (R[k]).duration)
theorem jobIndicator_stepIntegralOn {d : Nat} (R : List (Job d)) (k : Fin R.length) (hdur : 0 ≤ (R[k]).duration) :
    stepIntegralOn (canonicalGrid R) (fun t => if (R[k]).isActive t then 1 else 0) = (R[k]).duration := by
  have hs := canonicalGrid_strictlySorted R; have hr : R[k] ∈ R := by simp [List.getElem_mem]
  have harr_mem := arrival_mem_canonicalGrid hr; have hdep_mem := departure_mem_canonicalGrid hr
  have hne : canonicalGrid R ≠ [] := List.ne_nil_of_mem harr_mem
  simp only [Job.duration] at hdur ⊢; rw [stepIntegralOn_eq_cells]
  rw [listSum_congr (gridCells (canonicalGrid R)) (g := fun p => overlapLen p.1 p.2 (R[k]).arrival (R[k]).departure)]
  · rw [listSum_overlapLen_eq_clamp (canonicalGrid R) hs hne (by grind)]
    have := head_le_of_strictlySorted hs hne harr_mem; have := le_getLast_of_strictlySorted hs hne hdep_mem
    simp only [clampRat, Rat.min_def, Rat.max_def]; grind
  · rintro ⟨a, b⟩ hp; have hadj := (mem_gridCells_iff a b _).mp hp
    have := adjacentInGrid_lt hs hadj; have := not_between_of_adjacentInGrid hs hadj harr_mem
    have := not_between_of_adjacentInGrid hs hadj hdep_mem
    cases hact : (R[k]).isActive a
    · simp only [Bool.false_eq_true, ↓reduceIte, overlapLen, Rat.min_def, Rat.max_def]; rw [isActive_eq_false_iff] at hact; grind
    · simp only [overlapLen, Rat.min_def, Rat.max_def]; rw [isActive_eq_true_iff] at hact; grind
theorem activeCoordSum_le_activeBinCount {d : Nat} (R : List (Job d))
    (assign : Fin R.length → Nat) (t : Rat) (j : Fin d)
    (hsz : ∀ k : Fin R.length, 0 ≤ (R[k]).size j) (hvalid : ∀ b : Nat, activeBinLoad R assign b t j ≤ 1) :
    listSum (List.finRange R.length) (fun k => if (R[k]).isActive t then (R[k]).size j else 0) ≤
      (activeBinCount R assign t : Rat) := by
  have hle1 : listSum (List.finRange R.length) (fun k => if (R[k]).isActive t then (R[k]).size j else 0) ≤
      listSum (activeBinsAt R assign t) (fun b => activeBinLoad R assign b t j) := by
    simp only [activeBinLoad]; rw [← listSum_comm]; apply listSum_le_listSum; intro k _
    cases hk : (R[k]).isActive t
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, listSum_zero]; grind
    · simp only [Bool.and_true]
      exact le_listSum_ite_beq_of_mem _ (assign k) ((R[k]).size j) (mem_activeBinsAt_of_isActive assign hk) (hsz k)
  refine Rat.le_trans hle1 (Rat.le_trans (listSum_le_listSum _ (g := fun _ => 1) (fun b _ => hvalid b)) ?_)
  rw [listSum_const]; simp only [activeBinCount]; grind
theorem l1Work_le_dim_mul_migratoryUsageTime {d : Nat} {m M : Rat} (R : List (Job d))
    (mig : Rat → Fin R.length → Nat) (hinst : ValidInstanceMM d m M R) (hmig : ValidMigratorySchedule R mig) :
    totalL1Work R ≤ (d : Rat) * migratoryUsageTime R mig := by
  rcases hinst with ⟨_, hm0, _, _, hjobs⟩
  have hwork_eq : totalL1Work R = listSum (gridCells (canonicalGrid R)) (fun p =>
      listSum (List.finRange R.length) (fun k => (if (R[k]).isActive p.1 then (R[k]).l1Norm else 0) * (p.2 - p.1))) := by
    simp only [totalL1Work]; rw [← listSum_comm]; apply listSum_congr; intro k _
    have hv := hjobs R[k] (by simp [List.getElem_mem])
    rw [← jobIndicator_stepIntegralOn R k (by have := hv.1; grind), stepIntegralOn_eq_cells, ← listSum_const_mul]
    apply listSum_congr; rintro ⟨a, b⟩ _; cases (R[k]).isActive a <;> simp <;> grind
  rw [hwork_eq]; simp only [migratoryUsageTime, migratoryUsageTimeOn, stepIntegralOn_eq_cells, ← listSum_const_mul]
  apply listSum_le_listSum; rintro ⟨a, b⟩ hp
  have hab := adjacentInGrid_lt (canonicalGrid_strictlySorted R) ((mem_gridCells_iff a b _).mp hp)
  rw [listSum_mul_const]
  have hmul : (d : Rat) * ((activeBinCount R (mig a) a : Rat) * (b - a)) =
      ((d : Rat) * (activeBinCount R (mig a) a : Rat)) * (b - a) := by grind
  rw [hmul]; apply Rat.mul_le_mul_of_nonneg_right _ (by grind)
  have hl1_swap : listSum (List.finRange R.length) (fun k => if (R[k]).isActive a then (R[k]).l1Norm else 0) =
      listSum (List.finRange d) (fun j => listSum (List.finRange R.length)
        (fun k => if (R[k]).isActive a then (R[k]).size j else 0)) := by
    rw [← listSum_comm]; apply listSum_congr; intro k _
    cases (R[k]).isActive a; · simp only [Bool.false_eq_true, ↓reduceIte, listSum_zero]
    exact rfl
  rw [hl1_swap]; refine Rat.le_trans (listSum_le_listSum (List.finRange d)
    (g := fun _ => (activeBinCount R (mig a) a : Rat))
    (fun j _ => activeCoordSum_le_activeBinCount R (mig a) a j
      (fun k => ((hjobs R[k] (by simp [List.getElem_mem])).2.2 j).1) (fun b => hmig a b j))) ?_
  rw [listSum_const, List.length_finRange]; grind



/-! ## 4. Interval and Post-Cut Span Integrals (added for the deterministic block analysis) -/

/-- The indicator of `[a, b)` with grid endpoints integrates to `b - a`. -/
theorem interval_stepIntegralOn {d : Nat} (R : List (Job d)) {a b : Rat}
    (ha : a ∈ canonicalGrid R) (hb : b ∈ canonicalGrid R) (hab : a ≤ b) :
    stepIntegralOn (canonicalGrid R) (fun t => if a ≤ t ∧ t < b then 1 else 0) = b - a := by
  have hs := canonicalGrid_strictlySorted R
  have hne : canonicalGrid R ≠ [] := List.ne_nil_of_mem ha
  rw [stepIntegralOn_eq_cells]
  rw [listSum_congr (gridCells (canonicalGrid R)) (g := fun p => overlapLen p.1 p.2 a b)]
  · rw [listSum_overlapLen_eq_clamp (canonicalGrid R) hs hne hab]
    have := head_le_of_strictlySorted hs hne ha; have := le_getLast_of_strictlySorted hs hne hb
    simp only [clampRat, Rat.min_def, Rat.max_def]; grind
  · rintro ⟨u, v⟩ hp; have hadj := (mem_gridCells_iff u v _).mp hp
    have := adjacentInGrid_lt hs hadj; have := not_between_of_adjacentInGrid hs hadj ha
    have := not_between_of_adjacentInGrid hs hadj hb
    by_cases hin : a ≤ u ∧ u < b
    · simp only [hin, and_self, ↓reduceIte, overlapLen, Rat.min_def, Rat.max_def]; grind
    · simp only [hin, ↓reduceIte, overlapLen, Rat.min_def, Rat.max_def]; grind

/-- After a cut `c`, a family of jobs that all leave by `c + W` (when alive after `c`) is active
for total time at most `W`. -/
theorem afterCut_stepIntegralOn_le {d : Nat} (R : List (Job d)) (P : Fin R.length → Bool) (c W : Rat) (hW : 0 ≤ W)
    (h : ∀ k : Fin R.length, P k = true → c < (R[k]).departure → (R[k]).departure ≤ c + W) :
    stepIntegralOn (canonicalGrid R) (fun t => if c ≤ t ∧ (List.finRange R.length).any (fun k => P k && (R[k]).isActive t) = true then 1 else 0) ≤ W := by
  have hs := canonicalGrid_strictlySorted R; rw [stepIntegralOn_eq_cells]
  refine Rat.le_trans (listSum_le_listSum (gridCells (canonicalGrid R)) (g := fun p => overlapLen p.1 p.2 c (c + W)) ?_) ?_
  · rintro ⟨u, v⟩ hp; have hadj := (mem_gridCells_iff u v _).mp hp; have := adjacentInGrid_lt hs hadj
    by_cases hact : c ≤ u ∧ (List.finRange R.length).any (fun k => P k && (R[k]).isActive u) = true
    · simp only [hact, and_self, ↓reduceIte]
      obtain ⟨hcu, hany⟩ := hact
      rcases (by simpa only [List.any_eq_true, Bool.and_eq_true, isActive_eq_true_iff] using hany) with ⟨k, _, hPk, _, _⟩
      have hr : R[k] ∈ R := by simp [List.getElem_mem]
      have hdep := h k hPk (by grind)
      have := not_between_of_adjacentInGrid hs hadj (departure_mem_canonicalGrid hr)
      simp only [overlapLen, Rat.min_def, Rat.max_def]; grind
    · simp only [hact, ↓reduceIte]
      have h0 : (0 : Rat) * (v - u) = 0 := by grind
      rw [h0]; exact overlapLen_nonneg u v c (c + W)
  · rcases hgrid : canonicalGrid R with _ | ⟨a, rest⟩; · simp only [gridCells, listSum_nil]; exact hW
    rw [listSum_overlapLen_eq_clamp (a :: rest) (hgrid ▸ hs) (List.cons_ne_nil a rest) (by grind)]
    simp only [clampRat, Rat.min_def, Rat.max_def]; grind

end DVBP
