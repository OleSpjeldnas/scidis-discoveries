import S1Equivalence.PaperCircuitDefs

/-!
# The schedule of Eqs. (S2)-(S10) equals the schedule encoded in `HUFTransversalCNOT`

`ZFace.coord` and `XFace.coord` send a face of the paper to its record in the base encoding, which stores `2 r_f`
shifted by one to stay in `Nat`. `schedule_equivalence` in `Statements` collects the gate-by-gate comparison.
-/

namespace PaperS1

open HUFTransversalCNOT

theorem Pt.add_def (a b : Pt) : a + b = (a.1 + b.1, a.2 + b.2) := rfl

/-- The base encoding of a Z-face: `(2 r_f.x, 2 r_f.y + 1)`. -/
def ZFace.coord {d : Nat} : ZFace d → ZFaceCoord d
  | .bulk x y _ => ⟨2 * x.val + 1, 2 * y.val + 2⟩
  | .bottom i => ⟨4 * i.val + 3, 0⟩
  | .top i => ⟨4 * i.val + 1, 2 * d⟩

/-- The base encoding of an X-face: `(2 r_f.x + 1, 2 r_f.y + 1)`. -/
def XFace.coord {d : Nat} : XFace d → XFaceCoord d
  | .bulk x y _ => ⟨2 * x.val + 2, 2 * y.val + 2⟩
  | .left i => ⟨0, 4 * i.val + 2⟩
  | .right i => ⟨2 * d, 4 * i.val + 4⟩

theorem ZFace.r_eq_coord {d : Nat} (f : ZFace d) : f.r = ((f.coord.rx2 : Int), (f.coord.ry2s : Int) - 1) := by
  cases f <;> simp only [ZFace.r, ZFace.coord, Prod.mk.injEq] <;> omega

theorem XFace.r_eq_coord {d : Nat} (f : XFace d) :
    f.r = ((f.coord.rx2s : Int) - 1, (f.coord.ry2s : Int) - 1) := by
  cases f <;> simp only [XFace.r, XFace.coord, Prod.mk.injEq] <;> omega

theorem ZFace.r_inj {d : Nat} {f g : ZFace d} (h : f.r = g.r) : f = g := by
  cases f <;> cases g <;> simp only [ZFace.r, Prod.mk.injEq] at h <;>
    simp only [ZFace.bulk.injEq, ZFace.bottom.injEq, ZFace.top.injEq, Fin.ext_iff, reduceCtorEq] <;> omega

theorem XFace.r_inj {d : Nat} {f g : XFace d} (h : f.r = g.r) : f = g := by
  cases f <;> cases g <;> simp only [XFace.r, Prod.mk.injEq] at h <;>
    simp only [XFace.bulk.injEq, XFace.left.injEq, XFace.right.injEq, Fin.ext_iff, reduceCtorEq] <;> omega

theorem ZFace.coord_inj {d : Nat} {f g : ZFace d} (h : f.coord = g.coord) : f = g :=
  ZFace.r_inj (by rw [f.r_eq_coord, g.r_eq_coord, h])

theorem XFace.coord_inj {d : Nat} {f g : XFace d} (h : f.coord = g.coord) : f = g :=
  XFace.r_inj (by rw [f.r_eq_coord, g.r_eq_coord, h])

/-- Distinct qubits of a block have distinct positions. -/
theorem Qubit.r_inj {d : Nat} {p q : Qubit d} (h : p.r = q.r) : p = q := by
  cases p <;> cases q
  case ancX.ancX f g => exact congrArg _ (XFace.r_inj h)
  case ancZ.ancZ f g => exact congrArg _ (ZFace.r_inj h)
  case data.data => simp only [Qubit.r, Prod.mk.injEq] at h; simp only [Qubit.data.injEq, Fin.ext_iff]; omega
  case data.ancX x y f => exfalso; cases f <;> simp only [Qubit.r, XFace.r, Prod.mk.injEq] at h <;> omega
  case ancX.data f x y => exfalso; cases f <;> simp only [Qubit.r, XFace.r, Prod.mk.injEq] at h <;> omega
  case data.ancZ x y f => exfalso; cases f <;> simp only [Qubit.r, ZFace.r, Prod.mk.injEq] at h <;> omega
  case ancZ.data f x y => exfalso; cases f <;> simp only [Qubit.r, ZFace.r, Prod.mk.injEq] at h <;> omega
  case ancX.ancZ f g =>
    exfalso; cases f <;> cases g <;> simp only [Qubit.r, XFace.r, ZFace.r, Prod.mk.injEq] at h <;> omega
  case ancZ.ancX f g =>
    exfalso; cases f <;> cases g <;> simp only [Qubit.r, XFace.r, ZFace.r, Prod.mk.injEq] at h <;> omega

theorem mem_allZFaces {d : Nat} (c : ZFaceCoord d) : c ∈ allZFaces d ↔ ∃ f : ZFace d, f.coord = c := by
  simp only [allZFaces, List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_map, List.mem_range]
  constructor
  · rintro ((⟨x, hx, y, hy, h⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · split at h
      · rename_i hp
        exact ⟨.bulk ⟨x, hx⟩ ⟨y, hy⟩ (by simpa using hp), by simpa [ZFace.coord] using h⟩
      · cases h
    · exact ⟨.bottom ⟨i, hi⟩, rfl⟩
    · exact ⟨.top ⟨i, hi⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    cases f with
    | bulk x y h => exact .inl (.inl ⟨x, x.isLt, y, y.isLt, by simp [h, ZFace.coord]⟩)
    | bottom i => exact .inl (.inr ⟨i, i.isLt, rfl⟩)
    | top i => exact .inr ⟨i, i.isLt, rfl⟩

theorem mem_allXFaces {d : Nat} (c : XFaceCoord d) : c ∈ allXFaces d ↔ ∃ f : XFace d, f.coord = c := by
  simp only [allXFaces, List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_map, List.mem_range]
  constructor
  · rintro ((⟨x, hx, y, hy, h⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · split at h
      · rename_i hp
        exact ⟨.bulk ⟨x, hx⟩ ⟨y, hy⟩ (by simpa using hp), by simpa [XFace.coord] using h⟩
      · cases h
    · exact ⟨.left ⟨i, hi⟩, rfl⟩
    · exact ⟨.right ⟨i, hi⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    cases f with
    | bulk x y h => exact .inl (.inl ⟨x, x.isLt, y, y.isLt, by simp [h, XFace.coord]⟩)
    | left i => exact .inl (.inr ⟨i, i.isLt, rfl⟩)
    | right i => exact .inr ⟨i, i.isLt, rfl⟩

/-- The X-face vector of each CNOT step: LT, LB, RT, RB. -/
def xVec : Fin 4 → Pt
  | 0 => eLT | 1 => eLB | 2 => eRT | 3 => eRB

/-- The Z-face vector of each CNOT step: LT, RT, LB, RB. -/
def zVec : Fin 4 → Pt
  | 0 => eLT | 1 => eRT | 2 => eLB | 3 => eRB

/-- The X-faces that act in each CNOT step. -/
def XFace.Active {d : Nat} : Fin 4 → XFace d → Prop
  | 0, f | 1, f => f.bulkOrRight
  | 2, f | 3, f => f.bulkOrLeft

/-- The Z-faces that act in each CNOT step. -/
def ZFace.Active {d : Nat} : Fin 4 → ZFace d → Prop
  | 0, f | 1, f => f.bulkOrBottom
  | 2, f | 3, f => f.bulkOrTop

theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ s, P s := by
  intro s
  match s with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

theorem cnotGateWith_iff {d : Nat} (target : ZFace d → Pt) (s : Fin 4) (c t : Qubit d) : CnotGateWith target s c t ↔
    (∃ f : XFace d, f.Active s ∧ c.r = f.r ∧ t.r = f.r + xVec s) ∨
    (∃ f : ZFace d, f.Active s ∧ c.r = f.r + zVec s ∧ t.r = target f) := by
  revert s; exact fin4_cases Iff.rfl Iff.rfl Iff.rfl Iff.rfl

theorem cnotGate_iff {d : Nat} (s : Fin 4) (c t : Qubit d) : CnotGate s c t ↔
    (∃ f : XFace d, f.Active s ∧ c.r = f.r ∧ t.r = f.r + xVec s) ∨
    (∃ f : ZFace d, f.Active s ∧ c.r = f.r + zVec s ∧ t.r = f.r) :=
  cnotGateWith_iff _ s c t

theorem zNb_iff {d : Nat} (f : ZFace d) (s : Fin 4) (x y : Fin d) :
    s1ZDataNb d f.coord s = some (x, y) ↔ (Qubit.data x y).r = f.r + zVec s := by
  rw [f.r_eq_coord]
  obtain ⟨x, hx⟩ := x; obtain ⟨y, hy⟩ := y
  revert s
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (generalize f.coord = c
     simp only [s1ZDataNb, Qubit.r, zVec, eLT, eRT, eLB, eRB, Pt.add_def, Prod.mk.injEq]
     (repeat' split) <;> simp_all <;>
       first | omega | (rename_i h; intro _ _; exact h _ _ (by omega) rfl (by omega) rfl))

theorem xNb_iff {d : Nat} (f : XFace d) (s : Fin 4) (x y : Fin d) :
    s1XDataNb d f.coord s = some (x, y) ↔ (Qubit.data x y).r = f.r + xVec s := by
  rw [f.r_eq_coord]
  obtain ⟨x, hx⟩ := x; obtain ⟨y, hy⟩ := y
  revert s
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (generalize f.coord = c
     simp only [s1XDataNb, Qubit.r, xVec, eLT, eRT, eLB, eRB, Pt.add_def, Prod.mk.injEq]
     (repeat' split) <;> simp_all <;>
       first | omega | (rename_i h; intro _ _; exact h _ _ (by omega) rfl (by omega) rfl))

/-- A Z-face with a data qubit at `r_f + e` in some step acts in that step. -/
theorem zActive_of_nb {d : Nat} {f : ZFace d} {s : Fin 4} {x y : Fin d}
    (h : (Qubit.data x y).r = f.r + zVec s) : f.Active s := by
  cases s using fin4_cases <;> cases f <;>
    simp only [ZFace.Active, ZFace.bulkOrBottom, ZFace.bulkOrTop, Qubit.r, ZFace.r, zVec, eLT, eRT, eLB, eRB,
      Pt.add_def, Prod.mk.injEq] at h ⊢ <;> omega

/-- An X-face with a data qubit at `r_f + e` in some step acts in that step. -/
theorem xActive_of_nb {d : Nat} {f : XFace d} {s : Fin 4} {x y : Fin d}
    (h : (Qubit.data x y).r = f.r + xVec s) : f.Active s := by
  cases s using fin4_cases <;> cases f <;>
    simp only [XFace.Active, XFace.bulkOrRight, XFace.bulkOrLeft, Qubit.r, XFace.r, xVec, eLT, eRT, eLB, eRB,
      Pt.add_def, Prod.mk.injEq] at h ⊢ <;> omega

theorem data_of_pos {d : Nat} {q : Qubit d} (x y : Nat) (hx : x < d) (hy : y < d)
    (h : q.r = (2 * (x : Int), 2 * (y : Int))) : q = .data ⟨x, hx⟩ ⟨y, hy⟩ :=
  Qubit.r_inj h

/-- An acting Z-face has a data qubit at `r_f + e`. -/
theorem zNb_of_active {d : Nat} {f : ZFace d} {s : Fin 4} (h : f.Active s) :
    ∃ x y : Fin d, (Qubit.data x y).r = f.r + zVec s := by
  cases s using fin4_cases <;> cases f <;>
    try exact False.elim h
  case h0.bulk x y _ => exact ⟨⟨x, by omega⟩, ⟨y + 1, by omega⟩, by simp [Qubit.r, ZFace.r, zVec, eLT, Pt.add_def]; omega⟩
  case h0.bottom i => exact ⟨⟨2 * i + 1, by omega⟩, ⟨0, by have := i.isLt; omega⟩, by simp [Qubit.r, ZFace.r, zVec, eLT, Pt.add_def]; have := i.isLt; omega⟩
  case h1.bulk x y _ => exact ⟨⟨x + 1, by omega⟩, ⟨y + 1, by omega⟩, by simp [Qubit.r, ZFace.r, zVec, eRT, Pt.add_def]; omega⟩
  case h1.bottom i => exact ⟨⟨2 * i + 2, by omega⟩, ⟨0, by have := i.isLt; omega⟩, by simp [Qubit.r, ZFace.r, zVec, eRT, Pt.add_def]; have := i.isLt; omega⟩
  case h2.bulk x y _ => exact ⟨⟨x, by omega⟩, ⟨y, by omega⟩, by simp [Qubit.r, ZFace.r, zVec, eLB, Pt.add_def]; omega⟩
  case h2.top i => exact ⟨⟨2 * i, by omega⟩, ⟨d - 1, by have := i.isLt; omega⟩, by simp [Qubit.r, ZFace.r, zVec, eLB, Pt.add_def]; have := i.isLt; omega⟩
  case h3.bulk x y _ => exact ⟨⟨x + 1, by omega⟩, ⟨y, by omega⟩, by simp [Qubit.r, ZFace.r, zVec, eRB, Pt.add_def]; omega⟩
  case h3.top i => exact ⟨⟨2 * i + 1, by omega⟩, ⟨d - 1, by have := i.isLt; omega⟩, by simp [Qubit.r, ZFace.r, zVec, eRB, Pt.add_def]; have := i.isLt; omega⟩

/-- An acting X-face has a data qubit at `r_f + e`. -/
theorem xNb_of_active {d : Nat} {f : XFace d} {s : Fin 4} (h : f.Active s) :
    ∃ x y : Fin d, (Qubit.data x y).r = f.r + xVec s := by
  cases s using fin4_cases <;> cases f <;>
    try exact False.elim h
  case h0.bulk x y _ => exact ⟨⟨x, by omega⟩, ⟨y + 1, by omega⟩, by simp [Qubit.r, XFace.r, xVec, eLT, Pt.add_def]; omega⟩
  case h0.right i => exact ⟨⟨d - 1, by have := i.isLt; omega⟩, ⟨2 * i + 2, by omega⟩, by simp [Qubit.r, XFace.r, xVec, eLT, Pt.add_def]; have := i.isLt; omega⟩
  case h1.bulk x y _ => exact ⟨⟨x, by omega⟩, ⟨y, by omega⟩, by simp [Qubit.r, XFace.r, xVec, eLB, Pt.add_def]; omega⟩
  case h1.right i => exact ⟨⟨d - 1, by have := i.isLt; omega⟩, ⟨2 * i + 1, by omega⟩, by simp [Qubit.r, XFace.r, xVec, eLB, Pt.add_def]; have := i.isLt; omega⟩
  case h2.bulk x y _ => exact ⟨⟨x + 1, by omega⟩, ⟨y + 1, by omega⟩, by simp [Qubit.r, XFace.r, xVec, eRT, Pt.add_def]; omega⟩
  case h2.left i => exact ⟨⟨0, by have := i.isLt; omega⟩, ⟨2 * i + 1, by omega⟩, by simp [Qubit.r, XFace.r, xVec, eRT, Pt.add_def]; have := i.isLt; omega⟩
  case h3.bulk x y _ => exact ⟨⟨x + 1, by omega⟩, ⟨y, by omega⟩, by simp [Qubit.r, XFace.r, xVec, eRB, Pt.add_def]; omega⟩
  case h3.left i => exact ⟨⟨0, by have := i.isLt; omega⟩, ⟨2 * i, by omega⟩, by simp [Qubit.r, XFace.r, xVec, eRB, Pt.add_def]; have := i.isLt; omega⟩

/-- The gates of step `s` are exactly the pairs coupled by the base encoding. -/
theorem cnotGate_iff_nb {d : Nat} (s : Fin 4) (c t : Qubit d) : CnotGate s c t ↔
    (∃ (f : XFace d) (x y : Fin d), c = .ancX f ∧ t = .data x y ∧ s1XDataNb d f.coord s = some (x, y)) ∨
    (∃ (f : ZFace d) (x y : Fin d), c = .data x y ∧ t = .ancZ f ∧ s1ZDataNb d f.coord s = some (x, y)) := by
  rw [cnotGate_iff]
  constructor
  · rintro (⟨f, ha, hc, ht⟩ | ⟨f, ha, hc, ht⟩)
    · obtain ⟨x, y, h⟩ := xNb_of_active ha
      exact .inl ⟨f, x, y, Qubit.r_inj hc, Qubit.r_inj (ht.trans h.symm), (xNb_iff f s x y).mpr h⟩
    · obtain ⟨x, y, h⟩ := zNb_of_active ha
      exact .inr ⟨f, x, y, Qubit.r_inj (hc.trans h.symm), Qubit.r_inj ht, (zNb_iff f s x y).mpr h⟩
  · rintro (⟨f, x, y, rfl, rfl, h⟩ | ⟨f, x, y, rfl, rfl, h⟩)
    · have h' := (xNb_iff f s x y).mp h
      exact .inl ⟨f, xActive_of_nb h', rfl, h'⟩
    · have h' := (zNb_iff f s x y).mp h
      exact .inr ⟨f, zActive_of_nb h', h', rfl⟩

/-- A qubit takes part in at most one gate of a CNOT step. This uses that `d` is odd. -/
theorem cnotGate_unique {d : Nat} (hodd : d % 2 = 1) {s : Fin 4} {c t c' t' : Qubit d}
    (h : CnotGate s c t) (h' : CnotGate s c' t') (hm : c = c' ∨ c = t' ∨ t = c' ∨ t = t') : c = c' ∧ t = t' := by
  rw [cnotGate_iff] at h h'
  suffices hr : c.r = c'.r ∧ t.r = t'.r from ⟨Qubit.r_inj hr.1, Qubit.r_inj hr.2⟩
  have hm' : c.r = c'.r ∨ c.r = t'.r ∨ t.r = c'.r ∨ t.r = t'.r := by
    rcases hm with rfl | rfl | rfl | rfl <;> simp
  cases s using fin4_cases <;>
    (rcases h with (⟨f, ha, h1, h2⟩ | ⟨f, ha, h1, h2⟩) <;> rcases h' with (⟨g, hb, h3, h4⟩ | ⟨g, hb, h3, h4⟩) <;>
      rw [h1, h2, h3, h4] at hm' ⊢ <;> cases f <;> cases g <;>
      simp only [ZFace.Active, ZFace.bulkOrBottom, ZFace.bulkOrTop, XFace.Active, XFace.bulkOrRight,
        XFace.bulkOrLeft, XFace.r, ZFace.r, xVec, zVec, eLT, eRT, eLB, eRB, Pt.add_def, Prod.mk.injEq,
        true_and, and_true] at ha hb hm' ⊢ <;>
      omega)

/-- The data qubits coupled to a Z-face over the four steps are its support. -/
theorem mem_zsupp_iff {d : Nat} (f : ZFace d) (x y : Fin d) :
    (x.val, y.val) ∈ f.supp ↔ ∃ s, (Qubit.data x y).r = f.r + zVec s := by
  constructor
  · intro h
    cases f <;> simp only [ZFace.supp, S, Dx, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    case bulk => rcases h with h | h | h | h
                 · exact ⟨2, by simp [Qubit.r, ZFace.r, zVec, eLB, Pt.add_def]; omega⟩
                 · exact ⟨3, by simp [Qubit.r, ZFace.r, zVec, eRB, Pt.add_def]; omega⟩
                 · exact ⟨0, by simp [Qubit.r, ZFace.r, zVec, eLT, Pt.add_def]; omega⟩
                 · exact ⟨1, by simp [Qubit.r, ZFace.r, zVec, eRT, Pt.add_def]; omega⟩
    case bottom => rcases h with h | h
                   · exact ⟨0, by simp [Qubit.r, ZFace.r, zVec, eLT, Pt.add_def]; omega⟩
                   · exact ⟨1, by simp [Qubit.r, ZFace.r, zVec, eRT, Pt.add_def]; omega⟩
    case top => rcases h with h | h
                · exact ⟨2, by simp [Qubit.r, ZFace.r, zVec, eLB, Pt.add_def]; omega⟩
                · exact ⟨3, by simp [Qubit.r, ZFace.r, zVec, eRB, Pt.add_def]; omega⟩
  · rintro ⟨s, h⟩
    cases s using fin4_cases <;> cases f <;>
      simp only [Qubit.r, ZFace.r, zVec, eLT, eRT, eLB, eRB, Pt.add_def, Prod.mk.injEq] at h <;>
      simp only [ZFace.supp, S, Dx, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] <;> omega

/-- The data qubits coupled to an X-face over the four steps are its support. -/
theorem mem_xsupp_iff {d : Nat} (f : XFace d) (x y : Fin d) :
    (x.val, y.val) ∈ f.supp ↔ ∃ s, (Qubit.data x y).r = f.r + xVec s := by
  constructor
  · intro h
    cases f <;> simp only [XFace.supp, S, Dy, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    case bulk => rcases h with h | h | h | h
                 · exact ⟨1, by simp [Qubit.r, XFace.r, xVec, eLB, Pt.add_def]; omega⟩
                 · exact ⟨3, by simp [Qubit.r, XFace.r, xVec, eRB, Pt.add_def]; omega⟩
                 · exact ⟨0, by simp [Qubit.r, XFace.r, xVec, eLT, Pt.add_def]; omega⟩
                 · exact ⟨2, by simp [Qubit.r, XFace.r, xVec, eRT, Pt.add_def]; omega⟩
    case left => rcases h with h | h
                 · exact ⟨3, by simp [Qubit.r, XFace.r, xVec, eRB, Pt.add_def]; omega⟩
                 · exact ⟨2, by simp [Qubit.r, XFace.r, xVec, eRT, Pt.add_def]; omega⟩
    case right => rcases h with h | h
                  · exact ⟨1, by simp [Qubit.r, XFace.r, xVec, eLB, Pt.add_def]; omega⟩
                  · exact ⟨0, by simp [Qubit.r, XFace.r, xVec, eLT, Pt.add_def]; omega⟩
  · rintro ⟨s, h⟩
    cases s using fin4_cases <;> cases f <;>
      simp only [Qubit.r, XFace.r, xVec, eLT, eRT, eLB, eRB, Pt.add_def, Prod.mk.injEq] at h <;>
      simp only [XFace.supp, S, Dy, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] <;> omega

theorem isDataIdleStep_iff {d : Nat} (s : Fin 4) (x y : Fin d) :
    isDataIdleStep d s (x, y) = true ↔ ∀ q, ¬ CnotGate s (.data x y) q ∧ ¬ CnotGate s q (.data x y) := by
  simp only [isDataIdleStep, Bool.not_eq_true', Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq,
    mem_allZFaces, mem_allXFaces, forall_exists_index, forall_apply_eq_imp_iff, cnotGate_iff_nb]
  constructor
  · rintro ⟨hz, hx⟩ q
    refine ⟨?_, ?_⟩
    · rintro (⟨f, _, _, h, _⟩ | ⟨f, x', y', h, _, h'⟩)
      · cases h
      · cases h; exact hz f h'
    · rintro (⟨f, x', y', _, h, h'⟩ | ⟨f, _, _, _, h, _⟩)
      · cases h; exact hx f h'
      · cases h
  · intro h
    exact ⟨fun f hf => (h (.ancZ f)).1 (.inr ⟨f, x, y, rfl, rfl, hf⟩),
           fun f hf => (h (.ancX f)).2 (.inl ⟨f, x, y, rfl, rfl, hf⟩)⟩

/-! ## The printed target of the Z-type gates -/

theorem exists_ne_map_eq : ∀ (n : Nat) (g : Fin (n + 1) → Fin n), ∃ i j, i ≠ j ∧ g i = g j
  | 0, g => (g 0).elim0
  | n + 1, g => by
    by_cases h : ∃ i : Fin (n + 1), g i.castSucc = g (Fin.last _)
    · obtain ⟨i, hi⟩ := h
      exact ⟨_, _, fun he => by have := congrArg Fin.val he; simp at this; omega, hi⟩
    · have hne : ∀ i : Fin (n + 1), (g i.castSucc).val ≠ (g (Fin.last _)).val := fun i hi => h ⟨i, Fin.ext hi⟩
      have hl := (g (Fin.last (n + 1))).isLt
      obtain ⟨i, j, hij, he⟩ := exists_ne_map_eq n fun i =>
        ⟨if (g i.castSucc).val < (g (Fin.last _)).val then (g i.castSucc).val else (g i.castSucc).val - 1, by
          have := hne i; have := (g i.castSucc).isLt; split <;> omega⟩
      refine ⟨i.castSucc, j.castSucc, fun h' => hij (Fin.ext (by simpa using congrArg Fin.val h')), Fin.ext ?_⟩
      have := hne i; have := hne j
      simp only [Fin.mk.injEq] at he
      split at he <;> split at he <;> omega

/-- `(d - 1) / 2 + 1` Z-faces that act in step `s`: one square and the digons of one side. -/
def someActive {d : Nat} (hd : 3 ≤ d) (s : Fin 4) (k : Fin ((d - 1) / 2 + 1)) : ZFace d :=
  if h : k.val < (d - 1) / 2 then (if s.val < 2 then .bottom ⟨k, h⟩ else .top ⟨k, h⟩)
  else .bulk ⟨0, by omega⟩ ⟨0, by omega⟩ rfl

theorem someActive_active {d : Nat} (hd : 3 ≤ d) (s : Fin 4) (k : Fin ((d - 1) / 2 + 1)) :
    (someActive hd s k).Active s := by
  unfold someActive
  cases s using fin4_cases <;> split <;> exact trivial

theorem someActive_inj {d : Nat} (hd : 3 ≤ d) (s : Fin 4) {i j : Fin ((d - 1) / 2 + 1)}
    (h : someActive hd s i = someActive hd s j) : i = j := by
  unfold someActive at h
  (repeat' split at h) <;> simp only [ZFace.bottom.injEq, ZFace.top.injEq, Fin.mk.injEq, reduceCtorEq] at h <;> omega

/-- The index of a digon. -/
def XFace.side {d : Nat} (hd : 3 ≤ d) : XFace d → Fin ((d - 1) / 2)
  | .bulk .. => ⟨0, by omega⟩
  | .left i => i
  | .right i => i

theorem XFace.side_inj {d : Nat} (hd : 3 ≤ d) {s : Fin 4} {f g : XFace d} (hf : ¬ f.Active s) (hg : ¬ g.Active s)
    (h : f.side hd = g.side hd) : f = g := by
  cases s using fin4_cases <;> cases f <;> cases g <;>
    first | exact absurd trivial hf | exact absurd trivial hg | exact congrArg _ h

end PaperS1
