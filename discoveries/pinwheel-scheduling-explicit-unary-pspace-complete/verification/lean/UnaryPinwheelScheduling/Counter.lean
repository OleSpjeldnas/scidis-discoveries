import UnaryPinwheelScheduling.Transfer
open UnaryPinwheel
namespace Stack
abbrev V (w : Tape) := w.map Cell.v
abbrev A (w : Tape) := w.map Cell.a
abbrev F (w : Tape) := w.map Cell.b
abbrev C (w : Tape) := w.map Cell.c

def rank : Word → ℕ
  | [] => 0
  | x::xs => x.toNat + 2 * rank xs

lemma rank_lt (w : Word) : rank w < 2^w.length := by
  induction w with
  | nil => decide
  | cons x w ih =>
    rw [rank,List.length_cons,pow_succ]
    cases x <;> simp <;> omega

lemma rank_inj (u v : Word) (h : u.length = v.length) (e : rank u = rank v) : u = v := by
  induction u generalizing v with
  | nil => exact (List.eq_nil_of_length_eq_zero h.symm).symm
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      rw [rank,rank] at e
      have a : x = y := by cases x <;> cases y <;> simp_all <;> omega
      subst y
      exact congrArg (List.cons x) (ih v (by simpa using h) (by omega))

def advance : Bool → Tape → Bool × Tape
  | e,[] => (e,[])
  | e,x::xs =>
    let y := advance (x.c && e) xs
    (y.1,bumpCell e x :: y.2)

lemma advance_spec (e : Bool) (w : Tape) :
    let y := advance e w
    y.2.length = w.length ∧ V y.2 = V w ∧ A y.2 = A w ∧ F y.2 = F w ∧
    rank (C y.2) + 2^w.length * y.1.toNat = rank (C w) + e.toNat := by
  induction w generalizing e with
  | nil => simp [advance,rank,C,V,A,F]
  | cons x w ih =>
    obtain ⟨l,v,a,b,r⟩ := ih (x.c && e)
    have g : (bumpCell e x).c.toNat + 2 * (x.c && e).toNat = x.c.toNat + e.toNat := by
      simp only [bumpCell];cases x.c <;> cases e <;> decide
    simp only [advance,List.length_cons,l,V,A,F,C,List.map_cons,rank,pow_succ]
    refine ⟨trivial,congrArg (List.cons x.v) v,congrArg (List.cons x.a) a,congrArg (List.cons x.b) b,?_⟩
    unfold C at r
    rw [mul_assoc, mul_left_comm (2^w.length) 2]
    omega

lemma ripple {B : ℕ} (m : Mode) (e : Bool) (w r : Tape) (k : Store) (d : ℕ)
    (h : w.length + r.length + k.length + d ≤ B) :
    Trace B ⟨.bump m e,w,r,k,d⟩
      ⟨.bump m (advance e w).1,[],(advance e w).2.reverse ++ r,k,d⟩ := by
  induction w generalizing e r with
  | nil => exact .stop (by simp [space] at *;omega)
  | cons x w ih =>
    refine .more (y:=⟨.bump m (x.c && e),w,bumpCell e x::r,k,d⟩) (by room) rfl ?_
    simpa [advance] using ih (x.c && e) (bumpCell e x::r) (by room)

def next (m : Mode) (w : Tape) (k : Store) (d : ℕ) : Cfg := ⟨.bump m true,w,[],k,d⟩
lemma bump {B : ℕ} (m : Mode) (w : Tape) (k : Store) (d : ℕ)
    (h : w.length + k.length + d ≤ B) :
    Trace B (next m w k d)
      (if (advance true w).1 then ret false k d else entry m (advance true w).2 k d) := by
  have tr := ripple (B:=B) m true w [] k d (by simpa)
  have len := (advance_spec true w).1
  rw [List.append_nil] at tr
  refine tr.trans ?_
  cases e : (advance true w).1
  · refine .more (y:=⟨.pour m,[],(advance true w).2.reverse,k,d⟩)
      (by simp [space,len];omega) rfl ?_
    simpa using pour (B:=B) m [] (advance true w).2.reverse k d (by simp [len];omega)
  · refine .more (y:=⟨.clearR,[],(advance true w).2.reverse,k,d⟩)
      (by simp [space,len];omega) rfl ?_
    exact clearR _ _ _ (by simp [len];omega)

lemma fresh (w : Tape) (t : Tag) : rank (C (w.map t.send)) = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change (t.send x).c.toNat + 2 * rank (C (w.map t.send)) = 0
    rw [ih];cases t <;> rfl
end Stack
