import UnaryPinwheelScheduling.Stack
namespace Stack
open Scan
macro "room" : tactic => `(tactic| (simp [space,entry,ret,saved] at * <;> omega))
variable {B : ℕ}
lemma pour (m : Mode) (w r : Tape) (k : Store) (d : ℕ)
    (h : w.length + r.length + k.length + d ≤ B) :
    Trace B ⟨.pour m,w,r,k,d⟩ (entry m (r.reverse ++ w) k d) := by
  induction r generalizing w with
  | nil => exact single (by room) rfl (by room)
  | cons x r ih =>
    refine .more (y:=⟨.pour m,x::w,r,k,d⟩) (by room) rfl ?_
    simpa using ih (x::w) (by room)

lemma stash (t : Tag) (w r : Tape) (k : Store) (d : ℕ)
    (h : 2*w.length + r.length + k.length + d + 1 ≤ B) :
    Trace B ⟨.save t,w,r,k,d⟩
      (entry t.child (r.reverse ++ w.map t.send) (push t w k) d) := by
  induction w generalizing r k with
  | nil =>
    refine .more (y:=⟨.pour t.child,[],r,.inr t::k,d⟩) (by room) rfl ?_
    exact pour _ _ _ _ _ (by room)
  | cons x w ih =>
    refine .more (y:=⟨.save t,w,t.send x::r,.inl x::k,d⟩) (by room) rfl ?_
    simpa [push] using ih (t.send x::r) (.inl x::k) (by room)

lemma call (t : Tag) (w : Tape) (k : Store) (d : ℕ)
    (h : 2*w.length + k.length + d + 1 ≤ B) :
    Trace B ⟨.save t,w,[],k,d⟩ (saved t w k d) :=
  stash t w [] k d (by room)

def restored (t : Tag) (b : Bool) (w : Tape) (k : Store) (d : ℕ) : Cfg :=
  ⟨.restore t b,w,[],k,d⟩

lemma unwind (t : Tag) (b : Bool) (p w : Tape) (k : Store) (d : ℕ)
    (h : p.length + w.length + k.length + d ≤ B) :
    Trace B (restored t b w (p.map Sum.inl ++ k) d)
      (restored t b (p.reverse ++ w) k d) := by
  induction p generalizing w with
  | nil => exact .stop (by unfold restored;room)
  | cons x p ih =>
    refine .more (y:=restored t b (x::w) (p.map Sum.inl ++ k) d) (by unfold restored;room) rfl ?_
    simpa using ih (x::w) (by room)

lemma recover (t : Tag) (b : Bool) (w : Tape) (k : Store) (d : ℕ)
    (h : w.length + k.length + d + 1 ≤ B) :
    Trace B (ret b (push t w k) d) (restored t b w k (d+t.cost)) := by
  have h1 : t.cost ≤ 1 := by cases t <;> decide
  refine .more (y:=restored t b [] (w.reverse.map Sum.inl ++ k) (d+t.cost)) (by room)
    (by cases t <;> rfl) ?_
  simpa using unwind t b w.reverse [] k (d+t.cost) (by room)

lemma clearW (w : Tape) (k : Store) (d : ℕ) (h : w.length + k.length + d ≤ B) :
    Trace B ⟨.clearW,w,[],k,d⟩ (ret true k d) := by
  induction w with
  | nil => exact single (by room) rfl (by room)
  | cons x w ih => exact .more (by room) rfl (ih (by room))

lemma clearR (r : Tape) (k : Store) (d : ℕ) (h : r.length + k.length + d ≤ B) :
    Trace B ⟨.clearR,[],r,k,d⟩ (ret false k d) := by
  induction r with
  | nil => exact single (by room) rfl (by room)
  | cons x r ih => exact .more (by room) rfl (ih (by room))

lemma check (s : State) (w : Tape) (k : Store) (h : w.length + k.length ≤ B) :
    Trace B ⟨.check s,w,[],k,0⟩
      (ret (decide ((w.map Cell.sym).foldl tick s = State.start true)) k 0) := by
  induction w generalizing s with
  | nil => exact single (by room) rfl (by room)
  | cons x w ih => exact .more (by room) rfl (ih (tick s x.sym) (by room))

def init (v : UnaryPinwheel.Word) : Tape := v.map fun x => ⟨x,false,false,false⟩

lemma load (w r : Tape) (d : ℕ) (h : 2*w.length + r.length + d ≤ B) :
    Trace B ⟨.load,w,r,[],d⟩ (entry .first (r.reverse ++ w) [] (d+w.length)) := by
  induction w generalizing r d with
  | nil =>
    refine .more (y:=⟨.pour .first,[],r,[],d⟩) (by room) rfl ?_
    exact pour _ _ _ _ _ (by room)
  | cons x w ih =>
    refine .more (y:=⟨.load,w,x::r,[],d+1⟩) (by room) rfl ?_
    simpa [show d+1+w.length = d+(w.length+1) by omega] using ih (x::r) (d+1) (by room)
end Stack
