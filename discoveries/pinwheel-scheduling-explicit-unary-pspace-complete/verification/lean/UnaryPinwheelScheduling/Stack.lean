import UnaryPinwheelScheduling.Paths
import Mathlib.Tactic.DeriveFintype

namespace Stack
open UnaryPinwheel Scan
deriving instance Fintype for Scan.State

structure Cell where
  v : Bool
  a : Bool
  b : Bool
  c : Bool
  deriving Fintype, DecidableEq
def Cell.sym (x : Cell) : Sym := (x.v,x.a,x.b)
abbrev Tape := List Cell
inductive Mode | first | second | reach deriving DecidableEq
inductive Tag | fst | snd | lhs | rhs deriving DecidableEq
instance : Fintype Mode := ⟨{.first,.second,.reach},by intro x; cases x <;> simp⟩
instance : Fintype Tag := ⟨{.fst,.snd,.lhs,.rhs},by intro x; cases x <;> simp⟩
abbrev Frame := Cell ⊕ Tag
abbrev Store := List Frame
def Tag.parent : Tag → Mode
  | .fst => .first
  | .snd => .second
  | _ => .reach
def Tag.child : Tag → Mode
  | .fst => .second
  | _ => .reach
def Tag.cost : Tag → ℕ
  | .fst | .snd => 0
  | _ => 1
def Tag.send (t : Tag) (x : Cell) : Cell :=
  match t with
  | .fst => ⟨x.v,x.c,false,false⟩
  | .snd | .lhs => ⟨x.v,x.a,x.c,false⟩
  | .rhs => ⟨x.v,x.c,x.b,false⟩

inductive PC
  | load
  | go (m : Mode)
  | save (t : Tag)
  | pour (m : Mode)
  | check (s : State)
  | ret (b : Bool)
  | restore (t : Tag) (b : Bool)
  | bump (m : Mode) (carry : Bool)
  | clearW
  | clearR
  | done (b : Bool)
  deriving Fintype, DecidableEq

inductive Op (α : Type)
  | same | pop | push (x : α)
  deriving Fintype
def Op.onList {α} (op : Op α) (xs : List α) : List α :=
  match op with
  | .same => xs
  | .pop => xs.tail
  | .push x => x::xs
-- The fourth stack is unary. Its only test is emptiness.
def unary (op : Op Unit) (d : ℕ) : ℕ :=
  match op with
  | .same => d
  | .pop => d-1
  | .push _ => d+1
structure Cmd where
  pc : PC
  w : Op Cell := .same
  r : Op Cell := .same
  k : Op Frame := .same
  d : Op Unit := .same
  deriving Fintype

def after (t : Tag) (b : Bool) : Cmd :=
  if b then
    match t with
    | .lhs => {pc := .save .rhs, d := .pop}
    | _ => {pc := .clearW}
  else {pc := .bump t.parent true}

def bumpCell (e : Bool) (x : Cell) : Cell := {x with c := xor x.c e}

def table (p : PC) (w r : Option Cell) (k : Option Frame) (empty : Bool) : Cmd :=
  match p with
  | .load =>
    match w with
    | some x => {pc:=.load,w:=.pop,r:=.push x,d:=.push ()}
    | none => {pc:=.pour .first}
  | .go .first => {pc:=.save .fst}
  | .go .second => {pc:=.save .snd}
  | .go .reach => if empty then {pc:=.check (.start false)} else {pc:=.save .lhs,d:=.pop}
  | .save t =>
    match w with
    | some x => {pc:=.save t,w:=.pop,r:=.push (t.send x),k:=.push (.inl x)}
    | none => {pc:=.pour t.child,k:=.push (.inr t)}
  | .pour m =>
    match r with
    | some x => {pc:=.pour m,r:=.pop,w:=.push x}
    | none => {pc:=.go m}
  | .check s =>
    match w with
    | some x => {pc:=.check (tick s x.sym),w:=.pop}
    | none => {pc:=.ret (decide (s = State.start true))}
  | .ret b =>
    match k with
    | some (.inr t) => {pc:=.restore t b,k:=.pop,d:=if t.cost = 1 then .push () else .same}
    | _ => {pc:=.done b}
  | .restore t b =>
    match k with
    | some (.inl x) => {pc:=.restore t b,k:=.pop,w:=.push x}
    | _ => after t b
  | .bump m e =>
    match w with
    | some x => {pc:=.bump m (x.c && e),w:=.pop,r:=.push (bumpCell e x)}
    | none => {pc:=if e then .clearR else .pour m}
  | .clearW =>
    match w with
    | some _ => {pc:=.clearW,w:=.pop}
    | none => {pc:=.ret true}
  | .clearR =>
    match r with
    | some _ => {pc:=.clearR,r:=.pop}
    | none => {pc:=.ret false}
  | .done b => {pc:=.done b}

structure Cfg where
  pc : PC
  w : Tape
  r : Tape
  k : Store
  d : ℕ

def step (z : Cfg) : Cfg :=
  let a := table z.pc z.w.head? z.r.head? z.k.head? (decide (z.d = 0))
  ⟨a.pc,a.w.onList z.w,a.r.onList z.r,a.k.onList z.k,unary a.d z.d⟩
def space (z : Cfg) := z.w.length + z.r.length + z.k.length + z.d

inductive Trace (B : ℕ) : Cfg → Cfg → Prop
  | stop {z} : space z ≤ B → Trace B z z
  | more {x y z} : space x ≤ B → step x = y → Trace B y z → Trace B x z

variable {B : ℕ} {x y z : Cfg}
lemma Trace.trans (h : Trace B x y) (g : Trace B y z) : Trace B x z := by
  induction h with
  | stop => exact g
  | more hx e _ ih => exact .more hx e (ih g)

lemma single (hx : space x ≤ B) (e : step x = y) (hy : space y ≤ B) : Trace B x y :=
  .more hx e (.stop hy)

def border : Store → Prop
  | [] | (.inr _)::_ => True
  | _ => False
def push (t : Tag) (w : Tape) (k : Store) : Store := .inr t :: (w.reverse.map Sum.inl ++ k)
@[simp] lemma push_len (t : Tag) (w : Tape) (k : Store) :
    (push t w k).length = w.length + k.length + 1 := by simp [push]

def entry (m : Mode) (w : Tape) (k : Store) (d : ℕ) : Cfg := ⟨.go m,w,[],k,d⟩
def ret (b : Bool) (k : Store) (d : ℕ) : Cfg := ⟨.ret b,[],[],k,d⟩
def saved (t : Tag) (w : Tape) (k : Store) (d : ℕ) :=
  entry t.child (w.map t.send) (push t w k) d

end Stack
