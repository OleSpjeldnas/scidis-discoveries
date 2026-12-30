import Price
open Lean.Grind Std
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Window
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]

/-- The executable state needs one load and one irreversible bit per label. -/
structure Cell (K : Type) where
  s : K
  i : Nat
  load : K
  normal : Bool

namespace Cell
variable (b : Cell K)

def room := 77*b.s/40-b.load
def first (s x : K) := if 5*x ≤ 4*s then 4*s else 5*s
def key (x : K) := if b.normal then 5*b.s else first b.s x

def add (x : K) : Cell K :=
  let L := b.load+x
  {b with load := L, normal := b.normal || decide (b.s ≤ 8*L ∧ 40*L ≤ 37*b.s)}

theorem bounds (p : 0 < b.s) (x : K) : 4*b.s ≤ b.key x ∧ b.key x ≤ 5*b.s := by
  unfold key first; grind

theorem raised (p : 0 < b.s) (x y : K) : b.key y ≤ (b.add x).key y := by
  simp only [key,add,first]; grind

end Cell

def base (z : K × Nat) : Cell K := ⟨z.1,z.2,0,false⟩
def earlier (a b : K × Nat) := decide (a.1 ≤ b.1)
/- Insertion sort, stable on capacity ties. -/
/- Structural insertion sort keeps even the logical dependency graph of
   the algorithm free of choice (including termination arguments). -/
def insertBy {α : Type} (f : α → K × Nat) (a : α) : List α → List α
  | [] => [a]
  | b::t => if earlier (f a) (f b) then a::b::t else b::insertBy f a t

def ordered {α : Type} (f : α → K × Nat) : List α → List α
  | [] => []
  | a::t => insertBy f a (ordered f t)

theorem insert_perm {α : Type} (f : α → K × Nat) (a : α) (l : List α) :
    (insertBy f a l).Perm (a::l) := by
  induction l with
  | nil => exact .refl _
  | cons b t ih =>
    rw [insertBy]; split
    · exact .refl _
    · exact (List.Perm.cons b ih).trans (.swap _ _ _)

theorem ordered_perm {α : Type} (f : α → K × Nat) (l : List α) :
    (ordered f l).Perm l := by
  induction l with
  | nil => exact .nil
  | cons a t ih => exact (insert_perm f a _).trans (List.Perm.cons _ ih)

theorem insert_le {α : Type} (f : α → K × Nat) (a : α) (l : List α)
    (h : l.Pairwise (fun a b => (f a).1 ≤ (f b).1)) :
    (insertBy f a l).Pairwise (fun a b => (f a).1 ≤ (f b).1) := by
  induction l with
  | nil => simp [insertBy]
  | cons b t ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    rw [insertBy]; split
    · rename_i le
      simp only [earlier,decide_eq_true_eq] at le
      apply List.pairwise_cons.mpr
      exact ⟨List.forall_mem_cons.mpr ⟨by grind,fun z m => by have := first z m; grind⟩,h⟩
    · rename_i gt
      simp only [earlier,decide_eq_true_eq] at gt
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih rest⟩
      intro z mz
      rcases List.mem_cons.mp ((insert_perm _ _ _).mem_iff.mp mz) with e|m
      · subst z; grind
      · exact first _ m

theorem ordered_le {α : Type} (f : α → K × Nat) (l : List α) :
    (ordered f l).Pairwise (fun a b => (f a).1 ≤ (f b).1) := by
  induction l with
  | nil => exact .nil
  | cons a t ih => exact insert_le f a _ ih

def init (cs : List K) := (ordered id cs.zipIdx).map base

/-- Select the least key among fits, keeping the leftmost on ties.
    The first component is internal to the scan. -/
def select (x : K) : List (Cell K) → Option (K × Nat × List (Cell K))
  | [] => none
  | b::tail =>
    match select x tail with
    | none =>
      if x ≤ b.room then some (b.key x,b.i,b.add x :: tail) else none
    | some (k,i,l) =>
      if x ≤ b.room ∧ b.key x ≤ k then some (b.key x,b.i,b.add x :: tail)
      else some (k,i,b::l)

def step (gs : List (Cell K)) (x : K) := (select x gs).map Prod.snd
def advance (gs : List (Cell K)) (x : K) := ((step gs x).map Prod.snd).getD gs
def run (cs js : List K) := js.foldl advance (init cs)
def dispatch (cs past : List K) (x : K) : Option Nat := (step (run cs past) x).map Prod.fst

/-- Proof-only record of jobs before and after the change of bit. -/
structure Book (K : Type) where
  c : Cell K
  pre : List K
  reg : List K

namespace Book
variable (b a : Book K)
def jobs := b.pre ++ b.reg
def name := (b.c.s,b.c.i)
def push (x : K) : Book K :=
  if b.c.normal then ⟨b.c.add x,b.pre,x::b.reg⟩ else ⟨b.c.add x,x::b.pre,b.reg⟩

@[simp] theorem push_c (x : K) : (b.push x).c = b.c.add x := by unfold push; split <;> rfl
@[simp] theorem push_name (x : K) : (b.push x).name = b.name := by simp [name,Cell.add]
theorem push_jobs (x : K) : (b.push x).jobs.Perm (x::b.jobs) := by
  unfold push; split
  · exact List.perm_middle
  · exact List.Perm.refl _

/-- The bit records whether the load ever entered the graduation interval. -/
structure OK : Prop where
  pos : 0 < b.c.s
  safe : 40*b.c.load ≤ 77*b.c.s
  tally : b.c.load = mass b.jobs
  positive : ∀ x ∈ b.jobs, 0 < x
  grad : b.c.normal = true → b.c.s ≤ 8*mass b.pre ∧ 40*mass b.pre ≤ 37*b.c.s
  fresh : b.c.normal = false → b.reg = [] ∧
    (8*b.c.load < b.c.s ∨ ∃ x ∈ b.pre, 4*b.c.s < 5*x)

/-- If a job used a more expensive key, the other bin still rejects it.
    The one-sided regular clause remembers how ties were settled. -/
structure Skipped : Prop where
  pre : ∀ x ∈ b.pre, a.c.key x < Cell.first b.c.s x → a.c.room < x
  reg : ∀ x ∈ b.reg, a.c.key x < 5*b.c.s → a.c.room < x

structure Before : Prop where
  order : b.c.s ≤ a.c.s
  ties : ∀ x ∈ a.reg, b.c.room < x
  left : b.Skipped a
  right : a.Skipped b

variable {b a : Book K} {x : K}

theorem update (ok : b.OK) (pos : 0 < x) (fit : x ≤ b.c.room) : (b.push x).OK := by
  have safe := ok.safe
  have tally := ok.tally
  have p := ok.pos
  unfold Cell.room at fit
  refine ⟨by simpa [Cell.add] using p,by simp only [push_c,Cell.add]; grind,?_,?_,?_,?_⟩
  · rw [mass,tot_perm id (b.push_jobs x)]
    simp only [push_c,Cell.add,tot,id,mass] at *
    grind
  · intro y hy
    rcases List.mem_cons.mp ((b.push_jobs x).mem_iff.mp hy) with e|e
    · exact e.symm ▸ pos
    · exact ok.positive y e
  · by_cases norm : b.c.normal = true
    · simp [push,norm,Cell.add]; exact ok.grad norm
    have h := ok.fresh (by grind)
    simp only [jobs,h.1,List.append_nil,mass] at tally
    simp only [push,ite_eq_right norm,Cell.add,Bool.or_eq_true,decide_eq_true_eq,mass,tot,id]
    grind
  · intro stay
    simp only [push_c,Cell.add,Bool.or_eq_false_iff,decide_eq_false_iff_not] at stay
    have h := ok.fresh stay.1
    simp only [push,stay.1,Bool.false_eq_true,ite_false,Cell.add,h.1,List.mem_cons]
    refine ⟨trivial,?_⟩
    rcases h.2 with low|⟨y,m,high⟩
    · by_cases big : 4*b.c.s < 5*x
      · exact .inr ⟨x,.inl rfl,big⟩
      · grind
    · exact .inr ⟨y,.inr m,high⟩

theorem skip_push (old : b.Skipped a) (pass : a.c.key x < b.c.key x → a.c.room < x) :
    (b.push x).Skipped a := by
  unfold push
  split <;> rename_i hn
  · refine ⟨old.pre,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · simpa only [Cell.key,hn,ite_true,Cell.add] using pass
    · exact old.reg y m
  · refine ⟨?_,old.reg⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · simpa only [Cell.key,ite_eq_right hn,Cell.add] using pass
    · exact old.pre y m

theorem push_skip (old : b.Skipped a) (ok : a.OK) (pos : 0 < x) :
    b.Skipped (a.push x) := by
  have weak : ∀ y, (a.push x).c.key y ≥ a.c.key y := by
    intro y; rw [push_c]; exact a.c.raised ok.pos _ _
  have room : (a.push x).c.room < a.c.room := by simp only [push_c,Cell.room,Cell.add]; grind
  constructor
  · intro y m le
    have := old.pre y m (by have := weak y; grind)
    grind
  · intro y m le
    have := old.reg y m (by have := weak y; grind)
    grind

theorem left_update (old : a.Before b) (ok : a.OK) (pos : 0 < x)
    (pass : b.c.key x < a.c.key x → b.c.room < x) : (a.push x).Before b := by
  refine ⟨by simpa [Cell.add] using old.order,?_,skip_push old.left pass,push_skip old.right ok pos⟩
  intro y m
  have := old.ties _ m
  simp only [Cell.room,push_c,Cell.add] at *; grind

theorem right_update (old : a.Before b) (oka : a.OK) (ok : b.OK) (pos : 0 < x)
    (pass : a.c.key x ≤ b.c.key x → a.c.room < x) : a.Before (b.push x) := by
  refine ⟨by simpa [Cell.add] using old.order,?_,push_skip old.left ok pos,
    skip_push old.right (fun h => pass (by grind))⟩
  unfold push; split
  · rename_i norm
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · apply pass
      have eq : b.c.key y = 5*b.c.s := by simp [Cell.key,norm]
      rw [eq]
      have := (a.c.bounds oka.pos y).2
      have := old.order
      grind
    · exact old.ties _ m
  · exact old.ties

end Book
end Window
