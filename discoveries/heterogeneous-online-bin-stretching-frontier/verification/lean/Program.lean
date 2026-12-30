import Windows
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Stretch
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
namespace Frontier
open Lower Lower.Lane

variable {d : Region K} {js : List K} {x y z p q t u v s h : K}


-- In a fresh phase all three residuals exceed U. The tag records
-- whether one or both of the other two lanes have witnessed a jump.
inductive Mark where
  | none | second | third | two
  deriving DecidableEq

inductive Phase where
  | initial (mark : Mark)
  | watch (memo : Bool)
  | cross
  | rest

structure Trio where
  i : Lane
  j : Lane
  k : Lane

structure Move where
  target : Lane
  order : Trio
  phase : Phase

def Trio.ok (o : Trio) : Prop := o.i ≠ o.j ∧ o.i ≠ o.k ∧ o.j ≠ o.k

def Trio.xy (o : Trio) : Trio := ⟨o.j,o.i,o.k⟩
def Trio.xz (o : Trio) : Trio := ⟨o.k,o.j,o.i⟩
def Trio.yz (o : Trio) : Trio := ⟨o.i,o.k,o.j⟩

def beginStep (d : Region K) (x y z p : K) (o : Trio) (m : Mark) : Move :=
  if 1 ≤ x-p then
    ⟨o.i,o,if x-p ≤ d.U then .cross else .initial m⟩
  else if 1 ≤ y-p then
    if y-p ≤ d.U then ⟨o.j,o.xy,.cross⟩
    else ⟨o.j,o,.initial (if m = .none then .second else .two)⟩
  else if 1 ≤ z-p then
    if z-p ≤ d.U then ⟨o.k,o.xz,.cross⟩
    else ⟨o.k,o,.initial (if m = .none then .third else .two)⟩
  else ⟨o.i,o,.watch (decide (m = .two))⟩

def watchStep (d : Region K) (x y p : K) (o : Trio) (memo : Bool) : Move :=
  if 1 ≤ y-p then
    if y-p ≤ d.U then ⟨o.j,o.xy,.cross⟩
    else ⟨o.j,o,.watch memo⟩
  else if x+(y-p) ≤ d.U then ⟨o.j,o,.rest⟩
  else if x+p ≤ d.U then ⟨o.j,o.xy,.cross⟩
  else if x < p then ⟨o.j,if x ≤ y-p then o.xy else o,.cross⟩
  else if memo = true ∧ d.a < x ∧ x-p ≤ 3*d.U-2-d.a then ⟨o.j,o,.cross⟩
  else ⟨o.i,o,.watch false⟩

def route (d : Region K) (f : Lane → K) (o : Trio) (phase : Phase) (p : K) : Move :=
  let x := f o.i
  let y := f o.j
  let z := f o.k
  match phase with
  | .initial m => beginStep d x y z p o m
  | .watch memo =>
    if z ≤ y then watchStep d x y p o memo
    else watchStep d x z p o.yz memo
  | .cross =>
    if x < p then ⟨o.k,o,.cross⟩
    else if p ≤ y then ⟨o.j,o,.cross⟩
    else ⟨o.i,o,.rest⟩
  | .rest => ⟨o.k,o,.rest⟩

def debit (f : Lane → K) (l : Lane) (p : K) : Lane → K := fun i => f i - sent l p i

def Memory (d : Region K) (m : Mark) (y z : K) (js : List K) : Prop :=
  match m with
  | .none => y = d.B ∧ z = d.C
  | .second => z = d.C ∧ ∃ u, d.U-1 < u ∧ possible d (u::js)
  | .third => y = d.B ∧ ∃ u, d.B-1 < u ∧ possible d (u::js)
  | .two => ∃ u v, d.U-1 < u ∧ d.U-1 < v ∧ possible d (u::v::js)

def Good (d : Region K) (phase : Phase) (x y z : K) (js : List K) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
    match phase with
    | .initial m => d.U < x ∧ d.U < y ∧ d.U < z ∧ Memory d m y z js
    | .watch memo => x < 1 ∧ d.U < y ∧ d.U < z ∧ Window d memo x js
    | .cross => x ≤ d.U ∧ tot (large x) js ≤ z
    | .rest => x+y ≤ d.U

def Ready (d : Region K) (f : Lane → K) (o : Trio) (phase : Phase) (js : List K) : Prop :=
  o.ok ∧ mass js ≤ f o.i + f o.j + f o.k - d.U ∧ Good d phase (f o.i) (f o.j) (f o.k) js

def After (d : Region K) (f : Lane → K) (p : K) (js : List K) (m : Move) : Prop :=
  Ready d (debit f m.target p) m.order m.phase js

theorem cross_ok (fit : possible d js) (hx : 1 ≤ x) (low : x ≤ d.U) (hy : 0 ≤ y)
    (hz : d.U < z) : Good d .cross x y z js := by
  have b := forced_volume fit x
  have := d.basic
  simp only [Good,tot,large] at *
  grind

theorem cross_one (fit : possible d js) (hx : 0 ≤ x) (low : x ≤ d.U) (hy : 0 ≤ y)
    (hz : d.U < z) (few : hits x js < 2) : Good d .cross x y z js := by
  have := hits_one fit few hx; have := d.basic
  simp only [Good]; grind

variable {o : Trio} {f : Lane → K} {m : Mark}

theorem Memory.skip (mem : Memory d m y z (p::js)) : Memory d m y z js := by
  cases m with
  | none => exact mem
  | second =>
    obtain ⟨e,u,h,fit⟩ := mem
    exact ⟨e,u,h,possible.skip (l:=[u]) fit⟩
  | third =>
    obtain ⟨e,u,h,fit⟩ := mem
    exact ⟨e,u,h,possible.skip (l:=[u]) fit⟩
  | two =>
    obtain ⟨u,v,h,k,fit⟩ := mem
    exact ⟨u,v,h,k,possible.skip (l:=[u,v]) fit⟩

theorem Memory.add (mem : Memory d m y z (p::js)) (some : m ≠ .none)
    (hp : d.U-1 < p) (y' z' : K) : Memory d .two y' z' js := by
  cases m with
  | none => contradiction
  | second =>
    obtain ⟨_,u,h,fit⟩ := mem
    exact ⟨u,p,h,hp,fit⟩
  | third =>
    obtain ⟨_,u,h,fit⟩ := mem
    have := d.basic; exact ⟨u,p,by grind,hp,fit⟩
  | two =>
    obtain ⟨u,v,h,k,fit⟩ := mem
    exact ⟨v,p,k,hp,Feasible.tail fit⟩

theorem Memory.window (fit : possible d (p::js)) (mem : Memory d m y z (p::js))
    (hi : d.U < x) (lx : x-p < 1) (ly : y-p < 1) (lz : z-p < 1) :
    Window d (decide (m = .two)) (x-p) js := by
  have := d.basic; have := d.prior
  cases m with
  | none =>
    change Light d (x-p) js
    have mm : y = d.B ∧ z = d.C := mem
    exact .inl (single (by grind) (by grind) (by grind) fit)
  | second =>
    change Light d (x-p) js
    obtain ⟨e,_⟩ := mem
    exact .inl (single (by grind) (by grind) (by grind) fit)
  | third =>
    change Light d (x-p) js
    obtain ⟨e,u,h,past⟩ := mem
    exact .inl (double h (by grind) past)
  | two =>
    obtain ⟨u,v,h,k,past⟩ := mem
    exact ⟨p,u,v,by grind,h,k,Feasible.perm past (List.perm_middle (l₁:=[u,v]) (a:=p))⟩

#print axioms route
end Frontier
end Stretch
