import Sparse
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Stretch
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
namespace Frontier
open Lower Lower.Lane

namespace Extra

variable {a c x y z p q t u v F B C U : K} {js : List K} {f : Lane → K} {o : Trio}

inductive Mode where
  | cross | rest | half | fill | far | near | small | wait | sweep | thin | hold

structure Pick where
  target : Lane
  order : Trio
  phase : Mode

variable {s : Sizes K} {m : Mode}

/-- x is a small residual, y,z are interchangeable here. -/
def nearStep (U x y p : K) (o : Trio) : Pick :=
  if 1 ≤ y-p then ⟨o.j,if y-p ≤ U then o.xy else o,if y-p ≤ U then .cross else .near⟩
  else if x+(y-p) ≤ U then ⟨o.j,o,.rest⟩
  else if x+p ≤ U then ⟨o.j,o.xy,.cross⟩
  else if x < p then ⟨o.j,if x ≤ y-p then o.xy else o,.cross⟩
  else ⟨o.i,o,.near⟩

def farStep (U x y p : K) (o : Trio) : Pick :=
  if 1 ≤ y-p then ⟨o.j,if y-p ≤ U then o.xy else o,if y-p ≤ U then .cross else .far⟩
  else if p ≤ x then ⟨o.i,o,.fill⟩
  else if p ≤ y then ⟨o.j,o,.cross⟩
  else if 2*(U-x) ≥ y then ⟨o.k,o,.half⟩
  else ⟨o.k,o.yz,.cross⟩

def smallStep (s : Sizes K) (x y z p : K) (o : Trio) : Pick :=
  if p ≤ x then ⟨o.i,o,.small⟩
  else if s.c ≤ z-p then ⟨o.k,o.yz,.half⟩
  else if x+y-p ≤ s.U then ⟨o.j,o,.rest⟩
  else if y-p ≤ s.U then ⟨o.j,o.xy,.cross⟩
  else ⟨o.j,o,.wait⟩

def waitStep (s : Sizes K) (x y p : K) (o : Trio) : Pick :=
  if p ≤ x then ⟨o.i,o,.wait⟩
  else if y < p then ⟨o.k,o.yz,.rest⟩
  else if s.c < s.B-y+s.U-x then ⟨o.j,o,.sweep⟩
  else ⟨o.j,o,.cross⟩

def thinStep (s : Sizes K) (x y z p : K) (o : Trio) : Pick :=
  let D := s.U-x
  if y < p then ⟨o.k,o,.half⟩
  else if y-1 < p then ⟨o.j,o,.sweep⟩
  else if y-p+s.c ≤ 3*D then ⟨o.j,o,.hold⟩
  else if p ≤ x then ⟨o.i,if z ≤ 2*(D+p) then o.yz else o,if z ≤ 2*(D+p) then .half else .thin⟩
  else ⟨o.k,if z-p ≤ 2*D then o.yz else o,if z-p ≤ 2*D then .half else .thin⟩

def holdStep (s : Sizes K) (x y z p : K) (o : Trio) : Pick :=
  if y < p then ⟨o.k,o,.half⟩
  else if y-p ≤ s.U-x then ⟨o.j,o,.rest⟩
  else if 1 ≤ y-p then ⟨o.j,o,.hold⟩
  else ⟨o.k,if z-p ≤ 2*(s.U-x) then o.yz else o,
              if z-p ≤ 2*(s.U-x) then .half else .hold⟩

def choose (s : Sizes K) (f : Lane → K) (o : Trio) (m : Mode) (p : K) : Pick :=
  let x := f o.i
  let y := f o.j
  let z := f o.k
  match m with
  | .rest => ⟨o.k,o,.rest⟩
  | .cross =>
    if x < p then ⟨o.k,o,.cross⟩
    else if p ≤ y then ⟨o.j,o,.cross⟩
    else ⟨o.i,o,.rest⟩
  | .half =>
    if x+z ≤ s.U then ⟨o.j,o.yz,.rest⟩
    else if s.U-x < p then ⟨o.j,o,.rest⟩
    else ⟨o.k,o,.half⟩
  | .fill =>
    if x+y ≤ s.U then ⟨o.k,o,.rest⟩
    else if 1 < p then ⟨o.k,o,.fill⟩
    else ⟨o.j,o,.fill⟩
  | .thin => thinStep s x y z p o
  | .hold => holdStep s x y z p o
  | .small => smallStep s x y z p o
  | .wait => waitStep s x y p o
  | .sweep =>
    if x+y ≤ s.U then ⟨o.k,o,.rest⟩
    else if s.U-x < p then ⟨o.k,o,.sweep⟩
    else ⟨o.j,o,.sweep⟩
  | .far => farStep s.U x y p o
  | .near =>
    if z ≤ y then nearStep s.U x y p o
    else nearStep s.U x z p o.yz

def Far (s : Sizes K) : Prop :=
  s.A ≤ s.U ∧ 1 ≤ s.U ∧ s.c ≤ 1+s.U ∧
  s.A+2 ≤ 2*s.U ∧ (1+s.c ≤ s.C+s.A ∨ 2+s.c ≤ s.C+s.U) ∧
  2*s.c ≤ 3*s.U ∧ s.c ≤ 3

def Case (s : Sizes K) (m : Mode) (x y z : K) (js : List K) : Prop :=
  match m with
  | .rest => x+y ≤ s.U
  | .cross => x ≤ s.U ∧ tot (large x) js ≤ z
  | .half => y ≤ 2*(s.U-x) ∧ ∀ q ∈ js, q ≤ y
  | .fill => x+1 ≤ s.U ∧ tot (large 1) js ≤ z
  | .thin => y = s.B ∧ 1+s.c ≤ s.B-1+s.C ∧ s.a ≤ s.B-1 ∧ s.c ≤ 2 ∧
      s.a ≤ s.U-x ∧ y ≤ 2*(s.U-x) ∧ s.c ≤ z ∧ 2*(s.U-x) < z ∧
      y+s.c ≤ 3*s.U-2*s.a ∧ y+2*s.c ≤ 5*(s.U-x) ∧
      tot (large s.a) js ≤ z+1+s.c-s.C
  | .hold => 1 ≤ y ∧ y ≤ 2*(s.U-x) ∧ y+s.c ≤ 3*(s.U-x) ∧
      s.c ≤ 2 ∧ s.c ≤ z ∧ 2*(s.U-x) < z
  | .small => Sparse s ∧ x ≤ s.A ∧ y = s.B ∧ z = s.C
  | .wait => Sparse s ∧ x ≤ s.A ∧ s.U < y ∧ z = s.C ∧
      s.C-s.c < s.B-y ∧ Fits s ((s.B-y)::js)
  | .sweep => x ≤ s.U ∧ tot (large (s.U-x)) js ≤ z
  | .far => Far s ∧ x = s.A ∧ s.U < y ∧ z = s.C
  | .near => s.c ≤ s.U ∧ s.c ≤ 3 ∧ x < 1 ∧ s.U < y ∧ s.U < z ∧
      2*x+s.a ≤ 2*s.U ∧ (x ≤ s.U-s.a ∨ s.a ≤ x)

def Sound (s : Sizes K) (m : Mode) (f : Lane → K) (o : Trio) (js : List K) : Prop :=
  o.ok ∧ mass js ≤ f o.i + f o.j + f o.k - s.U ∧
  0 ≤ f o.i ∧ 0 ≤ f o.j ∧ 0 ≤ f o.k ∧ Case s m (f o.i) (f o.j) (f o.k) js

def Next (s : Sizes K) (f : Lane → K) (p : K) (js : List K) (k : Pick) : Prop :=
  Sound s k.phase (debit f k.target p) k.order js

theorem far_ok (fit : Fits s (p::js)) (st : Sound s .far f o (p::js)) :
    Next s f p js (farStep s.U (f o.i) (f o.j) p o) := by
  obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,nums,ex,hy,ez⟩ := st
  have := s.basic; have := fit.bound (show p ∈ p::js by simp)
  have fit' : Fits s js := Feasible.tail fit
  change p + mass js ≤ _ at vol
  have ji := Ne.symm ij
  have ki := Ne.symm ik
  have kj := Ne.symm jk
  unfold Far at nums
  unfold farStep
  split
  · rename_i ey
    by_cases drop : f o.j-p ≤ s.U
    · have := fit'.giant ey
      simp only [Next,Sound,Case,drop,ite_true,Trio.ok,Trio.xy,debit,sent,ji,jk,ite_false,noDebit]
      grind
    · simp only [Next,Sound,Case,drop,ite_false,Trio.ok,debit,sent,ji,jk,ite_true,noDebit,Far]
      grind
  split
  · have := fit'.giant (t:=1) (by grind)
    simp only [Next,Sound,Case,Trio.ok,debit,sent,ij,ik,ite_true,ite_false,noDebit]
    grind
  split
  · have := fit.large (t:=f o.i) (by grind) (by grind)
    simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
    grind
  split
  · have := fit.after_giant (t:=f o.j) (by grind) (by grind) (by grind)
    simp only [Next,Sound,Case,Trio.ok,debit,sent,ki,kj,ite_true,ite_false,noDebit]
    grind
  · have lim := fit.remains (t:=f o.i) (by grind) (by grind) (by grind) (by grind)
    simp only [Next,Sound,Case,Trio.ok,Trio.yz,debit,sent,ki,kj,ite_true,ite_false,noDebit]
    grind


theorem near_ok (fit : Fits s (p::js)) (pos : ∀ r ∈ js, 0 < r)
    (st : Sound s .near f o (p::js)) (order : f o.k ≤ f o.j) :
    Next s f p js (nearStep s.U (f o.i) (f o.j) p o) := by
  obtain ⟨⟨ij,ik,jk⟩,vol,px,py,pz,cU,c3,sx,hy,hz,tiny,guarded⟩ := st
  have := s.basic; have := fit.bound (show p ∈ p::js by simp)
  have fit' : Fits s js := Feasible.tail fit
  change p + mass js ≤ _ at vol
  have ji := Ne.symm ij
  unfold nearStep
  split
  · rename_i ey
    by_cases drop : f o.j-p ≤ s.U
    · have := fit'.giant ey
      simp only [Next,Sound,Case,drop,ite_true,Trio.ok,Trio.xy,debit,sent,ji,jk,ite_false,noDebit]
      grind
    · simp only [Next,Sound,Case,drop,ite_false,Trio.ok,debit,sent,ji,jk,ite_true,noDebit]
      grind
  split
  · simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
    grind
  split
  · have num := less_two (x:=f o.j-p) pos (by grind) (by grind)
    have := hits_one fit' num (by grind)
    simp only [Next,Sound,Case,Trio.ok,Trio.xy,debit,sent,ji,jk,ite_true,ite_false,noDebit]
    grind
  split
  · split
    · have := no_second (t:=f o.j-p) fit (by grind) (by grind) (by grind) (by grind) c3
      simp only [Next,Sound,Case,Trio.ok,Trio.xy,debit,sent,ji,jk,ite_true,ite_false,noDebit]
      grind
    · have := no_second (t:=f o.i) fit (by grind) (by grind) (by grind) (by grind) c3
      simp only [Next,Sound,Case,Trio.ok,debit,sent,ji,jk,ite_true,ite_false,noDebit]
      grind
  · simp only [Next,Sound,Case,Trio.ok,debit,sent,ij,ik,ite_true,ite_false,noDebit]
    grind

end Extra
end Frontier
end Stretch
