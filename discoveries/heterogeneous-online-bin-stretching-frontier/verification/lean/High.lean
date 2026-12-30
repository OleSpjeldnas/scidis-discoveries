import Debit
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace Stretch.Frontier.Extra
open Lower Lower.Lane
namespace New
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
variable {s : Sizes K} {a b c x y z p q t u v w A B C U : K} {js : List K}

def Wide (s : Sizes K) :=
  Box s ∧ s.B ≤ s.c ∧ 2-s.B ≤ s.C-s.c ∧ 2 ≤ s.C

def High (s : Sizes K) :=
  Wide s ∧ s.U ≤ 2*s.a ∧ 3+s.a+s.c ≤ 4*s.U

theorem wide (bx : Box s) (pb : 0 < b) (sq : b*b=2)
    (eb : s.B=b) (ec : s.C=b*s.c) (big : b ≤ s.c) : Wide s := by
  have := tight pb sq
  have := OrderedRing.mul_le_mul_of_nonneg_left big (show 0 ≤ b-1 by grind)
  exact ⟨bx,by grind,by grind,by grind⟩

theorem high (w : Wide s) (pb : 0 < b) (sq : b*b=2)
    (ea : s.A=b*s.a) (eb : s.B=b) (ec : s.C=b*s.c) (two : s.U ≤ 2*s.a) :
    High s := by
  refine ⟨w,two,?_⟩
  have := w.2.1; have := tight pb sq
  have eu := s.slack
  have eq : (b-1)*(s.a+1+s.c)=s.U := by grind
  have h : 2*(1+b) ≤ (3-b)*(s.a+1+s.c) := by grind
  have m := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ b-1 by grind)
  have h1 := congrArg (· * s.a) sq; have h2 := congrArg (· * s.c) sq
  grind

theorem wideFacts (h : Wide s) :
    1 < s.U ∧ s.U < s.B ∧ s.A < 1 ∧ s.c ≤ 2 ∧ s.a ≤ s.A ∧
    2*s.a ≤ s.B ∧ 1+s.c-s.C ≤ s.B-1 ∧ 2*s.A+2 ≤ 2*s.U+s.B ∧
    2*(s.B-1) > s.a ∧ s.B-1 ≤ s.C-s.c := by
  have := s.basic; have := s.slack
  unfold Wide Box at h
  grind

theorem highFacts (h : High s) :
    2*s.c ≤ 3*s.U ∧ s.B-1 ≤ s.a ∧ s.B+s.C ≤ 3*s.U ∧
    2*s.a+s.B+1 ≤ 3*s.U ∧ 2*s.a+2*s.B+2 ≤ 5*s.U ∧
    s.a+s.B+1-2*s.U ≤ s.C-s.c := by
  have := s.basic; have := s.slack
  unfold High Wide Box at h
  grind

theorem splitFacts (h : High s) (hf : x+u-s.a < v)
    (hu : s.U-1 < u) (small : x+u < s.a+s.B-s.U)
    (px : x < p) (long : 2*(s.U-x) < s.C-p) :
    1+s.c-s.C ≤ p ∧ 1+s.c-s.C ≤ v+u ∧ s.a < p+u ∧ s.a < p+v := by
  have := s.basic; have := s.slack
  unfold High Wide Box at h
  grind

inductive HMode where | fresh | cut | single | double

def HCase (s : Sizes K) : Inv K HMode
  | .fresh, x, y, _, _ => s.a ≤ x ∧ y=s.B
  | .cut, x, y, _, l => s.a ≤ x ∧ x < s.a+s.B-s.U ∧
      ∃ v, x-s.a < v ∧ Fits s (v::l)
  | .single, x, y, _, l => y=s.B ∧ x+ s.B-1 < s.A ∧
      ∃ u, s.B-1 < u ∧ Fits s (u::l)
  | .double, x, y, _, l => ∃ v u, x+u < s.a+s.B-s.U ∧
      x+u-s.a < v ∧ y-1 < u ∧ Fits s (u::v::l)

def HI (s : Sizes K) : Inv K HMode := fun m x y z l =>
  x ≤ s.A ∧ s.U < y ∧ y ≤ s.B ∧ z=s.C ∧ HCase s m x y z l

def halfY {M : Type} : Action M := ⟨fast,.xyz,.inr .half⟩
def halfZ {M : Type} : Action M := ⟨fast,.xzy,.inr .half⟩
def sweepY {M : Type} : Action M := ⟨left,.xyz,.inr .sweep⟩
def bigStep {M : Type} (s : Sizes K) (x y : K) : Action M :=
  if y ≤ 2*(s.U-x) then halfY else crossXZ

def highOpen (s : Sizes K) (m : HMode) (x y p : K) : Action HMode :=
  if 1 ≤ y-p then
    if y-p ≤ s.U then crossY
    else if s.a ≤ x-p then runX m else runY .cut
  else if y < p then bigStep s x y
  else if x < p then crossXY
  else runX (match m with | .fresh => .single | _ => .double)

def highRule (s : Sizes K) : Rule K HMode := fun m x y z p =>
  match m with
  | .single =>
    if p ≤ x then runX .single
    else if y < p then halfY
    else if s.U < y-p then halfZ
    else if 1 ≤ y-p then crossY else sweepY
  | .double =>
    if p ≤ x then runX .double
    else if y < p then halfY
    else if x+y-s.U ≤ p then restY
    else if z-p ≤ 2*(s.U-x) then halfZ else sweepY
  | _ => highOpen s m x y p

section
variable {M : Type} {I : Inv K M}

theorem giantY (fit : Fits s (p::js)) (hx : 0 ≤ x) (hy : 1 ≤ y)
    (gz : z=s.C) (c2 : s.c ≤ 2) (py : y < p) (half : y ≤ 2*(s.U-x)) :
    AfterMove s I x y z p js halfY := by
  have := s.basic; have := fit.bound (show p ∈ p::js by simp)
  have := fit.after_giant (t:=y) (by grind) (by grind) hy
  simp [AfterMove,halfY,Live,Case]; grind

theorem giantZ (fit : Fits s (p::js)) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (cz : s.c ≤ z-p) (half : z-p ≤ 2*(s.U-x)) :
    AfterMove s I x y z p js halfZ := by
  have := s.basic
  have lim : ∀ q ∈ js, q ≤ z-p := by
    intro q mq; have := fit.bound (List.mem_cons_of_mem _ mq); grind
  simp [AfterMove,halfZ,Live,Case]; grind

theorem bigOK (fit : Fits s (p::js)) (hx : s.a ≤ x) (xu : x ≤ s.U) (hy : s.U < y)
    (u1 : 1 ≤ s.U) (gz : z=s.C) (c2 : s.c ≤ 2) (c3 : 2*s.c ≤ 3*s.U) (py : y < p) :
    AfterMove s I x y z p js (bigStep s x y) := by
  have := s.basic; have := fit.bound (show p ∈ p::js by simp)
  unfold bigStep
  split
  · exact giantY fit (by grind) (by grind) gz c2 py (by grind)
  have := fit.remains (t:=x) (by grind) (by grind) hx (by grind)
  simp [AfterMove,crossXZ,Live,Case]; grind

theorem passY (fit : Fits s (p::js)) (hx : 0 ≤ x) (hy : 1 ≤ y-p)
    (gz : z=s.C) (yu : y-p ≤ s.U) :
    AfterMove s I x y z p js crossY := by
  have := s.basic; have := fit.bound (show p ∈ p::js by simp)
  have := Fits.giant (s:=s) (Feasible.tail fit) hy
  simp [AfterMove,crossY,Live,Case]; grind

end

#print axioms high
#print axioms highRule
end New
end Stretch.Frontier.Extra
