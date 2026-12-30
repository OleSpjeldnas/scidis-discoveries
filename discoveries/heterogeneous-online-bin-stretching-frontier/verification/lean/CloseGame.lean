import Shape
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


inductive Phase where | begin | second | stored | strip | stable

def Guard (s : Sizes K) (x y z : K) := s.a ≤ x ∨ y+z-s.U ≤ 2*x

def Stable (s : Sizes K) (x y z : K) :=
  2*(x+y-s.U) ≤ z ∨ Guard s x y z ∧
    (2*(x+1-s.U) ≤ z ∨ 4*(x+y-s.U) ≤ 3*s.U)

def Regime (s : Sizes K) : Inv K Phase
  | .begin, x, y, z, _ => x=s.A ∧ z=s.C
  | .second, x, y, z, _ => s.a ≤ x ∧ x+y < s.A+1 ∧ z=s.C
  | .stored, x, _, z, l =>
    s.U-s.a < x ∧ x < s.a ∧ z=s.C ∧ ∃ u, s.A-s.a < u ∧ Fits s (u::l)
  | .strip, x, y, z, _ => Strip s x y z
  | .stable, x, y, z, _ => Stable s x y z

def CloseI (s : Sizes K) : Inv K Phase := fun m x y z l =>
  x ≤ s.A ∧ s.U < y ∧ y ≤ z ∧ z ≤ s.C ∧ y ≤ s.B ∧ Regime s m x y z l

-- The stable phase can reorder y and z.
-- Previously y ≤ B, so after subtracting from z the smaller remains ≤ B.
def preserve (y z p : K) : Action Phase :=
  if y ≤ z-p then runZ .stable else ⟨fast,.xzy,.inl .stable⟩

def escape (s : Sizes K) (x z p : K) : Action Phase :=
  if s.U < z-p then ⟨fast,.xyz,.inr .near⟩
  else if x+z-p ≤ s.U then restZ
  else if x ≤ z-p then crossZ else crossXZ

def store (s : Sizes K) (x p : K) : Action Phase :=
  if x-p ≤ s.U-s.a then ⟨right,.xyz,.inr .near⟩ else runX .stored

def recallStep (s : Sizes K) (x y z p : K) : Action Phase :=
  if p ≤ x then store s x p
  else if s.a ≤ z-p then crossZ
  else if x+y-p ≤ s.U then restY
  else if x ≤ y-p then crossY else crossXY

def active (s : Sizes K) (m : Phase) (x y z p : K) : Action Phase :=
  match m with
  | .stored => recallStep s x y z p
  | .begin =>
    if x < p then escape s x z p
    else if s.a ≤ x-p then runX .second else store s x p
  | .second =>
    if x < p then escape s x z p
    else if s.a ≤ x-p then runX .stable
    else if 2*(x-p+y-s.U) ≤ z then runX .stable
    else if z-p ≤ s.U then crossZ else runZ .strip
  | .strip =>
    if x < p then escape s x z p
    else if 2*(x-p+y-s.U) ≤ z then runX .stable
    else if z-p ≤ s.U then crossZ
    else if s.a ≤ x-p ∨ y+z-s.U ≤ 2*(x-p) then runX .stable
    else preserve y z p
  | .stable =>
    if x+y-s.U ≤ p then restY
    else if z-p ≤ s.U ∧ x+y-s.U ≤ z-p then crossZ
    else if x < p then escape s x z p
    else if 2*(x-p+y-s.U) ≤ z then runX .stable
    else preserve y z p

def closeRule (s : Sizes K) : Rule K Phase := fun m x y z p =>
  if 1 ≤ y-p then (if y-p ≤ s.U then crossY else runY m)
  else active s m x y z p

abbrev NextC (s : Sizes K) := AfterMove s (CloseI s)
def Space (s : Sizes K) (x y z : K) :=
  0 ≤ x ∧ x ≤ s.A ∧ s.U < y ∧ y ≤ z ∧ z ≤ s.C ∧ y ≤ s.B

theorem leave (h : Close s) (sp : Space s x y z) (fit : Fits s (p::js))
    (pos : ∀ w ∈ js, 0 < w) (vol : p+mass js ≤ x+y+z-s.U)
    (px : x < p) (cond : Guard s x y z ∨ s.U < z-p) :
    NextC s x y z p js (escape s x z p) := by
  have := s.basic; have := closeFacts h
  have := fit.bound (show p ∈ p::js by simp)
  unfold Space at sp; unfold Guard at cond
  have test (t : K) (tx : x ≤ t) (tz : z-p ≤ t) : tot (large t) js ≤ y := by
    by_cases xa : s.a ≤ x
    · have := fit.blocked (t:=t) (by grind) (by grind) (by grind) (by grind)
      grind
    by_cases ub : s.U < z-p
    · have := Fits.giant (s:=s) (Feasible.tail fit) (t:=t) (by grind)
      grind
    have := hits_one (s:=s) (Feasible.tail fit) (less_two (x:=t) pos (by grind) (by grind))
      (by grind)
    grind
  unfold escape
  split
  · simp [NextC,AfterMove,Live,Case]; grind
  split
  · simp [NextC,AfterMove,Live,Case,restZ]; grind
  split
  · have := test (z-p) (by grind) (by grind)
    simp [NextC,AfterMove,Live,Case,crossZ]; grind
  · have := test x (by grind) (by grind)
    simp [NextC,AfterMove,Live,Case,crossXZ]; grind

theorem direct (h : Close s) (sp : Space s x y z) (fit : Fits s (p::js))
    (pos : ∀ w ∈ js, 0 < w) (vol : p+mass js ≤ x+y+z-s.U)
    (hz : z-p ≤ s.U) (low : x+y-s.U ≤ z-p) :
    NextC s x y z p js crossZ := by
  have := s.basic; have := closeFacts h
  unfold Space at sp
  have := hits_one (s:=s) (Feasible.tail fit)
    (less_two (x:=z-p) pos (by grind) (by grind)) (by grind)
  simp [NextC,AfterMove,Live,Case,crossZ]; grind

theorem reorderStable (h : Close s) (sp : Space s x y z) (pp : 0 < p)
    (gd : Guard s x y z) (hz : s.U < z-p)
    (hn : 4*(x+(if y ≤ z-p then y else z-p)-s.U) ≤ 3*s.U) :
    NextC s x y z p js (preserve y z p) := by
  have := closeFacts h
  unfold Space at sp; unfold Guard at gd
  unfold preserve
  split <;> simp [NextC,AfterMove,Live,CloseI,Regime,Stable,Guard,runZ] <;> grind

theorem xStable (h : Close s) (sp : Space s x y z) (pp : 0 < p)
    (hp : p ≤ x) (good : Stable s (x-p) y z) :
    NextC s x y z p js (runX .stable) := by
  have := closeFacts h
  unfold Space at sp
  simp [NextC,AfterMove,Live,CloseI,Regime,runX]; grind

theorem remember (h : Close s) (sp : Space s x y z) (pp : 0 < p)
    (hp : p ≤ x) (ha : x-p < s.a) (eq : z=s.C)
    (witness : ∃ u, s.A-s.a < u ∧ Fits s (u::js)) :
    NextC s x y z p js (store s x p) := by
  have := closeFacts h; have := s.basic
  unfold Space at sp
  unfold store
  split
  · simp [NextC,AfterMove,Live,Case]; grind
  · simp [NextC,AfterMove,Live,CloseI,Regime,runX]; grind

theorem recollect (h : Close s) (sp : Space s x y z) (pp : 0 < p)
    (fit : Fits s (p::js)) (hi : Regime s .stored x y z (p::js)) :
    NextC s x y z p js (recallStep s x y z p) := by
  have := closeFacts h; have := s.basic
  obtain ⟨lb,ub,eq,u,hu,f⟩ := hi
  unfold recallStep
  split
  · exact remember h sp pp (by grind) (by grind) eq
      ⟨u,hu,Feasible.tail (Feasible.perm f (.swap _ _ _))⟩
  unfold Space at sp
  have := fit.bound (show p ∈ p::js by simp)
  split
  · have small : tot (large (z-p)) js ≤ s.c := by
      by_cases giant : 1 ≤ z-p
      · exact Fits.giant (s:=s) (Feasible.tail fit) giant
      by_cases big : s.a < p
      · have : s.c < s.C := by have hb := h.1; unfold Box at hb; grind
        exact fit.blocked big (by grind) (by grind) (by grind)
      exact bankOne f (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    simp [NextC,AfterMove,Live,Case,crossZ]; grind
  split
  · simp [NextC,AfterMove,Live,Case,restY]; grind
  have test (t : K) (ht : y-p ≤ t) : tot (large t) js ≤ z :=
    bankTwo f (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  split
  · have := test (y-p) (by grind)
    simp [NextC,AfterMove,Live,Case,crossY]; grind
  · have := test x (by grind)
    simp [NextC,AfterMove,Live,Case,crossXY]; grind

end New
end Stretch.Frontier.Extra
