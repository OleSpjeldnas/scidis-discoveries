import CloseGame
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

theorem shrink (h : Close s) (m : Phase) (sp : Space s x y z) (pp : 0 < p)
    (hi : Regime s m x y z (p::js)) (hy : s.U < y-p) :
    NextC s x y z p js (runY m) := by
  have := closeFacts h
  unfold Space at sp
  have inv : Regime s m x (y-p) z js := by
    cases m with
    | stored =>
      obtain ⟨lb,ub,eq,u,hu,f⟩ := hi
      exact ⟨lb,ub,eq,u,hu,Feasible.tail (Feasible.perm f (.swap _ _ _))⟩
    | strip =>
      obtain ⟨ha,_,_,g,v,hg⟩ := hi
      exact ⟨ha,by grind,by grind,g,v,by grind⟩
    | stable => simp only [Regime,Stable,Guard] at *; grind
    | _ => simp only [Regime] at *; grind
  simp [NextC,AfterMove,Live,CloseI,runY]; grind

theorem closeCorrect (h : Close s) : Correct s (CloseI s) (closeRule s) := by
  intro m x y z p js hx _ _ fit pp pos vol hi
  have := closeFacts h; have := s.basic
  have lp := fit.bound (show p ∈ p::js by simp)
  obtain ⟨ax,uy,yz,zc,yb,hi⟩ := hi
  have sp : Space s x y z := ⟨hx,ax,uy,yz,zc,yb⟩
  change NextC s x y z p js _
  unfold closeRule
  split
  · split
    · have := Fits.giant (s:=s) (Feasible.tail fit) (t:=y-p) (by grind)
      simp [NextC,AfterMove,Live,Case,crossY]; grind
    exact shrink h m sp pp hi (by grind)
  have esc := leave h sp fit pos vol
  have toX := xStable (js:=js) h sp pp
  have safe := direct h sp fit pos vol
  cases m with
  | stored => exact recollect h sp pp fit hi
  | begin =>
    obtain ⟨ex,ez⟩ := hi
    simp only [active]
    split
    · exact esc (by grind) (.inl (.inl (by grind)))
    split
    · simp [NextC,AfterMove,Live,CloseI,Regime,runX]; grind
    exact remember h sp pp (by grind) (by grind) ez ⟨p,by grind,fit⟩
  | second =>
    obtain ⟨xa,xy,ez⟩ := hi
    simp only [active]
    split
    · exact esc (by grind) (.inl (.inl xa))
    split
    · exact toX (by grind) (.inr ⟨.inl (by grind),.inl (by grind)⟩)
    split
    · exact toX (by grind) (.inl (by grind))
    have st : Strip s x y (z-p) := ⟨xa,xy,yb,p,y,by grind⟩
    have := stripFacts h st uy
    split
    · have := Fits.giant (s:=s) (Feasible.tail fit) (t:=z-p) (by grind)
      simp [NextC,AfterMove,Live,Case,crossZ]; grind
    simp [NextC,AfterMove,Live,CloseI,Regime,runZ]; grind
  | strip =>
    change Strip s x y z at hi
    have xa := hi.1
    have := stripFacts h hi uy
    simp only [active]
    split
    · exact esc (by grind) (.inl (.inl xa))
    split
    · exact toX (by grind) (.inl (by grind))
    split
    · exact safe (by grind) (by grind)
    split
    · exact toX (by grind) (.inr ⟨by assumption,.inr (stripLow h hi uy (by grind) (by grind))⟩)
    exact reorderStable h sp pp (.inl xa) (by grind)
      (stripLast h hi uy (by grind) (by grind) (by grind) (by grind) (by grind))
  | stable =>
    simp only [Regime,Stable,Guard] at hi
    simp only [active]
    split
    · simp [NextC,AfterMove,Live,Case,restY]; grind
    split
    · exact safe (by grind) (by grind)
    split
    · apply esc (by grind)
      unfold Guard; grind
    split
    · exact toX (by grind) (.inl (by grind))
    exact reorderStable h sp pp (by unfold Guard; grind) (by grind) (by split <;> grind)

theorem closeSolved (h : Close s) (ea : s.A=b*s.a) (eb : s.B=b) (ec : s.C=b*s.c) :
    Solved s.a b s.c := by
  apply solved (n:=.begin) (closeCorrect h) _ ea eb ec
  intro l _
  have := h.1; have := s.basic
  simp only [Box,CloseI,Regime] at *; grind

#print axioms closeRule
#print axioms closeSolved
end New
end Stretch.Frontier.Extra
