import High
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

theorem missX {M : Type} {I : Inv K M} (fit : Fits s (p::js))
    (xa : s.a ≤ x) (xu : x ≤ s.U) (gz : z=s.C)
    (py : p ≤ y) (xp : x < p) (ep : 1+s.c-s.C ≤ p) :
    AfterMove s I x y z p js crossXY := by
  have := s.basic; have := fit.large (by grind) xa
  simp [AfterMove,Live,Case,crossXY]; grind

theorem highCorrect (h : High s) : Correct s (HI s) (highRule s) := by
  intro m x y z p js hx hy hz fit pp pos vol hi
  have := wideFacts h.1; have := highFacts h
  obtain ⟨ax,uy,yb,gz,hi⟩ := hi
  cases m with
  | single =>
    obtain ⟨r,sm,u,hu,fu⟩ := hi
    simp only [highRule]
    split
    · have fl : Fits s (u::js) := Feasible.tail (Feasible.perm fu (.swap _ _ _))
      simp only [AfterMove,Live,HI,HCase,runX]; simp
      grind
    split
    · exact giantY fit hx (by grind) gz (by grind) (by grind) (by grind)
    split
    · exact giantZ fit hx hy (by grind) (by grind)
    split
    · exact passY fit hx (by grind) gz (by grind)
    have hh : Fits s (p::u::js) := Feasible.perm fu (.swap _ _ _)
    have := pairCredit hh (t:=s.U-x) (by grind) (by grind) (by grind) (by grind)
    simp [AfterMove,Live,Case,sweepY]; grind
  | double =>
    obtain ⟨v,u,sm,hv,hu,fu⟩ := hi
    have hh : Fits s (p::u::v::js) :=
      Feasible.perm fu ((List.Perm.cons u (.swap _ _ _)).trans (.swap _ _ _))
    simp only [highRule]
    split
    · have fl : Fits s (u::v::js) := Feasible.tail hh
      simp [AfterMove,Live,HI,HCase,runX]
      grind
    split
    · exact giantY fit hx (by grind) gz (by grind) (by grind) (by grind)
    split
    · simp [AfterMove,Live,Case,restY]; grind
    split
    · exact giantZ fit hx hy (by grind) (by grind)
    obtain ⟨hp,huv,hpu,hpv⟩ := splitFacts (p:=p) h hv (by grind) sm (by grind) (by grind)
    have := splitCredit hh (t:=s.U-x) (by grind) (by grind) hp (by grind) hpu hpv
    simp [AfterMove,Live,Case,sweepY]; grind
  | fresh =>
    obtain ⟨xa,r⟩ := hi
    simp only [highRule,highOpen]
    split
    · split
      · exact passY fit hx (by grind) gz (by grind)
      split
      · simp [AfterMove,Live,HI,HCase,runX]; grind
      simp [AfterMove,Live,HI,HCase,runY]; grind
    split
    · exact bigOK fit xa (by grind) uy (by grind) gz (by grind) (by grind) (by grind)
    split
    · exact missX fit xa (by grind) gz (by grind) (by grind) (by grind)
    simp [AfterMove,Live,HI,HCase,runX]; grind
  | cut =>
    obtain ⟨xa,sm,v,hv,fv⟩ := hi
    simp only [highRule,highOpen]
    split
    · split
      · exact passY fit hx (by grind) gz (by grind)
      split
      · have fl : Fits s (v::js) := Feasible.tail (Feasible.perm fv (.swap _ _ _))
        simp [AfterMove,Live,HI,HCase,runX]; grind
      simp [AfterMove,Live,HI,HCase,runY]; grind
    split
    · exact bigOK fit xa (by grind) uy (by grind) gz (by grind) (by grind) (by grind)
    split
    · exact missX fit xa (by grind) gz (by grind) (by grind) (by grind)
    have hh : Fits s (p::v::js) := Feasible.perm fv (.swap _ _ _)
    simp [AfterMove,Live,HI,HCase,runX]; grind

theorem highSolved (h : High s) (ea : s.A=b*s.a) (eb : s.B=b) (ec : s.C=b*s.c) :
    Solved s.a b s.c := by
  apply solved (n:=.fresh) (highCorrect h) _ ea eb ec
  intro l _
  have := wideFacts h.1
  simp only [HI,HCase]; grind

#print axioms highSolved
end New
end Stretch.Frontier.Extra
