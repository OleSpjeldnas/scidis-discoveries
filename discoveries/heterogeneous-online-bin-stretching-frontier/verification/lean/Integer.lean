import Tree
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace Stretch.Trap
open Lower Lower.Lane
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
variable {a b c x y z p q t u v w A B C U : K} {d e f g h k : K} {past js : List K}


-- Divide every size by 206 to use the same normalized feasibility predicate.
theorem compact_tree :
    Doom (89/206 : K) (292/206) [] (126/206) (292/206) (413/206) := by
  apply tree (d:=86/206) (e:=85/206) (f:=44/206) (g:=42/206) (k:=130/206)
  unfold Data
  grind

theorem compact (P : List K → Lane) :
    ∃ l, Outcome (89/206) (292/206) l ∧
      ∃ i, (413/292)*speeds (89/206) (292/206) i ≤ load P [] l i := by
  obtain ⟨l,ok,bad⟩ := compact_tree P
  refine ⟨l,ok,?_⟩
  rcases bad with r|l|f
  · exact ⟨right,by simp only [speeds]; grind⟩
  · exact ⟨left,by simp only [speeds]; grind⟩
  · exact ⟨fast,by simp only [speeds]; grind⟩

theorem compact_gap (pt : 0 < t) (sq : t*t=2) : t < 413/292 := by
  have := bounds pt sq
  grind

#print axioms compact
#print axioms compact_gap
end Stretch.Trap
