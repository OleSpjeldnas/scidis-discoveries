import Regions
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

variable {b : K}

theorem upper_region (pb : 0 < b) (sq : b*b=2)
    (pa : 0 < a) (ha : a ≤ 1) (hc : 1 ≤ c)
    (low : b*a < 1) (high : 2*b-1 ≤ c) : coveredRatios a b c := by
  let U := b*a+b+b*c-(a+1+c)
  have bo := bounds pb sq
  by_cases m : b ≤ U
  · exact Or.inl m
  by_cases f : b*a+1 ≤ U
  · exact Or.inr (.inl f)
  have n := show 0 ≤ b by grind
  have ma := congrArg (fun z => z*a) sq
  have mc := congrArg (fun z => z*c) sq
  have hi := OrderedRing.mul_le_mul_of_nonneg_left high n
  have u := OrderedRing.mul_le_mul_of_nonneg_left (show U ≤ b by grind) n
  have v := OrderedRing.mul_le_mul_of_nonneg_left (show U ≤ b*a+1 by grind) n
  have cmax : b*c ≤ 3 := by dsimp [U] at *; grind
  have w := OrderedRing.mul_le_mul_of_nonneg_left cmax n
  have g := OrderedRing.mul_le_mul_of_nonneg_left (show U ≤ b by grind) (show 0 ≤ 2-b by grind)
  have j := OrderedRing.mul_le_mul_of_nonneg_left (show U ≤ b*a+1 by grind) (show 0 ≤ b-1 by grind)
  have cmax' : 2*c ≤ 3*b := by grind
  have k := OrderedRing.mul_le_mul_of_nonneg_left cmax' (show 0 ≤ 3*b-4 by grind)
  refine Or.inr (.inr (.inr (.inr ⟨?_,?_,?_,?_,.inr ?_,?_,?_⟩)))
  all_goals dsimp [U] at *; grind

theorem extreme (b : K) (pb : 0 < b) (sq : b*b=2)
    (a c : K) (pa : 0 < a) (ha : a ≤ 1) (hc : 1 ≤ c)
    (area : 1 ≤ b*a ∨ 2*b-1 ≤ c) : Solved a b c := by
  apply union_bound b pb sq a c pa ha hc
  by_cases low : b*a < 1
  · exact Or.inr (upper_region pb sq pa ha hc low (by grind))
  · exact Or.inl (by grind)

#check extreme
#print axioms extreme
end Extra
end Frontier
end Stretch
