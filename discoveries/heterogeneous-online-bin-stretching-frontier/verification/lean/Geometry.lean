import Three
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Stretch
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
namespace Frontier
open Lower Lower.Lane


/- A numerical description of the region where the ordinary crossing
   construction fails its total-work condition. -/
structure Region (K : Type) [Field K] [LE K] [LT K] where
  a : K
  c : K
  A : K
  B : K
  C : K
  U : K
  basic : 0 < a ∧ a ≤ 1 ∧ 1 ≤ c ∧ c ≤ U ∧ U < A ∧ A ≤ B ∧ B ≤ C ∧ B < (1415/1000)
  slack : A+B+C-U = a+1+c
  sum : a+1+c ≤ (2415/1000)*U
  floor : (117/100) ≤ U ∧ 6*U-6 ≥ c
  tiny : 1+c ≤ a+U
  prior : 2*c ≤ U+2*(C-1) ∧ 2 ≤ U+2*(B-1) ∧ 2*c ≤ U+4*(B-1)

variable {a b c : K}

theorem mk_region (pb : 0 < b) (sq : b*b = 2)
    (pa : 0 < a) (ha : a ≤ 1) (hc : 1 ≤ c) (hard : b+b*c < a+1+c) :
    ∃ d : Region K, d.a = a ∧ d.c = c ∧ d.A = b*a ∧ d.B = b ∧ d.C = b*c := by
  have hi : b ≤ 14143/10000 := by
    apply Classical.byContradiction; intro neg
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 14143/10000 ≤ b by grind)
      (show 0 ≤ b by grind)
    grind
  have lo : 1414/1000 ≤ b := by
    apply Classical.byContradiction; intro neg
    have := OrderedRing.mul_le_mul_of_nonneg_left (show b ≤ 1414/1000 by grind)
      (show 0 ≤ b by grind)
    grind
  let U := b*a+b+b*c-(a+1+c)
  have exactSum : b*U+U = a+1+c := by
    have ma := congrArg (fun z => z*a) sq
    have mc := congrArg (fun z => z*c) sq
    dsimp [U] at *
    grind
  have ba := OrderedRing.mul_le_mul_of_nonneg_left ha (show 0 ≤ b by grind)
  have bc := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ b by grind)
  have t1 := OrderedRing.mul_le_mul_of_nonneg_left (show b+b*c ≤ a+1+c by grind) (show 0 ≤ b by grind)
  have t2 := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ b-1 by grind)
  have t3 := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ 14143/10000-b by grind)
  have t4 := congrArg (fun z => z*c) sq
  have tiny : 1+c ≤ a+U := by dsimp [U] at *; grind
  have leC : c ≤ U := by grind
  have t5 := OrderedRing.mul_le_mul_of_nonneg_left hi (show 0 ≤ U by grind)
  have t6 := OrderedRing.mul_le_mul_of_nonneg_left (show b+b*c ≤ a+1+c by grind) (show 0 ≤ b-1 by grind)
  refine ⟨⟨a,c,b*a,b,b*c,U,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,rfl⟩ <;>
    dsimp [U] at * <;> grind

end Frontier
end Stretch
