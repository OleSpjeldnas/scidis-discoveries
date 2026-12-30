import Range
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

theorem low_sum (b : K) (pb : 0 < b) (sq : b*b=2)
    (a c : K) (pa : 0 < a) (ha : a ≤ 1) (hc : 1 ≤ c)
    (low : a+c ≤ b) : Solved a b c := by
  have bo := bounds pb sq
  have n := show 0 ≤ b by grind
  have t := OrderedRing.mul_le_mul_of_nonneg_left low n
  have ba := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ b by grind) (show 0 ≤ a by grind)
  have bc := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ b by grind) (show 0 ≤ c by grind)
  have bc' := OrderedRing.mul_le_mul_of_nonneg_left hc n
  have b' : 7 ≤ 5*b := by
    apply Classical.byContradiction; intro q
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 5*b ≤ 7 by grind) n
    grind
  have m := OrderedRing.mul_le_mul_of_nonneg_left low (show 0 ≤ 2-b by grind)
  have r := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ b-1 by grind)
  have g := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*b-5 by grind)
  let s : Sizes K := ⟨a,c,b*a,b,b*c,b*a+b+b*c-(a+1+c),by grind,by grind⟩
  have good : Sparse s := by
    simp only [Sparse,s]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> grind
  refine ⟨observe s (start s) initial .small,?_⟩
  intro l pos fit i
  have fs : Fits s l := fit
  have := fs.work
  have ready : Sound s .small (start s) initial l := by
    simp only [Sound,Case,Trio.ok,start,initial]
    have := s.basic; have := s.slack; grind
  have h := within (history:=[]) (A:=observe s (start s) initial .small) fs pos ready (fun _ _ => rfl) i
  cases i <;> simp only [speeds,start,s] at h ⊢ <;> grind

theorem frontier (b : K) (pb : 0 < b) (sq : b*b=2)
    (a c : K) (pa : 0 < a) (ha : a ≤ 1) (hc : 1 ≤ c)
    (area : 1 ≤ b*a ∨ 2*b-1 ≤ c ∨ a+c ≤ b ∨ coveredRatios a b c) : Solved a b c := by
  rcases area with h|h|h|h
  · exact wide_cone b pb sq a c h ha hc
  · exact extreme b pb sq a c pa ha hc (.inr h)
  · exact low_sum b pb sq a c pa ha hc h
  · exact union_bound b pb sq a c pa ha hc (.inr h)

#check frontier
#print axioms observe
#print axioms low_sum
#print axioms frontier
end Extra
end Frontier
end Stretch
