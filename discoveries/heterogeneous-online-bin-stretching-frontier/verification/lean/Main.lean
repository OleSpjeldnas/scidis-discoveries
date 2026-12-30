import Padding
import CloseProof
import HighProof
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


def largerRegion (a b c : K) :=
  let U := b*a+b+b*c-(a+1+c)
  1 ≤ b*a ∨ 5*a+3*b ≤ 5 ∨ 2*b-1 ≤ c ∨ a+c ≤ b ∨ coveredRatios a b c ∨
  c ≤ U ∨ (b ≤ c ∧ U ≤ 2*a)

theorem extended (pb : 0 < b) (sq : b*b=2)
    (pa : 0 < a) (ha : a ≤ 1) (hc : 1 ≤ c)
    (area : largerRegion a b c) : Solved a b c := by
  by_cases old : 1 ≤ b*a ∨ 5*a+3*b ≤ 5 ∨ 2*b-1 ≤ c ∨ a+c ≤ b ∨ coveredRatios a b c
  · exact total_region b pb sq a c pa ha hc old
  have := tight pb sq
  have ba := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ b by grind) (show 0 ≤ a by grind)
  have bc := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ b by grind) (show 0 ≤ c by grind)
  have bc' := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ b by grind)
  have slack := OrderedRing.mul_lt_mul_of_pos_left (show b < a+c by grind)
    (show 0 < b-1 by grind)
  let s : Sizes K := ⟨a,c,b*a,b,b*c,b*a+b+b*c-(a+1+c),by grind,by grind⟩
  have out : ¬ coveredRatios a b c := by grind
  have bx : Box s := by
    apply box b pb sq rfl rfl rfl <;> simp only [s,coveredRatios] at * <;> grind
  by_cases ck : c ≤ s.U
  · have close : Close s := by
      refine ⟨bx,ck,?_⟩
      simp only [s,coveredRatios] at *; grind
    exact closeSolved close rfl rfl rfl
  have wh : b ≤ c ∧ s.U ≤ 2*a := by
    simp only [largerRegion,s] at *; grind
  have w := wide bx pb sq rfl rfl wh.1
  exact highSolved (high w pb sq rfl rfl rfl wh.2) rfl rfl rfl

theorem equal_big (pb : 0 < b) (sq : b*b=2) (pa : 0 < a) (ha : a ≤ 1) :
    Solved a b 1 := by
  apply extended pb sq pa ha (by grind)
  have := tight pb sq
  by_cases h : a+1 ≤ b
  · unfold largerRegion; grind
  have := OrderedRing.mul_lt_mul_of_pos_left (show b < a+1 by grind)
    (show 0 < b-1 by grind)
  unfold largerRegion; grind

theorem old_gap_closed (pb : 0 < b) (sq : b*b=2) : Solved (2/3) b 1 :=
  equal_big pb sq (by grind) (by grind)

#print axioms extended
#print axioms equal_big
#print axioms old_gap_closed
end New
end Stretch.Frontier.Extra

namespace Stretch.Trap
open Lower Lower.Lane Frontier.Extra
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
variable {b t : K}

theorem impossible (hb : Range b) (lt : t < b) : ¬ Solved (small b) t b := by
  rintro ⟨P,ok⟩
  obtain ⟨sa,_,bc,_⟩ := geometry hb
  obtain ⟨l,⟨_,pos,fit⟩,i,over⟩ := three hb P
  have safe := ok l (fun w m => by have := pos w m; grind) fit i
  have : 0 < speeds (small b) b i := by cases i <;> simp only [speeds] <;> grind
  have less := OrderedRing.mul_lt_mul_of_pos_left lt this
  grind

theorem counterexample (pt : 0 < t) (sq : t*t=2) :
    ∃ a c : K, 0 < a ∧ a ≤ 1 ∧ 1 ≤ c ∧ ¬ Solved a t c := by
  obtain ⟨sa,ua,lb,_⟩ := geometry (rationalOK (K:=K))
  exact ⟨_,_,sa,ua,lb,impossible rationalOK (sqrt_gap pt sq rationalOK)⟩

theorem refutation (pt : 0 < t) (sq : t*t=2) :
    ¬ (∀ (a c : K), 0 < a → a ≤ 1 → 1 ≤ c → Solved a t c) := by
  obtain ⟨a,c,pa,ha,hc,no⟩ := counterexample pt sq
  intro all
  exact no (all a c pa ha hc)

#print axioms impossible
#print axioms counterexample
#print axioms refutation
end Stretch.Trap
