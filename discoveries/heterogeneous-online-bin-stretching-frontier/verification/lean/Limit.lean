import Price
open Lean.Grind Std
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Window
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]

/- Limits of this particular local argument, independent of the upper bound.
   The variable a generalizes 4/5, g generalizes 1/8 and R generalizes 77/40.
   The price on (t,t/a] must pay just t for this certificate. -/
namespace Limit

def plate (a t x : K) : K := if x ≤ t then 0 else if a*x ≤ t then t else x

/-- Even the strict comparison z < residual (without a quantitative
    margin) fails at a deficit with one regular job. The conclusion is
    precisely a local configuration, not an adversarial job sequence. -/
theorem obstruction {a g R : K} (ha : 1 ≤ 2*a) (hg : 0 < g)
    (window : g+a ≤ R-1) (lt : R < 2)
    (below : (2*R-1)*(2*R-1) < 8) :
    ∃ t z : K, 0 < t ∧ t < g ∧ g ≤ a ∧ g ≤ R-1 ∧ t < z ∧
      t < a ∧ g+z ≤ R ∧ R-(g+z) < 1 ∧
      plate a t g + plate a t z < plate a t 1 ∧ R-(g+z) = z := by
  have small : a < 1 := by grind
  have pos : 0 < a := by grind
  have upper : a*g < g := by
    have := OrderedRing.mul_lt_mul_of_pos_right small hg
    grind
  have ht : 0 < a*g := OrderedRing.mul_pos pos hg
  have sq : 0 ≤ (2*g-2*a+1)*(2*g-2*a+1) := by
    let y := 2*g-2*a+1
    by_cases h : 0 ≤ y
    · exact OrderedRing.mul_nonneg h h
    · have n : 0 ≤ -y := by grind
      have := OrderedRing.mul_nonneg n n
      unfold y at *
      grind
  have m : (2*g+2*a-1)*(2*g+2*a-1) ≤ (2*R-3)*(2*R-3) := by
    have u : 2*g+2*a-1 ≤ 2*R-3 := by grind
    have m1 := OrderedRing.mul_le_mul_of_nonneg_left u (show 0 ≤ 2*g+2*a-1 by grind)
    have m2 := OrderedRing.mul_le_mul_of_nonneg_right u (show 0 ≤ 2*R-3 by grind)
    exact Std.le_trans m1 m2
  have loss : 2*a*g-g < 2-R := by grind
  let z := (R-g)/2
  have hz : 2*z = R-g := by unfold z; grind
  have cz : plate a (a*g) z ≤ z := by unfold plate; grind
  have cg : plate a (a*g) g = a*g := by unfold plate; grind
  have c1 : plate a (a*g) 1 = 1 := by unfold plate; grind
  exact ⟨a*g,z,by grind⟩

#print axioms obstruction

end Limit
end Window
