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


-- On the real numbers the right endpoint is the root of
-- 6 b^3 + 8 b^2 - 17 b - 9 = 0 in [1.415, 1.416].
def Range (b : K) :=
  1415 ≤ 1000*b ∧ 1000*b ≤ 1416 ∧ 6*b*b*b+8*b*b ≤ 17*b+9

def small (b : K) := 4*(b-1)-3*(1+b-b*b)

def rationalBound : K := 14159184612549/10000000000000

theorem rationalOK : Range (rationalBound : K) := by
  unfold rationalBound Range
  grind

theorem geometry (hb : Range b) :
    0 < small b ∧ small b ≤ 1 ∧ 1 ≤ b ∧
    ∃ d e f g h k, Data (small b) b (b*b) d e f g h k ∧ b*small b ≤ h := by
  unfold Range at hb
  have p := OrderedRing.mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ b-1 by grind)
  have q := OrderedRing.mul_le_mul_of_nonneg_left hb.2.1 (show 0 ≤ b-1 by grind)
  have ee : 410 ≤ 1000*(1+b-b*b) ∧ 1000*(1+b-b*b) ≤ 413 := by grind
  let d := b-1
  let e := 1+b-b*b
  let f := (3*d-2*e)/2
  let g := (2*e-d)/2
  refine ⟨?_,?_,?_,d,e,f,g,3*g,d+f,?_,?_⟩ <;>
    (try simp only [Data,d,e,f,g,small]) <;> grind

theorem three (hb : Range b) (P : List K → Lane) :
    ∃ l, Outcome (small b) b l ∧ ∃ i, b*speeds (small b) b i ≤ load P [] l i := by
  obtain ⟨_,_,_,d,e,f,g,h,k,w,ha⟩ := geometry hb
  obtain ⟨l,ok,bad⟩ := tree w P
  refine ⟨l,ok,?_⟩
  rcases bad with r|l|f
  · exact ⟨right,Std.le_trans ha r⟩
  · exact ⟨left,by simp only [speeds]; grind⟩
  · exact ⟨fast,f⟩

theorem rational_three (P : List K → Lane) :
    ∃ l, Outcome (small rationalBound) rationalBound l ∧
      ∃ i, rationalBound*speeds (small rationalBound) rationalBound i ≤ load P [] l i :=
  three rationalOK P

theorem sqrt_gap (pb : 0 < t) (sq : t*t=2) (hb : Range b) : t < b := by
  unfold Range at hb
  have := bounds pb sq
  grind

#print axioms geometry
#print axioms rationalOK
#print axioms three
#print axioms rational_three
end Stretch.Trap
