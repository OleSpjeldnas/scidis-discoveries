import Charge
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

def Box (s : Sizes K) :=
  s.A < 1 ∧ 1 < s.U ∧ s.U < s.B ∧ s.c < 2*s.B-1 ∧
  2*s.a ≤ s.B ∧ 1+2*s.a ≤ s.A+s.B ∧ s.B-1 ≤ s.C-s.c ∧
  14142 ≤ 10000*s.B ∧ 10000*s.B ≤ 14143 ∧
  14142*s.a ≤ 10000*s.A ∧ 10000*s.A ≤ 14143*s.a ∧
  14142*s.c ≤ 10000*s.C ∧ 10000*s.C ≤ 14143*s.c

theorem tight (pb : 0 < b) (sq : b*b=2) : 14142 ≤ 10000*b ∧ 10000*b ≤ 14143 := by
  constructor
  · apply Classical.byContradiction; intro neg
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 10000*b ≤ 14142 by grind)
      (show 0 ≤ b by grind)
    grind
  · apply Classical.byContradiction; intro neg
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 14143 ≤ 10000*b by grind)
      (show 0 ≤ b by grind)
    grind

theorem box (b : K) (pb : 0 < b) (sq : b*b=2)
    (ea : s.A = b*s.a) (eb : s.B=b) (ec : s.C=b*s.c)
    (ha : s.A < 1) (lo : 1 < s.U) (hi : s.U < s.B) (hc : s.c < 2*b-1) :
    Box s := by
  obtain ⟨mn,mx⟩ := tight pb sq
  have := s.basic
  have mm := OrderedRing.mul_le_mul_of_nonneg_left (show b*s.a ≤ 1 by grind) (show 0 ≤ b by grind)
  have ma := congrArg (· * s.a) sq
  have small : 2*s.a ≤ b := by grind
  have diff := OrderedRing.mul_le_mul_of_nonneg_left small (show 0 ≤ 2-b by grind)
  have dlo := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ s.c by grind) (show 0 ≤ b-1 by grind)
  have la := OrderedRing.mul_le_mul_of_nonneg_left mn (show 0 ≤ s.a by grind)
  have ua := OrderedRing.mul_le_mul_of_nonneg_left mx (show 0 ≤ s.a by grind)
  have lc := OrderedRing.mul_le_mul_of_nonneg_left mn (show 0 ≤ s.c by grind)
  have uc := OrderedRing.mul_le_mul_of_nonneg_left mx (show 0 ≤ s.c by grind)
  unfold Box
  grind

def Close (s : Sizes K) := Box s ∧ s.c ≤ s.U ∧ 2*s.U < 2*s.A+s.a

theorem closeFacts (h : Close s) :
    s.A < 1 ∧ 1 < s.U ∧ s.c ≤ s.U ∧ s.c ≤ 3 ∧ 2*s.a ≤ s.C ∧
    s.c < 2*s.a ∧ s.c+2*s.a ≤ s.A+s.C ∧ s.a+s.C ≤ 2*s.U ∧
    s.C ≤ s.U+s.a ∧ 2*s.A+6 ≤ 6*s.U+s.C := by
  have := s.basic; have := s.slack
  unfold Close Box at h
  grind

def Strip (s : Sizes K) (x y z : K) :=
  s.a ≤ x ∧ x+ y < s.A+1 ∧ y ≤ s.B ∧
  ∃ g v, z=s.C-g ∧ y ≤ v ∧ v ≤ s.B ∧ x+v < s.A+1 ∧ v < 1+g ∧
    x-g < s.a ∧ 2*(x-g+v-s.U) > s.C

theorem stripFacts (h : Close s) (hi : Strip s x y z) (hy : s.U < y) :
    1 ≤ z ∧ y ≤ z ∧ 4*(x+y-s.U) ≤ 3*z := by
  have := s.basic; have := s.slack
  obtain ⟨_,_,_,g,v,hg⟩ := hi
  unfold Close Box at h
  grind

theorem stripLow (h : Close s) (hi : Strip s x y z) (hy : s.U < y)
    (hp : y-1 < p) (lz : s.U < z-p) :
    4*(x-p+y-s.U) ≤ 3*s.U := by
  have := s.basic; have := s.slack
  obtain ⟨_,_,_,g,v,hg⟩ := hi
  unfold Close Box at h
  grind

theorem stripLast (h : Close s) (hi : Strip s x y z) (hy : s.U < y)
    (hp : y-1 < p) (lz : s.U < z-p)
    (ha : x-p < s.a) (hh : 2*(x-p+y-s.U) > z) (hv : 2*(x-p) < y+z-s.U) :
    4*(x+(if y ≤ z-p then y else z-p)-s.U) ≤ 3*s.U := by
  have := s.basic; have := s.slack
  obtain ⟨_,_,_,g,v,hg⟩ := hi
  unfold Close Box at h
  split <;> grind

#print axioms box
#print axioms stripLast
end New
end Stretch.Frontier.Extra
