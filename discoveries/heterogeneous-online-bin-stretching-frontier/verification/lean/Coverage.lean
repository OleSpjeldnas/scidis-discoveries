import Endpoints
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

def Narrow (s : Sizes K) : Prop :=
  1+s.c ≤ s.B-1+s.C ∧ s.a ≤ s.B-1 ∧ s.c ≤ 2 ∧ s.a ≤ s.U-s.A ∧
  s.B ≤ 2*(s.U-s.A) ∧ s.B+s.c ≤ 3*s.U-2*s.a ∧ s.B+2*s.c ≤ 5*(s.U-s.A)

def opening (s : Sizes K) :=
  if s.C ≤ 2*(s.U-s.A) then (initial.yz,Mode.half)
  else (initial,Mode.thin)

def narrowPolicy (s : Sizes K) : List K → Lane :=
  observe s (start s) (opening s).1 (opening s).2

theorem narrow_bound {s : Sizes K} (h : Narrow s) (fit : Fits s js)
    (pos : ∀ w ∈ js, 0 < w) (i : Lane) :
    load (narrowPolicy s) [] js i ≤ start s i := by
  have := s.basic; have := s.slack; have := fit.work
  have lim : ∀ w ∈ js, w ≤ s.c := fun _ mw => fit.bound mw
  have prices : tot (large s.a) js ≤ 1+s.c := by
    have := forced_volume fit s.a
    have := s.basic
    simp only [tot,large] at *; grind
  have ready : Sound s (opening s).2 (start s) (opening s).1 js := by
    unfold Narrow at h
    unfold opening
    split
    · have endpt : ∀ w ∈ js, w ≤ s.C := by intro w m; have := lim w m; grind
      simp only [Sound,Case,start,initial,Trio.yz,Trio.ok]; grind
    · simp only [Sound,Case,start,initial,Trio.ok]; grind
  exact within fit pos ready (fun _ _ => rfl) i

theorem thin_machines (b : K) (pb : 0 < b) (sq : b*b=2)
    (a c : K) (pa : 0 < a) (ha : a ≤ 1) (hc : 1 ≤ c)
    (low : 5*a+3*b ≤ 5) : Solved a b c := by
  by_cases e : a+c ≤ b
  · exact low_sum b pb sq a c pa ha hc e
  by_cases h : 2*b-1 ≤ c
  · exact extreme b pb sq a c pa ha hc (.inr h)
  have n := show 0 ≤ b by grind
  have bo := bounds pb sq
  have hu : 12*b ≤ 17 := by
    apply Classical.byContradiction; intro neg
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 17 ≤ 12*b by grind) n
    grind
  have hl : 7 ≤ 5*b := by
    apply Classical.byContradiction; intro neg
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 5*b ≤ 7 by grind) n
    grind
  have small := OrderedRing.mul_le_mul_of_nonneg_left low n
  have ba := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ b by grind) (show 0 ≤ a by grind)
  have bc := OrderedRing.mul_le_mul_of_nonneg_left (show 1 ≤ b by grind) (show 0 ≤ c by grind)
  have bc' := OrderedRing.mul_le_mul_of_nonneg_left hc n
  have slack := OrderedRing.mul_le_mul_of_nonneg_left (show b ≤ a+c by grind)
    (show 0 ≤ b-1 by grind)
  by_cases cc : c ≤ b
  · apply union_bound b pb sq a c pa ha hc
    refine .inr (.inr (.inr (.inl ⟨cc,?_⟩)))
    grind
  have cb := show b ≤ c by grind
  have l1 := OrderedRing.mul_le_mul_of_nonneg_left cb (show 0 ≤ b-1 by grind)
  have l2 := OrderedRing.mul_le_mul_of_nonneg_left cb (show 0 ≤ 3*b-4 by grind)
  have l3 := OrderedRing.mul_le_mul_of_nonneg_left cb (show 0 ≤ 5*b-7 by grind)
  have l4 := OrderedRing.mul_le_mul_of_nonneg_left (show 0 ≤ a by grind)
    (show 0 ≤ 5*b-7 by grind)
  let s : Sizes K := ⟨a,c,b*a,b,b*c,b*a+b+b*c-(a+1+c),by grind,by grind⟩
  have good : Narrow s := by
    simp only [Narrow,s]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> grind
  refine ⟨narrowPolicy s,?_⟩
  intro l pos fit i
  have h := narrow_bound good fit pos i
  cases i <;> simp only [speeds,start,s] at h ⊢ <;> grind

theorem total_region (b : K) (pb : 0 < b) (sq : b*b=2)
    (a c : K) (pa : 0 < a) (ha : a ≤ 1) (hc : 1 ≤ c)
    (area : 1 ≤ b*a ∨ 5*a+3*b ≤ 5 ∨ 2*b-1 ≤ c ∨ a+c ≤ b ∨ coveredRatios a b c) :
    Solved a b c := by
  by_cases h : 5*a+3*b ≤ 5
  · exact thin_machines b pb sq a c pa ha hc h
  exact frontier b pb sq a c pa ha hc (by grind)

/-- Failure of these sufficient tests alone says nothing about the optimal stretch. -/
theorem test_gap (b : K) (pb : 0 < b) (sq : b*b=2) :
    ¬(1 ≤ b*(2/3) ∨ 5*(2/3)+3*b ≤ 5 ∨ 2*b-1 ≤ 1 ∨ (2/3:K)+1 ≤ b ∨
      coveredRatios (2/3) b 1) := by
  have hu : 12*b ≤ 17 := by
    apply Classical.byContradiction; intro neg
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 17 ≤ 12*b by grind) (show 0 ≤ b by grind)
    grind
  have lo := bounds pb sq
  simp only [coveredRatios]
  grind

#print axioms test_gap
#check total_region
#print axioms narrowPolicy
#print axioms thin_machines
#print axioms total_region
end Extra
end Frontier
end Stretch
