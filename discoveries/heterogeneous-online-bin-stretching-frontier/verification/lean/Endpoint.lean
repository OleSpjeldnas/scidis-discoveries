import Forecast
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option autoImplicit false

namespace Stretch.Trap
def HasSuprema (K : Type) [LE K] : Prop :=
  ∀ S : K → Prop, (∃ x, S x) → (∃ y, ∀ x, S x → x ≤ y) →
    ∃ b, (∀ x, S x → x ≤ b) ∧ (∀ y, (∀ x, S x → x ≤ y) → b ≤ y)

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K]

def upperBracket : K := 14159184612550/10000000000000
def cubic (b : K) : K := 6*b*b*b+8*b*b-17*b-9

theorem bracket : 1 < (rationalBound : K) ∧ rationalBound < (upperBracket : K) ∧
    (upperBracket : K) < 2 ∧ cubic (rationalBound : K) < 0 ∧ 0 < cubic (upperBracket : K) := by
  unfold rationalBound upperBracket cubic
  grind

-- Uniform two-sided secant bounds on [1,2] eliminate the need for a
-- calculus or topology library.
theorem secant {x y : K} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2) :
    17*(y-x) ≤ cubic y - cubic x ∧ cubic y - cubic x ≤ 87*(y-x) := by
  have prod {a b : K} (ha : 1 ≤ a) (ha' : a ≤ 2) (hb : 1 ≤ b) (hb' : b ≤ 2) :
      1 ≤ a*b ∧ a*b ≤ 4 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hb (show 0 ≤ a by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left hb' (show 0 ≤ a by grind)
    grind
  have := prod hx (by grind) hx (by grind)
  have := prod hx (by grind) (b:=y) (by grind) hy
  have := prod (a:=y) (by grind) hy (b:=y) (by grind) hy
  let s := 6*(x*x+x*y+y*y)+8*(x+y)-17
  have lo : 17 ≤ s := by unfold s; grind
  have hi : s ≤ 87 := by unfold s; grind
  have := OrderedRing.mul_le_mul_of_nonneg_left lo (show 0 ≤ y-x by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left hi (show 0 ≤ y-x by grind)
  unfold s cubic at *
  grind

def Root (b : K) := 1 ≤ b ∧ b ≤ 2 ∧ cubic b = 0

theorem unique_root {b t : K} (hb : Root b) (ht : Root t) : t = b := by
  unfold Root at *
  by_cases h : t ≤ b
  · have := secant ht.1 h hb.2.1
    grind
  have := secant hb.1 (show b ≤ t by grind) ht.2.1
  grind

theorem root_exists (complete : HasSuprema K) :
    ∃ b : K, Root b ∧ rationalBound < b ∧ b < upperBracket ∧ Range b := by
  obtain ⟨lq,qu,u2,lneg,upos⟩ := bracket (K:=K)
  let S := fun x : K => rationalBound ≤ x ∧ x ≤ upperBracket ∧ cubic x ≤ 0
  obtain ⟨b,maj,least⟩ := complete S ⟨rationalBound,by unfold S; grind⟩
    ⟨upperBracket,fun _ h => h.2.1⟩
  have qb := maj rationalBound (by unfold S; grind)
  have bu := least upperBracket (fun _ h => h.2.1)
  have hb : 1 ≤ b := by grind
  have bh : b ≤ 2 := by grind
  have negl : ¬ cubic b < 0 := by
    intro neg
    have := secant hb bu (by grind)
    let y := b - cubic b/100
    have by' : b ≤ y := by unfold y; grind
    have yu : y ≤ upperBracket := by unfold y; grind
    have := secant hb by' (by grind)
    have := maj y (by unfold S y at *; grind)
    unfold y at *
    grind
  have posl : ¬ 0 < cubic b := by
    intro pos
    have := secant (by grind) qb bh
    let y := b - cubic b/100
    have yb : y ≤ b := by unfold y; grind
    have qy : rationalBound ≤ y := by unfold y; grind
    have := secant (by grind) yb bh
    have yp : 0 < cubic y := by unfold y at *; grind
    have right := least y (by
      intro x h
      by_cases done : x ≤ y
      · exact done
      have := secant (show 1 ≤ y by grind) (show y ≤ x by grind) (show x ≤ 2 by have := maj x h; grind)
      have := h.2.2
      grind)
    unfold y at *
    grind
  have eq : cubic b = 0 := by grind
  refine ⟨b,⟨hb,bh,eq⟩,by grind,by grind,?_⟩
  unfold Range
  unfold cubic at eq
  unfold rationalBound at qb
  unfold upperBracket at bu
  grind

#print axioms unique_root
#print axioms root_exists

open Lower
variable [DecidableLE K] [DecidableLT K]

-- For each fixed machine count the same capacities work for every policy.
theorem endpoint (complete : HasSuprema K) :
    ∃ b : K, Root b ∧ (∀ t, Root t → t = b) ∧ rationalBound < b ∧ b < upperBracket ∧
      Range b ∧ ∀ (n : Nat), (∀ i : Slot n, 0 < size (small b) b i) ∧
      ∀ P : List K → Slot n, ∃ l, l.length ≤ 6 ∧ (∀ w ∈ l, 0 < w) ∧
        Feasible (caps (small b) b n) l ∧
        ∃ i, b * size (small b) b i ≤ ledger P [] l i := by
  obtain ⟨b,r,lo,hi,ok⟩ := root_exists complete
  refine ⟨b,r,fun _ => unique_root r,lo,hi,ok,fun n => ⟨?_,fun P => (all_counts ok P).2⟩⟩
  exact (all_counts ok (fun _ => Slot.original Lane.right)).1

#print axioms endpoint
end Stretch.Trap
