import Engine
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

section
variable {P : K → Prop} [DecidablePred P]

def fee (P : K → Prop) [DecidablePred P] (w c r : K) :=
  if P r then c else if w ≤ r then r else 0

theorem ordinary (nn : ∀ r ∈ js, 0 ≤ r) (vol : mass js ≤ a)
    (lo : ∀ r, P r → a < r) : tot (fee P w c) js ≤ a := by
  refine Std.le_trans ?_ vol
  apply tot_le
  intro r mr
  have low : r ≤ mass js := tot_ge_one (f:=id) nn mr
  have := nn r mr; have h := lo r
  simp only [fee,id]; grind

theorem premium (cap : a ≤ c)
    (lo : ∀ r, P r → c < 2*r ∧ c < r+w) : Budget (fee P w c) a c := by
  intro l nn hl
  by_cases some : ∃ r ∈ l, P r
  · obtain ⟨r,mr,pr⟩ := some
    obtain ⟨l,j,rfl⟩ := List.append_of_mem mr
    have pm : (l++r::j).Perm (r::(l++j)) := List.perm_middle
    have eq : mass (l++r::j) = r+mass (l++j) := tot_perm id pm
    have rest : tot (fee P w c) (l++j) ≤ 0 := by
      apply tot_nonpos
      intro b mb
      have bound : b ≤ mass (l++j) := tot_ge_one (f:=id)
        (fun z mz => nn z (pm.mem_iff.mpr (by simp [mz]))) mb
      have := lo r pr; have := lo b
      unfold fee; grind
    rw [tot_perm _ pm,tot]; simp only [fee,pr,ite_true]; grind
  · refine Std.le_trans ?_ (Std.le_trans hl cap)
    apply tot_le
    intro r mr
    have := nn r mr
    simp only [fee,id]; grind

theorem prices (fit : Fits s js) (sm : ∀ r, P r → s.a < r)
    (lo : ∀ r, P r → s.c < 2*r ∧ s.c < r+w) :
    tot (fee P w s.c) js ≤ s.a+s.c+s.c := by
  have := s.basic
  exact budget_sum fit (fun _ nn vol => ordinary nn vol sm)
    (premium (by grind) lo) (premium (by grind) lo)

end

theorem bankOne (fit : Fits s (u::p::js)) (tp : s.a ≤ t) (dbl : s.c < 2*t)
    (pu : 0 ≤ u) (pp : 0 ≤ p) (ut : s.c ≤ u+t) (pt : s.c ≤ p+t) (joint : s.a < u+p) :
    tot (large t) js ≤ s.c := by
  let w := if u ≤ p then u else p
  have := s.basic
  have pay := prices (P:=fun r => t < r) (w:=w) fit (by grind)
    (by dsimp [w]; grind)
  have sm : s.c * hits t js ≤ tot (fee (fun r => t < r) w s.c) js := by
    have : 0 ≤ w := by dsimp [w]; grind
    clear pay fit
    induction js with
    | nil => simp only [tot,hits]; grind
    | cons a l ih => simp only [tot,hits,hit,fee] at *; by_cases h : t < a <;> simp only [h,ite_true,ite_false] at * <;> grind
  have bdu := fit.bound (show u ∈ u::p::js by simp)
  have bdp := fit.bound (show p ∈ u::p::js by simp)
  rw [tot,tot] at pay
  have small : hits t js < 2 := by
    apply Classical.byContradiction; intro neg
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 2 ≤ hits t js by grind)
      (show 0 ≤ s.c by grind)
    simp only [fee,w] at *; grind
  exact hits_one (s:=s) (Feasible.tail (Feasible.tail fit)) small (by grind)

theorem bankTwo (fit : Fits s (u::p::js)) (pa : s.a < p) (dbl : s.c < 2*p)
    (pu : 0 ≤ u) (ht : 0 ≤ t) (up : s.c < u+p) (pt : s.c < p+t) (bal : s.a+s.c ≤ z+u) :
    tot (large t) js ≤ z := by
  let w := if u ≤ t then u else t
  have := s.basic
  have pay := prices (P:=fun r => p ≤ r) (w:=w) fit (by grind)
    (by dsimp [w]; grind)
  have sm : tot (large t) js ≤ tot (fee (fun r => p ≤ r) w s.c) js := by
    apply tot_le
    intro r mr
    have := fit.bound (show r ∈ u::p::js by simp [mr])
    simp only [fee,w,large]; grind
  have bdu := fit.bound (show u ∈ u::p::js by simp)
  rw [tot,tot] at pay
  simp only [fee,w] at *; grind

#print axioms bankOne
#print axioms bankTwo
end New
end Stretch.Frontier.Extra
