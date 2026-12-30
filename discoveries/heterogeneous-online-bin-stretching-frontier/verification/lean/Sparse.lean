import Reserve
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

variable {s : Sizes K}

theorem Fits.excludes (fit : Fits s (p::js)) (pp : s.a < p) (h : s.c ≤ t+p)
    (ht : s.a ≤ t) (lt : t < p) : tot (Lower.large t) js ≤ s.c := by
  let g (x : K) := if p ≤ x then s.c else Lower.large t x
  have := s.basic
  have ba : Budget g s.a 0 := by
    intro l nn hl
    apply tot_nonpos
    intro x mx
    have low : x ≤ mass l := tot_ge_one (f:=id) nn mx
    dsimp [g,Lower.large]; grind
  have bd (d : K) (le : d ≤ s.c) (l : List K) (nn : ∀ x ∈ l, 0 ≤ x) (hl : mass l ≤ d)
      (small : ∀ x ∈ l, x < p) : tot g l ≤ d := by
    refine Std.le_trans ?_ hl
    apply tot_le
    intro x mx
    have := small x mx; have := nn x mx
    simp only [g,id,Lower.large]; grind
  have bc (cap : K) (le : cap ≤ s.c) : Budget g cap s.c := by
    intro l nn hl
    by_cases some : ∃ x ∈ l, p ≤ x
    · obtain ⟨x,mx,hx⟩ := some
      obtain ⟨l,r,rfl⟩ := List.append_of_mem mx
      have pm : (l++x::r).Perm (x::(l++r)) := List.perm_middle
      have eq : mass (l++x::r) = x+mass (l++r) := tot_perm id pm
      have rest : tot g (l++r) ≤ 0 := by
        apply tot_nonpos
        intro y my
        have low : y ≤ mass (l++r) := tot_ge_one (f:=id)
          (fun z mz => nn z (pm.mem_iff.mpr (by simp [mz]))) my
        dsimp [g,Lower.large]; grind
      rw [tot_perm _ pm,tot]; simp only [g] at *; grind
    · have := bd _ le _ nn hl (by intro x mx; exact Std.not_le.mp (fun ge => some ⟨x,mx,ge⟩))
      grind
  have pay := budget_sum fit ba (bc 1 (by grind)) (bc s.c (by grind))
  have le : tot (Lower.large t) js ≤ tot g js := by
    apply tot_le
    intro x mx
    have := fit.bound (List.mem_cons_of_mem _ mx)
    dsimp [g,Lower.large]; grind
  rw [tot] at pay
  have eq : g p = s.c := by dsimp [g]; grind
  grind

theorem Fits.blocked (fit : Fits s (p::js)) (pp : s.a < p) (h : s.c < t+p)
    (ht : s.a ≤ t) (max : s.c ≤ 3) : tot (Lower.large t) js ≤ s.c := by
  by_cases l : t < p
  · exact fit.excludes pp (by grind) ht l
  · exact no_second fit pp ht (by grind) (by grind) max

def Sparse (s : Sizes K) : Prop :=
  s.c < s.B ∧ s.c ≤ 3 ∧ s.a ≤ s.C-s.c ∧ s.A+s.a ≤ s.U ∧
  s.A+s.C ≤ 2*s.U ∧ 2*s.c ≤ s.C+s.U-s.a ∧ 1+2*s.c ≤ s.U+2*(s.C-s.c)+s.C

end Extra
end Frontier
end Stretch
