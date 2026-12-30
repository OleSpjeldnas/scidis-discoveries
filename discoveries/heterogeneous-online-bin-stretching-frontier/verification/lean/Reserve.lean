import Cone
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

structure Sizes (K : Type) [Field K] [LE K] [LT K] where
  a : K
  c : K
  A : K
  B : K
  C : K
  U : K
  basic : 0 < a ∧ a ≤ 1 ∧ 1 ≤ c ∧ a ≤ A ∧ 1 ≤ B ∧ c ≤ C ∧ B ≤ C
  slack : A+B+C-U = a+1+c

variable {s : Sizes K}

def Fits (s : Sizes K) (js : List K) := Feasible [s.a,1,s.c] js

theorem Fits.bound (fit : Fits s js) (m : x ∈ js) : x ≤ s.c := by
  obtain ⟨off,ok⟩ := fit
  obtain ⟨b,mb,hb⟩ := List.mem_flatMap.mp (ok.jobs_eq.mem_iff.mpr m)
  have sz := ok.caps_eq.mem_iff.mp (List.mem_map.mpr ⟨b,mb,rfl⟩)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sz
  have low : x ≤ mass b.jobs := tot_ge_one (f:=id) (ok.nonneg b mb) hb
  have := ok.fit b mb; have := s.basic; grind

theorem Fits.work (fit : Fits s js) : mass js ≤ s.a+1+s.c := by
  have h := volume fit
  simp only [mass,tot,id] at *; grind

theorem Fits.giant (fit : Fits s js) (h : 1 ≤ t) : tot (large t) js ≤ s.c := by
  have := forced_volume fit t; have := s.basic
  simp only [tot,large] at *; grind

theorem Fits.large (fit : Fits s (p::js)) (pa : s.a < p) (bt : s.a ≤ t) :
    tot (Lower.large t) js ≤ 1+s.c-p := by
  have h := forced_volume fit s.a
  have lo : tot (Lower.large t) js ≤ tot (Lower.large s.a) js := by
    apply tot_le
    intro x mx
    have := s.basic
    simp only [Lower.large]; grind
  have := s.basic
  simp only [tot,Lower.large] at *; grind

theorem Fits.after_giant (fit : Fits s (p::js)) (pp : 1 < p) (h : s.c ≤ t+p)
    (ht : 1 ≤ t) : ∀ q ∈ js, q ≤ t := by
  intro q mq
  have m : Lower.large 1 q ≤ tot (Lower.large 1) js :=
    tot_ge_one (f:=Lower.large 1) (by intro w _; unfold Lower.large; grind) mq
  have h1 := fit.giant (t:=1) (by grind)
  simp only [tot,Lower.large] at *; grind

theorem hits_one (fit : Fits s js) (h : hits t js < 2) (pt : 0 ≤ t) :
    tot (large t) js ≤ s.c := by
  have zero {l : List K} (low : hits t l < 1) : tot (large t) l ≤ 0 := by
    apply tot_nonpos
    intro a ma
    have h1 : hit t a ≤ hits t l :=
      tot_ge_one (f:=hit t) (by intro y _; unfold hit; grind) ma
    unfold hit large at *; grind
  induction js with
  | nil => have := s.basic; simp only [tot]; grind
  | cons a l ih =>
    have ba := fit.bound (show a ∈ a::l by simp)
    have lh := hits_ge t l
    have ih' := ih (Feasible.tail fit)
    change hit t a + hits t l < 2 at h
    rw [tot]
    by_cases big : t < a
    · have := zero (l:=l) (by unfold hit at h; grind)
      simp only [large] at *; grind
    · have := ih' (by unfold hit at h; grind)
      simp only [large] at *; grind


theorem no_second (fit : Fits s (p::js)) (pa : s.a < p) (ht : s.a ≤ t)
    (big : s.c ≤ 2*t) (joint : s.c < p+t) (hc : s.c ≤ 3) : tot (large t) js ≤ s.c := by
  let w := if s.a ≤ s.c-t then s.c-t else s.a
  have h : s.a ≤ w ∧ w < p ∧ s.c ≤ t+w := by dsimp [w]; grind
  have bga : Budget (coin t w) s.a 0 := by
    intro l nn hl
    apply tot_nonpos
    intro z mz
    have low : z ≤ mass l := tot_ge_one (f:=id) nn mz
    unfold coin; grind
  have := s.basic
  have bgu : Budget (coin t w) 1 3 := coin_budget (by grind) (by grind) (by grind)
  have bgc : Budget (coin t w) s.c 3 := coin_budget (by grind) (by grind) (by grind)
  have pay := budget_sum fit bga bgu bgc
  have cr : 3*hits t js ≤ tot (coin t w) js := by
    clear pay fit
    induction js with
    | nil => simp only [tot,hits]; grind
    | cons a l ih => simp only [tot,hits,hit,coin] at *; grind
  rw [tot] at pay
  have cost : 0 < coin t w p := by unfold coin; grind
  exact hits_one (Feasible.tail fit) (by grind) (by grind)

theorem Fits.remains (fit : Fits s (p::js)) (pp : 1 < p) (h : s.c ≤ t+p)
    (ht : s.a ≤ t) (lt : t < p) : tot (Lower.large t) js ≤ 1 := by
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
  have bu : Budget g 1 1 := by
    intro l nn hl
    refine bd 1 (by grind) l nn hl ?_
    intro x mx
    have low : x ≤ mass l := tot_ge_one (f:=id) nn mx
    grind
  have bc : Budget g s.c s.c := by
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
    · exact bd _ (by grind) _ nn hl (by intro x mx; exact Std.not_le.mp (fun ge => some ⟨x,mx,ge⟩))
  have pay := budget_sum fit ba bu bc
  have le : tot (Lower.large t) js ≤ tot g js := by
    apply tot_le
    intro x mx
    have := fit.bound (List.mem_cons_of_mem _ mx)
    dsimp [g,Lower.large]; grind
  rw [tot] at pay
  have eq : g p = s.c := by dsimp [g]; grind
  grind

end Extra
end Frontier
end Stretch
