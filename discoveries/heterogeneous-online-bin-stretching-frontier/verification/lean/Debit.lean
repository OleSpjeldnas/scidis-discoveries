import Shape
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

-- Project the packing after one designated occurrence has been removed.
-- Every threshold may be evaluated against the same debited bin.
theorem residual (fit : Fits s (p::js)) :
    ∃ d, (d=s.a ∨ d=1 ∨ d=s.c) ∧ p ≤ d ∧ ∀ t,
      tot (large t) js + large t d ≤ tot (large t) [s.a,1,s.c] + large t (d-p) := by
  obtain ⟨bs,h⟩ := fit
  obtain ⟨v,mv,mp⟩ := List.mem_flatMap.mp (h.jobs_eq.mem_iff.mpr List.mem_cons_self)
  have cap := h.caps_eq.mem_iff.mp (List.mem_map.mpr ⟨v,mv,rfl⟩)
  obtain ⟨l,r,ev⟩ := List.append_of_mem mv
  let rest := l ++ r
  have e : bs.Perm (v::rest) := by rw [ev]; exact List.perm_middle
  obtain ⟨i,j,ej⟩ := List.append_of_mem mp
  have ep : v.jobs.Perm (p::(i++j)) := by rw [ej]; exact List.perm_middle
  have nn := h.nonneg v mv
  have pos := nn p mp
  have ok := h.fit v mv
  have eq : mass v.jobs = p+mass (i++j) := tot_perm id ep
  have jobs := (e.flatMap_right Bin.jobs).symm.trans h.jobs_eq
  simp only [List.flatMap_cons] at jobs
  have pm := (e.map Bin.s).symm.trans h.caps_eq
  have low : p ≤ mass v.jobs := tot_ge_one (f:=id) nn mp
  have rr : Feasible ((v.s-p)::rest.map Bin.s) js := by
    refine ⟨⟨v.s-p,i++j⟩::rest,List.Perm.refl _,?_,?_,?_⟩
    · exact ((ep.append_right _).symm.trans jobs).cons_inv
    · intro d md
      rcases List.mem_cons.mp md with rfl|m
      · change mass (i++j) ≤ v.s-p; grind
      exact h.fit d (e.mem_iff.mpr (List.mem_cons_of_mem _ m))
    · intro d md
      rcases List.mem_cons.mp md with rfl|m
      · exact fun w mw => nn w (ep.mem_iff.mpr (List.mem_cons_of_mem _ mw))
      exact h.nonneg d (e.mem_iff.mpr (List.mem_cons_of_mem _ m))
  refine ⟨v.s,by simpa using cap,by grind,?_⟩
  intro t
  have lim := forced_volume rr t
  have csum := tot_perm (large t) pm
  rw [←csum]
  simp only [List.map_cons,tot] at lim ⊢; grind

theorem lowerThreshold (ht : 0 ≤ t) (tu : t ≤ u) :
    tot (large u) js ≤ tot (large t) js := by
  apply tot_le
  intro r _
  unfold large; grind

theorem pairCredit (fit : Fits s (p::u::js)) (ht : s.a ≤ t)
    (hp : 1+s.c-s.C ≤ p) (hu : 1+s.c-s.C ≤ u) (joint : s.a < p+u) :
    tot (large t) js ≤ s.C := by
  obtain ⟨d,cap,pd,bd⟩ := residual fit
  have := s.basic
  by_cases slow : d=s.a
  · have h := bd (s.a-p)
    have := lowerThreshold (js:=js) (t:=s.a-p) (u:=t) (by grind) (by
      have : 0 ≤ p := by
        by_cases pos : 0 ≤ p
        · exact pos
        have := fit.bound (show p ∈ p::u::js by simp)
        obtain ⟨bs,ok⟩ := fit
        obtain ⟨b,m,n⟩ := List.mem_flatMap.mp (ok.jobs_eq.mem_iff.mpr List.mem_cons_self)
        exact ok.nonneg b m p n
      grind)
    simp only [tot,large] at *; grind
  have h := bd s.a
  have := lowerThreshold (js:=js) (t:=s.a) (u:=t) (by grind) ht
  simp only [tot,large] at *; grind

theorem splitCredit (fit : Fits s (p::u::v::js)) (ht : s.a ≤ t)
    (pp : 0 ≤ p) (hp : 1+s.c-s.C ≤ p) (hu : 1+s.c-s.C ≤ u+v)
    (ju : s.a < p+u) (jv : s.a < p+v) :
    tot (large t) js ≤ s.C := by
  obtain ⟨d,cap,pd,bd⟩ := residual fit
  have := s.basic
  by_cases slow : d=s.a
  · have h := bd (s.a-p)
    have := lowerThreshold (js:=js) (t:=s.a-p) (u:=t) (by grind) (by grind)
    simp only [tot,large] at *; grind
  have h := bd s.a
  have := lowerThreshold (js:=js) (t:=s.a) (u:=t) (by grind) ht
  simp only [tot,large] at *; grind

#print axioms residual
#print axioms pairCredit
#print axioms splitCredit
end New
end Stretch.Frontier.Extra
