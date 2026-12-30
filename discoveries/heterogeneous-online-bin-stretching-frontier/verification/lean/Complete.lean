import Padding
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace Stretch.Trap
open Lower Lower.Lane
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
variable {a b c x y z p q t u v w A B C U : K} {d e f g h k : K} {past js : List K}


-- Give every leaf a common job count and the same total volume. Increasing
-- every capacity by a common factor d>1 gives each offline bin positive space.
-- We use that space only after the overloaded prefix.
def pieces (t : K) : Nat → List K
  | 0 => [t]
  | n+1 => t/2 :: pieces (t/2) n

theorem pieces_ok (pt : 0 < t) (n : Nat) :
    (pieces t n).length = n+1 ∧ (∀ w ∈ pieces t n, 0 < w) ∧ mass (pieces t n) = t := by
  induction n generalizing t with
  | zero => simp [pieces,mass,tot]; grind
  | succ n ih =>
    have := ih (t:=t/2) (by grind)
    simp only [pieces,List.length_cons,List.forall_mem_cons,mass,tot,id] at *; grind

def Good (bs : List (Bin K)) :=
  ∀ v ∈ bs, 0 < v.s ∧ mass v.jobs ≤ v.s ∧ ∀ w ∈ v.jobs, 0 ≤ w

def Extended (bs : List (Bin K)) (d : K) (n : Nat) :=
  ∃ tail, tail.length = bs.length+n ∧ (∀ w ∈ tail, 0 < w) ∧
    mass (bs.flatMap Bin.jobs ++ tail) = mass ((bs.map Bin.s).map (d*·)) ∧
    Feasible ((bs.map Bin.s).map (d*·)) (bs.flatMap Bin.jobs ++ tail)

theorem addHead {v : Bin K} {bs : List (Bin K)} (hd : 1 < d)
    (good : Good (v::bs)) (done : Extended bs d 0) (n : Nat) : Extended (v::bs) d n := by
  obtain ⟨ps,fit,nn⟩ := good v List.mem_cons_self
  have grow := OrderedRing.mul_lt_mul_of_pos_left hd ps
  let r := d*v.s-mass v.jobs
  let l := pieces r n
  obtain ⟨len,pos,eq⟩ := pieces_ok (t:=r) (by unfold r; grind) n
  obtain ⟨t,nt,pt,vt,off,packed⟩ := done
  have key : mass (v.jobs++l) = d*v.s := by
    unfold mass; rw [tot_app]; change mass v.jobs + mass (pieces r n) = _
    unfold r at *; grind
  have pv : ∀ w ∈ l, 0 < w := pos
  refine ⟨l++t,by simp [l,len,nt]; omega,?_,?_,?_⟩
  · intro w m
    rcases List.mem_append.mp m with mw|mw
    · exact pv w mw
    exact pt w mw
  · simp only [List.flatMap_cons,List.map_cons,mass,tot_app,tot,id] at vt key ⊢
    grind
  refine ⟨⟨d*v.s,v.jobs++l⟩::off,.cons _ packed.caps_eq,?_,?_,?_⟩
  · simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    refine (packed.jobs_eq.append_left l).trans ?_
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁:=l) (l₂:=bs.flatMap Bin.jobs)).append_right t)
  · intro u m
    rcases List.mem_cons.mp m with rfl|mu
    · change mass (v.jobs++l) ≤ _
      grind
    exact packed.fit _ mu
  intro u m
  rcases List.mem_cons.mp m with rfl|mu
  · intro w mw
    rcases List.mem_append.mp mw with mv|ml
    · exact nn w mv
    have := pv w ml; grind
  exact packed.nonneg _ mu

theorem extendAll {bs : List (Bin K)} (hd : 1 < d) (good : Good bs) : Extended bs d 0 := by
  induction bs with
  | nil =>
    exact ⟨[],rfl,by simp,rfl,[],.refl _,.refl _,by simp,by simp⟩
  | cons v bs ih =>
    exact addHead hd good (ih (fun w mw => good w (List.mem_cons_of_mem _ mw))) 0

theorem complete {cs : List K} (hd : 1 < d) (ok : Feasible cs js) (nc : cs ≠ [])
    (pos : ∀ w ∈ cs, 0 < w) (n : Nat) :
    ∃ tail, tail.length = cs.length+n ∧ (∀ w ∈ tail, 0 < w) ∧
      mass (js++tail) = mass (cs.map (d*·)) ∧ Feasible (cs.map (d*·)) (js++tail) := by
  obtain ⟨bs,pack⟩ := ok
  have len := pack.caps_eq.length_eq
  rw [List.length_map] at len
  have good : Good bs := fun v m =>
    ⟨pos v.s (pack.caps_eq.mem_iff.mp (List.mem_map.mpr ⟨v,m,rfl⟩)),pack.fit _ m,pack.nonneg _ m⟩
  cases bs with
  | nil => exact False.elim (nc (List.length_eq_zero_iff.mp len.symm))
  | cons v bs =>
    have aux := extendAll (bs:=bs) hd (fun w mw => good w (List.mem_cons_of_mem _ mw))
    obtain ⟨t,nt,pt,vt,off,packed⟩ := addHead hd good aux n
    have p1 := pack.jobs_eq.append_right t
    have p2 := pack.caps_eq.map (d*·)
    refine ⟨t,by rw [←len]; exact nt,pt,?_,off,packed.caps_eq.trans p2,
      packed.jobs_eq.trans p1,packed.fit,packed.nonneg⟩
    unfold mass at *
    rw [←tot_perm id p1,←tot_perm id p2,vt]

#print axioms complete
end Stretch.Trap
