import Main
import Endpoint
import Integer
open Lean.Grind Std Stretch Stretch.Lower Stretch.Lower.Lane Stretch.Trap
open Stretch.Frontier.Extra
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Corollaries

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] [DecidableLE K] [DecidableLT K]
variable {a b t : K}

-- Reorder the labels so that (1,1,a) becomes (a,1,1).
def flip : Lane → Lane
  | right => fast
  | left => left
  | fast => right

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K] in
theorem relabel (A : List K → Lane) (past jobs : List K) (i : Lane) :
    load (fun h => flip (A h)) past jobs i = load A past jobs (flip i) := by
  induction jobs generalizing past with
  | nil => rfl
  | cons p l ih =>
    rw [load, load, ih]
    cases A (past ++ [p]) <;> cases i <;> rfl

theorem equalPair (hb : 0 < b) (sq : b*b=2) (pa : 0 < a) : Solved a b 1 := by
  by_cases ha : a ≤ 1
  · exact New.equal_big hb sq pa ha
  have bo := bounds hb sq
  obtain ⟨A,ok⟩ := Stretch.Frontier.wide_cone b hb sq 1 a (by grind) (by grind) (by grind)
  refine ⟨fun h => flip (A h), ?_⟩
  intro l pos packed i
  obtain ⟨bs,h⟩ := packed
  have flipCaps : [a,1,1].Perm [1,1,a] :=
    (List.perm_middle (a:=a) (l₁:=[1,1]) (l₂:=[])).symm
  have f : Feasible [1,1,a] l := ⟨bs,{h with caps_eq := h.caps_eq.trans flipCaps}⟩
  rw [relabel]
  have eq : speeds a 1 i = speeds 1 a (flip i) := by cases i <;> rfl
  rw [eq]
  exact ok l pos f (flip i)

-- A bound at every cut of the same feasible list, with original physical labels.
theorem equalPairCuts (hb : 0 < b) (sq : b*b=2) (pa : 0 < a) :
    ∃ A : List K → Lane, ∀ u v : List K, (∀ p ∈ u++v, 0 < p) →
      Feasible [a,1,1] (u++v) →
      load A [] u right ≤ b*a ∧ load A [] u left ≤ b ∧ load A [] u fast ≤ b := by
  obtain ⟨A,h⟩ := equalPair hb sq pa
  refine ⟨A,?_⟩
  intro u v pos f
  have fg := Feasible.perm f (List.perm_append_comm (l₁:=u) (l₂:=v))
  have drop (l : List K) : Feasible [a,1,1] (l++u) → Feasible [a,1,1] u := by
    induction l with
    | nil => exact fun x => x
    | cons p l ih => exact fun x => ih (Feasible.tail x)
  have hs := h u (fun p hp => pos p (List.mem_append_left v hp)) (drop v fg)
  have r := hs right
  have s := hs left
  have t := hs fast
  simp only [speeds] at r s t
  grind

omit [DecidableLE K] [DecidableLT K] in
theorem scale (x : K) (cs : List K) : mass (cs.map (x*·)) = x * mass cs := by
  induction cs with
  | nil => simp [mass,tot]; grind
  | cons s cs ih =>
    simp only [mass,tot,List.map_cons,id] at *
    grind

def ExactOne (cs l : List K) : Prop :=
  Feasible cs l ∧ ∀ r : K, r < 1 → ¬ Feasible (cs.map (r*·)) l

theorem saturated {cs l : List K} (ok : Feasible cs l) (eq : mass l = mass cs)
    (pos : 0 < mass cs) : ExactOne cs l := by
  refine ⟨ok,?_⟩
  intro r hr fit
  have vol := volume fit
  rw [scale,eq] at vol
  have := OrderedRing.mul_lt_mul_of_pos_left hr pos
  grind

-- Explicit scheduler arguments: speeds, count, total work, optimum, prefix.
theorem announced (sup : HasSuprema K) :
    ∃ b : K, Root b ∧ (∀ y, Root y → y=b) ∧ rationalBound < b ∧ b < upperBracket ∧
      ∀ t : K, t < b → ∀ n : Nat, ∃ d : K, 1 < d ∧
        (∀ i : Slot n, 0 < d * size (small b) b i) ∧
        let cs := (caps (small b) b n).map (d*·)
        ∀ P : List K → Nat → K → K → List K → Slot n, ∃ l,
          l.length = 9+n ∧ (∀ w ∈ l, 0 < w) ∧ mass l = mass cs ∧ ExactOne cs l ∧
          ∃ i, t*(d*size (small b) b i) < ledger (P cs (9+n) (mass cs) 1) [] l i := by
  obtain ⟨b,r,u,lo,hi,ok,_⟩ := endpoint sup
  refine ⟨b,r,u,lo,hi,?_⟩
  intro t lt n
  obtain ⟨d,grow,pos,witness⟩ := full ok lt n
  refine ⟨d,grow,pos,?_⟩
  intro cs P
  obtain ⟨l,len,p,eq,f,bad⟩ := witness (P cs (9+n) (mass cs) 1)
  refine ⟨l,len,p,eq,saturated f eq ?_,bad⟩
  rw [←eq]
  cases l with
  | nil => simp at len; omega
  | cons x xs =>
    obtain ⟨px,ps⟩ := List.forall_mem_cons.mp p
    have nn := tot_nonneg (f:=id) (l:=xs) (fun w mw => by have := ps w mw; simp; grind)
    change 0 < x + tot id xs
    grind

-- The rational results can be applied to a concrete field in Std.
example : Range (rationalBound : Rat) := rationalOK
#check Stretch.Trap.compact (K:=Rat)
#check Stretch.Trap.rational_all_counts (K:=Rat) (n:=4)
#print axioms equalPair
#print axioms equalPairCuts
#print axioms announced

-- Discharge the square-root side condition from the *same* completeness hypothesis.
omit [DecidableLE K] [DecidableLT K] in
theorem sqrtTwo (sup : HasSuprema K) : ∃ s : K, 0 < s ∧ s*s = 2 := by
  let S := fun x : K => 1 ≤ x ∧ x ≤ 2 ∧ x*x ≤ 2
  obtain ⟨s,ub,lub⟩ := sup S ⟨1,by unfold S; grind⟩ ⟨2,fun _ h => h.2.1⟩
  have hs := ub 1 (by unfold S; grind)
  have us := lub 2 (fun _ h => h.2.1)
  have gap {x y : K} (a : 1 ≤ x) (b : x ≤ y) (c : y ≤ 2) :
      0 ≤ y*y-x*x ∧ y*y-x*x ≤ 4*(y-x) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 0 ≤ y+x by grind) (show 0 ≤ y-x by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left (show y+x ≤ 4 by grind) (show 0 ≤ y-x by grind)
    grind
  let t := s+(2-s*s)/5
  have link : 5*(t-s)=2-s*s := by unfold t; grind
  refine ⟨s,by grind,?_⟩
  by_cases low : s*s < 2
  · have := gap hs us (by grind)
    have st : s ≤ t := by unfold t; grind
    have ut : t ≤ 2 := by unfold t; grind
    have := gap hs st ut
    have := ub t ⟨by grind only,ut,by grind only⟩
    grind only
  by_cases high : 2 < s*s
  · have := gap (by grind) hs us
    have ts : t ≤ s := by unfold t; grind
    have lt : 1 ≤ t := by unfold t; grind
    have := gap lt ts us
    have gt : 2 < t*t := by grind only
    have := lub t (by
      intro x h
      by_cases a : x ≤ t
      · exact a
      have := gap lt (show t ≤ x by grind) h.2.1
      have := h.2.2
      grind)
    grind only
  grind

theorem pairAndFailure (sup : HasSuprema K) :
    ∃ s : K, 0 < s ∧ s*s = 2 ∧ (∀ a : K, 0 < a → Solved a s 1) ∧
      (∃ a c : K, 0 < a ∧ a ≤ 1 ∧ 1 ≤ c ∧ ¬ Solved a s c) := by
  obtain ⟨s,ps,sq⟩ := sqrtTwo sup
  exact ⟨s,ps,sq,fun _ pa => equalPair ps sq pa, counterexample ps sq⟩

#print axioms sqrtTwo
#print axioms pairAndFailure
-- Normalize back to one fixed capacity vector, even when the announcements
-- are exposed. The simulated policy is fed the rescaled history on each call.
omit [DecidableLE K] [DecidableLT K] in
theorem scaleFit {c l : List K} {r : K} (pr : 0 < r) (f : Feasible c l) :
    Feasible (c.map (r*·)) (l.map (r*·)) := by
  obtain ⟨bs,h⟩ := f
  let g : Bin K → Bin K := fun z => ⟨r*z.s,z.jobs.map (r*·)⟩
  refine ⟨bs.map g,?_,?_,?_,?_⟩
  · simpa only [List.map_map,Function.comp_def,g] using h.caps_eq.map (r*·)
  · simpa only [List.flatMap_map,List.map_flatMap,g] using h.jobs_eq.map (r*·)
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    simp only [g,scale]
    exact OrderedRing.mul_le_mul_of_nonneg_left (h.fit w hw) (by grind)
  intro z hz q hq
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  have := OrderedRing.mul_le_mul_of_nonneg_left (h.nonneg w hw p hp) (show 0 ≤ r by grind)
  grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K] in
theorem scaleLedger {n : Nat} (r : K) (A : List K → Slot n) (h l : List K) (i : Slot n) :
    ledger A (h.map (r*·)) (l.map (r*·)) i =
      r * ledger (fun u => A (u.map (r*·))) h l i := by
  induction l generalizing h with
  | nil => simp [ledger]; grind
  | cons p l ih =>
    have := ih (h++[p])
    simp only [List.map_cons,ledger,List.map_append,List.map_nil] at this ⊢
    grind

theorem fixedAnnouncements (sup : HasSuprema K) :
    ∃ b : K, Root b ∧ rationalBound < b ∧ b < upperBracket ∧
      ∀ n : Nat, (∀ i : Slot n, 0 < size (small b) b i) ∧
        let cs := caps (small b) b n
        ∀ P : List K → Nat → K → K → List K → Slot n, ∀ t : K, t < b → ∃ l,
          l.length = 9+n ∧ (∀ w ∈ l, 0 < w) ∧ mass l = mass cs ∧ ExactOne cs l ∧
          ∃ i, t*size (small b) b i < ledger (P cs (9+n) (mass cs) 1) [] l i := by
  obtain ⟨b,root,_,lo,hi,ok,all⟩ := endpoint sup
  refine ⟨b,root,lo,hi,fun n => ⟨(all n).1,?_⟩⟩
  intro cs P t lt
  let A := P cs (9+n) (mass cs) 1
  obtain ⟨d,hd,_,w⟩ := full ok lt n
  let r := d⁻¹
  have rd : r*d=1 := Field.inv_mul_cancel (by grind)
  have pr : 0 < r := by
    by_cases le : r ≤ 0
    · have := OrderedRing.mul_le_mul_of_nonneg_left le (show 0 ≤ d by grind)
      grind
    grind
  obtain ⟨l,len,pos,eq,fit,i,bad⟩ := w (fun z => A (z.map (r*·)))
  have cancel : ((cs.map (d*·)).map (r*·)) = cs := by
    have key : (fun x : K => r*(d*x)) = id := by funext x; simp only [id]; grind
    simp only [List.map_map,Function.comp_def,key,List.map_id]
  have tocs := scaleFit pr fit
  change Feasible ((cs.map (d*·)).map (r*·)) _ at tocs
  rw [cancel] at tocs
  have massEq : mass (l.map (r*·)) = mass cs := by
    rw [scale,eq,←scale,cancel]
  have positive (x : K) (hx : x ∈ l.map (r*·)) : 0 < x := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact OrderedRing.mul_pos pr (pos p hp)
  refine ⟨l.map (r*·),by simp [len],positive,massEq,saturated tocs massEq ?_,i,?_⟩
  · rw [←massEq]
    have nonempty : l.map (r*·) ≠ [] := by simp; intro h; rw [h] at len; simp at len; omega
    generalize l.map (r*·) = ls at nonempty positive ⊢
    cases ls with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨p0,ps0⟩ := List.forall_mem_cons.mp positive
      have := tot_nonneg (f:=id) (l:=ps) (fun x m => by have := ps0 x m; simp; grind)
      change 0 < p + tot id ps
      grind
  · have lower := OrderedRing.mul_lt_mul_of_pos_left bad pr
    have changeScale := scaleLedger r A [] l i
    have rewriteLoad : ledger A [] (l.map (r*·)) i = _ := changeScale
    change _ < ledger A [] (l.map (r*·)) i
    rw [rewriteLoad]
    have k : r*(t*(d*size (small b) b i)) = t*size (small b) b i := by grind
    rw [k] at lower
    exact lower

#print axioms fixedAnnouncements
end Corollaries
