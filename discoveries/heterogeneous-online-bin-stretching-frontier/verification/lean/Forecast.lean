import Complete
open Lean.Grind Std
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace Stretch.Trap
open Lower Lower.Lane
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] [DecidableLE K] [DecidableLT K]
variable {a b c x y z p q t u v w A B C U : K} {d e f g h k : K} {past js : List K}

variable {n : Nat}

theorem monotone (P : List K → Slot n) (i : Slot n)
    (l : List K) (hl : ∀ w ∈ l, 0 < w) :
    ledger P past js i ≤ ledger P past (js++l) i := by
  induction js generalizing past with
  | nil =>
    simp only [ledger,List.nil_append]
    induction l generalizing past with
    | nil => simp [ledger]
    | cons p l ih =>
      obtain ⟨pp,pl⟩ := List.forall_mem_cons.mp hl
      have := ih (past:=past++[p]) pl
      rw [ledger]; grind
  | cons p js ih =>
    have := ih (past:=past++[p])
    simp only [ledger,List.cons_append]; grind

-- The announced length and work are independent of all online choices.
-- Here m=3+n and the common length is m+6.
theorem full (hb : Range b) (lt : t < b) (n : Nat) :
    ∃ d : K, 1 < d ∧
      (∀ i : Slot n, 0 < d * size (small b) b i) ∧
      ∀ P : List K → Slot n, ∃ l, l.length = 9+n ∧
        (∀ w ∈ l, 0 < w) ∧
        mass l = mass ((caps (small b) b n).map (d*·)) ∧
        Feasible ((caps (small b) b n).map (d*·)) l ∧
        ∃ i, t * (d * size (small b) b i) < ledger P [] l i := by
  let d := 1+(b-t)/2
  have hd : 1 < d := by unfold d; grind
  have ltd : t*d < b := by
    have r := hb
    unfold Range at r
    have := OrderedRing.mul_lt_mul_of_pos_left (show t < 2 by grind)
      (show 0 < b-t by grind)
    unfold d; grind
  obtain ⟨sa,_,bc,_⟩ := geometry hb
  have positive : ∀ i : Slot n, 0 < size (small b) b i := by
    intro i
    cases i with
    | original j => cases j <;> simp only [size,speeds] <;> grind
    | extra j => simp only [size]; grind
  refine ⟨d,hd,?_,?_⟩
  · intro i
    have := positive i
    have := OrderedRing.mul_lt_mul_of_pos_left hd this
    grind
  intro P
  obtain ⟨_,js,len,pos,fit,i,hit⟩ := all_counts hb P
  have ok : ∀ w ∈ caps (small b) b n, 0 < w := by
    intro w m
    simp only [caps,List.mem_cons,List.mem_replicate] at m
    rcases m with rfl|rfl|rfl|⟨_,rfl⟩ <;> grind
  obtain ⟨l,nl,pl,vl,packed⟩ := complete hd fit (by simp [caps]) ok (6-js.length)
  refine ⟨js++l,?_,?_,vl,packed,i,?_⟩
  · simp [caps] at nl
    rw [List.length_append]; omega
  · intro w m
    rcases List.mem_append.mp m with h|h
    · exact pos _ h
    exact pl _ h
  have := monotone (js:=js) (past:=[]) P i l pl
  have := OrderedRing.mul_lt_mul_of_pos_left ltd (positive i)
  grind

#print axioms full
end Stretch.Trap
