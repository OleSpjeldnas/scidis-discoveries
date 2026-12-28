import UnaryPinwheelScheduling.UDigits
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

section
variable {n : ℕ} (cl : Clause n) (t : ℕ)
def digits := cl.lits.map Fin.val
def dipAt (l : List ℕ) (i : ℕ) := 10 * (value l i + 1) - 2
lemma dipAt_ok {i : ℕ} (h : i < cl.lits.length) :
    dipAt (digits cl) i = dipHour (cl.lits.get ⟨i,h⟩) := by
  simp [dipAt,digits,value,h,dipHour,normalHour]
def extra (n : ℕ) (l : List ℕ) (t : ℕ) :=
  (if t = 1 then topV n else dipAt l (t-2)) + bigL n + 1
lemma extra_ok (ht : t ≠ 0) (hb : t ≤ cl.lits.length + 1) :
    (clauseExtraRow cl t).2 = extra n (digits cl) t := by
  have hp := List.length_pos_of_ne_nil cl.hne
  unfold clauseExtraRow extra
  dsimp only
  rw [dite_eq_right ht]
  by_cases h : t = 1
  · rw [dite_eq_left h,ite_eq_left h]
    cases e : cl.lits
    · exact (cl.hne e).elim
    · rfl
  rw [dite_eq_right h,ite_eq_right h,dipAt_ok _ (show t-2 < cl.lits.length by omega)]
  by_cases w : t ≤ cl.lits.length
  · rw [dite_eq_left w]
  · rw [dite_eq_right w,dite_eq_left (show t = cl.lits.length + 1 by omega)]
    simp [show t-2 = cl.lits.length-1 by omega]
def lowAt (n : ℕ) (l : List ℕ) (t : ℕ) :=
  if t = 0 then topU n else if t ≤ l.length then dipAt l (t-1)
    else if t = l.length+1 then topU n else topU n + bigL n + 1
def highAt (n : ℕ) (l : List ℕ) (t : ℕ) :=
  if t = 0 then topV n else if t ≤ l.length+1 then extra n l t else topU n + bigL n + 2
lemma clauseRow (b : t < (clauseTestRows cl).length) :
    (clauseTestRows cl)[t] = normalSet n ∪ {lowAt n (digits cl) t, highAt n (digits cl) t} := by
  have le : (digits cl).length = cl.lits.length := List.length_map _
  simp only [clauseTestRows,List.getElem_map,List.getElem_range,lowAt,highAt,le]
  by_cases h : t = 0
  · simp [h,baseRow]
  rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
  by_cases w : t ≤ cl.lits.length
  · have a := w.trans (Nat.le_succ _)
    rw [dite_eq_left w,ite_eq_left w,ite_eq_left a,extra_ok _ _ h a,
      dipAt_ok _ (show t - 1 < cl.lits.length by omega)]
  rw [dite_eq_right w,ite_eq_right w]
  by_cases d : t = cl.lits.length + 1
  · rw [ite_eq_left d,ite_eq_left d,ite_eq_left d.le,extra_ok _ _ h d.le]
  · rw [ite_eq_right d,ite_eq_right d,ite_eq_right (show ¬ t ≤ cl.lits.length + 1 by omega)]
end
variable {n : Γ.X → ℕ} {l : Γ.X → List ℕ} {t : Γ.X → ℕ}
lemma Digits.dip (hl : Digits Γ l) (ht : R Γ t) :
    R Γ (fun x => dipAt (l x) (t x)) := (hl.read (.refl _) ht).hour.sub (k 2)
lemma Digits.test (hn : R Γ n) {cl : ∀ x, Clause (n x)}
    (hl : Digits Γ (fun x => digits (cl x))) : Rows Γ (fun x => clauseTestRows (cl x)) := by
  apply Rows.ofValid ((hl.len.add (k 3)).congr (by simp [digits,length_clauseTestRows]))
  intro Δ m i j hi hj e
  have a := hn.up m
  have d := hl.up m
  have z := hi.eq (k 0)
  have u := d.len.add (k 1)
  have lR : R Δ (fun x => lowAt (n (m x)) (digits (cl (m x))) (i x)) :=
    z.ite a.top ((hi.le d.len).ite (d.dip (hi.sub (k 1)))
      ((hi.eq u).ite a.top ((a.top.add a.big).add (k 1))))
  have rR : R Δ (fun x => highAt (n (m x)) (digits (cl (m x))) (i x)) :=
    z.ite a.topV ((hi.le u).ite
      ((((hi.eq (k 1)).ite a.topV (d.dip (hi.sub (k 2)))).add a.big).add (k 1))
      ((a.top.add a.big).add (k 2)))
  simp only [clauseRow,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  exact (a.normal hj).or ((hj.eq lR).or (hj.eq rR))
end Loop.U
#print axioms Loop.U.Digits.test
