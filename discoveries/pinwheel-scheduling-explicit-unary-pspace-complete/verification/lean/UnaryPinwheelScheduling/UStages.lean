import UnaryPinwheelScheduling.UClause
import UnaryPinwheelScheduling.UJobs
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

variable {r s n : Γ.X → ℕ}
lemma R.cn (a : R Γ r) (b : R Γ s) : R Γ (fun x => cnfN (r x) (s x)) := (a.add a).add b
lemma R.stage1 (a : R Γ n) : Rows Γ (fun x => segListRows (stage1Segs (n x))) := by
  simp only [stage1Segs,segListRows,List.flatMap_map,CalendarSeg.rows]
  apply Rows.finFlat a
  intro Δ m v hv
  apply Digits.test (a.up m)
  have b := (k 2).mul hv
  exact Digits.cons b (Digits.cons (b.add (k 1)) (Digits.nil _))
lemma R.stage3 (a : R Γ r) (b : R Γ s) :
    Rows Γ (fun x => segListRows (stage3Segs (r x) (s x))) := by
  simp only [stage3Segs,segListRows,List.flatMap_map,CalendarSeg.rows]
  apply Rows.finFlat a
  intro Δ m v hv
  apply ((a.cn b).up m).updateRows
  exact hv
lemma R.stage4 (a : R Γ r) (b : R Γ s) :
    Rows Γ (fun x => segListRows (stage4Segs (r x) (s x))) := by
  simp only [stage4Segs,segListRows,List.flatMap_assoc,List.flatMap_cons,List.flatMap_nil,
    CalendarSeg.rows,List.append_nil]
  apply Rows.finFlat a
  intro Δ m v hv
  have f := (k 2).mul hv
  have g := (k 2).mul ((a.up m).add hv)
  apply Rows.append
  · apply Digits.test ((a.cn b).up m)
    exact Digits.cons f (Digits.cons (g.add (k 1)) (Digits.nil _))
  · apply Digits.test ((a.cn b).up m)
    exact Digits.cons (f.add (k 1)) (Digits.cons g (Digits.nil _))
lemma R.stage5 (a : R Γ r) (b : R Γ s) :
    Rows Γ (fun x => segListRows (stage5Segs (r x) (s x))) := by
  simp only [stage5Segs,segListRows,List.flatMap_map,CalendarSeg.rows]
  apply Rows.finFlat (a.add b)
  intro Δ m v hv
  apply ((a.cn b).up m).updateRows
  exact (a.up m).add hv

def testsOf {n : ℕ} (l : List (Clause n)) : Sheet := l.flatMap clauseTestRows
variable {F : ∀ x, CNFRelation (r x) (s x)}
lemma bodyRows (a : R Γ r) (b : R Γ s) (q : Rows Γ (fun x => testsOf (F x).clauses)) :
    Rows Γ (fun x => segListRows (calendarBodySegs (F x))) := by
  have u : Rows Γ (fun x => segListRows (stage2Segs (F x))) := by
    simp only [segListRows,stage2Segs,List.flatMap_map,CalendarSeg.rows]
    exact q
  apply ((((((a.cn b).stage1.append u).append (a.stage3 b)).append (a.stage4 b)).append
    (a.stage5 b)).append (a.cn b).padRows).congr
  intro x
  simp only [calendarBodySegs,segListRows,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,CalendarSeg.rows,List.append_nil]
lemma Rows.height {n : Γ.X → ℕ} {S : ∀ x, List (CalendarSeg (n x))}
    (h : Rows Γ (fun x => segListRows (S x))) : R Γ (fun x => segListLen (S x)) :=
  h.len.congr (fun _ => length_segListRows _)
lemma allRows (a : R Γ r) (b : R Γ s) (q : Rows Γ (fun x => testsOf (F x).clauses)) :
    Rows Γ (fun x => segListRows (calendarSegsOfCNF (F x))) := by
  have p := bodyRows a b q
  apply Rows.split ((p.height.mod (k 2)).eq (k 1))
  · intro Δ m e
    exact (p.up m).congr fun x => by simp only [calendarSegsOfCNF,ite_eq_left (e x)]
  · intro Δ m e
    apply ((p.append (a.cn b).padRows).up m).congr
    intro x
    simp only [calendarSegsOfCNF,ite_eq_right (e x),segListRows,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,CalendarSeg.rows,List.append_nil]
lemma boardFromTests (a : R Γ r) (b : R Γ s) (q : Rows Γ (fun x => testsOf (F x).clauses)) :
    Calendar Γ (fun x => calendarOfCNF (F x)) := by
  have p := allRows a b q
  have d := a.cn b
  refine ⟨p.height, (d.topV.add d.big).add (k 2),((k 2).mul d).add (k 2),?_,?_⟩
  · intro Δ m i hi
    have n := d.up m
    have t := (k 2).mul n
    exact (hi.lt n).ite (k 1) ((hi.lt t).ite (k 2) ((hi.eq t).ite n.big (n.big.add (k 1))))
  · intro Δ m i j hi hj
    apply (p.read m (i:=fun x => (i x).val) hi hj).congr
    intro x
    apply occ_good
end Loop.U
#print axioms Loop.U.boardFromTests
