import UnaryPinwheelScheduling.UClean
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}
open Guard
variable {I J : Γ.X → Type} [∀ x, Fintype (I x)] [∀ x, Fintype (J x)]
  [∀ x, Indexer (I x)] [∀ x, Indexer (J x)]
variable (a : Dom Γ I) (b : Dom Γ J) {j : ∀ x, J x}

def generated {I J : Type} [Fintype I] [Fintype J] [Indexer I] [Indexer J] (j : J)
    (q : Req I) := testsOf (Guard.emit j q)
include a b
lemma Dom.nR : R Γ (fun x => N (I x) (J x)) := a.card.cn b.card
lemma Dom.gateR (hj : KeyR Γ j) : KeyR Γ (fun x => gate (I x) (j x)) :=
  (a.card.add a.card).add (b.rank hj)
lemma Dom.wireR {v : ∀ x, I x ⊕ I x} (hv : KeyR Γ v) :
    KeyR Γ (fun x => wire (J x) (v x)) := by
  apply R.sumCases hv
  · intro Δ m y hy e
    simp only [e]
    exact (a.up m).rank hy
  · intro Δ m y hy e
    simp only [e]
    exact (a.card.up m).add ((a.up m).rank hy)
lemma Dom.pinRows (hj : KeyR Γ j) {v : ∀ x, I x ⊕ I x} (hv : KeyR Γ v)
    {z : Γ.X → Bool} (hz : Tst Γ (fun x => z x = true)) :
    Rows Γ (fun x => generated (j x) (.pin (v x) (z x))) := by
  simp only [generated,Guard.emit,testsOf,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply cleanRows (a.nR b) ((k 2).mul (a.gateR b hj))
  apply CleanL.cons (emptyL _ _)
  have t := (k 2).mul (a.wireR b hv)
  apply (hz.ite (t.add (k 1)) t).congr
  intro x
  dsimp only; split_ifs <;> rfl
lemma Dom.banRows (hj : KeyR Γ j) :
    Rows Γ (fun x => generated (j x) (.ban : Req (I x))) := by
  simp only [generated,Guard.emit,testsOf,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply cleanRows (a.nR b) ((k 2).mul (a.gateR b hj))
  exact emptyL _ _
lemma Dom.copyRows (hj : KeyR Γ j) {u v : ∀ x, I x} (hu : KeyR Γ u) (hv : KeyR Γ v) :
    Rows Γ (fun x => generated (j x) (.copy (u x) (v x))) := by
  simp only [generated,Guard.emit,testsOf,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have t := (k 2).mul (a.gateR b hj)
  have f := (k 2).mul (a.rank hu)
  have g := (k 2).mul (a.card.add (a.rank hv))
  apply Rows.append
  · apply cleanRows (a.nR b) t
    apply CleanL.cons
    · apply CleanL.cons (emptyL _ _)
      exact g.add (k 1)
    · exact f
  · apply cleanRows (a.nR b) t
    apply CleanL.cons
    · apply CleanL.cons (emptyL _ _)
      exact g
    · exact f.add (k 1)
end Loop.U
#print axioms Loop.U.Dom.copyRows
