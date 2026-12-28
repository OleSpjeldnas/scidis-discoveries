import UnaryPinwheelScheduling.UContext
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

open Machine Guard
variable (Q A G : Type) [Fintype Q] [Fintype A] [Fintype G] (c d : ℕ)
lemma machineWidth : R input (width c d) :=
  ((k c).mul (((length input).add (k 1)).pow d)).add (k 1)
lemma numKeys : R input (fun v => num (Key (width c d v) Q A G)) := by
  have w := machineWidth c d
  simp only [num,Key,Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact (k _).add ((w.mul (k _)).add ((w.mul (k _)).add ((w.mul (k _)).add (w.mul (k _)))))
lemma numVertices : R input (fun v => num (Vertex (width c d v) Q A G)) := by
  simp only [num,Vertex,Key,Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have h := numKeys Q A G c d
  refine R.add ?_ (h.add (k 1))
  simpa only [num,Key,Slot,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using h
lemma numSelectors : R input (fun v => num (Choice (width c d v) Q A G)) := by
  simp only [num,Choice,Fintype.card_prod,Fintype.card_fin]
  exact (k _).mul ((numKeys Q A G c d).add (k 1))
lemma numVariables : R input (fun v => cnfN (num (Vertex (width c d v) Q A G))
    (num (Choice (width c d v) Q A G))) := by
  have h := numVertices Q A G c d
  exact (h.add h).add (numSelectors Q A G c d)
variable {Q A G} [DecidableEq Q] [DecidableEq A] [DecidableEq G]
  [Indexer Q] [Indexer A] [Indexer G] [Nonempty Q] (M : Program Q A G)
include M
theorem boardWidth : R input (fun v => (Loop.board M c d v).width) := by
  have a := (((k 20).mul (numVariables Q A G c d)).add (k 10)).add (k 10)
  exact (a.add ((k 10).mul a)).add (k 2)
theorem boardRowSize : R input (fun v => (Loop.board M c d v).rowSize) :=
  ((k 2).mul (numVariables Q A G c d)).add (k 2)
theorem boardAscents (m : Map Γ input) (i : ∀ x, Fin (Loop.board M c d (m x)).rowSize)
    (h : R Γ (fun x => (i x).val)) :
    R Γ (fun x => (Loop.board M c d (m x)).ascents (i x)) := by
  have n := (numVariables Q A G c d).up m
  have b := (k 2).mul n
  have l := (k 10).mul ((((k 20).mul n).add (k 10)).add (k 10))
  exact (h.lt n).ite (k 1) ((h.lt b).ite (k 2) ((h.eq b).ite l (l.add (k 1))))
end Loop.U
#print axioms Loop.U.boardAscents
