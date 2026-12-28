import UnaryPinwheelScheduling.Work
import UnaryPinwheelScheduling.Executable
open UnaryPinwheel PolyBridge
namespace Loop
structure Transducer where
  length : Term Empty
  bit : Term Unit

namespace Transducer
variable (T : Transducer)
def count (v : Word) := eval v Empty.elim T.length
def output (v : Word) : Word :=
  (List.range (T.count v)).map (fun i => decide (eval v (fun _ => i) T.bit ≠ 0))
def work (v : Word) :=
  (run v Empty.elim T.length).work +
  ∑ i ∈ Finset.range (T.count v), (run v (fun _ => i) T.bit).work
theorem small : Small List.length T.work := by
  obtain ⟨B,h,k⟩ := poly T.length
  obtain ⟨C,g,l⟩ := poly T.bit
  have a := h.compose (List.length (α := Bool))
  have r := (Small.self (List.length (α := Bool))).add a
  have b := r.chain (g.compose (fun v : Word => v.length+B v.length))
  apply (a.add (a.mul b)).mono
  intro v
  have j := k v.length v Empty.elim le_rfl (fun i => i.elim)
  have w : T.count v ≤ B v.length := (cost _ _ _).trans j
  refine Nat.add_le_add j ?_
  apply (Finset.sum_le_card_nsmul _ _ (C (v.length + B v.length)) ?_).trans
  · simp only [Finset.card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ w
  · intro i hi
    have hi := Finset.mem_range.mp hi
    exact l _ _ _ (by omega) (fun _ => by omega)
end Transducer

def PolyTime (f : Word → Word) := ∃ T : Transducer, ∀ v, T.output v = f v
def Complete (L : Word → Prop) := Machine.PSPACE L ∧ ∀ A, Machine.PSPACE A →
  ∃ T : Transducer, Small List.length T.work ∧ ∀ v, A v ↔ L (T.output v)

open scoped Classical
open Machine
def CompilerTime := ∀ {Q A G : Type} [Fintype Q] [Fintype A] [Fintype G]
    [DecidableEq Q] [DecidableEq A] [DecidableEq G] [Canon.Indexer Q] [Canon.Indexer A] [Canon.Indexer G]
    [Nonempty Q] (M : Program Q A G) (c d : ℕ), PolyTime (compiler M c d)

theorem sufficient (h : CompilerTime) : Complete PW := by
  refine ⟨membership, fun L hL => ?_⟩
  obtain ⟨Q,A,G,iQ,iA,iG,M,c,d,hd⟩ := hL
  let : Canon.Indexer Q := ⟨fun x => (Fintype.equivFin Q x).val,Fin.val_injective.comp (Fintype.equivFin Q).injective⟩
  let : Canon.Indexer A := ⟨fun x => (Fintype.equivFin A x).val,Fin.val_injective.comp (Fintype.equivFin A).injective⟩
  let : Canon.Indexer G := ⟨fun x => (Fintype.equivFin G x).val,Fin.val_injective.comp (Fintype.equivFin G).injective⟩
  let : Nonempty Q := ⟨M.init⟩
  obtain ⟨T,ht⟩ := h M c d
  obtain ⟨e,he⟩ := compiler_spec M hd
  exact ⟨T,T.small,fun v => by rw [ht]; exact (he v).1⟩
end Loop
#print axioms Loop.Transducer.small
#print axioms Loop.sufficient
