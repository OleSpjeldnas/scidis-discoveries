import UnaryPinwheelScheduling.Cost
open UnaryPinwheel Guard
noncomputable section
namespace Machine
set_option linter.unusedSectionVars false
open scoped Classical
variable {Q A G : Type} [Fintype Q] [Fintype A] [Fintype G] {p : ℕ}
  [DecidableEq Q] [DecidableEq A] [DecidableEq G] [Canon.Indexer Q] [Canon.Indexer A] [Canon.Indexer G]
variable (M : Program Q A G) (v : Word) (hp : 0 < p)
variable [Nonempty Q] {L : Word → Prop} {c d : ℕ}

def transform (c d : ℕ) (v : Word) := PolyBridge.reduce (source M c d v)
def Explicit (w : Word) := ∃ l, decodeUnary w = some l ∧ l ≠ [] ∧ (∀ i ∈ l, 0 < i) ∧ encodeUnary l = w

theorem transform_explicit (c d : ℕ) : Explicit (transform M c d v) := by
  have h := decodeUnary_dailyToPinwheelWord
    (PolyBridge.Free.ordinary (calendarOfCNF (source M c d v)))
  exact ⟨_,h,decodeUnary_sound _ _ h⟩

theorem transform_small (c d : ℕ) :
    PolyBridge.Small List.length (fun v => (transform M c d v).length) := by
  obtain ⟨e,h⟩ := PolyBridge.reduction
  exact (source_bound M c d).chain ⟨e,fun w => (h (source M c d w)).2⟩

theorem transform_correct (h : Decides M L c d) : L v ↔ PW (transform M c d v) := by
  obtain ⟨b,⟨t,ht,hu⟩,hb⟩ := h v
  have g : Halts M v (width c d v) b := ⟨t,ht,fun i hi => Nat.le_succ_of_le (hu i hi)⟩
  exact hb.symm.trans ((machine_cycle M v (pos c d v) g).symm.trans
    (PolyBridge.Free.cycle_iff_word (source M c d v)))

theorem polynomial_length {L : Word → Prop} (h : PSPACE L) :
    ∃ (f : Word → Word) (e : ℕ), ∀ v, (L v ↔ PW (f v)) ∧ Explicit (f v) ∧
      (f v).length ≤ (v.length+2)^e := by
  obtain ⟨Q,A,G,iQ,iA,iG,M,c,d,hd⟩ := h
  let : Canon.Indexer Q := ⟨fun x => (Fintype.equivFin Q x).val,Fin.val_injective.comp (Fintype.equivFin Q).injective⟩
  let : Canon.Indexer A := ⟨fun x => (Fintype.equivFin A x).val,Fin.val_injective.comp (Fintype.equivFin A).injective⟩
  let : Canon.Indexer G := ⟨fun x => (Fintype.equivFin G x).val,Fin.val_injective.comp (Fintype.equivFin G).injective⟩
  let : Nonempty Q := ⟨M.init⟩
  obtain ⟨e,he⟩ := transform_small M c d
  exact ⟨transform M c d,e,fun w => ⟨transform_correct M w hd,transform_explicit M w c d,he w⟩⟩
end Machine
#print axioms Machine.transform_correct
#print axioms Machine.polynomial_length
