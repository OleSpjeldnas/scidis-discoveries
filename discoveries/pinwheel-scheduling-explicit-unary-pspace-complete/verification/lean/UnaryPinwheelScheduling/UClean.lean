import UnaryPinwheelScheduling.UList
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
lemma Digits.split {l : Γ.X → List ℕ} {P : Γ.X → Prop} (p : Tst Γ P)
    (a : ∀ {Δ} (m : Map Δ Γ), (∀ x, P (m x)) → Digits Δ (fun x => l (m x)))
    (b : ∀ {Δ} (m : Map Δ Γ), (∀ x, ¬ P (m x)) → Digits Δ (fun x => l (m x))) :
    Digits Γ l := by
  refine ⟨R.split p (fun m e => (a m e).len) (fun m e => (b m e).len),?_⟩
  intro Δ m i hi
  apply R.split (p.up m)
  · intro Θ u e; exact (a (m.comp u) e).read (.refl _) (hi.up u)
  · intro Θ u e; exact (b (m.comp u) e).read (.refl _) (hi.up u)
lemma Digits.mem {l : Γ.X → List ℕ} (hl : Digits Γ l) {a : Γ.X → ℕ} (ha : R Γ a) :
    Tst Γ (fun x => a x ∈ l x) := by
  apply ((fin hl.len).ex (P:=fun x i => value (l x) i.val = a x) ?_).congr
  · intro x
    constructor
    · rintro ⟨⟨i,b⟩,e⟩
      simp [← e,value,b]
    · intro h
      obtain ⟨i,b,e⟩ := List.getElem_of_mem h
      exact ⟨⟨i,b⟩,by simp [value,b,e]⟩
  · intro Δ m i hi
    exact (hl.read m (i:=fun x => (i x).val) hi).eq (ha.up m)
variable {n : Γ.X → ℕ}
def CleanL (Γ : Ctx) {n : Γ.X → ℕ} (l : ∀ x, List (Fin (n x))) :=
  Digits Γ (fun x => (l x).dedup.map Fin.val)
lemma emptyL (Γ : Ctx) (n : Γ.X → ℕ) : CleanL Γ (fun x => ([] : List (Fin (n x)))) := by
  simp only [CleanL,List.dedup_nil,List.map_nil]
  exact Digits.nil _
lemma CleanL.cons {l : ∀ x, List (Fin (n x))} {a : ∀ x, Fin (n x)}
    (hl : CleanL Γ l) (ha : KeyR Γ a) : CleanL Γ (fun x => a x :: l x) := by
  unfold CleanL at *
  have p : Tst Γ (fun x => a x ∈ l x) := by
    apply (hl.mem (a:=fun x => (a x).val) ha).congr
    intro x
    simp [List.mem_map,Fin.val_inj]
  apply Digits.split p
  · intro Δ m e
    apply (hl.up m).congr
    intro x
    rw [List.dedup_cons_of_mem (e x)]
  · intro Δ m e
    apply (Digits.cons (ha.up m) (hl.up m)).congr
    intro x
    rw [List.dedup_cons_of_notMem (e x),List.map_cons]
    rfl

lemma cleanRows {a : ∀ x, Fin (2*n x)} {l : ∀ x, List (Fin (2*n x))}
    (hn : R Γ n) (ha : KeyR Γ a) (hl : CleanL Γ l) :
    Rows Γ (fun x => clauseTestRows (clean (a x) (l x))) := by
  apply Digits.test hn
  exact hl.cons ha
end Loop.U
#print axioms Loop.U.cleanRows
