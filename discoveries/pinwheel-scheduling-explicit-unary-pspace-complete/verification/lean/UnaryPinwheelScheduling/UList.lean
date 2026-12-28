import UnaryPinwheelScheduling.UStages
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
namespace Rows
variable {A B : Γ.X → Type} [∀ x, Indexer (A x)] [∀ x, Indexer (B x)]
variable {s : Γ.X → Sheet}
lemma sumCases {v : ∀ x, A x ⊕ B x} (hv : KeyR Γ v)
    (a : ∀ {Δ} (m : Map Δ Γ) (u : ∀ x, A (m x)), KeyR Δ u →
      (∀ x, v (m x) = .inl (u x)) → Rows Δ (fun x => s (m x)))
    (b : ∀ {Δ} (m : Map Δ Γ) (u : ∀ x, B (m x)), KeyR Δ u →
      (∀ x, v (m x) = .inr (u x)) → Rows Δ (fun x => s (m x))) : Rows Γ s := by
  refine ⟨R.sumCases hv (fun m u h e => (a m u h e).len)
    (fun m u h e => (b m u h e).len),?_⟩
  intro Δ m i j hi hj
  have r : R Δ (fun x => if occ (s (m x)) (i x) (j x) then 1 else 0) := by
    have t : KeyR Δ (fun x => v (m x)) := hv.up m
    apply R.sumCases t
    · intro Θ w u h e
      exact ((a (m.comp w) u h e).read (.refl _) (hi.up w) (hj.up w)).ite (k 1) (k 0)
    · intro Θ w u h e
      exact ((b (m.comp w) u h e).read (.refl _) (hi.up w) (hj.up w)).ite (k 1) (k 0)
  exact r.nz.congr fun _ => by simp
lemma finiteCases {D : Type} [Fintype D] [Indexer D] {v : Γ.X → D} (hv : KeyR Γ v)
    (a : ∀ {Δ} (m : Map Δ Γ) (d : D), (∀ x, v (m x) = d) → Rows Δ (fun x => s (m x))) :
    Rows Γ s := by
  suffices ∀ l : Finset D, ∀ {Δ} (m : Map Δ Γ), (∀ x, v (m x) ∈ l) →
      Rows Δ (fun x => s (m x)) from this .univ (.refl _) (fun _ => Finset.mem_univ _)
  intro l
  induction l using Finset.induction_on with
  | empty =>
    intro Δ m h
    exact (nil _).congr fun x => (Finset.notMem_empty _ (h x)).elim
  | @insert d l hd ih =>
    intro Δ m h
    apply Rows.split ((hv.up m).eq (k (indexKey d)))
    · intro Θ u e
      exact a (m.comp u) d (fun x => inj (e x))
    · intro Θ u e
      exact ih (m.comp u) (fun x => (Finset.mem_insert.mp (h (u x))).resolve_left
        (fun z => e x (congrArg indexKey z)))
variable [∀ x, Fintype (A x)]
lemma lsFlat (h : Dom Γ A) {f : ∀ x, A x → Sheet}
    (p : ∀ {Δ} (m : Map Δ Γ) (v : ∀ x, A (m x)), KeyR Δ v →
      Rows Δ (fun x => f (m x) (v x))) :
    Rows Γ (fun x => (ls (A x)).flatMap (f x)) := by
  apply Rows.flat (h.card.congr (by simp [ls,values]))
  intro Δ m i hi e
  apply p m
  let a : ∀ x, Fin (Fintype.card (A (m x))) :=
    fun x => ⟨i x,by simpa [ls,values] using e x⟩
  apply ((h.up m).unrank a hi).congr
  intro x
  simp [ls,values,a]
end Rows
end Loop.U
#print axioms Loop.U.Rows.lsFlat
