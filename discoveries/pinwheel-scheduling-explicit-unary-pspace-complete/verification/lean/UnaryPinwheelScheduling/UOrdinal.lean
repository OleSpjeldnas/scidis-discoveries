import UnaryPinwheelScheduling.UFiber
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

variable {A : Γ.X → Type} [∀ x, Indexer (A x)] [∀ x, Fintype (A x)]
lemma Dom.unique (h : Dom Γ A) (a : ∀ x, A x) {P : ∀ x, A x → Prop}
    (p : Check Γ A P) (e : ∀ x v, P x v ↔ v = a x) : KeyR Γ a := by
  apply (h.total (F:=fun x v => if P x v then indexKey v else 0)
    (fun m v hv => (p m v hv).ite hv (k 0))).congr
  intro x
  rw [Finset.sum_eq_single (a x)]
  · rw [ite_eq_left ((e _ _).mpr rfl)]
  · intro b _ hb
    exact ite_eq_right (fun t => hb ((e _ _).mp t))
  · simp
lemma Dom.ord (h : Dom Γ A) {n : Γ.X → ℕ} (e : ∀ x, Fin (n x) ≃ A x)
    (s : ∀ x, StrictMono (fun i => indexKey (e x i))) {a : ∀ x, A x} (ha : KeyR Γ a) :
    R Γ (fun x => ((e x).symm (a x)).val) := by
  apply (h.sub (P:=fun x v => indexKey v < indexKey (a x))
    (fun m _ hv => hv.lt (ha.up m))).card.congr
  intro x
  rw [← Fin.card_Iio,← Finset.card_univ]
  apply Finset.card_bij (fun v _ => (e x).symm v.val)
  · intro v _
    exact Finset.mem_Iio.mpr ((s x).lt_iff_lt.mp (by simpa using v.property))
  · exact fun _ _ _ _ q => Subtype.ext ((e x).symm.injective q)
  · intro i hi
    have q := s x (Finset.mem_Iio.mp hi)
    exact ⟨⟨e x i,by simpa using q⟩,Finset.mem_univ _,(e x).symm_apply_apply _⟩
lemma Dom.atOrd (h : Dom Γ A) {n : Γ.X → ℕ} (e : ∀ x, Fin (n x) ≃ A x)
    (s : ∀ x, StrictMono (fun i => indexKey (e x i))) (i : ∀ x, Fin (n x))
    (hi : R Γ (fun x => (i x).val)) : KeyR Γ (fun x => e x (i x)) := by
  apply h.unique _ (P:=fun x v => ((e x).symm v).val = (i x).val)
  · intro Δ m v hv
    exact ((h.up m).ord (fun x => e (m x)) (fun x => s _) hv).eq (hi.up m)
  · intro x v
    rw [← Fin.ext_iff,Equiv.symm_apply_eq]
lemma Dom.rank (h : Dom Γ A) {a : ∀ x, A x} (ha : KeyR Γ a) :
    R Γ (fun x => (Canon.rank _ (a x)).val) :=
  h.ord (fun x => (Canon.rank (A x)).symm) (fun _ => increasing _) ha
lemma Dom.unrank (h : Dom Γ A) (i : ∀ x, Fin (Fintype.card (A x)))
    (hi : R Γ (fun x => (i x).val)) : KeyR Γ (fun x => (Canon.rank (A x)).symm (i x)) :=
  h.atOrd (fun x => (Canon.rank (A x)).symm) (fun _ => increasing _) i hi

lemma fixedDom (Γ : Ctx) (B : Type) [Indexer B] [Fintype B] : Dom Γ (fun _ => B) := by
  refine ⟨⟨_,k (Finset.univ.sup (indexKey (α:=B)) + 1),fun _ v =>
    Nat.lt_succ_of_le (Finset.le_sup (f:=indexKey) (Finset.mem_univ v))⟩,?_⟩
  intro Δ m i hi
  suffices ∀ s : Finset B, Tst Δ (fun x => ∃ a ∈ s, indexKey a = i x) by
    exact (this Finset.univ).congr (fun _ => by simp [Hit])
  intro s
  induction s using Finset.induction_on with
  | empty => exact (k 0).nz.congr (fun _ => by simp)
  | @insert a s ha ih =>
    exact (((k (indexKey a)).eq hi).or ih).congr (fun _ => by simp)

end Loop.U
#print axioms Loop.U.Dom.unrank
