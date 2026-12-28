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

variable {P : Γ.X → Prop} {f : Γ.X → ℕ}
lemma R.split (p : Tst Γ P)
    (a : ∀ {Δ} (m : Map Δ Γ), (∀ x, P (m x)) → R Δ (fun x => f (m x)))
    (b : ∀ {Δ} (m : Map Δ Γ), (∀ x, ¬ P (m x)) → R Δ (fun x => f (m x))) :
    R Γ f := by
  obtain ⟨t,ht⟩ := p
  obtain ⟨u,hu⟩ := a (proj (Γ:=Γ) (Subtype.val (p:=P))) (fun x => x.2)
  obtain ⟨v,hv⟩ := b (proj (Γ:=Γ) (Subtype.val (p:=fun x => ¬P x))) (fun x => x.2)
  change Term Γ.V at u v
  refine ⟨.cond t u v,fun x => ?_⟩
  rw [ev_cond,chooseNat]
  split
  · rename_i h
    exact hv ⟨x,fun e => (ht x).mpr e h⟩
  · rename_i h
    exact hu ⟨x,(ht x).mp h⟩

lemma R.witness {A : Γ.X → Type} (w : ∀ x, Nonempty (A x))
    (h : ∀ {Δ} (m : Map Δ Γ), (∀ x, A (m x)) → R Δ (fun x => f (m x))) : R Γ f :=
  h (Map.refl _) (fun x => Classical.choice (w x))

lemma Tst.guard {A : Γ.X → Type} {B : ∀ x, A x → Prop}
    (p : Tst Γ (fun x => Nonempty (A x)))
    (h : ∀ {Δ} (m : Map Δ Γ) (a : ∀ x, A (m x)), Tst Δ (fun x => B (m x) (a x)))
    (uniq : ∀ x, Subsingleton (A x)) :
    Tst Γ (fun x => ∃ a, B x a) := by
  obtain ⟨t,ht⟩ := p
  obtain ⟨u,hu⟩ := h (proj (Γ:=Γ) (@Sigma.fst Γ.X A)) Sigma.snd
  change Term Γ.V at u
  refine ⟨.cond t u (.lit 0),fun x => ?_⟩
  rw [ev_cond,chooseNat,ev_lit]
  split
  · rename_i e
    exact iff_of_false (by simp) (fun ⟨a,_⟩ => (ht x).mpr ⟨a⟩ e)
  · rename_i e
    obtain ⟨a⟩ := (ht x).mp e
    have z : eval (Γ.w x) (Γ.env x) u ≠ 0 ↔ B x a := hu ⟨x,a⟩
    rw [z]
    exact ⟨fun q => ⟨_,q⟩,fun ⟨b,q⟩ => (uniq x).elim b a ▸ q⟩

variable {A B : Γ.X → Type} [∀ x, Indexer (A x)] [∀ x, Indexer (B x)]
lemma R.sumCases {s : ∀ x, A x ⊕ B x} (hs : KeyR Γ s)
    (a : ∀ {Δ} (m : Map Δ Γ) (v : ∀ x, A (m x)), KeyR Δ v →
      (∀ x, s (m x) = .inl (v x)) → R Δ (fun x => f (m x)))
    (b : ∀ {Δ} (m : Map Δ Γ) (v : ∀ x, B (m x)), KeyR Δ v →
      (∀ x, s (m x) = .inr (v x)) → R Δ (fun x => f (m x))) : R Γ f := by
  apply R.split (hs.l.eq (k 0))
  · intro Δ m h
    have g (x : Δ.X) : ∃ v, s (m x) = .inl v := by
      specialize h x
      cases e : s (m x) with
      | inl v => exact ⟨_,rfl⟩
      | inr v =>
        rw [e] at h
        change (Nat.pair 1 (indexKey v)).unpair.1 = 0 at h
        simp at h
    choose v hv using g
    apply a m v _ hv
    exact (hs.r.up m).congr fun x => by rw [hv]; exact congrArg Prod.snd (Nat.unpair_pair ..)
  · intro Δ m h
    have g (x : Δ.X) : ∃ v, s (m x) = .inr v := by
      specialize h x
      cases e : s (m x) with
      | inr v => exact ⟨_,rfl⟩
      | inl v =>
        rw [e] at h
        change (Nat.pair 0 (indexKey v)).unpair.1 ≠ 0 at h
        simp at h
    choose v hv using g
    apply b m v _ hv
    exact (hs.r.up m).congr fun x => by rw [hv]; exact congrArg Prod.snd (Nat.unpair_pair ..)

lemma R.optCases {s : ∀ x, Option (A x)} (hs : KeyR Γ s)
    (a : ∀ {Δ} (m : Map Δ Γ), (∀ x, s (m x) = none) → R Δ (fun x => f (m x)))
    (b : ∀ {Δ} (m : Map Δ Γ) (v : ∀ x, A (m x)), KeyR Δ v →
      (∀ x, s (m x) = some (v x)) → R Δ (fun x => f (m x))) : R Γ f := by
  apply R.split (hs.eq (k 0))
  · intro Δ m h
    exact a m fun x => inj (h x)
  · intro Δ m h
    have g (x : Δ.X) : ∃ v, s (m x) = some v := by
      specialize h x
      cases e : s (m x) with
      | some v => exact ⟨_,rfl⟩
      | none => rw [e] at h; exact (h rfl).elim
    choose v hv using g
    apply b m v _ hv
    exact ((hs.up m).sub (k 1)).congr fun x => by rw [hv];rfl
lemma fstK {a : ∀ x, A x × B x} (h : KeyR Γ a) : KeyR Γ (fun x => (a x).1) :=
  h.l.congr fun _ => congrArg Prod.fst (Nat.unpair_pair ..)
lemma sndK {a : ∀ x, A x × B x} (h : KeyR Γ a) : KeyR Γ (fun x => (a x).2) :=
  h.r.congr fun _ => congrArg Prod.snd (Nat.unpair_pair ..)
variable {D : ∀ x, A x → Type} [∀ x a, Indexer (D x a)]
lemma fstS {a : ∀ x, Σ y, D x y} (h : KeyR Γ a) : KeyR Γ (fun x => (a x).1) :=
  h.l.congr fun _ => congrArg Prod.fst (Nat.unpair_pair ..)
lemma sndS {a : ∀ x, Σ y, D x y} (h : KeyR Γ a) : KeyR Γ (fun x => (a x).2) :=
  h.r.congr fun _ => congrArg Prod.snd (Nat.unpair_pair ..)
end Loop.U
