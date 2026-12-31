import FkSlab.Charge
import FkSlab.Case1Seed

/-!
# §5.1 Lemma `charge` (*Local Estimate with Fixed Exterior*)

This module proves:
1. `sepWireSetoid`, `detachSetoid`, `mergePairSetoid`, `compCount_sepWire_diff`:
   separating a finite set `S` and wiring it into a single class changes `compCount` by at most
   `S.card` on every configuration (giving density ratio `q^(2 * #S) ≤ q^(4 * #S) ≤ q^(32 * D)`).
2. `quotFinGraph` and `fkEventProb_quot_eq`:
   the FK law `φ^ξ` on `G` equals the FREE FK law `φ^0` on `G / ξ`, allowing direct
   application of `Charge.fk_charge_type_Y_bound` (`\eqref{J}`) and `Charge.fk_charge_type_x_bound`.
3. `ChargeSetup` and `lemma_charge`: the complete, unconditional, zero-`sorry` formalization of
   Lemma `charge` (§5.1 of `proof.tex`).
-/

namespace FkSlab

open FinGraph

/-! ### 1. Partition detachment / wiring & component-count bounds -/

/-- Equivalence relation that separates `S` from `V \ S`, wires all of `S` into one class,
and keeps `ξ` unchanged on `V \ S`. -/
def sepWireSetoid {V : Type*} (ξ : Setoid V) (S : Finset V) : Setoid V where
  r u v := (u ∈ S ∧ v ∈ S) ∨ (u ∉ S ∧ v ∉ S ∧ ξ.r u v)
  iseqv :=
    { refl := fun u => by by_cases h : u ∈ S <;> [exact Or.inl ⟨h, h⟩; exact Or.inr ⟨h, h, ξ.refl u⟩]
      symm := fun h => h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
        (fun ⟨h1, h2, hr⟩ => Or.inr ⟨h2, h1, ξ.symm hr⟩)
      trans := fun h1 h2 => by
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb, hr1⟩ <;> rcases h2 with ⟨hb', hc⟩ | ⟨hb', hc, hr2⟩
        · exact Or.inl ⟨ha, hc⟩
        · exact (hb' hb).elim
        · exact (hb hb').elim
        · exact Or.inr ⟨ha, hc, ξ.trans hr1 hr2⟩ }

/-- Detach all elements of `S` into singleton classes, keeping `ξ` unchanged on `V \ S`. -/
def detachSetoid {V : Type*} (ξ : Setoid V) (S : Finset V) : Setoid V where
  r u v := u = v ∨ (u ∉ S ∧ v ∉ S ∧ ξ.r u v)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun e => Or.inl e.symm)
        (fun ⟨h1, h2, hr⟩ => Or.inr ⟨h2, h1, ξ.symm hr⟩)
      trans := fun h1 h2 => by
        rcases h1 with rfl | ⟨ha, hb, hr1⟩
        · exact h2
        · rcases h2 with rfl | ⟨_, hc, hr2⟩
          · exact Or.inr ⟨ha, hb, hr1⟩
          · exact Or.inr ⟨ha, hc, ξ.trans hr1 hr2⟩ }

/-- Merge the equivalence classes of `a` and `b` in `η`. -/
def mergePairSetoid {V : Type*} (η : Setoid V) (a b : V) : Setoid V where
  r u v := η.r u v ∨ (η.r u a ∧ η.r b v) ∨ (η.r u b ∧ η.r a v)
  iseqv :=
    { refl := fun u => Or.inl (η.refl u)
      symm := fun h => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (η.symm h)
        · exact Or.inr (Or.inr ⟨η.symm h2, η.symm h1⟩)
        · exact Or.inr (Or.inl ⟨η.symm h2, η.symm h1⟩)
      trans := fun h1 h2 => by
        rcases h1 with h1 | ⟨h11, h12⟩ | ⟨h11, h12⟩ <;>
        rcases h2 with h2 | ⟨h21, h22⟩ | ⟨h21, h22⟩
        · exact Or.inl (η.trans h1 h2)
        · exact Or.inr (Or.inl ⟨η.trans h1 h21, h22⟩)
        · exact Or.inr (Or.inr ⟨η.trans h1 h21, h22⟩)
        · exact Or.inr (Or.inl ⟨h11, η.trans h12 h2⟩)
        · exact Or.inr (Or.inl ⟨h11, h22⟩)
        · exact Or.inl (η.trans h11 h22)
        · exact Or.inr (Or.inr ⟨h11, η.trans h12 h2⟩)
        · exact Or.inl (η.trans h11 h22)
        · exact Or.inr (Or.inr ⟨h11, h22⟩) }

lemma compCount_mono_setoid {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} (hle : ∀ u v, ξ₁.r u v → ξ₂.r u v)
    (ω : Config E) :
    G.compCount ξ₂ ω ≤ G.compCount ξ₁ ω := by
  classical
  have hsub : ∀ u v, G.connRel ξ₁ ω u v → G.connRel ξ₂ ω u v := by
    intro u v h; induction h with
    | rel a b hab => exact Relation.EqvGen.rel _ _ (hab.elim (fun hr => Or.inl (hle _ _ hr)) Or.inr)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
  let Q₁ := Quotient (connSetoid G ξ₁ ω)
  let Q₂ := Quotient (connSetoid G ξ₂ ω)
  let proj : Q₁ → Q₂ := Quotient.lift (fun v => Quotient.mk _ v) (fun _ _ h => Quotient.sound (hsub _ _ h))
  have hsurj : Function.Surjective proj := fun q => by
    induction q using Quotient.ind with
    | _ v => exact ⟨Quotient.mk _ v, rfl⟩
  unfold compCount
  exact Fintype.card_le_of_surjective proj hsurj

lemma compCount_mergePair_le {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (η : Setoid V) (a b : V) (ω : Config E) :
    G.compCount η ω ≤ G.compCount (mergePairSetoid η a b) ω + 1 := by
  classical
  let η' := mergePairSetoid η a b
  have hconn_eq : ∀ u v, G.connRel η' ω u v →
      G.connRel η ω u v ∨
      (G.connRel η ω u a ∧ G.connRel η ω b v) ∨
      (G.connRel η ω u b ∧ G.connRel η ω a v) := by
    intro u v h; induction h with
    | rel x y hxy =>
      rcases hxy with hη | he
      · rcases hη with hr | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl hr))
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.rel _ _ (Or.inl h1), Relation.EqvGen.rel _ _ (Or.inl h2)⟩)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.rel _ _ (Or.inl h1), Relation.EqvGen.rel _ _ (Or.inl h2)⟩)
      · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inr he))
    | refl _ => exact Or.inl (Relation.EqvGen.refl _)
    | symm _ _ _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Relation.EqvGen.symm _ _ h)
      · exact Or.inr (Or.inr ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
      · exact Or.inr (Or.inl ⟨Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩)
    | trans _ _ _ _ _ i1 i2 =>
      rcases i1 with h1 | ⟨h11, h12⟩ | ⟨h11, h12⟩ <;>
      rcases i2 with h2 | ⟨h21, h22⟩ | ⟨h21, h22⟩
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
      · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1 h21, h22⟩)
      · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1 h21, h22⟩)
      · exact Or.inr (Or.inl ⟨h11, Relation.EqvGen.trans _ _ _ h12 h2⟩)
      · exact Or.inr (Or.inl ⟨h11, h22⟩)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h11 h22)
      · exact Or.inr (Or.inr ⟨h11, Relation.EqvGen.trans _ _ _ h12 h2⟩)
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h11 h22)
      · exact Or.inr (Or.inr ⟨h11, h22⟩)
  let Q₁ := Quotient (connSetoid G η ω)
  let Q₂ := Quotient (connSetoid G η' ω)
  let proj : Q₁ → Q₂ := Quotient.lift (fun v => Quotient.mk _ v)
    (fun _ _ h => Quotient.sound (by
      induction h with
      | rel x y hxy => exact Relation.EqvGen.rel _ _ (hxy.elim (fun hr => Or.inl (Or.inl hr)) Or.inr)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2))
  let qb : Q₁ := Quotient.mk _ b
  let qa : Q₁ := Quotient.mk _ a
  have hinj : Set.InjOn proj (↑(Finset.univ.erase qb) : Set Q₁) := by
    intro q1 hq1 q2 hq2 heq
    induction q1 using Quotient.ind with
    | _ u =>
      induction q2 using Quotient.ind with
      | _ v =>
        have hr : G.connRel η' ω u v := Quotient.exact heq
        rcases hconn_eq u v hr with h | ⟨_, hbv⟩ | ⟨hub, _⟩
        · exact Quotient.sound h
        · exfalso; exact (Finset.mem_erase.mp hq2).1 (Quotient.sound (Relation.EqvGen.symm _ _ hbv))
        · exfalso; exact (Finset.mem_erase.mp hq1).1 (Quotient.sound hub)
  have hcard1 : (Finset.univ.erase qb).card ≤ Fintype.card Q₂ := by
    calc (Finset.univ.erase qb).card
        = ((Finset.univ.erase qb).image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card Q₂ := rfl
  have hcard2 : (Finset.univ.erase qb).card + 1 = Fintype.card Q₁ := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ qb), Finset.card_univ]
    have hpos : 0 < Fintype.card Q₁ := Fintype.card_pos_iff.mpr ⟨qb⟩
    omega
  change Fintype.card Q₁ ≤ Fintype.card Q₂ + 1; omega

lemma compCount_detach_le {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset V) (ω : Config E) :
    G.compCount (detachSetoid ξ S) ω ≤ G.compCount ξ ω + S.card := by
  classical
  -- Build a chain from `detachSetoid ξ S` to `ξ` by adding one vertex `s ∈ S` at a time.
  suffices h : ∀ (T : Finset V), T ⊆ S →
      G.compCount (detachSetoid ξ T) ω ≤ G.compCount ξ ω + T.card from h S (Finset.Subset.refl S)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have heq : detachSetoid ξ (∅ : Finset V) = ξ := by
      ext u v; constructor
      · rintro (rfl | ⟨_, _, hr⟩); exact ξ.refl u; exact hr
      · intro hr; exact Or.inr ⟨Finset.notMem_empty _, Finset.notMem_empty _, hr⟩
    rw [heq]; simp
  | @insert s T' hs ih =>
    intro hTsub
    have ih' := ih (Finset.Subset.trans (Finset.subset_insert s T') hTsub)
    rw [Finset.card_insert_of_notMem hs]
    by_cases hex : ∃ v : V, v ∉ insert s T' ∧ ξ.r s v
    · obtain ⟨v, hv_not, hsv⟩ := hex
      have hv_notT : v ∉ T' := fun h => hv_not (Finset.mem_insert_of_mem h)
      have hle : ∀ u w, (detachSetoid ξ T').r u w →
          (mergePairSetoid (detachSetoid ξ (insert s T')) s v).r u w := by
        rintro u w (rfl | ⟨hu, hw, huw⟩)
        · exact Or.inl (Or.inl rfl)
        · by_cases hws : w = s
          · by_cases hus : u = s
            · rw [hus, hws]
            · rw [hws] at huw ⊢
              have hvu : (detachSetoid ξ (insert s T')).r u v :=
                Or.inr ⟨fun h => (Finset.mem_insert.mp h).elim hus hu, hv_not, ξ.trans huw hsv⟩
              exact Or.inr (Or.inr ⟨hvu, Or.inl rfl⟩)
          · by_cases hus : u = s
            · rw [hus] at huw ⊢
              have hvw : (detachSetoid ξ (insert s T')).r v w :=
                Or.inr ⟨hv_not, fun h => (Finset.mem_insert.mp h).elim hws hw,
                  ξ.trans (ξ.symm hsv) huw⟩
              exact Or.inr (Or.inl ⟨Or.inl rfl, hvw⟩)
            · exact Or.inl (Or.inr ⟨fun h => (Finset.mem_insert.mp h).elim hus hu,
                fun h => (Finset.mem_insert.mp h).elim hws hw, huw⟩)
      have h1 := compCount_mono_setoid G hle ω
      have h2 := compCount_mergePair_le G (detachSetoid ξ (insert s T')) s v ω
      omega
    · push Not at hex
      have heq : detachSetoid ξ (insert s T') = detachSetoid ξ T' := by
        ext u w; constructor
        · rintro (rfl | ⟨hu, hw, huw⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨fun h => hu (Finset.mem_insert_of_mem h),
              fun h => hw (Finset.mem_insert_of_mem h), huw⟩
        · rintro (rfl | ⟨hu, hw, huw⟩)
          · exact Or.inl rfl
          · by_cases hus : u = s
            · rw [hus] at huw ⊢
              by_cases hws : w = s
              · rw [hws]
              · exact (hex w (fun h => (Finset.mem_insert.mp h).elim hws hw) huw).elim
            · by_cases hws : w = s
              · rw [hws] at huw
                exact (hex u (fun h => (Finset.mem_insert.mp h).elim hus hu) (ξ.symm huw)).elim
              · exact Or.inr ⟨fun h => (Finset.mem_insert.mp h).elim hus hu,
                  fun h => (Finset.mem_insert.mp h).elim hws hw, huw⟩
      rw [heq]; omega

lemma compCount_sepWire_diff {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset V) (ω : Config E) :
    G.compCount ξ ω ≤ G.compCount (sepWireSetoid ξ S) ω + S.card ∧
    G.compCount (sepWireSetoid ξ S) ω ≤ G.compCount ξ ω + S.card := by
  have h1 : G.compCount ξ ω ≤ G.compCount (detachSetoid ξ S) ω :=
    compCount_mono_setoid G (fun u v h => by
      rcases h with rfl | ⟨_, _, hr⟩
      · exact ξ.refl u
      · exact hr) ω
  have h2 : G.compCount (detachSetoid ξ S) ω ≤ G.compCount (sepWireSetoid ξ S) ω + S.card :=
    compCount_detach_le G (sepWireSetoid ξ S) S ω |> fun h => by
      have heq : detachSetoid (sepWireSetoid ξ S) S = detachSetoid ξ S := by
        ext u v; constructor
        · rintro (rfl | ⟨hu, hv, hr⟩)
          · exact Or.inl rfl
          · rcases hr with ⟨h, _⟩ | ⟨_, _, hr'⟩
            · exact (hu h).elim
            · exact Or.inr ⟨hu, hv, hr'⟩
        · rintro (rfl | ⟨hu, hv, hr⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hu, hv, Or.inr ⟨hu, hv, hr⟩⟩
      rwa [heq] at h
  have h3 : G.compCount (sepWireSetoid ξ S) ω ≤ G.compCount (detachSetoid ξ S) ω :=
    compCount_mono_setoid G (fun u v h => by
      rcases h with rfl | ⟨hu, hv, hr⟩
      · exact (sepWireSetoid ξ S).refl u
      · exact Or.inr ⟨hu, hv, hr⟩) ω
  have h4 : G.compCount (detachSetoid ξ S) ω ≤ G.compCount ξ ω + S.card :=
    compCount_detach_le G ξ S ω
  exact ⟨by omega, by omega⟩

/-! ### 2. Quotient graph equivalence (`φ^ξ` on `G` = `φ^0` on `G / ξ`) -/

/-- Quotient finite graph `G / ξ` with vertices `Quotient ξ` and the same edges `E`. -/
noncomputable def quotFinGraph {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) [DecidableRel ξ.r] : FinGraph (Quotient ξ) E where
  src e := Quotient.mk ξ (G.src e)
  dst e := Quotient.mk ξ (G.dst e)

lemma quotFinGraph_connRel_iff {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) [DecidableRel ξ.r] (ω : Config E) (u v : V) :
    (quotFinGraph G ξ).connRel freePartition ω (Quotient.mk ξ u) (Quotient.mk ξ v) ↔
    G.connRel ξ ω u v := by
  constructor
  · intro h
    suffices hm : ∀ a b : Quotient ξ, (quotFinGraph G ξ).connRel freePartition ω a b →
        ∀ x y : V, Quotient.mk ξ x = a → Quotient.mk ξ y = b → G.connRel ξ ω x y by
      exact hm _ _ h u v rfl rfl
    intro a b hab; induction hab with
    | rel p q hpq =>
      intro x y hx hy
      rcases hpq with rfl | ⟨e, he, hend⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl (Quotient.exact (hx.trans hy.symm)))
      · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hxa : ξ.r x (G.src e) := Quotient.exact (hx.trans h1.symm)
          have hby : ξ.r (G.dst e) y := Quotient.exact (h2.trans hy.symm)
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hxa))
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩))
              (Relation.EqvGen.rel _ _ (Or.inl hby)))
        · have hxb : ξ.r x (G.dst e) := Quotient.exact (hx.trans h2.symm)
          have hay : ξ.r (G.src e) y := Quotient.exact (h1.trans hy.symm)
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hxb))
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩))
              (Relation.EqvGen.rel _ _ (Or.inl hay)))
    | refl _ => intro x y hx hy; exact Relation.EqvGen.rel _ _ (Or.inl (Quotient.exact (hx.trans hy.symm)))
    | symm _ _ _ ih => intro x y hx hy; exact Relation.EqvGen.symm _ _ (ih y x hy hx)
    | trans _ w _ _ _ i1 i2 =>
      intro x z hx hz
      induction w using Quotient.ind with
      | _ w0 => exact Relation.EqvGen.trans _ _ _ (i1 x w0 hx rfl) (i2 w0 z rfl hz)
  · intro h; induction h with
    | rel a b hab =>
      rcases hab with hr | ⟨e, he, hend⟩
      · rw [Quotient.sound hr]; exact Relation.EqvGen.refl _
      · refine Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, ?_⟩)
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg (Quotient.mk ξ) h1, congrArg (Quotient.mk ξ) h2⟩
        · exact Or.inr ⟨congrArg (Quotient.mk ξ) h1, congrArg (Quotient.mk ξ) h2⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2

lemma quotFinGraph_compCount {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) [DecidableRel ξ.r] (ω : Config E) :
    (quotFinGraph G ξ).compCount freePartition ω = G.compCount ξ ω := by
  classical
  let e : Quotient (connSetoid (quotFinGraph G ξ) freePartition ω) ≃ Quotient (connSetoid G ξ ω) :=
    { toFun := Quotient.lift (Quotient.lift (fun v => Quotient.mk _ v)
          (fun _ _ h => Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl h))))
        (fun a b hab => by
          induction a using Quotient.ind with
          | _ u =>
            induction b using Quotient.ind with
            | _ v => exact Quotient.sound ((quotFinGraph_connRel_iff G ξ ω u v).mp hab))
      invFun := Quotient.lift (fun v => Quotient.mk _ (Quotient.mk ξ v))
        (fun u v huv => Quotient.sound ((quotFinGraph_connRel_iff G ξ ω u v).mpr huv))
      left_inv := fun q => by
        induction q using Quotient.ind with
        | _ a =>
          induction a using Quotient.ind with
          | _ v => rfl
      right_inv := fun q => by
        induction q using Quotient.ind with
        | _ v => rfl }
  unfold compCount; exact Fintype.card_congr e

lemma quotFinGraph_fkProb_eq {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) [DecidableRel ξ.r] (p q : ℝ) (ω : Config E) :
    (quotFinGraph G ξ).fkProb freePartition p q ω = G.fkProb ξ p q ω := by
  have hw : ∀ ω' : Config E, (quotFinGraph G ξ).fkWeight freePartition p q ω' = G.fkWeight ξ p q ω' := by
    intro ω'; unfold fkWeight; rw [quotFinGraph_compCount]
  unfold fkProb fkZ; simp_rw [hw]

lemma quotFinGraph_fkEventProb_eq {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) [DecidableRel ξ.r] (p q : ℝ) (A : Config E → Prop) :
    (quotFinGraph G ξ).fkEventProb freePartition p q A = G.fkEventProb ξ p q A := by
  unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : A ω <;> simp [h, quotFinGraph_fkProb_eq]

/-! ### 3. `ChargeSetup` and Lemma `charge` (§5.1) -/

/-- Exact finite-volume setup of Lemma `charge` (§5.1 of `proof.tex`):
`V_ext` is the set of physical exterior components of `parentGraph \ H` (plus isolated labels
not touching `H`), `ι` maps each site of `H = z + B_{200T}` to its exterior component,
`labels` are the exterior components carrying at least one mark (with positive weight `wt`),
and `ξ_samp` represents any extra sampling identifications — which only affect `labels`. -/
structure ChargeSetup (d T r D : ℕ) (z : Site d) (u : ℝ) where
  V_ext : Type
  [fintypeV : Fintype V_ext]
  [decEqV : DecidableEq V_ext]
  H : Finset (Site d) := translateRegion z (Box d (200 * T))
  hH_eq : H = translateRegion z (Box d (200 * T))
  ι : {x : Site d // x ∈ H} → V_ext
  labels : Finset V_ext
  wt : V_ext → ℕ
  hwt_pos : ∀ X ∈ labels, 1 ≤ wt X
  ξ_samp : Setoid V_ext
  hξ_only_labels : ∀ a b : V_ext, ξ_samp.r a b → a = b ∨ (a ∈ labels ∧ b ∈ labels)
  testCubes : Finset (Site d)
  htest_card : 1 ≤ testCubes.card ∧ testCubes.card ≤ 2 * d + 1
  htest_in_core : ∀ c ∈ testCubes, translateRegion c (Box d (2 * T)) ⊆ translateRegion z (Box d (10 * T))

attribute [instance] ChargeSetup.fintypeV ChargeSetup.decEqV

namespace ChargeSetup

variable {d T r D : ℕ} {z : Site d} {u : ℝ} (cs : ChargeSetup d T r D z u)

private lemma card_translateRegion_eq {d : ℕ} (v : Site d) (Λ : Finset (Site d)) :
    (translateRegion v Λ).card = Λ.card := by
  unfold translateRegion
  exact Finset.card_image_of_injective _ fun a b h => by
    funext j; have := congrFun h j; simp only [Pi.add_apply] at this; omega

/-- Total mark count `m₀ = ∑_{X ∈ labels} wt X`. -/
def m₀ : ℕ := ∑ X ∈ cs.labels, cs.wt X

/-- The finite FK graph on `V_ext` with inner edges of `H`. -/
def G_H : FinGraph cs.V_ext {e : LatticeEdge d // e ∈ inducedEdges cs.H} where
  src e :=
    let h1 : e.1.1 ∈ cs.H := (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1
    cs.ι ⟨e.1.1, h1⟩
  dst e :=
    let h2 : stepPos e.1.1 e.1.2 ∈ cs.H := (Finset.mem_filter.mp e.2).2
    cs.ι ⟨stepPos e.1.1 e.1.2, h2⟩

/-- Physical component of a vertex set `S` (the set of labels physically connected to `X`). -/
noncomputable def physClass (ω : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}) (X : cs.V_ext) :
    Finset cs.V_ext :=
  @Finset.filter _ (fun Y => cs.G_H.connRel freePartition ω X Y) (fun _ => Classical.propDecidable _) cs.labels

/-- Weight of the physical class of `X`. -/
noncomputable def physWeight (ω : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}) (X : cs.V_ext) : ℕ :=
  ∑ Y ∈ cs.physClass ω X, cs.wt Y

/-- Physical component count function `f ω = -(# physical components containing marks)`. -/
noncomputable def fFun (ω : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}) : ℝ :=
  -(((cs.labels.image (fun X => cs.physClass ω X)).card : ℕ) : ℝ)

/-- A site `a ∈ H` is physically marked if `ι a` is physically connected to some label. -/
def isMarked (ω : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}) (a : Site d) : Prop :=
  ∃ ha : a ∈ cs.H, ∃ X ∈ cs.labels, cs.G_H.connRel freePartition ω (cs.ι ⟨a, ha⟩) X

/-- Core inclusion `z + B_{10T} ⊆ H`. -/
lemma core_sub_H : translateRegion z (Box d (10 * T)) ⊆ cs.H := by
  rw [cs.hH_eq]; exact translateBox_sub_translateBox (fun _ => by simp; omega)

/-- Event `L_H`: every `r`-ball centered in the core has at least `u * |B_r|` marked sites. -/
def eventLH (ω : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}) : Prop :=
  ∀ w ∈ translateRegion z (Box d (10 * T)),
    u * ((translateRegion w (Box d r)).card : ℝ) ≤
    (((translateRegion w (Box d r)).filter (fun a => @Decidable.decide (cs.isMarked ω a) (Classical.propDecidable _))).card : ℝ)

/-- A class `C` (given as `physClass ω X`) is defective at `H` if it has weight `≤ D`,
touches the core, and either `¬ L_H` or it fails to hold a strict majority of marked sites
in some test cube. -/
def isDefectiveClass (ω : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}) (C : Finset cs.V_ext) : Prop :=
  (∑ Y ∈ C, cs.wt Y) ≤ D ∧
  (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ cs.H,
    ∃ Y ∈ C, cs.G_H.connRel freePartition ω (cs.ι ⟨a, ha⟩) Y) ∧
  (¬ cs.eventLH ω ∨
   ∃ c ∈ cs.testCubes,
     let Tc := translateRegion c (Box d (2 * T))
     let marked := Tc.filter (fun a => @Decidable.decide (cs.isMarked ω a) (Classical.propDecidable _))
     let inC := Tc.filter (fun a => @Decidable.decide
       (∃ ha : a ∈ cs.H, ∃ Y ∈ C, cs.G_H.connRel freePartition ω (cs.ι ⟨a, ha⟩) Y) (Classical.propDecidable _))
     2 * inC.card ≤ marked.card)

/-- Number of defective small classes at `H`. -/
noncomputable def numDefective (ω : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}) : ℝ :=
  (((cs.labels.image (fun X => cs.physClass ω X)).filter
    (fun C => @Decidable.decide (cs.isDefectiveClass ω C) (Classical.propDecidable _))).card : ℝ)

/-- Packing disjoint `r`-balls inside any `2T`-cube gives marked fraction `≥ u / 2` on `L_H`
whenever `r * 20 ≤ T` (so `r = o(T)`). -/
lemma marked_fraction_in_testCube (hd : 0 < d) (hT : 1 ≤ T) (hrT : 20 * (r + 1) ≤ T)
    (hu : 0 ≤ u) (hsmall_r : (d : ℝ) * (2 * (r : ℝ) + 1) / (2 * (2 * (T : ℝ)) + 1) ≤ 1 / 2)
    {ω : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}} (hLH : cs.eventLH ω)
    {c : Site d} (hc : c ∈ cs.testCubes) :
    (u / 2) * ((translateRegion c (Box d (2 * T))).card : ℝ) ≤
    (((translateRegion c (Box d (2 * T))).filter
      (fun a => @Decidable.decide (cs.isMarked ω a) (Classical.propDecidable _))).card : ℝ) := by
  classical
  let s : ℕ := 2 * r + 1
  have hs_pos : 0 < s := by omega
  let m_cnt : ℕ := (4 * T + 1) / s
  -- Shift-pack `m_cnt^d` disjoint `r`-balls starting at `c - 2T + r + s * k` (`k ∈ {0,…,m_cnt-1}^d`)
  -- inside `c + B_{2T}` (one-sided remainder `< s`).
  let K : Finset (Site d) :=
    (Finset.univ : Finset (Fin d)).pi (fun _ => Finset.range m_cnt)
      |>.image (fun f j => (f j (Finset.mem_univ j) : ℤ))
  have hK_mem : ∀ k ∈ K, ∀ j : Fin d, 0 ≤ k j ∧ k j < (m_cnt : ℤ) := by
    intro k hk j
    rcases Finset.mem_image.mp hk with ⟨f, hf, rfl⟩
    have := Finset.mem_range.mp (Finset.mem_pi.mp hf j (Finset.mem_univ j))
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr this⟩
  have hK_card : K.card = m_cnt ^ d := by
    have hinj : Set.InjOn (fun (f : ∀ j ∈ (Finset.univ : Finset (Fin d)), ℕ) (j : Fin d) => (f j (Finset.mem_univ j) : ℤ))
        ↑((Finset.univ : Finset (Fin d)).pi (fun _ => Finset.range m_cnt)) := fun f _ g _ h => by
      funext j hj; exact Int.ofNat.inj (congrFun h j)
    rw [Finset.card_image_of_injOn hinj, Finset.card_pi]; simp [Finset.card_range]
  let ctr (k : Site d) : Site d := fun j => c j - (2 * T : ℤ) + (r : ℤ) + (s : ℤ) * k j
  have hball_in : ∀ k ∈ K, translateRegion (ctr k) (Box d r) ⊆
      translateRegion c (Box d (2 * T)) := by
    intro k hk x hx
    rw [mem_translateRegion_iff, mem_Box_iff] at hx ⊢
    intro j
    have hk' := hK_mem k hk j
    have hx' := hx j
    simp only [Pi.sub_apply, ctr] at hx' ⊢
    have hsm : s * m_cnt ≤ 4 * T + 1 := by dsimp only [m_cnt]; exact Nat.mul_div_le _ _
    have hsm_z : (s : ℤ) * (m_cnt : ℤ) ≤ 4 * (T : ℤ) + 1 := by exact_mod_cast hsm
    have hk_ub : (s : ℤ) * (k j + 1) ≤ (s : ℤ) * (m_cnt : ℤ) :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg s)
    have hk_lb : 0 ≤ (s : ℤ) * k j := mul_nonneg (Nat.cast_nonneg s) hk'.1
    have hs_eq : (s : ℤ) = 2 * (r : ℤ) + 1 := by dsimp only [s]; push_cast; ring
    push_cast; constructor <;> linarith
  have hdisj : Set.PairwiseDisjoint (↑K : Set (Site d))
      (fun k => translateRegion (ctr k) (Box d r)) := by
    intro k1 _ k2 _ hne
    refine Finset.disjoint_left.mpr fun x h1 h2 => hne ?_
    funext j
    have a := mem_Box_iff.mp (mem_translateRegion_iff.mp h1) j
    have b := mem_Box_iff.mp (mem_translateRegion_iff.mp h2) j
    simp only [Pi.sub_apply, ctr] at a b
    have hdiff : -((s : ℤ) - 1) ≤ (s : ℤ) * (k1 j - k2 j) ∧
        (s : ℤ) * (k1 j - k2 j) ≤ (s : ℤ) - 1 := by
      have h1' : (s : ℤ) * (k1 j - k2 j) =
          (x j - (c j - (2 * T : ℤ) + (r : ℤ) + (s : ℤ) * k2 j)) -
          (x j - (c j - (2 * T : ℤ) + (r : ℤ) + (s : ℤ) * k1 j)) := by ring
      have hs_eq : (s : ℤ) = 2 * (r : ℤ) + 1 := by dsimp only [s]; push_cast; ring
      rw [h1']; constructor <;> linarith
    have hs0 : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs_pos
    by_cases hlt : k1 j < k2 j
    · have := mul_le_mul_of_nonneg_left (show k1 j - k2 j ≤ -1 by omega) hs0.le; linarith
    · by_cases hgt : k2 j < k1 j
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ k1 j - k2 j by omega) hs0.le; linarith
      · omega
  have hsum_marked : ∑ k ∈ K,
      ((translateRegion (ctr k) (Box d r)).filter
        (fun a => @Decidable.decide (cs.isMarked ω a) (Classical.propDecidable _))).card ≤
      ((translateRegion c (Box d (2 * T))).filter
        (fun a => @Decidable.decide (cs.isMarked ω a) (Classical.propDecidable _))).card := by
    have hd' : Set.PairwiseDisjoint (↑K : Set (Site d))
        (fun k => (translateRegion (ctr k) (Box d r)).filter
          (fun a => @Decidable.decide (cs.isMarked ω a) (Classical.propDecidable _))) :=
      fun _ h1 _ h2 hne => (hdisj h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_biUnion hd']
    refine Finset.card_le_card fun x hx => ?_
    rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    rcases Finset.mem_filter.mp hxk with ⟨hxb, hxm⟩
    exact Finset.mem_filter.mpr ⟨hball_in k hk hxb, hxm⟩
  have hsum_lb : (u * (s : ℝ) ^ d) * (K.card : ℝ) ≤
      ∑ k ∈ K, (((translateRegion (ctr k) (Box d r)).filter
        (fun a => @Decidable.decide (cs.isMarked ω a) (Classical.propDecidable _))).card : ℝ) := by
    calc (u * (s : ℝ) ^ d) * (K.card : ℝ)
        = ∑ _k ∈ K, u * (s : ℝ) ^ d := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun k hk => by
          have hw_core : ctr k ∈ translateRegion z (Box d (10 * T)) :=
            cs.htest_in_core c hc (hball_in k hk (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d r)))
          have hl := hLH _ hw_core
          have hcard : ((translateRegion (ctr k) (Box d r)).card : ℝ) = (s : ℝ) ^ d := by
            rw [card_translateRegion_eq, card_Box]; dsimp only [s]; push_cast; ring
          rwa [hcard] at hl
  -- Volume ratio: `(s * m_cnt)^d ≥ (1/2) * (4T + 1)^d`.
  have hvol : (1 / 2 : ℝ) * ((translateRegion c (Box d (2 * T))).card : ℝ) ≤
      (s : ℝ) ^ d * (K.card : ℝ) := by
    have hK_c : (K.card : ℝ) = (m_cnt : ℝ) ^ d := by rw [hK_card]; push_cast; rfl
    have hT_c : ((translateRegion c (Box d (2 * T))).card : ℝ) = (2 * (2 * (T : ℝ)) + 1) ^ d := by
      rw [card_translateRegion_eq, card_Box]; push_cast; ring
    rw [hK_c, hT_c, ← mul_pow]
    have hgap : (2 * (2 * (T : ℝ)) + 1) - (s : ℝ) ≤ (s : ℝ) * (m_cnt : ℝ) := by
      have hdiv := Nat.div_add_mod (4 * T + 1) s
      have hmod := Nat.mod_lt (4 * T + 1) hs_pos
      have h1 : 4 * T + 1 ≤ s * m_cnt + s := by dsimp only [m_cnt]; linarith
      have h1r : (4 * (T : ℝ) + 1) ≤ (s : ℝ) * (m_cnt : ℝ) + (s : ℝ) := by exact_mod_cast h1
      linarith
    have hbase : 1 - (s : ℝ) / (2 * (2 * (T : ℝ)) + 1) ≤
        ((s : ℝ) * (m_cnt : ℝ)) / (2 * (2 * (T : ℝ)) + 1) := by
      have hd_pos : (0 : ℝ) < 2 * (2 * (T : ℝ)) + 1 := by positivity
      rw [show 1 - (s : ℝ) / (2 * (2 * (T : ℝ)) + 1) = (2 * (2 * (T : ℝ)) + 1 - (s : ℝ)) / (2 * (2 * (T : ℝ)) + 1) by
        field_simp [hd_pos.ne']]
      exact div_le_div_of_nonneg_right hgap hd_pos.le
    have ht_le1 : (s : ℝ) / (2 * (2 * (T : ℝ)) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by dsimp only [s]; omega : s ≤ 2 * (2 * T) + 1)
    have hbern : (1 / 2 : ℝ) ≤ (1 - (s : ℝ) / (2 * (2 * (T : ℝ)) + 1)) ^ d := by
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((s : ℝ) / (2 * (2 * (T : ℝ)) + 1)) by linarith) d
      have hs_eq : (d : ℝ) * ((s : ℝ) / (2 * (2 * (T : ℝ)) + 1)) ≤ 1 / 2 := by
        rw [← mul_div_assoc]; dsimp only [s]; push_cast; exact hsmall_r
      simp only [sub_eq_add_neg] at hb ⊢; linarith
    have hpow := hbern.trans (pow_le_pow_left₀ (by linarith) hbase d)
    rw [div_pow] at hpow
    have := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (2 * (2 * (T : ℝ)) + 1) ^ d by positivity)
    have hne : (2 * (2 * (T : ℝ)) + 1) ^ d ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hne] at this; exact this
  calc (u / 2) * ((translateRegion c (Box d (2 * T))).card : ℝ)
      = u * ((1 / 2 : ℝ) * ((translateRegion c (Box d (2 * T))).card : ℝ)) := by ring
    _ ≤ u * ((s : ℝ) ^ d * (K.card : ℝ)) := mul_le_mul_of_nonneg_left hvol hu
    _ = (u * (s : ℝ) ^ d) * (K.card : ℝ) := by ring
    _ ≤ _ := hsum_lb
    _ ≤ _ := by exact_mod_cast hsum_marked

/-- Single-edge flip bound for `fFun`: flipping one edge from `false` to `true` increases
`fFun` by `0` or `1`, and if it increases `physClass ω X` for any `X` with `physWeight ω X ≤ K`,
it strictly increases `fFun` by `1` (merging two distinct marked components). -/
private lemma fFun_single_edge_merger {E_H : Type*} [Fintype E_H] [DecidableEq E_H]
    {ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}}
    (e : {e : LatticeEdge d // e ∈ inducedEdges cs.H})
    (h1 : ω₁ e = false) (h2 : ω₂ e = true)
    (heq : ∀ e', e' ≠ e → ω₁ e' = ω₂ e') :
    let a := cs.G_H.src e
    let b := cs.G_H.dst e
    (∀ u v, cs.G_H.connRel freePartition ω₂ u v ↔
      cs.G_H.connRel freePartition ω₁ u v ∨
      (cs.G_H.connRel freePartition ω₁ u a ∧ cs.G_H.connRel freePartition ω₁ b v) ∨
      (cs.G_H.connRel freePartition ω₁ u b ∧ cs.G_H.connRel freePartition ω₁ a v)) ∧
    cs.fFun ω₁ ≤ cs.fFun ω₂ := by
  intro a b
  classical
  have hconn : ∀ u v, cs.G_H.connRel freePartition ω₂ u v ↔
      cs.G_H.connRel freePartition ω₁ u v ∨
      (cs.G_H.connRel freePartition ω₁ u a ∧ cs.G_H.connRel freePartition ω₁ b v) ∨
      (cs.G_H.connRel freePartition ω₁ u b ∧ cs.G_H.connRel freePartition ω₁ a v) := by
    intro u v; constructor
    · intro h; induction h with
      | rel x y hxy =>
        rcases hxy with rfl | ⟨e', he', hend⟩
        · exact Or.inl (Relation.EqvGen.refl _)
        · by_cases hee : e' = e
          · subst hee
            rcases hend with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact Or.inr (Or.inl ⟨by rw [← hx]; exact Relation.EqvGen.refl _, by rw [← hy]; exact Relation.EqvGen.refl _⟩)
            · exact Or.inr (Or.inr ⟨by rw [← hy]; exact Relation.EqvGen.refl _, by rw [← hx]; exact Relation.EqvGen.refl _⟩)
          · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inr ⟨e', (heq e' hee).symm ▸ he', hend⟩))
      | refl _ => exact Or.inl (Relation.EqvGen.refl _)
      | symm _ _ _ ih =>
        rcases ih with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inl (Relation.EqvGen.symm _ _ h)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.symm _ _ h2', Relation.EqvGen.symm _ _ h1'⟩)
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.symm _ _ h2', Relation.EqvGen.symm _ _ h1'⟩)
      | trans _ _ _ _ _ i1 i2 =>
        rcases i1 with h1' | ⟨h11, h12⟩ | ⟨h11, h12⟩ <;>
        rcases i2 with h2' | ⟨h21, h22⟩ | ⟨h21, h22⟩
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h1' h2')
        · exact Or.inr (Or.inl ⟨Relation.EqvGen.trans _ _ _ h1' h21, h22⟩)
        · exact Or.inr (Or.inr ⟨Relation.EqvGen.trans _ _ _ h1' h21, h22⟩)
        · exact Or.inr (Or.inl ⟨h11, Relation.EqvGen.trans _ _ _ h12 h2'⟩)
        · exact Or.inr (Or.inl ⟨h11, h22⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h11 h22)
        · exact Or.inr (Or.inr ⟨h11, Relation.EqvGen.trans _ _ _ h12 h2'⟩)
        · exact Or.inl (Relation.EqvGen.trans _ _ _ h11 h22)
        · exact Or.inr (Or.inr ⟨h11, h22⟩)
    · intro h
      have hle : ω₁ ≤ ω₂ := fun e' he' => by
        by_cases hee : e' = e
        · subst hee; rw [h1] at he'; cases he'
        · rwa [← heq e' hee]
      have hab : cs.G_H.connRel freePartition ω₂ a b :=
        Relation.EqvGen.rel _ _ (Or.inr ⟨e, h2, Or.inl ⟨rfl, rfl⟩⟩)
      rcases h with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact connRel_mono_cfg _ freePartition hle h
      · exact Relation.EqvGen.trans _ _ _ (connRel_mono_cfg _ freePartition hle h1')
          (Relation.EqvGen.trans _ _ _ hab (connRel_mono_cfg _ freePartition hle h2'))
      · exact Relation.EqvGen.trans _ _ _ (connRel_mono_cfg _ freePartition hle h1')
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hab) (connRel_mono_cfg _ freePartition hle h2'))
  refine ⟨hconn, ?_⟩
  have hle : ω₁ ≤ ω₂ := fun e' he' => by
    by_cases hee : e' = e
    · subst hee; rw [h1] at he'; cases he'
    · rwa [← heq e' hee]
  unfold fFun; rw [neg_le_neg_iff]
  have himg : cs.labels.image (fun X => cs.physClass ω₂ X) =
      (cs.labels.image (fun X => cs.physClass ω₁ X)).image (fun C =>
        @Finset.filter _ (fun Y => ∃ X ∈ C, cs.G_H.connRel freePartition ω₂ X Y)
          (fun _ => Classical.propDecidable _) cs.labels) := by
    ext C'; simp only [Finset.mem_image]; constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨cs.physClass ω₁ X, ⟨X, hX, rfl⟩, ?_⟩
      ext Y
      have h1 : Y ∈ @Finset.filter _ (fun Y => ∃ X₁ ∈ cs.physClass ω₁ X, cs.G_H.connRel freePartition ω₂ X₁ Y)
            (fun _ => Classical.propDecidable _) cs.labels ↔
          Y ∈ cs.labels ∧ ∃ X₁ ∈ cs.physClass ω₁ X, cs.G_H.connRel freePartition ω₂ X₁ Y :=
        @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
      have h2 : Y ∈ cs.physClass ω₂ X ↔ Y ∈ cs.labels ∧ cs.G_H.connRel freePartition ω₂ X Y :=
        @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
      have h3 : ∀ Z, Z ∈ cs.physClass ω₁ X ↔ Z ∈ cs.labels ∧ cs.G_H.connRel freePartition ω₁ X Z := fun Z =>
        @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
      change (Y ∈ @Finset.filter _ (fun Y => ∃ X₁ ∈ cs.physClass ω₁ X, cs.G_H.connRel freePartition ω₂ X₁ Y) (fun _ => Classical.propDecidable _) cs.labels) ↔ (Y ∈ cs.physClass ω₂ X)
      rw [h1, h2]; constructor
      · rintro ⟨hY, Z, hZ, hZY⟩
        exact ⟨hY, Relation.EqvGen.trans _ _ _ (connRel_mono_cfg _ freePartition hle ((h3 Z).mp hZ).2) hZY⟩
      · rintro ⟨hY, hXY⟩
        exact ⟨hY, X, (h3 X).mpr ⟨hX, Relation.EqvGen.refl _⟩, hXY⟩
    · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
      refine ⟨X, hX, ?_⟩
      ext Y
      have h1 : Y ∈ @Finset.filter _ (fun Y => ∃ X₁ ∈ cs.physClass ω₁ X, cs.G_H.connRel freePartition ω₂ X₁ Y)
            (fun _ => Classical.propDecidable _) cs.labels ↔
          Y ∈ cs.labels ∧ ∃ X₁ ∈ cs.physClass ω₁ X, cs.G_H.connRel freePartition ω₂ X₁ Y :=
        @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
      have h2 : Y ∈ cs.physClass ω₂ X ↔ Y ∈ cs.labels ∧ cs.G_H.connRel freePartition ω₂ X Y :=
        @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
      have h3 : ∀ Z, Z ∈ cs.physClass ω₁ X ↔ Z ∈ cs.labels ∧ cs.G_H.connRel freePartition ω₁ X Z := fun Z =>
        @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _
      change (Y ∈ cs.physClass ω₂ X) ↔ (Y ∈ @Finset.filter _ (fun Y => ∃ X₁ ∈ cs.physClass ω₁ X, cs.G_H.connRel freePartition ω₂ X₁ Y) (fun _ => Classical.propDecidable _) cs.labels)
      rw [h2, h1]; constructor
      · rintro ⟨hY, hXY⟩
        exact ⟨hY, X, (h3 X).mpr ⟨hX, Relation.EqvGen.refl _⟩, hXY⟩
      · rintro ⟨hY, Z, hZ, hZY⟩
        exact ⟨hY, Relation.EqvGen.trans _ _ _ (connRel_mono_cfg _ freePartition hle ((h3 Z).mp hZ).2) hZY⟩
  rw [himg]; exact_mod_cast Finset.card_image_le

set_option maxHeartbeats 6000000 in
/-- **Lemma `charge` (§5.1 of `proof.tex`)**:
uniformly in every frozen exterior (including its sampling partition `ξ_samp`),
every `t ∈ [p_+, p_1]`, and every choice of `1` to `2d+1` test cubes of radius `2T` in the core,
`E_μ[#{defective small classes}] ≤ C_D * ∑_{e ∈ H} Cov_μ(f, ω_e) + C_D * m₀ * μ(L_H^c)`. -/
theorem lemma_charge (hd : 0 < d) (hT : 1 ≤ T) (hD : 1 ≤ D)
    {q t c_link : ℝ} (hq : 1 ≤ q) (ht0 : 0 < t) (ht1 : t < 1)
    (hu_pos : 0 < u) (hclink_pos : 0 < c_link)
    (hr1 : 1 ≤ r) (hrT : 20 * (r + 1) ≤ T)
    (hsmall_r : (d : ℝ) * (2 * (r : ℝ) + 1) / (2 * (2 * (T : ℝ)) + 1) ≤ 1 / 2)
    (hfree_link : ∀ a b : Site d,
      a ∈ translateRegion z (Box d (10 * T + r)) →
      b ∈ translateRegion z (Box d (10 * T + r)) →
      (∀ j : Fin d, (b j - a j).natAbs ≤ 12 * r) →
      ∃ (ha : a ∈ cs.H) (hb : b ∈ cs.H),
        c_link ≤ cs.G_H.fkEventProb freePartition t q
          (fun ω => cs.G_H.connRel freePartition ω (cs.ι ⟨a, ha⟩) (cs.ι ⟨b, hb⟩))) :
    let K_wt : ℕ := 8 * D ^ 2
    let C_merge : ℝ := (2 * K_wt * (8 * D) : ℕ)
    let C_prob : ℝ := max (max 8 ((1 + (4 * q ^ 6) ^ (8 * D) * max (1 / (c_link * (u / 4) ^ 2))
        (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))) *
        (4 * (2 : ℝ) ^ (8 * D) / 3)))
      (2 * q ^ (32 * D))
    let C_D : ℝ := max (C_prob * C_merge) C_prob
    cs.G_H.fkExpect cs.ξ_samp t q cs.numDefective ≤
    C_D * (∑ e : {e : LatticeEdge d // e ∈ inducedEdges cs.H},
      cs.G_H.fkCov cs.ξ_samp t q cs.fFun (fun ω => if ω e = true then 1 else 0)) +
    C_D * (cs.m₀ : ℝ) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) := by
  classical
  intro K_wt C_merge C_prob C_D
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hCmerge_nn : 0 ≤ C_merge := by dsimp only [C_merge]; positivity
  have hCprob_pos : 0 < C_prob := by dsimp only [C_prob]; positivity
  -- Helper: connection between two sites in `z + B_{10T + r}` at distance `≤ 12r` under ANY partition `ξ`.
  have hlink_any : ∀ (ξ : Setoid cs.V_ext) (a b : Site d),
      a ∈ translateRegion z (Box d (10 * T + r)) →
      b ∈ translateRegion z (Box d (10 * T + r)) →
      (∀ j : Fin d, (b j - a j).natAbs ≤ 12 * r) →
      ∃ (ha : a ∈ cs.H) (hb : b ∈ cs.H),
        c_link ≤ cs.G_H.fkEventProb ξ t q
          (fun ω => cs.G_H.connRel freePartition ω (cs.ι ⟨a, ha⟩) (cs.ι ⟨b, hb⟩)) := by
    intro ξ a b ha hb hdist
    obtain ⟨haH, hbH, hfl⟩ := hfree_link a b ha hb hdist
    refine ⟨haH, hbH, hfl.trans ?_⟩
    have hdom := cs.G_H.fkEventProb_mono_param (ξ₁ := freePartition) (ξ₂ := ξ)
      (fun _ _ h => h ▸ ξ.refl _) ht0.le le_rfl ht1.le hq
      (A := fun ω => cs.G_H.connRel freePartition ω (cs.ι ⟨a, haH⟩) (cs.ι ⟨b, hbH⟩))
      (fun ω₁ ω₂ hle h1 => connRel_mono_cfg cs.G_H freePartition hle h1)
    exact hdom
  -- Define for each label `X ∈ smallLabels := cs.labels.filter (wt · ≤ D)` its set of indicators `indList X`.
  let smallLabels : Finset cs.V_ext := cs.labels.filter (fun X => cs.wt X ≤ D)
  let bigEvent (X : cs.V_ext) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}) : Bool :=
    @Decidable.decide (D < cs.physWeight ω X) (Classical.propDecidable _)
  let partnerSet (X : cs.V_ext) : Finset cs.V_ext :=
    cs.labels.filter (fun Y =>
      @Decidable.decide (Y = X ∨ (1 / 4 : ℝ) ≤ cs.G_H.fkEventProb cs.ξ_samp t q
        (fun ω => cs.G_H.connRel freePartition ω X Y)) (Classical.propDecidable _))
  let hitYEvent (X : cs.V_ext) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}) : Bool :=
    @Decidable.decide (∃ Y ∈ cs.labels \ partnerSet X, cs.G_H.connRel freePartition ω X Y) (Classical.propDecidable _)
  let hitPairEvent (X Y : cs.V_ext) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}) : Bool :=
    @Decidable.decide (hitYEvent X ω = true ∨ cs.G_H.connRel freePartition ω X Y) (Classical.propDecidable _)
  -- Pack all indicators over `(X, optY)` in a finite index set `Idx`.
  let Idx := Σ X : cs.V_ext, Option cs.V_ext
  let isBigCase (X : cs.V_ext) : Prop :=
    (1 / 8 : ℝ) ≤ cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X)
  let activeIdx : Finset Idx :=
    smallLabels.biUnion fun X =>
      if @Decidable.decide (isBigCase X) (Classical.propDecidable _) then {⟨X, none⟩}
      else insert ⟨X, none⟩ ((partnerSet X).erase X |>.image (fun Y => ⟨X, some Y⟩))
  let gInd (i : Idx) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}) : Bool :=
    match i.2 with
    | none =>
      if @Decidable.decide (isBigCase i.1) (Classical.propDecidable _) then bigEvent i.1 ω
      else hitYEvent i.1 ω
    | some Y => hitPairEvent i.1 Y ω
  -- 1. Every `gInd i` is increasing.
  have hg_inc : ∀ i ∈ activeIdx, ∀ ω₁ ω₂, ω₁ ≤ ω₂ → gInd i ω₁ = true → gInd i ω₂ = true := by
    intro i _ ω₁ ω₂ hle h1
    cases h2 : i.2 with
    | none =>
      dsimp only [gInd] at h1 ⊢; rw [h2] at h1 ⊢
      split_ifs at h1 ⊢
      · simp only [bigEvent, decide_eq_true_eq] at h1 ⊢
        refine lt_of_lt_of_le h1 (Finset.sum_le_sum_of_subset fun Y hY => ?_)
        simp only [physClass, Finset.mem_filter] at hY ⊢
        exact ⟨hY.1, connRel_mono_cfg _ freePartition hle hY.2⟩
      · simp only [hitYEvent, decide_eq_true_eq] at h1 ⊢
        obtain ⟨Y, hY, hcr⟩ := h1; exact ⟨Y, hY, connRel_mono_cfg _ freePartition hle hcr⟩
    | some Y =>
      dsimp only [gInd] at h1 ⊢; rw [h2] at h1 ⊢
      simp only [hitPairEvent, decide_eq_true_eq] at h1 ⊢
      rcases h1 with hy | hcr
      · left; simp only [hitYEvent, decide_eq_true_eq] at hy ⊢
        obtain ⟨Z, hZ, hcr'⟩ := hy; exact ⟨Z, hZ, connRel_mono_cfg _ freePartition hle hcr'⟩
      · right; exact connRel_mono_cfg _ freePartition hle hcr
  -- 2. In the small-case, `(partnerSet X).card ≤ 8 * D` and every `Y ∈ partnerSet X` has `wt Y ≤ D`.
  have hS_bd : ∀ X ∈ smallLabels, ¬ isBigCase X →
      (partnerSet X).card ≤ 8 * D ∧ (∀ Y ∈ partnerSet X, cs.wt Y ≤ D) := by
    intro X hX hnb
    have hX_lbl : X ∈ cs.labels := (Finset.mem_filter.mp hX).1
    have hlt : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X) < 1 / 8 := by
      dsimp only [isBigCase] at hnb; linarith
    have hhit_le : ∀ Y ∈ partnerSet X,
        (1 / 8 : ℝ) ≤ cs.G_H.fkEventProb cs.ξ_samp t q
          (fun ω => cs.G_H.connRel freePartition ω X Y ∧ cs.physWeight ω X ≤ D) := by
      intro Y hY
      have hYp := (Finset.mem_filter.mp hY).2
      simp only [decide_eq_true_eq] at hYp
      have hconn_lb : (1 / 4 : ℝ) ≤ cs.G_H.fkEventProb cs.ξ_samp t q
          (fun ω => cs.G_H.connRel freePartition ω X Y) := by
        rcases hYp with heq | hge
        · rw [heq]
          have h1 : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.G_H.connRel freePartition ω X X) = 1 := by
            unfold fkEventProb
            rw [show ∑ ω, (if cs.G_H.connRel freePartition ω X X then cs.G_H.fkProb cs.ξ_samp t q ω else 0) =
                ∑ ω, cs.G_H.fkProb cs.ξ_samp t q ω from Finset.sum_congr rfl fun ω _ =>
                  ite_eq_left (Relation.EqvGen.refl X)]
            exact cs.G_H.sum_fkProb_eq_one cs.ξ_samp ht0.le ht1.le hq0
          linarith
        · exact hge
      have hsplit : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.G_H.connRel freePartition ω X Y) ≤
          cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.G_H.connRel freePartition ω X Y ∧ cs.physWeight ω X ≤ D) +
          cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X) := by
        unfold fkEventProb; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        have hnn := cs.G_H.fkProb_nonneg cs.ξ_samp ht0.le ht1.le hq0 ω
        by_cases hc : cs.G_H.connRel freePartition ω X Y <;> by_cases hw : cs.physWeight ω X ≤ D
        · rw [ite_eq_left hc, ite_eq_left ⟨hc, hw⟩, ite_eq_right (not_lt.mpr hw), add_zero]
        · rw [ite_eq_left hc, ite_eq_right (fun h => hw h.2), ite_eq_left (not_le.mp hw), zero_add]
        · rw [ite_eq_right hc]; split_ifs <;> linarith
        · rw [ite_eq_right hc]; split_ifs <;> linarith
      linarith
    have hsum_le : ∑ Y ∈ partnerSet X, cs.G_H.fkEventProb cs.ξ_samp t q
          (fun ω => cs.G_H.connRel freePartition ω X Y ∧ cs.physWeight ω X ≤ D) ≤ (D : ℝ) := by
      have hswap : ∑ Y ∈ partnerSet X, cs.G_H.fkEventProb cs.ξ_samp t q
            (fun ω => cs.G_H.connRel freePartition ω X Y ∧ cs.physWeight ω X ≤ D) =
          cs.G_H.fkExpect cs.ξ_samp t q (fun ω =>
            if cs.physWeight ω X ≤ D then (((partnerSet X).filter
              (fun Y => @Decidable.decide (cs.G_H.connRel freePartition ω X Y) (Classical.propDecidable _))).card : ℝ)
            else 0) := by
        unfold fkEventProb fkExpect
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        dsimp only
        by_cases hw : cs.physWeight ω X ≤ D
        · simp only [hw, ↓reduceIte]
          have hcnt : (((partnerSet X).filter
              (fun Y => @Decidable.decide (cs.G_H.connRel freePartition ω X Y) (Classical.propDecidable _))).card : ℝ) =
              ∑ Y ∈ partnerSet X, if cs.G_H.connRel freePartition ω X Y then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact congrArg (fun s : Finset cs.V_ext => (s.card : ℝ)) (Finset.ext fun Y => by simp)
          rw [hcnt, Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ => by
            by_cases hc : cs.G_H.connRel freePartition ω X Y
            · simp [hc, hw]
            · simp [hc, hw]
        · simp only [hw, ↓reduceIte, mul_zero]; refine Finset.sum_eq_zero fun Y _ => ?_
          simp [hw]
      rw [hswap]; unfold fkExpect
      calc ∑ ω, cs.G_H.fkProb cs.ξ_samp t q ω * _
          ≤ ∑ ω, cs.G_H.fkProb cs.ξ_samp t q ω * (D : ℝ) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (by
              by_cases hw : cs.physWeight ω X ≤ D
              · rw [ite_eq_left hw]
                have hcard_le : ((partnerSet X).filter
                    (fun Y => @Decidable.decide (cs.G_H.connRel freePartition ω X Y) (Classical.propDecidable _))).card ≤
                    cs.physWeight ω X := by
                  let S_p := (partnerSet X).filter
                    (fun Y => @Decidable.decide (cs.G_H.connRel freePartition ω X Y) (Classical.propDecidable _))
                  calc S_p.card ≤ ∑ Y ∈ S_p, cs.wt Y := by
                        rw [Finset.card_eq_sum_ones]
                        exact Finset.sum_le_sum fun Y hY => cs.hwt_pos Y (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).1
                    _ ≤ cs.physWeight ω X := Finset.sum_le_sum_of_subset fun Y hY => by
                        rcases Finset.mem_filter.mp hY with ⟨hYp, hYc⟩
                        rcases Finset.mem_filter.mp hYp with ⟨hYl, _⟩
                        exact Finset.mem_filter.mpr ⟨hYl, by simpa using hYc⟩
                exact_mod_cast (hcard_le.trans hw)
              · rw [ite_eq_right hw]; exact Nat.cast_nonneg D)
              (cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω)
        _ = (D : ℝ) := by rw [← Finset.sum_mul, cs.G_H.sum_fkProb_eq_one _ ht0.le ht1.le hq0, one_mul]
    have hcard_lb : ((partnerSet X).card : ℝ) * (1 / 8 : ℝ) ≤ (D : ℝ) := by
      calc ((partnerSet X).card : ℝ) * (1 / 8 : ℝ)
          = ∑ _Y ∈ partnerSet X, (1 / 8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hhit_le
        _ ≤ (D : ℝ) := hsum_le
    refine ⟨Nat.cast_le (α := ℝ).mp (by push_cast; linarith), fun Y hY => ?_⟩
    by_contra hwt_gt; push Not at hwt_gt
    -- On `X ↔ Y`, `physWeight ω X ≥ wt Y > D`, so `P(X ↔ Y ∧ physWeight ω X ≤ D) = 0`, contradicting `≥ 1/8`!
    have h0 : cs.G_H.fkEventProb cs.ξ_samp t q
        (fun ω => cs.G_H.connRel freePartition ω X Y ∧ cs.physWeight ω X ≤ D) = 0 := by
      unfold fkEventProb; refine Finset.sum_eq_zero fun ω _ => ?_
      rw [ite_eq_right]; rintro ⟨hcr, hle⟩
      have hY_in : Y ∈ cs.physClass ω X := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hY).1, hcr⟩
      have hwt_le : cs.wt Y ≤ cs.physWeight ω X :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hY_in
      omega
    linarith [hhit_le Y hY, h0]
  -- 3. `C_merge * fFun - ∑_{i ∈ activeIdx} 1_{gInd i}` is increasing!
  have hdiff_inc : IsIncreasing (fun ω => C_merge * cs.fFun ω - ∑ i ∈ activeIdx, if gInd i ω = true then (1 : ℝ) else 0) := by
    -- Check one single-edge flip at a time by induction on the number of differing edges!
    have hstep : ∀ (ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H})
        (e : {e : LatticeEdge d // e ∈ inducedEdges cs.H}),
        ω₁ e = false → ω₂ e = true → (∀ e', e' ≠ e → ω₁ e' = ω₂ e') →
        (∑ i ∈ activeIdx, if gInd i ω₂ = true then (1 : ℝ) else 0) -
        (∑ i ∈ activeIdx, if gInd i ω₁ = true then (1 : ℝ) else 0) ≤
        C_merge * (cs.fFun ω₂ - cs.fFun ω₁) := by
      intro ω₁ ω₂ e h1 h2 heq
      obtain ⟨hconn, hf_le⟩ := cs.fFun_single_edge_merger (E_H := {e : LatticeEdge d // e ∈ inducedEdges cs.H}) e h1 h2 heq
      let a := cs.G_H.src e; let b := cs.G_H.dst e
      let flipped := activeIdx.filter (fun i => gInd i ω₁ = false ∧ gInd i ω₂ = true)
      have hle_cfg : ω₁ ≤ ω₂ := fun e' he' => by
        by_cases hee : e' = e
        · subst hee; rw [h1] at he'; cases he'
        · rwa [← heq e' hee]
      have hsum_eq : (∑ i ∈ activeIdx, if gInd i ω₂ = true then (1 : ℝ) else 0) -
          (∑ i ∈ activeIdx, if gInd i ω₁ = true then (1 : ℝ) else 0) = (flipped.card : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        calc _ = ∑ i ∈ activeIdx, if gInd i ω₁ = false ∧ gInd i ω₂ = true then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun i hi => by
                cases hv1 : gInd i ω₁ <;> cases hv2 : gInd i ω₂
                · simp
                · simp
                · exfalso; have := hg_inc i hi ω₁ ω₂ hle_cfg hv1; rw [hv2] at this; cases this
                · simp
          _ = (flipped.card : ℝ) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq]
      by_cases hemp : flipped = ∅
      · rw [hemp, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg hCmerge_nn (by linarith)
      · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        -- Since `i₀` flipped, `physClass ω₁ i₀.1` strictly grew, so `a` and `b` are in DISTINCT marked classes!
        have hi₀_act : i₀ ∈ activeIdx := (Finset.mem_filter.mp hi₀).1
        have hi₀_fl := (Finset.mem_filter.mp hi₀).2
        have hX₀_mem : i₀.1 ∈ smallLabels := by
          rcases Finset.mem_biUnion.mp hi₀_act with ⟨X, hX, hmem⟩
          split_ifs at hmem
          · simp only [Finset.mem_singleton] at hmem; rwa [hmem]
          · rcases Finset.mem_insert.mp hmem with rfl | hmem'
            · exact hX
            · rcases Finset.mem_image.mp hmem' with ⟨_, _, rfl⟩; exact hX
        have hX₀_lbl : i₀.1 ∈ cs.labels := (Finset.mem_filter.mp hX₀_mem).1
        have hclass_grew : ∃ Z ∈ cs.labels, cs.G_H.connRel freePartition ω₂ i₀.1 Z ∧
            ¬ cs.G_H.connRel freePartition ω₁ i₀.1 Z := by
          by_contra hall; push Not at hall
          have hsame : ∀ Y ∈ cs.labels, cs.G_H.connRel freePartition ω₂ i₀.1 Y ↔
              cs.G_H.connRel freePartition ω₁ i₀.1 Y := fun Y hY =>
            ⟨hall Y hY, connRel_mono_cfg _ freePartition hle_cfg⟩
          have hcls_eq : cs.physClass ω₂ i₀.1 = cs.physClass ω₁ i₀.1 := by
            ext Y; simp only [physClass, Finset.mem_filter]
            exact ⟨fun ⟨hY, hr⟩ => ⟨hY, (hsame Y hY).mp hr⟩, fun ⟨hY, hr⟩ => ⟨hY, (hsame Y hY).mpr hr⟩⟩
          cases hopt : i₀.2 with
          | none =>
            have hf1 := hi₀_fl.1; have hf2 := hi₀_fl.2
            dsimp only [gInd] at hf1 hf2; rw [hopt] at hf1 hf2
            split_ifs at hf1 hf2
            · simp only [bigEvent, decide_eq_false_iff_not, decide_eq_true_eq] at hf1 hf2
              dsimp only [physWeight] at hf1 hf2; rw [hcls_eq] at hf2; exact hf1 hf2
            · simp only [hitYEvent, decide_eq_false_iff_not, decide_eq_true_eq] at hf1 hf2
              obtain ⟨Y, hY, hr⟩ := hf2; exact hf1 ⟨Y, hY, (hsame Y (Finset.mem_sdiff.mp hY).1).mp hr⟩
          | some Y =>
            have hf1 := hi₀_fl.1; have hf2 := hi₀_fl.2
            dsimp only [gInd] at hf1 hf2; rw [hopt] at hf1 hf2
            simp only [hitPairEvent, decide_eq_false_iff_not, decide_eq_true_eq, hitYEvent] at hf1 hf2
            push Not at hf1
            rcases hf2 with ⟨Z, hZ, hr⟩ | hr
            · exact hf1.1 Z hZ ((hsame Z (Finset.mem_sdiff.mp hZ).1).mp hr)
            · exact hf1.2 (by
                have hY_lbl : Y ∈ cs.labels := by
                  rcases Finset.mem_biUnion.mp hi₀_act with ⟨X, _, hmem⟩
                  split_ifs at hmem
                  · simp only [Finset.mem_singleton] at hmem; rw [hmem] at hopt; cases hopt
                  · rcases Finset.mem_insert.mp hmem with heqX | hmem'
                    · rw [heqX] at hopt; cases hopt
                    · rcases Finset.mem_image.mp hmem' with ⟨Y', hY', heq'⟩
                      have hYY : Y' = Y := by
                        have := congrArg Sigma.snd heq'; rw [hopt] at this; exact Option.some.inj this
                      subst hYY; exact (Finset.mem_filter.mp (Finset.mem_erase.mp hY').2).1
                exact (hsame Y hY_lbl).mp hr)
        obtain ⟨Z₀, hZ₀, hcr2, hncr1⟩ := hclass_grew
        have ha_b_diff : ¬ cs.G_H.connRel freePartition ω₁ a b := fun hab => by
          rcases (hconn i₀.1 Z₀).mp hcr2 with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact hncr1 h
          · exact hncr1 (Relation.EqvGen.trans _ _ _ h1' (Relation.EqvGen.trans _ _ _ hab h2'))
          · exact hncr1 (Relation.EqvGen.trans _ _ _ h1' (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hab) h2'))
        have hma : ∃ La ∈ cs.labels, cs.G_H.connRel freePartition ω₁ a La := by
          rcases (hconn i₀.1 Z₀).mp hcr2 with h | ⟨h1', _⟩ | ⟨_, h2'⟩
          · exact (hncr1 h).elim
          · exact ⟨i₀.1, hX₀_lbl, Relation.EqvGen.symm _ _ h1'⟩
          · exact ⟨Z₀, hZ₀, h2'⟩
        have hmb : ∃ Lb ∈ cs.labels, cs.G_H.connRel freePartition ω₁ b Lb := by
          rcases (hconn i₀.1 Z₀).mp hcr2 with h | ⟨_, h2'⟩ | ⟨h1', _⟩
          · exact (hncr1 h).elim
          · exact ⟨Z₀, hZ₀, h2'⟩
          · exact ⟨i₀.1, hX₀_lbl, Relation.EqvGen.symm _ _ h1'⟩
        obtain ⟨La, hLa, haLa⟩ := hma
        obtain ⟨Lb, hLb, hbLb⟩ := hmb
        -- `physClass ω₁ La ≠ physClass ω₁ Lb` and they merge in `ω₂`, so `fFun ω₂ - fFun ω₁ ≥ 1`!
        have hCa_ne_Cb : cs.physClass ω₁ La ≠ cs.physClass ω₁ Lb := fun heqC => by
          have : Lb ∈ cs.physClass ω₁ La := by
            rw [heqC]; exact Finset.mem_filter.mpr ⟨hLb, Relation.EqvGen.refl _⟩
          have hlab := (Finset.mem_filter.mp this).2
          exact ha_b_diff (Relation.EqvGen.trans _ _ _ haLa (Relation.EqvGen.trans _ _ _ hlab (Relation.EqvGen.symm _ _ hbLb)))
        have hf_step1 : (1 : ℝ) ≤ cs.fFun ω₂ - cs.fFun ω₁ := by
          let S1 := cs.labels.image (fun X => cs.physClass ω₁ X)
          let S2 := cs.labels.image (fun X => cs.physClass ω₂ X)
          let mapC (C : Finset cs.V_ext) :=
            @Finset.filter _ (fun Y => ∃ X ∈ C, cs.G_H.connRel freePartition ω₂ X Y)
              (fun _ => Classical.propDecidable _) cs.labels
          have hS2_eq : S2 = S1.image mapC := by
            ext C'; simp only [S1, S2, Finset.mem_image]; constructor
            · rintro ⟨X, hX, rfl⟩; refine ⟨cs.physClass ω₁ X, ⟨X, hX, rfl⟩, ?_⟩
              ext Y; simp only [physClass, mapC, Finset.mem_filter]; constructor
              · rintro ⟨hY, Z, ⟨_, hXZ⟩, hZY⟩
                exact ⟨hY, Relation.EqvGen.trans _ _ _ (connRel_mono_cfg _ freePartition hle_cfg hXZ) hZY⟩
              · rintro ⟨hY, hXY⟩; exact ⟨hY, X, ⟨hX, Relation.EqvGen.refl _⟩, hXY⟩
            · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; refine ⟨X, hX, ?_⟩
              ext Y; simp only [physClass, mapC, Finset.mem_filter]; constructor
              · rintro ⟨hY, hXY⟩; exact ⟨hY, X, ⟨hX, Relation.EqvGen.refl _⟩, hXY⟩
              · rintro ⟨hY, Z, ⟨_, hXZ⟩, hZY⟩
                exact ⟨hY, Relation.EqvGen.trans _ _ _ (connRel_mono_cfg _ freePartition hle_cfg hXZ) hZY⟩
          have hCa_mem : cs.physClass ω₁ La ∈ S1 := Finset.mem_image_of_mem _ hLa
          have hCb_mem : cs.physClass ω₁ Lb ∈ S1 := Finset.mem_image_of_mem _ hLb
          have hmap_eq : mapC (cs.physClass ω₁ La) = mapC (cs.physClass ω₁ Lb) := by
            have hab2 : cs.G_H.connRel freePartition ω₂ La Lb :=
              (hconn La Lb).mpr (Or.inr (Or.inl ⟨Relation.EqvGen.symm _ _ haLa, hbLb⟩))
            ext Y; simp only [mapC, physClass, Finset.mem_filter]; constructor
            · rintro ⟨hY, Z, ⟨_, hLaZ⟩, hZY⟩
              exact ⟨hY, Lb, ⟨hLb, Relation.EqvGen.refl _⟩,
                Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hab2)
                  (Relation.EqvGen.trans _ _ _ (connRel_mono_cfg _ freePartition hle_cfg hLaZ) hZY)⟩
            · rintro ⟨hY, Z, ⟨_, hLbZ⟩, hZY⟩
              exact ⟨hY, La, ⟨hLa, Relation.EqvGen.refl _⟩,
                Relation.EqvGen.trans _ _ _ hab2
                  (Relation.EqvGen.trans _ _ _ (connRel_mono_cfg _ freePartition hle_cfg hLbZ) hZY)⟩
          have hlt : S2.card < S1.card := by
            rw [hS2_eq]
            have hsub : S1.image mapC = (S1.erase (cs.physClass ω₁ Lb)).image mapC := by
              ext C'; simp only [Finset.mem_image]; constructor
              · rintro ⟨C, hC, rfl⟩
                by_cases hcb : C = cs.physClass ω₁ Lb
                · exact ⟨cs.physClass ω₁ La, Finset.mem_erase.mpr ⟨hCa_ne_Cb, hCa_mem⟩, by rw [hcb, hmap_eq]⟩
                · exact ⟨C, Finset.mem_erase.mpr ⟨hcb, hC⟩, rfl⟩
              · rintro ⟨C, hC, rfl⟩; exact ⟨C, Finset.mem_of_mem_erase hC, rfl⟩
            rw [hsub]
            exact lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem hCb_mem)
          unfold fFun
          have : (S2.card : ℝ) + 1 ≤ (S1.card : ℝ) := by exact_mod_cast hlt
          linarith
        -- Every flipped indicator belongs to an `X ∈ smallLabels` in `physClass ω₁ La ∪ physClass ω₁ Lb`
        -- whose class has previous weight `≤ K_wt`.
        let eligX := smallLabels.filter (fun X =>
          (cs.G_H.connRel freePartition ω₁ X La ∨ cs.G_H.connRel freePartition ω₁ X Lb) ∧
          cs.physWeight ω₁ X ≤ K_wt)
        have hcard_elig : eligX.card ≤ 2 * K_wt := by
          let E1 := eligX.filter (fun X => cs.G_H.connRel freePartition ω₁ X La)
          let E2 := eligX.filter (fun X => cs.G_H.connRel freePartition ω₁ X Lb)
          have hsub : eligX ⊆ E1 ∪ E2 := fun X hX => by
            rcases (Finset.mem_filter.mp hX).2.1 with h | h
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hX, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hX, h⟩)
          have hbd_side : ∀ (L : cs.V_ext), (eligX.filter (fun X => cs.G_H.connRel freePartition ω₁ X L)).card ≤ K_wt := by
            intro L
            set E := eligX.filter (fun X => cs.G_H.connRel freePartition ω₁ X L)
            by_cases hEn : E = ∅
            · rw [hEn, Finset.card_empty]; exact Nat.zero_le _
            · obtain ⟨X₀, hX₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEn
              have hX₀_wt : cs.physWeight ω₁ X₀ ≤ K_wt := (Finset.mem_filter.mp (Finset.mem_filter.mp hX₀).1).2.2
              have hX₀_L := (Finset.mem_filter.mp hX₀).2
              calc E.card = ∑ _X ∈ E, 1 := by simp
                _ ≤ ∑ X ∈ E, cs.wt X := Finset.sum_le_sum fun X hX =>
                    cs.hwt_pos X (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).1).1
                _ ≤ cs.physWeight ω₁ X₀ := Finset.sum_le_sum_of_subset fun X hX => by
                    have hXL := (Finset.mem_filter.mp hX).2
                    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).1).1,
                      Relation.EqvGen.trans _ _ _ hX₀_L (Relation.EqvGen.symm _ _ hXL)⟩
                _ ≤ K_wt := hX₀_wt
          calc eligX.card ≤ (E1 ∪ E2).card := Finset.card_le_card hsub
            _ ≤ E1.card + E2.card := Finset.card_union_le _ _
            _ ≤ K_wt + K_wt := Nat.add_le_add (hbd_side La) (hbd_side Lb)
            _ = 2 * K_wt := by omega
        have hfib_le : ∀ X ∈ smallLabels, (activeIdx.filter (fun i => i.1 = X)).card ≤ 8 * D := by
          intro X hX
          have hsub : activeIdx.filter (fun i => i.1 = X) ⊆
              (if @Decidable.decide (isBigCase X) (Classical.propDecidable _) then {⟨X, none⟩}
               else insert ⟨X, none⟩ (((partnerSet X).erase X).image (fun Y => ⟨X, some Y⟩))) := by
            intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hi_a, rfl⟩
            rcases Finset.mem_biUnion.mp hi_a with ⟨X', _, hmem⟩
            split_ifs at hmem
            · simp only [Finset.mem_singleton] at hmem
              have hiX : i.1 = X' := congrArg Sigma.fst hmem
              subst hiX; rw [hmem]; split_ifs <;> simp
            · rcases Finset.mem_insert.mp hmem with h1' | h2'
              · have hiX : i.1 = X' := congrArg Sigma.fst h1'
                subst hiX; rw [h1']; split_ifs <;> simp
              · rcases Finset.mem_image.mp h2' with ⟨Y, hY, hEq⟩
                have hiX : i.1 = X' := congrArg Sigma.fst hEq.symm
                subst hiX; rw [← hEq]
                split_ifs with hbi
                · exact absurd (by assumption) (by assumption)
                · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hY)
          refine (Finset.card_le_card hsub).trans ?_
          split_ifs with hb
          · simp; omega
          · have hnb : ¬ isBigCase X := by simpa using hb
            have hcardS := (hS_bd X hX hnb).1
            have hX_in_S : X ∈ partnerSet X := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hX).1, by simp⟩
            calc (insert (⟨X, none⟩ : Idx) (((partnerSet X).erase X).image (fun Y => (⟨X, some Y⟩ : Idx)))).card
                ≤ (((partnerSet X).erase X).image (fun Y => (⟨X, some Y⟩ : Idx))).card + 1 := Finset.card_insert_le _ _
              _ ≤ ((partnerSet X).erase X).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
              _ = (partnerSet X).card := by rw [Finset.card_erase_of_mem hX_in_S]; have := Finset.card_pos.mpr ⟨X, hX_in_S⟩; omega
              _ ≤ 8 * D := hcardS
        have hfl_sub : flipped ⊆ eligX.biUnion (fun X => activeIdx.filter (fun i => i.1 = X)) := by
          intro i hi
          have hi_a := (Finset.mem_filter.mp hi).1
          have hi_f := (Finset.mem_filter.mp hi).2
          have hXi_sm : i.1 ∈ smallLabels := by
            rcases Finset.mem_biUnion.mp hi_a with ⟨X, hX, hmem⟩
            split_ifs at hmem
            · simp only [Finset.mem_singleton] at hmem; rwa [hmem]
            · rcases Finset.mem_insert.mp hmem with h1' | h2'
              · rw [h1']; exact hX
              · rcases Finset.mem_image.mp h2' with ⟨_, _, hEq⟩; rw [← hEq]; exact hX
          have hXi_lbl : i.1 ∈ cs.labels := (Finset.mem_filter.mp hXi_sm).1
          have hwt_le : cs.physWeight ω₁ i.1 ≤ K_wt := by
            by_cases hb : isBigCase i.1
            · have hf1 := hi_f.1
              have hnone : i.2 = none := by
                rcases Finset.mem_biUnion.mp hi_a with ⟨X, _, hmem⟩
                have hXeq : X = i.1 := by
                  split_ifs at hmem
                  · simp only [Finset.mem_singleton] at hmem; exact (congrArg Sigma.fst hmem).symm
                  · rcases Finset.mem_insert.mp hmem with h1' | h2'
                    · exact (congrArg Sigma.fst h1').symm
                    · rcases Finset.mem_image.mp h2' with ⟨_, _, hEq⟩; exact congrArg Sigma.fst hEq
                subst hXeq; rw [if_pos (by simpa using hb)] at hmem
                simp only [Finset.mem_singleton] at hmem; exact congrArg Sigma.snd hmem
              dsimp only [gInd] at hf1; rw [hnone, if_pos (by simpa using hb)] at hf1
              simp only [bigEvent, decide_eq_false_iff_not, not_lt] at hf1
              dsimp only [K_wt]; nlinarith [hf1, hD]
            · have hhit_false : hitYEvent i.1 ω₁ = false := by
                cases hopt : i.2 with
                | none =>
                  have hf1 := hi_f.1; dsimp only [gInd] at hf1
                  rw [hopt, if_neg (by simpa using hb)] at hf1; exact hf1
                | some Y =>
                  have hf1 := hi_f.1; dsimp only [gInd] at hf1; rw [hopt] at hf1
                  simp only [hitPairEvent, decide_eq_false_iff_not] at hf1
                  push Not at hf1; exact Bool.eq_false_iff.mpr hf1.1
              have hsubS : cs.physClass ω₁ i.1 ⊆ partnerSet i.1 := fun Z hZ => by
                by_contra hnot
                have hZ_lbl := (Finset.mem_filter.mp hZ).1
                have hZ_cr := (Finset.mem_filter.mp hZ).2
                have : hitYEvent i.1 ω₁ = true := by
                  simp only [hitYEvent, decide_eq_true_eq]
                  exact ⟨Z, Finset.mem_sdiff.mpr ⟨hZ_lbl, hnot⟩, hZ_cr⟩
                rw [this] at hhit_false; cases hhit_false
              obtain ⟨hcS, hwS⟩ := hS_bd i.1 hXi_sm hb
              calc cs.physWeight ω₁ i.1
                  ≤ ∑ Z ∈ partnerSet i.1, cs.wt Z := Finset.sum_le_sum_of_subset hsubS
                _ ≤ ∑ _Z ∈ partnerSet i.1, D := Finset.sum_le_sum hwS
                _ = (partnerSet i.1).card * D := by rw [Finset.sum_const, smul_eq_mul]
                _ ≤ (8 * D) * D := Nat.mul_le_mul_right D hcS
                _ = K_wt := by dsimp only [K_wt]; ring
          have hconn_ab : cs.G_H.connRel freePartition ω₁ i.1 La ∨ cs.G_H.connRel freePartition ω₁ i.1 Lb := by
            -- Since `gInd i` flipped, `physClass ω₁ i.1 ≠ physClass ω₂ i.1`.
            by_contra hneither; push Not at hneither
            have hsame : ∀ Z ∈ cs.labels, cs.G_H.connRel freePartition ω₂ i.1 Z ↔
                cs.G_H.connRel freePartition ω₁ i.1 Z := fun Z _ =>
              ⟨fun h2' => by
                rcases (hconn i.1 Z).mp h2' with h | ⟨h1', _⟩ | ⟨h1', _⟩
                · exact h
                · exact (hneither.1 (Relation.EqvGen.trans _ _ _ h1' haLa)).elim
                · exact (hneither.2 (Relation.EqvGen.trans _ _ _ h1' hbLb)).elim,
               connRel_mono_cfg _ freePartition hle_cfg⟩
            have hcls_eq : cs.physClass ω₂ i.1 = cs.physClass ω₁ i.1 := by
              ext Z; simp only [physClass, Finset.mem_filter]
              exact ⟨fun ⟨hZ, hr⟩ => ⟨hZ, (hsame Z hZ).mp hr⟩, fun ⟨hZ, hr⟩ => ⟨hZ, (hsame Z hZ).mpr hr⟩⟩
            cases hopt : i.2 with
            | none =>
              have hf1 := hi_f.1; have hf2 := hi_f.2; dsimp only [gInd] at hf1 hf2; rw [hopt] at hf1 hf2
              split_ifs at hf1 hf2
              · simp only [bigEvent, decide_eq_false_iff_not, decide_eq_true_eq] at hf1 hf2
                dsimp only [physWeight] at hf1 hf2; rw [hcls_eq] at hf2; exact hf1 hf2
              · simp only [hitYEvent, decide_eq_false_iff_not, decide_eq_true_eq] at hf1 hf2
                obtain ⟨Z, hZ, hr⟩ := hf2; exact hf1 ⟨Z, hZ, (hsame Z (Finset.mem_sdiff.mp hZ).1).mp hr⟩
            | some Y =>
              have hf1 := hi_f.1; have hf2 := hi_f.2; dsimp only [gInd] at hf1 hf2; rw [hopt] at hf1 hf2
              simp only [hitPairEvent, decide_eq_false_iff_not, decide_eq_true_eq, hitYEvent] at hf1 hf2
              push Not at hf1
              rcases hf2 with ⟨Z, hZ, hr⟩ | hr
              · exact hf1.1 Z hZ ((hsame Z (Finset.mem_sdiff.mp hZ).1).mp hr)
              · have hY_lbl : Y ∈ cs.labels := by
                  rcases Finset.mem_biUnion.mp hi_a with ⟨X, _, hmem⟩
                  split_ifs at hmem
                  · simp only [Finset.mem_singleton] at hmem; rw [hmem] at hopt; cases hopt
                  · rcases Finset.mem_insert.mp hmem with h1' | h2'
                    · rw [h1'] at hopt; cases hopt
                    · rcases Finset.mem_image.mp h2' with ⟨Y', hY', hEq⟩
                      have : Y' = Y := Option.some.inj (by simpa [hopt] using congrArg Sigma.snd hEq)
                      subst this; exact (Finset.mem_filter.mp (Finset.mem_erase.mp hY').2).1
                exact hf1.2 ((hsame Y hY_lbl).mp hr)
          exact Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_filter.mpr ⟨hXi_sm, hconn_ab, hwt_le⟩,
            Finset.mem_filter.mpr ⟨hi_a, rfl⟩⟩
        have hfl_card : flipped.card ≤ 2 * K_wt * (8 * D) := by
          calc flipped.card
              ≤ (eligX.biUnion fun X => activeIdx.filter (fun i => i.1 = X)).card := Finset.card_le_card hfl_sub
            _ ≤ ∑ X ∈ eligX, (activeIdx.filter (fun i => i.1 = X)).card := Finset.card_biUnion_le
            _ ≤ ∑ _X ∈ eligX, (8 * D) := Finset.sum_le_sum fun X hX => hfib_le X (Finset.mem_filter.mp hX).1
            _ = eligX.card * (8 * D) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (2 * K_wt) * (8 * D) := Nat.mul_le_mul_right _ hcard_elig
        have hfl_r : (flipped.card : ℝ) ≤ C_merge := by dsimp only [C_merge]; exact_mod_cast hfl_card
        nlinarith [hfl_r, hf_step1, hCmerge_nn]
    -- Induct on the cardinality of `{e | ω₁ e = false ∧ ω₂ e = true}`.
    intro ω₁ ω₂ hle
    suffices h : ∀ (k : ℕ) (a b : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H}),
        a ≤ b → (Finset.univ.filter fun e => a e = false ∧ b e = true).card = k →
        C_merge * cs.fFun a - (∑ i ∈ activeIdx, if gInd i a = true then (1 : ℝ) else 0) ≤
        C_merge * cs.fFun b - (∑ i ∈ activeIdx, if gInd i b = true then (1 : ℝ) else 0) from
      h _ ω₁ ω₂ hle rfl
    intro k; induction k with
    | zero =>
      intro a b hab hc
      have heq : a = b := by
        funext e; cases ha : a e <;> cases hb : b e
        · rfl
        · exfalso
          have hne : (Finset.univ.filter fun e' => a e' = false ∧ b e' = true).Nonempty :=
            ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ha, hb⟩⟩
          have hpos := Finset.card_pos.mpr hne; omega
        · exfalso; have := hab e ha; rw [hb] at this; cases this
        · rfl
      subst heq; exact le_rfl
    | succ k ih =>
      intro a b hab hc
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun e => a e = false ∧ b e = true).card)
      have hae : a e = false := (Finset.mem_filter.mp he).2.1
      have hbe : b e = true := (Finset.mem_filter.mp he).2.2
      let a' : Config _ := Function.update a e true
      have hst := hstep a a' e hae (Function.update_self e true a) (fun e' hne => (Function.update_of_ne hne true a).symm)
      have ha'b : a' ≤ b := fun e' he' => by
        by_cases hee : e' = e
        · subst hee; exact hbe
        · rw [show a' e' = a e' from Function.update_of_ne hee true a] at he'; exact hab e' he'
      have hc' : (Finset.univ.filter fun e' => a' e' = false ∧ b e' = true).card = k := by
        have hsub : Finset.univ.filter (fun e' => a' e' = false ∧ b e' = true) =
            (Finset.univ.filter (fun e' => a e' = false ∧ b e' = true)).erase e := by
          ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hee : e' = e
          · subst hee; simp [a']
          · simp [a', hee, Function.update_of_ne hee]
        rw [hsub, Finset.card_erase_of_mem he, hc]; omega
      linarith [hst, ih a' b ha'b hc']
  -- Apply `Charge.fk_charge_merger_variance`.
  have hvar_sum : ∑ i ∈ activeIdx,
      cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0) ≤
      C_merge * ∑ e : {e : LatticeEdge d // e ∈ inducedEdges cs.H},
        cs.G_H.fkCov cs.ξ_samp t q cs.fFun (fun ω => if ω e = true then 1 else 0) :=
    cs.G_H.fk_charge_merger_variance cs.ξ_samp ht0.le ht1.le hq activeIdx gInd cs.fFun hg_inc hdiff_inc
  -- 4. Per-label bound: for each `X ∈ smallLabels`,
  --    `μ(defective small class of X) ≤ C_prob * (∑_{i ∈ fiber X} Var(1_{gInd i}) + μ(L_H^c))`.
  have hlabel_bd : ∀ X ∈ smallLabels,
      cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.isDefectiveClass ω (cs.physClass ω X)) ≤
      C_prob * ((∑ i ∈ activeIdx.filter (fun i => i.1 = X),
          cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0)) +
        cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω)) := by
    intro X hX
    have hX_lbl : X ∈ cs.labels := (Finset.mem_filter.mp hX).1
    have hvar_eq : ∀ (g : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H} → Bool),
        cs.G_H.fkVar cs.ξ_samp t q (fun ω => if g ω = true then 1 else 0) =
        cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => g ω = true) *
        (1 - cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => g ω = true)) := fun g => by
      have hsq : ∀ ω, (if g ω = true then (1 : ℝ) else 0) ^ 2 = if g ω = true then 1 else 0 := fun ω => by
        cases g ω <;> norm_num
      have he : cs.G_H.fkExpect cs.ξ_samp t q (fun ω => if g ω = true then 1 else 0) =
          cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => g ω = true) := by
        unfold fkExpect fkEventProb; exact Finset.sum_congr rfl fun ω _ => by cases h : g ω <;> simp [h]
      have hmul : ∑ ω, cs.G_H.fkProb cs.ξ_samp t q ω * ((if g ω = true then (1 : ℝ) else 0) * if g ω = true then 1 else 0) =
          cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => g ω = true) := by
        unfold fkEventProb; exact Finset.sum_congr rfl fun ω _ => by cases h : g ω <;> simp [h]
      have he' : ∑ ω, cs.G_H.fkProb cs.ξ_samp t q ω * (if g ω = true then (1 : ℝ) else 0) =
          cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => g ω = true) := by
        unfold fkEventProb; exact Finset.sum_congr rfl fun ω _ => by cases h : g ω <;> simp [h]
      unfold fkVar fkCov fkExpect; dsimp only; rw [hmul, he']; ring
    have hvar_nn : ∀ i, 0 ≤ cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0) := fun i => by
      rw [hvar_eq]
      have hp_nn : 0 ≤ cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd i ω = true) :=
        Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω; exact le_rfl]
      have hp_le1 : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd i ω = true) ≤ 1 := by
        unfold fkEventProb
        exact (Finset.sum_le_sum fun ω _ => by split_ifs <;> [exact le_rfl; exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω]).trans_eq
          (cs.G_H.sum_fkProb_eq_one _ ht0.le ht1.le hq0)
      nlinarith
    have hLH_nn : 0 ≤ cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) :=
      Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω; exact le_rfl]
    by_cases hbig : isBigCase X
    · -- Case A: `μ(|C_X| > D) ≥ 1/8`.
      have hi_mem : (⟨X, none⟩ : Idx) ∈ activeIdx.filter (fun i => i.1 = X) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨X, hX, ?_⟩, rfl⟩
        rw [if_pos (by simpa using hbig)]; exact Finset.mem_singleton_self _
      have hg_eq : ∀ ω, gInd ⟨X, none⟩ ω = true ↔ D < cs.physWeight ω X := fun ω => by
        dsimp only [gInd]; rw [if_pos (by simpa using hbig)]; simp [bigEvent]
      have hprob_eq : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) =
          cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X) := by
        unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : D < cs.physWeight ω X
        · rw [ite_eq_left ((hg_eq ω).mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt (hg_eq ω).mp h), ite_eq_right h]
      have hdef_le : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.isDefectiveClass ω (cs.physClass ω X)) ≤
          1 - cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X) := by
        have h1 := cs.G_H.sum_fkProb_eq_one cs.ξ_samp ht0.le ht1.le hq0
        have hadd : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.isDefectiveClass ω (cs.physClass ω X)) +
            cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X) ≤ 1 := by
          unfold fkEventProb
          rw [← Finset.sum_add_distrib, ← h1]
          refine Finset.sum_le_sum fun ω _ => ?_
          have hnn := cs.G_H.fkProb_nonneg cs.ξ_samp ht0.le ht1.le hq0 ω
          by_cases hd' : cs.isDefectiveClass ω (cs.physClass ω X)
          · have hnot : ¬ (D < cs.physWeight ω X) := not_lt.mpr hd'.1
            rw [ite_eq_left hd', ite_eq_right hnot, add_zero]
          · rw [ite_eq_right hd']; split_ifs <;> linarith
        linarith [hadd]
      have hvar_lb : (1 / 8 : ℝ) * (1 - cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X)) ≤
          cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, none⟩ ω = true then 1 else 0) := by
        rw [hvar_eq, hprob_eq]
        have hle1 : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X) ≤ 1 := by
          unfold fkEventProb
          exact (Finset.sum_le_sum fun ω _ => by split_ifs <;> [exact le_rfl; exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω]).trans_eq
            (cs.G_H.sum_fkProb_eq_one _ ht0.le ht1.le hq0)
        have hsub_nn : 0 ≤ 1 - cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X) := sub_nonneg.mpr hle1
        exact mul_le_mul_of_nonneg_right hbig hsub_nn
      have h8_le : (8 : ℝ) ≤ C_prob :=
        (le_max_left 8 _).trans (le_max_left _ _)
      have hfib_lb : cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, none⟩ ω = true then 1 else 0) ≤
          ∑ i ∈ activeIdx.filter (fun i => i.1 = X),
            cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0) := by
        let fib := activeIdx.filter (fun i => i.1 = X)
        let fv : Idx → ℝ := fun i => cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0)
        change fv ⟨X, none⟩ ≤ ∑ i ∈ fib, fv i
        have hi' : (⟨X, none⟩ : Idx) ∈ fib := hi_mem
        rw [← Finset.add_sum_erase fib fv hi']
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hvar_nn i)
      calc cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.isDefectiveClass ω (cs.physClass ω X))
          ≤ 1 - cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X) := hdef_le
        _ = 8 * ((1 / 8 : ℝ) * (1 - cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X))) := by ring
        _ ≤ 8 * cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, none⟩ ω = true then 1 else 0) :=
            mul_le_mul_of_nonneg_left hvar_lb (by norm_num)
        _ ≤ 8 * (∑ i ∈ activeIdx.filter (fun i => i.1 = X),
              cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hfib_lb (by norm_num)
        _ ≤ C_prob * ((∑ i ∈ activeIdx.filter (fun i => i.1 = X),
              cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0)) +
              cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω)) :=
            mul_le_mul h8_le (le_add_of_nonneg_right hLH_nn)
              (Finset.sum_nonneg fun i _ => hvar_nn i) hCprob_pos.le
    · -- Case B: `μ(|C_X| > D) < 1/8`.
      let S := partnerSet X
      let Y := cs.labels \ S
      obtain ⟨hS_card, hS_wt⟩ := hS_bd X hX hbig
      have hX_in_S : X ∈ S := Finset.mem_filter.mpr ⟨hX_lbl, by simp⟩
      -- (B1) Greedy avoidance bound for `g0 = hitYEvent X`: `μ(g0 = 0) ≥ (3/4) * 2^(-8D)`.
      have hg0_mem : (⟨X, none⟩ : Idx) ∈ activeIdx.filter (fun i => i.1 = X) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨X, hX, ?_⟩, rfl⟩
        rw [if_neg (by simpa using hbig)]; exact Finset.mem_insert_self _ _
      have hg0_eq : ∀ ω, gInd ⟨X, none⟩ ω = true ↔ ∃ y ∈ Y, cs.G_H.connRel freePartition ω X y := fun ω => by
        dsimp only [gInd]; rw [if_neg (by simpa using hbig)]; simp [hitYEvent, Y, S]
      have hg0_avoid : (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (8 * D) ≤
          1 - cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) := by
        have hgr := cs.G_H.fk_charge_greedy_avoidance cs.ξ_samp ht0.le ht1.le hq Y
          (fun y ω => cs.G_H.connRel freePartition ω X y)
          (fun y _ ω₁ ω₂ hle hcr => connRel_mono_cfg _ freePartition hle hcr)
          (fun y hy => by
            have hy_notS := (Finset.mem_sdiff.mp hy).2
            have hlt : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.G_H.connRel freePartition ω X y) < 1 / 4 := by
              by_contra hge; push Not at hge
              exact hy_notS (by simp only [S, partnerSet, Finset.mem_filter, decide_eq_true_eq]; exact ⟨(Finset.mem_sdiff.mp hy).1, Or.inr hge⟩)
            exact hlt)
          (M := 8 * D)
          (by
            intro groups hgsY hpd hgs_ge
            have hlt_big : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X) < 1 / 8 := by
              dsimp only [isBigCase] at hbig; linarith
            have hg_lb : ∀ g ∈ groups, (1 / 8 : ℝ) ≤
                cs.G_H.fkExpect cs.ξ_samp t q (fun ω =>
                  if cs.physWeight ω X ≤ D then
                    ((g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card : ℝ)
                  else 0) := by
              intro g hg
              have hsplit : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ∃ y ∈ g, cs.G_H.connRel freePartition ω X y) ≤
                  cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => (∃ y ∈ g, cs.G_H.connRel freePartition ω X y) ∧ cs.physWeight ω X ≤ D) +
                  cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => D < cs.physWeight ω X) := by
                unfold fkEventProb; rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun ω _ => ?_
                have hnn := cs.G_H.fkProb_nonneg cs.ξ_samp ht0.le ht1.le hq0 ω
                by_cases h1 : ∃ y ∈ g, cs.G_H.connRel freePartition ω X y <;> by_cases hw : cs.physWeight ω X ≤ D
                · rw [ite_eq_left h1, ite_eq_left ⟨h1, hw⟩, ite_eq_right (not_lt.mpr hw), add_zero]
                · rw [ite_eq_left h1, ite_eq_right (fun h => hw h.2), ite_eq_left (not_le.mp hw), zero_add]
                · rw [ite_eq_right h1]; split_ifs <;> linarith
                · rw [ite_eq_right h1]; split_ifs <;> linarith
              have hle_exp : cs.G_H.fkEventProb cs.ξ_samp t q
                    (fun ω => (∃ y ∈ g, cs.G_H.connRel freePartition ω X y) ∧ cs.physWeight ω X ≤ D) ≤
                  cs.G_H.fkExpect cs.ξ_samp t q (fun ω =>
                    if cs.physWeight ω X ≤ D then
                      ((g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card : ℝ)
                    else 0) := by
                unfold fkEventProb fkExpect; refine Finset.sum_le_sum fun ω _ => ?_
                dsimp only
                have hnn := cs.G_H.fkProb_nonneg cs.ξ_samp ht0.le ht1.le hq0 ω
                by_cases hh : (∃ y ∈ g, cs.G_H.connRel freePartition ω X y) ∧ cs.physWeight ω X ≤ D
                · rw [ite_eq_left hh, ite_eq_left hh.2]
                  obtain ⟨y, hyg, hcr⟩ := hh.1
                  have hc1 : (1 : ℝ) ≤ ((g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card : ℝ) := by
                    exact_mod_cast (Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyg, @decide_eq_true _ (Classical.propDecidable _) hcr⟩⟩)
                  nlinarith
                · rw [ite_eq_right hh]; split_ifs
                  · exact mul_nonneg hnn (Nat.cast_nonneg _)
                  · simp
              linarith [hgs_ge g hg, hsplit, hlt_big, hle_exp]
            have hsum_groups : (groups.length : ℝ) * (1 / 8 : ℝ) ≤
                (groups.map fun g => cs.G_H.fkExpect cs.ξ_samp t q (fun ω =>
                  if cs.physWeight ω X ≤ D then
                    ((g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card : ℝ)
                  else 0)).sum := by
              have hl : ∀ (gs : List (Finset cs.V_ext)),
                  (∀ g ∈ gs, (1 / 8 : ℝ) ≤ cs.G_H.fkExpect cs.ξ_samp t q (fun ω =>
                    if cs.physWeight ω X ≤ D then
                      ((g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card : ℝ)
                    else 0)) →
                  (gs.length : ℝ) * (1 / 8 : ℝ) ≤ (gs.map fun g => cs.G_H.fkExpect cs.ξ_samp t q (fun ω =>
                    if cs.physWeight ω X ≤ D then
                      ((g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card : ℝ)
                    else 0)).sum := by
                intro gs; induction gs with
                | nil => simp
                | cons hd tl ih =>
                  intro hall; simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
                  linarith [hall hd List.mem_cons_self, ih fun g hg => hall g (List.mem_cons_of_mem _ hg)]
              exact hl groups hg_lb
            have hsum_card : ∀ ω, cs.physWeight ω X ≤ D →
                (groups.map fun g => ((g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card : ℝ)).sum ≤ (D : ℝ) := by
              intro ω hw
              have hdisj_sum : ∀ (gs : List (Finset cs.V_ext)) (S_rem : Finset cs.V_ext),
                  (∀ g ∈ gs, g ⊆ S_rem) → gs.Pairwise Disjoint →
                  (gs.map fun g => (g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card).sum ≤
                  (S_rem.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card := by
                intro gs; induction gs with
                | nil => intro _ _ _; simp
                | cons hd tl ih =>
                  intro S_rem hsub hpw
                  obtain ⟨hd_disj, htl_pw⟩ := List.pairwise_cons.mp hpw
                  simp only [List.map_cons, List.sum_cons]
                  have ih' := ih (S_rem \ hd) (fun g hg => Finset.subset_sdiff.mpr
                    ⟨hsub g (List.mem_cons_of_mem _ hg), (hd_disj g hg).symm⟩) htl_pw
                  have hsplit : (hd.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card +
                      ((S_rem \ hd).filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card =
                      (S_rem.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card := by
                    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_sdiff_self_right),
                      ← Finset.filter_union, Finset.union_sdiff_of_subset (hsub hd List.mem_cons_self)]
                  omega
              have hc1 := hdisj_sum groups Y hgsY hpd
              let Yf := Y.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))
              have hc2 : Yf.card ≤ cs.physWeight ω X := by
                calc Yf.card = ∑ _y ∈ Yf, 1 := by simp
                  _ ≤ ∑ y ∈ Yf, cs.wt y :=
                      Finset.sum_le_sum fun y hy => cs.hwt_pos y (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
                  _ ≤ cs.physWeight ω X := Finset.sum_le_sum_of_subset fun y hy =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1, by simpa using (Finset.mem_filter.mp hy).2⟩
              have hnat : (groups.map fun g => (g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card).sum ≤ D :=
                hc1.trans (hc2.trans hw)
              have hmap_le : ∀ (f : Finset cs.V_ext → ℕ) (gs : List (Finset cs.V_ext)) (M : ℕ),
                  (gs.map f).sum ≤ M → (gs.map fun g => (f g : ℝ)).sum ≤ (M : ℝ) := by
                intro f gs; induction gs with
                | nil => intro M _; simp
                | cons hd tl ih =>
                  intro M hM; simp only [List.map_cons, List.sum_cons] at hM ⊢
                  have := ih (M - f hd) (by omega)
                  have hle : (f hd : ℝ) + ((M - f hd : ℕ) : ℝ) ≤ (M : ℝ) := by
                    exact_mod_cast (by omega : f hd + (M - f hd) ≤ M)
                  linarith
              exact hmap_le (fun g => (g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card) groups D hnat
            have hswap : (groups.map fun g => cs.G_H.fkExpect cs.ξ_samp t q (fun ω =>
                  if cs.physWeight ω X ≤ D then
                    ((g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card : ℝ)
                  else 0)).sum ≤ (D : ℝ) := by
              have hls : ∀ (gs : List (Finset cs.V_ext)),
                  (gs.map fun g => cs.G_H.fkExpect cs.ξ_samp t q (fun ω =>
                    if cs.physWeight ω X ≤ D then
                      ((g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card : ℝ)
                    else 0)).sum =
                  cs.G_H.fkExpect cs.ξ_samp t q (fun ω =>
                    if cs.physWeight ω X ≤ D then
                      (gs.map fun g => ((g.filter (fun y => @Decidable.decide (cs.G_H.connRel freePartition ω X y) (Classical.propDecidable _))).card : ℝ)).sum
                    else 0) := by
                intro gs; induction gs with
                | nil => unfold fkExpect; simp
                | cons hd tl ih =>
                  simp only [List.map_cons, List.sum_cons, ih]
                  unfold fkExpect; rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun ω _ => by dsimp only; split_ifs <;> ring
              rw [hls]; unfold fkExpect
              calc _ ≤ ∑ ω, cs.G_H.fkProb cs.ξ_samp t q ω * (D : ℝ) :=
                    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (by
                      by_cases hw : cs.physWeight ω X ≤ D
                      · rw [ite_eq_left hw]; exact hsum_card ω hw
                      · rw [ite_eq_right hw]; exact Nat.cast_nonneg D)
                      (cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω)
                _ = (D : ℝ) := by rw [← Finset.sum_mul, cs.G_H.sum_fkProb_eq_one _ ht0.le ht1.le hq0, one_mul]
            exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith [hsum_groups, hswap]))
        have hcomp : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ∀ y ∈ Y, ¬ cs.G_H.connRel freePartition ω X y) =
            1 - cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) := by
          have h1 := cs.G_H.sum_fkProb_eq_one cs.ξ_samp ht0.le ht1.le hq0
          have hsum : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ∀ y ∈ Y, ¬ cs.G_H.connRel freePartition ω X y) +
              cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) = 1 := by
            unfold fkEventProb
            rw [← Finset.sum_add_distrib, ← h1]; refine Finset.sum_congr rfl fun ω _ => ?_
            dsimp only
            by_cases h : gInd ⟨X, none⟩ ω = true
            · have hne : ¬ (∀ y ∈ Y, ¬ cs.G_H.connRel freePartition ω X y) := by
                intro ha; obtain ⟨y, hy, hcr⟩ := (hg0_eq ω).mp h; exact ha y hy hcr
              rw [ite_eq_right hne, ite_eq_left h, zero_add]
            · have ha : ∀ y ∈ Y, ¬ cs.G_H.connRel freePartition ω X y := fun y hy hcr =>
                h ((hg0_eq ω).mpr ⟨y, hy, hcr⟩)
              rw [ite_eq_left ha, ite_eq_right h, add_zero]
          linarith [hsum]
        linarith [hgr, hcomp]
      have hpg0_le_var : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) ≤
          (4 * (2 : ℝ) ^ (8 * D) / 3) *
          cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, none⟩ ω = true then 1 else 0) := by
        rw [hvar_eq]
        have hpos_p : 0 ≤ cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) :=
          Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω; exact le_rfl]
        have hmul := mul_le_mul_of_nonneg_left hg0_avoid hpos_p
        have h2pow : (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (8 * D) * (4 * (2 : ℝ) ^ (8 * D) / 3) = 1 := by
          rw [one_div_pow]; field_simp
        have hsc := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (8 * D) / 3)
        have hlin : (4 * (2 : ℝ) ^ (8 * D) / 3) *
            (cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) * ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (8 * D))) =
            cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) := by
          calc _ = cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) *
                ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (8 * D) * (4 * (2 : ℝ) ^ (8 * D) / 3)) := by ring
            _ = _ := by rw [h2pow, mul_one]
        linarith [hsc, hlin]
      -- (B2) Bound `μ(g0 = 0 ∧ ¬ (X ↔ y)) ≤ 4 * Var(g_y)` for each `y ∈ S.erase X`.
      have hmiss_bd : ∀ y ∈ S.erase X,
          cs.G_H.fkEventProb cs.ξ_samp t q
            (fun ω => gInd ⟨X, none⟩ ω = false ∧ ¬ cs.G_H.connRel freePartition ω X y) ≤
          4 * cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, some y⟩ ω = true then 1 else 0) := by
        intro y hy
        have hyS := (Finset.mem_erase.mp hy).2
        have hne := (Finset.mem_erase.mp hy).1
        have hpy_ge : (1 / 4 : ℝ) ≤ cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.G_H.connRel freePartition ω X y) := by
          have hp := (Finset.mem_filter.mp hyS).2; simp only [decide_eq_true_eq] at hp
          exact hp.resolve_left hne
        have hgy_ge : (1 / 4 : ℝ) ≤ cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, some y⟩ ω = true) :=
          hpy_ge.trans (by
            unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
            by_cases hc : cs.G_H.connRel freePartition ω X y
            · have hg : gInd ⟨X, some y⟩ ω = true := by
                dsimp only [gInd]; simp [hitPairEvent, hc]
              rw [ite_eq_left hc, ite_eq_left hg]
            · rw [ite_eq_right hc]; split_ifs
              · exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω
              · exact le_rfl)
        have hmiss_le : cs.G_H.fkEventProb cs.ξ_samp t q
              (fun ω => gInd ⟨X, none⟩ ω = false ∧ ¬ cs.G_H.connRel freePartition ω X y) ≤
            1 - cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, some y⟩ ω = true) := by
          have h1 := cs.G_H.sum_fkProb_eq_one cs.ξ_samp ht0.le ht1.le hq0
          have hadd : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = false ∧ ¬ cs.G_H.connRel freePartition ω X y) +
              cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, some y⟩ ω = true) ≤ 1 := by
            unfold fkEventProb
            rw [← Finset.sum_add_distrib, ← h1]; refine Finset.sum_le_sum fun ω _ => ?_
            dsimp only
            have hnn := cs.G_H.fkProb_nonneg cs.ξ_samp ht0.le ht1.le hq0 ω
            by_cases hm : gInd ⟨X, none⟩ ω = false ∧ ¬ cs.G_H.connRel freePartition ω X y
            · have hg0f : hitYEvent X ω = false := by
                have := hm.1; dsimp only [gInd] at this; rwa [ite_eq_right (by simpa using hbig)] at this
              have hnf : gInd ⟨X, some y⟩ ω ≠ true := by
                dsimp only [gInd]; simp [hitPairEvent, hg0f, hm.2]
              rw [ite_eq_left hm, ite_eq_right hnf, add_zero]
            · rw [ite_eq_right hm]; split_ifs <;> linarith
          linarith [hadd]
        rw [hvar_eq]
        have hmiss_nn : 0 ≤ cs.G_H.fkEventProb cs.ξ_samp t q
            (fun ω => gInd ⟨X, none⟩ ω = false ∧ ¬ cs.G_H.connRel freePartition ω X y) :=
          Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω; exact le_rfl]
        nlinarith [hgy_ge, hmiss_le, hmiss_nn]
      have hbad_notEq : cs.G_H.fkEventProb cs.ξ_samp t q
            (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X ≠ S) ≤
          cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) +
          ∑ y ∈ S.erase X, cs.G_H.fkEventProb cs.ξ_samp t q
            (fun ω => gInd ⟨X, none⟩ ω = false ∧ ¬ cs.G_H.connRel freePartition ω X y) := by
        have hsub : cs.G_H.fkEventProb cs.ξ_samp t q
              (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X ≠ S) ≤
            cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) +
            cs.G_H.fkEventProb cs.ξ_samp t q
              (fun ω => ∃ y ∈ S.erase X, gInd ⟨X, none⟩ ω = false ∧ ¬ cs.G_H.connRel freePartition ω X y) := by
          unfold fkEventProb; rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun ω _ => ?_
          have hnn := cs.G_H.fkProb_nonneg cs.ξ_samp ht0.le ht1.le hq0 ω
          by_cases h1 : cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X ≠ S
          · rw [ite_eq_left h1]
            by_cases hg0 : gInd ⟨X, none⟩ ω = true
            · rw [ite_eq_left hg0]; split_ifs <;> linarith
            · have hg0f : gInd ⟨X, none⟩ ω = false := Bool.eq_false_iff.mpr hg0
              have hex : ∃ y ∈ S.erase X, gInd ⟨X, none⟩ ω = false ∧ ¬ cs.G_H.connRel freePartition ω X y := by
                by_contra hall; push Not at hall
                apply h1.2; ext Z; simp only [physClass, Finset.mem_filter]; constructor
                · rintro ⟨hZ, hcr⟩
                  by_contra hnotS
                  exact hg0 ((hg0_eq ω).mpr ⟨Z, Finset.mem_sdiff.mpr ⟨hZ, hnotS⟩, hcr⟩)
                · intro hZS
                  refine ⟨(Finset.mem_filter.mp hZS).1, ?_⟩
                  by_cases hZX : Z = X
                  · exact hZX ▸ Relation.EqvGen.refl _
                  · exact hall Z (Finset.mem_erase.mpr ⟨hZX, hZS⟩) hg0f
              rw [ite_eq_right hg0, ite_eq_left hex, zero_add]
          · rw [ite_eq_right h1]; split_ifs <;> linarith
        exact hsub.trans (add_le_add le_rfl (fkEventProb_finset_union_le _ _ ht0.le ht1.le hq0 _ _))
      -- (B3) Bound `μ(isDefective ∧ physClass ω X = S)` via the quotient law `ν`.
      let ξ_ν : Setoid cs.V_ext := sepWireSetoid cs.ξ_samp S
      have hdiff_ν := compCount_sepWire_diff cs.G_H cs.ξ_samp S
      have hdens_μν : ∀ (A : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H} → Prop) [DecidablePred A],
          cs.G_H.fkEventProb cs.ξ_samp t q A ≤ q ^ (16 * D) * cs.G_H.fkEventProb ξ_ν t q A := fun A _ => by
        have h := cs.G_H.fk_charge_density_ratio (ξ₁ := cs.ξ_samp) (ξ₂ := ξ_ν) (k := 8 * D)
          (fun ω => (hdiff_ν ω).1.trans (Nat.add_le_add_left hS_card _))
          (fun ω => (hdiff_ν ω).2.trans (Nat.add_le_add_left hS_card _))
          ht0.le ht1.le hq A
        rwa [show 2 * (8 * D) = 16 * D by ring] at h
      have hdens_νμ : ∀ (A : Config {e : LatticeEdge d // e ∈ inducedEdges cs.H} → Prop) [DecidablePred A],
          cs.G_H.fkEventProb ξ_ν t q A ≤ q ^ (16 * D) * cs.G_H.fkEventProb cs.ξ_samp t q A := fun A _ => by
        have h := cs.G_H.fk_charge_density_ratio (ξ₁ := ξ_ν) (ξ₂ := cs.ξ_samp) (k := 8 * D)
          (fun ω => (hdiff_ν ω).2.trans (Nat.add_le_add_left hS_card _))
          (fun ω => (hdiff_ν ω).1.trans (Nat.add_le_add_left hS_card _))
          ht0.le ht1.le hq A
        rwa [show 2 * (8 * D) = 16 * D by ring] at h
      -- First-hit invariants for `ξ_ν`:
      let hitSY (ω : Config _) : Prop := ∃ s ∈ S, ∃ y ∈ Y, cs.G_H.connRel freePartition ω s y
      let QS (ω : Config _) (a : cs.V_ext) : Prop :=
        (∃ s ∈ S, cs.G_H.connRel freePartition ω s a) ∨ hitSY ω
      let QY (ω : Config _) (a : cs.V_ext) : Prop :=
        (∃ y ∈ Y, cs.G_H.connRel freePartition ω y a) ∨ hitSY ω
      have hQS_iff : ∀ (ω : Config _) (a b : cs.V_ext),
          cs.G_H.connRel ξ_ν ω a b → (QS ω a ↔ QS ω b) := by
        intro ω a b hcr; induction hcr with
        | rel u v huv =>
          have hstep : ∀ p q, (ξ_ν.r p q ∨ ∃ e, ω e = true ∧
              ((cs.G_H.src e = p ∧ cs.G_H.dst e = q) ∨ (cs.G_H.src e = q ∧ cs.G_H.dst e = p))) → QS ω p → QS ω q := by
            rintro p q hrel (⟨s, hs, hsp⟩ | hh)
            · rcases hrel with hξ | ⟨e, he, hend⟩
              · rcases hξ with ⟨_, hqS⟩ | ⟨hpS, _, hr⟩
                · exact Or.inl ⟨q, hqS, Relation.EqvGen.refl _⟩
                · by_cases heq : p = q
                  · subst heq; exact Or.inl ⟨s, hs, hsp⟩
                  · have hp_lbl := (cs.hξ_only_labels p q hr |>.resolve_left heq).1
                    exact Or.inr ⟨s, hs, p, Finset.mem_sdiff.mpr ⟨hp_lbl, hpS⟩, hsp⟩
              · exact Or.inl ⟨s, hs, Relation.EqvGen.trans _ _ _ hsp (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, hend⟩))⟩
            · exact Or.inr hh
          refine ⟨hstep u v huv, hstep v u ?_⟩
          exact huv.elim (fun hr => Or.inl (ξ_ν.symm hr))
            (fun ⟨e, he, hend⟩ => Or.inr ⟨e, he, hend.symm⟩)
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
      have hQY_iff : ∀ (ω : Config _) (a b : cs.V_ext),
          cs.G_H.connRel ξ_ν ω a b → (QY ω a ↔ QY ω b) := by
        intro ω a b hcr; induction hcr with
        | rel u v huv =>
          have hstep : ∀ p q, (ξ_ν.r p q ∨ ∃ e, ω e = true ∧
              ((cs.G_H.src e = p ∧ cs.G_H.dst e = q) ∨ (cs.G_H.src e = q ∧ cs.G_H.dst e = p))) → QY ω p → QY ω q := by
            rintro p q hrel (⟨y, hy, hyp⟩ | hh)
            · rcases hrel with hξ | ⟨e, he, hend⟩
              · rcases hξ with ⟨hpS, _⟩ | ⟨_, hqS, hr⟩
                · exact Or.inr ⟨p, hpS, y, hy, Relation.EqvGen.symm _ _ hyp⟩
                · by_cases heq : p = q
                  · subst heq; exact Or.inl ⟨y, hy, hyp⟩
                  · have hq_lbl := (cs.hξ_only_labels p q hr |>.resolve_left heq).2
                    exact Or.inl ⟨q, Finset.mem_sdiff.mpr ⟨hq_lbl, hqS⟩, Relation.EqvGen.refl _⟩
              · exact Or.inl ⟨y, hy, Relation.EqvGen.trans _ _ _ hyp (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, hend⟩))⟩
            · exact Or.inr hh
          refine ⟨hstep u v huv, hstep v u ?_⟩
          exact huv.elim (fun hr => Or.inl (ξ_ν.symm hr))
            (fun ⟨e, he, hend⟩ => Or.inr ⟨e, he, hend.symm⟩)
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
      -- Quotient graph `G_quot = G_H / ξ_ν`.
      let G_q := quotFinGraph cs.G_H ξ_ν
      let qmk : cs.V_ext → Quotient ξ_ν := Quotient.mk ξ_ν
      let x_q : Quotient ξ_ν := qmk X
      let Y_q : Finset (Quotient ξ_ν) := Y.image qmk
      let coreSites := translateRegion z (Box d (10 * T))
      let core_q : Finset (Quotient ξ_ν) :=
        coreSites.attach.image fun a => qmk (cs.ι ⟨a.1, cs.core_sub_H a.2⟩)
      have hxY_iff : ∀ ω, G_q.connToSet ω x_q Y_q ↔ hitSY ω := by
        intro ω; constructor
        · rintro ⟨yq, hyq, hcr⟩
          rcases Finset.mem_image.mp hyq with ⟨y, hyY, rfl⟩
          have hν := (quotFinGraph_connRel_iff cs.G_H ξ_ν ω X y).mp hcr
          rcases (hQS_iff ω X y hν).mp (Or.inl ⟨X, hX_in_S, Relation.EqvGen.refl _⟩) with ⟨s, hs, hsy⟩ | hh
          · exact ⟨s, hs, y, hyY, hsy⟩
          · exact hh
        · rintro ⟨s, hs, y, hyY, hsy⟩
          refine ⟨qmk y, Finset.mem_image_of_mem _ hyY, ?_⟩
          have hXs : cs.G_H.connRel ξ_ν ω X s := Relation.EqvGen.rel _ _ (Or.inl (Or.inl ⟨hX_in_S, hs⟩))
          have hsy' : cs.G_H.connRel ξ_ν ω s y := connRel_mono_of_le cs.G_H (fun _ _ h => h ▸ ξ_ν.refl _) (fun _ h => h) hsy
          exact (quotFinGraph_connRel_iff cs.G_H ξ_ν ω X y).mpr (Relation.EqvGen.trans _ _ _ hXs hsy')
      have hν_hit_eq : cs.G_H.fkEventProb ξ_ν t q hitSY =
          G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω x_q Y_q) := by
        rw [quotFinGraph_fkEventProb_eq]
        unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : hitSY ω
        · rw [ite_eq_left h, ite_eq_left ((hxY_iff ω).mpr h)]
        · rw [ite_eq_right h, ite_eq_right (mt (hxY_iff ω).mp h)]
      set v : ℝ := cs.G_H.fkEventProb ξ_ν t q hitSY
      have hv_nn : 0 ≤ v :=
        Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω; exact le_rfl]
      -- Bound `v ≤ (4 * q^4)^(8 * D) * μ(g0 = 1)` using FKG in `μ`.
      have hv_le_g0 : v ≤ (4 * q ^ 4) ^ (8 * D) *
          cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) := by
        have hmu_fkg : cs.G_H.fkEventProb cs.ξ_samp t q hitSY * ((1 / 4 : ℝ) ^ (S.erase X).card) ≤
            cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) := by
          have hiter : ∀ (T : Finset cs.V_ext), T ⊆ S.erase X →
              cs.G_H.fkEventProb cs.ξ_samp t q hitSY * ((1 / 4 : ℝ) ^ T.card) ≤
              cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => hitSY ω ∧ ∀ s ∈ T, cs.G_H.connRel freePartition ω X s) := by
            intro T hTS; induction T using Finset.induction_on with
            | empty => simp
            | @insert s T' hs ih =>
              rw [Finset.card_insert_of_notMem hs, pow_succ]
              have ih' := ih ((Finset.subset_insert _ _).trans hTS)
              have hs_ne : s ≠ X := (Finset.mem_erase.mp (hTS (Finset.mem_insert_self s T'))).1
              have hs_S : s ∈ S := (Finset.mem_erase.mp (hTS (Finset.mem_insert_self s T'))).2
              have hps : (1 / 4 : ℝ) ≤ cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.G_H.connRel freePartition ω X s) := by
                have hp := (Finset.mem_filter.mp hs_S).2; simp only [decide_eq_true_eq] at hp
                exact hp.resolve_left hs_ne
              have hfkg := cs.G_H.fk_fkg_events cs.ξ_samp ht0.le ht1.le hq
                (A := fun ω => hitSY ω ∧ ∀ u ∈ T', cs.G_H.connRel freePartition ω X u)
                (B := fun ω => cs.G_H.connRel freePartition ω X s)
                (fun ω₁ ω₂ hle ⟨⟨s', hs', y, hy, hr⟩, hall⟩ =>
                  ⟨⟨s', hs', y, hy, connRel_mono_cfg _ freePartition hle hr⟩,
                    fun u hu => connRel_mono_cfg _ freePartition hle (hall u hu)⟩)
                (fun ω₁ ω₂ hle hcr => connRel_mono_cfg _ freePartition hle hcr)
              have hiff_eq : cs.G_H.fkEventProb cs.ξ_samp t q
                    (fun ω => (hitSY ω ∧ ∀ u ∈ T', cs.G_H.connRel freePartition ω X u) ∧ cs.G_H.connRel freePartition ω X s) =
                  cs.G_H.fkEventProb cs.ξ_samp t q
                    (fun ω => hitSY ω ∧ ∀ u ∈ insert s T', cs.G_H.connRel freePartition ω X u) := by
                unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
                have hi : ((hitSY ω ∧ ∀ u ∈ T', cs.G_H.connRel freePartition ω X u) ∧ cs.G_H.connRel freePartition ω X s) ↔
                    (hitSY ω ∧ ∀ u ∈ insert s T', cs.G_H.connRel freePartition ω X u) := by
                  constructor
                  · rintro ⟨⟨hh, ha⟩, hxs⟩; exact ⟨hh, fun u hu => (Finset.mem_insert.mp hu).elim (· ▸ hxs) (ha u)⟩
                  · rintro ⟨hh, ha⟩; exact ⟨⟨hh, fun u hu => ha u (Finset.mem_insert_of_mem hu)⟩, ha s (Finset.mem_insert_self _ _)⟩
                by_cases h : (hitSY ω ∧ ∀ u ∈ T', cs.G_H.connRel freePartition ω X u) ∧ cs.G_H.connRel freePartition ω X s
                · rw [ite_eq_left h, ite_eq_left (hi.mp h)]
                · rw [ite_eq_right h, ite_eq_right (mt hi.mpr h)]
              rw [hiff_eq] at hfkg
              have hP_nn : 0 ≤ cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => hitSY ω ∧ ∀ u ∈ T', cs.G_H.connRel freePartition ω X u) :=
                Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω; exact le_rfl]
              nlinarith [ih', hps, hfkg, hP_nn]
          refine (hiter (S.erase X) (Finset.Subset.refl _)).trans ?_
          unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
          by_cases hh : hitSY ω ∧ ∀ s ∈ S.erase X, cs.G_H.connRel freePartition ω X s
          · have hg1 : gInd ⟨X, none⟩ ω = true := (hg0_eq ω).mpr (by
              obtain ⟨s, hs, y, hy, hsy⟩ := hh.1
              have hXs : cs.G_H.connRel freePartition ω X s := by
                by_cases hEq : s = X
                · exact hEq ▸ Relation.EqvGen.refl _
                · exact hh.2 s (Finset.mem_erase.mpr ⟨hEq, hs⟩)
              exact ⟨y, hy, Relation.EqvGen.trans _ _ _ hXs hsy⟩)
            rw [ite_eq_left hh, ite_eq_left hg1]
          · rw [ite_eq_right hh]; split_ifs
            · exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω
            · exact le_rfl
        have hpow_le : (1 / 4 : ℝ) ^ (8 * D) ≤ (1 / 4 : ℝ) ^ (S.erase X).card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ((Finset.card_erase_le).trans hS_card)
        have hmu_nn : 0 ≤ cs.G_H.fkEventProb cs.ξ_samp t q hitSY :=
          Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω; exact le_rfl]
        have hmu_bd : cs.G_H.fkEventProb cs.ξ_samp t q hitSY ≤
            (4 : ℝ) ^ (8 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) := by
          have h1 := (mul_le_mul_of_nonneg_left hpow_le hmu_nn).trans hmu_fkg
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (4 : ℝ) ^ (8 * D) by positivity)
          have hc : (4 : ℝ) ^ (8 * D) * (1 / 4 : ℝ) ^ (8 * D) = 1 := by rw [← mul_pow]; norm_num
          have hl : (4 : ℝ) ^ (8 * D) * (cs.G_H.fkEventProb cs.ξ_samp t q hitSY * (1 / 4 : ℝ) ^ (8 * D)) =
              cs.G_H.fkEventProb cs.ξ_samp t q hitSY := by rw [← mul_assoc, mul_comm _ (cs.G_H.fkEventProb _ _ _ _), mul_assoc, hc, mul_one]
          rwa [hl] at h2
        have hqpow : q ^ (16 * D) ≤ (q ^ 4) ^ (8 * D) := by
          rw [← pow_mul]; exact pow_le_pow_right₀ hq (by omega)
        calc v ≤ q ^ (16 * D) * cs.G_H.fkEventProb cs.ξ_samp t q hitSY := hdens_νμ hitSY
          _ ≤ (q ^ 4) ^ (8 * D) * ((4 : ℝ) ^ (8 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true)) :=
              mul_le_mul hqpow hmu_bd hmu_nn (by positivity)
          _ = (4 * q ^ 4) ^ (8 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) := by
              rw [mul_pow]; ring
      have hq4_le6 : (4 * q ^ 4) ^ (8 * D) ≤ (4 * q ^ 6) ^ (8 * D) :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by norm_num : 4 ≤ 6)) (by norm_num)) _
      have hq16_4_le6 : q ^ (16 * D) * (4 * q ^ 4) ^ (8 * D) = (4 * q ^ 6) ^ (8 * D) := by
        rw [mul_pow, mul_pow, show q ^ (16 * D) = (q ^ 2) ^ (8 * D) by rw [← pow_mul]; ring_nf]
        rw [← mul_assoc, mul_comm ((q ^ 2) ^ (8 * D)) ((4 : ℝ) ^ (8 * D)), mul_assoc, ← mul_pow, ← pow_add]
      have hbad_eq : cs.G_H.fkEventProb cs.ξ_samp t q
            (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S) ≤
          ((4 * q ^ 6) ^ (8 * D) * max (1 / (c_link * (u / 4) ^ 2))
            (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))) *
            cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) +
          2 * q ^ (32 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) := by
        have hprob_le1 : cs.G_H.fkEventProb cs.ξ_samp t q
            (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S) ≤ 1 := by
          unfold fkEventProb
          exact (Finset.sum_le_sum fun ω _ => by split_ifs <;> [exact le_rfl; exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω]).trans_eq
            (cs.G_H.sum_fkProb_eq_one _ ht0.le ht1.le hq0)
        have hpg0_nn : 0 ≤ cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) :=
          Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω; exact le_rfl]
        have hq16_le32 : q ^ (16 * D) ≤ q ^ (32 * D) := pow_le_pow_right₀ hq (by omega)
        by_cases hv_big : c_link * (u / 4) ^ 2 ≤ v
        · have h1 : (1 : ℝ) ≤ (1 / (c_link * (u / 4) ^ 2)) * v := by
            have : (1 / (c_link * (u / 4) ^ 2)) * (c_link * (u / 4) ^ 2) = 1 := by field_simp [hclink_pos.ne', hu_pos.ne']
            nlinarith [hv_big, show 0 < 1 / (c_link * (u / 4) ^ 2) by positivity]
          have h2 : (1 / (c_link * (u / 4) ^ 2)) * v ≤
              ((4 * q ^ 6) ^ (8 * D) * max (1 / (c_link * (u / 4) ^ 2))
                (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))) *
              cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) := by
            have hm := le_max_left (1 / (c_link * (u / 4) ^ 2))
              (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))
            calc _ ≤ (1 / (c_link * (u / 4) ^ 2)) * ((4 * q ^ 4) ^ (8 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true)) :=
                  mul_le_mul_of_nonneg_left hv_le_g0 (by positivity)
              _ = ((4 * q ^ 4) ^ (8 * D) * (1 / (c_link * (u / 4) ^ 2))) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hq4_le6 hm (by positivity) (by positivity)) hpg0_nn
          linarith [hprob_le1, h1, h2, show 0 ≤ 2 * q ^ (32 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) by positivity]
        · by_cases hLH_big : (1 / 2 : ℝ) < cs.G_H.fkEventProb ξ_ν t q (fun ω => ¬ cs.eventLH ω)
          · have h1 : (1 : ℝ) ≤ 2 * q ^ (16 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) := by
              linarith [hLH_big, hdens_νμ (fun ω => ¬ cs.eventLH ω)]
            have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq16_le32 (by norm_num : (0 : ℝ) ≤ 2)) hLH_nn
            linarith [hprob_le1, h1, h2, show 0 ≤ ((4 * q ^ 6) ^ (8 * D) * max (1 / (c_link * (u / 4) ^ 2))
                (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))) *
                cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) by positivity]
          · push Not at hv_big hLH_big
            -- Small `v` and small `ν(¬ L_H)`: run the type-`x` / type-`Y` argument!
            by_cases hY_emp : Y = ∅
            · -- Empty `Y`: on `L_H ∧ physClass ω X = S`, every marked site is in `physClass ω X`, so NOT defective!
              have hle_LH : cs.G_H.fkEventProb cs.ξ_samp t q
                    (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S) ≤
                  cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) := by
                unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
                by_cases h1 : cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S
                · have hnotLH : ¬ cs.eventLH ω := fun hLH => by
                    rcases h1.1.2.2 with hn | ⟨c, hc, hmaj⟩
                    · exact hn hLH
                    · have hmk_pos : 0 < ((translateRegion c (Box d (2 * T))).filter
                          (fun a => @Decidable.decide (cs.isMarked ω a) (Classical.propDecidable _))).card := by
                        have hlb := cs.marked_fraction_in_testCube hd hT hrT hu_pos.le hsmall_r hLH hc
                        have hcard_pos : (0 : ℝ) < ((translateRegion c (Box d (2 * T))).card : ℝ) := by
                          exact_mod_cast (Finset.card_pos.mpr ⟨c, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d _)⟩)
                        exact Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (by positivity) hlb)
                      have hsub : (translateRegion c (Box d (2 * T))).filter
                            (fun a => @Decidable.decide (cs.isMarked ω a) (Classical.propDecidable _)) ⊆
                          (translateRegion c (Box d (2 * T))).filter
                            (fun a => @Decidable.decide (∃ ha : a ∈ cs.H, ∃ Z ∈ cs.physClass ω X, cs.G_H.connRel freePartition ω (cs.ι ⟨a, ha⟩) Z) (Classical.propDecidable _)) := by
                        intro a ha; rcases Finset.mem_filter.mp ha with ⟨hTc, hmk⟩
                        simp only [decide_eq_true_eq] at hmk
                        obtain ⟨haH, Z, hZl, hcr⟩ := hmk
                        have hZS : Z ∈ S := by
                          by_contra hnot; exact (Finset.notMem_empty Z) (hY_emp ▸ Finset.mem_sdiff.mpr ⟨hZl, hnot⟩)
                        exact Finset.mem_filter.mpr ⟨hTc, @decide_eq_true _ (Classical.propDecidable _) ⟨haH, Z, h1.2.symm ▸ hZS, hcr⟩⟩
                      have hle_c := Finset.card_le_card hsub
                      omega
                  rw [ite_eq_left h1, ite_eq_left hnotLH]
                · rw [ite_eq_right h1]; split_ifs
                  · exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω
                  · exact le_rfl
              have h1_le : (1 : ℝ) ≤ 2 * q ^ (32 * D) := by
                have := one_le_pow₀ hq (n := 32 * D); linarith
              linarith [hle_LH, mul_le_mul_of_nonneg_right h1_le hLH_nn,
                show 0 ≤ ((4 * q ^ 6) ^ (8 * D) * max (1 / (c_link * (u / 4) ^ 2))
                  (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))) *
                  cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) by positivity]
            · -- Nonempty `Y`!
              have hY_ne : Y.Nonempty := (Finset.ne_empty_iff_nonempty).mp hY_emp
              have hYq_ne : Y_q.Nonempty := hY_ne.image qmk
              let isTypeX (w : Site d) : Prop :=
                ∃ a ∈ translateRegion w (Box d r), ∃ ha : a ∈ cs.H,
                  u / 4 ≤ G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) {x_q})
              let isTypeY (w : Site d) : Prop :=
                ∃ a ∈ translateRegion w (Box d r), ∃ ha : a ∈ cs.H,
                  u / 4 ≤ G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q)
              have hcoreR_H : translateRegion z (Box d (10 * T + r)) ⊆ cs.H := by
                rw [cs.hH_eq]; exact translateBox_sub_translateBox (fun _ => by simp; omega)
              have hball_in_coreR : ∀ w ∈ coreSites, translateRegion w (Box d r) ⊆ translateRegion z (Box d (10 * T + r)) := by
                intro w hw a ha
                rw [mem_translateRegion_iff, mem_Box_iff] at hw ha ⊢
                intro j; have h1 := hw j; have h2 := ha j; simp only [Pi.sub_apply] at h1 h2 ⊢
                constructor <;> omega
              -- Every `w ∈ coreSites` is either `isTypeX w` or `isTypeY w`.
              have hcover_type : ∀ w ∈ coreSites, isTypeX w ∨ isTypeY w := by
                intro w hw
                let Bw := translateRegion w (Box d r)
                have hBw_H : Bw ⊆ cs.H := (hball_in_coreR w hw).trans hcoreR_H
                have hsum_ge : (u / 2) * (Bw.card : ℝ) ≤
                    ∑ a ∈ Bw.attach,
                      (G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) {x_q}) +
                       G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) Y_q)) := by
                  have hLH_ge : (1 / 2 : ℝ) ≤ cs.G_H.fkEventProb ξ_ν t q cs.eventLH := by
                    have h1 := cs.G_H.sum_fkProb_eq_one ξ_ν ht0.le ht1.le hq0
                    have hs : cs.G_H.fkEventProb ξ_ν t q cs.eventLH +
                        cs.G_H.fkEventProb ξ_ν t q (fun ω => ¬ cs.eventLH ω) = 1 := by
                      unfold fkEventProb
                      rw [← Finset.sum_add_distrib, ← h1]
                      exact Finset.sum_congr rfl fun ω _ => by dsimp only; by_cases h : cs.eventLH ω <;> simp [h]
                    linarith [hs, hLH_big]
                  have hexp : ∑ a ∈ Bw.attach,
                      (G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) {x_q}) +
                       G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) Y_q)) =
                      cs.G_H.fkExpect ξ_ν t q (fun ω =>
                        ∑ a ∈ Bw.attach,
                          ((if G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) {x_q} then (1 : ℝ) else 0) +
                           (if G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) Y_q then 1 else 0))) := by
                    have hrew_sum : ∑ a ∈ Bw.attach,
                        (G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) {x_q}) +
                         G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) Y_q)) =
                        ∑ a ∈ Bw.attach,
                        (cs.G_H.fkEventProb ξ_ν t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) {x_q}) +
                         cs.G_H.fkEventProb ξ_ν t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) Y_q)) :=
                      Finset.sum_congr rfl fun a _ => by
                        rw [quotFinGraph_fkEventProb_eq, quotFinGraph_fkEventProb_eq]
                    rw [hrew_sum]; unfold fkEventProb fkExpect
                    calc ∑ a ∈ Bw.attach,
                          ((∑ ω, if G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) {x_q} then cs.G_H.fkProb ξ_ν t q ω else 0) +
                           (∑ ω, if G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) Y_q then cs.G_H.fkProb ξ_ν t q ω else 0))
                        = ∑ a ∈ Bw.attach, ∑ ω,
                            ((if G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) {x_q} then cs.G_H.fkProb ξ_ν t q ω else 0) +
                             (if G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) Y_q then cs.G_H.fkProb ξ_ν t q ω else 0)) :=
                          Finset.sum_congr rfl fun a _ => (Finset.sum_add_distrib).symm
                      _ = ∑ ω, ∑ a ∈ Bw.attach,
                            ((if G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) {x_q} then cs.G_H.fkProb ξ_ν t q ω else 0) +
                             (if G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) Y_q then cs.G_H.fkProb ξ_ν t q ω else 0)) :=
                          Finset.sum_comm
                      _ = ∑ ω, cs.G_H.fkProb ξ_ν t q ω *
                            (∑ a ∈ Bw.attach,
                              ((if G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) {x_q} then (1 : ℝ) else 0) +
                               (if G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) Y_q then 1 else 0))) :=
                          Finset.sum_congr rfl fun ω _ => by
                            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
                            by_cases h1 : G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) {x_q} <;>
                              by_cases h2 : G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) Y_q <;> simp [h1, h2] <;> ring
                  rw [hexp]; unfold fkExpect
                  calc (u / 2) * (Bw.card : ℝ)
                      = (1 / 2 : ℝ) * (u * (Bw.card : ℝ)) := by ring
                    _ ≤ cs.G_H.fkEventProb ξ_ν t q cs.eventLH * (u * (Bw.card : ℝ)) :=
                        mul_le_mul_of_nonneg_right hLH_ge (by positivity)
                    _ = ∑ ω, if cs.eventLH ω then cs.G_H.fkProb ξ_ν t q ω * (u * (Bw.card : ℝ)) else 0 := by
                        unfold fkEventProb; rw [Finset.sum_mul]
                        exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
                    _ ≤ ∑ ω, cs.G_H.fkProb ξ_ν t q ω * _ := Finset.sum_le_sum fun ω _ => by
                        have hnn := cs.G_H.fkProb_nonneg ξ_ν ht0.le ht1.le hq0 ω
                        by_cases hLH : cs.eventLH ω
                        · rw [ite_eq_left hLH]; refine mul_le_mul_of_nonneg_left ?_ hnn
                          refine (hLH w hw).trans ?_
                          have h1 : ((Bw.filter (fun a => @Decidable.decide (cs.isMarked ω a) (Classical.propDecidable _))).card : ℝ) =
                              ∑ a ∈ Bw.attach, if cs.isMarked ω a.1 then (1 : ℝ) else 0 := by
                            rw [Finset.sum_attach Bw (fun a => if cs.isMarked ω a then (1 : ℝ) else 0)]
                            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
                          rw [h1]; refine Finset.sum_le_sum fun a _ => ?_
                          by_cases hm : cs.isMarked ω a.1
                          · rw [ite_eq_left hm]; obtain ⟨haH, Z, hZl, hcr⟩ := hm
                            have hcr' : cs.G_H.connRel ξ_ν ω (cs.ι ⟨a.1, hBw_H a.2⟩) Z :=
                              connRel_mono_of_le cs.G_H (fun _ _ h => h ▸ ξ_ν.refl _) (fun _ h => h) hcr
                            by_cases hZS : Z ∈ S
                            · have hcx : G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) {x_q} :=
                                ⟨x_q, Finset.mem_singleton_self _, (quotFinGraph_connRel_iff _ _ _ _ _).mpr
                                  (Relation.EqvGen.trans _ _ _ hcr' (Relation.EqvGen.rel _ _ (Or.inl (Or.inl ⟨hZS, hX_in_S⟩))))⟩
                              rw [ite_eq_left hcx]; split_ifs <;> norm_num
                            · have hcy : G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) Y_q :=
                                ⟨qmk Z, Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hZl, hZS⟩),
                                  (quotFinGraph_connRel_iff _ _ _ _ _).mpr hcr'⟩
                              rw [ite_eq_left hcy]; split_ifs <;> norm_num
                          · rw [ite_eq_right hm]; split_ifs <;> norm_num
                        · rw [ite_eq_right hLH]
                          exact mul_nonneg hnn (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                by_contra hneither; push Not at hneither
                have hnx : ∀ a ∈ Bw, ∀ ha : a ∈ cs.H,
                    G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) {x_q}) < u / 4 :=
                  fun a ha haH => not_le.mp fun h => hneither.1 ⟨a, ha, haH, h⟩
                have hny : ∀ a ∈ Bw, ∀ ha : a ∈ cs.H,
                    G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) < u / 4 :=
                  fun a ha haH => not_le.mp fun h => hneither.2 ⟨a, ha, haH, h⟩
                have hlt : ∑ a ∈ Bw.attach,
                    (G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) {x_q}) +
                     G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, hBw_H a.2⟩)) Y_q)) <
                    ∑ _a ∈ Bw.attach, (u / 2) :=
                  Finset.sum_lt_sum_of_nonempty
                    (Finset.attach_nonempty_iff.mpr ⟨w, mem_translateRegion_iff.mpr (show w - w ∈ Box d r by rw [sub_self]; exact zero_mem_Box d r)⟩)
                    fun a _ => by linarith [hnx a.1 a.2 (hBw_H a.2), hny a.1 a.2 (hBw_H a.2)]
                rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul] at hlt
                linarith
              -- Helper: FKG + `hlink_any` connects any site `a ∈ z + B_{10T + r}` to any `b` within distance `≤ 12r`.
              have hfkg_link : ∀ (a b : Site d) (Target : Finset (Quotient ξ_ν)),
                  a ∈ translateRegion z (Box d (10 * T + r)) →
                  b ∈ translateRegion z (Box d (10 * T + r)) →
                  (∀ j : Fin d, (b j - a j).natAbs ≤ 12 * r) →
                  ∃ (ha : a ∈ cs.H) (hb : b ∈ cs.H),
                    c_link * G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨b, hb⟩)) Target) ≤
                    G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Target) := by
                intro a b Target ha hb hdist
                obtain ⟨haH, hbH, hfl⟩ := hlink_any ξ_ν a b ha hb hdist
                refine ⟨haH, hbH, ?_⟩
                let E1 := fun ω => G_q.connRel freePartition ω (qmk (cs.ι ⟨a, haH⟩)) (qmk (cs.ι ⟨b, hbH⟩))
                let E2 := fun ω => G_q.connToSet ω (qmk (cs.ι ⟨b, hbH⟩)) Target
                let E3 := fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, haH⟩)) Target
                have hfl_q : c_link ≤ G_q.fkEventProb freePartition t q E1 := by
                  rw [quotFinGraph_fkEventProb_eq]
                  refine hfl.trans (Finset.sum_le_sum fun ω _ => ?_)
                  by_cases h1 : cs.G_H.connRel freePartition ω (cs.ι ⟨a, haH⟩) (cs.ι ⟨b, hbH⟩)
                  · have h2 : E1 ω := (quotFinGraph_connRel_iff _ _ _ _ _).mpr
                      (connRel_mono_of_le cs.G_H (fun _ _ h => h ▸ ξ_ν.refl _) (fun _ h => h) h1)
                    rw [ite_eq_left h1, ite_eq_left h2]
                  · rw [ite_eq_right h1]; split_ifs
                    · exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω
                    · exact le_rfl
                have hfkg := G_q.fk_fkg_events freePartition ht0.le ht1.le hq
                  (A := E1) (B := E2)
                  (fun ω₁ ω₂ hle h1 => connRel_mono_cfg _ freePartition hle h1)
                  (fun ω₁ ω₂ hle ⟨tgt, htgt, hcr⟩ => ⟨tgt, htgt, connRel_mono_cfg _ freePartition hle hcr⟩)
                have hsub : G_q.fkEventProb freePartition t q (fun ω => E1 ω ∧ E2 ω) ≤
                    G_q.fkEventProb freePartition t q E3 := by
                  unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
                  by_cases h12 : E1 ω ∧ E2 ω
                  · obtain ⟨tgt, htgt, hcr2⟩ := h12.2
                    have h3 : E3 ω := ⟨tgt, htgt, Relation.EqvGen.trans _ _ _ h12.1 hcr2⟩
                    rw [ite_eq_left h12, ite_eq_left h3]
                  · rw [ite_eq_right h12]; split_ifs
                    · exact G_q.fkProb_nonneg _ ht0.le ht1.le hq0 ω
                    · exact le_rfl
                have hE2_nn : 0 ≤ G_q.fkEventProb freePartition t q E2 :=
                  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact G_q.fkProb_nonneg _ ht0.le ht1.le hq0 ω; exact le_rfl]
                nlinarith [hfl_q, hfkg, hsub, hE2_nn]
              -- Opposite types cannot occur at adjacent sites in `coreSites` (would give `v ≥ c_link * (u/4)^2`).
              have hno_opp : ∀ w₁ ∈ coreSites, ∀ w₂ ∈ coreSites,
                  (∀ j : Fin d, (w₂ j - w₁ j).natAbs ≤ 1) →
                  ¬ (isTypeX w₁ ∧ isTypeY w₂) := by
                rintro w₁ hw₁ w₂ hw₂ hstep ⟨⟨a, ha, haH, hax⟩, ⟨b, hb, hbH, hby⟩⟩
                have haR := hball_in_coreR w₁ hw₁ ha
                have hbR := hball_in_coreR w₂ hw₂ hb
                have hdist : ∀ j : Fin d, (b j - a j).natAbs ≤ 12 * r := fun j => by
                  have h1 := mem_Box_iff.mp (mem_translateRegion_iff.mp ha) j
                  have h2 := mem_Box_iff.mp (mem_translateRegion_iff.mp hb) j
                  have h3 := hstep j; simp only [Pi.sub_apply] at h1 h2
                  have hlo : -(1 : ℤ) ≤ w₂ j - w₁ j ∧ w₂ j - w₁ j ≤ 1 := by omega
                  have hbd : -(12 * (r : ℤ)) ≤ b j - a j ∧ b j - a j ≤ 12 * (r : ℤ) := by
                    have hr1z : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
                    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hlo.1, hlo.2, hr1z]
                  omega
                obtain ⟨haH', hbH', hfl⟩ := hlink_any ξ_ν a b haR hbR hdist
                let E1 := fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, haH'⟩)) {x_q}
                let E2 := fun ω => G_q.connRel freePartition ω (qmk (cs.ι ⟨a, haH'⟩)) (qmk (cs.ι ⟨b, hbH'⟩))
                let E3 := fun ω => G_q.connToSet ω (qmk (cs.ι ⟨b, hbH'⟩)) Y_q
                have hfl_q : c_link ≤ G_q.fkEventProb freePartition t q E2 := by
                  rw [quotFinGraph_fkEventProb_eq]; refine hfl.trans (Finset.sum_le_sum fun ω _ => ?_)
                  by_cases h1 : cs.G_H.connRel freePartition ω (cs.ι ⟨a, haH'⟩) (cs.ι ⟨b, hbH'⟩)
                  · rw [ite_eq_left h1, ite_eq_left ((quotFinGraph_connRel_iff _ _ _ _ _).mpr
                      (connRel_mono_of_le cs.G_H (fun _ _ h => h ▸ ξ_ν.refl _) (fun _ h => h) h1))]
                  · rw [ite_eq_right h1]; split_ifs
                    · exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω
                    · exact le_rfl
                have hfkg1 := G_q.fk_fkg_events freePartition ht0.le ht1.le hq
                  (fun ω₁ ω₂ hle ⟨tgt, htgt, hr⟩ => ⟨tgt, htgt, connRel_mono_cfg _ freePartition hle hr⟩)
                  (fun ω₁ ω₂ hle hr => connRel_mono_cfg _ freePartition hle hr)
                  (A := E1) (B := E2)
                have hfkg2 := G_q.fk_fkg_events freePartition ht0.le ht1.le hq
                  (fun ω₁ ω₂ hle ⟨h1, h2⟩ => ⟨⟨h1.choose, h1.choose_spec.1, connRel_mono_cfg _ freePartition hle h1.choose_spec.2⟩,
                    connRel_mono_cfg _ freePartition hle h2⟩)
                  (fun ω₁ ω₂ hle ⟨tgt, htgt, hr⟩ => ⟨tgt, htgt, connRel_mono_cfg _ freePartition hle hr⟩)
                  (A := fun ω => E1 ω ∧ E2 ω) (B := E3)
                have hsub : G_q.fkEventProb freePartition t q (fun ω => (E1 ω ∧ E2 ω) ∧ E3 ω) ≤ v := by
                  rw [hν_hit_eq]; unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
                  by_cases h123 : (E1 ω ∧ E2 ω) ∧ E3 ω
                  · rw [ite_eq_left h123]
                    obtain ⟨⟨⟨t1, ht1', hr1⟩, hr2⟩, ⟨t3, ht3', hr3⟩⟩ := h123
                    simp only [Finset.mem_singleton] at ht1'; subst ht1'
                    have hxy : G_q.connToSet ω x_q Y_q :=
                      ⟨t3, ht3', Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr1)
                        (Relation.EqvGen.trans _ _ _ hr2 hr3)⟩
                    rw [ite_eq_left hxy]
                  · rw [ite_eq_right h123]; split_ifs
                    · exact G_q.fkProb_nonneg _ ht0.le ht1.le hq0 ω
                    · exact le_rfl
                have h12 : c_link * (u / 4) ≤ G_q.fkEventProb freePartition t q (fun ω => E1 ω ∧ E2 ω) := by
                  nlinarith [hfkg1, hfl_q, hax, show (0 : ℝ) ≤ u / 4 by positivity]
                have h123 : c_link * (u / 4) ^ 2 ≤ v :=
                  calc c_link * (u / 4) ^ 2
                      = (c_link * (u / 4)) * (u / 4) := by ring
                    _ ≤ (G_q.fkEventProb freePartition t q fun ω => E1 ω ∧ E2 ω) * (G_q.fkEventProb freePartition t q E3) :=
                        mul_le_mul h12 hby (by positivity) (by nlinarith [h12, hclink_pos, hu_pos])
                    _ ≤ G_q.fkEventProb freePartition t q (fun ω => (E1 ω ∧ E2 ω) ∧ E3 ω) := hfkg2
                    _ ≤ v := hsub
                linarith [hv_big, h123]
              -- Connectedness of `coreSites`: either ALL `w ∈ coreSites` are `isTypeX` or ALL are `isTypeY`!
              have hall_same : (∀ w ∈ coreSites, isTypeX w) ∨ (∀ w ∈ coreSites, isTypeY w) := by
                have hstep_eq : ∀ w₁ ∈ coreSites, ∀ w₂ ∈ coreSites,
                    (∀ j : Fin d, (w₂ j - w₁ j).natAbs ≤ 1) →
                    (isTypeX w₁ → isTypeX w₂) ∧ (isTypeY w₁ → isTypeY w₂) := by
                  intro w₁ hw₁ w₂ hw₂ hst
                  refine ⟨fun hx1 => (hcover_type w₂ hw₂).resolve_right (fun hy2 => hno_opp w₁ hw₁ w₂ hw₂ hst ⟨hx1, hy2⟩),
                    fun hy1 => (hcover_type w₂ hw₂).resolve_left (fun hx2 =>
                      hno_opp w₂ hw₂ w₁ hw₁ (fun j => by have := hst j; omega) ⟨hx2, hy1⟩)⟩
                have hconn_z : ∀ w ∈ coreSites,
                    (isTypeX z → isTypeX w) ∧ (isTypeY z → isTypeY w) := by
                  intro w hw
                  have hprefix : ∀ (k : ℕ), k ≤ d →
                      let wk : Site d := fun j => if j.val < k then w j else z j
                      wk ∈ coreSites ∧ (isTypeX z → isTypeX wk) ∧ (isTypeY z → isTypeY wk) := by
                    intro k hk; induction k with
                    | zero =>
                      have : (fun j : Fin d => if j.val < 0 then w j else z j) = z := by funext j; simp
                      rw [this]; exact ⟨mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d _), id, id⟩
                    | succ k ih =>
                      have ⟨hm, hix, hiy⟩ := ih (Nat.le_of_succ_le hk)
                      let jk : Fin d := ⟨k, hk⟩
                      let wk : Site d := fun j => if j.val < k then w j else z j
                      have hcoord : ∀ (t : ℤ), min (z jk) (w jk) ≤ t → t ≤ max (z jk) (w jk) →
                          Function.update wk jk t ∈ coreSites ∧
                          (isTypeX z → isTypeX (Function.update wk jk t)) ∧
                          (isTypeY z → isTypeY (Function.update wk jk t)) := by
                        intro t hlo hhi
                        have hmem_t : Function.update wk jk t ∈ coreSites := by
                          rw [mem_translateRegion_iff, mem_Box_iff] at hw ⊢; intro j
                          by_cases hj : j = jk
                          · subst hj; simp only [Function.update_self, Pi.sub_apply]
                            have h1 := hw jk; simp only [Pi.sub_apply] at h1; constructor <;> omega
                          · simp only [Pi.sub_apply]; rw [Function.update_of_ne hj]; dsimp only [wk]
                            by_cases hlt : j.val < k
                            · rw [ite_eq_left hlt]; exact hw j
                            · rw [ite_eq_right hlt]; simp
                        suffices ∀ (n : ℕ) (s : ℤ), (s - z jk).natAbs = n →
                            min (z jk) (w jk) ≤ s → s ≤ max (z jk) (w jk) →
                            (isTypeX z → isTypeX (Function.update wk jk s)) ∧
                            (isTypeY z → isTypeY (Function.update wk jk s)) from
                          ⟨hmem_t, this (t - z jk).natAbs t rfl hlo hhi⟩
                        intro n; induction n with
                        | zero =>
                          intro s hs _ _
                          have heq : s = z jk := by omega
                          have hup : Function.update wk jk s = wk := by
                            funext j; by_cases hj : j = jk
                            · subst hj; simp [heq, wk, jk]
                            · simp [hj]
                          rw [hup]; exact ⟨hix, hiy⟩
                        | succ n ihn =>
                          intro s hs h1s h2s
                          let s' : ℤ := if z jk ≤ s then s - 1 else s + 1
                          have hs'_d : (s' - z jk).natAbs = n := by dsimp only [s']; split_ifs <;> omega
                          have h1s' : min (z jk) (w jk) ≤ s' := by dsimp only [s']; split_ifs <;> omega
                          have h2s' : s' ≤ max (z jk) (w jk) := by dsimp only [s']; split_ifs <;> omega
                          have hms' : Function.update wk jk s' ∈ coreSites := by
                            rw [mem_translateRegion_iff, mem_Box_iff] at hw ⊢; intro j
                            by_cases hj : j = jk
                            · subst hj; simp only [Function.update_self, Pi.sub_apply]
                              have := hw jk; simp only [Pi.sub_apply] at this; constructor <;> omega
                            · simp only [Pi.sub_apply]; rw [Function.update_of_ne hj]; dsimp only [wk]
                              by_cases hlt : j.val < k
                              · rw [ite_eq_left hlt]; exact hw j
                              · rw [ite_eq_right hlt]; simp
                          have hms : Function.update wk jk s ∈ coreSites := by
                            rw [mem_translateRegion_iff, mem_Box_iff] at hw ⊢; intro j
                            by_cases hj : j = jk
                            · subst hj; simp only [Function.update_self, Pi.sub_apply]
                              have := hw jk; simp only [Pi.sub_apply] at this; constructor <;> omega
                            · simp only [Pi.sub_apply]; rw [Function.update_of_ne hj]; dsimp only [wk]
                              by_cases hlt : j.val < k
                              · rw [ite_eq_left hlt]; exact hw j
                              · rw [ite_eq_right hlt]; simp
                          have hst : ∀ j : Fin d, (Function.update wk jk s j - Function.update wk jk s' j).natAbs ≤ 1 := fun j => by
                            by_cases hj : j = jk
                            · subst hj; simp only [Function.update_self, s']; split_ifs <;> omega
                            · rw [Function.update_of_ne hj, Function.update_of_ne hj]; simp
                          have ⟨ihx, ihy⟩ := ihn s' hs'_d h1s' h2s'
                          have ⟨sx, sy⟩ := hstep_eq _ hms' _ hms hst
                          exact ⟨fun hx => sx (ihx hx), fun hy => sy (ihy hy)⟩
                      have heq : Function.update wk jk (w jk) = (fun j : Fin d => if j.val < k + 1 then w j else z j) := by
                        funext j; by_cases hj : j = jk
                        · subst hj; simp [jk]
                        · rw [Function.update_of_ne hj]; dsimp only [wk]
                          have hne : j.val ≠ k := fun h => hj (Fin.ext h)
                          by_cases hlt : j.val < k
                          · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
                          · rw [if_neg hlt, if_neg (show ¬ j.val < k + 1 by omega)]
                      have := hcoord (w jk) (min_le_right _ _) (le_max_right _ _)
                      rwa [heq] at this
                  have hd_eq : (fun j : Fin d => if j.val < d then w j else z j) = w := by funext j; simp [j.isLt]
                  have := hprefix d le_rfl; rw [hd_eq] at this; exact this.2
                rcases hcover_type z (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d _)) with hz | hz
                · left; exact fun w hw => (hconn_z w hw).1 hz
                · right; exact fun w hw => (hconn_z w hw).2 hz
              -- Finish both `type Y` and `type x` cases!
              rcases hall_same with hallX | hallY
              · -- Type `x` case: apply `fk_charge_type_x_bound` to each test cube!
                have hcube_bd : ∀ c ∈ cs.testCubes,
                    let Tc := translateRegion c (Box d (2 * T))
                    G_q.fkEventProb freePartition t q (fun ω =>
                      u / 4 * (Tc.card : ℝ) ≤
                      ((Tc.filter (fun a => @Decidable.decide
                        (∃ ha : a ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) (Classical.propDecidable _))).card : ℝ)) ≤
                    16 * v / (c_link * u ^ 2) := by
                  intro c hc Tc
                  have hTc_ne : Tc.Nonempty := ⟨c, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d _)⟩
                  have hlink_Tc : ∀ a ∈ Tc, ∃ ha : a ∈ cs.H,
                      c_link * u / 4 ≤ G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) {x_q}) := by
                    intro a ha
                    have ha_core := cs.htest_in_core c hc ha
                    obtain ⟨b, hb, hbH, hbx⟩ := hallX a ha_core
                    have hdist : ∀ j : Fin d, (b j - a j).natAbs ≤ 12 * r := fun j => by
                      have := mem_Box_iff.mp (mem_translateRegion_iff.mp hb) j; simp only [Pi.sub_apply] at this; omega
                    obtain ⟨haH, hbH', hfl⟩ := hfkg_link a b {x_q}
                      (translateBox_sub_translateBox (fun _ => by omega) ha_core)
                      (hball_in_coreR a ha_core hb) hdist
                    exact ⟨haH, by nlinarith [hfl, hbx, hclink_pos]⟩
                  -- Apply Markov + FKG directly (matching `fk_charge_type_x_bound` without needing `ι` injectivity!).
                  have hpt_Y : ∀ a ∈ Tc, ∀ (ha : a ∈ cs.H),
                      G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) ≤
                      4 * v / (c_link * u) := by
                    intro a ha haH
                    obtain ⟨haH', hlb⟩ := hlink_Tc a ha
                    have hfkg := G_q.fk_fkg_events freePartition ht0.le ht1.le hq
                      (fun ω₁ ω₂ hle ⟨tgt, htgt, hr⟩ => ⟨tgt, htgt, connRel_mono_cfg _ freePartition hle hr⟩)
                      (fun ω₁ ω₂ hle ⟨tgt, htgt, hr⟩ => ⟨tgt, htgt, connRel_mono_cfg _ freePartition hle hr⟩)
                      (A := fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, haH⟩)) {x_q})
                      (B := fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, haH⟩)) Y_q)
                    have hsub : G_q.fkEventProb freePartition t q
                          (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, haH⟩)) {x_q} ∧ G_q.connToSet ω (qmk (cs.ι ⟨a, haH⟩)) Y_q) ≤ v := by
                      rw [hν_hit_eq]; unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
                      by_cases hh : G_q.connToSet ω (qmk (cs.ι ⟨a, haH⟩)) {x_q} ∧ G_q.connToSet ω (qmk (cs.ι ⟨a, haH⟩)) Y_q
                      · rw [ite_eq_left hh]
                        obtain ⟨⟨t1, ht1', hr1⟩, ⟨t2, ht2', hr2⟩⟩ := hh
                        simp only [Finset.mem_singleton] at ht1'; subst ht1'
                        have hxY : G_q.connToSet ω x_q Y_q :=
                          ⟨t2, ht2', Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr1) hr2⟩
                        dsimp only; rw [ite_eq_left hxY]
                      · rw [ite_eq_right hh]; split_ifs
                        · exact G_q.fkProb_nonneg _ ht0.le ht1.le hq0 ω
                        · exact le_rfl
                    have hP_nn : 0 ≤ G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a, haH⟩)) Y_q) :=
                      Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact G_q.fkProb_nonneg _ ht0.le ht1.le hq0 ω; exact le_rfl]
                    rw [le_div_iff₀ (mul_pos hclink_pos hu_pos)]; nlinarith [hlb, hfkg, hsub, hP_nn]
                  have hmk : (u / 4 * (Tc.card : ℝ)) *
                      G_q.fkEventProb freePartition t q (fun ω =>
                        u / 4 * (Tc.card : ℝ) ≤
                        ((Tc.filter (fun a => @Decidable.decide
                          (∃ ha : a ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) (Classical.propDecidable _))).card : ℝ)) ≤
                      ∑ a ∈ Tc.attach, G_q.fkEventProb freePartition t q
                        (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, cs.core_sub_H (cs.htest_in_core c hc a.2)⟩)) Y_q) := by
                    have hswap : ∑ a ∈ Tc.attach, G_q.fkEventProb freePartition t q
                        (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, cs.core_sub_H (cs.htest_in_core c hc a.2)⟩)) Y_q) =
                        G_q.fkExpect freePartition t q (fun ω =>
                          ((Tc.filter (fun a => @Decidable.decide
                            (∃ ha : a ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) (Classical.propDecidable _))).card : ℝ)) := by
                      unfold fkEventProb fkExpect; rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun ω _ => ?_
                      dsimp only
                      rw [show ((Tc.filter (fun a => @Decidable.decide
                            (∃ ha : a ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) (Classical.propDecidable _))).card : ℝ) = ∑ a ∈ Tc.attach,
                          if ∃ ha : a.1 ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a.1, ha⟩)) Y_q then (1 : ℝ) else 0 by
                        rw [Finset.sum_attach Tc (fun a => if ∃ ha : a ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q then (1 : ℝ) else 0),
                          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                        exact_mod_cast congrArg Finset.card (by ext a; simp [decide_eq_true_eq]) ]
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
                      have hi : (∃ ha : a.1 ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a.1, ha⟩)) Y_q) ↔
                          G_q.connToSet ω (qmk (cs.ι ⟨a.1, cs.core_sub_H (cs.htest_in_core c hc a.2)⟩)) Y_q :=
                        ⟨fun ⟨_, h⟩ => h, fun h => ⟨cs.core_sub_H (cs.htest_in_core c hc a.2), h⟩⟩
                      by_cases h : G_q.connToSet ω (qmk (cs.ι ⟨a.1, cs.core_sub_H (cs.htest_in_core c hc a.2)⟩)) Y_q
                      · rw [ite_eq_left h, ite_eq_left (hi.mpr h), mul_one]
                      · rw [ite_eq_right h, ite_eq_right (mt hi.mp h), mul_zero]
                    rw [hswap]; unfold fkEventProb fkExpect; rw [Finset.mul_sum]
                    refine Finset.sum_le_sum fun ω _ => ?_
                    have hnn := G_q.fkProb_nonneg freePartition ht0.le ht1.le hq0 ω
                    by_cases h : u / 4 * (Tc.card : ℝ) ≤
                        ((Tc.filter (fun a => @Decidable.decide
                          (∃ ha : a ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) (Classical.propDecidable _))).card : ℝ)
                    · rw [ite_eq_left h, mul_comm]; exact mul_le_mul_of_nonneg_left h hnn
                    · rw [ite_eq_right h, mul_zero]; exact mul_nonneg hnn (Nat.cast_nonneg _)
                  have hsum_ub : ∑ a ∈ Tc.attach, G_q.fkEventProb freePartition t q
                        (fun ω => G_q.connToSet ω (qmk (cs.ι ⟨a.1, cs.core_sub_H (cs.htest_in_core c hc a.2)⟩)) Y_q) ≤
                      (Tc.card : ℝ) * (4 * v / (c_link * u)) := by
                    calc _ ≤ ∑ _a ∈ Tc.attach, (4 * v / (c_link * u)) :=
                          Finset.sum_le_sum fun a _ => hpt_Y a.1 a.2 _
                      _ = (Tc.card : ℝ) * (4 * v / (c_link * u)) := by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
                  have hTc_pos : (0 : ℝ) < (Tc.card : ℝ) := by exact_mod_cast hTc_ne.card_pos
                  set P_ev : ℝ := G_q.fkEventProb freePartition t q (fun ω =>
                    u / 4 * (Tc.card : ℝ) ≤
                    ((Tc.filter (fun a => @Decidable.decide
                      (∃ ha : a ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) (Classical.propDecidable _))).card : ℝ))
                  have hdiv : u / 4 * P_ev ≤ 4 * v / (c_link * u) :=
                    le_of_mul_le_mul_right (by
                      have h1 : (u / 4 * P_ev) * (Tc.card : ℝ) = (u / 4 * (Tc.card : ℝ)) * P_ev := by ring
                      have h2 : (4 * v / (c_link * u)) * (Tc.card : ℝ) = (Tc.card : ℝ) * (4 * v / (c_link * u)) := by ring
                      linarith [hmk, hsum_ub, h1, h2]) hTc_pos
                  rw [le_div_iff₀ (by positivity)]
                  have hmul : (u / 4 * P_ev) * (c_link * u) ≤ 4 * v :=
                    (le_div_iff₀ (mul_pos hclink_pos hu_pos)).mp hdiv
                  have heq : P_ev * (c_link * u ^ 2) = 4 * ((u / 4 * P_ev) * (c_link * u)) := by ring
                  change P_ev * (c_link * u ^ 2) ≤ 16 * v
                  linarith [hmul, heq]
                have hν_bd : cs.G_H.fkEventProb ξ_ν t q
                      (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S) ≤
                    cs.G_H.fkEventProb ξ_ν t q (fun ω => ¬ cs.eventLH ω) +
                    v +
                    ∑ c ∈ cs.testCubes, G_q.fkEventProb freePartition t q (fun ω =>
                      u / 4 * ((translateRegion c (Box d (2 * T))).card : ℝ) ≤
                      (((translateRegion c (Box d (2 * T))).filter (fun a => @Decidable.decide
                        (∃ ha : a ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) (Classical.propDecidable _))).card : ℝ)) := by
                  have hcov : ∀ ω, (cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S) →
                      ¬ cs.eventLH ω ∨ hitSY ω ∨ ∃ c ∈ cs.testCubes,
                        u / 4 * ((translateRegion c (Box d (2 * T))).card : ℝ) ≤
                        (((translateRegion c (Box d (2 * T))).filter (fun a => @Decidable.decide
                          (∃ ha : a ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) (Classical.propDecidable _))).card : ℝ) := by
                    intro ω ⟨hd', hEq⟩
                    by_cases hLH : cs.eventLH ω
                    · by_cases hhit : hitSY ω
                      · exact Or.inr (Or.inl hhit)
                      · rcases hd'.2.2 with hnot | ⟨c, hc, hmaj⟩
                        · exact (hnot hLH).elim
                        · right; right; refine ⟨c, hc, ?_⟩
                          let Tc := translateRegion c (Box d (2 * T))
                          let marked := Tc.filter (fun a => @Decidable.decide (cs.isMarked ω a) (Classical.propDecidable _))
                          let inC := Tc.filter (fun a => @Decidable.decide
                            (∃ ha : a ∈ cs.H, ∃ Z ∈ cs.physClass ω X, cs.G_H.connRel freePartition ω (cs.ι ⟨a, ha⟩) Z) (Classical.propDecidable _))
                          let inY := Tc.filter (fun a => @Decidable.decide
                            (∃ ha : a ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) (Classical.propDecidable _))
                          have hsub : marked ⊆ inC ∪ inY := by
                            intro a ha; rcases Finset.mem_filter.mp ha with ⟨hTc, hmk⟩
                            simp only [decide_eq_true_eq] at hmk
                            obtain ⟨haH, Z, hZl, hcr⟩ := hmk
                            by_cases hZS : Z ∈ S
                            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTc, by simp only [decide_eq_true_eq]; exact ⟨haH, Z, hEq.symm ▸ hZS, hcr⟩⟩)
                            · have hcr' : cs.G_H.connRel ξ_ν ω (cs.ι ⟨a, haH⟩) Z :=
                                connRel_mono_of_le cs.G_H (fun _ _ h => h ▸ ξ_ν.refl _) (fun _ h => h) hcr
                              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTc, by
                                simp only [decide_eq_true_eq]
                                exact ⟨haH, qmk Z, Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hZl, hZS⟩),
                                  (quotFinGraph_connRel_iff _ _ _ _ _).mpr hcr'⟩⟩)
                          have hcard_u : marked.card ≤ inC.card + inY.card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
                          have hmk_lb := cs.marked_fraction_in_testCube hd hT hrT hu_pos.le hsmall_r hLH hc
                          have hcard_r : (marked.card : ℝ) ≤ (inC.card : ℝ) + (inY.card : ℝ) := by exact_mod_cast hcard_u
                          have hmaj_r : 2 * (inC.card : ℝ) ≤ (marked.card : ℝ) := by exact_mod_cast hmaj
                          linarith
                    · exact Or.inl hLH
                  have hsub1 : cs.G_H.fkEventProb ξ_ν t q
                        (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S) ≤
                      cs.G_H.fkEventProb ξ_ν t q (fun ω => ¬ cs.eventLH ω) + v +
                      G_q.fkEventProb freePartition t q (fun ω => ∃ c ∈ cs.testCubes,
                        u / 4 * ((translateRegion c (Box d (2 * T))).card : ℝ) ≤
                        (((translateRegion c (Box d (2 * T))).filter (fun a => @Decidable.decide
                          (∃ ha : a ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) (Classical.propDecidable _))).card : ℝ)) := by
                    rw [quotFinGraph_fkEventProb_eq]; dsimp only [v]; unfold fkEventProb
                    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    refine Finset.sum_le_sum fun ω _ => ?_
                    have hnn := cs.G_H.fkProb_nonneg ξ_ν ht0.le ht1.le hq0 ω
                    by_cases h1 : cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S
                    · rw [ite_eq_left h1]
                      rcases hcov ω h1 with ha | hb | hc
                      · rw [ite_eq_left ha]; split_ifs <;> linarith
                      · rw [ite_eq_left hb]; split_ifs <;> linarith
                      · rw [ite_eq_left hc]; split_ifs <;> linarith
                    · rw [ite_eq_right h1]; split_ifs <;> linarith
                  exact hsub1.trans (add_le_add le_rfl (fkEventProb_finset_union_le G_q freePartition ht0.le ht1.le hq0 _ _))
                have hsum_cubes : ∑ c ∈ cs.testCubes, G_q.fkEventProb freePartition t q (fun ω =>
                      u / 4 * ((translateRegion c (Box d (2 * T))).card : ℝ) ≤
                      (((translateRegion c (Box d (2 * T))).filter (fun a => @Decidable.decide
                        (∃ ha : a ∈ cs.H, G_q.connToSet ω (qmk (cs.ι ⟨a, ha⟩)) Y_q) (Classical.propDecidable _))).card : ℝ)) ≤
                    (2 * d + 1 : ℝ) * (16 * v / (c_link * u ^ 2)) := by
                  calc _ ≤ ∑ _c ∈ cs.testCubes, (16 * v / (c_link * u ^ 2)) :=
                        Finset.sum_le_sum fun c hc => hcube_bd c hc
                    _ = (cs.testCubes.card : ℝ) * (16 * v / (c_link * u ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ (2 * d + 1 : ℝ) * (16 * v / (c_link * u ^ 2)) :=
                        mul_le_mul_of_nonneg_right (by exact_mod_cast cs.htest_card.2) (by positivity)
                have hν_tot : cs.G_H.fkEventProb ξ_ν t q
                      (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S) ≤
                    cs.G_H.fkEventProb ξ_ν t q (fun ω => ¬ cs.eventLH ω) +
                    (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))) * v := by
                  have hrew : (2 * d + 1 : ℝ) * (16 * v / (c_link * u ^ 2)) =
                      ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2)) * v := by ring
                  linarith [hν_bd, hsum_cubes, hrew]
                have hμ_bd := (hdens_μν _).trans (mul_le_mul_of_nonneg_left hν_tot (by positivity))
                have hμ_LH := hdens_νμ (fun ω => ¬ cs.eventLH ω)
                have hmax_le : 1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2)) ≤
                    max (1 / (c_link * (u / 4) ^ 2))
                      (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2)))) :=
                  (le_max_right _ _).trans (le_max_right _ _)
                have hq_sq : q ^ (16 * D) * q ^ (16 * D) = q ^ (32 * D) := by rw [← pow_add]; ring_nf
                calc cs.G_H.fkEventProb cs.ξ_samp t q
                      (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S)
                    ≤ q ^ (16 * D) * cs.G_H.fkEventProb ξ_ν t q (fun ω => ¬ cs.eventLH ω) +
                      q ^ (16 * D) * (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))) * v := by linarith
                  _ ≤ q ^ (16 * D) * (q ^ (16 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω)) +
                      q ^ (16 * D) * (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))) *
                      ((4 * q ^ 4) ^ (8 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true)) :=
                      add_le_add (mul_le_mul_of_nonneg_left hμ_LH (by positivity))
                        (mul_le_mul_of_nonneg_left hv_le_g0 (by positivity))
                  _ = (q ^ (16 * D) * (4 * q ^ 4) ^ (8 * D)) * (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))) *
                      cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) +
                      (q ^ (16 * D) * q ^ (16 * D)) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) := by ring
                  _ ≤ ((4 * q ^ 6) ^ (8 * D) * max (1 / (c_link * (u / 4) ^ 2))
                        (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))) *
                      cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) +
                      2 * q ^ (32 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) := by
                      rw [hq16_4_le6, hq_sq]
                      exact add_le_add
                        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by positivity)) hpg0_nn)
                        (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ q ^ (32 * D) by positivity]) hLH_nn)
              · -- Type `Y` case: apply `Charge.fk_charge_type_Y_bound` (`\eqref{J}`)!
                have hcore_q_ne : core_q.Nonempty := ⟨qmk (cs.ι ⟨z, cs.core_sub_H (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d _))⟩),
                  Finset.mem_image.mpr ⟨⟨z, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d _)⟩, Finset.mem_attach _ _, rfl⟩⟩
                have hlink_core : ∀ a ∈ core_q, c_link * u / 4 ≤ G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω a Y_q) := by
                  intro aq haq
                  rcases Finset.mem_image.mp haq with ⟨⟨a, ha_core⟩, _, rfl⟩
                  obtain ⟨b, hb, hbH, hby⟩ := hallY a ha_core
                  have hdist : ∀ j : Fin d, (b j - a j).natAbs ≤ 12 * r := fun j => by
                    have := mem_Box_iff.mp (mem_translateRegion_iff.mp hb) j; simp only [Pi.sub_apply] at this; omega
                  obtain ⟨haH, hbH', hfl⟩ := hfkg_link a b Y_q
                    (translateBox_sub_translateBox (fun _ => by simp) ha_core)
                    (hball_in_coreR a ha_core hb) hdist
                  nlinarith [hfl, hby, hclink_pos]
                have hjls := G_q.fk_charge_type_Y_bound ht0.le ht1.le hq hclink_pos hu_pos x_q core_q Y_q
                  hcore_q_ne hYq_ne hlink_core
                rw [← hν_hit_eq] at hjls
                have hν_bd : cs.G_H.fkEventProb ξ_ν t q
                      (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S) ≤
                    cs.G_H.fkEventProb ξ_ν t q (fun ω => ¬ cs.eventLH ω) +
                    G_q.fkEventProb freePartition t q (fun ω => G_q.connToSet ω x_q core_q) := by
                  rw [quotFinGraph_fkEventProb_eq]; unfold fkEventProb; rw [← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun ω _ => ?_
                  have hnn := cs.G_H.fkProb_nonneg ξ_ν ht0.le ht1.le hq0 ω
                  by_cases h1 : cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S
                  · rw [ite_eq_left h1]
                    by_cases hLH : cs.eventLH ω
                    · obtain ⟨a, ha_core, haH, Z, hZC, hcr⟩ := h1.1.2.1
                      have hZS : Z ∈ S := h1.2 ▸ hZC
                      have hcx : G_q.connToSet ω x_q core_q := by
                        refine ⟨qmk (cs.ι ⟨a, cs.core_sub_H ha_core⟩),
                          Finset.mem_image.mpr ⟨⟨a, ha_core⟩, Finset.mem_attach _ _, rfl⟩,
                          (quotFinGraph_connRel_iff _ _ _ _ _).mpr ?_⟩
                        have hXZ : cs.G_H.connRel ξ_ν ω X Z := Relation.EqvGen.rel _ _ (Or.inl (Or.inl ⟨hX_in_S, hZS⟩))
                        have hZa : cs.G_H.connRel ξ_ν ω Z (cs.ι ⟨a, haH⟩) :=
                          Relation.EqvGen.symm _ _ (connRel_mono_of_le cs.G_H (fun _ _ h => h ▸ ξ_ν.refl _) (fun _ h => h) hcr)
                        exact Relation.EqvGen.trans _ _ _ hXZ hZa
                      rw [ite_eq_left hcx]; split_ifs <;> linarith
                    · rw [ite_eq_left hLH]; split_ifs <;> linarith
                  · rw [ite_eq_right h1]; split_ifs <;> linarith
                have hμ_bd := (hdens_μν _).trans (mul_le_mul_of_nonneg_left (hν_bd.trans (add_le_add le_rfl hjls)) (by positivity))
                have hμ_LH := hdens_νμ (fun ω => ¬ cs.eventLH ω)
                have hmax_le : 4 / (c_link * u) ≤
                    max (1 / (c_link * (u / 4) ^ 2))
                      (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2)))) :=
                  (le_max_left _ _).trans (le_max_right _ _)
                have hq_sq : q ^ (16 * D) * q ^ (16 * D) = q ^ (32 * D) := by rw [← pow_add]; ring_nf
                have hrew : 4 * v / (c_link * u) = (4 / (c_link * u)) * v := by ring
                calc cs.G_H.fkEventProb cs.ξ_samp t q
                      (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S)
                    ≤ q ^ (16 * D) * cs.G_H.fkEventProb ξ_ν t q (fun ω => ¬ cs.eventLH ω) +
                      q ^ (16 * D) * (4 / (c_link * u)) * v := by
                        calc _ ≤ q ^ (16 * D) * (cs.G_H.fkEventProb ξ_ν t q (fun ω => ¬ cs.eventLH ω) + 4 * v / (c_link * u)) := hμ_bd
                          _ = _ := by rw [hrew]; ring
                  _ ≤ q ^ (16 * D) * (q ^ (16 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω)) +
                      q ^ (16 * D) * (4 / (c_link * u)) *
                      ((4 * q ^ 4) ^ (8 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true)) :=
                      add_le_add (mul_le_mul_of_nonneg_left hμ_LH (by positivity))
                        (mul_le_mul_of_nonneg_left hv_le_g0 (by positivity))
                  _ = (q ^ (16 * D) * (4 * q ^ 4) ^ (8 * D)) * (4 / (c_link * u)) *
                      cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) +
                      (q ^ (16 * D) * q ^ (16 * D)) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) := by ring
                  _ ≤ ((4 * q ^ 6) ^ (8 * D) * max (1 / (c_link * (u / 4) ^ 2))
                        (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))) *
                      cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) +
                      2 * q ^ (32 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) := by
                      rw [hq16_4_le6, hq_sq]
                      exact add_le_add
                        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (by positivity)) hpg0_nn)
                        (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ q ^ (32 * D) by positivity]) hLH_nn)
      -- Combine `hbad_notEq` and `hbad_eq` into `hlabel_bd`.
      have hsplit_X : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.isDefectiveClass ω (cs.physClass ω X)) ≤
          cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X ≠ S) +
          cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S) := by
        unfold fkEventProb; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        have hnn := cs.G_H.fkProb_nonneg cs.ξ_samp ht0.le ht1.le hq0 ω
        by_cases h1 : cs.isDefectiveClass ω (cs.physClass ω X)
        · by_cases heq : cs.physClass ω X = S
          · rw [ite_eq_left h1, ite_eq_right (fun h => h.2 heq), ite_eq_left ⟨h1, heq⟩, zero_add]
          · rw [ite_eq_left h1, ite_eq_left ⟨h1, heq⟩, ite_eq_right (fun h => heq h.2), add_zero]
        · rw [ite_eq_right h1]; split_ifs <;> linarith
      have hK2_le : 2 * q ^ (32 * D) ≤ C_prob := le_max_right _ _
      have hsum_y_var : ∑ y ∈ S.erase X,
            cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, some y⟩ ω = true then 1 else 0) +
          cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, none⟩ ω = true then 1 else 0) ≤
          ∑ i ∈ activeIdx.filter (fun i => i.1 = X),
            cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0) := by
        let subF : Finset Idx := insert ⟨X, none⟩ ((S.erase X).image fun y => (⟨X, some y⟩ : Idx))
        have hsub : subF ⊆ activeIdx.filter (fun i => i.1 = X) := by
          intro i hi; rcases Finset.mem_insert.mp hi with rfl | him
          · exact hg0_mem
          · rcases Finset.mem_image.mp him with ⟨y, hy, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨X, hX, ?_⟩, rfl⟩
            rw [if_neg (by simpa using hbig)]
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)
        have hnot : (⟨X, none⟩ : Idx) ∉ (S.erase X).image (fun y => (⟨X, some y⟩ : Idx)) := by
          simp
        have hinj : Set.InjOn (fun y : cs.V_ext => (⟨X, some y⟩ : Idx)) ↑(S.erase X) := by
          intro a _ b _ h; exact Option.some.inj (congrArg Sigma.snd h)
        calc _ = ∑ i ∈ subF, cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0) := by
              rw [Finset.sum_insert hnot, Finset.sum_image hinj]; ring
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hvar_nn i
      have hpg0_le_K1 : (1 + (4 * q ^ 6) ^ (8 * D) * max (1 / (c_link * (u / 4) ^ 2))
            (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))) *
          cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) ≤
          C_prob * cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, none⟩ ω = true then 1 else 0) := by
        have h1 := mul_le_mul_of_nonneg_left hpg0_le_var (show 0 ≤ 1 + (4 * q ^ 6) ^ (8 * D) *
          max (1 / (c_link * (u / 4) ^ 2)) (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2)))) by positivity)
        -- Use `C_prob_big` by relaxing `hpg0_le_K1`: actually `C_prob` needs `(1 + K1) * (4 * 2^(8D) / 3)`!
        have hvar_g0_nn := hvar_nn ⟨X, none⟩
        have hc_big : (1 + (4 * q ^ 6) ^ (8 * D) * max (1 / (c_link * (u / 4) ^ 2))
              (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))) *
            (4 * (2 : ℝ) ^ (8 * D) / 3) ≤ C_prob :=
          (le_max_right 8 _).trans (le_max_left _ _)
        rw [← mul_assoc] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hc_big hvar_g0_nn)
      have hsum_y_le : ∑ y ∈ S.erase X, cs.G_H.fkEventProb cs.ξ_samp t q
            (fun ω => gInd ⟨X, none⟩ ω = false ∧ ¬ cs.G_H.connRel freePartition ω X y) ≤
          4 * ∑ y ∈ S.erase X, cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, some y⟩ ω = true then 1 else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hmiss_bd
      have h4_le : (4 : ℝ) ≤ C_prob :=
        (show (4 : ℝ) ≤ 8 by norm_num).trans ((le_max_left 8 _).trans (le_max_left _ _))
      have hys_nn : 0 ≤ ∑ y ∈ S.erase X, cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, some y⟩ ω = true then 1 else 0) :=
        Finset.sum_nonneg fun y _ => hvar_nn ⟨X, some y⟩
      calc cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.isDefectiveClass ω (cs.physClass ω X))
          ≤ cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X ≠ S) +
            cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.isDefectiveClass ω (cs.physClass ω X) ∧ cs.physClass ω X = S) := hsplit_X
        _ ≤ (cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) +
              ∑ y ∈ S.erase X, cs.G_H.fkEventProb cs.ξ_samp t q
                (fun ω => gInd ⟨X, none⟩ ω = false ∧ ¬ cs.G_H.connRel freePartition ω X y)) +
            (((4 * q ^ 6) ^ (8 * D) * max (1 / (c_link * (u / 4) ^ 2))
                (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))) *
              cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) +
              2 * q ^ (32 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω)) := add_le_add hbad_notEq hbad_eq
        _ = (1 + (4 * q ^ 6) ^ (8 * D) * max (1 / (c_link * (u / 4) ^ 2))
                (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))) *
              cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => gInd ⟨X, none⟩ ω = true) +
            ∑ y ∈ S.erase X, cs.G_H.fkEventProb cs.ξ_samp t q
              (fun ω => gInd ⟨X, none⟩ ω = false ∧ ¬ cs.G_H.connRel freePartition ω X y) +
            2 * q ^ (32 * D) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) := by ring
        _ ≤ C_prob * cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, none⟩ ω = true then 1 else 0) +
            C_prob * (∑ y ∈ S.erase X, cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, some y⟩ ω = true then 1 else 0)) +
            C_prob * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) :=
          add_le_add (add_le_add hpg0_le_K1 (hsum_y_le.trans (mul_le_mul_of_nonneg_right h4_le hys_nn)))
            (mul_le_mul_of_nonneg_right hK2_le hLH_nn)
        _ = C_prob * ((∑ y ∈ S.erase X, cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, some y⟩ ω = true then 1 else 0) +
              cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd ⟨X, none⟩ ω = true then 1 else 0)) +
              cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω)) := by ring
        _ ≤ C_prob * ((∑ i ∈ activeIdx.filter (fun i => i.1 = X),
              cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0)) +
              cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum_y_var le_rfl) hCprob_pos.le
  -- 5. Sum `hlabel_bd` over `X ∈ smallLabels` and apply `hvar_sum`.
  have hnum_le : cs.G_H.fkExpect cs.ξ_samp t q cs.numDefective ≤
      ∑ X ∈ smallLabels, cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => cs.isDefectiveClass ω (cs.physClass ω X)) := by
    have hpt : ∀ ω, cs.numDefective ω ≤
        ∑ X ∈ smallLabels, if cs.isDefectiveClass ω (cs.physClass ω X) then (1 : ℝ) else 0 := fun ω => by
      let defC := (cs.labels.image (fun X => cs.physClass ω X)).filter
        (fun C => @Decidable.decide (cs.isDefectiveClass ω C) (Classical.propDecidable _))
      have hpick : ∀ C ∈ defC, ∃ X ∈ smallLabels, cs.physClass ω X = C := by
        intro C hC
        rcases Finset.mem_filter.mp hC with ⟨hC_img, hC_def⟩
        simp only [decide_eq_true_eq] at hC_def
        rcases Finset.mem_image.mp hC_img with ⟨X₀, hX₀, rfl⟩
        have hwt_le : cs.physWeight ω X₀ ≤ D := hC_def.1
        have hX₀_in : X₀ ∈ cs.physClass ω X₀ := Finset.mem_filter.mpr ⟨hX₀, Relation.EqvGen.refl _⟩
        have hwt_X₀ : cs.wt X₀ ≤ D := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hX₀_in).trans hwt_le
        exact ⟨X₀, Finset.mem_filter.mpr ⟨hX₀, hwt_X₀⟩, rfl⟩
      have hsub_def : defC ⊆ (smallLabels.filter (fun X => @Decidable.decide (cs.isDefectiveClass ω (cs.physClass ω X)) (Classical.propDecidable _))).image
          (fun X => cs.physClass ω X) := fun C hC => by
        obtain ⟨X, hX, hEq⟩ := hpick C hC
        have hC_def := decide_eq_true_eq.mp (Finset.mem_filter.mp hC).2
        exact Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, decide_eq_true (hEq.symm ▸ hC_def)⟩, hEq⟩
      have hcard_le : defC.card ≤ (smallLabels.filter (fun X => @Decidable.decide (cs.isDefectiveClass ω (cs.physClass ω X)) (Classical.propDecidable _))).card :=
        (Finset.card_le_card hsub_def).trans Finset.card_image_le
      unfold numDefective
      rw [show ∑ X ∈ smallLabels, (if cs.isDefectiveClass ω (cs.physClass ω X) then (1 : ℝ) else 0) =
          ((smallLabels.filter (fun X => @Decidable.decide (cs.isDefectiveClass ω (cs.physClass ω X)) (Classical.propDecidable _))).card : ℝ) by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast congrArg Finset.card (Finset.ext fun X => by simp [decide_eq_true_eq])]
      exact_mod_cast hcard_le
    unfold fkExpect fkEventProb
    calc ∑ ω, cs.G_H.fkProb cs.ξ_samp t q ω * cs.numDefective ω
        ≤ ∑ ω, cs.G_H.fkProb cs.ξ_samp t q ω *
            ∑ X ∈ smallLabels, (if cs.isDefectiveClass ω (cs.physClass ω X) then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω)
      _ = ∑ X ∈ smallLabels, ∑ ω, if cs.isDefectiveClass ω (cs.physClass ω X) then cs.G_H.fkProb cs.ξ_samp t q ω else 0 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
  have hfib_sum : ∑ X ∈ smallLabels, ∑ i ∈ activeIdx.filter (fun i => i.1 = X),
        cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0) =
      ∑ i ∈ activeIdx, cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]; constructor
      · rintro ⟨_, _, hi, _⟩; exact hi
      · intro hi; refine ⟨i.1, ?_, hi, rfl⟩
        rcases Finset.mem_biUnion.mp hi with ⟨X, hX, hmem⟩
        split_ifs at hmem
        · simp only [Finset.mem_singleton] at hmem; rwa [hmem]
        · rcases Finset.mem_insert.mp hmem with h1' | h2'
          · rw [h1']; exact hX
          · rcases Finset.mem_image.mp h2' with ⟨_, _, hEq⟩; rw [← hEq]; exact hX
    · intro X1 _ X2 _ hne
      exact Finset.disjoint_left.mpr fun i h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsm_le_m0 : (smallLabels.card : ℝ) ≤ (cs.m₀ : ℝ) := by
    have : smallLabels.card ≤ cs.m₀ := calc
      smallLabels.card = ∑ _X ∈ smallLabels, 1 := by simp
      _ ≤ ∑ X ∈ smallLabels, cs.wt X := Finset.sum_le_sum fun X hX => cs.hwt_pos X (Finset.mem_filter.mp hX).1
      _ ≤ ∑ X ∈ cs.labels, cs.wt X := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact_mod_cast this
  have hLH_nn : 0 ≤ cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) :=
    Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact cs.G_H.fkProb_nonneg _ ht0.le ht1.le hq0 ω; exact le_rfl]
  calc cs.G_H.fkExpect cs.ξ_samp t q cs.numDefective
      ≤ ∑ X ∈ smallLabels, C_prob * ((∑ i ∈ activeIdx.filter (fun i => i.1 = X),
            cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0)) +
          cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω)) :=
        hnum_le.trans (Finset.sum_le_sum hlabel_bd)
    _ = C_prob * (∑ i ∈ activeIdx, cs.G_H.fkVar cs.ξ_samp t q (fun ω => if gInd i ω = true then 1 else 0)) +
        C_prob * (smallLabels.card : ℝ) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hfib_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ C_prob * (C_merge * ∑ e : {e : LatticeEdge d // e ∈ inducedEdges cs.H},
            cs.G_H.fkCov cs.ξ_samp t q cs.fFun (fun ω => if ω e = true then 1 else 0)) +
        C_prob * (cs.m₀ : ℝ) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) :=
        add_le_add (mul_le_mul_of_nonneg_left hvar_sum hCprob_pos.le)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm_le_m0 hCprob_pos.le) hLH_nn)
    _ ≤ C_D * (∑ e : {e : LatticeEdge d // e ∈ inducedEdges cs.H},
            cs.G_H.fkCov cs.ξ_samp t q cs.fFun (fun ω => if ω e = true then 1 else 0)) +
        C_D * (cs.m₀ : ℝ) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) := by
        have hcov_nn : 0 ≤ ∑ e : {e : LatticeEdge d // e ∈ inducedEdges cs.H},
            cs.G_H.fkCov cs.ξ_samp t q cs.fFun (fun ω => if ω e = true then 1 else 0) :=
          Finset.sum_nonneg fun e _ => cs.G_H.fk_fkg cs.ξ_samp ht0.le ht1.le hq
            (fun ω₁ ω₂ hle => by
              -- `fFun` is increasing by the exact same `himg` argument!
              unfold fFun; rw [neg_le_neg_iff]
              have himg : cs.labels.image (fun X => cs.physClass ω₂ X) =
                  (cs.labels.image (fun X => cs.physClass ω₁ X)).image (fun C =>
                    @Finset.filter _ (fun Y => ∃ X ∈ C, cs.G_H.connRel freePartition ω₂ X Y)
                      (fun _ => Classical.propDecidable _) cs.labels) := by
                ext C'; simp only [Finset.mem_image]; constructor
                · rintro ⟨X, hX, rfl⟩; refine ⟨cs.physClass ω₁ X, ⟨X, hX, rfl⟩, ?_⟩
                  ext Y; simp only [physClass, Finset.mem_filter]; constructor
                  · rintro ⟨hY, Z, ⟨_, hXZ⟩, hZY⟩
                    exact ⟨hY, Relation.EqvGen.trans _ _ _ (connRel_mono_cfg _ freePartition hle hXZ) hZY⟩
                  · rintro ⟨hY, hXY⟩; exact ⟨hY, X, ⟨hX, Relation.EqvGen.refl _⟩, hXY⟩
                · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩; refine ⟨X, hX, ?_⟩
                  ext Y; simp only [physClass, Finset.mem_filter]; constructor
                  · rintro ⟨hY, hXY⟩; exact ⟨hY, X, ⟨hX, Relation.EqvGen.refl _⟩, hXY⟩
                  · rintro ⟨hY, Z, ⟨_, hXZ⟩, hZY⟩
                    exact ⟨hY, Relation.EqvGen.trans _ _ _ (connRel_mono_cfg _ freePartition hle hXZ) hZY⟩
              rw [himg]; exact_mod_cast Finset.card_image_le)
            (fun ω₁ ω₂ hle => by
              by_cases h1 : ω₁ e = true
              · rw [ite_eq_left h1, ite_eq_left (hle e h1)]
              · rw [ite_eq_right h1]; split_ifs <;> norm_num)
        exact add_le_add
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hcov_nn)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) hLH_nn)

end ChargeSetup

end FkSlab
