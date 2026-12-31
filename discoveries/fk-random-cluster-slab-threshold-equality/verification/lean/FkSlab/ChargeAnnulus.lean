import FkSlab.ChargeTree

/-!
# §5.2 One-Step Annular Recursion (`\eqref{rec}`), Case 2, and `exists_seed_scale`

This module finishes the §5.2 argument:
1. `annular_rec_step` (`\eqref{rec}`): combines `ChargeLattice.lemma_charge`,
   `LocalTwoArm.fkCov_tower_le_inc`, `Links.fk_russo_integrated`,
   `ChargeTree.surfaceMesh_overlap_radii`, and `ChargeTree.surfaceMesh_excess_bound`.
2. `case2_seed`: iterates `annular_rec_step` over the binary tree of depth
   `k = ⌊ε * log N / (3 * log 3)⌋` using `Charge.annular_tree_recursion` and couples with
   `Case1Seed.wired_box_testball_density`.
3. `exists_seed_scale`: combines `LinksStep.exists_good_r_ratio`, `Case1Seed.case1_seed`,
   and `case2_seed`.
-/

namespace FkSlab

open FinGraph MeasureTheory

lemma card_translateRegion_eq {d : ℕ} (v : Site d) (Λ : Finset (Site d)) :
    (translateRegion v Λ).card = Λ.card :=
  Finset.card_image_of_injective _ fun _ _ h => by
    funext i; have := congrFun h i; simp only [Pi.add_apply] at this; omega

/-! ### 1. Exact `extPartition` / `subEdgeGraph` helper for `ChargeSetup` -/

/-- Exact compatibility of `condResamp_expect_eq_sub` with `LocalTwoArm.subEdgeGraph` and
`LocalTwoArm.extPartition`. -/
lemma condResamp_expect_eq_subEdgeGraph {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) {t q : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hq : 0 < q)
    (η : Config E) (F : Config E → ℝ) :
    (∑ ω : Config E, condResampWeight G ξ S t q η ω * F ω) =
    (subEdgeGraph G S).fkExpect (extPartition G ξ S η) t q (fun ω₀ => F (spliceCfg S ω₀ η)) := by
  have h := condResamp_expect_eq_sub G ξ S ht0 ht1 hq η F
  exact h

/-- Two partitions `ξ₁, ξ₂` on `V` that agree on all vertices incident to edges of `G` induce
the exact same FK probability measure `G.fkProb ξ₁ t q = G.fkProb ξ₂ t q`. -/
lemma fkProb_eq_of_setoid_agree_on_active {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} (active : V → Prop)
    (hact : ∀ e : E, active (G.src e) ∧ active (G.dst e))
    (hclosed : ∀ u v : V, (ξ₁.r u v ∨ ξ₂.r u v) → (active u ↔ active v))
    (hagree : ∀ u v : V, active u → active v → (ξ₁.r u v ↔ ξ₂.r u v))
    {t q : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hq : 0 < q) :
    G.fkProb ξ₁ t q = G.fkProb ξ₂ t q := by
  classical
  have hconn_act : ∀ (ξ : Setoid V), (∀ u v, ξ.r u v → (active u ↔ active v)) →
      ∀ ω u v, G.connRel ξ ω u v → (active u ↔ active v) := by
    intro ξ hc ω u v h; induction h with
    | rel a b hab =>
      rcases hab with hξ | ⟨e, _, hend⟩
      · exact hc a b hξ
      · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ => (hact e).2, fun _ => (hact e).1⟩
        · exact ⟨fun _ => (hact e).1, fun _ => (hact e).2⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  have hconn_iff : ∀ ω u v, active u → (G.connRel ξ₁ ω u v ↔ G.connRel ξ₂ ω u v) := by
    intro ω u v hu
    constructor
    · intro h
      have hgen : ∀ a b, G.connRel ξ₁ ω a b → active a → G.connRel ξ₂ ω a b := by
        intro a b hab; induction hab with
        | rel x y hxy =>
          intro hx; rcases hxy with hξ | ⟨e, he, hend⟩
          · exact Relation.EqvGen.rel x y (Or.inl ((hagree x y hx ((hclosed x y (Or.inl hξ)).mp hx)).mp hξ))
          · exact Relation.EqvGen.rel x y (Or.inr ⟨e, he, hend⟩)
        | refl x => intro _; exact Relation.EqvGen.refl x
        | symm x y hxy ih =>
          intro hx; exact Relation.EqvGen.symm _ _ (ih ((hconn_act ξ₁ (fun a b r => hclosed a b (Or.inl r)) ω x y hxy).mpr hx))
        | trans x y z hxy _ i1 i2 =>
          intro hx; exact Relation.EqvGen.trans _ _ _ (i1 hx)
            (i2 ((hconn_act ξ₁ (fun a b r => hclosed a b (Or.inl r)) ω x y hxy).mp hx))
      exact hgen u v h hu
    · intro h
      have hgen : ∀ a b, G.connRel ξ₂ ω a b → active a → G.connRel ξ₁ ω a b := by
        intro a b hab; induction hab with
        | rel x y hxy =>
          intro hx; rcases hxy with hξ | ⟨e, he, hend⟩
          · exact Relation.EqvGen.rel x y (Or.inl ((hagree x y hx ((hclosed x y (Or.inr hξ)).mp hx)).mpr hξ))
          · exact Relation.EqvGen.rel x y (Or.inr ⟨e, he, hend⟩)
        | refl x => intro _; exact Relation.EqvGen.refl x
        | symm x y hxy ih =>
          intro hx; exact Relation.EqvGen.symm _ _ (ih ((hconn_act ξ₂ (fun a b r => hclosed a b (Or.inr r)) ω x y hxy).mpr hx))
        | trans x y z hxy _ i1 i2 =>
          intro hx; exact Relation.EqvGen.trans _ _ _ (i1 hx)
            (i2 ((hconn_act ξ₂ (fun a b r => hclosed a b (Or.inr r)) ω x y hxy).mp hx))
      exact hgen u v h hu
  -- Active component count is identical for every `ω`; inactive component count is independent of `ω`!
  let actCount (ξ : Setoid V) (ω : Config E) : ℕ :=
    Fintype.card {c : Quotient (G.connSetoid ξ ω) // ∃ v : V, active v ∧ Quotient.mk _ v = c}
  let inactCount (ξ : Setoid V) (ω : Config E) : ℕ :=
    Fintype.card {c : Quotient (G.connSetoid ξ ω) // ∀ v : V, Quotient.mk _ v = c → ¬ active v}
  have hcomp_split : ∀ ξ ω, G.compCount ξ ω = actCount ξ ω + inactCount ξ ω := fun ξ ω => by
    unfold compCount
    rw [← Fintype.card_sum]
    refine Fintype.card_congr
      { toFun := fun c =>
          if h : ∃ v : V, active v ∧ Quotient.mk _ v = c then Sum.inl ⟨c, h⟩
          else Sum.inr ⟨c, fun v hv ha => h ⟨v, ha, hv⟩⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun c => by dsimp only; split_ifs <;> rfl
        right_inv := fun s => by
          cases s with
          | inl a => simp only [Sum.elim_inl]; exact dite_eq_left a.2
          | inr b => simp only [Sum.elim_inr]; exact dite_eq_right (fun ⟨v, ha, hv⟩ => b.2 v hv ha) }
  have hact_eq : ∀ ω, actCount ξ₁ ω = actCount ξ₂ ω := fun ω => by
    refine Fintype.card_congr (Equiv.ofBijective
      (fun c =>
        let v := c.2.choose
        ⟨Quotient.mk (G.connSetoid ξ₂ ω) v, ⟨v, c.2.choose_spec.1, rfl⟩⟩)
      ⟨fun a b hab => by
          have ha := a.2.choose_spec; have hb := b.2.choose_spec
          have hr2 : G.connRel ξ₂ ω a.2.choose b.2.choose :=
            Quotient.exact (congrArg Subtype.val hab)
          have hr1 : G.connRel ξ₁ ω a.2.choose b.2.choose := (hconn_iff ω _ _ ha.1).mpr hr2
          exact Subtype.ext (ha.2.symm.trans ((Quotient.sound hr1).trans hb.2)),
       fun b => by
          have hb := b.2.choose_spec
          let a : {c : Quotient (G.connSetoid ξ₁ ω) // ∃ v, active v ∧ Quotient.mk _ v = c} :=
            ⟨Quotient.mk _ b.2.choose, ⟨b.2.choose, hb.1, rfl⟩⟩
          refine ⟨a, Subtype.ext ?_⟩
          have ha := a.2.choose_spec
          have hr1 : G.connRel ξ₁ ω a.2.choose b.2.choose := Quotient.exact ha.2
          exact (Quotient.sound ((hconn_iff ω _ _ ha.1).mp hr1)).trans hb.2⟩)
  have hinact_const : ∀ (ξ : Setoid V), (∀ u v, ξ.r u v → (active u ↔ active v)) →
      ∀ ω, inactCount ξ ω = inactCount ξ (fun _ => false) := fun ξ hc ω => by
    have hrel_inact : ∀ u v : V, ¬ active u → (G.connRel ξ ω u v ↔ G.connRel ξ (fun _ => false) u v) := by
      intro u v hu; constructor
      · intro h
        have hgen : ∀ a b, G.connRel ξ ω a b → ¬ active a → G.connRel ξ (fun _ => false) a b := by
          intro a b hab; induction hab with
          | rel x y hxy =>
            intro hx; rcases hxy with hξ | ⟨e, _, hend⟩
            · exact Relation.EqvGen.rel x y (Or.inl hξ)
            · rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact (hx (hact e).1).elim
              · exact (hx (hact e).2).elim
          | refl _ => intro _; exact Relation.EqvGen.refl _
          | symm x y hxy ih =>
            intro hx; exact Relation.EqvGen.symm _ _ (ih (mt (hconn_act ξ hc ω x y hxy).mp hx))
          | trans x y z hxy _ i1 i2 =>
            intro hx; exact Relation.EqvGen.trans _ _ _ (i1 hx)
              (i2 (mt (hconn_act ξ hc ω x y hxy).mpr hx))
        exact hgen u v h hu
      · intro h; exact connRel_mono_cfg G ξ (fun _ he => by cases he) h
    refine Fintype.card_congr (Equiv.ofBijective
      (fun c =>
        let v : V := (Quotient.exists_rep c.1).choose
        let hv : Quotient.mk _ v = c.1 := (Quotient.exists_rep c.1).choose_spec
        ⟨Quotient.mk (G.connSetoid ξ (fun _ => false)) v, fun w hw ha => by
          have hr : G.connRel ξ (fun _ => false) v w := Quotient.exact (hw.symm)
          have hna : ¬ active v := c.2 v hv
          exact absurd ha (mt (hconn_act ξ hc (fun _ => false) v w hr).mpr hna)⟩)
      ⟨fun a b hab => by
          let va := (Quotient.exists_rep a.1).choose; have hva := (Quotient.exists_rep a.1).choose_spec
          let vb := (Quotient.exists_rep b.1).choose; have hvb := (Quotient.exists_rep b.1).choose_spec
          have hr0 : G.connRel ξ (fun _ => false) va vb := Quotient.exact (congrArg Subtype.val hab)
          exact Subtype.ext (hva.symm.trans ((Quotient.sound ((hrel_inact va vb (a.2 va hva)).mpr hr0)).trans hvb)),
       fun b => by
          let vb := (Quotient.exists_rep b.1).choose; have hvb := (Quotient.exists_rep b.1).choose_spec
          let a : {c : Quotient (G.connSetoid ξ ω) // ∀ v, Quotient.mk _ v = c → ¬ active v} :=
            ⟨Quotient.mk _ vb, fun w hw ha => by
              have hr : G.connRel ξ ω vb w := Quotient.exact hw.symm
              have hnv : ¬ active vb := b.2 vb hvb
              exact hnv ((hconn_act ξ hc ω vb w hr).mpr ha)⟩
          refine ⟨a, Subtype.ext ?_⟩
          let va := (Quotient.exists_rep a.1).choose; have hva := (Quotient.exists_rep a.1).choose_spec
          have hr : G.connRel ξ ω va vb := Quotient.exact hva
          exact (Quotient.sound ((hrel_inact va vb (a.2 va hva)).mp hr)).trans hvb⟩)
  let c1 : ℕ := inactCount ξ₁ (fun _ => false)
  let c2 : ℕ := inactCount ξ₂ (fun _ => false)
  have hwt_ratio : ∀ ω, G.fkWeight ξ₁ t q ω * q ^ c2 = G.fkWeight ξ₂ t q ω * q ^ c1 := fun ω => by
    unfold fkWeight
    rw [hcomp_split ξ₁ ω, hcomp_split ξ₂ ω, hact_eq ω,
        hinact_const ξ₁ (fun u v r => hclosed u v (Or.inl r)) ω,
        hinact_const ξ₂ (fun u v r => hclosed u v (Or.inr r)) ω]
    rw [pow_add, pow_add]; ring
  have hZ_ratio : G.fkZ ξ₁ t q * q ^ c2 = G.fkZ ξ₂ t q * q ^ c1 := by
    unfold fkZ; rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ω _ => hwt_ratio ω
  funext ω; unfold fkProb
  have hZ1 : G.fkZ ξ₁ t q ≠ 0 := (G.fkZ_pos ξ₁ ht0 ht1 hq).ne'
  have hZ2 : G.fkZ ξ₂ t q ≠ 0 := (G.fkZ_pos ξ₂ ht0 ht1 hq).ne'
  have hq1 : q ^ c1 ≠ 0 := by positivity
  have hq2 : q ^ c2 ≠ 0 := by positivity
  rw [div_eq_div_iff hZ1 hZ2]
  have hmul : (G.fkWeight ξ₁ t q ω * G.fkZ ξ₂ t q) * (q ^ c1 * q ^ c2) =
      (G.fkWeight ξ₂ t q ω * G.fkZ ξ₁ t q) * (q ^ c1 * q ^ c2) := by
    calc (G.fkWeight ξ₁ t q ω * G.fkZ ξ₂ t q) * (q ^ c1 * q ^ c2)
        = (G.fkWeight ξ₁ t q ω * q ^ c2) * (G.fkZ ξ₂ t q * q ^ c1) := by ring
      _ = (G.fkWeight ξ₂ t q ω * q ^ c1) * (G.fkZ ξ₁ t q * q ^ c2) := by rw [hwt_ratio ω, hZ_ratio]
      _ = (G.fkWeight ξ₂ t q ω * G.fkZ ξ₁ t q) * (q ^ c1 * q ^ c2) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hq1 hq2) hmul

/-- Convenience helper: for any graph `G`, `ξ_samp` agreeing with `extPartition` on all vertices
connected to `H`, and any `ω_H`, the FK law on `cs.G_H` under `cs.ξ_samp` agrees with the
conditional FK law of `G` on `inducedEdges H` given `η` outside `H`. -/
lemma fkEventProb_quot_eq_sub {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) (H : Finset E)
    {W : Type*} [Fintype W] [DecidableEq W]
    (π : V → W) (hπ_surj : Function.Surjective π)
    (η : Config E)
    (ξ_samp : Setoid W)
    (hξ_agree : ∀ u v : V,
      (∃ e : E, e ∈ H ∧ (G.src e = u ∨ G.dst e = u)) →
      (∃ e : E, e ∈ H ∧ (G.src e = v ∨ G.dst e = v)) →
      (ξ_samp.r (π u) (π v) ↔ G.connRel ξ (fun e => if e ∈ H then false else η e) u v))
    {t q : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hq : 0 < q)
    (A : Config {e : E // e ∈ H} → Prop) :
    let G_q : FinGraph W {e : E // e ∈ H} := ⟨fun e => π (G.src e.1), fun e => π (G.dst e.1)⟩
    G_q.fkEventProb ξ_samp t q A = (subEdgeGraph G H).fkEventProb (extPartition G ξ H η) t q A := by
  classical
  intro G_q
  -- Pull `ξ_samp` back to a Setoid `ξ_pull` on `V`, apply `quotFinGraph_fkEventProb_eq` then
  -- `fkProb_eq_of_setoid_agree_on_active`.
  let ξ_pull : Setoid V := ⟨fun u v => ξ_samp.r (π u) (π v),
    ⟨fun u => ξ_samp.refl _, fun h => ξ_samp.symm h, fun h1 h2 => ξ_samp.trans h1 h2⟩⟩
  have hq_eq : G_q.fkEventProb ξ_samp t q A = (subEdgeGraph G H).fkEventProb ξ_pull t q A := by
    let eqv : Quotient (⟨fun u v => π u = π v, ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩ : Setoid V) ≃ W :=
      Equiv.ofBijective (Quotient.lift π fun _ _ h => h)
        ⟨fun a b h => by
            induction a using Quotient.ind; induction b using Quotient.ind
            exact Quotient.sound h,
         fun w => by obtain ⟨v, rfl⟩ := hπ_surj w; exact ⟨Quotient.mk _ v, rfl⟩⟩
    -- Direct bijection on components: `G_q.compCount ξ_samp ω = (subEdgeGraph G H).compCount ξ_pull ω`!
    have hcomp : ∀ ω : Config {e : E // e ∈ H},
        G_q.compCount ξ_samp ω = (subEdgeGraph G H).compCount ξ_pull ω := fun ω => by
      have hrel : ∀ u v : V, G_q.connRel ξ_samp ω (π u) (π v) ↔ (subEdgeGraph G H).connRel ξ_pull ω u v := by
        intro u v; constructor
        · intro h
          have hlift : ∀ x y : W, G_q.connRel ξ_samp ω x y →
              ∀ u v : V, π u = x → π v = y → (subEdgeGraph G H).connRel ξ_pull ω u v := by
            intro x y hxy; induction hxy with
            | rel a b hab =>
              intro u' v' hu hv
              rcases hab with hξ | ⟨e, he, hend⟩
              · exact Relation.EqvGen.rel u' v' (Or.inl (by change ξ_samp.r _ _; rw [hu, hv]; exact hξ))
              · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have h1' : ξ_pull.r u' (G.src e.1) := by
                    have : π u' = π (G.src e.1) := hu.trans h1.symm
                    change ξ_samp.r _ _; rw [this]
                  have h2' : ξ_pull.r (G.dst e.1) v' := by
                    have : π (G.dst e.1) = π v' := h2.trans hv.symm
                    change ξ_samp.r _ _; rw [this]
                  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl h1'))
                    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩))
                      (Relation.EqvGen.rel _ _ (Or.inl h2')))
                · have h1' : ξ_pull.r u' (G.dst e.1) := by
                    have : π u' = π (G.dst e.1) := hu.trans h2.symm
                    change ξ_samp.r _ _; rw [this]
                  have h2' : ξ_pull.r (G.src e.1) v' := by
                    have : π (G.src e.1) = π v' := h1.trans hv.symm
                    change ξ_samp.r _ _; rw [this]
                  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl h1'))
                    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩))
                      (Relation.EqvGen.rel _ _ (Or.inl h2')))
            | refl a =>
              intro u' v' hu hv
              exact Relation.EqvGen.rel u' v' (Or.inl (by change ξ_samp.r _ _; rw [hu.trans hv.symm]))
            | symm _ _ _ ih => intro u' v' hu hv; exact Relation.EqvGen.symm _ _ (ih v' u' hv hu)
            | trans _ b _ _ _ i1 i2 =>
              intro u' v' hu hv
              obtain ⟨wb, hwb⟩ := hπ_surj b
              exact Relation.EqvGen.trans _ _ _ (i1 u' wb hu hwb) (i2 wb v' hwb hv)
          exact hlift (π u) (π v) h u v rfl rfl
        · intro h; induction h with
          | rel a b hab =>
            rcases hab with hξ | ⟨e, he, hend⟩
            · exact Relation.EqvGen.rel _ _ (Or.inl hξ)
            · refine Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, ?_⟩)
              rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
      unfold compCount
      refine Fintype.card_congr (Equiv.ofBijective
        (Quotient.lift (s := (subEdgeGraph G H).connSetoid ξ_pull ω)
          (fun v => Quotient.mk (G_q.connSetoid ξ_samp ω) (π v))
          (fun a b hab => Quotient.sound ((hrel a b).mpr hab)))
        ⟨fun x y hxy => by
            induction x using Quotient.ind; induction y using Quotient.ind
            exact Quotient.sound ((hrel _ _).mp (Quotient.exact hxy)),
         fun y => by
            induction y using Quotient.ind with
            | _ w => obtain ⟨v, rfl⟩ := hπ_surj w; exact ⟨Quotient.mk _ v, rfl⟩⟩).symm
    have hwt : ∀ ω, G_q.fkWeight ξ_samp t q ω = (subEdgeGraph G H).fkWeight ξ_pull t q ω :=
      fun ω => by unfold fkWeight; rw [hcomp ω]
    have hZ : G_q.fkZ ξ_samp t q = (subEdgeGraph G H).fkZ ξ_pull t q :=
      Finset.sum_congr rfl fun ω _ => hwt ω
    unfold fkEventProb fkProb
    refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp [hwt ω, hZ]
  rw [hq_eq]
  -- Compare `ξ_pull` and `extPartition G ξ H η` via `fkProb_eq_of_setoid_agree_on_active`!
  -- Wait: here `ξ_pull` and `extPartition` agree on all endpoints of `H`, so if we define `active u` as
  -- "u is connected to some endpoint of H in ξ_pull ∨ extPartition", they agree on ALL of `active`!
  let isHVert (u : V) : Prop := ∃ e : E, e ∈ H ∧ (G.src e = u ∨ G.dst e = u)
  let ξ_ext := extPartition G ξ H η
  let active (u : V) : Prop := ∃ h : isHVert u, True
  -- Use the direct `Quotient` agreement lemma on the component count of `H`-active classes!
  -- Even cleaner: restrict `G_q` and `subEdgeGraph G H` to `ξ_pull` restricted to `isHVert` vs `ξ_ext` restricted to `isHVert`,
  -- since edges of `H` ONLY touch `isHVert`!
  let restSetoid (ζ : Setoid V) : Setoid V :=
    ⟨fun u v => u = v ∨ (isHVert u ∧ isHVert v ∧ ζ.r u v),
     ⟨fun _ => Or.inl rfl,
      fun h => h.elim (fun e => Or.inl e.symm) fun ⟨hu, hv, r⟩ => Or.inr ⟨hv, hu, ζ.symm r⟩,
      fun h1 h2 => by
        rcases h1 with rfl | ⟨hu, hv, r1⟩
        · exact h2
        · rcases h2 with rfl | ⟨_, hw, r2⟩
          · exact Or.inr ⟨hu, hv, r1⟩
          · exact Or.inr ⟨hu, hw, ζ.trans r1 r2⟩⟩⟩
  have hrest_prob : ∀ (ζ : Setoid V),
      (subEdgeGraph G H).fkProb ζ t q = (subEdgeGraph G H).fkProb (restSetoid ζ) t q := fun ζ => by
    -- Exact cancellation: components of `ζ` containing no vertex of `isHVert` are independent of `ω`!
    let touchesH (ζ' : Setoid V) (ω : Config {e : E // e ∈ H}) (c : Quotient ((subEdgeGraph G H).connSetoid ζ' ω)) : Prop :=
      ∃ v : V, isHVert v ∧ Quotient.mk _ v = c
    let cntIn (ζ' : Setoid V) (ω : Config {e : E // e ∈ H}) : ℕ :=
      Fintype.card {c : Quotient ((subEdgeGraph G H).connSetoid ζ' ω) // touchesH ζ' ω c}
    let cntOut (ζ' : Setoid V) (ω : Config {e : E // e ∈ H}) : ℕ :=
      Fintype.card {c : Quotient ((subEdgeGraph G H).connSetoid ζ' ω) // ¬ touchesH ζ' ω c}
    have hsplit : ∀ ζ' ω, (subEdgeGraph G H).compCount ζ' ω = cntIn ζ' ω + cntOut ζ' ω := fun ζ' ω => by
      unfold compCount; rw [← Fintype.card_sum]
      exact Fintype.card_congr
        { toFun := fun c => if h : touchesH ζ' ω c then Sum.inl ⟨c, h⟩ else Sum.inr ⟨c, h⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun c => by dsimp only; split_ifs <;> rfl
          right_inv := fun s => by cases s with | inl a => simp only [Sum.elim_inl]; exact dite_eq_left a.2 | inr b => simp only [Sum.elim_inr]; exact dite_eq_right b.2 }
    have hrel_H : ∀ ω u v, isHVert u → isHVert v →
        ((subEdgeGraph G H).connRel ζ ω u v ↔ (subEdgeGraph G H).connRel (restSetoid ζ) ω u v) := by
      intro ω u v hu hv; constructor
      · -- Any `connRel ζ` path between `u, v ∈ isHVert` can shortcut through non-`isHVert` segments using `ζ.trans`!
        intro h
        have hstep : ∀ a b, (subEdgeGraph G H).connRel ζ ω a b →
            (ζ.r a b) ∨
            (∃ x y, isHVert x ∧ isHVert y ∧ ζ.r a x ∧
              (subEdgeGraph G H).connRel (restSetoid ζ) ω x y ∧ ζ.r y b) := by
          intro a b hab; induction hab with
          | rel p r hpr =>
            rcases hpr with hζ | ⟨e, he, hend⟩
            · exact Or.inl hζ
            · have hp : isHVert p := by
                rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact ⟨e.1, e.2, Or.inl h1⟩
                · exact ⟨e.1, e.2, Or.inr h2⟩
              have hr : isHVert r := by
                rcases hend with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact ⟨e.1, e.2, Or.inr h2⟩
                · exact ⟨e.1, e.2, Or.inl h1⟩
              exact Or.inr ⟨p, r, hp, hr, ζ.refl _,
                Relation.EqvGen.rel p r (Or.inr ⟨e, he, hend⟩), ζ.refl _⟩
          | refl a => exact Or.inl (ζ.refl a)
          | symm _ _ _ ih =>
            rcases ih with hζ | ⟨x, y, hx, hy, h1, hmid, h2⟩
            · exact Or.inl (ζ.symm hζ)
            · exact Or.inr ⟨y, x, hy, hx, ζ.symm h2, Relation.EqvGen.symm _ _ hmid, ζ.symm h1⟩
          | trans _ _ _ _ _ i1 i2 =>
            rcases i1 with h1 | ⟨x1, y1, hx1, hy1, ha1, hm1, hb1⟩ <;>
            rcases i2 with h2 | ⟨x2, y2, hx2, hy2, hb2, hm2, hc2⟩
            · exact Or.inl (ζ.trans h1 h2)
            · exact Or.inr ⟨x2, y2, hx2, hy2, ζ.trans h1 hb2, hm2, hc2⟩
            · exact Or.inr ⟨x1, y1, hx1, hy1, ha1, hm1, ζ.trans hb1 h2⟩
            · exact Or.inr ⟨x1, y2, hx1, hy2, ha1,
                Relation.EqvGen.trans _ _ _ hm1
                  (Relation.EqvGen.trans _ _ _
                    (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hy1, hx2, ζ.trans hb1 hb2⟩))) hm2), hc2⟩
        rcases hstep u v h with hζ | ⟨x, y, hx, hy, hux, hmid, hyv⟩
        · exact Relation.EqvGen.rel u v (Or.inl (Or.inr ⟨hu, hv, hζ⟩))
        · exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hu, hx, hux⟩)))
            (Relation.EqvGen.trans _ _ _ hmid
              (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hy, hv, hyv⟩))))
      · intro h; clear hu hv; induction h with
        | rel a b hab =>
          rcases hab with (rfl | ⟨_, _, hζ⟩) | ⟨e, he, hend⟩
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ (Or.inl hζ)
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, hend⟩)
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    have hIn_eq : ∀ ω, cntIn ζ ω = cntIn (restSetoid ζ) ω := fun ω =>
      Fintype.card_congr (Equiv.ofBijective
        (fun c =>
          let v := c.2.choose
          ⟨Quotient.mk _ v, ⟨v, c.2.choose_spec.1, rfl⟩⟩)
        ⟨fun a b hab => by
            have ha := a.2.choose_spec; have hb := b.2.choose_spec
            have hr := (hrel_H ω _ _ ha.1 hb.1).mpr (Quotient.exact (congrArg Subtype.val hab))
            exact Subtype.ext (ha.2.symm.trans ((Quotient.sound hr).trans hb.2)),
         fun b => by
            have hb := b.2.choose_spec
            let a : {c : Quotient ((subEdgeGraph G H).connSetoid ζ ω) // touchesH ζ ω c} :=
              ⟨Quotient.mk _ b.2.choose, ⟨b.2.choose, hb.1, rfl⟩⟩
            refine ⟨a, Subtype.ext ?_⟩
            have ha := a.2.choose_spec
            exact (Quotient.sound ((hrel_H ω _ _ ha.1 hb.1).mp (Quotient.exact ha.2))).trans hb.2⟩)
    have hOut_const : ∀ (ζ' : Setoid V) ω, cntOut ζ' ω = cntOut ζ' (fun _ => false) := fun ζ' ω => by
      have hiff : ∀ u v : V, (∀ w, ζ'.r u w → ¬ isHVert w) →
          ((subEdgeGraph G H).connRel ζ' ω u v ↔ ζ'.r u v) := fun u v hno => by
        have hfwd : ∀ a b, (subEdgeGraph G H).connRel ζ' ω a b →
            ((∀ w, ζ'.r a w → ¬ isHVert w) → ζ'.r a b) ∧
            ((∀ w, ζ'.r b w → ¬ isHVert w) → ζ'.r a b) := by
          intro a b hab; induction hab with
          | rel x y hxy =>
            rcases hxy with hζ | ⟨e, _, hend⟩
            · exact ⟨fun _ => hζ, fun _ => hζ⟩
            · have hx : isHVert x := hend.elim (fun h => ⟨e.1, e.2, Or.inl h.1⟩) (fun h => ⟨e.1, e.2, Or.inr h.2⟩)
              have hy : isHVert y := hend.elim (fun h => ⟨e.1, e.2, Or.inr h.2⟩) (fun h => ⟨e.1, e.2, Or.inl h.1⟩)
              exact ⟨fun h => (h x (ζ'.refl x) hx).elim, fun h => (h y (ζ'.refl y) hy).elim⟩
          | refl _ => exact ⟨fun _ => ζ'.refl _, fun _ => ζ'.refl _⟩
          | symm _ _ _ ih => exact ⟨fun h => ζ'.symm (ih.2 h), fun h => ζ'.symm (ih.1 h)⟩
          | trans _ y _ _ _ i1 i2 =>
            exact ⟨fun h => let h1 := i1.1 h; ζ'.trans h1 (i2.1 fun w hyw => h w (ζ'.trans h1 hyw)),
                   fun h => let h2 := i2.2 h; ζ'.trans (i1.2 fun w hyw => h w (ζ'.trans (ζ'.symm h2) hyw)) h2⟩
        exact ⟨fun h => (hfwd u v h).1 hno, fun h => Relation.EqvGen.rel u v (Or.inl h)⟩
      have hiff_both : ∀ u v : V, (∀ w, ζ'.r u w → ¬ isHVert w) →
          ((subEdgeGraph G H).connRel ζ' ω u v ↔ (subEdgeGraph G H).connRel ζ' (fun _ => false) u v) :=
        fun u v hno => (hiff u v hno).trans (by
          constructor
          · intro h; exact Relation.EqvGen.rel u v (Or.inl h)
          · intro h; clear hno; induction h with
            | rel _ _ h' => rcases h' with hζ | ⟨_, hc, _⟩; exact hζ; cases hc
            | refl _ => exact ζ'.refl _
            | symm _ _ _ ih => exact ζ'.symm ih
            | trans _ _ _ _ _ i1 i2 => exact ζ'.trans i1 i2)
      refine Fintype.card_congr (Equiv.ofBijective
        (fun c =>
          let v := (Quotient.exists_rep c.1).choose; let hv := (Quotient.exists_rep c.1).choose_spec
          ⟨Quotient.mk _ v, fun ⟨w, hw, hr⟩ => by
            have hno : ∀ z, ζ'.r v z → ¬ isHVert z := fun z hrz haz =>
              let hconn : (subEdgeGraph G H).connRel ζ' ω z v := Relation.EqvGen.rel z v (Or.inl (ζ'.symm hrz))
              c.2 ⟨z, haz, (Quotient.sound hconn).trans hv⟩
            exact hno w ((hiff v w hno).mp (connRel_mono_cfg _ ζ' (fun _ he => by cases he) (Quotient.exact hr.symm))) hw⟩)
        ⟨fun a b hab => by
            let va := (Quotient.exists_rep a.1).choose; let hva := (Quotient.exists_rep a.1).choose_spec
            let vb := (Quotient.exists_rep b.1).choose; let hvb := (Quotient.exists_rep b.1).choose_spec
            exact Subtype.ext (hva.symm.trans ((Quotient.sound (connRel_mono_cfg _ ζ' (fun _ he => by cases he) (Quotient.exact (congrArg Subtype.val hab)))).trans hvb)),
         fun b => by
            let vb := (Quotient.exists_rep b.1).choose; let hvb := (Quotient.exists_rep b.1).choose_spec
            have hno : ∀ z, ζ'.r vb z → ¬ isHVert z := fun z hrz haz =>
              let hconn : (subEdgeGraph G H).connRel ζ' (fun _ => false) z vb := Relation.EqvGen.rel z vb (Or.inl (ζ'.symm hrz))
              b.2 ⟨z, haz, (Quotient.sound hconn).trans hvb⟩
            let a : {c : Quotient ((subEdgeGraph G H).connSetoid ζ' ω) // ¬ touchesH ζ' ω c} :=
              ⟨Quotient.mk _ vb, fun ⟨w, hw, hr⟩ => hno w ((hiff vb w hno).mp (Quotient.exact hr.symm)) hw⟩
            refine ⟨a, Subtype.ext ?_⟩
            let va := (Quotient.exists_rep a.1).choose; let hva := (Quotient.exists_rep a.1).choose_spec
            have hno_a : ∀ z, ζ'.r va z → ¬ isHVert z := fun z hrz haz =>
              let hconn : (subEdgeGraph G H).connRel ζ' ω z va := Relation.EqvGen.rel z va (Or.inl (ζ'.symm hrz))
              a.2 ⟨z, haz, (Quotient.sound hconn).trans hva⟩
            exact (Quotient.sound ((hiff_both va vb hno_a).mp (Quotient.exact hva))).trans hvb⟩)
    let c1 := cntOut ζ (fun _ => false); let c2 := cntOut (restSetoid ζ) (fun _ => false)
    have hwt : ∀ ω, (subEdgeGraph G H).fkWeight ζ t q ω * q ^ c2 =
        (subEdgeGraph G H).fkWeight (restSetoid ζ) t q ω * q ^ c1 := fun ω => by
      unfold fkWeight; rw [hsplit ζ ω, hsplit (restSetoid ζ) ω, hIn_eq ω, hOut_const ζ ω, hOut_const (restSetoid ζ) ω]
      rw [pow_add, pow_add]; ring
    have hZ : (subEdgeGraph G H).fkZ ζ t q * q ^ c2 = (subEdgeGraph G H).fkZ (restSetoid ζ) t q * q ^ c1 := by
      unfold fkZ; rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ => hwt ω
    funext ω; unfold fkProb
    have hZ1 := ((subEdgeGraph G H).fkZ_pos ζ ht0 ht1 hq).ne'
    have hZ2 := ((subEdgeGraph G H).fkZ_pos (restSetoid ζ) ht0 ht1 hq).ne'
    rw [div_eq_div_iff hZ1 hZ2]
    refine mul_right_cancel₀ (mul_ne_zero (by positivity : q ^ c1 ≠ 0) (by positivity : q ^ c2 ≠ 0)) ?_
    calc ((subEdgeGraph G H).fkWeight ζ t q ω * (subEdgeGraph G H).fkZ (restSetoid ζ) t q) * (q ^ c1 * q ^ c2)
        = ((subEdgeGraph G H).fkWeight ζ t q ω * q ^ c2) * ((subEdgeGraph G H).fkZ (restSetoid ζ) t q * q ^ c1) := by ring
      _ = ((subEdgeGraph G H).fkWeight (restSetoid ζ) t q ω * q ^ c1) * ((subEdgeGraph G H).fkZ ζ t q * q ^ c2) := by rw [hwt ω, hZ]
      _ = ((subEdgeGraph G H).fkWeight (restSetoid ζ) t q ω * (subEdgeGraph G H).fkZ ζ t q) * (q ^ c1 * q ^ c2) := by ring
  have hrest_eq : restSetoid ξ_pull = restSetoid ξ_ext := by
    apply Setoid.ext; intro u v
    constructor
    · rintro (rfl | ⟨hu, hv, r⟩); exact Or.inl rfl; exact Or.inr ⟨hu, hv, (hξ_agree u v hu hv).mp r⟩
    · rintro (rfl | ⟨hu, hv, r⟩); exact Or.inl rfl; exact Or.inr ⟨hu, hv, (hξ_agree u v hu hv).mpr r⟩
  have hprob : (subEdgeGraph G H).fkProb ξ_pull t q = (subEdgeGraph G H).fkProb ξ_ext t q := by
    rw [hrest_prob ξ_pull, hrest_eq, ← hrest_prob ξ_ext]
  unfold fkEventProb; rw [hprob]

/-! ### 2. Coverage probability under any sandwiched distribution -/

set_option maxHeartbeats 800000 in
/-- Under any distribution `μ` on `B_{R_ext}` dominating `φ^1_{B_{R_ext}, p₀, q}`, for any
`w` with `w + B_N ⊆ B_{R_ext}` and `r ≤ N`, the probability that fewer than `u * |B_r|` sites
in `w + B_r` have an arm to `w + ∂B_N` inside `w + B_N` is at most
`infDeficitProb d r N u p₀ q`. -/
lemma distProb_deficit_le_inf {d r N R_ext : ℕ} (hrN : r ≤ N)
    {w : Site d} (hsub : translateRegion w (Box d N) ⊆ Box d R_ext)
    {p₀ p₁ q u : ℝ} (hp₀0 : 0 < p₀) (hp₁1 : p₁ < 1) (hp01 : p₀ ≤ p₁) (hq : 1 ≤ q)
    {μ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} → ℝ}
    (hμ : isSandwiched (regionGraph (Box d R_ext)) (wiredPartition (Box d R_ext)) p₀ p₁ q μ) :
    let hsub_r : translateRegion w (Box d r) ⊆ Box d R_ext :=
      (translateBox_sub_translateBox (fun _ => by simp; omega)).trans hsub
    distProb μ (fun ω =>
      (((translateRegion w (Box d r)).filter fun a =>
        @Decidable.decide (hasArmAt w a N hsub ω) (Classical.propDecidable _) = true).card : ℝ) <
      u * ((translateRegion w (Box d r)).card : ℝ)) ≤
    infDeficitProb d r N u p₀ q := by
  classical
  intro hsub_r
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let badEv (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) : Prop :=
    (((translateRegion w (Box d r)).filter fun a =>
      @Decidable.decide (hasArmAt w a N hsub ω) (Classical.propDecidable _) = true).card : ℝ) <
    u * ((translateRegion w (Box d r)).card : ℝ)
  let goodInd (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) : ℝ :=
    if badEv ω then 0 else 1
  have hgood_inc : IsIncreasing goodInd := fun ω₁ ω₂ hle => by
    dsimp only [goodInd]
    by_cases h2 : badEv ω₂
    · have h1 : badEv ω₁ := by
        refine lt_of_le_of_lt ?_ h2
        refine Nat.cast_le.mpr (Finset.card_le_card fun a ha => ?_)
        rcases Finset.mem_filter.mp ha with ⟨har, ha_arm⟩
        refine Finset.mem_filter.mpr ⟨har, decide_eq_true ?_⟩
        exact hasArmAt_inc w a N hsub ω₁ ω₂ hle (of_decide_eq_true ha_arm)
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h2]; split_ifs <;> norm_num
  have hsw := (hμ.2.2 goodInd hgood_inc).1
  have hprob_eq : ∀ ν : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} → ℝ,
      (∑ ω, ν ω = 1) →
      distProb ν badEv = 1 - distExpect ν goodInd := fun ν hsum => by
    unfold distProb distExpect goodInd
    have hpt : ∀ ω, (if @Decidable.decide (badEv ω) (Classical.propDecidable _) = true then ν ω else 0) =
        ν ω - ν ω * (if badEv ω then 0 else 1) := fun ω => by
      by_cases h : badEv ω <;> simp [h]
    simp_rw [hpt, Finset.sum_sub_distrib, hsum]
  have hstep1 : distProb μ badEv ≤
      (regionGraph (Box d R_ext)).fkEventProb (wiredPartition (Box d R_ext)) p₀ q badEv := by
    have h1 := hprob_eq μ hμ.2.1
    have h2 := hprob_eq ((regionGraph (Box d R_ext)).fkProb (wiredPartition (Box d R_ext)) p₀ q)
      ((regionGraph (Box d R_ext)).sum_fkProb_eq_one _ hp₀0.le (hp01.trans hp₁1.le) hq0)
    have hfe : (regionGraph (Box d R_ext)).fkEventProb (wiredPartition (Box d R_ext)) p₀ q badEv =
        distProb ((regionGraph (Box d R_ext)).fkProb (wiredPartition (Box d R_ext)) p₀ q) badEv := by
      unfold fkEventProb distProb
      refine Finset.sum_congr rfl fun ω _ => by by_cases h : badEv ω <;> simp [h]
    rw [hfe, h1, h2]
    exact sub_le_sub_left hsw 1
  -- Wired domination: enlarge `B_{R_ext}` into `w + B_M` (`M := 2 * R_ext`) so `φ^1_{w+B_M} ≤_{st} φ^1_{B_{R_ext}}`,
  -- pushing the decreasing event `badEv` UP to `w + B_M`, then translate to `B_M` and apply `fkEventProb_deficit_le_inf`!
  by_cases hd0 : d = 0
  · subst hd0
    have hcard0 : ∀ (ω : Config {e : LatticeEdge 0 // e ∈ inducedEdges (Box 0 R_ext)}),
        ((translateRegion w (Box 0 r)).filter fun a =>
          @Decidable.decide (hasArmAt w a N hsub ω) (Classical.propDecidable _) = true).card = 0 := fun ω =>
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ h => by
        obtain ⟨_, y, hyb, _⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h
        rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hyb
        exact Fin.elim0 (mem_innerBoundary_Box_iff.mp hyb).2.choose)
    have hcnt0 : ∀ (ω : Config {e : LatticeEdge 0 // e ∈ inducedEdges (Box 0 N)}),
        armCountInBox hrN (resBoxCfg le_rfl ω) = 0 := fun ω =>
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, hyb, _⟩ =>
        Fin.elim0 (mem_innerBoundary_Box_iff.mp hyb).2.choose)
    have hconst : (regionGraph (Box 0 R_ext)).fkEventProb (wiredPartition (Box 0 R_ext)) p₀ q badEv =
        (regionGraph (Box 0 N)).fkEventProb (wiredPartition (Box 0 N)) p₀ q (deficitEvent hrN le_rfl u) := by
      have h1 := (regionGraph (Box 0 R_ext)).sum_fkProb_eq_one (wiredPartition (Box 0 R_ext)) hp₀0.le (hp01.trans hp₁1.le) hq0
      have h2 := (regionGraph (Box 0 N)).sum_fkProb_eq_one (wiredPartition (Box 0 N)) hp₀0.le (hp01.trans hp₁1.le) hq0
      by_cases hu0 : (0 : ℝ) < u * ((Box 0 r).card : ℝ)
      · have hL : (regionGraph (Box 0 R_ext)).fkEventProb (wiredPartition (Box 0 R_ext)) p₀ q badEv = 1 := by
          unfold fkEventProb; rw [← h1]; refine Finset.sum_congr rfl fun ω _ => ?_
          rw [if_pos (by dsimp only [badEv]; rw [hcard0 ω, card_translateRegion_eq]; simpa using hu0)]
        have hR : (regionGraph (Box 0 N)).fkEventProb (wiredPartition (Box 0 N)) p₀ q (deficitEvent hrN le_rfl u) = 1 := by
          unfold fkEventProb; rw [← h2]; refine Finset.sum_congr rfl fun ω _ => ?_
          rw [if_pos (by dsimp only [deficitEvent]; rw [hcnt0 ω]; simpa using hu0)]
        rw [hL, hR]
      · have hL : (regionGraph (Box 0 R_ext)).fkEventProb (wiredPartition (Box 0 R_ext)) p₀ q badEv = 0 := by
          unfold fkEventProb; refine Finset.sum_eq_zero fun ω _ => ?_
          rw [if_neg (fun h => hu0 (by dsimp only [badEv] at h; rw [hcard0 ω, card_translateRegion_eq] at h; simpa using h))]
        have hR : (regionGraph (Box 0 N)).fkEventProb (wiredPartition (Box 0 N)) p₀ q (deficitEvent hrN le_rfl u) = 0 := by
          unfold fkEventProb; refine Finset.sum_eq_zero fun ω _ => ?_
          rw [if_neg (fun h => hu0 (by dsimp only [deficitEvent] at h; rw [hcnt0 ω] at h; simpa using h))]
        rw [hL, hR]
    exact hstep1.trans (hconst.trans_le (fkEventProb_deficit_le_inf hrN le_rfl hp₀0.le (hp01.trans hp₁1.le) hq0))
  let M : ℕ := 2 * R_ext
  have hw_in_R : w ∈ Box d R_ext := hsub (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d N))
  have hNM : N ≤ M := by
    let j0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
    have hm_pos : Function.update w j0 (w j0 + (N : ℤ)) ∈ translateRegion w (Box d N) :=
      mem_translateRegion_iff.mpr (by
        rw [mem_Box_iff]; intro i; rw [Pi.sub_apply]
        by_cases hi : i = j0
        · rw [hi, Function.update_self]; simp
        · rw [Function.update_of_ne hi]; simp)
    have hm_neg : Function.update w j0 (w j0 - (N : ℤ)) ∈ translateRegion w (Box d N) :=
      mem_translateRegion_iff.mpr (by
        rw [mem_Box_iff]; intro i; rw [Pi.sub_apply]
        by_cases hi : i = j0
        · rw [hi, Function.update_self]; simp
        · rw [Function.update_of_ne hi]; simp)
    have h1 := mem_Box_iff.mp (hsub hm_pos) j0
    have h2 := mem_Box_iff.mp (hsub hm_neg) j0
    rw [Function.update_self] at h1 h2
    dsimp only [M]; omega
  have hsub_M : Box d R_ext ⊆ translateRegion w (Box d M) := fun x hx => by
    rw [mem_translateRegion_iff, mem_Box_iff]; intro j
    have h1 := mem_Box_iff.mp hx j; have h2 := mem_Box_iff.mp hw_in_R j
    simp only [Pi.sub_apply]; dsimp only [M]; constructor <;> omega
  have hdom := region_le_wired_expect hsub_M (wiredPartition (translateRegion w (Box d M)))
    (fun a b hab => by
      rcases hab with rfl | ⟨ha, hb⟩
      · exact Or.inl rfl
      · have hbd : ∀ z ∈ Box d R_ext, z ∈ innerBoundary (translateRegion w (Box d M)) →
            z ∈ innerBoundary (Box d R_ext) := fun z hz hzb => by
          rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hzb
          obtain ⟨_, j, hj | hj⟩ := hzb
          · have h1 := mem_Box_iff.mp hw_in_R j; have h2 := mem_Box_iff.mp hz j
            simp only [Pi.sub_apply] at hj; dsimp only [M] at hj
            exact mem_innerBoundary_Box_iff.mpr ⟨hz, j, Or.inl (by omega)⟩
          · have h1 := mem_Box_iff.mp hw_in_R j; have h2 := mem_Box_iff.mp hz j
            simp only [Pi.sub_apply] at hj; dsimp only [M] at hj
            exact mem_innerBoundary_Box_iff.mpr ⟨hz, j, Or.inr (by omega)⟩
        by_cases ha' : a.1 ∈ Box d R_ext <;> by_cases hb' : b.1 ∈ Box d R_ext
        · exact Or.inr (Or.inr (Or.inl ⟨hbd a.1 ha' ha, hbd b.1 hb' hb⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbd a.1 ha' ha, hb'⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha', hbd b.1 hb' hb⟩)))
        · exact Or.inr (Or.inl ⟨ha', hb'⟩))
    hp₀0 (lt_of_le_of_lt hp01 hp₁1) hq goodInd hgood_inc
  let badM (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (translateRegion w (Box d M))}) : Prop :=
    badEv (resRegionCfg hsub_M ω)
  have hstep2 : (regionGraph (Box d R_ext)).fkEventProb (wiredPartition (Box d R_ext)) p₀ q badEv ≤
      (regionGraph (translateRegion w (Box d M))).fkEventProb (wiredPartition (translateRegion w (Box d M))) p₀ q badM := by
    have h1 := (regionGraph (Box d R_ext)).sum_fkProb_eq_one (wiredPartition (Box d R_ext)) hp₀0.le (hp01.trans hp₁1.le) hq0
    have h2 := (regionGraph (translateRegion w (Box d M))).sum_fkProb_eq_one (wiredPartition (translateRegion w (Box d M))) hp₀0.le (hp01.trans hp₁1.le) hq0
    have hL : (regionGraph (Box d R_ext)).fkEventProb (wiredPartition (Box d R_ext)) p₀ q badEv =
        1 - (regionGraph (Box d R_ext)).fkExpect (wiredPartition (Box d R_ext)) p₀ q goodInd := by
      unfold fkEventProb fkExpect goodInd
      have hpt : ∀ ω, @ite ℝ (badEv ω) (Classical.propDecidable _)
            ((regionGraph (Box d R_ext)).fkProb (wiredPartition (Box d R_ext)) p₀ q ω) 0 =
          (regionGraph (Box d R_ext)).fkProb (wiredPartition (Box d R_ext)) p₀ q ω -
          (regionGraph (Box d R_ext)).fkProb (wiredPartition (Box d R_ext)) p₀ q ω * (if badEv ω then 0 else 1) :=
        fun ω => by by_cases h : badEv ω <;> simp [h]
      simp_rw [hpt, Finset.sum_sub_distrib, h1]
    have hR : (regionGraph (translateRegion w (Box d M))).fkEventProb (wiredPartition (translateRegion w (Box d M))) p₀ q badM =
        1 - (regionGraph (translateRegion w (Box d M))).fkExpect (wiredPartition (translateRegion w (Box d M))) p₀ q (fun ω => goodInd (resRegionCfg hsub_M ω)) := by
      unfold fkEventProb fkExpect goodInd badM
      have hpt : ∀ ω, @ite ℝ (badEv (resRegionCfg hsub_M ω)) (Classical.propDecidable _)
            ((regionGraph (translateRegion w (Box d M))).fkProb (wiredPartition (translateRegion w (Box d M))) p₀ q ω) 0 =
          (regionGraph (translateRegion w (Box d M))).fkProb (wiredPartition (translateRegion w (Box d M))) p₀ q ω -
          (regionGraph (translateRegion w (Box d M))).fkProb (wiredPartition (translateRegion w (Box d M))) p₀ q ω * (if badEv (resRegionCfg hsub_M ω) then 0 else 1) :=
        fun ω => by by_cases h : badEv (resRegionCfg hsub_M ω) <;> simp [h]
      simp_rw [hpt, Finset.sum_sub_distrib, h2]
    rw [hL, hR]
    exact sub_le_sub_left hdom 1
  -- Translate `w + B_M` back to `B_M` and apply `fkEventProb_deficit_le_inf`!
  let iso := regionTranslateIso w (Box d M) true
  let isoF := regionTranslateIso w (Box d N) false
  have htr : (regionGraph (translateRegion w (Box d M))).fkEventProb (wiredPartition (translateRegion w (Box d M))) p₀ q badM =
      (regionGraph (Box d M)).fkEventProb (wiredPartition (Box d M)) p₀ q (deficitEvent hrN hNM u) := by
    have heq := iso.fkEventProb_eq p₀ q badM
    simp only [iso, ↓reduceIte] at heq
    rw [heq]; unfold fkEventProb
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : badM (iso.pushCfg ω) ↔ deficitEvent hrN hNM u ω := by
      dsimp only [badM, badEv, deficitEvent]; rw [card_translateRegion_eq]
      have hpush_eq : isoF.pushCfg (resBoxCfg hNM ω) = resRegionCfg hsub (resRegionCfg hsub_M (iso.pushCfg ω)) := by
        funext e; simp only [FinGraphIso.pushCfg, resBoxCfg, resRegionCfg]; rfl
      have hcard_eq : ((translateRegion w (Box d r)).filter fun a =>
            @Decidable.decide (hasArmAt w a N hsub (resRegionCfg hsub_M (iso.pushCfg ω)))
              (Classical.propDecidable _) = true).card =
          armCountInBox hrN (resBoxCfg hNM ω) := by
        unfold armCountInBox
        refine Finset.card_bij (fun a ha => ⟨a - w, mem_translateRegion_iff.mp (Finset.mem_filter.mp ha).1⟩) ?_ ?_ ?_
        · intro a ha
          have ha_f := (Finset.mem_filter (s := translateRegion w (Box d r))).mp ha
          obtain ⟨haN, y, hyb, hcr⟩ := @of_decide_eq_true _ (Classical.propDecidable _) ha_f.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ⟨isoF.vertEquiv.symm y, ?_, ?_⟩⟩
          · rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hyb
            simpa [isoF, regionTranslateIso] using hyb
          · have hsrc : isoF.vertEquiv ⟨a - w, mem_translateRegion_iff.mp haN⟩ = ⟨a, haN⟩ :=
              Subtype.ext (by change w + (a - w) = a; abel)
            have hdst : isoF.vertEquiv (isoF.vertEquiv.symm y) = y := isoF.vertEquiv.apply_symm_apply y
            have hcF := (isoF.connRel_iff (resBoxCfg hNM ω) ⟨a - w, mem_translateRegion_iff.mp haN⟩ (isoF.vertEquiv.symm y)).mpr
            simp only [isoF, Bool.false_eq_true, ↓reduceIte] at hcF
            refine hcF ?_
            rw [hpush_eq, hsrc, hdst]; exact hcr
        · intro a _ b _ h; have := congrArg Subtype.val h; exact sub_left_inj.mp this
        · intro a ha
          rcases Finset.mem_filter.mp ha with ⟨_, y, hyb, hcr⟩
          have hsrc : isoF.vertEquiv ⟨a.1, Box_subset_Box_lat hrN a.2⟩ =
              ⟨w + a.1, mem_translateRegion_iff.mpr (by simpa using Box_subset_Box_lat hrN a.2)⟩ := rfl
          have hcF := (isoF.connRel_iff (resBoxCfg hNM ω) ⟨a.1, Box_subset_Box_lat hrN a.2⟩ y).mp
          simp only [isoF, Bool.false_eq_true, ↓reduceIte] at hcF
          have hdec : @Decidable.decide (hasArmAt w (w + a.1) N hsub (resRegionCfg hsub_M (iso.pushCfg ω)))
              (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _)
              ⟨mem_translateRegion_iff.mpr (by simpa using Box_subset_Box_lat hrN a.2),
               isoF.vertEquiv y,
               by rw [innerBoundary_translateRegion, mem_translateRegion_iff]; simpa [isoF, regionTranslateIso] using hyb,
               by rw [← hpush_eq, ← hsrc]; exact hcF hcr⟩
          refine ⟨w + a.1, Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by simpa using a.2), hdec⟩,
            Subtype.ext (by dsimp only; abel)⟩
      rw [hcard_eq]
    by_cases h : badM (iso.pushCfg ω)
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  exact hstep1.trans (hstep2.trans (htr.trans_le (fkEventProb_deficit_le_inf hrN hNM hp₀0.le (hp01.trans hp₁1.le) hq0)))

/-! ### 3. Side-third mark classes & parent class observable -/

/-- A crossing vertex class of `[a₀, b₁]` (left third) or `[b₂, a₁]` (right third), represented
as a nonempty `Finset {x : Site d // x ∈ Box d a₁}`. -/
noncomputable def sideLeftClasses {d a₀ b₁ a₁ : ℕ} (h01 : a₀ ≤ b₁) (h13 : b₁ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) :
    Finset (Finset {x : Site d // x ∈ Box d a₁}) :=
  let ωL : Config {e : LatticeEdge d // e ∈ annEdges d a₀ b₁} :=
    fun e => ω ⟨e.1, annEdges_mono le_rfl h13 e.2⟩
  let inner : Finset {x : Site d // x ∈ Box d b₁} :=
    (innerBoundary (Box d a₀)).attach.image fun x =>
      ⟨x.1, Box_subset_Box_lat h01 (by have hx := x.2; unfold innerBoundary at hx; exact (Finset.mem_filter.mp hx).1)⟩
  let hitsOuter (x : {x : Site d // x ∈ Box d b₁}) : Prop :=
    ∃ y : {w : Site d // w ∈ Box d b₁}, y.1 ∈ innerBoundary (Box d b₁) ∧
      (annGraph d a₀ b₁).connRel freePartition ωL x y
  let cls (x : {x : Site d // x ∈ Box d b₁}) : Finset {w : Site d // w ∈ Box d a₁} :=
    (@Finset.filter _ (fun w : {w : Site d // w ∈ Box d b₁} =>
      (annGraph d a₀ b₁).connRel freePartition ωL x w) (fun _ => Classical.propDecidable _) Finset.univ).image fun w =>
        ⟨w.1, Box_subset_Box_lat h13 w.2⟩
  (@Finset.filter _ hitsOuter (fun _ => Classical.propDecidable _) inner).image cls

noncomputable def sideRightClasses {d a₀ b₂ a₁ : ℕ} (h02 : a₀ ≤ b₂) (h23 : b₂ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) :
    Finset (Finset {x : Site d // x ∈ Box d a₁}) :=
  let ωR : Config {e : LatticeEdge d // e ∈ annEdges d b₂ a₁} :=
    fun e => ω ⟨e.1, annEdges_mono h02 le_rfl e.2⟩
  let inner : Finset {x : Site d // x ∈ Box d a₁} :=
    (innerBoundary (Box d b₂)).attach.image fun x =>
      ⟨x.1, Box_subset_Box_lat h23 (by have hx := x.2; unfold innerBoundary at hx; exact (Finset.mem_filter.mp hx).1)⟩
  let hitsOuter (x : {x : Site d // x ∈ Box d a₁}) : Prop :=
    ∃ y : {w : Site d // w ∈ Box d a₁}, y.1 ∈ innerBoundary (Box d a₁) ∧
      (annGraph d b₂ a₁).connRel freePartition ωR x y
  let cls (x : {x : Site d // x ∈ Box d a₁}) : Finset {w : Site d // w ∈ Box d a₁} :=
    @Finset.filter _ (fun w : {w : Site d // w ∈ Box d a₁} =>
      (annGraph d b₂ a₁).connRel freePartition ωR x w) (fun _ => Classical.propDecidable _) Finset.univ
  (@Finset.filter _ hitsOuter (fun _ => Classical.propDecidable _) inner).image cls

set_option maxHeartbeats 800000 in
lemma sideLeftClasses_card_eq {d a₀ b₁ a₁ : ℕ} (h01 : a₀ ≤ b₁) (h13 : b₁ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) :
    (sideLeftClasses h01 h13 ω).card =
    crossCount h01 (fun e => ω ⟨e.1, annEdges_mono le_rfl h13 e.2⟩) := by
  classical
  let ωL : Config {e : LatticeEdge d // e ∈ annEdges d a₀ b₁} :=
    fun e => ω ⟨e.1, annEdges_mono le_rfl h13 e.2⟩
  let emb (S : Finset {w : Site d // w ∈ Box d b₁}) : Finset {w : Site d // w ∈ Box d a₁} :=
    S.image fun w => ⟨w.1, Box_subset_Box_lat h13 w.2⟩
  have hemb_inj : Function.Injective emb := fun S₁ S₂ h => by
    ext w; have := Finset.ext_iff.mp h ⟨w.1, Box_subset_Box_lat h13 w.2⟩
    simpa [emb] using this
  let inner : Finset {x : Site d // x ∈ Box d b₁} :=
    (innerBoundary (Box d a₀)).attach.image fun x =>
      ⟨x.1, Box_subset_Box_lat h01 (by have hx := x.2; unfold innerBoundary at hx; exact (Finset.mem_filter.mp hx).1)⟩
  let hitsOuter (x : {x : Site d // x ∈ Box d b₁}) : Prop :=
    ∃ y : {w : Site d // w ∈ Box d b₁}, y.1 ∈ innerBoundary (Box d b₁) ∧
      (annGraph d a₀ b₁).connRel freePartition ωL x y
  let cls (x : {x : Site d // x ∈ Box d b₁}) : Finset {w : Site d // w ∈ Box d b₁} :=
    Finset.univ.filter fun w => (annGraph d a₀ b₁).connRel freePartition ωL x w
  have hL : sideLeftClasses h01 h13 ω = ((inner.filter hitsOuter).image cls).image emb := by
    rw [Finset.image_image]
    unfold sideLeftClasses; dsimp only
    ext S
    constructor
    · intro hS
      rcases Finset.mem_image.mp hS with ⟨x, hx, rfl⟩
      rcases (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hx with ⟨hxi, hhit⟩
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxi, hhit⟩, ?_⟩
      ext w; simp only [emb, cls, ωL, Function.comp_apply, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
    · intro hS
      rcases Finset.mem_image.mp hS with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxi, hhit⟩
      refine Finset.mem_image.mpr ⟨x, (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hxi, hhit⟩, ?_⟩
      ext w; simp only [emb, cls, ωL, Function.comp_apply, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
  have hR : crossCount h01 ωL = ((inner.filter hitsOuter).image cls).card := by
    unfold crossCount; refine congrArg Finset.card ?_
    ext S; simp only [inner, hitsOuter, cls, Finset.mem_image, Finset.mem_filter, true_and]
  rw [hL, Finset.card_image_of_injective _ hemb_inj, hR]

lemma sideRightClasses_card_eq {d a₀ b₂ a₁ : ℕ} (h02 : a₀ ≤ b₂) (h23 : b₂ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) :
    (sideRightClasses h02 h23 ω).card =
    crossCount h23 (fun e => ω ⟨e.1, annEdges_mono h02 le_rfl e.2⟩) := by
  classical
  unfold sideRightClasses crossCount
  congr 1

/-- `sideLeftClasses` depends only on edges outside `annEdges d b₁ b₂`. -/
lemma sideLeftClasses_ext {d a₀ b₁ b₂ a₁ : ℕ} (h01 : a₀ ≤ b₁) (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ a₁)
    {ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}}
    (hagree : ∀ e : {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}, e.1 ∉ annEdges d b₁ b₂ → ω₁ e = ω₂ e) :
    sideLeftClasses h01 (h12.trans h23) ω₁ = sideLeftClasses h01 (h12.trans h23) ω₂ := by
  have heq : (fun e : {e : LatticeEdge d // e ∈ annEdges d a₀ b₁} => ω₁ ⟨e.1, annEdges_mono le_rfl (h12.trans h23) e.2⟩) =
      (fun e => ω₂ ⟨e.1, annEdges_mono le_rfl (h12.trans h23) e.2⟩) := by
    funext e
    exact hagree ⟨e.1, annEdges_mono le_rfl (h12.trans h23) e.2⟩
      (Finset.disjoint_left.mp (annEdges_disjoint_of_le (a₀ := a₀) (a₁ := a₁) h12).1 e.2)
  let F : Config {e : LatticeEdge d // e ∈ annEdges d a₀ b₁} → Finset (Finset {x : Site d // x ∈ Box d a₁}) :=
    fun ωL =>
      let inner : Finset {x : Site d // x ∈ Box d b₁} :=
        (innerBoundary (Box d a₀)).attach.image fun x =>
          ⟨x.1, Box_subset_Box_lat h01 (by have hx := x.2; unfold innerBoundary at hx; exact (Finset.mem_filter.mp hx).1)⟩
      let hitsOuter (x : {x : Site d // x ∈ Box d b₁}) : Prop :=
        ∃ y : {w : Site d // w ∈ Box d b₁}, y.1 ∈ innerBoundary (Box d b₁) ∧
          (annGraph d a₀ b₁).connRel freePartition ωL x y
      let cls (x : {x : Site d // x ∈ Box d b₁}) : Finset {w : Site d // w ∈ Box d a₁} :=
        (@Finset.filter _ (fun w : {w : Site d // w ∈ Box d b₁} =>
          (annGraph d a₀ b₁).connRel freePartition ωL x w) (fun _ => Classical.propDecidable _) Finset.univ).image fun w =>
            ⟨w.1, Box_subset_Box_lat (h12.trans h23) w.2⟩
      (@Finset.filter _ hitsOuter (fun _ => Classical.propDecidable _) inner).image cls
  exact congrArg F heq

/-- `sideRightClasses` depends only on edges outside `annEdges d b₁ b₂`. -/
lemma sideRightClasses_ext {d a₀ b₁ b₂ a₁ : ℕ} (h01 : a₀ ≤ b₁) (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ a₁)
    {ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}}
    (hagree : ∀ e : {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}, e.1 ∉ annEdges d b₁ b₂ → ω₁ e = ω₂ e) :
    sideRightClasses (h01.trans h12) h23 ω₁ = sideRightClasses (h01.trans h12) h23 ω₂ := by
  have heq : (fun e : {e : LatticeEdge d // e ∈ annEdges d b₂ a₁} => ω₁ ⟨e.1, annEdges_mono (h01.trans h12) le_rfl e.2⟩) =
      (fun e => ω₂ ⟨e.1, annEdges_mono (h01.trans h12) le_rfl e.2⟩) := by
    funext e
    exact hagree ⟨e.1, annEdges_mono (h01.trans h12) le_rfl e.2⟩
      (Finset.disjoint_right.mp (annEdges_disjoint_of_le (a₀ := a₀) (a₁ := a₁) h12).2.1 e.2)
  let F : Config {e : LatticeEdge d // e ∈ annEdges d b₂ a₁} → Finset (Finset {x : Site d // x ∈ Box d a₁}) :=
    fun ωR =>
      let inner : Finset {x : Site d // x ∈ Box d a₁} :=
        (innerBoundary (Box d b₂)).attach.image fun x =>
          ⟨x.1, Box_subset_Box_lat h23 (by have hx := x.2; unfold innerBoundary at hx; exact (Finset.mem_filter.mp hx).1)⟩
      let hitsOuter (x : {x : Site d // x ∈ Box d a₁}) : Prop :=
        ∃ y : {w : Site d // w ∈ Box d a₁}, y.1 ∈ innerBoundary (Box d a₁) ∧
          (annGraph d b₂ a₁).connRel freePartition ωR x y
      let cls (x : {x : Site d // x ∈ Box d a₁}) : Finset {w : Site d // w ∈ Box d a₁} :=
        @Finset.filter _ (fun w : {w : Site d // w ∈ Box d a₁} =>
          (annGraph d b₂ a₁).connRel freePartition ωR x w) (fun _ => Classical.propDecidable _) Finset.univ
      (@Finset.filter _ hitsOuter (fun _ => Classical.propDecidable _) inner).image cls
  exact congrArg F heq

/-- The finite set of all side-third marks (disjoint sum of left and right crossing classes). -/
noncomputable def sideMarks {d a₀ b₁ b₂ a₁ : ℕ} (h01 : a₀ ≤ b₁) (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) :
    Finset (Finset {x : Site d // x ∈ Box d a₁} ⊕ Finset {x : Site d // x ∈ Box d a₁}) :=
  (sideLeftClasses h01 (h12.trans h23) ω).image Sum.inl ∪
  (sideRightClasses (h01.trans h12) h23 ω).image Sum.inr

lemma sideMarks_card {d a₀ b₁ b₂ a₁ : ℕ} (h01 : a₀ ≤ b₁) (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) :
    (sideMarks h01 h12 h23 ω).card =
    crossCount h01 (fun e => ω ⟨e.1, annEdges_mono le_rfl (h12.trans h23) e.2⟩) +
    crossCount h23 (fun e => ω ⟨e.1, annEdges_mono (h01.trans h12) le_rfl e.2⟩) := by
  unfold sideMarks
  have hdisj : Disjoint ((sideLeftClasses h01 (h12.trans h23) ω).image Sum.inl)
      ((sideRightClasses (h01.trans h12) h23 ω).image Sum.inr) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hc⟩
      cases hc
  rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      sideLeftClasses_card_eq, sideRightClasses_card_eq]

/-- Extract the underlying vertex set of a mark. -/
def markVerts {α : Type*} : α ⊕ α → α := Sum.elim id id

/-- Physical class of a mark `m` inside `annGraph d a₀ a₁`: all marks connected to `m` by an
open path in `annGraph d a₀ a₁`. -/
noncomputable def parentMarkClass {d a₀ b₁ b₂ a₁ : ℕ} (h01 : a₀ ≤ b₁) (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁})
    (m : Finset {x : Site d // x ∈ Box d a₁} ⊕ Finset {x : Site d // x ∈ Box d a₁}) :
    Finset (Finset {x : Site d // x ∈ Box d a₁} ⊕ Finset {x : Site d // x ∈ Box d a₁}) :=
  @Finset.filter _ (fun m' =>
    ∃ u ∈ markVerts m, ∃ v ∈ markVerts m', (annGraph d a₀ a₁).connRel freePartition ω u v)
    (fun _ => Classical.propDecidable _) (sideMarks h01 h12 h23 ω)

open Classical in
/-- Observable `f(ω) = -#{distinct parent classes containing marks}`. -/
noncomputable def parentMarkF {d a₀ b₁ b₂ a₁ : ℕ} (h01 : a₀ ≤ b₁) (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) : ℝ :=
  -((((sideMarks h01 h12 h23 ω).image (parentMarkClass h01 h12 h23 ω)).card : ℕ) : ℝ)

open Classical in
lemma parentMarkF_nonpos {d a₀ b₁ b₂ a₁ : ℕ} (h01 : a₀ ≤ b₁) (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) :
    parentMarkF h01 h12 h23 ω ≤ 0 := by
  unfold parentMarkF; linarith [Nat.cast_nonneg (α := ℝ) ((sideMarks h01 h12 h23 ω).image (parentMarkClass h01 h12 h23 ω)).card]

open Classical in
lemma parentMarkF_ge_neg_m0 {d a₀ b₁ b₂ a₁ : ℕ} (h01 : a₀ ≤ b₁) (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) :
    -((sideMarks h01 h12 h23 ω).card : ℝ) ≤ parentMarkF h01 h12 h23 ω := by
  unfold parentMarkF
  have hle : ((sideMarks h01 h12 h23 ω).image (parentMarkClass h01 h12 h23 ω)).card ≤
      (sideMarks h01 h12 h23 ω).card := Finset.card_image_le
  linarith [Nat.cast_le (α := ℝ).mpr hle]

/-- For any two configurations agreeing outside `annEdges d b₁ b₂` with `ω₁ ≤ ω₂`,
`parentMarkF ω₁ ≤ parentMarkF ω₂`. -/
lemma parentMarkF_mono_mid {d a₀ b₁ b₂ a₁ : ℕ} (h01 : a₀ ≤ b₁) (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ a₁)
    {ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}}
    (hext : ∀ e : {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}, e.1 ∉ annEdges d b₁ b₂ → ω₁ e = ω₂ e)
    (hle : ω₁ ≤ ω₂) :
    parentMarkF h01 h12 h23 ω₁ ≤ parentMarkF h01 h12 h23 ω₂ := by
  classical
  have hms : sideMarks h01 h12 h23 ω₂ = sideMarks h01 h12 h23 ω₁ := by
    unfold sideMarks
    rw [sideLeftClasses_ext h01 h12 h23 hext, sideRightClasses_ext h01 h12 h23 hext]
  have hmarks_conn : ∀ m ∈ sideMarks h01 h12 h23 ω₁,
      ∀ u ∈ markVerts m, ∀ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ω₁ u v := by
    intro m hm u hu v hv
    unfold sideMarks at hm; rcases Finset.mem_union.mp hm with hl | hr
    · rcases Finset.mem_image.mp hl with ⟨C, hC, rfl⟩
      rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
      have h1 := (Finset.mem_filter.mp hu').2; have h2 := (Finset.mem_filter.mp hv').2
      have hcr : (annGraph d a₀ b₁).connRel freePartition (fun e => ω₁ ⟨e.1, annEdges_mono le_rfl (h12.trans h23) e.2⟩) u' v' :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) h2
      have hcr := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Finset.mem_filter.mp hu').2) (Finset.mem_filter.mp hv').2
      have hliftL : ∀ (a b : {w : Site d // w ∈ Box d b₁}),
          (annGraph d a₀ b₁).connRel freePartition (fun e => ω₁ ⟨e.1, annEdges_mono le_rfl (h12.trans h23) e.2⟩) a b →
          (annGraph d a₀ a₁).connRel freePartition ω₁ ⟨a.1, Box_subset_Box_lat (h12.trans h23) a.2⟩ ⟨b.1, Box_subset_Box_lat (h12.trans h23) b.2⟩ := by
        intro a b hab; induction hab with
        | rel p r hpr =>
          rcases hpr with rfl | ⟨e, he, hend⟩
          · exact Relation.EqvGen.refl _
          · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, annEdges_mono le_rfl (h12.trans h23) e.2⟩, he, ?_⟩)
            rcases hend with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inl ⟨Subtype.ext (by exact congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h1'),
                Subtype.ext (by exact congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h2')⟩
            · exact Or.inr ⟨Subtype.ext (by exact congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h1'),
                Subtype.ext (by exact congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h2')⟩
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
      exact hliftL u' v' hcr
    · rcases Finset.mem_image.mp hr with ⟨C, hC, rfl⟩
      rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
      have h1 := (Finset.mem_filter.mp hu).2; have h2 := (Finset.mem_filter.mp hv).2
      have hcr : (annGraph d b₂ a₁).connRel freePartition (fun e => ω₁ ⟨e.1, annEdges_mono (h01.trans h12) le_rfl e.2⟩) u v :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) h2
      have hliftR : ∀ (a b : {w : Site d // w ∈ Box d a₁}),
          (annGraph d b₂ a₁).connRel freePartition (fun e => ω₁ ⟨e.1, annEdges_mono (h01.trans h12) le_rfl e.2⟩) a b →
          (annGraph d a₀ a₁).connRel freePartition ω₁ a b := by
        intro a b hab; induction hab with
        | rel p r hpr =>
          rcases hpr with rfl | ⟨e, he, hend⟩
          · exact Relation.EqvGen.refl _
          · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, annEdges_mono (h01.trans h12) le_rfl e.2⟩, he, hend⟩)
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
      exact hliftR u v hcr
  have hcard : ((sideMarks h01 h12 h23 ω₂).image (parentMarkClass h01 h12 h23 ω₂)).card ≤
      ((sideMarks h01 h12 h23 ω₁).image (parentMarkClass h01 h12 h23 ω₁)).card := by
    rw [hms]
    let f_map (S : Finset _) : Finset _ :=
      if h : ∃ m ∈ S, True then parentMarkClass h01 h12 h23 ω₂ h.choose else ∅
    have hsub : (sideMarks h01 h12 h23 ω₁).image (parentMarkClass h01 h12 h23 ω₂) ⊆
        ((sideMarks h01 h12 h23 ω₁).image (parentMarkClass h01 h12 h23 ω₁)).image f_map := by
      intro P hP; rcases Finset.mem_image.mp hP with ⟨m, hm, rfl⟩
      refine Finset.mem_image.mpr ⟨parentMarkClass h01 h12 h23 ω₁ m, Finset.mem_image_of_mem _ hm, ?_⟩
      have hm_ne : ∃ m' ∈ parentMarkClass h01 h12 h23 ω₁ m, True := by
        have hself : m ∈ parentMarkClass h01 h12 h23 ω₁ m := by
          simp only [parentMarkClass, Finset.mem_filter]; refine ⟨hm, ?_⟩
          have hv_ne : (markVerts m).Nonempty := by
            unfold sideMarks at hm; rcases Finset.mem_union.mp hm with hl | hr
            · rcases Finset.mem_image.mp hl with ⟨C, hC, rfl⟩
              rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
              exact ⟨⟨x.1, Box_subset_Box_lat (h12.trans h23) x.2⟩,
                Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩, rfl⟩⟩
            · rcases Finset.mem_image.mp hr with ⟨C, hC, rfl⟩
              rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
              exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩⟩
          obtain ⟨u, hu⟩ := hv_ne; exact ⟨u, hu, u, hu, Relation.EqvGen.refl _⟩
        exact ⟨m, hself, trivial⟩
      dsimp only [f_map]; rw [dite_eq_left hm_ne]
      set c_ch := hm_ne.choose with hc_def
      have hspec : c_ch ∈ sideMarks h01 h12 h23 ω₁ ∧
          ∃ u ∈ markVerts m, ∃ v ∈ markVerts c_ch, (annGraph d a₀ a₁).connRel freePartition ω₁ u v := by
        have := hm_ne.choose_spec.1; rw [← hc_def] at this; simpa only [parentMarkClass, Finset.mem_filter] using this
      have hrel12 : ∃ u ∈ markVerts c_ch, ∃ v ∈ markVerts m,
          (annGraph d a₀ a₁).connRel freePartition ω₂ u v := by
        obtain ⟨u, hu, v, hv, hcr⟩ := hspec.2
        exact ⟨v, hv, u, hu, Relation.EqvGen.symm _ _ (connRel_mono_cfg _ freePartition hle hcr)⟩
      ext m'; simp only [parentMarkClass, hms, Finset.mem_filter]
      constructor
      · rintro ⟨hm', u', hu', v', hv', hcr'⟩
        refine ⟨hm', ?_⟩
        obtain ⟨u0, hu0, v0, hv0, hcr0⟩ := hrel12
        exact ⟨v0, hv0, v', hv',
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hcr0)
            (Relation.EqvGen.trans _ _ _ (connRel_mono_cfg _ freePartition hle (hmarks_conn c_ch hspec.1 u0 hu0 u' hu')) hcr')⟩
      · rintro ⟨hm', u', hu', v', hv', hcr'⟩
        refine ⟨hm', ?_⟩
        obtain ⟨u0, hu0, v0, hv0, hcr0⟩ := hrel12
        exact ⟨u0, hu0, v', hv',
          Relation.EqvGen.trans _ _ _ hcr0
            (Relation.EqvGen.trans _ _ _ (connRel_mono_cfg _ freePartition hle (hmarks_conn m hm v0 hv0 u' hu')) hcr')⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  unfold parentMarkF; linarith [Nat.cast_le (α := ℝ).mpr hcard]

/-! ### 4. Building `ChargeSetup` and proving the one-step recursion (`\eqref{rec}`) -/

/-- Convenience constant `C_D` from `ChargeLattice.lemma_charge`. -/
noncomputable def chargeCD (d D : ℕ) (q u c_link : ℝ) : ℝ :=
  let K_wt : ℕ := 8 * D ^ 2
  let C_merge : ℝ := (2 * K_wt * (8 * D) : ℕ)
  let C_prob : ℝ := max (max 8 ((1 + (4 * q ^ 6) ^ (8 * D) * max (1 / (c_link * (u / 4) ^ 2))
      (max (4 / (c_link * u)) (1 + ((2 * d + 1 : ℝ) * 16 / (c_link * u ^ 2))))) *
      (4 * (2 : ℝ) ^ (8 * D) / 3)))
    (2 * q ^ (32 * D))
  max (C_prob * C_merge) C_prob

lemma chargeCD_nonneg (d D : ℕ) {q u c_link : ℝ} (hq : 1 ≤ q) (hu : 0 < u) (hc : 0 < c_link) :
    0 ≤ chargeCD d D q u c_link := by
  unfold chargeCD; positivity

set_option maxHeartbeats 800000 in
open Classical in
/-- A parent crossing of `[a₀, a₁]` contains a vertex of `sideLeftClasses` and a vertex of
`sideRightClasses`, hence defines a unique parent mark class in `sideMarks.image parentMarkClass`. -/
lemma parent_crossing_le_markClasses {d a₀ b₁ b₂ a₁ : ℕ}
    (h01 : a₀ < b₁) (h12 : b₁ < b₂) (h23 : b₂ < a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) :
    crossCount (by omega : a₀ ≤ a₁) ω ≤
    ((sideMarks h01.le h12.le h23.le ω).image (parentMarkClass h01.le h12.le h23.le ω)).card := by
  classical
  let inner : Finset {x : Site d // x ∈ Box d a₁} :=
    (innerBoundary (Box d a₀)).attach.image fun x =>
      ⟨x.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x.2).1⟩
  let hitsOuter (x : {x : Site d // x ∈ Box d a₁}) : Prop :=
    ∃ y : {w : Site d // w ∈ Box d a₁}, y.1 ∈ innerBoundary (Box d a₁) ∧
      (annGraph d a₀ a₁).connRel freePartition ω x y
  let cls (x : {x : Site d // x ∈ Box d a₁}) : Finset {w : Site d // w ∈ Box d a₁} :=
    Finset.univ.filter fun w => (annGraph d a₀ a₁).connRel freePartition ω x w
  let S_cross := (inner.filter hitsOuter).image cls
  let S_mark := (sideMarks h01.le h12.le h23.le ω).image (parentMarkClass h01.le h12.le h23.le ω)
  have hcard_eq : crossCount (by omega : a₀ ≤ a₁) ω = S_cross.card := by
    unfold crossCount; refine congrArg Finset.card ?_
    ext S; simp only [inner, hitsOuter, cls, S_cross, Finset.mem_image, Finset.mem_filter, true_and]
  rw [hcard_eq]
  -- Map each parent mark class `P` to the vertex class `cls` of any vertex in its first mark!
  let toVertCls (P : Finset (Finset {x : Site d // x ∈ Box d a₁} ⊕ Finset {x : Site d // x ∈ Box d a₁})) :
      Finset {w : Site d // w ∈ Box d a₁} :=
    if h : ∃ m ∈ P, ∃ u ∈ markVerts m, True then cls h.choose_spec.2.choose else ∅
  have hsub : S_cross ⊆ S_mark.image toVertCls := by
    intro C hC; rcases Finset.mem_image.mp hC with ⟨x, hx, rfl⟩
    have hx_in := (Finset.mem_filter.mp hx).1
    have hx_hit := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_image.mp hx_in with ⟨x0, _, rfl⟩
    obtain ⟨y, hyb, hcr⟩ := hx_hit
    obtain ⟨⟨w, hwb, hcrL⟩, _⟩ := walk_crossing_has_side_marks h01 h12 h23 ω x0.2 hyb hcr
    let m : Finset {x : Site d // x ∈ Box d a₁} ⊕ Finset {x : Site d // x ∈ Box d a₁} :=
      Sum.inl ((Finset.univ.filter fun v : {v : Site d // v ∈ Box d b₁} =>
        (annGraph d a₀ b₁).connRel freePartition
          (fun e => ω ⟨e.1, annEdges_mono le_rfl (by omega) e.2⟩)
          ⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩ v).image
        fun v => ⟨v.1, Box_subset_Box_lat (by omega) v.2⟩)
    have hm_mem : m ∈ sideMarks h01.le h12.le h23.le ω := by
      unfold sideMarks; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, ?_, rfl⟩)
      unfold sideLeftClasses; refine Finset.mem_image.mpr ⟨⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩,
        (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_image.mpr ⟨x0, Finset.mem_attach _ _, rfl⟩, ⟨w, hwb, hcrL⟩⟩, ?_⟩
      ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    let P := parentMarkClass h01.le h12.le h23.le ω m
    refine Finset.mem_image.mpr ⟨P, Finset.mem_image_of_mem _ hm_mem, ?_⟩
    have hx_in_m : (⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩ : {x // x ∈ Box d a₁}) ∈ markVerts m :=
      Finset.mem_image.mpr ⟨⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩, rfl⟩
    have hm_in_P : m ∈ P := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hm_mem, ⟨_, hx_in_m, _, hx_in_m, Relation.EqvGen.refl _⟩⟩
    have hex : ∃ m' ∈ P, ∃ u ∈ markVerts m', True := ⟨m, hm_in_P, _, hx_in_m, trivial⟩
    have hto : toVertCls P = cls hex.choose_spec.2.choose := by
      dsimp only [toVertCls]; exact dite_eq_left hex
    rw [hto]
    set m' := hex.choose with hm'_def
    set u := hex.choose_spec.2.choose with hu_def
    have hm'_P : m' ∈ P := hex.choose_spec.1
    have hu_m' : u ∈ markVerts m' := hex.choose_spec.2.choose_spec.1
    have hm'_filt := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm'_P
    obtain ⟨v1, hv1, v2, hv2, hcr12⟩ := hm'_filt.2
    -- `v1 ∈ m` connects to `x0`, `v2 ∈ m'` connects to `u`!
    have hliftL : ∀ (p r : {w : Site d // w ∈ Box d b₁}),
        (annGraph d a₀ b₁).connRel freePartition (fun e => ω ⟨e.1, annEdges_mono le_rfl (by omega) e.2⟩) p r →
        (annGraph d a₀ a₁).connRel freePartition ω ⟨p.1, Box_subset_Box_lat (by omega) p.2⟩ ⟨r.1, Box_subset_Box_lat (by omega) r.2⟩ := by
      intro p r hpr; induction hpr with
      | rel p' r' hpr' =>
        rcases hpr' with rfl | ⟨e, he, hend⟩; exact Relation.EqvGen.refl _
        refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, annEdges_mono le_rfl (by omega) e.2⟩, he, ?_⟩)
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h1),
            Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h2)⟩
        · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h1),
            Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h2)⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    have hliftR : ∀ (p r : {w : Site d // w ∈ Box d a₁}),
        (annGraph d b₂ a₁).connRel freePartition (fun e => ω ⟨e.1, annEdges_mono (by omega) le_rfl e.2⟩) p r →
        (annGraph d a₀ a₁).connRel freePartition ω p r := by
      intro p r hpr; induction hpr with
      | rel p' r' hpr' =>
        rcases hpr' with rfl | ⟨e, he, hend⟩; exact Relation.EqvGen.refl _
        refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, annEdges_mono (by omega) le_rfl e.2⟩, he, ?_⟩)
        rcases hend with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁} => z.1) h1'),
            Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁} => z.1) h2')⟩
        · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁} => z.1) h1'),
            Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁} => z.1) h2')⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    have hconn_m : ∀ a ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ω
        ⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩ a := by
      intro a ha; rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      exact hliftL _ a' (Finset.mem_filter.mp ha').2
    have hconn_m' : ∀ a ∈ markVerts m', ∀ b ∈ markVerts m', (annGraph d a₀ a₁).connRel freePartition ω a b := by
      have hm'_mem := hm'_filt.1
      intro a ha b hb; unfold sideMarks at hm'_mem; rcases Finset.mem_union.mp hm'_mem with hl | hr
      · rcases Finset.mem_image.mp hl with ⟨C', hC', hCm⟩
        rw [← hCm] at ha hb
        unfold sideLeftClasses at hC'; rcases Finset.mem_image.mp hC' with ⟨q, _, rfl⟩
        rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
        have h1 := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp ha').2
        have h2 := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hb').2
        exact hliftL a' b' (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) h2)
      · rcases Finset.mem_image.mp hr with ⟨C', hC', hCm⟩
        rw [← hCm] at ha hb
        unfold sideRightClasses at hC'; rcases Finset.mem_image.mp hC' with ⟨q, _, rfl⟩
        have h1 := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp ha).2
        have h2 := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hb).2
        exact hliftR a b (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) h2)
    have hux : (annGraph d a₀ a₁).connRel freePartition ω u
        ⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩ :=
      Relation.EqvGen.trans _ _ _ (hconn_m' u hu_m' v2 hv2)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hcr12) (Relation.EqvGen.symm _ _ (hconn_m v1 hv1)))
    ext z; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hz => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hux) hz,
           fun hz => Relation.EqvGen.trans _ _ _ hux hz⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

set_option maxHeartbeats 800000 in
/-- Every mark `m ∈ sideMarks` belongs to a single `extAnnSetoid` equivalence class when `H_z`
lies strictly inside the middle third `(b₁, b₂)`. -/
lemma markVerts_disjoint_from_H {d a₀ b₁ b₂ a₁ R : ℕ} {z : Site d}
    (h01 : a₀ < b₁) (h12 : b₁ < b₂) (h23 : b₂ < a₁)
    (hstrict : ∀ x ∈ translateRegion z (Box d R), x ∈ Box d b₂ ∧ x ∉ Box d b₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁})
    {m : Finset {x : Site d // x ∈ Box d a₁} ⊕ Finset {x : Site d // x ∈ Box d a₁}}
    (hm : m ∈ sideMarks h01.le h12.le h23.le ω)
    {u v : {x : Site d // x ∈ Box d a₁}} (hu : u ∈ markVerts m) (hv : v ∈ markVerts m) :
    let H_e : Finset {e : LatticeEdge d // e ∈ annEdges d a₀ a₁} :=
      Finset.univ.filter fun e => e.1 ∈ inducedEdges (translateRegion z (Box d R))
    (annGraph d a₀ a₁).connRel freePartition (fun e => if e ∈ H_e then false else ω e) u v := by
  classical
  intro H_e
  have hH_mid := inducedEdges_in_annEdges hstrict
  have hdisj := annEdges_disjoint_of_le (d := d) (a₀ := a₀) (a₁ := a₁) h12.le
  unfold sideMarks at hm; rcases Finset.mem_union.mp hm with hl | hr
  · rcases Finset.mem_image.mp hl with ⟨C, hC, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
    have hcr := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Finset.mem_filter.mp hu').2) (Finset.mem_filter.mp hv').2
    have hliftL : ∀ (a b : {w : Site d // w ∈ Box d b₁}),
        (annGraph d a₀ b₁).connRel freePartition (fun e => ω ⟨e.1, annEdges_mono le_rfl (by omega) e.2⟩) a b →
        (annGraph d a₀ a₁).connRel freePartition (fun e => if e ∈ H_e then false else ω e)
          ⟨a.1, Box_subset_Box_lat (by omega) a.2⟩ ⟨b.1, Box_subset_Box_lat (by omega) b.2⟩ := by
      intro a b hab; induction hab with
      | rel p r hpr =>
        rcases hpr with rfl | ⟨e, he, hend⟩; exact Relation.EqvGen.refl _
        have hnotH : (⟨e.1, annEdges_mono le_rfl (by omega) e.2⟩ : {e // e ∈ annEdges d a₀ a₁}) ∉ H_e := by
          intro hmem; exact Finset.disjoint_left.mp hdisj.1 e.2 (hH_mid (Finset.mem_filter.mp hmem).2)
        refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, annEdges_mono le_rfl (by omega) e.2⟩,
          by dsimp only; rwa [if_neg hnotH], ?_⟩)
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h1),
            Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h2)⟩
        · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h1),
            Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h2)⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    exact hliftL u' v' hcr
  · rcases Finset.mem_image.mp hr with ⟨C, hC, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
    have hcr := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
    have hliftR : ∀ (a b : {w : Site d // w ∈ Box d a₁}),
        (annGraph d b₂ a₁).connRel freePartition (fun e => ω ⟨e.1, annEdges_mono (by omega) le_rfl e.2⟩) a b →
        (annGraph d a₀ a₁).connRel freePartition (fun e => if e ∈ H_e then false else ω e) a b := by
      intro a b hab; induction hab with
      | rel p r hpr =>
        rcases hpr with rfl | ⟨e, he, hend⟩; exact Relation.EqvGen.refl _
        have hnotH : (⟨e.1, annEdges_mono (by omega) le_rfl e.2⟩ : {e // e ∈ annEdges d a₀ a₁}) ∉ H_e := by
          intro hmem; exact Finset.disjoint_right.mp hdisj.2.1 e.2 (hH_mid (Finset.mem_filter.mp hmem).2)
        have he_open : (if (⟨e.1, annEdges_mono (by omega) le_rfl e.2⟩ : {e // e ∈ annEdges d a₀ a₁}) ∈ H_e then false else ω ⟨e.1, annEdges_mono (by omega) le_rfl e.2⟩) = true := by
          rw [if_neg hnotH]; exact he
        refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, annEdges_mono (by omega) le_rfl e.2⟩, he_open, ?_⟩)
        rcases hend with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁} => z.1) h1'),
            Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁} => z.1) h2')⟩
        · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁} => z.1) h1'),
            Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁} => z.1) h2')⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    exact hliftR u v hcr

/-- If a `connRel freePartition` path in `Box d R_ext` starts at `u` and no vertex reachable
from `u` enters `Box d a₀` or leaves `Box d a₁`, then `u` and `v` are connected inside
`annEdges d a₀ a₁`. -/
lemma ann_conn_of_avoid_outside {d a₀ a₁ R_ext : ℕ} (h3R : a₁ ≤ R_ext)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)})
    {u v : {x : Site d // x ∈ Box d R_ext}}
    (havoid : ∀ y : {x : Site d // x ∈ Box d R_ext},
      (regionGraph (Box d R_ext)).connRel freePartition ω u y →
      y.1 ∈ Box d a₁ ∧ y.1 ∉ Box d a₀)
    (hcr : (regionGraph (Box d R_ext)).connRel freePartition ω u v) :
    (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h3R ω)
      ⟨u.1, (havoid u (Relation.EqvGen.refl u)).1⟩
      ⟨v.1, (havoid v hcr).1⟩ := by
  have haux : ∀ a b : {x : Site d // x ∈ Box d R_ext},
      (regionGraph (Box d R_ext)).connRel freePartition ω a b →
      ∀ (ha : (regionGraph (Box d R_ext)).connRel freePartition ω u a)
        (hb : (regionGraph (Box d R_ext)).connRel freePartition ω u b),
      (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h3R ω)
        ⟨a.1, (havoid a ha).1⟩ ⟨b.1, (havoid b hb).1⟩ := by
    intro a b hab; induction hab with
    | rel p r hpr =>
      intro hp hr; rcases hpr with rfl | ⟨e, he, hend⟩
      · exact Relation.EqvGen.refl _
      · have hp' := havoid p hp
        have hr' := havoid r hr
        have he_ann : e.1 ∈ annEdges d a₀ a₁ := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩, ?_⟩
          · rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩
            · have h1' : e.1.1 = p.1 := congrArg (fun z : {x : Site d // x ∈ Box d R_ext} => z.1) h1
              rw [h1']; exact hp'.1
            · have h1' : e.1.1 = r.1 := congrArg (fun z : {x : Site d // x ∈ Box d R_ext} => z.1) h1
              rw [h1']; exact hr'.1
          · rcases hend with ⟨_, h2⟩ | ⟨_, h2⟩
            · have h2' : stepPos e.1.1 e.1.2 = r.1 := congrArg (fun z : {x : Site d // x ∈ Box d R_ext} => z.1) h2
              rw [h2']; exact hr'.1
            · have h2' : stepPos e.1.1 e.1.2 = p.1 := congrArg (fun z : {x : Site d // x ∈ Box d R_ext} => z.1) h2
              rw [h2']; exact hp'.1
          · intro hb; have hb1 := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
            rcases hend with ⟨h1, _⟩ | ⟨h1, _⟩
            · have h1' : e.1.1 = p.1 := congrArg (fun z : {x : Site d // x ∈ Box d R_ext} => z.1) h1
              exact hp'.2 (h1' ▸ hb1)
            · have h1' : e.1.1 = r.1 := congrArg (fun z : {x : Site d // x ∈ Box d R_ext} => z.1) h1
              exact hr'.2 (h1' ▸ hb1)
        refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he_ann⟩, he, ?_⟩)
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Box d R_ext} => z.1) h1),
            Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Box d R_ext} => z.1) h2)⟩
        · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Box d R_ext} => z.1) h1),
            Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Box d R_ext} => z.1) h2)⟩
    | refl _ => intro _ _; exact Relation.EqvGen.refl _
    | symm p r hpr ih =>
      intro hr hp
      exact Relation.EqvGen.symm _ _ (ih hp hr)
    | trans p r s h1 h2 i1 i2 =>
      intro hp hs
      have hr := Relation.EqvGen.trans _ _ _ hp h1
      exact Relation.EqvGen.trans _ _ _ (i1 hp hr) (i2 hr hs)
  exact haux u v hcr (Relation.EqvGen.refl u) hcr

/-- Under any quotient `π : {x // x ∈ H} → W` of a region graph `regionGraph H`, the free FK
connection probability between `π a` and `π b` dominates the free FK connection probability
between `a` and `b` in `regionGraph H`. -/
lemma quot_free_conn_ge_free {d : ℕ} {H : Finset (Site d)} {W : Type*} [Fintype W] [DecidableEq W]
    (π : {x : Site d // x ∈ H} → W) {t q : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hq : 1 ≤ q)
    (a b : {x : Site d // x ∈ H}) :
    let G_q : FinGraph W {e : LatticeEdge d // e ∈ inducedEdges H} :=
      ⟨fun e => π ⟨e.1.1, (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1⟩,
       fun e => π ⟨stepPos e.1.1 e.1.2, (Finset.mem_filter.mp e.2).2⟩⟩
    (regionGraph H).fkEventProb freePartition t q
      (fun ω => (regionGraph H).connRel freePartition ω a b) ≤
    G_q.fkEventProb freePartition t q
      (fun ω => G_q.connRel freePartition ω (π a) (π b)) := by
  classical
  intro G_q
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- Pull back to `ξ_π := (π u = π v)` on `regionGraph H`, using `fkProb_eq_of_setoid_agree_on_active`!
  let ξ_π : Setoid {x : Site d // x ∈ H} :=
    ⟨fun u v => π u = π v, ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩
  have h1 := (regionGraph H).fkEventProb_mono_param (ξ₁ := freePartition) (ξ₂ := ξ_π)
    (A := fun ω => (regionGraph H).connRel freePartition ω a b)
    (fun _ _ h => h ▸ rfl) ht0 le_rfl ht1 hq
    (fun ω₁ ω₂ hle hcr => (regionGraph H).connRel_mono_of_le (ξ₁ := freePartition) (ξ₂ := freePartition)
      (fun _ _ h => h) hle hcr)
  have hconn_imp : ∀ ω, (regionGraph H).connRel freePartition ω a b →
      G_q.connRel freePartition ω (π a) (π b) := fun ω h => by
    have haux : ∀ u v, (regionGraph H).connRel freePartition ω u v →
        G_q.connRel freePartition ω (π u) (π v) := fun u v huv => by
      induction huv with
      | rel p r hpr =>
        rcases hpr with rfl | ⟨e, he, hend⟩; exact Relation.EqvGen.refl _
        refine Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, ?_⟩)
        rcases hend with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inl ⟨congrArg π h1', congrArg π h2'⟩
        · exact Or.inr ⟨congrArg π h1', congrArg π h2'⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    exact haux a b h
  have hmono_ev : (regionGraph H).fkEventProb ξ_π t q (fun ω => (regionGraph H).connRel freePartition ω a b) ≤
      (regionGraph H).fkEventProb ξ_π t q (fun ω => G_q.connRel freePartition ω (π a) (π b)) := by
    unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hc : (regionGraph H).connRel freePartition ω a b
    · rw [if_pos hc, if_pos (hconn_imp ω hc)]
    · rw [if_neg hc]; split_ifs
      · exact (regionGraph H).fkProb_nonneg ξ_π ht0 ht1 hq0 ω
      · exact le_rfl
  -- Compare `G_q.fkProb freePartition` and `(regionGraph H).fkProb ξ_π`: exact equality by `compCount` + constant inactive classes!
  have hprob_eq : G_q.fkProb freePartition t q = (regionGraph H).fkProb ξ_π t q := by
    let im (w : W) : Prop := ∃ x : {x : Site d // x ∈ H}, π x = w
    have hcomp_im : ∀ ω,
        Fintype.card {c : Quotient (G_q.connSetoid freePartition ω) // ∃ w, im w ∧ Quotient.mk _ w = c} =
        (regionGraph H).compCount ξ_π ω := fun ω => by
      have hrel : ∀ u v : {x : Site d // x ∈ H},
          G_q.connRel freePartition ω (π u) (π v) ↔ (regionGraph H).connRel ξ_π ω u v := fun u v => by
        constructor
        · intro h
          have hlift : ∀ x y : W, G_q.connRel freePartition ω x y →
              ∀ u' v', π u' = x → π v' = y → (regionGraph H).connRel ξ_π ω u' v' := by
            intro x y hxy; induction hxy with
            | rel p r hpr =>
              intro u' v' hu hv; rcases hpr with rfl | ⟨e, he, hend⟩
              · exact Relation.EqvGen.rel u' v' (Or.inl (hu.trans hv.symm))
              · rcases hend with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                · exact Relation.EqvGen.trans _ _ _
                    (Relation.EqvGen.rel _ _ (Or.inl (hu.trans h1'.symm)))
                    (Relation.EqvGen.trans _ _ _
                      (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩))
                      (Relation.EqvGen.rel _ _ (Or.inl (h2'.trans hv.symm))))
                · exact Relation.EqvGen.trans _ _ _
                    (Relation.EqvGen.rel _ _ (Or.inl (hu.trans h2'.symm)))
                    (Relation.EqvGen.trans _ _ _
                      (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩))
                      (Relation.EqvGen.rel _ _ (Or.inl (h1'.trans hv.symm))))
            | refl _ => intro u' v' hu hv; exact Relation.EqvGen.rel u' v' (Or.inl (hu.trans hv.symm))
            | symm _ _ _ ih => intro u' v' hu hv; exact Relation.EqvGen.symm _ _ (ih v' u' hv hu)
            | trans _ b _ hxb _ i1 i2 =>
              intro u' v' hu hv
              -- Any edge touching `b` puts `b` in `im`, else `u' = b = v'`!
              by_cases hb : ∃ wb, π wb = b
              · obtain ⟨wb, hwb⟩ := hb; exact Relation.EqvGen.trans _ _ _ (i1 u' wb hu hwb) (i2 wb v' hwb hv)
              · exfalso
                have hstay : ∀ x y, G_q.connRel freePartition ω x y → (im x ↔ im y) := fun x y h' => by
                  induction h' with
                  | rel p r hpr =>
                    rcases hpr with rfl | ⟨e, _, hend⟩; exact Iff.rfl
                    rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
                  | refl _ => exact Iff.rfl
                  | symm _ _ _ ih => exact ih.symm
                  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
                exact hb ((hstay _ _ hxb).mp ⟨u', hu⟩)
          exact hlift (π u) (π v) h u v rfl rfl
        · intro h; induction h with
          | rel p r hpr =>
            rcases hpr with hπ | ⟨e, he, hend⟩; exact hπ ▸ Relation.EqvGen.refl _
            refine Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, ?_⟩)
            rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
      unfold compCount
      exact Fintype.card_congr (Equiv.ofBijective
        (fun c =>
          let u := c.2.choose_spec.1.choose
          Quotient.mk ((regionGraph H).connSetoid ξ_π ω) u)
        ⟨fun x y hxy => by
            have hx := x.2.choose_spec; have hy := y.2.choose_spec
            have hux := hx.1.choose_spec; have huy := hy.1.choose_spec
            have hr := (hrel _ _).mpr (Quotient.exact hxy)
            rw [hux, huy] at hr
            exact Subtype.ext (hx.2.symm.trans ((Quotient.sound hr).trans hy.2)),
         fun c => by
            obtain ⟨u, hu⟩ := Quotient.exists_rep c
            let x : {c : Quotient (G_q.connSetoid freePartition ω) // ∃ w, im w ∧ Quotient.mk _ w = c} :=
              ⟨Quotient.mk _ (π u), ⟨π u, ⟨u, rfl⟩, rfl⟩⟩
            refine ⟨x, ?_⟩
            have hx := x.2.choose_spec; have hux := hx.1.choose_spec
            have hr : G_q.connRel freePartition ω (π hx.1.choose) (π u) := by
              rw [hux]; exact Quotient.exact hx.2
            exact (Quotient.sound ((hrel _ _).mp hr)).trans hu⟩)
    let c_out : ℕ := Fintype.card {w : W // ¬ im w}
    have hcomp_eq : ∀ ω, G_q.compCount freePartition ω = (regionGraph H).compCount ξ_π ω + c_out := fun ω => by
      have hstay : ∀ x y, G_q.connRel freePartition ω x y → (im x ↔ im y) := fun x y h' => by
        induction h' with
        | rel p r hpr =>
          rcases hpr with rfl | ⟨e, _, hend⟩; exact Iff.rfl
          rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
      have hsing : ∀ x y, ¬ im x → G_q.connRel freePartition ω x y → x = y := fun x y hx h' => by
        induction h' with
        | rel p r hpr =>
          rcases hpr with rfl | ⟨e, _, hend⟩; rfl
          rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact (hx ⟨_, rfl⟩).elim
        | refl _ => rfl
        | symm _ _ hxy ih => exact (ih (mt (hstay _ _ hxy).mp hx)).symm
        | trans _ _ _ h1 h2 i1 i2 => exact (i1 hx).trans (i2 (mt (hstay _ _ h1).mpr hx))
      unfold compCount
      have hsum_eq : Fintype.card ({c : Quotient (G_q.connSetoid freePartition ω) // ∃ w, im w ∧ Quotient.mk _ w = c} ⊕ {w : W // ¬ im w}) =
          (regionGraph H).compCount ξ_π ω + c_out := by
        rw [Fintype.card_sum, hcomp_im ω]
      refine (Fintype.card_congr
        { toFun := fun c =>
            if h : ∃ w, im w ∧ Quotient.mk _ w = c then Sum.inl ⟨c, h⟩
            else Sum.inr ⟨(Quotient.exists_rep c).choose, fun him => h ⟨_, him, (Quotient.exists_rep c).choose_spec⟩⟩
          invFun := Sum.elim Subtype.val (fun w => Quotient.mk _ w.1)
          left_inv := fun c => by
            dsimp only; split_ifs with h; rfl; exact (Quotient.exists_rep c).choose_spec
          right_inv := fun s => by
            cases s with
            | inl a => simp only [Sum.elim_inl]; exact dite_eq_left a.2
            | inr b =>
              simp only [Sum.elim_inr]
              have hn : ¬ ∃ w, im w ∧ Quotient.mk (G_q.connSetoid freePartition ω) w = Quotient.mk _ b.1 :=
                fun ⟨w, hw, hr⟩ => b.2 ((hstay _ _ (Quotient.exact hr)).mp hw)
              simp only [hn, ↓reduceDIte]
              have hspec := (Quotient.exists_rep (Quotient.mk (G_q.connSetoid freePartition ω) b.1)).choose_spec
              exact congrArg Sum.inr (Subtype.ext (hsing _ _ (fun him => b.2 ((hstay _ _ (Quotient.exact hspec)).mp him)) (Quotient.exact hspec))) }).trans hsum_eq
    have hwt : ∀ ω, G_q.fkWeight freePartition t q ω = (regionGraph H).fkWeight ξ_π t q ω * q ^ c_out :=
      fun ω => by unfold fkWeight; rw [hcomp_eq ω, pow_add]; ring
    have hZ : G_q.fkZ freePartition t q = (regionGraph H).fkZ ξ_π t q * q ^ c_out := by
      unfold fkZ; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω _ => hwt ω
    funext ω; unfold fkProb; rw [hwt ω, hZ, mul_div_mul_right _ _ (by positivity)]
  have heq_prob : (regionGraph H).fkEventProb ξ_π t q (fun ω => G_q.connRel freePartition ω (π a) (π b)) =
      G_q.fkEventProb freePartition t q (fun ω => G_q.connRel freePartition ω (π a) (π b)) := by
    unfold fkEventProb; rw [hprob_eq]
  exact h1.trans (hmono_ev.trans_eq heq_prob)

set_option maxHeartbeats 4800000 in
open Classical in
/-- **One-step conditional local charge bound (§5.2)** at a single mesh center `z`, fixed
parameter `t ∈ [p_plus, p₁]`, and fixed exterior `η` outside `H_z = z + B_{200T}`. -/
lemma local_charge_annulus {d T r D a₀ b₁ b₂ a₁ N R_ext : ℕ}
    (hd : 3 ≤ d) (hT : 1 ≤ T) (hD : 1 ≤ D)
    (h01 : a₀ < b₁) (h12 : b₁ < b₂) (h23 : b₂ < a₁) (h2aN : 2 * a₁ < N) (h3R : a₁ + N ≤ R_ext)
    (hr1 : 1 ≤ r) (hrT : 20 * (r + 1) ≤ T)
    {q t u c_link : ℝ} (hq : 1 ≤ q) (ht0 : 0 < t) (ht1 : t < 1)
    (hu_pos : 0 < u) (hclink_pos : 0 < c_link)
    (hsmall_r : (d : ℝ) * (2 * (r : ℝ) + 1) / (2 * (2 * (T : ℝ)) + 1) ≤ 1 / 2)
    {z : Site d} (hstrict : ∀ x ∈ translateRegion z (Box d (200 * T)), x ∈ Box d b₂ ∧ x ∉ Box d b₁)
    (testCubes : Finset (Site d))
    (htest_card : 1 ≤ testCubes.card ∧ testCubes.card ≤ 2 * d + 1)
    (htest_in_core : ∀ c ∈ testCubes, translateRegion c (Box d (2 * T)) ⊆ translateRegion z (Box d (10 * T)))
    (hfree_link : ∀ a b : Site d,
      a ∈ translateRegion z (Box d (10 * T + r)) →
      b ∈ translateRegion z (Box d (10 * T + r)) →
      (∀ j : Fin d, (b j - a j).natAbs ≤ 12 * r) →
      ∃ (ha : a ∈ translateRegion z (Box d (200 * T))) (hb : b ∈ translateRegion z (Box d (200 * T))),
        c_link ≤ (regionGraph (translateRegion z (Box d (200 * T)))).fkEventProb freePartition t q
          (fun ω => (regionGraph (translateRegion z (Box d (200 * T)))).connRel freePartition ω ⟨a, ha⟩ ⟨b, hb⟩))
    (η : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) :
    let H := translateRegion z (Box d (200 * T))
    let H_e : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} :=
      Finset.univ.filter fun e => e.1 ∈ inducedEdges H
    let G_R := regionGraph (Box d R_ext)
    let ξ_R := wiredPartition (Box d R_ext)
    let marks := sideMarks h01.le h12.le h23.le (resAnnCfg (by omega : a₁ ≤ R_ext) η)
    let f_ω (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) : ℝ :=
      parentMarkF h01.le h12.le h23.le (resAnnCfg (by omega : a₁ ≤ R_ext) ω)
    let parentDefCount (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) : ℝ :=
      let ωa := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) ω
      let isM (a : Site d) : Prop :=
        ∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
          (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v
      let classes := marks.image (parentMarkClass h01.le h12.le h23.le ωa)
      let isDef (C : Finset _) : Prop :=
        C.card ≤ D ∧
        (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
          ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) ∧
        ((∃ w ∈ translateRegion z (Box d (10 * T)),
            (((translateRegion w (Box d r)).filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true).card : ℝ) <
            u * ((translateRegion w (Box d r)).card : ℝ)) ∨
         ∃ c ∈ testCubes,
           let Tc := translateRegion c (Box d (2 * T))
           let mk := Tc.filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true
           let inC := Tc.filter fun a => @Decidable.decide
             (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
               (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
           2 * inC.card ≤ mk.card)
      ((classes.filter fun C => @Decidable.decide (isDef C) (Classical.propDecidable _) = true).card : ℝ)
    let covFail (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) : Prop :=
      ∃ w ∈ translateRegion z (Box d (10 * T)),
        ∃ hwN : translateRegion w (Box d N) ⊆ Box d R_ext,
        (((translateRegion w (Box d r)).filter fun a =>
          @Decidable.decide (hasArmAt w a N hwN ω) (Classical.propDecidable _) = true).card : ℝ) <
        u * ((translateRegion w (Box d r)).card : ℝ)
    let C_D := chargeCD d D q u c_link
    (subEdgeGraph G_R H_e).fkExpect (extPartition G_R ξ_R H_e η) t q (fun ω₀ => parentDefCount (spliceCfg H_e ω₀ η)) ≤
    C_D * (∑ e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e},
      (subEdgeGraph G_R H_e).fkCov (extPartition G_R ξ_R H_e η) t q
        (fun ω₀ => f_ω (spliceCfg H_e ω₀ η)) (fun ω₀ => if ω₀ e = true then 1 else 0)) +
    C_D * (marks.card : ℝ) *
      (subEdgeGraph G_R H_e).fkEventProb (extPartition G_R ξ_R H_e η) t q (fun ω₀ => covFail (spliceCfg H_e ω₀ η)) := by
  classical
  intro H H_e G_R ξ_R marks f_ω parentDefCount covFail C_D
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hH_sub_a1 : H ⊆ Box d a₁ := fun x hx => Box_subset_Box_lat (by omega) (hstrict x hx).1
  have hH_sub_R : H ⊆ Box d R_ext := hH_sub_a1.trans (Box_subset_Box_lat (by omega))
  have hH_e_ann : inducedEdges H ⊆ annEdges d a₀ a₁ := fun e he =>
    annEdges_mono h01.le h23.le (inducedEdges_in_annEdges hstrict he)
  have hH_e_mid : inducedEdges H ⊆ annEdges d b₁ b₂ := inducedEdges_in_annEdges hstrict
  -- Build the exterior quotient `V_ext` on `Box d a₁` from `annEdges d a₀ a₁ \ H`.
  let H_ea : Finset {e : LatticeEdge d // e ∈ annEdges d a₀ a₁} :=
    Finset.univ.filter fun e => e.1 ∈ inducedEdges H
  let η_noH_a : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁} :=
    fun e => if e ∈ H_ea then false else resAnnCfg (by omega) η e
  let η_noH_R : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} :=
    fun e => if e ∈ H_e then false else η e
  let S_ext : Setoid {x : Site d // x ∈ Box d a₁} :=
    (annGraph d a₀ a₁).connSetoid freePartition η_noH_a
  let V_ext := Quotient S_ext
  let π : {x : Site d // x ∈ Box d a₁} → V_ext := Quotient.mk S_ext
  let ι : {x : Site d // x ∈ H} → V_ext := fun x => π ⟨x.1, hH_sub_a1 x.2⟩
  -- Each mark is nonempty and lives in a unique `V_ext` class!
  have hmark_ne : ∀ m ∈ marks, (markVerts m).Nonempty := fun m hm => by
    unfold marks sideMarks at hm; rcases Finset.mem_union.mp hm with hl | hr
    · rcases Finset.mem_image.mp hl with ⟨C, hC, rfl⟩
      rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
      exact ⟨⟨x.1, Box_subset_Box_lat (by omega) x.2⟩,
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩, rfl⟩⟩
    · rcases Finset.mem_image.mp hr with ⟨C, hC, rfl⟩
      rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩⟩
  let classOf (m : _) (hm : m ∈ marks) : V_ext := π (hmark_ne m hm).choose
  have hclassOf_eq : ∀ m (hm : m ∈ marks) u, u ∈ markVerts m → π u = classOf m hm := fun m hm u hu =>
    Quotient.sound (markVerts_disjoint_from_H h01 h12 h23 hstrict (resAnnCfg (by omega) η) hm hu (hmark_ne m hm).choose_spec)
  let wt (X : V_ext) : ℕ :=
    (marks.attach.filter fun m => classOf m.1 m.2 = X).card
  let labels : Finset V_ext := Finset.univ.filter fun X => 1 ≤ wt X
  -- Physical exterior sampling partition restricted to `labels`.
  let physSamp (a b : V_ext) : Prop :=
    ∃ u v : {x : Site d // x ∈ Box d a₁}, π u = a ∧ π v = b ∧
      G_R.connRel ξ_R η_noH_R ⟨u.1, Box_subset_Box_lat (by omega) u.2⟩ ⟨v.1, Box_subset_Box_lat (by omega) v.2⟩
  let ξ_samp : Setoid V_ext :=
    ⟨fun a b => a = b ∨ (a ∈ labels ∧ b ∈ labels ∧ physSamp a b),
     ⟨fun _ => Or.inl rfl,
      fun h => h.elim (fun e => Or.inl e.symm) fun ⟨ha, hb, u, v, hu, hv, hr⟩ =>
        Or.inr ⟨hb, ha, v, u, hv, hu, Relation.EqvGen.symm _ _ hr⟩,
      fun h1 h2 => by
        rcases h1 with rfl | ⟨ha, hb, u1, v1, hu1, hv1, hr1⟩; exact h2
        rcases h2 with rfl | ⟨_, hc, u2, v2, hu2, hv2, hr2⟩; exact Or.inr ⟨ha, hb, u1, v1, hu1, hv1, hr1⟩
        have hmid_conn : G_R.connRel ξ_R η_noH_R ⟨v1.1, Box_subset_Box_lat (by omega) v1.2⟩
            ⟨u2.1, Box_subset_Box_lat (by omega) u2.2⟩ := by
          have hs : S_ext.r v1 u2 := Quotient.exact (hv1.trans hu2.symm)
          clear hv1 hu2 hr1 hr2
          induction hs with
          | rel p r hpr =>
            rcases hpr with rfl | ⟨e, he, hend⟩; exact Relation.EqvGen.refl _
            have hnotH : (⟨e.1, annEdges_sub_Box (by omega) e.2⟩ : {e // e ∈ inducedEdges (Box d R_ext)}) ∉ H_e := by
              intro hmem; have : e ∈ H_ea := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩
              dsimp only [η_noH_a] at he; rw [if_pos this] at he; cases he
            refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, annEdges_sub_Box (by omega) e.2⟩, ?_, ?_⟩)
            · dsimp only [η_noH_R]; rw [if_neg hnotH]
              have hnotHa : e ∉ H_ea := fun hm => hnotH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
              dsimp only [η_noH_a] at he; rw [if_neg hnotHa] at he
              exact he
            · rcases hend with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
              · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Box d a₁} => z.1) h1'),
                  Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Box d a₁} => z.1) h2')⟩
              · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Box d a₁} => z.1) h1'),
                  Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Box d a₁} => z.1) h2')⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        exact Or.inr ⟨ha, hc, u1, v2, hu1, hv2, Relation.EqvGen.trans _ _ _ hr1 (Relation.EqvGen.trans _ _ _ hmid_conn hr2)⟩⟩⟩
  let cs : ChargeSetup d T r D z u :=
    { V_ext := V_ext
      H := H
      hH_eq := rfl
      ι := ι
      labels := labels
      wt := wt
      hwt_pos := fun X hX => (Finset.mem_filter.mp hX).2
      ξ_samp := ξ_samp
      hξ_only_labels := fun _ _ h => h.elim Or.inl fun ⟨ha, hb, _⟩ => Or.inr ⟨ha, hb⟩
      testCubes := testCubes
      htest_card := htest_card
      htest_in_core := htest_in_core }
  -- 1. `cs.m₀ = marks.card`.
  have hm0_eq : cs.m₀ = marks.card := by
    change ∑ X ∈ labels, wt X = marks.card
    have hsum_all : ∑ X ∈ labels, wt X = ∑ X : V_ext, wt X :=
      Finset.sum_subset (Finset.subset_univ _) fun X _ hX => by
        simp only [labels, Finset.mem_filter, Finset.mem_univ, true_and] at hX; omega
    rw [hsum_all]
    dsimp only [wt]
    have := Finset.card_eq_sum_card_fiberwise (f := fun m : {m // m ∈ marks} => classOf m.1 m.2)
      (s := marks.attach) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [Finset.card_attach] using this.symm
  -- 2. Equivalence between edge types `inducedEdges H` and `H_e`.
  let edgeEq : {e : LatticeEdge d // e ∈ inducedEdges H} ≃ {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e} :=
    { toFun := fun e => ⟨⟨e.1, inducedEdges_mono hH_sub_R e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
      invFun := fun e => ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- 3. Connectivity equivalence: `cs.G_H.connRel freePartition ω_H (π u) (π v) ↔ (annGraph d a₀ a₁).connRel freePartition (splice ω_H) u v`.
  have hsplice_ann : ∀ (ω_H : Config {e : LatticeEdge d // e ∈ inducedEdges H})
      (e : {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}),
      resAnnCfg (by omega : a₁ ≤ R_ext) (spliceCfg H_e (fun e' => ω_H (edgeEq.symm e')) η) e =
      if he : e.1 ∈ inducedEdges H then ω_H ⟨e.1, he⟩ else η_noH_a e := fun ω_H e => by
    dsimp only [resAnnCfg, spliceCfg, η_noH_a]
    by_cases he : e.1 ∈ inducedEdges H
    · have hm1 : (⟨e.1, annEdges_sub_Box (by omega) e.2⟩ : {e // e ∈ inducedEdges (Box d R_ext)}) ∈ H_e :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      rw [dif_pos hm1, dif_pos he]; rfl
    · have hm1 : (⟨e.1, annEdges_sub_Box (by omega) e.2⟩ : {e // e ∈ inducedEdges (Box d R_ext)}) ∉ H_e :=
        fun h => he (Finset.mem_filter.mp h).2
      have hm2 : e ∉ H_ea := fun h => he (Finset.mem_filter.mp h).2
      rw [dif_neg hm1, dif_neg he, if_neg hm2]
  have hconn_iff : ∀ (ω_H : Config {e : LatticeEdge d // e ∈ inducedEdges H})
      (u v : {x : Site d // x ∈ Box d a₁}),
      cs.G_H.connRel freePartition ω_H (π u) (π v) ↔
      (annGraph d a₀ a₁).connRel freePartition
        (resAnnCfg (by omega : a₁ ≤ R_ext) (spliceCfg H_e (fun e' => ω_H (edgeEq.symm e')) η)) u v := by
    intro ω_H u v; constructor
    · intro h
      have hlift : ∀ a b : V_ext, cs.G_H.connRel freePartition ω_H a b →
          ∀ u' v', π u' = a → π v' = b →
          (annGraph d a₀ a₁).connRel freePartition
            (resAnnCfg (by omega : a₁ ≤ R_ext) (spliceCfg H_e (fun e' => ω_H (edgeEq.symm e')) η)) u' v' := by
        intro a b hab; induction hab with
        | rel p r hpr =>
          intro u' v' hu hv; rcases hpr with rfl | ⟨e, he, hend⟩
          · exact connRel_mono_cfg _ freePartition (fun e' he' => by
              rw [hsplice_ann]; split_ifs with h1; exact False.elim (by
                have : e' ∈ H_ea := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
                dsimp only [η_noH_a] at he'; rw [if_pos this] at he'; cases he'); exact he')
              (Quotient.exact (hu.trans hv.symm))
          · have hπ_eq : ∀ p' q' : {x : Site d // x ∈ Box d a₁}, π p' = π q' →
                (annGraph d a₀ a₁).connRel freePartition
                  (resAnnCfg (by omega : a₁ ≤ R_ext) (spliceCfg H_e (fun e' => ω_H (edgeEq.symm e')) η)) p' q' :=
              fun p' q' hpq => connRel_mono_cfg _ freePartition (fun e' he' => by
                rw [hsplice_ann]; split_ifs with h1
                · have : e' ∈ H_ea := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
                  dsimp only [η_noH_a] at he'; rw [if_pos this] at he'; cases he'
                · exact he') (Quotient.exact hpq)
            let e_a : {e : LatticeEdge d // e ∈ annEdges d a₀ a₁} := ⟨e.1, hH_e_ann e.2⟩
            have he_open : resAnnCfg (by omega : a₁ ≤ R_ext) (spliceCfg H_e (fun e' => ω_H (edgeEq.symm e')) η) e_a = true := by
              rw [hsplice_ann, dif_pos e.2]; exact he
            let p1 : {x : Site d // x ∈ Box d a₁} := ⟨e.1.1, hH_sub_a1 (Finset.mem_product.mp (Finset.mem_filter.mp e.2).1).1⟩
            let p2 : {x : Site d // x ∈ Box d a₁} := ⟨stepPos e.1.1 e.1.2, hH_sub_a1 (Finset.mem_filter.mp e.2).2⟩
            rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Relation.EqvGen.trans _ _ _ (hπ_eq u' p1 (hu.trans h1.symm))
                (Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.rel p1 p2 (Or.inr ⟨e_a, he_open, Or.inl ⟨rfl, rfl⟩⟩))
                  (hπ_eq p2 v' (h2.trans hv.symm)))
            · exact Relation.EqvGen.trans _ _ _ (hπ_eq u' p2 (hu.trans h2.symm))
                (Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.rel p2 p1 (Or.inr ⟨e_a, he_open, Or.inr ⟨rfl, rfl⟩⟩))
                  (hπ_eq p1 v' (h1.trans hv.symm)))
        | refl a =>
          intro u' v' hu hv
          exact connRel_mono_cfg _ freePartition (fun e' he' => by
            rw [hsplice_ann]; split_ifs with h1
            · have : e' ∈ H_ea := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
              dsimp only [η_noH_a] at he'; rw [if_pos this] at he'; cases he'
            · exact he') (Quotient.exact (hu.trans hv.symm))
        | symm _ _ _ ih => intro u' v' hu hv; exact Relation.EqvGen.symm _ _ (ih v' u' hv hu)
        | trans _ b _ _ _ i1 i2 =>
          intro u' v' hu hv
          obtain ⟨wb, hwb⟩ := Quotient.exists_rep b
          exact Relation.EqvGen.trans _ _ _ (i1 u' wb hu hwb) (i2 wb v' hwb hv)
      exact hlift (π u) (π v) h u v rfl rfl
    · intro h; induction h with
      | rel p r hpr =>
        rcases hpr with rfl | ⟨e, he, hend⟩
        · exact Relation.EqvGen.refl _
        · rw [hsplice_ann] at he
          by_cases hH : e.1 ∈ inducedEdges H
          · rw [dif_pos hH] at he
            refine Relation.EqvGen.rel (π p) (π r) (Or.inr ⟨⟨e.1, hH⟩, he, ?_⟩)
            rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg π h1, congrArg π h2⟩
            · exact Or.inr ⟨congrArg π h1, congrArg π h2⟩
          · rw [dif_neg hH] at he
            exact (show π p = π r from Quotient.sound (Relation.EqvGen.rel p r (Or.inr ⟨e, he, hend⟩))) ▸ Relation.EqvGen.refl _
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
  -- 4. Call `ChargeLattice.lemma_charge`!
  have hlc := cs.lemma_charge (by omega : 0 < d) hT hD hq ht0 ht1 hu_pos hclink_pos hr1 hrT hsmall_r
    (fun a b ha hb hdist => by
      obtain ⟨haH, hbH, hfl⟩ := hfree_link a b ha hb hdist
      exact ⟨haH, hbH, hfl.trans (quot_free_conn_ge_free ι ht0.le ht1.le hq ⟨a, haH⟩ ⟨b, hbH⟩)⟩)
  -- 5. Exact equality of `cs.G_H.fkProb cs.ξ_samp t q` and the conditional FK law on `H_e`.
  have hprob_eq : ∀ ω₀ : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e},
      cs.G_H.fkProb cs.ξ_samp t q (fun e => ω₀ (edgeEq e)) =
      (subEdgeGraph G_R H_e).fkProb (extPartition G_R ξ_R H_e η) t q ω₀ := by
    let πR : {x : Site d // x ∈ Box d R_ext} → V_ext ⊕ {x : Site d // x ∈ Box d R_ext} :=
      fun x => if hx : x.1 ∈ Box d a₁ then Sum.inl (π ⟨x.1, hx⟩) else Sum.inr x
    -- Use `hξ_agree` directly on `H`-vertices via `fkEventProb_quot_eq_sub`!
    let W := {w : V_ext ⊕ {x : Site d // x ∈ Box d R_ext} // ∃ x, πR x = w}
    let πW : {x : Site d // x ∈ Box d R_ext} → W := fun x => ⟨πR x, ⟨x, rfl⟩⟩
    have hξ_agree : ∀ u v : {x : Site d // x ∈ Box d R_ext},
        (∃ e ∈ H_e, G_R.src e = u ∨ G_R.dst e = u) →
        (∃ e ∈ H_e, G_R.src e = v ∨ G_R.dst e = v) →
        (∀ hu : u.1 ∈ Box d a₁, ∀ hv : v.1 ∈ Box d a₁,
          cs.ξ_samp.r (π ⟨u.1, hu⟩) (π ⟨v.1, hv⟩) ↔
          G_R.connRel ξ_R η_noH_R u v) := by
      intro u v hu hv hu_a1 hv_a1
      have hu_H : u.1 ∈ H := by
        obtain ⟨e, he, h1 | h2⟩ := hu
        · have heH := (Finset.mem_filter.mp he).2
          exact (congrArg Subtype.val h1) ▸ (Finset.mem_product.mp (Finset.mem_filter.mp heH).1).1
        · have heH := (Finset.mem_filter.mp he).2
          exact (congrArg Subtype.val h2) ▸ (Finset.mem_filter.mp heH).2
      have hv_H : v.1 ∈ H := by
        obtain ⟨e, he, h1 | h2⟩ := hv
        · have heH := (Finset.mem_filter.mp he).2
          exact (congrArg Subtype.val h1) ▸ (Finset.mem_product.mp (Finset.mem_filter.mp heH).1).1
        · have heH := (Finset.mem_filter.mp he).2
          exact (congrArg Subtype.val h2) ▸ (Finset.mem_filter.mp heH).2
      have hlift_S : ∀ p r : {x : Site d // x ∈ Box d a₁}, S_ext.r p r →
          G_R.connRel ξ_R η_noH_R ⟨p.1, Box_subset_Box_lat (by omega) p.2⟩ ⟨r.1, Box_subset_Box_lat (by omega) r.2⟩ := by
        intro p r hpr; induction hpr with
        | rel a b hab =>
          rcases hab with rfl | ⟨e, he, hend⟩; exact Relation.EqvGen.refl _
          have hnotH : (⟨e.1, annEdges_sub_Box (by omega) e.2⟩ : {e // e ∈ inducedEdges (Box d R_ext)}) ∉ H_e := by
            intro hmem; have : e ∈ H_ea := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2⟩
            dsimp only [η_noH_a] at he; rw [if_pos this] at he; cases he
          refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, annEdges_sub_Box (by omega) e.2⟩, ?_, ?_⟩)
          · have hnotHa : e ∉ H_ea := fun hm => hnotH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
            have he' : η_noH_a e = true := he
            dsimp only [η_noH_a] at he'; rw [if_neg hnotHa] at he'
            dsimp only [η_noH_R]; rw [if_neg hnotH]; exact he'
          · rcases hend with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Box d a₁} => z.1) h1'),
                Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Box d a₁} => z.1) h2')⟩
            · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Box d a₁} => z.1) h1'),
                Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Box d a₁} => z.1) h2')⟩
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
      constructor
      · rintro (heq | ⟨_, _, u', v', hu', hv', hcr⟩)
        · exact hlift_S ⟨u.1, hu_a1⟩ ⟨v.1, hv_a1⟩ (Quotient.exact heq)
        · exact Relation.EqvGen.trans _ _ _ (hlift_S ⟨u.1, hu_a1⟩ u' (Quotient.exact hu'.symm))
            (Relation.EqvGen.trans _ _ _ hcr (hlift_S v' ⟨v.1, hv_a1⟩ (Quotient.exact hv')))
      · intro hcr
        by_cases hsame : π ⟨u.1, hu_a1⟩ = π ⟨v.1, hv_a1⟩
        · exact Or.inl hsame
        · have hhit_lbl : ∀ w : {x : Site d // x ∈ Box d R_ext}, (hw_H : w.1 ∈ H) →
              (hw_a1 : w.1 ∈ Box d a₁) →
              (∃ y : {p : Site d // p ∈ Box d R_ext}, (y.1 ∈ Box d a₀ ∨ y.1 ∉ Box d a₁) ∧
                G_R.connRel freePartition η_noH_R w y) →
              π ⟨w.1, hw_a1⟩ ∈ labels := fun w hw_H hw_a1 ⟨y, hy_out, hfree⟩ => by
            obtain ⟨m_w, hconn_w, hside⟩ := walk_from_mid_to_outside_hits_mark h01 h12 h23 (by omega)
              η_noH_R (hstrict w.1 hw_H) w.2 hy_out hfree
            have hres_eq : resAnnCfg (by omega : a₁ ≤ R_ext) η_noH_R = η_noH_a := by
              funext e; dsimp only [resAnnCfg, η_noH_R, η_noH_a]
              by_cases hh : e.1 ∈ inducedEdges H
              · have h1 : (⟨e.1, annEdges_sub_Box (by omega) e.2⟩ : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) ∈ H_e :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
                have h2 : e ∈ H_ea := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
                rw [if_pos h1, if_pos h2]
              · have h1 : (⟨e.1, annEdges_sub_Box (by omega) e.2⟩ : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) ∉ H_e :=
                  fun hm => hh (Finset.mem_filter.mp hm).2
                have h2 : e ∉ H_ea := fun hm => hh (Finset.mem_filter.mp hm).2
                rw [if_neg h1, if_neg h2]
            have hconn_w' : (annGraph d a₀ a₁).connRel freePartition η_noH_a ⟨w.1, hw_a1⟩ m_w := by
              rw [← hres_eq]; exact hconn_w
            have hex_mark : ∃ m ∈ marks, m_w ∈ markVerts m := by
              rcases hside with ⟨u0, hu0, hw1, hcL⟩ | ⟨u0, hu0, hw2, hcR⟩
              · have hcL' : (annGraph d a₀ b₁).connRel freePartition
                    (fun e => resAnnCfg (by omega : a₁ ≤ R_ext) η ⟨e.1, annEdges_mono le_rfl (h12.le.trans h23.le) e.2⟩)
                    u0 ⟨m_w.1, (mem_innerBoundary_Box_iff.mp hw1).1⟩ :=
                  connRel_mono_cfg _ freePartition (fun e he => by
                    dsimp only [resAnnCfg, η_noH_R] at he ⊢
                    split_ifs at he; exact he) hcL
                refine ⟨Sum.inl ((Finset.univ.filter fun p : {p // p ∈ Box d b₁} =>
                  (annGraph d a₀ b₁).connRel freePartition
                    (fun e => resAnnCfg (by omega : a₁ ≤ R_ext) η ⟨e.1, annEdges_mono le_rfl (h12.le.trans h23.le) e.2⟩) u0 p).image
                  fun p => ⟨p.1, Box_subset_Box_lat (h12.le.trans h23.le) p.2⟩), ?_, ?_⟩
                · unfold marks sideMarks; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, ?_, rfl⟩)
                  unfold sideLeftClasses; refine Finset.mem_image.mpr ⟨u0,
                    (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_image.mpr ⟨⟨u0.1, hu0⟩, Finset.mem_attach _ _, rfl⟩,
                      ⟨⟨m_w.1, (mem_innerBoundary_Box_iff.mp hw1).1⟩, hw1, hcL'⟩⟩, ?_⟩
                  ext z; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                · exact Finset.mem_image.mpr ⟨⟨m_w.1, (mem_innerBoundary_Box_iff.mp hw1).1⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcL'⟩, rfl⟩
              · have hcR' : (annGraph d b₂ a₁).connRel freePartition
                    (fun e => resAnnCfg (by omega : a₁ ≤ R_ext) η ⟨e.1, annEdges_mono (h01.le.trans h12.le) le_rfl e.2⟩)
                    m_w u0 :=
                  connRel_mono_cfg _ freePartition (fun e he => by
                    dsimp only [resAnnCfg, η_noH_R] at he ⊢
                    split_ifs at he; exact he) hcR
                refine ⟨Sum.inr (Finset.univ.filter fun p : {p // p ∈ Box d a₁} =>
                  (annGraph d b₂ a₁).connRel freePartition
                    (fun e => resAnnCfg (by omega : a₁ ≤ R_ext) η ⟨e.1, annEdges_mono (h01.le.trans h12.le) le_rfl e.2⟩) m_w p), ?_, ?_⟩
                · unfold marks sideMarks; refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, ?_, rfl⟩)
                  unfold sideRightClasses; refine Finset.mem_image.mpr ⟨m_w,
                    (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_image.mpr ⟨⟨m_w.1, hw2⟩, Finset.mem_attach _ _, rfl⟩,
                      ⟨u0, hu0, hcR'⟩⟩, ?_⟩
                  ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩
            obtain ⟨m, hm, hmw⟩ := hex_mark
            have hcl : Quotient.mk S_ext ⟨w.1, hw_a1⟩ = classOf m hm :=
              (Quotient.sound hconn_w').trans (hclassOf_eq m hm m_w hmw)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨⟨m, hm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcl.symm⟩⟩⟩
          have hlbl_pair : π ⟨u.1, hu_a1⟩ ∈ labels ∧ π ⟨v.1, hv_a1⟩ ∈ labels := by
            rcases connRel_wired_imp_free_or_bdy η_noH_R hcr with hf | ⟨⟨yu, hyub, hfu⟩, ⟨yv, hyvb, hfv⟩⟩
            · have hex_out : ∃ y : {p : Site d // p ∈ Box d R_ext}, (y.1 ∈ Box d a₀ ∨ y.1 ∉ Box d a₁) ∧
                  G_R.connRel freePartition η_noH_R u y := by
                by_contra hno; push Not at hno
                have havoid : ∀ y : {p : Site d // p ∈ Box d R_ext},
                    G_R.connRel freePartition η_noH_R u y → y.1 ∈ Box d a₁ ∧ y.1 ∉ Box d a₀ := fun y hy => by
                  by_contra hbad
                  exact hno y (by by_cases h0 : y.1 ∈ Box d a₀; exact Or.inl h0; exact Or.inr fun h1 => hbad ⟨h1, h0⟩) hy
                have hann := ann_conn_of_avoid_outside (by omega : a₁ ≤ R_ext) η_noH_R havoid hf
                have hres_eq : resAnnCfg (by omega : a₁ ≤ R_ext) η_noH_R = η_noH_a := by
                  funext e; dsimp only [resAnnCfg, η_noH_R, η_noH_a]
                  by_cases hh : e.1 ∈ inducedEdges H
                  · have h1 : (⟨e.1, annEdges_sub_Box (by omega) e.2⟩ : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) ∈ H_e :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
                    have h2 : e ∈ H_ea := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
                    rw [if_pos h1, if_pos h2]
                  · have h1 : (⟨e.1, annEdges_sub_Box (by omega) e.2⟩ : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) ∉ H_e :=
                      fun hm => hh (Finset.mem_filter.mp hm).2
                    have h2 : e ∉ H_ea := fun hm => hh (Finset.mem_filter.mp hm).2
                    rw [if_neg h1, if_neg h2]
                rw [hres_eq] at hann
                exact hsame (Quotient.sound hann)
              obtain ⟨y, hy_out, hfu⟩ := hex_out
              exact ⟨hhit_lbl u hu_H hu_a1 ⟨y, hy_out, hfu⟩,
                     hhit_lbl v hv_H hv_a1 ⟨y, hy_out, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hf) hfu⟩⟩
            · have hout_b : ∀ y : {p // p ∈ Box d R_ext}, y.1 ∈ innerBoundary (Box d R_ext) → y.1 ∉ Box d a₁ :=
                fun y hy hin => by
                  obtain ⟨j, hj | hj⟩ := (mem_innerBoundary_Box_iff.mp hy).2 <;>
                    have := mem_Box_iff.mp hin j <;> omega
              exact ⟨hhit_lbl u hu_H hu_a1 ⟨yu, Or.inr (hout_b yu hyub), hfu⟩,
                     hhit_lbl v hv_H hv_a1 ⟨yv, Or.inr (hout_b yv hyvb), hfv⟩⟩
          exact Or.inr ⟨hlbl_pair.1, hlbl_pair.2, ⟨u.1, hu_a1⟩, ⟨v.1, hv_a1⟩, rfl, rfl, hcr⟩
    -- Apply `fkEventProb_quot_eq_sub` to the singleton event `{ω₀}` using `πW`!
    intro ω₀
    let ξ_W : Setoid W :=
      ⟨fun a b => match a.1, b.1 with
        | Sum.inl x, Sum.inl y => cs.ξ_samp.r x y
        | Sum.inr x, Sum.inr y => x = y
        | _, _ => False,
       ⟨fun a => by rcases a with ⟨x | x, _⟩; exact cs.ξ_samp.refl x; rfl,
        fun {a b} h => by
          rcases a with ⟨x | x, _⟩ <;> rcases b with ⟨y | y, _⟩
          · exact cs.ξ_samp.symm h
          · exact h.elim
          · exact h.elim
          · exact h.symm,
        fun {a b c} h1 h2 => by
          rcases a with ⟨x | x, _⟩ <;> rcases b with ⟨y | y, _⟩ <;> rcases c with ⟨z | z, _⟩
          · exact cs.ξ_samp.trans h1 h2
          · exact h2.elim
          · exact h1.elim
          · exact h1.elim
          · exact h1.elim
          · exact h2.elim
          · exact h2.elim
          · exact h1.trans h2⟩⟩
    have hev := fkEventProb_quot_eq_sub G_R ξ_R H_e πW (fun w => let ⟨x, hx⟩ := w.2; ⟨x, Subtype.ext hx⟩)
      η ξ_W
      (fun u v hu hv => by
        have hu_a1 : u.1 ∈ Box d a₁ := hH_sub_a1 (by
          obtain ⟨e, he, h1 | h2⟩ := hu
          · exact (congrArg Subtype.val h1) ▸ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).1).1
          · exact (congrArg Subtype.val h2) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2)
        have hv_a1 : v.1 ∈ Box d a₁ := hH_sub_a1 (by
          obtain ⟨e, he, h1 | h2⟩ := hv
          · exact (congrArg Subtype.val h1) ▸ (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).1).1
          · exact (congrArg Subtype.val h2) ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2)
        change ξ_W.r (πW u) (πW v) ↔ _
        have hpu : (πW u).1 = Sum.inl (π ⟨u.1, hu_a1⟩) := by dsimp only [πW, πR]; exact dif_pos hu_a1
        have hpv : (πW v).1 = Sum.inl (π ⟨v.1, hv_a1⟩) := by dsimp only [πW, πR]; exact dif_pos hv_a1
        change (match (πW u).1, (πW v).1 with | Sum.inl x, Sum.inl y => cs.ξ_samp.r x y | Sum.inr x, Sum.inr y => x = y | _, _ => False) ↔ _
        rw [hpu, hpv]
        exact hξ_agree u v hu hv hu_a1 hv_a1)
      ht0 ht1 hq0 (fun ω => ω = ω₀)
    -- Push `cs.G_H.fkProb cs.ξ_samp` through the injective embedding `Sum.inl` onto `W`!
    have hcomp_inl : ∀ ω₀' : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e},
        (⟨fun e => πW (G_R.src e.1), fun e => πW (G_R.dst e.1)⟩ : FinGraph W _).fkProb ξ_W t q ω₀' =
        cs.G_H.fkProb cs.ξ_samp t q (fun (e : {e : LatticeEdge d // e ∈ inducedEdges H}) => ω₀' (edgeEq e)) := by
      intro ω₀'; let G_q : FinGraph W {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e} :=
        ⟨fun e => πW (G_R.src e.1), fun e => πW (G_R.dst e.1)⟩
      let c_out : ℕ := Fintype.card {w : W // ∀ x : V_ext, w.1 ≠ Sum.inl x}
      have hsrc_inl : ∀ e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e},
          (πW (G_R.src e.1)).1 = Sum.inl (π ⟨e.1.1.1, hH_sub_a1 (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).1).1⟩) := by
        intro e; dsimp only [πW, πR]; exact dif_pos (hH_sub_a1 (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).1).1)
      have hdst_inl : ∀ e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e},
          (πW (G_R.dst e.1)).1 = Sum.inl (π ⟨stepPos e.1.1.1 e.1.1.2, hH_sub_a1 (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).2⟩) := by
        intro e; dsimp only [πW, πR]; exact dif_pos (hH_sub_a1 (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).2)
      have hinl_mem : ∀ x : V_ext, ∃ u : {u : Site d // u ∈ Box d R_ext}, πR u = Sum.inl x := by
        intro x; obtain ⟨v, rfl⟩ := Quotient.exists_rep x
        refine ⟨⟨v.1, Box_subset_Box_lat (by omega) v.2⟩, ?_⟩
        dsimp only [πR]; exact dif_pos v.2
      have hrel_iff_inl : ∀ (ω' : Config _) (a b : V_ext),
          G_q.connRel ξ_W ω' ⟨Sum.inl a, hinl_mem a⟩ ⟨Sum.inl b, hinl_mem b⟩ ↔
          cs.G_H.connRel cs.ξ_samp (fun e => ω' (edgeEq e)) a b := by
        intro ω' a b; constructor
        · intro h
          have haux : ∀ w1 w2 : W, G_q.connRel ξ_W ω' w1 w2 →
              ∀ x y : V_ext, w1.1 = Sum.inl x → w2.1 = Sum.inl y →
              cs.G_H.connRel cs.ξ_samp (fun e => ω' (edgeEq e)) x y := by
            intro w1 w2 hw; induction hw with
            | rel u v huv =>
              intro x y hx hy
              rcases huv with hξ | ⟨e, he, hend⟩
              · exact Relation.EqvGen.rel x y (Or.inl (by
                  change (match u.1, v.1 with | Sum.inl a, Sum.inl b => cs.ξ_samp.r a b | Sum.inr a, Sum.inr b => a = b | _, _ => False) at hξ
                  rwa [hx, hy] at hξ))
              · have hs := hsrc_inl e; have hd := hdst_inl e
                refine Relation.EqvGen.rel x y (Or.inr ⟨edgeEq.symm e, by simpa using he, ?_⟩)
                rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Sum.inl.inj (by have := congrArg Subtype.val h1; rw [hs, hx] at this; exact this),
                    Sum.inl.inj (by have := congrArg Subtype.val h2; rw [hd, hy] at this; exact this)⟩
                · exact Or.inr ⟨Sum.inl.inj (by have := congrArg Subtype.val h1; rw [hs, hy] at this; exact this),
                    Sum.inl.inj (by have := congrArg Subtype.val h2; rw [hd, hx] at this; exact this)⟩
            | refl _ => intro x y hx hy; cases Sum.inl.inj (hx.symm.trans hy); exact Relation.EqvGen.refl x
            | symm _ _ _ ih => intro x y hx hy; exact Relation.EqvGen.symm _ _ (ih y x hy hx)
            | trans _ w _ _ _ i1 i2 =>
              intro x y hx hy
              have hwinl : ∃ z : V_ext, w.1 = Sum.inl z := by
                have hreach : ∀ a b : W, G_q.connRel ξ_W ω' a b → ((∃ z, a.1 = Sum.inl z) ↔ (∃ z, b.1 = Sum.inl z)) := by
                  intro a b hab; induction hab with
                  | rel u v huv =>
                    rcases huv with hξ | ⟨e, _, hend⟩
                    · rcases u with ⟨u | u, _⟩ <;> rcases v with ⟨v | v, _⟩
                      · exact Iff.intro (fun _ => ⟨v, rfl⟩) (fun _ => ⟨u, rfl⟩)
                      · exact hξ.elim
                      · exact hξ.elim
                      · exact Iff.intro (fun h => by rcases h with ⟨_, h'⟩; cases h') (fun h => by rcases h with ⟨_, h'⟩; cases h')
                    · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · have h1v : (πW (G_R.src e.1)).1 = u.1 := congrArg Subtype.val h1
                        have h2v : (πW (G_R.dst e.1)).1 = v.1 := congrArg Subtype.val h2
                        exact Iff.intro (fun _ => ⟨_, h2v.symm.trans (hdst_inl e)⟩) (fun _ => ⟨_, h1v.symm.trans (hsrc_inl e)⟩)
                      · have h1v : (πW (G_R.src e.1)).1 = v.1 := congrArg Subtype.val h1
                        have h2v : (πW (G_R.dst e.1)).1 = u.1 := congrArg Subtype.val h2
                        exact Iff.intro (fun _ => ⟨_, h1v.symm.trans (hsrc_inl e)⟩) (fun _ => ⟨_, h2v.symm.trans (hdst_inl e)⟩)
                  | refl _ => exact Iff.rfl
                  | symm _ _ _ ih => exact ih.symm
                  | trans _ _ _ _ _ i1' i2' => exact i1'.trans i2'
                exact (hreach _ _ ‹_›).mp ⟨x, hx⟩
              obtain ⟨z, hz⟩ := hwinl
              exact Relation.EqvGen.trans _ _ _ (i1 x z hx hz) (i2 z y hz hy)
          exact haux _ _ h a b rfl rfl
        · intro h; induction h with
          | rel x y hxy =>
            rcases hxy with hξ | ⟨e, he, hend⟩
            · exact Relation.EqvGen.rel _ _ (Or.inl hξ)
            · have hs := hsrc_inl (edgeEq e); have hd := hdst_inl (edgeEq e)
              refine Relation.EqvGen.rel _ _ (Or.inr ⟨edgeEq e, he, ?_⟩)
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (hs.trans (congrArg Sum.inl h1)), Subtype.ext (hd.trans (congrArg Sum.inl h2))⟩
              · exact Or.inr ⟨Subtype.ext (hs.trans (congrArg Sum.inl h1)), Subtype.ext (hd.trans (congrArg Sum.inl h2))⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
      have hrel_inr : ∀ (ω' : Config _) (w1 w2 : W), (∀ x : V_ext, w1.1 ≠ Sum.inl x) →
          (G_q.connRel ξ_W ω' w1 w2 ↔ w1 = w2) := by
        intro ω' w1 w2 hnot; constructor
        · intro h
          have haux : ∀ a b : W, G_q.connRel ξ_W ω' a b → ((∀ x, a.1 ≠ Sum.inl x) → a = b) := by
            intro a b hab; induction hab with
            | rel u v huv =>
              intro hu; rcases huv with hξ | ⟨e, _, hend⟩
              · rcases u with ⟨u | u, _⟩ <;> rcases v with ⟨v | v, _⟩
                · exact (hu u rfl).elim
                · exact hξ.elim
                · exact hξ.elim
                · exact Subtype.ext (congrArg Sum.inr hξ)
              · rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact (hu _ (by rw [← h1]; exact hsrc_inl e)).elim
                · exact (hu _ (by rw [← h2]; exact hdst_inl e)).elim
            | refl _ => intro _; rfl
            | symm _ _ _ ih =>
              intro hb; symm; apply ih; intro x hx
              have : ∀ a b : W, G_q.connRel ξ_W ω' a b → ((∀ z, a.1 ≠ Sum.inl z) ↔ (∀ z, b.1 ≠ Sum.inl z)) := by
                intro a b hab; induction hab with
                | rel u v huv =>
                  rcases huv with hξ | ⟨e, _, hend⟩
                  · rcases u with ⟨u | u, _⟩ <;> rcases v with ⟨v | v, _⟩
                    · exact Iff.intro (fun h => (h u rfl).elim) (fun h => (h v rfl).elim)
                    · exact hξ.elim
                    · exact hξ.elim
                    · exact Iff.intro (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                  · rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · have h1v : (πW (G_R.src e.1)).1 = u.1 := congrArg Subtype.val h1
                      have h2v : (πW (G_R.dst e.1)).1 = v.1 := congrArg Subtype.val h2
                      exact Iff.intro (fun h => (h _ (h1v.symm.trans (hsrc_inl e))).elim)
                                      (fun h => (h _ (h2v.symm.trans (hdst_inl e))).elim)
                    · have h1v : (πW (G_R.src e.1)).1 = v.1 := congrArg Subtype.val h1
                      have h2v : (πW (G_R.dst e.1)).1 = u.1 := congrArg Subtype.val h2
                      exact Iff.intro (fun h => (h _ (h2v.symm.trans (hdst_inl e))).elim)
                                      (fun h => (h _ (h1v.symm.trans (hsrc_inl e))).elim)
                | refl _ => exact Iff.rfl
                | symm _ _ _ i => exact i.symm
                | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
              exact (this _ _ ‹_›).mpr hb x hx
            | trans _ _ _ _ _ i1 i2 => intro ha; have h1 := i1 ha; rw [h1]; exact i2 (h1 ▸ ha)
          exact haux w1 w2 h hnot
        · intro heq; rw [heq]; exact Relation.EqvGen.refl _
      have hcomp_eq : ∀ ω', G_q.compCount ξ_W ω' = cs.G_H.compCount cs.ξ_samp (fun e => ω' (edgeEq e)) + c_out := by
        intro ω'; unfold compCount; rw [← Fintype.card_sum]
        refine Fintype.card_congr
          (Equiv.symm
            (Equiv.ofBijective
              (Sum.elim
                (Quotient.lift (fun x : V_ext => Quotient.mk (G_q.connSetoid ξ_W ω') ⟨Sum.inl x, hinl_mem x⟩)
                  (fun a b hab => Quotient.sound ((hrel_iff_inl ω' a b).mpr hab)))
                (fun w : {w : W // ∀ x : V_ext, w.1 ≠ Sum.inl x} => Quotient.mk (G_q.connSetoid ξ_W ω') w.1))
              ⟨?_, ?_⟩))
        · rintro (c1 | w1) (c2 | w2) heq
          · induction c1 using Quotient.ind; induction c2 using Quotient.ind
            exact congrArg Sum.inl (Quotient.sound ((hrel_iff_inl ω' _ _).mp (Quotient.exact heq)))
          · exfalso
            induction c1 using Quotient.ind with
            | _ x1 =>
              have hrel : G_q.connRel ξ_W ω' ⟨Sum.inl x1, hinl_mem x1⟩ w2.1 := Quotient.exact heq
              exact w2.2 x1 (congrArg Subtype.val ((hrel_inr ω' w2.1 _ w2.2).mp (Relation.EqvGen.symm _ _ hrel)))
          · exfalso
            induction c2 using Quotient.ind with
            | _ x2 =>
              have hrel : G_q.connRel ξ_W ω' w1.1 ⟨Sum.inl x2, hinl_mem x2⟩ := Quotient.exact heq
              exact w1.2 x2 (congrArg Subtype.val ((hrel_inr ω' w1.1 _ w1.2).mp hrel))
          · exact congrArg Sum.inr (Subtype.ext ((hrel_inr ω' w1.1 w2.1 w1.2).mp (Quotient.exact heq)))
        · intro c; induction c using Quotient.ind with
          | _ w =>
            by_cases hin : ∃ x : V_ext, w.1 = Sum.inl x
            · obtain ⟨x, hx⟩ := hin
              exact ⟨Sum.inl (Quotient.mk _ x), congrArg (Quotient.mk _) (Subtype.ext hx.symm)⟩
            · push Not at hin; exact ⟨Sum.inr ⟨w, hin⟩, rfl⟩
      unfold fkProb fkWeight fkZ
      have hZ : G_q.fkZ ξ_W t q = cs.G_H.fkZ cs.ξ_samp t q * q ^ c_out := by
        unfold fkZ; rw [Finset.sum_mul]
        exact Finset.sum_bij (fun ω' _ => fun e => ω' (edgeEq e))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by funext e; simpa using congrFun h (edgeEq.symm e))
          (fun ω _ => ⟨fun e => ω (edgeEq.symm e), Finset.mem_univ _, by funext e; simp⟩)
          (fun ω' _ => by
            unfold fkWeight; rw [hcomp_eq ω', pow_add]
            have ho' : openCount ω' = openCount (fun e => ω' (edgeEq e)) :=
              Finset.card_bij (fun e _ => edgeEq.symm e)
                (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩)
                (fun _ _ _ _ h => edgeEq.symm.injective h)
                (fun e he => ⟨edgeEq e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, edgeEq.symm_apply_apply e⟩)
            have hc' : closedCount ω' = closedCount (fun e => ω' (edgeEq e)) :=
              Finset.card_bij (fun e _ => edgeEq.symm e)
                (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩)
                (fun _ _ _ _ h => edgeEq.symm.injective h)
                (fun e he => ⟨edgeEq e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, edgeEq.symm_apply_apply e⟩)
            rw [ho', hc']; ring)
      have ho : openCount ω₀' = openCount (fun e => ω₀' (edgeEq e)) :=
        Finset.card_bij (fun e _ => edgeEq.symm e)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => edgeEq.symm.injective h)
          (fun e he => ⟨edgeEq e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, edgeEq.symm_apply_apply e⟩)
      have hc : closedCount ω₀' = closedCount (fun e => ω₀' (edgeEq e)) :=
        Finset.card_bij (fun e _ => edgeEq.symm e)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => edgeEq.symm.injective h)
          (fun e he => ⟨edgeEq e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, edgeEq.symm_apply_apply e⟩)
      change G_q.fkWeight ξ_W t q ω₀' / G_q.fkZ ξ_W t q = _
      unfold fkWeight; rw [hcomp_eq ω₀', ho, hc, pow_add, hZ]
      have hZ_ne : cs.G_H.fkZ cs.ξ_samp t q ≠ 0 := (cs.G_H.fkZ_pos cs.ξ_samp ht0 ht1 hq0).ne'
      have hq_ne : q ^ c_out ≠ 0 := by positivity
      show (t ^ openCount (fun e => ω₀' (edgeEq e)) * (1 - t) ^ closedCount (fun e => ω₀' (edgeEq e)) *
            (q ^ cs.G_H.compCount cs.ξ_samp (fun e => ω₀' (edgeEq e)) * q ^ c_out)) /
            (cs.G_H.fkZ cs.ξ_samp t q * q ^ c_out) =
           (t ^ openCount (fun e => ω₀' (edgeEq e)) * (1 - t) ^ closedCount (fun e => ω₀' (edgeEq e)) *
            q ^ cs.G_H.compCount cs.ξ_samp (fun e => ω₀' (edgeEq e))) /
            cs.G_H.fkZ cs.ξ_samp t q
      field_simp [hq_ne, hZ_ne]
    have hev' : (⟨fun e => πW (G_R.src e.1), fun e => πW (G_R.dst e.1)⟩ : FinGraph W _).fkProb ξ_W t q ω₀ =
        (subEdgeGraph G_R H_e).fkProb (extPartition G_R ξ_R H_e η) t q ω₀ := by
      unfold fkEventProb at hev
      have hsing : ∀ (inst : DecidablePred (· = ω₀))
          (f : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e} → ℝ),
          (∑ x : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e},
            @ite ℝ (x = ω₀) (inst x) (f x) 0) = f ω₀ := fun inst f => by
        refine (Finset.sum_eq_single ω₀ (fun x _ hx => ?_) (fun h => (h (Finset.mem_univ ω₀)).elim)).trans ?_
        · cases h : inst x with | isFalse _ => rfl | isTrue ht => exact (hx ht).elim
        · cases h : inst ω₀ with | isFalse hf => exact (hf rfl).elim | isTrue _ => rfl
      exact (hsing _ _).symm.trans (hev.trans (hsing _ _))
    exact (hcomp_inl ω₀).symm.trans hev'
  -- 6. Match `cs.fFun`, `cs.numDefective`, and `cs.eventLH` to the conclusion.
  have hcov_imp_LH : ∀ ω₀ : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e},
      ¬ covFail (spliceCfg H_e ω₀ η) → cs.eventLH (fun e => ω₀ (edgeEq e)) := by
    intro ω₀ hncov w hw
    have hw_in_H : w ∈ H := by
      rw [mem_translateRegion_iff, mem_Box_iff] at hw ⊢; intro i
      have hi := hw i; simp only [Pi.sub_apply] at hi ⊢; constructor <;> omega
    have hwN : translateRegion w (Box d N) ⊆ Box d R_ext := fun p hp => by
      rw [mem_translateRegion_iff, mem_Box_iff] at hp; rw [mem_Box_iff]; intro j
      have h1 := hp j; have h2 := mem_Box_iff.mp (hstrict w hw_in_H).1 j
      simp only [Pi.sub_apply] at h1; constructor <;> omega
    dsimp only [covFail] at hncov; push Not at hncov
    have hcnt := hncov w hw hwN
    refine hcnt.trans (Nat.cast_le.mpr (Finset.card_le_card fun a ha => ?_))
    rcases Finset.mem_filter.mp ha with ⟨har, ha_arm⟩
    have ha_H : a ∈ H := by
      rw [mem_translateRegion_iff, mem_Box_iff] at hw har ⊢; intro j
      have h1 := hw j; have h2 := har j; simp only [Pi.sub_apply] at h1 h2 ⊢; constructor <;> omega
    obtain ⟨ha_in_wN, y, hyb, hcr⟩ := of_decide_eq_true ha_arm
    have hy_out : y.1 ∉ Box d a₁ := fun hin => by
      rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hyb
      obtain ⟨_, j, hj | hj⟩ := hyb
      · have := mem_Box_iff.mp (hstrict w hw_in_H).1 j
        have := mem_Box_iff.mp hin j; simp only [Pi.sub_apply] at hj; omega
      · have := mem_Box_iff.mp (hstrict w hw_in_H).1 j
        have := mem_Box_iff.mp hin j; simp only [Pi.sub_apply] at hj; omega
    have hcr_R : G_R.connRel freePartition (spliceCfg H_e ω₀ η)
        ⟨a, hH_sub_R ha_H⟩ ⟨y.1, hwN y.2⟩ :=
      connRel_resRegion_mono hwN (spliceCfg H_e ω₀ η) hcr
    obtain ⟨m_a, hconn_a, hside⟩ := walk_from_mid_to_outside_hits_mark h01 h12 h23 (by omega)
      (spliceCfg H_e ω₀ η) (hstrict a ha_H) (hH_sub_R ha_H) (Or.inr hy_out) hcr_R
    have hside_η : ∀ e : {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}, e.1 ∉ annEdges d b₁ b₂ →
        resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) (spliceCfg H_e ω₀ η) e =
        resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) η e := by
      intro e he
      have hnotH : (⟨e.1, annEdges_sub_Box (by omega : a₁ ≤ R_ext) e.2⟩ : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) ∉ H_e :=
        fun hm => he (hH_e_mid (Finset.mem_filter.mp hm).2)
      exact dif_neg hnotH
    have hmark_ex : ∃ m ∈ marks, m_a ∈ markVerts m := by
      rcases hside with ⟨u0, hu0, hw1, hcL⟩ | ⟨u0, hu0, hw2, hcR⟩
      · have hnot_mid : ∀ e : {e : LatticeEdge d // e ∈ annEdges d a₀ b₁}, e.1 ∉ annEdges d b₁ b₂ := fun e =>
          Finset.disjoint_left.mp (annEdges_disjoint_of_le (a₀ := a₀) (a₁ := a₁) h12.le).1 e.2
        have hcL' : (annGraph d a₀ b₁).connRel freePartition
            (fun e => resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) η ⟨e.1, annEdges_mono le_rfl (h12.le.trans h23.le) e.2⟩)
            u0 ⟨m_a.1, (mem_innerBoundary_Box_iff.mp hw1).1⟩ :=
          connRel_mono_cfg _ freePartition (fun e he => by
            have h1 : resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) (spliceCfg H_e ω₀ η) ⟨e.1, annEdges_mono le_rfl (h12.le.trans h23.le) e.2⟩ = true := he
            rw [hside_η ⟨e.1, annEdges_mono le_rfl (h12.le.trans h23.le) e.2⟩ (hnot_mid e)] at h1
            exact h1) hcL
        let m_L : Finset {x : Site d // x ∈ Box d a₁} := (Finset.univ.filter fun p : {p // p ∈ Box d b₁} =>
          (annGraph d a₀ b₁).connRel freePartition
            (fun e => resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) η ⟨e.1, annEdges_mono le_rfl (h12.le.trans h23.le) e.2⟩) u0 p).image
          fun p => ⟨p.1, Box_subset_Box_lat (h12.le.trans h23.le) p.2⟩
        refine ⟨Sum.inl m_L, ?_, Finset.mem_image.mpr ⟨⟨m_a.1, (mem_innerBoundary_Box_iff.mp hw1).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcL'⟩, rfl⟩⟩
        unfold marks sideMarks
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m_L, ?_, rfl⟩)
        unfold sideLeftClasses
        refine Finset.mem_image.mpr ⟨u0, (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨?_, ⟨⟨m_a.1, (mem_innerBoundary_Box_iff.mp hw1).1⟩, hw1, hcL'⟩⟩, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨u0.1, hu0⟩, Finset.mem_attach _ _, rfl⟩
      · have hnot_mid : ∀ e : {e : LatticeEdge d // e ∈ annEdges d b₂ a₁}, e.1 ∉ annEdges d b₁ b₂ := fun e =>
          Finset.disjoint_right.mp (annEdges_disjoint_of_le (a₀ := a₀) (a₁ := a₁) h12.le).2.1 e.2
        have hcR' : (annGraph d b₂ a₁).connRel freePartition
            (fun e => resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) η ⟨e.1, annEdges_mono (h01.le.trans h12.le) le_rfl e.2⟩)
            m_a u0 :=
          connRel_mono_cfg _ freePartition (fun e he => by
            have h1 : resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) (spliceCfg H_e ω₀ η) ⟨e.1, annEdges_mono (h01.le.trans h12.le) le_rfl e.2⟩ = true := he
            rw [hside_η ⟨e.1, annEdges_mono (h01.le.trans h12.le) le_rfl e.2⟩ (hnot_mid e)] at h1
            exact h1) hcR
        let m_R : Finset {x : Site d // x ∈ Box d a₁} := Finset.univ.filter fun p : {p // p ∈ Box d a₁} =>
          (annGraph d b₂ a₁).connRel freePartition
            (fun e => resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) η ⟨e.1, annEdges_mono (h01.le.trans h12.le) le_rfl e.2⟩) m_a p
        refine ⟨Sum.inr m_R, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩⟩
        unfold marks sideMarks
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m_R, ?_, rfl⟩)
        unfold sideRightClasses
        refine Finset.mem_image.mpr ⟨m_a, (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨?_, ⟨u0, hu0, hcR'⟩⟩, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨m_a.1, hw2⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨m, hm, hma⟩ := hmark_ex
    have hX_lbl : classOf m hm ∈ labels :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨⟨m, hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩⟩
    have hcs_cr := (hconn_iff (fun e => ω₀ (edgeEq e)) ⟨a, hH_sub_a1 ha_H⟩ m_a).mpr hconn_a
    rw [hclassOf_eq m hm m_a hma] at hcs_cr
    exact Finset.mem_filter.mpr ⟨har, decide_eq_true ⟨ha_H, classOf m hm, hX_lbl, hcs_cr⟩⟩
  have hdef_le : ∀ ω₀ : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e},
      parentDefCount (spliceCfg H_e ω₀ η) ≤ cs.numDefective (fun e => ω₀ (edgeEq e)) := by
    intro ω₀
    let ω_H := fun e => ω₀ (edgeEq e)
    let ω_a := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) (spliceCfg H_e ω₀ η)
    have hside_eq : ∀ (a : Site d), a ∈ H → (cs.isMarked ω_H a ↔
        ∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
          (annGraph d a₀ a₁).connRel freePartition ω_a ⟨a, ha⟩ v) := fun a haH => by
      constructor
      · rintro ⟨_, X, hX, hcr⟩
        obtain ⟨⟨m, hm⟩, hm_f⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hX).2
        have hcl : classOf m hm = X := (Finset.mem_filter.mp hm_f).2
        have hcr' : cs.G_H.connRel freePartition ω_H (cs.ι ⟨a, haH⟩) (classOf m hm) := by
          rw [hcl]; exact hcr
        exact ⟨hH_sub_a1 haH, m, hm, (hmark_ne m hm).choose, (hmark_ne m hm).choose_spec,
          (hconn_iff ω_H ⟨a, hH_sub_a1 haH⟩ (hmark_ne m hm).choose).mp (by
            rwa [hclassOf_eq m hm _ (hmark_ne m hm).choose_spec])⟩
      · rintro ⟨_, m, hm, v, hv, hcr⟩
        have hX_lbl : classOf m hm ∈ labels := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨⟨m, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩⟩
        have hcs := (hconn_iff ω_H ⟨a, hH_sub_a1 haH⟩ v).mpr hcr
        rw [hclassOf_eq m hm v hv] at hcs
        exact ⟨haH, classOf m hm, hX_lbl, hcs⟩
    have hLH_iff : cs.eventLH ω_H ↔
        ¬ ∃ w ∈ translateRegion z (Box d (10 * T)),
          (((translateRegion w (Box d r)).filter fun a => @Decidable.decide
            (∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
              (annGraph d a₀ a₁).connRel freePartition ω_a ⟨a, ha⟩ v) (Classical.propDecidable _) = true).card : ℝ) <
          u * ((translateRegion w (Box d r)).card : ℝ) := by
      unfold ChargeSetup.eventLH; push Not; refine forall₂_congr fun w hw => ?_
      have hcard_eq : ((translateRegion w (Box d r)).filter fun a =>
            @Decidable.decide (cs.isMarked ω_H a) (Classical.propDecidable _) = true).card =
          ((translateRegion w (Box d r)).filter fun a => @Decidable.decide
            (∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
              (annGraph d a₀ a₁).connRel freePartition ω_a ⟨a, ha⟩ v) (Classical.propDecidable _) = true).card := by
        congr 1; ext a; simp only [Finset.mem_filter]; refine and_congr_right fun har => ?_
        have haH : a ∈ H := by
          rw [mem_translateRegion_iff, mem_Box_iff] at hw har ⊢; intro j
          have := hw j; have := har j; simp only [Pi.sub_apply] at *; constructor <;> omega
        simp [hside_eq a haH]
      rw [hcard_eq]
    have hms_eq : sideMarks h01.le h12.le h23.le ω_a = marks := by
      unfold marks sideMarks
      have hext : ∀ e : {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}, e.1 ∉ annEdges d b₁ b₂ →
          ω_a e = resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) η e := fun e he => by
        dsimp only [ω_a, resAnnCfg, spliceCfg]
        exact dite_eq_right (show ¬ (⟨e.1, inducedEdges_mono (Box_subset_Box_lat (by omega : a₁ ≤ R_ext))
            (annEdges_sub_Box le_rfl e.2)⟩ : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) ∈ H_e
          from fun hm => he (hH_e_mid (Finset.mem_filter.mp hm).2))
      rw [sideLeftClasses_ext h01.le h12.le h23.le hext, sideRightClasses_ext h01.le h12.le h23.le hext]
    have hclass_map : ∀ m (hm : m ∈ marks),
        let C := parentMarkClass h01.le h12.le h23.le ω_a m
        let C' := cs.physClass ω_H (classOf m hm)
        (∑ Y ∈ C', cs.wt Y) = C.card ∧
        (∀ a ∈ H, (∃ ha : a ∈ Box d a₁, ∃ m' ∈ C, ∃ v ∈ markVerts m',
            (annGraph d a₀ a₁).connRel freePartition ω_a ⟨a, ha⟩ v) ↔
          (∃ ha : a ∈ H, ∃ Y ∈ C', cs.G_H.connRel freePartition ω_H (cs.ι ⟨a, ha⟩) Y)) := by
      intro m hm C C'
      have hmem_iff : ∀ m' (hm' : m' ∈ marks), m' ∈ C ↔ classOf m' hm' ∈ C' := fun m' hm' => by
        dsimp only [C, C', ChargeSetup.physClass, parentMarkClass]
        have hX_lbl : classOf m' hm' ∈ labels := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨⟨m', hm'⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩⟩
        constructor
        · intro hmem'
          obtain ⟨_, u, hu, v, hv, hcr⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hmem'
          have hcr' := (hconn_iff ω_H u v).mpr hcr
          rw [hclassOf_eq m hm u hu, hclassOf_eq m' hm' v hv] at hcr'
          exact Finset.mem_filter.mpr ⟨hX_lbl, hcr'⟩
        · intro hmem'
          have hcr := (Finset.mem_filter.mp hmem').2
          refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨by rwa [hms_eq], ?_⟩
          exact ⟨(hmark_ne m hm).choose, (hmark_ne m hm).choose_spec,
            (hmark_ne m' hm').choose, (hmark_ne m' hm').choose_spec,
            (hconn_iff ω_H _ _).mp (by
              rwa [hclassOf_eq m hm _ (hmark_ne m hm).choose_spec,
                   hclassOf_eq m' hm' _ (hmark_ne m' hm').choose_spec])⟩
      constructor
      · have hsum_wt : ∑ Y ∈ C', cs.wt Y = ∑ Y ∈ labels, if Y ∈ C' then wt Y else 0 := by
          rw [← Finset.sum_filter]
          have hC'_eq : C' = labels.filter (fun Y => Y ∈ C') :=
            Finset.ext fun Y => ⟨fun hY => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hY).1, hY⟩,
              fun hY => (Finset.mem_filter.mp hY).2⟩
          conv_lhs => rw [hC'_eq]
        rw [hsum_wt]
        have hcard_C : C.card = (marks.attach.filter fun m' => classOf m'.1 m'.2 ∈ C').card := by
          refine Finset.card_bij
            (fun m' hm' => ⟨m', by
              have h' := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm').1
              rwa [hms_eq] at h'⟩)
            (fun m' hm' => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
              (hmem_iff m' (by
                have h' := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm').1
                rwa [hms_eq] at h')).mp hm'⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun x hf => ⟨x.1, (hmem_iff x.1 x.2).mpr (Finset.mem_filter.mp hf).2, Subtype.ext rfl⟩)
        rw [hcard_C]
        have hsum_eq : (∑ Y ∈ labels, if Y ∈ C' then wt Y else 0) =
            (marks.attach.filter fun m' => classOf m'.1 m'.2 ∈ C').card := calc
          ∑ Y ∈ labels, (if Y ∈ C' then wt Y else 0)
              = ∑ Y ∈ (labels.filter fun Y => Y ∈ C'), wt Y := by rw [← Finset.sum_filter]
            _ = ∑ Y ∈ (labels.filter fun Y => Y ∈ C'), (marks.attach.filter fun m' => classOf m'.1 m'.2 = Y).card := rfl
            _ = (marks.attach.filter fun m' => classOf m'.1 m'.2 ∈ C').card := by
                have hfib := Finset.card_eq_sum_card_fiberwise
                  (f := fun m' : {m' // m' ∈ marks} => classOf m'.1 m'.2)
                  (s := marks.attach.filter fun m' => classOf m'.1 m'.2 ∈ C')
                  (t := labels.filter fun Y => Y ∈ C')
                  (fun m' hm' => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hm').2).1, (Finset.mem_filter.mp hm').2⟩)
                have hsum_eq' : ∑ Y ∈ (labels.filter fun Y => Y ∈ C'),
                      (marks.attach.filter fun m' => classOf m'.1 m'.2 = Y).card =
                    ∑ Y ∈ (labels.filter fun Y => Y ∈ C'),
                      ((marks.attach.filter fun m' => classOf m'.1 m'.2 ∈ C').filter fun m' => classOf m'.1 m'.2 = Y).card := by
                  refine Finset.sum_congr rfl fun Y hY => ?_
                  congr 1; ext m'; simp only [Finset.mem_filter]; constructor
                  · rintro ⟨hm', heq⟩; exact ⟨⟨hm', heq.symm ▸ (Finset.mem_filter.mp hY).2⟩, heq⟩
                  · rintro ⟨⟨hm', _⟩, heq⟩; exact ⟨hm', heq⟩
                exact hsum_eq'.trans hfib.symm
        exact_mod_cast hsum_eq
      · intro a haH; constructor
        · rintro ⟨_, m', hm'C, v, hv, hcr⟩
          have hm'_m : m' ∈ marks := by
            have := ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm'C).1
            rwa [hms_eq] at this
          refine ⟨haH, classOf m' hm'_m, (hmem_iff m' hm'_m).mp hm'C, ?_⟩
          have := (hconn_iff ω_H ⟨a, hH_sub_a1 haH⟩ v).mpr hcr
          rwa [hclassOf_eq m' hm'_m v hv] at this
        · rintro ⟨_, Y, hYC', hcr⟩
          obtain ⟨⟨m', hm'⟩, hm'f⟩ := Finset.card_pos.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hYC').1).2
          have hcl : classOf m' hm' = Y := (Finset.mem_filter.mp hm'f).2
          have hcr' : cs.G_H.connRel freePartition ω_H (cs.ι ⟨a, haH⟩) (classOf m' hm') := by
            rw [hcl]; exact hcr
          exact ⟨hH_sub_a1 haH, m', (hmem_iff m' hm').mpr (by rw [hcl]; exact hYC'),
            (hmark_ne m' hm').choose, (hmark_ne m' hm').choose_spec,
            (hconn_iff ω_H ⟨a, hH_sub_a1 haH⟩ _).mp (by
              rwa [hclassOf_eq m' hm' _ (hmark_ne m' hm').choose_spec])⟩
    have hmem_lbl : ∀ m' (hm' : m' ∈ marks), classOf m' hm' ∈ labels := fun m' hm' =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.card_pos.mpr ⟨⟨m', hm'⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩⟩
    let isDefP (C : Finset (Finset {x : Site d // x ∈ Box d a₁} ⊕ Finset {x : Site d // x ∈ Box d a₁})) : Prop :=
      C.card ≤ D ∧
      (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
        ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ω_a ⟨a, ha⟩ v) ∧
      ((∃ w ∈ translateRegion z (Box d (10 * T)),
          (((translateRegion w (Box d r)).filter fun a => @Decidable.decide
            (∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
              (annGraph d a₀ a₁).connRel freePartition ω_a ⟨a, ha⟩ v) (Classical.propDecidable _) = true).card : ℝ) <
          u * ((translateRegion w (Box d r)).card : ℝ)) ∨
       ∃ c ∈ testCubes,
         let Tc := translateRegion c (Box d (2 * T))
         let mk := Tc.filter fun a => @Decidable.decide
           (∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
             (annGraph d a₀ a₁).connRel freePartition ω_a ⟨a, ha⟩ v) (Classical.propDecidable _) = true
         let inC := Tc.filter fun a => @Decidable.decide
           (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
             (annGraph d a₀ a₁).connRel freePartition ω_a ⟨a, ha⟩ v) (Classical.propDecidable _) = true
         2 * inC.card ≤ mk.card)
    have hdef_card : ((marks.image (parentMarkClass h01.le h12.le h23.le ω_a)).filter
          (fun C => @Decidable.decide (isDefP C) (Classical.propDecidable _) = true)).card ≤
        ((cs.labels.image (fun X => cs.physClass ω_H X)).filter
          (fun C' => @Decidable.decide (cs.isDefectiveClass ω_H C') (Classical.propDecidable _) = true)).card := by
      let mapC (C : Finset _) : Finset V_ext :=
        if h : ∃ m ∈ marks, parentMarkClass h01.le h12.le h23.le ω_a m = C then
          cs.physClass ω_H (classOf h.choose h.choose_spec.1)
        else ∅
      have hinj : Set.InjOn mapC ↑((marks.image (parentMarkClass h01.le h12.le h23.le ω_a)).filter
          (fun C => @Decidable.decide (isDefP C) (Classical.propDecidable _) = true)) := by
        intro C₁ h₁ C₂ h₂ heq
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h₁).1 with ⟨m₁, hm₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h₂).1 with ⟨m₂, hm₂, rfl⟩
        have hx1 : ∃ m ∈ marks, parentMarkClass h01.le h12.le h23.le ω_a m = parentMarkClass h01.le h12.le h23.le ω_a m₁ := ⟨m₁, hm₁, rfl⟩
        have hx2 : ∃ m ∈ marks, parentMarkClass h01.le h12.le h23.le ω_a m = parentMarkClass h01.le h12.le h23.le ω_a m₂ := ⟨m₂, hm₂, rfl⟩
        dsimp only [mapC] at heq; rw [dif_pos hx1, dif_pos hx2] at heq
        have hrel_phys : cs.G_H.connRel freePartition ω_H (classOf hx1.choose hx1.choose_spec.1) (classOf hx2.choose hx2.choose_spec.1) := by
          have hmem : classOf hx2.choose hx2.choose_spec.1 ∈ cs.physClass ω_H (classOf hx2.choose hx2.choose_spec.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨⟨hx2.choose, hx2.choose_spec.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩⟩, Relation.EqvGen.refl _⟩
          rw [← heq] at hmem; exact (Finset.mem_filter.mp hmem).2
        have hrel_a := (hconn_iff ω_H _ _).mp hrel_phys
        rw [← hx1.choose_spec.2, ← hx2.choose_spec.2]
        ext m'; unfold parentMarkClass; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hm', u, hu, v, hv, hcr⟩ => ⟨hm',
            (hmark_ne hx2.choose hx2.choose_spec.1).choose, (hmark_ne hx2.choose hx2.choose_spec.1).choose_spec,
            v, hv, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrel_a) (Relation.EqvGen.trans _ _ _
              (connRel_mono_cfg _ freePartition (fun e he => by
                dsimp only [ω_a, resAnnCfg, spliceCfg] at he ⊢
                by_cases hh : e ∈ H_ea
                · rw [ite_eq_left hh] at he; cases he
                · rw [ite_eq_right hh] at he
                  have hnot : (⟨e.1, inducedEdges_mono (Box_subset_Box_lat (by omega : a₁ ≤ R_ext)) (annEdges_sub_Box le_rfl e.2)⟩ :
                      {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) ∉ H_e :=
                    fun hm => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
                  rw [dite_eq_right hnot]; exact he)
                (markVerts_disjoint_from_H h01 h12 h23 hstrict (resAnnCfg (by omega) η) hx1.choose_spec.1 (hmark_ne hx1.choose hx1.choose_spec.1).choose_spec hu)) hcr)⟩,
          fun ⟨hm', u, hu, v, hv, hcr⟩ => ⟨hm',
            (hmark_ne hx1.choose hx1.choose_spec.1).choose, (hmark_ne hx1.choose hx1.choose_spec.1).choose_spec,
            v, hv, Relation.EqvGen.trans _ _ _ hrel_a (Relation.EqvGen.trans _ _ _
              (connRel_mono_cfg _ freePartition (fun e he => by
                dsimp only [ω_a, resAnnCfg, spliceCfg] at he ⊢
                by_cases hh : e ∈ H_ea
                · rw [ite_eq_left hh] at he; cases he
                · rw [ite_eq_right hh] at he
                  have hnot : (⟨e.1, inducedEdges_mono (Box_subset_Box_lat (by omega : a₁ ≤ R_ext)) (annEdges_sub_Box le_rfl e.2)⟩ :
                      {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) ∉ H_e :=
                    fun hm => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
                  rw [dite_eq_right hnot]; exact he)
                (markVerts_disjoint_from_H h01 h12 h23 hstrict (resAnnCfg (by omega) η) hx2.choose_spec.1 (hmark_ne hx2.choose hx2.choose_spec.1).choose_spec hu)) hcr)⟩⟩
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun C' hC' => ?_
      rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨m, hm, rfl⟩
      have hx : ∃ m' ∈ marks, parentMarkClass h01.le h12.le h23.le ω_a m' = parentMarkClass h01.le h12.le h23.le ω_a m := ⟨m, hm, rfl⟩
      dsimp only [mapC]; rw [dif_pos hx]
      have hmap := hclass_map hx.choose hx.choose_spec.1
      have hdef : isDefP (parentMarkClass h01.le h12.le h23.le ω_a m) :=
        @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp hC).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨classOf hx.choose hx.choose_spec.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨⟨hx.choose, hx.choose_spec.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩⟩, rfl⟩,
        decide_eq_true ⟨by rw [hmap.1, hx.choose_spec.2]; exact hdef.1, ?_, ?_⟩⟩
      · obtain ⟨a, ha_c, ha_a1, m', hm', v, hv, hcr⟩ := hdef.2.1
        have haH : a ∈ H := cs.core_sub_H ha_c
        obtain ⟨haH', Y, hY, hcr'⟩ := (hmap.2 a haH).mp ⟨ha_a1, m', hx.choose_spec.2.symm ▸ hm', v, hv, hcr⟩
        exact ⟨a, ha_c, haH', Y, hY, hcr'⟩
      · rcases hdef.2.2 with hbadL | ⟨c, hc, hmaj⟩
        · exact Or.inl (mt hLH_iff.mp (by push Not; exact hbadL))
        · refine Or.inr ⟨c, hc, ?_⟩
          have hc_sub_H : translateRegion c (Box d (2 * T)) ⊆ H := (htest_in_core c hc).trans cs.core_sub_H
          have hmk_eq : ((translateRegion c (Box d (2 * T))).filter fun a =>
                @Decidable.decide (cs.isMarked ω_H a) (Classical.propDecidable _) = true).card =
              ((translateRegion c (Box d (2 * T))).filter fun a => @Decidable.decide
                (∃ ha : a ∈ Box d a₁, ∃ m' ∈ marks, ∃ v ∈ markVerts m',
                  (annGraph d a₀ a₁).connRel freePartition ω_a ⟨a, ha⟩ v) (Classical.propDecidable _) = true).card := by
            congr 1; ext a; simp only [Finset.mem_filter]; exact and_congr_right fun ha => by simp [hside_eq a (hc_sub_H ha)]
          have hin_eq : ((translateRegion c (Box d (2 * T))).filter fun a => @Decidable.decide
                (∃ ha : a ∈ cs.H, ∃ Y ∈ cs.physClass ω_H (classOf hx.choose hx.choose_spec.1),
                  cs.G_H.connRel freePartition ω_H (cs.ι ⟨a, ha⟩) Y) (Classical.propDecidable _) = true).card =
              ((translateRegion c (Box d (2 * T))).filter fun a => @Decidable.decide
                (∃ ha : a ∈ Box d a₁, ∃ m' ∈ parentMarkClass h01.le h12.le h23.le ω_a m, ∃ v ∈ markVerts m',
                  (annGraph d a₀ a₁).connRel freePartition ω_a ⟨a, ha⟩ v) (Classical.propDecidable _) = true).card := by
            congr 1; ext a; simp only [Finset.mem_filter]; exact and_congr_right fun ha => by
              have hiff := hmap.2 a (hc_sub_H ha)
              have hiff' : (∃ ha : a ∈ Box d a₁, ∃ m' ∈ parentMarkClass h01.le h12.le h23.le ω_a m,
                  ∃ v ∈ markVerts m', (annGraph d a₀ a₁).connRel freePartition ω_a ⟨a, ha⟩ v) ↔
                (∃ ha : a ∈ cs.H, ∃ Y ∈ cs.physClass ω_H (classOf hx.choose hx.choose_spec.1),
                  cs.G_H.connRel freePartition ω_H (cs.ι ⟨a, ha⟩) Y) :=
                Iff.trans
                  (exists_congr fun ha1 => exists_congr fun m' =>
                    and_congr (by rw [hx.choose_spec.2]) Iff.rfl)
                  hiff
              exact iff_of_eq (congrArg (· = true) (by
                exact @decide_eq_decide _ _ (Classical.propDecidable _) (Classical.propDecidable _) |>.mpr hiff'.symm))
          dsimp only; rw [hin_eq, hmk_eq]; exact hmaj
    dsimp only [parentDefCount, ChargeSetup.numDefective]
    exact_mod_cast hdef_card
  -- Transfer `hlc` using `hprob_eq`, `hm0_eq`, `hcov_imp_LH`, and `hdef_le`.
  have hf_eq : ∀ ω₀ : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e},
      cs.fFun (fun e => ω₀ (edgeEq e)) = f_ω (spliceCfg H_e ω₀ η) := by
    intro ω₀; let ω_H := fun e => ω₀ (edgeEq e)
    let ω_a := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) (spliceCfg H_e ω₀ η)
    have hms_eq : sideMarks h01.le h12.le h23.le ω_a = marks := by
      unfold marks sideMarks
      have hext : ∀ e : {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}, e.1 ∉ annEdges d b₁ b₂ →
          ω_a e = resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) η e := fun e he => by
        dsimp only [ω_a, resAnnCfg, spliceCfg]
        exact dite_eq_right (show ¬ (⟨e.1, inducedEdges_mono (Box_subset_Box_lat (by omega : a₁ ≤ R_ext))
            (annEdges_sub_Box le_rfl e.2)⟩ : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) ∈ H_e
          from fun hm => he (hH_e_mid (Finset.mem_filter.mp hm).2))
      rw [sideLeftClasses_ext h01.le h12.le h23.le hext, sideRightClasses_ext h01.le h12.le h23.le hext]
    unfold ChargeSetup.fFun f_ω parentMarkF; rw [hms_eq]
    congr 1; congr 1
    let toP (C' : Finset V_ext) : Finset _ :=
      marks.filter fun m => ∃ hm : m ∈ marks, classOf m hm ∈ C'
    refine Finset.card_bij (fun C' _ => toP C') ?_ ?_ ?_
    · intro C' hC'; rcases Finset.mem_image.mp hC' with ⟨X, hX, rfl⟩
      obtain ⟨⟨m, hm⟩, hmf⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hX).2
      have hcl : classOf m hm = X := (Finset.mem_filter.mp hmf).2
      refine Finset.mem_image.mpr ⟨m, hm, ?_⟩
      ext m'
      have hcr_congr : ∀ {x₁ x₂ y₁ y₂ : V_ext}, x₁ = x₂ → y₁ = y₂ →
          cs.G_H.connRel freePartition ω_H x₁ y₁ → cs.G_H.connRel freePartition ω_H x₂ y₂ := by
        rintro _ _ _ _ rfl rfl h; exact h
      constructor
      · intro hmem
        rcases (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hmem with ⟨hm'a, u, hu, v, hv, hcr⟩
        have hm' : m' ∈ marks := hms_eq ▸ hm'a
        refine Finset.mem_filter.mpr ⟨hm', hm', ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.card_pos.mpr ⟨⟨m', hm'⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩⟩,
          hcr_congr ((hclassOf_eq m hm u hu).trans hcl) (hclassOf_eq m' hm' v hv) ((hconn_iff ω_H u v).mpr hcr)⟩
      · intro hmem
        rcases Finset.mem_filter.mp hmem with ⟨hm', _, hC'⟩
        have hcr := (Finset.mem_filter.mp hC').2
        have hu' := (hmark_ne m hm).choose_spec
        have hv' := (hmark_ne m' hm').choose_spec
        have hcr' := hcr_congr ((hclassOf_eq m hm _ hu').trans hcl).symm (hclassOf_eq m' hm' _ hv').symm hcr
        exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
          ⟨hms_eq.symm ▸ hm', (hmark_ne m hm).choose, hu', (hmark_ne m' hm').choose, hv', (hconn_iff ω_H _ _).mp hcr'⟩
    · intro C₁ h₁ C₂ h₂ heq
      rcases Finset.mem_image.mp h₁ with ⟨X₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨X₂, _, rfl⟩
      ext Y; simp only [ChargeSetup.physClass, Finset.mem_filter]; constructor
      · rintro ⟨hY, hcr⟩
        obtain ⟨⟨m, hm⟩, hmf⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hY).2
        have hcl : classOf m hm = Y := (Finset.mem_filter.mp hmf).2
        have hm1 : m ∈ toP (cs.physClass ω_H X₁) := Finset.mem_filter.mpr ⟨hm, hm, Finset.mem_filter.mpr ⟨hcl.symm ▸ hY, hcl.symm ▸ hcr⟩⟩
        rw [heq] at hm1
        have := (Finset.mem_filter.mp hm1).2.2
        rw [hcl] at this; exact Finset.mem_filter.mp this
      · rintro ⟨hY, hcr⟩
        obtain ⟨⟨m, hm⟩, hmf⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hY).2
        have hcl : classOf m hm = Y := (Finset.mem_filter.mp hmf).2
        have hm2 : m ∈ toP (cs.physClass ω_H X₂) := Finset.mem_filter.mpr ⟨hm, hm, Finset.mem_filter.mpr ⟨hcl.symm ▸ hY, hcl.symm ▸ hcr⟩⟩
        rw [← heq] at hm2
        have := (Finset.mem_filter.mp hm2).2.2
        rw [hcl] at this; exact Finset.mem_filter.mp this
    · intro P hP; rcases Finset.mem_image.mp hP with ⟨m, hm, rfl⟩
      refine ⟨cs.physClass ω_H (classOf m hm), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨⟨m, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩⟩), ?_⟩
      ext m'
      have hcr_congr : ∀ {x₁ x₂ y₁ y₂ : V_ext}, x₁ = x₂ → y₁ = y₂ →
          cs.G_H.connRel freePartition ω_H x₁ y₁ → cs.G_H.connRel freePartition ω_H x₂ y₂ := by
        rintro _ _ _ _ rfl rfl h; exact h
      constructor
      · intro hmem
        rcases Finset.mem_filter.mp hmem with ⟨hm', _, hC'⟩
        have hcr := (Finset.mem_filter.mp hC').2
        have hu' := (hmark_ne m hm).choose_spec
        have hv' := (hmark_ne m' hm').choose_spec
        have hcr' := hcr_congr (hclassOf_eq m hm _ hu').symm (hclassOf_eq m' hm' _ hv').symm hcr
        exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
          ⟨hms_eq.symm ▸ hm', (hmark_ne m hm).choose, hu', (hmark_ne m' hm').choose, hv', (hconn_iff ω_H _ _).mp hcr'⟩
      · intro hmem
        rcases (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hmem with ⟨hm'a, u, hu, v, hv, hcr⟩
        have hm' : m' ∈ marks := hms_eq ▸ hm'a
        refine Finset.mem_filter.mpr ⟨hm', hm', ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.card_pos.mpr ⟨⟨m', hm'⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩⟩,
          hcr_congr (hclassOf_eq m hm u hu) (hclassOf_eq m' hm' v hv) ((hconn_iff ω_H u v).mpr hcr)⟩
  have hexp_eq : ∀ g : Config {e : LatticeEdge d // e ∈ inducedEdges H} → ℝ,
      cs.G_H.fkExpect cs.ξ_samp t q g =
      (subEdgeGraph G_R H_e).fkExpect (extPartition G_R ξ_R H_e η) t q (fun ω₀ => g (fun e => ω₀ (edgeEq e))) := fun g => by
    unfold fkExpect
    exact Finset.sum_bij (fun ω _ => fun e => ω (edgeEq.symm e))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by funext e; simpa using congrFun h (edgeEq e))
      (fun ω₀ _ => ⟨fun e => ω₀ (edgeEq e), Finset.mem_univ _, by funext e; simp⟩)
      (fun ω _ => by rw [← hprob_eq (fun e => ω (edgeEq.symm e))]; simp)
  have hcov_eq : ∀ g : Config {e : LatticeEdge d // e ∈ inducedEdges H} → ℝ,
      cs.G_H.fkCov cs.ξ_samp t q cs.fFun g =
      (subEdgeGraph G_R H_e).fkCov (extPartition G_R ξ_R H_e η) t q
        (fun ω₀ => f_ω (spliceCfg H_e ω₀ η)) (fun ω₀ => g (fun e => ω₀ (edgeEq e))) := fun g => by
    unfold fkCov
    rw [hexp_eq (fun ω => cs.fFun ω * g ω), hexp_eq cs.fFun, hexp_eq g]
    have h1 : (fun ω₀ => cs.fFun (fun e => ω₀ (edgeEq e)) * g (fun e => ω₀ (edgeEq e))) =
        (fun ω₀ => f_ω (spliceCfg H_e ω₀ η) * g (fun e => ω₀ (edgeEq e))) :=
      funext fun ω₀ => by rw [hf_eq ω₀]
    have h2 : (fun ω₀ => cs.fFun (fun e => ω₀ (edgeEq e))) = (fun ω₀ => f_ω (spliceCfg H_e ω₀ η)) :=
      funext fun ω₀ => hf_eq ω₀
    rw [h1, h2]
  have hLH_prob : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) ≤
      (subEdgeGraph G_R H_e).fkEventProb (extPartition G_R ξ_R H_e η) t q (fun ω₀ => covFail (spliceCfg H_e ω₀ η)) := by
    have h1 : cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) =
        (subEdgeGraph G_R H_e).fkEventProb (extPartition G_R ξ_R H_e η) t q (fun ω₀ => ¬ cs.eventLH (fun e => ω₀ (edgeEq e))) := by
      unfold fkEventProb
      exact Finset.sum_bij (fun ω _ => fun e => ω (edgeEq.symm e))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by funext e; simpa using congrFun h (edgeEq e))
        (fun ω₀ _ => ⟨fun e => ω₀ (edgeEq e), Finset.mem_univ _, by funext e; simp⟩)
        (fun ω _ => by
          have hpe := (hprob_eq (fun e => ω (edgeEq.symm e))).symm
          have harg : (fun e => ω (edgeEq.symm (edgeEq e))) = ω := funext fun e => by simp
          have hiff_e : ¬ cs.eventLH (fun e => ω (edgeEq.symm (edgeEq e))) ↔ ¬ cs.eventLH ω := by rw [harg]
          rw [harg] at hpe
          by_cases hE : ¬ cs.eventLH ω
          · rw [ite_eq_left hE, ite_eq_left (hiff_e.mpr hE)]; exact hpe.symm
          · rw [ite_eq_right hE, ite_eq_right (mt hiff_e.mp hE)])
    rw [h1]; unfold fkEventProb; refine Finset.sum_le_sum fun ω₀ _ => ?_
    by_cases hn : ¬ cs.eventLH (fun e => ω₀ (edgeEq e))
    · have hc : covFail (spliceCfg H_e ω₀ η) := by by_contra hnc; exact hn (hcov_imp_LH ω₀ hnc)
      rw [ite_eq_left hn, ite_eq_left hc]
    · rw [if_neg hn]; split_ifs
      · exact (subEdgeGraph G_R H_e).fkProb_nonneg _ ht0.le ht1.le hq0 ω₀
      · exact le_rfl
  calc (subEdgeGraph G_R H_e).fkExpect (extPartition G_R ξ_R H_e η) t q (fun ω₀ => parentDefCount (spliceCfg H_e ω₀ η))
      ≤ (subEdgeGraph G_R H_e).fkExpect (extPartition G_R ξ_R H_e η) t q (fun ω₀ => cs.numDefective (fun e => ω₀ (edgeEq e))) :=
        Finset.sum_le_sum fun ω₀ _ => mul_le_mul_of_nonneg_left (hdef_le ω₀)
          ((subEdgeGraph G_R H_e).fkProb_nonneg _ ht0.le ht1.le hq0 ω₀)
    _ = cs.G_H.fkExpect cs.ξ_samp t q cs.numDefective := (hexp_eq cs.numDefective).symm
    _ ≤ C_D * (∑ e : {e : LatticeEdge d // e ∈ inducedEdges H},
          cs.G_H.fkCov cs.ξ_samp t q cs.fFun (fun ω => if ω e = true then 1 else 0)) +
        C_D * (cs.m₀ : ℝ) * cs.G_H.fkEventProb cs.ξ_samp t q (fun ω => ¬ cs.eventLH ω) := hlc
    _ ≤ C_D * (∑ e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e},
          (subEdgeGraph G_R H_e).fkCov (extPartition G_R ξ_R H_e η) t q
            (fun ω₀ => f_ω (spliceCfg H_e ω₀ η)) (fun ω₀ => if ω₀ e = true then 1 else 0)) +
        C_D * (marks.card : ℝ) *
          (subEdgeGraph G_R H_e).fkEventProb (extPartition G_R ξ_R H_e η) t q (fun ω₀ => covFail (spliceCfg H_e ω₀ η)) := by
        rw [hm0_eq]
        have hsum_eq : (∑ e : {e : LatticeEdge d // e ∈ inducedEdges H},
              cs.G_H.fkCov cs.ξ_samp t q cs.fFun (fun ω => if ω e = true then 1 else 0)) =
            (∑ e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e},
              (subEdgeGraph G_R H_e).fkCov (extPartition G_R ξ_R H_e η) t q
                (fun ω₀ => f_ω (spliceCfg H_e ω₀ η)) (fun ω₀ => if ω₀ e = true then 1 else 0)) := by
          refine Finset.sum_bij (fun e _ => edgeEq e) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => edgeEq.injective h)
            (fun e _ => ⟨edgeEq.symm e, Finset.mem_univ _, edgeEq.apply_symm_apply e⟩)
            (fun e _ => hcov_eq (fun ω => if ω e = true then 1 else 0))
        rw [hsum_eq]
        have hterm2 := mul_le_mul_of_nonneg_left hLH_prob
          (mul_nonneg (chargeCD_nonneg d D hq hu_pos hclink_pos) (Nat.cast_nonneg marks.card))
        linarith

/-- **Tower identity for nested edge conditioning**: conditioning `G` on `S₁` first and then on
`S₂ ⊆ S₁` yields the exact same conditional FK expectation as conditioning directly on `S₂`. -/
lemma condResamp_nested_expect {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) {S₁ S₂ : Finset E} (hsub : S₂ ⊆ S₁)
    {t q : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hq : 0 < q)
    (η_mid : Config E) (F : Config E → ℝ) :
    let G_mid := subEdgeGraph G S₁
    let ξ_mid := extPartition G ξ S₁ η_mid
    let S₂' : Finset {e : E // e ∈ S₁} := Finset.univ.filter fun e => e.1 ∈ S₂
    G_mid.fkExpect ξ_mid t q (fun ω₁ =>
      (subEdgeGraph G_mid S₂').fkExpect (extPartition G_mid ξ_mid S₂' ω₁) t q
        (fun ω₂ => F (spliceCfg S₁ (spliceCfg S₂' ω₂ ω₁) η_mid))) =
    G_mid.fkExpect ξ_mid t q (fun ω₁ => F (spliceCfg S₁ ω₁ η_mid)) := by
  classical
  intro G_mid ξ_mid S₂'
  have ht := condResampDist_fkProb_eq G_mid ξ_mid S₂' ht0 ht1 hq
  have hexp : ∀ ν : Config {e : E // e ∈ S₁} → ℝ,
      distExpect (condResampDist G_mid ξ_mid S₂' t q ν) (fun ω₁ => F (spliceCfg S₁ ω₁ η_mid)) =
      distExpect ν (fun ω₁ => ∑ ω, condResampWeight G_mid ξ_mid S₂' t q ω₁ ω * F (spliceCfg S₁ ω η_mid)) := by
    intro ν
    unfold distExpect condResampDist
    calc ∑ ω, (∑ ω₁, ν ω₁ * condResampWeight G_mid ξ_mid S₂' t q ω₁ ω) * F (spliceCfg S₁ ω η_mid)
        = ∑ ω, ∑ ω₁, ν ω₁ * (condResampWeight G_mid ξ_mid S₂' t q ω₁ ω * F (spliceCfg S₁ ω η_mid)) :=
            Finset.sum_congr rfl fun ω _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ω₁ _ => by ring
      _ = ∑ ω₁, ∑ ω, ν ω₁ * (condResampWeight G_mid ξ_mid S₂' t q ω₁ ω * F (spliceCfg S₁ ω η_mid)) :=
            Finset.sum_comm
      _ = ∑ ω₁, ν ω₁ * ∑ ω, condResampWeight G_mid ξ_mid S₂' t q ω₁ ω * F (spliceCfg S₁ ω η_mid) :=
            Finset.sum_congr rfl fun ω₁ _ => (Finset.mul_sum _ _ _).symm
  have h1 := congrArg (fun ν => distExpect ν (fun ω₁ => F (spliceCfg S₁ ω₁ η_mid))) ht
  rw [hexp] at h1
  calc _ = distExpect (G_mid.fkProb ξ_mid t q) (fun ω₁ =>
          ∑ ω, condResampWeight G_mid ξ_mid S₂' t q ω₁ ω * F (spliceCfg S₁ ω η_mid)) := by
        unfold distExpect fkExpect; refine Finset.sum_congr rfl fun ω₁ _ => ?_
        congr 1; exact (condResamp_expect_eq_subEdgeGraph G_mid ξ_mid S₂' ht0 ht1 hq ω₁
          (fun ω => F (spliceCfg S₁ ω η_mid))).symm
    _ = _ := by simpa [distExpect, fkExpect] using h1

/-- Exact FK probability equality between two-step edge conditioning (`S₂ ⊆ S₁`) and direct
edge conditioning on `S₂`. -/
lemma subEdgeGraph_nested_fkProb_eq {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) {S₁ S₂ : Finset E} (hsub : S₂ ⊆ S₁)
    {t q : ℝ} (hq : 0 < q) (η_mid : Config E) (ω₁ : Config {e : E // e ∈ S₁})
    (ω₂ : Config {e : {e : E // e ∈ S₁} // e ∈ (Finset.univ.filter fun e => e.1 ∈ S₂)}) :
    let S₂' : Finset {e : E // e ∈ S₁} := Finset.univ.filter fun e => e.1 ∈ S₂
    let eEq : {e : {e : E // e ∈ S₁} // e ∈ S₂'} ≃ {e : E // e ∈ S₂} :=
      { toFun := fun e => ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
        invFun := fun e => ⟨⟨e.1, hsub e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    let G₁ := subEdgeGraph (subEdgeGraph G S₁) S₂'
    let ξ₁ := extPartition (subEdgeGraph G S₁) (extPartition G ξ S₁ η_mid) S₂' ω₁
    let G₂ := subEdgeGraph G S₂
    let ξ₂ := extPartition G ξ S₂ (spliceCfg S₁ ω₁ η_mid)
    G₁.fkProb ξ₁ t q ω₂ = G₂.fkProb ξ₂ t q (fun e => ω₂ (eEq.symm e)) := by
  classical
  intro S₂' eEq G₁ ξ₁ G₂ ξ₂
  have hrel_step : ∀ (ζ : Config {e : {e : E // e ∈ S₁} // e ∈ S₂'}) (u v : V),
      G₁.connRel ξ₁ ζ u v ↔ G₂.connRel ξ₂ (fun e => ζ (eEq.symm e)) u v := by
    intro ζ u v
    have hmp : ∀ a b, G₁.connRel ξ₁ ζ a b → G₂.connRel ξ₂ (fun e => ζ (eEq.symm e)) a b := by
      have hrel_step_h0 : ∀ e0, e0 ∉ S₁ → η_mid e0 = true →
          spliceCfg S₁ ω₁ η_mid e0 = true := fun e0 h1 he0 => by
        dsimp only [spliceCfg]; rw [dif_neg h1]; exact he0
      intro a b h; induction h with
      | rel x y hxy =>
        rcases hxy with hξ₁ | ⟨e, he, hend⟩
        · induction hξ₁ with
          | rel p r hpr =>
            rcases hpr with hξ₀ | ⟨e1, he1, he1end⟩
            · induction hξ₀ with
              | rel p' r' hpr' =>
                rcases hpr' with hξ | ⟨e0, he0, he0end⟩
                · exact Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel _ _ (Or.inl hξ)))
                · dsimp only at he0
                  by_cases h1 : e0 ∈ S₁
                  · rw [ite_eq_left h1] at he0; cases he0
                  · rw [ite_eq_right h1] at he0
                    exact Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel _ _
                      (Or.inr ⟨e0, by dsimp only; rw [ite_eq_right (fun hm => h1 (hsub hm))]; exact hrel_step_h0 e0 h1 he0, he0end⟩)))
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
            · dsimp only at he1
              by_cases h2 : e1 ∈ S₂'
              · rw [ite_eq_left h2] at he1; cases he1
              · rw [ite_eq_right h2] at he1
                have hn2 : e1.1 ∉ S₂ := fun hm => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
                exact Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel _ _
                  (Or.inr ⟨e1.1, by dsimp only; rw [ite_eq_right hn2]; dsimp only [spliceCfg]; rw [dif_pos e1.2]; exact he1, he1end⟩)))
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eEq e, by simpa using he, hend⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    have hmpr : ∀ a b, G₂.connRel ξ₂ (fun e => ζ (eEq.symm e)) a b → G₁.connRel ξ₁ ζ a b := by
      intro a b h; induction h with
      | rel x y hxy =>
        rcases hxy with hξ₂ | ⟨e, he, hend⟩
        · induction hξ₂ with
          | rel p r hpr =>
            rcases hpr with hξ | ⟨e0, he0, he0end⟩
            · exact Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel _ _ (Or.inl hξ)))))
            · dsimp only at he0
              by_cases h2 : e0 ∈ S₂
              · rw [ite_eq_left h2] at he0; cases he0
              · rw [ite_eq_right h2] at he0; dsimp only [spliceCfg] at he0
                by_cases h1 : e0 ∈ S₁
                · rw [dif_pos h1] at he0
                  have hn2' : (⟨e0, h1⟩ : {e : E // e ∈ S₁}) ∉ S₂' := fun hm => h2 (Finset.mem_filter.mp hm).2
                  exact Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel _ _
                    (Or.inr ⟨⟨e0, h1⟩, by dsimp only; rw [ite_eq_right hn2']; exact he0, he0end⟩)))
                · rw [dif_neg h1] at he0
                  exact Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.rel _ _
                    (Or.inr ⟨e0, by dsimp only; rw [ite_eq_right h1]; exact he0, he0end⟩)))))
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨eEq.symm e, he, hend⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    exact ⟨hmp u v, hmpr u v⟩
  have hwt : ∀ ζ, G₁.fkWeight ξ₁ t q ζ = G₂.fkWeight ξ₂ t q (fun e => ζ (eEq.symm e)) := fun ζ => by
    unfold fkWeight
    have ho : openCount ζ = openCount (fun e => ζ (eEq.symm e)) :=
      Finset.card_bij (fun e _ => eEq e)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => eEq.injective h)
        (fun e he => ⟨eEq.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, eEq.apply_symm_apply e⟩)
    have hc : closedCount ζ = closedCount (fun e => ζ (eEq.symm e)) :=
      Finset.card_bij (fun e _ => eEq e)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => eEq.injective h)
        (fun e he => ⟨eEq.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, eEq.apply_symm_apply e⟩)
    have hcc : G₁.compCount ξ₁ ζ = G₂.compCount ξ₂ (fun e => ζ (eEq.symm e)) := by
      unfold compCount
      exact Fintype.card_congr (Quotient.congr (Equiv.refl V) (fun a b => hrel_step ζ a b))
    rw [ho, hc, hcc]
  have hZ : G₁.fkZ ξ₁ t q = G₂.fkZ ξ₂ t q := by
    unfold fkZ
    exact Finset.sum_bij (fun ζ _ => fun e => ζ (eEq.symm e))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => funext fun e => by simpa using congrFun h (eEq e))
      (fun ζ _ => ⟨fun e => ζ (eEq e), Finset.mem_univ _, funext fun e => by simp⟩)
      (fun ζ _ => hwt ζ)
  unfold fkProb; rw [hwt ω₂, hZ]


end FkSlab
