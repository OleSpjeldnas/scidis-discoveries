import FkSlab.Grid

/-!
# Lattice Infrastructure, Domain Markov, Monotone Coupling, Discrepancy, and Torus

This module provides the shared finite-volume lattice machinery used by `LocalLattice`,
`LinksLattice`, `ChargeLattice`, and `GridLattice`:
1. Basic `FinGraph` isomorphism and subgraph/exterior-conditioning (domain Markov) lemmas,
   including `subgraph_free_le` and `subgraph_le_wired`.
2. **Sequential monotone coupling** (`fk_monotone_coupling`) between any two ordered finite FK
   laws `(G, ξ₁, p₁, q)` and `(G, ξ₂, p₂, q)` (`ξ₁ ≤ ξ₂`, `p₁ ≤ p₂`, `1 ≤ q`), yielding the
   Lipschitz coupling bound (`fk_coupling_lipschitz`) and event discrepancy bound
   (`fk_coupling_event_diff`).
3. **Law of total covariance** under exterior conditioning for increasing observables.
4. **Lattice geometry** (`Box` cardinality, boundary size bound, translations, reflections,
   `supDist` triangle inequality).
5. **Central edge discrepancy `disc d R p q`**, its monotonicity in `R`, integrated bound
   `∫_{a}^{b} disc d R p q ≤ C(d, q) / R`, and uniform comparison on distant edge sets.
6. **Right-continuity of `theta`**, extracted `wiredArmProb_anti_n`, and the **finite-volume
   Chebyshev density bound** (`wired_box_density_chebyshev`) replacing Birkhoff ergodicity.
7. **Periodic torus graph** `torusGraph d M` with exact translation symmetry and box embedding.
-/

namespace FkSlab

open FinGraph

/-! ### 1. Elementary `FinGraph` Isomorphisms & Domain Markov -/

section FinGraphIso

variable {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [DecidableEq V₁] [DecidableEq E₁]
  [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]

/-- A bijection-based isomorphism of finite graphs carrying a partition `ξ₁` to `ξ₂`. -/
structure FinGraphIso {V₁ E₁ V₂ E₂ : Type*} [Fintype V₁] [Fintype E₁] [DecidableEq V₁] [DecidableEq E₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq V₂] [DecidableEq E₂]
    (G₁ : FinGraph V₁ E₁) (G₂ : FinGraph V₂ E₂)
    (ξ₁ : Setoid V₁) (ξ₂ : Setoid V₂) where
  vertEquiv : V₁ ≃ V₂
  edgeEquiv : E₁ ≃ E₂
  part_iff : ∀ u v : V₁, ξ₁.r u v ↔ ξ₂.r (vertEquiv u) (vertEquiv v)
  endpoints : ∀ e : E₁,
    (G₂.src (edgeEquiv e) = vertEquiv (G₁.src e) ∧ G₂.dst (edgeEquiv e) = vertEquiv (G₁.dst e)) ∨
    (G₂.src (edgeEquiv e) = vertEquiv (G₁.dst e) ∧ G₂.dst (edgeEquiv e) = vertEquiv (G₁.src e))

/-- Pull back a configuration along an edge equivalence. -/
def FinGraphIso.pullCfg {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂}
    (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂) (ω : Config E₂) : Config E₁ :=
  fun e => ω (iso.edgeEquiv e)

/-- Push forward a configuration along an edge equivalence. -/
def FinGraphIso.pushCfg {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂}
    (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂) (ω : Config E₁) : Config E₂ :=
  fun e => ω (iso.edgeEquiv.symm e)

lemma FinGraphIso.pushCfg_pullCfg {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂} (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂) (ω : Config E₂) :
    iso.pushCfg (iso.pullCfg ω) = ω := by
  funext e; simp [pushCfg, pullCfg]

lemma FinGraphIso.pullCfg_pushCfg {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂} (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂) (ω : Config E₁) :
    iso.pullCfg (iso.pushCfg ω) = ω := by
  funext e; simp [pushCfg, pullCfg]

lemma FinGraphIso.connRel_iff {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂} (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂)
    (ω : Config E₁) (u v : V₁) :
    G₁.connRel ξ₁ ω u v ↔ G₂.connRel ξ₂ (iso.pushCfg ω) (iso.vertEquiv u) (iso.vertEquiv v) := by
  constructor
  · intro h; induction h with
    | rel a b hab =>
      rcases hab with hp | ⟨e, he, hend⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl ((iso.part_iff a b).mp hp))
      · refine Relation.EqvGen.rel _ _ (Or.inr ⟨iso.edgeEquiv e, by simpa [pushCfg] using he, ?_⟩)
        rcases iso.endpoints e with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hend with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl ⟨hs.trans (congrArg iso.vertEquiv ha), hd.trans (congrArg iso.vertEquiv hb)⟩
        · exact Or.inr ⟨hs.trans (congrArg iso.vertEquiv hb), hd.trans (congrArg iso.vertEquiv ha)⟩
        · exact Or.inr ⟨hs.trans (congrArg iso.vertEquiv hb), hd.trans (congrArg iso.vertEquiv ha)⟩
        · exact Or.inl ⟨hs.trans (congrArg iso.vertEquiv ha), hd.trans (congrArg iso.vertEquiv hb)⟩
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    have hback : ∀ a b : V₂, G₂.connRel ξ₂ (iso.pushCfg ω) a b →
        G₁.connRel ξ₁ ω (iso.vertEquiv.symm a) (iso.vertEquiv.symm b) := by
      intro a b hab; induction hab with
      | rel x y hxy =>
        rcases hxy with hp | ⟨e, he, hend⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl ((iso.part_iff _ _).mpr (by simpa using hp)))
        · let e₁ := iso.edgeEquiv.symm e
          have he₁ : ω e₁ = true := by simpa [pushCfg, e₁] using he
          have he_eq : iso.edgeEquiv e₁ = e := iso.edgeEquiv.apply_symm_apply e
          refine Relation.EqvGen.rel _ _ (Or.inr ⟨e₁, he₁, ?_⟩)
          have hE := iso.endpoints e₁; rw [he_eq] at hE
          rcases hE with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> rcases hend with ⟨hx, hy⟩ | ⟨hy, hx⟩
          · exact Or.inl ⟨iso.vertEquiv.injective ((hs.symm.trans hx).trans (iso.vertEquiv.apply_symm_apply x).symm),
                          iso.vertEquiv.injective ((hd.symm.trans hy).trans (iso.vertEquiv.apply_symm_apply y).symm)⟩
          · exact Or.inr ⟨iso.vertEquiv.injective ((hs.symm.trans hy).trans (iso.vertEquiv.apply_symm_apply y).symm),
                          iso.vertEquiv.injective ((hd.symm.trans hx).trans (iso.vertEquiv.apply_symm_apply x).symm)⟩
          · exact Or.inr ⟨iso.vertEquiv.injective ((hd.symm.trans hy).trans (iso.vertEquiv.apply_symm_apply y).symm),
                          iso.vertEquiv.injective ((hs.symm.trans hx).trans (iso.vertEquiv.apply_symm_apply x).symm)⟩
          · exact Or.inl ⟨iso.vertEquiv.injective ((hd.symm.trans hx).trans (iso.vertEquiv.apply_symm_apply x).symm),
                          iso.vertEquiv.injective ((hs.symm.trans hy).trans (iso.vertEquiv.apply_symm_apply y).symm)⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    simpa using hback _ _ h

lemma FinGraphIso.compCount_eq {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂} (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂) (ω : Config E₁) :
    G₁.compCount ξ₁ ω = G₂.compCount ξ₂ (iso.pushCfg ω) := by
  letI : DecidableRel (G₁.connSetoid ξ₁ ω).r := Classical.decRel _
  letI : DecidableRel (G₂.connSetoid ξ₂ (iso.pushCfg ω)).r := Classical.decRel _
  let qeq : Quotient (G₁.connSetoid ξ₁ ω) ≃ Quotient (G₂.connSetoid ξ₂ (iso.pushCfg ω)) :=
    { toFun := Quotient.lift (fun v => Quotient.mk _ (iso.vertEquiv v))
        fun a b h => Quotient.sound ((iso.connRel_iff ω a b).mp h)
      invFun := Quotient.lift (fun v => Quotient.mk _ (iso.vertEquiv.symm v))
        fun a b h => Quotient.sound ((iso.connRel_iff ω _ _).mpr (by
          change G₂.connRel ξ₂ (iso.pushCfg ω) a b at h
          simpa using h))
      left_inv := fun q => Quotient.inductionOn q fun v => by simp
      right_inv := fun q => Quotient.inductionOn q fun v => by simp }
  exact Fintype.card_congr qeq

lemma FinGraphIso.openCount_eq {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂} (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂) (ω : Config E₁) :
    openCount (iso.pushCfg ω) = openCount ω := by
  unfold openCount
  refine Finset.card_bij (fun e _ => iso.edgeEquiv.symm e) ?_ ?_ ?_
  · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  · intro e₁ _ e₂ _ h; exact iso.edgeEquiv.symm.injective h
  · intro e he
    refine ⟨iso.edgeEquiv e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, iso.edgeEquiv.symm_apply_apply e⟩
    simpa [pushCfg] using (Finset.mem_filter.mp he).2

lemma FinGraphIso.closedCount_eq {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂} (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂) (ω : Config E₁) :
    closedCount (iso.pushCfg ω) = closedCount ω := by
  have h1 := openCount_add_closedCount (iso.pushCfg ω)
  have h2 := openCount_add_closedCount ω
  have hcard : Fintype.card E₂ = Fintype.card E₁ := Fintype.card_congr iso.edgeEquiv.symm
  rw [iso.openCount_eq, hcard] at h1; omega

lemma FinGraphIso.fkWeight_eq {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂} (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂) (p q : ℝ) (ω : Config E₁) :
    G₂.fkWeight ξ₂ p q (iso.pushCfg ω) = G₁.fkWeight ξ₁ p q ω := by
  unfold fkWeight
  rw [iso.openCount_eq, iso.closedCount_eq, iso.compCount_eq]

lemma FinGraphIso.fkZ_eq {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂} (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂) (p q : ℝ) :
    G₂.fkZ ξ₂ p q = G₁.fkZ ξ₁ p q := by
  unfold fkZ
  refine Finset.sum_bij (fun ω _ => iso.pullCfg ω) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ω₁ _ ω₂ _ h
    have := congrArg iso.pushCfg h
    simpa [pushCfg_pullCfg] using this
  · intro ω _; exact ⟨iso.pushCfg ω, Finset.mem_univ _, iso.pullCfg_pushCfg ω⟩
  · intro ω _
    rw [← iso.fkWeight_eq p q (iso.pullCfg ω), iso.pushCfg_pullCfg]

lemma FinGraphIso.fkProb_eq {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂} (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂) (p q : ℝ) (ω : Config E₁) :
    G₂.fkProb ξ₂ p q (iso.pushCfg ω) = G₁.fkProb ξ₁ p q ω := by
  unfold fkProb; rw [iso.fkWeight_eq, iso.fkZ_eq]

lemma FinGraphIso.fkExpect_eq {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂} (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂)
    (p q : ℝ) (f : Config E₂ → ℝ) :
    G₂.fkExpect ξ₂ p q f = G₁.fkExpect ξ₁ p q (fun ω => f (iso.pushCfg ω)) := by
  unfold fkExpect
  refine Finset.sum_bij (fun ω _ => iso.pullCfg ω) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ω₁ _ ω₂ _ h
    have := congrArg iso.pushCfg h; simpa [pushCfg_pullCfg] using this
  · intro ω _; exact ⟨iso.pushCfg ω, Finset.mem_univ _, iso.pullCfg_pushCfg ω⟩
  · intro ω _
    dsimp only
    rw [← iso.fkProb_eq p q (iso.pullCfg ω), iso.pushCfg_pullCfg]

lemma FinGraphIso.fkEventProb_eq {G₁ : FinGraph V₁ E₁} {G₂ : FinGraph V₂ E₂}
    {ξ₁ : Setoid V₁} {ξ₂ : Setoid V₂} (iso : FinGraphIso G₁ G₂ ξ₁ ξ₂)
    (p q : ℝ) (A : Config E₂ → Prop) :
    G₂.fkEventProb ξ₂ p q A = G₁.fkEventProb ξ₁ p q (fun ω => A (iso.pushCfg ω)) := by
  unfold fkEventProb
  refine Finset.sum_bij (fun ω _ => iso.pullCfg ω) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ω₁ _ ω₂ _ h
    have := congrArg iso.pushCfg h; simpa [pushCfg_pullCfg] using this
  · intro ω _; exact ⟨iso.pushCfg ω, Finset.mem_univ _, iso.pullCfg_pushCfg ω⟩
  · intro ω _
    dsimp only
    by_cases h : A ω
    · rw [if_pos h, if_pos (by rwa [iso.pushCfg_pullCfg]), ← iso.fkProb_eq p q (iso.pullCfg ω), iso.pushCfg_pullCfg]
    · rw [if_neg h, if_neg (by rwa [iso.pushCfg_pullCfg])]

end FinGraphIso

/-! ### 2. Exterior Conditioning (Domain Markov) on General Finite Graphs -/

section DomainMarkov

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Restriction of a `FinGraph` to a subset of edges `E₀ : Finset E` (keeping all vertices `V`). -/
def subEdgeGraph (G : FinGraph V E) (E₀ : Finset E) : FinGraph V {e : E // e ∈ E₀} where
  src e := G.src e.1
  dst e := G.dst e.1

/-- Splice an inner configuration on `E₀` with an exterior configuration `η` on `E \ E₀`. -/
def spliceCfg (E₀ : Finset E) (ω₀ : Config {e : E // e ∈ E₀}) (η : Config E) : Config E :=
  fun e => if h : e ∈ E₀ then ω₀ ⟨e, h⟩ else η e

/-- Restrict a configuration on `E` to `E₀`. -/
def restrictEdgeCfg (E₀ : Finset E) (ω : Config E) : Config {e : E // e ∈ E₀} :=
  fun e => ω e.1

lemma restrictEdgeCfg_spliceCfg (E₀ : Finset E) (ω₀ : Config {e : E // e ∈ E₀}) (η : Config E) :
    restrictEdgeCfg E₀ (spliceCfg E₀ ω₀ η) = ω₀ := by
  funext e; dsimp only [restrictEdgeCfg, spliceCfg]; rw [dif_pos e.2]

/-- The effective boundary partition induced on `V` by `ξ` and exterior open edges `η` on `E \ E₀`. -/
def extPartition (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E) (η : Config E) : Setoid V :=
  G.connSetoid ξ (fun e => if e ∈ E₀ then false else η e)

lemma extPartition_mono (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} (hξ : ξ₁ ≤ ξ₂)
    (E₀ : Finset E) {η₁ η₂ : Config E} (hη : η₁ ≤ η₂) :
    extPartition G ξ₁ E₀ η₁ ≤ extPartition G ξ₂ E₀ η₂ := by
  intro u v huv
  exact G.connRel_mono_of_le hξ (fun e he => by
    by_cases h : e ∈ E₀
    · simp [h] at he
    · simp only [h, ↓reduceIte] at he ⊢; exact hη e he) huv

lemma extPartition_ge (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E) (η : Config E) :
    ξ ≤ extPartition G ξ E₀ η :=
  fun u v h => Relation.EqvGen.rel u v (Or.inl h)

/-- Connectivity in `G` under `spliceCfg E₀ ω₀ η` equals connectivity in `subEdgeGraph G E₀`
under `extPartition G ξ E₀ η` and `ω₀`. -/
lemma connRel_spliceCfg_iff (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E)
    (ω₀ : Config {e : E // e ∈ E₀}) (η : Config E) (u v : V) :
    G.connRel ξ (spliceCfg E₀ ω₀ η) u v ↔
    (subEdgeGraph G E₀).connRel (extPartition G ξ E₀ η) ω₀ u v := by
  constructor
  · intro h; induction h with
    | rel a b hab =>
      rcases hab with hp | ⟨e, he, hend⟩
      · exact Relation.EqvGen.rel a b (Or.inl (Relation.EqvGen.rel a b (Or.inl hp)))
      · by_cases hm : e ∈ E₀
        · have he₀ : ω₀ ⟨e, hm⟩ = true := by dsimp only [spliceCfg] at he; rwa [dif_pos hm] at he
          exact Relation.EqvGen.rel a b (Or.inr ⟨⟨e, hm⟩, he₀, hend⟩)
        · have hηe : η e = true := by dsimp only [spliceCfg] at he; rwa [dif_neg hm] at he
          exact Relation.EqvGen.rel a b (Or.inl (Relation.EqvGen.rel a b
            (Or.inr ⟨e, by simp [hm, hηe], hend⟩)))
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h; induction h with
    | rel a b hab =>
      rcases hab with hp | ⟨e, he, hend⟩
      · have hlift : ∀ x y, G.connRel ξ (fun e => if e ∈ E₀ then false else η e) x y →
            G.connRel ξ (spliceCfg E₀ ω₀ η) x y :=
          fun x y hxy => G.connRel_mono_of_le le_rfl (fun e he => by
            by_cases hm : e ∈ E₀
            · simp [hm] at he
            · simp only [hm, ↓reduceIte] at he; dsimp only [spliceCfg]; rwa [dif_neg hm]) hxy
        exact hlift a b hp
      · exact Relation.EqvGen.rel a b (Or.inr ⟨e.1, by
          dsimp only [spliceCfg]; rw [dif_pos e.2]; exact he, hend⟩)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma compCount_spliceCfg (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E)
    (ω₀ : Config {e : E // e ∈ E₀}) (η : Config E) :
    G.compCount ξ (spliceCfg E₀ ω₀ η) =
    (subEdgeGraph G E₀).compCount (extPartition G ξ E₀ η) ω₀ := by
  letI : DecidableRel (G.connSetoid ξ (spliceCfg E₀ ω₀ η)).r := Classical.decRel _
  letI : DecidableRel ((subEdgeGraph G E₀).connSetoid (extPartition G ξ E₀ η) ω₀).r := Classical.decRel _
  let eqv : Quotient (G.connSetoid ξ (spliceCfg E₀ ω₀ η)) ≃
      Quotient ((subEdgeGraph G E₀).connSetoid (extPartition G ξ E₀ η) ω₀) :=
    { toFun := Quotient.lift (Quotient.mk _) fun a b h =>
        Quotient.sound ((connRel_spliceCfg_iff G ξ E₀ ω₀ η a b).mp h)
      invFun := Quotient.lift (Quotient.mk _) fun a b h =>
        Quotient.sound ((connRel_spliceCfg_iff G ξ E₀ ω₀ η a b).mpr h)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  exact Fintype.card_congr eqv

lemma openCount_spliceCfg (E₀ : Finset E) (ω₀ : Config {e : E // e ∈ E₀}) (η : Config E) :
    openCount (spliceCfg E₀ ω₀ η) =
    openCount ω₀ + ((Finset.univ \ E₀).filter (fun e => η e = true)).card := by
  unfold openCount
  have hpart : (Finset.univ.filter (fun e : E => spliceCfg E₀ ω₀ η e = true)) =
      (E₀.filter (fun e => spliceCfg E₀ ω₀ η e = true)) ∪
      ((Finset.univ \ E₀).filter (fun e => η e = true)) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
    by_cases h : e ∈ E₀ <;> simp [spliceCfg, h]
  have hdisj : Disjoint (E₀.filter (fun e => spliceCfg E₀ ω₀ η e = true))
      ((Finset.univ \ E₀).filter (fun e => η e = true)) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  refine Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).1⟩) ?_ ?_ ?_
  · intro e he
    have h1 := (Finset.mem_filter.mp he).1
    have h2 := (Finset.mem_filter.mp he).2
    dsimp only [spliceCfg] at h2; rw [dif_pos h1] at h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
  · intro e₁ _ e₂ _ h; exact congrArg (fun x => x.val) h
  · intro e he
    refine ⟨e.1, Finset.mem_filter.mpr ⟨e.2, ?_⟩, Subtype.ext rfl⟩
    dsimp only [spliceCfg]; rw [dif_pos e.2]; exact (Finset.mem_filter.mp he).2

lemma closedCount_spliceCfg (E₀ : Finset E) (ω₀ : Config {e : E // e ∈ E₀}) (η : Config E) :
    closedCount (spliceCfg E₀ ω₀ η) =
    closedCount ω₀ + ((Finset.univ \ E₀).filter (fun e => η e = false)).card := by
  have h1 := openCount_add_closedCount (spliceCfg E₀ ω₀ η)
  have h2 := openCount_add_closedCount ω₀
  rw [openCount_spliceCfg] at h1
  have hcard_e : Fintype.card E = Fintype.card {e : E // e ∈ E₀} + (Finset.univ \ E₀).card := by
    rw [Fintype.card_coe]
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E₀)
    rw [Finset.card_univ] at this; omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ \ E₀) (p := fun e => η e = true)
  have hconv : ((Finset.univ \ E₀).filter (fun e => ¬ η e = true)) =
      (Finset.univ \ E₀).filter (fun e => η e = false) := by ext e; simp
  rw [hconv] at hsplit
  omega

/-- **Exact factorization (Domain Markov)**: fixing all edges outside `E₀` to `η` yields
weights proportional to the FK measure on `subEdgeGraph G E₀` with partition
`extPartition G ξ E₀ η`. -/
theorem fkWeight_spliceCfg (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E)
    (p q : ℝ) (ω₀ : Config {e : E // e ∈ E₀}) (η : Config E) :
    G.fkWeight ξ p q (spliceCfg E₀ ω₀ η) =
    p ^ ((Finset.univ \ E₀).filter (fun e => η e = true)).card *
    (1 - p) ^ ((Finset.univ \ E₀).filter (fun e => η e = false)).card *
    (subEdgeGraph G E₀).fkWeight (extPartition G ξ E₀ η) p q ω₀ := by
  unfold fkWeight
  rw [openCount_spliceCfg, closedCount_spliceCfg, compCount_spliceCfg, pow_add, pow_add]
  ring

/-- **Domain Markov conditional expectation**: conditioning `G.fkExpect ξ p q f` on
`∀ e ∉ E₀, ω e = η e` equals `(subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q`. -/
theorem fkExpect_cond_exterior (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (η : Config E) (f : Config E → ℝ) :
    let extEv (ω : Config E) : Prop := ∀ e, e ∉ E₀ → ω e = η e
    (∑ ω : Config E, if extEv ω then G.fkProb ξ p q ω * f ω else 0) /
      G.fkEventProb ξ p q extEv =
    (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
      (fun ω₀ => f (spliceCfg E₀ ω₀ η)) := by
  classical
  intro extEv
  have hbij : ∀ (g : Config E → ℝ),
      (∑ ω : Config E, if extEv ω then g ω else 0) =
      ∑ ω₀ : Config {e : E // e ∈ E₀}, g (spliceCfg E₀ ω₀ η) := by
    intro g; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun ω _ => restrictEdgeCfg E₀ ω) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ω₁ h1 ω₂ h2 heq
      have hb1 := (Finset.mem_filter.mp h1).2
      have hb2 := (Finset.mem_filter.mp h2).2
      funext e
      by_cases hm : e ∈ E₀
      · exact congrFun heq ⟨e, hm⟩
      · rw [hb1 e hm, hb2 e hm]
    · intro ω₀ _
      refine ⟨spliceCfg E₀ ω₀ η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e hm => by
        dsimp only [spliceCfg]; rw [dif_neg hm]⟩, restrictEdgeCfg_spliceCfg E₀ ω₀ η⟩
    · intro ω hω
      have hb := (Finset.mem_filter.mp hω).2
      congr 1; funext e
      dsimp only [spliceCfg, restrictEdgeCfg]
      by_cases hm : e ∈ E₀
      · rw [dif_pos hm]
      · rw [dif_neg hm, hb e hm]
  have hnum : (∑ ω : Config E, if extEv ω then G.fkProb ξ p q ω * f ω else 0) =
      ∑ ω₀ : Config {e : E // e ∈ E₀},
        G.fkProb ξ p q (spliceCfg E₀ ω₀ η) * f (spliceCfg E₀ ω₀ η) := hbij _
  have hden : G.fkEventProb ξ p q extEv =
      ∑ ω₀ : Config {e : E // e ∈ E₀}, G.fkProb ξ p q (spliceCfg E₀ ω₀ η) := by
    calc G.fkEventProb ξ p q extEv
        = ∑ ω : Config E, if extEv ω then G.fkProb ξ p q ω else 0 := by
            unfold fkEventProb
            exact Finset.sum_congr rfl fun ω _ => by by_cases h : extEv ω <;> simp [h]
      _ = _ := hbij _
  rw [hnum, hden]
  set c := p ^ ((Finset.univ \ E₀).filter (fun e => η e = true)).card *
    (1 - p) ^ ((Finset.univ \ E₀).filter (fun e => η e = false)).card
  have hc_pos : 0 < c := mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)
  have hZ_pos : 0 < G.fkZ ξ p q := G.fkZ_pos ξ hp0 hp1 hq
  have hfac_ne : c / G.fkZ ξ p q ≠ 0 := (div_pos hc_pos hZ_pos).ne'
  have h1 : (∑ ω₀, G.fkProb ξ p q (spliceCfg E₀ ω₀ η) * f (spliceCfg E₀ ω₀ η)) =
      (c / G.fkZ ξ p q) * ∑ ω₀, (subEdgeGraph G E₀).fkWeight (extPartition G ξ E₀ η) p q ω₀ *
        f (spliceCfg E₀ ω₀ η) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω₀ _ => ?_
    unfold fkProb; rw [fkWeight_spliceCfg]
    dsimp only [c]; ring
  have h2 : (∑ ω₀, G.fkProb ξ p q (spliceCfg E₀ ω₀ η)) =
      (c / G.fkZ ξ p q) * (subEdgeGraph G E₀).fkZ (extPartition G ξ E₀ η) p q := by
    have hZ_def : (subEdgeGraph G E₀).fkZ (extPartition G ξ E₀ η) p q =
        ∑ ω₀, (subEdgeGraph G E₀).fkWeight (extPartition G ξ E₀ η) p q ω₀ := rfl
    rw [hZ_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun ω₀ _ => ?_
    unfold fkProb; rw [fkWeight_spliceCfg]
    dsimp only [c]; ring
  rw [h1, h2, mul_div_mul_left _ _ hfac_ne]
  unfold fkExpect fkProb; rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun ω₀ _ => by ring

/-- **Domain Markov tower law**: any expectation on `G` equals the exterior expectation of the
conditional FK expectation on `subEdgeGraph G E₀`. -/
theorem fkExpect_tower_exterior (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) (f : Config E → ℝ) :
    G.fkExpect ξ p q f =
    G.fkExpect ξ p q (fun η =>
      (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
        (fun ω₀ => f (spliceCfg E₀ ω₀ η))) := by
  classical
  let extClass (ω : Config E) : Config {e : E // e ∈ Finset.univ \ E₀} := fun e => ω e.1
  let sameExt (η ω : Config E) : Prop := ∀ e, e ∉ E₀ → ω e = η e
  have hcond : ∀ η : Config E,
      (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
        (fun ω₀ => f (spliceCfg E₀ ω₀ η)) =
      (∑ ω : Config E, if sameExt η ω then G.fkProb ξ p q ω * f ω else 0) /
        G.fkEventProb ξ p q (sameExt η) := fun η =>
    (fkExpect_cond_exterior G ξ E₀ hp0 hp1 hq η f).symm
  have hclass_pos : ∀ c : Config {e : E // e ∈ Finset.univ \ E₀},
      0 < ∑ ω : Config E, if extClass ω = c then G.fkProb ξ p q ω else 0 := by
    intro c
    let ωc : Config E := fun e => if h : e ∈ Finset.univ \ E₀ then c ⟨e, h⟩ else false
    have hωc : extClass ωc = c := by funext e; dsimp only [extClass, ωc]; rw [dif_pos e.2]
    refine lt_of_lt_of_le (G.fkProb_pos ξ hp0 hp1 hq ωc) ?_
    have : G.fkProb ξ p q ωc = if extClass ωc = c then G.fkProb ξ p q ωc else 0 := by simp [hωc]
    rw [this]
    exact Finset.single_le_sum (f := fun ω => if extClass ω = c then G.fkProb ξ p q ω else 0)
      (fun ω _ => by
        by_cases h : extClass ω = c
        · rw [if_pos h]; exact G.fkProb_nonneg ξ hp0.le hp1.le hq ω
        · rw [if_neg h])
      (Finset.mem_univ ωc)
  have hpart_eq : ∀ η : Config E, ∀ ω : Config E, sameExt η ω ↔ extClass ω = extClass η := by
    intro η ω; constructor
    · intro h; funext e; exact h e.1 (Finset.mem_sdiff.mp e.2).2
    · intro h e hm
      exact congrFun h ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm⟩⟩
  calc G.fkExpect ξ p q f
      = ∑ ω : Config E, G.fkProb ξ p q ω * f ω := rfl
    _ = ∑ c : Config {e : E // e ∈ Finset.univ \ E₀},
          ∑ ω : Config E, if extClass ω = c then G.fkProb ξ p q ω * f ω else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp
    _ = ∑ c : Config {e : E // e ∈ Finset.univ \ E₀},
          (∑ η : Config E, if extClass η = c then G.fkProb ξ p q η else 0) *
          ((∑ ω : Config E, if extClass ω = c then G.fkProb ξ p q ω * f ω else 0) /
            (∑ ω : Config E, if extClass ω = c then G.fkProb ξ p q ω else 0)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        exact (mul_div_cancel₀ _ (hclass_pos c).ne').symm
    _ = ∑ η : Config E, G.fkProb ξ p q η *
          ((∑ ω : Config E, if extClass ω = extClass η then G.fkProb ξ p q ω * f ω else 0) /
            (∑ ω : Config E, if extClass ω = extClass η then G.fkProb ξ p q ω else 0)) := by
        have hswap : ∀ c : Config {e : E // e ∈ Finset.univ \ E₀},
            (∑ η : Config E, if extClass η = c then G.fkProb ξ p q η else 0) *
            ((∑ ω : Config E, if extClass ω = c then G.fkProb ξ p q ω * f ω else 0) /
              (∑ ω : Config E, if extClass ω = c then G.fkProb ξ p q ω else 0)) =
            ∑ η : Config E, if extClass η = c then G.fkProb ξ p q η *
              ((∑ ω : Config E, if extClass ω = extClass η then G.fkProb ξ p q ω * f ω else 0) /
                (∑ ω : Config E, if extClass ω = extClass η then G.fkProb ξ p q ω else 0)) else 0 := by
          intro c; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun η _ => ?_
          by_cases h : extClass η = c
          · simp [h]
          · simp [h]
        simp_rw [hswap]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun η _ => by simp
    _ = G.fkExpect ξ p q (fun η =>
          (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
            (fun ω₀ => f (spliceCfg E₀ ω₀ η))) := by
        refine Finset.sum_congr rfl fun η _ => ?_
        have h1 : (∑ ω, if extClass ω = extClass η then G.fkProb ξ p q ω * f ω else 0) =
            ∑ ω, if sameExt η ω then G.fkProb ξ p q ω * f ω else 0 :=
          Finset.sum_congr rfl fun ω _ => by simp [hpart_eq η ω]
        have h2 : (∑ ω, if extClass ω = extClass η then G.fkProb ξ p q ω else 0) =
            G.fkEventProb ξ p q (sameExt η) := by
          unfold fkEventProb
          exact Finset.sum_congr rfl fun ω _ => by
            by_cases h : sameExt η ω
            · simp only [h, (hpart_eq η ω).mp h, ↓reduceIte]
            · simp only [h, show ¬ extClass ω = extClass η from mt (hpart_eq η ω).mpr h, ↓reduceIte]
        dsimp only; rw [hcond η, h1, h2]

/-- **Law of total covariance under exterior conditioning**: for increasing `f, g` whose
conditional means depend only on `E₀` (so they are increasing in `η`), averaging conditional
covariances over the exterior only decreases the total covariance. -/
theorem fkCov_tower_le (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (f g : Config E → ℝ) (hf_inc : IsIncreasing f) (hg_inc : IsIncreasing g)
    (hf_loc : ∀ ω₁ ω₂, (∀ e ∈ E₀, ω₁ e = ω₂ e) → f ω₁ = f ω₂)
    (hg_loc : ∀ ω₁ ω₂, (∀ e ∈ E₀, ω₁ e = ω₂ e) → g ω₁ = g ω₂) :
    G.fkExpect ξ p q (fun η =>
      (subEdgeGraph G E₀).fkCov (extPartition G ξ E₀ η) p q
        (fun ω₀ => f (spliceCfg E₀ ω₀ η)) (fun ω₀ => g (spliceCfg E₀ ω₀ η))) ≤
    G.fkCov ξ p q f g := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let mf (η : Config E) : ℝ :=
    (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => f (spliceCfg E₀ ω₀ η))
  let mg (η : Config E) : ℝ :=
    (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => g (spliceCfg E₀ ω₀ η))
  have hmf_eq : ∀ η, mf η =
      (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
        (fun ω₀ => f (spliceCfg E₀ ω₀ (fun _ => false))) := fun η => by
    dsimp only [mf]; unfold fkExpect; refine Finset.sum_congr rfl fun ω₀ _ => ?_
    congr 1; exact hf_loc _ _ fun e he => by simp [spliceCfg, he]
  have hmg_eq : ∀ η, mg η =
      (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
        (fun ω₀ => g (spliceCfg E₀ ω₀ (fun _ => false))) := fun η => by
    dsimp only [mg]; unfold fkExpect; refine Finset.sum_congr rfl fun ω₀ _ => ?_
    congr 1; exact hg_loc _ _ fun e he => by simp [spliceCfg, he]
  have hmf_inc : IsIncreasing mf := fun η₁ η₂ hle => by
    rw [hmf_eq η₁, hmf_eq η₂]
    exact (subEdgeGraph G E₀).fk_mono (extPartition_mono G le_rfl E₀ hle) hp0.le le_rfl hp1.le hq
      (fun ω₁ ω₂ h => hf_inc _ _ (fun e he => by
        by_cases hm : e ∈ E₀
        · dsimp only [spliceCfg] at he ⊢; rw [dif_pos hm] at he ⊢; exact h ⟨e, hm⟩ he
        · dsimp only [spliceCfg] at he; rw [dif_neg hm] at he; cases he))
  have hmg_inc : IsIncreasing mg := fun η₁ η₂ hle => by
    rw [hmg_eq η₁, hmg_eq η₂]
    exact (subEdgeGraph G E₀).fk_mono (extPartition_mono G le_rfl E₀ hle) hp0.le le_rfl hp1.le hq
      (fun ω₁ ω₂ h => hg_inc _ _ (fun e he => by
        by_cases hm : e ∈ E₀
        · dsimp only [spliceCfg] at he ⊢; rw [dif_pos hm] at he ⊢; exact h ⟨e, hm⟩ he
        · dsimp only [spliceCfg] at he; rw [dif_neg hm] at he; cases he))
  have hcov_nn : 0 ≤ G.fkCov ξ p q mf mg := G.fk_fkg ξ hp0.le hp1.le hq hmf_inc hmg_inc
  have htower_fg := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 (fun ω => f ω * g ω)
  have htower_f := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 f
  have htower_g := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 g
  have hdiff : G.fkCov ξ p q f g -
      G.fkExpect ξ p q (fun η =>
        (subEdgeGraph G E₀).fkCov (extPartition G ξ E₀ η) p q
          (fun ω₀ => f (spliceCfg E₀ ω₀ η)) (fun ω₀ => g (spliceCfg E₀ ω₀ η))) =
      G.fkCov ξ p q mf mg := by
    unfold fkCov
    rw [htower_fg, htower_f, htower_g]
    change (∑ η, G.fkProb ξ p q η *
        (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
          (fun ω₀ => f (spliceCfg E₀ ω₀ η) * g (spliceCfg E₀ ω₀ η))) -
      (∑ η, G.fkProb ξ p q η * mf η) * (∑ η, G.fkProb ξ p q η * mg η) -
      ∑ η, G.fkProb ξ p q η *
        ((subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
            (fun ω₀ => f (spliceCfg E₀ ω₀ η) * g (spliceCfg E₀ ω₀ η)) - mf η * mg η) =
      (∑ η, G.fkProb ξ p q η * (mf η * mg η)) -
      (∑ η, G.fkProb ξ p q η * mf η) * (∑ η, G.fkProb ξ p q η * mg η)
    have hsum : (∑ η, G.fkProb ξ p q η *
          (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
            (fun ω₀ => f (spliceCfg E₀ ω₀ η) * g (spliceCfg E₀ ω₀ η))) -
        ∑ η, G.fkProb ξ p q η *
          ((subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
              (fun ω₀ => f (spliceCfg E₀ ω₀ η) * g (spliceCfg E₀ ω₀ η)) - mf η * mg η) =
        ∑ η, G.fkProb ξ p q η * (mf η * mg η) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun η _ => by ring
    linarith
  linarith

/-- Free-below-any and any-below-wired sandwich on a subgraph `E₀ ⊆ E`. -/
theorem fkExpect_cond_exterior_sandwich (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q)
    (η : Config E) (f : Config {e : E // e ∈ E₀} → ℝ) (hf_inc : IsIncreasing f) :
    (subEdgeGraph G E₀).fkExpect freePartition p q f ≤
      (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q f ∧
    (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q f ≤
      (subEdgeGraph G E₀).fkExpect (⊤ : Setoid V) p q f :=
  ⟨(subEdgeGraph G E₀).fk_mono bot_le hp0 le_rfl hp1 hq hf_inc,
   (subEdgeGraph G E₀).fk_mono le_top hp0 le_rfl hp1 hq hf_inc⟩

/-- **Domain comparison for arbitrary edge subsets**: for `f` increasing and supported on `E₀`,
`φ^0_{G|_{E₀}}(f) ≤ φ^ξ_G(f) ≤ φ^⊤_{G|_{E₀}}(f)`. -/
theorem fkExpect_local_sandwich (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (f : Config {e : E // e ∈ E₀} → ℝ) (hf_inc : IsIncreasing f) :
    (subEdgeGraph G E₀).fkExpect freePartition p q f ≤
      G.fkExpect ξ p q (fun ω => f (restrictEdgeCfg E₀ ω)) ∧
    G.fkExpect ξ p q (fun ω => f (restrictEdgeCfg E₀ ω)) ≤
      (subEdgeGraph G E₀).fkExpect (⊤ : Setoid V) p q f := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have htower := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 (fun ω => f (restrictEdgeCfg E₀ ω))
  have hsimp : ∀ η, (fun ω₀ => f (restrictEdgeCfg E₀ (spliceCfg E₀ ω₀ η))) = f := fun η => by
    funext ω₀; rw [restrictEdgeCfg_spliceCfg]
  simp_rw [hsimp] at htower
  rw [htower]
  have hsum1 := G.sum_fkProb_eq_one ξ hp0.le hp1.le hq0
  constructor
  · calc (subEdgeGraph G E₀).fkExpect freePartition p q f
        = (∑ η, G.fkProb ξ p q η) * (subEdgeGraph G E₀).fkExpect freePartition p q f := by
            rw [hsum1, one_mul]
      _ = ∑ η, G.fkProb ξ p q η * (subEdgeGraph G E₀).fkExpect freePartition p q f :=
            Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun η _ =>
            mul_le_mul_of_nonneg_left
              (fkExpect_cond_exterior_sandwich G ξ E₀ hp0.le hp1.le hq η f hf_inc).1
              (G.fkProb_nonneg ξ hp0.le hp1.le hq0 η)
  · calc _ ≤ ∑ η, G.fkProb ξ p q η * (subEdgeGraph G E₀).fkExpect (⊤ : Setoid V) p q f :=
            Finset.sum_le_sum fun η _ =>
              mul_le_mul_of_nonneg_left
                (fkExpect_cond_exterior_sandwich G ξ E₀ hp0.le hp1.le hq η f hf_inc).2
                (G.fkProb_nonneg ξ hp0.le hp1.le hq0 η)
      _ = (∑ η, G.fkProb ξ p q η) * (subEdgeGraph G E₀).fkExpect (⊤ : Setoid V) p q f :=
            (Finset.sum_mul _ _ _).symm
      _ = (subEdgeGraph G E₀).fkExpect (⊤ : Setoid V) p q f := by rw [hsum1, one_mul]

/-- Restriction of a `Setoid` to vertices of a region `Λ₁ ⊆ Λ₂` compares with `wiredPartition Λ₁`
whenever `ξ` only identifies vertices outside `Λ₁` or on `∂Λ₁`. -/
lemma extPartition_le_wired_region {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    (ξ : Setoid {x : Site d // x ∈ Λ₂})
    (hξ_out : ∀ u v : {x : Site d // x ∈ Λ₂}, ξ.r u v → u = v ∨ (u.1 ∉ Λ₁ ∧ v.1 ∉ Λ₁) ∨
      (u.1 ∈ innerBoundary Λ₁ ∧ v.1 ∈ innerBoundary Λ₁) ∨
      (u.1 ∈ innerBoundary Λ₁ ∧ v.1 ∉ Λ₁) ∨ (u.1 ∉ Λ₁ ∧ v.1 ∈ innerBoundary Λ₁))
    (η : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂}) :
    ∀ u v : {x : Site d // x ∈ Λ₂},
      (extPartition (regionGraph Λ₂) ξ
        (Finset.univ.filter fun e => e.1 ∈ inducedEdges Λ₁) η).r u v →
      (∀ (hu : u.1 ∈ Λ₁) (hv : v.1 ∈ Λ₁),
        (wiredPartition Λ₁).r ⟨u.1, hu⟩ ⟨v.1, hv⟩ ∨
        (u.1 ∈ innerBoundary Λ₁ ∧ v.1 ∈ innerBoundary Λ₁)) := by
  intro u v huv
  let P (a b : {x : Site d // x ∈ Λ₂}) : Prop :=
    (a = b) ∨
    ((a.1 ∉ Λ₁ ∨ a.1 ∈ innerBoundary Λ₁) ∧ (b.1 ∉ Λ₁ ∨ b.1 ∈ innerBoundary Λ₁))
  have hP : ∀ a b,
      (regionGraph Λ₂).connRel ξ
        (fun e => if e ∈ Finset.univ.filter (fun e => e.1 ∈ inducedEdges Λ₁) then false else η e) a b →
      P a b := by
    intro a b hr; induction hr with
    | rel x y hxy =>
      rcases hxy with hξ | ⟨e, he, hend⟩
      · rcases hξ_out x y hξ with rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inl hx, Or.inl hy⟩
        · exact Or.inr ⟨Or.inr hx, Or.inr hy⟩
        · exact Or.inr ⟨Or.inr hx, Or.inl hy⟩
        · exact Or.inr ⟨Or.inl hx, Or.inr hy⟩
      · have he_out : e.1 ∉ inducedEdges Λ₁ := by
          intro hm; simp [hm] at he
        have hstep : ∀ (p q : {x : Site d // x ∈ Λ₂}),
            ((regionGraph Λ₂).src e = p ∧ (regionGraph Λ₂).dst e = q) ∨
            ((regionGraph Λ₂).src e = q ∧ (regionGraph Λ₂).dst e = p) →
            p.1 ∈ Λ₁ → p.1 ∈ innerBoundary Λ₁ := by
          intro p q hpq hp1
          have hq_out : q.1 ∉ Λ₁ := fun hq1 => he_out (by
            rcases hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · have hs : e.1.1 = p.1 := congrArg (fun z => z.val) h1
              have hd : stepPos e.1.1 e.1.2 = q.1 := congrArg (fun z => z.val) h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hp1, Finset.mem_univ _⟩,
                hd.symm ▸ hq1⟩
            · have hs : e.1.1 = q.1 := congrArg (fun z => z.val) h2
              have hd : stepPos e.1.1 e.1.2 = p.1 := congrArg (fun z => z.val) h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hq1, Finset.mem_univ _⟩,
                hd.symm ▸ hp1⟩)
          rcases hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · have hs : e.1.1 = p.1 := congrArg (fun z => z.val) h1
            have hd : stepPos e.1.1 e.1.2 = q.1 := congrArg (fun z => z.val) h2
            exact Finset.mem_filter.mpr ⟨hp1, e.1.2, Or.inl (by rwa [hs] at hd ▸ hq_out)⟩
          · have hs : e.1.1 = q.1 := congrArg (fun z => z.val) h2
            have hd : stepPos e.1.1 e.1.2 = p.1 := congrArg (fun z => z.val) h1
            have hback : Function.update p.1 e.1.2 (p.1 e.1.2 - 1) = q.1 := by
              funext j; dsimp only [stepPos] at hd
              by_cases hj : j = e.1.2
              · subst hj; rw [Function.update_self, ← hd, Function.update_self, hs]; ring
              · rw [Function.update_of_ne hj, ← hd, Function.update_of_ne hj, hs]
            exact Finset.mem_filter.mpr ⟨hp1, e.1.2, Or.inr (hback.symm ▸ hq_out)⟩
        exact Or.inr ⟨by by_cases hx : x.1 ∈ Λ₁; exact Or.inr (hstep x y hend hx); exact Or.inl hx,
                      by by_cases hy : y.1 ∈ Λ₁; exact Or.inr (hstep y x hend.symm hy); exact Or.inl hy⟩
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h2, h1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨_, h3⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h3⟩
  intro hu hv
  rcases hP u v huv with rfl | ⟨h1, h2⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr ⟨h1.resolve_left (not_not.mpr hu), h2.resolve_left (not_not.mpr hv)⟩

/-- **Finite-volume wired comparison with an exterior event**: if `Λ₁ ⊆ Λ₂`, `ξ` only identifies
vertices outside `Λ₁` or on `∂Λ₁`, `A` is increasing on `inducedEdges Λ₁`, and `B` is any event
depending only on edges outside `inducedEdges Λ₁`, then
`φ^ξ_{Λ₂,p,q}(A ∘ restrict ∧ B) ≤ φ^1_{Λ₁,p,q}(A) * φ^ξ_{Λ₂,p,q}(B)`. -/
theorem region_le_wired_mul_outside {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    (ξ : Setoid {x : Site d // x ∈ Λ₂})
    (hξ_out : ∀ u v : {x : Site d // x ∈ Λ₂}, ξ.r u v → u = v ∨ (u.1 ∉ Λ₁ ∧ v.1 ∉ Λ₁) ∨
      (u.1 ∈ innerBoundary Λ₁ ∧ v.1 ∈ innerBoundary Λ₁) ∨
      (u.1 ∈ innerBoundary Λ₁ ∧ v.1 ∉ Λ₁) ∨ (u.1 ∉ Λ₁ ∧ v.1 ∈ innerBoundary Λ₁))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (A : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} → Prop)
    (hA_inc : ∀ ω₁ ω₂, ω₁ ≤ ω₂ → A ω₁ → A ω₂)
    (B : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂} → Prop)
    (hB_out : ∀ ω₁ ω₂, (∀ e, e.1 ∉ inducedEdges Λ₁ → ω₁ e = ω₂ e) → (B ω₁ ↔ B ω₂)) :
    (regionGraph Λ₂).fkEventProb ξ p q (fun ω =>
      A (fun e => ω ⟨e.1, by
        have he := e.2; unfold inducedEdges at he ⊢
        rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd⟩⟩) ∧ B ω) ≤
    (regionGraph Λ₁).fkEventProb (wiredPartition Λ₁) p q A *
    (regionGraph Λ₂).fkEventProb ξ p q B := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let E₀ : Finset {e : LatticeEdge d // e ∈ inducedEdges Λ₂} :=
    Finset.univ.filter fun e => e.1 ∈ inducedEdges Λ₁
  let eMap : {e : {e : LatticeEdge d // e ∈ inducedEdges Λ₂} // e ∈ E₀} ≃
      {e : LatticeEdge d // e ∈ inducedEdges Λ₁} :=
    { toFun := fun e => ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
      invFun := fun e => ⟨⟨e.1, by
        have he := e.2; unfold inducedEdges at he ⊢
        rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
      left_inv := fun _ => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun _ => by apply Subtype.ext; rfl }
  let f : Config {e : {e : LatticeEdge d // e ∈ inducedEdges Λ₂} // e ∈ E₀} → ℝ :=
    fun ω₀ => if A (fun e => ω₀ (eMap.symm e)) then 1 else 0
  let g : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂} → ℝ :=
    fun ω => if B ω then 1 else 0
  have hf_inc : IsIncreasing f := fun ω₁ ω₂ hle => by
    dsimp only [f]
    by_cases h1 : A (fun e => ω₁ (eMap.symm e))
    · rw [if_pos h1, if_pos (hA_inc _ _ (fun e he => hle _ he) h1)]
    · rw [if_neg h1]; split_ifs <;> norm_num
  have htower := fkExpect_tower_exterior (regionGraph Λ₂) ξ E₀ hp0 hp1 hq0
    (fun ω => f (restrictEdgeCfg E₀ ω) * g ω)
  have hlhs : (regionGraph Λ₂).fkEventProb ξ p q (fun ω =>
      A (fun e => ω ⟨e.1, by
        have he := e.2; unfold inducedEdges at he ⊢
        rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd⟩⟩) ∧ B ω) =
      (regionGraph Λ₂).fkExpect ξ p q (fun ω => f (restrictEdgeCfg E₀ ω) * g ω) := by
    unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [f, g, restrictEdgeCfg, eMap]
    by_cases hA : A (fun e => ω ↑(eMap.symm e)) <;> by_cases hB : B ω
    · change @ite ℝ (A (fun e => ω ↑(eMap.symm e)) ∧ B ω) (Classical.propDecidable _) ((regionGraph Λ₂).fkProb ξ p q ω) 0 =
        (regionGraph Λ₂).fkProb ξ p q ω * (@ite ℝ (A (fun e => ω ↑(eMap.symm e))) (Classical.propDecidable _) 1 0 *
          @ite ℝ (B ω) (Classical.propDecidable _) 1 0)
      rw [if_pos ⟨hA, hB⟩, if_pos hA, if_pos hB]; ring
    · change @ite ℝ (A (fun e => ω ↑(eMap.symm e)) ∧ B ω) (Classical.propDecidable _) ((regionGraph Λ₂).fkProb ξ p q ω) 0 =
        (regionGraph Λ₂).fkProb ξ p q ω * (@ite ℝ (A (fun e => ω ↑(eMap.symm e))) (Classical.propDecidable _) 1 0 *
          @ite ℝ (B ω) (Classical.propDecidable _) 1 0)
      rw [if_neg (fun h => hB h.2), if_pos hA, if_neg hB]; ring
    · change @ite ℝ (A (fun e => ω ↑(eMap.symm e)) ∧ B ω) (Classical.propDecidable _) ((regionGraph Λ₂).fkProb ξ p q ω) 0 =
        (regionGraph Λ₂).fkProb ξ p q ω * (@ite ℝ (A (fun e => ω ↑(eMap.symm e))) (Classical.propDecidable _) 1 0 *
          @ite ℝ (B ω) (Classical.propDecidable _) 1 0)
      rw [if_neg (fun h => hA h.1), if_neg hA, if_pos hB]; ring
    · change @ite ℝ (A (fun e => ω ↑(eMap.symm e)) ∧ B ω) (Classical.propDecidable _) ((regionGraph Λ₂).fkProb ξ p q ω) 0 =
        (regionGraph Λ₂).fkProb ξ p q ω * (@ite ℝ (A (fun e => ω ↑(eMap.symm e))) (Classical.propDecidable _) 1 0 *
          @ite ℝ (B ω) (Classical.propDecidable _) 1 0)
      rw [if_neg (fun h => hA h.1), if_neg hA, if_neg hB]; ring
  rw [hlhs, htower]
  have hbound : ∀ η, (subEdgeGraph (regionGraph Λ₂) E₀).fkExpect
      (extPartition (regionGraph Λ₂) ξ E₀ η) p q f ≤
      (regionGraph Λ₁).fkEventProb (wiredPartition Λ₁) p q A := by
    intro η
    -- Factor `subEdgeGraph (regionGraph Λ₂) E₀` under `extPartition` into `Λ₁` (≤ wired) plus isolated exterior vertices.
    let ξη := extPartition (regionGraph Λ₂) ξ E₀ η
    -- Show `ξη` on `Λ₁` is dominated by `wiredPartition Λ₁`.
    have hmem_bd : ∀ {x : Site d}, x ∈ innerBoundary Λ₁ → x ∈ Λ₁ :=
      fun h => (Finset.mem_filter.mp h).1
    let ξ₂ : Setoid {x : Site d // x ∈ Λ₂} :=
      { r := fun u v => u = v ∨ (u.1 ∉ Λ₁ ∧ v.1 ∉ Λ₁) ∨
          (u.1 ∈ innerBoundary Λ₁ ∧ v.1 ∈ innerBoundary Λ₁) ∨
          (u.1 ∈ innerBoundary Λ₁ ∧ v.1 ∉ Λ₁) ∨ (u.1 ∉ Λ₁ ∧ v.1 ∈ innerBoundary Λ₁)
        iseqv := ⟨fun _ => Or.inl rfl,
          fun h => by rcases h with rfl | h | h | h | h <;> tauto,
          fun h1 h2 => by
            rcases h1 with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact h2
            · rcases h2 with rfl | ⟨_, hc⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hc⟩
              · exact Or.inr (Or.inl ⟨ha, hb⟩)
              · exact Or.inr (Or.inl ⟨ha, hc⟩)
              · exact (hb (hmem_bd hc)).elim
              · exact (hb (hmem_bd hc)).elim
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hc⟩)))
            · rcases h2 with rfl | ⟨hc, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨hc, _⟩
              · exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
              · exact (hc (hmem_bd hb)).elim
              · exact Or.inr (Or.inr (Or.inl ⟨ha, hc⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hc⟩)))
              · exact (hc (hmem_bd hb)).elim
            · rcases h2 with rfl | ⟨_, hc⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, hc⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hc⟩)))
              · exact (hb (hmem_bd hc)).elim
              · exact (hb (hmem_bd hc)).elim
              · exact Or.inr (Or.inr (Or.inl ⟨ha, hc⟩))
            · rcases h2 with rfl | ⟨hc, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨hc, _⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩)))
              · exact (hc (hmem_bd hb)).elim
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hc⟩)))
              · exact Or.inr (Or.inl ⟨ha, hc⟩)
              · exact (hc (hmem_bd hb)).elim⟩ }
    have hξη_le : ξη ≤ ξ₂ := by
      intro u v huv
      by_cases hu : u.1 ∈ Λ₁ <;> by_cases hv : v.1 ∈ Λ₁
      · rcases extPartition_le_wired_region hsub ξ hξ_out η u v huv hu hv with h | h
        · rcases h with h | h
          · exact Or.inl (Subtype.ext (congrArg (fun z => z.val) h))
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
      · -- u ∈ Λ₁, v ∉ Λ₁: from `hP` style, u must be in ∂Λ₁
        have hP := extPartition_le_wired_region hsub ξ hξ_out η
        -- prove directly by induction on huv
        let P (a b : {x : Site d // x ∈ Λ₂}) : Prop := ξ₂.r a b
        have : ∀ a b, (regionGraph Λ₂).connRel ξ
            (fun e => if e ∈ E₀ then false else η e) a b → P a b := by
          intro a b hr; induction hr with
          | rel x y hxy =>
            rcases hxy with hξ | ⟨e, he, hend⟩
            · exact hξ_out x y hξ
            · have he_out : e.1 ∉ inducedEdges Λ₁ := fun hm => by
                simp [E₀, hm] at he
              have hstep : ∀ (p q : {x : Site d // x ∈ Λ₂}),
                  ((regionGraph Λ₂).src e = p ∧ (regionGraph Λ₂).dst e = q) ∨
                  ((regionGraph Λ₂).src e = q ∧ (regionGraph Λ₂).dst e = p) →
                  p.1 ∈ Λ₁ → p.1 ∈ innerBoundary Λ₁ := by
                intro p q hpq hp1
                have hq_out : q.1 ∉ Λ₁ := fun hq1 => he_out (by
                  rcases hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
                  · have hs : e.1.1 = p.1 := congrArg (fun z => z.val) h1
                    have hd : stepPos e.1.1 e.1.2 = q.1 := congrArg (fun z => z.val) h2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hp1, Finset.mem_univ _⟩,
                      hd.symm ▸ hq1⟩
                  · have hs : e.1.1 = q.1 := congrArg (fun z => z.val) h2
                    have hd : stepPos e.1.1 e.1.2 = p.1 := congrArg (fun z => z.val) h1
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hq1, Finset.mem_univ _⟩,
                      hd.symm ▸ hp1⟩)
                rcases hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
                · have hs : e.1.1 = p.1 := congrArg (fun z => z.val) h1
                  have hd : stepPos e.1.1 e.1.2 = q.1 := congrArg (fun z => z.val) h2
                  exact Finset.mem_filter.mpr ⟨hp1, e.1.2, Or.inl (by rwa [hs] at hd ▸ hq_out)⟩
                · have hs : e.1.1 = q.1 := congrArg (fun z => z.val) h2
                  have hd : stepPos e.1.1 e.1.2 = p.1 := congrArg (fun z => z.val) h1
                  have hback : Function.update p.1 e.1.2 (p.1 e.1.2 - 1) = q.1 := by
                    funext j; dsimp only [stepPos] at hd
                    by_cases hj : j = e.1.2
                    · subst hj; rw [Function.update_self, ← hd, Function.update_self, hs]; ring
                    · rw [Function.update_of_ne hj, ← hd, Function.update_of_ne hj, hs]
                  exact Finset.mem_filter.mpr ⟨hp1, e.1.2, Or.inr (hback.symm ▸ hq_out)⟩
              by_cases hx : x.1 ∈ Λ₁ <;> by_cases hy : y.1 ∈ Λ₁
              · exact Or.inr (Or.inr (Or.inl ⟨hstep x y hend hx, hstep y x hend.symm hy⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hstep x y hend hx, hy⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hstep y x hend.symm hy⟩)))
              · exact Or.inr (Or.inl ⟨hx, hy⟩)
          | refl _ => exact ξ₂.refl _
          | symm _ _ _ ih => exact ξ₂.symm ih
          | trans _ _ _ _ _ ih1 ih2 => exact ξ₂.trans ih1 ih2
        exact this u v huv
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, by
          let P := ξ₂.r
          have : ∀ a b, (regionGraph Λ₂).connRel ξ
              (fun e => if e ∈ E₀ then false else η e) a b → P a b := by
            intro a b hr; induction hr with
            | rel x y hxy =>
              rcases hxy with hξ | ⟨e, he, hend⟩
              · exact hξ_out x y hξ
              · have he_out : e.1 ∉ inducedEdges Λ₁ := fun hm => by simp [E₀, hm] at he
                have hstep : ∀ (p q : {x : Site d // x ∈ Λ₂}),
                    ((regionGraph Λ₂).src e = p ∧ (regionGraph Λ₂).dst e = q) ∨
                    ((regionGraph Λ₂).src e = q ∧ (regionGraph Λ₂).dst e = p) →
                    p.1 ∈ Λ₁ → p.1 ∈ innerBoundary Λ₁ := by
                  intro p q hpq hp1
                  have hq_out : q.1 ∉ Λ₁ := fun hq1 => he_out (by
                    rcases hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
                    · have hs : e.1.1 = p.1 := congrArg (fun z => z.val) h1
                      have hd : stepPos e.1.1 e.1.2 = q.1 := congrArg (fun z => z.val) h2
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hp1, Finset.mem_univ _⟩,
                        hd.symm ▸ hq1⟩
                    · have hs : e.1.1 = q.1 := congrArg (fun z => z.val) h2
                      have hd : stepPos e.1.1 e.1.2 = p.1 := congrArg (fun z => z.val) h1
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hq1, Finset.mem_univ _⟩,
                        hd.symm ▸ hp1⟩)
                  rcases hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
                  · have hs : e.1.1 = p.1 := congrArg (fun z => z.val) h1
                    have hd : stepPos e.1.1 e.1.2 = q.1 := congrArg (fun z => z.val) h2
                    exact Finset.mem_filter.mpr ⟨hp1, e.1.2, Or.inl (by rwa [hs] at hd ▸ hq_out)⟩
                  · have hs : e.1.1 = q.1 := congrArg (fun z => z.val) h2
                    have hd : stepPos e.1.1 e.1.2 = p.1 := congrArg (fun z => z.val) h1
                    have hback : Function.update p.1 e.1.2 (p.1 e.1.2 - 1) = q.1 := by
                      funext j; dsimp only [stepPos] at hd
                      by_cases hj : j = e.1.2
                      · subst hj; rw [Function.update_self, ← hd, Function.update_self, hs]; ring
                      · rw [Function.update_of_ne hj, ← hd, Function.update_of_ne hj, hs]
                    exact Finset.mem_filter.mpr ⟨hp1, e.1.2, Or.inr (hback.symm ▸ hq_out)⟩
                by_cases hx : x.1 ∈ Λ₁ <;> by_cases hy : y.1 ∈ Λ₁
                · exact Or.inr (Or.inr (Or.inl ⟨hstep x y hend hx, hstep y x hend.symm hy⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hstep x y hend hx, hy⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hstep y x hend.symm hy⟩)))
                · exact Or.inr (Or.inl ⟨hx, hy⟩)
            | refl _ => exact ξ₂.refl _
            | symm _ _ _ ih => exact ξ₂.symm ih
            | trans _ _ _ _ _ ih1 ih2 => exact ξ₂.trans ih1 ih2
          rcases this u v huv with h | ⟨_, h_v⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩
          · exact (hu (by rw [h]; exact hv)).elim
          · exact (h_v hv).elim
          · exact hy
          · exact (hy hv).elim
          · exact hy⟩)))
      · exact Or.inr (Or.inl ⟨hu, hv⟩)
    -- Step 1: monotonicity `ξη ≤ ξ₂`.
    have hstep1 := (subEdgeGraph (regionGraph Λ₂) E₀).fk_mono hξη_le hp0.le le_rfl hp1.le hq hf_inc
    -- Step 2: under `ξ₂`, all vertices in `Λ₂ \ Λ₁` are isolated from `E₀` and form at most 1 component
    -- (merged with `∂Λ₁` if `∂Λ₁` nonempty, or 1 constant component if `∂Λ₁` empty), so `compCount` differs
    -- by a constant independent of `ω₀`!
    have hcomp_const : ∃ C : ℕ, ∀ ω₀ : Config {e : {e : LatticeEdge d // e ∈ inducedEdges Λ₂} // e ∈ E₀},
        (subEdgeGraph (regionGraph Λ₂) E₀).compCount ξ₂ ω₀ =
        (regionGraph Λ₁).compCount (wiredPartition Λ₁) (fun e => ω₀ (eMap.symm e)) + C := by
      let C : ℕ := if (∀ u : {x : Site d // x ∈ Λ₂}, u.1 ∈ Λ₁) then 0
        else if (∃ b : Site d, b ∈ innerBoundary Λ₁) then 0 else 1
      refine ⟨C, fun ω₀ => ?_⟩
      let ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} := fun e => ω₀ (eMap.symm e)
      letI : DecidableRel ((subEdgeGraph (regionGraph Λ₂) E₀).connSetoid ξ₂ ω₀).r := Classical.decRel _
      letI : DecidableRel ((regionGraph Λ₁).connSetoid (wiredPartition Λ₁) ω₁).r := Classical.decRel _
      have hsrc_in : ∀ e : {e : {e : LatticeEdge d // e ∈ inducedEdges Λ₂} // e ∈ E₀},
          ((subEdgeGraph (regionGraph Λ₂) E₀).src e).1 ∈ Λ₁ := fun e =>
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).1).1
      have hdst_in : ∀ e : {e : {e : LatticeEdge d // e ∈ inducedEdges Λ₂} // e ∈ E₀},
          ((subEdgeGraph (regionGraph Λ₂) E₀).dst e).1 ∈ Λ₁ := fun e =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).2
      have hlift : ∀ a b : {x : Site d // x ∈ Λ₁},
          (regionGraph Λ₁).connRel (wiredPartition Λ₁) ω₁ a b →
          (subEdgeGraph (regionGraph Λ₂) E₀).connRel ξ₂ ω₀ ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩ := by
        intro a b hr; induction hr with
        | rel x y hxy =>
          rcases hxy with hw | ⟨e, he, hend⟩
          · rcases hw with rfl | ⟨hx, hy⟩
            · exact Relation.EqvGen.refl _
            · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))
          · refine Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he, ?_⟩)
            rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · exact Or.inl ⟨Subtype.ext (congrArg (fun z => z.val) h1), Subtype.ext (congrArg (fun z => z.val) h2)⟩
            · exact Or.inr ⟨Subtype.ext (congrArg (fun z => z.val) h2), Subtype.ext (congrArg (fun z => z.val) h1)⟩
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      let reachBd (a : {x : Site d // x ∈ Λ₂}) : Prop :=
        ∀ ha : a.1 ∈ Λ₁, ∃ b : {x : Site d // x ∈ Λ₁}, b.1 ∈ innerBoundary Λ₁ ∧
          (regionGraph Λ₁).connRel (wiredPartition Λ₁) ω₁ ⟨a.1, ha⟩ b
      have hproj : ∀ a b : {x : Site d // x ∈ Λ₂},
          (subEdgeGraph (regionGraph Λ₂) E₀).connRel ξ₂ ω₀ a b →
          (∃ (ha : a.1 ∈ Λ₁) (hb : b.1 ∈ Λ₁),
            (regionGraph Λ₁).connRel (wiredPartition Λ₁) ω₁ ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
          (reachBd a ∧ reachBd b) := by
        intro a b hr; induction hr with
        | rel x y hxy =>
          rcases hxy with hξ | ⟨e, he, hend⟩
          · rcases hξ with rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
            · by_cases hx : x.1 ∈ Λ₁
              · exact Or.inl ⟨hx, hx, Relation.EqvGen.refl _⟩
              · exact Or.inr ⟨fun h => (hx h).elim, fun h => (hx h).elim⟩
            · exact Or.inr ⟨fun h => (hx h).elim, fun h => (hy h).elim⟩
            · exact Or.inl ⟨hmem_bd hx, hmem_bd hy, Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hx, hy⟩))⟩
            · exact Or.inr ⟨fun ha => ⟨⟨x.1, ha⟩, hx, Relation.EqvGen.refl _⟩, fun h => (hy h).elim⟩
            · exact Or.inr ⟨fun h => (hx h).elim, fun hb => ⟨⟨y.1, hb⟩, hy, Relation.EqvGen.refl _⟩⟩
          · have hx1 : x.1 ∈ Λ₁ := by
              rcases hend with ⟨h1, _⟩ | ⟨_, h1⟩
              · exact h1 ▸ hsrc_in e
              · exact h1 ▸ hdst_in e
            have hy1 : y.1 ∈ Λ₁ := by
              rcases hend with ⟨_, h2⟩ | ⟨h2, _⟩
              · exact h2 ▸ hdst_in e
              · exact h2 ▸ hsrc_in e
            refine Or.inl ⟨hx1, hy1, Relation.EqvGen.rel _ _ (Or.inr ⟨eMap e, by simpa [ω₁] using he, ?_⟩)⟩
            rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · exact Or.inl ⟨Subtype.ext (congrArg (fun z => z.val) h1), Subtype.ext (congrArg (fun z => z.val) h2)⟩
            · exact Or.inr ⟨Subtype.ext (congrArg (fun z => z.val) h2), Subtype.ext (congrArg (fun z => z.val) h1)⟩
        | refl x =>
          by_cases hx : x.1 ∈ Λ₁
          · exact Or.inl ⟨hx, hx, Relation.EqvGen.refl _⟩
          · exact Or.inr ⟨fun h => (hx h).elim, fun h => (hx h).elim⟩
        | symm _ _ _ ih =>
          rcases ih with ⟨ha, hb, h⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hb, ha, Relation.EqvGen.symm _ _ h⟩
          · exact Or.inr ⟨h2, h1⟩
        | trans _ _ _ _ _ ih1 ih2 =>
          rcases ih1 with ⟨ha, hb, h1⟩ | ⟨h1, h2⟩ <;> rcases ih2 with ⟨hb', hc, h2'⟩ | ⟨h3, h4⟩
          · exact Or.inl ⟨ha, hc, Relation.EqvGen.trans _ _ _ h1 h2'⟩
          · exact Or.inr ⟨fun _ => by
              obtain ⟨w, hwb, hrw⟩ := h3 hb
              exact ⟨w, hwb, Relation.EqvGen.trans _ _ _ h1 hrw⟩, h4⟩
          · exact Or.inr ⟨h1, fun _ => by
              obtain ⟨w, hwb, hrw⟩ := h2 hb'
              exact ⟨w, hwb, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2') hrw⟩⟩
          · exact Or.inr ⟨h1, h4⟩
      by_cases hall : ∀ u : {x : Site d // x ∈ Λ₂}, u.1 ∈ Λ₁
      · dsimp only [C]; simp only [hall, ↓reduceIte, add_zero]
        let eqv : Quotient ((subEdgeGraph (regionGraph Λ₂) E₀).connSetoid ξ₂ ω₀) ≃
            Quotient ((regionGraph Λ₁).connSetoid (wiredPartition Λ₁) ω₁) :=
          { toFun := Quotient.lift (fun u => Quotient.mk _ ⟨u.1, hall u⟩)
              (fun a b h => by
                rcases hproj a b h with ⟨_, _, hr⟩ | ⟨h1, h2⟩
                · exact Quotient.sound hr
                · obtain ⟨w1, hw1, hr1⟩ := h1 (hall a)
                  obtain ⟨w2, hw2, hr2⟩ := h2 (hall b)
                  exact Quotient.sound (Relation.EqvGen.trans _ _ _ hr1
                    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hw1, hw2⟩)))
                      (Relation.EqvGen.symm _ _ hr2))))
            invFun := Quotient.lift (fun u => Quotient.mk _ ⟨u.1, hsub u.2⟩)
              fun a b h => Quotient.sound (hlift a b h)
            left_inv := fun q => Quotient.inductionOn q fun _ => rfl
            right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
        simpa [compCount] using Fintype.card_congr eqv
      · push_neg at hall; obtain ⟨u₀, hu₀⟩ := hall
        by_cases hbd : ∃ b : Site d, b ∈ innerBoundary Λ₁
        · obtain ⟨b₀, hb₀⟩ := hbd
          have hbd' : ∃ b : Site d, b ∈ innerBoundary Λ₁ := ⟨b₀, hb₀⟩
          dsimp only [C]; simp only [show ¬ ∀ u : {x : Site d // x ∈ Λ₂}, u.1 ∈ Λ₁ from fun h => hu₀ (h u₀), ↓reduceIte, hbd', add_zero]
          have hb₀_in : b₀ ∈ Λ₁ := (Finset.mem_filter.mp hb₀).1
          let eqv : Quotient ((subEdgeGraph (regionGraph Λ₂) E₀).connSetoid ξ₂ ω₀) ≃
              Quotient ((regionGraph Λ₁).connSetoid (wiredPartition Λ₁) ω₁) :=
            { toFun := Quotient.lift (fun u =>
                if hu : u.1 ∈ Λ₁ then Quotient.mk _ ⟨u.1, hu⟩ else Quotient.mk _ ⟨b₀, hb₀_in⟩)
                (fun a b h => by
                  rcases hproj a b h with ⟨ha, hb, hr⟩ | ⟨h1, h2⟩
                  · simp only [ha, hb, ↓reduceDIte]; exact Quotient.sound hr
                  · by_cases ha : a.1 ∈ Λ₁ <;> by_cases hb : b.1 ∈ Λ₁
                    · simp only [ha, hb, ↓reduceDIte]
                      obtain ⟨w1, hw1, hr1⟩ := h1 ha
                      obtain ⟨w2, hw2, hr2⟩ := h2 hb
                      exact Quotient.sound (Relation.EqvGen.trans _ _ _ hr1
                        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hw1, hw2⟩)))
                          (Relation.EqvGen.symm _ _ hr2)))
                    · simp only [ha, hb, ↓reduceDIte]
                      obtain ⟨w1, hw1, hr1⟩ := h1 ha
                      exact Quotient.sound (Relation.EqvGen.trans _ _ _ hr1
                        (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hw1, hb₀⟩))))
                    · simp only [ha, hb, ↓reduceDIte]
                      obtain ⟨w2, hw2, hr2⟩ := h2 hb
                      exact Quotient.sound (Relation.EqvGen.trans _ _ _
                        (Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hb₀, hw2⟩)))
                        (Relation.EqvGen.symm _ _ hr2))
                    · simp only [ha, hb, ↓reduceDIte])
              invFun := Quotient.lift (fun u => Quotient.mk _ ⟨u.1, hsub u.2⟩)
                fun a b h => Quotient.sound (hlift a b h)
              left_inv := fun q => Quotient.inductionOn q fun u => by
                by_cases hu : u.1 ∈ Λ₁
                · simp only [Quotient.lift_mk, dif_pos hu]
                · simp only [Quotient.lift_mk, dif_neg hu]
                  exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb₀, hu⟩))))))
              right_inv := fun q => Quotient.inductionOn q fun u => by simp [u.2] }
          simpa [compCount] using Fintype.card_congr eqv
        · dsimp only [C]; simp only [show ¬ ∀ u : {x : Site d // x ∈ Λ₂}, u.1 ∈ Λ₁ from fun h => hu₀ (h u₀), ↓reduceIte, hbd]
          let eqv : Quotient ((subEdgeGraph (regionGraph Λ₂) E₀).connSetoid ξ₂ ω₀) ≃
              Quotient ((regionGraph Λ₁).connSetoid (wiredPartition Λ₁) ω₁) ⊕ Unit :=
            { toFun := Quotient.lift (fun u =>
                if hu : u.1 ∈ Λ₁ then Sum.inl (Quotient.mk _ ⟨u.1, hu⟩) else Sum.inr ())
                (fun a b h => by
                  rcases hproj a b h with ⟨ha, hb, hr⟩ | ⟨h1, h2⟩
                  · simp only [ha, hb, ↓reduceDIte]; exact congrArg Sum.inl (Quotient.sound hr)
                  · by_cases ha : a.1 ∈ Λ₁ <;> by_cases hb : b.1 ∈ Λ₁
                    · obtain ⟨w1, hw1, _⟩ := h1 ha; exact (hbd ⟨w1.1, hw1⟩).elim
                    · obtain ⟨w1, hw1, _⟩ := h1 ha; exact (hbd ⟨w1.1, hw1⟩).elim
                    · obtain ⟨w2, hw2, _⟩ := h2 hb; exact (hbd ⟨w2.1, hw2⟩).elim
                    · simp only [ha, hb, ↓reduceDIte])
              invFun := Sum.elim
                (Quotient.lift (fun u => Quotient.mk _ ⟨u.1, hsub u.2⟩)
                  fun a b h => Quotient.sound (hlift a b h))
                (fun _ => Quotient.mk _ u₀)
              left_inv := fun q => Quotient.inductionOn q fun u => by
                by_cases hu : u.1 ∈ Λ₁
                · change Sum.elim _ _ (if _ : u.1 ∈ Λ₁ then _ else _) = _
                  rw [dif_pos hu]
                  exact Quotient.sound (Relation.EqvGen.refl _)
                · change Sum.elim _ _ (if _ : u.1 ∈ Λ₁ then _ else _) = _
                  rw [dif_neg hu]
                  exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (Or.inl ⟨hu₀, hu⟩))))
              right_inv := fun s => by
                cases s with
                | inl q => exact Quotient.inductionOn q fun u => by simp [u.2]
                | inr u => simp [hu₀] }
          simpa [Fintype.card_sum, compCount] using Fintype.card_congr eqv
    obtain ⟨C, hC⟩ := hcomp_const
    have hstep2 : (subEdgeGraph (regionGraph Λ₂) E₀).fkExpect ξ₂ p q f =
        (regionGraph Λ₁).fkEventProb (wiredPartition Λ₁) p q A := by
      have hopen : ∀ ω₀, openCount (fun e => ω₀ (eMap.symm e)) = openCount ω₀ := fun ω₀ => by
        unfold openCount
        refine Finset.card_bij (fun e _ => eMap.symm e)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => eMap.symm.injective h)
          (fun e he => ⟨eMap e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩, eMap.symm_apply_apply e⟩)
      have hclosed : ∀ ω₀, closedCount (fun e => ω₀ (eMap.symm e)) = closedCount ω₀ := fun ω₀ => by
        have h1 := openCount_add_closedCount (fun e => ω₀ (eMap.symm e))
        have h2 := openCount_add_closedCount ω₀
        have hc := Fintype.card_congr eMap
        rw [hopen ω₀, ← hc] at h1; omega
      have hwt : ∀ ω₀, (subEdgeGraph (regionGraph Λ₂) E₀).fkWeight ξ₂ p q ω₀ =
          q ^ C * (regionGraph Λ₁).fkWeight (wiredPartition Λ₁) p q (fun e => ω₀ (eMap.symm e)) := by
        intro ω₀; unfold fkWeight; rw [hC ω₀, hopen ω₀, hclosed ω₀, pow_add]; ring
      have hZ_eq : (subEdgeGraph (regionGraph Λ₂) E₀).fkZ ξ₂ p q =
          q ^ C * (regionGraph Λ₁).fkZ (wiredPartition Λ₁) p q := by
        unfold fkZ; rw [Finset.mul_sum]
        refine Finset.sum_bij (fun ω₀ _ => fun e => ω₀ (eMap.symm e))
          (fun _ _ => Finset.mem_univ _)
          (fun ω₁ _ ω₂ _ h => by funext e; simpa using congrFun h (eMap e))
          (fun ω₁ _ => ⟨fun e => ω₁ (eMap e), Finset.mem_univ _, by funext e; simp⟩)
          (fun ω₀ _ => hwt ω₀)
      have hqC_ne : q ^ C ≠ 0 := by positivity
      unfold fkExpect fkEventProb fkProb; rw [hZ_eq]
      refine Finset.sum_bij (fun ω₀ _ => fun e => ω₀ (eMap.symm e))
        (fun _ _ => Finset.mem_univ _)
        (fun ω₁ _ ω₂ _ h => by funext e; simpa using congrFun h (eMap e))
        (fun ω₁ _ => ⟨fun e => ω₁ (eMap e), Finset.mem_univ _, by funext e; simp⟩)
        (fun ω₀ _ => ?_)
      rw [hwt ω₀, mul_div_mul_left _ _ hqC_ne]
      dsimp only [f]; split_ifs <;> ring
    exact hstep1.trans_eq hstep2
  have hg_nn : ∀ η, 0 ≤ g η := fun η => by dsimp only [g]; split_ifs <;> norm_num
  have hg_eq : ∀ η ω₀, g (spliceCfg E₀ ω₀ η) = g η := fun η ω₀ => by
    dsimp only [g]
    have hiff := hB_out (spliceCfg E₀ ω₀ η) η (fun e he => by
      dsimp only [spliceCfg, E₀]; simp [he])
    by_cases h : B η
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  have hB_prob : (∑ η, (regionGraph Λ₂).fkProb ξ p q η * g η) =
      (regionGraph Λ₂).fkEventProb ξ p q B := by
    unfold fkEventProb; refine Finset.sum_congr rfl fun η _ => ?_
    dsimp only [g]; by_cases h : B η
    · change (regionGraph Λ₂).fkProb ξ p q η * @ite ℝ (B η) (Classical.propDecidable _) 1 0 =
        @ite ℝ (B η) (Classical.propDecidable _) ((regionGraph Λ₂).fkProb ξ p q η) 0
      rw [if_pos h, if_pos h, mul_one]
    · change (regionGraph Λ₂).fkProb ξ p q η * @ite ℝ (B η) (Classical.propDecidable _) 1 0 =
        @ite ℝ (B η) (Classical.propDecidable _) ((regionGraph Λ₂).fkProb ξ p q η) 0
      rw [if_neg h, if_neg h, mul_zero]
  calc (regionGraph Λ₂).fkExpect ξ p q (fun η =>
          (subEdgeGraph (regionGraph Λ₂) E₀).fkExpect
            (extPartition (regionGraph Λ₂) ξ E₀ η) p q
            (fun ω₀ => f (restrictEdgeCfg E₀ (spliceCfg E₀ ω₀ η)) * g (spliceCfg E₀ ω₀ η)))
      = ∑ η, (regionGraph Λ₂).fkProb ξ p q η *
          ((subEdgeGraph (regionGraph Λ₂) E₀).fkExpect
            (extPartition (regionGraph Λ₂) ξ E₀ η) p q f * g η) := by
        unfold fkExpect; refine Finset.sum_congr rfl fun η _ => ?_
        congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω₀ _ => ?_
        dsimp only; rw [restrictEdgeCfg_spliceCfg, hg_eq η ω₀, mul_assoc]
    _ ≤ ∑ η, (regionGraph Λ₂).fkProb ξ p q η *
          ((regionGraph Λ₁).fkEventProb (wiredPartition Λ₁) p q A * g η) :=
        Finset.sum_le_sum fun η _ =>
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hbound η) (hg_nn η))
            ((regionGraph Λ₂).fkProb_nonneg ξ hp0.le hp1.le hq0 η)
    _ = (regionGraph Λ₁).fkEventProb (wiredPartition Λ₁) p q A *
          (∑ η, (regionGraph Λ₂).fkProb ξ p q η * g η) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => by ring
    _ = (regionGraph Λ₁).fkEventProb (wiredPartition Λ₁) p q A *
          (regionGraph Λ₂).fkEventProb ξ p q B := by rw [hB_prob]

/-- **Finite-volume wired comparison**: if `Λ₁ ⊆ Λ₂` and `ξ` only identifies vertices outside `Λ₁`
or on `∂Λ₁`, then for every increasing event `A` on `inducedEdges Λ₁`,
`φ^ξ_{Λ₂,p,q}(A ∘ restrict) ≤ φ^1_{Λ₁,p,q}(A)`. -/
theorem region_le_wired {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    (ξ : Setoid {x : Site d // x ∈ Λ₂})
    (hξ_out : ∀ u v : {x : Site d // x ∈ Λ₂}, ξ.r u v → u = v ∨ (u.1 ∉ Λ₁ ∧ v.1 ∉ Λ₁) ∨
      (u.1 ∈ innerBoundary Λ₁ ∧ v.1 ∈ innerBoundary Λ₁) ∨
      (u.1 ∈ innerBoundary Λ₁ ∧ v.1 ∉ Λ₁) ∨ (u.1 ∉ Λ₁ ∧ v.1 ∈ innerBoundary Λ₁))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (A : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} → Prop)
    (hA_inc : ∀ ω₁ ω₂, ω₁ ≤ ω₂ → A ω₁ → A ω₂) :
    (regionGraph Λ₂).fkEventProb ξ p q (fun ω =>
      A (fun e => ω ⟨e.1, by
        have he := e.2; unfold inducedEdges at he ⊢
        rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd⟩⟩)) ≤
    (regionGraph Λ₁).fkEventProb (wiredPartition Λ₁) p q A := by
  have h := region_le_wired_mul_outside hsub ξ hξ_out hp0 hp1 hq A hA_inc (fun _ => True)
    (fun _ _ _ => Iff.rfl)
  have hB1 : (regionGraph Λ₂).fkEventProb ξ p q (fun _ => True) = 1 := by
    unfold fkEventProb
    have : ∀ ω, @ite ℝ True (Classical.propDecidable True) ((regionGraph Λ₂).fkProb ξ p q ω) 0 =
        (regionGraph Λ₂).fkProb ξ p q ω := fun _ => if_pos trivial
    simp_rw [this]
    exact (regionGraph Λ₂).sum_fkProb_eq_one ξ hp0.le hp1.le (lt_of_lt_of_le one_pos hq)
  rw [hB1, mul_one] at h
  exact (le_of_eq (by
    unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => by
      by_cases hA : A (fun e => ω ⟨e.1, by
        have he := e.2; unfold inducedEdges at he ⊢
        rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd⟩⟩)
      · rw [if_pos hA, if_pos ⟨hA, trivial⟩]
      · rw [if_neg hA, if_neg (fun h => hA h.1)])).trans h

end DomainMarkov

/-! ### 3. Sequential Monotone Coupling of Ordered Finite FK Laws -/

section MonotoneCoupling

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Sequential monotone coupling probability on `Config (Fin m) × Config (Fin m)` obtained by
sampling coordinates `0, ..., m-1` in order with shared independent uniform variables, where
`μ₁, μ₂` are strictly positive distributions whose conditional probabilities satisfy
`μ₁(ω_k = true | prefix₁) ≤ μ₂(ω_k = true | prefix₂)` whenever `prefix₁ ≤ prefix₂`. -/
private noncomputable def seqCouplingMass : ∀ (m : ℕ)
    (P₁ P₂ : Fin m → (Fin m → Bool) → ℝ),
    (Fin m → Bool) × (Fin m → Bool) → ℝ
  | 0, _, _, _ => 1
  | m + 1, P₁, P₂, (ω₁, ω₂) =>
    let rest₁ : Fin m → Bool := fun i => ω₁ i.castSucc
    let rest₂ : Fin m → Bool := fun i => ω₂ i.castSucc
    let p₁ := P₁ (Fin.last m) ω₁
    let p₂ := P₂ (Fin.last m) ω₂
    let pairMass (b₁ b₂ : Bool) : ℝ :=
      match b₁, b₂ with
      | true, true => min p₁ p₂
      | true, false => max (p₁ - p₂) 0
      | false, true => max (p₂ - p₁) 0
      | false, false => 1 - max p₁ p₂
    seqCouplingMass m
      (fun i w => P₁ i.castSucc (Fin.snoc w false))
      (fun i w => P₂ i.castSucc (Fin.snoc w false))
      (rest₁, rest₂) * pairMass (ω₁ (Fin.last m)) (ω₂ (Fin.last m))

/-- **Exact monotone coupling for ordered finite FK laws**: given `(G, ξ₁, p₁, q)` and
`(G, ξ₂, p₂, q)` with `ξ₁ ≤ ξ₂`, `0 < p₁ ≤ p₂ < 1`, `1 ≤ q`, there exists a probability
measure `π` on `Config E × Config E` supported on `{ω₁ ≤ ω₂}` with marginals
`G.fkProb ξ₁ p₁ q` and `G.fkProb ξ₂ p₂ q`. -/
theorem fk_monotone_coupling (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} {p₁ p₂ q : ℝ}
    (hξ : ξ₁ ≤ ξ₂) (hp₁0 : 0 < p₁) (hp : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q) :
    ∃ π : Config E × Config E → ℝ,
      (∀ p, 0 ≤ π p) ∧
      (∑ p, π p = 1) ∧
      (∀ ω₁ ω₂, 0 < π (ω₁, ω₂) → ω₁ ≤ ω₂) ∧
      (∀ ω₁, ∑ ω₂, π (ω₁, ω₂) = G.fkProb ξ₁ p₁ q ω₁) ∧
      (∀ ω₂, ∑ ω₁, π (ω₁, ω₂) = G.fkProb ξ₂ p₂ q ω₂) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- General finite-edge-set induction via `subEdgeGraph`!
  have hmain : ∀ (k : ℕ) (S : Finset E), S.card = k →
      ∀ (ζ₁ ζ₂ : Setoid V), ζ₁ ≤ ζ₂ →
      ∃ π : Config {e : E // e ∈ S} × Config {e : E // e ∈ S} → ℝ,
        (∀ pr, 0 ≤ π pr) ∧
        (∑ pr, π pr = 1) ∧
        (∀ ω₁ ω₂, 0 < π (ω₁, ω₂) → ω₁ ≤ ω₂) ∧
        (∀ ω₁, ∑ ω₂, π (ω₁, ω₂) = (subEdgeGraph G S).fkProb ζ₁ p₁ q ω₁) ∧
        (∀ ω₂, ∑ ω₁, π (ω₁, ω₂) = (subEdgeGraph G S).fkProb ζ₂ p₂ q ω₂) := by
    intro k; induction k with
    | zero =>
      intro S hcard ζ₁ ζ₂ _
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      have huniq : ∀ ω₁ ω₂ : Config {e : E // e ∈ (∅ : Finset E)}, ω₁ = ω₂ := fun _ _ => by
        funext e; exact (Finset.notMem_empty e.1 e.2).elim
      refine ⟨fun _ => 1, fun _ => zero_le_one, ?_, fun ω₁ ω₂ _ => (huniq ω₁ ω₂).le, ?_, ?_⟩
      · have hcard_c : Fintype.card (Config {e : E // e ∈ (∅ : Finset E)}) = 1 := by
          simp [Config]
        simp [Fintype.card_prod, hcard_c]
      · intro ω₁
        have hsum1 := (subEdgeGraph G ∅).sum_fkProb_eq_one ζ₁ hp₁0.le (hp.trans hp₂1.le) hq0
        rw [Finset.sum_eq_single ω₁ (fun ω₂ _ hne => (hne (huniq ω₂ ω₁)).elim) (fun h => (h (Finset.mem_univ _)).elim)] at hsum1
        rw [Finset.sum_eq_single ω₁ (fun ω₂ _ hne => (hne (huniq ω₂ ω₁)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
        exact hsum1.symm
      · intro ω₂
        have hsum1 := (subEdgeGraph G ∅).sum_fkProb_eq_one ζ₂ (hp₁0.trans_le hp).le hp₂1.le hq0
        rw [Finset.sum_eq_single ω₂ (fun ω₁ _ hne => (hne (huniq ω₁ ω₂)).elim) (fun h => (h (Finset.mem_univ _)).elim)] at hsum1
        rw [Finset.sum_eq_single ω₂ (fun ω₁ _ hne => (hne (huniq ω₁ ω₂)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
        exact hsum1.symm
    | succ k ih =>
      intro S hcard ζ₁ ζ₂ hζ
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let T : Finset E := S.erase e₀
      have hT_card : T.card = k := by
        rw [Finset.card_erase_of_mem he₀, hcard]; omega
      have he₀_notT : e₀ ∉ T := Finset.notMem_erase e₀ S
      let μ₁ := (subEdgeGraph G S).fkProb ζ₁ p₁ q
      let μ₂ := (subEdgeGraph G S).fkProb ζ₂ p₂ q
      -- Marginal probabilities of `e₀ = true` under `μ₁, μ₂`.
      let r₁ : ℝ := (subEdgeGraph G S).fkEventProb ζ₁ p₁ q (fun ω => ω ⟨e₀, he₀⟩ = true)
      let r₂ : ℝ := (subEdgeGraph G S).fkEventProb ζ₂ p₂ q (fun ω => ω ⟨e₀, he₀⟩ = true)
      have hr₁_pos : 0 < r₁ := by
        refine lt_of_lt_of_le ((subEdgeGraph G S).fkProb_pos ζ₁ hp₁0 (hp.trans_lt hp₂1) hq0 (fun _ => true)) ?_
        dsimp only [r₁]; unfold fkEventProb
        exact (Finset.single_le_sum
          (f := fun ω : Config {e : E // e ∈ S} => @ite ℝ (ω ⟨e₀, he₀⟩ = true) (Classical.propDecidable _) (μ₁ ω) 0)
          (fun ω _ => by
            by_cases h : ω ⟨e₀, he₀⟩ = true
            · simp only [h, ↓reduceIte]; exact (subEdgeGraph G S).fkProb_nonneg ζ₁ hp₁0.le (hp.trans hp₂1.le) hq0 ω
            · simp only [h, ↓reduceIte]; exact le_rfl)
          (Finset.mem_univ (fun _ => true))).trans_eq' (by simp [μ₁])
      have hr₁_lt1 : r₁ < 1 := by
        have hcomp := (subEdgeGraph G S).fkEventProb_compl ζ₁ hp₁0.le (hp.trans hp₂1.le) hq0 (fun ω => ω ⟨e₀, he₀⟩ = true)
        have hneg_pos : 0 < (subEdgeGraph G S).fkEventProb ζ₁ p₁ q (fun ω => ¬ ω ⟨e₀, he₀⟩ = true) := by
          refine lt_of_lt_of_le ((subEdgeGraph G S).fkProb_pos ζ₁ hp₁0 (hp.trans_lt hp₂1) hq0 (fun _ => false)) ?_
          unfold fkEventProb
          exact (Finset.single_le_sum
            (f := fun ω : Config {e : E // e ∈ S} => @ite ℝ (¬ ω ⟨e₀, he₀⟩ = true) (Classical.propDecidable _) (μ₁ ω) 0)
            (fun ω _ => by
              by_cases h : ¬ ω ⟨e₀, he₀⟩ = true
              · simp only [h, ↓reduceIte]; exact (subEdgeGraph G S).fkProb_nonneg ζ₁ hp₁0.le (hp.trans hp₂1.le) hq0 ω
              · simp only [h, ↓reduceIte]; exact le_rfl)
            (Finset.mem_univ (fun _ => false))).trans_eq' (by simp [μ₁])
        linarith
      have hr₂_pos : 0 < r₂ := by
        refine lt_of_lt_of_le ((subEdgeGraph G S).fkProb_pos ζ₂ (hp₁0.trans_le hp) hp₂1 hq0 (fun _ => true)) ?_
        dsimp only [r₂]; unfold fkEventProb
        exact (Finset.single_le_sum
          (f := fun ω : Config {e : E // e ∈ S} => @ite ℝ (ω ⟨e₀, he₀⟩ = true) (Classical.propDecidable _) (μ₂ ω) 0)
          (fun ω _ => by
            by_cases h : ω ⟨e₀, he₀⟩ = true
            · simp only [h, ↓reduceIte]; exact (subEdgeGraph G S).fkProb_nonneg ζ₂ (hp₁0.trans_le hp).le hp₂1.le hq0 ω
            · simp only [h, ↓reduceIte]; exact le_rfl)
          (Finset.mem_univ (fun _ => true))).trans_eq' (by simp [μ₂])
      have hr₂_lt1 : r₂ < 1 := by
        have hcomp := (subEdgeGraph G S).fkEventProb_compl ζ₂ (hp₁0.trans_le hp).le hp₂1.le hq0 (fun ω => ω ⟨e₀, he₀⟩ = true)
        have hneg_pos : 0 < (subEdgeGraph G S).fkEventProb ζ₂ p₂ q (fun ω => ¬ ω ⟨e₀, he₀⟩ = true) := by
          refine lt_of_lt_of_le ((subEdgeGraph G S).fkProb_pos ζ₂ (hp₁0.trans_le hp) hp₂1 hq0 (fun _ => false)) ?_
          unfold fkEventProb
          exact (Finset.single_le_sum
            (f := fun ω : Config {e : E // e ∈ S} => @ite ℝ (¬ ω ⟨e₀, he₀⟩ = true) (Classical.propDecidable _) (μ₂ ω) 0)
            (fun ω _ => by
              by_cases h : ¬ ω ⟨e₀, he₀⟩ = true
              · simp only [h, ↓reduceIte]; exact (subEdgeGraph G S).fkProb_nonneg ζ₂ (hp₁0.trans_le hp).le hp₂1.le hq0 ω
              · simp only [h, ↓reduceIte]; exact le_rfl)
            (Finset.mem_univ (fun _ => false))).trans_eq' (by simp [μ₂])
        linarith
      have hr_le : r₁ ≤ r₂ := by
        have h := (subEdgeGraph G S).fk_mono hζ hp₁0.le hp hp₂1.le hq
          (f := fun ω => if ω ⟨e₀, he₀⟩ = true then (1 : ℝ) else 0)
          (fun ω₁ ω₂ hle => by
            dsimp only
            by_cases h1 : ω₁ ⟨e₀, he₀⟩ = true
            · rw [if_pos h1, if_pos (hle _ h1)]
            · rw [if_neg h1]; split_ifs <;> norm_num)
        have heq1 : r₁ = (subEdgeGraph G S).fkExpect ζ₁ p₁ q (fun ω => if ω ⟨e₀, he₀⟩ = true then 1 else 0) := by
          dsimp only [r₁]; unfold fkEventProb fkExpect
          exact Finset.sum_congr rfl fun ω _ => by by_cases h : ω ⟨e₀, he₀⟩ = true <;> simp [h]
        have heq2 : r₂ = (subEdgeGraph G S).fkExpect ζ₂ p₂ q (fun ω => if ω ⟨e₀, he₀⟩ = true then 1 else 0) := by
          dsimp only [r₂]; unfold fkEventProb fkExpect
          exact Finset.sum_congr rfl fun ω _ => by by_cases h : ω ⟨e₀, he₀⟩ = true <;> simp [h]
        rwa [heq1, heq2]
      -- Conditioned on `e₀ = b`, the law on `T` is FK with partition `ζ` (if `b = false`)
      -- or `ζ` with `src e₀ ~ dst e₀` (if `b = true`).
      let joinPart (ζ : Setoid V) : Setoid V :=
        { r := Relation.EqvGen (fun u v => ζ.r u v ∨ (u = G.src e₀ ∧ v = G.dst e₀))
          iseqv := Relation.EqvGen.is_equivalence _ }
      have hjoin_mono : joinPart ζ₁ ≤ joinPart ζ₂ := by
        intro u v huv; induction huv with
        | rel a b hab =>
          exact Relation.EqvGen.rel a b (hab.elim (fun h => Or.inl (hζ h)) Or.inr)
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      have hbase_le_join : ∀ ζ : Setoid V, ζ ≤ joinPart ζ :=
        fun _ u v h => Relation.EqvGen.rel u v (Or.inl h)
      -- By IH, construct couplings for all 3 ordered pairs `(b₁, b₂) ∈ {(true,true), (false,true), (false,false)}`!
      obtain ⟨πTT, hTT_nn, hTT_sum, hTT_ord, hTT_m1, hTT_m2⟩ := ih T hT_card (joinPart ζ₁) (joinPart ζ₂) hjoin_mono
      obtain ⟨πFT, hFT_nn, hFT_sum, hFT_ord, hFT_m1, hFT_m2⟩ := ih T hT_card ζ₁ (joinPart ζ₂) (hζ.trans (hbase_le_join ζ₂))
      obtain ⟨πFF, hFF_nn, hFF_sum, hFF_ord, hFF_m1, hFF_m2⟩ := ih T hT_card ζ₁ ζ₂ hζ
      -- Helper: extending a config on `T` to `S` by setting `e₀ := b`.
      let extS (b : Bool) (ω : Config {e : E // e ∈ T}) : Config {e : E // e ∈ S} :=
        fun e => if h : e.1 = e₀ then b else ω ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
      let resT (ω : Config {e : E // e ∈ S}) : Config {e : E // e ∈ T} :=
        fun e => ω ⟨e.1, (Finset.mem_erase.mp e.2).2⟩
      -- Exact conditional factorization of `μ` on `S` given `ω ⟨e₀, he₀⟩ = b`.
      have hcond_law : ∀ (ζ : Setoid V) (p : ℝ) (hp0' : 0 < p) (hp1' : p < 1)
          (b : Bool) (ω : Config {e : E // e ∈ T}),
          let ζb := if b then joinPart ζ else ζ
          let rb := (subEdgeGraph G S).fkEventProb ζ p q (fun σ => σ ⟨e₀, he₀⟩ = b)
          (subEdgeGraph G S).fkProb ζ p q (extS b ω) / rb =
          (subEdgeGraph G T).fkProb ζb p q ω := by
        intro ζ p hp0' hp1' b ω ζb rb
        let E₀ : Finset {e : E // e ∈ S} := Finset.univ.filter fun e => e.1 ≠ e₀
        let eMap : {e : {e : E // e ∈ S} // e ∈ E₀} ≃ {e : E // e ∈ T} :=
          { toFun := fun e => ⟨e.1.1, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp e.2).2, e.1.2⟩⟩
            invFun := fun e => ⟨⟨e.1, (Finset.mem_erase.mp e.2).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp e.2).1⟩⟩
            left_inv := fun _ => by ext; rfl
            right_inv := fun _ => by ext; rfl }
        have hcomp_b : ∀ σ : Config {e : E // e ∈ T},
            (subEdgeGraph G S).compCount ζ (extS b σ) = (subEdgeGraph G T).compCount ζb σ := by
          intro σ
          letI : DecidableRel ((subEdgeGraph G S).connSetoid ζ (extS b σ)).r := Classical.decRel _
          letI : DecidableRel ((subEdgeGraph G T).connSetoid ζb σ).r := Classical.decRel _
          have hiff : ∀ u v : V,
              (subEdgeGraph G S).connRel ζ (extS b σ) u v ↔ (subEdgeGraph G T).connRel ζb σ u v := by
            intro u v; constructor
            · intro h; induction h with
              | rel x y hxy =>
                rcases hxy with hp | ⟨e, he, hend⟩
                · exact Relation.EqvGen.rel x y (Or.inl (by
                    cases b
                    · exact hp
                    · exact Relation.EqvGen.rel x y (Or.inl hp)))
                · by_cases heq : e.1 = e₀
                  · dsimp only [extS] at he; rw [dif_pos heq] at he
                    cases b
                    · cases he
                    · refine Relation.EqvGen.rel x y (Or.inl ?_)
                      rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
                      · rw [← h1, ← h2]
                        have hsrc : G.src e.1 = G.src e₀ := congrArg G.src heq
                        have hdst : G.dst e.1 = G.dst e₀ := congrArg G.dst heq
                        exact Relation.EqvGen.rel _ _ (Or.inr ⟨hsrc, hdst⟩)
                      · rw [← h1, ← h2]
                        have hsrc : G.src e.1 = G.src e₀ := congrArg G.src heq
                        have hdst : G.dst e.1 = G.dst e₀ := congrArg G.dst heq
                        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hsrc, hdst⟩))
                  · dsimp only [extS] at he; rw [dif_neg heq] at he
                    exact Relation.EqvGen.rel x y (Or.inr ⟨⟨e.1, Finset.mem_erase.mpr ⟨heq, e.2⟩⟩, he, hend⟩)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
            · intro h; induction h with
              | rel x y hxy =>
                rcases hxy with hp | ⟨e, he, hend⟩
                · cases b
                  · exact Relation.EqvGen.rel x y (Or.inl hp)
                  · rw [show ζb = joinPart ζ from if_pos rfl] at hp
                    induction hp with
                    | rel a c hac =>
                      rcases hac with hζ | ⟨rfl, rfl⟩
                      · exact Relation.EqvGen.rel a c (Or.inl hζ)
                      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e₀, he₀⟩, by simp [extS], Or.inl ⟨rfl, rfl⟩⟩)
                    | refl _ => exact Relation.EqvGen.refl _
                    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
                · exact Relation.EqvGen.rel x y (Or.inr ⟨⟨e.1, (Finset.mem_erase.mp e.2).2⟩,
                    by dsimp only [extS]; rw [dif_neg (Finset.mem_erase.mp e.2).1]; exact he, hend⟩)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
          exact Fintype.card_congr
            { toFun := Quotient.lift (Quotient.mk _) fun a c h => Quotient.sound ((hiff a c).mp h)
              invFun := Quotient.lift (Quotient.mk _) fun a c h => Quotient.sound ((hiff a c).mpr h)
              left_inv := fun q => Quotient.inductionOn q fun _ => rfl
              right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
        have hopen_b : ∀ σ : Config {e : E // e ∈ T},
            openCount (extS b σ) = openCount σ + if b then 1 else 0 := by
          intro σ; unfold openCount
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            refine Finset.card_bij (fun e he => ⟨e.1, Finset.mem_erase.mpr ⟨by
              intro h; have := (Finset.mem_filter.mp he).2; simp [extS, h] at this, e.2⟩⟩)
              (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := (Finset.mem_filter.mp he).2
                have hne : e.1 ≠ e₀ := fun h => by simp [extS, h] at this
                dsimp only [extS] at this; rwa [dif_neg hne] at this⟩)
              (fun _ _ _ _ h => Subtype.ext (congrArg (fun z => z.val) h))
              (fun e he => ⟨⟨e.1, (Finset.mem_erase.mp e.2).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                dsimp only [extS]; rw [dif_neg (Finset.mem_erase.mp e.2).1]; exact (Finset.mem_filter.mp he).2⟩,
                Subtype.ext rfl⟩)
          · simp only [↓reduceIte]
            have hmem : (⟨e₀, he₀⟩ : {e : E // e ∈ S}) ∈ Finset.univ.filter (fun e => extS true σ e = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [extS]⟩
            rw [← Finset.card_erase_add_one hmem]; congr 1
            refine Finset.card_bij (fun e he => ⟨e.1, Finset.mem_erase.mpr ⟨fun h =>
              (Finset.mem_erase.mp he).1 (Subtype.ext h), e.2⟩⟩)
              (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hne : e.1 ≠ e₀ := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
                have := (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2
                dsimp only [extS] at this; rwa [dif_neg hne] at this⟩)
              (fun _ _ _ _ h => Subtype.ext (congrArg (fun z => z.val) h))
              (fun e he => ⟨⟨e.1, (Finset.mem_erase.mp e.2).2⟩, Finset.mem_erase.mpr ⟨fun h =>
                (Finset.mem_erase.mp e.2).1 (congrArg (fun z => z.val) h),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  dsimp only [extS]; rw [dif_neg (Finset.mem_erase.mp e.2).1]; exact (Finset.mem_filter.mp he).2⟩⟩,
                Subtype.ext rfl⟩)
        have hclosed_b : ∀ σ : Config {e : E // e ∈ T},
            closedCount (extS b σ) = closedCount σ + if b then 0 else 1 := by
          intro σ
          have h1 := openCount_add_closedCount (extS b σ)
          have h2 := openCount_add_closedCount σ
          rw [hopen_b σ] at h1
          have hcs : Fintype.card {e : E // e ∈ S} = Fintype.card {e : E // e ∈ T} + 1 := by
            simp only [Fintype.card_coe, hT_card, hcard]
          rw [hcs] at h1
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h1 ⊢; omega
          · simp only [↓reduceIte, add_zero] at h1 ⊢; omega
        let c : ℝ := p ^ (if b then 1 else 0) * (1 - p) ^ (if b then 0 else 1)
        have hc_pos : 0 < c := mul_pos (pow_pos hp0' _) (pow_pos (sub_pos.mpr hp1') _)
        have hwt_b : ∀ σ : Config {e : E // e ∈ T},
            (subEdgeGraph G S).fkWeight ζ p q (extS b σ) = c * (subEdgeGraph G T).fkWeight ζb p q σ := by
          intro σ; unfold fkWeight; rw [hopen_b σ, hclosed_b σ, hcomp_b σ, pow_add, pow_add]; ring
        have hrb_eq : rb = c / (subEdgeGraph G S).fkZ ζ p q * (subEdgeGraph G T).fkZ ζb p q := by
          dsimp only [rb]; unfold fkEventProb fkProb
          have hsf : (∑ ω : Config {e : E // e ∈ S},
                @ite ℝ (ω ⟨e₀, he₀⟩ = b) (Classical.propDecidable _)
                  ((subEdgeGraph G S).fkWeight ζ p q ω / (subEdgeGraph G S).fkZ ζ p q) 0) =
              ∑ ω ∈ Finset.univ.filter (fun σ : Config {e : E // e ∈ S} => σ ⟨e₀, he₀⟩ = b),
                (subEdgeGraph G S).fkWeight ζ p q ω / (subEdgeGraph G S).fkZ ζ p q := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun ω _ => by by_cases h : ω ⟨e₀, he₀⟩ = b <;> simp [h]
          calc _ = ∑ ω ∈ Finset.univ.filter (fun σ : Config {e : E // e ∈ S} => σ ⟨e₀, he₀⟩ = b),
                  (subEdgeGraph G S).fkWeight ζ p q ω / (subEdgeGraph G S).fkZ ζ p q := by
                rw [← hsf]
            _ = _ := by
                unfold fkZ; rw [Finset.mul_sum]
                refine Finset.sum_bij (fun τ _ => resT τ) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
                · intro τ₁ h1 τ₂ h2 heq
                  funext e; by_cases h : e.1 = e₀
                  · have : e = ⟨e₀, he₀⟩ := Subtype.ext h; subst this
                    rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
                  · exact congrFun heq ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩
                · intro σ _
                  refine ⟨extS b σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [extS]⟩, ?_⟩
                  funext e; dsimp only [resT, extS]; rw [dif_neg (Finset.mem_erase.mp e.2).1]
                · intro τ hτ
                  have heq_ext : extS b (resT τ) = τ := by
                    funext e; dsimp only [extS, resT]
                    by_cases h : e.1 = e₀
                    · rw [dif_pos h]; have : e = ⟨e₀, he₀⟩ := Subtype.ext h; subst this
                      exact (Finset.mem_filter.mp hτ).2.symm
                    · rw [dif_neg h]
                  have hwt_eq := (congrArg ((subEdgeGraph G S).fkWeight ζ p q) heq_ext).symm.trans (hwt_b (resT τ))
                  rw [hwt_eq]; ring
        have hZ_pos : 0 < (subEdgeGraph G S).fkZ ζ p q := (subEdgeGraph G S).fkZ_pos ζ hp0' hp1' hq0
        have hfac_ne : c / (subEdgeGraph G S).fkZ ζ p q ≠ 0 := (div_pos hc_pos hZ_pos).ne'
        unfold fkProb; rw [hwt_b ω, hrb_eq]
        field_simp
      -- Combine the three couplings using the monotone coupling of `Bern(r₁)` and `Bern(r₂)`!
      let π : Config {e : E // e ∈ S} × Config {e : E // e ∈ S} → ℝ := fun ⟨ω₁, ω₂⟩ =>
        match ω₁ ⟨e₀, he₀⟩, ω₂ ⟨e₀, he₀⟩ with
        | true, true => r₁ * πTT (resT ω₁, resT ω₂)
        | false, true => (r₂ - r₁) * πFT (resT ω₁, resT ω₂)
        | false, false => (1 - r₂) * πFF (resT ω₁, resT ω₂)
        | true, false => 0
      have hext_res : ∀ ω : Config {e : E // e ∈ S}, extS (ω ⟨e₀, he₀⟩) (resT ω) = ω := fun ω => by
        funext e; dsimp only [extS, resT]
        by_cases h : e.1 = e₀
        · rw [dif_pos h]; congr 1; exact Subtype.ext h.symm
        · rw [dif_neg h]
      have hres_ext : ∀ b σ, resT (extS b σ) = σ := fun b σ => by
        funext e; dsimp only [resT, extS]; rw [dif_neg (Finset.mem_erase.mp e.2).1]
      have hsum_split : ∀ (g : Config {e : E // e ∈ S} → ℝ),
          ∑ ω : Config {e : E // e ∈ S}, g ω =
          (∑ σ : Config {e : E // e ∈ T}, g (extS true σ)) +
          (∑ σ : Config {e : E // e ∈ T}, g (extS false σ)) := by
        intro g
        have := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun ω : Config {e : E // e ∈ S} => ω ⟨e₀, he₀⟩ = true) (f := g)
        rw [← this]; congr 1
        · refine Finset.sum_bij (fun ω _ => resT ω) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro ω₁ h1 ω₂ h2 h; funext e; by_cases he : e.1 = e₀
            · have : e = ⟨e₀, he₀⟩ := Subtype.ext he; subst this
              rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
            · exact congrFun h ⟨e.1, Finset.mem_erase.mpr ⟨he, e.2⟩⟩
          · intro σ _; exact ⟨extS true σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [extS]⟩, hres_ext true σ⟩
          · intro ω hω; rw [← (Finset.mem_filter.mp hω).2, hext_res]
        · refine Finset.sum_bij (fun ω _ => resT ω) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro ω₁ h1 ω₂ h2 h; funext e; by_cases he : e.1 = e₀
            · have : e = ⟨e₀, he₀⟩ := Subtype.ext he; subst this
              have hb1 : ω₁ ⟨e₀, he₀⟩ = false := by cases h' : ω₁ ⟨e₀, he₀⟩; rfl; exact ((Finset.mem_filter.mp h1).2 h').elim
              have hb2 : ω₂ ⟨e₀, he₀⟩ = false := by cases h' : ω₂ ⟨e₀, he₀⟩; rfl; exact ((Finset.mem_filter.mp h2).2 h').elim
              rw [hb1, hb2]
            · exact congrFun h ⟨e.1, Finset.mem_erase.mpr ⟨he, e.2⟩⟩
          · intro σ _; exact ⟨extS false σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [extS]⟩, hres_ext false σ⟩
          · intro ω hω
            have hb : ω ⟨e₀, he₀⟩ = false := by cases h' : ω ⟨e₀, he₀⟩; rfl; exact ((Finset.mem_filter.mp hω).2 h').elim
            rw [← hb, hext_res]
      have hr₁_eq : (subEdgeGraph G S).fkEventProb ζ₁ p₁ q (fun σ => σ ⟨e₀, he₀⟩ = true) = r₁ := rfl
      have hr₂_eq : (subEdgeGraph G S).fkEventProb ζ₂ p₂ q (fun σ => σ ⟨e₀, he₀⟩ = true) = r₂ := rfl
      have hr₁_f : (subEdgeGraph G S).fkEventProb ζ₁ p₁ q (fun σ => σ ⟨e₀, he₀⟩ = false) = 1 - r₁ := by
        have := (subEdgeGraph G S).fkEventProb_compl ζ₁ hp₁0.le (hp.trans hp₂1.le) hq0 (fun σ => σ ⟨e₀, he₀⟩ = true)
        have heq : (subEdgeGraph G S).fkEventProb ζ₁ p₁ q (fun σ => σ ⟨e₀, he₀⟩ = false) =
            (subEdgeGraph G S).fkEventProb ζ₁ p₁ q (fun σ => ¬ σ ⟨e₀, he₀⟩ = true) := by
          unfold fkEventProb; exact Finset.sum_congr rfl fun σ _ => by cases h : σ ⟨e₀, he₀⟩ <;> simp [h]
        linarith
      have hr₂_f : (subEdgeGraph G S).fkEventProb ζ₂ p₂ q (fun σ => σ ⟨e₀, he₀⟩ = false) = 1 - r₂ := by
        have := (subEdgeGraph G S).fkEventProb_compl ζ₂ (hp₁0.trans_le hp).le hp₂1.le hq0 (fun σ => σ ⟨e₀, he₀⟩ = true)
        have heq : (subEdgeGraph G S).fkEventProb ζ₂ p₂ q (fun σ => σ ⟨e₀, he₀⟩ = false) =
            (subEdgeGraph G S).fkEventProb ζ₂ p₂ q (fun σ => ¬ σ ⟨e₀, he₀⟩ = true) := by
          unfold fkEventProb; exact Finset.sum_congr rfl fun σ _ => by cases h : σ ⟨e₀, he₀⟩ <;> simp [h]
        linarith
      have hmarg1 : ∀ ω₁, ∑ ω₂, π (ω₁, ω₂) = μ₁ ω₁ := by
        intro ω₁; rw [hsum_split]
        cases hb₁ : ω₁ ⟨e₀, he₀⟩
        · simp only [π, hb₁, hres_ext, extS, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          have : (∑ σ, (r₂ - r₁) * πFT (resT ω₁, σ)) + (∑ σ, (1 - r₂) * πFF (resT ω₁, σ)) =
              (r₂ - r₁) * (subEdgeGraph G T).fkProb ζ₁ p₁ q (resT ω₁) +
              (1 - r₂) * (subEdgeGraph G T).fkProb ζ₁ p₁ q (resT ω₁) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, hFT_m1, hFF_m1]
          rw [this]
          have hcl := hcond_law ζ₁ p₁ hp₁0 (hp.trans_lt hp₂1) false (resT ω₁)
          simp only [Bool.false_eq_true, ↓reduceIte, hr₁_f] at hcl
          have heq : extS false (resT ω₁) = ω₁ := by rw [← hb₁, hext_res]
          rw [heq] at hcl
          rw [← add_mul, show (r₂ - r₁) + (1 - r₂) = 1 - r₁ by ring, ← hcl]
          exact mul_div_cancel₀ _ (sub_pos.mpr hr₁_lt1).ne'
        · simp only [π, hb₁, hres_ext, extS, ↓reduceDIte, ↓reduceIte, Finset.sum_const_zero, add_zero]
          rw [← Finset.mul_sum, hTT_m1]
          have hcl := hcond_law ζ₁ p₁ hp₁0 (hp.trans_lt hp₂1) true (resT ω₁)
          simp only [↓reduceIte, hr₁_eq] at hcl
          have heq : extS true (resT ω₁) = ω₁ := by rw [← hb₁, hext_res]
          rw [heq] at hcl
          rw [← hcl]; exact mul_div_cancel₀ _ hr₁_pos.ne'
      have hmarg2 : ∀ ω₂, ∑ ω₁, π (ω₁, ω₂) = μ₂ ω₂ := by
        intro ω₂; rw [hsum_split]
        cases hb₂ : ω₂ ⟨e₀, he₀⟩
        · simp only [π, hb₂, hres_ext, extS, ↓reduceDIte, Finset.sum_const_zero, zero_add]
          rw [← Finset.mul_sum, hFF_m2]
          have hcl := hcond_law ζ₂ p₂ (hp₁0.trans_le hp) hp₂1 false (resT ω₂)
          simp only [Bool.false_eq_true, ↓reduceIte, hr₂_f] at hcl
          have heq : extS false (resT ω₂) = ω₂ := by rw [← hb₂, hext_res]
          rw [heq] at hcl
          rw [← hcl]; exact mul_div_cancel₀ _ (sub_pos.mpr hr₂_lt1).ne'
        · simp only [π, hb₂, hres_ext, extS, ↓reduceDIte]
          have : (∑ σ, r₁ * πTT (σ, resT ω₂)) + (∑ σ, (r₂ - r₁) * πFT (σ, resT ω₂)) =
              r₁ * (subEdgeGraph G T).fkProb (joinPart ζ₂) p₂ q (resT ω₂) +
              (r₂ - r₁) * (subEdgeGraph G T).fkProb (joinPart ζ₂) p₂ q (resT ω₂) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, hTT_m2, hFT_m2]
          rw [this]
          have hcl := hcond_law ζ₂ p₂ (hp₁0.trans_le hp) hp₂1 true (resT ω₂)
          simp only [↓reduceIte, hr₂_eq] at hcl
          have heq : extS true (resT ω₂) = ω₂ := by rw [← hb₂, hext_res]
          rw [heq] at hcl
          rw [← add_mul, show r₁ + (r₂ - r₁) = r₂ by ring, ← hcl]
          exact mul_div_cancel₀ _ hr₂_pos.ne'
      refine ⟨π, ?_, ?_, ?_, hmarg1, hmarg2⟩
      · rintro ⟨ω₁, ω₂⟩; dsimp only [π]
        cases ω₁ ⟨e₀, he₀⟩ <;> cases ω₂ ⟨e₀, he₀⟩
        · exact mul_nonneg (sub_nonneg.mpr hr₂_lt1.le) (hFF_nn _)
        · exact mul_nonneg (sub_nonneg.mpr hr_le) (hFT_nn _)
        · exact le_rfl
        · exact mul_nonneg hr₁_pos.le (hTT_nn _)
      · rw [Fintype.sum_prod_type]
        simp_rw [hmarg1]
        exact (subEdgeGraph G S).sum_fkProb_eq_one ζ₁ hp₁0.le (hp.trans hp₂1.le) hq0
      · intro ω₁ ω₂ hpos e he
        by_cases h : e.1 = e₀
        · have : e = ⟨e₀, he₀⟩ := Subtype.ext h; subst this
          dsimp only [π] at hpos; rw [he] at hpos
          cases h2 : ω₂ ⟨e₀, he₀⟩
          · rw [h2] at hpos; exact (lt_irrefl 0 hpos).elim
          · rfl
        · have hres_le : resT ω₁ ≤ resT ω₂ := by
            dsimp only [π] at hpos
            cases h1 : ω₁ ⟨e₀, he₀⟩ <;> cases h2 : ω₂ ⟨e₀, he₀⟩ <;> rw [h1, h2] at hpos
            · exact hFF_ord _ _ (pos_of_mul_pos_right hpos (sub_nonneg.mpr hr₂_lt1.le))
            · exact hFT_ord _ _ (pos_of_mul_pos_right hpos (sub_nonneg.mpr hr_le))
            · exact (lt_irrefl 0 hpos).elim
            · exact hTT_ord _ _ (pos_of_mul_pos_right hpos hr₁_pos.le)
          exact hres_le ⟨e.1, Finset.mem_erase.mpr ⟨h, e.2⟩⟩ he
  -- Specialize `hmain` to `S = Finset.univ`.
  obtain ⟨π₀, hnn, hsum, hord, hm1, hm2⟩ := hmain (Fintype.card E) Finset.univ (Finset.card_univ) ξ₁ ξ₂ hξ
  let eAll : {e : E // e ∈ (Finset.univ : Finset E)} ≃ E :=
    { toFun := Subtype.val
      invFun := fun e => ⟨e, Finset.mem_univ e⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let iso₁ : FinGraphIso (subEdgeGraph G Finset.univ) G ξ₁ ξ₁ :=
    { vertEquiv := Equiv.refl V, edgeEquiv := eAll, part_iff := fun _ _ => Iff.rfl,
      endpoints := fun _ => Or.inl ⟨rfl, rfl⟩ }
  let iso₂ : FinGraphIso (subEdgeGraph G Finset.univ) G ξ₂ ξ₂ :=
    { vertEquiv := Equiv.refl V, edgeEquiv := eAll, part_iff := fun _ _ => Iff.rfl,
      endpoints := fun _ => Or.inl ⟨rfl, rfl⟩ }
  let π : Config E × Config E → ℝ := fun ⟨ω₁, ω₂⟩ => π₀ (iso₁.pullCfg ω₁, iso₂.pullCfg ω₂)
  refine ⟨π, fun pr => hnn _, ?_, fun ω₁ ω₂ hpos e he => hord _ _ hpos ⟨e, Finset.mem_univ _⟩ he, ?_, ?_⟩
  · rw [← hsum]
    refine Finset.sum_bij (fun pr _ => (iso₁.pullCfg pr.1, iso₂.pullCfg pr.2)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Prod.ext
        (by have := congrArg iso₁.pushCfg (congrArg Prod.fst h); simpa [FinGraphIso.pushCfg_pullCfg] using this)
        (by have := congrArg iso₂.pushCfg (congrArg Prod.snd h); simpa [FinGraphIso.pushCfg_pullCfg] using this))
      (fun p _ => ⟨(iso₁.pushCfg p.1, iso₂.pushCfg p.2), Finset.mem_univ _,
        Prod.ext (iso₁.pullCfg_pushCfg p.1) (iso₂.pullCfg_pushCfg p.2)⟩)
      (fun _ _ => rfl)
  · intro ω₁
    have h := hm1 (iso₁.pullCfg ω₁)
    have h1 := iso₁.fkProb_eq p₁ q (iso₁.pullCfg ω₁)
    rw [iso₁.pushCfg_pullCfg] at h1
    rw [h1] at *
    rw [← h]
    refine Finset.sum_bij (fun ω₂ _ => iso₂.pullCfg ω₂) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ heq => by have := congrArg iso₂.pushCfg heq; simpa [FinGraphIso.pushCfg_pullCfg] using this)
      (fun ω₂ _ => ⟨iso₂.pushCfg ω₂, Finset.mem_univ _, iso₂.pullCfg_pushCfg ω₂⟩)
      (fun _ _ => rfl)
  · intro ω₂
    have h := hm2 (iso₂.pullCfg ω₂)
    have h2 := iso₂.fkProb_eq p₂ q (iso₂.pullCfg ω₂)
    rw [iso₂.pushCfg_pullCfg] at h2
    rw [h2] at *
    rw [← h]
    refine Finset.sum_bij (fun ω₁ _ => iso₁.pullCfg ω₁) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ heq => by have := congrArg iso₁.pushCfg heq; simpa [FinGraphIso.pushCfg_pullCfg] using this)
      (fun ω₁ _ => ⟨iso₁.pushCfg ω₁, Finset.mem_univ _, iso₁.pullCfg_pushCfg ω₁⟩)
      (fun _ _ => rfl)

/-- **Lipschitz monotone-coupling bound**: for any ordered FK laws `ξ₁ ≤ ξ₂`, `p₁ ≤ p₂`, `1 ≤ q`,
and any function `f` that is `L`-Lipschitz in Hamming distance on a subset `S ⊆ E`,
`E_{ξ₂,p₂}[f] - E_{ξ₁,p₁}[f] ≤ L * ∑_{e ∈ S} (E_{ξ₂,p₂}[ω_e] - E_{ξ₁,p₁}[ω_e])`. -/
theorem fk_coupling_lipschitz (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} {p₁ p₂ q L : ℝ}
    (hξ : ξ₁ ≤ ξ₂) (hp₁0 : 0 < p₁) (hp : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q)
    (S : Finset E) (f : Config E → ℝ)
    (hLip : ∀ ω₁ ω₂, ω₁ ≤ ω₂ →
      f ω₂ - f ω₁ ≤ L * ((S.filter (fun e => ω₁ e ≠ ω₂ e)).card : ℝ)) :
    G.fkExpect ξ₂ p₂ q f - G.fkExpect ξ₁ p₁ q f ≤
    L * ∑ e ∈ S, (G.fkExpect ξ₂ p₂ q (fun ω => if ω e = true then 1 else 0) -
                  G.fkExpect ξ₁ p₁ q (fun ω => if ω e = true then 1 else 0)) := by
  obtain ⟨π, hnn, _, hord, hm1, hm2⟩ := fk_monotone_coupling G hξ hp₁0 hp hp₂1 hq
  have hE1 : G.fkExpect ξ₁ p₁ q f = ∑ pr : Config E × Config E, π pr * f pr.1 := by
    rw [Fintype.sum_prod_type]; unfold fkExpect
    refine Finset.sum_congr rfl fun ω₁ _ => by dsimp only; rw [← Finset.sum_mul, hm1 ω₁]
  have hE2 : G.fkExpect ξ₂ p₂ q f = ∑ pr : Config E × Config E, π pr * f pr.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; unfold fkExpect
    refine Finset.sum_congr rfl fun ω₂ _ => by dsimp only; rw [← Finset.sum_mul, hm2 ω₂]
  have hdiff_e : ∀ e ∈ S,
      G.fkExpect ξ₂ p₂ q (fun ω => if ω e = true then 1 else 0) -
      G.fkExpect ξ₁ p₁ q (fun ω => if ω e = true then 1 else 0) =
      ∑ pr : Config E × Config E, π pr * if pr.1 e ≠ pr.2 e then (1 : ℝ) else 0 := by
    intro e _
    have h1 : G.fkExpect ξ₁ p₁ q (fun ω => if ω e = true then 1 else 0) =
        ∑ pr, π pr * if pr.1 e = true then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]; unfold fkExpect
      exact Finset.sum_congr rfl fun ω₁ _ => by
        rw [show (∑ y, π (ω₁, y) * if ω₁ e = true then (1 : ℝ) else 0) =
          (∑ y, π (ω₁, y)) * if ω₁ e = true then (1 : ℝ) else 0 from (Finset.sum_mul _ _ _).symm, hm1 ω₁]
    have h2 : G.fkExpect ξ₂ p₂ q (fun ω => if ω e = true then 1 else 0) =
        ∑ pr, π pr * if pr.2 e = true then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]; unfold fkExpect
      exact Finset.sum_congr rfl fun ω₂ _ => by
        rw [show (∑ x, π (x, ω₂) * if ω₂ e = true then (1 : ℝ) else 0) =
          (∑ x, π (x, ω₂)) * if ω₂ e = true then (1 : ℝ) else 0 from (Finset.sum_mul _ _ _).symm, hm2 ω₂]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ⟨ω₁, ω₂⟩ _ => ?_
    by_cases hpos : 0 < π (ω₁, ω₂)
    · have hle := hord ω₁ ω₂ hpos e
      cases ha : ω₁ e <;> cases hb : ω₂ e
      · simp [ha, hb]
      · simp [ha, hb]
      · have htrue : ω₂ e = true := hle ha
        rw [hb] at htrue; cases htrue
      · simp [ha, hb]
    · have hz : π (ω₁, ω₂) = 0 := le_antisymm (not_lt.mp hpos) (hnn _)
      simp [hz]
  rw [hE1, hE2, ← Finset.sum_sub_distrib]
  calc ∑ pr, (π pr * f pr.2 - π pr * f pr.1)
      = ∑ pr, π pr * (f pr.2 - f pr.1) := Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ pr, π pr * (L * ((S.filter (fun e => pr.1 e ≠ pr.2 e)).card : ℝ)) := by
        refine Finset.sum_le_sum fun ⟨ω₁, ω₂⟩ _ => ?_
        by_cases hpos : 0 < π (ω₁, ω₂)
        · exact mul_le_mul_of_nonneg_left (hLip ω₁ ω₂ (hord ω₁ ω₂ hpos)) (hnn _)
        · have hz : π (ω₁, ω₂) = 0 := le_antisymm (not_lt.mp hpos) (hnn _)
          simp [hz]
    _ = L * ∑ pr, π pr * ∑ e ∈ S, (if pr.1 e ≠ pr.2 e then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨ω₁, ω₂⟩ _ => ?_
        have hcard : ((S.filter (fun e => ω₁ e ≠ ω₂ e)).card : ℝ) =
            ∑ e ∈ S, (if ω₁ e ≠ ω₂ e then (1 : ℝ) else 0) := by
          rw [← Finset.sum_filter]; simp
        rw [hcard]; ring
    _ = L * ∑ e ∈ S, ∑ pr, π pr * (if pr.1 e ≠ pr.2 e then (1 : ℝ) else 0) := by
        congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = L * ∑ e ∈ S, (G.fkExpect ξ₂ p₂ q (fun ω => if ω e = true then 1 else 0) -
                      G.fkExpect ξ₁ p₁ q (fun ω => if ω e = true then 1 else 0)) := by
        congr 1; exact Finset.sum_congr rfl fun e he => (hdiff_e e he).symm

/-- **Event discrepancy bound**: for any event `A` supported on `S ⊆ E`,
`φ^{ξ₂}_{p₂}(A) - φ^{ξ₁}_{p₁}(A) ≤ ∑_{e ∈ S} (E_{ξ₂,p₂}[ω_e] - E_{ξ₁,p₁}[ω_e])`. -/
theorem fk_coupling_event_diff (G : FinGraph V E) {ξ₁ ξ₂ : Setoid V} {p₁ p₂ q : ℝ}
    (hξ : ξ₁ ≤ ξ₂) (hp₁0 : 0 < p₁) (hp : p₁ ≤ p₂) (hp₂1 : p₂ < 1) (hq : 1 ≤ q)
    (S : Finset E) (A : Config E → Prop)
    (hsupp : ∀ ω₁ ω₂, (∀ e ∈ S, ω₁ e = ω₂ e) → (A ω₁ ↔ A ω₂)) :
    G.fkEventProb ξ₂ p₂ q A - G.fkEventProb ξ₁ p₁ q A ≤
    ∑ e ∈ S, (G.fkExpect ξ₂ p₂ q (fun ω => if ω e = true then 1 else 0) -
              G.fkExpect ξ₁ p₁ q (fun ω => if ω e = true then 1 else 0)) := by
  classical
  let f : Config E → ℝ := fun ω => if A ω then 1 else 0
  have h := fk_coupling_lipschitz G hξ hp₁0 hp hp₂1 hq S f (L := 1) (fun ω₁ ω₂ _ => by
    dsimp only [f]
    by_cases heq : ∀ e ∈ S, ω₁ e = ω₂ e
    · have hiff := hsupp ω₁ ω₂ heq
      by_cases h1 : A ω₁
      · rw [if_pos (hiff.mp h1), if_pos h1]; simp
      · rw [if_neg (mt hiff.mpr h1), if_neg h1]; simp
    · push_neg at heq; obtain ⟨e, heS, hne⟩ := heq
      have hpos : (1 : ℝ) ≤ ((S.filter (fun e => ω₁ e ≠ ω₂ e)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hne⟩⟩
      split_ifs <;> linarith)
  rw [one_mul] at h
  have hE : ∀ ζ p, G.fkExpect ζ p q f = G.fkEventProb ζ p q A := fun ζ p => by
    unfold fkExpect fkEventProb; exact Finset.sum_congr rfl fun ω _ => by dsimp only [f]; split_ifs <;> ring
  rwa [hE, hE] at h

end MonotoneCoupling

/-! ### 4. Lattice Geometry, Translations, Reflections, and Discrepancy -/

section LatticeGeom

lemma supDist_self {d : ℕ} (x : Site d) : supDist x x = 0 := by
  unfold supDist; apply Nat.le_zero.mp; apply Finset.sup_le; intro i _; simp

lemma supDist_comm {d : ℕ} (x y : Site d) : supDist x y = supDist y x := by
  unfold supDist; congr 1; funext i; rw [show y i - x i = -(x i - y i) by ring, Int.natAbs_neg]

lemma supDist_triangle {d : ℕ} (x y z : Site d) : supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist; apply Finset.sup_le; intro i _
  have h1 : (x i - y i).natAbs ≤ Finset.univ.sup (fun j => (x j - y j).natAbs) :=
    Finset.le_sup (f := fun j => (x j - y j).natAbs) (Finset.mem_univ i)
  have h2 : (y i - z i).natAbs ≤ Finset.univ.sup (fun j => (y j - z j).natAbs) :=
    Finset.le_sup (f := fun j => (y j - z j).natAbs) (Finset.mem_univ i)
  have ht : (x i - z i).natAbs ≤ (x i - y i).natAbs + (y i - z i).natAbs := by
    have := Int.natAbs_add_le (x i - y i) (y i - z i)
    rwa [show x i - y i + (y i - z i) = x i - z i by ring] at this
  omega

lemma mem_Box_iff_supDist {d n : ℕ} {x : Site d} :
    x ∈ Box d n ↔ supDist x 0 ≤ n := by
  rw [mem_Box_iff]; unfold supDist
  constructor
  · intro h; apply Finset.sup_le; intro i _
    have hi := h i; simp only [Pi.zero_apply, sub_zero]; omega
  · intro h i
    have hi := (Finset.le_sup (f := fun j => (x j - (0 : Site d) j).natAbs) (Finset.mem_univ i)).trans h
    simp only [Pi.zero_apply, sub_zero] at hi; omega

lemma card_Box (d n : ℕ) : (Box d n).card = (2 * n + 1) ^ d := by
  unfold Box
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc]
  have h1 : ((n : ℤ) + 1 + (n : ℤ)).toNat = 2 * n + 1 := by omega
  simp [h1]

lemma mem_innerBoundary_Box_iff {d n : ℕ} {x : Site d} :
    x ∈ innerBoundary (Box d n) ↔ x ∈ Box d n ∧ ∃ i : Fin d, x i = (n : ℤ) ∨ x i = -(n : ℤ) := by
  unfold innerBoundary; rw [Finset.mem_filter]; constructor
  · rintro ⟨hx, i, hi | hi⟩
    · refine ⟨hx, i, Or.inl ?_⟩
      have hxb := mem_Box_iff.mp hx i; by_contra hne; apply hi; rw [mem_Box_iff]
      intro j; dsimp only [stepPos]; by_cases hj : j = i
      · subst hj; rw [Function.update_self]; constructor <;> omega
      · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp hx j
    · refine ⟨hx, i, Or.inr ?_⟩
      have hxb := mem_Box_iff.mp hx i; by_contra hne; apply hi; rw [mem_Box_iff]
      intro j; by_cases hj : j = i
      · subst hj; rw [Function.update_self]; constructor <;> omega
      · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp hx j
  · rintro ⟨hx, i, hpos | hneg⟩
    · refine ⟨hx, i, Or.inl fun hm => ?_⟩
      have := (mem_Box_iff.mp hm i).2; dsimp only [stepPos] at this; simp [hpos] at this
    · refine ⟨hx, i, Or.inr fun hm => ?_⟩
      have := (mem_Box_iff.mp hm i).1; simp [hneg] at this

lemma card_innerBoundary_Box_le (d n : ℕ) :
    (innerBoundary (Box d n)).card ≤ 2 * d * (2 * n + 1) ^ (d - 1) := by
  by_cases hd : d = 0
  · subst hd
    have : innerBoundary (Box 0 n) = ∅ := by
      ext x; simp [mem_innerBoundary_Box_iff]
    simp [this]
  let face (i : Fin d) (sgn : Bool) : Finset (Site d) :=
    (Box d n).filter fun x => x i = if sgn then (n : ℤ) else -(n : ℤ)
  have hsub : innerBoundary (Box d n) ⊆
      Finset.univ.biUnion fun p : Fin d × Bool => face p.1 p.2 := by
    intro x hx; rw [mem_innerBoundary_Box_iff] at hx
    obtain ⟨hxb, i, hpos | hneg⟩ := hx
    · exact Finset.mem_biUnion.mpr ⟨(i, true), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hxb, by simp [hpos]⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(i, false), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hxb, by dsimp only; rw [if_neg (by decide)]; exact hneg⟩⟩
  have hface_card : ∀ (i : Fin d) (sgn : Bool), (face i sgn).card ≤ (2 * n + 1) ^ (d - 1) := by
    intro i sgn
    let c : ℤ := if sgn then (n : ℤ) else -(n : ℤ)
    let cod := {j : Fin d // j ≠ i} → Finset.Icc (-(n : ℤ)) (n : ℤ)
    have hcard_cod : Fintype.card cod = (2 * n + 1) ^ (d - 1) := by
      rw [Fintype.card_fun]
      have h1 : Fintype.card (Finset.Icc (-(n : ℤ)) (n : ℤ)) = 2 * n + 1 := by
        rw [Fintype.card_coe, Int.card_Icc]; omega
      have h2 : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [h1, h2]
    rw [← hcard_cod]
    let f : {x : Site d // x ∈ face i sgn} → cod := fun x j =>
      ⟨x.1 j.1, Finset.mem_Icc.mpr (mem_Box_iff.mp (Finset.mem_filter.mp x.2).1 j.1)⟩
    have hf_inj : Function.Injective f := by
      intro x y h; apply Subtype.ext; funext j
      by_cases hj : j = i
      · subst hj
        have hx := (Finset.mem_filter.mp x.2).2
        have hy := (Finset.mem_filter.mp y.2).2
        rw [hx, hy]
      · exact congrArg Subtype.val (congrFun h ⟨j, hj⟩)
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective f hf_inj
  calc (innerBoundary (Box d n)).card
      ≤ (Finset.univ.biUnion fun p : Fin d × Bool => face p.1 p.2).card := Finset.card_le_card hsub
    _ ≤ ∑ p : Fin d × Bool, (face p.1 p.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin d × Bool, (2 * n + 1) ^ (d - 1) := Finset.sum_le_sum fun p _ => hface_card p.1 p.2
    _ = 2 * d * (2 * n + 1) ^ (d - 1) := by
        simp [Fintype.card_prod, Fintype.card_fin]; ring

/-- Translate a finite region `Λ` by `z : Site d`. -/
def translateRegion {d : ℕ} (z : Site d) (Λ : Finset (Site d)) : Finset (Site d) :=
  Λ.image (fun x => z + x)

lemma mem_translateRegion_iff {d : ℕ} {z : Site d} {Λ : Finset (Site d)} {x : Site d} :
    x ∈ translateRegion z Λ ↔ x - z ∈ Λ := by
  unfold translateRegion; rw [Finset.mem_image]; constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨x - z, h, by abel⟩

lemma innerBoundary_translateRegion {d : ℕ} (z : Site d) (Λ : Finset (Site d)) :
    innerBoundary (translateRegion z Λ) = translateRegion z (innerBoundary Λ) := by
  ext x; simp only [innerBoundary, Finset.mem_filter, mem_translateRegion_iff]
  constructor
  · rintro ⟨hx, i, h | h⟩
    · refine ⟨hx, i, Or.inl fun hm => h ?_⟩
      rwa [show stepPos x i - z = stepPos (x - z) i by
        funext j; dsimp only [stepPos]; by_cases hj : j = i
        · subst hj; simp; ring
        · simp [hj]]
    · refine ⟨hx, i, Or.inr fun hm => h ?_⟩
      rwa [show Function.update x i (x i - 1) - z = Function.update (x - z) i ((x - z) i - 1) by
        funext j; by_cases hj : j = i
        · subst hj; simp; ring
        · simp [hj]]
  · rintro ⟨hx, i, h | h⟩
    · refine ⟨hx, i, Or.inl fun hm => h ?_⟩
      rwa [show stepPos x i - z = stepPos (x - z) i by
        funext j; dsimp only [stepPos]; by_cases hj : j = i
        · subst hj; simp; ring
        · simp [hj]] at hm
    · refine ⟨hx, i, Or.inr fun hm => h ?_⟩
      rwa [show Function.update x i (x i - 1) - z = Function.update (x - z) i ((x - z) i - 1) by
        funext j; by_cases hj : j = i
        · subst hj; simp; ring
        · simp [hj]] at hm

/-- Translation graph isomorphism between `regionGraph Λ` and `regionGraph (translateRegion z Λ)`. -/
def regionTranslateIso {d : ℕ} (z : Site d) (Λ : Finset (Site d))
    (wired : Bool) :
    FinGraphIso (regionGraph Λ) (regionGraph (translateRegion z Λ))
      (if wired then wiredPartition Λ else freePartition)
      (if wired then wiredPartition (translateRegion z Λ) else freePartition) where
  vertEquiv :=
    { toFun := fun x => ⟨z + x.1, mem_translateRegion_iff.mpr (by simpa using x.2)⟩
      invFun := fun x => ⟨x.1 - z, mem_translateRegion_iff.mp x.2⟩
      left_inv := fun x => Subtype.ext (by funext j; simp)
      right_inv := fun x => Subtype.ext (by funext j; simp) }
  edgeEquiv :=
    { toFun := fun e => ⟨(z + e.1.1, e.1.2), by
        have he := Finset.mem_filter.mp e.2
        have hp := Finset.mem_product.mp he.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_translateRegion_iff.mpr (by simpa using hp.1), Finset.mem_univ _⟩,
          mem_translateRegion_iff.mpr ?_⟩
        rw [show stepPos (z + e.1.1) e.1.2 - z = stepPos e.1.1 e.1.2 by
          funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2
          · subst hj; simp; ring
          · simp [hj]]
        exact he.2⟩
      invFun := fun e => ⟨(e.1.1 - z, e.1.2), by
        have he := Finset.mem_filter.mp e.2
        have hp := Finset.mem_product.mp he.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_translateRegion_iff.mp hp.1, Finset.mem_univ _⟩, ?_⟩
        rw [show stepPos (e.1.1 - z) e.1.2 = stepPos e.1.1 e.1.2 - z by
          funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2
          · subst hj; simp; ring
          · simp [hj]]
        exact mem_translateRegion_iff.mp he.2⟩
      left_inv := fun e => Subtype.ext (Prod.ext (by funext j; simp) rfl)
      right_inv := fun e => Subtype.ext (Prod.ext (by funext j; simp) rfl) }
  part_iff := fun u v => by
    cases wired
    · change u = v ↔ (⟨z + u.1, _⟩ : {x : Site d // x ∈ translateRegion z Λ}) = ⟨z + v.1, _⟩
      exact ⟨fun h => Subtype.ext (by rw [h]), fun h => Subtype.ext (add_left_cancel (congrArg Subtype.val h))⟩
    · change (u = v ∨ (u.1 ∈ innerBoundary Λ ∧ v.1 ∈ innerBoundary Λ)) ↔
        ((⟨z + u.1, _⟩ : {x : Site d // x ∈ translateRegion z Λ}) = ⟨z + v.1, _⟩ ∨
          (z + u.1 ∈ innerBoundary (translateRegion z Λ) ∧ z + v.1 ∈ innerBoundary (translateRegion z Λ)))
      simp only [innerBoundary_translateRegion, mem_translateRegion_iff, add_sub_cancel_left, Subtype.ext_iff]
      exact ⟨fun h => h.elim (fun he => Or.inl (by rw [he])) Or.inr,
             fun h => h.elim (fun he => Or.inl (add_left_cancel he)) Or.inr⟩
  endpoints := fun e => Or.inl ⟨Subtype.ext rfl, Subtype.ext (by
    funext j; dsimp only [regionGraph, stepPos]; by_cases hj : j = e.1.2
    · subst hj; simp; ring
    · simp [hj])⟩

/-- Reflect a site across the hyperplane `x_i = c`. -/
def reflectSite {d : ℕ} (i : Fin d) (c : ℤ) (x : Site d) : Site d :=
  Function.update x i (2 * c - x i)

lemma reflectSite_invol {d : ℕ} (i : Fin d) (c : ℤ) (x : Site d) :
    reflectSite i c (reflectSite i c x) = x := by
  funext j; dsimp only [reflectSite]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma reflectSite_stepPos {d : ℕ} (i : Fin d) (c : ℤ) (x : Site d) (j : Fin d) :
    reflectSite i c (stepPos x j) =
      if j = i then Function.update (reflectSite i c x) i (reflectSite i c x i - 1)
      else stepPos (reflectSite i c x) j := by
  funext l; by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, reflectSite, stepPos]
    by_cases hl : l = j
    · subst hl; simp; ring
    · simp [hl]
  · simp only [hji, ↓reduceIte, reflectSite, stepPos]
    by_cases hlj : l = j
    · subst hlj; simp [hji]
    · by_cases hli : l = i
      · subst hli; simp [hji, hlj]
      · simp [hlj, hli]

/-- Reflect a region `Λ` across `x_i = c`. -/
def reflectRegion {d : ℕ} (i : Fin d) (c : ℤ) (Λ : Finset (Site d)) : Finset (Site d) :=
  Λ.image (reflectSite i c)

lemma mem_reflectRegion_iff {d : ℕ} {i : Fin d} {c : ℤ} {Λ : Finset (Site d)} {x : Site d} :
    x ∈ reflectRegion i c Λ ↔ reflectSite i c x ∈ Λ := by
  unfold reflectRegion; rw [Finset.mem_image]; constructor
  · rintro ⟨y, hy, rfl⟩; rwa [reflectSite_invol]
  · intro h; exact ⟨reflectSite i c x, h, reflectSite_invol i c x⟩

/-- Reflection graph isomorphism preserving `freePartition`. -/
def regionReflectFreeIso {d : ℕ} (i : Fin d) (c : ℤ) (Λ : Finset (Site d)) :
    FinGraphIso (regionGraph Λ) (regionGraph (reflectRegion i c Λ)) freePartition freePartition where
  vertEquiv :=
    { toFun := fun x => ⟨reflectSite i c x.1, mem_reflectRegion_iff.mpr (by simpa [reflectSite_invol] using x.2)⟩
      invFun := fun x => ⟨reflectSite i c x.1, mem_reflectRegion_iff.mp x.2⟩
      left_inv := fun x => Subtype.ext (reflectSite_invol i c x.1)
      right_inv := fun x => Subtype.ext (reflectSite_invol i c x.1) }
  edgeEquiv :=
    let mapE (e : LatticeEdge d) : LatticeEdge d :=
      if e.2 = i then (Function.update (reflectSite i c e.1) i (reflectSite i c e.1 i - 1), e.2)
      else (reflectSite i c e.1, e.2)
    have hinvE : ∀ e : LatticeEdge d, mapE (mapE e) = e := fun e => by
      dsimp only [mapE]
      by_cases h : e.2 = i
      · simp only [h, ↓reduceIte]
        have h2 : e.2 = i := h
        exact Prod.ext (by
          funext l; dsimp only [reflectSite]
          by_cases hl : l = i
          · subst hl; simp; ring
          · simp [hl]) h2.symm
      · simp [h, reflectSite_invol]
    have hmemE : ∀ e ∈ inducedEdges Λ, mapE e ∈ inducedEdges (reflectRegion i c Λ) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
      have hs := (Finset.mem_product.mp hp).1
      dsimp only [mapE]
      by_cases h : e.2 = i
      · simp only [h, ↓reduceIte]
        have hstep := reflectSite_stepPos i c e.1 i
        simp only [↓reduceIte] at hstep
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_reflectRegion_iff.mpr ?_, Finset.mem_univ _⟩,
          mem_reflectRegion_iff.mpr ?_⟩
        · rw [← hstep, reflectSite_invol, ← h]; exact hd
        · have : stepPos (Function.update (reflectSite i c e.1) i (reflectSite i c e.1 i - 1)) i =
              reflectSite i c e.1 := by funext l; dsimp only [stepPos]; by_cases hl : l = i <;> simp [hl]
          rw [this, reflectSite_invol]; exact hs
      · simp only [h, ↓reduceIte]
        have hstep := reflectSite_stepPos i c e.1 e.2
        simp only [h, ↓reduceIte] at hstep
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨mem_reflectRegion_iff.mpr (by simpa [reflectSite_invol] using hs), Finset.mem_univ _⟩,
          mem_reflectRegion_iff.mpr (by rw [← hstep, reflectSite_invol]; exact hd)⟩
    have hmemE_back : ∀ e ∈ inducedEdges (reflectRegion i c Λ), mapE e ∈ inducedEdges Λ := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
      have hs := (Finset.mem_product.mp hp).1
      dsimp only [mapE]
      by_cases h : e.2 = i
      · simp only [h, ↓reduceIte]
        have hstep := reflectSite_stepPos i c e.1 i
        simp only [↓reduceIte] at hstep
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · rw [← hstep]; have he2 : e.2 = i := h; rw [he2] at hd; exact mem_reflectRegion_iff.mp hd
        · have : stepPos (Function.update (reflectSite i c e.1) i (reflectSite i c e.1 i - 1)) i =
              reflectSite i c e.1 := by funext l; dsimp only [stepPos]; by_cases hl : l = i <;> simp [hl]
          rw [this]; exact mem_reflectRegion_iff.mp hs
      · simp only [h, ↓reduceIte]
        have hstep := reflectSite_stepPos i c e.1 e.2
        simp only [h, ↓reduceIte] at hstep
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_reflectRegion_iff.mp hs, Finset.mem_univ _⟩,
          by rw [← hstep]; exact mem_reflectRegion_iff.mp hd⟩
    { toFun := fun e => ⟨mapE e.1, hmemE e.1 e.2⟩
      invFun := fun e => ⟨mapE e.1, hmemE_back e.1 e.2⟩
      left_inv := fun e => Subtype.ext (hinvE e.1)
      right_inv := fun e => Subtype.ext (hinvE e.1) }
  part_iff := fun u v => by
    change u = v ↔ (⟨reflectSite i c u.1, _⟩ : {x : Site d // x ∈ reflectRegion i c Λ}) = ⟨reflectSite i c v.1, _⟩
    exact ⟨fun h => Subtype.ext (by rw [h]),
      fun h => Subtype.ext (by have := congrArg (reflectSite i c) (congrArg Subtype.val h); simpa [reflectSite_invol] using this)⟩
  endpoints := fun e => by
    dsimp only [regionGraph]
    by_cases h : e.1.2 = i
    · refine Or.inr ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · have he_val : (if e.1.2 = i then (Function.update (reflectSite i c e.1.1) i (reflectSite i c e.1.1 i - 1), e.1.2)
            else (reflectSite i c e.1.1, e.1.2)) =
            (Function.update (reflectSite i c e.1.1) i (reflectSite i c e.1.1 i - 1), e.1.2) := if_pos h
        have hstep := reflectSite_stepPos i c e.1.1 i
        simp only [↓reduceIte] at hstep
        refine (congrArg Prod.fst he_val).trans ?_
        have hdst : (stepPos e.1.1 e.1.2) = (stepPos e.1.1 i) := congrArg (stepPos e.1.1) h
        change Function.update (reflectSite i c e.1.1) i (reflectSite i c e.1.1 i - 1) =
          reflectSite i c (stepPos e.1.1 e.1.2)
        rw [hdst]; exact hstep.symm
      · have he_val : (if e.1.2 = i then (Function.update (reflectSite i c e.1.1) i (reflectSite i c e.1.1 i - 1), e.1.2)
            else (reflectSite i c e.1.1, e.1.2)) =
            (Function.update (reflectSite i c e.1.1) i (reflectSite i c e.1.1 i - 1), e.1.2) := if_pos h
        have h1 := congrArg Prod.fst he_val
        have h2 := congrArg Prod.snd he_val
        change stepPos (if e.1.2 = i then (Function.update (reflectSite i c e.1.1) i (reflectSite i c e.1.1 i - 1), e.1.2)
            else (reflectSite i c e.1.1, e.1.2)).1
          (if e.1.2 = i then (Function.update (reflectSite i c e.1.1) i (reflectSite i c e.1.1 i - 1), e.1.2)
            else (reflectSite i c e.1.1, e.1.2)).2 = reflectSite i c e.1.1
        rw [h1, h2, h]
        funext l; dsimp only [stepPos]; by_cases hl : l = i <;> simp [hl]
    · refine Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · have he_val : (if e.1.2 = i then (Function.update (reflectSite i c e.1.1) i (reflectSite i c e.1.1 i - 1), e.1.2)
            else (reflectSite i c e.1.1, e.1.2)) = (reflectSite i c e.1.1, e.1.2) := if_neg h
        exact congrArg Prod.fst he_val
      · have he_val : (if e.1.2 = i then (Function.update (reflectSite i c e.1.1) i (reflectSite i c e.1.1 i - 1), e.1.2)
            else (reflectSite i c e.1.1, e.1.2)) = (reflectSite i c e.1.1, e.1.2) := if_neg h
        have h1 := congrArg Prod.fst he_val
        have h2 := congrArg Prod.snd he_val
        change stepPos (if e.1.2 = i then (Function.update (reflectSite i c e.1.1) i (reflectSite i c e.1.1 i - 1), e.1.2)
            else (reflectSite i c e.1.1, e.1.2)).1
          (if e.1.2 = i then (Function.update (reflectSite i c e.1.1) i (reflectSite i c e.1.1 i - 1), e.1.2)
            else (reflectSite i c e.1.1, e.1.2)).2 = reflectSite i c (stepPos e.1.1 e.1.2)
        rw [h1, h2]
        have hstep := reflectSite_stepPos i c e.1.1 e.1.2
        simp only [h, ↓reduceIte] at hstep
        exact hstep.symm

/-- **Central edge discrepancy `Δ_R(p)`** on `B_R`: max over orientations `i : Fin d` of
`φ^1_{B_R,p,q}(ω(0, i)) - φ^0_{B_R,p,q}(ω(0, i))`. -/
noncomputable def centralDisc {d : ℕ} (hd : 0 < d) (R : ℕ) (p q : ℝ) (i : Fin d) : ℝ :=
  if hR : 1 ≤ R then
    let e0 : {e : LatticeEdge d // e ∈ inducedEdges (Box d R)} :=
      ⟨(0, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨zero_mem_Box d R, Finset.mem_univ _⟩, by
        rw [mem_Box_iff]; intro j; dsimp only [stepPos]
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]⟩⟩
    (regionGraph (Box d R)).fkExpect (wiredPartition (Box d R)) p q (fun ω => if ω e0 = true then 1 else 0) -
    (regionGraph (Box d R)).fkExpect freePartition p q (fun ω => if ω e0 = true then 1 else 0)
  else 1

noncomputable def disc {d : ℕ} (hd : 0 < d) (R : ℕ) (p q : ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i => centralDisc hd R p q i)

lemma centralDisc_nonneg {d : ℕ} (hd : 0 < d) (R : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q) (i : Fin d) :
    0 ≤ centralDisc hd R p q i := by
  unfold centralDisc; split_ifs with hR
  · let e0 : {e : LatticeEdge d // e ∈ inducedEdges (Box d R)} :=
      ⟨(0, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨zero_mem_Box d R, Finset.mem_univ _⟩, by
        rw [mem_Box_iff]; intro j; dsimp only [stepPos]
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]⟩⟩
    refine sub_nonneg.mpr ((regionGraph (Box d R)).fk_mono bot_le hp0 le_rfl hp1 hq
      (f := fun ω => if ω e0 = true then (1 : ℝ) else 0) ?_)
    intro ω₁ ω₂ hle; dsimp only
    by_cases h1 : ω₁ e0 = true
    · rw [if_pos h1, if_pos (hle e0 h1)]
    · rw [if_neg h1]; split_ifs <;> norm_num
  · exact zero_le_one

lemma disc_nonneg {d : ℕ} (hd : 0 < d) (R : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 1 ≤ q) :
    0 ≤ disc hd R p q :=
  (centralDisc_nonneg hd R hp0 hp1 hq ⟨0, hd⟩).trans
    (Finset.le_sup' (f := fun i => centralDisc hd R p q i) (Finset.mem_univ _))

lemma region_free_le_region_expect {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    (ξ : Setoid {x : Site d // x ∈ Λ₂}) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (f : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} → ℝ) (hf_inc : IsIncreasing f) :
    (regionGraph Λ₁).fkExpect freePartition p q f ≤
    (regionGraph Λ₂).fkExpect ξ p q (fun ω => f (fun e => ω ⟨e.1, by
      have he := e.2; unfold inducedEdges at he ⊢
      rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd⟩⟩)) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let E₀ : Finset {e : LatticeEdge d // e ∈ inducedEdges Λ₂} :=
    Finset.univ.filter fun e => e.1 ∈ inducedEdges Λ₁
  let eMap : {e : {e : LatticeEdge d // e ∈ inducedEdges Λ₂} // e ∈ E₀} ≃
      {e : LatticeEdge d // e ∈ inducedEdges Λ₁} :=
    { toFun := fun e => ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
      invFun := fun e => ⟨⟨e.1, by
        have he := e.2; unfold inducedEdges at he ⊢
        rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
      left_inv := fun _ => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun _ => by apply Subtype.ext; rfl }
  let g : Config {e : {e : LatticeEdge d // e ∈ inducedEdges Λ₂} // e ∈ E₀} → ℝ :=
    fun ω₀ => f (fun e => ω₀ (eMap.symm e))
  have hg_inc : IsIncreasing g := fun ω₁ ω₂ hle => hf_inc _ _ fun e he => hle _ he
  have hsand := (fkExpect_local_sandwich (regionGraph Λ₂) ξ E₀ hp0 hp1 hq g hg_inc).1
  have hlhs : (subEdgeGraph (regionGraph Λ₂) E₀).fkExpect freePartition p q g =
      (regionGraph Λ₁).fkExpect freePartition p q f := by
    let v_out := (Λ₂ \ Λ₁).card
    have hcomp : ∀ ω₀ : Config {e : {e : LatticeEdge d // e ∈ inducedEdges Λ₂} // e ∈ E₀},
        (subEdgeGraph (regionGraph Λ₂) E₀).compCount freePartition ω₀ =
        (regionGraph Λ₁).compCount freePartition (fun e => ω₀ (eMap.symm e)) + v_out := by
      intro ω₀
      let ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} := fun e => ω₀ (eMap.symm e)
      letI : DecidableRel ((subEdgeGraph (regionGraph Λ₂) E₀).connSetoid freePartition ω₀).r := Classical.decRel _
      letI : DecidableRel ((regionGraph Λ₁).connSetoid freePartition ω₁).r := Classical.decRel _
      have hsrc_in : ∀ e : {e : {e : LatticeEdge d // e ∈ inducedEdges Λ₂} // e ∈ E₀},
          ((subEdgeGraph (regionGraph Λ₂) E₀).src e).1 ∈ Λ₁ := fun e =>
        (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).1).1
      have hdst_in : ∀ e : {e : {e : LatticeEdge d // e ∈ inducedEdges Λ₂} // e ∈ E₀},
          ((subEdgeGraph (regionGraph Λ₂) E₀).dst e).1 ∈ Λ₁ := fun e =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).2
      have hnc : ∀ u v : {x : Site d // x ∈ Λ₂},
          (subEdgeGraph (regionGraph Λ₂) E₀).connRel freePartition ω₀ u v →
          (u.1 ∈ Λ₁ ↔ v.1 ∈ Λ₁) ∧
          (∀ (hu : u.1 ∈ Λ₁) (hv : v.1 ∈ Λ₁),
            (regionGraph Λ₁).connRel freePartition ω₁ ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∧
          (u.1 ∉ Λ₁ → u = v) := by
        intro u v hr; induction hr with
        | rel a b hab =>
          rcases hab with rfl | ⟨e, he, hend⟩
          · exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _, fun _ => rfl⟩
          · have ha1 : a.1 ∈ Λ₁ := by rcases hend with ⟨h1, _⟩ | ⟨_, h1⟩; exact h1 ▸ hsrc_in e; exact h1 ▸ hdst_in e
            have hb1 : b.1 ∈ Λ₁ := by rcases hend with ⟨_, h2⟩ | ⟨h2, _⟩; exact h2 ▸ hdst_in e; exact h2 ▸ hsrc_in e
            refine ⟨⟨fun _ => hb1, fun _ => ha1⟩, fun _ _ => Relation.EqvGen.rel _ _
              (Or.inr ⟨eMap e, by simpa [ω₁] using he, ?_⟩), fun hna => (hna ha1).elim⟩
            rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · exact Or.inl ⟨Subtype.ext (congrArg (fun z => z.val) h1), Subtype.ext (congrArg (fun z => z.val) h2)⟩
            · exact Or.inr ⟨Subtype.ext (congrArg (fun z => z.val) h2), Subtype.ext (congrArg (fun z => z.val) h1)⟩
        | refl _ => exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _, fun _ => rfl⟩
        | symm _ _ _ ih => exact ⟨ih.1.symm, fun hb ha => Relation.EqvGen.symm _ _ (ih.2.1 ha hb), fun hnb => (ih.2.2 (fun ha => hnb (ih.1.mp ha))).symm⟩
        | trans _ _ _ _ _ ih1 ih2 =>
          exact ⟨ih1.1.trans ih2.1, fun ha hc => Relation.EqvGen.trans _ _ _ (ih1.2.1 ha (ih1.1.mp ha)) (ih2.2.1 (ih1.1.mp ha) hc),
            fun hna => (ih1.2.2 hna).trans (ih2.2.2 (fun hb => hna (ih1.1.mpr hb)))⟩
      have hlift : ∀ u v : {x : Site d // x ∈ Λ₁},
          (regionGraph Λ₁).connRel freePartition ω₁ u v →
          (subEdgeGraph (regionGraph Λ₂) E₀).connRel freePartition ω₀ ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ := by
        intro u v hr; induction hr with
        | rel a b hab =>
          rcases hab with rfl | ⟨e, he, hend⟩
          · exact Relation.EqvGen.refl _
          · refine Relation.EqvGen.rel _ _ (Or.inr ⟨eMap.symm e, he, ?_⟩)
            rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · exact Or.inl ⟨Subtype.ext (congrArg (fun z => z.val) h1), Subtype.ext (congrArg (fun z => z.val) h2)⟩
            · exact Or.inr ⟨Subtype.ext (congrArg (fun z => z.val) h2), Subtype.ext (congrArg (fun z => z.val) h1)⟩
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      let eqv : Quotient ((subEdgeGraph (regionGraph Λ₂) E₀).connSetoid freePartition ω₀) ≃
          Quotient ((regionGraph Λ₁).connSetoid freePartition ω₁) ⊕ {x : Site d // x ∈ Λ₂ \ Λ₁} :=
        { toFun := Quotient.lift (fun v =>
            if hv : v.1 ∈ Λ₁ then Sum.inl (Quotient.mk _ ⟨v.1, hv⟩)
            else Sum.inr ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩) (fun a b h => by
              have hc := hnc a b h
              by_cases ha : a.1 ∈ Λ₁
              · have hb : b.1 ∈ Λ₁ := hc.1.mp ha
                simp only [dif_pos ha, dif_pos hb]; exact congrArg Sum.inl (Quotient.sound (hc.2.1 ha hb))
              · have hb : b.1 ∉ Λ₁ := fun hb => ha (hc.1.mpr hb)
                simp only [dif_neg ha, dif_neg hb]; have heq := hc.2.2 ha; subst heq; rfl)
          invFun := Sum.elim
            (Quotient.lift (fun u => Quotient.mk _ ⟨u.1, hsub u.2⟩) fun a b h => Quotient.sound (hlift a b h))
            (fun x => Quotient.mk _ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
          left_inv := fun q => Quotient.inductionOn q fun v => by by_cases hv : v.1 ∈ Λ₁ <;> simp [hv]
          right_inv := fun s => by
            cases s with
            | inl q => exact Quotient.inductionOn q fun u => by simp [u.2]
            | inr x => simp [(Finset.mem_sdiff.mp x.2).2] }
      simpa [compCount, Fintype.card_sum, Fintype.card_coe, v_out] using Fintype.card_congr eqv
    have hopen : ∀ ω₀, openCount (fun e => ω₀ (eMap.symm e)) = openCount ω₀ := fun ω₀ => by
      unfold openCount
      exact Finset.card_bij (fun e _ => eMap.symm e)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => eMap.symm.injective h)
        (fun e he => ⟨eMap e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp he).2⟩, eMap.symm_apply_apply e⟩)
    have hclosed : ∀ ω₀, closedCount (fun e => ω₀ (eMap.symm e)) = closedCount ω₀ := fun ω₀ => by
      have h1 := openCount_add_closedCount (fun e => ω₀ (eMap.symm e))
      have h2 := openCount_add_closedCount ω₀
      have hc := Fintype.card_congr eMap
      rw [hopen ω₀, ← hc] at h1; omega
    have hwt : ∀ ω₀, (subEdgeGraph (regionGraph Λ₂) E₀).fkWeight freePartition p q ω₀ =
        q ^ v_out * (regionGraph Λ₁).fkWeight freePartition p q (fun e => ω₀ (eMap.symm e)) := by
      intro ω₀; unfold fkWeight; rw [hcomp ω₀, hopen ω₀, hclosed ω₀, pow_add]; ring
    have hZ : (subEdgeGraph (regionGraph Λ₂) E₀).fkZ freePartition p q =
        q ^ v_out * (regionGraph Λ₁).fkZ freePartition p q := by
      unfold fkZ; rw [Finset.mul_sum]
      exact Finset.sum_bij (fun ω₀ _ => fun e => ω₀ (eMap.symm e))
        (fun _ _ => Finset.mem_univ _)
        (fun ω₁ _ ω₂ _ h => by funext e; simpa using congrFun h (eMap e))
        (fun ω₁ _ => ⟨fun e => ω₁ (eMap e), Finset.mem_univ _, by funext e; simp⟩)
        (fun ω₀ _ => hwt ω₀)
    have hqne : q ^ v_out ≠ 0 := by positivity
    unfold fkExpect fkProb; rw [hZ]
    refine Finset.sum_bij (fun ω₀ _ => fun e => ω₀ (eMap.symm e))
      (fun _ _ => Finset.mem_univ _)
      (fun ω₁ _ ω₂ _ h => by funext e; simpa using congrFun h (eMap e))
      (fun ω₁ _ => ⟨fun e => ω₁ (eMap e), Finset.mem_univ _, by funext e; simp⟩)
      (fun ω₀ _ => by rw [hwt ω₀, mul_div_mul_left _ _ hqne])
  rw [← hlhs]; exact hsand

set_option maxHeartbeats 800000 in
lemma region_le_wired_expect {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    (ξ : Setoid {x : Site d // x ∈ Λ₂})
    (hξ_out : ∀ u v : {x : Site d // x ∈ Λ₂}, ξ.r u v → u = v ∨ (u.1 ∉ Λ₁ ∧ v.1 ∉ Λ₁) ∨
      (u.1 ∈ innerBoundary Λ₁ ∧ v.1 ∈ innerBoundary Λ₁) ∨
      (u.1 ∈ innerBoundary Λ₁ ∧ v.1 ∉ Λ₁) ∨ (u.1 ∉ Λ₁ ∧ v.1 ∈ innerBoundary Λ₁))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (f : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} → ℝ) (hf_inc : IsIncreasing f) :
    (regionGraph Λ₂).fkExpect ξ p q (fun ω => f (fun e => ω ⟨e.1, by
      have he := e.2; unfold inducedEdges at he ⊢
      rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd⟩⟩)) ≤
    (regionGraph Λ₁).fkExpect (wiredPartition Λ₁) p q f := by
  classical
  -- Express `f` on the finite space `Config E₁` as a positive sum of increasing indicator functions + const!
  -- Actually even simpler: apply `region_le_wired` on `f = ∑_ω ...`? No, prove via level sets!
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let res (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂}) :
      Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} :=
    fun e => ω ⟨e.1, by
      have he := e.2; unfold inducedEdges at he ⊢
      rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd⟩⟩
  let S : Finset ℝ := Finset.univ.image f
  have hS_ne : S.Nonempty := ⟨f (fun _ => false), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
  let m0 : ℝ := S.min' hS_ne
  let L : List ℝ := S.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
  have hlayer : ∀ (k : ℕ) (hk : k + 1 < L.length),
      (L[k+1]'hk - L[k]'(Nat.lt_of_succ_lt hk)) *
      (regionGraph Λ₂).fkEventProb ξ p q (fun ω => L[k+1]'hk ≤ f (res ω)) ≤
      (L[k+1]'hk - L[k]'(Nat.lt_of_succ_lt hk)) *
      (regionGraph Λ₁).fkEventProb (wiredPartition Λ₁) p q (fun ω => L[k+1]'hk ≤ f ω) := by
    intro k hk
    have hdiff_nn : 0 ≤ L[k+1]'hk - L[k]'(Nat.lt_of_succ_lt hk) := by
      have := List.pairwise_iff_getElem.mp hL_sorted k (k+1) (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k)
      linarith
    exact mul_le_mul_of_nonneg_left
      (region_le_wired hsub ξ hξ_out hp0 hp1 hq (fun ω => L[k+1]'hk ≤ f ω)
        (fun ω₁ ω₂ hle h => h.trans (hf_inc ω₁ ω₂ hle)))
      hdiff_nn
  have hdecomp : ∀ (y : ℝ), y ∈ S →
      y = L[0]'(by
        have hpos : 0 < S.card := Finset.card_pos.mpr hS_ne
        simpa [L, Finset.length_sort] using hpos) +
      ∑ k : Fin (L.length - 1),
        (L[k.val + 1]'(by omega) - L[k.val]'(by omega)) *
        (if L[k.val + 1]'(by omega) ≤ y then (1 : ℝ) else 0) := by
    intro y hy
    obtain ⟨idx, hidx, hyeq⟩ := List.mem_iff_getElem.mp ((hL_mem y).mpr hy)
    have htel : ∀ (m : ℕ) (hm : m < L.length),
        L[m]'hm = L[0]'(by omega) + ∑ k : Fin (L.length - 1),
          (L[k.val + 1]'(by omega) - L[k.val]'(by omega)) *
          (if k.val < m then (1 : ℝ) else 0) := by
      intro m; induction m with
      | zero => intro hm; simp
      | succ m ih =>
        intro hm
        have hih := ih (Nat.lt_of_succ_lt hm)
        have hstep : (∑ k : Fin (L.length - 1),
            (L[k.val + 1]'(by omega) - L[k.val]'(by omega)) *
            (if k.val < m + 1 then (1 : ℝ) else 0)) -
          (∑ k : Fin (L.length - 1),
            (L[k.val + 1]'(by omega) - L[k.val]'(by omega)) *
            (if k.val < m then (1 : ℝ) else 0)) =
          L[m + 1]'hm - L[m]'(Nat.lt_of_succ_lt hm) := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (L.length - 1))]
          · simp
          · intro k _ hne
            have hne' : k.val ≠ m := fun h => hne (Fin.ext h)
            by_cases hlt : k.val < m
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · simp [hlt, show ¬ k.val < m + 1 by omega]
          · simp
        linarith
    rw [← hyeq]
    conv_lhs => rw [htel idx hidx]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    by_cases hlt : k.val < idx
    · have hle : L[k.val + 1]'(by omega) ≤ L[idx]'hidx := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
        · have : L[k.val + 1]'(by omega) = L[idx]'hidx := by congr 1
          exact this.le
        · exact List.pairwise_iff_getElem.mp hL_sorted (k.val + 1) idx (by omega) hidx hlt'
      rw [if_pos hlt, if_pos hle]
    · have hgt : L[idx]'hidx < L[k.val + 1]'(by omega) := by
        have hle := List.pairwise_iff_getElem.mp hL_sorted idx (k.val + 1) hidx (by omega) (by omega)
        have hne : L[idx]'hidx ≠ L[k.val + 1]'(by omega) := fun heq => by
          have hinj := List.nodup_iff_injective_getElem.mp hL_nodup
          have heqf : (⟨idx, hidx⟩ : Fin L.length) = ⟨k.val + 1, by omega⟩ := hinj heq
          have hval := congrArg Fin.val heqf; dsimp only at hval; omega
        exact lt_of_le_of_ne hle hne
      rw [if_neg hlt, if_neg (not_le.mpr hgt)]
  have hexp_eq : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : FinGraph V E) (ζ : Setoid V) (h : Config E → ℝ)
      (hmem : ∀ ω, h ω ∈ S),
      G.fkExpect ζ p q h =
      L[0]'(by have := Finset.card_pos.mpr hS_ne; simpa [L, Finset.length_sort] using this) +
      ∑ k : Fin (L.length - 1),
        (L[k.val + 1]'(by omega) - L[k.val]'(by omega)) *
        G.fkEventProb ζ p q (fun ω => L[k.val + 1]'(by omega) ≤ h ω) := by
    intro V E _ _ _ _ G ζ h hmem
    have hsum1 := G.sum_fkProb_eq_one ζ hp0.le hp1.le hq0
    calc G.fkExpect ζ p q h
        = ∑ ω, G.fkProb ζ p q ω * (L[0]'(by have := Finset.card_pos.mpr hS_ne; simpa [L, Finset.length_sort] using this) +
            ∑ k : Fin (L.length - 1), (L[k.val + 1]'(by omega) - L[k.val]'(by omega)) *
              (if L[k.val + 1]'(by omega) ≤ h ω then (1 : ℝ) else 0)) := by
            unfold fkExpect; exact Finset.sum_congr rfl fun ω _ => by rw [← hdecomp (h ω) (hmem ω)]
      _ = (∑ ω, G.fkProb ζ p q ω) * L[0]'(by have := Finset.card_pos.mpr hS_ne; simpa [L, Finset.length_sort] using this) +
            ∑ ω, ∑ k : Fin (L.length - 1), G.fkProb ζ p q ω *
              ((L[k.val + 1]'(by omega) - L[k.val]'(by omega)) *
                (if L[k.val + 1]'(by omega) ≤ h ω then (1 : ℝ) else 0)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      _ = _ := by
            rw [hsum1, one_mul]; congr 1
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
            unfold fkEventProb; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hc : L[k.val + 1]'(by omega) ≤ h ω
            · rw [if_pos hc, show @ite ℝ (L[k.val + 1]'(by omega) ≤ h ω) (Classical.propDecidable _) (G.fkProb ζ p q ω) 0 = G.fkProb ζ p q ω from if_pos hc]; ring
            · rw [if_neg hc, show @ite ℝ (L[k.val + 1]'(by omega) ≤ h ω) (Classical.propDecidable _) (G.fkProb ζ p q ω) 0 = 0 from if_neg hc]; ring
  rw [hexp_eq (regionGraph Λ₂) ξ (fun ω => f (res ω)) (fun ω => Finset.mem_image.mpr ⟨res ω, Finset.mem_univ _, rfl⟩),
      hexp_eq (regionGraph Λ₁) (wiredPartition Λ₁) f (fun ω => Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩)]
  exact add_le_add le_rfl (Finset.sum_le_sum fun (k : Fin (L.length - 1)) _ => hlayer k.val (by omega))

/-- Monotonicity of `centralDisc` in the radius `R`. -/
lemma centralDisc_anti_R {d : ℕ} (hd : 0 < d) {R₁ R₂ : ℕ} (hR1 : 1 ≤ R₁) (hle : R₁ ≤ R₂)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) (i : Fin d) :
    centralDisc hd R₂ p q i ≤ centralDisc hd R₁ p q i := by
  have hR2 : 1 ≤ R₂ := hR1.trans hle
  unfold centralDisc; rw [dif_pos hR2, dif_pos hR1]
  have hsub : Box d R₁ ⊆ Box d R₂ := fun x hx => by
    rw [mem_Box_iff] at hx ⊢; intro j; have := hx j; constructor <;> omega
  let e1 : {e : LatticeEdge d // e ∈ inducedEdges (Box d R₁)} :=
    ⟨(0, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨zero_mem_Box d R₁, Finset.mem_univ _⟩, by
      rw [mem_Box_iff]; intro j; dsimp only [stepPos]
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]⟩⟩
  let f : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R₁)} → ℝ :=
    fun ω => if ω e1 = true then 1 else 0
  have hf_inc : IsIncreasing f := fun ω₁ ω₂ h => by
    dsimp only [f]
    by_cases h1 : ω₁ e1 = true
    · rw [if_pos h1, if_pos (h e1 h1)]
    · rw [if_neg h1]; split_ifs <;> norm_num
  have h0 := region_free_le_region_expect hsub freePartition hp0 hp1 hq f hf_inc
  have h1 := region_le_wired_expect hsub (wiredPartition (Box d R₂)) (fun u v huv => by
    rcases huv with rfl | ⟨hu, hv⟩
    · exact Or.inl rfl
    · have hout : ∀ z : Site d, z ∈ innerBoundary (Box d R₂) → z ∉ Box d R₁ ∨ z ∈ innerBoundary (Box d R₁) := by
        intro z hz; by_cases hm : z ∈ Box d R₁
        · right; rw [mem_innerBoundary_Box_iff] at hz ⊢
          obtain ⟨_, j, hpos | hneg⟩ := hz
          · have h1 := (mem_Box_iff.mp hm j).2; exact ⟨hm, j, Or.inl (by omega)⟩
          · have h1 := (mem_Box_iff.mp hm j).1; exact ⟨hm, j, Or.inr (by omega)⟩
        · exact Or.inl hm
      rcases hout u.1 hu with ha | ha <;> rcases hout v.1 hv with hb | hb
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))) hp0 hp1 hq f hf_inc
  linarith

set_option maxHeartbeats 800000 in
/-- **Integrated central edge discrepancy bound** (§1 of `proof.tex`):
for `R ≥ 3`, `0 < a ≤ b < 1`, `q ≥ 1`,
`∫ t in a..b, disc hd R t q ≤ (d * (2 * R + 1)^(d-1) * log q) / (2 * (2 * ⌊R/3⌋ + 1)^d)`. -/
theorem fk_integrated_disc_bound {d : ℕ} (hd : 0 < d) {R : ℕ} (hR : 3 ≤ R)
    {q a b : ℝ} (hq : 1 ≤ q) (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    ∫ t in a..b, disc hd R t q ≤
    ((d : ℝ) * (d : ℝ) * ((2 * R + 1 : ℝ) ^ (d - 1)) * Real.log q) /
      (2 * ((2 * ((R / 3 : ℕ) : ℝ) + 1) ^ d)) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- Bound `disc ≤ ∑_i centralDisc i` and apply the translation averaging bound to each `i`.
  have hdisc_le_sum : ∀ t ∈ Set.Icc a b,
      disc hd R t q ≤ ∑ i : Fin d, centralDisc hd R t q i := fun t ht => by
    unfold disc; apply Finset.sup'_le; intro i _
    exact Finset.single_le_sum (fun j _ => centralDisc_nonneg hd R (ha0.le.trans ht.1) (ht.2.trans hb1.le) hq j) (Finset.mem_univ i)
  have hcont_c : ∀ i : Fin d, ContinuousOn (fun t => centralDisc hd R t q i) (Set.Icc a b) := by
    intro i; unfold centralDisc; simp only [show 1 ≤ R by omega, ↓reduceDIte]
    exact (((regionGraph (Box d R)).continuousOn_fkExpect (wiredPartition (Box d R)) hq0 _).sub
      ((regionGraph (Box d R)).continuousOn_fkExpect freePartition hq0 _)).mono
        (fun t ht => ⟨ha0.trans_le ht.1, ht.2.trans_lt hb1⟩)
  have hcont_sum : ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (g : ι → ℝ → ℝ),
      (∀ x ∈ S, ContinuousOn (g x) (Set.Icc a b)) →
      ContinuousOn (fun t => ∑ x ∈ S, g x t) (Set.Icc a b) := by
    intro ι _ S; induction S using Finset.induction_on with
    | empty => intro g _; simpa using continuousOn_const
    | @insert x s hx ih =>
      intro g hg; simp_rw [Finset.sum_insert hx]
      exact (hg x (Finset.mem_insert_self x s)).add (ih g fun y hy => hg y (Finset.mem_insert_of_mem hy))
  have hint_sum : ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (g : ι → ℝ → ℝ),
      (∀ x ∈ S, ContinuousOn (g x) (Set.Icc a b)) →
      ∫ t in a..b, (∑ x ∈ S, g x t) = ∑ x ∈ S, ∫ t in a..b, g x t := by
    intro ι _ S; induction S using Finset.induction_on with
    | empty => intro g _; simp
    | @insert x s hx ih =>
      intro g hg; simp_rw [Finset.sum_insert hx]
      have hcs : ContinuousOn (fun t => ∑ y ∈ s, g y t) (Set.Icc a b) :=
        hcont_sum s g (fun y hy => hg y (Finset.mem_insert_of_mem hy))
      have hadd := intervalIntegral.integral_add
        ((hg x (Finset.mem_insert_self x s)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab)
        (hcs.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab)
      have hih := ih g (fun y hy => hg y (Finset.mem_insert_of_mem hy))
      exact hadd.trans (by rw [hih])
  have hcont_d : ContinuousOn (fun t => disc hd R t q) (Set.Icc a b) := by
    unfold disc
    have hsup : ∀ (S : Finset (Fin d)) (hS : S.Nonempty),
        ContinuousOn (fun t => S.sup' hS (fun i => centralDisc hd R t q i)) (Set.Icc a b) := by
      intro S hS; induction S using Finset.induction_on with
      | empty => exact (Finset.not_nonempty_empty hS).elim
      | @insert x s hx ih =>
        by_cases hs : s.Nonempty
        · have heq : (fun t => (insert x s).sup' hS (fun i => centralDisc hd R t q i)) =
              fun t => max (centralDisc hd R t q x) (s.sup' hs (fun i => centralDisc hd R t q i)) := by
            funext t; exact Finset.sup'_insert hs _
          rw [heq]; exact (hcont_c x).sup (ih hs)
        · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hse; simpa using hcont_c x
    exact hsup Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hbound_i : ∀ i : Fin d,
      ∫ t in a..b, centralDisc hd R t q i ≤
      ((d : ℝ) * ((2 * R + 1 : ℝ) ^ (d - 1)) * Real.log q) / (2 * ((2 * ((R / 3 : ℕ) : ℝ) + 1) ^ d)) := by
    intro i
    let s := R / 3
    let G := regionGraph (Box d R)
    let Λ := Box d R
    have hR1 : 1 ≤ R := by omega
    have hcard_box : (Box d s).card = (2 * s + 1) ^ d := card_Box d s
    -- For every `u ∈ Box d s`, edge `(u, i)` lies in `Box d R` and `u + B_R ⊇ B_{R/3}` —
    -- actually `u + B_s ⊆ B_R`, so in `B_R` we have:
    -- `φ^1_{B_R}(e_u) - φ^0_{B_R}(e_u) ≥ φ^1_{B_{2R}}(e_0) - φ^0_{B_{2R}}(e_0)`?
    -- Direction check! `B_s ⊆ u + B_R ⊆ B_{2R}`:
    -- For `u ∈ B_s`, `B_R` sits inside `u + B_{2R}`, so `φ^1_{B_R}(e_u) ≥ φ^1_{u+B_{2R}}(e_u) = φ^1_{B_{2R}}(e_0)`.
    -- Better: use `B_{2R}` on the central edge! We have `B_R ⊆ u + B_{2R}` for `u ∈ B_s`.
    -- In `proof.tex`: `B_{⌊R/3⌋} ⊆ u + B_R` for `u ∈ B_{⌊R/3⌋}` because `2⌊R/3⌋ + 1 ≤ R`,
    -- so `φ^1_{B_{⌊R/3⌋}}(e_u) - φ^0_{B_{⌊R/3⌋}}(e_u) ≥ φ^1_{u+B_R}(e_u) - φ^0_{u+B_R}(e_u) = centralDisc R i`!
    have h2s : 2 * s + 1 ≤ R := by omega
    have havg : ∀ t ∈ Set.Icc a b,
        ((Box d s).card : ℝ) * centralDisc hd R t q i ≤
        ∑ e : {e : LatticeEdge d // e ∈ inducedEdges (Box d (s + 1))},
          ((regionGraph (Box d (s + 1))).fkExpect (wiredPartition (Box d (s + 1))) t q (fun ω => if ω e = true then 1 else 0) -
           (regionGraph (Box d (s + 1))).fkExpect freePartition t q (fun ω => if ω e = true then 1 else 0)) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
      have hterm : ∀ u ∈ Box d s,
          ∃ eu : {e : LatticeEdge d // e ∈ inducedEdges (Box d (s + 1))}, eu.1 = (u, i) ∧
          centralDisc hd R t q i ≤
            (regionGraph (Box d (s + 1))).fkExpect (wiredPartition (Box d (s + 1))) t q (fun ω => if ω eu = true then 1 else 0) -
            (regionGraph (Box d (s + 1))).fkExpect freePartition t q (fun ω => if ω eu = true then 1 else 0) := by
        intro u hu
        have hstep_in : stepPos u i ∈ Box d (s + 1) := by
          rw [mem_Box_iff]; intro j; dsimp only [stepPos]
          have := mem_Box_iff.mp hu j
          by_cases hj : j = i
          · subst hj; rw [Function.update_self]; constructor <;> omega
          · rw [Function.update_of_ne hj]; constructor <;> omega
        have hu_in : u ∈ Box d (s + 1) := by
          rw [mem_Box_iff]; intro j; have := mem_Box_iff.mp hu j; constructor <;> omega
        let eu : {e : LatticeEdge d // e ∈ inducedEdges (Box d (s + 1))} :=
          ⟨(u, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_in, Finset.mem_univ _⟩, hstep_in⟩⟩
        have hsub_uR : Box d (s + 1) ⊆ translateRegion u (Box d R) := by
          intro x hx; rw [mem_translateRegion_iff, mem_Box_iff]; intro j
          have hxj := mem_Box_iff.mp hx j; have huj := mem_Box_iff.mp hu j
          simp only [Pi.sub_apply]; constructor <;> omega
        let f_eu : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (s + 1))} → ℝ :=
          fun ω => if ω eu = true then 1 else 0
        have hf_inc : IsIncreasing f_eu := fun ω₁ ω₂ h => by
          dsimp only [f_eu]
          by_cases h1 : ω₁ eu = true
          · rw [if_pos h1, if_pos (h eu h1)]
          · rw [if_neg h1]; split_ifs <;> norm_num
        have hlow_free : (regionGraph (Box d (s + 1))).fkExpect freePartition t q f_eu ≤
            (regionGraph (translateRegion u (Box d R))).fkExpect freePartition t q
              (fun ω => f_eu (fun e => ω ⟨e.1, by
                have he := e.2; unfold inducedEdges at he ⊢
                rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
                rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_uR h1, h2⟩, hsub_uR hd'⟩⟩)) :=
          region_free_le_region_expect hsub_uR freePartition ht0 ht1 hq f_eu hf_inc
        have hup_wired : (regionGraph (translateRegion u (Box d R))).fkExpect
              (wiredPartition (translateRegion u (Box d R))) t q
              (fun ω => f_eu (fun e => ω ⟨e.1, by
                have he := e.2; unfold inducedEdges at he ⊢
                rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
                rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_uR h1, h2⟩, hsub_uR hd'⟩⟩)) ≤
            (regionGraph (Box d (s + 1))).fkExpect (wiredPartition (Box d (s + 1))) t q f_eu :=
          region_le_wired_expect hsub_uR (wiredPartition (translateRegion u (Box d R)))
            (fun a b hab => by
              rcases hab with rfl | ⟨ha, hb⟩
              · exact Or.inl rfl
              · have hout : ∀ z : Site d, z ∈ innerBoundary (translateRegion u (Box d R)) →
                    z ∉ Box d (s + 1) ∨ z ∈ innerBoundary (Box d (s + 1)) := by
                  intro z hz; by_cases hm : z ∈ Box d (s + 1)
                  · right
                    rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hz
                    obtain ⟨_, j, hpos | hneg⟩ := hz
                    · have h1 := mem_Box_iff.mp hu j; have h2 := mem_Box_iff.mp hm j
                      simp only [Pi.sub_apply] at hpos
                      exact mem_innerBoundary_Box_iff.mpr ⟨hm, j, Or.inl (by omega)⟩
                    · have h1 := mem_Box_iff.mp hu j; have h2 := mem_Box_iff.mp hm j
                      simp only [Pi.sub_apply] at hneg
                      exact mem_innerBoundary_Box_iff.mpr ⟨hm, j, Or.inr (by omega)⟩
                  · exact Or.inl hm
                rcases hout a.1 ha with h1 | h1 <;> rcases hout b.1 hb with h2 | h2
                · exact Or.inr (Or.inl ⟨h1, h2⟩)
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
                · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))) ht0 ht1 hq f_eu hf_inc
        have htr_w := (regionTranslateIso u (Box d R) true).fkExpect_eq t q
          (fun ω => f_eu (fun e => ω ⟨e.1, by
            have he := e.2; unfold inducedEdges at he ⊢
            rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
            rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_uR h1, h2⟩, hsub_uR hd'⟩⟩))
        have htr_f := (regionTranslateIso u (Box d R) false).fkExpect_eq t q
          (fun ω => f_eu (fun e => ω ⟨e.1, by
            have he := e.2; unfold inducedEdges at he ⊢
            rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
            rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_uR h1, h2⟩, hsub_uR hd'⟩⟩))
        refine ⟨eu, rfl, ?_⟩
        unfold centralDisc; rw [dif_pos hR1]
        have he0_mem : ((0 : Site d), i) ∈ inducedEdges (Box d R) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨zero_mem_Box d R, Finset.mem_univ _⟩, by
            rw [mem_Box_iff]; intro j; dsimp only [stepPos]
            by_cases hj : j = i
            · subst hj; simp; omega
            · simp [hj]⟩
        have heu_mem : eu.1 ∈ inducedEdges (translateRegion u (Box d R)) := by
          have he := eu.2; unfold inducedEdges at he ⊢
          rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_uR h1, h2⟩, hsub_uR hd'⟩
        have heqw : (regionGraph (Box d R)).fkExpect (wiredPartition (Box d R)) t q
            (fun ω => if ω ⟨(0, i), he0_mem⟩ = true then 1 else 0) =
            (regionGraph (translateRegion u (Box d R))).fkExpect
              (wiredPartition (translateRegion u (Box d R))) t q
              (fun ω => if ω ⟨eu.1, heu_mem⟩ = true then 1 else 0) := by
          simp only [↓reduceIte] at htr_w; rw [htr_w]
          unfold fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
          congr 1; dsimp only [f_eu, FinGraphIso.pushCfg, regionTranslateIso, eu]
          exact congrArg (fun b : Bool => if b = true then (1 : ℝ) else 0)
            (congrArg ω (Subtype.ext (Prod.ext (by simp) rfl)))
        have heqf : (regionGraph (Box d R)).fkExpect freePartition t q
            (fun ω => if ω ⟨(0, i), he0_mem⟩ = true then 1 else 0) =
            (regionGraph (translateRegion u (Box d R))).fkExpect freePartition t q
              (fun ω => if ω ⟨eu.1, heu_mem⟩ = true then 1 else 0) := by
          simp only [Bool.false_eq_true, ↓reduceIte] at htr_f; rw [htr_f]
          unfold fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
          congr 1; dsimp only [f_eu, FinGraphIso.pushCfg, regionTranslateIso, eu]
          exact congrArg (fun b : Bool => if b = true then (1 : ℝ) else 0)
            (congrArg ω (Subtype.ext (Prod.ext (by simp) rfl)))
        have hlow' : (regionGraph (Box d (s + 1))).fkExpect freePartition t q f_eu ≤
            (regionGraph (translateRegion u (Box d R))).fkExpect freePartition t q
              (fun ω => if ω ⟨eu.1, heu_mem⟩ = true then 1 else 0) := hlow_free
        have hup' : (regionGraph (translateRegion u (Box d R))).fkExpect
              (wiredPartition (translateRegion u (Box d R))) t q
              (fun ω => if ω ⟨eu.1, heu_mem⟩ = true then 1 else 0) ≤
            (regionGraph (Box d (s + 1))).fkExpect (wiredPartition (Box d (s + 1))) t q f_eu := hup_wired
        linarith
      -- Sum over `u ∈ Box d s` (injective into edges of `Box d (s + 1)`).
      let emb (u : Site d) (hu : u ∈ Box d s) :
          {e : LatticeEdge d // e ∈ inducedEdges (Box d (s + 1))} :=
        ⟨(u, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by
          rw [mem_Box_iff]; intro j; have h1 := mem_Box_iff.mp hu j
          push_cast; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩,
          Finset.mem_univ _⟩, by
          rw [mem_Box_iff]; intro j; dsimp only [stepPos]
          by_cases hj : j = i
          · rw [hj, Function.update_self]; have h1 := mem_Box_iff.mp hu i; exact ⟨by omega, by omega⟩
          · rw [Function.update_of_ne hj]; have h1 := mem_Box_iff.mp hu j; exact ⟨by omega, by omega⟩⟩⟩
      let S_e : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d (s + 1))} :=
        (Box d s).attach.image fun u => emb u.1 u.2
      have hcard_Se : S_e.card = (Box d s).card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro u₁ u₂ h; exact Subtype.ext (congrArg (fun x => x.val.1) h)
      calc ((Box d s).card : ℝ) * centralDisc hd R t q i
          = ∑ _u ∈ (Box d s).attach, centralDisc hd R t q i := by simp
        _ ≤ ∑ u ∈ (Box d s).attach,
              ((regionGraph (Box d (s + 1))).fkExpect (wiredPartition (Box d (s + 1))) t q
                  (fun ω => if ω (emb u.1 u.2) = true then 1 else 0) -
               (regionGraph (Box d (s + 1))).fkExpect freePartition t q
                  (fun ω => if ω (emb u.1 u.2) = true then 1 else 0)) := by
            refine Finset.sum_le_sum fun u _ => ?_
            obtain ⟨eu, heu, hle⟩ := hterm u.1 u.2
            have : eu = emb u.1 u.2 := Subtype.ext heu
            rwa [← this]
        _ = ∑ e ∈ S_e,
              ((regionGraph (Box d (s + 1))).fkExpect (wiredPartition (Box d (s + 1))) t q
                  (fun ω => if ω e = true then 1 else 0) -
               (regionGraph (Box d (s + 1))).fkExpect freePartition t q
                  (fun ω => if ω e = true then 1 else 0)) := by
            rw [Finset.sum_image (fun u₁ _ u₂ _ h => Subtype.ext (congrArg (fun x => x.val.1) h))]
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun e => sub_nonneg.mpr
            ((regionGraph (Box d (s + 1))).fk_mono bot_le ht0.le le_rfl ht1.le hq
              (fun ω₁ ω₂ h => by
                by_cases h1 : ω₁ e = true
                · rw [if_pos h1, if_pos (h e h1)]
                · rw [if_neg h1]; split_ifs <;> norm_num))
    -- Integrate `havg` over `[a, b]` and apply `fk_integrated_edge_discrepancy`!
    have hcomp_bdry : ∀ ω, (regionGraph (Box d (s + 1))).compCount freePartition ω ≤
        (regionGraph (Box d (s + 1))).compCount (wiredPartition (Box d (s + 1))) ω +
        (innerBoundary (Box d (s + 1))).card := fun ω => by
      let S_bd : Finset {x : Site d // x ∈ Box d (s + 1)} :=
        Finset.univ.filter fun x => x.1 ∈ innerBoundary (Box d (s + 1))
      have hcard_bd : S_bd.card = (innerBoundary (Box d (s + 1))).card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
      rw [← hcard_bd]
      exact (regionGraph (Box d (s + 1))).compCount_free_le_add_card S_bd (fun x y h => by
        rcases h with rfl | ⟨hx, hy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩) ω
    have hint_rhs := (regionGraph (Box d (s + 1))).fk_integrated_edge_discrepancy
      (ξ₁ := freePartition) (ξ₂ := wiredPartition (Box d (s + 1))) (B := (innerBoundary (Box d (s + 1))).card)
      bot_le hcomp_bdry ha0 hab hb1 hq
    have hbd_le : ((innerBoundary (Box d (s + 1))).card : ℝ) ≤ (d : ℝ) * (2 * R + 1 : ℝ) ^ (d - 1) * 2 := by
      have h1 : (innerBoundary (Box d (s + 1))).card ≤ 2 * d * (2 * (s + 1) + 1) ^ (d - 1) :=
        card_innerBoundary_Box_le d (s + 1)
      have h2 : 2 * (s + 1) + 1 ≤ 2 * R + 1 := by omega
      have h3 : (2 * (s + 1) + 1) ^ (d - 1) ≤ (2 * R + 1) ^ (d - 1) := Nat.pow_le_pow_left h2 _
      have : (innerBoundary (Box d (s + 1))).card ≤ 2 * d * (2 * R + 1) ^ (d - 1) :=
        h1.trans (Nat.mul_le_mul_left _ h3)
      have : ((innerBoundary (Box d (s + 1))).card : ℝ) ≤ ((2 * d * (2 * R + 1) ^ (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at this; linarith
    have hint_avg : ((Box d s).card : ℝ) * ∫ t in a..b, centralDisc hd R t q i ≤
        (1 / 4 : ℝ) * ((innerBoundary (Box d (s + 1))).card : ℝ) * Real.log q := by
      rw [← intervalIntegral.integral_const_mul]
      calc ∫ t in a..b, ((Box d s).card : ℝ) * centralDisc hd R t q i
          ≤ ∫ t in a..b, ∑ e : {e : LatticeEdge d // e ∈ inducedEdges (Box d (s + 1))},
              ((regionGraph (Box d (s + 1))).fkExpect (wiredPartition (Box d (s + 1))) t q (fun ω => if ω e = true then 1 else 0) -
               (regionGraph (Box d (s + 1))).fkExpect freePartition t q (fun ω => if ω e = true then 1 else 0)) := by
            refine intervalIntegral.integral_mono_on hab ?_ ?_ havg
            · exact ((hcont_c i).const_mul _).intervalIntegrable_of_Icc hab
            · let ge (e : {e : LatticeEdge d // e ∈ inducedEdges (Box d (s + 1))}) (t : ℝ) : ℝ :=
                (regionGraph (Box d (s + 1))).fkExpect (wiredPartition (Box d (s + 1))) t q (fun ω => if ω e = true then 1 else 0) -
                (regionGraph (Box d (s + 1))).fkExpect freePartition t q (fun ω => if ω e = true then 1 else 0)
              have hcg : ContinuousOn (fun t => ∑ e, ge e t) (Set.Icc a b) :=
                hcont_sum Finset.univ ge fun e _ =>
                  (((regionGraph (Box d (s + 1))).continuousOn_fkExpect (wiredPartition (Box d (s + 1))) hq0 (fun ω => if ω e = true then 1 else 0)).sub
                   ((regionGraph (Box d (s + 1))).continuousOn_fkExpect freePartition hq0 (fun ω => if ω e = true then 1 else 0))).mono
                    (fun t ht => ⟨ha0.trans_le ht.1, ht.2.trans_lt hb1⟩)
              exact hcg.intervalIntegrable_of_Icc hab
        _ ≤ _ := hint_rhs
    have hcard_pos : (0 : ℝ) < ((Box d s).card : ℝ) := by
      rw [hcard_box]; positivity
    have hfin : ((Box d s).card : ℝ) * ∫ t in a..b, centralDisc hd R t q i ≤
        (d : ℝ) * (2 * R + 1 : ℝ) ^ (d - 1) * Real.log q / 2 := by
      have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg hq
      nlinarith
    rw [hcard_box] at hfin
    rw [le_div_iff₀ (by positivity)]
    push_cast at hfin ⊢; dsimp only [s] at hfin; nlinarith
  calc ∫ t in a..b, disc hd R t q
      ≤ ∫ t in a..b, ∑ i : Fin d, centralDisc hd R t q i :=
        intervalIntegral.integral_mono_on hab (hcont_d.intervalIntegrable_of_Icc hab)
          ((hcont_sum Finset.univ _ fun i _ => hcont_c i).intervalIntegrable_of_Icc hab) hdisc_le_sum
    _ = ∑ i : Fin d, ∫ t in a..b, centralDisc hd R t q i :=
        hint_sum Finset.univ _ fun i _ => hcont_c i
    _ ≤ ∑ _i : Fin d, ((d : ℝ) * ((2 * R + 1 : ℝ) ^ (d - 1)) * Real.log q) /
          (2 * ((2 * ((R / 3 : ℕ) : ℝ) + 1) ^ d)) :=
        Finset.sum_le_sum fun i _ => hbound_i i
    _ = _ := by simp [Fintype.card_fin]; ring

end LatticeGeom

end FkSlab
