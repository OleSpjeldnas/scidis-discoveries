import FkSlab.ChargeLattice

/-!
# §5.2 From Local Majorities to the Annular Recursion and `exists_seed_scale`

This module completes the Case 2 (§5.2) proof and combines it with Case 1 (§4) to yield
`exists_seed_scale`:
1. Finite-volume Markov resampling operators `middleThirdStep` preserving stochastic sandwiching
   between `φ^1_{B_{R_ext}, p₀, q}` and `φ^1_{B_{R_ext}, p₁, q}`.
2. Annulus graphs `annEdges d a₀ a₁`, physical crossings `crossCount`, and side-third marks.
3. Surface mesh on `∂B_{r₀}` (spacings in `[T, 2T]`, degree `≤ 2d`, disjoint across radii spaced
   by `1000 * T`, bounded overlap `≤ 2d * 401^(d - 1)` within each radius).
4. Deterministic propagation bound:
   `(M - 1)_+ ≤ m₀ / D + ∑_{z on mesh} #{defective small classes at H_z}`.
5. One-step annular recursion `\eqref{rec}` via `ChargeLattice.lemma_charge`,
   `LocalTwoArm.fkCov_tower_le_inc`, and `Links.fk_russo_integrated`.
6. Binary-tree recursion via `Charge.annular_tree_recursion` and `exists_seed_scale`.
-/

namespace FkSlab

open FinGraph MeasureTheory

/-! ### 1. Finite probability distributions & stochastic sandwiching -/

section Sandwich

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Expectation under a finite distribution `μ : Config E → ℝ`. -/
def distExpect (μ : Config E → ℝ) (F : Config E → ℝ) : ℝ :=
  ∑ ω : Config E, μ ω * F ω

/-- Probability of an event under a finite distribution `μ : Config E → ℝ`. -/
noncomputable def distProb (μ : Config E → ℝ) (A : Config E → Prop) : ℝ :=
  ∑ ω : Config E, if @Decidable.decide (A ω) (Classical.propDecidable _) = true then μ ω else 0

lemma distProb_eq_distExpect (μ : Config E → ℝ) (A : Config E → Prop) :
    distProb μ A = distExpect μ (fun ω =>
      if @Decidable.decide (A ω) (Classical.propDecidable _) = true then 1 else 0) := by
  classical
  unfold distProb distExpect
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : A ω
  · simp [decide_eq_true h]
  · simp [decide_eq_false h]

lemma distProb_le_one {μ : Config E → ℝ} (hnn : ∀ ω, 0 ≤ μ ω) (hsum : ∑ ω, μ ω = 1)
    (A : Config E → Prop) : distProb μ A ≤ 1 := by
  unfold distProb
  calc _ ≤ ∑ ω : Config E, μ ω := Finset.sum_le_sum fun ω _ => by split_ifs; exact le_rfl; exact hnn ω
    _ = 1 := hsum

lemma distExpect_mono {μ : Config E → ℝ} (hnn : ∀ ω, 0 ≤ μ ω) {F G : Config E → ℝ}
    (hFG : ∀ ω, F ω ≤ G ω) : distExpect μ F ≤ distExpect μ G :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hFG ω) (hnn ω)

lemma distProb_finset_union_le {α : Type*} {μ : Config E → ℝ} (hnn : ∀ ω, 0 ≤ μ ω)
    (s : Finset α) (A : α → Config E → Prop) :
    distProb μ (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, distProb μ (A i) := by
  classical
  unfold distProb
  calc ∑ ω : Config E, (if @Decidable.decide (∃ i ∈ s, A i ω) (Classical.propDecidable _) = true then μ ω else 0)
      ≤ ∑ ω : Config E, ∑ i ∈ s,
          (if @Decidable.decide (A i ω) (Classical.propDecidable _) = true then μ ω else 0) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases h : ∃ i ∈ s, A i ω
        · obtain ⟨i₀, hi₀, hA⟩ := h
          have hex : ∃ i ∈ s, A i ω := ⟨i₀, hi₀, hA⟩
          rw [ite_eq_left (by simp only [decide_eq_true_eq]; exact hex)]
          calc μ ω = (if @Decidable.decide (A i₀ ω) (Classical.propDecidable _) = true then μ ω else 0) := by
                rw [ite_eq_left (by simp only [decide_eq_true_eq]; exact hA)]
            _ ≤ _ := Finset.single_le_sum (f := fun i => if @Decidable.decide (A i ω) (Classical.propDecidable _) = true then μ ω else 0)
                (fun i _ => by split_ifs; exact hnn ω; exact le_rfl) hi₀
        · rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact h)]
          exact Finset.sum_nonneg fun i _ => by split_ifs; exact hnn ω; exact le_rfl
    _ = ∑ i ∈ s, ∑ ω : Config E,
          (if @Decidable.decide (A i ω) (Classical.propDecidable _) = true then μ ω else 0) :=
        Finset.sum_comm

/-- Conditional FK expectation on an edge subset `S : Finset E` given an exterior `η : Config E`
at parameter `t` (with parent graph `G` and boundary partition `ξ`). -/
noncomputable def condResampWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) (t q : ℝ)
    (η ω : Config E) : ℝ :=
  if ∀ e : E, e ∉ S → ω e = η e then
    G.fkProb ξ t q ω /
      (∑ ω' : Config E, if ∀ e : E, e ∉ S → ω' e = η e then G.fkProb ξ t q ω' else 0)
  else 0

/-- One conditional FK resampling step on `S` at fixed parameter `t`. -/
noncomputable def condResampDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) (t q : ℝ)
    (μ : Config E → ℝ) (ω : Config E) : ℝ :=
  ∑ η : Config E, μ η * condResampWeight G ξ S t q η ω

/-- Exact identification of `condResampWeight` with the FK measure on the contracted graph
`G_S` obtained by identifying vertices connected by open edges of `η` outside `S`. -/
lemma condResamp_expect_eq_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) {t q : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hq : 0 < q)
    (η : Config E) (F : Config E → ℝ) :
    let ξ_ext : Setoid V :=
      ⟨G.connRel ξ (fun e => if e ∈ S then false else η e),
        ⟨fun x => Relation.EqvGen.refl x,
         fun h => Relation.EqvGen.symm _ _ h,
         fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩⟩
    let G_S : FinGraph V {e : E // e ∈ S} := ⟨fun e => G.src e.1, fun e => G.dst e.1⟩
    let combine (ω_S : Config {e : E // e ∈ S}) : Config E :=
      fun e => if he : e ∈ S then ω_S ⟨e, he⟩ else η e
    (∑ ω : Config E, condResampWeight G ξ S t q η ω * F ω) =
    G_S.fkExpect ξ_ext t q (fun ω_S => F (combine ω_S)) := by
  classical
  intro ξ_ext G_S combine
  let ω_ext : Config E := fun e => if e ∈ S then false else η e
  let combEquiv : Config {e : E // e ∈ S} ≃ {ω : Config E // ∀ e, e ∉ S → ω e = η e} :=
    { toFun := fun ω_S => ⟨combine ω_S, fun e he => dif_neg he⟩
      invFun := fun ω => fun e => ω.1 e.1
      left_inv := fun ω_S => by funext e; dsimp only [combine]; rw [dif_pos e.2]
      right_inv := fun ω => Subtype.ext (by
        funext e; dsimp only [combine]; by_cases he : e ∈ S
        · rw [dif_pos he]
        · rw [dif_neg he, ω.2 e he]) }
  have hcomp_eq : ∀ ω_S : Config {e : E // e ∈ S},
      G.compCount ξ (combine ω_S) = G_S.compCount ξ_ext ω_S := fun ω_S => by
    have hrel : ∀ u v : V, G.connRel ξ (combine ω_S) u v ↔ G_S.connRel ξ_ext ω_S u v := by
      intro u v; constructor
      · intro h; induction h with
        | rel a b hab =>
          rcases hab with hξ | ⟨e, he, hend⟩
          · exact Relation.EqvGen.rel a b (Or.inl (Relation.EqvGen.rel a b (Or.inl hξ)))
          · by_cases heS : e ∈ S
            · refine Relation.EqvGen.rel a b (Or.inr ⟨⟨e, heS⟩, ?_, hend⟩)
              dsimp only [combine] at he; rwa [dif_pos heS] at he
            · refine Relation.EqvGen.rel a b (Or.inl (Relation.EqvGen.rel a b (Or.inr ⟨e, ?_, hend⟩)))
              dsimp only [combine] at he; rw [dif_neg heS] at he
              dsimp only [ω_ext]; rw [if_neg heS]; exact he
        | refl a => exact Relation.EqvGen.refl a
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
      · intro h; induction h with
        | rel a b hab =>
          rcases hab with hξ | ⟨e, he, hend⟩
          · induction hξ with
            | rel c d hcd =>
              rcases hcd with hξ0 | ⟨e, he, hend⟩
              · exact Relation.EqvGen.rel c d (Or.inl hξ0)
              · have hnotS : e ∉ S := fun hS => by
                  dsimp only [ω_ext] at he; rw [if_pos hS] at he; cases he
                refine Relation.EqvGen.rel c d (Or.inr ⟨e, ?_, hend⟩)
                dsimp only [combine]; rw [dif_neg hnotS]
                dsimp only [ω_ext] at he; rwa [if_neg hnotS] at he
            | refl c => exact Relation.EqvGen.refl c
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
          · refine Relation.EqvGen.rel a b (Or.inr ⟨e.1, ?_, hend⟩)
            dsimp only [combine]; rw [dif_pos e.2]; exact he
        | refl a => exact Relation.EqvGen.refl a
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    unfold compCount
    exact Fintype.card_congr (Equiv.ofBijective
      (Quotient.lift (fun v => Quotient.mk (G_S.connSetoid ξ_ext ω_S) v)
        (fun a b hab => Quotient.sound ((hrel a b).mp hab)))
      ⟨fun x y hxy => by
          induction x using Quotient.ind; induction y using Quotient.ind
          exact Quotient.sound ((hrel _ _).mpr (Quotient.exact hxy)),
       fun y => by induction y using Quotient.ind with | _ v => exact ⟨Quotient.mk _ v, rfl⟩⟩)
  let c_open : ℕ := ((Finset.univ.filter fun e : E => e ∉ S ∧ η e = true).card)
  let c_closed : ℕ := ((Finset.univ.filter fun e : E => e ∉ S ∧ η e = false).card)
  have hwt_eq : ∀ ω_S : Config {e : E // e ∈ S},
      G.fkWeight ξ t q (combine ω_S) =
      (t ^ c_open * (1 - t) ^ c_closed) * G_S.fkWeight ξ_ext t q ω_S := fun ω_S => by
    unfold fkWeight
    have ho : openCount (combine ω_S) = c_open + openCount ω_S := by
      unfold openCount
      have hdisj : Disjoint
          (Finset.univ.filter fun e : E => e ∉ S ∧ η e = true)
          ((S.attach.filter fun e => ω_S e = true).image Subtype.val) :=
        Finset.disjoint_left.mpr fun e h1 h2 => by
          rcases Finset.mem_image.mp h2 with ⟨e', _, rfl⟩
          exact (Finset.mem_filter.mp h1).2.1 e'.2
      have hunion : (Finset.univ.filter fun e : E => combine ω_S e = true) =
          (Finset.univ.filter fun e : E => e ∉ S ∧ η e = true) ∪
          ((S.attach.filter fun e => ω_S e = true).image Subtype.val) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_attach, combine]
        by_cases he : e ∈ S <;> simp [he]
      rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Subtype.val_injective]
      exact congrArg (c_open + ·) (Finset.card_bij (fun e _ => e)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => h)
        (fun e he => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp he).2⟩, rfl⟩))
    have hc : closedCount (combine ω_S) = c_closed + closedCount ω_S := by
      unfold closedCount
      have hdisj : Disjoint
          (Finset.univ.filter fun e : E => e ∉ S ∧ η e = false)
          ((S.attach.filter fun e => ω_S e = false).image Subtype.val) :=
        Finset.disjoint_left.mpr fun e h1 h2 => by
          rcases Finset.mem_image.mp h2 with ⟨e', _, rfl⟩
          exact (Finset.mem_filter.mp h1).2.1 e'.2
      have hunion : (Finset.univ.filter fun e : E => combine ω_S e = false) =
          (Finset.univ.filter fun e : E => e ∉ S ∧ η e = false) ∪
          ((S.attach.filter fun e => ω_S e = false).image Subtype.val) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_attach, combine]
        by_cases he : e ∈ S <;> simp [he]
      rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Subtype.val_injective]
      exact congrArg (c_closed + ·) (Finset.card_bij (fun e _ => e)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => h)
        (fun e he => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp he).2⟩, rfl⟩))
    rw [ho, hc, hcomp_eq ω_S, pow_add, pow_add]; ring
  have hfac_pos : 0 < t ^ c_open * (1 - t) ^ c_closed := by positivity
  have hsum_eq : ∀ g : Config E → ℝ,
      (∑ ω : Config E, if ∀ e : E, e ∉ S → ω e = η e then g ω else 0) =
      ∑ ω_S : Config {e : E // e ∈ S}, g (combine ω_S) := fun g => by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun ω hω => fun e => ω e.1)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        funext e; by_cases he : e ∈ S
        · exact congrFun h ⟨e, he⟩
        · exact ((Finset.mem_filter.mp ha).2 e he).trans ((Finset.mem_filter.mp hb).2 e he).symm)
      (fun ω_S _ => ⟨combine ω_S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => dif_neg he⟩,
        by funext e; dsimp only [combine]; rw [dif_pos e.2]⟩)
      (fun ω hω => by
        congr 1; funext e; dsimp only [combine]; by_cases he : e ∈ S
        · rw [dif_pos he]
        · rw [dif_neg he, (Finset.mem_filter.mp hω).2 e he])
  have hZ_pos : 0 < G.fkZ ξ t q := G.fkZ_pos ξ ht0 ht1 hq
  have hZS_pos : 0 < G_S.fkZ ξ_ext t q := G_S.fkZ_pos ξ_ext ht0 ht1 hq
  have hdenom : (∑ ω' : Config E, if ∀ e : E, e ∉ S → ω' e = η e then G.fkProb ξ t q ω' else 0) =
      (t ^ c_open * (1 - t) ^ c_closed) * G_S.fkZ ξ_ext t q / G.fkZ ξ t q := by
    rw [hsum_eq]; unfold fkProb fkZ
    calc ∑ ω_S, G.fkWeight ξ t q (combine ω_S) / G.fkZ ξ t q
        = ∑ ω_S, ((t ^ c_open * (1 - t) ^ c_closed) * G_S.fkWeight ξ_ext t q ω_S) / G.fkZ ξ t q := by
            refine Finset.sum_congr rfl fun ω_S _ => by rw [hwt_eq ω_S]
      _ = (t ^ c_open * (1 - t) ^ c_closed) * (∑ ω_S, G_S.fkWeight ξ_ext t q ω_S) / G.fkZ ξ t q := by
            rw [← Finset.sum_div, Finset.mul_sum]
  unfold condResampWeight fkExpect
  rw [show (∑ ω : Config E, (if ∀ e : E, e ∉ S → ω e = η e then
        G.fkProb ξ t q ω / (∑ ω', if ∀ e, e ∉ S → ω' e = η e then G.fkProb ξ t q ω' else 0) else 0) * F ω) =
      (∑ ω : Config E, if ∀ e : E, e ∉ S → ω e = η e then
        G.fkProb ξ t q ω / (∑ ω', if ∀ e, e ∉ S → ω' e = η e then G.fkProb ξ t q ω' else 0) * F ω else 0) by
      refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring]
  rw [hsum_eq, hdenom]
  refine Finset.sum_congr rfl fun ω_S _ => ?_
  unfold fkProb
  rw [hwt_eq ω_S]
  field_simp [hZ_pos.ne', hZS_pos.ne', hfac_pos.ne']

lemma condResampWeight_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) {t q : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hq : 0 < q) (η ω : Config E) :
    0 ≤ condResampWeight G ξ S t q η ω := by
  unfold condResampWeight; split_ifs
  · exact div_nonneg (G.fkProb_nonneg ξ ht0 ht1 hq ω)
      (Finset.sum_nonneg fun ω' _ => by split_ifs; exact G.fkProb_nonneg ξ ht0 ht1 hq ω'; exact le_rfl)
  · exact le_rfl

lemma condResampWeight_sum_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) {t q : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hq : 0 < q) (η : Config E) :
    ∑ ω : Config E, condResampWeight G ξ S t q η ω = 1 := by
  have h := condResamp_expect_eq_sub G ξ S ht0 ht1 hq η (fun _ => 1)
  simp only [mul_one] at h
  let G_S : FinGraph V {e : E // e ∈ S} := ⟨fun e => G.src e.1, fun e => G.dst e.1⟩
  let ξ_ext : Setoid V := ⟨G.connRel ξ (fun e => if e ∈ S then false else η e),
    ⟨fun x => Relation.EqvGen.refl x,
     fun h' => Relation.EqvGen.symm _ _ h',
     fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩⟩
  have hS : G_S.fkExpect ξ_ext t q (fun _ => 1) = 1 := by
    simpa [fkExpect, mul_one] using G_S.sum_fkProb_eq_one ξ_ext ht0.le ht1.le hq
  exact h.trans hS

/-- Stochastic sandwiching of a distribution `μ` on `Config E` between `φ^ξ_{p₀, q}` and `φ^ξ_{p₁, q}`. -/
def isSandwiched {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (p₀ p₁ q : ℝ) (μ : Config E → ℝ) : Prop :=
  (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω = 1) ∧
  (∀ F : Config E → ℝ, (∀ ω₁ ω₂, ω₁ ≤ ω₂ → F ω₁ ≤ F ω₂) →
    G.fkExpect ξ p₀ q F ≤ distExpect μ F ∧
    distExpect μ F ≤ G.fkExpect ξ p₁ q F)

lemma isSandwiched_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) {p₀ p₁ q : ℝ}
    (hp₀0 : 0 ≤ p₀) (hp01 : p₀ ≤ p₁) (hp₁1 : p₁ ≤ 1) (hq : 1 ≤ q) :
    isSandwiched G ξ p₀ p₁ q (G.fkProb ξ p₀ q) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  refine ⟨fun ω => G.fkProb_nonneg ξ hp₀0 (hp01.trans hp₁1) hq0 ω,
    G.sum_fkProb_eq_one ξ hp₀0 (hp01.trans hp₁1) hq0, fun F hF => ⟨le_rfl, ?_⟩⟩
  exact G.fk_mono le_rfl hp₀0 hp01 hp₁1 hq hF

lemma condResamp_expect_mono_eta {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) {t q : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hq : 1 ≤ q)
    {F : Config E → ℝ} (hF : ∀ ω₁ ω₂, ω₁ ≤ ω₂ → F ω₁ ≤ F ω₂)
    {η₁ η₂ : Config E} (hη : η₁ ≤ η₂) :
    (∑ ω : Config E, condResampWeight G ξ S t q η₁ ω * F ω) ≤
    (∑ ω : Config E, condResampWeight G ξ S t q η₂ ω * F ω) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  rw [condResamp_expect_eq_sub G ξ S ht0 ht1 hq0 η₁ F,
      condResamp_expect_eq_sub G ξ S ht0 ht1 hq0 η₂ F]
  let G_S : FinGraph V {e : E // e ∈ S} := ⟨fun e => G.src e.1, fun e => G.dst e.1⟩
  let ξ₁ : Setoid V := ⟨G.connRel ξ (fun e => if e ∈ S then false else η₁ e),
    ⟨fun x => Relation.EqvGen.refl x, fun h => Relation.EqvGen.symm _ _ h,
     fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩⟩
  let ξ₂ : Setoid V := ⟨G.connRel ξ (fun e => if e ∈ S then false else η₂ e),
    ⟨fun x => Relation.EqvGen.refl x, fun h => Relation.EqvGen.symm _ _ h,
     fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩⟩
  have hξ_le : ξ₁ ≤ ξ₂ := fun u v huv => by
    refine connRel_mono_cfg G ξ (fun e he => ?_) huv
    by_cases heS : e ∈ S
    · simp [heS] at he
    · simp [heS] at he ⊢; exact hη e he
  have h1 := G_S.fk_mono hξ_le ht0.le le_rfl ht1.le hq
    (f := fun ω_S => F (fun e => if he : e ∈ S then ω_S ⟨e, he⟩ else η₁ e))
    (fun ω₁ ω₂ hle => hF _ _ fun e he => by
      split_ifs at he ⊢ with hS
      · exact hle ⟨e, hS⟩ he
      · exact he)
  have h2 : G_S.fkExpect ξ₂ t q (fun ω_S => F (fun e => if he : e ∈ S then ω_S ⟨e, he⟩ else η₁ e)) ≤
      G_S.fkExpect ξ₂ t q (fun ω_S => F (fun e => if he : e ∈ S then ω_S ⟨e, he⟩ else η₂ e)) := by
    unfold fkExpect
    refine Finset.sum_le_sum fun ω_S _ => mul_le_mul_of_nonneg_left
      (hF _ _ fun e he => by
        split_ifs at he ⊢ with hS
        · exact he
        · exact hη e he)
      (G_S.fkProb_nonneg ξ₂ ht0.le ht1.le hq0 ω_S)
  exact h1.trans h2

/-- Tower property: resampling `S` under `fkProb ξ t q` leaves `fkProb ξ t q` invariant. -/
lemma condResampDist_fkProb_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) {t q : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hq : 0 < q) :
    condResampDist G ξ S t q (G.fkProb ξ t q) = G.fkProb ξ t q := by
  classical
  funext ω; unfold condResampDist condResampWeight
  let D (η : Config E) : ℝ :=
    ∑ ω' : Config E, if ∀ e : E, e ∉ S → ω' e = η e then G.fkProb ξ t q ω' else 0
  have hD_eq : ∀ η, (∀ e, e ∉ S → ω e = η e) → D η = D ω := fun η hη => by
    dsimp only [D]; refine Finset.sum_congr rfl fun ω' _ => ?_
    have hiff : (∀ e, e ∉ S → ω' e = η e) ↔ (∀ e, e ∉ S → ω' e = ω e) :=
      ⟨fun h e he => (h e he).trans (hη e he).symm, fun h e he => (h e he).trans (hη e he)⟩
    simp only [hiff]
  have hD_pos : 0 < D ω := by
    dsimp only [D]
    have hself : (if ∀ e : E, e ∉ S → ω e = ω e then G.fkProb ξ t q ω else 0) = G.fkProb ξ t q ω := by simp
    exact lt_of_lt_of_le (G.fkProb_pos ξ ht0 ht1 hq ω) (hself ▸
      Finset.single_le_sum (f := fun ω' => if ∀ e : E, e ∉ S → ω' e = ω e then G.fkProb ξ t q ω' else 0)
        (fun ω' _ => by split_ifs; exact G.fkProb_nonneg ξ ht0.le ht1.le hq ω'; exact le_rfl)
        (Finset.mem_univ ω))
  calc ∑ η : Config E, G.fkProb ξ t q η *
          (if ∀ e, e ∉ S → ω e = η e then G.fkProb ξ t q ω / D η else 0)
      = ∑ η : Config E, if ∀ e, e ∉ S → η e = ω e then
          G.fkProb ξ t q η * (G.fkProb ξ t q ω / D ω) else 0 := by
        refine Finset.sum_congr rfl fun η _ => ?_
        have hiff : (∀ e, e ∉ S → ω e = η e) ↔ (∀ e, e ∉ S → η e = ω e) :=
          ⟨fun h e he => (h e he).symm, fun h e he => (h e he).symm⟩
        by_cases h : ∀ e, e ∉ S → ω e = η e
        · rw [if_pos h, if_pos (hiff.mp h), hD_eq η h]
        · rw [if_neg h, if_neg (mt hiff.mpr h), mul_zero]
    _ = (∑ η : Config E, if ∀ e, e ∉ S → η e = ω e then G.fkProb ξ t q η else 0) *
          (G.fkProb ξ t q ω / D ω) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun η _ => by split_ifs <;> ring
    _ = G.fkProb ξ t q ω := by change D ω * (G.fkProb ξ t q ω / D ω) = _; field_simp [hD_pos.ne']

/-- Conditional FK resampling on `S` at parameter `t ∈ [p₀, p₁]` preserves `isSandwiched`. -/
lemma isSandwiched_condResamp {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) {p₀ t p₁ q : ℝ}
    (hp₀0 : 0 < p₀) (hp₀t : p₀ ≤ t) (htp₁ : t ≤ p₁) (hp₁1 : p₁ < 1) (hq : 1 ≤ q)
    {μ : Config E → ℝ} (hμ : isSandwiched G ξ p₀ p₁ q μ) :
    isSandwiched G ξ p₀ p₁ q (condResampDist G ξ S t q μ) := by
  have ht0 : 0 < t := lt_of_lt_of_le hp₀0 hp₀t
  have ht1 : t < 1 := lt_of_le_of_lt htp₁ hp₁1
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  refine ⟨fun ω => Finset.sum_nonneg fun η _ => mul_nonneg (hμ.1 η) (condResampWeight_nonneg G ξ S ht0.le ht1.le hq0 η ω),
    ?_, fun F hF => ?_⟩
  · unfold condResampDist; rw [Finset.sum_comm]
    calc ∑ η, ∑ ω, μ η * condResampWeight G ξ S t q η ω
        = ∑ η, μ η * ∑ ω, condResampWeight G ξ S t q η ω := Finset.sum_congr rfl fun η _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ η, μ η := Finset.sum_congr rfl fun η _ => by rw [condResampWeight_sum_one G ξ S ht0 ht1 hq0 η, mul_one]
      _ = 1 := hμ.2.1
  · let g (η : Config E) : ℝ := ∑ ω, condResampWeight G ξ S t q η ω * F ω
    have hg_mono : ∀ η₁ η₂, η₁ ≤ η₂ → g η₁ ≤ g η₂ := fun η₁ η₂ hη =>
      condResamp_expect_mono_eta G ξ S ht0 ht1 hq hF hη
    have hexp_eq : ∀ (s : ℝ) (ν : Config E → ℝ),
        distExpect (condResampDist G ξ S s q ν) F =
        distExpect ν (fun η => ∑ ω, condResampWeight G ξ S s q η ω * F ω) := fun s ν => by
      unfold distExpect condResampDist
      calc ∑ ω, (∑ η, ν η * condResampWeight G ξ S s q η ω) * F ω
          = ∑ ω, ∑ η, ν η * (condResampWeight G ξ S s q η ω * F ω) := by
              refine Finset.sum_congr rfl fun ω _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun η _ => by ring
        _ = ∑ η, ∑ ω, ν η * (condResampWeight G ξ S s q η ω * F ω) := Finset.sum_comm
        _ = ∑ η, ν η * (∑ ω, condResampWeight G ξ S s q η ω * F ω) :=
              Finset.sum_congr rfl fun η _ => (Finset.mul_sum _ _ _).symm
    have hsw := hμ.2.2 g hg_mono
    rw [hexp_eq t μ]; constructor
    · calc G.fkExpect ξ p₀ q F
          = distExpect (G.fkProb ξ p₀ q) (fun η => ∑ ω, condResampWeight G ξ S p₀ q η ω * F ω) := by
              rw [← hexp_eq p₀, condResampDist_fkProb_eq G ξ S hp₀0 (lt_of_le_of_lt hp₀t ht1) hq0]; rfl
        _ ≤ distExpect (G.fkProb ξ p₀ q) g := by
              refine distExpect_mono (fun η => G.fkProb_nonneg ξ hp₀0.le (lt_of_le_of_lt hp₀t ht1).le hq0 η) fun η => ?_
              dsimp only [g]
              rw [condResamp_expect_eq_sub G ξ S hp₀0 (lt_of_le_of_lt hp₀t ht1) hq0 η F,
                  condResamp_expect_eq_sub G ξ S ht0 ht1 hq0 η F]
              exact FinGraph.fk_mono _ le_rfl hp₀0.le hp₀t ht1.le hq (fun ω₁ ω₂ hle => hF _ _ fun e he => by
                dsimp only at he ⊢; split_ifs at he ⊢ with hS; exact hle ⟨e, hS⟩ he; exact he)
        _ ≤ distExpect μ g := hsw.1
    · calc distExpect μ g
          ≤ distExpect (G.fkProb ξ p₁ q) g := hsw.2
        _ ≤ distExpect (G.fkProb ξ p₁ q) (fun η => ∑ ω, condResampWeight G ξ S p₁ q η ω * F ω) := by
              refine distExpect_mono (fun η => G.fkProb_nonneg ξ (lt_of_lt_of_le ht0 htp₁).le hp₁1.le hq0 η) fun η => ?_
              dsimp only [g]
              rw [condResamp_expect_eq_sub G ξ S ht0 ht1 hq0 η F,
                  condResamp_expect_eq_sub G ξ S (lt_of_lt_of_le ht0 htp₁) hp₁1 hq0 η F]
              exact FinGraph.fk_mono _ le_rfl ht0.le htp₁ hp₁1.le hq (fun ω₁ ω₂ hle => hF _ _ fun e he => by
                dsimp only at he ⊢; split_ifs at he ⊢ with hS; exact hle ⟨e, hS⟩ he; exact he)
        _ = G.fkExpect ξ p₁ q F := by
              rw [← hexp_eq p₁, condResampDist_fkProb_eq G ξ S (lt_of_lt_of_le ht0 htp₁) hp₁1 hq0]; rfl

private lemma continuousOn_sum_eq {α : Type*} [DecidableEq α] (s : Finset α)
    {f : α → ℝ → ℝ} {t : Set ℝ} (hf : ∀ a ∈ s, ContinuousOn (f a) t) :
    ContinuousOn (fun x => ∑ a ∈ s, f a x) t := by
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) t)
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma intervalIntegral_sum_eq {α : Type*} [DecidableEq α] (s : Finset α)
    {f : α → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hi
    have hsum_int : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have : (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := funext fun x => (Finset.sum_apply x s f).symm
      rw [this]; exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [hfun, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

/-- Continuity of `t ↦ condResampWeight G ξ S t q η ω` on `[p_plus, p_1]`. -/
lemma continuousOn_condResampWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) {p_plus p₁ q : ℝ}
    (hpp0 : 0 < p_plus) (hp₁1 : p₁ < 1) (hq : 0 < q) (η ω : Config E) :
    ContinuousOn (fun t => condResampWeight G ξ S t q η ω) (Set.Icc p_plus p₁) := by
  have hcp : ∀ ω', ContinuousOn (fun t => G.fkProb ξ t q ω') (Set.Icc p_plus p₁) := fun ω' => by
    unfold fkProb
    refine ContinuousOn.div (by
      change ContinuousOn (fun t : ℝ => t ^ openCount ω' * (1 - t) ^ closedCount ω' * q ^ G.compCount ξ ω')
        (Set.Icc p_plus p₁)
      exact ((continuousOn_pow _).mul ((continuousOn_const.sub continuousOn_id).pow _)).mul continuousOn_const)
      ((G.continuous_fkZ ξ q).continuousOn)
      fun t ht => (G.fkZ_pos ξ (lt_of_lt_of_le hpp0 ht.1) (lt_of_le_of_lt ht.2 hp₁1) hq).ne'
  unfold condResampWeight
  by_cases hmatch : ∀ e : E, e ∉ S → ω e = η e
  · have hfn : (fun t => if ∀ e : E, e ∉ S → ω e = η e then G.fkProb ξ t q ω /
        ∑ ω', if ∀ e, e ∉ S → ω' e = η e then G.fkProb ξ t q ω' else 0 else 0) =
      fun t => G.fkProb ξ t q ω / ∑ ω', if ∀ e, e ∉ S → ω' e = η e then G.fkProb ξ t q ω' else 0 :=
      funext fun t => ite_eq_left hmatch
    rw [hfn]
    refine (hcp ω).div (continuousOn_sum_eq Finset.univ fun ω' _ => by
      by_cases h' : ∀ e : E, e ∉ S → ω' e = η e
      · rw [show (fun t => if ∀ e : E, e ∉ S → ω' e = η e then G.fkProb ξ t q ω' else 0) =
          fun t => G.fkProb ξ t q ω' from funext fun _ => ite_eq_left h']
        exact hcp ω'
      · rw [show (fun t => if ∀ e : E, e ∉ S → ω' e = η e then G.fkProb ξ t q ω' else 0) =
          fun _ => 0 from funext fun _ => ite_eq_right h']
        exact continuousOn_const) fun t ht => ?_
    have hpos := G.fkProb_pos ξ (lt_of_lt_of_le hpp0 ht.1) (lt_of_le_of_lt ht.2 hp₁1) hq ω
    have hself : (if ∀ e : E, e ∉ S → ω e = η e then G.fkProb ξ t q ω else 0) = G.fkProb ξ t q ω := ite_eq_left hmatch
    exact (lt_of_lt_of_le hpos (hself ▸ Finset.single_le_sum
      (f := fun ω' => if ∀ e : E, e ∉ S → ω' e = η e then G.fkProb ξ t q ω' else 0)
      (fun ω' _ => by split_ifs; exact G.fkProb_nonneg ξ (lt_of_lt_of_le hpp0 ht.1).le (lt_of_le_of_lt ht.2 hp₁1).le hq ω'; exact le_rfl)
      (Finset.mem_univ ω))).ne'
  · rw [show (fun t => if ∀ e : E, e ∉ S → ω e = η e then G.fkProb ξ t q ω /
        ∑ ω', if ∀ e, e ∉ S → ω' e = η e then G.fkProb ξ t q ω' else 0 else 0) = fun _ => 0 from
      funext fun _ => ite_eq_right hmatch]
    exact continuousOn_const

/-- Uniformly randomized conditional FK resampling on `S` for `t ~ Unif([p_plus, p₁])`. -/
noncomputable def middleThirdStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) (p_plus p₁ q : ℝ)
    (μ : Config E → ℝ) (ω : Config E) : ℝ :=
  (1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁, condResampDist G ξ S t q μ ω

lemma isSandwiched_middleThirdStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) {p₀ p_plus p₁ q : ℝ}
    (hp₀0 : 0 < p₀) (hp₀p : p₀ ≤ p_plus) (hpp₁ : p_plus < p₁) (hp₁1 : p₁ < 1) (hq : 1 ≤ q)
    {μ : Config E → ℝ} (hμ : isSandwiched G ξ p₀ p₁ q μ) :
    isSandwiched G ξ p₀ p₁ q (middleThirdStep G ξ S p_plus p₁ q μ) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hlen : 0 < p₁ - p_plus := sub_pos.mpr hpp₁
  have hcont : ∀ ω, ContinuousOn (fun t => condResampDist G ξ S t q μ ω) (Set.Icc p_plus p₁) := fun ω =>
    continuousOn_sum_eq Finset.univ fun η _ =>
      continuousOn_const.mul (continuousOn_condResampWeight G ξ S (lt_of_lt_of_le hp₀0 hp₀p) hp₁1 hq0 η ω)
  have hint : ∀ ω, IntervalIntegrable (fun t => condResampDist G ξ S t q μ ω) volume p_plus p₁ :=
    fun ω => (hcont ω).intervalIntegrable_of_Icc hpp₁.le
  have hstep : ∀ t ∈ Set.Icc p_plus p₁, isSandwiched G ξ p₀ p₁ q (condResampDist G ξ S t q μ) :=
    fun t ht => isSandwiched_condResamp G ξ S hp₀0 (hp₀p.trans ht.1) ht.2 hp₁1 hq hμ
  refine ⟨fun ω => mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hpp₁.le fun t ht => (hstep t ht).1 ω),
    ?_, fun F hF => ?_⟩
  · unfold middleThirdStep
    rw [← Finset.mul_sum, ← intervalIntegral_sum_eq Finset.univ (fun ω _ => hint ω)]
    have heq : ∀ t ∈ Set.uIcc p_plus p₁, (∑ ω, condResampDist G ξ S t q μ ω) = 1 := by
      intro t ht; rw [Set.uIcc_of_le hpp₁.le] at ht; exact (hstep t ht).2.1
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp [hlen.ne']
  · have hexp : distExpect (middleThirdStep G ξ S p_plus p₁ q μ) F =
        (1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁, distExpect (condResampDist G ξ S t q μ) F := by
      unfold distExpect middleThirdStep
      calc ∑ ω, ((1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁, condResampDist G ξ S t q μ ω) * F ω
          = (1 / (p₁ - p_plus)) * ∑ ω, ∫ t in p_plus..p₁, condResampDist G ξ S t q μ ω * F ω := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => ?_
              rw [intervalIntegral.integral_mul_const]; ring
        _ = (1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁, ∑ ω, condResampDist G ξ S t q μ ω * F ω := by
              rw [intervalIntegral_sum_eq Finset.univ (fun ω _ => (hint ω).mul_const (F ω))]
    rw [hexp]
    have hint_F : IntervalIntegrable (fun t => distExpect (condResampDist G ξ S t q μ) F) volume p_plus p₁ := by
      have : (fun t => distExpect (condResampDist G ξ S t q μ) F) =
          ∑ ω : Config E, fun t => condResampDist G ξ S t q μ ω * F ω :=
        funext fun t => by unfold distExpect; rw [Finset.sum_apply]
      rw [this]; exact IntervalIntegrable.sum Finset.univ fun ω _ => (hint ω).mul_const (F ω)
    constructor
    · calc G.fkExpect ξ p₀ q F
          = (1 / (p₁ - p_plus)) * ∫ _t in p_plus..p₁, G.fkExpect ξ p₀ q F := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hlen.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hpp₁.le
              intervalIntegrable_const hint_F fun t ht => ((hstep t ht).2.2 F hF).1) (by positivity)
    · calc _ ≤ (1 / (p₁ - p_plus)) * ∫ _t in p_plus..p₁, G.fkExpect ξ p₁ q F :=
              mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hpp₁.le
                hint_F intervalIntegrable_const fun t ht => ((hstep t ht).2.2 F hF).2) (by positivity)
        _ = G.fkExpect ξ p₁ q F := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hlen.ne']

/-- Expectation of any function depending only on `Sᶜ` is invariant under `middleThirdStep`. -/
lemma distExpect_middleThirdStep_ext {V : Type*} [Fintype V] [DecidableEq V]
    (G : FinGraph V E) (ξ : Setoid V) (S : Finset E) {p₀ p_plus p₁ q : ℝ}
    (hp₀0 : 0 < p₀) (hp₀p : p₀ ≤ p_plus) (hpp₁ : p_plus < p₁) (hp₁1 : p₁ < 1) (hq : 1 ≤ q)
    (μ : Config E → ℝ) (F : Config E → ℝ)
    (hF_ext : ∀ ω₁ ω₂ : Config E, (∀ e, e ∉ S → ω₁ e = ω₂ e) → F ω₁ = F ω₂) :
    distExpect (middleThirdStep G ξ S p_plus p₁ q μ) F = distExpect μ F := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hlen : 0 < p₁ - p_plus := sub_pos.mpr hpp₁
  have hcont : ∀ ω, ContinuousOn (fun t => condResampDist G ξ S t q μ ω) (Set.Icc p_plus p₁) := fun ω =>
    continuousOn_sum_eq Finset.univ fun η _ =>
      continuousOn_const.mul (continuousOn_condResampWeight G ξ S (lt_of_lt_of_le hp₀0 hp₀p) hp₁1 hq0 η ω)
  have hint : ∀ ω, IntervalIntegrable (fun t => condResampDist G ξ S t q μ ω) volume p_plus p₁ :=
    fun ω => (hcont ω).intervalIntegrable_of_Icc hpp₁.le
  unfold distExpect middleThirdStep
  have hconst : ∀ t ∈ Set.uIcc p_plus p₁,
      ∑ ω, condResampDist G ξ S t q μ ω * F ω = ∑ η, μ η * F η := fun t ht => by
    rw [Set.uIcc_of_le hpp₁.le] at ht
    have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hp₀0 hp₀p) ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hp₁1
    unfold condResampDist
    calc ∑ ω, (∑ η, μ η * condResampWeight G ξ S t q η ω) * F ω
        = ∑ η, μ η * ∑ ω, condResampWeight G ξ S t q η ω * F ω := by
            trans ∑ ω, ∑ η, μ η * (condResampWeight G ξ S t q η ω * F ω)
            · refine Finset.sum_congr rfl fun ω _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun η _ => by ring
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ η, μ η * F η := by
            refine Finset.sum_congr rfl fun η _ => ?_; congr 1
            calc ∑ ω, condResampWeight G ξ S t q η ω * F ω
                = ∑ ω, condResampWeight G ξ S t q η ω * F η := by
                    refine Finset.sum_congr rfl fun ω _ => ?_
                    unfold condResampWeight; split_ifs with hm
                    · rw [hF_ext ω η hm]
                    · simp
              _ = (∑ ω, condResampWeight G ξ S t q η ω) * F η := (Finset.sum_mul _ _ _).symm
              _ = F η := by rw [condResampWeight_sum_one G ξ S ht0 ht1 hq0 η, one_mul]
  calc ∑ ω, ((1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁, condResampDist G ξ S t q μ ω) * F ω
      = (1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁, ∑ ω, condResampDist G ξ S t q μ ω * F ω := by
          rw [intervalIntegral_sum_eq Finset.univ (fun ω _ => (hint ω).mul_const (F ω)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => by rw [intervalIntegral.integral_mul_const]; ring
    _ = (1 / (p₁ - p_plus)) * ∫ _t in p_plus..p₁, ∑ η, μ η * F η := by
          rw [intervalIntegral.integral_congr hconst]
    _ = ∑ η, μ η * F η := by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hlen.ne']

end Sandwich

/-! ### 2. Annulus edge sets, physical crossings, and 1D/surface meshes (§5.2) -/

lemma inducedEdges_mono {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂) :
    inducedEdges Λ₁ ⊆ inducedEdges Λ₂ := fun _ he => by
  rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd'⟩

/-- Edges of the annulus `[a₀, a₁]`: edges inside `B_{a₁}` minus edges inside `B_{a₀}`. -/
def annEdges (d a₀ a₁ : ℕ) : Finset (LatticeEdge d) :=
  inducedEdges (Box d a₁) \ inducedEdges (Box d a₀)

lemma annEdges_mono {d a₀ b₀ a₁ b₁ : ℕ} (h0 : b₀ ≤ a₀) (h1 : a₁ ≤ b₁) :
    annEdges d a₀ a₁ ⊆ annEdges d b₀ b₁ := fun e he => by
  rcases Finset.mem_sdiff.mp he with ⟨h_in, h_out⟩
  exact Finset.mem_sdiff.mpr ⟨inducedEdges_mono (Box_subset_Box_lat h1) h_in,
    fun hb => h_out (inducedEdges_mono (Box_subset_Box_lat h0) hb)⟩

lemma annEdges_disjoint_of_le {d a₀ b₁ b₂ a₁ : ℕ} (hb : b₁ ≤ b₂) :
    Disjoint (annEdges d a₀ b₁) (annEdges d b₁ b₂) ∧
    Disjoint (annEdges d b₁ b₂) (annEdges d b₂ a₁) ∧
    Disjoint (annEdges d a₀ b₁) (annEdges d b₂ a₁) := by
  refine ⟨Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1,
    Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1,
    Finset.disjoint_left.mpr fun e h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (inducedEdges_mono (Box_subset_Box_lat hb) (Finset.mem_sdiff.mp h1).1)⟩

/-- If `z + B_R` lies strictly between `B_{b₁}` and `B_{b₂}`, every induced edge of `z + B_R`
lies in `annEdges d b₁ b₂`. -/
lemma inducedEdges_in_annEdges {d b₁ b₂ R : ℕ} {z : Site d}
    (hstrict : ∀ x ∈ translateRegion z (Box d R), x ∈ Box d b₂ ∧ x ∉ Box d b₁) :
    inducedEdges (translateRegion z (Box d R)) ⊆ annEdges d b₁ b₂ := fun e he => by
  rcases Finset.mem_filter.mp he with ⟨hp, hd'⟩
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  have hs1 := hstrict e.1 h1
  have hs2 := hstrict (stepPos e.1 e.2) hd'
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs1.1, h2⟩, hs2.1⟩,
    fun hb => hs1.2 (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1⟩

/-- Physical graph of the annulus `[a₀, a₁]` on vertex set `Box d a₁`. -/
def annGraph (d a₀ a₁ : ℕ) : FinGraph {x : Site d // x ∈ Box d a₁} {e : LatticeEdge d // e ∈ annEdges d a₀ a₁} where
  src e :=
    let hmem := (Finset.mem_sdiff.mp e.2).1
    ⟨e.1.1, (Finset.mem_product.mp (Finset.mem_filter.mp hmem).1).1⟩
  dst e :=
    let hmem := (Finset.mem_sdiff.mp e.2).1
    ⟨stepPos e.1.1 e.1.2, (Finset.mem_filter.mp hmem).2⟩

/-- Number of distinct physical components of `annEdges d a₀ a₁` meeting both `∂B_{a₀}` and `∂B_{a₁}`. -/
noncomputable def crossCount {d a₀ a₁ : ℕ} (ha : a₀ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) : ℕ :=
  let inner : Finset {x : Site d // x ∈ Box d a₁} :=
    (innerBoundary (Box d a₀)).attach.image fun x =>
      ⟨x.1, Box_subset_Box_lat ha (by have hx := x.2; unfold innerBoundary at hx; exact (Finset.mem_filter.mp hx).1)⟩
  let hitsOuter (x : {x : Site d // x ∈ Box d a₁}) : Prop :=
    ∃ y : {w : Site d // w ∈ Box d a₁}, y.1 ∈ innerBoundary (Box d a₁) ∧
      (annGraph d a₀ a₁).connRel freePartition ω x y
  let cls (x : {x : Site d // x ∈ Box d a₁}) : Finset {w : Site d // w ∈ Box d a₁} :=
    @Finset.filter _ (fun w => (annGraph d a₀ a₁).connRel freePartition ω x w)
      (fun _ => Classical.propDecidable _) Finset.univ
  ((@Finset.filter _ hitsOuter (fun _ => Classical.propDecidable _) inner).image cls).card

/-- Every edge of `annEdges d a₀ a₁` is mapped into `Box d R_ext` for `a₁ ≤ R_ext`. -/
lemma annEdges_sub_Box {d a₀ a₁ R_ext : ℕ} (h : a₁ ≤ R_ext) :
    annEdges d a₀ a₁ ⊆ inducedEdges (Box d R_ext) := fun _ he =>
  inducedEdges_mono (Box_subset_Box_lat h) (Finset.mem_sdiff.mp he).1

/-- Restrict a configuration on `Box d R_ext` to `annEdges d a₀ a₁`. -/
def resAnnCfg {d a₀ a₁ R_ext : ℕ} (h : a₁ ≤ R_ext)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) :
    Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁} :=
  fun e => ω ⟨e.1, annEdges_sub_Box h e.2⟩

/-- Elementary 1D partition of `[-r₀, r₀]` with integer spacings in `[T, 2T]` (for `1 ≤ T`, `T ≤ r₀`). -/
def mesh1DAux (r₀ T cur : ℤ) : List ℤ :=
  if h : 0 < T ∧ 2 * T < r₀ - cur then
    cur :: mesh1DAux r₀ T (cur + T)
  else
    [cur, r₀]
termination_by (r₀ - cur).toNat
decreasing_by omega

def mesh1D (r₀ T : ℕ) : List ℤ :=
  if r₀ = T then [-(r₀ : ℤ), (r₀ : ℤ)]
  else if r₀ ≤ 2 * T then [-(r₀ : ℤ), 0, (r₀ : ℤ)]
  else mesh1DAux (r₀ : ℤ) (T : ℤ) (-(r₀ : ℤ))

lemma mesh1DAux_head {r₀ T cur : ℤ} :
    (mesh1DAux r₀ T cur).head? = some cur := by
  rw [mesh1DAux]; split_ifs <;> simp

lemma mesh1DAux_getLast {r₀ T cur : ℤ} (hT : 1 ≤ T) (hgap : T ≤ r₀ - cur) :
    (mesh1DAux r₀ T cur).getLast? = some r₀ := by
  rw [mesh1DAux]; split_ifs with h
  · have hih := mesh1DAux_getLast (r₀ := r₀) (T := T) (cur := cur + T) hT (by omega)
    cases hm : mesh1DAux r₀ T (cur + T) with
    | nil => simp [hm] at hih
    | cons a l => rw [hm] at hih; simpa using hih
  · simp
termination_by (r₀ - cur).toNat
decreasing_by omega

lemma mesh1DAux_mem_Icc {r₀ T cur x : ℤ} (hT : 1 ≤ T) (hgap : T ≤ r₀ - cur)
    (hx : x ∈ mesh1DAux r₀ T cur) : cur ≤ x ∧ x ≤ r₀ := by
  rw [mesh1DAux] at hx; split_ifs at hx with h
  · rcases List.mem_cons.mp hx with rfl | htail
    · exact ⟨le_rfl, by omega⟩
    · have := mesh1DAux_mem_Icc (r₀ := r₀) (T := T) (cur := cur + T) hT (by omega) htail
      exact ⟨by omega, this.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨by omega, by omega⟩
termination_by (r₀ - cur).toNat
decreasing_by omega

lemma mesh1DAux_pairwise_gap {r₀ T cur : ℤ} (hT : 1 ≤ T) (hgap : T ≤ r₀ - cur) :
    (mesh1DAux r₀ T cur).IsChain (fun a b => T ≤ b - a ∧ b - a ≤ 2 * T) := by
  rw [mesh1DAux]; split_ifs with h
  · have hih := mesh1DAux_pairwise_gap (r₀ := r₀) (T := T) (cur := cur + T) hT (by omega)
    have hh := mesh1DAux_head (r₀ := r₀) (T := T) (cur := cur + T)
    cases hm : mesh1DAux r₀ T (cur + T) with
    | nil => simp [hm] at hh
    | cons a l =>
      rw [hm] at hh hih; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      exact List.IsChain.cons_cons ⟨by omega, by omega⟩ hih
  · exact List.IsChain.cons_cons ⟨by omega, by omega⟩ (List.isChain_singleton r₀)
termination_by (r₀ - cur).toNat
decreasing_by omega

lemma mesh1D_mem_Icc {r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀) {x : ℤ} (hx : x ∈ mesh1D r₀ T) :
    -(r₀ : ℤ) ≤ x ∧ x ≤ (r₀ : ℤ) := by
  unfold mesh1D at hx; split_ifs at hx with h1 h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> constructor <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> omega
  · exact mesh1DAux_mem_Icc (by omega) (by omega) hx

lemma mesh1D_endpoints {r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀) :
    -(r₀ : ℤ) ∈ mesh1D r₀ T ∧ (r₀ : ℤ) ∈ mesh1D r₀ T := by
  unfold mesh1D; split_ifs with h1 h2
  · simp
  · simp
  · constructor
    · exact List.mem_of_head? mesh1DAux_head
    · exact List.mem_of_getLast? (mesh1DAux_getLast (by omega) (by omega))

lemma mesh1D_isChain {r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀) :
    (mesh1D r₀ T).IsChain (fun a b => (T : ℤ) ≤ b - a ∧ b - a ≤ 2 * (T : ℤ)) := by
  unfold mesh1D; split_ifs with h1 h2
  · exact List.IsChain.cons_cons ⟨by omega, by omega⟩ (List.isChain_singleton _)
  · exact List.IsChain.cons_cons ⟨by omega, by omega⟩
      (List.IsChain.cons_cons ⟨by omega, by omega⟩ (List.isChain_singleton _))
  · exact mesh1DAux_pairwise_gap (by omega) (by omega)

lemma mesh1D_pairwise_ge {r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀) :
    (mesh1D r₀ T).Pairwise (fun a b => (T : ℤ) ≤ b - a) := by
  have hch := mesh1D_isChain hT hr
  have haux : ∀ (l : List ℤ), l.IsChain (fun a b => (T : ℤ) ≤ b - a ∧ b - a ≤ 2 * (T : ℤ)) →
      l.Pairwise (fun a b => (T : ℤ) ≤ b - a) := fun l hl => by
    induction hl with
    | nil => exact List.Pairwise.nil
    | singleton _ => exact List.pairwise_singleton _ _
    | cons_cons hab hbc ih =>
      refine List.Pairwise.cons (fun c hc => ?_) ih
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hab.1
      · have hle := (List.pairwise_cons.mp ih).1 c hc'
        omega
  exact haux _ hch

lemma mesh1D_nodup {r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀) : (mesh1D r₀ T).Nodup :=
  (mesh1D_pairwise_ge hT hr).imp fun {a b} hab => by omega

/-- Every integer in `[-r₀, r₀]` lies within distance `T` of some point of `mesh1D r₀ T`. -/
lemma mesh1D_cover {r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀) {x : ℤ}
    (hx : -(r₀ : ℤ) ≤ x ∧ x ≤ (r₀ : ℤ)) :
    ∃ z ∈ mesh1D r₀ T, (x - z).natAbs ≤ T := by
  have haux : ∀ l : List ℤ, l.IsChain (fun a b => (T : ℤ) ≤ b - a ∧ b - a ≤ 2 * (T : ℤ)) →
      ∀ a b : ℤ, l.head? = some a → l.getLast? = some b → a ≤ x → x ≤ b →
      ∃ z ∈ l, (x - z).natAbs ≤ T := by
    intro l hl; induction hl with
    | nil => intro _ _ hh; simp at hh
    | singleton c =>
      intro a b hh hl' hax hxb; simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl'
      subst hh; subst hl'; exact ⟨c, by simp, by omega⟩
    | @cons_cons c d t hcd hrest ih =>
      intro a b hh hl' hax hxb
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      by_cases hx_d : x ≤ d
      · by_cases hm : x - c ≤ T
        · exact ⟨c, by simp, by omega⟩
        · exact ⟨d, by simp, by omega⟩
      · obtain ⟨z, hz, hdist⟩ := ih d b rfl (by simpa using hl') (by omega) hxb
        exact ⟨z, List.mem_cons_of_mem _ hz, hdist⟩
  have hch := mesh1D_isChain hT hr
  unfold mesh1D at hch ⊢; split_ifs at hch ⊢ with h1 h2
  · exact haux _ hch (-(r₀ : ℤ)) (r₀ : ℤ) rfl rfl hx.1 hx.2
  · exact haux _ hch (-(r₀ : ℤ)) (r₀ : ℤ) rfl rfl hx.1 hx.2
  · exact haux _ hch (-(r₀ : ℤ)) (r₀ : ℤ) mesh1DAux_head (mesh1DAux_getLast (by omega) (by omega)) hx.1 hx.2

/-- Within `mesh1D r₀ T`, at most `401` points lie within distance `200 * T` of any `x : ℤ`. -/
lemma mesh1D_card_near_le {r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀) (x : ℤ) :
    ((mesh1D r₀ T).toFinset.filter fun z => (x - z).natAbs ≤ 200 * T).card ≤ 401 := by
  let S := (mesh1D r₀ T).toFinset.filter fun z => (x - z).natAbs ≤ 200 * T
  let bucket (z : ℤ) : ℤ := (z - (x - 200 * (T : ℤ))) / (T : ℤ)
  have hinj : Set.InjOn bucket ↑S := fun a ha b hb heq => by
    by_contra hne
    have ha_m := Finset.mem_filter.mp ha
    have hb_m := Finset.mem_filter.mp hb
    have hsep : T ≤ (b - a).natAbs := by
      have hp := mesh1D_pairwise_ge hT hr
      have hm1 : a ∈ mesh1D r₀ T := List.mem_toFinset.mp ha_m.1
      have hm2 : b ∈ mesh1D r₀ T := List.mem_toFinset.mp hb_m.1
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm1
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm2
      rcases lt_trichotomy i j with hij | rfl | hji
      · have := List.pairwise_iff_getElem.mp hp i j hi hj hij; omega
      · exact (hne rfl).elim
      · have := List.pairwise_iff_getElem.mp hp j i hj hi hji; omega
    have hTpos : (0 : ℤ) < (T : ℤ) := by omega
    have ha_div := Int.mul_ediv_add_emod (a - (x - 200 * (T : ℤ))) (T : ℤ)
    have hb_div := Int.mul_ediv_add_emod (b - (x - 200 * (T : ℤ))) (T : ℤ)
    have ha_m0 := Int.emod_nonneg (a - (x - 200 * (T : ℤ))) hTpos.ne'
    have ha_m1 := Int.emod_lt_of_pos (a - (x - 200 * (T : ℤ))) hTpos
    have hb_m0 := Int.emod_nonneg (b - (x - 200 * (T : ℤ))) hTpos.ne'
    have hb_m1 := Int.emod_lt_of_pos (b - (x - 200 * (T : ℤ))) hTpos
    dsimp only [bucket] at heq
    rw [heq] at ha_div
    have hdiff : (b - a).natAbs < T := by omega
    omega
  have hsub : S.image bucket ⊆ Finset.Icc (0 : ℤ) 400 := fun k hk => by
    rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
    have hd := (Finset.mem_filter.mp hz).2
    have hTpos : (0 : ℤ) < (T : ℤ) := by omega
    have h1 : 0 ≤ z - (x - 200 * (T : ℤ)) := by omega
    have h2 : z - (x - 200 * (T : ℤ)) < 401 * (T : ℤ) := by omega
    exact Finset.mem_Icc.mpr ⟨Int.ediv_nonneg h1 hTpos.le,
      by
        have hlt := Int.ediv_lt_of_lt_mul hTpos h2
        change (z - (x - 200 * (T : ℤ))) / (T : ℤ) ≤ 400
        omega⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans_eq (by rw [Int.card_Icc]; norm_num)

/-- The product surface mesh on `∂B_{r₀}`: all sites in `∂B_{r₀}` whose coordinates all belong
to `mesh1D r₀ T`. -/
def surfaceMesh (d r₀ T : ℕ) : Finset (Site d) :=
  (innerBoundary (Box d r₀)).filter fun z => ∀ j : Fin d, z j ∈ mesh1D r₀ T

/-- Every site of `∂B_{r₀}` lies within `L^∞` distance `T` of some point of `surfaceMesh d r₀ T`. -/
lemma surfaceMesh_cover {d r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀)
    {x : Site d} (hx : x ∈ innerBoundary (Box d r₀)) :
    ∃ z ∈ surfaceMesh d r₀ T, ∀ j : Fin d, (x j - z j).natAbs ≤ T := by
  classical
  have hcho : ∀ j : Fin d, ∃ zj ∈ mesh1D r₀ T, (x j - zj).natAbs ≤ T := fun j =>
    mesh1D_cover hT hr (mem_Box_iff.mp (mem_innerBoundary_Box_iff.mp hx).1 j)
  rcases (mem_innerBoundary_Box_iff.mp hx).2 with ⟨j₀, hj₀ | hj₀⟩
  · let z : Site d := fun j => if j = j₀ then (r₀ : ℤ) else (hcho j).choose
    refine ⟨z, Finset.mem_filter.mpr ⟨mem_innerBoundary_Box_iff.mpr
      ⟨mem_Box_iff.mpr fun j => by
          dsimp only [z]; split_ifs with h
          · constructor <;> omega
          · exact mesh1D_mem_Icc hT hr (hcho j).choose_spec.1,
       ⟨j₀, Or.inl (by dsimp only [z]; simp)⟩⟩,
      fun j => by
        dsimp only [z]; split_ifs
        · exact (mesh1D_endpoints hT hr).2
        · exact (hcho j).choose_spec.1⟩,
      fun j => by dsimp only [z]; split_ifs with h; rw [h, hj₀]; simp; exact (hcho j).choose_spec.2⟩
  · let z : Site d := fun j => if j = j₀ then -(r₀ : ℤ) else (hcho j).choose
    refine ⟨z, Finset.mem_filter.mpr ⟨mem_innerBoundary_Box_iff.mpr
      ⟨mem_Box_iff.mpr fun j => by
          dsimp only [z]; split_ifs with h
          · constructor <;> omega
          · exact mesh1D_mem_Icc hT hr (hcho j).choose_spec.1,
       ⟨j₀, Or.inr (by dsimp only [z]; simp)⟩⟩,
      fun j => by
        dsimp only [z]; split_ifs
        · exact (mesh1D_endpoints hT hr).1
        · exact (hcho j).choose_spec.1⟩,
      fun j => by dsimp only [z]; split_ifs with h; rw [h, hj₀]; simp; exact (hcho j).choose_spec.2⟩

/-- Adjacency in `surfaceMesh d r₀ T`: consecutive mesh points along exactly one coordinate. -/
def meshAdj {d r₀ T : ℕ} (z w : Site d) : Prop :=
  z ∈ surfaceMesh d r₀ T ∧ w ∈ surfaceMesh d r₀ T ∧
  ∃ i : Fin d,
    (∀ j : Fin d, j ≠ i → z j = w j) ∧
    (z i ≠ w i) ∧
    ((z i < w i ∧ ∀ c ∈ mesh1D r₀ T, ¬ (z i < c ∧ c < w i)) ∨
     (w i < z i ∧ ∀ c ∈ mesh1D r₀ T, ¬ (w i < c ∧ c < z i)))

lemma meshAdj_symm {d r₀ T : ℕ} {z w : Site d} (h : meshAdj (r₀ := r₀) (T := T) z w) :
    meshAdj (r₀ := r₀) (T := T) w z := by
  rcases h with ⟨hz, hw, i, heq, hne, hbet⟩
  exact ⟨hw, hz, i, fun j hj => (heq j hj).symm, hne.symm, hbet.symm⟩

lemma meshAdj_dist_le {d r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀) {z w : Site d}
    (h : meshAdj (r₀ := r₀) (T := T) z w) :
    ∀ j : Fin d, (w j - z j).natAbs ≤ 2 * T := by
  rcases h with ⟨hz, hw, i, heq, _, hbet⟩
  have hconsec : ∀ a b : ℤ, a ∈ mesh1D r₀ T → b ∈ mesh1D r₀ T → a < b →
      (∀ c ∈ mesh1D r₀ T, ¬ (a < c ∧ c < b)) → b - a ≤ 2 * (T : ℤ) := by
    intro a b ha hb hab hnone
    let l := mesh1D r₀ T
    have hpw := List.pairwise_iff_getElem.mp (mesh1D_pairwise_ge hT hr)
    have hch := List.isChain_iff_getElem.mp (mesh1D_isChain hT hr)
    obtain ⟨p, hp, hlp⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨q, hq, hlq⟩ := List.mem_iff_getElem.mp hb
    have hpq : p < q := by
      rcases lt_trichotomy p q with h1 | rfl | h1
      · exact h1
      · omega
      · have := hpw q p hq hp h1; omega
    have hsucc : q = p + 1 := by
      by_contra hne
      have hlt : p + 1 < q := by omega
      have h1 := hpw p (p + 1) hp (by omega) (by omega)
      have h2 := hpw (p + 1) q (by omega) hq hlt
      exact hnone (mesh1D r₀ T)[p + 1] (List.getElem_mem _) ⟨by omega, by omega⟩
    subst hsucc
    have := hch p (by omega)
    rw [hlp, hlq] at this; exact this.2
  intro j; by_cases hj : j = i
  · subst hj
    rcases hbet with ⟨hlt, hn⟩ | ⟨hlt, hn⟩
    · have := hconsec (z j) (w j) ((Finset.mem_filter.mp hz).2 j) ((Finset.mem_filter.mp hw).2 j) hlt hn; omega
    · have := hconsec (w j) (z j) ((Finset.mem_filter.mp hw).2 j) ((Finset.mem_filter.mp hz).2 j) hlt hn; omega
  · rw [heq j hj]; simp

/-- Every mesh vertex has at most `2 * d` neighbours in `surfaceMesh d r₀ T`. -/
lemma meshAdj_nbrs_card_le {d r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀)
    {z : Site d} [DecidablePred (meshAdj (r₀ := r₀) (T := T) z)] :
    ((surfaceMesh d r₀ T).filter fun w => meshAdj (r₀ := r₀) (T := T) z w).card ≤ 2 * d := by
  classical
  let l := mesh1D r₀ T
  let nbrsAt (i : Fin d) : Finset (Site d) :=
    (surfaceMesh d r₀ T).filter fun w =>
      (∀ j : Fin d, j ≠ i → z j = w j) ∧ (z i ≠ w i) ∧
      ((z i < w i ∧ ∀ c ∈ l, ¬ (z i < c ∧ c < w i)) ∨
       (w i < z i ∧ ∀ c ∈ l, ¬ (w i < c ∧ c < z i)))
  have hsub : ((surfaceMesh d r₀ T).filter fun w => meshAdj (r₀ := r₀) (T := T) z w) ⊆
      (Finset.univ : Finset (Fin d)).biUnion nbrsAt := fun w hw => by
    rcases (Finset.mem_filter.mp hw).2 with ⟨_, hwm, i, heq, hne, hbet⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hwm, heq, hne, hbet⟩⟩
  have hcard_i : ∀ i : Fin d, (nbrsAt i).card ≤ 2 := fun i => by
    have hpw := List.pairwise_iff_getElem.mp (mesh1D_pairwise_ge hT hr)
    have huniq_hi : ∀ w₁, w₁ ∈ nbrsAt i → ∀ w₂, w₂ ∈ nbrsAt i → z i < w₁ i → z i < w₂ i → w₁ = w₂ := by
      intro w₁ h1 w₂ h2 hlt1 hlt2
      have hf1 := Finset.mem_filter.mp h1; have hf2 := Finset.mem_filter.mp h2
      have hm1 : w₁ i ∈ l := (Finset.mem_filter.mp hf1.1).2 i
      have hm2 : w₂ i ∈ l := (Finset.mem_filter.mp hf2.1).2 i
      have hno1 : ∀ c ∈ l, ¬ (z i < c ∧ c < w₁ i) :=
        hf1.2.2.2.elim And.right (fun h => absurd hlt1 (not_lt.mpr h.1.le))
      have hno2 : ∀ c ∈ l, ¬ (z i < c ∧ c < w₂ i) :=
        hf2.2.2.2.elim And.right (fun h => absurd hlt2 (not_lt.mpr h.1.le))
      have heqi : w₁ i = w₂ i := by
        rcases lt_trichotomy (w₁ i) (w₂ i) with h | h | h
        · exact (hno2 (w₁ i) hm1 ⟨hlt1, h⟩).elim
        · exact h
        · exact (hno1 (w₂ i) hm2 ⟨hlt2, h⟩).elim
      funext j; by_cases hj : j = i
      · rwa [hj]
      · exact (hf1.2.1 j hj).symm.trans (hf2.2.1 j hj)
    have huniq_lo : ∀ w₁, w₁ ∈ nbrsAt i → ∀ w₂, w₂ ∈ nbrsAt i → w₁ i < z i → w₂ i < z i → w₁ = w₂ := by
      intro w₁ h1 w₂ h2 hlt1 hlt2
      have hf1 := Finset.mem_filter.mp h1; have hf2 := Finset.mem_filter.mp h2
      have hm1 : w₁ i ∈ l := (Finset.mem_filter.mp hf1.1).2 i
      have hm2 : w₂ i ∈ l := (Finset.mem_filter.mp hf2.1).2 i
      have hno1 : ∀ c ∈ l, ¬ (w₁ i < c ∧ c < z i) :=
        hf1.2.2.2.elim (fun h => absurd hlt1 (not_lt.mpr h.1.le)) And.right
      have hno2 : ∀ c ∈ l, ¬ (w₂ i < c ∧ c < z i) :=
        hf2.2.2.2.elim (fun h => absurd hlt2 (not_lt.mpr h.1.le)) And.right
      have heqi : w₁ i = w₂ i := by
        rcases lt_trichotomy (w₁ i) (w₂ i) with h | h | h
        · exact (hno1 (w₂ i) hm2 ⟨h, hlt2⟩).elim
        · exact h
        · exact (hno2 (w₁ i) hm1 ⟨h, hlt1⟩).elim
      funext j; by_cases hj : j = i
      · rwa [hj]
      · exact (hf1.2.1 j hj).symm.trans (hf2.2.1 j hj)
    let hi := (nbrsAt i).filter fun w => z i < w i
    let lo := (nbrsAt i).filter fun w => w i < z i
    have hsub_u : nbrsAt i ⊆ hi ∪ lo := fun w hw => by
      have hne := (Finset.mem_filter.mp hw).2.2.1
      rcases lt_or_gt_of_ne hne with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h⟩)
    have hhi_le : hi.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      huniq_hi a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hlo_le : lo.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      huniq_lo a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    exact (Finset.card_le_card hsub_u).trans ((Finset.card_union_le hi lo).trans (by omega))
  calc _ ≤ ∑ i : Fin d, (nbrsAt i).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun i _ => hcard_i i
    _ = 2 * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- Changing one coordinate `i` along `mesh1D r₀ T` while keeping a face coordinate `j₀ ≠ i`
fixed connects two points in `surfaceMesh d r₀ T` via `meshAdj`. -/
private lemma surfaceMesh_walk_coord {d r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀)
    {z : Site d} (hz : z ∈ surfaceMesh d r₀ T) (i j₀ : Fin d) (hij : i ≠ j₀)
    (hface : z j₀ = (r₀ : ℤ) ∨ z j₀ = -(r₀ : ℤ)) {target : ℤ} (htarget : target ∈ mesh1D r₀ T) :
    Relation.EqvGen (meshAdj (r₀ := r₀) (T := T)) z (Function.update z i target) := by
  let l := mesh1D r₀ T
  have hTz : (1 : ℤ) ≤ (T : ℤ) := by exact_mod_cast hT
  have hpw := List.pairwise_iff_getElem.mp (mesh1D_pairwise_ge hT hr)
  have hstep : ∀ p : ℕ, (hp : p + 1 < l.length) →
      Relation.EqvGen (meshAdj (r₀ := r₀) (T := T))
        (Function.update z i l[p]) (Function.update z i l[p + 1]) := fun p hp => by
    have hlt : l[p] < l[p + 1] := by
      have hp' : (T : ℤ) ≤ l[p + 1] - l[p] := hpw p (p + 1) (Nat.lt_of_succ_lt hp) hp (Nat.lt_succ_self p)
      linarith [hTz, hp']
    have hmem_fn : ∀ idx : ℕ, (hidx : idx < l.length) → Function.update z i l[idx] ∈ surfaceMesh d r₀ T :=
      fun idx hidx => Finset.mem_filter.mpr ⟨mem_innerBoundary_Box_iff.mpr
        ⟨mem_Box_iff.mpr fun j => by
            by_cases hj : j = i
            · rw [hj, Function.update_self]; exact mesh1D_mem_Icc hT hr (List.getElem_mem _)
            · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hz).1).1 j,
         ⟨j₀, by rw [Function.update_of_ne hij.symm]; exact hface⟩⟩,
        fun j => by
          by_cases hj : j = i
          · rw [hj, Function.update_self]; exact List.getElem_mem _
          · rw [Function.update_of_ne hj]; exact (Finset.mem_filter.mp hz).2 j⟩
    refine Relation.EqvGen.rel _ _ ⟨hmem_fn p (by omega), hmem_fn (p + 1) hp, i,
      fun j hj => by simp [hj], by simp [hlt.ne], Or.inl ⟨by simp [hlt], fun c hc ⟨h1, h2⟩ => ?_⟩⟩
    simp only [Function.update_self] at h1 h2
    obtain ⟨m, hm, hlm⟩ := List.mem_iff_getElem.mp hc
    rw [← hlm] at h1 h2
    have hpm : p < m := by
      rcases lt_trichotomy p m with h | rfl | h
      · exact h
      · exact absurd h1 (lt_irrefl _)
      · have hp' : (T : ℤ) ≤ l[p] - l[m] := hpw m p hm (Nat.lt_of_succ_lt hp) h; linarith [hTz, hp', h1]
    have hmp : m < p + 1 := by
      rcases lt_trichotomy m (p + 1) with h | rfl | h
      · exact h
      · exact absurd h2 (lt_irrefl _)
      · have hp' : (T : ℤ) ≤ l[m] - l[p + 1] := hpw (p + 1) m hp hm h; linarith [hTz, hp', h2]
    omega
  have hwalk : ∀ p q : ℕ, (hp : p < l.length) → (hq : q < l.length) → p ≤ q →
      Relation.EqvGen (meshAdj (r₀ := r₀) (T := T))
        (Function.update z i l[p]) (Function.update z i l[q]) := fun p q hp hq hpq => by
    induction q with
    | zero =>
      have : p = 0 := by omega
      subst p; exact Relation.EqvGen.refl _
    | succ q ih =>
      by_cases hEq : p = q + 1
      · subst hEq; exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.trans _ _ _ (ih (by omega) (by omega)) (hstep q hq)
  obtain ⟨p, hp, hlp⟩ := List.mem_iff_getElem.mp ((Finset.mem_filter.mp hz).2 i)
  obtain ⟨q, hq, hlq⟩ := List.mem_iff_getElem.mp htarget
  have hzp : Function.update z i l[p] = z := by rw [hlp, Function.update_eq_self]
  rcases le_total p q with h | h
  · have hres := hwalk p q hp hq h
    rw [hzp, hlq] at hres; exact hres
  · have hres := Relation.EqvGen.symm _ _ (hwalk q p hq hp h)
    rw [hzp, hlq] at hres; exact hres

/-- Any two vertices on the same face of `surfaceMesh d r₀ T` are connected via `meshAdj`. -/
private lemma surfaceMesh_conn_same_face {d r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀)
    {z w : Site d} (hz : z ∈ surfaceMesh d r₀ T) (hw : w ∈ surfaceMesh d r₀ T)
    (j₀ : Fin d) (hface : z j₀ = w j₀) (hbd : z j₀ = (r₀ : ℤ) ∨ z j₀ = -(r₀ : ℤ)) :
    Relation.EqvGen (meshAdj (r₀ := r₀) (T := T)) z w := by
  have haux : ∀ (s : Finset (Fin d)), j₀ ∉ s →
      ∀ u : Site d, u ∈ surfaceMesh d r₀ T → u j₀ = z j₀ →
        (∀ j, j ∉ s → u j = w j) →
        Relation.EqvGen (meshAdj (r₀ := r₀) (T := T)) u w := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro _ u _ _ hagree
      have : u = w := funext fun j => hagree j (Finset.notMem_empty j)
      rw [this]; exact Relation.EqvGen.refl _
    | @insert i s hi ih =>
      intro hj₀ u hu huf hagree
      have hij : i ≠ j₀ := fun h => hj₀ (h ▸ Finset.mem_insert_self i s)
      have hstep := surfaceMesh_walk_coord hT hr hu i j₀ hij (huf.symm ▸ hbd)
        ((Finset.mem_filter.mp hw).2 i)
      have hu' : Function.update u i (w i) ∈ surfaceMesh d r₀ T :=
        Finset.mem_filter.mpr ⟨mem_innerBoundary_Box_iff.mpr
          ⟨mem_Box_iff.mpr fun j => by
              by_cases hj : j = i
              · rw [hj, Function.update_self]; exact mem_Box_iff.mp (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hw).1).1 i
              · rw [Function.update_of_ne hj]; exact mem_Box_iff.mp (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hu).1).1 j,
           ⟨j₀, by rw [Function.update_of_ne hij.symm, huf]; exact hbd⟩⟩,
          fun j => by
            by_cases hj : j = i
            · rw [hj, Function.update_self]; exact (Finset.mem_filter.mp hw).2 i
            · rw [Function.update_of_ne hj]; exact (Finset.mem_filter.mp hu).2 j⟩
      have hrest := ih (fun h => hj₀ (Finset.mem_insert_of_mem h)) (Function.update u i (w i)) hu'
        (by rw [Function.update_of_ne hij.symm, huf])
        (fun j hj => by
          by_cases hji : j = i
          · rw [hji, Function.update_self]
          · rw [Function.update_of_ne hji]; exact hagree j (by simp [Finset.mem_insert, hji, hj]))
      exact Relation.EqvGen.trans _ _ _ hstep hrest
  exact haux (Finset.univ.erase j₀) (Finset.notMem_erase j₀ Finset.univ) z hz rfl
    (fun j hj => by simp [Finset.mem_erase] at hj; rw [hj, hface])

/-- **Connectivity of the surface mesh (`d ≥ 3`)**: any two vertices of `surfaceMesh d r₀ T`
are connected by a path of `meshAdj` steps. -/
theorem surfaceMesh_connected {d r₀ T : ℕ} (hd : 3 ≤ d) (hT : 1 ≤ T) (hr : T ≤ r₀)
    {z w : Site d} (hz : z ∈ surfaceMesh d r₀ T) (hw : w ∈ surfaceMesh d r₀ T) :
    Relation.EqvGen (meshAdj (r₀ := r₀) (T := T)) z w := by
  obtain ⟨j₀, hj₀⟩ := (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hz).1).2
  obtain ⟨j₁, hj₁⟩ := (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hw).1).2
  have hend := mesh1D_endpoints hT hr
  by_cases heq_j : j₀ = j₁
  · subst heq_j
    by_cases heq_v : z j₀ = w j₀
    · exact surfaceMesh_conn_same_face hT hr hz hw j₀ heq_v hj₀
    · -- Opposite faces: pivot through a third axis `j₂ ≠ j₀` at value `r₀`.
      let j₂ : Fin d := if j₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have h20 : j₂ ≠ j₀ := fun h => by
        dsimp only [j₂] at h; split_ifs at h with h0 <;> have := congrArg Fin.val h <;> simp_all
      let p1 : Site d := Function.update z j₂ (r₀ : ℤ)
      let p2 : Site d := Function.update p1 j₀ (w j₀)
      have hp1_mem : p1 ∈ surfaceMesh d r₀ T := Finset.mem_filter.mpr ⟨mem_innerBoundary_Box_iff.mpr
        ⟨mem_Box_iff.mpr fun j => by
            dsimp only [p1]; by_cases h : j = j₂
            · rw [h, Function.update_self]; constructor <;> omega
            · rw [Function.update_of_ne h]; exact mem_Box_iff.mp (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hz).1).1 j,
         ⟨j₀, by dsimp only [p1]; rw [Function.update_of_ne h20.symm]; exact hj₀⟩⟩,
        fun j => by
          dsimp only [p1]; by_cases h : j = j₂
          · rw [h, Function.update_self]; exact hend.2
          · rw [Function.update_of_ne h]; exact (Finset.mem_filter.mp hz).2 j⟩
      have hp2_mem : p2 ∈ surfaceMesh d r₀ T := Finset.mem_filter.mpr ⟨mem_innerBoundary_Box_iff.mpr
        ⟨mem_Box_iff.mpr fun j => by
            dsimp only [p2]; by_cases h : j = j₀
            · rw [h, Function.update_self]; exact mem_Box_iff.mp (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hw).1).1 j₀
            · rw [Function.update_of_ne h]; exact mem_Box_iff.mp (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hp1_mem).1).1 j,
         ⟨j₂, by dsimp only [p2, p1]; rw [Function.update_of_ne h20, Function.update_self]; exact Or.inl rfl⟩⟩,
        fun j => by
          dsimp only [p2]; by_cases h : j = j₀
          · rw [h, Function.update_self]; exact (Finset.mem_filter.mp hw).2 j₀
          · rw [Function.update_of_ne h]; exact (Finset.mem_filter.mp hp1_mem).2 j⟩
      have h1 := surfaceMesh_walk_coord hT hr hz j₂ j₀ h20 hj₀ hend.2
      have h2 := surfaceMesh_walk_coord hT hr hp1_mem j₀ j₂ h20.symm (Or.inl (by dsimp only [p1]; simp))
        ((Finset.mem_filter.mp hw).2 j₀)
      have h3 := surfaceMesh_conn_same_face hT hr hp2_mem hw j₀ (by dsimp only [p2]; simp)
        (by dsimp only [p2]; simp; exact hj₁)
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 h2) h3
  · -- Adjacent faces: pivot to the edge where `j₁` equals `w j₁`.
    let p1 : Site d := Function.update z j₁ (w j₁)
    have hp1_mem : p1 ∈ surfaceMesh d r₀ T := Finset.mem_filter.mpr ⟨mem_innerBoundary_Box_iff.mpr
      ⟨mem_Box_iff.mpr fun j => by
          dsimp only [p1]; by_cases h : j = j₁
          · rw [h, Function.update_self]; exact mem_Box_iff.mp (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hw).1).1 j₁
          · rw [Function.update_of_ne h]; exact mem_Box_iff.mp (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hz).1).1 j,
       ⟨j₀, by dsimp only [p1]; rw [Function.update_of_ne heq_j]; exact hj₀⟩⟩,
      fun j => by
        dsimp only [p1]; by_cases h : j = j₁
        · rw [h, Function.update_self]; exact (Finset.mem_filter.mp hw).2 j₁
        · rw [Function.update_of_ne h]; exact (Finset.mem_filter.mp hz).2 j⟩
    have h1 := surfaceMesh_walk_coord hT hr hz j₁ j₀ (Ne.symm heq_j) hj₀ ((Finset.mem_filter.mp hw).2 j₁)
    have h2 := surfaceMesh_conn_same_face hT hr hp1_mem hw j₁ (by dsimp only [p1]; simp)
      (by dsimp only [p1]; simp; exact hj₁)
    exact Relation.EqvGen.trans _ _ _ h1 h2

/-- **Bounded overlap within one radius**: any site `x : Site d` belongs to at most
`2 * d * 401 ^ (d - 1)` boxes `z + B_{200T}` with `z ∈ surfaceMesh d r₀ T`. -/
lemma surfaceMesh_overlap_single {d r₀ T : ℕ} (hT : 1 ≤ T) (hr : T ≤ r₀) (x : Site d) :
    ((surfaceMesh d r₀ T).filter fun z => x ∈ translateRegion z (Box d (200 * T))).card ≤
    2 * d * 401 ^ (d - 1) := by
  classical
  let near (j : Fin d) : Finset ℤ := (mesh1D r₀ T).toFinset.filter fun c => (x j - c).natAbs ≤ 200 * T
  have hnear_le : ∀ j : Fin d, (near j).card ≤ 401 := fun j => mesh1D_card_near_le hT hr (x j)
  let face (j₀ : Fin d) (val : ℤ) : Finset (Site d) :=
    ((surfaceMesh d r₀ T).filter fun z => x ∈ translateRegion z (Box d (200 * T))).filter
      fun z => z j₀ = val
  have hsub : ((surfaceMesh d r₀ T).filter fun z => x ∈ translateRegion z (Box d (200 * T))) ⊆
      (Finset.univ : Finset (Fin d)).biUnion fun j₀ => face j₀ (r₀ : ℤ) ∪ face j₀ (-(r₀ : ℤ)) := by
    intro z hz
    have hbd := (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1).2
    rcases hbd with ⟨j₀, hj₀ | hj₀⟩
    · exact Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hj₀⟩)⟩
    · exact Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hj₀⟩)⟩
  have hface_le : ∀ (j₀ : Fin d) (val : ℤ), (face j₀ val).card ≤ 401 ^ (d - 1) := fun j₀ val => by
    let φ (z : Site d) : {j : Fin d // j ≠ j₀} → ℤ := fun j => z j.1
    have hinj : Set.InjOn φ ↑(face j₀ val) := fun a ha b hb h => by
      funext j; by_cases hj : j = j₀
      · rw [hj, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
      · exact congrFun h ⟨j, hj⟩
    let target := ((Finset.univ : Finset {j : Fin d // j ≠ j₀}).pi fun j => near j.1).image
      fun g j => g j (Finset.mem_univ j)
    have ht_le : target.card ≤ 401 ^ (d - 1) := by
      calc target.card
          ≤ ((Finset.univ : Finset {j : Fin d // j ≠ j₀}).pi fun j => near j.1).card := Finset.card_image_le
        _ = ∏ j : {j : Fin d // j ≠ j₀}, (near j.1).card := Finset.card_pi _ _
        _ ≤ ∏ _j : {j : Fin d // j ≠ j₀}, 401 := Finset.prod_le_prod' fun j _ => hnear_le j.1
        _ = 401 ^ (Fintype.card {j : Fin d // j ≠ j₀}) := by rw [Finset.prod_const, Finset.card_univ]
        _ = 401 ^ (d - 1) := by
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hmap : (face j₀ val).image φ ⊆ target := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      have hz1 := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
      exact Finset.mem_image.mpr ⟨fun j _ => z j.1, Finset.mem_pi.mpr fun j _ =>
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((Finset.mem_filter.mp hz1.1).2 j.1), by
          have hm := mem_Box_iff.mp (mem_translateRegion_iff.mp hz1.2) j.1
          simp only [Pi.sub_apply] at hm; omega⟩, rfl⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hmap).trans ht_le
  calc _ ≤ ∑ j₀ : Fin d, (face j₀ (r₀ : ℤ) ∪ face j₀ (-(r₀ : ℤ))).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _j₀ : Fin d, (2 * 401 ^ (d - 1)) := Finset.sum_le_sum fun j₀ _ =>
        (Finset.card_union_le _ _).trans (by have := hface_le j₀ r₀; have := hface_le j₀ (-r₀); omega)
    _ = 2 * d * 401 ^ (d - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- **Disjointness across radii spaced by `1000 * T`**: if `radii` has pairwise spacing `≥ 1000 * T`,
then every site `x` lies in at most `2 * d * 401 ^ (d - 1)` boxes `H_z = z + B_{200T}` over ALL
radii `r₀ ∈ radii` and ALL `z ∈ surfaceMesh d r₀ T`. -/
lemma surfaceMesh_overlap_radii {d T : ℕ} (hT : 1 ≤ T) (radii : Finset ℕ)
    (hr_ge : ∀ r₀ ∈ radii, T ≤ r₀)
    (hr_sep : ∀ r₁ ∈ radii, ∀ r₂ ∈ radii, r₁ ≠ r₂ → 1000 * T ≤ (r₁ : ℤ) - (r₂ : ℤ) ∨ 1000 * T ≤ (r₂ : ℤ) - (r₁ : ℤ))
    (x : Site d) :
    (∑ r₀ ∈ radii, ((surfaceMesh d r₀ T).filter fun z => x ∈ translateRegion z (Box d (200 * T))).card) ≤
    2 * d * 401 ^ (d - 1) := by
  by_cases hex : ∃ r₀ ∈ radii, ((surfaceMesh d r₀ T).filter fun z => x ∈ translateRegion z (Box d (200 * T))).Nonempty
  · obtain ⟨r₀, hr₀, z₀, hz₀⟩ := hex
    have hother : ∀ r₁ ∈ radii, r₁ ≠ r₀ →
        ((surfaceMesh d r₁ T).filter fun z => x ∈ translateRegion z (Box d (200 * T))).card = 0 := by
      intro r₁ hr₁ hne
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z₁ hz₁
      have hhi : ∀ {r : ℕ} {z : Site d}, z ∈ surfaceMesh d r T →
          x ∈ translateRegion z (Box d (200 * T)) →
          ∀ j : Fin d, (x j).natAbs ≤ r + 200 * T := by
        intro r z hzm hxz j
        have hzB := mem_Box_iff.mp (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hzm).1).1 j
        have hb := mem_Box_iff.mp (mem_translateRegion_iff.mp hxz) j
        simp only [Pi.sub_apply] at hb; omega
      have hpos : 0 < d := by
        obtain ⟨j, _⟩ := (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz₀).1).1).2
        exact j.pos
      have hlo0 : (r₀ : ℤ) - 200 * (T : ℤ) ≤
          ((Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ fun j : Fin d => (x j).natAbs : ℕ) : ℤ) := by
        obtain ⟨j, hj | hj⟩ := (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz₀).1).1).2
        · have hb := mem_Box_iff.mp (mem_translateRegion_iff.mp (Finset.mem_filter.mp hz₀).2) j
          simp only [Pi.sub_apply] at hb
          have hle := Finset.le_sup' (fun k : Fin d => (x k).natAbs) (Finset.mem_univ j); omega
        · have hb := mem_Box_iff.mp (mem_translateRegion_iff.mp (Finset.mem_filter.mp hz₀).2) j
          simp only [Pi.sub_apply] at hb
          have hle := Finset.le_sup' (fun k : Fin d => (x k).natAbs) (Finset.mem_univ j); omega
      have hlo1 : (r₁ : ℤ) - 200 * (T : ℤ) ≤
          ((Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ fun j : Fin d => (x j).natAbs : ℕ) : ℤ) := by
        obtain ⟨j, hj | hj⟩ := (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).1).2
        · have hb := mem_Box_iff.mp (mem_translateRegion_iff.mp (Finset.mem_filter.mp hz₁).2) j
          simp only [Pi.sub_apply] at hb
          have hle := Finset.le_sup' (fun k : Fin d => (x k).natAbs) (Finset.mem_univ j); omega
        · have hb := mem_Box_iff.mp (mem_translateRegion_iff.mp (Finset.mem_filter.mp hz₁).2) j
          simp only [Pi.sub_apply] at hb
          have hle := Finset.le_sup' (fun k : Fin d => (x k).natAbs) (Finset.mem_univ j); omega
      have hhi0 : (Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ fun j : Fin d => (x j).natAbs) ≤ r₀ + 200 * T :=
        Finset.sup'_le _ _ fun j _ => hhi (Finset.mem_filter.mp hz₀).1 (Finset.mem_filter.mp hz₀).2 j
      have hhi1 : (Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ fun j : Fin d => (x j).natAbs) ≤ r₁ + 200 * T :=
        Finset.sup'_le _ _ fun j _ => hhi (Finset.mem_filter.mp hz₁).1 (Finset.mem_filter.mp hz₁).2 j
      rcases hr_sep r₁ hr₁ r₀ hr₀ hne with h | h <;> omega
    rw [Finset.sum_eq_single r₀ hother (fun h => (h hr₀).elim)]
    exact surfaceMesh_overlap_single hT (hr_ge r₀ hr₀) x
  · push Not at hex
    have : (∑ r₀ ∈ radii, ((surfaceMesh d r₀ T).filter fun z => x ∈ translateRegion z (Box d (200 * T))).card) = 0 :=
      Finset.sum_eq_zero fun r₀ hr₀ => Finset.card_eq_zero.mpr (hex r₀ hr₀)
    omega

/-! ### 3. Path-sphere hitting & deterministic propagation on the surface mesh -/

/-- Adjacent sites on the lattice differ by at most `1` in every coordinate. -/
private lemma stepPos_coord_diff {d : ℕ} (x : Site d) (i j : Fin d) :
    (stepPos x i j - x j).natAbs ≤ 1 := by
  dsimp only [stepPos]; by_cases h : j = i <;> simp [h]

/-- A finite lattice walk `l : List (Site d)` with `L^∞` step size `≤ 1` starting inside `B_r`
and ending outside `B_r` contains a vertex in `∂B_r` (and a prefix strictly avoiding `B_r` after
leaving it, etc.). Specifically, if `head ∈ B_r` and `last ∉ B_r`, there is an index `k` with
`l[k] ∈ ∂B_r` and every `l[j]` with `j > k` outside `B_r`. -/
lemma walk_last_in_Box {d r : ℕ} (l : List (Site d))
    (hstep : l.IsChain (fun u v => ∀ j : Fin d, (v j - u j).natAbs ≤ 1))
    (hne : l ≠ [])
    (hstart : l.head hne ∈ Box d r)
    (hend : l.getLast hne ∉ Box d r) :
    ∃ (k : ℕ) (hk : k < l.length),
      l[k] ∈ innerBoundary (Box d r) ∧
      (∀ i : ℕ, (hi : i < l.length) → k < i → l[i] ∉ Box d r) := by
  classical
  let S := (Finset.range l.length).filter fun k =>
    ∃ hk : k < l.length, l[k] ∈ Box d r
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (List.length_pos_of_ne_nil hne),
     List.length_pos_of_ne_nil hne, by rwa [← List.head_eq_getElem_zero hne]⟩⟩
  let k := S.max' hS_ne
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
  obtain ⟨hk, hkin⟩ := hk_mem.2
  have hafter : ∀ i : ℕ, (hi : i < l.length) → k < i → l[i] ∉ Box d r := fun i hi hki hbi => by
    have hle := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hbi⟩)
    omega
  have hk_lt : k + 1 < l.length := by
    by_contra hge
    have heq : k = l.length - 1 := by omega
    have hlast : l[k] = l.getLast hne := by
      rw [List.getLast_eq_getElem]; congr 1
    exact hend (hlast ▸ hkin)
  have hnext_out : l[k + 1] ∉ Box d r := hafter (k + 1) hk_lt (by omega)
  have hst := (List.isChain_iff_getElem.mp hstep) k hk_lt
  have hbd : l[k] ∈ innerBoundary (Box d r) := by
    have ⟨j, hj⟩ : ∃ j : Fin d, ¬ (-(r : ℤ) ≤ l[k + 1] j ∧ l[k + 1] j ≤ (r : ℤ)) := by
      by_contra hall; push Not at hall; exact hnext_out (mem_Box_iff.mpr hall)
    have hkj := mem_Box_iff.mp hkin j
    have hd := hst j
    exact mem_innerBoundary_Box_iff.mpr ⟨hkin, j, by
      have hkj1 : -(r : ℤ) ≤ l[k] j := hkj.1
      have hkj2 : l[k] j ≤ (r : ℤ) := hkj.2
      have hdj : -1 ≤ l[k + 1] j - l[k] j ∧ l[k + 1] j - l[k] j ≤ 1 := by
        have := hst j; constructor <;> omega
      by_cases h1 : (r : ℤ) < l[k + 1] j
      · exact Or.inl (by linarith [hkj2, hdj.2, h1])
      · have h2 : l[k + 1] j < -(r : ℤ) := by
          by_contra hc; exact hj ⟨by linarith, by linarith⟩
        exact Or.inr (by linarith [hkj1, hdj.1, h2])⟩
  exact ⟨k, hk, hbd, hafter⟩

/-- Symmetric version: a walk starting outside `B_r` and ending inside `B_r` has a FIRST index
landing in `∂B_r`, with every earlier vertex outside `B_r`. -/
lemma walk_first_in_Box {d r : ℕ} (l : List (Site d))
    (hstep : l.IsChain (fun u v => ∀ j : Fin d, (v j - u j).natAbs ≤ 1))
    (hne : l ≠ [])
    (hstart : l.head hne ∉ Box d r)
    (hend : l.getLast hne ∈ Box d r) :
    ∃ (k : ℕ) (hk : k < l.length),
      l[k] ∈ innerBoundary (Box d r) ∧
      (∀ i : ℕ, (hi : i < l.length) → i < k → l[i] ∉ Box d r) := by
  have hrev_step : l.reverse.IsChain (fun u v => ∀ j : Fin d, (v j - u j).natAbs ≤ 1) := by
    rw [List.isChain_reverse]
    exact hstep.imp fun u v h j => by have := h j; omega
  have hrev_ne : l.reverse ≠ [] := by simpa using hne
  obtain ⟨k', hk', hbd, hafter⟩ := walk_last_in_Box l.reverse hrev_step hrev_ne
    (by simpa [List.head_reverse] using hend)
    (by simpa [List.getLast_reverse] using hstart)
  have hlen : l.reverse.length = l.length := List.length_reverse
  let k := l.length - 1 - k'
  have hk : k < l.length := by omega
  refine ⟨k, hk, ?_, fun i hi hik => ?_⟩
  · have : l.reverse[k'] = l[k] := by
      rw [List.getElem_reverse]
    rwa [← this]
  · have hi' : l.length - 1 - i < l.reverse.length := by omega
    have hgt : k' < l.length - 1 - i := by omega
    have h := hafter (l.length - 1 - i) hi' hgt
    have heq : l.reverse[l.length - 1 - i]'hi' = l[i]'hi := by
      rw [List.getElem_reverse]
      have hidx : l.length - 1 - (l.length - 1 - i) = i := by omega
      simp only [hidx]
    rwa [← heq]

/-- Extract an explicit vertex walk witnessing `connRel freePartition ω u v` in any `regionGraph Λ`
(or any subgraph of `regionGraph Λ`). -/
lemma exists_walk_of_connRel_ann {d a₀ a₁ : ℕ}
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁})
    (u v : {x : Site d // x ∈ Box d a₁})
    (h : (annGraph d a₀ a₁).connRel freePartition ω u v) :
    ∃ l : List (Site d),
      ∃ hne : l ≠ [],
        l.head hne = u.1 ∧ l.getLast hne = v.1 ∧
        (∀ x ∈ l, x ∈ Box d a₁) ∧
        l.IsChain (fun a b => ∃ e : {e : LatticeEdge d // e ∈ annEdges d a₀ a₁},
          ω e = true ∧ ((e.1.1 = a ∧ stepPos e.1.1 e.1.2 = b) ∨ (e.1.1 = b ∧ stepPos e.1.1 e.1.2 = a))) := by
  induction h with
  | rel a b hab =>
    rcases hab with rfl | ⟨e, he, hend⟩
    · exact ⟨[a.1], by simp, rfl, rfl, fun x hx => by simp at hx; rw [hx]; exact a.2, List.isChain_singleton _⟩
    · refine ⟨[a.1, b.1], by simp, rfl, rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact a.2
        · exact b.2,
        List.IsChain.cons_cons ⟨e, he, ?_⟩ (List.isChain_singleton _)⟩
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  | refl a =>
    exact ⟨[a.1], by simp, rfl, rfl, fun x hx => by simp at hx; rw [hx]; exact a.2, List.isChain_singleton _⟩
  | symm a b _ ih =>
    obtain ⟨l, hne, hh, hl, hmem, hch⟩ := ih
    refine ⟨l.reverse, by simpa using hne, by simpa [List.head_reverse] using hl,
      by simpa [List.getLast_reverse] using hh, fun x hx => hmem x (List.mem_reverse.mp hx), ?_⟩
    rw [List.isChain_reverse]
    exact hch.imp fun x y ⟨e, he, hend⟩ => ⟨e, he, hend.symm⟩
  | trans a b c _ _ i1 i2 =>
    obtain ⟨l1, hne1, hh1, hl1, hm1, hc1⟩ := i1
    obtain ⟨l2, hne2, hh2, hl2, hm2, hc2⟩ := i2
    cases l2 with
    | nil => exact (hne2 rfl).elim
    | cons x t =>
      simp only [List.head_cons] at hh2; subst hh2
      refine ⟨l1 ++ t, List.append_ne_nil_of_left_ne_nil hne1 t,
        by rw [List.head_append_of_ne_nil hne1]; exact hh1, ?_,
        fun y hy => by
          rcases List.mem_append.mp hy with h1 | h2
          · exact hm1 y h1
          · exact hm2 y (List.mem_cons_of_mem _ h2),
        ?_⟩
      · cases t with
        | nil => simp only [List.append_nil] at hl2 ⊢; exact hl1.trans hl2
        | cons y t' =>
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simpa using hl2
      · cases t with
        | nil => simpa using hc1
        | cons y t' =>
          refine List.IsChain.append hc1 (by exact List.IsChain.tail hc2) fun u hu v hv => ?_
          simp only [List.getLast?_eq_some_getLast hne1, Option.mem_def, Option.some.injEq] at hu
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
          subst hu; subst hv
          rw [hl1]
          exact (List.isChain_cons_cons.mp hc2).1

/-- Every crossing of `[a₀, a₁]` intersects every intermediate sphere `∂B_{r₀}` (`a₀ ≤ r₀ ≤ a₁`). -/
lemma crossing_meets_sphere {d a₀ r₀ a₁ : ℕ} (h0 : a₀ ≤ r₀) (h1 : r₀ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁})
    {u v : {x : Site d // x ∈ Box d a₁}}
    (hu : u.1 ∈ innerBoundary (Box d a₀))
    (hv : v.1 ∈ innerBoundary (Box d a₁))
    (hcr : (annGraph d a₀ a₁).connRel freePartition ω u v) :
    ∃ w : {x : Site d // x ∈ Box d a₁},
      w.1 ∈ innerBoundary (Box d r₀) ∧ (annGraph d a₀ a₁).connRel freePartition ω u w := by
  by_cases heq : r₀ = a₁
  · subst heq; exact ⟨v, hv, hcr⟩
  obtain ⟨l, hne, hh, hl, hmem, hch⟩ := exists_walk_of_connRel_ann ω u v hcr
  have hstep : l.IsChain (fun a b => ∀ j : Fin d, (b j - a j).natAbs ≤ 1) :=
    hch.imp fun a b ⟨e, _, hend⟩ j => by
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact stepPos_coord_diff _ _ _
      · have := stepPos_coord_diff e.1.1 e.1.2 j; omega
  have hstart : l.head hne ∈ Box d r₀ := by
    rw [hh]; exact Box_subset_Box_lat h0 (mem_innerBoundary_Box_iff.mp hu).1
  have hend : l.getLast hne ∉ Box d r₀ := by
    rw [hl]; intro hin
    obtain ⟨j, hj | hj⟩ := (mem_innerBoundary_Box_iff.mp hv).2 <;>
      have := mem_Box_iff.mp hin j <;> omega
  obtain ⟨k, hk, hbd, _⟩ := walk_last_in_Box l hstep hne hstart hend
  refine ⟨⟨l[k], hmem _ (List.getElem_mem _)⟩, hbd, ?_⟩
  have hwalk_conn : ∀ m : ℕ, (hm : m < l.length) →
      (annGraph d a₀ a₁).connRel freePartition ω u ⟨l[m], hmem _ (List.getElem_mem _)⟩ := fun m hm => by
    induction m with
    | zero =>
      have h0 : l[0] = u.1 := by rw [← List.head_eq_getElem_zero hne, hh]
      have : (⟨l[0], hmem _ (List.getElem_mem _)⟩ : {x // x ∈ Box d a₁}) = u := Subtype.ext h0
      exact this ▸ Relation.EqvGen.refl u
    | succ m ih =>
      obtain ⟨e, he, hend'⟩ := (List.isChain_iff_getElem.mp hch) m hm
      refine Relation.EqvGen.trans _ _ _ (ih (by omega)) (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, ?_⟩))
      rcases hend' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl ⟨Subtype.ext h1', Subtype.ext h2'⟩
      · exact Or.inr ⟨Subtype.ext h1', Subtype.ext h2'⟩
  exact hwalk_conn k hk

/-- **Deterministic surface-mesh propagation bound (§5.2)**:
if `s` is a finite collection of disjoint subsets (the small classes, each either defective at
some mesh center `z` or holding a strict majority of the marked sites in every test cube of
every center whose core it touches), and every class touches at least one core of the connected
surface mesh `surfaceMesh d r₀ T`, then at most one small class is non-defective everywhere! -/
theorem surfaceMesh_at_most_one_good {d r₀ T : ℕ} (hd : 3 ≤ d) (hT : 1 ≤ T) (hr : T ≤ r₀)
    {α : Type*} [DecidableEq α] (classes : Finset α)
    (defective : Site d → α → Prop)
    (touchesCore : Site d → α → Prop)
    (majInCube : Site d → Site d → α → Prop)
    (hdisj_maj : ∀ (z c : Site d) (a b : α), a ∈ classes → b ∈ classes →
      majInCube z c a → majInCube z c b → a = b)
    (hgood_maj : ∀ z ∈ surfaceMesh d r₀ T, ∀ a ∈ classes,
      touchesCore z a → ¬ defective z a →
      ∀ c, (c = z ∨ meshAdj (r₀ := r₀) (T := T) z c) → majInCube z c a)
    (hmaj_touch : ∀ z ∈ surfaceMesh d r₀ T, ∀ c ∈ surfaceMesh d r₀ T,
      ∀ a ∈ classes, majInCube z c a → touchesCore c a)
    (htouch_some : ∀ a ∈ classes, ∃ z ∈ surfaceMesh d r₀ T, touchesCore z a) :
    ∀ a ∈ classes, ∀ b ∈ classes,
      (∀ z ∈ surfaceMesh d r₀ T, ¬ defective z a) →
      (∀ z ∈ surfaceMesh d r₀ T, ¬ defective z b) → a = b := by
  intro a ha b hb hga hgb
  obtain ⟨za, hza, hta⟩ := htouch_some a ha
  obtain ⟨zb, hzb, htb⟩ := htouch_some b hb
  have hconn := surfaceMesh_connected hd hT hr hza hzb
  have hprop_symm : ∀ x y : Site d, Relation.EqvGen (meshAdj (r₀ := r₀) (T := T)) x y →
      (touchesCore x a → touchesCore y a) ∧ (touchesCore y a → touchesCore x a) := by
    intro x y hc; induction hc with
    | rel u v huv =>
      exact ⟨fun hu => hmaj_touch u huv.1 v huv.2.1 a ha (hgood_maj u huv.1 a ha hu (hga u huv.1) v (Or.inr huv)),
        fun hv => hmaj_touch v huv.2.1 u huv.1 a ha (hgood_maj v huv.2.1 a ha hv (hga v huv.2.1) u (Or.inr (meshAdj_symm huv)))⟩
    | refl _ => exact ⟨id, id⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i1 i2 => exact ⟨i2.1 ∘ i1.1, i1.2 ∘ i2.2⟩
  have hta_at_b : touchesCore zb a := (hprop_symm za zb hconn).1 hta
  exact hdisj_maj zb zb a b ha hb
    (hgood_maj zb hzb a ha hta_at_b (hga zb hzb) zb (Or.inl rfl))
    (hgood_maj zb hzb b hb htb (hgb zb hzb) zb (Or.inl rfl))

/-- Clean corollary: `(M - 1)_+ ≤ m₀ / D + ∑_{z ∈ mesh} #{defective small classes at z}`. -/
theorem surfaceMesh_excess_bound {d r₀ T D m₀ M : ℕ} (hd : 3 ≤ d) (hT : 1 ≤ T) (hr : T ≤ r₀)
    (hD : 1 ≤ D) {α : Type*} [DecidableEq α]
    (smallClasses bigClasses : Finset α)
    (hM_le : M ≤ smallClasses.card + bigClasses.card)
    (hbig_wt : D * bigClasses.card ≤ m₀)
    (defective : Site d → α → Prop)
    (touchesCore : Site d → α → Prop)
    (majInCube : Site d → Site d → α → Prop)
    (hdisj_maj : ∀ (z c : Site d) (a b : α), a ∈ smallClasses → b ∈ smallClasses →
      majInCube z c a → majInCube z c b → a = b)
    (hgood_maj : ∀ z ∈ surfaceMesh d r₀ T, ∀ a ∈ smallClasses,
      touchesCore z a → ¬ defective z a →
      ∀ c, (c = z ∨ meshAdj (r₀ := r₀) (T := T) z c) → majInCube z c a)
    (hmaj_touch : ∀ z ∈ surfaceMesh d r₀ T, ∀ c ∈ surfaceMesh d r₀ T,
      ∀ a ∈ smallClasses, majInCube z c a → touchesCore c a)
    (htouch_some : ∀ a ∈ smallClasses, ∃ z ∈ surfaceMesh d r₀ T, touchesCore z a) :
    ((M - 1 : ℕ) : ℝ) ≤ (m₀ : ℝ) / (D : ℝ) +
      ∑ z ∈ surfaceMesh d r₀ T,
        ((smallClasses.filter fun a => @Decidable.decide (defective z a) (Classical.propDecidable _) = true).card : ℝ) := by
  classical
  let good := smallClasses.filter fun a => ∀ z ∈ surfaceMesh d r₀ T, ¬ defective z a
  let bad := smallClasses.filter fun a => ∃ z ∈ surfaceMesh d r₀ T, defective z a
  have hgood_le1 : good.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    surfaceMesh_at_most_one_good hd hT hr smallClasses defective touchesCore majInCube
      hdisj_maj hgood_maj hmaj_touch htouch_some a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hsplit : smallClasses.card ≤ good.card + bad.card := by
    have hsub : smallClasses ⊆ good ∪ bad := fun a ha => by
      by_cases h : ∀ z ∈ surfaceMesh d r₀ T, ¬ defective z a
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
      · push Not at h; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hbad_le : bad.card ≤ ∑ z ∈ surfaceMesh d r₀ T,
      (smallClasses.filter fun a => @Decidable.decide (defective z a) (Classical.propDecidable _) = true).card := by
    have hsub : bad ⊆ (surfaceMesh d r₀ T).biUnion fun z =>
        smallClasses.filter fun a => @Decidable.decide (defective z a) (Classical.propDecidable _) = true := by
      intro a ha; rcases (Finset.mem_filter.mp ha).2 with ⟨z, hz, hd'⟩
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, decide_eq_true hd'⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hnat : M - 1 ≤ bigClasses.card + bad.card := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hbig_r : (bigClasses.card : ℝ) ≤ (m₀ : ℝ) / (D : ℝ) :=
    (le_div_iff₀ hD_pos).mpr (by exact_mod_cast (by linarith : bigClasses.card * D ≤ m₀))
  have hbad_r : (bad.card : ℝ) ≤ ∑ z ∈ surfaceMesh d r₀ T,
      ((smallClasses.filter fun a => @Decidable.decide (defective z a) (Classical.propDecidable _) = true).card : ℝ) := by
    exact_mod_cast hbad_le
  have hnat_r : ((M - 1 : ℕ) : ℝ) ≤ (bigClasses.card : ℝ) + (bad.card : ℝ) := by exact_mod_cast hnat
  linarith

/-! ### 4. Side-third marks, `ChargeSetup` construction, and `\eqref{rec}` -/

/-- Check whether an edge of `annEdges d a₀ a₁` belongs to `annEdges d a₀ b₁`. -/
lemma mem_annEdges_left_of_end_in_Box {d a₀ b₁ a₁ : ℕ} {e : LatticeEdge d}
    (he : e ∈ annEdges d a₀ a₁) (h1 : e.1 ∈ Box d b₁) (h2 : stepPos e.1 e.2 ∈ Box d b₁) :
    e ∈ annEdges d a₀ b₁ :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩, h2⟩, (Finset.mem_sdiff.mp he).2⟩

/-- Check whether an edge of `annEdges d a₀ a₁` belongs to `annEdges d b₂ a₁`. -/
lemma mem_annEdges_right_of_not_in_Box {d a₀ b₂ a₁ : ℕ} {e : LatticeEdge d}
    (he : e ∈ annEdges d a₀ a₁) (h : e.1 ∉ Box d b₂ ∨ stepPos e.1 e.2 ∉ Box d b₂) :
    e ∈ annEdges d b₂ a₁ :=
  Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1, fun hb => by
    have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
    have h2 := (Finset.mem_filter.mp hb).2
    rcases h with hn | hn <;> exact hn (by assumption)⟩

/-- Helper: given a finite walk in `annEdges d a₀ a₁` with `head ∈ ∂B_{a₀}` and `last ∈ ∂B_{a₁}`,
and `a₀ < b₁ < b₂ < a₁`, there exists a vertex on `∂B_{b₁}` connected to `head` inside
`annEdges d a₀ b₁`, AND a vertex on `∂B_{b₂}` connected to `last` inside `annEdges d b₂ a₁`. -/
lemma walk_crossing_has_side_marks {d a₀ b₁ b₂ a₁ : ℕ}
    (h01 : a₀ < b₁) (h12 : b₁ < b₂) (h23 : b₂ < a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁})
    {u v : {x : Site d // x ∈ Box d a₁}}
    (hu : u.1 ∈ innerBoundary (Box d a₀))
    (hv : v.1 ∈ innerBoundary (Box d a₁))
    (hcr : (annGraph d a₀ a₁).connRel freePartition ω u v) :
    (∃ w : {x : Site d // x ∈ Box d b₁}, w.1 ∈ innerBoundary (Box d b₁) ∧
      (annGraph d a₀ b₁).connRel freePartition
        (fun e => ω ⟨e.1, annEdges_mono le_rfl (by omega) e.2⟩)
        ⟨u.1, Box_subset_Box_lat (by omega) (mem_innerBoundary_Box_iff.mp hu).1⟩ w) ∧
    (∃ w : {x : Site d // x ∈ Box d a₁}, w.1 ∈ innerBoundary (Box d b₂) ∧
      (annGraph d b₂ a₁).connRel freePartition
        (fun e => ω ⟨e.1, annEdges_mono (by omega) le_rfl e.2⟩)
        w v) := by
  obtain ⟨l, hne, hh, hl, hmem, hch⟩ := exists_walk_of_connRel_ann ω u v hcr
  have hstep : l.IsChain (fun a b => ∀ j : Fin d, (b j - a j).natAbs ≤ 1) :=
    hch.imp fun a b ⟨e, _, hend⟩ j => by
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact stepPos_coord_diff _ _ _
      · have := stepPos_coord_diff e.1.1 e.1.2 j; omega
  have hstart_b1 : l.head hne ∈ Box d b₁ := by
    rw [hh]; exact Box_subset_Box_lat (by omega) (mem_innerBoundary_Box_iff.mp hu).1
  have hend_b1 : l.getLast hne ∉ Box d b₁ := by
    rw [hl]; intro hin
    obtain ⟨j, hj | hj⟩ := (mem_innerBoundary_Box_iff.mp hv).2 <;>
      have := mem_Box_iff.mp hin j <;> omega
  have hstart_b2 : l.head hne ∈ Box d b₂ := by
    rw [hh]; exact Box_subset_Box_lat (by omega) (mem_innerBoundary_Box_iff.mp hu).1
  have hend_b2 : l.getLast hne ∉ Box d b₂ := by
    rw [hl]; intro hin
    obtain ⟨j, hj | hj⟩ := (mem_innerBoundary_Box_iff.mp hv).2 <;>
      have := mem_Box_iff.mp hin j <;> omega
  constructor
  · -- First hit of `∂B_{b₁}` on the reversed walk from `b₁`? Use `walk_first_in_Box`? No, walk starts IN `B_{b₁}` and leaves `B_{b₁}`: take FIRST index `k` with `l[k] ∉ Box d (b₁ - 1)`!
    let S := (Finset.range l.length).filter fun k =>
      ∃ hk : k < l.length, l[k] ∉ Box d (b₁ - 1)
    have hS_ne : S.Nonempty := ⟨l.length - 1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := List.length_pos_of_ne_nil hne; omega),
       by have := List.length_pos_of_ne_nil hne; omega,
       by rw [← List.getLast_eq_getElem hne]; intro hin; exact hend_b1 (Box_subset_Box_lat (by omega) hin)⟩⟩
    let k := S.min' hS_ne
    have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
    obtain ⟨hk, hk_out⟩ := hk_mem.2
    have hbefore : ∀ i : ℕ, (hi : i < l.length) → i < k → l[i] ∈ Box d (b₁ - 1) := fun i hi hik => by
      by_contra hnot
      have hle := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hnot⟩)
      omega
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      apply hk_out
      have h0eq : l[k] = l[0]'(List.length_pos_of_ne_nil hne) := by congr 1
      rw [h0eq, ← List.head_eq_getElem_zero hne, hh]
      exact Box_subset_Box_lat (by omega) (mem_innerBoundary_Box_iff.mp hu).1
    have hprev_in : l[k - 1] ∈ Box d (b₁ - 1) := hbefore (k - 1) (by omega) (by omega)
    have hst := (List.isChain_iff_getElem.mp hstep) (k - 1) (by omega)
    have hk_in_b1 : l[k] ∈ Box d b₁ := by
      rw [mem_Box_iff]; intro j
      have hp := mem_Box_iff.mp hprev_in j
      have hdj := hst j
      have hEq : l[k - 1 + 1]'(by omega) = l[k] := by congr 1; omega
      rw [hEq] at hdj; omega
    have hk_bd : l[k] ∈ innerBoundary (Box d b₁) := by
      refine mem_innerBoundary_Box_iff.mpr ⟨hk_in_b1, ?_⟩
      by_contra hno
      apply hk_out; rw [mem_Box_iff]; intro j
      have h1 := mem_Box_iff.mp hk_in_b1 j
      have h2a : l[k] j ≠ (b₁ : ℤ) := fun e => hno ⟨j, Or.inl e⟩
      have h2b : l[k] j ≠ -(b₁ : ℤ) := fun e => hno ⟨j, Or.inr e⟩
      have hb1_1 : ((b₁ - 1 : ℕ) : ℤ) = (b₁ : ℤ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b₁)]; norm_num
      rw [hb1_1]; exact ⟨by linarith [Int.add_one_le_iff.mpr (lt_of_le_of_ne h1.1 h2b.symm)],
        by linarith [Int.le_sub_one_of_lt (lt_of_le_of_ne h1.2 h2a)]⟩
    refine ⟨⟨l[k], hk_in_b1⟩, hk_bd, ?_⟩
    have hin_b1 : ∀ i : ℕ, (hi : i < l.length) → i ≤ k → l[i] ∈ Box d b₁ := fun i hi hik => by
      by_cases heq : i = k
      · subst heq; exact hk_in_b1
      · exact Box_subset_Box_lat (by omega) (hbefore i hi (by omega))
    have hwalk : ∀ m : ℕ, (hm : m ≤ k) →
        (annGraph d a₀ b₁).connRel freePartition
          (fun e => ω ⟨e.1, annEdges_mono le_rfl (by omega) e.2⟩)
          ⟨u.1, Box_subset_Box_lat (by omega) (mem_innerBoundary_Box_iff.mp hu).1⟩
          ⟨l[m]'(by omega), hin_b1 m (by omega) hm⟩ := fun m hm => by
      induction m with
      | zero =>
        have h0 : l[0]'(by omega) = u.1 := by rw [← List.head_eq_getElem_zero hne, hh]
        have : (⟨l[0]'(by omega), hin_b1 0 (by omega) hm⟩ : {x // x ∈ Box d b₁}) =
            ⟨u.1, Box_subset_Box_lat (by omega) (mem_innerBoundary_Box_iff.mp hu).1⟩ := Subtype.ext h0
        exact this ▸ Relation.EqvGen.refl _
      | succ m ih =>
        obtain ⟨e, he, hend'⟩ := (List.isChain_iff_getElem.mp hch) m (by omega)
        have hm1 : l[m]'(by omega) ∈ Box d b₁ := hin_b1 m (by omega) (by omega)
        have hm2 : l[m + 1]'(by omega) ∈ Box d b₁ := hin_b1 (m + 1) (by omega) hm
        have he_left : e.1 ∈ annEdges d a₀ b₁ := by
          rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact mem_annEdges_left_of_end_in_Box e.2 (h1 ▸ hm1) (h2 ▸ hm2)
          · exact mem_annEdges_left_of_end_in_Box e.2 (h1 ▸ hm2) (h2 ▸ hm1)
        refine Relation.EqvGen.trans _ _ _ (ih (by omega))
          (Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he_left⟩, he, ?_⟩))
        rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    exact hwalk k le_rfl
  · -- Last visit to `∂B_{b₂}` before leaving `Box d b₂` forever!
    obtain ⟨k, hk, hbd, hafter⟩ := walk_last_in_Box l hstep hne hstart_b2 hend_b2
    refine ⟨⟨l[k], hmem _ (List.getElem_mem _)⟩, hbd, ?_⟩
    have hwalk : ∀ m : ℕ, (hm : m < l.length) → k ≤ m →
        (annGraph d b₂ a₁).connRel freePartition
          (fun e => ω ⟨e.1, annEdges_mono (by omega) le_rfl e.2⟩)
          ⟨l[k], hmem _ (List.getElem_mem _)⟩ ⟨l[m], hmem _ (List.getElem_mem _)⟩ := fun m hm hkm => by
      induction m with
      | zero =>
        have : k = 0 := by omega
        subst this; exact Relation.EqvGen.refl _
      | succ m ih =>
        by_cases hEq : k = m + 1
        · subst hEq; exact Relation.EqvGen.refl _
        · obtain ⟨e, he, hend'⟩ := (List.isChain_iff_getElem.mp hch) m hm
          have hout : l[m + 1] ∉ Box d b₂ := hafter (m + 1) hm (by omega)
          have he_right : e.1 ∈ annEdges d b₂ a₁ := by
            rcases hend' with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact mem_annEdges_right_of_not_in_Box e.2 (Or.inr (h2 ▸ hout))
            · exact mem_annEdges_right_of_not_in_Box e.2 (Or.inl (h1 ▸ hout))
          refine Relation.EqvGen.trans _ _ _ (ih (by omega) (by omega))
            (Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he_right⟩, he, ?_⟩))
          rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    have hlast_eq : (⟨l[l.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega),
        hmem _ (List.getElem_mem _)⟩ : {x // x ∈ Box d a₁}) = v := by
      apply Subtype.ext; exact (List.getLast_eq_getElem hne).symm.trans hl
    exact hlast_eq ▸ hwalk (l.length - 1) (by have := List.length_pos_of_ne_nil hne; omega) (by omega)

set_option maxHeartbeats 800000 in
/-- Any lattice walk inside `Box d R_ext` starting strictly between `B_{b₁}` and `B_{b₂}`
(`a₀ < b₁ < b₂ < a₁ < R_ext`) and ending outside `B_{a₁}` contains a vertex on `∂B_{a₀} ∪ ∂B_{a₁}`
reached inside `annEdges d a₀ a₁` AND a side-third crossing of `[a₀, b₁]` or `[b₂, a₁]`
connected to the start inside `annEdges d a₀ a₁`! -/
lemma walk_from_mid_to_outside_hits_mark {d a₀ b₁ b₂ a₁ R_ext : ℕ}
    (h01 : a₀ < b₁) (h12 : b₁ < b₂) (h23 : b₂ < a₁) (h3R : a₁ ≤ R_ext)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)})
    {x : Site d} (hx_mid : x ∈ Box d b₂ ∧ x ∉ Box d b₁)
    (hx_R : x ∈ Box d R_ext)
    {y : {w : Site d // w ∈ Box d R_ext}} (hy_out : y.1 ∈ Box d a₀ ∨ y.1 ∉ Box d a₁)
    (hcr : (regionGraph (Box d R_ext)).connRel freePartition ω ⟨x, hx_R⟩ y) :
    ∃ (w : {w : Site d // w ∈ Box d a₁}),
      (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h3R ω)
        ⟨x, Box_subset_Box_lat (by omega) hx_mid.1⟩ w ∧
      ((∃ u : {u : Site d // u ∈ Box d b₁}, u.1 ∈ innerBoundary (Box d a₀) ∧
          ∃ hw : w.1 ∈ innerBoundary (Box d b₁),
          (annGraph d a₀ b₁).connRel freePartition (resAnnCfg (by omega) ω)
            u ⟨w.1, (mem_innerBoundary_Box_iff.mp hw).1⟩) ∨
       (∃ u : {u : Site d // u ∈ Box d a₁}, u.1 ∈ innerBoundary (Box d a₁) ∧
          w.1 ∈ innerBoundary (Box d b₂) ∧
          (annGraph d b₂ a₁).connRel freePartition (resAnnCfg h3R ω) w u)) := by
  classical
  -- Extract a vertex walk in `regionGraph (Box d R_ext)`.
  have hex_walk_gen : ∀ (x₀ y₀ : {w : Site d // w ∈ Box d R_ext}),
      (regionGraph (Box d R_ext)).connRel freePartition ω x₀ y₀ →
      ∃ l : List (Site d), ∃ hne : l ≠ [],
      l.head hne = x₀.1 ∧ l.getLast hne = y₀.1 ∧ (∀ p ∈ l, p ∈ Box d R_ext) ∧
      l.IsChain (fun a b => ∃ e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)},
        ω e = true ∧ ((e.1.1 = a ∧ stepPos e.1.1 e.1.2 = b) ∨ (e.1.1 = b ∧ stepPos e.1.1 e.1.2 = a))) := by
    intro x₀ y₀ hcr'
    induction hcr' with
    | rel a b hab =>
      rcases hab with rfl | ⟨e, he, hend⟩
      · exact ⟨[a.1], by simp, rfl, rfl, fun p hp => by simp at hp; rw [hp]; exact a.2, List.isChain_singleton _⟩
      · refine ⟨[a.1, b.1], by simp, rfl, rfl, fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl; exact a.2; exact b.2,
          List.IsChain.cons_cons ⟨e, he, ?_⟩ (List.isChain_singleton _)⟩
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    | refl a => exact ⟨[a.1], by simp, rfl, rfl, fun p hp => by simp at hp; rw [hp]; exact a.2, List.isChain_singleton _⟩
    | symm _ _ _ ih =>
      obtain ⟨l, hne, hh, hl, hm, hc⟩ := ih
      exact ⟨l.reverse, by simpa using hne, by simpa [List.head_reverse] using hl,
        by simpa [List.getLast_reverse] using hh, fun p hp => hm p (List.mem_reverse.mp hp),
        by rw [List.isChain_reverse]; exact hc.imp fun _ _ ⟨e, he, hend⟩ => ⟨e, he, hend.symm⟩⟩
    | trans _ _ _ _ _ i1 i2 =>
      obtain ⟨l1, hne1, hh1, hl1, hm1, hc1⟩ := i1
      obtain ⟨l2, hne2, hh2, hl2, hm2, hc2⟩ := i2
      cases l2 with
      | nil => exact (hne2 rfl).elim
      | cons a t =>
        simp only [List.head_cons] at hh2; subst hh2
        refine ⟨l1 ++ t, List.append_ne_nil_of_left_ne_nil hne1 t,
          by rw [List.head_append_of_ne_nil hne1]; exact hh1, ?_,
          fun p hp => by rcases List.mem_append.mp hp with h1 | h2; exact hm1 p h1; exact hm2 p (List.mem_cons_of_mem _ h2),
          ?_⟩
        · cases t with
          | nil => simpa using hl1.trans hl2
          | cons b t' => rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simpa using hl2
        · cases t with
          | nil => simpa using hc1
          | cons b t' =>
            refine List.IsChain.append hc1 (List.IsChain.tail hc2) fun u hu v hv => ?_
            simp only [List.getLast?_eq_some_getLast hne1, Option.mem_def, Option.some.injEq] at hu
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
            subst hu; subst hv; rw [hl1]; exact (List.isChain_cons_cons.mp hc2).1
  obtain ⟨l, hne, hh, hl, _, hch⟩ := hex_walk_gen ⟨x, hx_R⟩ y hcr
  have hstep : l.IsChain (fun a b => ∀ j : Fin d, (b j - a j).natAbs ≤ 1) :=
    hch.imp fun _ _ ⟨e, _, hend⟩ j => by
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact stepPos_coord_diff _ _ _
      · have := stepPos_coord_diff e.1.1 e.1.2 j; omega
  -- First index `k₁` where `l` hits `∂B_{a₀} ∪ ∂B_{a₁}`!
  let badIdx := (Finset.range l.length).filter fun k =>
    ∃ hk : k < l.length, l[k] ∈ innerBoundary (Box d a₀) ∨ l[k] ∈ innerBoundary (Box d a₁)
  have hbad_ne : badIdx.Nonempty := by
    rcases hy_out with hy0 | hy1
    · obtain ⟨k, hk, hbd, _⟩ := walk_first_in_Box l hstep hne
        (by rw [hh]; exact fun h => hx_mid.2 (Box_subset_Box_lat h01.le h))
        (by rw [hl]; exact hy0)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, Or.inl hbd⟩⟩
    · obtain ⟨k, hk, hbd, _⟩ := walk_last_in_Box l hstep hne
        (by rw [hh]; exact Box_subset_Box_lat (h12.trans h23 |> Nat.le_of_lt |> fun _ => h23.le) hx_mid.1)
        (by rw [hl]; exact hy1)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, Or.inr hbd⟩⟩
  let k₁ := badIdx.min' hbad_ne
  obtain ⟨hk₁, hk₁_bd⟩ := (Finset.mem_filter.mp (Finset.min'_mem badIdx hbad_ne)).2
  have hno_bd : ∀ i : ℕ, (hi : i < l.length) → i < k₁ →
      l[i] ∉ innerBoundary (Box d a₀) ∧ l[i] ∉ innerBoundary (Box d a₁) := fun i hi hik => by
    by_contra hnot
    have hle := Finset.min'_le badIdx i (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi, hi, by
        by_cases h0 : l[i] ∈ innerBoundary (Box d a₀); exact Or.inl h0
        exact Or.inr (by by_contra h1; exact hnot ⟨h0, h1⟩)⟩)
    omega
  have hstay_in : ∀ i : ℕ, (hi : i < l.length) → i ≤ k₁ → l[i] ∈ Box d a₁ := fun i hi hik => by
    induction i with
    | zero =>
      rw [← List.head_eq_getElem_zero hne, hh]
      exact Box_subset_Box_lat (by omega) hx_mid.1
    | succ i ih =>
      have hprev := ih (by omega) (by omega)
      have hnot_bd := (hno_bd i (by omega) (by omega)).2
      have hst := (List.isChain_iff_getElem.mp hstep) i hi
      rw [mem_Box_iff]; intro j
      have hp := mem_Box_iff.mp hprev j
      have hd := hst j
      have hlt1 : l[i] j < (a₁ : ℤ) := by
        by_contra hge; exact hnot_bd (mem_innerBoundary_Box_iff.mpr ⟨hprev, j, Or.inl (by omega)⟩)
      have hgt1 : -(a₁ : ℤ) < l[i] j := by
        by_contra hle; exact hnot_bd (mem_innerBoundary_Box_iff.mpr ⟨hprev, j, Or.inr (by omega)⟩)
      omega
  have hstay_out : ∀ i : ℕ, (hi : i < l.length) → i < k₁ → l[i] ∉ Box d a₀ := fun i hi hik => by
    induction i with
    | zero =>
      rw [← List.head_eq_getElem_zero hne, hh]
      exact fun h0 => hx_mid.2 (Box_subset_Box_lat (by omega) h0)
    | succ i ih =>
      have hprev := ih (by omega) (by omega)
      have hst := (List.isChain_iff_getElem.mp hstep) i hi
      intro hcur
      have hnot_bd := (hno_bd (i + 1) hi (by omega)).1
      have hprev_out : ∃ j : Fin d, l[i] j < -(a₀ : ℤ) ∨ (a₀ : ℤ) < l[i] j := by
        by_contra hall; push Not at hall; exact hprev (mem_Box_iff.mpr fun j => by have := hall j; omega)
      obtain ⟨j, hj⟩ := hprev_out
      have hc := mem_Box_iff.mp hcur j
      have hd := hst j
      rcases hj with hj | hj
      · exact hnot_bd (mem_innerBoundary_Box_iff.mpr ⟨hcur, j, Or.inr (by omega)⟩)
      · exact hnot_bd (mem_innerBoundary_Box_iff.mpr ⟨hcur, j, Or.inl (by omega)⟩)
  have hconn_ann : ∀ m : ℕ, (hm : m ≤ k₁) →
      (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h3R ω)
        ⟨x, Box_subset_Box_lat (by omega) hx_mid.1⟩ ⟨l[m]'(by omega), hstay_in m (by omega) hm⟩ := fun m hm => by
    induction m with
    | zero =>
      have h0 : l[0]'(by omega) = x := by rw [← List.head_eq_getElem_zero hne, hh]
      have : (⟨l[0]'(by omega), hstay_in 0 (by omega) hm⟩ : {p // p ∈ Box d a₁}) =
          ⟨x, Box_subset_Box_lat (by omega) hx_mid.1⟩ := Subtype.ext h0
      exact this ▸ Relation.EqvGen.refl _
    | succ m ih =>
      obtain ⟨e, he, hend'⟩ := (List.isChain_iff_getElem.mp hch) m (by omega)
      have hout_m : l[m]'(by omega) ∉ Box d a₀ := hstay_out m (by omega) (by omega)
      have hin1 := hstay_in m (by omega) (by omega)
      have hin2 := hstay_in (m + 1) (by omega) hm
      have he_ann : e.1 ∈ annEdges d a₀ a₁ := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩, ?_⟩
        · rcases hend' with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1]; exact hin1
          · rw [h1]; exact hin2
        · rcases hend' with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [h2]; exact hin2
          · rw [h2]; exact hin1
        · intro hb
          have hb1 := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
          have hb2 := (Finset.mem_filter.mp hb).2
          rcases hend' with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hout_m (h1 ▸ hb1)
          · exact hout_m (h2 ▸ hb2)
      refine Relation.EqvGen.trans _ _ _ (ih (by omega))
        (Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he_ann⟩, he, ?_⟩))
      rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  let pref : List (Site d) := l.take (k₁ + 1)
  have hpref_len : pref.length = k₁ + 1 := List.length_take_of_le (by omega)
  have hpref_ne : pref ≠ [] := by intro h0; rw [h0] at hpref_len; simp at hpref_len
  have hpref_get : ∀ i : ℕ, (hi : i ≤ k₁) → pref[i]'(by omega) = l[i]'(by omega) :=
    fun i hi => List.getElem_take
  have hpref_step : pref.IsChain (fun a b => ∀ j : Fin d, (b j - a j).natAbs ≤ 1) :=
    List.isChain_iff_getElem.mpr fun i hi => by
      rw [hpref_get i (by omega), hpref_get (i + 1) (by omega)]
      exact (List.isChain_iff_getElem.mp hstep) i (by omega)
  rcases hk₁_bd with hk₁_0 | hk₁_1
  · -- Left-third crossing `[a₀, b₁]`!
    have hrev_step : pref.reverse.IsChain (fun a b => ∀ j : Fin d, (b j - a j).natAbs ≤ 1) := by
      rw [List.isChain_reverse]; exact hpref_step.imp fun _ _ h j => by have := h j; omega
    have hrev_ne : pref.reverse ≠ [] := by simpa using hpref_ne
    have hrev_len : pref.reverse.length = k₁ + 1 := by rw [List.length_reverse, hpref_len]
    have hrev_get : ∀ i : ℕ, (hi : i ≤ k₁) → pref.reverse[i]'(by omega) = l[k₁ - i]'(by omega) := by
      intro i hi; rw [List.getElem_reverse]
      have hidx : pref.length - 1 - i = k₁ - i := by omega
      simp only [hidx]
      exact hpref_get (k₁ - i) (by omega)
    let S_l := (Finset.range pref.reverse.length).filter fun m =>
      ∃ hm : m < pref.reverse.length, pref.reverse[m] ∉ Box d (b₁ - 1)
    have hSl_ne : S_l.Nonempty := ⟨k₁, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, by
        rw [hrev_get k₁ le_rfl]
        have h0 : l[k₁ - k₁]'(by omega) = x := by
          have : k₁ - k₁ = 0 := Nat.sub_self k₁
          simp only [this, ← List.head_eq_getElem_zero hne, hh]
        rw [h0]
        exact fun h => hx_mid.2 (Box_subset_Box_lat (by omega) h)⟩⟩
    let ml := S_l.min' hSl_ne
    obtain ⟨hml, hml_out⟩ := (Finset.mem_filter.mp (Finset.min'_mem S_l hSl_ne)).2
    have hml_before : ∀ i : ℕ, (hi : i < pref.reverse.length) → i < ml → pref.reverse[i] ∈ Box d (b₁ - 1) :=
      fun i hi him => by
        by_contra hnot
        have := Finset.min'_le S_l i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hnot⟩)
        omega
    have hml_pos : 0 < ml := by
      by_contra h0
      have hml0 : ml = 0 := by omega
      apply hml_out
      have heq0 : pref.reverse[ml]'hml = pref.reverse[0]'(by omega) := by simp only [hml0]
      rw [heq0, hrev_get 0 (by omega)]
      have : l[k₁ - 0]'(by omega) = l[k₁] := by simp only [Nat.sub_zero]
      rw [this]
      exact Box_subset_Box_lat (by omega) (mem_innerBoundary_Box_iff.mp hk₁_0).1
    have hml_in : pref.reverse[ml] ∈ Box d b₁ := by
      have hp := hml_before (ml - 1) (by omega) (by omega)
      have hst := (List.isChain_iff_getElem.mp hrev_step) (ml - 1) (by omega)
      rw [mem_Box_iff]; intro j
      have h1 := mem_Box_iff.mp hp j; have h2 := hst j
      have hEq : pref.reverse[ml - 1 + 1]'(by omega) = pref.reverse[ml] := by
        congr 1; omega
      rw [hEq] at h2
      have hb1_1 : ((b₁ - 1 : ℕ) : ℤ) = (b₁ : ℤ) - 1 := by omega
      rw [hb1_1] at h1; omega
    have hml_bd : pref.reverse[ml] ∈ innerBoundary (Box d b₁) := by
      refine mem_innerBoundary_Box_iff.mpr ⟨hml_in, ?_⟩
      by_contra hno
      apply hml_out; rw [mem_Box_iff]; intro j
      have h1 := mem_Box_iff.mp hml_in j
      have h2a : pref.reverse[ml] j ≠ (b₁ : ℤ) := fun e => hno ⟨j, Or.inl e⟩
      have h2b : pref.reverse[ml] j ≠ -(b₁ : ℤ) := fun e => hno ⟨j, Or.inr e⟩
      have hb1_1 : ((b₁ - 1 : ℕ) : ℤ) = (b₁ : ℤ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b₁)]; norm_num
      rw [hb1_1]; exact ⟨by linarith [Int.add_one_le_iff.mpr (lt_of_le_of_ne h1.1 h2b.symm)],
        by linarith [Int.le_sub_one_of_lt (lt_of_le_of_ne h1.2 h2a)]⟩
    let kw := k₁ - ml
    have hkw_le : kw ≤ k₁ := Nat.sub_le k₁ ml
    have hw_eq : l[kw]'(by omega) = pref.reverse[ml] := (hrev_get ml (by omega)).symm
    refine ⟨⟨l[kw]'(by omega), hstay_in kw (by omega) hkw_le⟩, hconn_ann kw hkw_le, Or.inl ?_⟩
    have hw_bd : l[kw]'(by omega) ∈ innerBoundary (Box d b₁) := hw_eq ▸ hml_bd
    refine ⟨⟨l[k₁], Box_subset_Box_lat (by omega) (mem_innerBoundary_Box_iff.mp hk₁_0).1⟩, hk₁_0,
      hw_bd, ?_⟩
    have hin_b1 : ∀ i : ℕ, (hi : i ≤ ml) → l[k₁ - i]'(by omega) ∈ Box d b₁ := fun i hi => by
      rw [← hrev_get i (by omega)]
      by_cases heq : i = ml
      · subst heq; exact hml_in
      · exact Box_subset_Box_lat (by omega) (hml_before i (by omega) (by omega))
    have hwalk : ∀ m : ℕ, (hm : m ≤ ml) →
        (annGraph d a₀ b₁).connRel freePartition (resAnnCfg (by omega) ω)
          ⟨l[k₁], Box_subset_Box_lat (by omega) (mem_innerBoundary_Box_iff.mp hk₁_0).1⟩
          ⟨l[k₁ - m]'(by omega), hin_b1 m hm⟩ := fun m hm => by
      induction m with
      | zero => exact Relation.EqvGen.refl _
      | succ m ih =>
        have hlt_k : k₁ - (m + 1) < k₁ := by omega
        obtain ⟨e, he, hend'⟩ := (List.isChain_iff_getElem.mp hch) (k₁ - (m + 1)) (by omega)
        have hidx : k₁ - (m + 1) + 1 = k₁ - m := by omega
        have hl_eq : l[k₁ - (m + 1) + 1]'(by omega) = l[k₁ - m]'(by omega) := by simp only [hidx]
        rw [hl_eq] at hend'
        have h1_in : l[k₁ - (m + 1)]'(by omega) ∈ Box d b₁ := hin_b1 (m + 1) hm
        have h2_in : l[k₁ - m]'(by omega) ∈ Box d b₁ := hin_b1 m (by omega)
        have h1_out : l[k₁ - (m + 1)]'(by omega) ∉ Box d a₀ := hstay_out _ (by omega) hlt_k
        have he_left : e.1 ∈ annEdges d a₀ b₁ := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩, ?_⟩
          · rcases hend' with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [h1]; exact h1_in
            · rw [h1]; exact h2_in
          · rcases hend' with ⟨_, h2⟩ | ⟨_, h2⟩
            · rw [h2]; exact h2_in
            · rw [h2]; exact h1_in
          · intro hb
            have hb1 := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
            have hb2 := (Finset.mem_filter.mp hb).2
            rcases hend' with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1_out (h1 ▸ hb1)
            · exact h1_out (h2 ▸ hb2)
        refine Relation.EqvGen.trans _ _ _ (ih (by omega))
          (Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he_left⟩, he, ?_⟩))
        rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
    exact hwalk ml le_rfl
  · -- Right-third crossing `[b₂, a₁]`!
    obtain ⟨m, hm, hbd_m, hafter⟩ := walk_last_in_Box pref hpref_step hpref_ne
      (by rw [List.head_eq_getElem_zero hpref_ne, hpref_get 0 (by omega), ← List.head_eq_getElem_zero hne, hh]; exact hx_mid.1)
      (by
        rw [List.getLast_eq_getElem hpref_ne]
        have : pref[pref.length - 1]'(by omega) = l[k₁] := by
          have : pref.length - 1 = k₁ := by omega
          simp only [this]; exact hpref_get k₁ le_rfl
        rw [this]; intro hin
        obtain ⟨j, hj | hj⟩ := (mem_innerBoundary_Box_iff.mp hk₁_1).2
        · have h1 := (mem_Box_iff.mp hin j).2; dsimp only [k₁] at h1; have hlt : (b₂ : ℤ) < (a₁ : ℤ) := by exact_mod_cast h23
          linarith
        · have h1 := (mem_Box_iff.mp hin j).1; dsimp only [k₁] at h1; have hlt : (b₂ : ℤ) < (a₁ : ℤ) := by exact_mod_cast h23
          linarith)
    have hm_le : m ≤ k₁ := by omega
    have hbd_l : l[m]'(by omega) ∈ innerBoundary (Box d b₂) := by rwa [← hpref_get m hm_le]
    refine ⟨⟨l[m]'(by omega), hstay_in m (by omega) hm_le⟩, hconn_ann m hm_le, Or.inr ?_⟩
    refine ⟨⟨l[k₁], hstay_in k₁ hk₁ le_rfl⟩, hk₁_1, hbd_l, ?_⟩
    have hwalk : ∀ i : ℕ, (hi : i ≤ k₁) → m ≤ i →
        (annGraph d b₂ a₁).connRel freePartition (resAnnCfg h3R ω)
          ⟨l[m]'(by omega), hstay_in m (by omega) hm_le⟩ ⟨l[i]'(by omega), hstay_in i (by omega) hi⟩ := fun i hi hmi => by
      induction i with
      | zero =>
        have hm0 : m = 0 := by omega
        subst hm0; exact Relation.EqvGen.refl _
      | succ i ih =>
        by_cases hEq : m = i + 1
        · subst hEq; exact Relation.EqvGen.refl _
        · obtain ⟨e, he, hend'⟩ := (List.isChain_iff_getElem.mp hch) i (by omega)
          have hout_i : l[i + 1]'(by omega) ∉ Box d b₂ := by
            rw [← hpref_get (i + 1) hi]; exact hafter (i + 1) (by omega) (by omega)
          have hin1 := hstay_in i (by omega) (by omega)
          have hin2 := hstay_in (i + 1) (by omega) hi
          have he_right : e.1 ∈ annEdges d b₂ a₁ := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩, ?_⟩
            · rcases hend' with ⟨h1, _⟩ | ⟨h1, _⟩
              · rw [h1]; exact hin1
              · rw [h1]; exact hin2
            · rcases hend' with ⟨_, h2⟩ | ⟨_, h2⟩
              · rw [h2]; exact hin2
              · rw [h2]; exact hin1
            · intro hb
              have hb1 := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
              have hb2 := (Finset.mem_filter.mp hb).2
              rcases hend' with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hout_i (h2 ▸ hb2)
              · exact hout_i (h1 ▸ hb1)
          refine Relation.EqvGen.trans _ _ _ (ih (by omega) (by omega))
            (Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he_right⟩, he, ?_⟩))
          rcases hend' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    exact hwalk k₁ le_rfl hm_le

/-- Under `wiredPartition Λ`, `connRel u v` implies either `connRel freePartition u v`,
or `u` connects to `innerBoundary Λ` under `freePartition` (and symmetrically for `v`). -/
lemma connRel_wired_imp_free_or_bdy {d : ℕ} {Λ : Finset (Site d)}
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ})
    {u v : {w : Site d // w ∈ Λ}}
    (h : (regionGraph Λ).connRel (wiredPartition Λ) ω u v) :
    (regionGraph Λ).connRel freePartition ω u v ∨
    ((∃ y : {w : Site d // w ∈ Λ}, y.1 ∈ innerBoundary Λ ∧ (regionGraph Λ).connRel freePartition ω u y) ∧
     (∃ y : {w : Site d // w ∈ Λ}, y.1 ∈ innerBoundary Λ ∧ (regionGraph Λ).connRel freePartition ω v y)) := by
  induction h with
  | rel a b hab =>
    rcases hab with (rfl | ⟨ha, hb⟩) | ⟨e, he, hend⟩
    · exact Or.inl (Relation.EqvGen.refl _)
    · exact Or.inr ⟨⟨a, ha, Relation.EqvGen.refl _⟩, ⟨b, hb, Relation.EqvGen.refl _⟩⟩
    · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inr ⟨e, he, hend⟩))
  | refl _ => exact Or.inl (Relation.EqvGen.refl _)
  | symm _ _ _ ih =>
    rcases ih with hf | ⟨hu, hv⟩
    · exact Or.inl (Relation.EqvGen.symm _ _ hf)
    · exact Or.inr ⟨hv, hu⟩
  | trans a b c _ _ i1 i2 =>
    rcases i1 with h1 | ⟨ha, hb⟩ <;> rcases i2 with h2 | ⟨hb', hc⟩
    · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
    · exact Or.inr ⟨⟨hb'.choose, hb'.choose_spec.1, Relation.EqvGen.trans _ _ _ h1 hb'.choose_spec.2⟩, hc⟩
    · exact Or.inr ⟨ha, ⟨hb.choose, hb.choose_spec.1, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) hb.choose_spec.2⟩⟩
    · exact Or.inr ⟨ha, hc⟩

end FkSlab

