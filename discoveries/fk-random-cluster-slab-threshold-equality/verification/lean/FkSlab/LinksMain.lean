import FkSlab.LinksJoins

/-!
# §3 Lemma `links` (*Joins*) and §4 Case 1 Seed Event

This module completes:
1. `isTestBall` and `seedEvent`: verbatim finite-volume definition of the density seed event
   `G_n(κ, θ)` from `proof.tex` §4 (`\eqref{seed}`), shared with `ChargeLattice` and `GridLattice`.
2. Restriction & translation helpers (`resRegionCfg`, `connRel_resRegion_mono`,
   `region_free_le_region_prob`, `hasArmAt`, `hasBallArmAt`, `hasArmAt_restrict`,
   `path_exit_to_arm`, `eventU_mono_k`, `fk_eventU_translate_le`).
3. Deterministic greedy axial station chain (`greedyAxisCoords`, `stationChain`) with exact
   endpoint, bounding-box, step-classification, and length bounds.
4. `lemma_links` (§3 *Joins*):
   - Free law at `p_+`: `φ^0_{Λ, p_+, q}(x ↔ y in Λ_in) ≥ c_link > 0`.
   - Any ordinary BC `ξ` at `p'`: `φ^ξ_{Λ, p', q}(arm_M(x) ∧ arm_M(y) ∧ ¬(x ↔ y in Λ_in)) ≤ T^(-b_err)`.
5. `case1_seed` (§4 Case 1): when `10^4 * T ≤ r(T) * T^b`, setting `n = 1000 * T`
   gives `φ^1_{B_{N_ext}, p', q}(G_n(0.9, θ(p'))) → 1` uniformly in `N_ext ≥ 2n`.
-/

namespace FkSlab

open FinGraph

/-! ### 1. Seed event `G_n(κ, θ)` (§4, `\eqref{seed}`) -/

/-- A test ball of `B_n`: `c + B_r ⊆ B_{⌊9n/10⌋}` with `n/20 ≤ r ≤ n/10`. -/
def isTestBall {d : ℕ} (n : ℕ) (c : Site d) (r : ℕ) : Prop :=
  (n : ℝ) / 20 ≤ (r : ℝ) ∧ (r : ℝ) ≤ (n : ℝ) / 10 ∧
  translateRegion c (Box d r) ⊆ Box d ((9 * n) / 10)

open Classical in
/-- The finite-volume seed event `G_n(κ, θ)` inside `B_n` (evaluated on any `Λ ⊇ B_n`):
some vertex `root ∈ B_n` has free component in `B_n` containing at least `κ * θ * |b|` sites
in every test ball `b` of `B_n`. -/
def seedEvent {d : ℕ} (n : ℕ) (κ θ : ℝ) {Λ : Finset (Site d)} (hsub : Box d n ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
  let res : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d n)} :=
    fun e => ω ⟨e.1, by
      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩⟩
  ∃ root : {x : Site d // x ∈ Box d n},
    ∀ (c : Site d) (r : ℕ), isTestBall n c r →
      κ * θ * ((translateRegion c (Box d r)).card : ℝ) ≤
      (((translateRegion c (Box d r)).filter fun x =>
        ∃ hx : x ∈ Box d n, (regionGraph (Box d n)).connRel freePartition res root ⟨x, hx⟩).card : ℝ)

open Classical in
lemma seedEvent_inc {d n : ℕ} {κ θ : ℝ} {Λ : Finset (Site d)} (hsub : Box d n ⊆ Λ) :
    ∀ ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges Λ},
      ω₁ ≤ ω₂ → seedEvent n κ θ hsub ω₁ → seedEvent n κ θ hsub ω₂ := by
  rintro ω₁ ω₂ hle ⟨root, hroot⟩
  refine ⟨root, fun c r htb => (hroot c r htb).trans ?_⟩
  refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
  rcases Finset.mem_filter.mp hx with ⟨hxb, hxn, hcr⟩
  exact Finset.mem_filter.mpr ⟨hxb, hxn, connRel_mono_cfg _ freePartition (fun e => hle _) hcr⟩

/-! ### 2. Restriction & translation helpers -/

/-- Restriction of a configuration from `Λ₂` to a subset `Λ₁ ⊆ Λ₂`. -/
def resRegionCfg {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂}) :
    Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} :=
  fun e => ω ⟨e.1, by
    rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
    rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩⟩

lemma connRel_resRegion_mono {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂})
    {a b : {x : Site d // x ∈ Λ₁}}
    (h : (regionGraph Λ₁).connRel freePartition (resRegionCfg hsub ω) a b) :
    (regionGraph Λ₂).connRel freePartition ω ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩ := by
  induction h with
  | rel u v huv =>
    rcases huv with rfl | ⟨e, he, hend⟩
    · exact Relation.EqvGen.refl _
    · rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
      have he2 : e.1 ∈ inducedEdges Λ₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩
      refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he2⟩, he, ?_⟩)
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Λ₁} => z.1) h1),
          Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Λ₁} => z.1) h2)⟩
      · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Λ₁} => z.1) h1),
          Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Λ₁} => z.1) h2)⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2

/-- Free-law lower bound for any increasing event on a subregion `Λ₁ ⊆ Λ₂` and any `ξ` on `Λ₂`. -/
lemma region_free_le_region_prob {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    (ξ : Setoid {x : Site d // x ∈ Λ₂}) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (A : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} → Prop)
    (hA_inc : ∀ ω₁ ω₂, ω₁ ≤ ω₂ → A ω₁ → A ω₂) :
    (regionGraph Λ₁).fkEventProb freePartition p q A ≤
    (regionGraph Λ₂).fkEventProb ξ p q (fun ω => A (resRegionCfg hsub ω)) := by
  classical
  let f : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} → ℝ :=
    fun ω => if A ω then 1 else 0
  have hf_inc : IsIncreasing f := fun ω₁ ω₂ hle => by
    dsimp only [f]
    by_cases h1 : A ω₁
    · rw [ite_eq_left h1, ite_eq_left (hA_inc ω₁ ω₂ hle h1)]
    · rw [ite_eq_right h1]
      by_cases h2 : A ω₂
      · rw [ite_eq_left h2]; norm_num
      · rw [ite_eq_right h2]
  have h1 := region_free_le_region_expect hsub ξ hp0 hp1 hq f hf_inc
  have heq1 : (regionGraph Λ₁).fkEventProb freePartition p q A =
      (regionGraph Λ₁).fkExpect freePartition p q f := by
    unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [f]; by_cases h : A ω <;> simp [h]
  have heq2 : (regionGraph Λ₂).fkEventProb ξ p q (fun ω => A (resRegionCfg hsub ω)) =
      (regionGraph Λ₂).fkExpect ξ p q (fun ω => f (resRegionCfg hsub ω)) := by
    unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [f]; by_cases h : A (resRegionCfg hsub ω) <;> simp [h]
  rw [heq1, heq2]; exact h1

/-- Arm from `u` to `∂(z + B_M)` inside `z + B_M`. -/
def hasArmAt {d : ℕ} (z : Site d) (u : Site d) (M : ℕ)
    {Λ : Finset (Site d)} (hsub : translateRegion z (Box d M) ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
  ∃ (hu : u ∈ translateRegion z (Box d M))
    (y : {w : Site d // w ∈ translateRegion z (Box d M)}),
    y.1 ∈ innerBoundary (translateRegion z (Box d M)) ∧
    (regionGraph (translateRegion z (Box d M))).connRel freePartition (resRegionCfg hsub ω)
      ⟨u, hu⟩ y

lemma hasArmAt_inc {d : ℕ} (z u : Site d) (M : ℕ) {Λ : Finset (Site d)}
    (hsub : translateRegion z (Box d M) ⊆ Λ) :
    ∀ ω₁ ω₂, ω₁ ≤ ω₂ → hasArmAt z u M hsub ω₁ → hasArmAt z u M hsub ω₂ := by
  rintro ω₁ ω₂ hle ⟨hu, y, hyb, hcr⟩
  exact ⟨hu, y, hyb, connRel_mono_cfg _ freePartition (fun e => hle _) hcr⟩

/-- A `k`-ball arm at `z` to distance `M`: some site in `z + B_k` reaches `∂(z + B_M)`. -/
def hasBallArmAt {d : ℕ} (z : Site d) (k M : ℕ)
    {Λ : Finset (Site d)} (hsub : translateRegion z (Box d M) ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
  ∃ u : Site d, u ∈ translateRegion z (Box d k) ∧ hasArmAt z u M hsub ω

lemma hasBallArmAt_inc {d : ℕ} (z : Site d) (k M : ℕ) {Λ : Finset (Site d)}
    (hsub : translateRegion z (Box d M) ⊆ Λ) :
    ∀ ω₁ ω₂, ω₁ ≤ ω₂ → hasBallArmAt z k M hsub ω₁ → hasBallArmAt z k M hsub ω₂ := by
  rintro ω₁ ω₂ hle ⟨u, huk, harm⟩
  exact ⟨u, huk, hasArmAt_inc z u M hsub ω₁ ω₂ hle harm⟩

lemma boundary_sub_translate_box {d : ℕ} {z₁ z₂ : Site d} {r₁ r₂ : ℕ}
    (hsub : translateRegion z₁ (Box d r₁) ⊆ translateRegion z₂ (Box d r₂)) :
    ∀ w : Site d, w ∈ translateRegion z₁ (Box d r₁) →
      w ∈ innerBoundary (translateRegion z₂ (Box d r₂)) →
      w ∈ innerBoundary (translateRegion z₁ (Box d r₁)) := by
  intro w hw hwb
  rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hwb
  rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff]
  refine ⟨mem_translateRegion_iff.mp hw, ?_⟩
  obtain ⟨_, j, hj | hj⟩ := hwb
  · refine ⟨j, Or.inl ?_⟩
    have hstep : stepPos w j ∉ translateRegion z₂ (Box d r₂) := by
      rw [mem_translateRegion_iff, mem_Box_iff]; intro hall
      have := (hall j).2; simp only [Pi.sub_apply, stepPos, Function.update_self] at this hj; omega
    have hnot1 : stepPos w j ∉ translateRegion z₁ (Box d r₁) := fun hm => hstep (hsub hm)
    have hw1 := (mem_Box_iff.mp (mem_translateRegion_iff.mp hw) j).2
    by_contra hlt; apply hnot1; rw [mem_translateRegion_iff, mem_Box_iff]; intro i
    by_cases hi : i = j
    · subst hi; simp only [Pi.sub_apply, stepPos, Function.update_self] at hlt ⊢
      have hw1' := (mem_Box_iff.mp (mem_translateRegion_iff.mp hw) i).1
      simp only [Pi.sub_apply] at hw1 hw1'; omega
    · simp only [Pi.sub_apply, stepPos, Function.update_of_ne hi]
      exact mem_Box_iff.mp (mem_translateRegion_iff.mp hw) i
  · refine ⟨j, Or.inr ?_⟩
    have hstep : Function.update w j (w j - 1) ∉ translateRegion z₂ (Box d r₂) := by
      rw [mem_translateRegion_iff, mem_Box_iff]; intro hall
      have := (hall j).1; simp only [Pi.sub_apply, Function.update_self] at this hj; omega
    have hnot1 : Function.update w j (w j - 1) ∉ translateRegion z₁ (Box d r₁) := fun hm => hstep (hsub hm)
    have hw1 := (mem_Box_iff.mp (mem_translateRegion_iff.mp hw) j).1
    by_contra hgt; apply hnot1; rw [mem_translateRegion_iff, mem_Box_iff]; intro i
    by_cases hi : i = j
    · subst hi; simp only [Pi.sub_apply, Function.update_self] at hgt ⊢
      have hw1' := (mem_Box_iff.mp (mem_translateRegion_iff.mp hw) i).2
      simp only [Pi.sub_apply] at hw1 hw1'; omega
    · simp only [Pi.sub_apply, Function.update_of_ne hi]
      exact mem_Box_iff.mp (mem_translateRegion_iff.mp hw) i

/-- Restrict an arm from `u` in `z₂ + B_{r₂}` to an arm from `u` in a subbox `z₁ + B_{r₁}`. -/
lemma hasArmAt_restrict {d : ℕ} {z₁ z₂ : Site d} {r₁ r₂ : ℕ} {Λ : Finset (Site d)}
    (h12 : translateRegion z₁ (Box d r₁) ⊆ translateRegion z₂ (Box d r₂))
    (h2Λ : translateRegion z₂ (Box d r₂) ⊆ Λ)
    {u : Site d} (hu1 : u ∈ translateRegion z₁ (Box d r₁))
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ})
    (h : hasArmAt z₂ u r₂ h2Λ ω) :
    hasArmAt z₁ u r₁ (h12.trans h2Λ) ω := by
  obtain ⟨_, y, hyb, hcr⟩ := h
  have hres := arm_restrict_to_subbox h12 hu1 (boundary_sub_translate_box h12)
    (resRegionCfg h2Λ ω) ⟨y, hyb, hcr⟩
  exact ⟨hu1, hres⟩

/-- Any path in `B₂` from `a ∈ B₁` to `b ∉ B₁` restricts to an arm from `a` to `∂B₁` inside `B₁`. -/
lemma path_exit_to_arm {d : ℕ} {B₁ B₂ : Finset (Site d)} (h12 : B₁ ⊆ B₂)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges B₂})
    {a b : {w : Site d // w ∈ B₂}} (ha1 : a.1 ∈ B₁) (hb1 : b.1 ∉ B₁)
    (hcr : (regionGraph B₂).connRel freePartition ω a b) :
    ∃ y : {w : Site d // w ∈ B₁}, y.1 ∈ innerBoundary B₁ ∧
      (regionGraph B₁).connRel freePartition (resRegionCfg h12 ω) ⟨a.1, ha1⟩ y := by
  let P (u v : {w : Site d // w ∈ B₂}) : Prop :=
    (∃ (hu : u.1 ∈ B₁) (hv : v.1 ∈ B₁),
      (regionGraph B₁).connRel freePartition (resRegionCfg h12 ω) ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
    ((∀ hu : u.1 ∈ B₁, ∃ y : {w : Site d // w ∈ B₁}, y.1 ∈ innerBoundary B₁ ∧
        (regionGraph B₁).connRel freePartition (resRegionCfg h12 ω) ⟨u.1, hu⟩ y) ∧
     (∀ hv : v.1 ∈ B₁, ∃ y : {w : Site d // w ∈ B₁}, y.1 ∈ innerBoundary B₁ ∧
        (regionGraph B₁).connRel freePartition (resRegionCfg h12 ω) ⟨v.1, hv⟩ y))
  have hP : ∀ u v, (regionGraph B₂).connRel freePartition ω u v → P u v := by
    intro u v h; induction h with
    | rel u v huv =>
      rcases huv with rfl | ⟨e, he, hend⟩
      · by_cases hu : u.1 ∈ B₁
        · exact Or.inl ⟨hu, hu, Relation.EqvGen.refl _⟩
        · exact Or.inr ⟨fun h => (hu h).elim, fun h => (hu h).elim⟩
      · by_cases hu : u.1 ∈ B₁ <;> by_cases hv : v.1 ∈ B₁
        · have he1 : e.1 ∈ inducedEdges B₁ := by
            rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · have hs : e.1.1 = u.1 := congrArg Subtype.val h1
              have hd' : stepPos e.1.1 e.1.2 = v.1 := congrArg Subtype.val h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hu, Finset.mem_univ _⟩, hd'.symm ▸ hv⟩
            · have hs : e.1.1 = v.1 := congrArg Subtype.val h2
              have hd' : stepPos e.1.1 e.1.2 = u.1 := congrArg Subtype.val h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hv, Finset.mem_univ _⟩, hd'.symm ▸ hu⟩
          refine Or.inl ⟨hu, hv, Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he1⟩, he, ?_⟩)⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ B₂} => z.1) h1),
              Subtype.ext (congrArg (fun z : {w : Site d // w ∈ B₂} => z.1) h2)⟩
          · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ B₂} => z.1) h2),
              Subtype.ext (congrArg (fun z : {w : Site d // w ∈ B₂} => z.1) h1)⟩
        · refine Or.inr ⟨fun _ => ⟨⟨u.1, hu⟩, ?_, Relation.EqvGen.refl _⟩, fun h => (hv h).elim⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · have hs : e.1.1 = u.1 := congrArg Subtype.val h1
            have hd' : stepPos e.1.1 e.1.2 = v.1 := congrArg Subtype.val h2
            exact Finset.mem_filter.mpr ⟨hu, e.1.2, Or.inl (by rwa [hs] at hd' ▸ hv)⟩
          · have hs : e.1.1 = v.1 := congrArg Subtype.val h2
            have hd' : stepPos e.1.1 e.1.2 = u.1 := congrArg Subtype.val h1
            have hbk : Function.update u.1 e.1.2 (u.1 e.1.2 - 1) = v.1 := by
              funext j; dsimp only [stepPos] at hd'; by_cases hj : j = e.1.2
              · subst hj; rw [Function.update_self, ← hd', Function.update_self, hs]; ring
              · rw [Function.update_of_ne hj, ← hd', Function.update_of_ne hj, hs]
            exact Finset.mem_filter.mpr ⟨hu, e.1.2, Or.inr (hbk.symm ▸ hv)⟩
        · refine Or.inr ⟨fun h => (hu h).elim, fun _ => ⟨⟨v.1, hv⟩, ?_, Relation.EqvGen.refl _⟩⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · have hs : e.1.1 = u.1 := congrArg Subtype.val h1
            have hd' : stepPos e.1.1 e.1.2 = v.1 := congrArg Subtype.val h2
            have hbk : Function.update v.1 e.1.2 (v.1 e.1.2 - 1) = u.1 := by
              funext j; dsimp only [stepPos] at hd'; by_cases hj : j = e.1.2
              · subst hj; rw [Function.update_self, ← hd', Function.update_self, hs]; ring
              · rw [Function.update_of_ne hj, ← hd', Function.update_of_ne hj, hs]
            exact Finset.mem_filter.mpr ⟨hv, e.1.2, Or.inr (hbk.symm ▸ hu)⟩
          · have hs : e.1.1 = v.1 := congrArg Subtype.val h2
            have hd' : stepPos e.1.1 e.1.2 = u.1 := congrArg Subtype.val h1
            exact Finset.mem_filter.mpr ⟨hv, e.1.2, Or.inl (by rwa [hs] at hd' ▸ hu)⟩
        · exact Or.inr ⟨fun h => (hu h).elim, fun h => (hv h).elim⟩
    | refl u =>
      by_cases hu : u.1 ∈ B₁
      · exact Or.inl ⟨hu, hu, Relation.EqvGen.refl _⟩
      · exact Or.inr ⟨fun h => (hu h).elim, fun h => (hu h).elim⟩
    | symm _ _ _ ih =>
      rcases ih with ⟨ha, hb, h⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hb, ha, Relation.EqvGen.symm _ _ h⟩
      · exact Or.inr ⟨h2, h1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨ha, hb, h1⟩ | ⟨h1, h2⟩ <;> rcases ih2 with ⟨hb', hc, h2'⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨ha, hc, Relation.EqvGen.trans _ _ _ h1 h2'⟩
      · exact Or.inr ⟨fun _ => by obtain ⟨w, hw, hrw⟩ := h3 hb; exact ⟨w, hw, Relation.EqvGen.trans _ _ _ h1 hrw⟩, h4⟩
      · exact Or.inr ⟨h1, fun _ => by obtain ⟨w, hw, hrw⟩ := h2 hb'; exact ⟨w, hw, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2') hrw⟩⟩
      · exact Or.inr ⟨h1, h4⟩
  rcases hP a b hcr with ⟨_, hb', _⟩ | ⟨h0, _⟩
  · exact (hb1 hb').elim
  · exact h0 ha1

lemma eventU_mono_k {d k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (z : Site d) {Λ : Finset (Site d)}
    (hsub : translateRegion z (Box d n) ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) :
    eventU z k₁ n hsub ω → eventU z k₂ n hsub ω := by
  rintro ⟨x, y, hxk, hyk, hx, hy, hneq⟩
  have hsubk : translateRegion z (Box d k₁) ⊆ translateRegion z (Box d k₂) := fun w hw => by
    rw [mem_translateRegion_iff] at hw ⊢; exact Box_subset_Box_lat hk hw
  exact ⟨x, y, hsubk hxk, hsubk hyk, hx, hy, hneq⟩

/-- Translated version of the `eventU` bound from `TorusLocal.exists_good_local_param`. -/
lemma fk_eventU_translate_le {d n S k : ℕ} {p' q C₁ C₂ : ℝ}
    (z : Site d)
    {Λ : Finset (Site d)} (hsub : translateRegion z (Box d (n + S)) ⊆ Λ)
    (ξ : Setoid {x : Site d // x ∈ Λ})
    (hξ_avoid : ∀ u v : {x : Site d // x ∈ Λ}, ξ.r u v →
      u = v ∨ (u.1 ∉ translateRegion z (Box d (n + S)) ∧ v.1 ∉ translateRegion z (Box d (n + S))) ∨
      (u.1 ∈ innerBoundary (translateRegion z (Box d (n + S))) ∧ v.1 ∈ innerBoundary (translateRegion z (Box d (n + S)))) ∨
      (u.1 ∈ innerBoundary (translateRegion z (Box d (n + S))) ∧ v.1 ∉ translateRegion z (Box d (n + S))) ∨
      (u.1 ∉ translateRegion z (Box d (n + S)) ∧ v.1 ∈ innerBoundary (translateRegion z (Box d (n + S)))))
    (hbound : ∀ {Λ₀ : Finset (Site d)} (hsub₀ : Box d (n + S) ⊆ Λ₀)
      (ξ₀ : Setoid {x : Site d // x ∈ Λ₀}),
      (∀ u v : {x : Site d // x ∈ Λ₀}, ξ₀.r u v →
        u = v ∨ (u.1 ∉ Box d (n + S) ∧ v.1 ∉ Box d (n + S)) ∨
        (u.1 ∈ innerBoundary (Box d (n + S)) ∧ v.1 ∈ innerBoundary (Box d (n + S))) ∨
        (u.1 ∈ innerBoundary (Box d (n + S)) ∧ v.1 ∉ Box d (n + S)) ∨
        (u.1 ∉ Box d (n + S) ∧ v.1 ∈ innerBoundary (Box d (n + S)))) →
      (regionGraph Λ₀).fkEventProb ξ₀ p' q
        (eventU (0 : Site d) k n (by
          intro w hw; rw [mem_translateRegion_iff] at hw
          exact hsub₀ (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw)))) ≤
      C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
      2 * ((inducedEdges (Box d n)).card : ℝ) * (C₁ * (S : ℝ) ^ (-(1 / 2 : ℝ)))) :
    let hsub_n : translateRegion z (Box d n) ⊆ Λ := fun w hw => by
      rw [mem_translateRegion_iff] at hw
      exact hsub (mem_translateRegion_iff.mpr (Box_subset_Box_lat (Nat.le_add_right n S) hw))
    (regionGraph Λ).fkEventProb ξ p' q (eventU z k n hsub_n) ≤
    C₂ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
    2 * ((inducedEdges (Box d n)).card : ℝ) * (C₁ * (S : ℝ) ^ (-(1 / 2 : ℝ))) := by
  classical
  intro hsub_n
  let Λ₀ := translateRegion (-z) Λ
  have hsub₀ : Box d (n + S) ⊆ Λ₀ := fun w hw =>
    mem_translateRegion_iff.mpr (by
      have h1 : w - (-z) = w + z := by funext j; simp
      rw [h1]; exact hsub (mem_translateRegion_iff.mpr (by simpa using hw)))
  let vertEquiv : {x : Site d // x ∈ Λ} ≃ {x : Site d // x ∈ Λ₀} :=
    { toFun := fun v => ⟨v.1 - z, mem_translateRegion_iff.mpr (by
        have : v.1 - z - (-z) = v.1 := by funext j; simp
        rw [this]; exact v.2)⟩
      invFun := fun v => ⟨v.1 + z, by
        have hv := mem_translateRegion_iff.mp v.2
        have : v.1 - (-z) = v.1 + z := by funext j; simp
        rwa [this] at hv⟩
      left_inv := fun v => Subtype.ext (by funext j; simp)
      right_inv := fun v => Subtype.ext (by funext j; simp) }
  let ξ₀ : Setoid {x : Site d // x ∈ Λ₀} :=
    { r := fun u v => ξ.r (vertEquiv.symm u) (vertEquiv.symm v)
      iseqv := ⟨fun _ => ξ.refl _, fun h => ξ.symm h, fun h1 h2 => ξ.trans h1 h2⟩ }
  let iso : FinGraphIso (regionGraph Λ) (regionGraph Λ₀) ξ ξ₀ :=
    { vertEquiv := vertEquiv
      edgeEquiv :=
        { toFun := fun e => ⟨(e.1.1 - z, e.1.2), by
            rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
            rcases Finset.mem_product.mp hp' with ⟨h1', _⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · exact mem_translateRegion_iff.mpr (by
                have : e.1.1 - z - (-z) = e.1.1 := by funext j; simp
                rw [this]; exact h1')
            · exact mem_translateRegion_iff.mpr (by
                have : stepPos (e.1.1 - z) e.1.2 - (-z) = stepPos e.1.1 e.1.2 := by
                  funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2
                  · subst hj; simp only [Pi.sub_apply, Pi.neg_apply, Function.update_self]; ring
                  · simp only [Pi.sub_apply, Pi.neg_apply, Function.update_of_ne hj]; ring
                rw [this]; exact hd')⟩
          invFun := fun e => ⟨(e.1.1 + z, e.1.2), by
            rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
            rcases Finset.mem_product.mp hp' with ⟨h1', _⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · have hv := mem_translateRegion_iff.mp h1'
              have : e.1.1 - (-z) = e.1.1 + z := by funext j; simp
              rwa [this] at hv
            · have hv := mem_translateRegion_iff.mp hd'
              have : stepPos e.1.1 e.1.2 - (-z) = stepPos (e.1.1 + z) e.1.2 := by
                funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
              rwa [this] at hv⟩
          left_inv := fun e => Subtype.ext (Prod.ext (by funext j; simp) rfl)
          right_inv := fun e => Subtype.ext (Prod.ext (by funext j; simp) rfl) }
      part_iff := fun u v => by
        change ξ.r u v ↔ ξ.r (vertEquiv.symm (vertEquiv u)) (vertEquiv.symm (vertEquiv v))
        simp [vertEquiv.symm_apply_apply]
      endpoints := fun e => Or.inl ⟨Subtype.ext rfl, Subtype.ext (by
        funext j; change stepPos (e.1.1 - z) e.1.2 j = stepPos e.1.1 e.1.2 j - z j
        dsimp only [stepPos]; by_cases hj : j = e.1.2
        · subst hj; simp only [Function.update_self, Pi.sub_apply]; ring
        · simp only [Function.update_of_ne hj, Pi.sub_apply])⟩ }
  have hξ₀_avoid : ∀ u v : {x : Site d // x ∈ Λ₀}, ξ₀.r u v →
      u = v ∨ (u.1 ∉ Box d (n + S) ∧ v.1 ∉ Box d (n + S)) ∨
      (u.1 ∈ innerBoundary (Box d (n + S)) ∧ v.1 ∈ innerBoundary (Box d (n + S))) ∨
      (u.1 ∈ innerBoundary (Box d (n + S)) ∧ v.1 ∉ Box d (n + S)) ∨
      (u.1 ∉ Box d (n + S) ∧ v.1 ∈ innerBoundary (Box d (n + S))) := by
    intro u v h
    have hmem_i : ∀ w : {x : Site d // x ∈ Λ₀},
        (iso.vertEquiv.symm w).1 ∈ translateRegion z (Box d (n + S)) ↔ w.1 ∈ Box d (n + S) := fun w => by
      rw [mem_translateRegion_iff]; change w.1 + z - z ∈ Box d (n + S) ↔ _; rw [add_sub_cancel_right]
    have hbd_i : ∀ w : {x : Site d // x ∈ Λ₀},
        (iso.vertEquiv.symm w).1 ∈ innerBoundary (translateRegion z (Box d (n + S))) ↔
        w.1 ∈ innerBoundary (Box d (n + S)) := fun w => by
      rw [innerBoundary_translateRegion, mem_translateRegion_iff]
      change w.1 + z - z ∈ innerBoundary (Box d (n + S)) ↔ _; rw [add_sub_cancel_right]
    rcases hξ_avoid _ _ h with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (iso.vertEquiv.symm.injective heq)
    · exact Or.inr (Or.inl ⟨mt (hmem_i u).mpr h1, mt (hmem_i v).mpr h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(hbd_i u).mp h1, (hbd_i v).mp h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(hbd_i u).mp h1, mt (hmem_i v).mpr h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨mt (hmem_i u).mpr h1, (hbd_i v).mp h2⟩)))
  have hsub₀_n : translateRegion (0 : Site d) (Box d n) ⊆ Λ₀ := by
    intro w hw; rw [mem_translateRegion_iff] at hw
    exact hsub₀ (Box_subset_Box_lat (Nat.le_add_right n S) (by simpa using hw))
  have hprob_eq : (regionGraph Λ).fkEventProb ξ p' q (eventU z k n hsub_n) =
      (regionGraph Λ₀).fkEventProb ξ₀ p' q (eventU (0 : Site d) k n hsub₀_n) := by
    have htr := iso.fkEventProb_eq p' q (eventU (0 : Site d) k n hsub₀_n)
    rw [htr]; unfold fkEventProb
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hconn_tr : ∀ a b : {w : Site d // w ∈ translateRegion z (Box d n)},
        (regionGraph (translateRegion z (Box d n))).connRel freePartition (resRegionCfg hsub_n ω) a b ↔
        (regionGraph (translateRegion (0 : Site d) (Box d n))).connRel freePartition (resRegionCfg hsub₀_n (iso.pushCfg ω))
          ⟨a.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp a.2)⟩
          ⟨b.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp b.2)⟩ := by
      intro a b; constructor
      · have hfwd : ∀ x y : {w : Site d // w ∈ translateRegion z (Box d n)},
            (regionGraph (translateRegion z (Box d n))).connRel freePartition (resRegionCfg hsub_n ω) x y →
            (regionGraph (translateRegion (0 : Site d) (Box d n))).connRel freePartition (resRegionCfg hsub₀_n (iso.pushCfg ω))
              ⟨x.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp x.2)⟩
              ⟨y.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp y.2)⟩ := by
          intro x y h; induction h with
          | rel x y hxy =>
            rcases hxy with rfl | ⟨e, he, hend⟩
            · exact Relation.EqvGen.refl _
            · have he0 : (e.1.1 - z, e.1.2) ∈ inducedEdges (translateRegion (0 : Site d) (Box d n)) := by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1', _⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp h1'), Finset.mem_univ _⟩, ?_⟩
                have hs : stepPos (e.1.1 - z) e.1.2 = stepPos e.1.1 e.1.2 - z := by
                  funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
                rw [hs]; exact mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp hd')
              have he_cfg : resRegionCfg hsub₀_n (iso.pushCfg ω) ⟨(e.1.1 - z, e.1.2), he0⟩ = true := by
                change ω (iso.edgeEquiv.symm _) = true
                have he0_Λ : (e.1.1 - z, e.1.2) ∈ inducedEdges Λ₀ := by
                  rcases Finset.mem_filter.mp he0 with ⟨hp', hd'⟩
                  rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub₀_n h1', h2'⟩, hsub₀_n hd'⟩
                have he_Λ : e.1 ∈ inducedEdges Λ := by
                  rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                  rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_n h1', h2'⟩, hsub_n hd'⟩
                have hsy : iso.edgeEquiv.symm ⟨(e.1.1 - z, e.1.2), he0_Λ⟩ = ⟨e.1, he_Λ⟩ :=
                  Subtype.ext (Prod.ext (by funext j; change e.1.1 j - z j + z j = e.1.1 j; ring) rfl)
                rw [hsy]; exact he
              refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 - z, e.1.2), he0⟩, he_cfg, ?_⟩)
              have hs : stepPos (e.1.1 - z) e.1.2 = stepPos e.1.1 e.1.2 - z := by
                funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (by change e.1.1 - z = x.1 - z; exact congrArg (· - z) (congrArg (fun t : {w : Site d // w ∈ translateRegion z (Box d n)} => t.1) h1)),
                              Subtype.ext (by change stepPos (e.1.1 - z) e.1.2 = y.1 - z; rw [hs]; exact congrArg (· - z) (congrArg (fun t : {w : Site d // w ∈ translateRegion z (Box d n)} => t.1) h2))⟩
              · exact Or.inr ⟨Subtype.ext (by change e.1.1 - z = y.1 - z; exact congrArg (· - z) (congrArg (fun t : {w : Site d // w ∈ translateRegion z (Box d n)} => t.1) h1)),
                              Subtype.ext (by change stepPos (e.1.1 - z) e.1.2 = x.1 - z; rw [hs]; exact congrArg (· - z) (congrArg (fun t : {w : Site d // w ∈ translateRegion z (Box d n)} => t.1) h2))⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        exact hfwd a b
      · have hbwd : ∀ x y : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d n)},
            (regionGraph (translateRegion (0 : Site d) (Box d n))).connRel freePartition (resRegionCfg hsub₀_n (iso.pushCfg ω)) x y →
            (regionGraph (translateRegion z (Box d n))).connRel freePartition (resRegionCfg hsub_n ω)
              ⟨x.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp x.2)⟩
              ⟨y.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp y.2)⟩ := by
          intro x y h; induction h with
          | rel x y hxy =>
            rcases hxy with rfl | ⟨e, he, hend⟩
            · exact Relation.EqvGen.refl _
            · have hez : (e.1.1 + z, e.1.2) ∈ inducedEdges (translateRegion z (Box d n)) := by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1', _⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp h1'), Finset.mem_univ _⟩, ?_⟩
                have hs : stepPos (e.1.1 + z) e.1.2 = stepPos e.1.1 e.1.2 + z := by
                  funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
                rw [hs]; exact mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp hd')
              have he_cfg : resRegionCfg hsub_n ω ⟨(e.1.1 + z, e.1.2), hez⟩ = true := by
                change ω (iso.edgeEquiv.symm _) = true at he
                exact he
              refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 + z, e.1.2), hez⟩, he_cfg, ?_⟩)
              have hs : stepPos (e.1.1 + z) e.1.2 = stepPos e.1.1 e.1.2 + z := by
                funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (by change e.1.1 + z = x.1 + z; exact congrArg (· + z) (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d n)} => t.1) h1)),
                              Subtype.ext (by change stepPos (e.1.1 + z) e.1.2 = y.1 + z; rw [hs]; exact congrArg (· + z) (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d n)} => t.1) h2))⟩
              · exact Or.inr ⟨Subtype.ext (by change e.1.1 + z = y.1 + z; exact congrArg (· + z) (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d n)} => t.1) h1)),
                              Subtype.ext (by change stepPos (e.1.1 + z) e.1.2 = x.1 + z; rw [hs]; exact congrArg (· + z) (congrArg (fun t : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d n)} => t.1) h2))⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        intro h
        have := hbwd _ _ h
        have ha : (⟨a.1 - z + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact mem_translateRegion_iff.mp a.2)⟩ :
            {w : Site d // w ∈ translateRegion z (Box d n)}) = a := Subtype.ext (sub_add_cancel a.1 z)
        have hb : (⟨b.1 - z + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact mem_translateRegion_iff.mp b.2)⟩ :
            {w : Site d // w ∈ translateRegion z (Box d n)}) = b := Subtype.ext (sub_add_cancel b.1 z)
        rwa [ha, hb] at this
    have hiff : eventU z k n hsub_n ω ↔ eventU (0 : Site d) k n hsub₀_n (iso.pushCfg ω) := by
      constructor
      · rintro ⟨x, y, hxk, hyk, ⟨b₁, hb₁, hxb₁⟩, ⟨b₂, hb₂, hyb₂⟩, hneq⟩
        refine ⟨⟨x.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp x.2)⟩,
          ⟨y.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp y.2)⟩,
          mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp hxk),
          mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp hyk),
          ⟨⟨b₁.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp b₁.2)⟩,
            by rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hb₁ ⊢; simpa using hb₁,
            (hconn_tr x b₁).mp hxb₁⟩,
          ⟨⟨b₂.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp b₂.2)⟩,
            by rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hb₂ ⊢; simpa using hb₂,
            (hconn_tr y b₂).mp hyb₂⟩,
          fun hc => hneq ((hconn_tr x y).mpr hc)⟩
      · rintro ⟨x, y, hxk, hyk, ⟨b₁, hb₁, hxb₁⟩, ⟨b₂, hb₂, hyb₂⟩, hneq⟩
        let x' : {w : Site d // w ∈ translateRegion z (Box d n)} :=
          ⟨x.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp x.2)⟩
        let y' : {w : Site d // w ∈ translateRegion z (Box d n)} :=
          ⟨y.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp y.2)⟩
        let b₁' : {w : Site d // w ∈ translateRegion z (Box d n)} :=
          ⟨b₁.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp b₁.2)⟩
        let b₂' : {w : Site d // w ∈ translateRegion z (Box d n)} :=
          ⟨b₂.1 + z, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp b₂.2)⟩
        refine ⟨x', y',
          mem_translateRegion_iff.mpr (by change x.1 + z - z ∈ Box d k; rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp hxk),
          mem_translateRegion_iff.mpr (by change y.1 + z - z ∈ Box d k; rw [add_sub_cancel_right]; simpa using mem_translateRegion_iff.mp hyk),
          ⟨b₁', by rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hb₁ ⊢; change b₁.1 + z - z ∈ _; rw [add_sub_cancel_right]; simpa using hb₁,
            (hconn_tr x' b₁').mpr (by
              have h1 : (⟨x'.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp x'.2)⟩ : {w : Site d // w ∈ translateRegion 0 (Box d n)}) = x := Subtype.ext (add_sub_cancel_right x.1 z)
              have h2 : (⟨b₁'.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp b₁'.2)⟩ : {w : Site d // w ∈ translateRegion 0 (Box d n)}) = b₁ := Subtype.ext (add_sub_cancel_right b₁.1 z)
              rw [h1, h2]; exact hxb₁)⟩,
          ⟨b₂', by rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hb₂ ⊢; change b₂.1 + z - z ∈ _; rw [add_sub_cancel_right]; simpa using hb₂,
            (hconn_tr y' b₂').mpr (by
              have h1 : (⟨y'.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp y'.2)⟩ : {w : Site d // w ∈ translateRegion 0 (Box d n)}) = y := Subtype.ext (add_sub_cancel_right y.1 z)
              have h2 : (⟨b₂'.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp b₂'.2)⟩ : {w : Site d // w ∈ translateRegion 0 (Box d n)}) = b₂ := Subtype.ext (add_sub_cancel_right b₂.1 z)
              rw [h1, h2]; exact hyb₂)⟩,
          fun hc => hneq (by
            have h1 : (⟨x'.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp x'.2)⟩ : {w : Site d // w ∈ translateRegion 0 (Box d n)}) = x := Subtype.ext (add_sub_cancel_right x.1 z)
            have h2 : (⟨y'.1 - z, mem_translateRegion_iff.mpr (by simpa using mem_translateRegion_iff.mp y'.2)⟩ : {w : Site d // w ∈ translateRegion 0 (Box d n)}) = y := Subtype.ext (add_sub_cancel_right y.1 z)
            have := (hconn_tr x' y').mp hc; rwa [h1, h2] at this)⟩
    dsimp only
    by_cases h : eventU z k n hsub_n ω
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hx => h (hiff.mpr hx))]
  rw [hprob_eq]; exact hbound hsub₀ ξ₀ hξ₀_avoid

/-! ### 3. Deterministic greedy axial station chain -/

/-- One-axis greedy coordinate sequence from `a : ℤ` to `b : ℤ`.
- When `rem ≥ thresh` and `thresh / 4 ≤ s_max`, takes a big step `L (min s_max (rem / 4))`.
- Otherwise takes a residual step `min rem thresh`. -/
noncomputable def greedyAxisCoords (s_max thresh : ℕ) (L : ℕ → ℕ)
    (hL_pos : ∀ s, 1 ≤ L s) (hL_le : ∀ s, thresh / 4 ≤ s → s ≤ s_max → L s ≤ 4 * s) (ht_pos : 1 ≤ thresh)
    (a b : ℤ) : List ℤ :=
  if h : (b - a).natAbs = 0 then [a]
  else
    let rem := (b - a).natAbs
    let sgn : ℤ := if a ≤ b then 1 else -1
    let step : ℕ :=
      if thresh ≤ rem ∧ thresh / 4 ≤ s_max then L (min s_max (rem / 4))
      else min rem thresh
    have hstep_pos : 1 ≤ step := by
      dsimp only [step]; split_ifs with hbig
      · exact hL_pos _
      · exact le_min (by omega) ht_pos
    have hstep_le : step ≤ rem := by
      dsimp only [step]; split_ifs with hbig
      · have := hL_le (min s_max (rem / 4)) (by omega) (min_le_left _ _); omega
      · exact min_le_left _ _
    let a' := a + sgn * (step : ℤ)
    have hdec : (b - a').natAbs < rem := by
      dsimp only [a', sgn, rem]
      by_cases hab : a ≤ b
      · rw [ite_eq_left hab]; omega
      · rw [ite_eq_right hab]; omega
    a :: greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos a' b
termination_by (b - a).natAbs
decreasing_by exact hdec

lemma greedyAxisCoords_head (s_max thresh : ℕ) (L : ℕ → ℕ)
    (hL_pos : ∀ s, 1 ≤ L s) (hL_le : ∀ s, thresh / 4 ≤ s → s ≤ s_max → L s ≤ 4 * s) (ht_pos : 1 ≤ thresh) (a b : ℤ) :
    (greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos a b).head? = some a := by
  unfold greedyAxisCoords; split_ifs <;> rfl

lemma greedyAxisCoords_getLast (s_max thresh : ℕ) (L : ℕ → ℕ)
    (hL_pos : ∀ s, 1 ≤ L s) (hL_le : ∀ s, thresh / 4 ≤ s → s ≤ s_max → L s ≤ 4 * s) (ht_pos : 1 ≤ thresh) (a b : ℤ) :
    (greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos a b).getLast? = some b := by
  induction hrem : (b - a).natAbs using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    unfold greedyAxisCoords; by_cases h0 : (b - a).natAbs = 0
    · rw [dif_pos h0]; simp [show a = b by omega]
    · rw [dif_neg h0]
      set rem := (b - a).natAbs
      set step : ℕ := if thresh ≤ rem ∧ thresh / 4 ≤ s_max then L (min s_max (rem / 4)) else min rem thresh
      set sgn : ℤ := if a ≤ b then 1 else -1
      set a' := a + sgn * (step : ℤ)
      have hstep_pos : 1 ≤ step := by
        dsimp only [step]; split_ifs
        · exact hL_pos _
        · exact le_min (by omega) ht_pos
      have hstep_le : step ≤ rem := by
        dsimp only [step]; split_ifs
        · have := hL_le (min s_max (rem / 4)) (by omega) (min_le_left _ _); omega
        · exact min_le_left _ _
      have hdec : (b - a').natAbs < n := by
        rw [← hrem]; dsimp only [a', sgn, rem]
        by_cases hab : a ≤ b
        · rw [ite_eq_left hab]; omega
        · rw [ite_eq_right hab]; omega
      have hlast := ih _ hdec a' rfl
      have hne : greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos a' b ≠ [] := by
        intro he; rw [he] at hlast; simp at hlast
      rw [List.getLast?_cons, hlast]; simp [hne]

lemma greedyAxisCoords_mem_between (s_max thresh : ℕ) (L : ℕ → ℕ)
    (hL_pos : ∀ s, 1 ≤ L s) (hL_le : ∀ s, thresh / 4 ≤ s → s ≤ s_max → L s ≤ 4 * s) (ht_pos : 1 ≤ thresh) (a b : ℤ) :
    ∀ x ∈ greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos a b,
      min a b ≤ x ∧ x ≤ max a b := by
  induction hrem : (b - a).natAbs using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    intro x hx
    unfold greedyAxisCoords at hx; by_cases h0 : (b - a).natAbs = 0
    · rw [dif_pos h0] at hx; simp only [List.mem_singleton] at hx; subst hx
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · rw [dif_neg h0] at hx
      set rem := (b - a).natAbs
      set step : ℕ := if thresh ≤ rem ∧ thresh / 4 ≤ s_max then L (min s_max (rem / 4)) else min rem thresh
      set sgn : ℤ := if a ≤ b then 1 else -1
      set a' := a + sgn * (step : ℤ)
      have hstep_pos : 1 ≤ step := by
        dsimp only [step]; split_ifs
        · exact hL_pos _
        · exact le_min (by omega) ht_pos
      have hstep_le : step ≤ rem := by
        dsimp only [step]; split_ifs
        · have := hL_le (min s_max (rem / 4)) (by omega) (min_le_left _ _); omega
        · exact min_le_left _ _
      have hdec : (b - a').natAbs < n := by
        rw [← hrem]; dsimp only [a', sgn, rem]
        by_cases hab : a ≤ b
        · rw [ite_eq_left hab]; omega
        · rw [ite_eq_right hab]; omega
      rcases List.mem_cons.mp hx with rfl | htail
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · have hb := ih _ hdec a' rfl x htail
        have hbt : min a b ≤ a' ∧ a' ≤ max a b := by
          dsimp only [a', sgn, rem]
          by_cases hab : a ≤ b
          · rw [ite_eq_left hab]; omega
          · rw [ite_eq_right hab]; omega
        exact ⟨le_trans (le_min (min_le_left a b) (min_le_right a b))
                 (le_trans (le_min hbt.1 (min_le_right a b)) hb.1),
               le_trans hb.2 (max_le hbt.2 (le_max_right a b))⟩

lemma greedyAxisCoords_steps (s_max thresh : ℕ) (L : ℕ → ℕ)
    (hL_pos : ∀ s, 1 ≤ L s) (hL_le : ∀ s, thresh / 4 ≤ s → s ≤ s_max → L s ≤ 4 * s) (ht_pos : 1 ≤ thresh) (a b : ℤ) :
    (greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos a b).IsChain fun u v =>
      (∃ s : ℕ, thresh / 4 ≤ s ∧ s ≤ s_max ∧ (v - u).natAbs = L s) ∨
      (1 ≤ (v - u).natAbs ∧ (v - u).natAbs ≤ thresh) := by
  induction hrem : (b - a).natAbs using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    unfold greedyAxisCoords; by_cases h0 : (b - a).natAbs = 0
    · rw [dif_pos h0]; exact List.isChain_singleton a
    · rw [dif_neg h0]
      set rem := (b - a).natAbs
      set step : ℕ := if thresh ≤ rem ∧ thresh / 4 ≤ s_max then L (min s_max (rem / 4)) else min rem thresh
      set sgn : ℤ := if a ≤ b then 1 else -1
      set a' := a + sgn * (step : ℤ)
      have hstep_pos : 1 ≤ step := by
        dsimp only [step]; split_ifs
        · exact hL_pos _
        · exact le_min (by omega) ht_pos
      have hstep_le : step ≤ rem := by
        dsimp only [step]; split_ifs
        · have := hL_le (min s_max (rem / 4)) (by omega) (min_le_left _ _); omega
        · exact min_le_left _ _
      have hdec : (b - a').natAbs < n := by
        rw [← hrem]; dsimp only [a', sgn, rem]
        by_cases hab : a ≤ b
        · rw [ite_eq_left hab]; omega
        · rw [ite_eq_right hab]; omega
      have htail := ih _ hdec a' rfl
      have hhead := greedyAxisCoords_head s_max thresh L hL_pos hL_le ht_pos a' b
      have hstep_eq : (a' - a).natAbs = step := by
        dsimp only [a', sgn]
        by_cases hab : a ≤ b
        · rw [ite_eq_left hab]; omega
        · rw [ite_eq_right hab]; omega
      have hrel : (∃ s : ℕ, thresh / 4 ≤ s ∧ s ≤ s_max ∧ (a' - a).natAbs = L s) ∨
          (1 ≤ (a' - a).natAbs ∧ (a' - a).natAbs ≤ thresh) := by
        rw [hstep_eq]; dsimp only [step]; split_ifs with hbig
        · left; exact ⟨min s_max (rem / 4), le_min hbig.2 (Nat.div_le_div_right hbig.1), min_le_left _ _, rfl⟩
        · right; exact ⟨le_min (by omega) ht_pos, min_le_right _ _⟩
      cases hl : greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos a' b with
      | nil => rw [hl] at hhead; simp at hhead
      | cons hd tl =>
        rw [hl] at hhead htail; simp only [List.head?_cons, Option.some.injEq] at hhead
        dsimp only; rw [hl]
        rw [hhead] at htail ⊢
        exact List.isChain_cons_cons.mpr ⟨hrel, htail⟩

/-- Length bound for `greedyAxisCoords` in the small-`r` fallback regime (`s_max < thresh / 4`):
at most `2 + |b - a| / thresh` vertices. -/
lemma greedyAxisCoords_length_fallback (s_max thresh : ℕ) (L : ℕ → ℕ)
    (hL_pos : ∀ s, 1 ≤ L s) (hL_le : ∀ s, thresh / 4 ≤ s → s ≤ s_max → L s ≤ 4 * s) (ht_pos : 1 ≤ thresh)
    (hfall : s_max < thresh / 4) (a b : ℤ) :
    (greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos a b).length ≤ 2 + (b - a).natAbs / thresh := by
  induction hrem : (b - a).natAbs using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    unfold greedyAxisCoords; by_cases h0 : (b - a).natAbs = 0
    · rw [dif_pos h0]; simp only [List.length_singleton]; exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right 2 _)
    · rw [dif_neg h0]
      set rem := (b - a).natAbs
      set step : ℕ := if thresh ≤ rem ∧ thresh / 4 ≤ s_max then L (min s_max (rem / 4)) else min rem thresh
      set sgn : ℤ := if a ≤ b then 1 else -1
      set a' := a + sgn * (step : ℤ)
      have hnot : ¬ (thresh ≤ rem ∧ thresh / 4 ≤ s_max) := fun ⟨_, h⟩ => by omega
      have hstep_eq : step = min rem thresh := by dsimp only [step]; exact ite_eq_right hnot
      have hstep_pos : 1 ≤ step := by rw [hstep_eq]; exact le_min (by omega) ht_pos
      have hstep_le : step ≤ rem := by rw [hstep_eq]; exact min_le_left _ _
      have hdec : (b - a').natAbs < n := by
        rw [← hrem]; dsimp only [a', sgn, rem]
        by_cases hab : a ≤ b
        · rw [ite_eq_left hab]; omega
        · rw [ite_eq_right hab]; omega
      rw [List.length_cons]
      by_cases hle : rem ≤ thresh
      · have hzero : (b - a').natAbs = 0 := by
          have hst : step = rem := by rw [hstep_eq, min_eq_left hle]
          dsimp only [a', sgn, rem] at hst ⊢
          by_cases hab : a ≤ b
          · rw [ite_eq_left hab]; rw [hst]; omega
          · rw [ite_eq_right hab]; rw [hst]; omega
        have hlen1 : (greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos a' b).length = 1 := by
          unfold greedyAxisCoords; rw [dif_pos hzero]; rfl
        rw [hlen1]; exact Nat.le_add_right 2 _
      · have hstep_t : step = thresh := by rw [hstep_eq, min_eq_right (by omega)]
        have hrem' : (b - a').natAbs = rem - thresh := by
          dsimp only [a', sgn, rem] at hstep_t ⊢
          by_cases hab : a ≤ b
          · rw [ite_eq_left hab]; rw [hstep_t]; omega
          · rw [ite_eq_right hab]; rw [hstep_t]; omega
        have hih := ih _ hdec a' rfl
        rw [hrem'] at hih
        have hdiv : (rem - thresh) / thresh + 1 = rem / thresh := by
          have := Nat.add_div_right (rem - thresh) (show 0 < thresh by omega)
          rw [Nat.sub_add_cancel (by omega : thresh ≤ rem)] at this
          exact this.symm
        change (greedyAxisCoords s_max thresh L hL_pos hL_le ht_pos a' b).length + 1 ≤ 2 + n / thresh
        rw [← hrem, ← hdiv]; omega

/-- Length bound for `greedyAxisCoords` in the large-`r` regime (`thresh / 4 ≤ s_max`, `thresh ≥ 8`):
if `s / α ≤ L s` for all `s ∈ [thresh / 4, s_max]` with `α ≥ 1`, then
`length ≤ 3 + α * |b - a| / s_max + 16 * α * log (4 * s_max + 1)`. -/
lemma greedyAxisCoords_length_big (s_max thresh : ℕ) (L : ℕ → ℕ)
    (hL_pos : ∀ s, 1 ≤ L s) (hL_le : ∀ s, thresh / 4 ≤ s → s ≤ s_max → L s ≤ 4 * s) (ht8 : 8 ≤ thresh)
    (hs_lo : thresh / 4 ≤ s_max) {α : ℝ} (hα1 : 1 ≤ α)
    (hL_lb : ∀ s : ℕ, thresh / 4 ≤ s → s ≤ s_max → (s : ℝ) / α ≤ (L s : ℝ)) (a b : ℤ) :
    ((greedyAxisCoords s_max thresh L hL_pos hL_le (by omega) a b).length : ℝ) ≤
    3 + α * ((b - a).natAbs : ℝ) / (s_max : ℝ) + 16 * α * Real.log (4 * (s_max : ℝ) + 1) := by
  have hα0 : 0 < α := by linarith
  have hs_pos : (0 : ℝ) < (s_max : ℝ) := by exact_mod_cast (show 0 < s_max by omega)
  let Φ (rem : ℕ) : ℝ :=
    if rem < thresh then 1
    else if rem < 4 * s_max then 2 + 16 * α * Real.log ((rem : ℝ) + 1)
    else 2 + α * (rem : ℝ) / (s_max : ℝ) + 16 * α * Real.log (4 * (s_max : ℝ) + 1)
  have hclean : ((greedyAxisCoords s_max thresh L hL_pos hL_le (by omega) a b).length : ℝ) ≤
      1 + Φ (b - a).natAbs := by
    induction hrem : (b - a).natAbs using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      unfold greedyAxisCoords; by_cases h0 : (b - a).natAbs = 0
      · rw [dif_pos h0]; simp only [List.length_singleton, Nat.cast_one]
        dsimp only [Φ]; rw [ite_eq_left (by omega)]; norm_num
      · rw [dif_neg h0]
        set rem := (b - a).natAbs
        set step : ℕ := if thresh ≤ rem ∧ thresh / 4 ≤ s_max then L (min s_max (rem / 4)) else min rem thresh
        set sgn : ℤ := if a ≤ b then 1 else -1
        set a' := a + sgn * (step : ℤ)
        have hstep_pos : 1 ≤ step := by
          dsimp only [step]; split_ifs
          · exact hL_pos _
          · exact le_min (by omega) (by omega)
        have hstep_le : step ≤ rem := by
          dsimp only [step]; split_ifs
          · have := hL_le (min s_max (rem / 4)) (by omega) (min_le_left _ _); omega
          · exact min_le_left _ _
        have hrem' : (b - a').natAbs = rem - step := by
          dsimp only [a', sgn, rem]
          by_cases hab : a ≤ b
          · rw [ite_eq_left hab]; omega
          · rw [ite_eq_right hab]; omega
        have hdec : (b - a').natAbs < n := by rw [← hrem, hrem']; omega
        rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← hrem]
        change _ ≤ 1 + Φ rem
        by_cases hlt : rem < thresh
        · have hstep_eq : step = rem := by dsimp only [step]; rw [ite_eq_right (fun h => by omega), min_eq_left hlt.le]
          have h0' : (b - a').natAbs = 0 := by rw [hrem', hstep_eq, Nat.sub_self]
          have hlen1 : (greedyAxisCoords s_max thresh L hL_pos hL_le (by omega) a' b).length = 1 := by
            unfold greedyAxisCoords; rw [dif_pos h0']; rfl
          rw [hlen1, Nat.cast_one]; dsimp only [Φ]; rw [ite_eq_left hlt]
        · push Not at hlt
          have hih := ih _ hdec a' rfl
          by_cases hmid : rem < 4 * s_max
          · have hmin_eq : min s_max (rem / 4) = rem / 4 := min_eq_right (by omega)
            have hstep_eq : step = L (rem / 4) := by
              dsimp only [step]; rw [ite_eq_left ⟨hlt, hs_lo⟩, hmin_eq]
            have hstep_lb : (rem : ℝ) / (8 * α) ≤ (step : ℝ) := by
              have h1 := hL_lb (rem / 4) (Nat.div_le_div_right hlt) (by omega)
              rw [← hstep_eq] at h1
              have hdiv : (rem : ℝ) / 8 ≤ ((rem / 4 : ℕ) : ℝ) := by
                have hcr : (rem : ℝ) < 4 * (((rem / 4 : ℕ) : ℝ) + 1) := by
                  have hlt4 : rem < 4 * (rem / 4 + 1) := by
                    have := Nat.div_add_mod rem 4; have := Nat.mod_lt rem (by norm_num : 0 < 4); nlinarith
                  exact_mod_cast hlt4
                have hr8 : (8 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast (ht8.trans hlt)
                linarith
              calc (rem : ℝ) / (8 * α) = ((rem : ℝ) / 8) / α := by ring
                _ ≤ ((rem / 4 : ℕ) : ℝ) / α := div_le_div_of_nonneg_right hdiv hα0.le
                _ ≤ (step : ℝ) := h1
            have hlog_drop : 16 * α * Real.log (((rem - step : ℕ) : ℝ) + 1) + 1 ≤
                16 * α * Real.log ((rem : ℝ) + 1) := by
              have hratio : (((rem - step : ℕ) : ℝ) + 1) / ((rem : ℝ) + 1) ≤ 1 - 1 / (16 * α) := by
                rw [div_le_iff₀ (by positivity), Nat.cast_sub hstep_le]
                have hr_half : (rem : ℝ) + 1 ≤ 2 * (rem : ℝ) := by
                  have : (1 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast (by omega : 1 ≤ rem)
                  linarith
                have hsub : ((rem : ℝ) + 1) / (16 * α) ≤ (rem : ℝ) / (8 * α) := by
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
                have hmul_eq : (1 - 1 / (16 * α)) * ((rem : ℝ) + 1) = (rem : ℝ) + 1 - ((rem : ℝ) + 1) / (16 * α) := by ring
                linarith [hstep_lb, hsub, hmul_eq]
              have hln := Real.log_le_sub_one_of_pos (show 0 < (((rem - step : ℕ) : ℝ) + 1) / ((rem : ℝ) + 1) by positivity)
              rw [Real.log_div (by positivity) (by positivity)] at hln
              have h2 := mul_le_mul_of_nonneg_left (show Real.log (((rem - step : ℕ) : ℝ) + 1) - Real.log ((rem : ℝ) + 1) ≤ -(1 / (16 * α)) by linarith) (by positivity : 0 ≤ 16 * α)
              have hc : 16 * α * (-(1 / (16 * α))) = -1 := by field_simp [hα0.ne']
              rw [hc] at h2; linarith
            rw [hrem'] at hih
            by_cases hlt' : rem - step < thresh
            · have hΦ1 : Φ (rem - step) = 1 := by dsimp only [Φ]; rw [ite_eq_left hlt']
              have hΦ2 : Φ rem = 2 + 16 * α * Real.log ((rem : ℝ) + 1) := by
                dsimp only [Φ]; rw [ite_eq_right (not_lt.mpr hlt), ite_eq_left hmid]
              rw [hΦ1] at hih; rw [hΦ2]
              linarith [mul_nonneg (by positivity : 0 ≤ 16 * α)
                (Real.log_nonneg (show 1 ≤ (rem : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) rem]))]
            · have hmid' : rem - step < 4 * s_max := by omega
              have hΦ1 : Φ (rem - step) = 2 + 16 * α * Real.log (((rem - step : ℕ) : ℝ) + 1) := by
                dsimp only [Φ]; rw [ite_eq_right hlt', ite_eq_left hmid']
              have hΦ2 : Φ rem = 2 + 16 * α * Real.log ((rem : ℝ) + 1) := by
                dsimp only [Φ]; rw [ite_eq_right (not_lt.mpr hlt), ite_eq_left hmid]
              rw [hΦ1] at hih; rw [hΦ2]; linarith [hlog_drop]
          · push Not at hmid
            have hmin_eq : min s_max (rem / 4) = s_max := min_eq_left (by omega)
            have hstep_eq : step = L s_max := by
              dsimp only [step]; rw [ite_eq_left ⟨hlt, hs_lo⟩, hmin_eq]
            have hstep_lb : (s_max : ℝ) / α ≤ (step : ℝ) := by rw [hstep_eq]; exact hL_lb s_max hs_lo le_rfl
            have hdrop : α * ((rem - step : ℕ) : ℝ) / (s_max : ℝ) + 1 ≤ α * (rem : ℝ) / (s_max : ℝ) := by
              rw [Nat.cast_sub hstep_le]
              have h1 := mul_le_mul_of_nonneg_left hstep_lb (show 0 ≤ α / (s_max : ℝ) by positivity)
              have hc : α / (s_max : ℝ) * ((s_max : ℝ) / α) = 1 := by field_simp [hα0.ne', hs_pos.ne']
              rw [hc] at h1
              have hL : α * ((rem : ℝ) - (step : ℝ)) / (s_max : ℝ) = α * (rem : ℝ) / (s_max : ℝ) - α / (s_max : ℝ) * (step : ℝ) := by ring
              linarith
            rw [hrem'] at hih
            by_cases hlt' : rem - step < thresh
            · have hΦ1 : Φ (rem - step) = 1 := by dsimp only [Φ]; rw [ite_eq_left hlt']
              have hΦ2 : Φ rem = 2 + α * (rem : ℝ) / (s_max : ℝ) + 16 * α * Real.log (4 * (s_max : ℝ) + 1) := by
                dsimp only [Φ]; rw [ite_eq_right (not_lt.mpr hlt), ite_eq_right (not_lt.mpr hmid)]
              rw [hΦ1] at hih; rw [hΦ2]
              linarith [mul_nonneg (by positivity : 0 ≤ 16 * α)
                (Real.log_nonneg (show 1 ≤ 4 * (s_max : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) s_max])),
                show 0 ≤ α * (rem : ℝ) / (s_max : ℝ) by positivity]
            · by_cases hmid' : rem - step < 4 * s_max
              · have hΦ1 : Φ (rem - step) = 2 + 16 * α * Real.log (((rem - step : ℕ) : ℝ) + 1) := by
                  dsimp only [Φ]; rw [ite_eq_right hlt', ite_eq_left hmid']
                have hΦ2 : Φ rem = 2 + α * (rem : ℝ) / (s_max : ℝ) + 16 * α * Real.log (4 * (s_max : ℝ) + 1) := by
                  dsimp only [Φ]; rw [ite_eq_right (not_lt.mpr hlt), ite_eq_right (not_lt.mpr hmid)]
                rw [hΦ1] at hih; rw [hΦ2]
                have hlg := Real.log_le_log (by positivity : (0 : ℝ) < ((rem - step : ℕ) : ℝ) + 1)
                  (show ((rem - step : ℕ) : ℝ) + 1 ≤ 4 * (s_max : ℝ) + 1 by
                    have : rem - step + 1 ≤ 4 * s_max + 1 := by omega
                    exact_mod_cast this)
                have hrem_ge : 1 ≤ α * (rem : ℝ) / (s_max : ℝ) := by
                  rw [le_div_iff₀ hs_pos]
                  have hr : 4 * (s_max : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hmid
                  nlinarith
                linarith [mul_le_mul_of_nonneg_left hlg (by positivity : 0 ≤ 16 * α)]
              · have hΦ1 : Φ (rem - step) = 2 + α * ((rem - step : ℕ) : ℝ) / (s_max : ℝ) + 16 * α * Real.log (4 * (s_max : ℝ) + 1) := by
                  dsimp only [Φ]; rw [ite_eq_right hlt', ite_eq_right hmid']
                have hΦ2 : Φ rem = 2 + α * (rem : ℝ) / (s_max : ℝ) + 16 * α * Real.log (4 * (s_max : ℝ) + 1) := by
                  dsimp only [Φ]; rw [ite_eq_right (not_lt.mpr hlt), ite_eq_right (not_lt.mpr hmid)]
                rw [hΦ1] at hih; rw [hΦ2]; linarith [hdrop]
  have hΦ_le : Φ (b - a).natAbs ≤
      2 + α * ((b - a).natAbs : ℝ) / (s_max : ℝ) + 16 * α * Real.log (4 * (s_max : ℝ) + 1) := by
    dsimp only [Φ]
    have hlogS : 0 ≤ Real.log (4 * (s_max : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s_max])
    split_ifs with h1 h2
    · linarith [mul_nonneg (by positivity : 0 ≤ 16 * α) hlogS, show 0 ≤ α * ((b - a).natAbs : ℝ) / (s_max : ℝ) by positivity]
    · have hlg := Real.log_le_log (by positivity : (0 : ℝ) < ((b - a).natAbs : ℝ) + 1)
        (show ((b - a).natAbs : ℝ) + 1 ≤ 4 * (s_max : ℝ) + 1 by
          have : (b - a).natAbs + 1 ≤ 4 * s_max + 1 := by omega
          exact_mod_cast this)
      linarith [mul_le_mul_of_nonneg_left hlg (by positivity : 0 ≤ 16 * α), show 0 ≤ α * ((b - a).natAbs : ℝ) / (s_max : ℝ) by positivity]
    · exact le_rfl
  linarith [hclean, hΦ_le]

end FkSlab
