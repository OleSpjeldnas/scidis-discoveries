import FkSlab.Grid
import FkSlab.GoodSquare
import FkSlab.Case1Seed

/-!
# §6 Lemma `grid`, Free-Box Transfer, and §6.1 Good-Square Slab Lower Bound

This module completes the finite-volume formalization of §6 of `proof.tex`:
1. `hasArmR`, `armCapEvent`, `region_cond_wired_le`, `fk_arm_cap_bound` (`\eqref{cap}`):
   for any `R ≥ 0` with `wiredArmProb d R P q ≤ 1.05 * θ`, uniformly for all `t ∈ (0, P]`,
   all `Λ ⊇ B_{2n}`, and all ordinary boundary partitions `ξ` on `Λ` avoiding `B_{n+R} \ ∂B_{n+R}`,
   `φ^ξ_{Λ, t, q}(¬ armCapEvent n R θ) ≤ exp(-c * n^d)`.
2. `seedEvent_implies_armR` & `fine_centers_share_component`:
   adjacent fine centers (`G_n(κ) ∧ M_n`, `κ ≥ 0.7`) share a component in their union.
-/

namespace FkSlab

open FinGraph

/-! ### 1. Arm cap event `M_n` and `\eqref{cap}` -/

/-- A site `x` has an arm to distance `R` inside `x + B_R ⊆ Λ`. -/
def hasArmR {d : ℕ} (R : ℕ) (x : Site d) {Λ : Finset (Site d)}
    (hsub : translateRegion x (Box d R) ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
  hasArmAt x x R hsub ω

/-- Event `M_n` (§6): in every test ball `b` of `B_n`, at most `1.1 * θ * |b|` sites have
an `R`-arm inside their own `R`-box (for `Λ ⊇ B_{n + R}`). -/
def armCapEvent {d : ℕ} (n R : ℕ) (θ : ℝ) {Λ : Finset (Site d)}
    (hsub : Box d (n + R) ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
  ∀ (c : Site d) (r : ℕ), isTestBall n c r →
    (((translateRegion c (Box d r)).filter fun x =>
      @Decidable.decide (∃ hx : translateRegion x (Box d R) ⊆ Λ, hasArmR R x hx ω)
        (Classical.propDecidable _)).card : ℝ) ≤
    (11 / 10 : ℝ) * θ * ((translateRegion c (Box d r)).card : ℝ)

open scoped Classical in
/-- Every vertex of a `seedEvent n κ θ` component has an `R`-arm when `n ≥ 40 * R + 40` and `κ * θ > 0`. -/
lemma seedEvent_implies_armR {d n R : ℕ} {κ θ : ℝ} {Λ : Finset (Site d)}
    (hd : 0 < d) (hsub : Box d (n + R) ⊆ Λ) (hn : 40 * R + 40 ≤ n) (hpos : 0 < κ * θ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ})
    (hseed : seedEvent n κ θ ((Box_subset_Box_lat (Nat.le_add_right n R)).trans hsub) ω) :
    ∃ root : {x : Site d // x ∈ Box d n},
      (∀ (c : Site d) (r : ℕ), isTestBall n c r →
        κ * θ * ((translateRegion c (Box d r)).card : ℝ) ≤
        (((translateRegion c (Box d r)).filter fun x =>
          ∃ hx : x ∈ Box d n, (regionGraph (Box d n)).connRel freePartition
            (resRegionCfg ((Box_subset_Box_lat (Nat.le_add_right n R)).trans hsub) ω) root ⟨x, hx⟩).card : ℝ)) ∧
      (∀ x : {x : Site d // x ∈ Box d n},
        (regionGraph (Box d n)).connRel freePartition
          (resRegionCfg ((Box_subset_Box_lat (Nat.le_add_right n R)).trans hsub) ω) root x →
        ∀ hxR : translateRegion x.1 (Box d R) ⊆ Λ, hasArmR R x.1 hxR ω) := by
  classical
  obtain ⟨root, hroot⟩ := hseed
  refine ⟨root, hroot, fun x hxr hxR => ?_⟩
  let ax : Fin d := ⟨0, hd⟩
  let cPos : Site d := Function.update 0 ax ((n / 2 : ℕ) : ℤ)
  let cNeg : Site d := Function.update 0 ax (-((n / 2 : ℕ) : ℤ))
  have htb_pos : isTestBall n cPos (n / 10) := by
    refine ⟨?_, ?_, ?_⟩
    · have : (n : ℝ) ≤ 20 * ((n / 10 : ℕ) : ℝ) := by
        have := Nat.div_add_mod n 10; have := Nat.mod_lt n (by norm_num : 0 < 10)
        exact_mod_cast (by omega : n ≤ 20 * (n / 10))
      linarith
    · have : 10 * ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by have := Nat.div_mul_le_self n 10; omega : 10 * (n / 10) ≤ n)
      linarith
    · intro w hw; rw [mem_translateRegion_iff, mem_Box_iff] at hw; rw [mem_Box_iff]; intro j
      have := hw j; dsimp only [cPos] at this; simp only [Pi.sub_apply] at this
      by_cases hj : j = ax
      · subst hj; simp at this; constructor <;> omega
      · simp [hj] at this; constructor <;> omega
  have htb_neg : isTestBall n cNeg (n / 10) := by
    refine ⟨htb_pos.1, htb_pos.2.1, ?_⟩
    intro w hw; rw [mem_translateRegion_iff, mem_Box_iff] at hw; rw [mem_Box_iff]; intro j
    have := hw j; dsimp only [cNeg] at this; simp only [Pi.sub_apply] at this
    by_cases hj : j = ax
    · subst hj; simp at this; constructor <;> omega
    · simp [hj] at this; constructor <;> omega
  have hpos_ne : ((translateRegion cPos (Box d (n / 10))).filter fun y =>
      ∃ hy : y ∈ Box d n, (regionGraph (Box d n)).connRel freePartition
        (resRegionCfg ((Box_subset_Box_lat (Nat.le_add_right n R)).trans hsub) ω) root ⟨y, hy⟩).Nonempty := by
    apply Finset.card_pos.mp
    have hc : (0 : ℝ) < ((translateRegion cPos (Box d (n / 10))).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨cPos, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d _)⟩)
    exact Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (mul_pos hpos hc) (hroot cPos (n / 10) htb_pos))
  have hneg_ne : ((translateRegion cNeg (Box d (n / 10))).filter fun y =>
      ∃ hy : y ∈ Box d n, (regionGraph (Box d n)).connRel freePartition
        (resRegionCfg ((Box_subset_Box_lat (Nat.le_add_right n R)).trans hsub) ω) root ⟨y, hy⟩).Nonempty := by
    apply Finset.card_pos.mp
    have hc : (0 : ℝ) < ((translateRegion cNeg (Box d (n / 10))).card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨cNeg, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d _)⟩)
    exact Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (mul_pos hpos hc) (hroot cNeg (n / 10) htb_neg))
  obtain ⟨y1, hy1⟩ := hpos_ne; obtain ⟨y2, hy2⟩ := hneg_ne
  rcases Finset.mem_filter.mp hy1 with ⟨hy1b, hy1n, hy1r⟩
  rcases Finset.mem_filter.mp hy2 with ⟨hy2b, hy2n, hy2r⟩
  have hy1_ax : ((n / 2 : ℕ) : ℤ) - (n / 10 : ℕ) ≤ y1 ax := by
    have := (mem_Box_iff.mp (mem_translateRegion_iff.mp hy1b) ax).1; simp [cPos, Pi.sub_apply] at this; omega
  have hy2_ax : y2 ax ≤ -((n / 2 : ℕ) : ℤ) + (n / 10 : ℕ) := by
    have := (mem_Box_iff.mp (mem_translateRegion_iff.mp hy2b) ax).2; simp [cNeg, Pi.sub_apply] at this; omega
  have hfar : (y1 ∉ translateRegion x.1 (Box d R) ∧ (regionGraph (Box d n)).connRel freePartition
        (resRegionCfg ((Box_subset_Box_lat (Nat.le_add_right n R)).trans hsub) ω) x ⟨y1, hy1n⟩) ∨
      (y2 ∉ translateRegion x.1 (Box d R) ∧ (regionGraph (Box d n)).connRel freePartition
        (resRegionCfg ((Box_subset_Box_lat (Nat.le_add_right n R)).trans hsub) ω) x ⟨y2, hy2n⟩) := by
    by_cases h1 : y1 ∈ translateRegion x.1 (Box d R)
    · right; refine ⟨fun h2 => ?_, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxr) hy2r⟩
      have a := mem_Box_iff.mp (mem_translateRegion_iff.mp h1) ax
      have b := mem_Box_iff.mp (mem_translateRegion_iff.mp h2) ax
      simp only [Pi.sub_apply] at a b; omega
    · left; exact ⟨h1, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxr) hy1r⟩
  obtain ⟨y, hy_n, hy_out, hxy⟩ : ∃ (y : Site d) (hy : y ∈ Box d n),
      y ∉ translateRegion x.1 (Box d R) ∧
      (regionGraph (Box d n)).connRel freePartition
        (resRegionCfg ((Box_subset_Box_lat (Nat.le_add_right n R)).trans hsub) ω) x ⟨y, hy⟩ :=
    hfar.elim (fun h => ⟨y1, hy1n, h.1, h.2⟩) (fun h => ⟨y2, hy2n, h.1, h.2⟩)
  have hxy_Λ := connRel_resRegion_mono ((Box_subset_Box_lat (Nat.le_add_right n R)).trans hsub) ω hxy
  have hx_in : x.1 ∈ translateRegion x.1 (Box d R) := mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d R)
  let resR := resRegionCfg hxR ω
  let P (a b : {w : Site d // w ∈ Λ}) : Prop :=
    (∃ (ha : a.1 ∈ translateRegion x.1 (Box d R)) (hb : b.1 ∈ translateRegion x.1 (Box d R)),
      (regionGraph (translateRegion x.1 (Box d R))).connRel freePartition resR ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
    ((∀ ha : a.1 ∈ translateRegion x.1 (Box d R), ∃ w : {w : Site d // w ∈ translateRegion x.1 (Box d R)},
        w.1 ∈ innerBoundary (translateRegion x.1 (Box d R)) ∧
        (regionGraph (translateRegion x.1 (Box d R))).connRel freePartition resR ⟨a.1, ha⟩ w) ∧
     (∀ hb : b.1 ∈ translateRegion x.1 (Box d R), ∃ w : {w : Site d // w ∈ translateRegion x.1 (Box d R)},
        w.1 ∈ innerBoundary (translateRegion x.1 (Box d R)) ∧
        (regionGraph (translateRegion x.1 (Box d R))).connRel freePartition resR ⟨b.1, hb⟩ w))
  have hP : ∀ a b, (regionGraph Λ).connRel freePartition ω a b → P a b := by
    intro a b h; induction h with
    | rel u v huv =>
      rcases huv with rfl | ⟨e, he, hend⟩
      · by_cases hu : u.1 ∈ translateRegion x.1 (Box d R)
        · exact Or.inl ⟨hu, hu, Relation.EqvGen.refl _⟩
        · exact Or.inr ⟨fun h => (hu h).elim, fun h => (hu h).elim⟩
      · by_cases hu : u.1 ∈ translateRegion x.1 (Box d R) <;> by_cases hv : v.1 ∈ translateRegion x.1 (Box d R)
        · have heR : e.1 ∈ inducedEdges (translateRegion x.1 (Box d R)) := by
            rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · have hs : e.1.1 = u.1 := congrArg (fun z : {w // w ∈ Λ} => z.1) h1
              have hd' : stepPos e.1.1 e.1.2 = v.1 := congrArg (fun z : {w // w ∈ Λ} => z.1) h2
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hu, Finset.mem_univ _⟩, hd'.symm ▸ hv⟩
            · have hs : e.1.1 = v.1 := congrArg (fun z : {w // w ∈ Λ} => z.1) h2
              have hd' : stepPos e.1.1 e.1.2 = u.1 := congrArg (fun z : {w // w ∈ Λ} => z.1) h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs.symm ▸ hv, Finset.mem_univ _⟩, hd'.symm ▸ hu⟩
          refine Or.inl ⟨hu, hv, Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, heR⟩, he, ?_⟩)⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {w // w ∈ Λ} => z.1) h1),
              Subtype.ext (congrArg (fun z : {w // w ∈ Λ} => z.1) h2)⟩
          · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {w // w ∈ Λ} => z.1) h2),
              Subtype.ext (congrArg (fun z : {w // w ∈ Λ} => z.1) h1)⟩
        · refine Or.inr ⟨fun _ => ⟨⟨u.1, hu⟩, ?_, Relation.EqvGen.refl _⟩, fun h => (hv h).elim⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · have hs : e.1.1 = u.1 := congrArg (fun z : {w // w ∈ Λ} => z.1) h1
            have hd' : stepPos e.1.1 e.1.2 = v.1 := congrArg (fun z : {w // w ∈ Λ} => z.1) h2
            exact Finset.mem_filter.mpr ⟨hu, e.1.2, Or.inl (by rwa [hs] at hd' ▸ hv)⟩
          · have hs : e.1.1 = v.1 := congrArg (fun z : {w // w ∈ Λ} => z.1) h2
            have hd' : stepPos e.1.1 e.1.2 = u.1 := congrArg (fun z : {w // w ∈ Λ} => z.1) h1
            have hbk : Function.update u.1 e.1.2 (u.1 e.1.2 - 1) = v.1 := by
              funext j; dsimp only [stepPos] at hd'; by_cases hj : j = e.1.2
              · subst hj; rw [Function.update_self, ← hd', Function.update_self, hs]; ring
              · rw [Function.update_of_ne hj, ← hd', Function.update_of_ne hj, hs]
            exact Finset.mem_filter.mpr ⟨hu, e.1.2, Or.inr (hbk.symm ▸ hv)⟩
        · refine Or.inr ⟨fun h => (hu h).elim, fun _ => ⟨⟨v.1, hv⟩, ?_, Relation.EqvGen.refl _⟩⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · have hs : e.1.1 = u.1 := congrArg (fun z : {w // w ∈ Λ} => z.1) h1
            have hd' : stepPos e.1.1 e.1.2 = v.1 := congrArg (fun z : {w // w ∈ Λ} => z.1) h2
            have hbk : Function.update v.1 e.1.2 (v.1 e.1.2 - 1) = u.1 := by
              funext j; dsimp only [stepPos] at hd'; by_cases hj : j = e.1.2
              · subst hj; rw [Function.update_self, ← hd', Function.update_self, hs]; ring
              · rw [Function.update_of_ne hj, ← hd', Function.update_of_ne hj, hs]
            exact Finset.mem_filter.mpr ⟨hv, e.1.2, Or.inr (hbk.symm ▸ hu)⟩
          · have hs : e.1.1 = v.1 := congrArg (fun z : {w // w ∈ Λ} => z.1) h2
            have hd' : stepPos e.1.1 e.1.2 = u.1 := congrArg (fun z : {w // w ∈ Λ} => z.1) h1
            exact Finset.mem_filter.mpr ⟨hv, e.1.2, Or.inl (by rwa [hs] at hd' ▸ hu)⟩
        · exact Or.inr ⟨fun h => (hu h).elim, fun h => (hv h).elim⟩
    | refl u => by_cases hu : u.1 ∈ translateRegion x.1 (Box d R); exact Or.inl ⟨hu, hu, Relation.EqvGen.refl _⟩; exact Or.inr ⟨fun h => (hu h).elim, fun h => (hu h).elim⟩
    | symm _ _ _ ih => rcases ih with ⟨ha, hb, h⟩ | ⟨h1, h2⟩; exact Or.inl ⟨hb, ha, Relation.EqvGen.symm _ _ h⟩; exact Or.inr ⟨h2, h1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨ha, hb, h1⟩ | ⟨h1, h2⟩ <;> rcases ih2 with ⟨hb', hc, h2'⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨ha, hc, Relation.EqvGen.trans _ _ _ h1 h2'⟩
      · exact Or.inr ⟨fun _ => by obtain ⟨w, hw, hrw⟩ := h3 hb; exact ⟨w, hw, Relation.EqvGen.trans _ _ _ h1 hrw⟩, h4⟩
      · exact Or.inr ⟨h1, fun _ => by obtain ⟨w, hw, hrw⟩ := h2 hb'; exact ⟨w, hw, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2') hrw⟩⟩
      · exact Or.inr ⟨h1, h4⟩
  rcases hP _ _ hxy_Λ with ⟨_, hyR, _⟩ | ⟨h0, _⟩
  · exact (hy_out hyR).elim
  · exact ⟨hx_in, h0 hx_in⟩

/-- Conditional wired domination on a subbox `Λ₁ ⊆ Λ₂` when `ξ` avoids the interior `Λ₁ \ ∂Λ₁`:
for any increasing event `A` on `E(Λ₁)` and any event `B` depending only on `E(Λ₂) \ E(Λ₁)`,
`φ^ξ_{Λ₂, t, q}(A ∧ B) ≤ φ^1_{Λ₁, t, q}(A) * φ^ξ_{Λ₂, t, q}(B)`. -/
lemma region_cond_wired_le {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    (ξ : Setoid {x : Site d // x ∈ Λ₂})
    (hξ_avoid : ∀ u v : {x : Site d // x ∈ Λ₂}, ξ.r u v →
      u = v ∨ (u.1 ∉ Λ₁ \ innerBoundary Λ₁ ∧ v.1 ∉ Λ₁ \ innerBoundary Λ₁))
    {t q : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hq : 1 ≤ q)
    (A : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁} → Prop)
    (hA_inc : ∀ ω₁ ω₂, ω₁ ≤ ω₂ → A ω₁ → A ω₂)
    (B : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂} → Prop)
    (hB_ext : ∀ ω₁ ω₂, (∀ e : {e : LatticeEdge d // e ∈ inducedEdges Λ₂},
      e.1 ∉ inducedEdges Λ₁ → ω₁ e = ω₂ e) → (B ω₁ ↔ B ω₂)) :
    (regionGraph Λ₂).fkEventProb ξ t q (fun ω => A (resRegionCfg hsub ω) ∧ B ω) ≤
    (regionGraph Λ₁).fkEventProb (wiredPartition Λ₁) t q A *
    (regionGraph Λ₂).fkEventProb ξ t q B := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let E₂ := {e : LatticeEdge d // e ∈ inducedEdges Λ₂}
  let E₁ := {e : LatticeEdge d // e ∈ inducedEdges Λ₁}
  let E_ext := {e : LatticeEdge d // e ∈ inducedEdges Λ₂ \ inducedEdges Λ₁}
  let splitCfg : Config E₂ ≃ Config E₁ × Config E_ext :=
    { toFun := fun ω => (resRegionCfg hsub ω, fun e => ω ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)
      invFun := fun p e =>
        if h : e.1 ∈ inducedEdges Λ₁ then p.1 ⟨e.1, h⟩
        else p.2 ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
      left_inv := fun ω => by funext e; dsimp only [resRegionCfg]; split_ifs <;> rfl
      right_inv := fun ⟨ω1, ω2⟩ => by
        ext e
        · dsimp only [resRegionCfg]; rw [dif_pos e.2]
        · dsimp only; rw [dif_neg (Finset.mem_sdiff.mp e.2).2] }
  let combine (ω1 : Config E₁) (ω2 : Config E_ext) : Config E₂ := splitCfg.symm (ω1, ω2)
  have hcond : ∀ ω2 : Config E_ext,
      (∑ ω1 : Config E₁, if A ω1 then (regionGraph Λ₂).fkProb ξ t q (combine ω1 ω2) else 0) ≤
      (regionGraph Λ₁).fkEventProb (wiredPartition Λ₁) t q A *
      (∑ ω1 : Config E₁, (regionGraph Λ₂).fkProb ξ t q (combine ω1 ω2)) := by
    intro ω2
    let ω0 : Config E₂ := combine (fun _ => false) ω2
    let ξ_ext : Setoid {x : Site d // x ∈ Λ₁} :=
      { r := fun a b => (regionGraph Λ₂).connRel ξ ω0 ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩
        iseqv :=
          { refl := fun _ => Relation.EqvGen.refl _
            symm := fun h => Relation.EqvGen.symm _ _ h
            trans := fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2 } }
    -- `ξ_ext ≤ wiredPartition Λ₁` because any path from `a ∈ Λ₁` in `ω0` (outside `E₁`) can only leave `a` at `∂Λ₁`.
    have hξ_le : ξ_ext ≤ wiredPartition Λ₁ := by
      intro a b hab
      by_cases heq : a = b
      · exact Or.inl heq
      · right
        have hstep : ∀ u v : {x : Site d // x ∈ Λ₂}, (regionGraph Λ₂).connRel ξ ω0 u v →
            u = v ∨ (u.1 ∉ Λ₁ \ innerBoundary Λ₁ ∧ v.1 ∉ Λ₁ \ innerBoundary Λ₁) := by
          intro u v h; induction h with
          | rel p q hpq =>
            rcases hpq with hr | ⟨e, he, hend⟩
            · exact hξ_avoid p q hr
            · right
              have he_not1 : e.1 ∉ inducedEdges Λ₁ := by
                intro hm
                have : ω0 e = false := by
                  dsimp only [ω0, combine, splitCfg]; simp [hm]
                rw [this] at he; cases he
              have hnot_int : ∀ w : {x : Site d // x ∈ Λ₂},
                  (e.1.1 = w.1 ∨ stepPos e.1.1 e.1.2 = w.1) →
                  w.1 ∉ Λ₁ \ innerBoundary Λ₁ := by
                intro w hw hmem
                rcases Finset.mem_sdiff.mp hmem with ⟨hw1, hwnb⟩
                have hother : e.1.1 ∈ Λ₁ ∧ stepPos e.1.1 e.1.2 ∈ Λ₁ := by
                  rcases hw with hs | hd'
                  · constructor
                    · exact hs.symm ▸ hw1
                    · by_contra hno
                      exact hwnb (Finset.mem_filter.mpr ⟨hw1, e.1.2, Or.inl (hs ▸ hno)⟩)
                  · constructor
                    · by_contra hno
                      have hbk : Function.update w.1 e.1.2 (w.1 e.1.2 - 1) = e.1.1 := by
                        funext j; dsimp only [stepPos] at hd'; by_cases hj : j = e.1.2
                        · subst hj; rw [Function.update_self, ← hd', Function.update_self]; ring
                        · rw [Function.update_of_ne hj, ← hd', Function.update_of_ne hj]
                      exact hwnb (Finset.mem_filter.mpr ⟨hw1, e.1.2, Or.inr (hbk.symm ▸ hno)⟩)
                    · exact hd'.symm ▸ hw1
                exact he_not1 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hother.1, Finset.mem_univ _⟩, hother.2⟩)
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨hnot_int p (Or.inl (by simpa [regionGraph] using congrArg Subtype.val h1)),
                  hnot_int q (Or.inr (by simpa [regionGraph] using congrArg Subtype.val h2))⟩
              · exact ⟨hnot_int p (Or.inr (by simpa [regionGraph] using congrArg Subtype.val h2)),
                  hnot_int q (Or.inl (by simpa [regionGraph] using congrArg Subtype.val h1))⟩
          | refl _ => exact Or.inl rfl
          | symm _ _ _ ih => exact ih.elim (fun e => Or.inl e.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
          | trans _ _ _ _ _ i1 i2 =>
            rcases i1 with rfl | ⟨h1, _⟩
            · exact i2
            · rcases i2 with rfl | ⟨_, h2⟩
              · exact Or.inr ⟨h1, by assumption⟩
              · exact Or.inr ⟨h1, h2⟩
        rcases hstep ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩ hab with h | ⟨h1, h2⟩
        · exact (heq (Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Λ₂} => z.1) h))).elim
        · exact ⟨by by_contra hn; exact h1 (Finset.mem_sdiff.mpr ⟨a.2, hn⟩),
            by by_contra hn; exact h2 (Finset.mem_sdiff.mpr ⟨b.2, hn⟩)⟩
    -- Component count splits as `compCount ξ (combine ω1 ω2) = compCount ξ_ext ω1 + C_ext(ω2)`.
    have hconn_iff : ∀ (ω1 : Config E₁) (u v : {x : Site d // x ∈ Λ₁}),
        (regionGraph Λ₂).connRel ξ (combine ω1 ω2) ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ ↔
        (regionGraph Λ₁).connRel ξ_ext ω1 u v := by
      intro ω1 u v; constructor
      · intro h
        -- Induct on `ω1`'s open edges via `hconn_gen`!
        let P (a b : {x : Site d // x ∈ Λ₂}) : Prop :=
          (regionGraph Λ₂).connRel ξ ω0 a b ∨
          ∃ (p q : {x : Site d // x ∈ Λ₁}),
            (regionGraph Λ₂).connRel ξ ω0 a ⟨p.1, hsub p.2⟩ ∧
            (regionGraph Λ₁).connRel ξ_ext ω1 p q ∧
            (regionGraph Λ₂).connRel ξ ω0 ⟨q.1, hsub q.2⟩ b
        have hP : ∀ a b, (regionGraph Λ₂).connRel ξ (combine ω1 ω2) a b → P a b := by
          intro a b hr; induction hr with
          | rel x y hxy =>
            rcases hxy with hξ | ⟨e, he, hend⟩
            · exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl hξ))
            · by_cases he1 : e.1 ∈ inducedEdges Λ₁
              · have hs : e.1.1 ∈ Λ₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).1
                have hd' : stepPos e.1.1 e.1.2 ∈ Λ₁ := (Finset.mem_filter.mp he1).2
                have hω1 : ω1 ⟨e.1, he1⟩ = true := by dsimp only [combine, splitCfg] at he; simpa [he1] using he
                rcases hend with ⟨hx, hy⟩ | ⟨hx, hy⟩
                · exact Or.inr ⟨⟨e.1.1, hs⟩, ⟨stepPos e.1.1 e.1.2, hd'⟩,
                    hx.symm ▸ Relation.EqvGen.refl _,
                    Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he1⟩, hω1, Or.inl ⟨rfl, rfl⟩⟩),
                    hy.symm ▸ Relation.EqvGen.refl _⟩
                · exact Or.inr ⟨⟨stepPos e.1.1 e.1.2, hd'⟩, ⟨e.1.1, hs⟩,
                    hy.symm ▸ Relation.EqvGen.refl _,
                    Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he1⟩, hω1, Or.inr ⟨rfl, rfl⟩⟩),
                    hx.symm ▸ Relation.EqvGen.refl _⟩
              · have hω0 : ω0 e = true := by dsimp only [ω0, combine, splitCfg] at he ⊢; simpa [he1] using he
                exact Or.inl (Relation.EqvGen.rel _ _ (Or.inr ⟨e, hω0, hend⟩))
          | refl _ => exact Or.inl (Relation.EqvGen.refl _)
          | symm _ _ _ ih =>
            rcases ih with h0 | ⟨p, q, h1, h2, h3⟩
            · exact Or.inl (Relation.EqvGen.symm _ _ h0)
            · exact Or.inr ⟨q, p, Relation.EqvGen.symm _ _ h3, Relation.EqvGen.symm _ _ h2, Relation.EqvGen.symm _ _ h1⟩
          | trans _ _ _ _ _ i1 i2 =>
            rcases i1 with h01 | ⟨p1, q1, h11, h12, h13⟩ <;> rcases i2 with h02 | ⟨p2, q2, h21, h22, h23⟩
            · exact Or.inl (Relation.EqvGen.trans _ _ _ h01 h02)
            · exact Or.inr ⟨p2, q2, Relation.EqvGen.trans _ _ _ h01 h21, h22, h23⟩
            · exact Or.inr ⟨p1, q1, h11, h12, Relation.EqvGen.trans _ _ _ h13 h02⟩
            · have hq1p2 : ξ_ext.r q1 p2 := Relation.EqvGen.trans _ _ _ h13 h21
              exact Or.inr ⟨p1, q2, h11,
                Relation.EqvGen.trans _ _ _ h12 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hq1p2)) h22),
                h23⟩
        rcases hP _ _ h with h0 | ⟨p, q, h1, h2, h3⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl h0)
        · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl h1))
            (Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.rel _ _ (Or.inl h3)))
      · intro h; induction h with
        | rel x y hxy =>
          rcases hxy with hr | ⟨e, he, hend⟩
          · exact connRel_mono_cfg _ ξ (fun e' he' => by
              dsimp only [ω0, combine, splitCfg, Equiv.symm_mk, Equiv.coe_fn_mk] at he' ⊢
              by_cases h1 : e'.1 ∈ inducedEdges Λ₁
              · rw [dite_eq_left h1] at he'; cases he'
              · rw [dite_eq_right h1] at he' ⊢; exact he') hr
          · have he2 : e.1 ∈ inducedEdges Λ₂ := by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
              rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd'⟩
            have hω : combine ω1 ω2 ⟨e.1, he2⟩ = true := by
              dsimp only [combine, splitCfg, Equiv.symm_mk, Equiv.coe_fn_mk]
              rw [dite_eq_left e.2]; exact he
            refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he2⟩, hω, ?_⟩)
            rcases hend with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Λ₁} => z.1) hx),
                Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Λ₁} => z.1) hy)⟩
            · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Λ₁} => z.1) hx),
                Subtype.ext (congrArg (fun z : {x : Site d // x ∈ Λ₁} => z.1) hy)⟩
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    let Q_ext := (Finset.univ : Finset (Quotient (connSetoid (regionGraph Λ₂) ξ ω0))).filter
      (fun c => ¬ ∃ u : {x : Site d // x ∈ Λ₁}, Quotient.mk _ ⟨u.1, hsub u.2⟩ = c)
    have hcomp_eq : ∀ ω1 : Config E₁,
        (regionGraph Λ₂).compCount ξ (combine ω1 ω2) =
        (regionGraph Λ₁).compCount ξ_ext ω1 + Q_ext.card := by
      intro ω1
      let Q₁ := Quotient (connSetoid (regionGraph Λ₁) ξ_ext ω1)
      let Q₂ := Quotient (connSetoid (regionGraph Λ₂) ξ (combine ω1 ω2))
      have hω0_le : ω0 ≤ combine ω1 ω2 := fun e' he' => by
        dsimp only [ω0, combine, splitCfg, Equiv.symm_mk, Equiv.coe_fn_mk] at he' ⊢
        by_cases h1 : e'.1 ∈ inducedEdges Λ₁
        · rw [dite_eq_left h1] at he'; cases he'
        · rw [dite_eq_right h1] at he' ⊢; exact he'
      let f_in : Q₁ → Q₂ := Quotient.lift (fun u => Quotient.mk _ ⟨u.1, hsub u.2⟩)
        (fun u v huv => Quotient.sound ((hconn_iff ω1 u v).mpr huv))
      let f_out : Q_ext → Q₂ := fun c => Quotient.lift (fun x => Quotient.mk _ x)
        (fun x y hxy => Quotient.sound (connRel_mono_cfg _ ξ hω0_le (by change (regionGraph Λ₂).connRel ξ ω0 x y at hxy; exact hxy))) c.1
      let f_sum : Q₁ ⊕ Q_ext → Q₂ := Sum.elim f_in f_out
      have hstep_all : ∀ x z, (regionGraph Λ₂).connRel ξ (combine ω1 ω2) x z →
          ((∃ p : {x : Site d // x ∈ Λ₁}, (regionGraph Λ₂).connRel ξ ω0 ⟨p.1, hsub p.2⟩ x) ↔
           (∃ p : {x : Site d // x ∈ Λ₁}, (regionGraph Λ₂).connRel ξ ω0 ⟨p.1, hsub p.2⟩ z)) := by
        intro x z hr; induction hr with
        | rel p q hpq =>
          rcases hpq with hξ | ⟨e, he, hend⟩
          · exact ⟨fun ⟨r, hr'⟩ => ⟨r, Relation.EqvGen.trans _ _ _ hr' (Relation.EqvGen.rel _ _ (Or.inl hξ))⟩,
              fun ⟨r, hr'⟩ => ⟨r, Relation.EqvGen.trans _ _ _ hr' (Relation.EqvGen.rel _ _ (Or.inl (ξ.symm hξ)))⟩⟩
          · by_cases he1 : e.1 ∈ inducedEdges Λ₁
            · have hs : e.1.1 ∈ Λ₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).1
              have hd' : stepPos e.1.1 e.1.2 ∈ Λ₁ := (Finset.mem_filter.mp he1).2
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨fun _ => ⟨⟨stepPos e.1.1 e.1.2, hd'⟩, by change (regionGraph Λ₂).connRel ξ ω0 _ q; rw [← h2]; exact Relation.EqvGen.refl _⟩,
                  fun _ => ⟨⟨e.1.1, hs⟩, by change (regionGraph Λ₂).connRel ξ ω0 _ p; rw [← h1]; exact Relation.EqvGen.refl _⟩⟩
              · exact ⟨fun _ => ⟨⟨e.1.1, hs⟩, by change (regionGraph Λ₂).connRel ξ ω0 _ q; rw [← h1]; exact Relation.EqvGen.refl _⟩,
                  fun _ => ⟨⟨stepPos e.1.1 e.1.2, hd'⟩, by change (regionGraph Λ₂).connRel ξ ω0 _ p; rw [← h2]; exact Relation.EqvGen.refl _⟩⟩
            · have hω0 : ω0 e = true := by dsimp only [ω0, combine, splitCfg] at he ⊢; simpa [he1] using he
              exact ⟨fun ⟨r, hr'⟩ => ⟨r, Relation.EqvGen.trans _ _ _ hr' (Relation.EqvGen.rel _ _ (Or.inr ⟨e, hω0, hend⟩))⟩,
                fun ⟨r, hr'⟩ => ⟨r, Relation.EqvGen.trans _ _ _ hr' (Relation.EqvGen.rel _ _ (Or.inr ⟨e, hω0, hend.symm⟩))⟩⟩
        | refl _ => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
      have hbij : Function.Bijective f_sum := by
        constructor
        · rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) hab
          · induction a using Quotient.ind with
            | _ u =>
              induction b using Quotient.ind with
              | _ v => exact congrArg Sum.inl (Quotient.sound ((hconn_iff ω1 u v).mp (Quotient.exact hab)))
          · exfalso
            induction a using Quotient.ind with
            | _ u =>
              induction b using Quotient.ind with
              | _ y =>
                have hcr : (regionGraph Λ₂).connRel ξ (combine ω1 ω2) ⟨u.1, hsub u.2⟩ y := Quotient.exact hab
                obtain ⟨p, hp⟩ := (hstep_all _ _ hcr).mp ⟨u, Relation.EqvGen.refl _⟩
                exact (Finset.mem_filter.mp hb).2 ⟨p, Quotient.sound hp⟩
          · exfalso
            induction a using Quotient.ind with
            | _ y =>
              induction b using Quotient.ind with
              | _ u =>
                have hcr : (regionGraph Λ₂).connRel ξ (combine ω1 ω2) ⟨u.1, hsub u.2⟩ y :=
                  Relation.EqvGen.symm _ _ (Quotient.exact hab)
                obtain ⟨p, hp⟩ := (hstep_all _ _ hcr).mp ⟨u, Relation.EqvGen.refl _⟩
                exact (Finset.mem_filter.mp ha).2 ⟨p, Quotient.sound hp⟩
          · induction a using Quotient.ind with
            | _ x =>
              induction b using Quotient.ind with
              | _ y =>
                have hcr : (regionGraph Λ₂).connRel ξ (combine ω1 ω2) x y := Quotient.exact hab
                have hno_hit : ∀ z w, (regionGraph Λ₂).connRel ξ (combine ω1 ω2) z w →
                    (¬ ∃ p : {x : Site d // x ∈ Λ₁}, (regionGraph Λ₂).connRel ξ ω0 ⟨p.1, hsub p.2⟩ z) →
                    (regionGraph Λ₂).connRel ξ ω0 z w := by
                  intro z w hr; induction hr with
                  | rel p q hpq =>
                    intro hnz; rcases hpq with hξ | ⟨e, he, hend⟩
                    · exact Relation.EqvGen.rel _ _ (Or.inl hξ)
                    · by_cases he1 : e.1 ∈ inducedEdges Λ₁
                      · exfalso
                        have hs : e.1.1 ∈ Λ₁ := (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).1
                        have hd' : stepPos e.1.1 e.1.2 ∈ Λ₁ := (Finset.mem_filter.mp he1).2
                        rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
                        · exact hnz ⟨⟨e.1.1, hs⟩, by change (regionGraph Λ₂).connRel ξ ω0 _ p; rw [← h1]; exact Relation.EqvGen.refl _⟩
                        · exact hnz ⟨⟨stepPos e.1.1 e.1.2, hd'⟩, by change (regionGraph Λ₂).connRel ξ ω0 _ p; rw [← h2]; exact Relation.EqvGen.refl _⟩
                      · have hω0 : ω0 e = true := by dsimp only [ω0, combine, splitCfg] at he ⊢; simpa [he1] using he
                        exact Relation.EqvGen.rel _ _ (Or.inr ⟨e, hω0, hend⟩)
                  | refl _ => intro _; exact Relation.EqvGen.refl _
                  | symm _ _ hr' ih =>
                    intro hnz
                    exact Relation.EqvGen.symm _ _ (ih fun h => hnz ((hstep_all _ _ hr').mp h))
                  | trans _ _ _ _ _ i1 i2 =>
                    intro hnz
                    have h1 := i1 hnz
                    exact Relation.EqvGen.trans _ _ _ h1 (i2 fun ⟨p, hp⟩ => hnz ⟨p, Relation.EqvGen.trans _ _ _ hp (Relation.EqvGen.symm _ _ h1)⟩)
                have hnx : ¬ ∃ p : {x : Site d // x ∈ Λ₁}, (regionGraph Λ₂).connRel ξ ω0 ⟨p.1, hsub p.2⟩ x :=
                  fun ⟨p, hp⟩ => (Finset.mem_filter.mp ha).2 ⟨p, Quotient.sound hp⟩
                exact congrArg Sum.inr (Subtype.ext (Quotient.sound (hno_hit x y hcr hnx)))
        · intro q; induction q using Quotient.ind with
          | _ y =>
            by_cases hex : ∃ p : {x : Site d // x ∈ Λ₁}, (regionGraph Λ₂).connRel ξ ω0 ⟨p.1, hsub p.2⟩ y
            · obtain ⟨p, hp⟩ := hex
              exact ⟨Sum.inl (Quotient.mk _ p), Quotient.sound (connRel_mono_cfg _ ξ hω0_le hp)⟩
            · exact ⟨Sum.inr ⟨Quotient.mk _ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨p, hp⟩ => hex ⟨p, Quotient.exact hp⟩⟩⟩, rfl⟩
      unfold compCount
      have := Fintype.card_of_bijective hbij
      rw [Fintype.card_sum, Fintype.card_coe] at this
      exact this.symm
    -- Weight factorization!
    let c_ext : ℝ := t ^ (Finset.univ.filter (fun e : E_ext => ω2 e = true)).card *
      (1 - t) ^ (Finset.univ.filter (fun e : E_ext => ω2 e = false)).card *
      q ^ Q_ext.card
    have hc_pos : 0 < c_ext := by positivity
    have hwt_fac : ∀ ω1 : Config E₁,
        (regionGraph Λ₂).fkWeight ξ t q (combine ω1 ω2) =
        c_ext * (regionGraph Λ₁).fkWeight ξ_ext t q ω1 := by
      intro ω1; unfold fkWeight
      rw [hcomp_eq ω1, pow_add]
      have hcnt : ∀ b : Bool,
          (Finset.univ.filter fun e : E₂ => combine ω1 ω2 e = b).card =
          (Finset.univ.filter fun e : E₁ => ω1 e = b).card +
          (Finset.univ.filter fun e : E_ext => ω2 e = b).card := fun b => by
        let S1 := (Finset.univ.filter fun e : E₁ => ω1 e = b).image fun e =>
          (⟨e.1, by
            rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
            rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd'⟩⟩ : E₂)
        let S2 := (Finset.univ.filter fun e : E_ext => ω2 e = b).image fun e =>
          (⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ : E₂)
        have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun e h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨e1, _, he1⟩
          rcases Finset.mem_image.mp h2 with ⟨e2, _, he2⟩
          exact (Finset.mem_sdiff.mp e2.2).2 (by
            have : e2.1 = e1.1 := congrArg Subtype.val (he2.trans he1.symm)
            rw [this]; exact e1.2)
        have hunion : Finset.univ.filter (fun e : E₂ => combine ω1 ω2 e = b) = S1 ∪ S2 := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2, Finset.mem_image]
          by_cases h1 : e.1 ∈ inducedEdges Λ₁
          · constructor
            · intro he; left; refine ⟨⟨e.1, h1⟩, ?_, Subtype.ext rfl⟩
              dsimp only [combine, splitCfg, Equiv.symm_mk, Equiv.coe_fn_mk] at he; rwa [dite_eq_left h1] at he
            · rintro (⟨e1, he1, hEq⟩ | ⟨e2, _, hEq⟩)
              · dsimp only [combine, splitCfg, Equiv.symm_mk, Equiv.coe_fn_mk]; rw [dite_eq_left h1]
                have : (⟨e.1, h1⟩ : E₁) = e1 := Subtype.ext (congrArg (fun x : E₂ => x.1) hEq.symm)
                rwa [this]
              · exact ((Finset.mem_sdiff.mp e2.2).2 (by
                  have : e2.1 = e.1 := congrArg Subtype.val hEq; rwa [this])).elim
          · constructor
            · intro he; right; refine ⟨⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h1⟩⟩, ?_, Subtype.ext rfl⟩
              dsimp only [combine, splitCfg, Equiv.symm_mk, Equiv.coe_fn_mk] at he; rwa [dite_eq_right h1] at he
            · rintro (⟨e1, _, hEq⟩ | ⟨e2, he2, hEq⟩)
              · exact (h1 (by have : e1.1 = e.1 := congrArg Subtype.val hEq; rw [← this]; exact e1.2)).elim
              · dsimp only [combine, splitCfg, Equiv.symm_mk, Equiv.coe_fn_mk]; rw [dite_eq_right h1]
                have : (⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h1⟩⟩ : E_ext) = e2 := Subtype.ext (congrArg (fun x : E₂ => x.1) hEq.symm)
                rwa [this]
        have hinj1 : Set.InjOn (fun e : E₁ => (⟨e.1, by
            rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
            rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1, h2⟩, hsub hd'⟩⟩ : E₂))
            ↑(Finset.univ.filter fun e : E₁ => ω1 e = b) := fun a _ b' _ h =>
          Subtype.ext (congrArg (fun x : E₂ => x.1) h)
        have hinj2 : Set.InjOn (fun e : E_ext => (⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩ : E₂))
            ↑(Finset.univ.filter fun e : E_ext => ω2 e = b) := fun a _ b' _ h =>
          Subtype.ext (congrArg (fun x : E₂ => x.1) h)
        rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
      unfold openCount closedCount
      rw [hcnt true, hcnt false, pow_add, pow_add]; dsimp only [c_ext]; ring
    have hZ2_pos : 0 < (regionGraph Λ₂).fkZ ξ t q := (regionGraph Λ₂).fkZ_pos ξ ht0 ht1 hq0
    have hmono := (regionGraph Λ₁).fkEventProb_mono_param (ξ₁ := ξ_ext) (ξ₂ := wiredPartition Λ₁)
      hξ_le ht0.le le_rfl ht1.le hq hA_inc
    have hnum_eq : (∑ ω1 : Config E₁, if A ω1 then (regionGraph Λ₂).fkProb ξ t q (combine ω1 ω2) else 0) =
        (c_ext * (regionGraph Λ₁).fkZ ξ_ext t q / (regionGraph Λ₂).fkZ ξ t q) *
        (regionGraph Λ₁).fkEventProb ξ_ext t q A := by
      unfold fkProb fkEventProb
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω1 _ => ?_
      rw [hwt_fac ω1]
      have hZ1_ne : (regionGraph Λ₁).fkZ ξ_ext t q ≠ 0 := ((regionGraph Λ₁).fkZ_pos ξ_ext ht0 ht1 hq0).ne'
      have hprob1 : (regionGraph Λ₁).fkProb ξ_ext t q ω1 = (regionGraph Λ₁).fkWeight ξ_ext t q ω1 / (regionGraph Λ₁).fkZ ξ_ext t q := rfl
      by_cases hA1 : A ω1 <;> simp [hA1, hprob1] <;> field_simp [hZ1_ne, hZ2_pos.ne']
    have hden_eq : (∑ ω1 : Config E₁, (regionGraph Λ₂).fkProb ξ t q (combine ω1 ω2)) =
        c_ext * (regionGraph Λ₁).fkZ ξ_ext t q / (regionGraph Λ₂).fkZ ξ t q := by
      unfold fkProb fkZ; simp_rw [hwt_fac, ← Finset.sum_div, ← Finset.mul_sum]; ring
    rw [hnum_eq, hden_eq, mul_comm ((regionGraph Λ₁).fkEventProb (wiredPartition Λ₁) t q A)]
    exact mul_le_mul_of_nonneg_left hmono (div_nonneg (mul_nonneg (by positivity) ((regionGraph Λ₁).fkZ_pos ξ_ext ht0 ht1 hq0).le) hZ2_pos.le)
  -- Sum `hcond` over all `ω2 : Config E_ext` satisfying `B`.
  have hsum_eq : ∀ (P : Config E₂ → Prop),
      (regionGraph Λ₂).fkEventProb ξ t q P =
      ∑ ω2 : Config E_ext, ∑ ω1 : Config E₁, if P (combine ω1 ω2) then (regionGraph Λ₂).fkProb ξ t q (combine ω1 ω2) else 0 := by
    intro P; unfold fkEventProb
    rw [← Equiv.sum_comp splitCfg.symm, Fintype.sum_prod_type_right]
  rw [hsum_eq (fun ω => A (resRegionCfg hsub ω) ∧ B ω), hsum_eq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω2 _ => ?_
  have hB_const : ∀ ω1 : Config E₁, B (combine ω1 ω2) ↔ B (combine (fun _ => false) ω2) := fun ω1 =>
    hB_ext _ _ fun e he => by dsimp only [combine, splitCfg]; simp [he]
  by_cases hB : B (combine (fun _ => false) ω2)
  · refine (le_of_eq (Finset.sum_congr rfl fun ω1 _ => ?_)).trans
      ((hcond ω2).trans (mul_le_mul_of_nonneg_left (le_of_eq (Finset.sum_congr rfl fun ω1 _ => ?_))
        (Finset.sum_nonneg fun ω1 _ => by split_ifs <;> [exact (regionGraph Λ₁).fkProb_nonneg _ ht0.le ht1.le hq0 ω1; exact le_rfl])))
    · have hr : resRegionCfg hsub (combine ω1 ω2) = ω1 := by
        funext e; dsimp only [resRegionCfg, combine, splitCfg, Equiv.symm_mk, Equiv.coe_fn_mk]; rw [dite_eq_left e.2]
      by_cases hA : A ω1
      · have hAB : A (resRegionCfg hsub (combine ω1 ω2)) ∧ B (combine ω1 ω2) := ⟨hr.symm ▸ hA, (hB_const ω1).mpr hB⟩
        exact (ite_eq_left hAB).trans (ite_eq_left hA).symm
      · have hAB : ¬ (A (resRegionCfg hsub (combine ω1 ω2)) ∧ B (combine ω1 ω2)) := fun h => hA (hr ▸ h.1)
        exact (ite_eq_right hAB).trans (ite_eq_right hA).symm
    · exact (ite_eq_left ((hB_const ω1).mpr hB)).symm
  · have h1 : ∀ ω1 : Config E₁,
        @ite ℝ (A (resRegionCfg hsub (combine ω1 ω2)) ∧ B (combine ω1 ω2)) (Classical.propDecidable _)
          ((regionGraph Λ₂).fkProb ξ t q (combine ω1 ω2)) 0 = 0 := fun ω1 =>
      ite_eq_right (fun h => hB ((hB_const ω1).mp h.2))
    have h2 : ∀ ω1 : Config E₁,
        @ite ℝ (B (combine ω1 ω2)) (Classical.propDecidable _)
          ((regionGraph Λ₂).fkProb ξ t q (combine ω1 ω2)) 0 = 0 := fun ω1 =>
      ite_eq_right (mt (hB_const ω1).mp hB)
    exact (le_of_eq (Finset.sum_eq_zero fun ω1 _ => h1 ω1)).trans
      (le_of_eq (by rw [Finset.sum_eq_zero fun ω1 _ => h2 ω1, mul_zero]))

set_option maxHeartbeats 400000 in
/-- **Arm-cap exponential tail bound `\eqref{cap}` (§6)**:
if `wiredArmProb d R P q ≤ 1.05 * θ` (`0 < θ`, `0 < P < 1`, `1 ≤ q`), then setting
`c_kl = (1.1 * θ) * log(1.1 / 1.05) - 0.05 * θ > 0`, for ALL `t ∈ (0, P]`, ALL `n ≥ 40`,
ALL `Λ ⊇ B_{n + R}`, and ALL boundary partitions `ξ` on `Λ` avoiding every `x + (B_R \ ∂B_R)`
(`x ∈ B_n`),
`φ^ξ_{Λ, t, q}(¬ armCapEvent n R θ) ≤ |B_n| * (n + 1) * (2R + 3)^d * exp(-c_kl * (n / (20 * (2R + 3)) - 2)^d)`. -/
theorem fk_arm_cap_bound {d n R : ℕ} (hd : 0 < d) {θ t P q : ℝ}
    (hθ_pos : 0 < θ) (ht0 : 0 < t) (htP : t ≤ P) (hP1 : P < 1) (hq : 1 ≤ q)
    (hR_arm : wiredArmProb d R P q ≤ (105 / 100 : ℝ) * θ)
    {Λ : Finset (Site d)} (hsub : Box d (n + R) ⊆ Λ)
    (ξ : Setoid {w : Site d // w ∈ Λ})
    (hξ_avoid : ∀ x ∈ Box d n, ∀ u v : {w : Site d // w ∈ Λ}, ξ.r u v →
      u = v ∨
      (u.1 ∉ translateRegion x (Box d R) \ innerBoundary (translateRegion x (Box d R)) ∧
       v.1 ∉ translateRegion x (Box d R) \ innerBoundary (translateRegion x (Box d R)))) :
    let c_kl : ℝ := (11 / 10 : ℝ) * θ * Real.log ((11 / 10 : ℝ) / (105 / 100 : ℝ)) - (5 / 100 : ℝ) * θ
    let s_res : ℕ := 2 * R + 3
    let m_min : ℕ := n / (20 * s_res)
    (regionGraph Λ).fkEventProb ξ t q (fun ω => ¬ armCapEvent n R θ hsub ω) ≤
    ((Box d n).card : ℝ) * ((n + 1 : ℕ) : ℝ) * ((s_res : ℝ) ^ d) *
      Real.exp (-((max m_min 2 - 2 : ℕ) : ℝ) ^ d * c_kl) := by
  classical
  intro c_kl s_res m_min
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hp_pos : 0 < (105 / 100 : ℝ) * θ := by positivity
  have hp_lt_t : (105 / 100 : ℝ) * θ < (11 / 10 : ℝ) * θ := by linarith
  have hc_kl_pos : 0 < c_kl := by
    have hlog : Real.log ((11 / 10 : ℝ) / (105 / 100 : ℝ)) > 1 - (105 / 100 : ℝ) / (11 / 10 : ℝ) := by
      have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < (105 / 100 : ℝ) / (11 / 10 : ℝ) by norm_num) (by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num)] at this ⊢; linarith
    dsimp only [c_kl]
    have h1 : (11 / 10 : ℝ) * θ * (1 - (105 / 100 : ℝ) / (11 / 10 : ℝ)) = (5 / 100 : ℝ) * θ := by ring
    nlinarith [hlog, h1, hθ_pos]
  -- Helper: for any `x ∈ B_n`, `x + B_R ⊆ Λ`.
  have hxR_sub : ∀ x ∈ Box d n, translateRegion x (Box d R) ⊆ Λ := fun x hx w hw => by
    refine hsub (mem_Box_iff.mpr fun j => ?_)
    have h1 := mem_Box_iff.mp hx j
    have h2 := mem_Box_iff.mp (mem_translateRegion_iff.mp hw) j
    simp only [Pi.sub_apply] at h2; constructor <;> omega
  -- Helper: within any residue class `mod s_res`, distinct `R`-boxes are edge-disjoint and satisfy `hdom`!
  let armAt (x : Site d) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
    ∃ hx : translateRegion x (Box d R) ⊆ Λ, hasArmR R x hx ω
  have hdom_class : ∀ (S : Finset (Site d)), S ⊆ Box d n →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ j : Fin d, (2 * R + 3 : ℤ) ≤ (x j - y j).natAbs) →
      (regionGraph Λ).fkEventProb ξ t q (fun ω => ∀ x ∈ S, armAt x ω) ≤
      ((105 / 100 : ℝ) * θ) ^ S.card := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro _ _
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.card_empty, pow_zero]
      unfold fkEventProb; dsimp only
      simp only [ite_true]
      exact (regionGraph Λ).sum_fkProb_eq_one ξ ht0.le (htP.trans hP1.le) hq0 |>.le
    | @insert x S' hx ih =>
      intro hS hsep
      have hx_n : x ∈ Box d n := hS (Finset.mem_insert_self x S')
      have hS'_n : S' ⊆ Box d n := (Finset.subset_insert _ _).trans hS
      have hB_ext : ∀ ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges Λ},
          (∀ e, e.1 ∉ inducedEdges (translateRegion x (Box d R)) → ω₁ e = ω₂ e) →
          ((∀ y ∈ S', armAt y ω₁) ↔ (∀ y ∈ S', armAt y ω₂)) := by
        intro ω₁ ω₂ heq
        have hdisj : ∀ y ∈ S', ∀ e : LatticeEdge d,
            e ∈ inducedEdges (translateRegion y (Box d R)) →
            e ∉ inducedEdges (translateRegion x (Box d R)) := by
          intro y hy e he1 he2
          obtain ⟨j, hj⟩ := hsep x (Finset.mem_insert_self x S') y (Finset.mem_insert_of_mem hy)
            (fun h => hx (h ▸ hy))
          have h1 := mem_Box_iff.mp (mem_translateRegion_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).1) j
          have h2 := mem_Box_iff.mp (mem_translateRegion_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp he2).1).1) j
          simp only [Pi.sub_apply] at h1 h2; omega
        have hsame : ∀ y ∈ S', armAt y ω₁ ↔ armAt y ω₂ := fun y hy => by
          have hyR := hxR_sub y (hS'_n hy)
          have hres : resRegionCfg hyR ω₁ = resRegionCfg hyR ω₂ := funext fun e =>
            heq ⟨e.1, by
              rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
              rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyR h1, h2⟩, hyR hd'⟩⟩
              (hdisj y hy e.1 e.2)
          constructor
          · rintro ⟨_, u, w, hwb, hcr⟩; exact ⟨hyR, u, w, hwb, by rwa [← hres]⟩
          · rintro ⟨_, u, w, hwb, hcr⟩; exact ⟨hyR, u, w, hwb, by rwa [hres]⟩
        exact ⟨fun h y hy => (hsame y hy).mp (h y hy), fun h y hy => (hsame y hy).mpr (h y hy)⟩
      let A_x (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (translateRegion x (Box d R))}) : Prop :=
        ∃ (hx0 : x ∈ translateRegion x (Box d R))
          (y : {w : Site d // w ∈ translateRegion x (Box d R)}),
          y.1 ∈ innerBoundary (translateRegion x (Box d R)) ∧
          (regionGraph (translateRegion x (Box d R))).connRel freePartition ω ⟨x, hx0⟩ y
      have hAx_inc : ∀ ω₁ ω₂, ω₁ ≤ ω₂ → A_x ω₁ → A_x ω₂ := by
        rintro ω₁ ω₂ hle ⟨h1, y, h2, h3⟩; exact ⟨h1, y, h2, connRel_mono_cfg _ freePartition hle h3⟩
      have hcond := region_cond_wired_le (hxR_sub x hx_n) ξ (hξ_avoid x hx_n) ht0 (lt_of_le_of_lt htP hP1) hq
        A_x hAx_inc (fun ω => ∀ y ∈ S', armAt y ω) hB_ext
      have hrew : (regionGraph Λ).fkEventProb ξ t q (fun ω => ∀ y ∈ insert x S', armAt y ω) =
          (regionGraph Λ).fkEventProb ξ t q (fun ω => A_x (resRegionCfg (hxR_sub x hx_n) ω) ∧ ∀ y ∈ S', armAt y ω) := by
        unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
        have hiff : (∀ y ∈ insert x S', armAt y ω) ↔ (A_x (resRegionCfg (hxR_sub x hx_n) ω) ∧ ∀ y ∈ S', armAt y ω) := by
          constructor
          · intro h; exact ⟨let ⟨_, hax⟩ := h x (Finset.mem_insert_self x S'); hax, fun y hy => h y (Finset.mem_insert_of_mem hy)⟩
          · rintro ⟨hax, hS'⟩ y hy
            rcases Finset.mem_insert.mp hy with heq | hy'
            · rw [heq]; exact ⟨hxR_sub x hx_n, hax⟩
            · exact hS' y hy'
        by_cases h : ∀ y ∈ insert x S', armAt y ω
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      have hw_eq : (regionGraph (translateRegion x (Box d R))).fkEventProb
            (wiredPartition (translateRegion x (Box d R))) t q A_x = wiredArmProb d R t q := by
        refine (?_ : _ = (regionGraph (translateRegion x (Box d R))).fkEventProb
            (wiredPartition (translateRegion x (Box d R))) t q (fun ω =>
              ∃ y : {w : Site d // w ∈ translateRegion x (Box d R)},
                y.1 ∈ innerBoundary (translateRegion x (Box d R)) ∧
                (regionGraph (translateRegion x (Box d R))).connRel freePartition ω
                  ⟨x, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d R)⟩ y)).trans
          (wiredArmProb_eq_translate x R t q).symm
        unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
        have hx0 : x ∈ translateRegion x (Box d R) := mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d R)
        have hiff : A_x ω ↔ ∃ y : {w : Site d // w ∈ translateRegion x (Box d R)},
            y.1 ∈ innerBoundary (translateRegion x (Box d R)) ∧
            (regionGraph (translateRegion x (Box d R))).connRel freePartition ω ⟨x, hx0⟩ y :=
          ⟨fun ⟨_, y, h1, h2⟩ => ⟨y, h1, h2⟩, fun ⟨y, h1, h2⟩ => ⟨hx0, y, h1, h2⟩⟩
        by_cases h : A_x ω
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
      have hw_le : wiredArmProb d R t q ≤ (105 / 100 : ℝ) * θ :=
        (wiredArmProb_mono_p d R ht0.le htP hP1.le hq).trans hR_arm
      have ih' := ih hS'_n (fun a ha b hb hne =>
        hsep a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hne)
      rw [hrew, Finset.card_insert_of_notMem hx, pow_succ']
      have hP_nn : 0 ≤ (regionGraph Λ).fkEventProb ξ t q (fun ω => ∀ y ∈ S', armAt y ω) :=
        Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact (regionGraph Λ).fkProb_nonneg _ ht0.le (htP.trans hP1.le) hq0 ω; exact le_rfl]
      exact hcond.trans (by rw [hw_eq]; exact mul_le_mul hw_le ih' hP_nn (by positivity))
  -- Union bound over test balls `(c, r)` and residue classes `ρ : Fin d → Fin s_res`.
  let tbSet : Finset (Site d × ℕ) :=
    ((Box d n).product (Finset.range (n + 1))).filter (fun p => @Decidable.decide (isTestBall n p.1 p.2) (Classical.propDecidable _))
  let resSet : Finset (Fin d → Fin s_res) := Finset.univ
  have hcard_tb : (tbSet.card : ℝ) ≤ ((Box d n).card : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    have h1 := Finset.card_filter_le ((Box d n).product (Finset.range (n + 1))) (fun p => @Decidable.decide (isTestBall n p.1 p.2) (Classical.propDecidable _))
    rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range] at h1; exact_mod_cast h1
  have hcard_res : (resSet.card : ℝ) = (s_res : ℝ) ^ d := by
    rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]; push_cast; rfl
  let ballRes (c : Site d) (r : ℕ) (ρ : Fin d → Fin s_res) : Finset (Site d) :=
    (translateRegion c (Box d r)).filter fun x => ∀ j : Fin d, x j % (s_res : ℤ) = (ρ j : ℤ)
  let badRes (p : Site d × ℕ) (ρ : Fin d → Fin s_res) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
    (11 / 10 : ℝ) * θ * ((ballRes p.1 p.2 ρ).card : ℝ) ≤
    (((ballRes p.1 p.2 ρ).filter fun x => @Decidable.decide (armAt x ω) (Classical.propDecidable _)).card : ℝ)
  have hcov : ∀ ω, ¬ armCapEvent n R θ hsub ω →
      ∃ p ∈ tbSet, ∃ ρ ∈ resSet, badRes p ρ ω := by
    intro ω hnot; unfold armCapEvent at hnot; push Not at hnot
    obtain ⟨c, r, htb, hgt⟩ := hnot
    have hc_n : c ∈ Box d n := Box_subset_Box_lat (by omega : (9 * n) / 10 ≤ n)
      (htb.2.2 (mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d r)))
    have hr_le : r < n + 1 := by
      have : (r : ℝ) ≤ (n : ℝ) / 10 := htb.2.1
      have : r ≤ n := Nat.cast_le (α := ℝ).mp (by linarith [Nat.cast_nonneg (α := ℝ) n])
      omega
    have hp_mem : (c, r) ∈ tbSet := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc_n, Finset.mem_range.mpr hr_le⟩, decide_eq_true htb⟩
    by_contra hall; push Not at hall
    have hdisj : Set.PairwiseDisjoint (↑resSet : Set (Fin d → Fin s_res)) (ballRes c r) := by
      intro ρ1 _ ρ2 _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => hne ?_
      funext j; apply Fin.ext
      have a := (Finset.mem_filter.mp h1).2 j
      have b := (Finset.mem_filter.mp h2).2 j
      omega
    have hpart : resSet.biUnion (ballRes c r) = translateRegion c (Box d r) := by
      ext x; simp only [Finset.mem_biUnion, resSet, Finset.mem_univ, true_and, ballRes, Finset.mem_filter]; constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx; refine ⟨fun j => ⟨(x j % (s_res : ℤ)).toNat, by
          have hs0 : (0 : ℤ) < (s_res : ℤ) := by dsimp only [s_res]; omega
          have hnn := Int.emod_nonneg (x j) hs0.ne'
          have hlt := Int.emod_lt_of_pos (x j) hs0
          omega⟩, hx, fun j => by
          have hs0 : (0 : ℤ) < (s_res : ℤ) := by dsimp only [s_res]; omega
          have hnn := Int.emod_nonneg (x j) hs0.ne'
          dsimp only; omega⟩
    have hsum_card : ∑ ρ ∈ resSet, ((ballRes c r ρ).card : ℝ) = ((translateRegion c (Box d r)).card : ℝ) := by
      rw [← hpart, Finset.card_biUnion hdisj]; push_cast; rfl
    have hsum_arm : ∑ ρ ∈ resSet, (((ballRes c r ρ).filter fun x => @Decidable.decide (armAt x ω) (Classical.propDecidable _)).card : ℝ) =
        (((translateRegion c (Box d r)).filter fun x => @Decidable.decide (armAt x ω) (Classical.propDecidable _)).card : ℝ) := by
      have hd' : Set.PairwiseDisjoint (↑resSet : Set (Fin d → Fin s_res))
          (fun ρ => (ballRes c r ρ).filter fun x => @Decidable.decide (armAt x ω) (Classical.propDecidable _)) :=
        fun _ h1 _ h2 hne => (hdisj h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hp' : resSet.biUnion (fun ρ => (ballRes c r ρ).filter fun x => @Decidable.decide (armAt x ω) (Classical.propDecidable _)) =
          (translateRegion c (Box d r)).filter fun x => @Decidable.decide (armAt x ω) (Classical.propDecidable _) := by
        rw [← hpart, Finset.filter_biUnion]
      rw [← hp', Finset.card_biUnion hd']; push_cast; rfl
    have hle : ∑ ρ ∈ resSet, (((ballRes c r ρ).filter fun x => @Decidable.decide (armAt x ω) (Classical.propDecidable _)).card : ℝ) ≤
        ∑ ρ ∈ resSet, (11 / 10 : ℝ) * θ * ((ballRes c r ρ).card : ℝ) :=
      Finset.sum_le_sum fun ρ hρ => by
        have hnb := hall (c, r) hp_mem ρ hρ; dsimp only [badRes] at hnb; exact (lt_of_not_ge hnb).le
    rw [hsum_arm, ← Finset.mul_sum, hsum_card] at hle; linarith
  -- Bound each `badRes p ρ` via `Grid.fk_arm_cap_chernoff`.
  have hbad_bd : ∀ p ∈ tbSet, ∀ ρ ∈ resSet,
      (regionGraph Λ).fkEventProb ξ t q (badRes p ρ) ≤
      Real.exp (-((max m_min 2 - 2 : ℕ) : ℝ) ^ d * c_kl) := by
    intro p hp ρ _
    have htb : isTestBall n p.1 p.2 := decide_eq_true_eq.mp (Finset.mem_filter.mp hp).2
    let I := ballRes p.1 p.2 ρ
    have hI_sub : I ⊆ Box d n := fun x hx =>
      Box_subset_Box_lat (by omega : (9 * n) / 10 ≤ n) (htb.2.2 (Finset.mem_filter.mp hx).1)
    have hI_sep : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∃ j : Fin d, (2 * R + 3 : ℤ) ≤ (x j - y j).natAbs := by
      intro x hx y hy hne
      have hne_j : ∃ j : Fin d, x j ≠ y j := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j, hj⟩ := hne_j
      have hrx := (Finset.mem_filter.mp hx).2 j
      have hry := (Finset.mem_filter.mp hy).2 j
      refine ⟨j, ?_⟩
      have hdvd : ((s_res : ℤ) ∣ (x j - y j)) := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hrx, hry, sub_self, Int.zero_emod]
      rcases hdvd with ⟨k, hk⟩
      have hk0 : k ≠ 0 := fun h => hj (by rw [h, mul_zero] at hk; omega)
      have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
      have hna : (x j - y j).natAbs = s_res * k.natAbs := by
        rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
      have hle : s_res ≤ (x j - y j).natAbs := by rw [hna]; exact Nat.le_mul_of_pos_right s_res hk1
      have : (2 * R + 3 : ℕ) ≤ (x j - y j).natAbs := by dsimp only [s_res] at hle; exact hle
      exact_mod_cast this
    have hch := fk_arm_cap_chernoff (μ := (regionGraph Λ).fkProb ξ t q)
      (fun ω => (regionGraph Λ).fkProb_nonneg ξ ht0.le (htP.trans hP1.le) hq0 ω)
      I (fun x ω => armAt x ω) (p := (105 / 100 : ℝ) * θ) (t := (11 / 10 : ℝ) * θ)
      hp_pos hp_lt_t
      (fun S hSI => (le_of_eq (Finset.sum_congr rfl fun ω _ => by
        by_cases h : ∀ i ∈ S, armAt i ω
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h])).trans
        (hdom_class S (hSI.trans hI_sub) fun x hx y hy hne => hI_sep x (hSI hx) y (hSI hy) hne))
    have hcard_I : ((max m_min 2 - 2 : ℕ) : ℝ) ^ d ≤ (I.card : ℝ) := by
      by_cases hm2 : m_min ≤ 2
      · rw [show max m_min 2 - 2 = 0 by omega, Nat.cast_zero, zero_pow hd.ne']
        exact Nat.cast_nonneg _
      · push Not at hm2
        rw [show max m_min 2 - 2 = m_min - 2 by omega]
        -- Each axis interval `[p.1 j - p.2, p.1 j + p.2]` of length `2 * p.2 ≥ n / 10` contains `≥ m_min - 2` integers `≡ ρ j (mod s_res)`.
        let axI (j : Fin d) : Finset ℤ :=
          (Finset.Icc (p.1 j - (p.2 : ℤ)) (p.1 j + (p.2 : ℤ))).filter (fun a => a % (s_res : ℤ) = (ρ j : ℤ))
        have hax_lb : ∀ j : Fin d, m_min - 2 ≤ (axI j).card := fun j => by
          let lo : ℤ := p.1 j - (p.2 : ℤ)
          let q0 : ℤ := (lo - (ρ j : ℤ) + (s_res : ℤ) - 1) / (s_res : ℤ)
          let S_q : Finset ℤ := (Finset.range (m_min - 2)).image (fun k : ℕ => (ρ j : ℤ) + (s_res : ℤ) * (q0 + (k : ℤ)))
          have hsub_ax : S_q ⊆ axI j := by
            intro a ha; rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
            have hk_lt := Finset.mem_range.mp hk
            have hs0 : (0 : ℤ) < (s_res : ℤ) := by dsimp only [s_res]; omega
            have hmod : ((ρ j : ℤ) + (s_res : ℤ) * (q0 + (k : ℤ))) % (s_res : ℤ) = (ρ j : ℤ) := by
              rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (ρ j).isLt)]
            have hlo_le : lo ≤ (ρ j : ℤ) + (s_res : ℤ) * q0 := by
              have hdm := Int.emod_add_mul_ediv (lo - (ρ j : ℤ) + (s_res : ℤ) - 1) (s_res : ℤ)
              have hlt := Int.emod_lt_of_pos (lo - (ρ j : ℤ) + (s_res : ℤ) - 1) hs0
              dsimp only [q0]; nlinarith
            have hhi_le : (ρ j : ℤ) + (s_res : ℤ) * (q0 + (k : ℤ)) ≤ p.1 j + (p.2 : ℤ) := by
              have hdm := Int.emod_add_mul_ediv (lo - (ρ j : ℤ) + (s_res : ℤ) - 1) (s_res : ℤ)
              have hnn := Int.emod_nonneg (lo - (ρ j : ℤ) + (s_res : ℤ) - 1) hs0.ne'
              have hq_ub : (ρ j : ℤ) + (s_res : ℤ) * q0 ≤ lo + (s_res : ℤ) := by dsimp only [q0]; nlinarith
              have hm_le : (s_res : ℤ) * (m_min : ℤ) ≤ (n : ℤ) / 20 := by
                have h1 : 20 * (s_res * m_min) ≤ n := by
                  have := Nat.div_mul_le_self n (20 * s_res); dsimp only [m_min]; linarith
                exact_mod_cast (by omega : s_res * m_min ≤ n / 20)
              have hp2_ge : (n : ℤ) / 20 ≤ (p.2 : ℤ) := by
                have : (n : ℝ) / 20 ≤ (p.2 : ℝ) := htb.1
                have : n ≤ 20 * p.2 := Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
                omega
              have hsk : (s_res : ℤ) * (k : ℤ) ≤ (s_res : ℤ) * ((m_min : ℤ) - 2) :=
                mul_le_mul_of_nonneg_left (by omega) hs0.le
              dsimp only [lo] at hq_ub; linarith
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hhi_le⟩, hmod⟩
          have hinj : Set.InjOn (fun k : ℕ => (ρ j : ℤ) + (s_res : ℤ) * (q0 + (k : ℤ))) ↑(Finset.range (m_min - 2)) := by
            intro k1 _ k2 _ h; have hs0 : (s_res : ℤ) ≠ 0 := by dsimp only [s_res]; omega
            have : (s_res : ℤ) * (k1 : ℤ) = (s_res : ℤ) * (k2 : ℤ) := by linarith
            exact_mod_cast mul_left_cancel₀ hs0 this
          calc m_min - 2 = (Finset.range (m_min - 2)).card := (Finset.card_range _).symm
            _ = S_q.card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (axI j).card := Finset.card_le_card hsub_ax
        let prodI := ((Finset.univ : Finset (Fin d)).pi fun j => axI j).image (fun f j => f j (Finset.mem_univ j))
        have hprod_sub : prodI ⊆ I := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
          refine Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (mem_Box_iff.mpr fun j => ?_), fun j => ?_⟩
          · have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_pi.mp hf j (Finset.mem_univ j))).1
            simp only [Pi.sub_apply]; constructor <;> omega
          · exact (Finset.mem_filter.mp (Finset.mem_pi.mp hf j (Finset.mem_univ j))).2
        have hinjP : Set.InjOn (fun (f : ∀ j ∈ (Finset.univ : Finset (Fin d)), ℤ) (j : Fin d) => f j (Finset.mem_univ j))
            ↑((Finset.univ : Finset (Fin d)).pi fun j => axI j) := fun f _ g _ h => by
          funext j hj; exact congrFun h j
        have hc : (m_min - 2) ^ d ≤ I.card := by
          calc (m_min - 2) ^ d = ∏ _j : Fin d, (m_min - 2) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ j : Fin d, (axI j).card := Finset.prod_le_prod fun j _ => hax_lb j
            _ = prodI.card := by rw [Finset.card_image_of_injOn hinjP, Finset.card_pi]
            _ ≤ I.card := Finset.card_le_card hprod_sub
        exact_mod_cast hc
    have hch_eq : (regionGraph Λ).fkEventProb ξ t q (badRes p ρ) =
        ∑ ω, if (11 / 10 : ℝ) * θ * (I.card : ℝ) ≤ ((I.filter fun x => armAt x ω).card : ℝ) then
          (regionGraph Λ).fkProb ξ t q ω else 0 := by
      unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
      have hf : (I.filter fun x => @Decidable.decide (armAt x ω) (Classical.propDecidable _)) =
          I.filter (fun x => armAt x ω) := by ext x; simp
      have hcond_iff : badRes p ρ ω ↔
          (11 / 10 : ℝ) * θ * (I.card : ℝ) ≤ ((I.filter (fun x => armAt x ω)).card : ℝ) := by
        dsimp only [badRes]; change _ ≤ (((I.filter _).card : ℕ) : ℝ) ↔ _; rw [hf]
      by_cases h : badRes p ρ ω
      · exact (ite_eq_left h).trans (ite_eq_left (hcond_iff.mp h)).symm
      · exact (ite_eq_right h).trans (ite_eq_right (mt hcond_iff.mpr h)).symm
    rw [hch_eq]; refine hch.trans (Real.exp_le_exp.mpr ?_)
    have hrew : (11 / 10 : ℝ) * θ * Real.log ((11 / 10 : ℝ) * θ / ((105 / 100 : ℝ) * θ)) -
        ((11 / 10 : ℝ) * θ - (105 / 100 : ℝ) * θ) = c_kl := by
      dsimp only [c_kl]; rw [mul_div_mul_right _ _ hθ_pos.ne']; ring
    rw [hrew]; nlinarith [hcard_I, hc_kl_pos]
  -- Combine union bounds over `tbSet` and `resSet`.
  have hunion := fkEventProb_finset_union_le (regionGraph Λ) ξ ht0.le (htP.trans hP1.le) hq0
    (tbSet.product resSet) (fun q' ω => badRes q'.1 q'.2 ω)
  have hle_u : (regionGraph Λ).fkEventProb ξ t q (fun ω => ¬ armCapEvent n R θ hsub ω) ≤
      (regionGraph Λ).fkEventProb ξ t q (fun ω => ∃ q' ∈ tbSet.product resSet, badRes q'.1 q'.2 ω) := by
    unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
    have hnn := (regionGraph Λ).fkProb_nonneg ξ ht0.le (htP.trans hP1.le) hq0 ω
    by_cases h1 : ¬ armCapEvent n R θ hsub ω
    · obtain ⟨p, hp, ρ, hρ, hb⟩ := hcov ω h1
      rw [ite_eq_left h1, ite_eq_left ⟨(p, ρ), Finset.mem_product.mpr ⟨hp, hρ⟩, hb⟩]
    · rw [ite_eq_right h1]; split_ifs <;> linarith
  calc _ ≤ ∑ q' ∈ tbSet.product resSet, (regionGraph Λ).fkEventProb ξ t q (badRes q'.1 q'.2) := hle_u.trans hunion
    _ ≤ ∑ _q' ∈ tbSet.product resSet, Real.exp (-((max m_min 2 - 2 : ℕ) : ℝ) ^ d * c_kl) :=
        Finset.sum_le_sum fun q' hq' => hbad_bd q'.1 (Finset.mem_product.mp hq').1 q'.2 (Finset.mem_product.mp hq').2
    _ = ((tbSet.card : ℝ) * (resSet.card : ℝ)) * Real.exp (-((max m_min 2 - 2 : ℕ) : ℝ) ^ d * c_kl) := by
        rw [Finset.sum_const, Finset.product_eq_sprod, Finset.card_product, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((Box d n).card : ℝ) * ((n + 1 : ℕ) : ℝ) * ((s_res : ℝ) ^ d) *
          Real.exp (-((max m_min 2 - 2 : ℕ) : ℝ) ^ d * c_kl) := by
        rw [hcard_res]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_tb (by positivity)) (by positivity)

end FkSlab
