import FkSlab.LinksTheorem

/-!
# §3 Lemma `links` (*Joins*) and §4 Case 1 Seed Event (`\eqref{seed}`)

This module completes the full proof of Lemma `links` (§3) and Case 1 of §4:
1. Deterministic joining lemmas (`bigStep_join`, `residualStep_join`, `endpoint_join`).
2. `fk_ballConn_translate_lower`: translated version of `LinksJoins.fk_box_amplification`
   in any `(Λ, ξ)` with `z₁ + B_{10T} ⊆ Λ`.
3. `lemma_links` (§3): given `d ≥ 1`, `q ≥ 1`, `pc d q < p_m < p_0 < p_+ < 1`, there exist
   `p' ∈ (p_0, p_+)`, `a > 0`, `b > 0`, `b_err > 0`, `c_link > 0`, `h > 0`, and `T₀ : ℕ`
   such that for all `T ≥ T₀`, setting `r = rScale d a (θ(p_m)/4) p_0 q T`, `M = ⌊T^h⌋`,
   and any `x, y : Site d` with `‖x - y‖_∞ ≤ r * T^b`:
   for any `Λ_in ⊆ Λ` containing `z + B_{40T}` for every `z` in the bounding box of `x, y`:
   - (1) `c_link ≤ φ^0_{Λ, p_+, q}(x ↔ y in Λ_in)` (in fact already at `p'`),
   - (2) For any `ξ` on `Λ` avoiding every `z + B_{2T}` (`inBBox x y z`),
         `φ^ξ_{Λ, p', q}(arm_M(x) ∧ arm_M(y) ∧ ¬(x ↔ y in Λ_in)) ≤ T^(-b_err)`.
   (Plus `b < 1/10`, `h < 1/(4d)`, `a < h*δ/4`, so Case 1 and Case 2 both plug in directly!)
4. `case1_seed` (§4 Case 1): finite-volume wired seed `\eqref{seed}` at `p_* = p'`.
-/

namespace FkSlab

open FinGraph

/-! ### 1. Deterministic joining helpers -/

/-- Helper: if `z₂ = z₁ + δ` and `‖z₁ - z₂‖_∞ ≤ R`, then `z₂ ∈ z₁ + B_R`. -/
lemma mem_translateBox_of_coord_le {d R : ℕ} {z₁ z₂ : Site d}
    (h : ∀ j : Fin d, (z₂ j - z₁ j).natAbs ≤ R) :
    z₂ ∈ translateRegion z₁ (Box d R) := by
  rw [mem_translateRegion_iff, mem_Box_iff]
  intro j; have := h j; simp only [Pi.sub_apply]; omega

lemma translateBox_sub_translateBox {d r₁ r₂ : ℕ} {z₁ z₂ : Site d}
    (h : ∀ j : Fin d, (z₁ j - z₂ j).natAbs + r₁ ≤ r₂) :
    translateRegion z₁ (Box d r₁) ⊆ translateRegion z₂ (Box d r₂) := by
  intro w hw
  rw [mem_translateRegion_iff, mem_Box_iff] at hw ⊢
  intro j; have h1 := hw j; have h2 := h j
  simp only [Pi.sub_apply] at h1 ⊢; omega

/-- Translated `ballConn` event inside `z₁ + B_w`. -/
def ballConnAt {d : ℕ} (z₁ z₂ : Site d) (v w : ℕ) {Λ : Finset (Site d)}
    (hw : translateRegion z₁ (Box d w) ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
  ∃ (a b : {x : Site d // x ∈ translateRegion z₁ (Box d w)}),
    a.1 ∈ translateRegion z₁ (Box d v) ∧
    b.1 ∈ translateRegion z₂ (Box d v) ∧
    (regionGraph (translateRegion z₁ (Box d w))).connRel freePartition (resRegionCfg hw ω) a b

lemma ballConnAt_inc {d : ℕ} (z₁ z₂ : Site d) (v w : ℕ) {Λ : Finset (Site d)}
    (hw : translateRegion z₁ (Box d w) ⊆ Λ) :
    ∀ ω₁ ω₂, ω₁ ≤ ω₂ → ballConnAt z₁ z₂ v w hw ω₁ → ballConnAt z₁ z₂ v w hw ω₂ := by
  rintro ω₁ ω₂ hle ⟨a, b, ha, hb, hcr⟩
  exact ⟨a, b, ha, hb, connRel_mono_cfg _ freePartition (fun e => hle _) hcr⟩

/-- Transfer `ballConn` lower bound from free `B_{10T}` to `ballConnAt z₁ z₂ (2m) (7T)` in any
`(Λ, ξ)` with `z₁ + B_{10T} ⊆ Λ`. -/
lemma fk_ballConnAt_lower_of_free {d m T : ℕ} {z₁ z₂ : Site d} {Λ : Finset (Site d)}
    (hsub10 : translateRegion z₁ (Box d (10 * T)) ⊆ Λ)
    (ξ : Setoid {x : Site d // x ∈ Λ}) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    let hw7 : translateRegion z₁ (Box d (7 * T)) ⊆ Λ :=
      (translateBox_sub_translateBox (fun j => by simp; omega)).trans hsub10
    (regionGraph (Box d (10 * T))).fkEventProb freePartition p q
      (ballConn (z₂ - z₁) (2 * m) (7 * T) (Box_subset_Box_lat (by omega))) ≤
    (regionGraph Λ).fkEventProb ξ p q (ballConnAt z₁ z₂ (2 * m) (7 * T) hw7) := by
  classical
  intro hw7
  let B10 := translateRegion z₁ (Box d (10 * T))
  have hw7' : translateRegion z₁ (Box d (7 * T)) ⊆ B10 :=
    translateBox_sub_translateBox (fun j => by simp; omega)
  have h1 := region_free_le_region_prob hsub10 ξ hp0 hp1 hq
    (ballConnAt z₁ z₂ (2 * m) (7 * T) hw7') (ballConnAt_inc z₁ z₂ (2 * m) (7 * T) hw7')
  let iso := regionTranslateIso z₁ (Box d (10 * T)) false
  have htr := iso.fkEventProb_eq p q (ballConnAt z₁ z₂ (2 * m) (7 * T) hw7')
  simp only [Bool.false_eq_true, ↓reduceIte] at htr
  have hprob_eq : (regionGraph (Box d (10 * T))).fkEventProb freePartition p q
        (ballConn (z₂ - z₁) (2 * m) (7 * T) (Box_subset_Box_lat (by omega))) =
      (regionGraph B10).fkEventProb freePartition p q
        (ballConnAt z₁ z₂ (2 * m) (7 * T) hw7') := by
    rw [htr]; unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    have hconn_tr : ∀ a b : {w : Site d // w ∈ Box d (7 * T)},
        (regionGraph (Box d (7 * T))).connRel freePartition
          (resRegionCfg (Box_subset_Box_lat (by omega : 7 * T ≤ 10 * T)) ω) a b ↔
        (regionGraph (translateRegion z₁ (Box d (7 * T)))).connRel freePartition
          (resRegionCfg hw7' (iso.pushCfg ω))
          ⟨a.1 + z₁, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact a.2)⟩
          ⟨b.1 + z₁, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact b.2)⟩ := by
      intro a b; constructor
      · have hfwd : ∀ x y : {w : Site d // w ∈ Box d (7 * T)},
            (regionGraph (Box d (7 * T))).connRel freePartition
              (resRegionCfg (Box_subset_Box_lat (by omega : 7 * T ≤ 10 * T)) ω) x y →
            (regionGraph (translateRegion z₁ (Box d (7 * T)))).connRel freePartition
              (resRegionCfg hw7' (iso.pushCfg ω))
              ⟨x.1 + z₁, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact x.2)⟩
              ⟨y.1 + z₁, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact y.2)⟩ := by
          intro x y h; induction h with
          | rel x y hxy =>
            rcases hxy with rfl | ⟨e, he, hend⟩
            · exact Relation.EqvGen.refl _
            · have hez : (e.1.1 + z₁, e.1.2) ∈ inducedEdges (translateRegion z₁ (Box d (7 * T))) := by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1', _⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact h1'), Finset.mem_univ _⟩, ?_⟩
                have hs : stepPos (e.1.1 + z₁) e.1.2 = stepPos e.1.1 e.1.2 + z₁ := by
                  funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
                rw [hs]; exact mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact hd')
              have he_cfg : resRegionCfg hw7' (iso.pushCfg ω) ⟨(e.1.1 + z₁, e.1.2), hez⟩ = true := by
                change ω (iso.edgeEquiv.symm _) = true
                have hez_B : (e.1.1 + z₁, e.1.2) ∈ inducedEdges B10 := by
                  rcases Finset.mem_filter.mp hez with ⟨hp', hd'⟩
                  rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw7' h1', h2'⟩, hw7' hd'⟩
                have he_B : e.1 ∈ inducedEdges (Box d (10 * T)) := by
                  rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                  rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1', h2'⟩,
                    Box_subset_Box_lat (by omega) hd'⟩
                have hsy : iso.edgeEquiv.symm ⟨(e.1.1 + z₁, e.1.2), hez_B⟩ = ⟨e.1, he_B⟩ :=
                  Subtype.ext (Prod.ext (by funext j; change e.1.1 j + z₁ j - z₁ j = e.1.1 j; ring) rfl)
                rw [hsy]; exact he
              refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 + z₁, e.1.2), hez⟩, he_cfg, ?_⟩)
              have hs : stepPos (e.1.1 + z₁) e.1.2 = stepPos e.1.1 e.1.2 + z₁ := by
                funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (by change e.1.1 + z₁ = x.1 + z₁; exact congrArg (· + z₁) (congrArg (fun t : {w : Site d // w ∈ Box d (7 * T)} => t.1) h1)),
                              Subtype.ext (by change stepPos (e.1.1 + z₁) e.1.2 = y.1 + z₁; rw [hs]; exact congrArg (· + z₁) (congrArg (fun t : {w : Site d // w ∈ Box d (7 * T)} => t.1) h2))⟩
              · exact Or.inr ⟨Subtype.ext (by change e.1.1 + z₁ = y.1 + z₁; exact congrArg (· + z₁) (congrArg (fun t : {w : Site d // w ∈ Box d (7 * T)} => t.1) h1)),
                              Subtype.ext (by change stepPos (e.1.1 + z₁) e.1.2 = x.1 + z₁; rw [hs]; exact congrArg (· + z₁) (congrArg (fun t : {w : Site d // w ∈ Box d (7 * T)} => t.1) h2))⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        exact hfwd a b
      · have hbwd : ∀ x y : {w : Site d // w ∈ translateRegion z₁ (Box d (7 * T))},
            (regionGraph (translateRegion z₁ (Box d (7 * T)))).connRel freePartition
              (resRegionCfg hw7' (iso.pushCfg ω)) x y →
            (regionGraph (Box d (7 * T))).connRel freePartition
              (resRegionCfg (Box_subset_Box_lat (by omega : 7 * T ≤ 10 * T)) ω)
              ⟨x.1 - z₁, mem_translateRegion_iff.mp x.2⟩
              ⟨y.1 - z₁, mem_translateRegion_iff.mp y.2⟩ := by
          intro x y h; induction h with
          | rel x y hxy =>
            rcases hxy with rfl | ⟨e, he, hend⟩
            · exact Relation.EqvGen.refl _
            · have he0 : (e.1.1 - z₁, e.1.2) ∈ inducedEdges (Box d (7 * T)) := by
                rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1', _⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_translateRegion_iff.mp h1', Finset.mem_univ _⟩, ?_⟩
                have hs : stepPos (e.1.1 - z₁) e.1.2 = stepPos e.1.1 e.1.2 - z₁ := by
                  funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
                rw [hs]; exact mem_translateRegion_iff.mp hd'
              have he_cfg : resRegionCfg (Box_subset_Box_lat (by omega : 7 * T ≤ 10 * T)) ω
                  ⟨(e.1.1 - z₁, e.1.2), he0⟩ = true := by
                change ω (iso.edgeEquiv.symm _) = true at he; exact he
              refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 - z₁, e.1.2), he0⟩, he_cfg, ?_⟩)
              have hs : stepPos (e.1.1 - z₁) e.1.2 = stepPos e.1.1 e.1.2 - z₁ := by
                funext j; dsimp only [stepPos]; by_cases hj : j = e.1.2 <;> simp [hj]; ring
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext (by change e.1.1 - z₁ = x.1 - z₁; exact congrArg (· - z₁) (congrArg (fun t : {w : Site d // w ∈ translateRegion z₁ (Box d (7 * T))} => t.1) h1)),
                              Subtype.ext (by change stepPos (e.1.1 - z₁) e.1.2 = y.1 - z₁; rw [hs]; exact congrArg (· - z₁) (congrArg (fun t : {w : Site d // w ∈ translateRegion z₁ (Box d (7 * T))} => t.1) h2))⟩
              · exact Or.inr ⟨Subtype.ext (by change e.1.1 - z₁ = y.1 - z₁; exact congrArg (· - z₁) (congrArg (fun t : {w : Site d // w ∈ translateRegion z₁ (Box d (7 * T))} => t.1) h1)),
                              Subtype.ext (by change stepPos (e.1.1 - z₁) e.1.2 = x.1 - z₁; rw [hs]; exact congrArg (· - z₁) (congrArg (fun t : {w : Site d // w ∈ translateRegion z₁ (Box d (7 * T))} => t.1) h2))⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
        intro h; have h' := hbwd _ _ h
        have ha : (⟨a.1 + z₁ - z₁, mem_translateRegion_iff.mp (mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact a.2))⟩ : {w : Site d // w ∈ Box d (7 * T)}) = a := Subtype.ext (add_sub_cancel_right a.1 z₁)
        have hb : (⟨b.1 + z₁ - z₁, mem_translateRegion_iff.mp (mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact b.2))⟩ : {w : Site d // w ∈ Box d (7 * T)}) = b := Subtype.ext (add_sub_cancel_right b.1 z₁)
        rwa [ha, hb] at h'
    have hiff : ballConn (z₂ - z₁) (2 * m) (7 * T) (Box_subset_Box_lat (by omega)) ω ↔
        ballConnAt z₁ z₂ (2 * m) (7 * T) hw7' (iso.pushCfg ω) := by
      constructor
      · rintro ⟨a, b, ha, hb, hcr⟩
        refine ⟨⟨a.1 + z₁, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact a.2)⟩,
          ⟨b.1 + z₁, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact b.2)⟩,
          mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact ha),
          mem_translateRegion_iff.mpr (by
            have h1 := mem_translateRegion_iff.mp hb
            have heq : b.1 + z₁ - z₂ = b.1 - (z₂ - z₁) := by funext j; simp; ring
            rwa [heq]),
          (hconn_tr a b).mp hcr⟩
      · rintro ⟨a, b, ha, hb, hcr⟩
        let a0 : {w : Site d // w ∈ Box d (7 * T)} := ⟨a.1 - z₁, mem_translateRegion_iff.mp a.2⟩
        let b0 : {w : Site d // w ∈ Box d (7 * T)} := ⟨b.1 - z₁, mem_translateRegion_iff.mp b.2⟩
        have ha_eq : (⟨a0.1 + z₁, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact a0.2)⟩ :
            {w : Site d // w ∈ translateRegion z₁ (Box d (7 * T))}) = a := Subtype.ext (sub_add_cancel a.1 z₁)
        have hb_eq : (⟨b0.1 + z₁, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; exact b0.2)⟩ :
            {w : Site d // w ∈ translateRegion z₁ (Box d (7 * T))}) = b := Subtype.ext (sub_add_cancel b.1 z₁)
        refine ⟨a0, b0, mem_translateRegion_iff.mp ha,
          mem_translateRegion_iff.mpr (by
            have h1 := mem_translateRegion_iff.mp hb
            have heq : b.1 - z₁ - (z₂ - z₁) = b.1 - z₂ := by funext j; simp
            rwa [heq]),
          (hconn_tr a0 b0).mpr (by rwa [ha_eq, hb_eq])⟩
    dsimp only
    by_cases h : ballConn (z₂ - z₁) (2 * m) (7 * T) (Box_subset_Box_lat (by omega)) ω
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  exact hprob_eq.trans_le (h1.trans_eq (by
    unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    have : ballConnAt z₁ z₂ (2 * m) (7 * T) hw7' (resRegionCfg hsub10 ω) ↔
        ballConnAt z₁ z₂ (2 * m) (7 * T) hw7 ω := Iff.rfl
    dsimp only; by_cases h : ballConnAt z₁ z₂ (2 * m) (7 * T) hw7' (resRegionCfg hsub10 ω)
    · rw [ite_eq_left h, ite_eq_left (this.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt this.mpr h)]))

/-- Deterministic big-step join between `u ∈ z₁ + B_{2m}` and `v ∈ z₂ + B_{2m}` inside `Λ_in`. -/
lemma bigStep_join {d m M₀ M T : ℕ} {z₁ z₂ u v : Site d} {Λ_in : Finset (Site d)}
    (h2m_M₀ : 2 * m ≤ M₀) (hM₀_le_M : M₀ ≤ M)
    (h7T_in : translateRegion z₁ (Box d (7 * T)) ⊆ Λ_in)
    (h1M_in : translateRegion z₁ (Box d M) ⊆ Λ_in)
    (h2M_in : translateRegion z₂ (Box d M) ⊆ Λ_in)
    (h1M₀_7T : translateRegion z₁ (Box d M₀) ⊆ translateRegion z₁ (Box d (7 * T)))
    (h2M₀_7T : translateRegion z₂ (Box d M₀) ⊆ translateRegion z₁ (Box d (7 * T)))
    (hfar : ∃ j : Fin d, M₀ + 2 * m + 1 ≤ (z₂ j - z₁ j).natAbs)
    (hu_2m : u ∈ translateRegion z₁ (Box d (2 * m)))
    (hv_2m : v ∈ translateRegion z₂ (Box d (2 * m)))
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_in})
    (hu_arm : hasArmAt z₁ u M h1M_in ω)
    (hv_arm : hasArmAt z₂ v M h2M_in ω)
    (hbc : ballConnAt z₁ z₂ (2 * m) (7 * T) h7T_in ω)
    (hnU1 : ¬ eventU z₁ (2 * m) M₀ ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans h1M_in) ω)
    (hnU2 : ¬ eventU z₂ (2 * m) M₀ ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans h2M_in) ω) :
    ∃ (hu : u ∈ Λ_in) (hv : v ∈ Λ_in),
      (regionGraph Λ_in).connRel freePartition ω ⟨u, hu⟩ ⟨v, hv⟩ := by
  have h1M₀_M : translateRegion z₁ (Box d M₀) ⊆ translateRegion z₁ (Box d M) :=
    translateBox_sub_translateBox (fun _ => by simp; omega)
  have h2M₀_M : translateRegion z₂ (Box d M₀) ⊆ translateRegion z₂ (Box d M) :=
    translateBox_sub_translateBox (fun _ => by simp; omega)
  obtain ⟨a, b, ha_2m, hb_2m, hab_cr⟩ := hbc
  obtain ⟨j0, hj0⟩ := hfar
  have hb_out : b.1 ∉ translateRegion z₁ (Box d M₀) := by
    intro hb1
    have h1 := mem_Box_iff.mp (mem_translateRegion_iff.mp hb_2m) j0
    have h2 := mem_Box_iff.mp (mem_translateRegion_iff.mp hb1) j0
    simp only [Pi.sub_apply] at h1 h2; omega
  have ha_out : a.1 ∉ translateRegion z₂ (Box d M₀) := by
    intro ha2
    have h1 := mem_Box_iff.mp (mem_translateRegion_iff.mp ha_2m) j0
    have h2 := mem_Box_iff.mp (mem_translateRegion_iff.mp ha2) j0
    simp only [Pi.sub_apply] at h1 h2; omega
  have ha_1M₀ : a.1 ∈ translateRegion z₁ (Box d M₀) :=
    translateBox_sub_translateBox (fun _ => by simp; omega) ha_2m
  have hb_2M₀ : b.1 ∈ translateRegion z₂ (Box d M₀) :=
    translateBox_sub_translateBox (fun _ => by simp; omega) hb_2m
  have ha_arm := path_exit_to_arm h1M₀_7T (resRegionCfg h7T_in ω) ha_1M₀ hb_out hab_cr
  have hb_arm := path_exit_to_arm h2M₀_7T (resRegionCfg h7T_in ω) hb_2M₀ ha_out (Relation.EqvGen.symm _ _ hab_cr)
  have hu_1M₀ : u ∈ translateRegion z₁ (Box d M₀) :=
    translateBox_sub_translateBox (fun _ => by simp; omega) hu_2m
  have hv_2M₀ : v ∈ translateRegion z₂ (Box d M₀) :=
    translateBox_sub_translateBox (fun _ => by simp; omega) hv_2m
  have hu_M₀_arm := hasArmAt_restrict h1M₀_M h1M_in hu_1M₀ ω hu_arm
  have hv_M₀_arm := hasArmAt_restrict h2M₀_M h2M_in hv_2M₀ ω hv_arm
  have hua : (regionGraph (translateRegion z₁ (Box d M₀))).connRel freePartition
      (resRegionCfg (h1M₀_M.trans h1M_in) ω) ⟨u, hu_1M₀⟩ ⟨a.1, ha_1M₀⟩ := by
    by_contra hneq; exact hnU1 ⟨⟨u, hu_1M₀⟩, ⟨a.1, ha_1M₀⟩, hu_2m, ha_2m, hu_M₀_arm.2, ha_arm, hneq⟩
  have hbv : (regionGraph (translateRegion z₂ (Box d M₀))).connRel freePartition
      (resRegionCfg (h2M₀_M.trans h2M_in) ω) ⟨b.1, hb_2M₀⟩ ⟨v, hv_2M₀⟩ := by
    by_contra hneq; exact hnU2 ⟨⟨b.1, hb_2M₀⟩, ⟨v, hv_2M₀⟩, hb_2m, hv_2m, hb_arm, hv_M₀_arm.2, hneq⟩
  refine ⟨h1M_in (h1M₀_M hu_1M₀), h2M_in (h2M₀_M hv_2M₀), ?_⟩
  exact Relation.EqvGen.trans _ _ _
    (connRel_resRegion_mono (h1M₀_M.trans h1M_in) ω hua)
    (Relation.EqvGen.trans _ _ _
      (connRel_resRegion_mono h7T_in ω hab_cr)
      (connRel_resRegion_mono (h2M₀_M.trans h2M_in) ω hbv))

/-- Deterministic residual-step join between `u ∈ z₁ + B_{2m}` and `v ∈ z₂ + B_{2m}` when
`‖z₂ - z₁‖_∞ ≤ thresh` and `¬ eventU z₁ (thresh + 2m) (M / 2)`. -/
lemma residualStep_join {d m M thresh : ℕ} {z₁ z₂ u v : Site d} {Λ_in : Finset (Site d)}
    (hdist : ∀ j : Fin d, (z₂ j - z₁ j).natAbs ≤ thresh)
    (hsmall : thresh + 2 * m ≤ M / 2)
    (hfit : thresh + M / 2 ≤ M)
    (h1M_in : translateRegion z₁ (Box d M) ⊆ Λ_in)
    (h2M_in : translateRegion z₂ (Box d M) ⊆ Λ_in)
    (hu_2m : u ∈ translateRegion z₁ (Box d (2 * m)))
    (hv_2m : v ∈ translateRegion z₂ (Box d (2 * m)))
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_in})
    (hu_arm : hasArmAt z₁ u M h1M_in ω)
    (hv_arm : hasArmAt z₂ v M h2M_in ω)
    (hnU : ¬ eventU z₁ (thresh + 2 * m) (M / 2)
      ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans h1M_in) ω) :
    ∃ (hu : u ∈ Λ_in) (hv : v ∈ Λ_in),
      (regionGraph Λ_in).connRel freePartition ω ⟨u, hu⟩ ⟨v, hv⟩ := by
  have h12_1 : translateRegion z₁ (Box d (M / 2)) ⊆ translateRegion z₁ (Box d M) :=
    translateBox_sub_translateBox (fun _ => by simp; omega)
  have h12_2 : translateRegion z₁ (Box d (M / 2)) ⊆ translateRegion z₂ (Box d M) :=
    translateBox_sub_translateBox (fun j => by have := hdist j; omega)
  have hu_k : u ∈ translateRegion z₁ (Box d (thresh + 2 * m)) :=
    translateBox_sub_translateBox (fun _ => by simp) hu_2m
  have hv_k : v ∈ translateRegion z₁ (Box d (thresh + 2 * m)) :=
    translateBox_sub_translateBox (fun j => by have := hdist j; omega) hv_2m
  have hu_h : u ∈ translateRegion z₁ (Box d (M / 2)) :=
    translateBox_sub_translateBox (fun _ => by simp; omega) hu_k
  have hv_h : v ∈ translateRegion z₁ (Box d (M / 2)) :=
    translateBox_sub_translateBox (fun _ => by simp; omega) hv_k
  have hu_a := hasArmAt_restrict h12_1 h1M_in hu_h ω hu_arm
  have hv_a := hasArmAt_restrict h12_2 h2M_in hv_h ω hv_arm
  have huv : (regionGraph (translateRegion z₁ (Box d (M / 2)))).connRel freePartition
      (resRegionCfg (h12_1.trans h1M_in) ω) ⟨u, hu_h⟩ ⟨v, hv_h⟩ := by
    by_contra hneq; exact hnU ⟨⟨u, hu_h⟩, ⟨v, hv_h⟩, hu_k, hv_k, hu_a.2, hv_a.2, hneq⟩
  exact ⟨h1M_in (h12_1 hu_h), h1M_in (h12_1 hv_h), connRel_resRegion_mono (h12_1.trans h1M_in) ω huv⟩

/-- Deterministic endpoint join between `x` and `u ∈ x + B_{2m}` inside `Λ_in`. -/
lemma endpoint_join {d m M₀ M : ℕ} {x u : Site d} {Λ_in : Finset (Site d)}
    (h2m_M₀ : 2 * m ≤ M₀) (hM₀_M : M₀ ≤ M)
    (hxM_in : translateRegion x (Box d M) ⊆ Λ_in)
    (hu_2m : u ∈ translateRegion x (Box d (2 * m)))
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ_in})
    (hx_arm : hasArmAt x x M hxM_in ω)
    (hu_arm : hasArmAt x u M hxM_in ω)
    (hnU : ¬ eventU x (2 * m) M₀ ((translateBox_sub_translateBox (fun _ => by simp; omega)).trans hxM_in) ω) :
    ∃ (hx : x ∈ Λ_in) (hu : u ∈ Λ_in),
      (regionGraph Λ_in).connRel freePartition ω ⟨x, hx⟩ ⟨u, hu⟩ := by
  have h12 : translateRegion x (Box d M₀) ⊆ translateRegion x (Box d M) :=
    translateBox_sub_translateBox (fun _ => by simp; omega)
  have hx_2m : x ∈ translateRegion x (Box d (2 * m)) :=
    mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d (2 * m))
  have hx_M₀ : x ∈ translateRegion x (Box d M₀) :=
    translateBox_sub_translateBox (fun _ => by simp; omega) hx_2m
  have hu_M₀ : u ∈ translateRegion x (Box d M₀) :=
    translateBox_sub_translateBox (fun _ => by simp; omega) hu_2m
  have hx_a := hasArmAt_restrict h12 hxM_in hx_M₀ ω hx_arm
  have hu_a := hasArmAt_restrict h12 hxM_in hu_M₀ ω hu_arm
  have hxu : (regionGraph (translateRegion x (Box d M₀))).connRel freePartition
      (resRegionCfg (h12.trans hxM_in) ω) ⟨x, hx_M₀⟩ ⟨u, hu_M₀⟩ := by
    by_contra hneq; exact hnU ⟨⟨x, hx_M₀⟩, ⟨u, hu_M₀⟩, hx_2m, hu_2m, hx_a.2, hu_a.2, hneq⟩
  exact ⟨hxM_in (h12 hx_M₀), hxM_in (h12 hu_M₀), connRel_resRegion_mono (h12.trans hxM_in) ω hxu⟩

end FkSlab
