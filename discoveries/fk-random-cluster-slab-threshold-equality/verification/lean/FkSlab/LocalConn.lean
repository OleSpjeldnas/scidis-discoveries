import FkSlab.LocalLattice

/-!
# Free-Box Connection Lower Bound (§2 Lemma `local`, Part 1)

This module proves the uniform free-box connection lower bound:
for any compact interval `[p_a, p_b] ⊂ (pc d q, 1)` (with `d ≥ 1, q ≥ 1`),
there exist `C_R : ℕ` (`≥ 1`) and `c_conn : ℝ` (`> 0`) such that for all `k ≥ 1`,
all `p ∈ [p_a, p_b]`, and all `x, y ∈ B_k`,
`φ^0_{B_{C_R * k^d}, p, q}(x ↔ y) ≥ c_conn / (k : ℝ)^(2 * d * (d - 1))`.

It also exports the general reflection double-step lemma `free_axial_double_step`,
reused directly in `LinksLattice` (§3, `\eqref{step}`).
-/

namespace FkSlab

open FinGraph

/-! ### 1. General Reflection Double-Step Lemma -/

/-- Lifting `connRel freePartition` from a subregion `Λ₁ ⊆ Λ₂`. -/
lemma connRel_lift_region {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₂})
    {a b : {z : Site d // z ∈ Λ₁}}
    (h : (regionGraph Λ₁).connRel freePartition (fun e => ω ⟨e.1, by
      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩⟩) a b) :
    (regionGraph Λ₂).connRel freePartition ω ⟨a.1, hsub a.2⟩ ⟨b.1, hsub b.2⟩ := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨e, he, hend⟩
    · exact Relation.EqvGen.refl _
    · have he2 : e.1 ∈ inducedEdges Λ₂ := by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩
      refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he2⟩, he, ?_⟩)
      rcases hend with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact Or.inl ⟨Subtype.ext (congrArg (fun z => z.val) ha), Subtype.ext (congrArg (fun z => z.val) hb)⟩
      · exact Or.inr ⟨Subtype.ext (congrArg (fun z => z.val) hb), Subtype.ext (congrArg (fun z => z.val) ha)⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Monotonicity of `fkEventProb` for `connRel freePartition` under enlargement of free regions. -/
lemma free_conn_mono_region {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (hsub : Λ₁ ⊆ Λ₂)
    {u v : Site d} (hu : u ∈ Λ₁) (hv : v ∈ Λ₁)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    (regionGraph Λ₁).fkEventProb freePartition p q
      (fun ω => (regionGraph Λ₁).connRel freePartition ω ⟨u, hu⟩ ⟨v, hv⟩) ≤
    (regionGraph Λ₂).fkEventProb freePartition p q
      (fun ω => (regionGraph Λ₂).connRel freePartition ω ⟨u, hsub hu⟩ ⟨v, hsub hv⟩) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let ind (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁}) : ℝ :=
    if (regionGraph Λ₁).connRel freePartition ω ⟨u, hu⟩ ⟨v, hv⟩ then 1 else 0
  have hind_inc : IsIncreasing ind := fun ω₁ ω₂ hle => by
    dsimp only [ind]; by_cases h1 : (regionGraph Λ₁).connRel freePartition ω₁ ⟨u, hu⟩ ⟨v, hv⟩
    · rw [if_pos h1, if_pos (connRel_mono_cfg _ _ hle h1)]
    · rw [if_neg h1]; split_ifs <;> norm_num
  have h1 := region_free_le_region_expect hsub freePartition hp0 hp1 hq ind hind_inc
  have hlhs : (regionGraph Λ₁).fkEventProb freePartition p q
      (fun ω => (regionGraph Λ₁).connRel freePartition ω ⟨u, hu⟩ ⟨v, hv⟩) =
      (regionGraph Λ₁).fkExpect freePartition p q ind := by
    unfold fkEventProb fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [ind]; by_cases h : (regionGraph Λ₁).connRel freePartition ω ⟨u, hu⟩ ⟨v, hv⟩
    · rw [show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_pos h, if_pos h, mul_one]
    · rw [show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_neg h, if_neg h, mul_zero]
  rw [hlhs]; refine h1.trans ?_
  unfold fkExpect fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
  dsimp only [ind]
  by_cases h : (regionGraph Λ₁).connRel freePartition (fun e => ω ⟨e.1, by
      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩⟩) ⟨u, hu⟩ ⟨v, hv⟩
  · have h2 := connRel_lift_region hsub ω h
    rw [if_pos h, mul_one, show @ite ℝ _ (Classical.propDecidable _) _ _ = _ from if_pos h2]
  · rw [if_neg h, mul_zero]
    split_ifs
    · exact (regionGraph Λ₂).fkProb_nonneg freePartition hp0.le hp1.le hq0 ω
    · exact le_rfl

/-- **General reflection double-step lemma** (used in both §2 Lemma `local` and §3 `\eqref{step}`):
if `Λ₁ ⊆ Λ` and `reflectRegion i (y i) Λ₁ ⊆ Λ`, then
`φ^0_{Λ,p,q}(x ↔ reflectSite i (y i) x) ≥ φ^0_{Λ₁,p,q}(x ↔ y)^2`. -/
theorem free_axial_double_step {d : ℕ} (i : Fin d) {Λ₁ Λ : Finset (Site d)}
    (hsub₁ : Λ₁ ⊆ Λ) {x y : Site d} (hx : x ∈ Λ₁) (hy : y ∈ Λ₁)
    (hsub₂ : reflectRegion i (y i) Λ₁ ⊆ Λ)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    ((regionGraph Λ₁).fkEventProb freePartition p q
      (fun ω => (regionGraph Λ₁).connRel freePartition ω ⟨x, hx⟩ ⟨y, hy⟩)) ^ 2 ≤
    (regionGraph Λ).fkEventProb freePartition p q
      (fun ω => (regionGraph Λ).connRel freePartition ω
        ⟨x, hsub₁ hx⟩ ⟨reflectSite i (y i) x, hsub₂ (mem_reflectRegion_iff.mpr (by simpa [reflectSite_invol] using hx))⟩) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let ry := reflectSite i (y i) x
  have hry_in : ry ∈ reflectRegion i (y i) Λ₁ :=
    mem_reflectRegion_iff.mpr (by simpa [ry, reflectSite_invol] using hx)
  have hy_ref : y ∈ reflectRegion i (y i) Λ₁ :=
    mem_reflectRegion_iff.mpr (by
      have : reflectSite i (y i) y = y := by
        funext j; dsimp only [reflectSite]; by_cases hj : j = i <;> [subst hj; simp [hj]]; simp; ring
      rwa [this])
  -- Bound `φ^0_{Λ₁}(x ↔ y) = φ^0_{reflectRegion}(ry ↔ y)`.
  have href_eq : (regionGraph Λ₁).fkEventProb freePartition p q
      (fun ω => (regionGraph Λ₁).connRel freePartition ω ⟨x, hx⟩ ⟨y, hy⟩) =
    (regionGraph (reflectRegion i (y i) Λ₁)).fkEventProb freePartition p q
      (fun ω => (regionGraph (reflectRegion i (y i) Λ₁)).connRel freePartition ω ⟨y, hy_ref⟩ ⟨ry, hry_in⟩) := by
    let iso := regionReflectFreeIso i (y i) Λ₁
    rw [iso.fkEventProb_eq p q (fun ω => (regionGraph (reflectRegion i (y i) Λ₁)).connRel freePartition ω ⟨y, hy_ref⟩ ⟨ry, hry_in⟩)]
    unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : (regionGraph Λ₁).connRel freePartition ω ⟨x, hx⟩ ⟨y, hy⟩ ↔
        (regionGraph (reflectRegion i (y i) Λ₁)).connRel freePartition (iso.pushCfg ω) ⟨y, hy_ref⟩ ⟨ry, hry_in⟩ := by
      have hvx : iso.vertEquiv ⟨x, hx⟩ = ⟨ry, hry_in⟩ := Subtype.ext rfl
      have hvy : iso.vertEquiv ⟨y, hy⟩ = ⟨y, hy_ref⟩ := Subtype.ext (by
        funext j; change reflectSite i (y i) y j = y j; dsimp only [reflectSite]
        by_cases hj : j = i <;> [subst hj; simp [hj]]; simp; ring)
      have hc := iso.connRel_iff ω ⟨x, hx⟩ ⟨y, hy⟩
      rw [hvx, hvy] at hc
      exact hc.trans ⟨Relation.EqvGen.symm _ _, Relation.EqvGen.symm _ _⟩
    by_cases h : (regionGraph Λ₁).connRel freePartition ω ⟨x, hx⟩ ⟨y, hy⟩
    · exact (if_pos h).trans (if_pos (hiff.mp h)).symm
    · exact (if_neg h).trans (if_neg (mt hiff.mpr h)).symm
  have hp1_le := free_conn_mono_region hsub₁ hx hy hp0 hp1 hq
  have hp2_le := free_conn_mono_region hsub₂ hy_ref hry_in hp0 hp1 hq
  have h1_nn : 0 ≤ (regionGraph Λ₁).fkEventProb freePartition p q
      (fun ω => (regionGraph Λ₁).connRel freePartition ω ⟨x, hx⟩ ⟨y, hy⟩) :=
    (regionGraph Λ₁).fkEventProb_nonneg freePartition hp0.le hp1.le hq0 _
  have hfkg := (regionGraph Λ).fk_fkg_events freePartition hp0.le hp1.le hq
    (A := fun ω => (regionGraph Λ).connRel freePartition ω ⟨x, hsub₁ hx⟩ ⟨y, hsub₁ hy⟩)
    (B := fun ω => (regionGraph Λ).connRel freePartition ω ⟨y, hsub₂ hy_ref⟩ ⟨ry, hsub₂ hry_in⟩)
    (fun _ _ hle hr => connRel_mono_cfg _ _ hle hr)
    (fun _ _ hle hr => connRel_mono_cfg _ _ hle hr)
  have htrans := (regionGraph Λ).fkEventProb_mono freePartition hp0.le hp1.le hq0
    (A := fun ω => (regionGraph Λ).connRel freePartition ω ⟨x, hsub₁ hx⟩ ⟨y, hsub₁ hy⟩ ∧
                   (regionGraph Λ).connRel freePartition ω ⟨y, hsub₂ hy_ref⟩ ⟨ry, hsub₂ hry_in⟩)
    (B := fun ω => (regionGraph Λ).connRel freePartition ω ⟨x, hsub₁ hx⟩ ⟨ry, hsub₂ hry_in⟩)
    (fun _ ⟨h1, h2⟩ => Relation.EqvGen.trans _ _ _ h1 h2)
  calc ((regionGraph Λ₁).fkEventProb freePartition p q
          (fun ω => (regionGraph Λ₁).connRel freePartition ω ⟨x, hx⟩ ⟨y, hy⟩)) ^ 2
      = (regionGraph Λ₁).fkEventProb freePartition p q
          (fun ω => (regionGraph Λ₁).connRel freePartition ω ⟨x, hx⟩ ⟨y, hy⟩) *
        (regionGraph (reflectRegion i (y i) Λ₁)).fkEventProb freePartition p q
          (fun ω => (regionGraph (reflectRegion i (y i) Λ₁)).connRel freePartition ω ⟨y, hy_ref⟩ ⟨ry, hry_in⟩) := by
          rw [sq, ← href_eq]
    _ ≤ (regionGraph Λ).fkEventProb freePartition p q
          (fun ω => (regionGraph Λ).connRel freePartition ω ⟨x, hsub₁ hx⟩ ⟨y, hsub₁ hy⟩) *
        (regionGraph Λ).fkEventProb freePartition p q
          (fun ω => (regionGraph Λ).connRel freePartition ω ⟨y, hsub₂ hy_ref⟩ ⟨ry, hsub₂ hry_in⟩) :=
        mul_le_mul hp1_le hp2_le
          ((regionGraph (reflectRegion i (y i) Λ₁)).fkEventProb_nonneg freePartition hp0.le hp1.le hq0 _)
          ((regionGraph Λ).fkEventProb_nonneg freePartition hp0.le hp1.le hq0 _)
    _ ≤ _ := hfkg.trans htrans

/-! ### 2. Union Bound on `∂B_r` and Uniform Free-Box Connection Bound -/

/-- Any vertex `x ∈ Box d r` satisfies `supDist x 0 = r` when `x ∈ innerBoundary (Box d r)`. -/
lemma card_innerBoundary_Box_le' (d r : ℕ) :
    (innerBoundary (Box d r)).card ≤ 2 * d * (2 * r + 1) ^ (d - 1) :=
  card_innerBoundary_Box_le d r

set_option maxHeartbeats 800000 in
/-- **Single-axis step lower bound in free `B_{2(k+s)}`**: for `1 ≤ r ≤ k` and `s ≥ 3` such that
`φ^0_{B_{k+s}, p, q}(0 ↔ ∂B_r in B_r) ≥ α > 0`, there is some `j : Fin d` such that
`φ^0_{B_{2(k+s)}, p, q}(0 ↔ ± 2r e_j) ≥ (α / (2 * d * (2 * k + 1)^(d - 1)))^2`,
and hence by `regionPermFreeIso` and `regionReflectFreeIso` across `0`, the same bound holds
for **every** `j : Fin d` and both signs `± 2r e_j`. -/
lemma free_axial_step_all_axes {d k r s : ℕ} (hd : 0 < d) (hr1 : 1 ≤ r) (hrk : r ≤ k) (hks : k ≤ s)
    {p q α : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) (hα : 0 < α)
    (harm : α ≤ (regionGraph (Box d (k + s))).fkEventProb freePartition p q
      (fun ω => ∃ y : {z : Site d // z ∈ Box d r}, y.1 ∈ innerBoundary (Box d r) ∧
        (regionGraph (Box d (k + s))).connRel freePartition ω ⟨0, zero_mem_Box d (k + s)⟩
          ⟨y.1, Box_subset_Box_lat (by omega) y.2⟩)) :
    ∀ (j : Fin d) (sgn : Bool),
      let target := Function.update (0 : Site d) j (if sgn then (2 * r : ℤ) else -(2 * r : ℤ))
      ∃ ht : target ∈ Box d (2 * (k + s)),
        (α / (2 * (d : ℝ) * (2 * k + 1 : ℝ) ^ (d - 1))) ^ 2 ≤
        (regionGraph (Box d (2 * (k + s)))).fkEventProb freePartition p q
          (fun ω => (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
            ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨target, ht⟩) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- Union bound over `y ∈ innerBoundary (Box d r)`
  have hbd_ne : (innerBoundary (Box d r)).Nonempty := by
    let ax : Fin d := ⟨0, hd⟩
    refine ⟨Function.update (0 : Site d) ax (r : ℤ), mem_innerBoundary_Box_iff.mpr ⟨?_, ax, Or.inl (by simp)⟩⟩
    rw [mem_Box_iff]; intro i; by_cases hi : i = ax
    · subst hi; simp
    · simp [hi]
  have hbd_card : ((innerBoundary (Box d r)).card : ℝ) ≤ 2 * (d : ℝ) * (2 * k + 1 : ℝ) ^ (d - 1) := by
    have h1 : (innerBoundary (Box d r)).card ≤ 2 * d * (2 * r + 1) ^ (d - 1) := card_innerBoundary_Box_le d r
    have h2 : (2 * r + 1) ^ (d - 1) ≤ (2 * k + 1) ^ (d - 1) := Nat.pow_le_pow_left (by omega) _
    exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
  have hsum_ge : α ≤ ∑ y ∈ innerBoundary (Box d r),
      if hy : y ∈ Box d r then
        (regionGraph (Box d (k + s))).fkEventProb freePartition p q
          (fun ω => (regionGraph (Box d (k + s))).connRel freePartition ω
            ⟨0, zero_mem_Box d (k + s)⟩ ⟨y, Box_subset_Box_lat (by omega) hy⟩)
      else 0 := by
    refine harm.trans ?_
    unfold fkEventProb
    calc ∑ ω, @ite ℝ _ (Classical.propDecidable _) _ _
        ≤ ∑ ω, ∑ y ∈ innerBoundary (Box d r),
            if hy : y ∈ Box d r then
              @ite ℝ ((regionGraph (Box d (k + s))).connRel freePartition ω
                ⟨0, zero_mem_Box d (k + s)⟩ ⟨y, Box_subset_Box_lat (by omega) hy⟩)
                (Classical.propDecidable _) ((regionGraph (Box d (k + s))).fkProb freePartition p q ω) 0
            else 0 := by
          refine Finset.sum_le_sum fun ω _ => ?_
          by_cases h : ∃ y : {z : Site d // z ∈ Box d r}, y.1 ∈ innerBoundary (Box d r) ∧
              (regionGraph (Box d (k + s))).connRel freePartition ω ⟨0, zero_mem_Box d (k + s)⟩
                ⟨y.1, Box_subset_Box_lat (by omega) y.2⟩
          · rw [if_pos h]; obtain ⟨y, hyb, hcr⟩ := h
            let g (z : Site d) : ℝ :=
              if hy : z ∈ Box d r then
                @ite ℝ ((regionGraph (Box d (k + s))).connRel freePartition ω
                  ⟨0, zero_mem_Box d (k + s)⟩ ⟨z, Box_subset_Box_lat (by omega) hy⟩)
                  (Classical.propDecidable _) ((regionGraph (Box d (k + s))).fkProb freePartition p q ω) 0
              else 0
            have hterm : (regionGraph (Box d (k + s))).fkProb freePartition p q ω = g y.1 := by
              dsimp only [g]; rw [dif_pos y.2, if_pos hcr]
            have hnn_g : ∀ z ∈ innerBoundary (Box d r), 0 ≤ g z := fun z _ => by
              dsimp only [g]; split_ifs
              · exact (regionGraph (Box d (k + s))).fkProb_nonneg freePartition hp0.le hp1.le hq0 ω
              · exact le_rfl
              · exact le_rfl
            have hle := Finset.single_le_sum hnn_g hyb
            exact hterm.le.trans hle
          · rw [if_neg h]; refine Finset.sum_nonneg fun z _ => ?_
            split_ifs
            · exact (regionGraph (Box d (k + s))).fkProb_nonneg freePartition hp0.le hp1.le hq0 ω
            · exact le_rfl
            · exact le_rfl
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y ∈ Box d r <;> simp [hy]
  -- Pick a maximizing `y₀ ∈ ∂B_r`
  have hex_y : ∃ y₀ ∈ innerBoundary (Box d r), ∃ hy₀ : y₀ ∈ Box d r,
      α / (2 * (d : ℝ) * (2 * k + 1 : ℝ) ^ (d - 1)) ≤
      (regionGraph (Box d (k + s))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (k + s))).connRel freePartition ω
          ⟨0, zero_mem_Box d (k + s)⟩ ⟨y₀, Box_subset_Box_lat (by omega) hy₀⟩) := by
    obtain ⟨y₀, hy₀b, hmax⟩ := Finset.exists_max_image (innerBoundary (Box d r))
      (fun y => if hy : y ∈ Box d r then
        (regionGraph (Box d (k + s))).fkEventProb freePartition p q
          (fun ω => (regionGraph (Box d (k + s))).connRel freePartition ω
            ⟨0, zero_mem_Box d (k + s)⟩ ⟨y, Box_subset_Box_lat (by omega) hy⟩)
        else 0) hbd_ne
    have hy₀ : y₀ ∈ Box d r := (Finset.mem_filter.mp hy₀b).1
    refine ⟨y₀, hy₀b, hy₀, ?_⟩
    have hcard_pos : (0 : ℝ) < (innerBoundary (Box d r)).card := Nat.cast_pos.mpr hbd_ne.card_pos
    have hden_pos : (0 : ℝ) < 2 * (d : ℝ) * (2 * k + 1 : ℝ) ^ (d - 1) := by positivity
    have hle1 : α ≤ ((innerBoundary (Box d r)).card : ℝ) *
        (regionGraph (Box d (k + s))).fkEventProb freePartition p q
          (fun ω => (regionGraph (Box d (k + s))).connRel freePartition ω
            ⟨0, zero_mem_Box d (k + s)⟩ ⟨y₀, Box_subset_Box_lat (by omega) hy₀⟩) := by
      refine hsum_ge.trans ((Finset.sum_le_sum fun z hz => hmax z hz).trans_eq ?_)
      simp [hy₀]
    rw [div_le_iff₀ hden_pos]
    have hnn : 0 ≤ (regionGraph (Box d (k + s))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (k + s))).connRel freePartition ω
          ⟨0, zero_mem_Box d (k + s)⟩ ⟨y₀, Box_subset_Box_lat (by omega) hy₀⟩) :=
      (regionGraph (Box d (k + s))).fkEventProb_nonneg freePartition hp0.le hp1.le hq0 _
    nlinarith
  obtain ⟨y₀, hy₀b, hy₀, hy₀_ge⟩ := hex_y
  obtain ⟨_, i₀, hval⟩ := mem_innerBoundary_Box_iff.mp hy₀b
  have hsub₁ : Box d (k + s) ⊆ Box d (2 * (k + s)) := Box_subset_Box_lat (by omega)
  have hsub₂ : reflectRegion i₀ (y₀ i₀) (Box d (k + s)) ⊆ Box d (2 * (k + s)) := by
    intro z hz; rw [mem_reflectRegion_iff, mem_Box_iff] at hz
    have hy0_m := mem_Box_iff.mp hy₀ i₀
    rw [mem_Box_iff]; intro l
    have hzl := hz l; dsimp only [reflectSite] at hzl
    by_cases hl : l = i₀
    · subst hl; simp only [Function.update_self] at hzl; exact ⟨by omega, by omega⟩
    · simp only [Function.update_of_ne hl] at hzl; exact ⟨by omega, by omega⟩
  have hdouble := free_axial_double_step i₀ hsub₁ (zero_mem_Box d (k + s))
    (Box_subset_Box_lat (by omega) hy₀) hsub₂ hp0 hp1 hq
  have hstep_i₀ : (α / (2 * (d : ℝ) * (2 * k + 1 : ℝ) ^ (d - 1))) ^ 2 ≤
      (regionGraph (Box d (2 * (k + s)))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
          ⟨0, zero_mem_Box d (2 * (k + s))⟩
          ⟨reflectSite i₀ (y₀ i₀) 0, hsub₂ (mem_reflectRegion_iff.mpr (by simpa [reflectSite_invol] using zero_mem_Box d (k + s)))⟩) :=
    (pow_le_pow_left₀ (by positivity) hy₀_ge 2).trans hdouble
  let t0 := reflectSite i₀ (y₀ i₀) 0
  have ht0_eq : t0 = Function.update (0 : Site d) i₀ (2 * y₀ i₀) := by
    funext l; dsimp only [t0, reflectSite]; by_cases hl : l = i₀
    · subst hl; simp
    · simp [hl]
  have ht0_in : t0 ∈ Box d (2 * (k + s)) :=
    hsub₂ (mem_reflectRegion_iff.mpr (by
      change reflectSite i₀ (y₀ i₀) (reflectSite i₀ (y₀ i₀) 0) ∈ Box d (k + s)
      rw [reflectSite_invol]; exact zero_mem_Box d (k + s)))
  intro j sgn
  let target := Function.update (0 : Site d) j (if sgn then (2 * r : ℤ) else -(2 * r : ℤ))
  have ht_in : target ∈ Box d (2 * (k + s)) := by
    rw [mem_Box_iff]; intro l; by_cases hl : l = j
    · subst hl; dsimp only [target]; rw [Function.update_self]; split_ifs <;> constructor <;> omega
    · dsimp only [target]; rw [Function.update_of_ne hl]
      change -((2 * (k + s) : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ ((2 * (k + s) : ℕ) : ℤ); constructor <;> omega
  refine ⟨ht_in, ?_⟩
  -- Helper: swapping coordinates preserves `0 ↔ t` probability on `Box d R`.
  have hswap_eq : ∀ (a b : Fin d) (v : ℤ) (hv : Function.update (0 : Site d) a v ∈ Box d (2 * (k + s)))
      (hvb : Function.update (0 : Site d) b v ∈ Box d (2 * (k + s))),
      (regionGraph (Box d (2 * (k + s)))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
          ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) a v, hv⟩) =
      (regionGraph (Box d (2 * (k + s)))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
          ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) b v, hvb⟩) := by
    intro a b v hv hvb
    let iso := regionPermFreeIso a b (Box d (2 * (k + s))) (fun _ => swapSite_mem_Box a b)
    have hsw : swapSite a b (Function.update (0 : Site d) a v) = Function.update (0 : Site d) b v := by
      funext l; dsimp only [swapSite]; by_cases hl : l = b
      · subst hl; simp
      · have hne : Equiv.swap a b l ≠ a := fun hh => hl (by
          have := congrArg (Equiv.swap a b) hh; simpa [Equiv.swap_apply_self] using this)
        rw [Function.update_of_ne hne, Function.update_of_ne hl]; rfl
    rw [iso.fkEventProb_eq p q (fun ω => (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
      ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) b v, hvb⟩)]
    unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
        ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) a v, hv⟩ ↔
      (regionGraph (Box d (2 * (k + s)))).connRel freePartition (iso.pushCfg ω)
        ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) b v, hvb⟩ := by
      have h0 : iso.vertEquiv ⟨0, zero_mem_Box d (2 * (k + s))⟩ = ⟨0, zero_mem_Box d (2 * (k + s))⟩ :=
        Subtype.ext (by funext l; rfl)
      have h1 : iso.vertEquiv ⟨Function.update (0 : Site d) a v, hv⟩ = ⟨Function.update (0 : Site d) b v, hvb⟩ :=
        Subtype.ext hsw
      have hc := iso.connRel_iff ω ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) a v, hv⟩
      rwa [h0, h1] at hc
    by_cases h : (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
        ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) a v, hv⟩
    · exact (if_pos h).trans (if_pos (hiff.mp h)).symm
    · exact (if_neg h).trans (if_neg (mt hiff.mpr h)).symm
  -- Helper: flipping sign of coordinate `a` preserves `0 ↔ t` probability on `Box d R`.
  have hflip_le : ∀ (a : Fin d) (v : ℤ) (hv : Function.update (0 : Site d) a v ∈ Box d (2 * (k + s))),
      (regionGraph (Box d (2 * (k + s)))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
          ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) a v, hv⟩) ≤
      (regionGraph (Box d (2 * (k + s)))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
          ⟨0, zero_mem_Box d (2 * (k + s))⟩
          ⟨Function.update (0 : Site d) a (-v), by
            rw [mem_Box_iff]; intro l; have := mem_Box_iff.mp hv l
            by_cases hl : l = a
            · subst hl; rw [Function.update_self] at this ⊢; exact ⟨by omega, by omega⟩
            · rw [Function.update_of_ne hl] at this ⊢; exact this⟩) := by
    intro a v hv
    let iso := regionReflectFreeIso a 0 (Box d (2 * (k + s)))
    have hreg : reflectRegion a 0 (Box d (2 * (k + s))) = Box d (2 * (k + s)) := by
      ext z; rw [mem_reflectRegion_iff, mem_Box_iff, mem_Box_iff]
      refine forall_congr' fun l => ?_
      dsimp only [reflectSite]; by_cases hl : l = a
      · subst hl; simp only [Function.update_self]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
      · simp only [Function.update_of_ne hl]
    have hvn : Function.update (0 : Site d) a (-v) ∈ Box d (2 * (k + s)) := by
      rw [mem_Box_iff]; intro l; have := mem_Box_iff.mp hv l
      by_cases hl : l = a
      · subst hl; rw [Function.update_self] at this ⊢; exact ⟨by omega, by omega⟩
      · rw [Function.update_of_ne hl] at this ⊢; exact this
    have h0r : (0 : Site d) ∈ reflectRegion a 0 (Box d (2 * (k + s))) := by rw [hreg]; exact zero_mem_Box d _
    have hvnr : Function.update (0 : Site d) a (-v) ∈ reflectRegion a 0 (Box d (2 * (k + s))) := by rw [hreg]; exact hvn
    have heq_prob : (regionGraph (Box d (2 * (k + s)))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
          ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) a v, hv⟩) =
      (regionGraph (reflectRegion a 0 (Box d (2 * (k + s))))).fkEventProb freePartition p q
        (fun ω => (regionGraph (reflectRegion a 0 (Box d (2 * (k + s))))).connRel freePartition ω
          ⟨0, h0r⟩ ⟨Function.update (0 : Site d) a (-v), hvnr⟩) := by
      rw [iso.fkEventProb_eq p q _]
      unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
          ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) a v, hv⟩ ↔
        (regionGraph (reflectRegion a 0 (Box d (2 * (k + s))))).connRel freePartition (iso.pushCfg ω)
          ⟨0, h0r⟩ ⟨Function.update (0 : Site d) a (-v), hvnr⟩ := by
        have h0 : iso.vertEquiv ⟨0, zero_mem_Box d (2 * (k + s))⟩ = ⟨0, h0r⟩ :=
          Subtype.ext (funext fun l => by
            change reflectSite a 0 0 l = 0; dsimp only [reflectSite]
            by_cases hl : l = a
            · subst hl; simp
            · simp [hl])
        have h1 : iso.vertEquiv ⟨Function.update (0 : Site d) a v, hv⟩ = ⟨Function.update (0 : Site d) a (-v), hvnr⟩ :=
          Subtype.ext (funext fun l => by
            change reflectSite a 0 (Function.update (0 : Site d) a v) l = Function.update (0 : Site d) a (-v) l
            dsimp only [reflectSite]
            by_cases hl : l = a
            · subst hl; simp
            · simp [hl])
        have hc := iso.connRel_iff ω ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) a v, hv⟩
        rwa [h0, h1] at hc
      by_cases h : (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
          ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) a v, hv⟩
      · exact (if_pos h).trans (if_pos (hiff.mp h)).symm
      · exact (if_neg h).trans (if_neg (mt hiff.mpr h)).symm
    rw [heq_prob]
    exact free_conn_mono_region hreg.subset h0r hvnr hp0 hp1 hq
  -- Combine `hstep_i₀` with `hswap_eq` and `hflip_le`!
  have ht0_in' : Function.update (0 : Site d) i₀ (2 * y₀ i₀) ∈ Box d (2 * (k + s)) := ht0_eq ▸ ht0_in
  have hcongr_dst : ∀ {a b : Site d} (ha : a ∈ Box d (2 * (k + s))) (hb : b ∈ Box d (2 * (k + s))),
      a = b →
      (regionGraph (Box d (2 * (k + s)))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
          ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨a, ha⟩) =
      (regionGraph (Box d (2 * (k + s)))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
          ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨b, hb⟩) := by
    intro a b ha hb h; subst h; rfl
  have hstep' : (α / (2 * (d : ℝ) * (2 * k + 1 : ℝ) ^ (d - 1))) ^ 2 ≤
      (regionGraph (Box d (2 * (k + s)))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
          ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨Function.update (0 : Site d) i₀ (2 * y₀ i₀), ht0_in'⟩) :=
    hstep_i₀.trans_eq (hcongr_dst ht0_in ht0_in' ht0_eq)
  have hj_in : Function.update (0 : Site d) j (2 * y₀ i₀) ∈ Box d (2 * (k + s)) := by
    rw [mem_Box_iff]; intro l; by_cases hl : l = j
    · subst hl; rw [Function.update_self]; have := mem_Box_iff.mp ht0_in' i₀; rw [Function.update_self] at this; exact this
    · rw [Function.update_of_ne hl]
      change -((2 * (k + s) : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ ((2 * (k + s) : ℕ) : ℤ); constructor <;> omega
  have hswap := hswap_eq i₀ j (2 * y₀ i₀) ht0_in' hj_in
  refine hstep'.trans (hswap.le.trans ?_)
  rcases hval with hpos | hneg <;> cases sgn
  · have h2r_in : Function.update (0 : Site d) j (2 * r : ℤ) ∈ Box d (2 * (k + s)) := by
      rw [mem_Box_iff]; intro l; by_cases hl : l = j
      · subst hl; simp; omega
      · simp only [Function.update_of_ne hl]
        change -((2 * (k + s) : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ ((2 * (k + s) : ℕ) : ℤ); constructor <;> omega
    exact (hcongr_dst hj_in h2r_in (by rw [hpos])).le.trans
      ((hflip_le j (2 * r : ℤ) h2r_in).trans_eq (hcongr_dst _ ht_in (by dsimp only [target]; simp)))
  · exact (hcongr_dst hj_in ht_in (by dsimp only [target]; simp [hpos])).le
  · exact (hcongr_dst hj_in ht_in (by dsimp only [target]; simp [hneg])).le
  · have hm2r_in : Function.update (0 : Site d) j (-(2 * r : ℤ)) ∈ Box d (2 * (k + s)) := by
      rw [mem_Box_iff]; intro l; by_cases hl : l = j
      · subst hl; simp; omega
      · simp only [Function.update_of_ne hl]
        change -((2 * (k + s) : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ ((2 * (k + s) : ℕ) : ℤ); constructor <;> omega
    exact (hcongr_dst hj_in hm2r_in (by rw [hneg]; ring_nf)).le.trans
      ((hflip_le j (-(2 * r : ℤ)) hm2r_in).trans_eq (hcongr_dst _ ht_in (by dsimp only [target]; simp)))

set_option maxHeartbeats 1200000 in
/-- **Uniform free-box connection lower bound** (§2, paragraph 1 of `proof.tex`):
for any compact `[p_a, p_b] ⊂ (pc d q, 1)` (with `d ≥ 1, q ≥ 1`), there exist
`C_R : ℕ` (`≥ 1`) and `c_conn : ℝ` (`> 0`) such that for all `k ≥ 1`, all `p ∈ [p_a, p_b]`,
and all `x, y ∈ Box d k`,
`φ^0_{B_{C_R * k^d}, p, q}(x ↔ y) ≥ c_conn / (k : ℝ)^(2 * d * (d - 1))`. -/
theorem free_box_conn_lower {d : ℕ} (hd : 0 < d) {q p_a p_b : ℝ}
    (hq : 1 ≤ q) (hpc_lt : pc d q < p_a) (hpab : p_a ≤ p_b) (hpb1 : p_b < 1) :
    ∃ (C_R : ℕ) (hCR : 1 ≤ C_R) (c_conn : ℝ), 0 < c_conn ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ p ∈ Set.Icc p_a p_b,
        ∀ (x y : Site d) (hx : x ∈ Box d k) (hy : y ∈ Box d k),
          c_conn / ((k : ℝ) ^ (2 * d * (d - 1))) ≤
          (regionGraph (Box d (C_R * k ^ d))).fkEventProb freePartition p q
            (fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
              ⟨x, Box_subset_Box_lat (by
                have hk_kd : k ≤ k ^ d := Nat.le_self_pow (Nat.ne_of_gt hd) k
                exact hk_kd.trans (Nat.le_mul_of_pos_left _ hCR)) hx⟩
              ⟨y, Box_subset_Box_lat (by
                have hk_kd : k ≤ k ^ d := Nat.le_self_pow (Nat.ne_of_gt hd) k
                exact hk_kd.trans (Nat.le_mul_of_pos_left _ hCR)) hy⟩) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- Choose `p₀' < p_a` strictly above `pc d q` with `theta d p₀' q > 0`.
  have hpc_nn : 0 ≤ pc d q := le_csInf ⟨1, ⟨zero_le_one, le_rfl⟩, by
    unfold theta
    exact lt_of_lt_of_le one_pos (le_csInf ⟨wiredArmProb d 0 1 q, 0, rfl⟩ fun _ ⟨n, hn⟩ => hn ▸ wiredArmProb_one hd n hq)⟩
    fun _ hp => hp.1.1
  let mid := (pc d q + p_a) / 2
  have hpc_lt_mid : pc d q < mid := by dsimp only [mid]; linarith
  obtain ⟨p₀, hp₀_mem, hp₀_lt⟩ := exists_lt_of_csInf_lt
    (s := {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d p q})
    ⟨1, ⟨zero_le_one, le_rfl⟩, by
      unfold theta
      exact lt_of_lt_of_le one_pos (le_csInf ⟨wiredArmProb d 0 1 q, 0, rfl⟩ fun _ ⟨n, hn⟩ => hn ▸ wiredArmProb_one hd n hq)⟩
    hpc_lt_mid
  have hpc_le_p0 : pc d q ≤ p₀ := csInf_le ⟨0, fun _ hp => hp.1.1⟩ hp₀_mem
  let p₀' := (p₀ + mid) / 2
  have hp₀'_pos : 0 < p₀' := by dsimp only [p₀', mid] at hp₀_lt ⊢; linarith
  have hp₀'_lt_pa : p₀' < p_a := by dsimp only [p₀', mid] at hp₀_lt ⊢; linarith
  have hp₀'_lt1 : p₀' < 1 := lt_of_lt_of_le (hp₀'_lt_pa.trans_le hpab) hpb1.le
  have hθ0 : 0 < theta d p₀' q :=
    lt_of_lt_of_le hp₀_mem.2 (theta_mono_p d hp₀_mem.1.1 (by dsimp only [p₀', mid] at hp₀_lt ⊢; linarith) hp₀'_lt1.le hq)
  let L₀ := p_a - p₀'
  have hL₀_pos : 0 < L₀ := sub_pos.mpr hp₀'_lt_pa
  -- Constant from `fk_integrated_disc_bound` (using `2*(s/3)+1 ≥ s/3` for `s ≥ 3`):
  let C_disc : ℝ := ((d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (Real.log q + 1) * (3 : ℝ) ^ d) / 2
  have hCdisc_pos : 0 < C_disc := by
    have : 0 ≤ Real.log q := Real.log_nonneg hq
    positivity
  let C_s : ℕ := max 3 (Nat.ceil (2 * (d : ℝ) * (3 : ℝ) ^ d * C_disc / (L₀ * theta d p₀' q)))
  let C_R : ℕ := 2 * C_s + 3
  let c_step : ℝ := (theta d p₀' q / (4 * (d : ℝ) * (3 : ℝ) ^ (d - 1))) ^ 2
  let c_edge : ℝ := p_a / (p_a + q * (1 - p_a))
  have hc_step_pos : 0 < c_step := by positivity
  have hpa_pos : 0 < p_a := hp₀'_pos.trans hp₀'_lt_pa
  have hpa_lt1 : p_a < 1 := hpab.trans_lt hpb1
  have hc_edge_pos : 0 < c_edge := by
    have : 0 < 1 - p_a := sub_pos.mpr hpa_lt1
    positivity
  refine ⟨C_R, by dsimp only [C_R, C_s]; omega, (c_step * c_edge) ^ d, by positivity, ?_⟩
  intro k hk p hp x y hx hy
  have hCR1 : 1 ≤ C_R := by dsimp only [C_R, C_s]; omega
  have hk_le_CR : k ≤ C_R * k ^ d :=
    (Nat.le_self_pow (Nat.ne_of_gt hd) k).trans (Nat.le_mul_of_pos_left _ hCR1)
  let s := C_s * k ^ d
  have hs3 : 3 ≤ s := by
    have h1 : 3 ≤ C_s := le_max_left _ _
    have h2 : 1 ≤ k ^ d := Nat.one_le_pow d k (by omega)
    exact h1.trans (Nat.le_mul_of_pos_right C_s h2)
  have hR_ge : 2 * (k + s) + k ≤ C_R * k ^ d := by
    have hk_le : k ≤ k ^ d := Nat.le_self_pow (by omega) k
    dsimp only [C_R, s]; nlinarith
  -- Step 1: Pick `t ∈ [p₀', p_a]` with small `disc hd s t q`.
  have hcont_disc : ContinuousOn (fun t => disc hd s t q) (Set.Icc p₀' p_a) := by
    unfold disc
    have hcont_c : ∀ i : Fin d, ContinuousOn (fun t => centralDisc hd s t q i) (Set.Icc p₀' p_a) := by
      intro i; unfold centralDisc; simp only [show 1 ≤ s by omega, ↓reduceDIte]
      exact (((regionGraph (Box d s)).continuousOn_fkExpect (wiredPartition (Box d s)) hq0 _).sub
        ((regionGraph (Box d s)).continuousOn_fkExpect freePartition hq0 _)).mono
          (fun t ht => ⟨hp₀'_pos.trans_le ht.1, ht.2.trans_lt hpa_lt1⟩)
    let S : Finset (Fin d) := Finset.univ
    have hne : S.Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have : ∀ (T : Finset (Fin d)) (hT : T.Nonempty),
        ContinuousOn (fun t => T.sup' hT (fun i => centralDisc hd s t q i)) (Set.Icc p₀' p_a) := by
      intro T; induction T using Finset.induction_on with
      | empty => intro hT; exact absurd hT Finset.not_nonempty_empty
      | @insert a T' ha ih =>
        intro _
        by_cases hT' : T'.Nonempty
        · have h1 : ContinuousOn (fun t => max (centralDisc hd s t q a) (T'.sup' hT' (fun i => centralDisc hd s t q i)))
              (Set.Icc p₀' p_a) := (hcont_c a).sup (ih hT')
          exact h1.congr fun t _ => Finset.sup'_insert hT' (fun i => centralDisc hd s t q i)
        · have hT0 : T' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT'
          subst hT0
          exact (hcont_c a).congr fun t _ => (Finset.sup'_singleton _).symm
    exact this S hne
  have hint_disc := fk_integrated_disc_bound hd hs3 hq hp₀'_pos hp₀'_lt_pa.le hpa_lt1
  have hdisc_ub : ((d : ℝ) * (d : ℝ) * ((2 * s + 1 : ℝ) ^ (d - 1)) * Real.log q) /
      (2 * ((2 * ((s / 3 : ℕ) : ℝ) + 1) ^ d)) ≤ C_disc / (s : ℝ) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hnum_le : (2 * s + 1 : ℝ) ^ (d - 1) ≤ (3 * s : ℝ) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) (by
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
        linarith) _
    have hden_ge : ((s : ℝ) / 3) ^ d ≤ (2 * ((s / 3 : ℕ) : ℝ) + 1) ^ d :=
      pow_le_pow_left₀ (by positivity) (by
        have hlt : s < 3 * (s / 3 + 1) := by omega
        have h' : (s : ℝ) ≤ 3 * ((s / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast hlt.le
        have hq_nn : (0 : ℝ) ≤ ((s / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith) _
    have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg hq
    have h1 : (d : ℝ) * (d : ℝ) * (2 * s + 1 : ℝ) ^ (d - 1) * Real.log q ≤
        (d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (s : ℝ) ^ (d - 1) * (Real.log q + 1) := by
      have h3s : (3 * s : ℝ) ^ (d - 1) = (3 : ℝ) ^ (d - 1) * (s : ℝ) ^ (d - 1) := mul_pow _ _ _
      rw [h3s] at hnum_le
      have hA : 0 ≤ (d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (s : ℝ) ^ (d - 1) := by positivity
      calc (d : ℝ) * (d : ℝ) * (2 * s + 1 : ℝ) ^ (d - 1) * Real.log q
          ≤ (d : ℝ) * (d : ℝ) * ((3 : ℝ) ^ (d - 1) * (s : ℝ) ^ (d - 1)) * Real.log q := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le (by positivity)) hlog_nn
        _ = (d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (s : ℝ) ^ (d - 1) * Real.log q := by ring
        _ ≤ (d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (s : ℝ) ^ (d - 1) * (Real.log q + 1) := by linarith
    have hsd : (s : ℝ) ^ d = (s : ℝ) ^ (d - 1) * (s : ℝ) := by
      cases d with
      | zero => omega
      | succ m => simp [pow_succ]
    have hden_pos1 : 0 < 2 * (2 * ((s / 3 : ℕ) : ℝ) + 1) ^ d := by positivity
    have hden_pos2 : 0 < 2 * ((s : ℝ) / 3) ^ d := by positivity
    calc _ ≤ ((d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (s : ℝ) ^ (d - 1) * (Real.log q + 1)) /
            (2 * ((s : ℝ) / 3) ^ d) :=
          div_le_div₀ (by positivity) h1 hden_pos2 (by linarith)
      _ = C_disc / (s : ℝ) := by
          dsimp only [C_disc]
          rw [div_pow, hsd]
          field_simp
  obtain ⟨t, ht_mem, ht_disc⟩ := exists_param_le_avg_integral hp₀'_lt_pa hcont_disc (hint_disc.trans hdisc_ub)
  -- Step 2: Compare `φ^1_{B_{k+s}, t}(arm k)` and `φ^0_{B_{k+s}, t}(arm k)`.
  let armK (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d k)}) : Prop :=
    ∃ z : {w : Site d // w ∈ Box d k}, z.1 ∈ innerBoundary (Box d k) ∧
      (regionGraph (Box d k)).connRel freePartition ω ⟨0, zero_mem_Box d k⟩ z
  have hsand := fk_box_sandwich_event_diff hd (by omega : 1 ≤ s)
    (hp₀'_pos.trans_le ht_mem.1) (ht_mem.2.trans_lt hpa_lt1) hq armK
  have hwired_ge : theta d p₀' q ≤ (regionGraph (Box d (k + s))).fkEventProb (wiredPartition (Box d (k + s))) t q
      (fun ω => armK (fun e => ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
          Box_subset_Box_lat (by omega) hd'⟩⟩)) := by
    refine (theta_mono_p d hp₀'_pos.le ht_mem.1 (ht_mem.2.trans hpa_lt1.le) hq).trans ?_
    refine (theta_le_wiredArmProb d (k + s) (hp₀'_pos.trans_le ht_mem.1).le (ht_mem.2.trans hpa_lt1.le) hq).trans ?_
    refine (regionGraph (Box d (k + s))).fkEventProb_mono _ (hp₀'_pos.trans_le ht_mem.1).le
      (ht_mem.2.trans hpa_lt1.le) hq0 ?_
    intro ω harm
    exact arm_restrict_to_subbox (Box_subset_Box_lat (by omega)) (zero_mem_Box d k)
      (fun z hz hzb => by
        rw [mem_innerBoundary_Box_iff] at hzb ⊢
        obtain ⟨_, j, hj | hj⟩ := hzb
        · exact ⟨hz, j, Or.inl (by have := mem_Box_iff.mp hz j; omega)⟩
        · exact ⟨hz, j, Or.inr (by have := mem_Box_iff.mp hz j; omega)⟩) ω harm
  have herr_le : ((inducedEdges (Box d k)).card : ℝ) * disc hd s t q ≤ theta d p₀' q / 2 := by
    have hcard : ((inducedEdges (Box d k)).card : ℝ) ≤ (d : ℝ) * (3 * k : ℝ) ^ d := by
      have h1 : (inducedEdges (Box d k)).card ≤ d * (2 * k + 1) ^ d := card_inducedEdges_Box_le d k
      have h2 : (2 * k + 1) ^ d ≤ (3 * k) ^ d := Nat.pow_le_pow_left (by omega) d
      have h3 : ((d * (2 * k + 1) ^ d : ℕ) : ℝ) ≤ ((d * (3 * k) ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left d h2
      have h0 : ((inducedEdges (Box d k)).card : ℝ) ≤ ((d * (2 * k + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [Nat.cast_mul, Nat.cast_pow] using h0.trans h3
    have hCs_ge : 2 * (d : ℝ) * (3 : ℝ) ^ d * C_disc / (L₀ * theta d p₀' q) ≤ (C_s : ℝ) := by
      calc 2 * (d : ℝ) * (3 : ℝ) ^ d * C_disc / (L₀ * theta d p₀' q)
          ≤ (Nat.ceil (2 * (d : ℝ) * (3 : ℝ) ^ d * C_disc / (L₀ * theta d p₀' q)) : ℝ) := Nat.le_ceil _
        _ ≤ (C_s : ℝ) := by dsimp only [C_s]; exact_mod_cast le_max_right 3 _
    have hs_ge : 2 * (d : ℝ) * (3 : ℝ) ^ d * C_disc * (k : ℝ) ^ d / (L₀ * theta d p₀' q) ≤ (s : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) ^ d := by positivity
      calc _ = (2 * (d : ℝ) * (3 : ℝ) ^ d * C_disc / (L₀ * theta d p₀' q)) * (k : ℝ) ^ d := by ring
        _ ≤ (C_s : ℝ) * (k : ℝ) ^ d := mul_le_mul_of_nonneg_right hCs_ge hk_nn
        _ = (s : ℝ) := by dsimp only [s]; push_cast; ring
    have hdisc_nn : 0 ≤ disc hd s t q := disc_nonneg hd s (hp₀'_pos.trans_le ht_mem.1).le (ht_mem.2.trans hpa_lt1.le) hq
    calc ((inducedEdges (Box d k)).card : ℝ) * disc hd s t q
        ≤ (d : ℝ) * (3 * k : ℝ) ^ d * (C_disc / (s : ℝ) / L₀) :=
          mul_le_mul hcard ht_disc hdisc_nn (by positivity)
      _ = ((d : ℝ) * (3 : ℝ) ^ d * C_disc * (k : ℝ) ^ d) / (L₀ * (s : ℝ)) := by rw [mul_pow]; ring
      _ ≤ theta d p₀' q / 2 := by
          have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
          rw [div_le_div_iff₀ (mul_pos hL₀_pos hs_pos) (by norm_num : (0 : ℝ) < 2)]
          have := (div_le_iff₀ (mul_pos hL₀_pos hθ0)).mp hs_ge
          linarith
  have hfree_arm_k : theta d p₀' q / 2 ≤
      (regionGraph (Box d (k + s))).fkEventProb freePartition p q
        (fun ω => armK (fun e => ω ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
            Box_subset_Box_lat (by omega) hd'⟩⟩)) := by
    have h_t : theta d p₀' q / 2 ≤ (regionGraph (Box d (k + s))).fkEventProb freePartition t q
        (fun ω => armK (fun e => ω ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat (by omega) h1, h2⟩,
            Box_subset_Box_lat (by omega) hd'⟩⟩)) := by linarith
    refine h_t.trans ((regionGraph (Box d (k + s))).fkEventProb_mono_param le_rfl
      (hp₀'_pos.trans_le ht_mem.1).le (ht_mem.2.trans hp.1) (hp.2.trans hpb1.le) hq ?_)
    rintro ω₁ ω₂ hle ⟨z, hzb, hr⟩
    exact ⟨z, hzb, connRel_mono_cfg _ _ (fun e he => hle _ he) hr⟩
  -- Step 3: For each coordinate `j : Fin d`, connect `u_j` to `u_{j+1}` in free `B_{C_R * k^d}`!
  have hcoord_prob : ∀ (j : Fin d) (u : Site d) (hu : u ∈ Box d k) (v : ℤ) (hv : v ∈ Set.Icc (-(k : ℤ)) (k : ℤ)),
      ∃ hu' : Function.update u j v ∈ Box d k,
        c_step * c_edge / ((k : ℝ) ^ (2 * (d - 1))) ≤
        (regionGraph (Box d (C_R * k ^ d))).fkEventProb freePartition p q
          (fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
            ⟨u, Box_subset_Box_lat hk_le_CR hu⟩
            ⟨Function.update u j v, Box_subset_Box_lat hk_le_CR hu'⟩) := by
    intro j u hu v hv
    have hu' : Function.update u j v ∈ Box d k := by
      rw [mem_Box_iff]; intro l; by_cases hl : l = j
      · subst hl; rw [Function.update_self]; exact hv
      · rw [Function.update_of_ne hl]; exact mem_Box_iff.mp hu l
    refine ⟨hu', ?_⟩
    have hp0 : 0 < p := hpa_pos.trans_le hp.1
    have hp1 : p < 1 := hp.2.trans_lt hpb1
    have hdiff_le : (v - u j).natAbs ≤ 2 * k := by
      have hum := mem_Box_iff.mp hu j
      have hv1 : -(k : ℤ) ≤ v := hv.1
      have hv2 : v ≤ (k : ℤ) := hv.2
      omega
    let r := (v - u j).natAbs / 2
    let rem := (v - u j).natAbs % 2
    have hrk : r ≤ k := by omega
    have hrem : rem = 0 ∨ rem = 1 := by omega
    let sgn : Bool := decide (u j ≤ v)
    let u_mid := Function.update u j (u j + if sgn then (2 * r : ℤ) else -(2 * r : ℤ))
    have hsub_u : translateRegion u (Box d (2 * (k + s))) ⊆ Box d (C_R * k ^ d) := by
      intro z hz; rw [mem_translateRegion_iff, mem_Box_iff] at hz
      have hum := mem_Box_iff.mp hu
      rw [mem_Box_iff]; intro l
      have h1 := hz l; have h2 := hum l; simp only [Pi.sub_apply] at h1
      have hR : 2 * (k + s) + k ≤ C_R * k ^ d := hR_ge
      exact ⟨by omega, by omega⟩
    have hum_in : u_mid ∈ translateRegion u (Box d (2 * (k + s))) := by
      rw [mem_translateRegion_iff, mem_Box_iff]; intro l
      dsimp only [u_mid]; simp only [Pi.sub_apply]
      by_cases hl : l = j
      · subst hl; rw [Function.update_self]; split_ifs <;> omega
      · rw [Function.update_of_ne hl]; constructor <;> omega
    have hstep1 : c_step / ((k : ℝ) ^ (2 * (d - 1))) ≤
        (regionGraph (Box d (C_R * k ^ d))).fkEventProb freePartition p q
          (fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
            ⟨u, Box_subset_Box_lat hk_le_CR hu⟩
            ⟨u_mid, hsub_u hum_in⟩) := by
      by_cases hr0 : r = 0
      · have heq : u_mid = u := by
          funext l; dsimp only [u_mid]; by_cases hl : l = j
          · subst hl; rw [Function.update_self, hr0]; split_ifs <;> simp
          · rw [Function.update_of_ne hl]
        have h1 : (regionGraph (Box d (C_R * k ^ d))).fkEventProb freePartition p q
            (fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
              ⟨u, Box_subset_Box_lat hk_le_CR hu⟩
              ⟨u_mid, hsub_u hum_in⟩) = 1 := by
          have : (⟨u_mid, hsub_u hum_in⟩ : {z // z ∈ Box d (C_R * k ^ d)}) =
              ⟨u, Box_subset_Box_lat hk_le_CR hu⟩ := Subtype.ext heq
          rw [this]; unfold fkEventProb
          have hall1 : ∀ ω, @ite ℝ ((regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
              ⟨u, Box_subset_Box_lat hk_le_CR hu⟩
              ⟨u, Box_subset_Box_lat hk_le_CR hu⟩)
              (Classical.propDecidable _) ((regionGraph (Box d (C_R * k ^ d))).fkProb freePartition p q ω) 0 =
              (regionGraph (Box d (C_R * k ^ d))).fkProb freePartition p q ω := fun ω =>
            if_pos (Relation.EqvGen.refl _)
          simp_rw [hall1]
          exact (regionGraph (Box d (C_R * k ^ d))).sum_fkProb_eq_one freePartition hp0.le hp1.le hq0
        rw [h1]
        have hθ_le1 : theta d p₀' q ≤ 1 := theta_le_one d hp₀'_pos.le (hp₀'_lt_pa.trans hpa_lt1).le hq
        have hc_le1 : c_step ≤ 1 := by
          dsimp only [c_step]
          have : theta d p₀' q / (4 * (d : ℝ) * (3 : ℝ) ^ (d - 1)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
            nlinarith
          exact pow_le_one₀ (by positivity) this
        exact div_le_one_of_le₀ (hc_le1.trans (one_le_pow₀ (by exact_mod_cast hk))) (by positivity)
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have harm_r : theta d p₀' q / 2 ≤
            (regionGraph (Box d (k + s))).fkEventProb freePartition p q
              (fun ω => ∃ z : {w : Site d // w ∈ Box d r}, z.1 ∈ innerBoundary (Box d r) ∧
                (regionGraph (Box d (k + s))).connRel freePartition ω ⟨0, zero_mem_Box d (k + s)⟩
                  ⟨z.1, Box_subset_Box_lat (by omega) z.2⟩) := by
          refine hfree_arm_k.trans ((regionGraph (Box d (k + s))).fkEventProb_mono _ hp0.le hp1.le hq0 ?_)
          rintro ω ⟨z, hzb, hr⟩
          have hr_sub := arm_restrict_to_subbox (Box_subset_Box_lat hrk) (zero_mem_Box d r)
            (fun w hw hwb => by
              rw [mem_innerBoundary_Box_iff] at hwb ⊢
              obtain ⟨_, l, hl | hl⟩ := hwb
              · exact ⟨hw, l, Or.inl (by have := mem_Box_iff.mp hw l; omega)⟩
              · exact ⟨hw, l, Or.inr (by have := mem_Box_iff.mp hw l; omega)⟩) _ ⟨z, hzb, hr⟩
          obtain ⟨w, hwb, hwr⟩ := hr_sub
          exact ⟨w, hwb, connRel_lift_region (Box_subset_Box_lat (by omega)) ω hwr⟩
        have hks : k ≤ s := by
          have h1 : 3 ≤ C_s := le_max_left _ _
          have h2 : k ≤ k ^ d := Nat.le_self_pow (by omega) k
          dsimp only [s]; nlinarith
        obtain ⟨ht_in, hax⟩ := free_axial_step_all_axes hd hr1 hrk hks hp0 hp1 hq (by positivity) harm_r j sgn
        -- Translate from `0` to `u` and enlarge to `Box d (C_R * k^d)`.
        have htr : (regionGraph (Box d (2 * (k + s)))).fkEventProb freePartition p q
            (fun ω => (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
              ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨_, ht_in⟩) =
          (regionGraph (translateRegion u (Box d (2 * (k + s))))).fkEventProb freePartition p q
            (fun ω => (regionGraph (translateRegion u (Box d (2 * (k + s))))).connRel freePartition ω
              ⟨u, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d (2 * (k + s)))⟩
              ⟨u_mid, hum_in⟩) := by
          let iso := regionTranslateIso u (Box d (2 * (k + s))) false
          have hiso_eq := iso.fkEventProb_eq p q (fun ω =>
            (regionGraph (translateRegion u (Box d (2 * (k + s))))).connRel freePartition ω
              ⟨u, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d (2 * (k + s)))⟩
              ⟨u_mid, hum_in⟩)
          simp only [Bool.false_eq_true, ↓reduceIte] at hiso_eq
          rw [hiso_eq]
          unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
          have hiff : (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
              ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨_, ht_in⟩ ↔
            (regionGraph (translateRegion u (Box d (2 * (k + s))))).connRel freePartition (iso.pushCfg ω)
              ⟨u, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d (2 * (k + s)))⟩
              ⟨u_mid, hum_in⟩ := by
            have h0 : iso.vertEquiv ⟨0, zero_mem_Box d (2 * (k + s))⟩ =
                ⟨u, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d (2 * (k + s)))⟩ :=
              Subtype.ext (by change u + 0 = u; simp)
            have h1 : iso.vertEquiv ⟨_, ht_in⟩ = ⟨u_mid, hum_in⟩ :=
              Subtype.ext (by
                funext l; change u l + Function.update (0 : Site d) j _ l = u_mid l
                dsimp only [u_mid]; by_cases hl : l = j <;> [subst hl; simp [hl]]; simp)
            have hc := iso.connRel_iff ω ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨_, ht_in⟩
            simp only [Bool.false_eq_true, ↓reduceIte] at hc
            rwa [h0, h1] at hc
          by_cases h : (regionGraph (Box d (2 * (k + s)))).connRel freePartition ω
              ⟨0, zero_mem_Box d (2 * (k + s))⟩ ⟨_, ht_in⟩
          · exact (if_pos h).trans (if_pos (hiff.mp h)).symm
          · exact (if_neg h).trans (if_neg (mt hiff.mpr h)).symm
        have hstep_c : c_step / ((k : ℝ) ^ (2 * (d - 1))) ≤
            (theta d p₀' q / 2 / (2 * (d : ℝ) * (2 * k + 1 : ℝ) ^ (d - 1))) ^ 2 := by
          have h2k : (2 * k + 1 : ℝ) ≤ 3 * k := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          have hden : 2 * (d : ℝ) * (2 * k + 1 : ℝ) ^ (d - 1) ≤
              2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (k : ℝ) ^ (d - 1) := by
            have h1 := pow_le_pow_left₀ (by positivity) h2k (d - 1)
            rw [mul_pow] at h1; nlinarith [show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity]
          have hq1 : theta d p₀' q / (4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (k : ℝ) ^ (d - 1)) ≤
              theta d p₀' q / 2 / (2 * (d : ℝ) * (2 * k + 1 : ℝ) ^ (d - 1)) := by
            rw [div_div]
            exact div_le_div_of_nonneg_left hθ0.le (by positivity) (by linarith)
          have hsq := pow_le_pow_left₀ (by positivity) hq1 2
          refine le_trans (le_of_eq ?_) hsq
          dsimp only [c_step]; rw [div_pow, div_pow, mul_pow, ← pow_mul, show (d - 1) * 2 = 2 * (d - 1) by ring]; ring
        exact hstep_c.trans (hax.trans (htr.le.trans (free_conn_mono_region hsub_u _ hum_in hp0 hp1 hq)))
    -- Step 3b: Handle remainder step `rem ∈ {0, 1}` using `fk_single_edge_open_ge` + `fk_fkg_events`.
    have hstep2 : c_edge ≤
        (regionGraph (Box d (C_R * k ^ d))).fkEventProb freePartition p q
          (fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
            ⟨u_mid, hsub_u hum_in⟩
            ⟨Function.update u j v, Box_subset_Box_lat hk_le_CR hu'⟩) := by
      have hc_mono : c_edge ≤ p / (p + q * (1 - p)) := by
        dsimp only [c_edge]
        rw [div_le_div_iff₀ (by have := sub_pos.mpr hpa_lt1; positivity)
          (by have := sub_pos.mpr hp1; positivity)]
        nlinarith [hp.1]
      rcases hrem with h0 | h1
      · have heq : u_mid = Function.update u j v := by
          funext l; dsimp only [u_mid]; by_cases hl : l = j
          · subst hl; rw [Function.update_self, Function.update_self]
            dsimp only [sgn]; split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
          · rw [Function.update_of_ne hl, Function.update_of_ne hl]
        have hprob1 : (regionGraph (Box d (C_R * k ^ d))).fkEventProb freePartition p q
            (fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
              ⟨u_mid, hsub_u hum_in⟩
              ⟨Function.update u j v, Box_subset_Box_lat hk_le_CR hu'⟩) = 1 := by
          have : (⟨u_mid, hsub_u hum_in⟩ : {z // z ∈ Box d (C_R * k ^ d)}) =
              ⟨Function.update u j v, Box_subset_Box_lat hk_le_CR hu'⟩ := Subtype.ext heq
          rw [this]; unfold fkEventProb
          have hall1 : ∀ ω, @ite ℝ ((regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
              ⟨Function.update u j v, Box_subset_Box_lat hk_le_CR hu'⟩
              ⟨Function.update u j v, Box_subset_Box_lat hk_le_CR hu'⟩)
              (Classical.propDecidable _) ((regionGraph (Box d (C_R * k ^ d))).fkProb freePartition p q ω) 0 =
              (regionGraph (Box d (C_R * k ^ d))).fkProb freePartition p q ω := fun ω =>
            if_pos (Relation.EqvGen.refl _)
          simp_rw [hall1]
          exact (regionGraph (Box d (C_R * k ^ d))).sum_fkProb_eq_one freePartition hp0.le hp1.le hq0
        rw [hprob1]; refine hc_mono.trans ?_
        rw [div_le_one (by have := sub_pos.mpr hp1; positivity)]
        exact le_add_of_nonneg_right (mul_nonneg hq0.le (sub_nonneg.mpr hp1.le))
      · by_cases hsgn : u j ≤ v
        · have hst : stepPos u_mid j = Function.update u j v := by
            funext l; dsimp only [stepPos, u_mid]
            by_cases hl : l = j
            · subst hl; rw [Function.update_self, Function.update_self, Function.update_self]
              dsimp only [sgn]; simp only [hsgn, decide_true, ↓reduceIte]; omega
            · rw [Function.update_of_ne hl, Function.update_of_ne hl, Function.update_of_ne hl]
          have he : (u_mid, j) ∈ inducedEdges (Box d (C_R * k ^ d)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_u hum_in, Finset.mem_univ _⟩,
              hst.symm ▸ Box_subset_Box_lat hk_le_CR hu'⟩
          let eObj : {e : LatticeEdge d // e ∈ inducedEdges (Box d (C_R * k ^ d))} := ⟨(u_mid, j), he⟩
          refine hc_mono.trans ((fk_single_edge_open_ge (regionGraph (Box d (C_R * k ^ d))) freePartition hp0 hp1 hq eObj).trans ?_)
          exact (regionGraph (Box d (C_R * k ^ d))).fkEventProb_mono freePartition hp0.le hp1.le hq0
            (A := fun ω => ω eObj = true)
            (B := fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
              ⟨u_mid, hsub_u hum_in⟩
              ⟨Function.update u j v, Box_subset_Box_lat hk_le_CR hu'⟩)
            fun ω hopen => by
              have hdst : (regionGraph (Box d (C_R * k ^ d))).dst eObj =
                  ⟨Function.update u j v, Box_subset_Box_lat hk_le_CR hu'⟩ :=
                Subtype.ext hst
              exact Relation.EqvGen.rel _ _ (Or.inr ⟨eObj, hopen, Or.inl ⟨rfl, hdst⟩⟩)
        · have hst : stepPos (Function.update u j v) j = u_mid := by
            funext l; dsimp only [stepPos, u_mid]
            by_cases hl : l = j
            · subst hl; rw [Function.update_self, Function.update_self, Function.update_self]
              dsimp only [sgn]; simp only [hsgn, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
            · rw [Function.update_of_ne hl, Function.update_of_ne hl, Function.update_of_ne hl]
          have he : (Function.update u j v, j) ∈ inducedEdges (Box d (C_R * k ^ d)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Box_subset_Box_lat hk_le_CR hu', Finset.mem_univ _⟩,
              hst.symm ▸ hsub_u hum_in⟩
          let eObj : {e : LatticeEdge d // e ∈ inducedEdges (Box d (C_R * k ^ d))} := ⟨(Function.update u j v, j), he⟩
          refine hc_mono.trans ((fk_single_edge_open_ge (regionGraph (Box d (C_R * k ^ d))) freePartition hp0 hp1 hq eObj).trans ?_)
          exact (regionGraph (Box d (C_R * k ^ d))).fkEventProb_mono freePartition hp0.le hp1.le hq0
            (A := fun ω => ω eObj = true)
            (B := fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
              ⟨u_mid, hsub_u hum_in⟩
              ⟨Function.update u j v, Box_subset_Box_lat hk_le_CR hu'⟩)
            fun ω hopen => by
              have hdst : (regionGraph (Box d (C_R * k ^ d))).dst eObj =
                  ⟨u_mid, hsub_u hum_in⟩ := Subtype.ext hst
              exact Relation.EqvGen.rel _ _ (Or.inr ⟨eObj, hopen, Or.inr ⟨rfl, hdst⟩⟩)
    have hfkg := (regionGraph (Box d (C_R * k ^ d))).fk_fkg_events freePartition hp0.le hp1.le hq
      (A := fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
        ⟨u, Box_subset_Box_lat hk_le_CR hu⟩ ⟨u_mid, hsub_u hum_in⟩)
      (B := fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
        ⟨u_mid, hsub_u hum_in⟩ ⟨Function.update u j v, Box_subset_Box_lat hk_le_CR hu'⟩)
      (fun _ _ hle hr => connRel_mono_cfg _ _ hle hr)
      (fun _ _ hle hr => connRel_mono_cfg _ _ hle hr)
    have htr := (regionGraph (Box d (C_R * k ^ d))).fkEventProb_mono freePartition hp0.le hp1.le hq0
      (A := fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
        ⟨u, Box_subset_Box_lat hk_le_CR hu⟩ ⟨u_mid, hsub_u hum_in⟩ ∧
        (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
        ⟨u_mid, hsub_u hum_in⟩ ⟨Function.update u j v, Box_subset_Box_lat hk_le_CR hu'⟩)
      (B := fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
        ⟨u, Box_subset_Box_lat hk_le_CR hu⟩
        ⟨Function.update u j v, Box_subset_Box_lat hk_le_CR hu'⟩)
      (fun _ ⟨h1, h2⟩ => Relation.EqvGen.trans _ _ _ h1 h2)
    calc c_step * c_edge / ((k : ℝ) ^ (2 * (d - 1)))
        = (c_step / ((k : ℝ) ^ (2 * (d - 1)))) * c_edge := by ring
      _ ≤ _ := (mul_le_mul hstep1 hstep2 hc_edge_pos.le
          ((regionGraph (Box d (C_R * k ^ d))).fkEventProb_nonneg freePartition hp0.le hp1.le hq0 _)).trans
          (hfkg.trans htr)
  -- Step 4: Chain all `d` coordinates from `x` to `y` via `fk_fkg_events`!
  have hchain : ∀ m ≤ d,
      ∃ hm : (fun l : Fin d => if l.val < m then y l else x l) ∈ Box d k,
        (c_step * c_edge / ((k : ℝ) ^ (2 * (d - 1)))) ^ m ≤
        (regionGraph (Box d (C_R * k ^ d))).fkEventProb freePartition p q
          (fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
            ⟨x, Box_subset_Box_lat hk_le_CR hx⟩
            ⟨fun l : Fin d => if l.val < m then y l else x l,
              Box_subset_Box_lat hk_le_CR hm⟩) := by
    intro m hm; induction m with
    | zero =>
      have h0 : (fun l : Fin d => if l.val < 0 then y l else x l) = x := by funext l; simp
      have h0m : (fun l : Fin d => if l.val < 0 then y l else x l) ∈ Box d k := h0.symm ▸ hx
      refine ⟨h0m, ?_⟩
      let vx : {z : Site d // z ∈ Box d (C_R * k ^ d)} :=
        ⟨x, Box_subset_Box_lat hk_le_CR hx⟩
      have heq0 : (⟨fun l : Fin d => if l.val < 0 then y l else x l,
          Box_subset_Box_lat hk_le_CR h0m⟩ : {z // z ∈ Box d (C_R * k ^ d)}) = vx :=
        Subtype.ext h0
      rw [heq0, pow_zero]; unfold fkEventProb
      have hall1 : ∑ ω, @ite ℝ ((regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω vx vx)
          (Classical.propDecidable _) ((regionGraph (Box d (C_R * k ^ d))).fkProb freePartition p q ω) 0 =
          ∑ ω, (regionGraph (Box d (C_R * k ^ d))).fkProb freePartition p q ω :=
        Finset.sum_congr rfl fun ω _ => if_pos (Relation.EqvGen.refl _)
      exact ((regionGraph (Box d (C_R * k ^ d))).sum_fkProb_eq_one freePartition (hpa_pos.trans_le hp.1).le
        (hp.2.trans_lt hpb1).le hq0).ge.trans_eq hall1.symm
    | succ m ih =>
      obtain ⟨hxm, hpm⟩ := ih (Nat.le_of_succ_le hm)
      let im : Fin d := ⟨m, hm⟩
      obtain ⟨hxm1', hstep⟩ := hcoord_prob im (fun l => if l.val < m then y l else x l) hxm (y im) (mem_Box_iff.mp hy im)
      have heq_next : Function.update (fun l : Fin d => if l.val < m then y l else x l) im (y im) =
          (fun l : Fin d => if l.val < m + 1 then y l else x l) := by
        funext l; by_cases hl : l = im
        · subst hl; simp [im]
        · rw [Function.update_of_ne hl]
          have : l.val ≠ m := fun h => hl (Fin.ext h)
          by_cases hlt : l.val < m <;> [simp [hlt, Nat.lt_succ_of_lt hlt]; simp [hlt, show ¬ l.val < m + 1 by omega]]
      have hxm1 : (fun l : Fin d => if l.val < m + 1 then y l else x l) ∈ Box d k := heq_next ▸ hxm1'
      refine ⟨hxm1, ?_⟩
      let v_x : {w : Site d // w ∈ Box d (C_R * k ^ d)} :=
        ⟨x, Box_subset_Box_lat hk_le_CR hx⟩
      let v_m : {w : Site d // w ∈ Box d (C_R * k ^ d)} :=
        ⟨fun l => if l.val < m then y l else x l, Box_subset_Box_lat hk_le_CR hxm⟩
      let v_m1' : {w : Site d // w ∈ Box d (C_R * k ^ d)} :=
        ⟨Function.update (fun l => if l.val < m then y l else x l) im (y im),
          Box_subset_Box_lat hk_le_CR hxm1'⟩
      let v_m1 : {w : Site d // w ∈ Box d (C_R * k ^ d)} :=
        ⟨fun l => if l.val < m + 1 then y l else x l, Box_subset_Box_lat hk_le_CR hxm1⟩
      have hv_eq : v_m1' = v_m1 := Subtype.ext heq_next
      have hfkg := (regionGraph (Box d (C_R * k ^ d))).fk_fkg_events freePartition
        (hpa_pos.trans_le hp.1).le (hp.2.trans_lt hpb1).le hq
        (A := fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω v_x v_m)
        (B := fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω v_m v_m1')
        (fun _ _ hle hr => connRel_mono_cfg _ _ hle hr)
        (fun _ _ hle hr => connRel_mono_cfg _ _ hle hr)
      have htr := (regionGraph (Box d (C_R * k ^ d))).fkEventProb_mono freePartition
        (hpa_pos.trans_le hp.1).le (hp.2.trans_lt hpb1).le hq0
        (A := fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω v_x v_m ∧
          (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω v_m v_m1')
        (B := fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω v_x v_m1')
        (fun _ ⟨h1, h2⟩ => Relation.EqvGen.trans _ _ _ h1 h2)
      rw [pow_succ]
      refine (mul_le_mul hpm hstep (by positivity)
        ((regionGraph (Box d (C_R * k ^ d))).fkEventProb_nonneg freePartition
          (hpa_pos.trans_le hp.1).le (hp.2.trans_lt hpb1).le hq0 _)).trans ((hfkg.trans htr).trans_eq ?_)
      rw [hv_eq]
  obtain ⟨hyd, hpd⟩ := hchain d le_rfl
  have heq_y : (fun l : Fin d => if l.val < d then y l else x l) = y := by funext l; simp [l.isLt]
  have hcongr_y : ∀ {a b : Site d} (ha : a ∈ Box d (C_R * k ^ d)) (hb : b ∈ Box d (C_R * k ^ d)),
      a = b →
      (regionGraph (Box d (C_R * k ^ d))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
          ⟨x, Box_subset_Box_lat hk_le_CR hx⟩ ⟨a, ha⟩) =
      (regionGraph (Box d (C_R * k ^ d))).fkEventProb freePartition p q
        (fun ω => (regionGraph (Box d (C_R * k ^ d))).connRel freePartition ω
          ⟨x, Box_subset_Box_lat hk_le_CR hx⟩ ⟨b, hb⟩) := by
    intro a b ha hb h; subst h; rfl
  refine le_trans (le_of_eq ?_) (hpd.trans_eq (hcongr_y _ _ heq_y))
  rw [div_pow, ← pow_mul, show 2 * (d - 1) * d = 2 * d * (d - 1) by ring]

end FkSlab
