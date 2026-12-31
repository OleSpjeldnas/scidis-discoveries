import FkSlab.LinksAmplify

/-!
# §3 Box Amplification, `lemma_links`, and §4 Case 1 (`FkSlab.LinksJoins`)

Completes §3 and §4 Case 1 from `proof.tex`:
1. `fk_box_amplification`: amplifies an axial step from `deficit_axial_step` at `p₀`
   into a `2m`-ball-to-`2m`-ball connection inside `B_{7T}` (within free `B_{10T}`)
   with failure probability `≤ T^(-c₂)` at `p_b`.
2. `lemma_links`: §3 *Joins* — deterministic station sequence using
   `TorusLocal.exists_good_local_param` and `PowerLaw.fk_power_law_h`, giving both
   the free link lower bound at `p_+` and the infinite-wired disconnection `o(1)` bound at `p'`.
3. `case1_seed`: §4 Case 1 — when `r(T) T^b ≥ 10^4 T`, establishes `\eqref{seed}` at `p_* = p'`.
-/

namespace FkSlab

open scoped Classical
open FinGraph MeasureTheory

/-! ### 1. Full amplification of an axial step (`fk_box_amplification`) -/

/-- Helper: `z ↦ torus_eventU` probability is continuous on `(0, 1)`. -/
lemma continuousOn_torus_eventU {d k n M : ℕ} (hM : n ≤ M) {q a b : ℝ}
    (hq0 : 0 < q) (ha0 : 0 < a) (hb1 : b < 1) :
    ContinuousOn (fun t => (torusGraph d M).fkEventProb freePartition t q
      (torus_eventU (k := k) hM)) (Set.Icc a b) := by
  have heq : (fun t => (torusGraph d M).fkEventProb freePartition t q (torus_eventU (k := k) hM)) =
      (fun t => (torusGraph d M).fkExpect freePartition t q
        (fun ω => if torus_eventU (k := k) hM ω then (1 : ℝ) else 0)) :=
    funext fun t => fkEventProb_eq_fkExpect' (torusGraph d M) freePartition t q _
  rw [heq]
  exact ((torusGraph d M).continuousOn_fkExpect freePartition hq0 _).mono
    fun t ht => ⟨ha0.trans_le ht.1, ht.2.trans_lt hb1⟩

/-- Helper: `f_U` upper bounds `eventU z (3*J) I` in `free B_{10T}` uniformly over `z ∈ B_{8T}`
whenever `I + T ≤ 2 * T` (i.e. `I ≤ T`) and `3 * J ≤ I`. -/
lemma free_box_eventU_le_common {d J I T : ℕ} (hd : 0 < d) (h3J : 1 ≤ 3 * J)
    (h3JI : 3 * J ≤ I) (hIT : I ≤ T) (hT3 : 3 ≤ T)
    {Λ : Finset (Site d)} {z : Site d} (hz : translateRegion z (Box d (I + T)) ⊆ Λ)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    let hsubI : translateRegion z (Box d I) ⊆ Λ :=
      Finset.Subset.trans (fun w hw => by
        rw [mem_translateRegion_iff] at hw ⊢; exact Box_subset_Box_lat (Nat.le_add_right I T) hw) hz
    (regionGraph Λ).fkEventProb freePartition p q (eventU z (3 * J) I hsubI) ≤
    (torusGraph d (I + T + 1)).fkEventProb freePartition p q
      (torus_eventU (k := 3 * J) (by omega : I ≤ I + T + 1)) +
    2 * ((inducedEdges (Box d I)).card : ℝ) * disc hd T p q := by
  intro hsubI
  let M : ℕ := I + T + 1
  have hIM : I ≤ M := by omega
  have hITM : I + T ≤ M := by omega
  let A_loc : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d I)} → Prop :=
    eventU (0 : Site d) (3 * J) I (by intro w hw; rw [mem_translateRegion_iff] at hw; simpa using hw)
  -- Transfer `eventU z (3*J) I` in `Λ` to `eventU 0 (3*J) I` in `translateRegion (-z) Λ`
  -- and compare with `free (Box d I)` via `fk_region_any_event_diff_free`.
  have hsub_0 : Box d (I + T) ⊆ translateRegion (-z) Λ := by
    intro w hw; rw [mem_translateRegion_iff]
    exact hz (mem_translateRegion_iff.mpr (by
      have : w - -z - z = w := by funext k; simp
      rwa [this]))
  have h1 := fk_region_any_event_diff_free hd (by omega : 1 ≤ T) hsub_0 freePartition
    (fun u v h => Or.inl (by exact h)) hp0 hp1 hq A_loc
  have h2 := torus_any_event_diff_free_auto hd (by omega : 1 ≤ T) hITM hp0 hp1 hq A_loc
  -- Relate `eventU z (3*J) I` in `Λ` to `eventU 0 (3*J) I` in `translateRegion (-z) Λ` via `regionTranslateIso`.
  have htr : (regionGraph Λ).fkEventProb freePartition p q (eventU z (3 * J) I hsubI) =
      (regionGraph (translateRegion (-z) Λ)).fkEventProb freePartition p q
        (fun ω => A_loc (fun e => ω ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) h1'), h2'⟩,
            hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) hd')⟩⟩)) := by
    let iso := regionTranslateIso (-z) Λ false
    have h := iso.fkExpect_eq p q (fun ω => if A_loc (fun e => ω ⟨e.1, by
      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) h1'), h2'⟩,
        hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) hd')⟩⟩) then (1 : ℝ) else 0)
    rw [fkEventProb_eq_fkExpect', fkEventProb_eq_fkExpect']
    rw [show (regionGraph (translateRegion (-z) Λ)).fkExpect freePartition p q _ =
        (regionGraph Λ).fkExpect freePartition p q _ from by
      simpa only [Bool.false_eq_true, ↓reduceIte] using h]
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1; congr 1
    -- Translation by `-z` sends `eventU z (3*J) I` to `eventU 0 (3*J) I`.
    let BI := translateRegion z (Box d I)
    have htr_BI : translateRegion (-z) BI = Box d I := by
      ext w; rw [mem_translateRegion_iff, mem_translateRegion_iff]
      have : w - -z - z = w := by funext k; simp
      rw [this]
    have hiff : eventU z (3 * J) I hsubI ω ↔
        A_loc (fun e => iso.pushCfg ω ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) h1'), h2'⟩,
            hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) hd')⟩⟩) := by
      let res_z : Config {e : LatticeEdge d // e ∈ inducedEdges BI} := fun e =>
        ω ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsubI h1', h2'⟩, hsubI hd'⟩⟩
      let res_0 : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d I)} := fun e =>
        iso.pushCfg ω ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) h1'), h2'⟩,
            hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) hd')⟩⟩
      have hconn_tr : ∀ a b : {w : Site d // w ∈ BI},
          (regionGraph BI).connRel freePartition res_z a b ↔
          (regionGraph (Box d I)).connRel freePartition res_0
            ⟨a.1 - z, mem_translateRegion_iff.mp a.2⟩
            ⟨b.1 - z, mem_translateRegion_iff.mp b.2⟩ := by
        intro a b; constructor
        · have hfwd : ∀ x y : {w : Site d // w ∈ BI},
              (regionGraph BI).connRel freePartition res_z x y →
              (regionGraph (Box d I)).connRel freePartition res_0
                ⟨x.1 - z, mem_translateRegion_iff.mp x.2⟩
                ⟨y.1 - z, mem_translateRegion_iff.mp y.2⟩ := by
            intro x y h; induction h with
            | rel x y hxy =>
              rcases hxy with rfl | ⟨e, he, hend⟩
              · exact Relation.EqvGen.refl _
              · have he0 : (e.1.1 - z, e.1.2) ∈ inducedEdges (Box d I) := by
                  rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                  rcases Finset.mem_product.mp hp' with ⟨h1', _⟩
                  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                    ⟨mem_translateRegion_iff.mp h1', Finset.mem_univ _⟩, ?_⟩
                  have hs_eq : stepPos (e.1.1 - z) e.1.2 = stepPos e.1.1 e.1.2 - z := by
                    funext k; dsimp only [stepPos]; by_cases hk : k = e.1.2 <;> simp [hk]; ring
                  rw [hs_eq]; exact mem_translateRegion_iff.mp hd'
                have hres_e : res_0 ⟨(e.1.1 - z, e.1.2), he0⟩ = true := by
                  change ω (iso.edgeEquiv.symm _) = true
                  have hsym : iso.edgeEquiv.symm ⟨(e.1.1 - z, e.1.2), by
                      rcases Finset.mem_filter.mp he0 with ⟨hp', hd'⟩
                      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                        ⟨hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) h1'), h2'⟩,
                        hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) hd')⟩⟩ =
                    ⟨e.1, by
                      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsubI h1', h2'⟩, hsubI hd'⟩⟩ := by
                    apply iso.edgeEquiv.injective; rw [iso.edgeEquiv.apply_symm_apply]
                    apply Subtype.ext; exact Prod.ext (by funext k; dsimp [iso, regionTranslateIso]; ring) rfl
                  rw [hsym]; exact he
                refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 - z, e.1.2), he0⟩, hres_e, ?_⟩)
                have hs_eq : stepPos (e.1.1 - z) e.1.2 = stepPos e.1.1 e.1.2 - z := by
                  funext k; dsimp only [stepPos]; by_cases hk : k = e.1.2 <;> simp [hk]; ring
                rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; exact ⟨Subtype.ext (by have h' : e.1.1 = x.1 := congrArg (fun t : {w : Site d // w ∈ BI} => t.1) h1; change e.1.1 - z = x.1 - z; rw [h']),
                               Subtype.ext (by have h' : stepPos e.1.1 e.1.2 = y.1 := congrArg (fun t : {w : Site d // w ∈ BI} => t.1) h2; change stepPos (e.1.1 - z) e.1.2 = y.1 - z; rw [hs_eq, h'])⟩
                · right; exact ⟨Subtype.ext (by have h' : e.1.1 = y.1 := congrArg (fun t : {w : Site d // w ∈ BI} => t.1) h1; change e.1.1 - z = y.1 - z; rw [h']),
                                Subtype.ext (by have h' : stepPos e.1.1 e.1.2 = x.1 := congrArg (fun t : {w : Site d // w ∈ BI} => t.1) h2; change stepPos (e.1.1 - z) e.1.2 = x.1 - z; rw [hs_eq, h'])⟩
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
          exact hfwd a b
        · have hbwd : ∀ x y : {w : Site d // w ∈ Box d I},
              (regionGraph (Box d I)).connRel freePartition res_0 x y →
              (regionGraph BI).connRel freePartition res_z
                ⟨x.1 + z, mem_translateRegion_iff.mpr (by simpa using x.2)⟩
                ⟨y.1 + z, mem_translateRegion_iff.mpr (by simpa using y.2)⟩ := by
            intro x y h; induction h with
            | rel x y hxy =>
              rcases hxy with rfl | ⟨e, he, hend⟩
              · exact Relation.EqvGen.refl _
              · have hez : (e.1.1 + z, e.1.2) ∈ inducedEdges BI := by
                  rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                  rcases Finset.mem_product.mp hp' with ⟨h1', _⟩
                  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                    ⟨mem_translateRegion_iff.mpr (by simpa using h1'), Finset.mem_univ _⟩, ?_⟩
                  have hs_eq : stepPos (e.1.1 + z) e.1.2 = stepPos e.1.1 e.1.2 + z := by
                    funext k; dsimp only [stepPos]; by_cases hk : k = e.1.2 <;> simp [hk]; ring
                  rw [hs_eq]; exact mem_translateRegion_iff.mpr (by simpa using hd')
                have hres_e : res_z ⟨(e.1.1 + z, e.1.2), hez⟩ = true := by
                  change ω (iso.edgeEquiv.symm _) = true at he
                  have hsym : iso.edgeEquiv.symm ⟨e.1, by
                      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
                      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                        ⟨hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) h1'), h2'⟩,
                        hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) hd')⟩⟩ =
                    ⟨(e.1.1 + z, e.1.2), by
                      rcases Finset.mem_filter.mp hez with ⟨hp', hd'⟩
                      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsubI h1', h2'⟩, hsubI hd'⟩⟩ := by
                    apply iso.edgeEquiv.injective; rw [iso.edgeEquiv.apply_symm_apply]
                    apply Subtype.ext; exact Prod.ext (by funext k; dsimp [iso, regionTranslateIso]; ring) rfl
                  rw [hsym] at he; exact he
                refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨(e.1.1 + z, e.1.2), hez⟩, hres_e, ?_⟩)
                have hs_eq : stepPos (e.1.1 + z) e.1.2 = stepPos e.1.1 e.1.2 + z := by
                  funext k; dsimp only [stepPos]; by_cases hk : k = e.1.2 <;> simp [hk]; ring
                rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; exact ⟨Subtype.ext (by have h' : e.1.1 = x.1 := congrArg (fun t : {w : Site d // w ∈ Box d I} => t.1) h1; change e.1.1 + z = x.1 + z; rw [h']),
                               Subtype.ext (by have h' : stepPos e.1.1 e.1.2 = y.1 := congrArg (fun t : {w : Site d // w ∈ Box d I} => t.1) h2; change stepPos (e.1.1 + z) e.1.2 = y.1 + z; rw [hs_eq, h'])⟩
                · right; exact ⟨Subtype.ext (by have h' : e.1.1 = y.1 := congrArg (fun t : {w : Site d // w ∈ Box d I} => t.1) h1; change e.1.1 + z = y.1 + z; rw [h']),
                                Subtype.ext (by have h' : stepPos e.1.1 e.1.2 = x.1 := congrArg (fun t : {w : Site d // w ∈ Box d I} => t.1) h2; change stepPos (e.1.1 + z) e.1.2 = x.1 + z; rw [hs_eq, h'])⟩
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
          intro h; simpa only [sub_add_cancel] using hbwd _ _ h
      have hmem_0t : ∀ w : Site d, w ∈ translateRegion (0 : Site d) (Box d I) ↔ w ∈ Box d I :=
        fun w => by rw [mem_translateRegion_iff, sub_zero]
      have hsub_0t_I : ∀ {e : LatticeEdge d}, e ∈ inducedEdges (translateRegion (0 : Site d) (Box d I)) →
          e ∈ inducedEdges (Box d I) := fun he => by
        rcases Finset.mem_filter.mp he with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hmem_0t _).mp h1', h2'⟩, (hmem_0t _).mp hd'⟩
      have hsub_I_0t : ∀ {e : LatticeEdge d}, e ∈ inducedEdges (Box d I) →
          e ∈ inducedEdges (translateRegion (0 : Site d) (Box d I)) := fun he => by
        rcases Finset.mem_filter.mp he with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hmem_0t _).mpr h1', h2'⟩, (hmem_0t _).mpr hd'⟩
      let res_0t : Config {e : LatticeEdge d // e ∈ inducedEdges (translateRegion (0 : Site d) (Box d I))} :=
        fun e => res_0 ⟨e.1, hsub_0t_I e.2⟩
      have hconn_0t : ∀ a b : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d I)},
          (regionGraph (translateRegion (0 : Site d) (Box d I))).connRel freePartition res_0t a b ↔
          (regionGraph (Box d I)).connRel freePartition res_0 ⟨a.1, (hmem_0t _).mp a.2⟩ ⟨b.1, (hmem_0t _).mp b.2⟩ := by
        intro a b; constructor
        · have hfwd : ∀ x y : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d I)},
              (regionGraph (translateRegion (0 : Site d) (Box d I))).connRel freePartition res_0t x y →
              (regionGraph (Box d I)).connRel freePartition res_0 ⟨x.1, (hmem_0t _).mp x.2⟩ ⟨y.1, (hmem_0t _).mp y.2⟩ := by
            intro x y h; induction h with
            | rel x y hxy =>
              rcases hxy with rfl | ⟨e, he, hend⟩
              · exact Relation.EqvGen.refl _
              · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, hsub_0t_I e.2⟩, he, ?_⟩)
                rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d I)} => z.1) h1),
                    Subtype.ext (congrArg (fun z : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d I)} => z.1) h2)⟩
                · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d I)} => z.1) h1),
                    Subtype.ext (congrArg (fun z : {w : Site d // w ∈ translateRegion (0 : Site d) (Box d I)} => z.1) h2)⟩
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
          exact hfwd a b
        · have hbwd : ∀ x y : {w : Site d // w ∈ Box d I},
              (regionGraph (Box d I)).connRel freePartition res_0 x y →
              (regionGraph (translateRegion (0 : Site d) (Box d I))).connRel freePartition res_0t
                ⟨x.1, (hmem_0t _).mpr x.2⟩ ⟨y.1, (hmem_0t _).mpr y.2⟩ := by
            intro x y h; induction h with
            | rel x y hxy =>
              rcases hxy with rfl | ⟨e, he, hend⟩
              · exact Relation.EqvGen.refl _
              · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, hsub_I_0t e.2⟩, he, ?_⟩)
                rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d I} => z.1) h1),
                    Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d I} => z.1) h2)⟩
                · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d I} => z.1) h1),
                    Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d I} => z.1) h2)⟩
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
          exact hbwd _ _
      have hbd_0t : ∀ w : Site d, w ∈ innerBoundary (translateRegion (0 : Site d) (Box d I)) ↔
          w ∈ innerBoundary (Box d I) := fun w => by
        rw [innerBoundary_translateRegion, mem_translateRegion_iff, sub_zero]
      have hsub_add : ∀ w : Site d, w ∈ Box d I → w + z ∈ BI := fun w hw =>
        mem_translateRegion_iff.mpr (by change w + z - z ∈ Box d I; rwa [add_sub_cancel_right])
      constructor
      · rintro ⟨x, y, hxk, hyk, ⟨b₁, hb₁, hxb₁⟩, ⟨b₂, hb₂, hyb₂⟩, hneq⟩
        have hx0 : x.1 - z ∈ translateRegion (0 : Site d) (Box d I) := (hmem_0t _).mpr (mem_translateRegion_iff.mp x.2)
        have hy0 : y.1 - z ∈ translateRegion (0 : Site d) (Box d I) := (hmem_0t _).mpr (mem_translateRegion_iff.mp y.2)
        have hb₁0 : b₁.1 - z ∈ translateRegion (0 : Site d) (Box d I) := (hmem_0t _).mpr (mem_translateRegion_iff.mp b₁.2)
        have hb₂0 : b₂.1 - z ∈ translateRegion (0 : Site d) (Box d I) := (hmem_0t _).mpr (mem_translateRegion_iff.mp b₂.2)
        refine ⟨⟨x.1 - z, hx0⟩, ⟨y.1 - z, hy0⟩,
          by rw [mem_translateRegion_iff, sub_zero]; exact mem_translateRegion_iff.mp hxk,
          by rw [mem_translateRegion_iff, sub_zero]; exact mem_translateRegion_iff.mp hyk,
          ⟨⟨b₁.1 - z, hb₁0⟩,
            (hbd_0t _).mpr (by rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hb₁; exact hb₁),
            (hconn_0t ⟨x.1 - z, hx0⟩ ⟨b₁.1 - z, hb₁0⟩).mpr ((hconn_tr x b₁).mp hxb₁)⟩,
          ⟨⟨b₂.1 - z, hb₂0⟩,
            (hbd_0t _).mpr (by rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hb₂; exact hb₂),
            (hconn_0t ⟨y.1 - z, hy0⟩ ⟨b₂.1 - z, hb₂0⟩).mpr ((hconn_tr y b₂).mp hyb₂)⟩,
          fun hc => hneq ((hconn_tr x y).mpr ((hconn_0t ⟨x.1 - z, hx0⟩ ⟨y.1 - z, hy0⟩).mp hc))⟩
      · rintro ⟨x, y, hxk, hyk, ⟨b₁, hb₁, hxb₁⟩, ⟨b₂, hb₂, hyb₂⟩, hneq⟩
        have hxI : x.1 ∈ Box d I := (hmem_0t _).mp x.2
        have hyI : y.1 ∈ Box d I := (hmem_0t _).mp y.2
        have hb₁I : b₁.1 ∈ Box d I := (hmem_0t _).mp b₁.2
        have hb₂I : b₂.1 ∈ Box d I := (hmem_0t _).mp b₂.2
        have hxB : x.1 + z ∈ BI := hsub_add x.1 hxI
        have hyB : y.1 + z ∈ BI := hsub_add y.1 hyI
        have hb₁B : b₁.1 + z ∈ BI := hsub_add b₁.1 hb₁I
        have hb₂B : b₂.1 + z ∈ BI := hsub_add b₂.1 hb₂I
        refine ⟨⟨x.1 + z, hxB⟩, ⟨y.1 + z, hyB⟩,
          mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; rwa [mem_translateRegion_iff, sub_zero] at hxk),
          mem_translateRegion_iff.mpr (by rw [add_sub_cancel_right]; rwa [mem_translateRegion_iff, sub_zero] at hyk),
          ⟨⟨b₁.1 + z, hb₁B⟩,
            by rw [innerBoundary_translateRegion, mem_translateRegion_iff, add_sub_cancel_right]; exact (hbd_0t _).mp hb₁,
            (hconn_tr ⟨x.1 + z, hxB⟩ ⟨b₁.1 + z, hb₁B⟩).mpr (by
              have h1 : (⟨x.1 + z - z, mem_translateRegion_iff.mp hxB⟩ : {w : Site d // w ∈ Box d I}) = ⟨x.1, hxI⟩ :=
                Subtype.ext (add_sub_cancel_right x.1 z)
              have h2 : (⟨b₁.1 + z - z, mem_translateRegion_iff.mp hb₁B⟩ : {w : Site d // w ∈ Box d I}) = ⟨b₁.1, hb₁I⟩ :=
                Subtype.ext (add_sub_cancel_right b₁.1 z)
              rw [h1, h2]; exact (hconn_0t x b₁).mp hxb₁)⟩,
          ⟨⟨b₂.1 + z, hb₂B⟩,
            by rw [innerBoundary_translateRegion, mem_translateRegion_iff, add_sub_cancel_right]; exact (hbd_0t _).mp hb₂,
            (hconn_tr ⟨y.1 + z, hyB⟩ ⟨b₂.1 + z, hb₂B⟩).mpr (by
              have h1 : (⟨y.1 + z - z, mem_translateRegion_iff.mp hyB⟩ : {w : Site d // w ∈ Box d I}) = ⟨y.1, hyI⟩ :=
                Subtype.ext (add_sub_cancel_right y.1 z)
              have h2 : (⟨b₂.1 + z - z, mem_translateRegion_iff.mp hb₂B⟩ : {w : Site d // w ∈ Box d I}) = ⟨b₂.1, hb₂I⟩ :=
                Subtype.ext (add_sub_cancel_right b₂.1 z)
              rw [h1, h2]; exact (hconn_0t y b₂).mp hyb₂)⟩,
          fun hc => hneq (by
            have h1 : (⟨x.1 + z - z, mem_translateRegion_iff.mp hxB⟩ : {w : Site d // w ∈ Box d I}) = ⟨x.1, hxI⟩ :=
              Subtype.ext (add_sub_cancel_right x.1 z)
            have h2 : (⟨y.1 + z - z, mem_translateRegion_iff.mp hyB⟩ : {w : Site d // w ∈ Box d I}) = ⟨y.1, hyI⟩ :=
              Subtype.ext (add_sub_cancel_right y.1 z)
            have hc' := (hconn_tr ⟨x.1 + z, hxB⟩ ⟨y.1 + z, hyB⟩).mp hc
            rw [h1, h2] at hc'
            exact (hconn_0t x y).mpr hc')⟩
    dsimp only
    by_cases hev : eventU z (3 * J) I hsubI ω
    · rw [ite_eq_left hev, ite_eq_left (hiff.mp hev)]
    · rw [ite_eq_right hev, ite_eq_right (fun hx => hev (hiff.mpr hx))]
  rw [htr]
  have h1' := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).1
  have htor_eq : (torusGraph d M).fkEventProb freePartition p q
      (fun ω => A_loc (fun e => ω ↑((torusBoxEdgeEquiv hITM).symm
        ⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Box_subset_Box_lat (Nat.le_add_right I T) h1', h2'⟩,
            Box_subset_Box_lat (Nat.le_add_right I T) hd'⟩⟩))) =
      (torusGraph d M).fkEventProb freePartition p q (torus_eventU (k := 3 * J) hIM) := rfl
  have h2'' : (regionGraph (Box d (I + T))).fkEventProb freePartition p q
      (fun ω => A_loc (fun e => ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Box_subset_Box_lat (Nat.le_add_right I T) h1', h2'⟩,
          Box_subset_Box_lat (Nat.le_add_right I T) hd'⟩⟩)) -
      (torusGraph d M).fkEventProb freePartition p q (torus_eventU (k := 3 * J) hIM) ≤
      ((inducedEdges (Box d I)).card : ℝ) * disc hd T p q := by
    have hdiff_eq : ∀ (a b c : ℝ), -c ≤ b - a → a - b ≤ c := fun _ _ _ h => by linarith
    exact hdiff_eq _ _ _ (by rw [← htor_eq]; exact h2')
  have h_res_eq : (regionGraph (translateRegion (-z) Λ)).fkEventProb freePartition p q
      (fun ω => A_loc (fun e => ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) h1'), h2'⟩,
          hsub_0 (Box_subset_Box_lat (Nat.le_add_right I T) hd')⟩⟩)) ≤
      (torusGraph d M).fkEventProb freePartition p q (torus_eventU (k := 3 * J) hIM) +
      2 * ((inducedEdges (Box d I)).card : ℝ) * disc hd T p q := by
    linarith [h1', h2'']
  exact h_res_eq



private lemma nat_div_ge_half_div {m K : ℕ} (hK : 0 < K) (hKm : K ≤ m) :
    (m : ℝ) / (2 * (K : ℝ)) ≤ ((m / K : ℕ) : ℝ) := by
  have hdiv : m < K * (m / K + 1) := by
    have := Nat.div_add_mod m K; have := Nat.mod_lt m hK; nlinarith
  have hcast : (m : ℝ) < (K : ℝ) * (((m / K : ℕ) : ℝ) + 1) := by exact_mod_cast hdiv
  have hmK1 : (1 : ℝ) ≤ ((m / K : ℕ) : ℝ) := by exact_mod_cast (Nat.div_pos hKm hK)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [div_le_iff₀ (mul_pos (by norm_num) hK_pos)]
  have h2 : (K : ℝ) * (((m / K : ℕ) : ℝ) + 1) ≤ (K : ℝ) * (2 * ((m / K : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hK_pos.le
  linarith

private lemma rpow_le_third_of_double_gap {T x γ : ℝ} (hT1 : 1 ≤ T) (hT0 : 0 < T)
    (hgap : 2 * γ ≤ x) (hTγ : 6 ≤ T ^ γ) :
    T ^ (-x) ≤ T ^ (-γ) / 3 := by
  have hr1 : T ^ (-x) ≤ T ^ (-γ - γ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have h3 : T ^ (-γ - γ) = T ^ (-γ) / T ^ γ := by rw [← Real.rpow_sub hT0]
  rw [h3] at hr1
  exact hr1.trans (div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hT0 _).le (by norm_num) (by linarith))

set_option maxHeartbeats 2000000 in
/-- **Box amplification (`§3 Amplification`)**:
given fixed exponents `δ, h, a, g, l, i, j > 0` satisfying
  `3 * d^2 * δ < 1/2`, `h < 1/(4*d)`, `a < h*δ/4`, `g < a/2`, `l < g*δ/4`, `i < l/2`, `j < i*δ/2`,
there exist `c₂ > 0` and `T₀ : ℕ` such that for all `T ≥ T₀`, setting
`m = ⌊T^l⌋`, and for any `target : Site d` and initial lower bound
  `c_init / (log T)^4 ≤ φ^0_{B_{10T}, p_a, q}(ballConn target m (6*T))`,
we have
  `1 - φ^0_{B_{10T}, p_b, q}(ballConn target (2*m) (7*T)) ≤ T^(-c₂)`. -/
theorem fk_box_amplification {d : ℕ} (hd : 0 < d) {q p_a p_b c_init : ℝ}
    (hq : 1 ≤ q) (hpc_lt : pc d q < p_a) (hpab : p_a < p_b) (hpb1 : p_b < 1)
    (hc_init : 0 < c_init)
    {δ h a g l i j : ℝ}
    (hδ0 : 0 < δ) (hδ_hi : 3 * (d : ℝ) ^ 2 * δ < 1 / 2)
    (hh0 : 0 < h) (hh_hi : h < 1 / (4 * (d : ℝ)))
    (ha0 : 0 < a) (ha_hi : a < h * δ / 4)
    (hg0 : 0 < g) (hg_hi : g < a / 2)
    (hl0 : 0 < l) (hl_hi : l < g * δ / 4)
    (hi0 : 0 < i) (hi_hi : i < l / 2)
    (hj0 : 0 < j) (hj_hi : j < i * δ / 2) :
    ∃ (c₂ : ℝ) (T₀ : ℕ), 0 < c₂ ∧ 16 ≤ T₀ ∧
      ∀ (T : ℕ), T₀ ≤ T →
        let m : ℕ := ⌊(T : ℝ) ^ l⌋₊
        ∀ (target : Site d),
          (c_init / (Real.log (T : ℝ)) ^ 4 ≤
            (regionGraph (Box d (10 * T))).fkEventProb freePartition p_a q
              (ballConn target m (6 * T) (Box_subset_Box_lat (by omega)))) →
          1 - (regionGraph (Box d (10 * T))).fkEventProb freePartition p_b q
            (ballConn target (2 * m) (7 * T) (Box_subset_Box_lat (by omega))) ≤
          (T : ℝ) ^ (-c₂) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hpa0 : 0 < p_a := lt_of_le_of_lt (show 0 ≤ pc d q from Real.sInf_nonneg fun _ hp => hp.1.1) hpc_lt
  have hpb0 : 0 < p_b := lt_trans hpa0 hpab
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let cfe : ℝ := (p_a / (p_a + q * (1 - p_a))) * (1 - p_b)
  have hcfe_pos : 0 < cfe := by
    have h1 : 0 < 1 - p_b := by linarith
    have h2 : 0 < p_a + q * (1 - p_a) := by nlinarith
    positivity
  let χ : ℝ := min (i / 8) (1 / 4)
  have hχ_pos : 0 < χ := lt_min (by positivity) (by norm_num)
  let γ : ℝ := min (min (j / 2) χ) (l / 2 - i) / 2
  have hγ_pos : 0 < γ := by
    have : 0 < l / 2 - i := by linarith
    have : 0 < min (j / 2) χ := lt_min (by positivity) hχ_pos
    positivity
  let ρ : ℝ := 4 * 1024 * Real.log 3 / (cfe * γ) + 1
  have hρ_pos : 0 < ρ := by positivity
  let c₂ : ℝ := (p_b - p_a) * Real.log 3 / (4 * ρ)
  have hc₂_pos : 0 < c₂ := by
    have : 0 < p_b - p_a := by linarith
    positivity
  obtain ⟨C_U, hCU_pos, htor_U⟩ := fk_torus_integrated_U_bound hd hq hpc_lt hpab.le hpb1
  let C_d : ℝ := (d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * Real.log q * (2 : ℝ) ^ d + 1
  have hCd_pos : 0 < C_d := by have := Real.log_nonneg hq; positivity
  have hdisc_int : ∀ R : ℕ, 3 ≤ R → (∫ t in p_a..p_b, disc hd R t q) ≤ C_d / (R : ℝ) := by
    intro R hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    refine (fk_integrated_disc_bound hd hR hq hpa0 hpab.le hpb1).trans ?_
    have hnum : (2 * (R : ℝ) + 1) ^ (d - 1) ≤ (3 * (R : ℝ)) ^ (d - 1) := by
      have h1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hR_half : ((R : ℝ) / 2) ^ d ≤ (2 * ((R / 3 : ℕ) : ℝ) + 1) ^ d := by
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have hnat : R ≤ 4 * (R / 3) + 2 := by omega
      have hcast : (R : ℝ) ≤ 4 * ((R / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
      linarith
    have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg hq
    have hpow_eq : (3 * (R : ℝ)) ^ (d - 1) / ((R : ℝ) / 2) ^ d =
        (3 : ℝ) ^ (d - 1) * (2 : ℝ) ^ d / (R : ℝ) := by
      have hd1 : d - 1 + 1 = d := by omega
      rw [mul_pow, div_pow]
      field_simp
      rw [show (R : ℝ) ^ (d - 1) * (R : ℝ) = (R : ℝ) ^ d by rw [← pow_succ, hd1]]
    calc (d : ℝ) * (d : ℝ) * (2 * (R : ℝ) + 1) ^ (d - 1) * Real.log q /
            (2 * (2 * ((R / 3 : ℕ) : ℝ) + 1) ^ d)
        ≤ (d : ℝ) * (d : ℝ) * (3 * (R : ℝ)) ^ (d - 1) * Real.log q / ((R : ℝ) / 2) ^ d := by
          have h1 : 0 ≤ (d : ℝ) * (d : ℝ) * (3 * (R : ℝ)) ^ (d - 1) * Real.log q := by positivity
          have h2 : ((R : ℝ) / 2) ^ d ≤ 2 * (2 * ((R / 3 : ℕ) : ℝ) + 1) ^ d := by
            have hnn : 0 ≤ (2 * ((R / 3 : ℕ) : ℝ) + 1) ^ d := by positivity
            linarith
          calc _ ≤ (d : ℝ) * (d : ℝ) * (3 * (R : ℝ)) ^ (d - 1) * Real.log q /
                  (2 * (2 * ((R / 3 : ℕ) : ℝ) + 1) ^ d) := by gcongr
            _ ≤ _ := by gcongr
      _ = ((d : ℝ) * (d : ℝ) * (3 : ℝ) ^ (d - 1) * Real.log q * (2 : ℝ) ^ d) / (R : ℝ) := by
          have : (d : ℝ) * (d : ℝ) * (3 * (R : ℝ)) ^ (d - 1) * Real.log q / ((R : ℝ) / 2) ^ d =
              (d : ℝ) * (d : ℝ) * Real.log q * ((3 * (R : ℝ)) ^ (d - 1) / ((R : ℝ) / 2) ^ d) := by ring
          rw [this, hpow_eq]; ring
      _ ≤ C_d / (R : ℝ) := by gcongr; dsimp only [C_d]; linarith
  -- Choose `T₀` large enough for all asymptotic inequalities (power-law comparisons + level-set thresholds).
  have hT₀_exists : ∃ T₀ : ℕ, 16 ≤ T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
      let m : ℕ := ⌊(T : ℝ) ^ l⌋₊
      let I : ℕ := ⌊(T : ℝ) ^ i⌋₊
      let J : ℕ := ⌊(T : ℝ) ^ j⌋₊
      let b : ℝ := (T : ℝ) ^ (-γ)
      let K : ℕ := ⌊(p_b - p_a) * Real.log (T : ℝ) / (2 * ρ)⌋₊
      let k₁ : ℕ := ⌈5 * Real.log (Real.log (T : ℝ))⌉₊
      3 ≤ J ∧ 3 * J ≤ I ∧ I ≤ T ∧ 3 ≤ T ∧ 4 ≤ m ∧ 2 ≤ K ∧ k₁ + 1 ≤ K ∧ K ≤ m ∧ K ≤ T ∧
      (p_b - p_a) * Real.log (T : ℝ) / (4 * ρ) ≤ ((K - k₁ : ℕ) : ℝ) ∧
      (1 : ℝ) / 2 ≤ (3 : ℝ) ^ k₁ * (c_init / (Real.log (T : ℝ)) ^ 4) ∧
      (K : ℝ) * (ρ / Real.log (T : ℝ)) ≤ (p_b - p_a) / 2 ∧
      (T : ℝ) ^ (j / 2) * (C_d / (J : ℝ)) +
        (T : ℝ) ^ χ * (C_U * ((3 * J : ℝ) ^ (3 * d ^ 2)) / (I : ℝ) +
          2 * ((inducedEdges (Box d I)).card : ℝ) * (C_d / (T : ℝ))) ≤ (p_b - p_a) / 2 ∧
      (T : ℝ) ^ (-(j / 2)) + (T : ℝ) ^ (-χ) +
        (2 * (I : ℝ) + 1) * (2 / (((m / K : ℕ) : ℝ)) + 1 / (((T / K : ℕ) : ℝ))) ≤ b ∧
      b ≤ (1 : ℝ) / 65536 ∧
      2 * (2 * b ^ ((1 : ℝ) / 4)) / cfe < 1 ∧
      (2 * (2 * b ^ ((1 : ℝ) / 4)) / cfe) ^ ((1 : ℝ) / 4) ≤
        4 * Real.log 3 / Real.log (cfe / (2 * (2 * b ^ ((1 : ℝ) / 4)))) ∧
      4 * (2 * b ^ ((1 : ℝ) / 4)) ≤ cfe ^ 2 := by
    -- Every single one of these inequalities is elementary `T^ε → ∞` for positive exponents!
    have hlog_ge : ∀ x : ℝ, 0 < x → ∃ N : ℕ, 16 ≤ N ∧ ∀ T : ℕ, N ≤ T → x ≤ (T : ℝ) := fun x _ =>
      ⟨max 16 ⌈x⌉₊, le_max_left _ _, fun T hT => (Nat.le_ceil x).trans (by exact_mod_cast (le_max_right 16 _).trans hT)⟩
    have hrpow_gt : ∀ (e M : ℝ), 0 < e → ∃ N : ℕ, 16 ≤ N ∧ ∀ T : ℕ, N ≤ T → M ≤ (T : ℝ) ^ e := by
      intro e M he
      obtain ⟨N, hN16, hN⟩ := hlog_ge (max 1 M ^ (1 / e)) (by positivity)
      refine ⟨N, hN16, fun T hT => ?_⟩
      have h1 := Real.rpow_le_rpow (by positivity) (hN T hT) he.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one] at h1
      exact (le_max_right 1 M).trans h1
    -- Helper: `C * (log T)^5 ≤ T^e` for any `e > 0`, `C > 0`.
    have hlog_pow_le_rpow : ∀ (e C : ℝ), 0 < e → 0 < C →
        ∃ N : ℕ, 16 ≤ N ∧ ∀ T : ℕ, N ≤ T → C * (Real.log (T : ℝ)) ^ 5 ≤ (T : ℝ) ^ e := by
      intro e C he hC
      obtain ⟨N, hN16, hN⟩ := hrpow_gt (e / 6) (max 1 ((12 / e) ^ 5 * C)) (by positivity)
      refine ⟨N, hN16, fun T hT => ?_⟩
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
      have hlog_le : Real.log (T : ℝ) ≤ (6 / e) * (T : ℝ) ^ (e / 6) := by
        have h1 : Real.log ((T : ℝ) ^ (e / 6)) ≤ (T : ℝ) ^ (e / 6) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos _)
        rw [Real.log_rpow hT_pos] at h1
        have : Real.log (T : ℝ) ≤ (6 / e) * (T : ℝ) ^ (e / 6) := by
          have := mul_le_mul_of_nonneg_left (show (e / 6) * Real.log (T : ℝ) ≤ (T : ℝ) ^ (e / 6) by linarith)
            (show 0 ≤ 6 / e by positivity)
          have hcancel : (6 / e) * ((e / 6) * Real.log (T : ℝ)) = Real.log (T : ℝ) := by field_simp
          linarith
        exact this
      have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))
      have hpow5 : (Real.log (T : ℝ)) ^ 5 ≤ (6 / e) ^ 5 * (T : ℝ) ^ (5 * e / 6) := by
        calc _ ≤ ((6 / e) * (T : ℝ) ^ (e / 6)) ^ 5 := pow_le_pow_left₀ hlog_nn hlog_le 5
          _ = (6 / e) ^ 5 * ((T : ℝ) ^ (e / 6)) ^ (5 : ℕ) := mul_pow _ _ _
          _ = (6 / e) ^ 5 * (T : ℝ) ^ (5 * e / 6) := by
              congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; push_cast; ring
      have hbig : C * (6 / e) ^ 5 ≤ (T : ℝ) ^ (e / 6) := by
        refine le_trans ?_ (hN T hT)
        refine le_trans ?_ (le_max_right 1 _)
        have : (6 / e) ^ 5 ≤ (12 / e) ^ 5 := pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) 5
        nlinarith
      calc C * (Real.log (T : ℝ)) ^ 5
          ≤ C * ((6 / e) ^ 5 * (T : ℝ) ^ (5 * e / 6)) := mul_le_mul_of_nonneg_left hpow5 hC.le
        _ = (C * (6 / e) ^ 5) * (T : ℝ) ^ (5 * e / 6) := by ring
        _ ≤ (T : ℝ) ^ (e / 6) * (T : ℝ) ^ (5 * e / 6) := mul_le_mul_of_nonneg_right hbig (by positivity)
        _ = (T : ℝ) ^ e := by rw [← Real.rpow_add hT_pos]; congr 1; ring
    have hlog_ge_c : ∀ M : ℝ, ∃ N : ℕ, 16 ≤ N ∧ ∀ T : ℕ, N ≤ T → M ≤ Real.log (T : ℝ) := fun M =>
      ⟨max 16 (Nat.ceil (Real.exp M) + 1), le_max_left _ _, fun T hT => by
        have h1 : Real.exp M ≤ (T : ℝ) := (Nat.le_ceil _).trans (by
          exact_mod_cast (show Nat.ceil (Real.exp M) ≤ T by
            have := (le_max_right 16 _).trans hT; omega))
        calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
          _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos M) h1⟩
    -- Collect individual thresholds and take `max`.
    obtain ⟨N1, hN1_16, hN1⟩ := hrpow_gt j 8 hj0
    have hδ_lt1 : δ < 1 := by
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ d ^ 2 by nlinarith)
      nlinarith
    have hi_lt_l : i < l := by linarith
    have hl_lt_g : l < g := by nlinarith
    have hg_lt_a : g < a := by linarith
    have ha_lt_h : a < h := by nlinarith
    have hj_lt_i : j < i := by nlinarith
    obtain ⟨N2, _, hN2⟩ := hrpow_gt (i - j) 8 (by linarith)
    have hi_lt1 : i < 1 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hdiv : 1 / (4 * (d : ℝ)) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    have hl_lt1 : l < 1 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hdiv : 1 / (4 * (d : ℝ)) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith
    obtain ⟨N3, _, hN3⟩ := hrpow_gt (1 - i) 2 (by linarith)
    obtain ⟨N4, _, hN4⟩ := hrpow_gt l 8 hl0
    obtain ⟨N5, _, hN5⟩ := hlog_ge_c (max (16 * ρ / (p_b - p_a) + 1) (max (1 / (2 * c_init) + 1) 16))
    have hlog_log_small : ∃ N : ℕ, 16 ≤ N ∧ ∀ T : ℕ, N ≤ T →
        ((⌈5 * Real.log (Real.log (T : ℝ))⌉₊ : ℕ) : ℝ) + 1 ≤ (p_b - p_a) * Real.log (T : ℝ) / (4 * ρ) := by
      let c' : ℝ := (p_b - p_a) / (4 * ρ)
      have hc'_pos : 0 < c' := by
        have : 0 < p_b - p_a := by linarith
        positivity
      obtain ⟨N, hN16, hN⟩ := hlog_ge_c (max (Real.exp 2) ((20 / c') ^ 2))
      refine ⟨N, hN16, fun T hT => ?_⟩
      have hL_ge : max (Real.exp 2) ((20 / c') ^ 2) ≤ Real.log (T : ℝ) := hN T hT
      have hL_pos : 0 < Real.log (T : ℝ) := lt_of_lt_of_le (Real.exp_pos 2) ((le_max_left _ _).trans hL_ge)
      have hll_le : Real.log (Real.log (T : ℝ)) ≤ 2 * (Real.log (T : ℝ)) ^ ((1 : ℝ) / 2) := by
        have h1 : Real.log ((Real.log (T : ℝ)) ^ ((1 : ℝ) / 2)) ≤ (Real.log (T : ℝ)) ^ ((1 : ℝ) / 2) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos _)
        rw [Real.log_rpow hL_pos] at h1; linarith
      have hll_nn : 0 ≤ Real.log (Real.log (T : ℝ)) :=
        Real.log_nonneg (by calc (1 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
          _ ≤ Real.log (T : ℝ) := (le_max_left _ _).trans hL_ge)
      have hceil_le : (⌈5 * Real.log (Real.log (T : ℝ))⌉₊ : ℝ) ≤ 5 * Real.log (Real.log (T : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hsqrt_big : 20 / c' ≤ (Real.log (T : ℝ)) ^ ((1 : ℝ) / 2) := by
        have := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hL_ge) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at this
      have h20 : 20 * (Real.log (T : ℝ)) ^ ((1 : ℝ) / 2) ≤ c' * Real.log (T : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hsqrt_big (Real.rpow_nonneg hL_pos.le (1 / 2))
        rw [show (Real.log (T : ℝ)) ^ ((1 : ℝ) / 2) * (Real.log (T : ℝ)) ^ ((1 : ℝ) / 2) = Real.log (T : ℝ) by
          rw [← Real.rpow_add hL_pos]; norm_num] at hmul
        have := mul_le_mul_of_nonneg_left hmul hc'_pos.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hc'_pos.ne'] at this
      have hsqrt_ge1 : 1 ≤ (Real.log (T : ℝ)) ^ ((1 : ℝ) / 2) := by
        have h1 : 1 ≤ Real.log (T : ℝ) := (by have := Real.add_one_le_exp (2 : ℝ); linarith : (1 : ℝ) ≤ Real.exp 2).trans
          ((le_max_left _ _).trans hL_ge)
        exact Real.one_le_rpow h1 (by norm_num)
      calc (⌈5 * Real.log (Real.log (T : ℝ))⌉₊ : ℝ) + 1
          ≤ 5 * Real.log (Real.log (T : ℝ)) + 2 := by linarith
        _ ≤ 10 * (Real.log (T : ℝ)) ^ ((1 : ℝ) / 2) + 2 := by linarith
        _ ≤ 20 * (Real.log (T : ℝ)) ^ ((1 : ℝ) / 2) := by linarith
        _ ≤ c' * Real.log (T : ℝ) := h20
        _ = (p_b - p_a) * Real.log (T : ℝ) / (4 * ρ) := by dsimp only [c']; ring
    obtain ⟨N6, _, hN6⟩ := hlog_log_small
    -- Bad-measure bound: `T^(-j/2) * 2*C_d + T^(χ + 3*d^2*j - i) * ... + T^(χ + d*i - 1) * ... ≤ (p_b - p_a)/2`.
    have he_U1 : 0 < i - 3 * (d : ℝ) ^ 2 * j - χ := by
      have h1 : 3 * (d : ℝ) ^ 2 * j < i / 4 := by
        have h2 : j < i * δ / 2 := hj_hi
        have h3 : 3 * (d : ℝ) ^ 2 * δ < 1 / 2 := hδ_hi
        nlinarith
      have h2 : χ ≤ i / 8 := min_le_left _ _
      linarith
    have he_U2 : 0 < 1 - (d : ℝ) * i - χ := by
      have h1 : (d : ℝ) * i < 1 / 4 := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        have : i < h := by linarith
        have : (d : ℝ) * h < 1 / 4 := by
          have := mul_lt_mul_of_pos_left hh_hi hd_pos
          field_simp at this ⊢; linarith
        nlinarith
      have h2 : χ ≤ 1 / 4 := min_le_right _ _
      linarith
    have hgap_pos : 0 < p_b - p_a := by linarith
    obtain ⟨N7, _, hN7⟩ := hrpow_gt (j / 2) (12 * C_d / (p_b - p_a)) (by positivity)
    obtain ⟨N8, _, hN8⟩ := hrpow_gt (i - 3 * (d : ℝ) ^ 2 * j - χ)
      (12 * C_U * (3 : ℝ) ^ (3 * d ^ 2) / (p_b - p_a)) he_U1
    obtain ⟨N9, _, hN9⟩ := hrpow_gt (1 - (d : ℝ) * i - χ)
      (12 * (d : ℝ) * (3 : ℝ) ^ d * C_d / (p_b - p_a)) he_U2
    -- Prefix covariance bound `b = T^(-γ)`.
    obtain ⟨N10, _, hN10⟩ := hrpow_gt γ 6 hγ_pos
    obtain ⟨N11, _, hN11⟩ := hlog_pow_le_rpow (l / 2 - i) (24 * (p_b - p_a) / ρ + 24) (by linarith) (by positivity)
    -- Level-set smallness conditions on `b = T^(-γ)`.
    obtain ⟨N12, _, hN12⟩ := hrpow_gt (γ / 4) (max 65536 (max (16 / cfe) (max (16 / cfe ^ 2) 1000))) (by positivity)
    have hb_small_fn : ∃ N : ℕ, 16 ≤ N ∧ ∀ T : ℕ, N ≤ T →
        let b : ℝ := (T : ℝ) ^ (-γ)
        b ≤ (1 : ℝ) / 65536 ∧
        2 * (2 * b ^ ((1 : ℝ) / 4)) / cfe < 1 ∧
        (2 * (2 * b ^ ((1 : ℝ) / 4)) / cfe) ^ ((1 : ℝ) / 4) ≤
          4 * Real.log 3 / Real.log (cfe / (2 * (2 * b ^ ((1 : ℝ) / 4)))) ∧
        4 * (2 * b ^ ((1 : ℝ) / 4)) ≤ cfe ^ 2 := by
      let B₀ : ℝ := max 65536 (max (16 / cfe) (max (16 / cfe ^ 2) ((4 / cfe) * (2 / Real.log 3) ^ (8 : ℕ) + 100)))
      obtain ⟨N, hN16, hN⟩ := hrpow_gt (γ / 4) B₀ (by positivity)
      refine ⟨N, hN16, fun T hT => ?_⟩
      dsimp only
      have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
      let b : ℝ := (T : ℝ) ^ (-γ)
      have hb_pos : 0 < b := Real.rpow_pos_of_pos hT_pos _
      have hb4 : b ^ ((1 : ℝ) / 4) = ((T : ℝ) ^ (γ / 4))⁻¹ := by
        dsimp only [b]; rw [← Real.rpow_mul hT_pos.le, show -γ * (1 / 4) = -(γ / 4) by ring, Real.rpow_neg hT_pos.le]
      have hB_le : B₀ ≤ (T : ℝ) ^ (γ / 4) := hN T hT
      have hTγ4_pos : 0 < (T : ℝ) ^ (γ / 4) := Real.rpow_pos_of_pos hT_pos _
      have h1 : b ≤ (1 : ℝ) / 65536 := by
        have h65 : (65536 : ℝ) ≤ (T : ℝ) ^ (γ / 4) := (le_max_left _ _).trans hB_le
        have hTγ : (65536 : ℝ) ≤ (T : ℝ) ^ γ := by
          calc (65536 : ℝ) ≤ (T : ℝ) ^ (γ / 4) := h65
            _ ≤ (T : ℝ) ^ γ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ T by omega)) (by linarith)
        dsimp only [b]; rw [Real.rpow_neg hT_pos.le, one_div]
        exact inv_anti₀ (by positivity) hTγ
      have h16_cfe : 16 / cfe ≤ (T : ℝ) ^ (γ / 4) := ((le_max_left _ _).trans (le_max_right _ _)).trans hB_le
      have h16_cfe2 : 16 / cfe ^ 2 ≤ (T : ℝ) ^ (γ / 4) :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hB_le
      have h2 : 2 * (2 * b ^ ((1 : ℝ) / 4)) / cfe < 1 := by
        rw [hb4]
        have h12 : 0 < 12 / cfe := by positivity
        have : 4 / cfe < (T : ℝ) ^ (γ / 4) := by
          have hsum : 4 / cfe + 12 / cfe = 16 / cfe := by ring
          linarith
        have hmul : 4 / (cfe * (T : ℝ) ^ (γ / 4)) < 1 := by
          rw [div_lt_one (by positivity)]; rw [div_lt_iff₀ hcfe_pos] at this; linarith
        linarith [show 2 * (2 * ((T : ℝ) ^ (γ / 4))⁻¹) / cfe = 4 / (cfe * (T : ℝ) ^ (γ / 4)) by field_simp; ring]
      have h4 : 4 * (2 * b ^ ((1 : ℝ) / 4)) ≤ cfe ^ 2 := by
        rw [hb4]
        have : 8 / ((T : ℝ) ^ (γ / 4)) ≤ cfe ^ 2 := by
          rw [div_le_iff₀ hTγ4_pos]; rw [div_le_iff₀ (by positivity)] at h16_cfe2; nlinarith
        linarith [show 4 * (2 * ((T : ℝ) ^ (γ / 4))⁻¹) = 8 / ((T : ℝ) ^ (γ / 4)) by field_simp; ring]
      have h3 : (2 * (2 * b ^ ((1 : ℝ) / 4)) / cfe) ^ ((1 : ℝ) / 4) ≤
          4 * Real.log 3 / Real.log (cfe / (2 * (2 * b ^ ((1 : ℝ) / 4)))) := by
        set x : ℝ := cfe / (2 * (2 * b ^ ((1 : ℝ) / 4)))
        have hx_pos : 0 < x := by positivity
        have hx_gt1 : 1 < x := by
          dsimp only [x]; rw [one_lt_div (by positivity)]
          exact (div_lt_one hcfe_pos).mp h2
        have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
        have hlogx8 : Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := by
          have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 8))
          rw [Real.log_rpow hx_pos] at this; linarith
        have hB_ge_log : (4 / cfe) * (2 / Real.log 3) ^ (8 : ℕ) + 100 ≤ (T : ℝ) ^ (γ / 4) :=
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hB_le
        have hx_ge : (2 / Real.log 3) ^ (8 : ℕ) ≤ x := by
          have hx_eq : x = (cfe / 4) * (T : ℝ) ^ (γ / 4) := by
            dsimp only [x]; rw [hb4]; field_simp; ring
          rw [hx_eq]
          have h1' : (4 / cfe) * (2 / Real.log 3) ^ (8 : ℕ) ≤ (T : ℝ) ^ (γ / 4) := by linarith
          have hmul := mul_le_mul_of_nonneg_left h1' (show 0 ≤ cfe / 4 by positivity)
          rwa [← mul_assoc, div_mul_div_cancel₀ (by positivity : (4 : ℝ) ≠ 0),
            div_self hcfe_pos.ne', one_mul] at hmul
        have hx18_ge : 2 / Real.log 3 ≤ x ^ ((1 : ℝ) / 8) := by
          have := Real.rpow_le_rpow (by positivity) hx_ge (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at this
        have hlog_mul : Real.log x ≤ 4 * Real.log 3 * x ^ ((1 : ℝ) / 4) := by
          calc Real.log x ≤ 8 * x ^ ((1 : ℝ) / 8) := hlogx8
            _ = (4 * Real.log 3) * ((2 / Real.log 3) * x ^ ((1 : ℝ) / 8)) := by field_simp; ring
            _ ≤ (4 * Real.log 3) * (x ^ ((1 : ℝ) / 8) * x ^ ((1 : ℝ) / 8)) := by gcongr
            _ = 4 * Real.log 3 * x ^ ((1 : ℝ) / 4) := by
                congr 1; rw [← Real.rpow_add hx_pos]; norm_num
        rw [show 2 * (2 * b ^ ((1 : ℝ) / 4)) / cfe = x⁻¹ by dsimp only [x]; field_simp,
          Real.inv_rpow hx_pos.le, ← one_div]
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hx_pos _) hlogx_pos]
        linarith
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨N13, _, hN13⟩ := hb_small_fn
    let T₀ := max (max (max N1 N2) (max N3 N4))
      (max (max (max N5 N6) (max N7 N8)) (max (max N9 N10) (max N11 N13)))
    refine ⟨T₀, le_trans hN1_16 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
    intro T hT
    have ht1 : N1 ≤ T := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have ht2 : N2 ≤ T := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hT
    have ht3 : N3 ≤ T := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hT
    have ht4 : N4 ≤ T := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hT
    have ht5 : N5 ≤ T := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hT
    have ht6 : N6 ≤ T := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hT
    have ht7 : N7 ≤ T := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hT
    have ht8 : N8 ≤ T := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))).trans hT
    have ht9 : N9 ≤ T := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hT
    have ht10 : N10 ≤ T := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hT
    have ht11 : N11 ≤ T := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hT
    have ht13 : N13 ≤ T := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hT
    dsimp only
    let m : ℕ := ⌊(T : ℝ) ^ l⌋₊
    let I : ℕ := ⌊(T : ℝ) ^ i⌋₊
    let J : ℕ := ⌊(T : ℝ) ^ j⌋₊
    let K : ℕ := ⌊(p_b - p_a) * Real.log (T : ℝ) / (2 * ρ)⌋₊
    let k₁ : ℕ := ⌈5 * Real.log (Real.log (T : ℝ))⌉₊
    have hlogT_ge : max (16 * ρ / (p_b - p_a) + 1) (max (1 / (2 * c_init) + 1) 16) ≤ Real.log (T : ℝ) := hN5 T ht5
    have hlogT_16 : (16 : ℝ) ≤ Real.log (T : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogT_ge
    have hlogT_pos : 0 < Real.log (T : ℝ) := by linarith
    have hlogT_ge1 : 1 ≤ Real.log (T : ℝ) := by linarith
    have hT1_r : (1 : ℝ) ≤ (T : ℝ) := by
      by_contra h; push Not at h; linarith [Real.log_neg hT_pos h]
    have hJ_ge_half : (T : ℝ) ^ j / 2 ≤ (J : ℝ) := by
      have h1 := hN1 T ht1; have hfl := Nat.sub_one_lt_floor ((T : ℝ) ^ j); linarith
    have hJ3 : 3 ≤ J := by
      have : (3 : ℝ) ≤ (J : ℝ) := by linarith [hN1 T ht1, hJ_ge_half]
      exact_mod_cast this
    have hJ1 : 1 ≤ J := by omega
    have hI_ge_half : (T : ℝ) ^ i / 2 ≤ (I : ℝ) := by
      have h1 : (16 : ℝ) ≤ (T : ℝ) ^ i := by
        calc (16 : ℝ) ≤ 8 * 8 := by norm_num
          _ ≤ (T : ℝ) ^ (i - j) * (T : ℝ) ^ j := mul_le_mul (hN2 T ht2) (hN1 T ht1) (by positivity) (by positivity)
          _ = (T : ℝ) ^ i := by rw [← Real.rpow_add hT_pos]; congr 1; ring
      have hfl : (T : ℝ) ^ i - 1 < (I : ℝ) := Nat.sub_one_lt_floor ((T : ℝ) ^ i)
      linarith
    have h3JI : 3 * J ≤ I := by
      have h1 : (3 * J : ℝ) ≤ (I : ℝ) := by
        calc (3 * J : ℝ) ≤ 3 * (T : ℝ) ^ j := by gcongr; exact Nat.floor_le (by positivity)
          _ ≤ (T : ℝ) ^ (i - j) * (T : ℝ) ^ j / 2 := by
              nlinarith [hN2 T ht2, show (0 : ℝ) ≤ (T : ℝ) ^ j by positivity]
          _ = (T : ℝ) ^ i / 2 := by rw [← Real.rpow_add hT_pos]; congr 1; ring
          _ ≤ (I : ℝ) := hI_ge_half
      exact_mod_cast h1
    have hIT : I ≤ T := by
      have h1 : (T : ℝ) ^ i ≤ (T : ℝ) := by
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (T : ℝ) by
            by_contra h; push Not at h; linarith [Real.log_neg hT_pos h])
          by_contra h; push Not at h; linarith [Real.log_neg hT_pos h]
        calc (T : ℝ) ^ i ≤ (T : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hi_lt1.le
          _ = (T : ℝ) := Real.rpow_one _
      exact_mod_cast (Nat.floor_le (by positivity)).trans h1
    have hT3 : 3 ≤ T := by
      have hT1 : (3 : ℝ) ≤ (T : ℝ) := by
        by_contra h; push Not at h
        have := Real.log_le_sub_one_of_pos hT_pos; linarith
      exact_mod_cast hT1
    have hm_ge_half : (T : ℝ) ^ l / 2 ≤ (m : ℝ) := by
      have hfl := Nat.sub_one_lt_floor ((T : ℝ) ^ l); linarith [hN4 T ht4]
    have hm4 : 4 ≤ m := by
      have : (4 : ℝ) ≤ (m : ℝ) := by linarith [hN4 T ht4, hm_ge_half]
      exact_mod_cast this
    have hK_ge4 : (4 : ℝ) ≤ (p_b - p_a) * Real.log (T : ℝ) / (2 * ρ) := by
      have hpbpa : 0 < p_b - p_a := by linarith
      have h1 : 16 * ρ / (p_b - p_a) ≤ Real.log (T : ℝ) := by linarith [(le_max_left _ _).trans hlogT_ge]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (p_b - p_a) / (2 * ρ) by positivity)
      have hl : (p_b - p_a) / (2 * ρ) * (16 * ρ / (p_b - p_a)) = 8 := by field_simp [hpbpa.ne', hρ_pos.ne']; ring
      have hr : (p_b - p_a) / (2 * ρ) * Real.log (T : ℝ) = (p_b - p_a) * Real.log (T : ℝ) / (2 * ρ) := by ring
      rw [hl, hr] at h2; linarith
    have hK_ge_half : (p_b - p_a) * Real.log (T : ℝ) / (4 * ρ) ≤ (K : ℝ) := by
      have hhalf_eq : (p_b - p_a) * Real.log (T : ℝ) / (4 * ρ) =
          ((p_b - p_a) * Real.log (T : ℝ) / (2 * ρ)) / 2 := by ring
      have hfl : (p_b - p_a) * Real.log (T : ℝ) / (2 * ρ) - 1 < (K : ℝ) :=
        Nat.sub_one_lt_floor ((p_b - p_a) * Real.log (T : ℝ) / (2 * ρ))
      rw [hhalf_eq]; linarith
    have hK2 : 2 ≤ K := by
      have hhalf_eq : (p_b - p_a) * Real.log (T : ℝ) / (4 * ρ) =
          ((p_b - p_a) * Real.log (T : ℝ) / (2 * ρ)) / 2 := by ring
      have : (2 : ℝ) ≤ (K : ℝ) := by rw [hhalf_eq] at hK_ge_half; linarith [hK_ge4, hK_ge_half]
      exact_mod_cast this
    have hk1_bound : (k₁ : ℝ) + 1 ≤ (p_b - p_a) * Real.log (T : ℝ) / (4 * ρ) := hN6 T ht6
    have hk1_le : k₁ + 1 ≤ K := by exact_mod_cast hk1_bound.trans hK_ge_half
    have hK_rem : (p_b - p_a) * Real.log (T : ℝ) / (4 * ρ) ≤ ((K - k₁ : ℕ) : ℝ) := by
      have hK_eq : (p_b - p_a) * Real.log (T : ℝ) / (2 * ρ) = 2 * ((p_b - p_a) * Real.log (T : ℝ) / (4 * ρ)) := by ring
      have hfl := Nat.sub_one_lt_floor ((p_b - p_a) * Real.log (T : ℝ) / (2 * ρ))
      rw [Nat.cast_sub (by omega : k₁ ≤ K)]; linarith
    have hk1_init : (1 : ℝ) / 2 ≤ (3 : ℝ) ^ k₁ * (c_init / (Real.log (T : ℝ)) ^ 4) := by
      have hlog3_gt1 : 1 ≤ Real.log 3 := by
        have := Real.exp_one_lt_d9
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) (by linarith)
      have h3_ge : (Real.log (T : ℝ)) ^ 5 ≤ (3 : ℝ) ^ k₁ := by
        calc (Real.log (T : ℝ)) ^ 5
            = Real.exp (5 * Real.log (Real.log (T : ℝ))) := by
              conv_lhs => rw [show Real.log (T : ℝ) = Real.exp (Real.log (Real.log (T : ℝ))) from (Real.exp_log hlogT_pos).symm]
              rw [← Real.exp_nat_mul, Nat.cast_ofNat]
          _ ≤ Real.exp ((k₁ : ℝ) * Real.log 3) := Real.exp_le_exp.mpr
              ((Nat.le_ceil _).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k₁]))
          _ = (3 : ℝ) ^ k₁ := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
      have hL_c : 1 / (2 * c_init) ≤ Real.log (T : ℝ) := by
        linarith [((le_max_left _ _).trans (le_max_right _ _)).trans hlogT_ge]
      calc (1 : ℝ) / 2 = (1 / (2 * c_init)) * c_init := by field_simp
        _ ≤ Real.log (T : ℝ) * c_init := mul_le_mul_of_nonneg_right hL_c hc_init.le
        _ = (Real.log (T : ℝ)) ^ 5 * (c_init / (Real.log (T : ℝ)) ^ 4) := by field_simp
        _ ≤ (3 : ℝ) ^ k₁ * (c_init / (Real.log (T : ℝ)) ^ 4) := mul_le_mul_of_nonneg_right h3_ge (by positivity)
    have hK_meas : (K : ℝ) * (ρ / Real.log (T : ℝ)) ≤ (p_b - p_a) / 2 := by
      calc (K : ℝ) * (ρ / Real.log (T : ℝ))
          ≤ ((p_b - p_a) * Real.log (T : ℝ) / (2 * ρ)) * (ρ / Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
        _ = (p_b - p_a) / 2 := by field_simp
    have h11 : (24 * (p_b - p_a) / ρ + 24) * (Real.log (T : ℝ)) ^ 5 ≤ (T : ℝ) ^ (l / 2 - i) := hN11 T ht11
    have hK_le_m_r : (K : ℝ) ≤ (m : ℝ) / 2 := by
      have hpbpa : 0 < p_b - p_a := by linarith
      have hTl_eq : (T : ℝ) ^ l = (T : ℝ) ^ (l / 2 - i) * (T : ℝ) ^ (l / 2 + i) := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ (T : ℝ) ^ (l / 2 + i) := Real.one_le_rpow
        (by exact_mod_cast (show 1 ≤ T by omega)) (by linarith)
      have h1 : (p_b - p_a) * Real.log (T : ℝ) / (2 * ρ) ≤ (T : ℝ) ^ l / 4 := by
        have hlp : Real.log (T : ℝ) ≤ (Real.log (T : ℝ)) ^ 5 :=
          le_self_pow₀ hlogT_ge1 (by norm_num)
        have hstep1 : (24 * (p_b - p_a) / ρ) * Real.log (T : ℝ) ≤ (24 * (p_b - p_a) / ρ + 24) * (Real.log (T : ℝ)) ^ 5 :=
          mul_le_mul (by linarith) hlp hlogT_pos.le (by positivity)
        have h24 : (24 * (p_b - p_a) / ρ) * Real.log (T : ℝ) ≤ (T : ℝ) ^ l := by
          calc _ ≤ (24 * (p_b - p_a) / ρ + 24) * (Real.log (T : ℝ)) ^ 5 := hstep1
            _ ≤ (T : ℝ) ^ (l / 2 - i) := h11
            _ ≤ (T : ℝ) ^ (l / 2 - i) * (T : ℝ) ^ (l / 2 + i) := le_mul_of_one_le_right (by positivity) hge1
            _ = (T : ℝ) ^ l := hTl_eq.symm
        have hmul4 : (p_b - p_a) * Real.log (T : ℝ) / (2 * ρ) ≤ (24 * (p_b - p_a) / ρ) * Real.log (T : ℝ) / 4 := by
          have : (24 * (p_b - p_a) / ρ) * Real.log (T : ℝ) / 4 = 12 * ((p_b - p_a) * Real.log (T : ℝ) / (2 * ρ)) := by
            field_simp [hρ_pos.ne']; ring
          rw [this]; linarith [show 0 ≤ (p_b - p_a) * Real.log (T : ℝ) / (2 * ρ) by positivity]
        linarith
      exact (Nat.floor_le (by positivity)).trans (by linarith)
    have hK_le_m : K ≤ m := Nat.cast_le (α := ℝ).mp (hK_le_m_r.trans (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    have hK_le_T : K ≤ T := by
      have hm_le_T : m ≤ T := by
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
        exact_mod_cast (Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le hT1 hl_lt1.le).trans_eq (Real.rpow_one _))
      exact hK_le_m.trans hm_le_T
    have hbad_meas : (T : ℝ) ^ (j / 2) * (C_d / (J : ℝ)) +
        (T : ℝ) ^ χ * (C_U * ((3 * J : ℝ) ^ (3 * d ^ 2)) / (I : ℝ) +
          2 * ((inducedEdges (Box d I)).card : ℝ) * (C_d / (T : ℝ))) ≤ (p_b - p_a) / 2 := by
      have hterm1 : (T : ℝ) ^ (j / 2) * (C_d / (J : ℝ)) ≤ (p_b - p_a) / 6 := by
        have h1 : (T : ℝ) ^ (j / 2) * (C_d / (J : ℝ)) ≤ 2 * C_d / (T : ℝ) ^ (j / 2) := by
          calc _ ≤ (T : ℝ) ^ (j / 2) * (C_d / ((T : ℝ) ^ j / 2)) := by gcongr
            _ = 2 * C_d / (T : ℝ) ^ (j / 2) := by
                have hsq : (T : ℝ) ^ j = (T : ℝ) ^ (j / 2) * (T : ℝ) ^ (j / 2) := by
                  rw [← Real.rpow_add hT_pos]; congr 1; ring
                rw [hsq]; field_simp
        refine h1.trans ?_
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hT_pos _) (by norm_num)]
        have := (div_le_iff₀ hgap_pos).mp (hN7 T ht7); linarith
      have hterm2 : (T : ℝ) ^ χ * (C_U * ((3 * J : ℝ) ^ (3 * d ^ 2)) / (I : ℝ)) ≤ (p_b - p_a) / 6 := by
        have hJ_le : (3 * J : ℝ) ^ (3 * d ^ 2) ≤ (3 : ℝ) ^ (3 * d ^ 2) * (T : ℝ) ^ (3 * (d : ℝ) ^ 2 * j) := by
          calc _ ≤ (3 * (T : ℝ) ^ j) ^ (3 * d ^ 2) := pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)) _
            _ = (3 : ℝ) ^ (3 * d ^ 2) * ((T : ℝ) ^ j) ^ (3 * d ^ 2) := mul_pow _ _ _
            _ = (3 : ℝ) ^ (3 * d ^ 2) * (T : ℝ) ^ (3 * (d : ℝ) ^ 2 * j) := by
                congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; push_cast; ring
        have h1 : (T : ℝ) ^ χ * (C_U * ((3 * J : ℝ) ^ (3 * d ^ 2)) / (I : ℝ)) ≤
            2 * C_U * (3 : ℝ) ^ (3 * d ^ 2) / (T : ℝ) ^ (i - 3 * (d : ℝ) ^ 2 * j - χ) := by
          calc _ ≤ (T : ℝ) ^ χ * (C_U * ((3 : ℝ) ^ (3 * d ^ 2) * (T : ℝ) ^ (3 * (d : ℝ) ^ 2 * j)) / ((T : ℝ) ^ i / 2)) := by
                gcongr
            _ = 2 * C_U * (3 : ℝ) ^ (3 * d ^ 2) / (T : ℝ) ^ (i - 3 * (d : ℝ) ^ 2 * j - χ) := by
                have heq : (T : ℝ) ^ i = (T : ℝ) ^ (i - 3 * (d : ℝ) ^ 2 * j - χ) * (T : ℝ) ^ (3 * (d : ℝ) ^ 2 * j) * (T : ℝ) ^ χ := by
                  rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; ring
                rw [heq]; field_simp
        refine h1.trans ?_
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hT_pos _) (by norm_num)]
        have := (div_le_iff₀ hgap_pos).mp (hN8 T ht8); linarith
      have hterm3 : (T : ℝ) ^ χ * (2 * ((inducedEdges (Box d I)).card : ℝ) * (C_d / (T : ℝ))) ≤ (p_b - p_a) / 6 := by
        have hE_le : ((inducedEdges (Box d I)).card : ℝ) ≤ (d : ℝ) * (3 * (T : ℝ) ^ i) ^ d := by
          have h1 := card_inducedEdges_Box_le d I
          have h2 : (2 * (I : ℝ) + 1) ≤ 3 * (T : ℝ) ^ i := by
            have hI_le : (I : ℝ) ≤ (T : ℝ) ^ i := Nat.floor_le (by positivity)
            have hI1 : (1 : ℝ) ≤ (T : ℝ) ^ i := by linarith [hN2 T ht2, hN1 T ht1, show (1 : ℝ) ≤ (I : ℝ) by exact_mod_cast (by omega : 1 ≤ I)]
            linarith
          calc ((inducedEdges (Box d I)).card : ℝ) ≤ (d : ℝ) * (2 * (I : ℝ) + 1) ^ d := by exact_mod_cast h1
            _ ≤ (d : ℝ) * (3 * (T : ℝ) ^ i) ^ d := by gcongr
        have hpow_T : (3 * (T : ℝ) ^ i) ^ d = (3 : ℝ) ^ d * (T : ℝ) ^ ((d : ℝ) * i) := by
          rw [mul_pow, ← Real.rpow_natCast ((T : ℝ) ^ i) d, ← Real.rpow_mul hT_pos.le]; congr 2; ring
        have h1 : (T : ℝ) ^ χ * (2 * ((inducedEdges (Box d I)).card : ℝ) * (C_d / (T : ℝ))) ≤
            2 * (d : ℝ) * (3 : ℝ) ^ d * C_d / (T : ℝ) ^ (1 - (d : ℝ) * i - χ) := by
          calc _ ≤ (T : ℝ) ^ χ * (2 * ((d : ℝ) * ((3 : ℝ) ^ d * (T : ℝ) ^ ((d : ℝ) * i))) * (C_d / (T : ℝ))) := by
                rw [← hpow_T]; gcongr
            _ = 2 * (d : ℝ) * (3 : ℝ) ^ d * C_d / (T : ℝ) ^ (1 - (d : ℝ) * i - χ) := by
                have heq : (T : ℝ) = (T : ℝ) ^ (1 - (d : ℝ) * i - χ) * (T : ℝ) ^ ((d : ℝ) * i) * (T : ℝ) ^ χ := by
                  rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, show 1 - (d : ℝ) * i - χ + (d : ℝ) * i + χ = 1 by ring, Real.rpow_one]
                conv_lhs => rhs; rhs; rhs; rw [heq]
                field_simp
        refine h1.trans ?_
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hT_pos _) (by norm_num)]
        have := (div_le_iff₀ hgap_pos).mp (hN9 T ht9); linarith
      linarith
    have hb_def : (T : ℝ) ^ (-(j / 2)) + (T : ℝ) ^ (-χ) +
        (2 * (I : ℝ) + 1) * (2 / (((m / K : ℕ) : ℝ)) + 1 / (((T / K : ℕ) : ℝ))) ≤ (T : ℝ) ^ (-γ) := by
      have hTγ_ge6 : (6 : ℝ) ≤ (T : ℝ) ^ γ := hN10 T ht10
      have hb_pos : 0 < (T : ℝ) ^ (-γ) := Real.rpow_pos_of_pos hT_pos _
      have h1 : (T : ℝ) ^ (-(j / 2)) ≤ (T : ℝ) ^ (-γ) / 3 :=
        rpow_le_third_of_double_gap hT1_r hT_pos
          (by
            have hle1 : min (min (j / 2) χ) (l / 2 - i) ≤ min (j / 2) χ := min_le_left _ _
            have hle2 : min (j / 2) χ ≤ j / 2 := min_le_left _ _
            dsimp only [γ]; linarith) hTγ_ge6
      have h2 : (T : ℝ) ^ (-χ) ≤ (T : ℝ) ^ (-γ) / 3 :=
        rpow_le_third_of_double_gap hT1_r hT_pos
          (by
            have hle1 : min (min (j / 2) χ) (l / 2 - i) ≤ min (j / 2) χ := min_le_left _ _
            have hle2 : min (j / 2) χ ≤ χ := min_le_right _ _
            dsimp only [γ]; linarith) hTγ_ge6
      have h3 : (2 * (I : ℝ) + 1) * (2 / (((m / K : ℕ) : ℝ)) + 1 / (((T / K : ℕ) : ℝ))) ≤ (T : ℝ) ^ (-γ) / 3 := by
        have hm_le_T : (m : ℝ) ≤ (T : ℝ) :=
          (Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le hT1_r hl_lt1.le).trans_eq (Real.rpow_one _))
        have hK_pos_nat : 0 < K := by omega
        have hmK_ge : (m : ℝ) / (2 * (K : ℝ)) ≤ ((m / K : ℕ) : ℝ) := nat_div_ge_half_div hK_pos_nat hK_le_m
        have hTK_ge : (T : ℝ) / (2 * (K : ℝ)) ≤ ((T / K : ℕ) : ℝ) := nat_div_ge_half_div hK_pos_nat hK_le_T
        have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos_nat
        have hsum_div : 2 / (((m / K : ℕ) : ℝ)) + 1 / (((T / K : ℕ) : ℝ)) ≤ 6 * (K : ℝ) / (m : ℝ) := by
          have hd1 : 2 / (((m / K : ℕ) : ℝ)) ≤ 2 / ((m : ℝ) / (2 * (K : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hmK_ge
          have hd2 : 1 / (((T / K : ℕ) : ℝ)) ≤ 1 / ((m : ℝ) / (2 * (K : ℝ))) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              ((div_le_div_of_nonneg_right hm_le_T (by positivity)).trans hTK_ge)
          have hadd : 2 / ((m : ℝ) / (2 * (K : ℝ))) + 1 / ((m : ℝ) / (2 * (K : ℝ))) = 6 * (K : ℝ) / (m : ℝ) := by
            field_simp [hm_pos_r.ne', hK_pos_r.ne']; ring
          linarith
        have hI_le : 2 * (I : ℝ) + 1 ≤ 3 * (T : ℝ) ^ i := by
          have hI1 : (1 : ℝ) ≤ (T : ℝ) ^ i :=
            (show (1 : ℝ) ≤ 8 * 8 by norm_num).trans
              ((mul_le_mul (hN2 T ht2) (hN1 T ht1) (by norm_num) (Real.rpow_nonneg hT_pos.le _)).trans_eq
                (by rw [← Real.rpow_add hT_pos, show i - j + j = i by ring]))
          have hI_fl : (I : ℝ) ≤ (T : ℝ) ^ i := Nat.floor_le (Real.rpow_nonneg hT_pos.le i)
          linarith
        have hK_le_r : (K : ℝ) ≤ (p_b - p_a) * Real.log (T : ℝ) / (2 * ρ) := Nat.floor_le (by positivity)
        have hfac : 18 * (p_b - p_a) / ρ * Real.log (T : ℝ) ≤ (T : ℝ) ^ (l / 2 - i) := by
          have hlp : Real.log (T : ℝ) ≤ (Real.log (T : ℝ)) ^ 5 := le_self_pow₀ hlogT_ge1 (by norm_num)
          have hcoeff : 18 * (p_b - p_a) / ρ ≤ 24 * (p_b - p_a) / ρ + 24 := by
            have hnn : 0 ≤ (p_b - p_a) / ρ := div_nonneg (by linarith) hρ_pos.le
            rw [mul_div_assoc, mul_div_assoc]; linarith
          exact (mul_le_mul hcoeff hlp hlogT_pos.le (by positivity)).trans h11
        have hlast : (T : ℝ) ^ (-(l / 2)) ≤ (T : ℝ) ^ (-γ) / 3 :=
          rpow_le_third_of_double_gap hT1_r hT_pos
            (by
              have hle1 : min (min (j / 2) χ) (l / 2 - i) ≤ l / 2 - i := min_le_right _ _
              dsimp only [γ]; linarith) hTγ_ge6
        have hstep_a : (2 * (I : ℝ) + 1) * (2 / (((m / K : ℕ) : ℝ)) + 1 / (((T / K : ℕ) : ℝ))) ≤
            (3 * (T : ℝ) ^ i) * (6 * (K : ℝ) / (m : ℝ)) :=
          mul_le_mul hI_le hsum_div (by positivity) (by positivity)
        have hstep_b : 6 * (K : ℝ) / (m : ℝ) ≤
            6 * ((p_b - p_a) * Real.log (T : ℝ) / (2 * ρ)) / ((T : ℝ) ^ l / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hK_le_r (by norm_num))
            (by positivity) hm_ge_half
        have hcoeff_eq : (3 * (T : ℝ) ^ i) * (6 * ((p_b - p_a) * Real.log (T : ℝ) / (2 * ρ)) / ((T : ℝ) ^ l / 2)) =
            (18 * (p_b - p_a) / ρ * Real.log (T : ℝ)) * ((T : ℝ) ^ (-(l / 2)) * (T : ℝ) ^ (i - l / 2)) := by
          have hdiv_eq : (T : ℝ) ^ i / (T : ℝ) ^ l = (T : ℝ) ^ (-(l / 2)) * (T : ℝ) ^ (i - l / 2) := by
            rw [← Real.rpow_add hT_pos, ← Real.rpow_sub hT_pos]; congr 1; ring
          rw [← hdiv_eq]; field_simp [hρ_pos.ne']; ring
        have hexp_eq : (T : ℝ) ^ (l / 2 - i) * ((T : ℝ) ^ (-(l / 2)) * (T : ℝ) ^ (i - l / 2)) = (T : ℝ) ^ (-(l / 2)) := by
          rw [← mul_assoc, ← Real.rpow_add hT_pos, show l / 2 - i + -(l / 2) = -i by ring,
            ← Real.rpow_add hT_pos]; congr 1; ring
        have hstep_c : (18 * (p_b - p_a) / ρ * Real.log (T : ℝ)) * ((T : ℝ) ^ (-(l / 2)) * (T : ℝ) ^ (i - l / 2)) ≤
            (T : ℝ) ^ (-(l / 2)) :=
          (mul_le_mul_of_nonneg_right hfac (by positivity)).trans_eq hexp_eq
        exact hstep_a.trans ((mul_le_mul_of_nonneg_left hstep_b (by positivity)).trans
          (hcoeff_eq ▸ hstep_c.trans hlast))
      linarith
    obtain ⟨hs1, hs2, hs3, hs4⟩ := hN13 T ht13
    exact ⟨hJ3, h3JI, hIT, hT3, hm4, hK2, hk1_le, hK_le_m, hK_le_T, hK_rem, hk1_init, hK_meas,
      hbad_meas, hb_def, hs1, hs2, hs3, hs4⟩
  obtain ⟨T₀, hT₀16, hT₀⟩ := hT₀_exists
  refine ⟨c₂, T₀, hc₂_pos, hT₀16, fun T hT target hinit => ?_⟩
  have hT_props := hT₀ T hT
  dsimp only at hT_props
  obtain ⟨hJ3, h3JI, hIT, hT3, hm4, hK2, hk1_le, hK_le_m, hK_le_T, hK_rem, hk1_init, hK_meas, hbad_meas,
    hb_def, hb_le, ha1, ha2, ha3⟩ := hT_props
  let m : ℕ := ⌊(T : ℝ) ^ l⌋₊
  let I : ℕ := ⌊(T : ℝ) ^ i⌋₊
  let J : ℕ := ⌊(T : ℝ) ^ j⌋₊
  have hJ1 : 1 ≤ J := by omega
  let b : ℝ := (T : ℝ) ^ (-γ)
  let K : ℕ := ⌊(p_b - p_a) * Real.log (T : ℝ) / (2 * ρ)⌋₊
  let k₁ : ℕ := ⌈5 * Real.log (Real.log (T : ℝ))⌉₊
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hT_pos _
  -- Common upper bound `f_U` independent of `z ∈ B_{8T}`.
  let M_tor : ℕ := I + T + 1
  have hIM : I ≤ M_tor := by omega
  let f_U (p : ℝ) : ℝ :=
    (torusGraph d M_tor).fkEventProb freePartition p q (torus_eventU (k := 3 * J) hIM) +
    2 * ((inducedEdges (Box d I)).card : ℝ) * disc hd T p q
  let 𝒢 : Set ℝ :=
    Set.Icc p_a p_b ∩ {p | disc hd J p q ≤ (T : ℝ) ^ (-(j / 2))} ∩ {p | f_U p ≤ (T : ℝ) ^ (-χ)}
  have hcont_fU : ContinuousOn f_U (Set.Icc p_a p_b) :=
    (continuousOn_torus_eventU hIM hq0 hpa0 hpb1).add
      (continuousOn_const.mul (continuousOn_disc hd (by omega : 1 ≤ T) hq0 hpa0 hpab.le hpb1))
  have h𝒢_eq : 𝒢 = (Set.Icc p_a p_b ∩ (fun t => disc hd J t q) ⁻¹' Set.Iic ((T : ℝ) ^ (-(j / 2)))) ∩
      (Set.Icc p_a p_b ∩ f_U ⁻¹' Set.Iic ((T : ℝ) ^ (-χ))) := by
    ext p; exact ⟨fun ⟨⟨hp, h1⟩, h2⟩ => ⟨⟨hp, h1⟩, ⟨hp, h2⟩⟩, fun ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩ => ⟨⟨hp, h1⟩, h2⟩⟩
  have h𝒢_closed : IsClosed 𝒢 := h𝒢_eq ▸
    ((continuousOn_disc hd hJ1 hq0 hpa0 hpab.le hpb1).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic).inter
    (hcont_fU.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have h𝒢_meas : MeasurableSet 𝒢 := h𝒢_closed.measurableSet
  -- Bound the bad measure `volume ([p_a, p_b] \ 𝒢)`.
  have hbad_vol : (volume (Set.Icc p_a p_b \ 𝒢)).toReal ≤ (p_b - p_a) / 2 := by
    let B1 : Set ℝ := {p ∈ Set.Icc p_a p_b | (T : ℝ) ^ (-(j / 2)) < disc hd J p q}
    let B2 : Set ℝ := {p ∈ Set.Icc p_a p_b | (T : ℝ) ^ (-χ) < f_U p}
    have hsub_B : Set.Icc p_a p_b \ 𝒢 ⊆ B1 ∪ B2 := by
      intro p ⟨hp, hnot⟩
      by_cases h1 : disc hd J p q ≤ (T : ℝ) ^ (-(j / 2))
      · right; refine ⟨hp, lt_of_not_ge fun h2 => hnot ⟨⟨hp, h1⟩, h2⟩⟩
      · left; exact ⟨hp, lt_of_not_ge h1⟩
    have hv1 : volume B1 ≤ ENNReal.ofReal ((T : ℝ) ^ (j / 2) * (C_d / (J : ℝ))) := by
      have hm := volume_superlevel_le_integral_div hpab.le
        (continuousOn_disc hd hJ1 hq0 hpa0 hpab.le hpb1)
        (fun t ht => disc_nonneg hd J (hpa0.le.trans ht.1) (ht.2.trans hpb1.le) hq)
        (Real.rpow_pos_of_pos hT_pos (-(j / 2)))
      refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_eq_mul_inv, show ((T : ℝ) ^ (-(j / 2)))⁻¹ = (T : ℝ) ^ (j / 2) by
        rw [Real.rpow_neg hT_pos.le, inv_inv], mul_comm]
      exact mul_le_mul_of_nonneg_left (hdisc_int J hJ3) (by positivity)
    have hv2 : volume B2 ≤ ENNReal.ofReal ((T : ℝ) ^ χ *
        (C_U * ((3 * J : ℝ) ^ (3 * d ^ 2)) / (I : ℝ) +
          2 * ((inducedEdges (Box d I)).card : ℝ) * (C_d / (T : ℝ)))) := by
      have hm := volume_superlevel_le_integral_div hpab.le hcont_fU
        (fun t ht => add_nonneg
          ((torusGraph d M_tor).fkEventProb_nonneg _ (hpa0.le.trans ht.1) (ht.2.trans hpb1.le) hq0 _)
          (mul_nonneg (by positivity) (disc_nonneg hd T (hpa0.le.trans ht.1) (ht.2.trans hpb1.le) hq)))
        (Real.rpow_pos_of_pos hT_pos (-χ))
      refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_eq_mul_inv, show ((T : ℝ) ^ (-χ))⁻¹ = (T : ℝ) ^ χ by
        rw [Real.rpow_neg hT_pos.le, inv_inv], mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1_int := htor_U (3 * J) I M_tor (by omega) h3JI (by omega : I < M_tor)
      have h2_int := hdisc_int T hT3
      have hint_add : (∫ t in p_a..p_b, f_U t) =
          (∫ t in p_a..p_b, (torusGraph d M_tor).fkEventProb freePartition t q (torus_eventU (k := 3 * J) hIM)) +
          2 * ((inducedEdges (Box d I)).card : ℝ) * (∫ t in p_a..p_b, disc hd T t q) := by
        dsimp only [f_U]
        have hi1 : IntervalIntegrable
            (fun t => (torusGraph d M_tor).fkEventProb freePartition t q (torus_eventU (k := 3 * J) hIM)) volume p_a p_b :=
          (continuousOn_torus_eventU hIM hq0 hpa0 hpb1).intervalIntegrable_of_Icc hpab.le
        have hi2 : IntervalIntegrable
            (fun t => 2 * ((inducedEdges (Box d I)).card : ℝ) * disc hd T t q) volume p_a p_b :=
          ((continuousOn_disc hd (by omega : 1 ≤ T) hq0 hpa0 hpab.le hpb1).const_mul _).intervalIntegrable_of_Icc hpab.le
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
      rw [hint_add]
      have h3J_cast : (((3 * J : ℕ) : ℝ) ^ (3 * d ^ 2)) = (3 * (J : ℝ)) ^ (3 * d ^ 2) := by push_cast; rfl
      rw [h3J_cast] at h1_int
      exact add_le_add h1_int (mul_le_mul_of_nonneg_left h2_int (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
    have hvol_le : volume (Set.Icc p_a p_b \ 𝒢) ≤ ENNReal.ofReal ((p_b - p_a) / 2) := by
      have hnn1 : 0 ≤ (T : ℝ) ^ (j / 2) * (C_d / (J : ℝ)) :=
        mul_nonneg (Real.rpow_nonneg hT_pos.le _) (div_nonneg hCd_pos.le (Nat.cast_nonneg _))
      have hnn2 : 0 ≤ (T : ℝ) ^ χ * (C_U * ((3 * J : ℝ) ^ (3 * d ^ 2)) / (I : ℝ) +
          2 * ((inducedEdges (Box d I)).card : ℝ) * (C_d / (T : ℝ))) :=
        mul_nonneg (Real.rpow_nonneg hT_pos.le _)
          (add_nonneg (div_nonneg (mul_nonneg hCU_pos.le (pow_nonneg (by positivity) _)) (Nat.cast_nonneg _))
            (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (div_nonneg hCd_pos.le hT_pos.le)))
      calc volume (Set.Icc p_a p_b \ 𝒢)
          ≤ volume B1 + volume B2 := (measure_mono hsub_B).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal ((T : ℝ) ^ (j / 2) * (C_d / (J : ℝ))) +
            ENNReal.ofReal ((T : ℝ) ^ χ * (C_U * ((3 * J : ℝ) ^ (3 * d ^ 2)) / (I : ℝ) +
              2 * ((inducedEdges (Box d I)).card : ℝ) * (C_d / (T : ℝ)))) := add_le_add hv1 hv2
        _ = ENNReal.ofReal ((T : ℝ) ^ (j / 2) * (C_d / (J : ℝ)) +
            (T : ℝ) ^ χ * (C_U * ((3 * J : ℝ) ^ (3 * d ^ 2)) / (I : ℝ) +
              2 * ((inducedEdges (Box d I)).card : ℝ) * (C_d / (T : ℝ)))) :=
            (ENNReal.ofReal_add hnn1 hnn2).symm
        _ ≤ ENNReal.ofReal ((p_b - p_a) / 2) := ENNReal.ofReal_le_ofReal hbad_meas
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
      (ENNReal.toReal_ofReal (by linarith))
  have hgood_vol : (p_b - p_a) / 2 ≤ (volume (𝒢 ∩ Set.Icc p_a p_b)).toReal := by
    have hcov : Set.Icc p_a p_b ⊆ (𝒢 ∩ Set.Icc p_a p_b) ∪ (Set.Icc p_a p_b \ 𝒢) := fun p hp =>
      if h : p ∈ 𝒢 then Or.inl ⟨h, hp⟩ else Or.inr ⟨hp, h⟩
    have hIcc_fin : volume (Set.Icc p_a p_b) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hfin1 : volume (𝒢 ∩ Set.Icc p_a p_b) ≠ ⊤ :=
      ne_top_of_le_ne_top hIcc_fin (measure_mono Set.inter_subset_right)
    have hfin2 : volume (Set.Icc p_a p_b \ 𝒢) ≠ ⊤ :=
      ne_top_of_le_ne_top hIcc_fin (measure_mono Set.diff_subset)
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
      ((measure_mono hcov).trans (measure_union_le _ _))
    rw [ENNReal.toReal_add hfin1 hfin2, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hpab.le)] at h1
    linarith
  -- Partition `[p_a, p_b]` into `K` good subintervals.
  let μ_piece : ℝ := ρ / Real.log (T : ℝ)
  have hμ_pos : 0 < μ_piece := by positivity
  obtain ⟨α, hα0, hα_mem, hα_mono, hα_vol⟩ := exists_good_partition_of_bad_measure hpab.le hμ_pos h𝒢_meas K
    (hK_meas.trans hgood_vol)
  let v_seq (r : ℕ) : ℕ := m + (r * m) / K
  let w_seq (r : ℕ) : ℕ := 6 * T + (r * T) / K
  let G := regionGraph (Box d (10 * T))
  let z_seq (r : ℕ) : ℝ :=
    if hr : r ≤ K then
      G.fkEventProb freePartition (α r) q
        (ballConn target (v_seq r) (w_seq r) (Box_subset_Box_lat (by
          have hTdiv : (r * T) / K ≤ T := Nat.div_le_of_le_mul (Nat.mul_le_mul_right T hr)
          dsimp only [w_seq]; omega)))
    else 1
  have hz0_lb : c_init / (Real.log (T : ℝ)) ^ 4 ≤ z_seq 0 := by
    dsimp only [z_seq]; rw [dif_pos (Nat.zero_le K), hα0]
    refine hinit.trans (Finset.sum_le_sum fun ω _ => ?_)
    have hw0 : Box d (6 * T) ⊆ Box d (10 * T) := Box_subset_Box_lat (by omega)
    by_cases hbc : ballConn target ⌊(T : ℝ) ^ l⌋₊ (6 * T) hw0 ω
    · rw [ite_eq_left hbc, ite_eq_left (ballConn_mono target (by simp [v_seq, m]) (by simp [w_seq]) (Box_subset_Box_lat (by simp [w_seq]; omega)) ω hbc)]
    · rw [ite_eq_right hbc]; split_ifs
      · exact G.fkProb_nonneg _ hpa0.le (hpab.le.trans hpb1.le) hq0 ω
      · exact le_rfl
  have hz0_pos : 0 < z_seq 0 := lt_of_lt_of_le (by positivity) hz0_lb
  have hz_le1 : ∀ r, z_seq r ≤ 1 := fun r => by
    dsimp only [z_seq]; split_ifs with hr
    · exact G.fkEventProb_le_one _ (hpa0.le.trans (hα_mem r hr).1) ((hα_mem r hr).2.trans hpb1.le) hq0 _
    · exact le_rfl
  have hz_mono : ∀ r, z_seq r ≤ z_seq (r + 1) := fun r => by
    dsimp only [z_seq]
    by_cases hr1 : r + 1 ≤ K
    · have hr : r ≤ K := by omega
      simp only [hr, hr1, ↓reduceDIte]
      have hw_r : Box d (w_seq r) ⊆ Box d (10 * T) := Box_subset_Box_lat (by
        have hTdiv : (r * T) / K ≤ T := Nat.div_le_of_le_mul (Nat.mul_le_mul_right T hr)
        dsimp only [w_seq]; omega)
      have hw_r1 : Box d (w_seq (r + 1)) ⊆ Box d (10 * T) := Box_subset_Box_lat (by
        have hTdiv : ((r + 1) * T) / K ≤ T := Nat.div_le_of_le_mul (Nat.mul_le_mul_right T hr1)
        dsimp only [w_seq]; omega)
      have h1 := fkEventProb_mono_p' G freePartition (hpa0.le.trans (hα_mem r hr).1) (hα_mono r (by omega))
        ((hα_mem (r + 1) hr1).2.trans hpb1.le) hq
        (ballConn_inc target (v_seq r) (w_seq r) hw_r)
      refine h1.trans (Finset.sum_le_sum fun ω _ => ?_)
      have hv_le : v_seq r ≤ v_seq (r + 1) :=
        Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right m (Nat.le_succ r))) m
      have hw_le : w_seq r ≤ w_seq (r + 1) :=
        Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right T (Nat.le_succ r))) (6 * T)
      by_cases hbc : ballConn target (v_seq r) (w_seq r) hw_r ω
      · rw [ite_eq_left hbc, ite_eq_left (ballConn_mono target hv_le hw_le hw_r1 ω hbc)]
      · rw [ite_eq_right hbc]; split_ifs
        · exact G.fkProb_nonneg _ (hpa0.le.trans (hα_mem (r + 1) hr1).1) ((hα_mem (r + 1) hr1).2.trans hpb1.le) hq0 ω
        · exact le_rfl
    · simp only [hr1, ↓reduceDIte]
      split_ifs with hr
      · exact G.fkEventProb_le_one _ (hpa0.le.trans (hα_mem r hr).1) ((hα_mem r hr).2.trans hpb1.le) hq0 _
      · exact le_rfl
  have hz_step : ∀ r, 4 * z_seq r * (1 - z_seq (r + 1)) ≤ z_seq (r + 1) - z_seq r := fun r => by
    by_cases hr1 : r + 1 ≤ K
    · have hr : r ≤ K := by omega
      have hw_hi_le : w_seq (r + 1) ≤ 7 * T := by
        dsimp only [w_seq]
        have : ((r + 1) * T) / K ≤ T := Nat.div_le_of_le_mul (Nat.mul_le_mul_right T hr1 |> fun h => by linarith)
        omega
      have hv_gap : m / K ≤ v_seq (r + 1) - v_seq r := by
        dsimp only [v_seq]
        have hK_pos_n : 0 < K := by omega
        have hsum : (r * m) / K + m / K ≤ ((r + 1) * m) / K :=
          (Nat.le_div_iff_mul_le hK_pos_n).mpr (by
            have h1 := Nat.div_mul_le_self (r * m) K
            have h2 := Nat.div_mul_le_self m K
            nlinarith)
        omega
      have hw_gap : T / K ≤ w_seq (r + 1) - w_seq r := by
        dsimp only [w_seq]
        have hK_pos_n : 0 < K := by omega
        have hsum : (r * T) / K + T / K ≤ ((r + 1) * T) / K :=
          (Nat.le_div_iff_mul_le hK_pos_n).mpr (by
            have h1 := Nat.div_mul_le_self (r * T) K
            have h2 := Nat.div_mul_le_self T K
            nlinarith)
        omega
      have hV_ge : m / K ≤ (Finset.Icc (v_seq r) (v_seq (r + 1))).card := by
        rw [Nat.card_Icc]; omega
      have hW_ge : T / K ≤ (Finset.Icc (w_seq r) (w_seq (r + 1))).card := by
        rw [Nat.card_Icc]; omega
      have hstep := fk_ballConn_amplification_step (target := target) hd hJ1 h3JI (by omega : I ≤ 2 * T)
        (Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right m (Nat.le_succ r))) m)
        (Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right T (Nat.le_succ r))) (6 * T)) hw_hi_le
        hpa0 (hα_mem r hr).1 (hα_mono r (by omega)) (hα_mem (r + 1) hr1).2 hpb1 hq
        h𝒢_meas
        (fun p hp => hp.1.1.2)
        (fun p hp z hz => by
          have hz_IT : translateRegion z (Box d (I + T)) ⊆ Box d (10 * T) := fun x hx => by
            rw [mem_translateRegion_iff] at hx; refine mem_Box_abs_iff.mpr fun k' => ?_
            have h1 := mem_Box_abs_iff.mp hx k'; have h2 := mem_Box_abs_iff.mp hz k'
            have htri : |x k'| ≤ |x k' - z k'| + |z k'| := by have := abs_add_le (x k' - z k') (z k'); simpa using this
            have hIT_z : (I : ℤ) ≤ (T : ℤ) := by exact_mod_cast hIT
            have h1' : |x k' - z k'| ≤ (I : ℤ) + (T : ℤ) := by push_cast at h1; exact h1
            have h2' : |z k'| ≤ 8 * (T : ℤ) := by push_cast at h2; exact h2
            push_cast; linarith
          exact (free_box_eventU_le_common hd (by omega) h3JI hIT hT3 hz_IT
            (lt_of_lt_of_le hpa0 ((hα_mem r hr).1.trans hp.2.1))
            (lt_of_le_of_lt (hp.2.2.trans (hα_mem (r + 1) hr1).2) hpb1) hq).trans hp.1.2)
        (hα_vol r (by omega)) hμ_pos.le hb_pos
        (by
          have h1 : (2 : ℝ) / ((Finset.Icc (v_seq r) (v_seq (r + 1))).card : ℝ) ≤ 2 / ((m / K : ℕ) : ℝ) := by
            have hmK_pos : 0 < m / K := Nat.div_pos hK_le_m (by omega)
            gcongr
          have h2 : (1 : ℝ) / ((Finset.Icc (w_seq r) (w_seq (r + 1))).card : ℝ) ≤ 1 / ((T / K : ℕ) : ℝ) := by
            have hTK_pos : 0 < T / K := Nat.div_pos hK_le_T (by omega)
            gcongr
          have hI_nn : (0 : ℝ) ≤ 2 * (I : ℝ) + 1 := by positivity
          have hterm : (2 * (I : ℝ) + 1) * (2 / ((Finset.Icc (v_seq r) (v_seq (r + 1))).card : ℝ) +
                  1 / ((Finset.Icc (w_seq r) (w_seq (r + 1))).card : ℝ))
              ≤ (2 * (I : ℝ) + 1) * (2 / ((m / K : ℕ) : ℝ) + 1 / ((T / K : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hI_nn
          exact (add_le_add_right hterm _).trans hb_def)
        hb_le ha1 ha2 ha3
        (by
          have hlog_b : Real.log (1 / b) = γ * Real.log (T : ℝ) := by
            dsimp only [b]; rw [one_div, Real.rpow_neg hT_pos.le, inv_inv, Real.log_rpow hT_pos]
          rw [hlog_b]; dsimp only [μ_piece]
          have hcancel : cfe / (1024 * Real.log 3) * (γ * Real.log (T : ℝ)) * (ρ / Real.log (T : ℝ)) =
              cfe * γ * ρ / (1024 * Real.log 3) := by field_simp [hlogT_pos.ne', hlog3_pos.ne']
          rw [hcancel]
          have hρ_lb : 4 * 1024 * Real.log 3 / (cfe * γ) ≤ ρ := by dsimp only [ρ]; linarith
          have hmul := mul_le_mul_of_nonneg_left hρ_lb (show 0 ≤ cfe * γ / (1024 * Real.log 3) by positivity)
          have hL : cfe * γ / (1024 * Real.log 3) * (4 * 1024 * Real.log 3 / (cfe * γ)) = 4 := by
            field_simp [hcfe_pos.ne', hγ_pos.ne', hlog3_pos.ne']
          have hR : cfe * γ / (1024 * Real.log 3) * ρ = cfe * γ * ρ / (1024 * Real.log 3) := by ring
          rw [hL, hR] at hmul; exact hmul)
      simpa only [z_seq, hr, hr1, ↓reduceDIte] using hstep
    · have h1 : z_seq (r + 1) = 1 := by dsimp only [z_seq]; rw [dif_neg hr1]
      rw [h1]; linarith [hz_le1 r]
  have hiter := amplification_iter z_seq hz0_pos hz_mono hz_le1 hz_step k₁ (K - k₁)
    (hk1_init.trans (mul_le_mul_of_nonneg_left hz0_lb (by positivity)))
  rw [Nat.add_sub_cancel' (by omega : k₁ ≤ K)] at hiter
  have hzK_le : z_seq K ≤ G.fkEventProb freePartition p_b q
      (ballConn target (2 * m) (7 * T) (Box_subset_Box_lat (by omega))) := by
    simp only [z_seq, le_rfl, ↓reduceDIte]
    have hw_K : Box d (w_seq K) ⊆ Box d (10 * T) := Box_subset_Box_lat (by
      have hTdiv : (K * T) / K ≤ T := Nat.div_le_of_le_mul (le_refl _)
      dsimp only [w_seq]; omega)
    have h1 := fkEventProb_mono_p' G freePartition (hpa0.le.trans (hα_mem K le_rfl).1) (hα_mem K le_rfl).2 hpb1.le hq
      (ballConn_inc target (v_seq K) (w_seq K) hw_K)
    refine h1.trans (Finset.sum_le_sum fun ω _ => ?_)
    have hvK : v_seq K ≤ 2 * m := by
      dsimp only [v_seq]; rw [Nat.mul_div_cancel_left m (by omega : 0 < K)]; omega
    have hwK : w_seq K ≤ 7 * T := by
      dsimp only [w_seq]; rw [Nat.mul_div_cancel_left T (by omega : 0 < K)]; omega
    by_cases hbc : ballConn target (v_seq K) (w_seq K) hw_K ω
    · rw [ite_eq_left hbc, ite_eq_left (ballConn_mono target hvK hwK (Box_subset_Box_lat (by omega)) ω hbc)]
    · rw [ite_eq_right hbc]; split_ifs
      · exact G.fkProb_nonneg _ hpb0.le hpb1.le hq0 ω
      · exact le_rfl
  have hpow_le : ((1 : ℝ) / 3) ^ (K - k₁) ≤ (T : ℝ) ^ (-c₂) := by
    rw [one_div, inv_pow, Real.rpow_neg hT_pos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hT_pos c₂) ?_
    rw [show (3 : ℝ) ^ (K - k₁) = Real.exp (((K - k₁ : ℕ) : ℝ) * Real.log 3) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring,
      Real.rpow_def_of_pos hT_pos]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hK_rem hlog3_pos.le
    have hcoeff : c₂ * Real.log (T : ℝ) = (p_b - p_a) * Real.log (T : ℝ) / (4 * ρ) * Real.log 3 := by
      dsimp only [c₂]; ring
    rw [mul_comm, hcoeff]; exact hmul
  linarith

end FkSlab
