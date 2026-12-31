import FkSlab.GridFinal

/-!
# §6 Geometric Iteration, Free-Box Transfer, and `phat_c_le_pc_of_seed`

This module connects `exists_seed_scale` (from §4 Case 1 + §5 Case 2) directly to
`phat_c d q ≤ pc d q`:
1. `free_box_transfer`: integrates `E^1_t[ω_e] - E^0_t[ω_e]` in `B_U` (`U = m^{d+1}`) over
   `[t₀, t₁]`, packs disjoint `m`-boxes, applies `holley_monotone_coupling` + `delDist_le_diff`,
   enlarges to free `B_{2U}`, and integrates `fk_del_dist_integrated` to `P`.
2. `phat_c_le_pc_of_seed`: runs the §6 geometric iteration (`s_i = 2^{-i-6}`,
   `λ_i = Λ₀ * 16^i`, `η_i = (P - p_*) * 2^{-i-4}`), calls `free_box_transfer` and
   `good_square_slab_conn`, and derives a contradiction with `P < phat_c d q`.
-/

namespace FkSlab

open FinGraph

private lemma card_translateRegion {d : ℕ} (v : Site d) (Λ : Finset (Site d)) :
    (translateRegion v Λ).card = Λ.card :=
  Finset.card_image_of_injective _ fun _ _ h => by
    funext i; have := congrFun h i; simp only [Pi.add_apply] at this; omega

private lemma inducedEdges_mono {d : ℕ} {Λ₁ Λ₂ : Finset (Site d)} (h : Λ₁ ⊆ Λ₂) :
    inducedEdges Λ₁ ⊆ inducedEdges Λ₂ := by
  intro e he; unfold inducedEdges at he ⊢
  rcases Finset.mem_filter.mp he with ⟨hp, hd⟩
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h h1, h2⟩, h hd⟩

/-! ### 1. Integrated edge-discrepancy transfer from wired `B_{2U}` to free `B_{2U}` -/

set_option maxHeartbeats 2400000 in
/-- If `E^1_{B_{2U}, t₀}[delDist (G_m(κ))] ≥ f` for `U = m^{d + 1}` (`m ≥ 1`, `U ≥ 8 * m`),
`0 < t₀ < t₁ < P < 1`, `1 ≤ q`, and `((2d * (2U + 1)^{d-1}) * log q / (4 * (t₁ - t₀))) * (4^d * m^d / U^d) ≤ f / 2`,
then `φ^0_{B_{2U}, P, q}(¬ G_m(κ)) ≤ exp(-2 * (P - t₁) * f)`. -/
theorem free_box_transfer {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    {κ θ t₀ t₁ P q f : ℝ}
    (ht0_pos : 0 < t₀) (ht01 : t₀ < t₁) (ht1P : t₁ < P) (hP1 : P < 1) (hq : 1 ≤ q)
    (hκ_pos : 0 < κ) (hθ_pos : 0 < θ) (hθ_m : (2 : ℝ) ≤ κ * θ * ((m / 10 : ℕ) : ℝ) ^ d)
    (hf_pos : 0 < f)
    (hU_big : 8 * m ≤ m ^ (d + 1))
    (hdisc_small :
      let U : ℕ := m ^ (d + 1)
      (1 / (4 * (t₁ - t₀))) * (2 * (d : ℝ) * (2 * (U : ℝ) + 1) ^ (d - 1)) * Real.log q *
        ((4 : ℝ) ^ d * (m : ℝ) ^ d / (U : ℝ) ^ d) ≤ f / 2)
    (hwired_del :
      let U : ℕ := m ^ (d + 1)
      f ≤ (regionGraph (Box d (2 * U))).fkExpect (wiredPartition (Box d (2 * U))) t₀ q
        (fun ω => (delDist (seedEvent m κ θ (Box_subset_Box_lat (by omega))) ω : ℝ))) :
    let U : ℕ := m ^ (d + 1)
    (regionGraph (Box d (2 * U))).fkEventProb freePartition P q
      (fun ω => ¬ seedEvent m κ θ (Box_subset_Box_lat (le_trans (Nat.le_self_pow (by omega) m) (Nat.le_mul_of_pos_left _ (by norm_num)))) ω) ≤
    Real.exp (-2 * (P - t₁) * f) := by
  classical
  intro U
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hP0 : 0 < P := lt_trans ht0_pos (lt_trans ht01 ht1P)
  have hm_le_U : m ≤ U := Nat.le_self_pow (by omega) m
  -- 1. Integrated edge discrepancy on `B_U` over `[t₀, t₁]`.
  let G_U := regionGraph (Box d U)
  have hB_card : (innerBoundary (Box d U)).card ≤ 2 * d * (2 * U + 1) ^ (d - 1) := by
    have hsub : innerBoundary (Box d U) ⊆ (Finset.univ : Finset (Fin d)).biUnion (fun j =>
        (Box d U).filter (fun x => x j = (U : ℤ)) ∪ (Box d U).filter (fun x => x j = -(U : ℤ))) := by
      intro x hx; rcases mem_innerBoundary_Box_iff.mp hx with ⟨hxB, j, hj | hj⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxB, hj⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxB, hj⟩)⟩
    have hface : ∀ (j : Fin d) (val : ℤ), ((Box d U).filter (fun x => x j = val)).card ≤ (2 * U + 1) ^ (d - 1) := by
      intro j val
      let φ (x : Site d) : {i : Fin d // i ≠ j} → ℤ := fun i => x i.1
      have hinj : Set.InjOn φ ↑((Box d U).filter fun x => x j = val) := fun a ha b hb h => by
        funext i; by_cases hij : i = j
        · rw [hij, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
        · exact congrFun h ⟨i, hij⟩
      let target := (Finset.univ : Finset {i : Fin d // i ≠ j}).pi (fun _ => Finset.Icc (-(U : ℤ)) (U : ℤ))
        |>.image (fun g i => g i (Finset.mem_univ i))
      have ht_card : target.card = (2 * U + 1) ^ (d - 1) := by
        have hce : Fintype.card {i : Fin d // i ≠ j} = d - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin]
          have h1 : Fintype.card {i : Fin d // i = j} = 1 := Fintype.card_unique
          omega
        have hinj' : Set.InjOn (fun (g : ∀ i ∈ (Finset.univ : Finset {i : Fin d // i ≠ j}), ℤ) i => g i (Finset.mem_univ i))
            ↑((Finset.univ : Finset {i : Fin d // i ≠ j}).pi (fun _ => Finset.Icc (-(U : ℤ)) (U : ℤ))) :=
          fun _ _ _ _ h => by funext i hi; exact congrFun h i
        rw [Finset.card_image_of_injOn hinj', Finset.card_pi]
        simp only [Finset.prod_const, Int.card_Icc,
          show ((U : ℤ) + 1 - -(U : ℤ)).toNat = 2 * U + 1 by omega,
          Finset.card_univ, hce]
      have hmap : ((Box d U).filter fun x => x j = val).image φ ⊆ target := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_image.mpr ⟨fun i _ => x i.1,
          Finset.mem_pi.mpr fun i _ => Finset.mem_Icc.mpr (mem_Box_iff.mp (Finset.mem_filter.mp hx).1 i.1), rfl⟩
      rw [← ht_card, ← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hmap
    calc _ ≤ ∑ j : Fin d, ((Box d U).filter (fun x => x j = (U : ℤ)) ∪ (Box d U).filter (fun x => x j = -(U : ℤ))).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ j : Fin d, (2 * (2 * U + 1) ^ (d - 1)) := Finset.sum_le_sum fun j _ =>
          (Finset.card_union_le _ _).trans (by have := hface j U; have := hface j (-U); omega)
      _ = 2 * d * (2 * U + 1) ^ (d - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hcomp_bd : ∀ ω, G_U.compCount freePartition ω ≤ G_U.compCount (wiredPartition (Box d U)) ω + (innerBoundary (Box d U)).card := by
    intro ω
    let bdy : Finset {x : Site d // x ∈ Box d U} :=
      (innerBoundary (Box d U)).attach.image fun x => ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
    have hb_card : bdy.card ≤ (innerBoundary (Box d U)).card :=
      Finset.card_image_le.trans Finset.card_attach.le
    exact (G_U.compCount_free_le_add_card bdy (fun a b hr => by
      rcases hr with rfl | ⟨ha, hb⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_attach _ _, rfl⟩,
          Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_attach _ _, rfl⟩⟩) ω).trans (Nat.add_le_add_left hb_card _)
  have hint_disc := G_U.fk_integrated_edge_discrepancy (ξ₁ := freePartition) (ξ₂ := wiredPartition (Box d U))
    (fun _ _ h => h ▸ (wiredPartition (Box d U)).refl _) hcomp_bd ht0_pos ht01.le (lt_trans ht1P hP1) hq
  -- Pick `t_* ∈ [t₀, t₁]` where the integrand achieves at most its average!
  let disc_t (t : ℝ) : ℝ := ∑ e : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)},
    (G_U.fkExpect (wiredPartition (Box d U)) t q (fun ω => if ω e = true then 1 else 0) -
     G_U.fkExpect freePartition t q (fun ω => if ω e = true then 1 else 0))
  have havg_bd : (∫ t in t₀..t₁, disc_t t) ≤
      (1 / 4 : ℝ) * (2 * (d : ℝ) * (2 * (U : ℝ) + 1) ^ (d - 1)) * Real.log q := by
    refine hint_disc.trans ?_
    have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg hq
    have hbc : ((innerBoundary (Box d U)).card : ℝ) ≤ 2 * (d : ℝ) * (2 * (U : ℝ) + 1) ^ (d - 1) := by
      have := Nat.cast_le (α := ℝ).mpr hB_card
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using this
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbc (by norm_num)) hlog_nn
  have hex_t : ∃ t_s ∈ Set.Icc t₀ t₁,
      disc_t t_s ≤ (1 / (4 * (t₁ - t₀))) * (2 * (d : ℝ) * (2 * (U : ℝ) + 1) ^ (d - 1)) * Real.log q := by
    let target : ℝ := (1 / (4 * (t₁ - t₀))) * (2 * (d : ℝ) * (2 * (U : ℝ) + 1) ^ (d - 1)) * Real.log q
    by_contra hall; push Not at hall
    have hcont : ContinuousOn disc_t (Set.uIcc t₀ t₁) := by
      have hsub : Set.uIcc t₀ t₁ ⊆ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le ht01.le]; exact fun t ht => ⟨lt_of_lt_of_le ht0_pos ht.1, lt_of_le_of_lt ht.2 (lt_trans ht1P hP1)⟩
      have hsum : ∀ (s : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d U)}),
          ContinuousOn (fun t => ∑ e ∈ s,
            (G_U.fkExpect (wiredPartition (Box d U)) t q (fun ω => if ω e = true then 1 else 0) -
             G_U.fkExpect freePartition t q (fun ω => if ω e = true then 1 else 0))) (Set.uIcc t₀ t₁) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert e s he ih =>
          simp_rw [Finset.sum_insert he]
          exact (((G_U.continuousOn_fkExpect _ hq0 _).mono hsub).sub
            ((G_U.continuousOn_fkExpect _ hq0 _).mono hsub)).add ih
      exact hsum Finset.univ
    have hcont_Icc : ContinuousOn disc_t (Set.Icc t₀ t₁) := by
      rwa [Set.uIcc_of_le ht01.le] at hcont
    have htgt_eq : target * (t₁ - t₀) = (1 / 4 : ℝ) * (2 * (d : ℝ) * (2 * (U : ℝ) + 1) ^ (d - 1)) * Real.log q := by
      dsimp only [target]; field_simp [(sub_pos.mpr ht01).ne']
    have hstr : (∫ _t in t₀..t₁, target) < ∫ t in t₀..t₁, disc_t t :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht01
        continuousOn_const hcont_Icc (fun t ht => (hall t ⟨ht.1.le, ht.2⟩).le)
        ⟨t₀, Set.left_mem_Icc.mpr ht01.le, hall t₀ (Set.left_mem_Icc.mpr ht01.le)⟩
    have hc : (∫ _t in t₀..t₁, target) = target * (t₁ - t₀) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith [hstr, hc, htgt_eq, havg_bd]
  obtain ⟨t_s, ht_s_mem, ht_s_bd⟩ := hex_t
  have ht_s0 : 0 < t_s := lt_of_lt_of_le ht0_pos ht_s_mem.1
  have ht_s1 : t_s < 1 := lt_of_le_of_lt ht_s_mem.2 (lt_trans ht1P hP1)
  -- 2. Pack pairwise edge-disjoint translates `c_k + B_m ⊆ B_U`.
  let s_pack : ℕ := 2 * m + 1
  let K_pack : ℕ := (U - m) / s_pack
  let pk : Finset (Site d) := Box d K_pack
  let ctr (k : Site d) : Site d := fun j => (s_pack : ℤ) * k j
  have hsub_U : ∀ k ∈ pk, translateRegion (ctr k) (Box d m) ⊆ Box d U := by
    intro k hk w hw; rw [mem_Box_iff]; intro j
    have hk' := mem_Box_iff.mp hk j; have hw' := mem_Box_iff.mp (mem_translateRegion_iff.mp hw) j
    simp only [ctr, Pi.sub_apply] at hw'
    have hsm : (s_pack : ℤ) * (K_pack : ℤ) ≤ (U : ℤ) - (m : ℤ) := by
      have hnat : s_pack * K_pack ≤ U - m := by dsimp only [K_pack]; exact Nat.mul_div_le _ _
      have hnat2 : s_pack * K_pack + m ≤ U := by omega
      have hZ : ((s_pack * K_pack + m : ℕ) : ℤ) ≤ (U : ℤ) := Nat.cast_le.mpr hnat2
      push_cast at hZ; linarith
    constructor <;> nlinarith
  have hdisj_e : Set.PairwiseDisjoint (↑pk : Set (Site d)) (fun k => inducedEdges (translateRegion (ctr k) (Box d m))) := by
    intro k1 _ k2 _ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => hne ?_
    funext j
    have a := mem_Box_iff.mp (mem_translateRegion_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1) j
    have b := mem_Box_iff.mp (mem_translateRegion_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1) j
    simp only [ctr, Pi.sub_apply] at a b
    have hsm : (s_pack : ℤ) = 2 * (m : ℤ) + 1 := by dsimp only [s_pack]; push_cast; ring
    have h1 : (s_pack : ℤ) * (k1 j - k2 j) < (s_pack : ℤ) := by linarith
    have h2 : (s_pack : ℤ) * (k2 j - k1 j) < (s_pack : ℤ) := by linarith
    have hs_pos : (0 : ℤ) < (s_pack : ℤ) := by dsimp only [s_pack]; omega
    nlinarith
  have hpack_card : (U : ℝ) ^ d / ((4 : ℝ) ^ d * (m : ℝ) ^ d) ≤ (pk.card : ℝ) := by
    rw [card_Box]; push_cast
    have h1 : (U : ℝ) / (4 * (m : ℝ)) ≤ 2 * (K_pack : ℝ) + 1 := by
      have hdiv := Nat.div_add_mod (U - m) s_pack
      have hmod := Nat.mod_lt (U - m) (by dsimp only [s_pack]; omega : 0 < s_pack)
      have hsm : U - m < s_pack * (K_pack + 1) := by
        dsimp only [K_pack]; rw [mul_add, mul_one]; omega
      have hs_le : s_pack ≤ 3 * m := by dsimp only [s_pack]; omega
      have hU8 : 8 * m ≤ U := hU_big
      have hUm : (U - m) + m = U := Nat.sub_add_cancel hm_le_U
      have hnat : U ≤ 4 * m * (2 * K_pack + 1) := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      have hZ : (U : ℝ) ≤ (4 * (m : ℝ)) * (2 * (K_pack : ℝ) + 1) := by exact_mod_cast hnat
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) h1 d
    rw [div_pow, mul_pow] at hpow; exact hpow
  -- By pigeonhole, some `k ∈ pk` has discrepancy `≤ f / 2` on `inducedEdges (ctr k + B_m)`!
  have hdisc_k : ∃ (k : Site d) (hk : k ∈ pk),
      (∑ e ∈ (inducedEdges (translateRegion (ctr k) (Box d m))).attach,
        let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
          ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
                   exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk h1, h2⟩, hsub_U k hk hd'⟩⟩
        (G_U.fkExpect (wiredPartition (Box d U)) t_s q (fun ω => if ω eU = true then 1 else 0) -
         G_U.fkExpect freePartition t_s q (fun ω => if ω eU = true then 1 else 0))) ≤ f / 2 := by
    let term (e : LatticeEdge d) : ℝ :=
      if h : e ∈ inducedEdges (Box d U) then
        G_U.fkExpect (wiredPartition (Box d U)) t_s q (fun ω => if ω ⟨e, h⟩ = true then 1 else 0) -
        G_U.fkExpect freePartition t_s q (fun ω => if ω ⟨e, h⟩ = true then 1 else 0)
      else 0
    have hterm_nn : ∀ e, 0 ≤ term e := fun e => by
      dsimp only [term]; split_ifs with h
      · have hinc : IsIncreasing (fun ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} => if ω ⟨e, h⟩ = true then (1 : ℝ) else 0) :=
          fun ω₁ ω₂ hle => by
            dsimp only; by_cases h1 : ω₁ ⟨e, h⟩ = true
            · rw [ite_eq_left h1, ite_eq_left (hle _ h1)]
            · rw [ite_eq_right h1]; split_ifs <;> norm_num
        linarith [G_U.fk_mono (ξ₁ := freePartition) (ξ₂ := wiredPartition (Box d U))
          (fun _ _ hr => hr ▸ (wiredPartition (Box d U)).refl _) ht_s0.le le_rfl ht_s1.le hq hinc]
      · exact le_rfl
    have hsum_pk : ∑ k ∈ pk, ∑ e ∈ inducedEdges (translateRegion (ctr k) (Box d m)), term e ≤ disc_t t_s := by
      rw [← Finset.sum_biUnion hdisj_e]
      have hsub_bi : pk.biUnion (fun k => inducedEdges (translateRegion (ctr k) (Box d m))) ⊆ inducedEdges (Box d U) :=
        Finset.biUnion_subset.mpr fun k hk e he => by
          rcases Finset.mem_filter.mp he with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk h1, h2⟩, hsub_U k hk hd'⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_bi fun e _ _ => hterm_nn e).trans_eq ?_
      dsimp only [disc_t]
      rw [← Finset.sum_attach (inducedEdges (Box d U)) term]
      exact Finset.sum_congr rfl fun e _ => by dsimp only [term]; rw [dif_pos e.2]
    have hpk_ne : pk.Nonempty := ⟨0, zero_mem_Box d K_pack⟩
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image pk (fun k => ∑ e ∈ inducedEdges (translateRegion (ctr k) (Box d m)), term e) hpk_ne
    refine ⟨k, hk, ?_⟩
    have hcard_pos : (0 : ℝ) < (pk.card : ℝ) := by exact_mod_cast hpk_ne.card_pos
    have havg : (∑ e ∈ inducedEdges (translateRegion (ctr k) (Box d m)), term e) ≤ disc_t t_s / (pk.card : ℝ) := by
      rw [le_div_iff₀ hcard_pos]
      calc _ = ∑ _k' ∈ pk, ∑ e ∈ inducedEdges (translateRegion (ctr k) (Box d m)), term e := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ k' ∈ pk, ∑ e ∈ inducedEdges (translateRegion (ctr k') (Box d m)), term e :=
            Finset.sum_le_sum fun k' hk' => hmin k' hk'
        _ ≤ disc_t t_s := hsum_pk
    have hdiv_le : disc_t t_s / (pk.card : ℝ) ≤ f / 2 := by
      have hratio : 1 / (pk.card : ℝ) ≤ (4 : ℝ) ^ d * (m : ℝ) ^ d / (U : ℝ) ^ d := by
        rw [div_le_div_iff₀ hcard_pos (by positivity), one_mul]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ d * (m : ℝ) ^ d)).mp hpack_card
        linarith
      have hd_nn : 0 ≤ disc_t t_s := Finset.sum_nonneg fun e _ => by
        have hinc : IsIncreasing (fun ω : Config _ => if ω e = true then (1 : ℝ) else 0) :=
          fun ω₁ ω₂ hle => by dsimp only; by_cases h1 : ω₁ e = true; rw [if_pos h1, if_pos (hle _ h1)]; rw [if_neg h1]; split_ifs <;> norm_num
        linarith [G_U.fk_mono (ξ₁ := freePartition) (ξ₂ := wiredPartition (Box d U))
          (fun _ _ hr => hr ▸ (wiredPartition (Box d U)).refl _) ht_s0.le le_rfl ht_s1.le hq hinc]
      calc disc_t t_s / (pk.card : ℝ) = disc_t t_s * (1 / (pk.card : ℝ)) := by ring
        _ ≤ ((1 / (4 * (t₁ - t₀))) * (2 * (d : ℝ) * (2 * (U : ℝ) + 1) ^ (d - 1)) * Real.log q) *
            ((4 : ℝ) ^ d * (m : ℝ) ^ d / (U : ℝ) ^ d) :=
            mul_le_mul ht_s_bd hratio (by positivity) (hd_nn.trans ht_s_bd)
        _ ≤ f / 2 := hdisc_small
    refine le_trans (le_of_eq ?_) (havg.trans hdiv_le)
    rw [← Finset.sum_attach (inducedEdges (translateRegion (ctr k) (Box d m))) term]
    refine Finset.sum_congr rfl fun e _ => ?_
    have heU : e.1 ∈ inducedEdges (Box d U) := by
      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk h1, h2⟩, hsub_U k hk hd'⟩
    dsimp only [term]; rw [dif_pos heU]
  obtain ⟨k, hk_pk, hk_disc⟩ := hdisc_k
  -- 3. Monotone Holley coupling on `B_U` at `t_s`: `E^0_{B_U, t_s}[delDist G_k] ≥ f / 2`.
  let G_k := seedEventAt m κ θ (ctr k) (hsub_U k hk_pk)
  have hm10 : 10 ≤ m := by
    by_contra hlt
    have h0 : m / 10 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0] at hθ_m; simp [zero_pow hd.ne'] at hθ_m; linarith
  have hGk_false : ¬ G_k (fun _ => false) := by
    classical
    rintro ⟨root, hroot⟩
    have htb0 : isTestBall m (0 : Site d) (m / 10) := by
      refine ⟨by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]; exact_mod_cast (by omega : m ≤ (m / 10) * 20),
        by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]; exact_mod_cast (by omega : (m / 10) * 10 ≤ m),
        fun z hz => Box_subset_Box_lat (by omega : m / 10 ≤ (9 * m) / 10) (by rw [mem_translateRegion_iff] at hz; simpa using hz)⟩
    have h0 := hroot (ctr k) (m / 10) (by simpa using htb0)
    have h1 : (((translateRegion (ctr k) (Box d (m / 10))).filter fun x =>
        ∃ hx : x ∈ translateRegion (ctr k) (Box d m),
          (regionGraph (translateRegion (ctr k) (Box d m))).connRel freePartition
            (resRegionCfg (hsub_U k hk_pk) (fun _ => false)) root ⟨x, hx⟩).card : ℝ) ≤ 1 := by
      have hsub : ((translateRegion (ctr k) (Box d (m / 10))).filter fun x =>
          ∃ hx : x ∈ translateRegion (ctr k) (Box d m),
            (regionGraph (translateRegion (ctr k) (Box d m))).connRel freePartition
              (resRegionCfg (hsub_U k hk_pk) (fun _ => false)) root ⟨x, hx⟩) ⊆ {root.1} := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨_, hxn, hcr⟩
        refine Finset.mem_singleton.mpr ?_
        have hEq : ∀ a b, (regionGraph (translateRegion (ctr k) (Box d m))).connRel freePartition (fun _ => false) a b → a = b := by
          intro a b hr; induction hr with
          | rel _ _ hpq => rcases hpq with rfl | ⟨_, hc, _⟩; rfl; cases hc
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
        exact (congrArg Subtype.val (hEq root ⟨x, hxn⟩ hcr)).symm
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    have hcard_ge : ((m / 10 : ℕ) : ℝ) ^ d ≤ ((translateRegion (ctr k) (Box d (m / 10))).card : ℝ) := by
      rw [card_translateRegion, card_Box]; push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ d
      exact_mod_cast (by omega : m / 10 ≤ 2 * (m / 10) + 1)
    have h2 : (2 : ℝ) ≤ κ * θ * ((translateRegion (ctr k) (Box d (m / 10))).card : ℝ) :=
      hθ_m.trans (mul_le_mul_of_nonneg_left hcard_ge (mul_pos hκ_pos hθ_pos).le)
    linarith
  have hGk_del_diff : G_U.fkExpect (wiredPartition (Box d U)) t_s q (fun ω => (delDist G_k ω : ℝ)) -
      G_U.fkExpect freePartition t_s q (fun ω => (delDist G_k ω : ℝ)) ≤ f / 2 := by
    have hhol : ∀ ω₁ ω₂,
        G_U.fkWeight freePartition t_s q ω₁ * G_U.fkWeight (wiredPartition (Box d U)) t_s q ω₂ ≤
        G_U.fkWeight (wiredPartition (Box d U)) t_s q (cfgMax ω₁ ω₂) * G_U.fkWeight freePartition t_s q (cfgMin ω₁ ω₂) :=
      fun ω₁ ω₂ => G_U.fkWeight_holley (fun _ _ h => by subst h; exact (wiredPartition (Box d U)).refl _) ht_s0 le_rfl ht_s1 hq ω₁ ω₂
    have hcond_h : ∀ ω₁ ω₂,
        G_U.fkProb freePartition t_s q ω₁ * G_U.fkProb (wiredPartition (Box d U)) t_s q ω₂ ≤
        G_U.fkProb (wiredPartition (Box d U)) t_s q (cfgMax ω₁ ω₂) * G_U.fkProb freePartition t_s q (cfgMin ω₁ ω₂) := by
      intro ω₁ ω₂; unfold fkProb
      have hZ1 := G_U.fkZ_pos freePartition ht_s0 ht_s1 hq0
      have hZ2 := G_U.fkZ_pos (wiredPartition (Box d U)) ht_s0 ht_s1 hq0
      rw [div_mul_div_comm, div_mul_div_comm, mul_comm (G_U.fkZ (wiredPartition (Box d U)) t_s q)]
      exact div_le_div_of_nonneg_right (hhol ω₁ ω₂) (mul_pos hZ1 hZ2).le
    obtain ⟨π, hπ_nn, _, hπ_supp, hπ_m1, hπ_m2⟩ := holley_monotone_coupling
      (G_U.fkProb_nonneg freePartition ht_s0.le ht_s1.le hq0)
      (G_U.fkProb_nonneg (wiredPartition (Box d U)) ht_s0.le ht_s1.le hq0)
      (G_U.sum_fkProb_eq_one freePartition ht_s0.le ht_s1.le hq0)
      (G_U.sum_fkProb_eq_one (wiredPartition (Box d U)) ht_s0.le ht_s1.le hq0)
      hcond_h
    -- In the coupling `ω₁ ≤ ω₂`, `delDist G_k ω₂ - delDist G_k ω₁ ≤ openCount(ω₂|_k) - openCount(ω₁|_k)`!
    let Ek := inducedEdges (translateRegion (ctr k) (Box d m))
    have hlip : ∀ ω₁ ω₂ : Config _, ω₁ ≤ ω₂ →
        (delDist G_k ω₂ : ℝ) - (delDist G_k ω₁ : ℝ) ≤
        ∑ e ∈ Ek.attach,
          let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
            ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
                     exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1, h2⟩, hsub_U k hk_pk hd'⟩⟩
          ((if ω₂ eU = true then (1 : ℝ) else 0) - (if ω₁ eU = true then 1 else 0)) := by
      intro ω₁ ω₂ hle
      by_cases h1 : G_k ω₁
      · have hne : ({j : ℕ | ∃ ω' : Config _, ω' ≤ ω₁ ∧ ¬ G_k ω' ∧ openCount ω₁ - openCount ω' = j}).Nonempty :=
          ⟨openCount ω₁, (fun _ => false), (fun _ h => by cases h), hGk_false, by unfold openCount; simp⟩
        obtain ⟨ω₁', hω1', hnot1', hd1⟩ := Nat.sInf_mem hne
        -- Build `ω₂' ≤ ω₂` agreeing with `ω₁'` on `Ek` and with `ω₂` outside `Ek`!
        let ω₂' : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} := fun e =>
          if e.1 ∈ Ek then ω₁' e else ω₂ e
        have hω2'_le : ω₂' ≤ ω₂ := fun e he => by
          dsimp only [ω₂'] at he; split_ifs at he
          · exact hle e (hω1' e he)
          · exact he
        have hnot2' : ¬ G_k ω₂' := fun h2 => hnot1' (by
          have hres : resRegionCfg (hsub_U k hk_pk) ω₂' = resRegionCfg (hsub_U k hk_pk) ω₁' :=
            funext fun e => by dsimp only [resRegionCfg, ω₂']; exact if_pos e.2
          obtain ⟨r, hr⟩ := h2; refine ⟨r, fun c r' htb => ?_⟩
          have := hr c r' htb; rwa [hres] at this)
        have hdel2 : delDist G_k ω₂ ≤ openCount ω₂ - openCount ω₂' := delDist_le_diff hω2'_le hnot2'
        have hdiff_le : openCount ω₂ - openCount ω₂' ≤ (openCount ω₁ - openCount ω₁') +
            (Ek.attach.filter fun e =>
              let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
                ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                         exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩
              ω₂ eU = true ∧ ω₁ eU = false).card := by
          have hsub_eq : ∀ {a b : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d U)}}, b ≤ a →
              openCount a - openCount b = (Finset.univ.filter fun e => a e = true ∧ b e = false).card := fun {a b} hba => by
            have hs : Finset.univ.filter (fun e => b e = true) ⊆ Finset.univ.filter (fun e => a e = true) :=
              fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba e (Finset.mem_filter.mp he).2⟩
            have hd : Finset.univ.filter (fun e => a e = true) \ Finset.univ.filter (fun e => b e = true) =
                Finset.univ.filter (fun e => a e = true ∧ b e = false) := by
              ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; cases b e <;> simp
            unfold openCount; rw [← hd, Finset.card_sdiff, Finset.inter_eq_left.mpr hs]
          rw [hsub_eq hω2'_le, hsub_eq hω1']
          let S_diff := (Ek.attach.filter fun e =>
            let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
              ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                       exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩
            ω₂ eU = true ∧ ω₁ eU = false).image fun e =>
            (⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩ :
              {e : LatticeEdge d // e ∈ inducedEdges (Box d U)})
          have hsub_u : Finset.univ.filter (fun e => ω₂ e = true ∧ ω₂' e = false) ⊆
              Finset.univ.filter (fun e => ω₁ e = true ∧ ω₁' e = false) ∪ S_diff := by
            intro e he; rcases (Finset.mem_filter.mp he).2 with ⟨h2e, h2'e⟩
            have hek : e.1 ∈ Ek := by
              by_contra hno; dsimp only [ω₂'] at h2'e; rw [if_neg hno, h2e] at h2'e; cases h2'e
            have h1'e : ω₁' e = false := by dsimp only [ω₂'] at h2'e; rwa [if_pos hek] at h2'e
            cases h1e : ω₁ e
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨e.1, hek⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h2e, h1e⟩, Subtype.ext rfl⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1e, h1'e⟩)
          exact (Finset.card_le_card hsub_u).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
        have hsum_eq : (∑ e ∈ Ek.attach,
            let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
              ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                       exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩
            ((if ω₂ eU = true then (1 : ℝ) else 0) - (if ω₁ eU = true then 1 else 0))) =
            ((Ek.attach.filter fun e =>
              let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
                ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                         exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩
              ω₂ eU = true ∧ ω₁ eU = false).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          dsimp only; cases h1e : ω₁ _ <;> cases h2e : ω₂ _ <;> simp
          exact absurd (hle _ h1e) (by rw [h2e]; decide)
        rw [hsum_eq]
        have hnat : delDist G_k ω₂ ≤ delDist G_k ω₁ + (Ek.attach.filter fun e =>
            let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
              ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                       exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩
            ω₂ eU = true ∧ ω₁ eU = false).card := by
          have := hdel2.trans hdiff_le; rwa [hd1] at this
        have hr : (delDist G_k ω₂ : ℝ) ≤ (delDist G_k ω₁ : ℝ) + ((Ek.attach.filter fun e =>
            let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
              ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                       exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩
            ω₂ eU = true ∧ ω₁ eU = false).card : ℝ) := by
          simpa only [Nat.cast_add] using Nat.cast_le (α := ℝ).mpr hnat
        linarith
      · -- `¬ G_k ω₁`: `delDist G_k ω₁ = 0`, and turning off all `Ek`-edges in `ω₂` makes `G_k` fail!
        let ω₂' : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} := fun e =>
          if e.1 ∈ Ek then ω₁ e else ω₂ e
        have hω2'_le : ω₂' ≤ ω₂ := fun e he => by
          dsimp only [ω₂'] at he; split_ifs at he; exact hle e he; exact he
        have hnot2' : ¬ G_k ω₂' := fun h2 => h1 (by
          have hres : resRegionCfg (hsub_U k hk_pk) ω₂' = resRegionCfg (hsub_U k hk_pk) ω₁ :=
            funext fun e => by dsimp only [resRegionCfg, ω₂']; exact if_pos e.2
          obtain ⟨r, hr⟩ := h2; refine ⟨r, fun c r' htb => ?_⟩
          have := hr c r' htb; rwa [hres] at this)
        have hdel2 := delDist_le_diff hω2'_le hnot2'
        have hsub_eq : openCount ω₂ - openCount ω₂' = (Finset.univ.filter fun e => ω₂ e = true ∧ ω₂' e = false).card := by
          have hs : Finset.univ.filter (fun e => ω₂' e = true) ⊆ Finset.univ.filter (fun e => ω₂ e = true) :=
            fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω2'_le e (Finset.mem_filter.mp he).2⟩
          have hd : Finset.univ.filter (fun e => ω₂ e = true) \ Finset.univ.filter (fun e => ω₂' e = true) =
              Finset.univ.filter (fun e => ω₂ e = true ∧ ω₂' e = false) := by
            ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; cases ω₂' e <;> simp
          unfold openCount; rw [← hd, Finset.card_sdiff, Finset.inter_eq_left.mpr hs]
        have hcard_le : (Finset.univ.filter fun e => ω₂ e = true ∧ ω₂' e = false).card ≤
            (Ek.attach.filter fun e =>
              let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
                ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                         exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩
              ω₂ eU = true ∧ ω₁ eU = false).card := by
          let S_diff := (Ek.attach.filter fun e =>
            let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
              ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                       exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩
            ω₂ eU = true ∧ ω₁ eU = false).image fun e =>
            (⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩ :
              {e : LatticeEdge d // e ∈ inducedEdges (Box d U)})
          have hsub_s : (Finset.univ.filter fun e : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} => ω₂ e = true ∧ ω₂' e = false) ⊆ S_diff := by
            intro e he
            rcases (Finset.mem_filter.mp he).2 with ⟨h2e, h2'e⟩
            have hek : e.1 ∈ Ek := by by_contra hno; dsimp only [ω₂'] at h2'e; rw [if_neg hno, h2e] at h2'e; cases h2'e
            have h1e : ω₁ e = false := by dsimp only [ω₂'] at h2'e; rwa [if_pos hek] at h2'e
            exact Finset.mem_image.mpr ⟨⟨e.1, hek⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h2e, h1e⟩, Subtype.ext rfl⟩
          exact (Finset.card_le_card hsub_s).trans Finset.card_image_le
        have hsum_eq : (∑ e ∈ Ek.attach,
            let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
              ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                       exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩
            ((if ω₂ eU = true then (1 : ℝ) else 0) - (if ω₁ eU = true then 1 else 0))) =
            ((Ek.attach.filter fun e =>
              let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
                ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                         exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩
              ω₂ eU = true ∧ ω₁ eU = false).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          dsimp only; cases h1e : ω₁ _ <;> cases h2e : ω₂ _ <;> simp
          exact absurd (hle _ h1e) (by rw [h2e]; decide)
        rw [hsum_eq, delDist_eq_zero_of_not h1, Nat.cast_zero, sub_zero]
        exact_mod_cast (hdel2.trans (hsub_eq.symm ▸ hcard_le))
    have hdiff_eq : G_U.fkExpect (wiredPartition (Box d U)) t_s q (fun ω => (delDist G_k ω : ℝ)) -
        G_U.fkExpect freePartition t_s q (fun ω => (delDist G_k ω : ℝ)) =
        ∑ p : Config _ × Config _, π p * ((delDist G_k p.2 : ℝ) - (delDist G_k p.1 : ℝ)) := by
      unfold fkExpect
      have h2 : ∑ ω₂, G_U.fkProb (wiredPartition (Box d U)) t_s q ω₂ * (delDist G_k ω₂ : ℝ) =
          ∑ p, π p * (delDist G_k p.2 : ℝ) := by
        rw [Fintype.sum_prod_type_right]
        exact Finset.sum_congr rfl fun ω₂ _ => by rw [← hπ_m2 ω₂, Finset.sum_mul]
      have h1 : ∑ ω₁, G_U.fkProb freePartition t_s q ω₁ * (delDist G_k ω₁ : ℝ) =
          ∑ p, π p * (delDist G_k p.1 : ℝ) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun ω₁ _ => by rw [← hπ_m1 ω₁, Finset.sum_mul]
      rw [h2, h1, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hdiff_eq]
    calc _ ≤ ∑ p, π p * ∑ e ∈ Ek.attach,
              let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
                ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                         exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩
              ((if p.2 eU = true then (1 : ℝ) else 0) - (if p.1 eU = true then 1 else 0)) :=
            Finset.sum_le_sum fun p _ => by
              by_cases hz : π p = 0
              · rw [hz, zero_mul, zero_mul]
              · exact mul_le_mul_of_nonneg_left (hlip p.1 p.2 (hπ_supp p.1 p.2 (lt_of_le_of_ne (hπ_nn p) (Ne.symm hz)))) (hπ_nn p)
      _ = ∑ e ∈ Ek.attach,
            let eU : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} :=
              ⟨e.1, by rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩; rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                       exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub_U k hk_pk h1', h2'⟩, hsub_U k hk_pk hd'⟩⟩
            (G_U.fkExpect (wiredPartition (Box d U)) t_s q (fun ω => if ω eU = true then 1 else 0) -
             G_U.fkExpect freePartition t_s q (fun ω => if ω eU = true then 1 else 0)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          unfold fkExpect; simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · rw [Fintype.sum_prod_type_right]; exact Finset.sum_congr rfl fun ω₂ _ => by rw [← hπ_m2 ω₂, Finset.sum_mul]
          · rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun ω₁ _ => by rw [← hπ_m1 ω₁, Finset.sum_mul]
      _ ≤ f / 2 := hk_disc
  -- 4. Compare `E^1_{B_U, t_s}[delDist G_k] ≥ E^1_{ctr k + B_{2U}, t_s}[delDist G_k] = E^1_{B_{2U}, t_s}[delDist G] ≥ f`!
  have htb0_global : isTestBall m (0 : Site d) (m / 10) :=
    ⟨by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]; exact_mod_cast (by omega : m ≤ (m / 10) * 20),
     by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]; exact_mod_cast (by omega : (m / 10) * 10 ≤ m),
     fun z hz => Box_subset_Box_lat (by omega : m / 10 ≤ (9 * m) / 10) (by rw [mem_translateRegion_iff] at hz; simpa using hz)⟩
  have hfalse_seed : ∀ {Λ : Finset (Site d)} (hsub_Λ : Box d m ⊆ Λ),
      ¬ seedEvent m κ θ hsub_Λ (fun _ => false) := by
    intro Λ hsub_Λ ⟨r, hr⟩
    have h0 := hr 0 (m / 10) htb0_global
    have h1 : (((translateRegion (0 : Site d) (Box d (m / 10))).filter fun x =>
        ∃ hx : x ∈ Box d m, (regionGraph (Box d m)).connRel freePartition
          (resRegionCfg hsub_Λ (fun _ => false)) r ⟨x, hx⟩).card : ℝ) ≤ 1 := by
      have hsub : ((translateRegion (0 : Site d) (Box d (m / 10))).filter fun x =>
          ∃ hx : x ∈ Box d m, (regionGraph (Box d m)).connRel freePartition
            (resRegionCfg hsub_Λ (fun _ => false)) r ⟨x, hx⟩) ⊆ {r.1} := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨_, hxn, hcr⟩
        refine Finset.mem_singleton.mpr ?_
        have hEq : ∀ a b, (regionGraph (Box d m)).connRel freePartition (fun _ => false) a b → a = b := by
          intro a b hr'; induction hr' with
          | rel _ _ hpq => rcases hpq with rfl | ⟨_, hc, _⟩; rfl; cases hc
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
        exact (congrArg Subtype.val (hEq r ⟨x, hxn⟩ hcr)).symm
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    have hcard_ge : ((m / 10 : ℕ) : ℝ) ^ d ≤ ((translateRegion (0 : Site d) (Box d (m / 10))).card : ℝ) := by
      rw [card_translateRegion, card_Box]; push_cast
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : m / 10 ≤ 2 * (m / 10) + 1)) d
    have h2 : (2 : ℝ) ≤ κ * θ * ((translateRegion (0 : Site d) (Box d (m / 10))).card : ℝ) :=
      hθ_m.trans (mul_le_mul_of_nonneg_left hcard_ge (mul_pos hκ_pos hθ_pos).le)
    have h0' : κ * θ * ((translateRegion (0 : Site d) (Box d (m / 10))).card : ℝ) ≤
        (((translateRegion (0 : Site d) (Box d (m / 10))).filter fun x =>
          ∃ hx : x ∈ Box d m, (regionGraph (Box d m)).connRel freePartition
            (resRegionCfg hsub_Λ (fun _ => false)) r ⟨x, hx⟩).card : ℝ) := by
      refine h0.trans_eq ?_; congr 2
    linarith [h0', h1, h2]
  have hctr_mem : ctr k ∈ translateRegion (ctr k) (Box d m) :=
    mem_translateRegion_iff.mpr (by rw [sub_self]; exact zero_mem_Box d m)
  have hU_in_2U : Box d U ⊆ translateRegion (ctr k) (Box d (2 * U)) := by
    intro w hw; rw [mem_translateRegion_iff, mem_Box_iff]; intro j
    have h1 := mem_Box_iff.mp hw j
    have h0 := mem_Box_iff.mp (hsub_U k hk_pk hctr_mem) j
    simp only [Pi.sub_apply]; constructor <;> omega
  have hGk_wired_ge : f ≤ G_U.fkExpect (wiredPartition (Box d U)) t_s q (fun ω => (delDist G_k ω : ℝ)) := by
    have hmono_t : (regionGraph (Box d (2 * U))).fkExpect (wiredPartition (Box d (2 * U))) t₀ q
          (fun ω => (delDist (seedEvent m κ θ (Box_subset_Box_lat (by omega))) ω : ℝ)) ≤
        (regionGraph (Box d (2 * U))).fkExpect (wiredPartition (Box d (2 * U))) t_s q
          (fun ω => (delDist (seedEvent m κ θ (Box_subset_Box_lat (by omega))) ω : ℝ)) := by
      exact (regionGraph (Box d (2 * U))).fk_mono le_rfl ht0_pos.le ht_s_mem.1 ht_s1.le hq
        (delDist_mono (seedEvent_inc (Box_subset_Box_lat (by omega))) (hfalse_seed _))
    have htr_eq : (regionGraph (Box d (2 * U))).fkExpect (wiredPartition (Box d (2 * U))) t_s q
          (fun ω => (delDist (seedEvent m κ θ (Box_subset_Box_lat (by omega))) ω : ℝ)) =
        (regionGraph (translateRegion (ctr k) (Box d (2 * U)))).fkExpect
          (wiredPartition (translateRegion (ctr k) (Box d (2 * U)))) t_s q
          (fun ω => (delDist (seedEventAt m κ θ (ctr k) ((hsub_U k hk_pk).trans hU_in_2U)) ω : ℝ)) := by
      let iso := regionTranslateIso (ctr k) (Box d (2 * U)) true
      have heq := iso.fkExpect_eq t_s q (fun ω => (delDist (seedEventAt m κ θ (ctr k) ((hsub_U k hk_pk).trans hU_in_2U)) ω : ℝ))
      simp only [iso, ↓reduceIte] at heq; rw [heq]; unfold fkExpect
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1; apply congrArg (Nat.cast (R := ℝ))
      -- `delDist` is preserved by the graph isomorphism `iso`.
      have hopen_iso : ∀ f : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (2 * U))},
          openCount (iso.pushCfg f) = openCount f := fun f =>
        Finset.card_bij (fun e _ => iso.edgeEquiv.symm e)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => iso.edgeEquiv.symm.injective h)
          (fun e he => ⟨iso.edgeEquiv e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            show f (iso.edgeEquiv.symm (iso.edgeEquiv e)) = true; rw [iso.edgeEquiv.symm_apply_apply]; exact (Finset.mem_filter.mp he).2⟩,
            iso.edgeEquiv.symm_apply_apply e⟩)
      have hiff_iso : ∀ f : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (2 * U))},
          seedEvent m κ θ (Box_subset_Box_lat (by omega)) f ↔
          seedEventAt m κ θ (ctr k) ((hsub_U k hk_pk).trans hU_in_2U) (iso.pushCfg f) := by
        intro f; let isoM := regionTranslateIso (ctr k) (Box d m) false
        have hpush_eq : isoM.pushCfg (resRegionCfg (Box_subset_Box_lat (by omega : m ≤ 2 * U)) f) =
            resRegionCfg ((hsub_U k hk_pk).trans hU_in_2U) (iso.pushCfg f) := by
          funext e; dsimp only [resRegionCfg, FinGraphIso.pushCfg]; congr 1
        have hcard_tr : ∀ (r : {x : Site d // x ∈ Box d m}) (c : Site d) (rad : ℕ),
            ((translateRegion c (Box d rad)).filter fun y =>
              ∃ hy : y ∈ Box d m, (regionGraph (Box d m)).connRel freePartition
                (resRegionCfg (Box_subset_Box_lat (by omega : m ≤ 2 * U)) f) r ⟨y, hy⟩).card =
            ((translateRegion (ctr k + c) (Box d rad)).filter fun y =>
              ∃ hy : y ∈ translateRegion (ctr k) (Box d m), (regionGraph (translateRegion (ctr k) (Box d m))).connRel freePartition
                (resRegionCfg ((hsub_U k hk_pk).trans hU_in_2U) (iso.pushCfg f)) (isoM.vertEquiv r) ⟨y, hy⟩).card := by
          intro r c rad
          refine Finset.card_bij (fun y _ => ctr k + y) ?_ ?_ ?_
          · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyb, hym, hcr⟩
            have hcF := (isoM.connRel_iff (resRegionCfg (Box_subset_Box_lat (by omega : m ≤ 2 * U)) f) r ⟨y, hym⟩).mp
            simp only [isoM, Bool.false_eq_true, ↓reduceIte] at hcF
            refine Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by rw [mem_translateRegion_iff] at hyb; simpa [add_sub_add_left_eq_sub] using hyb),
              mem_translateRegion_iff.mpr (by rw [add_sub_cancel_left]; exact hym),
              hpush_eq ▸ hcF hcr⟩
          · intro _ _ _ _ h; exact add_left_cancel h
          · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyb, hym, hcr⟩
            have hcF := (isoM.connRel_iff (resRegionCfg (Box_subset_Box_lat (by omega : m ≤ 2 * U)) f) r ⟨y - ctr k, mem_translateRegion_iff.mp hym⟩).mpr
            simp only [isoM, Bool.false_eq_true, ↓reduceIte] at hcF
            have hdst : isoM.vertEquiv ⟨y - ctr k, mem_translateRegion_iff.mp hym⟩ = ⟨y, hym⟩ :=
              Subtype.ext (by change ctr k + (y - ctr k) = y; abel)
            refine ⟨y - ctr k, Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by rw [mem_translateRegion_iff] at hyb; convert hyb using 1; abel),
              mem_translateRegion_iff.mp hym, hcF (by rw [hdst, hpush_eq]; exact hcr)⟩, by abel⟩
        constructor
        · rintro ⟨r, hr⟩
          refine ⟨isoM.vertEquiv r, fun c rad htb => ?_⟩
          have h0 := hr (c - ctr k) rad htb
          have hcard := hcard_tr r (c - ctr k) rad
          rw [show ctr k + (c - ctr k) = c by abel] at hcard
          have hce := card_translateRegion (c - ctr k) (Box d rad)
          have hce2 := card_translateRegion c (Box d rad)
          rw [hce] at h0; rw [← hce2] at h0
          exact h0.trans_eq (congrArg (Nat.cast (R := ℝ)) hcard)
        · rintro ⟨r, hr⟩
          refine ⟨isoM.vertEquiv.symm r, fun c rad htb => ?_⟩
          have h0 := hr (ctr k + c) rad (by rwa [add_sub_cancel_left])
          have hcard := hcard_tr (isoM.vertEquiv.symm r) c rad
          rw [isoM.vertEquiv.apply_symm_apply] at hcard
          have hce := card_translateRegion (ctr k + c) (Box d rad)
          have hce2 := card_translateRegion c (Box d rad)
          rw [hce] at h0; rw [← hce2] at h0
          exact h0.trans_eq (congrArg (Nat.cast (R := ℝ)) hcard.symm)
      apply le_antisymm
      · unfold delDist; refine le_csInf ⟨openCount (iso.pushCfg ω), ⟨(fun _ => false), (fun _ h => by cases h),
          fun hs => hfalse_seed _ ((hiff_iso (fun _ => false)).mpr hs), by unfold openCount; simp; exact Nat.sub_zero _⟩⟩ ?_
        rintro j ⟨ω', hω', hnot, hdiff⟩
        refine Nat.sInf_le ⟨iso.pullCfg ω', fun e he => by
          have := hω' (iso.edgeEquiv e) he
          change ω (iso.edgeEquiv.symm (iso.edgeEquiv e)) = true at this
          rwa [iso.edgeEquiv.symm_apply_apply] at this,
          fun hs => hnot (by
            have := (hiff_iso (iso.pullCfg ω')).mp hs
            rwa [iso.pushCfg_pullCfg] at this),
          by
            rw [← hdiff, hopen_iso ω, ← hopen_iso (iso.pullCfg ω'), iso.pushCfg_pullCfg]⟩
      · unfold delDist; refine le_csInf ⟨openCount ω, ⟨(fun _ => false), (fun _ h => by cases h),
          hfalse_seed _, by unfold openCount; simp⟩⟩ ?_
        rintro j ⟨ω', hω', hnot, hdiff⟩
        refine Nat.sInf_le ⟨iso.pushCfg ω', fun e he => hω' (iso.edgeEquiv.symm e) he,
          fun hs => hnot ((hiff_iso ω').mpr hs),
          by rw [← hdiff, hopen_iso ω, hopen_iso ω']⟩
    have hdom := region_le_wired_expect hU_in_2U (wiredPartition (translateRegion (ctr k) (Box d (2 * U))))
      (fun a b hab => by
        rcases hab with rfl | ⟨ha, hb⟩
        · exact Or.inl rfl
        · have hbd : ∀ z : Site d, z ∈ Box d U → z ∈ innerBoundary (translateRegion (ctr k) (Box d (2 * U))) → z ∈ innerBoundary (Box d U) := by
            intro z hz hzb
            rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hzb
            obtain ⟨_, j, hj | hj⟩ := hzb
            · have h0 := mem_Box_iff.mp (hsub_U k hk_pk hctr_mem) j
              have h1 := mem_Box_iff.mp hz j; simp only [Pi.sub_apply] at hj
              exact mem_innerBoundary_Box_iff.mpr ⟨hz, j, Or.inl (by omega)⟩
            · have h0 := mem_Box_iff.mp (hsub_U k hk_pk hctr_mem) j
              have h1 := mem_Box_iff.mp hz j; simp only [Pi.sub_apply] at hj
              exact mem_innerBoundary_Box_iff.mpr ⟨hz, j, Or.inr (by omega)⟩
          have hout : ∀ z : Site d, z ∈ innerBoundary (translateRegion (ctr k) (Box d (2 * U))) → z ∉ Box d U ∨ z ∈ innerBoundary (Box d U) :=
            fun z hz => if hm' : z ∈ Box d U then Or.inr (hbd z hm' hz) else Or.inl hm'
          rcases hout a.1 ha with h1 | h1 <;> rcases hout b.1 hb with h2 | h2
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      ht_s0 ht_s1 hq (fun ω => (delDist G_k ω : ℝ)) (delDist_mono (seedEventAt_inc _) hGk_false)
    refine (hwired_del.trans hmono_t).trans (htr_eq.trans_le (le_trans (le_of_eq ?_) hdom))
    unfold fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1; apply congrArg (Nat.cast (R := ℝ))
    -- `delDist` of `G_k` on `ctr k + B_{2U}` equals `delDist` of `G_k` restricted to `B_U`!
    apply le_antisymm
    · unfold delDist; refine le_csInf ⟨openCount (resRegionCfg hU_in_2U ω), ⟨(fun _ => false), (fun _ h => by cases h),
        hGk_false, by unfold openCount; simp; exact Nat.sub_zero _⟩⟩ ?_
      rintro j ⟨ω', hω', hnot, hdiff⟩
      let ω'' : Config {e : LatticeEdge d // e ∈ inducedEdges (translateRegion (ctr k) (Box d (2 * U)))} :=
        fun e => if he : e.1 ∈ inducedEdges (Box d U) then ω' ⟨e.1, he⟩ else ω e
      have hω''_le : ω'' ≤ ω := fun e he => by
        dsimp only [ω''] at he; split_ifs at he with h1
        · exact hω' ⟨e.1, h1⟩ he
        · exact he
      have hres_eq : resRegionCfg hU_in_2U ω'' = ω' := by
        funext e; dsimp only [resRegionCfg, ω'']; rw [dif_pos e.2]
      refine Nat.sInf_le ⟨ω'', hω''_le, fun hs => hnot (by rw [← hres_eq]; exact hs), ?_⟩
      rw [← hdiff]
      have hcnt : ∀ {α : Type} [Fintype α] (f : Config α) (g : Config α), g ≤ f →
          openCount f - openCount g =
          (Finset.univ.filter fun e => f e = true ∧ g e = false).card := by
        intro α _ f g hgf; unfold openCount
        have hsub : (Finset.univ.filter fun e => g e = true) ⊆ (Finset.univ.filter fun e => f e = true) :=
          fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgf e (Finset.mem_filter.mp he).2⟩
        rw [← Finset.card_sdiff_of_subset hsub]; congr 1; ext e
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      rw [hcnt ω ω'' hω''_le, hcnt _ _ hω']
      refine Finset.card_bij (fun e he => ⟨e.1, by
        have hf := (Finset.mem_filter.mp he).2.2
        by_contra hnotmem; dsimp only [ω''] at hf; rw [dif_neg hnotmem] at hf
        exact absurd (hf.symm.trans (Finset.mem_filter.mp he).2.1) (by decide)⟩) ?_ ?_ ?_
      · intro e he
        have hf := (Finset.mem_filter.mp he).2
        have hmem : e.1 ∈ inducedEdges (Box d U) := by
          by_contra hnotmem; have h2 := hf.2; dsimp only [ω''] at h2; rw [dif_neg hnotmem] at h2
          exact absurd (h2.symm.trans hf.1) (by decide)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1, by have h2 := hf.2; dsimp only [ω''] at h2; rwa [dif_pos hmem] at h2⟩
      · intro a _ b _ h; exact Subtype.ext (congrArg (fun z : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)} => z.1) h)
      · intro e he; have hf := (Finset.mem_filter.mp he).2
        exact ⟨⟨e.1, inducedEdges_mono hU_in_2U e.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1, by dsimp only [ω'']; rw [dif_pos e.2]; exact hf.2⟩, rfl⟩
    · unfold delDist; refine le_csInf ⟨openCount ω, ⟨(fun _ => false), (fun _ h => by cases h),
        hGk_false, by unfold openCount; simp⟩⟩ ?_
      rintro j ⟨ω', hω', hnot, hdiff⟩
      have hle_sInf : delDist G_k
            (fun (e : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)}) =>
              ω ⟨e.1, inducedEdges_mono hU_in_2U e.2⟩) ≤
          openCount (fun (e : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)}) =>
            ω ⟨e.1, inducedEdges_mono hU_in_2U e.2⟩) - openCount (resRegionCfg hU_in_2U ω') := by
        unfold delDist
        exact Nat.sInf_le ⟨resRegionCfg hU_in_2U ω', fun e he => hω' _ he, fun hs => hnot hs, rfl⟩
      refine hle_sInf.trans ?_
      rw [← hdiff]
      have hcnt : ∀ {α : Type} [Fintype α] (f : Config α) (g : Config α), g ≤ f →
          openCount f - openCount g =
          (Finset.univ.filter fun e => f e = true ∧ g e = false).card := by
        intro α _ f g hgf; unfold openCount
        have hsub : (Finset.univ.filter fun e => g e = true) ⊆ (Finset.univ.filter fun e => f e = true) :=
          fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgf e (Finset.mem_filter.mp he).2⟩
        rw [← Finset.card_sdiff_of_subset hsub]; congr 1; ext e
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      rw [hcnt (fun e => ω ⟨e.1, inducedEdges_mono hU_in_2U e.2⟩) (resRegionCfg hU_in_2U ω')
            (fun e he => hω' ⟨e.1, inducedEdges_mono hU_in_2U e.2⟩ he), hcnt ω ω' hω']
      let emb (e : {e : LatticeEdge d // e ∈ inducedEdges (Box d U)}) :
          {e : LatticeEdge d // e ∈ inducedEdges (translateRegion (ctr k) (Box d (2 * U)))} :=
        ⟨e.1, inducedEdges_mono hU_in_2U e.2⟩
      exact Finset.card_le_card_of_injOn emb
        (fun e he => by
          have hf := (Finset.mem_filter.mp he).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : {e : LatticeEdge d // e ∈ inducedEdges (translateRegion (ctr k) (Box d (2 * U)))} => z.1) h))
  -- 5. Enlarge free `(-ctr k) + B_U ⊆ B_{2U}` and integrate `fk_del_dist_integrated` from `t_s` to `P`!
  have hfree_del_2U : f / 2 ≤ (regionGraph (Box d (2 * U))).fkExpect freePartition t_s q
      (fun ω => (delDist (seedEvent m κ θ (Box_subset_Box_lat (by omega))) ω : ℝ)) := by
    have hfree_U : f / 2 ≤ G_U.fkExpect freePartition t_s q (fun ω => (delDist G_k ω : ℝ)) := by
      linarith [hGk_wired_ge, hGk_del_diff]
    let Λ_shift := translateRegion (-ctr k) (Box d U)
    have hsh_sub : Λ_shift ⊆ Box d (2 * U) := fun w hw => by
      have hw' := mem_translateRegion_iff.mp hw; rw [mem_Box_iff]; intro j
      have h1 := mem_Box_iff.mp hw' j
      have h0 := mem_Box_iff.mp (hsub_U k hk_pk hctr_mem) j
      simp only [Pi.sub_apply, Pi.neg_apply] at h1; constructor <;> omega
    have hsh_sub_m : Box d m ⊆ Λ_shift := by
      intro w hw; rw [mem_translateRegion_iff, mem_Box_iff]; intro j
      have hmem_k : ctr k + w ∈ translateRegion (ctr k) (Box d m) :=
        mem_translateRegion_iff.mpr (by rw [add_sub_cancel_left]; exact hw)
      have h1 := mem_Box_iff.mp (hsub_U k hk_pk hmem_k) j
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at h1 ⊢; constructor <;> omega
    have hG_false_sh : ¬ seedEvent m κ θ hsh_sub_m (fun _ => false) := hfalse_seed hsh_sub_m
    have hdom := region_free_le_region_expect hsh_sub freePartition ht_s0 ht_s1 hq
      (fun ω => (delDist (seedEvent m κ θ hsh_sub_m) ω : ℝ))
      (delDist_mono (seedEvent_inc hsh_sub_m) hG_false_sh)
    have hsh_eq : G_U.fkExpect freePartition t_s q (fun ω => (delDist G_k ω : ℝ)) =
        (regionGraph Λ_shift).fkExpect freePartition t_s q
          (fun ω => (delDist (seedEvent m κ θ hsh_sub_m) ω : ℝ)) := by
      let iso := regionTranslateIso (-ctr k) (Box d U) false
      have heq := iso.fkExpect_eq t_s q (fun ω => (delDist (seedEvent m κ θ hsh_sub_m) ω : ℝ))
      simp only [iso, Bool.false_eq_true, ↓reduceIte] at heq
      rw [heq]; unfold fkExpect
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1; apply congrArg (Nat.cast (R := ℝ))
      have hiff : ∀ ω' : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d U)},
          G_k ω' ↔ seedEvent m κ θ hsh_sub_m (iso.pushCfg ω') := by
        intro ω'; let isoM := regionTranslateIso (ctr k) (Box d m) false
        have hpush_eq : ∀ e : {e : LatticeEdge d // e ∈ inducedEdges (Box d m)},
            resRegionCfg hsh_sub_m (iso.pushCfg ω') e =
            resRegionCfg (hsub_U k hk_pk) ω' (isoM.edgeEquiv e) := by
          intro e; dsimp only [resRegionCfg, FinGraphIso.pushCfg]
          congr 1; apply Subtype.ext
          exact Prod.ext (by change e.1.1 - (-ctr k) = ctr k + e.1.1; abel) rfl
        have hcard_tr : ∀ (r : {x : Site d // x ∈ Box d m}) (c : Site d) (rad : ℕ),
            ((translateRegion c (Box d rad)).filter fun y =>
              ∃ hy : y ∈ Box d m, (regionGraph (Box d m)).connRel freePartition
                (resRegionCfg hsh_sub_m (iso.pushCfg ω')) r ⟨y, hy⟩).card =
            ((translateRegion (ctr k + c) (Box d rad)).filter fun y =>
              ∃ hy : y ∈ translateRegion (ctr k) (Box d m), (regionGraph (translateRegion (ctr k) (Box d m))).connRel freePartition
                (resRegionCfg (hsub_U k hk_pk) ω') (isoM.vertEquiv r) ⟨y, hy⟩).card := by
          intro r c rad
          have hpe : isoM.pushCfg (resRegionCfg hsh_sub_m (iso.pushCfg ω')) =
              resRegionCfg (hsub_U k hk_pk) ω' := funext fun e => by
            have := hpush_eq (isoM.edgeEquiv.symm e)
            dsimp only [FinGraphIso.pushCfg]; rwa [isoM.edgeEquiv.apply_symm_apply] at this
          refine Finset.card_bij (fun y _ => ctr k + y) ?_ ?_ ?_
          · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyb, hym, hcr⟩
            have hcF := (isoM.connRel_iff (resRegionCfg hsh_sub_m (iso.pushCfg ω')) r ⟨y, hym⟩).mp
            simp only [isoM, Bool.false_eq_true, ↓reduceIte] at hcF
            refine Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by rw [mem_translateRegion_iff] at hyb; simpa [add_sub_add_left_eq_sub] using hyb),
              mem_translateRegion_iff.mpr (by rw [add_sub_cancel_left]; exact hym),
              hpe ▸ hcF hcr⟩
          · intro _ _ _ _ h; exact add_left_cancel h
          · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyb, hym, hcr⟩
            have hcF := (isoM.connRel_iff (resRegionCfg hsh_sub_m (iso.pushCfg ω')) r ⟨y - ctr k, mem_translateRegion_iff.mp hym⟩).mpr
            simp only [isoM, Bool.false_eq_true, ↓reduceIte] at hcF
            have hdst : isoM.vertEquiv ⟨y - ctr k, mem_translateRegion_iff.mp hym⟩ = ⟨y, hym⟩ :=
              Subtype.ext (by change ctr k + (y - ctr k) = y; abel)
            refine ⟨y - ctr k, Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by rw [mem_translateRegion_iff] at hyb; convert hyb using 1; abel),
              mem_translateRegion_iff.mp hym, hcF (by rw [hdst, hpe]; exact hcr)⟩, by abel⟩
        constructor
        · rintro ⟨r, hr⟩
          refine ⟨isoM.vertEquiv.symm r, fun c rad htb => ?_⟩
          have h0 := hr (ctr k + c) rad (by rwa [add_sub_cancel_left])
          have hcard := hcard_tr (isoM.vertEquiv.symm r) c rad
          rw [isoM.vertEquiv.apply_symm_apply] at hcard
          have hce := card_translateRegion (ctr k + c) (Box d rad)
          have hce2 := card_translateRegion c (Box d rad)
          rw [hce] at h0; rw [← hce2] at h0
          exact h0.trans_eq (congrArg (Nat.cast (R := ℝ)) hcard.symm)
        · rintro ⟨r, hr⟩
          refine ⟨isoM.vertEquiv r, fun c rad htb => ?_⟩
          have h0 := hr (c - ctr k) rad htb
          have hcard := hcard_tr r (c - ctr k) rad
          rw [show ctr k + (c - ctr k) = c by abel] at hcard
          have hce := card_translateRegion (c - ctr k) (Box d rad)
          have hce2 := card_translateRegion c (Box d rad)
          rw [hce] at h0; rw [← hce2] at h0
          exact h0.trans_eq (congrArg (Nat.cast (R := ℝ)) hcard)
      have hopen_eq : ∀ ω' : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d U)},
          openCount (iso.pushCfg ω') = openCount ω' := fun ω' => by
        unfold openCount
        exact Finset.card_bij (fun e _ => iso.edgeEquiv.symm e)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => iso.edgeEquiv.symm.injective h)
          (fun e he => ⟨iso.edgeEquiv e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            show ω' (iso.edgeEquiv.symm (iso.edgeEquiv e)) = true
            rw [iso.edgeEquiv.symm_apply_apply]; exact (Finset.mem_filter.mp he).2⟩, iso.edgeEquiv.symm_apply_apply e⟩)
      apply le_antisymm
      · unfold delDist; refine le_csInf ⟨openCount (iso.pushCfg ω), ⟨(fun _ => false), (fun _ h => by cases h),
          hG_false_sh, by unfold openCount; simp; exact Nat.sub_zero _⟩⟩ ?_
        rintro j ⟨ω', hω', hnot, hdiff⟩
        refine Nat.sInf_le ⟨iso.pullCfg ω', fun e he => by
          have := hω' (iso.edgeEquiv e) he
          change ω (iso.edgeEquiv.symm (iso.edgeEquiv e)) = true at this
          rwa [iso.edgeEquiv.symm_apply_apply] at this,
          fun hs => hnot (by
            have := (hiff (iso.pullCfg ω')).mp hs
            rwa [iso.pushCfg_pullCfg] at this),
          by
            rw [← hdiff, hopen_eq ω, ← hopen_eq (iso.pullCfg ω'), iso.pushCfg_pullCfg]⟩
      · unfold delDist; refine le_csInf ⟨openCount ω, ⟨(fun _ => false), (fun _ h => by cases h),
          hGk_false, by unfold openCount; simp⟩⟩ ?_
        rintro j ⟨ω', hω', hnot, hdiff⟩
        refine Nat.sInf_le ⟨iso.pushCfg ω', fun e he => hω' (iso.edgeEquiv.symm e) he,
          fun hs => hnot ((hiff ω').mpr hs),
          by rw [← hdiff, hopen_eq ω, hopen_eq ω']⟩
    refine hfree_U.trans (hsh_eq.trans_le (hdom.trans_eq ?_))
    unfold fkExpect; refine Finset.sum_congr rfl fun ω _ => ?_
    congr 1; apply congrArg (Nat.cast (R := ℝ))
    symm
    apply le_antisymm
    · unfold delDist; refine le_csInf ⟨openCount (resRegionCfg hsh_sub ω), ⟨(fun _ => false), (fun _ h => by cases h),
        hG_false_sh, by unfold openCount; simp; exact Nat.sub_zero _⟩⟩ ?_
      rintro j ⟨ω', hω', hnot, hdiff⟩
      let ω'' : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (2 * U))} :=
        fun e => if he : e.1 ∈ inducedEdges Λ_shift then ω' ⟨e.1, he⟩ else ω e
      have hω''_le : ω'' ≤ ω := fun e he => by
        dsimp only [ω''] at he; by_cases h1 : e.1 ∈ inducedEdges Λ_shift
        · rw [dif_pos h1] at he; exact hω' ⟨e.1, h1⟩ he
        · rw [dif_neg h1] at he; exact he
      have hres_eq : resRegionCfg hsh_sub ω'' = ω' := funext fun e => by dsimp only [resRegionCfg, ω'']; rw [dif_pos e.2]
      refine Nat.sInf_le ⟨ω'', hω''_le, fun hs => hnot (by rw [← hres_eq]; exact hs), ?_⟩
      rw [← hdiff]
      have hcnt : ∀ {α : Type} [Fintype α] (f g : Config α), g ≤ f →
          openCount f - openCount g = (Finset.univ.filter fun e => f e = true ∧ g e = false).card := by
        intro α _ f g hgf; unfold openCount
        have hsub : (Finset.univ.filter fun e => g e = true) ⊆ (Finset.univ.filter fun e => f e = true) :=
          fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgf e (Finset.mem_filter.mp he).2⟩
        rw [← Finset.card_sdiff_of_subset hsub]; congr 1; ext e
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      rw [hcnt ω ω'' hω''_le, hcnt _ _ hω']
      refine Finset.card_bij (fun e he => ⟨e.1, by
        have h2 := (Finset.mem_filter.mp he).2.2; by_contra hn; dsimp only [ω''] at h2
        rw [dif_neg hn] at h2; exact absurd (h2.symm.trans (Finset.mem_filter.mp he).2.1) (by decide)⟩) ?_ ?_ ?_
      · intro e he; have hf := (Finset.mem_filter.mp he).2
        have hmem : e.1 ∈ inducedEdges Λ_shift := by
          by_contra hn; have h2 := hf.2; dsimp only [ω''] at h2; rw [dif_neg hn] at h2
          exact absurd (h2.symm.trans hf.1) (by decide)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1, by have h2 := hf.2; dsimp only [ω''] at h2; rwa [dif_pos hmem] at h2⟩
      · intro _ _ _ _ h; exact Subtype.ext (congrArg (fun z : {e : LatticeEdge d // e ∈ inducedEdges Λ_shift} => z.1) h)
      · intro e he; have hf := (Finset.mem_filter.mp he).2
        exact ⟨⟨e.1, inducedEdges_mono hsh_sub e.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1, by dsimp only [ω'']; rw [dif_pos e.2]; exact hf.2⟩, rfl⟩
    · unfold delDist; refine le_csInf ⟨openCount ω, ⟨(fun _ => false), (fun _ h => by cases h),
        hfalse_seed (Box_subset_Box_lat (by omega)), by unfold openCount; simp⟩⟩ ?_
      rintro j ⟨ω', hω', hnot, hdiff⟩
      have hle_sInf : delDist (seedEvent m κ θ hsh_sub_m)
            (fun (e : {e : LatticeEdge d // e ∈ inducedEdges Λ_shift}) =>
              ω ⟨e.1, inducedEdges_mono hsh_sub e.2⟩) ≤
          openCount (fun (e : {e : LatticeEdge d // e ∈ inducedEdges Λ_shift}) =>
            ω ⟨e.1, inducedEdges_mono hsh_sub e.2⟩) - openCount (resRegionCfg hsh_sub ω') := by
        unfold delDist
        exact Nat.sInf_le ⟨resRegionCfg hsh_sub ω', fun e he => hω' _ he, fun hs => hnot hs, rfl⟩
      refine hle_sInf.trans ?_
      rw [← hdiff]
      have hcnt : ∀ {α : Type} [Fintype α] (f g : Config α), g ≤ f →
          openCount f - openCount g = (Finset.univ.filter fun e => f e = true ∧ g e = false).card := by
        intro α _ f g hgf; unfold openCount
        have hsub : (Finset.univ.filter fun e => g e = true) ⊆ (Finset.univ.filter fun e => f e = true) :=
          fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgf e (Finset.mem_filter.mp he).2⟩
        rw [← Finset.card_sdiff_of_subset hsub]; congr 1; ext e
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      rw [hcnt (fun e => ω ⟨e.1, inducedEdges_mono hsh_sub e.2⟩) (resRegionCfg hsh_sub ω')
            (fun e he => hω' ⟨e.1, inducedEdges_mono hsh_sub e.2⟩ he), hcnt ω ω' hω']
      let emb (e : {e : LatticeEdge d // e ∈ inducedEdges Λ_shift}) :
          {e : LatticeEdge d // e ∈ inducedEdges (Box d (2 * U))} :=
        ⟨e.1, inducedEdges_mono hsh_sub e.2⟩
      exact Finset.card_le_card_of_injOn emb
        (fun e he => by
          have hf := (Finset.mem_filter.mp he).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : {e : LatticeEdge d // e ∈ inducedEdges (Box d (2 * U))} => z.1) h))
  have hG_false_2U : ¬ seedEvent m κ θ (Box_subset_Box_lat (by omega : m ≤ 2 * U)) (fun _ => false) :=
    hfalse_seed (Box_subset_Box_lat (by omega : m ≤ 2 * U))
  have hint := (regionGraph (Box d (2 * U))).fk_del_dist_integrated freePartition ht_s0
    (ht_s_mem.2.trans ht1P.le) hP1 hq (seedEvent m κ θ (Box_subset_Box_lat (by omega)))
    (seedEvent_inc _) hG_false_2U
  refine hint.trans (Real.exp_le_exp.mpr ?_)
  have : P - t₁ ≤ P - t_s := by linarith [ht_s_mem.2]
  nlinarith [hfree_del_2U, this, hf_pos]

/-! ### 2. Full hard direction `phat_c d q ≤ pc d q` from `exists_seed_scale` -/

/-- Elementary factorial lower bound: for any `x > 0` and `k : ℕ`,
`exp(-x) ≤ (k.factorial : ℝ) / x ^ k`. -/
private lemma exp_neg_le_factorial_div_pow {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) ≤ (k.factorial : ℝ) / x ^ k := by
  have h1 : x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx k)]
  have h2 := (div_le_iff₀ hfac_pos).mp h1
  linarith [mul_comm (Real.exp x) (k.factorial : ℝ)]

private noncomputable def gridDelta : ℝ := ((1 : ℝ) / (40 * 128)) ^ (169 : ℕ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2400000 in
set_option linter.constructorNameAsVariable false in
set_option linter.unusedVariables false in
/-- **§6 Main Theorem (conditional on `exists_seed_scale`)**:
if every compact interval `[p_lo, p_hi] ⊂ (p_c, p̂_c)` with `θ(p_hi) ≤ 1.04 θ(p_lo)`
contains a seed parameter `p_* ∈ [p_lo, p_hi)` where `φ^1_{B_{N_ext}, p_*, q}(G_n(0.9)) ≥ 1 - ε`
for arbitrarily large `n` uniformly in `N_ext ≥ 2n`, then `p̂_c(d, q) ≤ p_c(d, q)`. -/
theorem phat_c_le_pc_of_seed {d : ℕ} (hd : 3 ≤ d) {q : ℝ} (hq : 1 ≤ q)
    (hseed_ex : ∀ (p_lo p_hi : ℝ),
      pc d q < p_lo → p_lo < p_hi → p_hi < phat_c d q →
      0 < p_lo → p_hi < 1 →
      0 < theta d p_lo q → theta d p_hi q ≤ 1.04 * theta d p_lo q →
      ∃ p_star : ℝ, p_lo ≤ p_star ∧ p_star < p_hi ∧
        ∀ (ε : ℝ), 0 < ε → ∀ n_min : ℕ, ∃ n : ℕ, n_min ≤ n ∧
          ∀ N_ext : ℕ, (hNext : 2 * n ≤ N_ext) →
            1 - ε ≤ (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p_star q
              (seedEvent n (9 / 10) (theta d p_star q) (Box_subset_Box_lat (by omega)))) :
    phat_c d q ≤ pc d q := by
  classical
  by_contra hlt; push Not at hlt
  have hd_pos : 0 < d := by omega
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- 1. Pick a compact gap interval `[p_lo, p_hi] ⊂ (p_c, p̂_c)` and seed parameter `p_star`.
  obtain ⟨p_lo, p_hi, hpc_lo, hlo_hi, hhi_phat, hplo0, hphi1, hthlo_pos, hth_ratio⟩ :=
    exists_compact_gap_interval hd_pos hq hlt
  obtain ⟨p_star, hpstar_lo, hpstar_hi, hseed⟩ :=
    hseed_ex p_lo p_hi hpc_lo hlo_hi hhi_phat hplo0 hphi1 hthlo_pos hth_ratio
  let P : ℝ := (p_star + p_hi) / 2
  have hpstar_pos : 0 < p_star := lt_of_lt_of_le hplo0 hpstar_lo
  have hpstar_P : p_star < P := by dsimp only [P]; linarith
  have hP_hi : P < p_hi := by dsimp only [P]; linarith
  have hP0 : 0 < P := lt_trans hpstar_pos hpstar_P
  have hP1 : P < 1 := lt_trans hP_hi hphi1
  have hP_phat : P < phat_c d q := lt_trans hP_hi hhi_phat
  let θ : ℝ := theta d p_star q
  have hθ_pos : 0 < θ := lt_of_lt_of_le hthlo_pos (theta_mono_p d hplo0.le hpstar_lo (hP_hi.le.trans hphi1.le |> le_trans hpstar_P.le) hq)
  have hθP_le : theta d P q ≤ (104 / 100 : ℝ) * θ := by
    have h1 := theta_mono_p d hP0.le hP_hi.le hphi1.le hq
    have h2 := theta_mono_p d hplo0.le hpstar_lo (hpstar_P.le.trans hP1.le) hq
    linarith
  -- 2. Choose `R` so `wiredArmProb d R P q ≤ 1.05 * θ`, and verify `c_kl > 0`.
  have hR_ex : ∃ R : ℕ, wiredArmProb d R P q ≤ (105 / 100 : ℝ) * θ := by
    by_contra hall; push Not at hall
    have hlb : (105 / 100 : ℝ) * θ ≤ theta d P q := by
      unfold theta
      exact le_csInf ⟨wiredArmProb d 0 P q, 0, rfl⟩ fun _ ⟨R, hR⟩ => hR ▸ (hall R).le
    linarith [hθP_le, hθ_pos]
  obtain ⟨R, hR_arm⟩ := hR_ex
  let c_kl : ℝ := (11 / 10 : ℝ) * θ * Real.log ((11 / 10 : ℝ) / (105 / 100 : ℝ)) - (5 / 100 : ℝ) * θ
  have hckl_pos : 0 < c_kl := by
    have hlog_lt : Real.log ((105 / 100 : ℝ) / (11 / 10 : ℝ)) < (105 / 100 : ℝ) / (11 / 10 : ℝ) - 1 :=
      Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    have hlog_gt : (1 / 22 : ℝ) < Real.log ((11 / 10 : ℝ) / (105 / 100 : ℝ)) := by
      have hinv : Real.log ((11 / 10 : ℝ) / (105 / 100 : ℝ)) = -Real.log ((105 / 100 : ℝ) / (11 / 10 : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      linarith
    dsimp only [c_kl]
    have h1 : (11 / 10 : ℝ) * (1 / 22 : ℝ) = (5 / 100 : ℝ) := by norm_num
    have h2 : (5 / 100 : ℝ) * θ < (11 / 10 : ℝ) * θ * Real.log ((11 / 10 : ℝ) / (105 / 100 : ℝ)) := by
      have h3 := mul_lt_mul_of_pos_left hlog_gt (mul_pos (by norm_num : (0 : ℝ) < 11 / 10) hθ_pos)
      linarith
    linarith
  let s_res : ℕ := 2 * R + 3
  -- 3. Choose `δ > 0` for `good_square_slab_conn`.
  let δ : ℝ := gridDelta
  have hδ0 : 0 < δ := by dsimp only [δ, gridDelta]; positivity
  have hδ_small : 128 * δ ^ ((1 : ℝ) / 169) ≤ 1 / 40 := by
    have h1 : δ ^ ((1 : ℝ) / 169) = (1 : ℝ) / (40 * 128) := by
      dsimp only [δ, gridDelta]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [h1]; norm_num
  -- 4. Iteration parameters `c₀, c₁, t_i, t₁, s_i, κ_i`.
  let c₀ : ℝ := (1 : ℝ) / (2 * 75 * (d : ℝ) * 8 * (20 : ℝ) ^ d)
  let c₁ : ℝ := (1 : ℝ) / (2 * 75 * (d : ℝ) * 8 * (85 : ℝ) ^ d * (20 : ℝ) ^ d)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  let t₁ : ℝ := p_star + (P - p_star) / 2
  have ht1P : t₁ < P := by dsimp only [t₁]; linarith
  let t_seq (i : ℕ) : ℝ := p_star + (P - p_star) * ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (i + 2))
  have ht_gt_pstar : ∀ i, p_star < t_seq i := fun i => by
    have hle : (1 / 2 : ℝ) ^ (i + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (i + 2) = (1 / 2 : ℝ) ^ i * (1 / 4) := by rw [pow_add]; norm_num
        _ ≤ 1 * (1 / 4) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ = 1 / 4 := one_mul _
    dsimp only [t_seq]
    have : 0 < (P - p_star) * ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (i + 2)) :=
      mul_pos (sub_pos.mpr hpstar_P) (by linarith)
    linarith
  have ht_lt_t1 : ∀ i, t_seq i < t₁ := fun i => by
    have hpos : 0 < (1 / 2 : ℝ) ^ (i + 2) := by positivity
    dsimp only [t_seq, t₁]
    have : (P - p_star) * ((1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (i + 2)) < (P - p_star) / 2 := by
      have := mul_pos (sub_pos.mpr hpstar_P) hpos; linarith
    linarith
  have ht_step : ∀ i, t_seq (i + 1) - t_seq i = (P - p_star) / 8 * (1 / 2 : ℝ) ^ i := fun i => by
    dsimp only [t_seq]; rw [show i + 1 + 2 = i + 3 by omega, pow_succ, pow_add]; norm_num; ring
  let s_seq (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ (i + 6)
  have hs_pos : ∀ i, 0 < s_seq i := fun i => by dsimp only [s_seq]; positivity
  have hs_le : ∀ i, s_seq i ≤ 1 / 10 := fun i => by
    calc (1 / 2 : ℝ) ^ (i + 6) = (1 / 2 : ℝ) ^ i * (1 / 64) := by rw [pow_add]; norm_num
      _ ≤ 1 * (1 / 64) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      _ ≤ 1 / 10 := by norm_num
  let κ_seq : ℕ → ℝ := Nat.rec (9 / 10) (fun i acc => acc * (1 - s_seq i))
  have hκ_nonneg : ∀ i, 0 ≤ κ_seq i := fun i => by
    induction i with
    | zero => exact by show (0 : ℝ) ≤ 9 / 10; norm_num
    | succ i ih => exact mul_nonneg ih (by linarith [hs_le i])
  have hκ_hi : ∀ i, κ_seq i ≤ 1 := fun i => by
    induction i with
    | zero => exact by show (9 / 10 : ℝ) ≤ 1; norm_num
    | succ i ih => exact (mul_le_of_le_one_right (hκ_nonneg i) (by linarith [hs_pos i])).trans ih
  have hκ_lb_seq : ∀ i, (9 / 10 : ℝ) - (1 / 32 : ℝ) * (1 - (1 / 2 : ℝ) ^ i) ≤ κ_seq i := fun i => by
    induction i with
    | zero => exact by show (9 / 10 : ℝ) - (1 / 32 : ℝ) * (1 - (1 / 2 : ℝ) ^ 0) ≤ 9 / 10; norm_num
    | succ i ih =>
      have hs_eq : s_seq i = (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ i := by
        dsimp only [s_seq]; rw [pow_add]; norm_num; ring
      have h1 : κ_seq i - s_seq i ≤ κ_seq i * (1 - s_seq i) := by
        have := mul_le_mul_of_nonneg_right (hκ_hi i) (hs_pos i).le; linarith
      show (9 / 10 : ℝ) - (1 / 32 : ℝ) * (1 - (1 / 2 : ℝ) ^ (i + 1)) ≤ κ_seq i * (1 - s_seq i)
      rw [pow_succ]; linarith [ih, h1, hs_eq]
  have hκ_lo : ∀ i, (7 / 10 : ℝ) ≤ κ_seq i := fun i => by
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i := by positivity
    linarith [hκ_lb_seq i, hp]
  -- 5. Choose `Λ₀` large enough so the grid-error exponential beats `s_{i+1}^2 / lam_{i+1}`.
  let A_exp : ℝ := 2 * ((P - p_star) / 8) * c₁ * (1 / 4096 : ℝ)
  have hA_pos : 0 < A_exp := by dsimp only [A_exp]; positivity
  let C_rhs : ℝ := (c₀ / 2) * ((1 / 128 : ℝ) ^ (2 : ℕ) / 16)
  have hCrhs_pos : 0 < C_rhs := by dsimp only [C_rhs]; positivity
  let Λ₀ : ℕ := max (max 20 (16 * d * 64)) (Nat.ceil (4 / (A_exp ^ 2 * C_rhs)) + 1)
  have hΛ₀_20 : 20 ≤ Λ₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hΛ₀_ds : 16 * d * 64 ≤ Λ₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hΛ₀_exp : 4 / (A_exp ^ 2 * C_rhs) ≤ (Λ₀ : ℝ) := by
    have h1 := Nat.le_ceil (4 / (A_exp ^ 2 * C_rhs))
    have h2 : (Nat.ceil (4 / (A_exp ^ 2 * C_rhs)) : ℝ) ≤ (Λ₀ : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right _ _))
    exact h1.trans h2
  have hΛ₀_pos : (0 : ℝ) < (Λ₀ : ℝ) := by exact_mod_cast (show 0 < Λ₀ by omega)
  let lam_seq (i : ℕ) : ℕ := Λ₀ * 16 ^ i
  let f_seq (i : ℕ) : ℝ := c₁ * (s_seq i) ^ 2 * (lam_seq i : ℝ) ^ (d - 1)
  have hf_pos : ∀ i, 0 < f_seq i := fun i => by
    dsimp only [f_seq, lam_seq]; have := hs_pos i; positivity
  have hpow_2d : ∀ i : ℕ, (256 : ℝ) ^ i ≤ ((16 : ℝ) ^ i) ^ (d - 1) := fun i => by
    rw [← pow_mul, mul_comm i (d - 1), pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by
      calc (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (16 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)) i
  have hf_exp_lb : ∀ i : ℕ,
      A_exp * (Λ₀ : ℝ) ^ (d - 1) * (32 : ℝ) ^ i ≤ 2 * (t_seq (i + 1) - t_seq i) * f_seq i := fun i => by
    have hstep := ht_step i
    have hs2 : (s_seq i) ^ 2 = (1 / 4096 : ℝ) * (1 / 4 : ℝ) ^ i := by
      dsimp only [s_seq]; rw [← pow_mul, show (i + 6) * 2 = 2 * i + 12 by omega, pow_add, pow_mul]
      norm_num; ring
    have hlam_pow : (Λ₀ : ℝ) ^ (d - 1) * (256 : ℝ) ^ i ≤ (lam_seq i : ℝ) ^ (d - 1) := by
      dsimp only [lam_seq]; push_cast; rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hpow_2d i) (by positivity)
    have h32 : (1 / 2 : ℝ) ^ i * (1 / 4 : ℝ) ^ i * (256 : ℝ) ^ i = (32 : ℝ) ^ i := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc A_exp * (Λ₀ : ℝ) ^ (d - 1) * (32 : ℝ) ^ i
        = 2 * ((P - p_star) / 8) * c₁ * (1 / 4096 : ℝ) * (Λ₀ : ℝ) ^ (d - 1) *
            ((1 / 2 : ℝ) ^ i * (1 / 4 : ℝ) ^ i * (256 : ℝ) ^ i) := by rw [h32]
      _ = 2 * ((P - p_star) / 8 * (1 / 2 : ℝ) ^ i) *
            (c₁ * ((1 / 4096 : ℝ) * (1 / 4 : ℝ) ^ i) * ((Λ₀ : ℝ) ^ (d - 1) * (256 : ℝ) ^ i)) := by ring
      _ ≤ 2 * (t_seq (i + 1) - t_seq i) * f_seq i := by
          dsimp only [f_seq]; rw [hstep, hs2]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hlam_pow (by positivity)
  have hexp_grid_bd : ∀ i : ℕ,
      Real.exp (-2 * (t_seq (i + 1) - t_seq i) * f_seq i) ≤
      (c₀ / 2) * (s_seq (i + 1)) ^ 2 / (lam_seq (i + 1) : ℝ) := fun i => by
    let X : ℝ := A_exp * (Λ₀ : ℝ) ^ (d - 1) * (32 : ℝ) ^ i
    have hX_pos : 0 < X := by dsimp only [X]; positivity
    have hle1 : Real.exp (-2 * (t_seq (i + 1) - t_seq i) * f_seq i) ≤ Real.exp (-X) :=
      Real.exp_le_exp.mpr (by linarith [hf_exp_lb i])
    have hle2 : Real.exp (-X) ≤ 2 / X ^ 2 := by
      have := exp_neg_le_factorial_div_pow hX_pos 2; simpa [Nat.factorial] using this
    have hrhs_eq : (c₀ / 2) * (s_seq (i + 1)) ^ 2 / (lam_seq (i + 1) : ℝ) =
        C_rhs / ((Λ₀ : ℝ) * (64 : ℝ) ^ i) := by
      dsimp only [s_seq, lam_seq, C_rhs]; push_cast
      rw [show i + 1 + 6 = i + 7 by omega, pow_add, mul_pow,
          show ((1 / 2 : ℝ) ^ i) ^ 2 = (1 / 4 : ℝ) ^ i by
            rw [← pow_mul, mul_comm i 2, pow_mul]; norm_num,
          pow_succ, show (1 / 2 : ℝ) ^ (7 : ℕ) = 1 / 128 by norm_num,
          show (64 : ℝ) ^ i = (4 : ℝ) ^ i * (16 : ℝ) ^ i by rw [← mul_pow]; norm_num,
          one_div_pow]
      simp only [div_eq_mul_inv, mul_inv, one_div, inv_pow, mul_pow, inv_inv]
      ring
    rw [hrhs_eq]
    have hdom : 2 * ((Λ₀ : ℝ) * (64 : ℝ) ^ i) ≤ C_rhs * X ^ 2 := by
      dsimp only [X]
      have hΛ_pow : (Λ₀ : ℝ) ^ (2 : ℕ) ≤ ((Λ₀ : ℝ) ^ (d - 1)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ hΛ₀_pos.le (by
          calc (Λ₀ : ℝ) = (Λ₀ : ℝ) ^ (1 : ℕ) := (pow_one _).symm
            _ ≤ (Λ₀ : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Λ₀ by omega)) (by omega)) 2
      have h64_1024 : (64 : ℝ) ^ i ≤ ((32 : ℝ) ^ i) ^ (2 : ℕ) := by
        rw [← pow_mul, mul_comm i 2, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
      have h2_le_Λ : 2 ≤ C_rhs * A_exp ^ 2 * (Λ₀ : ℝ) := by
        have hpos' : 0 < A_exp ^ 2 * C_rhs := by positivity
        have := (div_le_iff₀ hpos').mp hΛ₀_exp
        linarith
      calc 2 * ((Λ₀ : ℝ) * (64 : ℝ) ^ i)
          ≤ (C_rhs * A_exp ^ 2 * (Λ₀ : ℝ)) * ((Λ₀ : ℝ) * (64 : ℝ) ^ i) :=
            mul_le_mul_of_nonneg_right h2_le_Λ (by positivity)
        _ = C_rhs * A_exp ^ 2 * (Λ₀ : ℝ) ^ (2 : ℕ) * (64 : ℝ) ^ i := by ring
        _ ≤ C_rhs * A_exp ^ 2 * ((Λ₀ : ℝ) ^ (d - 1)) ^ (2 : ℕ) * ((32 : ℝ) ^ i) ^ (2 : ℕ) := by
            refine mul_le_mul ?_ h64_1024 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hΛ_pow (by positivity)
        _ = C_rhs * (A_exp * (Λ₀ : ℝ) ^ (d - 1) * (32 : ℝ) ^ i) ^ 2 := by ring
    exact hle1.trans (hle2.trans ((div_le_div_iff₀ (pow_pos hX_pos 2) (by positivity)).mpr (by linarith [hdom])))
  -- 6. Choose `n₀` from `hseed` large enough for all `capErr` bounds.
  let capErr (n : ℕ) : ℝ :=
    ((Box d n).card : ℝ) * ((n + 1 : ℕ) : ℝ) * ((s_res : ℝ) ^ d) *
    Real.exp (-((max (n / (20 * s_res)) 2 - 2 : ℕ) : ℝ) ^ d * c_kl)
  let c_cap : ℝ := c_kl / ((40 * s_res : ℕ) : ℝ) ^ d
  have hccap_pos : 0 < c_cap := by dsimp only [c_cap]; positivity
  let C_cap0 : ℝ := (3 : ℝ) ^ d * 2 * ((s_res : ℝ) ^ d) * ((Nat.factorial 3 : ℕ) : ℝ) / c_cap ^ 3
  have hCcap0_pos : 0 < C_cap0 := by dsimp only [C_cap0]; positivity
  have hcap_poly : ∀ n : ℕ, 160 * s_res ≤ n →
      capErr n ≤ C_cap0 / (n : ℝ) ^ (2 * d - 1) := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hbox_le : ((Box d n).card : ℝ) ≤ (3 : ℝ) ^ d * (n : ℝ) ^ d := by
      rw [card_Box]; push_cast; rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        linarith) d
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      push_cast; linarith
    have hmin_ge : (n : ℝ) / ((40 * s_res : ℕ) : ℝ) ≤ ((max (n / (20 * s_res)) 2 - 2 : ℕ) : ℝ) := by
      have hdiv := Nat.div_add_mod n (20 * s_res)
      have hmod := Nat.mod_lt n (show 0 < 20 * s_res by dsimp only [s_res]; omega)
      have hnat : n ≤ 40 * s_res * (max (n / (20 * s_res)) 2 - 2) := by
        have hq4 : 8 ≤ n / (20 * s_res) := by
          exact (Nat.le_div_iff_mul_le (show 0 < 20 * s_res by dsimp only [s_res]; omega)).mpr (by omega)
        have hm_eq : max (n / (20 * s_res)) 2 = n / (20 * s_res) := max_eq_left (by omega)
        rw [hm_eq]
        have hstep1 : n ≤ 20 * s_res * (n / (20 * s_res) + 1) := by
          rw [mul_add, mul_one]; omega
        have hstep2 : n / (20 * s_res) + 1 ≤ 2 * (n / (20 * s_res) - 2) := by omega
        calc n ≤ 20 * s_res * (n / (20 * s_res) + 1) := hstep1
          _ ≤ 20 * s_res * (2 * (n / (20 * s_res) - 2)) := Nat.mul_le_mul_left _ hstep2
          _ = 40 * s_res * (n / (20 * s_res) - 2) := by ring
      exact (div_le_iff₀ (by dsimp only [s_res]; positivity)).mpr
        (by exact_mod_cast (hnat.trans_eq (Nat.mul_comm _ _)))
    have hexp_ge : c_cap * (n : ℝ) ^ d ≤ ((max (n / (20 * s_res)) 2 - 2 : ℕ) : ℝ) ^ d * c_kl := by
      have hp := pow_le_pow_left₀ (by positivity) hmin_ge d
      rw [div_pow] at hp
      dsimp only [c_cap]
      calc c_kl / ((40 * s_res : ℕ) : ℝ) ^ d * (n : ℝ) ^ d
          = ((n : ℝ) ^ d / ((40 * s_res : ℕ) : ℝ) ^ d) * c_kl := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hp hckl_pos.le
    have hexp_le := (Real.exp_le_exp.mpr
        (show -((max (n / (20 * s_res)) 2 - 2 : ℕ) : ℝ) ^ d * c_kl ≤ -(c_cap * (n : ℝ) ^ d) by
          rw [neg_mul]; exact neg_le_neg hexp_ge)).trans
      (exp_neg_le_factorial_div_pow (show 0 < c_cap * (n : ℝ) ^ d by positivity) 3)
    have hpow_eq : (c_cap * (n : ℝ) ^ d) ^ 3 = c_cap ^ 3 * (n : ℝ) ^ (3 * d) := by
      rw [mul_pow, ← pow_mul, mul_comm d 3]
    rw [hpow_eq] at hexp_le
    calc capErr n
        ≤ ((3 : ℝ) ^ d * (n : ℝ) ^ d) * (2 * (n : ℝ)) * (s_res : ℝ) ^ d *
            (((Nat.factorial 3 : ℕ) : ℝ) / (c_cap ^ 3 * (n : ℝ) ^ (3 * d))) := by
          dsimp only [capErr]
          exact mul_le_mul (mul_le_mul (mul_le_mul hbox_le hn1_le (by positivity) (by positivity))
            le_rfl (by positivity) (by positivity)) hexp_le (by positivity) (by positivity)
      _ = C_cap0 * ((n : ℝ) ^ (d + 1) / (n : ℝ) ^ (3 * d)) := by
          dsimp only [C_cap0]; rw [pow_succ]; ring
      _ = C_cap0 / (n : ℝ) ^ (2 * d - 1) := by
          have hsub : (n : ℝ) ^ (3 * d) = (n : ℝ) ^ (d + 1) * (n : ℝ) ^ (2 * d - 1) :=
            (congrArg ((n : ℝ) ^ ·) (by omega : 3 * d = (d + 1) + (2 * d - 1))).trans (pow_add _ _ _)
          rw [hsub]; field_simp [hn_pos.ne']
  let n_min : ℕ := max (max (max 1000 (40 * R + 40)) (max (16 * d * 64) (160 * s_res)))
    (max (20 * Nat.ceil ((2 / θ) ^ ((1 : ℝ) / d)) + 40)
      (max (Nat.ceil (C_cap0 * (Λ₀ : ℝ) / C_rhs) + 1) (Nat.ceil (C_cap0 * 16 / C_rhs) + 1)))
  let ε₀ : ℝ := (c₀ / 2) * (s_seq 0) ^ 2 / (lam_seq 0 : ℝ)
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀, lam_seq]; have := hs_pos 0; positivity
  obtain ⟨n₀, hn₀_ge, hseed_n₀⟩ := hseed ε₀ hε₀_pos n_min
  let n_seq : ℕ → ℕ := Nat.rec n₀ (fun i acc => lam_seq i * acc)
  have hn_ge_n₀ : ∀ i, n₀ ≤ n_seq i := fun i => by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      dsimp only [n_seq, lam_seq]
      exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (pow_pos (by norm_num : 0 < 16) i)))
  have hn_ge_20 : ∀ i, n₀ * 20 ^ i ≤ n_seq i := fun i => by
    induction i with
    | zero => dsimp only [n_seq]; simp
    | succ i ih =>
      have hlam_20 : 20 ≤ lam_seq i :=
        hΛ₀_20.trans (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num : 0 < 16) i))
      show n₀ * 20 ^ (i + 1) ≤ lam_seq i * n_seq i
      rw [pow_succ]
      calc n₀ * (20 ^ i * 20) = 20 * (n₀ * 20 ^ i) := by ring
        _ ≤ lam_seq i * n_seq i := Nat.mul_le_mul hlam_20 ih
  have hn_s : ∀ i, 16 * (d : ℝ) / s_seq i ≤ @Nat.cast ℝ _ (n_seq i) := fun i => by
    have h1 : 16 * d * 64 ≤ n₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hn₀_ge)
    have hs_inv : 16 * (d : ℝ) / s_seq i = ((16 * d * 64 : ℕ) : ℝ) * (2 : ℝ) ^ i := by
      dsimp only [s_seq]; rw [pow_add]; push_cast
      have : ((1 / 2 : ℝ) ^ i)⁻¹ = (2 : ℝ) ^ i := by rw [← inv_pow]; norm_num
      rw [div_eq_mul_inv, mul_inv, this]; norm_num; ring
    rw [hs_inv]
    calc ((16 * d * 64 : ℕ) : ℝ) * (2 : ℝ) ^ i
        ≤ (n₀ : ℝ) * (20 : ℝ) ^ i := mul_le_mul (by exact_mod_cast h1)
            (pow_le_pow_left₀ (by norm_num) (by norm_num) i) (by positivity) (by positivity)
      _ ≤ (n_seq i : ℝ) := by exact_mod_cast hn_ge_20 i
  have hlam_s : ∀ i, 16 * (d : ℝ) / s_seq i ≤ (lam_seq i : ℝ) := fun i => by
    have hs_inv : 16 * (d : ℝ) / s_seq i = ((16 * d * 64 : ℕ) : ℝ) * (2 : ℝ) ^ i := by
      dsimp only [s_seq]; rw [pow_add]; push_cast
      have : ((1 / 2 : ℝ) ^ i)⁻¹ = (2 : ℝ) ^ i := by rw [← inv_pow]; norm_num
      rw [div_eq_mul_inv, mul_inv, this]; norm_num; ring
    rw [hs_inv]; dsimp only [lam_seq]; push_cast
    exact mul_le_mul (by exact_mod_cast hΛ₀_ds) (pow_le_pow_left₀ (by norm_num) (by norm_num) i)
      (by positivity) (by positivity)
  have hθ_n : ∀ i, (2 : ℝ) ≤ θ * ((n_seq i / 20 : ℕ) : ℝ) ^ d := fun i => by
    have h1 : 20 * Nat.ceil ((2 / θ) ^ ((1 : ℝ) / d)) + 40 ≤ n₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hn₀_ge)
    have hdiv : Nat.ceil ((2 / θ) ^ ((1 : ℝ) / d)) ≤ n_seq i / 20 := by
      have := hn_ge_n₀ i
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
    have hr : (2 / θ) ^ ((1 : ℝ) / d) ≤ ((n_seq i / 20 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hdiv)
    have hpow := Real.rpow_le_rpow (by positivity) hr (by positivity : (0 : ℝ) ≤ d)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : (d : ℝ) ≠ 0),
      Real.rpow_one, Real.rpow_natCast] at hpow
    rw [mul_comm]; exact (div_le_iff₀ hθ_pos).mp hpow
  have hcap_iter : ∀ i : ℕ, capErr (n_seq i) ≤ (c₀ / 2) * (s_seq i) ^ 2 / (lam_seq i : ℝ) := fun i => by
    have h160 : 160 * s_res ≤ n_seq i :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hn₀_ge)).trans (hn_ge_n₀ i)
    have hcp := hcap_poly (n_seq i) h160
    have hrhs_eq : (c₀ / 2) * (s_seq i) ^ 2 / (lam_seq i : ℝ) =
        64 * C_rhs / ((Λ₀ : ℝ) * (64 : ℝ) ^ i) := by
      dsimp only [s_seq, lam_seq, C_rhs]; push_cast
      rw [pow_add, mul_pow,
          show ((1 / 2 : ℝ) ^ i) ^ 2 = (1 / 4 : ℝ) ^ i by
            rw [← pow_mul, mul_comm i 2, pow_mul]; norm_num,
          show (1 / 2 : ℝ) ^ (6 : ℕ) = 1 / 64 by norm_num,
          show (1 / 128 : ℝ) ^ (2 : ℕ) = 1 / 16384 by norm_num,
          show (64 : ℝ) ^ i = (4 : ℝ) ^ i * (16 : ℝ) ^ i by rw [← mul_pow]; norm_num,
          one_div_pow]
      simp only [div_eq_mul_inv, mul_inv, one_div, inv_pow, mul_pow, inv_inv]
      ring
    have hCcap_le : C_cap0 * (Λ₀ : ℝ) / C_rhs ≤ (n₀ : ℝ) := by
      have h1 := Nat.le_ceil (C_cap0 * (Λ₀ : ℝ) / C_rhs)
      have h2 : (Nat.ceil (C_cap0 * (Λ₀ : ℝ) / C_rhs) : ℝ) ≤ (n₀ : ℝ) := by
        exact_mod_cast (le_trans (Nat.le_succ _)
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn₀_ge))))
      exact h1.trans h2
    have hn_pow_ge : (n₀ : ℝ) * (64 : ℝ) ^ i ≤ (n_seq i : ℝ) ^ (2 * d - 1) := by
      have h1 : (n₀ : ℝ) * (20 : ℝ) ^ i ≤ (n_seq i : ℝ) := by exact_mod_cast hn_ge_20 i
      have h2 := pow_le_pow_left₀ (by positivity) h1 (2 * d - 1)
      rw [mul_pow] at h2
      have h64_le : (64 : ℝ) ^ i ≤ ((20 : ℝ) ^ i) ^ (2 * d - 1) := by
        rw [← pow_mul, mul_comm i (2 * d - 1), pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by
          calc (64 : ℝ) ≤ (20 : ℝ) ^ (5 : ℕ) := by norm_num
            _ ≤ (20 : ℝ) ^ (2 * d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)) i
      have hn0_1 : (1 : ℝ) ≤ (n₀ : ℝ) := by
        exact_mod_cast (show 1 ≤ n₀ by have := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hn₀_ge); omega)
      have hn0_pow : (n₀ : ℝ) ≤ (n₀ : ℝ) ^ (2 * d - 1) := by
        calc (n₀ : ℝ) = (n₀ : ℝ) ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ (n₀ : ℝ) ^ (2 * d - 1) := pow_le_pow_right₀ hn0_1 (by omega)
      exact (mul_le_mul hn0_pow h64_le (by positivity) (by positivity)).trans h2
    have hdom : C_cap0 * ((Λ₀ : ℝ) * (64 : ℝ) ^ i) ≤ (64 * C_rhs) * (n_seq i : ℝ) ^ (2 * d - 1) := by
      have h0 : C_cap0 * (Λ₀ : ℝ) ≤ C_rhs * (n₀ : ℝ) := by
        have := (div_le_iff₀ hCrhs_pos).mp hCcap_le; linarith
      calc C_cap0 * ((Λ₀ : ℝ) * (64 : ℝ) ^ i)
          = (C_cap0 * (Λ₀ : ℝ)) * (64 : ℝ) ^ i := by ring
        _ ≤ (C_rhs * (n₀ : ℝ)) * (64 : ℝ) ^ i := mul_le_mul_of_nonneg_right h0 (by positivity)
        _ = C_rhs * ((n₀ : ℝ) * (64 : ℝ) ^ i) := by ring
        _ ≤ C_rhs * (n_seq i : ℝ) ^ (2 * d - 1) := mul_le_mul_of_nonneg_left hn_pow_ge hCrhs_pos.le
        _ ≤ (64 * C_rhs) * (n_seq i : ℝ) ^ (2 * d - 1) := by linarith [mul_nonneg hCrhs_pos.le (pow_nonneg (Nat.cast_nonneg (n_seq i)) (2 * d - 1))]
    rw [hrhs_eq]
    refine hcp.trans ((div_le_div_iff₀ ?_ (by positivity)).mpr hdom)
    have hn_pos : (0 : ℝ) < (n_seq i : ℝ) := by
      exact_mod_cast (show 0 < n_seq i by have := hn_ge_n₀ i; have := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hn₀_ge); omega)
    exact pow_pos hn_pos _
  -- 7. Inductive bound on `¬ G_{n_i}(κ_i)` uniformly in `N_ext ≥ 2 * n_i`.
  have hbad_iter : ∀ i : ℕ, ∀ N_ext : ℕ, (hN : 2 * n_seq i ≤ N_ext) →
      (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) (t_seq i) q
        (fun ω => ¬ seedEvent (n_seq i) (κ_seq i) θ (Box_subset_Box_lat (by omega)) ω) ≤
      (c₀ / 2) * (s_seq i) ^ 2 / (lam_seq i : ℝ) := by
    intro i; induction i with
    | zero =>
      intro N_ext hN
      change 2 * n₀ ≤ N_ext at hN
      have h1 := hseed_n₀ N_ext hN
      have hmono : (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p_star q
            (seedEvent n₀ (9 / 10) θ (Box_subset_Box_lat (by omega))) ≤
          (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) (t_seq 0) q
            (seedEvent n₀ (9 / 10) θ (Box_subset_Box_lat (by omega))) :=
        (regionGraph (Box d N_ext)).fkEventProb_mono_param le_rfl hpstar_pos.le (ht_gt_pstar 0).le
          (lt_trans (ht_lt_t1 0) (lt_trans ht1P hP1)).le hq
          (fun ω₁ ω₂ hle hs => seedEvent_inc _ ω₁ ω₂ hle hs)
      have hcompl : (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) (t_seq 0) q
            (fun ω => ¬ seedEvent n₀ (9 / 10) θ (Box_subset_Box_lat (by omega)) ω) =
          1 - (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) (t_seq 0) q
            (seedEvent n₀ (9 / 10) θ (Box_subset_Box_lat (by omega))) := by
        have hsum := (regionGraph (Box d N_ext)).sum_fkProb_eq_one (wiredPartition (Box d N_ext))
          (lt_trans hpstar_pos (ht_gt_pstar 0)).le (lt_trans (ht_lt_t1 0) (lt_trans ht1P hP1)).le hq0
        unfold fkEventProb
        have hpt_eq : ∀ ω, (@ite ℝ (¬ seedEvent n₀ (9 / 10) θ (Box_subset_Box_lat (by omega)) ω) (Classical.propDecidable _)
              ((regionGraph (Box d N_ext)).fkProb (wiredPartition (Box d N_ext)) (t_seq 0) q ω) 0) =
            (regionGraph (Box d N_ext)).fkProb (wiredPartition (Box d N_ext)) (t_seq 0) q ω -
            (@ite ℝ (seedEvent n₀ (9 / 10) θ (Box_subset_Box_lat (by omega)) ω) (Classical.propDecidable _)
              ((regionGraph (Box d N_ext)).fkProb (wiredPartition (Box d N_ext)) (t_seq 0) q ω) 0) := fun ω => by
          by_cases hs : seedEvent n₀ (9 / 10) θ (Box_subset_Box_lat (by omega)) ω
          · rw [ite_eq_right (fun hn => hn hs), ite_eq_left hs, sub_self]
          · rw [ite_eq_left hs, ite_eq_right hs, sub_zero]
        have hsum_eq : ∑ ω, (@ite ℝ (¬ seedEvent n₀ (9 / 10) θ (Box_subset_Box_lat (by omega)) ω) (Classical.propDecidable _)
              ((regionGraph (Box d N_ext)).fkProb (wiredPartition (Box d N_ext)) (t_seq 0) q ω) 0) =
            ∑ ω, ((regionGraph (Box d N_ext)).fkProb (wiredPartition (Box d N_ext)) (t_seq 0) q ω -
              (@ite ℝ (seedEvent n₀ (9 / 10) θ (Box_subset_Box_lat (by omega)) ω) (Classical.propDecidable _)
                ((regionGraph (Box d N_ext)).fkProb (wiredPartition (Box d N_ext)) (t_seq 0) q ω) 0)) :=
          Finset.sum_congr rfl fun ω _ => hpt_eq ω
        rw [Finset.sum_sub_distrib, hsum] at hsum_eq
        exact hsum_eq
      show (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) (t_seq 0) q
          (fun ω => ¬ seedEvent n₀ (9 / 10) θ (Box_subset_Box_lat (by omega)) ω) ≤
        (c₀ / 2) * (s_seq 0) ^ 2 / (lam_seq 0 : ℝ)
      rw [hcompl]
      have hε_eq : ε₀ = (c₀ / 2) * (s_seq 0) ^ 2 / (lam_seq 0 : ℝ) := rfl
      linarith [h1, hmono, hε_eq]
    | succ i ih =>
      intro N_ext hN
      have hlam1 : 1 ≤ lam_seq i := by
        dsimp only [lam_seq]
        exact Nat.mul_pos (by omega) (pow_pos (by norm_num : 0 < 16) i)
      have hni_le_m : n_seq i ≤ n_seq (i + 1) :=
        Nat.le_mul_of_pos_left _ hlam1
      have hni_le_N : 2 * n_seq i ≤ N_ext :=
        le_trans (Nat.mul_le_mul_left 2 hni_le_m) hN
      have hcap_i := hcap_iter i
      have hbad_i :
          (regionGraph (Box d (2 * N_ext))).fkEventProb (wiredPartition (Box d (2 * N_ext))) (t_seq i) q
            (fun ω => ¬ seedEvent (n_seq i) (κ_seq i) θ (Box_subset_Box_lat (by omega)) ω) +
          ((Box d (n_seq i)).card : ℝ) * ((n_seq i + 1 : ℕ) : ℝ) * ((2 * R + 3 : ℕ) : ℝ) ^ d *
            Real.exp (-((max (n_seq i / (20 * (2 * R + 3))) 2 - 2 : ℕ) : ℝ) ^ d *
              ((11 / 10 : ℝ) * θ * Real.log ((11 / 10 : ℝ) / (105 / 100 : ℝ)) - (5 / 100 : ℝ) * θ)) ≤
          ((1 : ℝ) / (2 * 75 * (d : ℝ) * 8 * (20 : ℝ) ^ d)) * (s_seq i) ^ 2 / (lam_seq i : ℝ) := by
        have h1 := ih (2 * N_ext) (le_trans hni_le_N (by omega))
        have hsum_half : (c₀ / 2) * (s_seq i) ^ 2 / (lam_seq i : ℝ) +
            (c₀ / 2) * (s_seq i) ^ 2 / (lam_seq i : ℝ) = c₀ * (s_seq i) ^ 2 / (lam_seq i : ℝ) := by ring
        calc _ ≤ (c₀ / 2) * (s_seq i) ^ 2 / (lam_seq i : ℝ) + (c₀ / 2) * (s_seq i) ^ 2 / (lam_seq i : ℝ) :=
              add_le_add h1 hcap_i
          _ = c₀ * (s_seq i) ^ 2 / (lam_seq i : ℝ) := hsum_half
      have hdel := @lemma_grid_finite d (n_seq i) R (lam_seq i) N_ext θ (t_seq i) P q (s_seq i) (κ_seq i)
        hd_pos hq (lt_trans hpstar_pos (ht_gt_pstar i))
        (lt_trans (ht_lt_t1 i) ht1P).le hP1 hθ_pos (hs_pos i) (hs_le i) (hκ_lo i) (hκ_hi i)
        ((((le_max_left _ _).trans (le_max_left _ _)).trans hn₀_ge).trans (hn_ge_n₀ i))
        (hn_s i)
        (by dsimp only [lam_seq]; exact hΛ₀_20.trans (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num : 0 < 16) i)))
        (hlam_s i) (hθ_n i) (by rw [mul_assoc]; exact hN) hR_arm hbad_i
      have hG_false : ¬ seedEvent (n_seq (i + 1)) (κ_seq (i + 1)) θ (Box_subset_Box_lat (d := d) (by omega : n_seq (i + 1) ≤ N_ext)) (fun _ => false) := by
        have hn1_ge : 1000 ≤ n_seq (i + 1) :=
          (((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hn₀_ge)).trans (hn_ge_n₀ (i + 1))
        rintro ⟨r, hr⟩
        have h0 := hr 0 (n_seq (i + 1) / 10) ⟨(div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : n_seq (i + 1) ≤ (n_seq (i + 1) / 10) * 20)),
          (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : (n_seq (i + 1) / 10) * 10 ≤ n_seq (i + 1))),
          fun z hz => by rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; simpa using Box_subset_Box_lat (by omega : n_seq (i + 1) / 10 ≤ 9 * n_seq (i + 1) / 10) hy⟩
        have h1 : (((translateRegion (0 : Site d) (Box d (n_seq (i + 1) / 10))).filter fun x =>
            ∃ hx : x ∈ Box d (n_seq (i + 1)), (regionGraph (Box d (n_seq (i + 1)))).connRel freePartition
              (fun _ => false) r ⟨x, hx⟩).card : ℝ) ≤ 1 := by
          have hEq : ∀ a b, (regionGraph (Box d (n_seq (i + 1)))).connRel freePartition (fun _ => false) a b → a = b := by
            intro a b hr'; induction hr' with
            | rel _ _ hpq => rcases hpq with rfl | ⟨_, hc, _⟩; rfl; cases hc
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
          exact_mod_cast (Finset.card_le_one.mpr fun x hx y hy => by
            rcases (Finset.mem_filter.mp hx).2 with ⟨hxn, hcrx⟩
            rcases (Finset.mem_filter.mp hy).2 with ⟨hyn, hcry⟩
            exact (congrArg Subtype.val (hEq r ⟨x, hxn⟩ hcrx)).symm.trans
              (congrArg Subtype.val (hEq r ⟨y, hyn⟩ hcry)))
        have hcard_ge : (2 : ℝ) * ((n_seq (i + 1) / 20 : ℕ) : ℝ) ^ d ≤ ((translateRegion (0 : Site d) (Box d (n_seq (i + 1) / 10))).card : ℝ) := by
          rw [card_translateRegion, card_Box]; push_cast
          have h2_le_2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
              _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
          calc (2 : ℝ) * ((n_seq (i + 1) / 20 : ℕ) : ℝ) ^ d
              ≤ (2 : ℝ) ^ d * ((n_seq (i + 1) / 20 : ℕ) : ℝ) ^ d := mul_le_mul_of_nonneg_right h2_le_2d (by positivity)
            _ = (2 * ((n_seq (i + 1) / 20 : ℕ) : ℝ)) ^ d := (mul_pow _ _ _).symm
            _ ≤ (2 * ((n_seq (i + 1) / 10 : ℕ) : ℝ) + 1) ^ d :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * (n_seq (i + 1) / 20) ≤ 2 * (n_seq (i + 1) / 10) + 1)) d
        have hκ_half : (1 / 2 : ℝ) ≤ κ_seq (i + 1) := by linarith [hκ_lo (i + 1)]
        have hθn := hθ_n (i + 1)
        have hmul := mul_le_mul_of_nonneg_left hcard_ge (show 0 ≤ κ_seq (i + 1) * θ by positivity)
        have hge2 : (2 : ℝ) ≤ κ_seq (i + 1) * θ * (2 * ((n_seq (i + 1) / 20 : ℕ) : ℝ) ^ d) := by
          calc (2 : ℝ) = (1 / 2) * 2 * 2 := by norm_num
            _ ≤ κ_seq (i + 1) * (θ * ((n_seq (i + 1) / 20 : ℕ) : ℝ) ^ d) * 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul hκ_half hθn (by norm_num) (by linarith)) (by norm_num)
            _ = κ_seq (i + 1) * θ * (2 * ((n_seq (i + 1) / 20 : ℕ) : ℝ) ^ d) := by ring
        have h0' : κ_seq (i + 1) * θ * ((translateRegion (0 : Site d) (Box d (n_seq (i + 1) / 10))).card : ℝ) ≤
            (((translateRegion (0 : Site d) (Box d (n_seq (i + 1) / 10))).filter fun x =>
              ∃ hx : x ∈ Box d (n_seq (i + 1)), (regionGraph (Box d (n_seq (i + 1)))).connRel freePartition
                (fun _ => false) r ⟨x, hx⟩).card : ℝ) := h0
        linarith [h0', h1, hmul, hge2]
      have hint := (regionGraph (Box d N_ext)).fk_del_dist_integrated (wiredPartition (Box d N_ext))
        (lt_trans hpstar_pos (ht_gt_pstar i))
        (by linarith [ht_step i, show 0 ≤ (P - p_star) / 8 * (1 / 2 : ℝ) ^ i by positivity])
        (lt_trans (ht_lt_t1 (i + 1)) (lt_trans ht1P hP1)) hq
        (seedEvent (n_seq (i + 1)) (κ_seq (i + 1)) θ (Box_subset_Box_lat (by omega)))
        (seedEvent_inc _) hG_false
      refine hint.trans ((Real.exp_le_exp.mpr ?_).trans (hexp_grid_bd i))
      have hpos' : 0 ≤ t_seq (i + 1) - t_seq i := by rw [ht_step i]; positivity
      have hmul_d : 4 * (t_seq (i + 1) - t_seq i) * f_seq i ≤
          4 * (t_seq (i + 1) - t_seq i) * (regionGraph (Box d N_ext)).fkExpect (wiredPartition (Box d N_ext)) (t_seq i) q
            (fun ω => (delDist (seedEvent (n_seq (i + 1)) (κ_seq (i + 1)) θ (Box_subset_Box_lat (by omega))) ω : ℝ)) :=
        mul_le_mul_of_nonneg_left hdel (by linarith)
      have hneg1 : -4 * (t_seq (i + 1) - t_seq i) * (regionGraph (Box d N_ext)).fkExpect (wiredPartition (Box d N_ext)) (t_seq i) q
            (fun ω => (delDist (seedEvent (n_seq (i + 1)) (κ_seq (i + 1)) θ (Box_subset_Box_lat (by omega))) ω : ℝ)) ≤
          -4 * (t_seq (i + 1) - t_seq i) * f_seq i := by
        simpa [neg_mul] using neg_le_neg hmul_d
      have hneg2 : -4 * (t_seq (i + 1) - t_seq i) * f_seq i ≤ -2 * (t_seq (i + 1) - t_seq i) * f_seq i := by
        have hfp : 0 ≤ (t_seq (i + 1) - t_seq i) * f_seq i := mul_nonneg hpos' (hf_pos i).le
        linarith
      exact hneg1.trans hneg2
  -- 8. Choose `i_fin` large enough so `free_box_transfer` + `good_square_slab_conn` contradict `P < phat_c`.
  have hn_ub : ∀ i : ℕ, @Nat.cast ℝ _ (n_seq i) ≤ (n₀ : ℝ) * (Λ₀ : ℝ) ^ i * (16 : ℝ) ^ (i * i) := fun i => by
    induction i with
    | zero =>
      show (n₀ : ℝ) ≤ (n₀ : ℝ) * (Λ₀ : ℝ) ^ 0 * (16 : ℝ) ^ (0 * 0)
      simp
    | succ i ih =>
      show ((lam_seq i * n_seq i : ℕ) : ℝ) ≤ (n₀ : ℝ) * (Λ₀ : ℝ) ^ (i + 1) * (16 : ℝ) ^ ((i + 1) * (i + 1))
      push_cast [lam_seq]
      calc (Λ₀ : ℝ) * (16 : ℝ) ^ i * @Nat.cast ℝ _ (n_seq i)
          ≤ (Λ₀ : ℝ) * (16 : ℝ) ^ i * ((n₀ : ℝ) * (Λ₀ : ℝ) ^ i * (16 : ℝ) ^ (i * i)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (n₀ : ℝ) * (Λ₀ : ℝ) ^ (i + 1) * (16 : ℝ) ^ (i * i + i) := by
            rw [pow_succ, pow_add]; ring
        _ ≤ (n₀ : ℝ) * (Λ₀ : ℝ) ^ (i + 1) * (16 : ℝ) ^ ((i + 1) * (i + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by
              have : (i + 1) * (i + 1) = i * i + 2 * i + 1 := by ring
              omega)) (by positivity)
  have hf_ge_64 : ∀ i : ℕ, A_exp * (Λ₀ : ℝ) ^ (d - 1) * (64 : ℝ) ^ i ≤ (P - t₁) * f_seq i := fun i => by
    have hpt1 : (P - p_star) / 2 = P - t₁ := by dsimp only [t₁]; ring
    have hs2 : (s_seq i) ^ 2 = (1 / 4096 : ℝ) * (1 / 4 : ℝ) ^ i := by
      dsimp only [s_seq]; rw [← pow_mul, show (i + 6) * 2 = 2 * i + 12 by omega, pow_add, pow_mul]
      norm_num; ring
    have hlam_pow : (Λ₀ : ℝ) ^ (d - 1) * (256 : ℝ) ^ i ≤ (lam_seq i : ℝ) ^ (d - 1) := by
      dsimp only [lam_seq]; push_cast; rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hpow_2d i) (by positivity)
    have h64 : (1 / 4 : ℝ) ^ i * (256 : ℝ) ^ i = (64 : ℝ) ^ i := by rw [← mul_pow]; norm_num
    calc A_exp * (Λ₀ : ℝ) ^ (d - 1) * (64 : ℝ) ^ i
        ≤ ((P - p_star) / 2) * c₁ * (1 / 4096 : ℝ) * (Λ₀ : ℝ) ^ (d - 1) * ((1 / 4 : ℝ) ^ i * (256 : ℝ) ^ i) := by
          rw [h64]; dsimp only [A_exp]
          have hpos_r : 0 ≤ c₁ * (1 / 4096 : ℝ) * (Λ₀ : ℝ) ^ (d - 1) * (64 : ℝ) ^ i := by positivity
          have hmul := mul_le_mul_of_nonneg_right
            (show 2 * ((P - p_star) / 8) ≤ (P - p_star) / 2 by linarith [hpstar_P]) hpos_r
          linarith
      _ = (P - t₁) * (c₁ * ((1 / 4096 : ℝ) * (1 / 4 : ℝ) ^ i) * ((Λ₀ : ℝ) ^ (d - 1) * (256 : ℝ) ^ i)) := by
          rw [← hpt1]; ring
      _ ≤ (P - t₁) * f_seq i := by
          dsimp only [f_seq]; rw [hs2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam_pow (by positivity)) (by linarith [ht1P])
  -- Helper: pick `i_fin` so all four asymptotic inequalities hold simultaneously.
  let c_trans : ℝ := (1 / (4 * (t₁ - t_seq 0))) * (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1)) * Real.log q * (4 : ℝ) ^ d
  have hctrans_nn : 0 ≤ c_trans := by
    dsimp only [c_trans]
    have h1 : 0 < t₁ - t_seq 0 := sub_pos.mpr (ht_lt_t1 0)
    have h2 : 0 ≤ Real.log q := Real.log_nonneg hq
    positivity
  have hi_ex : ∃ i : ℕ,
      let m := n_seq (i + 1)
      let U := m ^ (d + 1)
      let f := f_seq i
      1 ≤ f ∧
      c_trans / (m : ℝ) ≤ f / 2 ∧
      ((Box d U).card : ℝ) * Real.exp (-(P - t₁) * f) ≤ δ / 2 ∧
      ((Box d U).card : ℝ) * capErr m ≤ δ / 2 := by
    let B_log : ℝ := (d * (d + 1) : ℕ) * Real.log (max 1 ((n₀ : ℝ) * (Λ₀ : ℝ) * 16))
    let C_box : ℝ := (3 : ℝ) ^ d * (max 1 (n₀ : ℝ)) ^ (d * (d + 1)) * (max 1 (Λ₀ : ℝ)) ^ (d * (d + 1))
    let K_cap : ℕ := d * (d + 1) + 2
    let C_disc_fin : ℝ := (2 * c_trans + 1) / (A_exp * (Λ₀ : ℝ) ^ (d - 1) / (P - t₁))
    let C_u_cap : ℝ := (3 : ℝ) ^ d * C_cap0 * ((Nat.factorial K_cap : ℕ) : ℝ) / (δ / 2)
    let M_i : ℕ := max (max 10 (Nat.ceil (1 / (A_exp * (Λ₀ : ℝ) ^ (d - 1) / (P - t₁))) + 1))
      (max (Nat.ceil ((2 * c_trans + 1) / (A_exp * (Λ₀ : ℝ) ^ (d - 1) / (P - t₁))) + 1)
        (max (Nat.ceil (Real.log (2 * (3 : ℝ) ^ d / δ) + B_log + (d * (d + 1) : ℕ) * Real.log 16 + 10) + 1)
          (Nat.ceil (C_u_cap + 1) + 1)))
    -- Even simpler: use `Tendsto`! Or prove explicitly with `i = M_i` using `2^i > i^2` for `i ≥ 10`.
    let c_slope : ℝ := A_exp * (Λ₀ : ℝ) ^ (d - 1)
    have hcs_pos : 0 < c_slope := by dsimp only [c_slope]; positivity
    have hlog_card_ub : ∀ i : ℕ,
        let m := n_seq (i + 1)
        let U := m ^ (d + 1)
        ((Box d U).card : ℝ) ≤ (3 : ℝ) ^ d * ((n₀ : ℝ) * (Λ₀ : ℝ) * 16) ^ (d * (d + 1) * (i + 1) * (i + 1)) := by
      intro i m U
      have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by
        exact_mod_cast (show 1 ≤ U by
          have : 1 ≤ m := by have := hn_ge_n₀ (i + 1); have := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hn₀_ge); omega
          exact Nat.one_le_pow _ _ this)
      have hb1 : ((Box d U).card : ℝ) ≤ (3 : ℝ) ^ d * (U : ℝ) ^ d := by
        rw [card_Box]; push_cast; rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) d
      have hm1 := hn_ub (i + 1)
      have hm2 : (n_seq (i + 1) : ℝ) ≤ ((n₀ : ℝ) * (Λ₀ : ℝ) * 16) ^ ((i + 1) * (i + 1)) := by
        have hn0_1 : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast (show 1 ≤ n₀ by have := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hn₀_ge); omega)
        have hΛ_1 : (1 : ℝ) ≤ (Λ₀ : ℝ) := by exact_mod_cast (show 1 ≤ Λ₀ by omega)
        have hsq : i + 1 ≤ (i + 1) * (i + 1) :=
          by calc i + 1 = (i + 1) * 1 := (mul_one _).symm
            _ ≤ (i + 1) * (i + 1) := Nat.mul_le_mul_left _ (by omega)
        refine hm1.trans ?_
        rw [mul_pow, mul_pow]
        refine mul_le_mul (mul_le_mul (by calc (n₀ : ℝ) = (n₀ : ℝ) ^ (1 : ℕ) := (pow_one _).symm
            _ ≤ (n₀ : ℝ) ^ ((i + 1) * (i + 1)) := pow_le_pow_right₀ hn0_1 (le_trans (by omega) hsq))
          (pow_le_pow_right₀ hΛ_1 hsq) (by positivity) (by positivity))
          le_rfl (by positivity) (by positivity)
      calc ((Box d U).card : ℝ) ≤ (3 : ℝ) ^ d * (U : ℝ) ^ d := hb1
        _ = (3 : ℝ) ^ d * (m : ℝ) ^ (d * (d + 1)) := by dsimp only [U]; push_cast; rw [← pow_mul, mul_comm (d + 1) d]
        _ ≤ (3 : ℝ) ^ d * (((n₀ : ℝ) * (Λ₀ : ℝ) * 16) ^ ((i + 1) * (i + 1))) ^ (d * (d + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hm2 (d * (d + 1))) (by positivity)
        _ = (3 : ℝ) ^ d * ((n₀ : ℝ) * (Λ₀ : ℝ) * 16) ^ (d * (d + 1) * (i + 1) * (i + 1)) :=
            congrArg ((3 : ℝ) ^ d * ·) ((pow_mul _ _ _).symm.trans
              (congrArg _ (by ring : ((i + 1) * (i + 1)) * (d * (d + 1)) = d * (d + 1) * (i + 1) * (i + 1))))
    have h64_beats_sq : ∀ i : ℕ, ((i + 1) * (i + 1) : ℕ) ≤ 64 ^ i := by
      intro i; induction i with
      | zero => norm_num
      | succ i ih =>
        rw [pow_succ]
        have hsq : (i + 2) * (i + 2) ≤ 4 * ((i + 1) * (i + 1)) := by
          have h1 : (i + 2) * (i + 2) = i * i + 4 * i + 4 := by ring
          have h2 : 4 * ((i + 1) * (i + 1)) = 4 * (i * i) + 8 * i + 4 := by ring
          omega
        calc (i + 2) * (i + 2) ≤ 4 * ((i + 1) * (i + 1)) := hsq
          _ ≤ 4 * 64 ^ i := Nat.mul_le_mul_left 4 ih
          _ ≤ 64 ^ i * 64 := by rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ (by norm_num)
    let base : ℝ := (n₀ : ℝ) * (Λ₀ : ℝ) * 16
    have hbase_ge1 : 1 ≤ base := by
      have h1 : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast (show 1 ≤ n₀ by have := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hn₀_ge); omega)
      have h2 : (1 : ℝ) ≤ (Λ₀ : ℝ) := by exact_mod_cast (show 1 ≤ Λ₀ by omega)
      dsimp only [base]
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ (n₀ : ℝ) * (Λ₀ : ℝ) * 16 :=
            mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by linarith)) (by norm_num) (by norm_num) (by positivity)
    let C_exp_need : ℝ := ((d * (d + 1) : ℕ) : ℝ) * Real.log base + max 0 (Real.log (2 * (3 : ℝ) ^ d / δ)) + 1
    let i1 : ℕ := Nat.ceil (C_exp_need / c_slope) + 1
    let i2 : ℕ := Nat.ceil ((2 * c_trans + (P - t₁) + 1) / c_slope) + 1
    let K_u : ℕ := d + 4
    let C_ucap : ℝ := (3 : ℝ) ^ d * (3 : ℝ) ^ d * 2 * ((s_res : ℝ) ^ d) * ((Nat.factorial K_u : ℕ) : ℝ) / c_cap ^ K_u * (2 / δ)
    let i3 : ℕ := Nat.ceil C_ucap + 1
    let i_fin : ℕ := max i1 (max i2 i3)
    refine ⟨i_fin, ?_, ?_, ?_, ?_⟩
    · -- `1 ≤ f_seq i_fin`
      have h64_ge : (i_fin : ℝ) ≤ (64 : ℝ) ^ i_fin := by
        exact_mod_cast (calc i_fin ≤ i_fin + 1 := Nat.le_succ _
          _ ≤ (i_fin + 1) * (i_fin + 1) := Nat.le_mul_self _
          _ ≤ 64 ^ i_fin := h64_beats_sq i_fin)
      have hi2 : (2 * c_trans + (P - t₁) + 1) / c_slope ≤ (i_fin : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) ((le_max_left _ _).trans (le_max_right _ _))))
      have hf1 := hf_ge_64 i_fin
      have hmul : 2 * c_trans + (P - t₁) + 1 ≤ c_slope * (64 : ℝ) ^ i_fin :=
        (show 2 * c_trans + (P - t₁) + 1 ≤ c_slope * (i_fin : ℝ) by
          have := (div_le_iff₀ hcs_pos).mp hi2; linarith).trans
          (mul_le_mul_of_nonneg_left h64_ge hcs_pos.le)
      have hle : (P - t₁) * 1 ≤ (P - t₁) * f_seq i_fin := by dsimp only [c_slope] at hmul; linarith
      exact le_of_mul_le_mul_left hle (sub_pos.mpr ht1P)
    · -- `c_trans / m ≤ f_seq i_fin / 2`
      have hm_ge1 : (1 : ℝ) ≤ (n_seq (i_fin + 1) : ℝ) := by
        exact_mod_cast (show 1 ≤ n_seq (i_fin + 1) by have := hn_ge_n₀ (i_fin + 1); have := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hn₀_ge); omega)
      have h64_ge : (i_fin : ℝ) ≤ (64 : ℝ) ^ i_fin := by
        exact_mod_cast (calc i_fin ≤ i_fin + 1 := Nat.le_succ _
          _ ≤ (i_fin + 1) * (i_fin + 1) := Nat.le_mul_self _
          _ ≤ 64 ^ i_fin := h64_beats_sq i_fin)
      have hi2 : (2 * c_trans + (P - t₁) + 1) / c_slope ≤ (i_fin : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) ((le_max_left _ _).trans (le_max_right _ _))))
      have hf1 := hf_ge_64 i_fin
      have hmul : 2 * c_trans + (P - t₁) + 1 ≤ c_slope * (64 : ℝ) ^ i_fin :=
        (show 2 * c_trans + (P - t₁) + 1 ≤ c_slope * (i_fin : ℝ) by
          have := (div_le_iff₀ hcs_pos).mp hi2; linarith).trans
          (mul_le_mul_of_nonneg_left h64_ge hcs_pos.le)
      have hpt1_le1 : P - t₁ ≤ 1 := by linarith [hpstar_pos, ht1P, hP1, show p_star ≤ t₁ by dsimp only [t₁]; linarith]
      have hf2 : 2 * c_trans ≤ f_seq i_fin := by
        calc 2 * c_trans ≤ (P - t₁) * f_seq i_fin := by dsimp only [c_slope] at hmul; linarith
          _ ≤ 1 * f_seq i_fin := mul_le_mul_of_nonneg_right hpt1_le1 (hf_pos i_fin).le
          _ = f_seq i_fin := one_mul _
      exact (div_le_self hctrans_nn hm_ge1).trans (by linarith)
    · -- `|B_U| * exp(-2 * (P - t₁) * f_seq i_fin) ≤ δ / 2`
      let m := n_seq (i_fin + 1)
      let U := m ^ (d + 1)
      have hlog := hlog_card_ub i_fin
      have hbase_pow : base ^ (d * (d + 1) * (i_fin + 1) * (i_fin + 1)) =
          Real.exp (((d * (d + 1) * (i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) * Real.log base) := by
        rw [Real.exp_natCast_mul, Real.exp_log (by linarith [hbase_ge1])]
      have hi1 : C_exp_need / c_slope ≤ (i_fin : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_left _ _)))
      have hcs_ge1 : C_exp_need ≤ c_slope * (i_fin : ℝ) := by
        have := (div_le_iff₀ hcs_pos).mp hi1; linarith
      have hexp_cmp : ((d * (d + 1) * (i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) * Real.log base +
          Real.log (2 * (3 : ℝ) ^ d / δ) ≤ (P - t₁) * f_seq i_fin := by
        have h1 := hf_ge_64 i_fin
        have hlog_nn : 0 ≤ Real.log base := Real.log_nonneg hbase_ge1
        have hsq_pos : (1 : ℝ) ≤ (((i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_pos (Nat.succ_pos i_fin) (Nat.succ_pos i_fin))
        have hmul1 : ((d * (d + 1) * (i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) * Real.log base +
            Real.log (2 * (3 : ℝ) ^ d / δ) ≤
            C_exp_need * (((i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) := by
          have : (Real.log (2 * (3 : ℝ) ^ d / δ)) ≤ max 0 (Real.log (2 * (3 : ℝ) ^ d / δ)) * (((i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) := by
            calc Real.log (2 * (3 : ℝ) ^ d / δ) ≤ max 0 (Real.log (2 * (3 : ℝ) ^ d / δ)) := le_max_right _ _
              _ = max 0 (Real.log (2 * (3 : ℝ) ^ d / δ)) * 1 := (mul_one _).symm
              _ ≤ max 0 (Real.log (2 * (3 : ℝ) ^ d / δ)) * (((i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_left hsq_pos (le_max_left _ _)
          dsimp only [C_exp_need]
          have h1_nn : 0 ≤ (((i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
          have hdist : (((d * (d + 1) : ℕ) : ℝ) * Real.log base + max 0 (Real.log (2 * (3 : ℝ) ^ d / δ)) + 1) *
              (((i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) =
            ((d * (d + 1) * (i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) * Real.log base +
            max 0 (Real.log (2 * (3 : ℝ) ^ d / δ)) * (((i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) +
            (((i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) := by push_cast; ring
          rw [hdist]; linarith [h1_nn, hsq_pos, this]
        have hcube_nat : ∀ k : ℕ, k * ((k + 1) * (k + 1)) ≤ 64 ^ k := fun k => by
          induction k with
          | zero => norm_num
          | succ k ih =>
            rw [pow_succ]; by_cases hk : k = 0
            · subst hk; norm_num
            · have h1 : k + 1 ≤ 2 * k := by omega
              have h2 : (k + 2) * (k + 2) ≤ 4 * ((k + 1) * (k + 1)) := by
                have e1 : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by ring
                have e2 : 4 * ((k + 1) * (k + 1)) = 4 * (k * k) + 8 * k + 4 := by ring
                omega
              calc (k + 1) * ((k + 2) * (k + 2))
                  ≤ (2 * k) * (4 * ((k + 1) * (k + 1))) := Nat.mul_le_mul h1 h2
                _ = 8 * (k * ((k + 1) * (k + 1))) := by ring
                _ ≤ 64 * (k * ((k + 1) * (k + 1))) := Nat.mul_le_mul_right _ (by norm_num)
                _ ≤ 64 * 64 ^ k := Nat.mul_le_mul_left 64 ih
                _ = 64 ^ k * 64 := Nat.mul_comm _ _
        have hcube : (i_fin : ℝ) * (((i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) ≤ (64 : ℝ) ^ i_fin := by
          exact_mod_cast hcube_nat i_fin
        have hstep : C_exp_need * (((i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) ≤ c_slope * (64 : ℝ) ^ i_fin := by
          calc _ ≤ (c_slope * (i_fin : ℝ)) * (((i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hcs_ge1 (by positivity)
            _ = c_slope * ((i_fin : ℝ) * (((i_fin + 1) * (i_fin + 1) : ℕ) : ℝ)) := by ring
            _ ≤ c_slope * (64 : ℝ) ^ i_fin := mul_le_mul_of_nonneg_left hcube hcs_pos.le
        dsimp only [c_slope] at hstep; linarith
      calc ((Box d U).card : ℝ) * Real.exp (-(P - t₁) * f_seq i_fin)
          ≤ (3 : ℝ) ^ d * base ^ (d * (d + 1) * (i_fin + 1) * (i_fin + 1)) * Real.exp (-(P - t₁) * f_seq i_fin) :=
            mul_le_mul_of_nonneg_right hlog (Real.exp_pos _).le
        _ = (3 : ℝ) ^ d * Real.exp (((d * (d + 1) * (i_fin + 1) * (i_fin + 1) : ℕ) : ℝ) * Real.log base - (P - t₁) * f_seq i_fin) := by
            rw [hbase_pow, mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ (3 : ℝ) ^ d * Real.exp (-Real.log (2 * (3 : ℝ) ^ d / δ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hexp_cmp])) (by positivity)
        _ = (3 : ℝ) ^ d * (2 * (3 : ℝ) ^ d / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / 2 := by field_simp [hδ0.ne']
    · -- `|B_U| * capErr m ≤ δ / 2`
      let m := n_seq (i_fin + 1)
      let U := m ^ (d + 1)
      have hm160 : 160 * s_res ≤ m :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hn₀_ge)).trans (hn_ge_n₀ (i_fin + 1))
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by dsimp only [s_res] at hm160; omega)
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by dsimp only [s_res] at hm160; omega)
      have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 1 ≤ U by dsimp only [U]; exact Nat.one_le_pow _ _ (by dsimp only [s_res] at hm160; omega))
      have hbox : ((Box d U).card : ℝ) ≤ (3 : ℝ) ^ d * (m : ℝ) ^ (d * (d + 1)) := by
        rw [card_Box]; push_cast
        calc ((2 * (U : ℝ) + 1)) ^ d ≤ (3 * (U : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
          _ = (3 : ℝ) ^ d * (U : ℝ) ^ d := mul_pow _ _ _
          _ = (3 : ℝ) ^ d * (m : ℝ) ^ (d * (d + 1)) := by dsimp only [U]; push_cast; rw [← pow_mul, mul_comm (d + 1) d]
      have hmin_ge : (m : ℝ) / ((40 * s_res : ℕ) : ℝ) ≤ ((max (m / (20 * s_res)) 2 - 2 : ℕ) : ℝ) := by
        have hdiv := Nat.div_add_mod m (20 * s_res)
        have hmod := Nat.mod_lt m (show 0 < 20 * s_res by dsimp only [s_res]; omega)
        have hq8 : 8 ≤ m / (20 * s_res) :=
          (Nat.le_div_iff_mul_le (show 0 < 20 * s_res by dsimp only [s_res]; omega)).mpr (by omega)
        have hm_eq : max (m / (20 * s_res)) 2 = m / (20 * s_res) := max_eq_left (by omega)
        exact (div_le_iff₀ (by dsimp only [s_res]; positivity)).mpr (by
          have hnat : m ≤ 40 * s_res * (max (m / (20 * s_res)) 2 - 2) := by
            rw [hm_eq]
            have hstep1 : m ≤ 20 * s_res * (m / (20 * s_res) + 1) := by rw [mul_add, mul_one]; omega
            have hstep2 : m / (20 * s_res) + 1 ≤ 2 * (m / (20 * s_res) - 2) := by omega
            calc m ≤ 20 * s_res * (m / (20 * s_res) + 1) := hstep1
              _ ≤ 20 * s_res * (2 * (m / (20 * s_res) - 2)) := Nat.mul_le_mul_left _ hstep2
              _ = 40 * s_res * (m / (20 * s_res) - 2) := by ring
          exact_mod_cast (hnat.trans_eq (Nat.mul_comm _ _)))
      have hexp_ge : c_cap * (m : ℝ) ^ d ≤ ((max (m / (20 * s_res)) 2 - 2 : ℕ) : ℝ) ^ d * c_kl := by
        have hp := pow_le_pow_left₀ (by positivity) hmin_ge d
        rw [div_pow] at hp; dsimp only [c_cap]
        calc c_kl / ((40 * s_res : ℕ) : ℝ) ^ d * (m : ℝ) ^ d
            = ((m : ℝ) ^ d / ((40 * s_res : ℕ) : ℝ) ^ d) * c_kl := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hp hckl_pos.le
      let C_ucap' : ℝ := (3 : ℝ) ^ d * (3 : ℝ) ^ d * 2 * ((s_res : ℝ) ^ d) * ((Nat.factorial K_u : ℕ) : ℝ) / c_cap ^ K_u
      have hexp_le := (Real.exp_le_exp.mpr
          (show -((max (m / (20 * s_res)) 2 - 2 : ℕ) : ℝ) ^ d * c_kl ≤ -(c_cap * (m : ℝ) ^ d) by
            rw [neg_mul]; exact neg_le_neg hexp_ge)).trans
        (exp_neg_le_factorial_div_pow (show 0 < c_cap * (m : ℝ) ^ d by positivity) K_u)
      have hm_box : ((Box d m).card : ℝ) ≤ (3 : ℝ) ^ d * (m : ℝ) ^ d := by
        rw [card_Box]; push_cast; rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith) d
      have hcap_m : ((Box d U).card : ℝ) * capErr m ≤ C_ucap' / (m : ℝ) := by
        have hpow_split : (m : ℝ) ^ (d * K_u) = (m : ℝ) ^ (d * (d + 1) + d + 1) * (m : ℝ) ^ (2 * d - 1) :=
          (congrArg ((m : ℝ) ^ ·) (by
            dsimp only [K_u]
            have : d * (d + 4) = d * (d + 1) + d + d + d := by ring
            omega : d * K_u = (d * (d + 1) + d + 1) + (2 * d - 1))).trans (pow_add _ _ _)
        have h1_le_m : (m : ℝ) ≤ (m : ℝ) ^ (2 * d - 1) := by
          calc (m : ℝ) = (m : ℝ) ^ (1 : ℕ) := (pow_one _).symm
            _ ≤ (m : ℝ) ^ (2 * d - 1) := pow_le_pow_right₀ hm_ge1 (by omega)
        calc ((Box d U).card : ℝ) * capErr m
            ≤ ((3 : ℝ) ^ d * (m : ℝ) ^ (d * (d + 1))) *
                (((3 : ℝ) ^ d * (m : ℝ) ^ d) * (2 * (m : ℝ)) * (s_res : ℝ) ^ d *
                (((Nat.factorial K_u : ℕ) : ℝ) / (c_cap ^ K_u * (m : ℝ) ^ (d * K_u)))) := by
              dsimp only [capErr]; rw [mul_pow, ← pow_mul] at hexp_le
              exact mul_le_mul hbox (mul_le_mul (mul_le_mul (mul_le_mul hm_box (by push_cast; linarith) (by positivity) (by positivity))
                le_rfl (by positivity) (by positivity)) hexp_le (by positivity) (by positivity)) (by positivity) (by positivity)
          _ = C_ucap' * ((m : ℝ) ^ (d * (d + 1) + d + 1) / (m : ℝ) ^ (d * K_u)) := by
              dsimp only [C_ucap']
              have : (m : ℝ) ^ (d * (d + 1)) * (m : ℝ) ^ d * (m : ℝ) = (m : ℝ) ^ (d * (d + 1) + d + 1) := by
                rw [pow_add, pow_add, pow_one]
              rw [← this]; ring
          _ = C_ucap' / (m : ℝ) ^ (2 * d - 1) := by rw [hpow_split]; field_simp [hm_pos.ne']
          _ ≤ C_ucap' / (m : ℝ) := div_le_div_of_nonneg_left (by dsimp only [C_ucap']; positivity) hm_pos h1_le_m
      have hi3 : C_ucap ≤ (i_fin : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) ((le_max_right _ _).trans (le_max_right _ _))))
      have hi_le_m : (i_fin : ℝ) ≤ (m : ℝ) := by
        have h20 := hn_ge_20 (i_fin + 1)
        have hn0_1 : 1 ≤ n₀ := by have := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hn₀_ge); omega
        have hle1 : i_fin ≤ 20 ^ (i_fin + 1) := by
          have := Nat.lt_pow_self (a := 20) (n := i_fin + 1) (by norm_num); omega
        exact_mod_cast (calc i_fin ≤ 20 ^ (i_fin + 1) := hle1
          _ = 1 * 20 ^ (i_fin + 1) := (one_mul _).symm
          _ ≤ n₀ * 20 ^ (i_fin + 1) := Nat.mul_le_mul_right _ hn0_1
          _ ≤ m := h20)
      have hC_cmp : C_ucap' * (2 / δ) ≤ (m : ℝ) := by
        have heq : C_ucap' * (2 / δ) = C_ucap := by dsimp only [C_ucap', C_ucap]
        linarith
      exact hcap_m.trans ((div_le_iff₀ hm_pos).mpr (by
        have h1 : C_ucap' ≤ (m : ℝ) * (δ / 2) := by
          have := mul_le_mul_of_nonneg_right hC_cmp (show 0 ≤ δ / 2 by positivity)
          have hcancel : C_ucap' * (2 / δ) * (δ / 2) = C_ucap' := by field_simp [hδ0.ne']
          linarith
        linarith))
  obtain ⟨i_fin, hf1, hdisc_fin, hfree_exp_fin, hcap_fin⟩ := hi_ex
  let m : ℕ := n_seq (i_fin + 1)
  let U : ℕ := m ^ (d + 1)
  have hm_ge1000 : 1000 ≤ m := (((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hn₀_ge)).trans (hn_ge_n₀ (i_fin + 1))
  have hR_m : 40 * R + 40 ≤ m := (((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hn₀_ge)).trans (hn_ge_n₀ (i_fin + 1))
  have hm_U : 4 * m ≤ U := by
    have h4 : 4 ≤ m ^ d := le_trans (by
      calc (4 : ℕ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_left (by omega : 4 ≤ m) d)
    calc 4 * m ≤ m ^ d * m := Nat.mul_le_mul_right m h4
      _ = m ^ (d + 1) := (pow_succ m d).symm
  have hU_big : 8 * m ≤ U := by
    have h8 : 8 ≤ m ^ d := le_trans (by
      calc (8 : ℕ) = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_left (by omega : 8 ≤ m) d)
    calc 8 * m ≤ m ^ d * m := Nat.mul_le_mul_right m h8
      _ = m ^ (d + 1) := (pow_succ m d).symm
  let t₁_tr : ℝ := t_seq i_fin + (t₁ - t_seq 0)
  have ht_lt_t1tr : t_seq i_fin < t₁_tr := by dsimp only [t₁_tr]; linarith [ht_lt_t1 0]
  have ht1tr_lt_P : t₁_tr < P := by
    have h0 : t₁ - t_seq 0 = (P - p_star) / 4 := by dsimp only [t₁, t_seq]; ring
    have h1 : t_seq i_fin < t₁ := ht_lt_t1 i_fin
    have h2 : t₁ = p_star + (P - p_star) / 2 := rfl
    dsimp only [t₁_tr]; linarith
  have hP_sub_t1tr : P - t₁ ≤ 2 * (P - t₁_tr) := by
    have h0 : t₁ - t_seq 0 = (P - p_star) / 4 := by dsimp only [t₁, t_seq]; ring
    have h1 : t_seq i_fin < t₁ := ht_lt_t1 i_fin
    have h2 : t₁ = p_star + (P - p_star) / 2 := rfl
    dsimp only [t₁_tr]; linarith
  have hdisc_small :
      (1 / (4 * (t₁_tr - t_seq i_fin))) * (2 * (d : ℝ) * (2 * (U : ℝ) + 1) ^ (d - 1)) * Real.log q *
        ((4 : ℝ) ^ d * (m : ℝ) ^ d / (U : ℝ) ^ d) ≤ f_seq i_fin / 2 := by
    have hgap_eq : t₁_tr - t_seq i_fin = t₁ - t_seq 0 := by dsimp only [t₁_tr]; ring
    rw [hgap_eq]
    have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by dsimp only [U]; positivity)
    have h2U1 : 2 * (U : ℝ) + 1 ≤ 3 * (U : ℝ) := by
      have : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 1 ≤ U by omega)
      linarith
    have hfrac : (U : ℝ) ^ (d - 1) * (m : ℝ) ^ d / (U : ℝ) ^ d = 1 / (m : ℝ) := by
      have hUp : (U : ℝ) ^ d = (U : ℝ) ^ (d - 1) * (U : ℝ) := by rw [← pow_succ, show d - 1 + 1 = d by omega]
      have hU_eq : (U : ℝ) = (m : ℝ) ^ d * (m : ℝ) := by dsimp only [U]; push_cast; rw [pow_succ]
      rw [hUp, hU_eq]; field_simp [hU_pos.ne', (show (0 : ℝ) < (m : ℝ) by exact_mod_cast (show 0 < m by omega)).ne']
    have hle_ct : (1 / (4 * (t₁ - t_seq 0))) * (2 * (d : ℝ) * (2 * (U : ℝ) + 1) ^ (d - 1)) * Real.log q *
          ((4 : ℝ) ^ d * (m : ℝ) ^ d / (U : ℝ) ^ d) ≤ c_trans / (m : ℝ) := by
      calc _ ≤ (1 / (4 * (t₁ - t_seq 0))) * (2 * (d : ℝ) * (3 * (U : ℝ)) ^ (d - 1)) * Real.log q *
                ((4 : ℝ) ^ d * (m : ℝ) ^ d / (U : ℝ) ^ d) := by
            have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq
            have hgap_p : 0 < t₁ - t_seq 0 := sub_pos.mpr (ht_lt_t1 0)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2U1 (d - 1)) (by positivity))
                  (by positivity))
                hlogq)
              (by positivity)
        _ = c_trans * ((U : ℝ) ^ (d - 1) * (m : ℝ) ^ d / (U : ℝ) ^ d) := by
            dsimp only [c_trans]; rw [mul_pow]; ring
        _ = c_trans / (m : ℝ) := by rw [hfrac]; ring
    exact hle_ct.trans hdisc_fin
  have hdel_i : f_seq i_fin ≤ (regionGraph (Box d (2 * U))).fkExpect (wiredPartition (Box d (2 * U))) (t_seq i_fin) q
      (fun ω => (delDist (seedEvent m (κ_seq (i_fin + 1)) θ (Box_subset_Box_lat (by omega))) ω : ℝ)) := by
    have hcap_i := hcap_iter i_fin
    have hlam_i : 1 ≤ lam_seq i_fin := by
      dsimp only [lam_seq]; exact Nat.mul_pos (by omega) (pow_pos (by norm_num : 0 < 16) i_fin)
    have hni_le_m : n_seq i_fin ≤ m := Nat.le_mul_of_pos_left _ hlam_i
    have hbad_i := hbad_iter i_fin (2 * (2 * U)) (by omega)
    exact lemma_grid_finite hd_pos hq (lt_trans hpstar_pos (ht_gt_pstar i_fin))
      (lt_trans (ht_lt_t1 i_fin) ht1P).le hP1 hθ_pos (hs_pos i_fin) (hs_le i_fin) (hκ_lo i_fin) (hκ_hi i_fin)
      ((((le_max_left _ _).trans (le_max_left _ _)).trans hn₀_ge).trans (hn_ge_n₀ i_fin))
      (hn_s i_fin)
      (by dsimp only [lam_seq]; exact hΛ₀_20.trans (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num : 0 < 16) i_fin)))
      (hlam_s i_fin) (hθ_n i_fin) (by rw [mul_assoc]; exact (le_trans (by omega : 2 * m ≤ 4 * m) hm_U).trans (by omega : U ≤ 2 * U)) hR_arm
      (by
        have hsum_half : (c₀ / 2) * (s_seq i_fin) ^ 2 / (lam_seq i_fin : ℝ) +
            (c₀ / 2) * (s_seq i_fin) ^ 2 / (lam_seq i_fin : ℝ) = c₀ * (s_seq i_fin) ^ 2 / (lam_seq i_fin : ℝ) := by ring
        exact (add_le_add hbad_i hcap_i).trans_eq hsum_half)
  have hfree_G := free_box_transfer hd_pos (by omega : 1 ≤ m) (lt_trans hpstar_pos (ht_gt_pstar i_fin))
    ht_lt_t1tr ht1tr_lt_P hP1 hq (by linarith [hκ_lo (i_fin + 1)]) hθ_pos
    (by
      have hcard_ge : (2 : ℝ) * ((m / 20 : ℕ) : ℝ) ^ d ≤ ((m / 10 : ℕ) : ℝ) ^ d := by
        have h2_le_2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
            _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
        calc (2 : ℝ) * ((m / 20 : ℕ) : ℝ) ^ d
            ≤ (2 : ℝ) ^ d * ((m / 20 : ℕ) : ℝ) ^ d := mul_le_mul_of_nonneg_right h2_le_2d (by positivity)
          _ = (2 * ((m / 20 : ℕ) : ℝ)) ^ d := (mul_pow _ _ _).symm
          _ ≤ ((m / 10 : ℕ) : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * (m / 20) ≤ m / 10)) d
      have hκh : (1 / 2 : ℝ) ≤ κ_seq (i_fin + 1) := by linarith [hκ_lo (i_fin + 1)]
      have hθn := hθ_n (i_fin + 1)
      calc (2 : ℝ) = (1 / 2) * 2 * 2 := by norm_num
        _ ≤ κ_seq (i_fin + 1) * (θ * ((m / 20 : ℕ) : ℝ) ^ d) * 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hκh hθn (by norm_num) (by linarith)) (by norm_num)
        _ = κ_seq (i_fin + 1) * θ * (2 * ((m / 20 : ℕ) : ℝ) ^ d) := by ring
        _ ≤ κ_seq (i_fin + 1) * θ * ((m / 10 : ℕ) : ℝ) ^ d :=
            mul_le_mul_of_nonneg_left hcard_ge (mul_nonneg (by linarith) hθ_pos.le))
    (hf_pos i_fin) hU_big hdisc_small hdel_i
  have hfree_exp_tr : ((Box d U).card : ℝ) * Real.exp (-2 * (P - t₁_tr) * f_seq i_fin) ≤ δ / 2 := by
    refine le_trans ?_ hfree_exp_fin
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    have : (P - t₁) * f_seq i_fin ≤ (2 * (P - t₁_tr)) * f_seq i_fin :=
      mul_le_mul_of_nonneg_right hP_sub_t1tr (hf_pos i_fin).le
    linarith
  obtain ⟨c_slab, hcslab_pos, hcslab_bd⟩ :=
    good_square_slab_conn (δ₂ := capErr m) hd hR_m hm_U (hκ_lo (i_fin + 1)) hθ_pos hP0 hP1 hq hδ0 hδ_small
      hR_arm hfree_G le_rfl (by rw [mul_add]; linarith [hfree_exp_tr, hcap_fin])
  have hphat_le_P : phat_c d q ≤ P := by
    refine csInf_le ⟨0, fun _ hp => hp.1.1⟩ ⟨⟨hP0.le, hP1.le⟩, 4 * U, ?_⟩
    exact lt_of_lt_of_le hcslab_pos (le_csInf
      ⟨slabFreeConnProb d (4 * U) 1 P q 0, 1, le_rfl, 0, zero_mem_Slab d (4 * U) 1, rfl⟩
      fun _ ⟨N', hN', x, hx, hEq⟩ => hEq ▸ hcslab_bd N' hN' x hx)
  linarith [hP_phat, hphat_le_P]

end FkSlab
