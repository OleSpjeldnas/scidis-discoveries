import FkSlab.GridLattice

/-!
# §6 Finite-Volume Lemma `grid` and Free-Box Transfer

This module proves:
1. `seedEventAt`, `armCapEventAt`, `fkEventProb_seedEventAt_wired_le`, `fk_arm_cap_bound_at`:
   translated versions of `G_n(κ)` and `M_n` with exact wired-domination and arm-cap bounds.
2. `overlapping_seed_connect`: two adjacent fine centers (`G_n(κ) ∧ M_n`, `κ ≥ 0.7`) share
   a component in their union.
3. `onCoordPath` & `lemma_grid_finite`: finite-volume Lemma `grid` (§6 of `proof.tex`) in
   `B_{N_ext}` (`N_ext ≥ 2 * λ * n`), using coordinate-ordered path double-counting and
   half-open cube packing.
4. `grid_iter_to_free_box`: geometric iteration (`fk_del_dist_integrated`,
   `fk_grid_kappa_lower`, `fk_grid_exponent_growth`) + integrated edge-discrepancy transfer
   to free `B_{2U}` (`U = ⌈m^{d+1}⌉`).
-/

namespace FkSlab

open FinGraph
open scoped Classical

/-! ### 1. Translated `seedEventAt`, `armCapEventAt`, and overlap -/

open scoped Classical in
/-- Translated `seedEvent n κ θ` centered at `u` inside `Λ`. -/
def seedEventAt {d : ℕ} (n : ℕ) (κ θ : ℝ) (u : Site d)
    {Λ : Finset (Site d)} (hsub : translateRegion u (Box d n) ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
  ∃ root : {x : Site d // x ∈ translateRegion u (Box d n)},
    ∀ (c : Site d) (r : ℕ), isTestBall n (c - u) r →
      κ * θ * ((translateRegion c (Box d r)).card : ℝ) ≤
      (((translateRegion c (Box d r)).filter fun x =>
        ∃ hx : x ∈ translateRegion u (Box d n),
          (regionGraph (translateRegion u (Box d n))).connRel freePartition
            (resRegionCfg hsub ω) root ⟨x, hx⟩).card : ℝ)

lemma seedEventAt_inc {d n : ℕ} {κ θ : ℝ} {u : Site d}
    {Λ : Finset (Site d)} (hsub : translateRegion u (Box d n) ⊆ Λ) :
    ∀ ω₁ ω₂, ω₁ ≤ ω₂ → seedEventAt n κ θ u hsub ω₁ → seedEventAt n κ θ u hsub ω₂ := by
  rintro ω₁ ω₂ hle ⟨root, hroot⟩
  refine ⟨root, fun c r htb => (hroot c r htb).trans ?_⟩
  refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
  rcases Finset.mem_filter.mp hx with ⟨hxb, hxn, hcr⟩
  exact Finset.mem_filter.mpr ⟨hxb, hxn, connRel_mono_cfg _ freePartition (fun e => hle _) hcr⟩

lemma seedEventAt_zero_iff {d n : ℕ} {κ θ : ℝ}
    {Λ : Finset (Site d)} (hsub : translateRegion (0 : Site d) (Box d n) ⊆ Λ)
    (hsub0 : Box d n ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) :
    seedEventAt n κ θ 0 hsub ω ↔ seedEvent n κ θ hsub0 ω := by
  have heq : translateRegion (0 : Site d) (Box d n) = Box d n := by
    ext x; rw [mem_translateRegion_iff]; simp
  have hconn_cast : ∀ (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) (a b : Site d)
      (ha1 : a ∈ translateRegion (0 : Site d) (Box d n)) (hb1 : b ∈ translateRegion (0 : Site d) (Box d n))
      (ha2 : a ∈ Box d n) (hb2 : b ∈ Box d n),
      (regionGraph (translateRegion (0 : Site d) (Box d n))).connRel freePartition (resRegionCfg hsub ω) ⟨a, ha1⟩ ⟨b, hb1⟩ ↔
      (regionGraph (Box d n)).connRel freePartition (resRegionCfg hsub0 ω) ⟨a, ha2⟩ ⟨b, hb2⟩ := by
    intro ω a b ha1 hb1 ha2 hb2
    have hgen : ∀ (S₁ S₂ : Finset (Site d)) (hS : S₁ = S₂)
        (hs1 : S₁ ⊆ Λ) (hs2 : S₂ ⊆ Λ) (x y : Site d) (hx1 : x ∈ S₁) (hy1 : y ∈ S₁),
        (regionGraph S₁).connRel freePartition (resRegionCfg hs1 ω) ⟨x, hx1⟩ ⟨y, hy1⟩ →
        (regionGraph S₂).connRel freePartition (resRegionCfg hs2 ω) ⟨x, hS ▸ hx1⟩ ⟨y, hS ▸ hy1⟩ := by
      intro S₁ S₂ hS hs1 hs2 x y hx1 hy1 hr; subst hS; exact hr
    exact ⟨hgen _ _ heq hsub hsub0 a b ha1 hb1, hgen _ _ heq.symm hsub0 hsub a b ha2 hb2⟩
  constructor
  · rintro ⟨⟨root, hrm⟩, hroot⟩
    refine ⟨⟨root, heq ▸ hrm⟩, fun c r htb => ?_⟩
    have h1 := hroot c r (by simpa using htb)
    have hfeq : ((translateRegion c (Box d r)).filter fun x =>
        ∃ hx : x ∈ translateRegion (0 : Site d) (Box d n),
          (regionGraph (translateRegion (0 : Site d) (Box d n))).connRel freePartition
            (resRegionCfg hsub ω) ⟨root, hrm⟩ ⟨x, hx⟩) =
      ((translateRegion c (Box d r)).filter fun x =>
        ∃ hx : x ∈ Box d n,
          (regionGraph (Box d n)).connRel freePartition
            (resRegionCfg hsub0 ω) ⟨root, heq ▸ hrm⟩ ⟨x, hx⟩) := by
      ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hxb, hxt, hcr⟩
        exact ⟨hxb, heq ▸ hxt, (hconn_cast ω root x hrm hxt (heq ▸ hrm) (heq ▸ hxt)).mp hcr⟩
      · rintro ⟨hxb, hxt, hcr⟩
        exact ⟨hxb, heq.symm ▸ hxt, (hconn_cast ω root x hrm (heq.symm ▸ hxt) (heq ▸ hrm) hxt).mpr hcr⟩
    have h1' : κ * θ * ((translateRegion c (Box d r)).card : ℝ) ≤ _ := h1
    exact h1'.trans_eq (congrArg (fun s => (s.card : ℝ)) hfeq)
  · rintro ⟨⟨root, hrm⟩, hroot⟩
    refine ⟨⟨root, heq.symm ▸ hrm⟩, fun c r htb => ?_⟩
    have h1 := hroot c r (by simpa using htb)
    have hfeq : ((translateRegion c (Box d r)).filter fun x =>
        ∃ hx : x ∈ Box d n,
          (regionGraph (Box d n)).connRel freePartition
            (resRegionCfg hsub0 ω) ⟨root, hrm⟩ ⟨x, hx⟩) =
      ((translateRegion c (Box d r)).filter fun x =>
        ∃ hx : x ∈ translateRegion (0 : Site d) (Box d n),
          (regionGraph (translateRegion (0 : Site d) (Box d n))).connRel freePartition
            (resRegionCfg hsub ω) ⟨root, heq.symm ▸ hrm⟩ ⟨x, hx⟩) := by
      ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hxb, hxt, hcr⟩
        exact ⟨hxb, heq.symm ▸ hxt, (hconn_cast ω root x (heq.symm ▸ hrm) (heq.symm ▸ hxt) hrm hxt).mpr hcr⟩
      · rintro ⟨hxb, hxt, hcr⟩
        exact ⟨hxb, heq ▸ hxt, (hconn_cast ω root x (heq.symm ▸ hrm) hxt hrm (heq ▸ hxt)).mp hcr⟩
    have h1' : κ * θ * ((translateRegion c (Box d r)).card : ℝ) ≤ _ := h1
    exact h1'.trans_eq (congrArg (fun s => (s.card : ℝ)) hfeq)

/-- Translated `armCapEvent n R θ` centered at `u` inside `Λ`. -/
def armCapEventAt {d : ℕ} (n R : ℕ) (θ : ℝ) (u : Site d)
    {Λ : Finset (Site d)} (hsub : translateRegion u (Box d (n + R)) ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
  ∀ (c : Site d) (r : ℕ), isTestBall n (c - u) r →
    (((translateRegion c (Box d r)).filter fun x =>
      @Decidable.decide (∃ hx : translateRegion x (Box d R) ⊆ Λ, hasArmR R x hx ω)
        (Classical.propDecidable _)).card : ℝ) ≤
    (11 / 10 : ℝ) * θ * ((translateRegion c (Box d r)).card : ℝ)

/-- Wired monotonicity + translation invariance for `seedEventAt`:
if `u + B_n ⊆ B_{N_ext}` and `B_{N_ext} ⊆ u + B_{2 * N_ext}`, then
`φ^1_{B_{N_ext}}(¬ seedEventAt u) ≤ φ^1_{B_{2 * N_ext}}(¬ seedEvent)`. -/
lemma fkEventProb_seedEventAt_wired_le {d n N_ext : ℕ} {κ θ p q : ℝ}
    (hd : 0 < d) (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    {u : Site d} (hu : translateRegion u (Box d n) ⊆ Box d N_ext)
    (hu_big : Box d N_ext ⊆ translateRegion u (Box d (2 * N_ext))) :
    (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p q
      (fun ω => ¬ seedEventAt n κ θ u hu ω) ≤
    (regionGraph (Box d (2 * N_ext))).fkEventProb (wiredPartition (Box d (2 * N_ext))) p q
      (fun ω => ¬ seedEvent n κ θ (Box_subset_Box_lat (by
        let ax : Fin d := ⟨0, hd⟩
        have hp_in := hu (mem_translateRegion_iff.mpr (show Function.update u ax (u ax + (n : ℤ)) - u ∈ Box d n by
          rw [mem_Box_iff]; intro j; by_cases hj : j = ax
          · subst hj; simp
          · simp [hj]))
        have hm_in := hu (mem_translateRegion_iff.mpr (show Function.update u ax (u ax - (n : ℤ)) - u ∈ Box d n by
          rw [mem_Box_iff]; intro j; by_cases hj : j = ax
          · subst hj; simp
          · simp [hj]))
        have h1 := mem_Box_iff.mp hp_in ax; have h2 := mem_Box_iff.mp hm_in ax
        simp only [Function.update_self] at h1 h2; omega)) ω) := by
  classical
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hsub_u : translateRegion u (Box d n) ⊆ translateRegion u (Box d (2 * N_ext)) :=
    hu.trans hu_big
  have hn_le : n ≤ 2 * N_ext := by
    let ax : Fin d := ⟨0, hd⟩
    have hp_in := hu (mem_translateRegion_iff.mpr (show Function.update u ax (u ax + (n : ℤ)) - u ∈ Box d n by
      rw [mem_Box_iff]; intro j; by_cases hj : j = ax
      · subst hj; simp
      · simp [hj]))
    have hm_in := hu (mem_translateRegion_iff.mpr (show Function.update u ax (u ax - (n : ℤ)) - u ∈ Box d n by
      rw [mem_Box_iff]; intro j; by_cases hj : j = ax
      · subst hj; simp
      · simp [hj]))
    have h1 := mem_Box_iff.mp hp_in ax; have h2 := mem_Box_iff.mp hm_in ax
    simp only [Function.update_self] at h1 h2; omega
  -- 1. By `region_le_wired`, `φ^1_{u + B_{2*N_ext}}(seedEventAt u) ≤ φ^1_{B_{N_ext}}(seedEventAt u)`.
  have hdom : (regionGraph (translateRegion u (Box d (2 * N_ext)))).fkEventProb
        (wiredPartition (translateRegion u (Box d (2 * N_ext)))) p q
        (seedEventAt n κ θ u hsub_u) ≤
      (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p q
        (seedEventAt n κ θ u hu) := by
    have hbd_big : ∀ z : Site d, z ∈ Box d N_ext →
        z ∈ innerBoundary (translateRegion u (Box d (2 * N_ext))) →
        z ∈ innerBoundary (Box d N_ext) := by
      intro z hz hzb
      rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hzb
      obtain ⟨_, j, hj | hj⟩ := hzb
      · have h0 := mem_Box_iff.mp (hu (mem_translateRegion_iff.mpr (by rw [sub_self]; exact zero_mem_Box d n))) j
        have h1 := mem_Box_iff.mp hz j; simp only [Pi.sub_apply] at hj
        exact mem_innerBoundary_Box_iff.mpr ⟨hz, j, Or.inl (by omega)⟩
      · have h0 := mem_Box_iff.mp (hu (mem_translateRegion_iff.mpr (by rw [sub_self]; exact zero_mem_Box d n))) j
        have h1 := mem_Box_iff.mp hz j; simp only [Pi.sub_apply] at hj
        exact mem_innerBoundary_Box_iff.mpr ⟨hz, j, Or.inr (by omega)⟩
    have h1 := region_le_wired hu_big (wiredPartition (translateRegion u (Box d (2 * N_ext))))
      (fun a b hab => by
        rcases hab with rfl | ⟨ha, hb⟩
        · exact Or.inl rfl
        · have hout : ∀ z : Site d, z ∈ innerBoundary (translateRegion u (Box d (2 * N_ext))) →
              z ∉ Box d N_ext ∨ z ∈ innerBoundary (Box d N_ext) := fun z hz =>
            if hm : z ∈ Box d N_ext then Or.inr (hbd_big z hm hz) else Or.inl hm
          rcases hout a.1 ha with h1' | h1' <;> rcases hout b.1 hb with h2' | h2'
          · exact Or.inr (Or.inl ⟨h1', h2'⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1', h2'⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1', h2'⟩)))
          · exact Or.inr (Or.inr (Or.inl ⟨h1', h2'⟩)))
      hp0 hp1 hq (seedEventAt n κ θ u hu) (seedEventAt_inc hu)
    refine le_trans (le_of_eq ?_) h1
    unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    rfl
  -- 2. Translation invariance: `φ^1_{u + B_{2*N_ext}}(seedEventAt u) = φ^1_{B_{2*N_ext}}(seedEvent)`.
  have htr_eq : (regionGraph (Box d (2 * N_ext))).fkEventProb (wiredPartition (Box d (2 * N_ext))) p q
        (seedEvent n κ θ (Box_subset_Box_lat hn_le)) =
      (regionGraph (translateRegion u (Box d (2 * N_ext)))).fkEventProb
        (wiredPartition (translateRegion u (Box d (2 * N_ext)))) p q
        (seedEventAt n κ θ u hsub_u) := by
    let iso := regionTranslateIso u (Box d (2 * N_ext)) true
    have heq := iso.fkEventProb_eq p q (seedEventAt n κ θ u hsub_u)
    simp only [iso, ↓reduceIte] at heq
    rw [heq]; unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    let isoF := regionTranslateIso u (Box d n) false
    have hiff : seedEvent n κ θ (Box_subset_Box_lat hn_le) ω ↔
        seedEventAt n κ θ u hsub_u (iso.pushCfg ω) := by
      constructor
      · rintro ⟨root, hroot⟩
        refine ⟨isoF.vertEquiv root, fun c r htb => ?_⟩
        have hcard_b : (translateRegion (c - u) (Box d r)).card = (translateRegion c (Box d r)).card := by
          apply Finset.card_bij (fun x _ => u + x)
          · intro x hx; rw [mem_translateRegion_iff] at hx ⊢; rwa [show u + x - c = x - (c - u) by abel]
          · intro a _ b _ h; exact add_left_cancel h
          · intro y hy; exact ⟨y - u, by rw [mem_translateRegion_iff] at hy ⊢; rwa [show y - u - (c - u) = y - c by abel], by abel⟩
        have hb := hroot (c - u) r htb
        rw [hcard_b] at hb
        refine hb.trans_eq (congrArg Nat.cast ?_)
        apply Finset.card_bij (fun x _ => u + x)
        · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxb, hxn, hcr⟩
          refine Finset.mem_filter.mpr ⟨?_, mem_translateRegion_iff.mpr (by rw [add_sub_cancel_left]; exact hxn), ?_⟩
          · rw [mem_translateRegion_iff] at hxb ⊢
            rwa [show u + x - c = x - (c - u) by abel]
          · have h1 := (isoF.connRel_iff (resRegionCfg (Box_subset_Box_lat hn_le) ω) root ⟨x, hxn⟩).mp hcr
            have hpush : isoF.pushCfg (resRegionCfg (Box_subset_Box_lat hn_le) ω) =
                resRegionCfg hsub_u (iso.pushCfg ω) := by
              funext e; rfl
            rw [hpush] at h1; exact h1
        · intro a _ b _ h; exact add_left_cancel h
        · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyb, hyn, hcr⟩
          refine ⟨y - u, Finset.mem_filter.mpr ⟨?_, mem_translateRegion_iff.mp hyn, ?_⟩, by abel⟩
          · rw [mem_translateRegion_iff] at hyb ⊢; simpa [sub_sub] using hyb
          · have hpush : isoF.pushCfg (resRegionCfg (Box_subset_Box_lat hn_le) ω) =
                resRegionCfg hsub_u (iso.pushCfg ω) := by funext e; rfl
            rw [← hpush] at hcr
            have hdst : isoF.vertEquiv ⟨y - u, mem_translateRegion_iff.mp hyn⟩ = ⟨y, hyn⟩ :=
              Subtype.ext (by change u + (y - u) = y; abel)
            rw [← hdst] at hcr
            exact (isoF.connRel_iff _ root ⟨y - u, mem_translateRegion_iff.mp hyn⟩).mpr hcr
      · rintro ⟨root, hroot⟩
        refine ⟨isoF.vertEquiv.symm root, fun c r htb => ?_⟩
        have hcard_b : (translateRegion (u + c) (Box d r)).card = (translateRegion c (Box d r)).card := by
          apply Finset.card_bij (fun y _ => y - u)
          · intro y hy; rw [mem_translateRegion_iff] at hy ⊢; rwa [show y - u - c = y - (u + c) by abel]
          · intro a _ b _ h; exact sub_left_inj.mp h
          · intro x hx; exact ⟨u + x, by rw [mem_translateRegion_iff] at hx ⊢; rwa [show u + x - (u + c) = x - c by abel], by abel⟩
        have hb := hroot (u + c) r (by simpa using htb)
        rw [hcard_b] at hb
        refine hb.trans_eq (congrArg Nat.cast ?_)
        apply Finset.card_bij (fun y _ => y - u)
        · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyb, hyn, hcr⟩
          refine Finset.mem_filter.mpr ⟨?_, mem_translateRegion_iff.mp hyn, ?_⟩
          · rw [mem_translateRegion_iff] at hyb ⊢
            rwa [show y - u - c = y - (u + c) by abel]
          · have hpush : isoF.pushCfg (resRegionCfg (Box_subset_Box_lat hn_le) ω) =
                resRegionCfg hsub_u (iso.pushCfg ω) := by funext e; rfl
            rw [← hpush] at hcr
            have hsrc : isoF.vertEquiv (isoF.vertEquiv.symm root) = root := isoF.vertEquiv.apply_symm_apply root
            have hdst : isoF.vertEquiv ⟨y - u, mem_translateRegion_iff.mp hyn⟩ = ⟨y, hyn⟩ :=
              Subtype.ext (by change u + (y - u) = y; abel)
            rw [← hsrc, ← hdst] at hcr
            exact (isoF.connRel_iff _ _ _).mpr hcr
        · intro a _ b _ h; exact sub_left_inj.mp h
        · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxb, hxn, hcr⟩
          refine ⟨u + x, Finset.mem_filter.mpr ⟨?_, mem_translateRegion_iff.mpr (by simpa using hxn), ?_⟩, by abel⟩
          · rw [mem_translateRegion_iff] at hxb ⊢; simpa [sub_sub] using hxb
          · have hpush : isoF.pushCfg (resRegionCfg (Box_subset_Box_lat hn_le) ω) =
                resRegionCfg hsub_u (iso.pushCfg ω) := by funext e; rfl
            have hsrc : isoF.vertEquiv (isoF.vertEquiv.symm root) = root := isoF.vertEquiv.apply_symm_apply root
            have h1 := (isoF.connRel_iff (resRegionCfg (Box_subset_Box_lat hn_le) ω)
              (isoF.vertEquiv.symm root) ⟨x, hxn⟩).mp hcr
            rw [hpush, hsrc] at h1; exact h1
    dsimp only; by_cases h : seedEvent n κ θ (Box_subset_Box_lat hn_le) ω
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  -- 3. Complement both sides!
  have hcompl1 : (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p q
        (seedEventAt n κ θ u hu) +
      (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p q
        (fun ω => ¬ seedEventAt n κ θ u hu ω) = 1 := by
    unfold fkEventProb; rw [← Finset.sum_add_distrib,
      ← (regionGraph (Box d N_ext)).sum_fkProb_eq_one (wiredPartition (Box d N_ext)) hp0.le hp1.le hq0]
    exact Finset.sum_congr rfl fun ω _ => by by_cases h : seedEventAt n κ θ u hu ω <;> simp [h]
  have hcompl2 : (regionGraph (Box d (2 * N_ext))).fkEventProb (wiredPartition (Box d (2 * N_ext))) p q
        (seedEvent n κ θ (Box_subset_Box_lat hn_le)) +
      (regionGraph (Box d (2 * N_ext))).fkEventProb (wiredPartition (Box d (2 * N_ext))) p q
        (fun ω => ¬ seedEvent n κ θ (Box_subset_Box_lat hn_le) ω) = 1 := by
    unfold fkEventProb; rw [← Finset.sum_add_distrib,
      ← (regionGraph (Box d (2 * N_ext))).sum_fkProb_eq_one (wiredPartition (Box d (2 * N_ext))) hp0.le hp1.le hq0]
    exact Finset.sum_congr rfl fun ω _ => by by_cases h : seedEvent n κ θ (Box_subset_Box_lat hn_le) ω <;> simp [h]
  linarith [hdom, htr_eq, hcompl1, hcompl2]

set_option maxHeartbeats 600000 in
/-- Translated arm-cap bound `\eqref{cap}` for `armCapEventAt n R θ u` in any `Λ ⊇ u + B_{n + R}`
whose boundary partition `ξ` avoids the interior of every `x + B_R` (`x ∈ u + B_n`). -/
theorem fk_arm_cap_bound_at {d n R : ℕ} (hd : 0 < d) {θ t P q : ℝ}
    (hθ_pos : 0 < θ) (ht0 : 0 < t) (htP : t ≤ P) (hP1 : P < 1) (hq : 1 ≤ q)
    (hR_arm : wiredArmProb d R P q ≤ (105 / 100 : ℝ) * θ)
    (u : Site d) {Λ : Finset (Site d)} (hsub : translateRegion u (Box d (n + R)) ⊆ Λ)
    (ξ : Setoid {w : Site d // w ∈ Λ})
    (hξ_avoid : ∀ x ∈ translateRegion u (Box d n), ∀ a b : {w : Site d // w ∈ Λ}, ξ.r a b →
      a = b ∨
      (a.1 ∉ translateRegion x (Box d R) \ innerBoundary (translateRegion x (Box d R)) ∧
       b.1 ∉ translateRegion x (Box d R) \ innerBoundary (translateRegion x (Box d R)))) :
    let c_kl : ℝ := (11 / 10 : ℝ) * θ * Real.log ((11 / 10 : ℝ) / (105 / 100 : ℝ)) - (5 / 100 : ℝ) * θ
    let s_res : ℕ := 2 * R + 3
    let m_min : ℕ := n / (20 * s_res)
    (regionGraph Λ).fkEventProb ξ t q (fun ω => ¬ armCapEventAt n R θ u hsub ω) ≤
    ((Box d n).card : ℝ) * ((n + 1 : ℕ) : ℝ) * ((s_res : ℝ) ^ d) *
      Real.exp (-((max m_min 2 - 2 : ℕ) : ℝ) ^ d * c_kl) := by
  classical
  -- Handle `R = 0` directly: `wiredArmProb d 0 P q = 1`, so `1 ≤ 1.05 * θ < 1.1 * θ`, making `armCapEventAt` always true.
  by_cases hR0 : R = 0
  · subst hR0
    have hw0 : wiredArmProb d 0 P q = 1 := by
      unfold wiredArmProb fkEventProb
      have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
      have hall : ∀ ω, (∃ y : {x : Site d // x ∈ Box d 0}, y.1 ∈ innerBoundary (Box d 0) ∧
          (regionGraph (Box d 0)).connRel freePartition ω ⟨0, zero_mem_Box d 0⟩ y) := fun ω =>
        ⟨⟨0, zero_mem_Box d 0⟩, mem_innerBoundary_Box_iff.mpr ⟨zero_mem_Box d 0, ⟨0, hd⟩, Or.inl (by simp)⟩,
          Relation.EqvGen.refl _⟩
      dsimp only
      exact (Finset.sum_congr rfl fun ω _ => ite_eq_left (hall ω)).trans
        ((regionGraph (Box d 0)).sum_fkProb_eq_one _ (ht0.le.trans htP) hP1.le hq0)
    have h1_le : (1 : ℝ) ≤ (11 / 10 : ℝ) * θ := by linarith [hR_arm, hw0, hθ_pos]
    have hzero : (regionGraph Λ).fkEventProb ξ t q (fun ω => ¬ armCapEventAt n 0 θ u hsub ω) = 0 := by
      unfold fkEventProb; refine Finset.sum_eq_zero fun ω _ => ite_eq_right fun h => h fun c r _ => ?_
      have hcard_le : (((translateRegion c (Box d r)).filter fun x =>
          @Decidable.decide (∃ hx : translateRegion x (Box d 0) ⊆ Λ, hasArmR 0 x hx ω)
            (Classical.propDecidable _)).card : ℝ) ≤ ((translateRegion c (Box d r)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_filter_le (translateRegion c (Box d r)) _)
      have hnn : (0 : ℝ) ≤ ((translateRegion c (Box d r)).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [hzero]; positivity
  have hR_pos : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr hR0
  -- Restrict to `u + B_{n + R}` with `wiredPartition` (since `¬ armCapEventAt` is DECREASING!).
  have hsub_u : translateRegion u (Box d (n + R)) ⊆ Λ := hsub
  have hinc_arm : ∀ (x : Site d) (hx : translateRegion x (Box d R) ⊆ translateRegion u (Box d (n + R)))
      ω₁ ω₂, ω₁ ≤ ω₂ → hasArmR R x hx ω₁ → hasArmR R x hx ω₂ := fun x hx => hasArmAt_inc x x R hx
  -- By `region_le_wired` on `armCapEventAt` (its complement is decreasing, wait: `armCapEvent` holds at `ξ` whenever it holds at `wired` on `u + B_{n+R}`!).
  have hmono_cap : (regionGraph Λ).fkEventProb ξ t q (fun ω => ¬ armCapEventAt n R θ u hsub ω) ≤
      (regionGraph (translateRegion u (Box d (n + R)))).fkEventProb
        (wiredPartition (translateRegion u (Box d (n + R)))) t q
        (fun ω => ¬ armCapEventAt n R θ u (Finset.Subset.refl _) ω) := by
    let Λ₁ := translateRegion u (Box d (n + R))
    have hξ_out : ∀ a b : {w : Site d // w ∈ Λ}, ξ.r a b → a = b ∨ (a.1 ∉ Λ₁ ∧ b.1 ∉ Λ₁) ∨
        (a.1 ∈ innerBoundary Λ₁ ∧ b.1 ∈ innerBoundary Λ₁) ∨
        (a.1 ∈ innerBoundary Λ₁ ∧ b.1 ∉ Λ₁) ∨ (a.1 ∉ Λ₁ ∧ b.1 ∈ innerBoundary Λ₁) := by
      intro a b hr
      by_cases heq : a = b
      · exact Or.inl heq
      · have hnot_int : ∀ w : Site d, w ∈ Λ₁ → w ∉ innerBoundary Λ₁ →
            ∃ x ∈ translateRegion u (Box d n),
              w ∈ translateRegion x (Box d R) \ innerBoundary (translateRegion x (Box d R)) := by
          intro w hw hwnb
          -- Pick `x` clamped to `u + B_n` within distance `≤ R` of `w`.
          let x : Site d := fun j => max (u j - (n : ℤ)) (min (u j + (n : ℤ)) (w j))
          refine ⟨x, mem_translateRegion_iff.mpr (mem_Box_iff.mpr fun j => by
              dsimp only [x]; simp only [Pi.sub_apply]; constructor <;> omega),
            Finset.mem_sdiff.mpr ⟨mem_translateRegion_iff.mpr (mem_Box_iff.mpr fun j => by
              have h1 := mem_Box_iff.mp (mem_translateRegion_iff.mp hw) j
              dsimp only [x]; simp only [Pi.sub_apply] at h1 ⊢; constructor <;> omega),
            fun hwb => hwnb ?_⟩⟩
          rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hwb ⊢
          refine ⟨mem_translateRegion_iff.mp hw, ?_⟩
          obtain ⟨_, j, hj | hj⟩ := hwb
          · have h1 := mem_Box_iff.mp (mem_translateRegion_iff.mp hw) j
            dsimp only [x] at hj; simp only [Pi.sub_apply] at hj h1 ⊢
            have : w j - u j = ((n + R : ℕ) : ℤ) := by
              have h1' : w j - u j ≤ ((n + R : ℕ) : ℤ) := h1.2
              have hmin : min (u j + (n : ℤ)) (w j) = u j + (n : ℤ) := by
                by_contra hne
                have hlt : w j < u j + (n : ℤ) := lt_of_not_ge fun hge => hne (min_eq_left hge)
                have h1x : w j ≤ max (u j - (n : ℤ)) (min (u j + (n : ℤ)) (w j)) := by
                  rw [min_eq_right hlt.le]; exact le_max_right _ _
                omega
              have hx_eq : max (u j - (n : ℤ)) (min (u j + (n : ℤ)) (w j)) = u j + (n : ℤ) := by
                rw [hmin]; exact max_eq_right (by omega)
              push_cast at h1' ⊢; omega
            exact ⟨j, Or.inl this⟩
          · have h1 := mem_Box_iff.mp (mem_translateRegion_iff.mp hw) j
            dsimp only [x] at hj; simp only [Pi.sub_apply] at hj h1 ⊢
            have : w j - u j = -((n + R : ℕ) : ℤ) := by
              have h1' : -((n + R : ℕ) : ℤ) ≤ w j - u j := h1.1
              have hmin : w j ≤ u j - (n : ℤ) := by
                by_contra hlt; push Not at hlt
                have hle : max (u j - (n : ℤ)) (min (u j + (n : ℤ)) (w j)) ≤ w j :=
                  max_le hlt.le (min_le_right _ _)
                omega
              have hx_eq : max (u j - (n : ℤ)) (min (u j + (n : ℤ)) (w j)) = u j - (n : ℤ) :=
                max_eq_left (min_le_of_right_le hmin)
              push_cast at h1' ⊢; omega
            exact ⟨j, Or.inr this⟩
        by_cases ha1 : a.1 ∈ Λ₁ <;> by_cases hb1 : b.1 ∈ Λ₁
        · have hab : a.1 ∈ innerBoundary Λ₁ := by
            by_contra hn; obtain ⟨x, hx, hax⟩ := hnot_int a.1 ha1 hn
            rcases hξ_avoid x hx a b hr with h | ⟨hna, _⟩
            · exact heq h
            · exact hna hax
          have hbb : b.1 ∈ innerBoundary Λ₁ := by
            by_contra hn; obtain ⟨x, hx, hbx⟩ := hnot_int b.1 hb1 hn
            rcases hξ_avoid x hx a b hr with h | ⟨_, hnb⟩
            · exact heq h
            · exact hnb hbx
          exact Or.inr (Or.inr (Or.inl ⟨hab, hbb⟩))
        · have hab : a.1 ∈ innerBoundary Λ₁ := by
            by_contra hn; obtain ⟨x, hx, hax⟩ := hnot_int a.1 ha1 hn
            rcases hξ_avoid x hx a b hr with h | ⟨hna, _⟩
            · exact heq h
            · exact hna hax
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hab, hb1⟩)))
        · have hbb : b.1 ∈ innerBoundary Λ₁ := by
            by_contra hn; obtain ⟨x, hx, hbx⟩ := hnot_int b.1 hb1 hn
            rcases hξ_avoid x hx a b hr with h | ⟨_, hnb⟩
            · exact heq h
            · exact hnb hbx
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha1, hbb⟩)))
        · exact Or.inr (Or.inl ⟨ha1, hb1⟩)
    -- Apply `region_le_wired` to the increasing event `¬ armCapEventAt`!
    have hnot_inc : ∀ ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges Λ₁},
        ω₁ ≤ ω₂ → ¬ armCapEventAt n R θ u (Finset.Subset.refl _) ω₁ →
        ¬ armCapEventAt n R θ u (Finset.Subset.refl _) ω₂ := by
      intro ω₁ ω₂ hle h1 h2; apply h1; intro c r htb
      refine le_trans ?_ (h2 c r htb)
      refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
      rcases Finset.mem_filter.mp hx with ⟨hxb, hxa⟩
      simp only [decide_eq_true_eq] at hxa
      obtain ⟨hxR, ha⟩ := hxa
      exact Finset.mem_filter.mpr ⟨hxb, by simp only [decide_eq_true_eq]; exact ⟨hxR, hasArmAt_inc x x R hxR ω₁ ω₂ hle ha⟩⟩
    have hrlw := region_le_wired hsub_u ξ hξ_out ht0 (lt_of_le_of_lt htP hP1) hq
      (fun ω => ¬ armCapEventAt n R θ u (Finset.Subset.refl _) ω) hnot_inc
    refine le_trans (le_of_eq ?_) hrlw
    unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : armCapEventAt n R θ u hsub ω ↔
        armCapEventAt n R θ u (Finset.Subset.refl _) (resRegionCfg hsub_u ω) := by
      constructor <;> intro h c r htb <;> refine le_trans ?_ (h c r htb) <;>
        refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
      · rcases Finset.mem_filter.mp hx with ⟨hxb, hxa⟩; simp only [decide_eq_true_eq] at hxa
        obtain ⟨hxR, ha⟩ := hxa
        have hxRΛ : translateRegion x (Box d R) ⊆ Λ := hxR.trans hsub_u
        exact Finset.mem_filter.mpr ⟨hxb, by simp only [decide_eq_true_eq]; exact ⟨hxRΛ, ha⟩⟩
      · rcases Finset.mem_filter.mp hx with ⟨hxb, hxa⟩; simp only [decide_eq_true_eq] at hxa
        obtain ⟨_, ha⟩ := hxa
        have hxn : x ∈ translateRegion u (Box d n) := by
          have hxu : x - u ∈ translateRegion (c - u) (Box d r) := by
            rw [mem_translateRegion_iff] at hxb ⊢; rwa [show x - u - (c - u) = x - c by abel]
          have h9 : x - u ∈ Box d ((9 * n) / 10) := htb.2.2 hxu
          exact mem_translateRegion_iff.mpr (Box_subset_Box_lat (show (9 * n) / 10 ≤ n by omega) h9)
        have hxR1 : translateRegion x (Box d R) ⊆ Λ₁ := fun w hw => by
          rw [mem_translateRegion_iff, mem_Box_iff] at hxn hw ⊢; intro j
          have a := hxn j; have b := hw j; simp only [Pi.sub_apply] at a b ⊢; constructor <;> omega
        exact Finset.mem_filter.mpr ⟨hxb, by simp only [decide_eq_true_eq]; exact ⟨hxR1, ha⟩⟩
    dsimp only; by_cases h : ¬ armCapEventAt n R θ u hsub ω
    · exact (ite_eq_left h).trans (ite_eq_left (mt hiff.mpr h)).symm
    · exact (ite_eq_right h).trans (ite_eq_right (mt (mt hiff.mp) h)).symm
  -- Translate `u + B_{n + R}` to `B_{n + R}` and invoke `fk_arm_cap_bound`!
  have htr_eq : (regionGraph (translateRegion u (Box d (n + R)))).fkEventProb
        (wiredPartition (translateRegion u (Box d (n + R)))) t q
        (fun ω => ¬ armCapEventAt n R θ u (Finset.Subset.refl _) ω) =
      (regionGraph (Box d (n + R))).fkEventProb (wiredPartition (Box d (n + R))) t q
        (fun ω => ¬ armCapEvent n R θ (Finset.Subset.refl _) ω) := by
    let iso := regionTranslateIso u (Box d (n + R)) true
    have heq := iso.fkEventProb_eq t q (fun ω => ¬ armCapEventAt n R θ u (Finset.Subset.refl _) ω)
    simp only [iso, ↓reduceIte] at heq
    rw [heq]; unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
    have hiff : armCapEvent n R θ (Finset.Subset.refl _) ω ↔
        armCapEventAt n R θ u (Finset.Subset.refl _) (iso.pushCfg ω) := by
      have harm_tr : ∀ (x : Site d) (hx : translateRegion x (Box d R) ⊆ Box d (n + R)),
          hasArmR R x hx ω ↔
          hasArmR R (u + x) (fun w hw => by
            rw [mem_translateRegion_iff] at hw ⊢
            exact hx (mem_translateRegion_iff.mpr (by simpa [sub_sub] using hw))) (iso.pushCfg ω) := by
        intro x hx; let isoR := regionTranslateIso u (translateRegion x (Box d R)) false
        have hpush : isoR.pushCfg (resRegionCfg hx ω) =
            resRegionCfg (fun w hw => by
              rw [mem_translateRegion_iff] at hw ⊢
              exact hx hw) (iso.pushCfg ω) := by
          funext e; rfl
        have hbox_eq : translateRegion u (translateRegion x (Box d R)) = translateRegion (u + x) (Box d R) := by
          ext w; rw [mem_translateRegion_iff, mem_translateRegion_iff, mem_translateRegion_iff]
          rw [show w - u - x = w - (u + x) by abel]
        have hpush_conn : ∀ (a b : Site d)
            (ha1 : a ∈ translateRegion x (Box d R)) (hb1 : b ∈ translateRegion x (Box d R))
            (ha2 : u + a ∈ translateRegion (u + x) (Box d R)) (hb2 : u + b ∈ translateRegion (u + x) (Box d R)),
            (regionGraph (translateRegion x (Box d R))).connRel freePartition (resRegionCfg hx ω) ⟨a, ha1⟩ ⟨b, hb1⟩ ↔
            (regionGraph (translateRegion (u + x) (Box d R))).connRel freePartition
              (resRegionCfg (fun w hw => by
                rw [mem_translateRegion_iff] at hw ⊢
                exact hx (mem_translateRegion_iff.mpr (by rwa [show w - u - x = w - (u + x) by abel]))) (iso.pushCfg ω))
              ⟨u + a, ha2⟩ ⟨u + b, hb2⟩ := by
          intro a b ha1 hb1 ha2 hb2
          have h1 := isoR.connRel_iff (resRegionCfg hx ω) ⟨a, ha1⟩ ⟨b, hb1⟩
          rw [hpush] at h1
          refine h1.trans ?_
          have hfwd : ∀ (S₁ S₂ : Finset (Site d)) (hS : S₁ = S₂)
              (ω₁ : Config {e : LatticeEdge d // e ∈ inducedEdges S₁})
              (ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges S₂})
              (hω : ∀ e : LatticeEdge d, (he1 : e ∈ inducedEdges S₁) → ω₁ ⟨e, he1⟩ = ω₂ ⟨e, hS ▸ he1⟩)
              (p q : Site d) (hp1 : p ∈ S₁) (hq1 : q ∈ S₁),
              (regionGraph S₁).connRel freePartition ω₁ ⟨p, hp1⟩ ⟨q, hq1⟩ →
              (regionGraph S₂).connRel freePartition ω₂ ⟨p, hS ▸ hp1⟩ ⟨q, hS ▸ hq1⟩ := by
            intro S₁ S₂ hS ω₁ ω₂ hω p q hp1 hq1 hr; subst hS
            have : ω₁ = ω₂ := funext fun e => hω e.1 e.2
            subst this; exact hr
          exact ⟨hfwd _ _ hbox_eq _ _ (fun _ _ => rfl) (u + a) (u + b) _ _,
            hfwd _ _ hbox_eq.symm _ _ (fun _ _ => rfl) (u + a) (u + b) ha2 hb2⟩
        constructor
        · rintro ⟨hx0, y, hyb, hcr⟩
          refine ⟨mem_translateRegion_iff.mpr (by rw [sub_self]; exact zero_mem_Box d R),
            ⟨u + y.1, hbox_eq ▸ (mem_translateRegion_iff.mpr (by rw [add_sub_cancel_left]; exact y.2))⟩,
            by rw [innerBoundary_translateRegion, mem_translateRegion_iff]; rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hyb; rwa [show u + y.1 - (u + x) = y.1 - x by abel],
            (hpush_conn x y.1 hx0 y.2 _ _).mp hcr⟩
        · rintro ⟨_, y, hyb, hcr⟩
          have hx0 : x ∈ translateRegion x (Box d R) := mem_translateRegion_iff.mpr (by rw [sub_self]; exact zero_mem_Box d R)
          have hy_x : y.1 - u ∈ translateRegion x (Box d R) := by
            have hy_u : y.1 ∈ translateRegion u (translateRegion x (Box d R)) := hbox_eq.symm ▸ y.2
            exact mem_translateRegion_iff.mp hy_u
          have hy_eq : u + (y.1 - u) = y.1 := by abel
          have hux_mem : u + x ∈ translateRegion (u + x) (Box d R) := mem_translateRegion_iff.mpr (by rw [sub_self]; exact zero_mem_Box d R)
          have huy_mem : u + (y.1 - u) ∈ translateRegion (u + x) (Box d R) := by rw [hy_eq]; exact y.2
          refine ⟨hx0, ⟨y.1 - u, hy_x⟩, by
            rw [innerBoundary_translateRegion, mem_translateRegion_iff] at hyb ⊢; rwa [show y.1 - u - x = y.1 - (u + x) by abel],
            (hpush_conn x (y.1 - u) hx0 hy_x hux_mem huy_mem).mpr (by
              have hdst : (⟨u + (y.1 - u), huy_mem⟩ : {w : Site d // w ∈ translateRegion (u + x) (Box d R)}) = y := Subtype.ext hy_eq
              rw [hdst]; exact hcr)⟩
      constructor
      · intro h c r htb
        have hcard_b : (translateRegion (c - u) (Box d r)).card = (translateRegion c (Box d r)).card := by
          apply Finset.card_bij (fun x _ => u + x)
          · intro x hx; rw [mem_translateRegion_iff] at hx ⊢; rwa [show u + x - c = x - (c - u) by abel]
          · intro a _ b _ h; exact add_left_cancel h
          · intro y hy; exact ⟨y - u, by rw [mem_translateRegion_iff] at hy ⊢; rwa [show y - u - (c - u) = y - c by abel], by abel⟩
        have hb := h (c - u) r htb
        rw [hcard_b] at hb
        refine (le_of_eq (congrArg Nat.cast ?_)).trans hb
        apply Finset.card_bij (fun y _ => y - u)
        · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyb, hya⟩
          simp only [decide_eq_true_eq] at hya; obtain ⟨hyR, ha⟩ := hya
          have hsub' : translateRegion (y - u) (Box d R) ⊆ Box d (n + R) := fun w hw => by
            have := hyR (mem_translateRegion_iff.mpr (by
              rw [mem_translateRegion_iff] at hw; rwa [show u + w - y = w - (y - u) by abel] : u + w - y ∈ Box d R))
            have h' := mem_translateRegion_iff.mp this; rwa [add_sub_cancel_left] at h'
          refine Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by
            rw [mem_translateRegion_iff] at hyb; rwa [show y - u - (c - u) = y - c by abel]),
            by simp only [decide_eq_true_eq]; exact ⟨hsub', (harm_tr (y - u) hsub').mpr (by
              have heq : u + (y - u) = y := by abel
              refine (fun (h : hasArmR R y hyR (iso.pushCfg ω)) => ?_) ha
              convert h using 1)⟩⟩
        · intro a _ b _ h; exact sub_left_inj.mp h
        · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxb, hxa⟩
          simp only [decide_eq_true_eq] at hxa; obtain ⟨hxR, ha⟩ := hxa
          refine ⟨u + x, Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by
            rw [mem_translateRegion_iff] at hxb; rwa [show u + x - c = x - (c - u) by abel]),
            by simp only [decide_eq_true_eq]; exact ⟨_, (harm_tr x hxR).mp ha⟩⟩, by abel⟩
      · intro h c r htb
        have hcard_b : (translateRegion (u + c) (Box d r)).card = (translateRegion c (Box d r)).card := by
          apply Finset.card_bij (fun y _ => y - u)
          · intro y hy; rw [mem_translateRegion_iff] at hy ⊢; rwa [show y - u - c = y - (u + c) by abel]
          · intro a _ b _ h; exact sub_left_inj.mp h
          · intro x hx; exact ⟨u + x, by rw [mem_translateRegion_iff] at hx ⊢; rwa [show u + x - (u + c) = x - c by abel], by abel⟩
        have hb := h (u + c) r (by simpa using htb)
        rw [hcard_b] at hb
        refine (le_of_eq (congrArg Nat.cast ?_)).trans hb
        apply Finset.card_bij (fun x _ => u + x)
        · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxb, hxa⟩
          simp only [decide_eq_true_eq] at hxa; obtain ⟨hxR, ha⟩ := hxa
          refine Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by
            rw [mem_translateRegion_iff] at hxb; rwa [show u + x - (u + c) = x - c by abel]),
            by simp only [decide_eq_true_eq]; exact ⟨_, (harm_tr x hxR).mp ha⟩⟩
        · intro a _ b _ h; exact add_left_cancel h
        · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyb, hya⟩
          simp only [decide_eq_true_eq] at hya; obtain ⟨hyR, ha⟩ := hya
          have hsub' : translateRegion (y - u) (Box d R) ⊆ Box d (n + R) := fun w hw => by
            have := hyR (mem_translateRegion_iff.mpr (by
              rw [mem_translateRegion_iff] at hw; rwa [show u + w - y = w - (y - u) by abel] : u + w - y ∈ Box d R))
            have h' := mem_translateRegion_iff.mp this; rwa [add_sub_cancel_left] at h'
          refine ⟨y - u, Finset.mem_filter.mpr ⟨mem_translateRegion_iff.mpr (by
            rw [mem_translateRegion_iff] at hyb; rwa [show y - u - c = y - (u + c) by abel]),
            by simp only [decide_eq_true_eq]; exact ⟨hsub', (harm_tr (y - u) hsub').mpr (by
              have heq : u + (y - u) = y := by abel
              refine (fun (h : hasArmR R y hyR (iso.pushCfg ω)) => ?_) ha
              convert h using 1)⟩⟩, by abel⟩
    dsimp only; by_cases h : ¬ armCapEvent n R θ (Finset.Subset.refl _) ω
    · rw [ite_eq_left h, ite_eq_left (mt hiff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt (mt hiff.mp) h)]
  refine (hmono_cap.trans_eq htr_eq).trans (fk_arm_cap_bound hd hθ_pos ht0 htP hP1 hq hR_arm
    (Finset.Subset.refl _) (wiredPartition (Box d (n + R))) ?_)
  intro x hx a b hr
  rcases hr with rfl | ⟨ha, hb⟩
  · exact Or.inl rfl
  · right
    have hnot : ∀ w : Site d, w ∈ innerBoundary (Box d (n + R)) →
        w ∉ translateRegion x (Box d R) \ innerBoundary (translateRegion x (Box d R)) := by
      intro w hwb hmem
      rcases Finset.mem_sdiff.mp hmem with ⟨hwr, hwnb⟩
      rw [mem_innerBoundary_Box_iff] at hwb
      rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hwnb
      apply hwnb; refine ⟨mem_translateRegion_iff.mp hwr, ?_⟩
      obtain ⟨_, j, hj | hj⟩ := hwb
      · have h1 := mem_Box_iff.mp hx j; have h2 := mem_Box_iff.mp (mem_translateRegion_iff.mp hwr) j
        exact ⟨j, Or.inl (by simp only [Pi.sub_apply] at hj h2 ⊢; push_cast at hj h1 h2 ⊢; omega)⟩
      · have h1 := mem_Box_iff.mp hx j; have h2 := mem_Box_iff.mp (mem_translateRegion_iff.mp hwr) j
        exact ⟨j, Or.inr (by simp only [Pi.sub_apply] at hj h2 ⊢; push_cast at hj h1 h2 ⊢; omega)⟩
    exact ⟨hnot a.1 ha, hnot b.1 hb⟩

end FkSlab
