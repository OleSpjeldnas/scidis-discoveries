import FkSlab.ChargeAnnulus

namespace FkSlab

open FinGraph MeasureTheory

lemma integral_step_bound {a b c₀ c₁ c₂ m₀ : ℝ} (hab : a < b)
    {f_ex f_cov f_p : ℝ → ℝ}
    (hc_ex : IntervalIntegrable f_ex volume a b)
    (hc_cov : IntervalIntegrable f_cov volume a b)
    (hc_p : IntervalIntegrable f_p volume a b)
    (hstep : ∀ t ∈ Set.Icc a b, f_ex t ≤ c₀ + c₁ * f_cov t + c₂ * f_p t)
    (hc1 : 0 ≤ c₁) (hcov_bd : ∫ t in a..b, f_cov t ≤ m₀) :
    (1 / (b - a)) * ∫ t in a..b, f_ex t ≤
    c₀ + (c₁ / (b - a)) * m₀ + (c₂ / (b - a)) * ∫ t in a..b, f_p t := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hI_c : IntervalIntegrable (fun _ : ℝ => c₀) volume a b := intervalIntegrable_const
  have hI_cov : IntervalIntegrable (fun t => c₁ * f_cov t) volume a b := hc_cov.const_mul c₁
  have hI_p : IntervalIntegrable (fun t => c₂ * f_p t) volume a b := hc_p.const_mul c₂
  have h1 := intervalIntegral.integral_mono_on hab.le hc_ex ((hI_c.add hI_cov).add hI_p) hstep
  rw [intervalIntegral.integral_add (hI_c.add hI_cov) hI_p,
      intervalIntegral.integral_add hI_c hI_cov,
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
  have h2 : (∫ t in a..b, f_ex t) ≤ (b - a) * c₀ + c₁ * m₀ + c₂ * ∫ t in a..b, f_p t :=
    h1.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcov_bd hc1)) le_rfl)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  field_simp [hlen.ne']

set_option maxHeartbeats 4000000 in
/-- Pointwise-in-`t` expectation bound for `annular_rec_step` (extracted so kernel checking is fast and modular). -/
lemma annular_mid_step {d T r D a₀ b₁ b₂ a₁ N R_ext : ℕ}
    (hd : 3 ≤ d) (hT : 1 ≤ T) (hD : 1 ≤ D)
    (h01 : a₀ < b₁) (h12 : b₁ < b₂) (h23 : b₂ < a₁)
    (h2aN : 2 * a₁ < N) (h3R : a₁ + N ≤ R_ext)
    (hmid_big : 12000 * T ≤ b₂ - b₁)
    (hr1 : 1 ≤ r) (hrT : 20 * (r + 1) ≤ T)
    {p₀ p_plus p₁ q u c_link : ℝ}
    (hp₀0 : 0 < p₀) (hp₀p : p₀ ≤ p_plus) (hpp₁ : p_plus < p₁) (hp₁1 : p₁ < 1)
    (hq : 1 ≤ q) (hu_pos : 0 < u) (hclink_pos : 0 < c_link)
    (hsmall_r : (d : ℝ) * (2 * (r : ℝ) + 1) / (2 * (2 * (T : ℝ)) + 1) ≤ 1 / 2)
    (hfree_link : ∀ z : Site d,
      (∀ x ∈ translateRegion z (Box d (200 * T)), x ∈ Box d b₂ ∧ x ∉ Box d b₁) →
      ∀ a b : Site d,
        a ∈ translateRegion z (Box d (10 * T + r)) →
        b ∈ translateRegion z (Box d (10 * T + r)) →
        (∀ j : Fin d, (b j - a j).natAbs ≤ 12 * r) →
        ∃ (ha : a ∈ translateRegion z (Box d (200 * T))) (hb : b ∈ translateRegion z (Box d (200 * T))),
          c_link ≤ (regionGraph (translateRegion z (Box d (200 * T)))).fkEventProb freePartition p_plus q
            (fun ω => (regionGraph (translateRegion z (Box d (200 * T)))).connRel freePartition ω ⟨a, ha⟩ ⟨b, hb⟩)) :
    let m_lo : ℕ := b₁ + (b₂ - b₁) / 4
    let m_hi : ℕ := b₂ - (b₂ - b₁) / 4
    let K_rad : ℕ := (m_hi - m_lo) / (1000 * T) + 1
    let radii : Finset ℕ := (Finset.range K_rad).image fun i => m_lo + i * (1000 * T)
    let midEdges : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} :=
      Finset.univ.filter fun e => e.1 ∈ annEdges d b₁ b₂
    let C_D := chargeCD d D q u c_link
    let ov : ℕ := 2 * d * 401 ^ (d - 1)
    let G_R := regionGraph (Box d R_ext)
    let ξ_R := wiredPartition (Box d R_ext)
    let G_mid (_η_mid : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) := subEdgeGraph G_R midEdges
    let ξ_mid (η_mid : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) := extPartition G_R ξ_R midEdges η_mid
    let covAt (z : Site d) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) : Prop :=
      ∃ w ∈ translateRegion z (Box d (10 * T)),
        ∃ hwN : translateRegion w (Box d N) ⊆ Box d R_ext,
        (((translateRegion w (Box d r)).filter fun a =>
          @Decidable.decide (hasArmAt w a N hwN ω) (Classical.propDecidable _) = true).card : ℝ) <
        u * ((translateRegion w (Box d r)).card : ℝ)
    let m0Fn (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) : ℝ :=
      ((crossCount h01.le (resAnnCfg (by omega : b₁ ≤ R_ext) ω) +
        crossCount h23.le (resAnnCfg (by omega : a₁ ≤ R_ext) ω) : ℕ) : ℝ)
    let fFn (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) : ℝ :=
      parentMarkF h01.le h12.le h23.le (resAnnCfg (by omega : a₁ ≤ R_ext) ω)
    let exFn (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) : ℝ :=
      ((crossCount (by omega : a₀ ≤ a₁) (resAnnCfg (by omega : a₁ ≤ R_ext) ω) - 1 : ℕ) : ℝ)
    ∀ (η_mid : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) (t : ℝ), t ∈ Set.Icc p_plus p₁ →
      (G_mid η_mid).fkExpect (ξ_mid η_mid) t q (fun ω₁ => exFn (spliceCfg midEdges ω₁ η_mid)) ≤
      m0Fn η_mid / (D : ℝ) +
      (C_D * (ov : ℝ) / (K_rad : ℝ)) *
        (∑ e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges},
          (G_mid η_mid).fkCov (ξ_mid η_mid) t q
            (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e = true then 1 else 0)) +
      (C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ)) *
        ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
          (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid)) := by
  classical
  intro m_lo m_hi K_rad radii midEdges C_D ov G_R ξ_R G_mid ξ_mid covAt m0Fn fFn exFn
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hlen : 0 < p₁ - p_plus := sub_pos.mpr hpp₁
  have hCD_nn : 0 ≤ C_D := chargeCD_nonneg d D hq hu_pos hclink_pos
  have hK_pos : 0 < K_rad := Nat.succ_pos _
  have hK_card : radii.card = K_rad := by
    rw [Finset.card_image_of_injective _ (fun i j hij => by nlinarith [hT]),
      Finset.card_range]
  have hr_bounds : ∀ r₀ ∈ radii, b₁ + 1000 * T ≤ r₀ ∧ r₀ + 1000 * T ≤ b₂ := fun r₀ hr₀ => by
    rcases Finset.mem_image.mp hr₀ with ⟨i, hi, rfl⟩
    have hi_lt : i < K_rad := Finset.mem_range.mp hi
    have hmul : i * (1000 * T) ≤ m_hi - m_lo := by
      have : i ≤ (m_hi - m_lo) / (1000 * T) := by dsimp only [K_rad] at hi_lt; omega
      exact (Nat.mul_le_mul_right _ this).trans (Nat.div_mul_le_self _ _)
    dsimp only [m_lo, m_hi] at hmul ⊢; constructor <;> omega
  have hr_sep : ∀ r₁ ∈ radii, ∀ r₂ ∈ radii, r₁ ≠ r₂ →
      1000 * T ≤ (r₁ : ℤ) - (r₂ : ℤ) ∨ 1000 * T ≤ (r₂ : ℤ) - (r₁ : ℤ) := by
    intro r₁ h1 r₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hij with h | h
    · right; have : i + 1 ≤ j := h; push_cast; nlinarith
    · left; have : j + 1 ≤ i := h; push_cast; nlinarith
  have hz_strict : ∀ r₀ ∈ radii, ∀ z ∈ surfaceMesh d r₀ T,
      ∀ x ∈ translateRegion z (Box d (200 * T)), x ∈ Box d b₂ ∧ x ∉ Box d b₁ := by
    intro r₀ hr₀ z hz x hx
    have hrb := hr_bounds r₀ hr₀
    have hzB := (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hz).1).1
    have hzbd := (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hz).1).2
    constructor
    · rw [mem_Box_iff]; intro j
      have h1 := mem_Box_iff.mp hzB j
      have h2 := mem_Box_iff.mp (mem_translateRegion_iff.mp hx) j
      simp only [Pi.sub_apply] at h2; omega
    · intro hin; obtain ⟨j, hj | hj⟩ := hzbd <;>
        have h1 := mem_Box_iff.mp (mem_translateRegion_iff.mp hx) j <;>
        have h2 := mem_Box_iff.mp hin j <;> simp only [Pi.sub_apply] at h1 <;> omega
  let testCubes (r₀ : ℕ) (z : Site d) : Finset (Site d) :=
    insert z ((surfaceMesh d r₀ T).filter fun w => meshAdj (r₀ := r₀) (T := T) z w)
  -- Helper: every mark in `sideMarks` is internally connected in `annGraph d a₀ a₁`.
  have hmark_int_conn : ∀ (ωa : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) m,
      m ∈ sideMarks h01.le h12.le h23.le ωa →
      ∀ u ∈ markVerts m, ∀ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa u v := by
    intro ωa m hm u hu v hv
    unfold sideMarks at hm; rcases Finset.mem_union.mp hm with hl | hr
    · rcases Finset.mem_image.mp hl with ⟨C, hC, rfl⟩
      rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
      have hcr := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Finset.mem_filter.mp hu').2) (Finset.mem_filter.mp hv').2
      have hliftL : ∀ (a b : {w : Site d // w ∈ Box d b₁}),
          (annGraph d a₀ b₁).connRel freePartition (fun e => ωa ⟨e.1, annEdges_mono le_rfl (by omega) e.2⟩) a b →
          (annGraph d a₀ a₁).connRel freePartition ωa ⟨a.1, Box_subset_Box_lat (by omega) a.2⟩ ⟨b.1, Box_subset_Box_lat (by omega) b.2⟩ := by
        intro a b hab; induction hab with
        | rel p r hpr =>
          rcases hpr with rfl | ⟨e, he, hend⟩; exact Relation.EqvGen.refl _
          refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, annEdges_mono le_rfl (by omega) e.2⟩, he, ?_⟩)
          rcases hend with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h1'),
              Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h2')⟩
          · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h1'),
              Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d b₁} => z.1) h2')⟩
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
      exact hliftL u' v' hcr
    · rcases Finset.mem_image.mp hr with ⟨C, hC, rfl⟩
      rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
      have hcr := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
      have hliftR : ∀ (a b : {w : Site d // w ∈ Box d a₁}),
          (annGraph d b₂ a₁).connRel freePartition (fun e => ωa ⟨e.1, annEdges_mono (by omega) le_rfl e.2⟩) a b →
          (annGraph d a₀ a₁).connRel freePartition ωa a b := by
        intro a b hab; induction hab with
        | rel p r hpr =>
          rcases hpr with rfl | ⟨e, he, hend⟩; exact Relation.EqvGen.refl _
          refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, annEdges_mono (by omega) le_rfl e.2⟩, he, ?_⟩)
          rcases hend with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁} => z.1) h1'),
              Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁} => z.1) h2')⟩
          · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁} => z.1) h1'),
              Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁} => z.1) h2')⟩
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
      exact hliftR u v hcr
  have hcls_eq_of_conn : ∀ (ωa : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) m₁ m₂,
      m₁ ∈ sideMarks h01.le h12.le h23.le ωa → m₂ ∈ sideMarks h01.le h12.le h23.le ωa →
      (∃ u ∈ markVerts m₁, ∃ v ∈ markVerts m₂, (annGraph d a₀ a₁).connRel freePartition ωa u v) →
      parentMarkClass h01.le h12.le h23.le ωa m₁ = parentMarkClass h01.le h12.le h23.le ωa m₂ := by
    intro ωa m₁ m₂ hm1 hm2 ⟨u1, hu1, u2, hu2, h12c⟩
    ext m'; unfold parentMarkClass; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hm', a, ha, b, hb, hab⟩
      exact ⟨hm', u2, hu2, b, hb, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h12c)
        (Relation.EqvGen.trans _ _ _ (hmark_int_conn ωa m₁ hm1 u1 hu1 a ha) hab)⟩
    · rintro ⟨hm', a, ha, b, hb, hab⟩
      exact ⟨hm', u1, hu1, b, hb, Relation.EqvGen.trans _ _ _ h12c
        (Relation.EqvGen.trans _ _ _ (hmark_int_conn ωa m₂ hm2 u2 hu2 a ha) hab)⟩
  -- Helper: deterministic mesh excess bound averaged over `r₀ ∈ radii`.
  have hdet_avg : ∀ ω,
      let ωa := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) ω
      let marks := sideMarks h01.le h12.le h23.le ωa
      let isM (a : Site d) : Prop :=
        ∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
          (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v
      let classes := marks.image (parentMarkClass h01.le h12.le h23.le ωa)
      let isDef (r₀ : ℕ) (z : Site d) (C : Finset _) : Prop :=
        C.card ≤ D ∧
        (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
          ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) ∧
        ((∃ w ∈ translateRegion z (Box d (10 * T)),
            (((translateRegion w (Box d r)).filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true).card : ℝ) <
            u * ((translateRegion w (Box d r)).card : ℝ)) ∨
         ∃ c ∈ testCubes r₀ z,
           let Tc := translateRegion c (Box d (2 * T))
           let mk := Tc.filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true
           let inC := Tc.filter fun a => @Decidable.decide
             (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
               (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
           2 * inC.card ≤ mk.card)
      exFn ω ≤ m0Fn ω / (D : ℝ) +
      (1 / (K_rad : ℝ)) * ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
        ((classes.filter fun C => @Decidable.decide (isDef r₀ z C) (Classical.propDecidable _) = true).card : ℝ) := by
    intro ω ωa marks isM classes isDef
    have hper_r : ∀ r₀ ∈ radii, exFn ω ≤ m0Fn ω / (D : ℝ) + ∑ z ∈ surfaceMesh d r₀ T,
        ((classes.filter fun C => @Decidable.decide (isDef r₀ z C) (Classical.propDecidable _) = true).card : ℝ) := fun r₀ hr₀ => by
      let ωa := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) ω
      let marks := sideMarks h01.le h12.le h23.le ωa
      let allClasses := marks.image (parentMarkClass h01.le h12.le h23.le ωa)
      let isCross (C : Finset (Finset {x : Site d // x ∈ Box d a₁} ⊕ Finset {x : Site d // x ∈ Box d a₁})) : Prop :=
        ∃ x : {x : Site d // x ∈ Box d a₁}, x.1 ∈ innerBoundary (Box d a₀) ∧
        ∃ y : {y : Site d // y ∈ Box d a₁}, y.1 ∈ innerBoundary (Box d a₁) ∧
          (annGraph d a₀ a₁).connRel freePartition ωa x y ∧
          ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa x v
      let smallC := allClasses.filter fun C => C.card ≤ D ∧ isCross C
      let bigC := allClasses.filter fun C => D < C.card
      have hm_eq : (marks.card : ℝ) = m0Fn ω := by
        dsimp only [marks, m0Fn]; rw [sideMarks_card]; rfl
      have hM_le : crossCount (by omega : a₀ ≤ a₁) ωa ≤ smallC.card + bigC.card := by
        let inner : Finset {x : Site d // x ∈ Box d a₁} :=
          (innerBoundary (Box d a₀)).attach.image fun x =>
            ⟨x.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x.2).1⟩
        let hitsOuter (x : {x : Site d // x ∈ Box d a₁}) : Prop :=
          ∃ y : {w : Site d // w ∈ Box d a₁}, y.1 ∈ innerBoundary (Box d a₁) ∧
            (annGraph d a₀ a₁).connRel freePartition ωa x y
        let cls (x : {x : Site d // x ∈ Box d a₁}) : Finset {w : Site d // w ∈ Box d a₁} :=
          Finset.univ.filter fun w => (annGraph d a₀ a₁).connRel freePartition ωa x w
        let S_cross := (inner.filter hitsOuter).image cls
        let toVertCls (P : Finset (Finset {x : Site d // x ∈ Box d a₁} ⊕ Finset {x : Site d // x ∈ Box d a₁})) :
            Finset {w : Site d // w ∈ Box d a₁} :=
          if h : ∃ m ∈ P, ∃ u ∈ markVerts m, True then cls h.choose_spec.2.choose else ∅
        have hsub : S_cross ⊆ (smallC ∪ bigC).image toVertCls := by
          intro C hC; rcases Finset.mem_image.mp hC with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨x0, _, rfl⟩
          obtain ⟨y, hyb, hcr⟩ := (Finset.mem_filter.mp hx).2
          obtain ⟨⟨w, hwb, hcrL⟩, _⟩ := walk_crossing_has_side_marks h01 h12 h23 ωa x0.2 hyb hcr
          let m_L : Finset {x : Site d // x ∈ Box d a₁} := (Finset.univ.filter fun v : {v : Site d // v ∈ Box d b₁} =>
            (annGraph d a₀ b₁).connRel freePartition
              (fun e => ωa ⟨e.1, annEdges_mono le_rfl (by omega) e.2⟩)
              ⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩ v).image
            fun v => ⟨v.1, Box_subset_Box_lat (by omega) v.2⟩
          let m : Finset {x : Site d // x ∈ Box d a₁} ⊕ Finset {x : Site d // x ∈ Box d a₁} := Sum.inl m_L
          have hm_mem : m ∈ marks := by
            unfold marks sideMarks; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m_L, ?_, rfl⟩)
            unfold sideLeftClasses; refine Finset.mem_image.mpr ⟨⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩,
              (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
                ⟨Finset.mem_image.mpr ⟨x0, Finset.mem_attach _ _, rfl⟩, ⟨w, hwb, hcrL⟩⟩, rfl⟩
          let P := parentMarkClass h01.le h12.le h23.le ωa m
          have hx_in_m : (⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩ : {x // x ∈ Box d a₁}) ∈ markVerts m :=
            Finset.mem_image.mpr ⟨⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩, rfl⟩
          have hm_in_P : m ∈ P := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨hm_mem,
            ⟨⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩, hx_in_m,
             ⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩, hx_in_m, Relation.EqvGen.refl _⟩⟩
          have hP_cross : isCross P :=
            ⟨⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩, x0.2, y, hyb, hcr, m, hm_in_P,
             ⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩, hx_in_m, Relation.EqvGen.refl _⟩
          have hP_in : P ∈ smallC ∪ bigC := by
            by_cases hle : P.card ≤ D
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hm_mem, hle, hP_cross⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hm_mem, by omega⟩)
          refine Finset.mem_image.mpr ⟨P, hP_in, ?_⟩
          have hex : ∃ m' ∈ P, ∃ u ∈ markVerts m', True := ⟨m, hm_in_P, _, hx_in_m, trivial⟩
          dsimp only [toVertCls]; rw [dif_pos hex]
          have hsame_u : (annGraph d a₀ a₁).connRel freePartition ωa hex.choose_spec.2.choose
              ⟨x0.1, Box_subset_Box_lat (by omega) (Finset.mem_filter.mp x0.2).1⟩ := by
            obtain ⟨hm'm2, w1, hw1, w2, hw2, hcr2⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hex.choose_spec.1
            exact Relation.EqvGen.trans _ _ _
              (hmark_int_conn ωa hex.choose hm'm2 hex.choose_spec.2.choose hex.choose_spec.2.choose_spec.1 w2 hw2)
              (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hcr2) (hmark_int_conn ωa m hm_mem w1 hw1 _ hx_in_m))
          ext z; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hz => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hsame_u) hz,
                 fun hz => Relation.EqvGen.trans _ _ _ hsame_u hz⟩
        calc crossCount (by omega : a₀ ≤ a₁) ωa = S_cross.card := by
              unfold crossCount; dsimp only; congr 1; ext C; simp [S_cross, cls, inner, hitsOuter]
          _ ≤ ((smallC ∪ bigC).image toVertCls).card := Finset.card_le_card hsub
          _ ≤ (smallC ∪ bigC).card := Finset.card_image_le
          _ ≤ smallC.card + bigC.card := Finset.card_union_le _ _
      have hbig_wt : D * bigC.card ≤ marks.card := by
        have hdisj : Set.PairwiseDisjoint (bigC : Set (Finset (Finset {x : Site d // x ∈ Box d a₁} ⊕ Finset {x : Site d // x ∈ Box d a₁}))) id := by
          intro C₁ h₁ C₂ h₂ hne
          rcases Finset.mem_image.mp (Finset.mem_filter.mp h₁).1 with ⟨m₁, hm₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp h₂).1 with ⟨m₂, hm₂, rfl⟩
          exact Finset.disjoint_left.mpr fun m hm1 hm2 => by
            apply hne
            have h1' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm1
            have h2' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm2
            exact (hcls_eq_of_conn ωa m₁ m hm₁ h1'.1 h1'.2).trans
              (hcls_eq_of_conn ωa m₂ m hm₂ h2'.1 h2'.2).symm
        have hsum_le : ∑ C ∈ bigC, C.card ≤ marks.card := by
          have hsub : bigC.biUnion id ⊆ marks := fun m hm => by
            rcases Finset.mem_biUnion.mp hm with ⟨C, hC, hmC⟩
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hC).1 with ⟨_, _, rfl⟩
            exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hmC).1
          calc ∑ C ∈ bigC, C.card = ∑ C ∈ bigC, (id C).card := rfl
            _ = (bigC.biUnion id).card := (Finset.card_biUnion hdisj).symm
            _ ≤ marks.card := Finset.card_le_card hsub
        calc D * bigC.card = ∑ _C ∈ bigC, D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ C ∈ bigC, C.card := Finset.sum_le_sum fun C hC => (Finset.mem_filter.mp hC).2.le
          _ ≤ marks.card := hsum_le
      have hrb := hr_bounds r₀ hr₀
      have hcross_le := surfaceMesh_excess_bound (d := d) (r₀ := r₀) (T := T) (D := D) (m₀ := marks.card)
        (M := crossCount (by omega : a₀ ≤ a₁) ωa) hd hT (by omega) hD smallC bigC hM_le hbig_wt
        (fun z C =>
          (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
            ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) ∧
          ((∃ w ∈ translateRegion z (Box d (10 * T)),
              (((translateRegion w (Box d r)).filter fun a => @Decidable.decide
                (∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
                  (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true).card : ℝ) <
              u * ((translateRegion w (Box d r)).card : ℝ)) ∨
           ∃ c ∈ testCubes r₀ z,
             let Tc := translateRegion c (Box d (2 * T))
             let mk := Tc.filter fun a => @Decidable.decide
               (∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
                 (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
             let inC := Tc.filter fun a => @Decidable.decide
               (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
                 (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
             2 * inC.card ≤ mk.card))
        (fun z C => ∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
          ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v)
        (fun _ c C =>
          let Tc := translateRegion c (Box d (2 * T))
          let mk := Tc.filter fun a => @Decidable.decide
            (∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
              (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
          let inC := Tc.filter fun a => @Decidable.decide
            (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
              (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
          mk.card < 2 * inC.card)
        (fun z c C₁ C₂ hC₁ hC₂ hm1 hm2 => by
          by_contra hne
          let Tc := translateRegion c (Box d (2 * T))
          let mk := Tc.filter fun a => @Decidable.decide
            (∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
              (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
          let in1 := Tc.filter fun a => @Decidable.decide
            (∃ ha : a ∈ Box d a₁, ∃ m ∈ C₁, ∃ v ∈ markVerts m,
              (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
          let in2 := Tc.filter fun a => @Decidable.decide
            (∃ ha : a ∈ Box d a₁, ∃ m ∈ C₂, ∃ v ∈ markVerts m,
              (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
          have hsub1 : in1 ⊆ mk := fun a ha => by
            rcases Finset.mem_filter.mp ha with ⟨haT, hcond⟩
            obtain ⟨ha1, m, hmC, v, hv, hcr⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hcond
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1 with ⟨_, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨haT, @decide_eq_true _ (Classical.propDecidable _)
              ⟨ha1, m, ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hmC).1, v, hv, hcr⟩⟩
          have hsub2 : in2 ⊆ mk := fun a ha => by
            rcases Finset.mem_filter.mp ha with ⟨haT, hcond⟩
            obtain ⟨ha1, m, hmC, v, hv, hcr⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hcond
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1 with ⟨_, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨haT, @decide_eq_true _ (Classical.propDecidable _)
              ⟨ha1, m, ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hmC).1, v, hv, hcr⟩⟩
          have hdisj12 : Disjoint in1 in2 := Finset.disjoint_left.mpr fun a h1 h2 => by
            obtain ⟨_, m₁, hm1C, v₁, hv1, hc1⟩ := @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp h1).2
            obtain ⟨_, m₂, hm2C, v₂, hv2, hc2⟩ := @of_decide_eq_true _ (Classical.propDecidable _) (Finset.mem_filter.mp h2).2
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1 with ⟨p₁, hp₁, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1 with ⟨p₂, hp₂, rfl⟩
            have h1' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm1C
            have h2' := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hm2C
            have h12 : (annGraph d a₀ a₁).connRel freePartition ωa v₁ v₂ :=
              Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hc1) hc2
            exact hne ((hcls_eq_of_conn ωa p₁ m₁ hp₁ h1'.1 h1'.2).trans
              ((hcls_eq_of_conn ωa m₁ m₂ h1'.1 h2'.1 ⟨v₁, hv1, v₂, hv2, h12⟩).trans
                (hcls_eq_of_conn ωa p₂ m₂ hp₂ h2'.1 h2'.2).symm))
          have hsum := (Finset.card_union_of_disjoint hdisj12).symm.trans_le (Finset.card_le_card (Finset.union_subset hsub1 hsub2))
          linarith)
        (fun z _ C _ htouch hnd c hc => by
          let isM (a : Site d) : Prop :=
            ∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
              (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v
          have hc_mem : c ∈ testCubes r₀ z := by
            rcases hc with rfl | hadj
            · exact Finset.mem_insert_self c _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hadj.2.1, hadj⟩)
          have hnot_bad : ¬ ∃ c' ∈ testCubes r₀ z,
              let Tc := translateRegion c' (Box d (2 * T))
              let mk := Tc.filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true
              let inC := Tc.filter fun a => @Decidable.decide
                (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
                  (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
              2 * inC.card ≤ mk.card := fun hex => hnd ⟨htouch, Or.inr hex⟩
          exact lt_of_not_ge (fun hle => hnot_bad ⟨c, hc_mem, hle⟩))
        (fun z _ c _ C _ hmaj => by
          have hne : (translateRegion c (Box d (2 * T)) |>.filter fun a => @Decidable.decide
              (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
                (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨a, ha⟩ := hne
          rcases Finset.mem_filter.mp ha with ⟨haT, hcond⟩
          refine ⟨a, translateBox_sub_translateBox (fun j => by simp; omega) haT,
            @of_decide_eq_true _ (Classical.propDecidable _) hcond⟩)
        (fun C hC => by
          obtain ⟨x, hx0, y, hy1, hxy, m, hmC, v, hv, hxv⟩ := (Finset.mem_filter.mp hC).2.2
          rcases hr_bounds r₀ hr₀ with ⟨hr1', hr2'⟩
          obtain ⟨w, hwr, hxw⟩ := crossing_meets_sphere
            (Nat.le_of_lt (lt_of_lt_of_le h01 (by omega : b₁ ≤ r₀)))
            (Nat.le_of_lt (lt_of_le_of_lt (by omega : r₀ ≤ b₂) h23)) ωa hx0 hy1 hxy
          obtain ⟨z, hz, hdist⟩ := surfaceMesh_cover hT (by omega) hwr
          refine ⟨z, hz, w.1, ?_, w.2, m, hmC, v, hv, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxw) hxv⟩
          rw [mem_translateRegion_iff, mem_Box_iff]; intro j
          have hj := hdist j; simp only [Pi.sub_apply] at hj ⊢; omega)
      rw [hm_eq] at hcross_le
      refine hcross_le.trans (add_le_add_right (Finset.sum_le_sum fun z _ => Nat.cast_le.mpr (Finset.card_le_card fun C hC => by
        rcases Finset.mem_filter.mp hC with ⟨hCs, hdef⟩
        have hCs' := Finset.mem_filter.mp hCs
        have hdef' : (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
              ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) ∧
            ((∃ w ∈ translateRegion z (Box d (10 * T)),
                (((translateRegion w (Box d r)).filter fun a => @Decidable.decide
                  (∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
                    (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true).card : ℝ) <
                u * ((translateRegion w (Box d r)).card : ℝ)) ∨
             ∃ c ∈ testCubes r₀ z,
               let Tc := translateRegion c (Box d (2 * T))
               let mk := Tc.filter fun a => @Decidable.decide
                 (∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
                   (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
               let inC := Tc.filter fun a => @Decidable.decide
                 (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
                   (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
               2 * inC.card ≤ mk.card) :=
          @of_decide_eq_true _ (Classical.propDecidable _) hdef
        refine Finset.mem_filter.mpr ⟨hCs'.1, ?_⟩
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨hCs'.2.1, hdef'.1, hdef'.2⟩)) _)
    have hsum := Finset.sum_le_sum hper_r
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hK_card, nsmul_eq_mul, nsmul_eq_mul] at hsum
    have hKr : (0 : ℝ) < (K_rad : ℝ) := by exact_mod_cast hK_pos
    calc exFn ω = (1 / (K_rad : ℝ)) * ((K_rad : ℝ) * exFn ω) := by field_simp [hKr.ne']
      _ ≤ (1 / (K_rad : ℝ)) * ((K_rad : ℝ) * (m0Fn ω / (D : ℝ)) + ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
            ((classes.filter fun C => @Decidable.decide (isDef r₀ z C) (Classical.propDecidable _) = true).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = m0Fn ω / (D : ℝ) + (1 / (K_rad : ℝ)) * ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
            ((classes.filter fun C => @Decidable.decide (isDef r₀ z C) (Classical.propDecidable _) = true).card : ℝ) := by
          field_simp [hKr.ne']
  -- Integrate `local_charge_annulus` + `fkCov_tower_le_inc` + `surfaceMesh_overlap_radii` + `fk_russo_integrated`!
  have hmid_step : ∀ (η_mid : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) (t : ℝ), t ∈ Set.Icc p_plus p₁ →
      (G_mid η_mid).fkExpect (ξ_mid η_mid) t q (fun ω₁ => exFn (spliceCfg midEdges ω₁ η_mid)) ≤
      m0Fn η_mid / (D : ℝ) +
      (C_D * (ov : ℝ) / (K_rad : ℝ)) *
        (∑ e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges},
          (G_mid η_mid).fkCov (ξ_mid η_mid) t q
            (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e = true then 1 else 0)) +
      (C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ)) *
        ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
          (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid)) := by
    intro η_mid t ht
    have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hp₀0 hp₀p) ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hp₁1
    have hcov_sum : ∀ r₀ ∈ radii, ∀ z ∈ surfaceMesh d r₀ T,
        let H_e : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} :=
          Finset.univ.filter fun e => e.1 ∈ inducedEdges (translateRegion z (Box d (200 * T)))
        let H_e' : Finset {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges} :=
          Finset.univ.filter fun e => e.1 ∈ H_e
        (G_mid η_mid).fkExpect (ξ_mid η_mid) t q (fun ω₁ =>
          let ω := spliceCfg midEdges ω₁ η_mid
          let ωa := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) ω
          let marks := sideMarks h01.le h12.le h23.le ωa
          let isM (a : Site d) : Prop :=
            ∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
              (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v
          let classes := marks.image (parentMarkClass h01.le h12.le h23.le ωa)
          ((classes.filter fun C => @Decidable.decide
            (C.card ≤ D ∧
             (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
               ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) ∧
             ((∃ w ∈ translateRegion z (Box d (10 * T)),
                 (((translateRegion w (Box d r)).filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true).card : ℝ) <
                 u * ((translateRegion w (Box d r)).card : ℝ)) ∨
              ∃ c ∈ testCubes r₀ z,
                let Tc := translateRegion c (Box d (2 * T))
                let mk := Tc.filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true
                let inC := Tc.filter fun a => @Decidable.decide
                  (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
                    (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
                2 * inC.card ≤ mk.card)) (Classical.propDecidable _) = true).card : ℝ)) ≤
        C_D * (∑ e : {e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges} // e ∈ H_e'},
          (G_mid η_mid).fkCov (ξ_mid η_mid) t q
            (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e.1 = true then 1 else 0)) +
        C_D * ((Box d a₁).card : ℝ) *
          (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid)) := by
      intro r₀ hr₀ z hz H_e H_e'
      have hH_sub_mid : H_e ⊆ midEdges := fun e he =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, inducedEdges_in_annEdges (hz_strict r₀ hr₀ z hz) (Finset.mem_filter.mp he).2⟩
      have hnest := condResamp_nested_expect G_R ξ_R hH_sub_mid ht0 ht1 hq0 η_mid
      let defZ (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) : ℝ :=
        let ωa := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) ω
        let marks := sideMarks h01.le h12.le h23.le ωa
        let isM (a : Site d) : Prop :=
          ∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
            (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v
        let classes := marks.image (parentMarkClass h01.le h12.le h23.le ωa)
        ((classes.filter fun C => @Decidable.decide
          (C.card ≤ D ∧
           (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
             ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) ∧
           ((∃ w ∈ translateRegion z (Box d (10 * T)),
               (((translateRegion w (Box d r)).filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true).card : ℝ) <
               u * ((translateRegion w (Box d r)).card : ℝ)) ∨
            ∃ c ∈ testCubes r₀ z,
              let Tc := translateRegion c (Box d (2 * T))
              let mk := Tc.filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true
              let inC := Tc.filter fun a => @Decidable.decide
                (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
                  (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
              2 * inC.card ≤ mk.card)) (Classical.propDecidable _) = true).card : ℝ)
      have htest_card : 1 ≤ (testCubes r₀ z).card ∧ (testCubes r₀ z).card ≤ 2 * d + 1 :=
        ⟨Finset.card_pos.mpr ⟨z, Finset.mem_insert_self z _⟩,
         (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
           (meshAdj_nbrs_card_le hT (by have := hr_bounds r₀ hr₀; omega)) 1)⟩
      have htest_in : ∀ c ∈ testCubes r₀ z, translateRegion c (Box d (2 * T)) ⊆ translateRegion z (Box d (10 * T)) :=
        fun c hc x hx => by
          rw [mem_translateRegion_iff, mem_Box_iff] at hx ⊢; intro j
          have h1 := hx j; simp only [Pi.sub_apply] at h1 ⊢
          rcases Finset.mem_insert.mp hc with rfl | hadj
          · omega
          · have h2 := meshAdj_dist_le hT (by have := hr_bounds r₀ hr₀; omega) (Finset.mem_filter.mp hadj).2 j
            omega
      have hf_inc : IsIncreasing (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) := fun ω₁ ω₂ hle =>
        parentMarkF_mono_mid h01.le h12.le h23.le
          (fun e he => by
            dsimp only [resAnnCfg, spliceCfg]
            rw [dif_neg (fun hm => he (by simpa [midEdges] using hm)),
                dif_neg (fun hm => he (by simpa [midEdges] using hm))])
          (fun e he => by
            dsimp only [resAnnCfg, spliceCfg] at he ⊢; split_ifs at he ⊢ with hm
            · exact hle ⟨⟨e.1, inducedEdges_mono (Box_subset_Box_lat (by omega)) (annEdges_sub_Box le_rfl e.2)⟩, hm⟩ he
            · exact he)
      have hcov_tower := fun e : {e // e ∈ H_e'} =>
        fkCov_tower_le_inc (G_mid η_mid) (ξ_mid η_mid) H_e' ht0 ht1 hq
          (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e.1 = true then 1 else 0)
          hf_inc (fun ω₁ ω₂ hle => by
            dsimp only
            by_cases h1 : ω₁ e.1 = true
            · rw [if_pos h1, if_pos (hle e.1 h1)]
            · rw [if_neg h1]; split_ifs <;> norm_num)
      -- Pointwise call to `local_charge_annulus` + `hcov_tower` + `condResamp_nested_expect`.
      have hloc_all : ∀ ω₁, (subEdgeGraph (G_mid η_mid) H_e').fkExpect (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
            (fun ω₂ =>
              let ω := spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid
              let ωa := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) ω
              let marks := sideMarks h01.le h12.le h23.le ωa
              let isM (a : Site d) : Prop :=
                ∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
                  (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v
              let classes := marks.image (parentMarkClass h01.le h12.le h23.le ωa)
              ((classes.filter fun C => @Decidable.decide
                (C.card ≤ D ∧
                 (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
                   ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) ∧
                 ((∃ w ∈ translateRegion z (Box d (10 * T)),
                     (((translateRegion w (Box d r)).filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true).card : ℝ) <
                     u * ((translateRegion w (Box d r)).card : ℝ)) ∨
                  ∃ c ∈ testCubes r₀ z,
                    let Tc := translateRegion c (Box d (2 * T))
                    let mk := Tc.filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true
                    let inC := Tc.filter fun a => @Decidable.decide
                      (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
                        (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
                    2 * inC.card ≤ mk.card)) (Classical.propDecidable _) = true).card : ℝ)) ≤
          C_D * (∑ e : {e // e ∈ H_e'}, (subEdgeGraph (G_mid η_mid) H_e').fkCov
            (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
            (fun ω₂ => fFn (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid))
            (fun ω₂ => if ω₂ e = true then 1 else 0)) +
          C_D * ((Box d a₁).card : ℝ) * (subEdgeGraph (G_mid η_mid) H_e').fkEventProb
            (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
            (fun ω₂ => covAt z (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid)) := by
        intro ω₁
        have hlc := local_charge_annulus hd hT hD h01 h12 h23 h2aN h3R hr1 hrT hq ht0 ht1 hu_pos hclink_pos
          hsmall_r (hz_strict r₀ hr₀ z hz) (testCubes r₀ z) htest_card htest_in
          (fun a b ha hb hdist => by
            obtain ⟨haH, hbH, hfl⟩ := hfree_link z (hz_strict r₀ hr₀ z hz) a b ha hb hdist
            refine ⟨haH, hbH, hfl.trans ((regionGraph _).fkEventProb_mono_param le_rfl
              (lt_of_lt_of_le hp₀0 hp₀p).le ht.1 ht1.le hq fun ω₁' ω₂' hle hcr =>
                connRel_mono_cfg _ freePartition hle hcr)⟩)
          (spliceCfg midEdges ω₁ η_mid)
        let eEq : {e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges} // e ∈ H_e'} ≃
            {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e} :=
          { toFun := fun e => ⟨e.1.1, (Finset.mem_filter.mp e.2).2⟩
            invFun := fun e => ⟨⟨e.1, hH_sub_mid e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        have hprob_tr : ∀ ω₂, (subEdgeGraph (G_mid η_mid) H_e').fkProb (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q ω₂ =
            (subEdgeGraph G_R H_e).fkProb (extPartition G_R ξ_R H_e (spliceCfg midEdges ω₁ η_mid)) t q (fun e => ω₂ (eEq.symm e)) :=
          fun ω₂ => subEdgeGraph_nested_fkProb_eq G_R ξ_R hH_sub_mid hq0 η_mid ω₁ ω₂
        have hsp_eq : ∀ ω₂, spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid =
            spliceCfg H_e (fun e => ω₂ (eEq.symm e)) (spliceCfg midEdges ω₁ η_mid) := fun ω₂ =>
          funext fun e => by
            dsimp only [spliceCfg]
            by_cases h1 : e ∈ H_e
            · have hm : e ∈ midEdges := hH_sub_mid h1
              have h2 : (⟨e, hm⟩ : {e // e ∈ midEdges}) ∈ H_e' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
              rw [dif_pos hm, dif_pos h2, dif_pos h1]; rfl
            · rw [dif_neg h1]
              by_cases hm : e ∈ midEdges
              · have h2 : (⟨e, hm⟩ : {e // e ∈ midEdges}) ∉ H_e' := fun hh => h1 (Finset.mem_filter.mp hh).2
                rw [dif_pos hm, dif_neg h2, dif_pos hm]
              · rw [dif_neg hm, dif_neg hm]
        have hexp_tr : ∀ g : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e} → ℝ,
            (subEdgeGraph (G_mid η_mid) H_e').fkExpect (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q (fun ω₂ => g (fun e => ω₂ (eEq.symm e))) =
            (subEdgeGraph G_R H_e).fkExpect (extPartition G_R ξ_R H_e (spliceCfg midEdges ω₁ η_mid)) t q g := fun g => by
          unfold fkExpect
          exact Finset.sum_bij (fun ω₂ _ => fun e => ω₂ (eEq.symm e))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => funext fun e => by simpa using congrFun h (eEq e))
            (fun ω₀ _ => ⟨fun e => ω₀ (eEq e), Finset.mem_univ _, funext fun e => by simp⟩)
            (fun ω₂ _ => by rw [hprob_tr ω₂])
        have hcov_tr : ∀ (g h : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e} → ℝ),
            (subEdgeGraph (G_mid η_mid) H_e').fkCov (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
              (fun ω₂ => g (fun e => ω₂ (eEq.symm e))) (fun ω₂ => h (fun e => ω₂ (eEq.symm e))) =
            (subEdgeGraph G_R H_e).fkCov (extPartition G_R ξ_R H_e (spliceCfg midEdges ω₁ η_mid)) t q g h := fun g h => by
          unfold fkCov; rw [hexp_tr (fun ω => g ω * h ω), hexp_tr g, hexp_tr h]
        have hsum_cov : (∑ e : {e // e ∈ H_e'}, (subEdgeGraph (G_mid η_mid) H_e').fkCov
              (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
              (fun ω₂ => fFn (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid))
              (fun ω₂ => if ω₂ e = true then 1 else 0)) =
            (∑ e : {e // e ∈ H_e}, (subEdgeGraph G_R H_e).fkCov
              (extPartition G_R ξ_R H_e (spliceCfg midEdges ω₁ η_mid)) t q
              (fun ω₀ => fFn (spliceCfg H_e ω₀ (spliceCfg midEdges ω₁ η_mid)))
              (fun ω₀ => if ω₀ e = true then 1 else 0)) := by
          refine Finset.sum_bij (fun e _ => eEq e) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => eEq.injective h)
            (fun e _ => ⟨eEq.symm e, Finset.mem_univ _, eEq.apply_symm_apply e⟩)
            (fun e _ => ?_)
          simp_rw [hsp_eq]
          have := hcov_tr (fun ω₀ => fFn (spliceCfg H_e ω₀ (spliceCfg midEdges ω₁ η_mid)))
            (fun ω₀ => if ω₀ (eEq e) = true then 1 else 0)
          simpa using this
        have hpr_tr : (subEdgeGraph (G_mid η_mid) H_e').fkEventProb (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
              (fun ω₂ => covAt z (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid)) =
            (subEdgeGraph G_R H_e).fkEventProb (extPartition G_R ξ_R H_e (spliceCfg midEdges ω₁ η_mid)) t q
              (fun ω₀ => covAt z (spliceCfg H_e ω₀ (spliceCfg midEdges ω₁ η_mid))) := by
          simp_rw [hsp_eq]; unfold fkEventProb
          exact Finset.sum_bij (fun ω₂ _ => fun e => ω₂ (eEq.symm e))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => funext fun e => by simpa using congrFun h (eEq e))
            (fun ω₀ _ => ⟨fun e => ω₀ (eEq e), Finset.mem_univ _, funext fun e => by simp⟩)
            (fun ω₂ _ => by rw [hprob_tr ω₂])
        let g0 : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ H_e} → ℝ := fun ω₀ =>
          let ω := spliceCfg H_e ω₀ (spliceCfg midEdges ω₁ η_mid)
          let ωa := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) ω
          let marks := sideMarks h01.le h12.le h23.le (resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) (spliceCfg midEdges ω₁ η_mid))
          let isM (a : Site d) : Prop :=
            ∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
              (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v
          let classes := marks.image (parentMarkClass h01.le h12.le h23.le ωa)
          ((classes.filter fun C => @Decidable.decide
            (C.card ≤ D ∧
             (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
               ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) ∧
             ((∃ w ∈ translateRegion z (Box d (10 * T)),
                 (((translateRegion w (Box d r)).filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true).card : ℝ) <
                 u * ((translateRegion w (Box d r)).card : ℝ)) ∨
              ∃ c ∈ testCubes r₀ z,
                let Tc := translateRegion c (Box d (2 * T))
                let mk := Tc.filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true
                let inC := Tc.filter fun a => @Decidable.decide
                  (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
                    (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
                2 * inC.card ≤ mk.card)) (Classical.propDecidable _) = true).card : ℝ)
        have hLHS_eq : (subEdgeGraph (G_mid η_mid) H_e').fkExpect (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
              (fun ω₂ =>
                let ω := spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid
                let ωa := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) ω
                let marks := sideMarks h01.le h12.le h23.le ωa
                let isM (a : Site d) : Prop :=
                  ∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
                    (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v
                let classes := marks.image (parentMarkClass h01.le h12.le h23.le ωa)
                ((classes.filter fun C => @Decidable.decide
                  (C.card ≤ D ∧
                   (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
                     ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) ∧
                   ((∃ w ∈ translateRegion z (Box d (10 * T)),
                       (((translateRegion w (Box d r)).filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true).card : ℝ) <
                       u * ((translateRegion w (Box d r)).card : ℝ)) ∨
                    ∃ c ∈ testCubes r₀ z,
                      let Tc := translateRegion c (Box d (2 * T))
                      let mk := Tc.filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true
                      let inC := Tc.filter fun a => @Decidable.decide
                        (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
                          (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
                      2 * inC.card ≤ mk.card)) (Classical.propDecidable _) = true).card : ℝ)) =
            (subEdgeGraph G_R H_e).fkExpect (extPartition G_R ξ_R H_e (spliceCfg midEdges ω₁ η_mid)) t q g0 := by
          have heq_f : ∀ ω₂,
              (let ω := spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid
              let ωa := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) ω
              let marks := sideMarks h01.le h12.le h23.le ωa
              let isM (a : Site d) : Prop :=
                ∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
                  (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v
              let classes := marks.image (parentMarkClass h01.le h12.le h23.le ωa)
              ((classes.filter fun C => @Decidable.decide
                (C.card ≤ D ∧
                 (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
                   ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) ∧
                 ((∃ w ∈ translateRegion z (Box d (10 * T)),
                     (((translateRegion w (Box d r)).filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true).card : ℝ) <
                     u * ((translateRegion w (Box d r)).card : ℝ)) ∨
                  ∃ c ∈ testCubes r₀ z,
                    let Tc := translateRegion c (Box d (2 * T))
                    let mk := Tc.filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true
                    let inC := Tc.filter fun a => @Decidable.decide
                      (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
                        (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
                    2 * inC.card ≤ mk.card)) (Classical.propDecidable _) = true).card : ℝ)) =
              g0 (fun e => ω₂ (eEq.symm e)) := fun ω₂ => by
            dsimp only [g0]
            rw [hsp_eq ω₂]
            have hext : ∀ e : {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}, e.1 ∉ annEdges d b₁ b₂ →
                resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) (spliceCfg H_e (fun e => ω₂ (eEq.symm e)) (spliceCfg midEdges ω₁ η_mid)) e =
                resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) (spliceCfg midEdges ω₁ η_mid) e := fun e he => by
              dsimp only [resAnnCfg, spliceCfg]
              exact dite_eq_right (show ¬ (⟨e.1, inducedEdges_mono (Box_subset_Box_lat (by omega : a₁ ≤ R_ext)) (annEdges_sub_Box le_rfl e.2)⟩ :
                  {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) ∈ H_e
                from fun hm => he (inducedEdges_in_annEdges (hz_strict r₀ hr₀ z hz) (Finset.mem_filter.mp hm).2))
            have hsm : sideMarks h01.le h12.le h23.le (resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext)
                  (spliceCfg H_e (fun e => ω₂ (eEq.symm e)) (spliceCfg midEdges ω₁ η_mid))) =
                sideMarks h01.le h12.le h23.le (resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) (spliceCfg midEdges ω₁ η_mid)) := by
              unfold sideMarks
              rw [sideLeftClasses_ext h01.le h12.le h23.le hext, sideRightClasses_ext h01.le h12.le h23.le hext]
            rw [hsm]
          rw [funext heq_f]
          exact hexp_tr g0
        rw [hLHS_eq, hsum_cov, hpr_tr]
        have hmarks_le : (sideMarks h01.le h12.le h23.le (resAnnCfg (by omega : a₁ ≤ R_ext) (spliceCfg midEdges ω₁ η_mid))).card ≤ (Box d a₁).card := by
          rw [sideMarks_card]
          have hcc_bdy : ∀ (p q' : ℕ) (hpq : p ≤ q') (ω' : Config {e : LatticeEdge d // e ∈ annEdges d p q'}),
              crossCount hpq ω' ≤ (innerBoundary (Box d p)).card := fun p q' hpq ω' => by
            unfold crossCount; dsimp only
            have h1 : (((innerBoundary (Box d p)).attach.image fun x =>
                (⟨x.1, Box_subset_Box_lat hpq (Finset.mem_filter.mp x.2).1⟩ : {x : Site d // x ∈ Box d q'})).filter
                (fun x => @Decidable.decide (∃ y : {w : Site d // w ∈ Box d q'}, y.1 ∈ innerBoundary (Box d q') ∧
                  (annGraph d p q').connRel freePartition ω' x y) (Classical.propDecidable _) = true)).card ≤
                (innerBoundary (Box d p)).card :=
              (Finset.card_filter_le _ _).trans (Finset.card_le_card_of_injOn (fun x => x.1)
                (fun x hx => by rcases Finset.mem_image.mp hx with ⟨x0, _, rfl⟩; exact x0.2)
                (fun _ _ _ _ h => Subtype.ext h))
            refine (Finset.card_image_le).trans (le_trans (le_of_eq ?_) h1)
            congr 1
          have hdisj : Disjoint (innerBoundary (Box d a₀)) (innerBoundary (Box d b₂)) := by
            refine Finset.disjoint_left.mpr fun x hxa hxb => ?_
            have hx1 : x ∈ Box d a₀ := (mem_innerBoundary_Box_iff.mp hxa).1
            obtain ⟨_, i, hi⟩ := mem_innerBoundary_Box_iff.mp hxb
            have hx_le := (mem_Box_iff.mp hx1) i
            omega
          calc _ ≤ (innerBoundary (Box d a₀)).card + (innerBoundary (Box d b₂)).card :=
                Nat.add_le_add (hcc_bdy a₀ b₁ h01.le _) (hcc_bdy b₂ a₁ h23.le _)
            _ = (innerBoundary (Box d a₀) ∪ innerBoundary (Box d b₂)).card :=
                (Finset.card_union_of_disjoint hdisj).symm
            _ ≤ (Box d a₁).card := Finset.card_le_card (Finset.union_subset
                (fun x hx => Box_subset_Box_lat (by omega) (mem_innerBoundary_Box_iff.mp hx).1)
                (fun x hx => Box_subset_Box_lat (by omega) (mem_innerBoundary_Box_iff.mp hx).1))
        exact hlc.trans (add_le_add_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmarks_le) hCD_nn)
            ((subEdgeGraph G_R H_e).fkEventProb_nonneg _ ht0.le ht1.le hq0 _)) _)
      have havg : ∑ ω₁ : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges},
            (G_mid η_mid).fkProb (ξ_mid η_mid) t q ω₁ *
              (subEdgeGraph (G_mid η_mid) H_e').fkExpect (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
                (fun ω₂ => defZ (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid)) ≤
          ∑ ω₁ : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges},
            (G_mid η_mid).fkProb (ξ_mid η_mid) t q ω₁ *
              (C_D * (∑ e : {e // e ∈ H_e'}, (subEdgeGraph (G_mid η_mid) H_e').fkCov
                (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
                (fun ω₂ => fFn (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid))
                (fun ω₂ => if ω₂ e = true then 1 else 0)) +
              C_D * ((Box d a₁).card : ℝ) * (subEdgeGraph (G_mid η_mid) H_e').fkEventProb
                (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
                (fun ω₂ => covAt z (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid))) :=
        Finset.sum_le_sum fun ω₁ _ => mul_le_mul_of_nonneg_left (hloc_all ω₁)
          ((G_mid η_mid).fkProb_nonneg (ξ_mid η_mid) ht0.le ht1.le hq0 ω₁)
      change (G_mid η_mid).fkExpect (ξ_mid η_mid) t q (fun ω₁ => defZ (spliceCfg midEdges ω₁ η_mid)) ≤ _
      rw [← hnest defZ]
      calc ∑ ω₁, (G_mid η_mid).fkProb (ξ_mid η_mid) t q ω₁ *
              (subEdgeGraph (G_mid η_mid) H_e').fkExpect (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
                (fun ω₂ => defZ (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid))
          ≤ ∑ ω₁, (G_mid η_mid).fkProb (ξ_mid η_mid) t q ω₁ *
              (C_D * (∑ e : {e // e ∈ H_e'}, (subEdgeGraph (G_mid η_mid) H_e').fkCov
                (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
                (fun ω₂ => fFn (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid))
                (fun ω₂ => if ω₂ e = true then 1 else 0)) +
              C_D * ((Box d a₁).card : ℝ) * (subEdgeGraph (G_mid η_mid) H_e').fkEventProb
                (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
                (fun ω₂ => covAt z (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid))) := havg
        _ = C_D * (∑ e : {e // e ∈ H_e'}, (G_mid η_mid).fkExpect (ξ_mid η_mid) t q fun ω₁ =>
              (subEdgeGraph (G_mid η_mid) H_e').fkCov
                (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
                (fun ω₂ => fFn (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid))
                (fun ω₂ => if ω₂ e = true then 1 else 0)) +
            C_D * ((Box d a₁).card : ℝ) *
              (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid)) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · simp_rw [← mul_assoc, mul_comm ((G_mid η_mid).fkProb _ _ _ _) C_D, mul_assoc, ← Finset.mul_sum,
                Finset.mul_sum]
              rw [Finset.sum_comm]; unfold fkExpect; simp_rw [Finset.mul_sum]
            · have hcov_n := condResamp_nested_expect G_R ξ_R hH_sub_mid ht0 ht1 hq0 η_mid
                (fun ω => if @Decidable.decide (covAt z ω) (Classical.propDecidable _) = true then (1 : ℝ) else 0)
              have hprob_eq_cov : (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid)) =
                  (G_mid η_mid).fkExpect (ξ_mid η_mid) t q (fun ω₁ =>
                    (subEdgeGraph (G_mid η_mid) H_e').fkEventProb (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
                      (fun ω₂ => covAt z (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid))) := by
                have hdec_ite : ∀ (P : Prop), (if @Decidable.decide P (Classical.propDecidable _) = true then (1 : ℝ) else 0) =
                    (if P then 1 else 0) := fun P => by
                  by_cases h : P
                  · rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) h), if_pos h]
                  · rw [if_neg (by rw [@decide_eq_false _ (Classical.propDecidable _) h]; decide), if_neg h]
                have he1 : ∀ ω₁, (subEdgeGraph (G_mid η_mid) H_e').fkEventProb (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
                    (fun ω₂ => covAt z (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid)) =
                  (subEdgeGraph (G_mid η_mid) H_e').fkExpect (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
                    (fun ω₂ => if @Decidable.decide (covAt z (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid)) (Classical.propDecidable _) = true then 1 else 0) :=
                  fun ω₁ => by
                    unfold fkEventProb fkExpect
                    refine Finset.sum_congr rfl fun ω₂ _ => ?_
                    dsimp only; rw [hdec_ite]
                    by_cases hp : covAt z (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid)
                    · rw [if_pos hp, if_pos hp, mul_one]
                    · rw [if_neg hp, if_neg hp, mul_zero]
                simp_rw [he1]; rw [hcov_n]; unfold fkEventProb fkExpect
                refine Finset.sum_congr rfl fun ω₁ _ => ?_
                dsimp only [G_mid, ξ_mid]; rw [hdec_ite]
                by_cases hp : covAt z (spliceCfg midEdges ω₁ η_mid)
                · rw [if_pos hp, if_pos hp, mul_one]
                · rw [if_neg hp, if_neg hp, mul_zero]
              rw [hprob_eq_cov]; unfold fkExpect
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun ω₁ _ => by ring
        _ ≤ C_D * (∑ e : {e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges} // e ∈ H_e'},
              (G_mid η_mid).fkCov (ξ_mid η_mid) t q
                (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e.1 = true then 1 else 0)) +
            C_D * ((Box d a₁).card : ℝ) *
              (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid)) := by
            have hcov_e : ∀ e : {e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges} // e ∈ H_e'},
                (G_mid η_mid).fkExpect (ξ_mid η_mid) t q (fun ω₁ =>
                  (subEdgeGraph (G_mid η_mid) H_e').fkCov (extPartition (G_mid η_mid) (ξ_mid η_mid) H_e' ω₁) t q
                    (fun ω₂ => fFn (spliceCfg midEdges (spliceCfg H_e' ω₂ ω₁) η_mid))
                    (fun ω₂ => if ω₂ e = true then 1 else 0)) ≤
                (G_mid η_mid).fkCov (ξ_mid η_mid) t q
                  (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e.1 = true then 1 else 0) :=
              fun e => by
                have h := hcov_tower e
                have heq : ∀ ω₁ ω₂, (if spliceCfg H_e' ω₂ ω₁ e.1 = true then (1 : ℝ) else 0) = (if ω₂ e = true then 1 else 0) :=
                  fun ω₁ ω₂ => by rw [show spliceCfg H_e' ω₂ ω₁ e.1 = ω₂ e from dite_eq_left e.2]
                simpa only [heq] using h
            exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hcov_e e) hCD_nn) le_rfl
    have hsum_det := Finset.sum_le_sum (s := (Finset.univ : Finset (Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges})))
      fun ω₁ _ => mul_le_mul_of_nonneg_left
        (hdet_avg (spliceCfg midEdges ω₁ η_mid))
        ((G_mid η_mid).fkProb_nonneg (ξ_mid η_mid) ht0.le ht1.le hq0 ω₁)
    have hsp_ext : ∀ (ω : Config {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges})
        (e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}), e.1 ∉ annEdges d b₁ b₂ →
        spliceCfg midEdges ω η_mid e = η_mid e :=
      fun _ e he => by
        dsimp only [spliceCfg]
        split_ifs with hm
        · exact (he (Finset.mem_filter.mp hm).2).elim
        · rfl
    have hm0_const : ∀ ω₁, m0Fn (spliceCfg midEdges ω₁ η_mid) = m0Fn η_mid := fun ω₁ => by
      dsimp only [m0Fn]; congr 1
      have hL : resAnnCfg (by omega : b₁ ≤ R_ext) (spliceCfg midEdges ω₁ η_mid) = resAnnCfg (by omega : b₁ ≤ R_ext) η_mid :=
        funext fun e => hsp_ext ω₁ _ (Finset.disjoint_left.mp (annEdges_disjoint_of_le (a₀ := a₀) (a₁ := a₁) h12.le).1 e.2)
      have hR : resAnnCfg (by omega : a₁ ≤ R_ext) (spliceCfg midEdges ω₁ η_mid) = resAnnCfg (by omega : a₁ ≤ R_ext) η_mid :=
        funext fun e => hsp_ext ω₁ _ (Finset.disjoint_right.mp (annEdges_disjoint_of_le (a₀ := a₀) (a₁ := a₁) h12.le).2.1 e.2)
      exact congrArg₂ (· + ·) (congrArg (crossCount h01.le) hL) (congrArg (crossCount h23.le) hR)
    have hcov_nonneg : ∀ e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges},
        0 ≤ (G_mid η_mid).fkCov (ξ_mid η_mid) t q
          (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e = true then 1 else 0) :=
      fun e => (G_mid η_mid).fk_fkg (ξ_mid η_mid) ht0.le ht1.le hq
        (fun ω₁ ω₂ hle => parentMarkF_mono_mid h01.le h12.le h23.le
          (fun e' he' => by
          dsimp only [resAnnCfg, spliceCfg]
          split_ifs with hm
          · exact (he' (Finset.mem_filter.mp hm).2).elim
          · rfl)
          (fun e' he' => by
            dsimp only [resAnnCfg, spliceCfg] at he' ⊢
            by_cases hm : (⟨e'.1, inducedEdges_mono (Box_subset_Box_lat (by omega : a₁ ≤ R_ext)) (annEdges_sub_Box le_rfl e'.2)⟩ :
                {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) ∈ midEdges
            · rw [dite_eq_left hm] at he' ⊢; exact hle _ he'
            · rw [dite_eq_right hm] at he' ⊢; exact he'))
        (fun ω₁ ω₂ hle => by by_cases h1 : ω₁ e = true; rw [if_pos h1, if_pos (hle e h1)]; rw [if_neg h1]; split_ifs <;> norm_num)
    have hoverlap : (∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
          ∑ e : {e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges} //
              e ∈ (Finset.univ.filter fun e' => e'.1.1 ∈ inducedEdges (translateRegion z (Box d (200 * T))))},
            (G_mid η_mid).fkCov (ξ_mid η_mid) t q
              (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e.1 = true then 1 else 0)) ≤
        (ov : ℝ) * (∑ e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges},
          (G_mid η_mid).fkCov (ξ_mid η_mid) t q
            (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e = true then 1 else 0)) := by
      have hrew : ∀ (z : Site d), (∑ e : {e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges} //
              e ∈ (Finset.univ.filter fun e' => e'.1.1 ∈ inducedEdges (translateRegion z (Box d (200 * T))))},
            (G_mid η_mid).fkCov (ξ_mid η_mid) t q
              (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e.1 = true then 1 else 0)) =
          (∑ e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges},
            if e.1.1 ∈ inducedEdges (translateRegion z (Box d (200 * T))) then
              (G_mid η_mid).fkCov (ξ_mid η_mid) t q
                (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e = true then 1 else 0) else 0) :=
        fun z => by
          rw [← Finset.sum_filter]
          exact Finset.sum_bij (fun e _ => e.1) (fun e _ => e.2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun e he => ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
      simp_rw [hrew]
      rw [show (∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T, ∑ e, _) =
          ∑ e, ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T, _ by
        calc _ = ∑ r₀ ∈ radii, ∑ e, ∑ z ∈ surfaceMesh d r₀ T, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm]
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e _ => ?_
      have hcnt_le : (∑ r₀ ∈ radii, ((surfaceMesh d r₀ T).filter fun z =>
          e.1.1.1 ∈ translateRegion z (Box d (200 * T))).card) ≤ ov :=
        surfaceMesh_overlap_radii hT radii (fun r₀ hr₀ => by have := hr_bounds r₀ hr₀; omega) hr_sep e.1.1.1
      calc ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T, (if e.1.1 ∈ inducedEdges (translateRegion z (Box d (200 * T))) then _ else 0)
          ≤ ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T, (if e.1.1.1 ∈ translateRegion z (Box d (200 * T)) then _ else 0) :=
            Finset.sum_le_sum fun r₀ _ => Finset.sum_le_sum fun z _ => by
              split_ifs with h1 h2
              · exact le_rfl
              · exact (h2 (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).elim
              · exact hcov_nonneg e
              · exact le_rfl
        _ = ((∑ r₀ ∈ radii, ((surfaceMesh d r₀ T).filter fun z => e.1.1.1 ∈ translateRegion z (Box d (200 * T))).card) : ℝ) *
              (G_mid η_mid).fkCov (ξ_mid η_mid) t q
                (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e = true then 1 else 0) := by
            push_cast; simp_rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
        _ ≤ (ov : ℝ) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt_le) (hcov_nonneg e)
    have hsum1 := Finset.sum_le_sum fun r₀ hr₀ => Finset.sum_le_sum fun z hz => hcov_sum r₀ hr₀ z hz
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have hsum1_eq : (∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
          ∑ e : {e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges} //
              e ∈ (Finset.univ.filter fun e' => e'.1 ∈ (Finset.univ.filter fun e'' => e''.1 ∈ inducedEdges (translateRegion z (Box d (200 * T)))))},
            (G_mid η_mid).fkCov (ξ_mid η_mid) t q
              (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e.1 = true then 1 else 0)) =
        (∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
          ∑ e : {e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges} //
              e ∈ (Finset.univ.filter fun e' => e'.1.1 ∈ inducedEdges (translateRegion z (Box d (200 * T))))},
            (G_mid η_mid).fkCov (ξ_mid η_mid) t q
              (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e.1 = true then 1 else 0)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_bij (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).2).2⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun ⟨a, _⟩ _ ⟨b, _⟩ _ h => by
            have hab : a = b := congrArg Subtype.val h
            subst hab; rfl)
          (fun e _ => ⟨⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩⟩⟩,
            Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ => rfl)
    rw [hsum1_eq] at hsum1
    have hLHS_eq : (G_mid η_mid).fkExpect (ξ_mid η_mid) t q (fun ω₁ => exFn (spliceCfg midEdges ω₁ η_mid)) =
        ∑ ω₁, (G_mid η_mid).fkProb (ξ_mid η_mid) t q ω₁ * exFn (spliceCfg midEdges ω₁ η_mid) := rfl
    rw [hLHS_eq]; refine hsum_det.trans ?_
    simp_rw [mul_add, Finset.sum_add_distrib, hm0_const]
    have h1 : ∑ ω₁, (G_mid η_mid).fkProb (ξ_mid η_mid) t q ω₁ * (m0Fn η_mid / (D : ℝ)) = m0Fn η_mid / (D : ℝ) := by
      rw [← Finset.sum_mul, (G_mid η_mid).sum_fkProb_eq_one _ ht0.le ht1.le hq0, one_mul]
    rw [h1]
    have h2 : ∑ ω₁, (G_mid η_mid).fkProb (ξ_mid η_mid) t q ω₁ * ((1 / (K_rad : ℝ)) *
          ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
            let ω := spliceCfg midEdges ω₁ η_mid
            let ωa := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) ω
            let marks := sideMarks h01.le h12.le h23.le ωa
            let isM (a : Site d) : Prop :=
              ∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
                (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v
            let classes := marks.image (parentMarkClass h01.le h12.le h23.le ωa)
            ((classes.filter fun C => @Decidable.decide
              (C.card ≤ D ∧
               (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
                 ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) ∧
               ((∃ w ∈ translateRegion z (Box d (10 * T)),
                   (((translateRegion w (Box d r)).filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true).card : ℝ) <
                   u * ((translateRegion w (Box d r)).card : ℝ)) ∨
                ∃ c ∈ testCubes r₀ z,
                  let Tc := translateRegion c (Box d (2 * T))
                  let mk := Tc.filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true
                  let inC := Tc.filter fun a => @Decidable.decide
                    (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
                      (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
                  2 * inC.card ≤ mk.card)) (Classical.propDecidable _) = true).card : ℝ)) =
        (1 / (K_rad : ℝ)) * ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
          (G_mid η_mid).fkExpect (ξ_mid η_mid) t q (fun ω₁ =>
            let ω := spliceCfg midEdges ω₁ η_mid
            let ωa := resAnnCfg (a₀ := a₀) (by omega : a₁ ≤ R_ext) ω
            let marks := sideMarks h01.le h12.le h23.le ωa
            let isM (a : Site d) : Prop :=
              ∃ ha : a ∈ Box d a₁, ∃ m ∈ marks, ∃ v ∈ markVerts m,
                (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v
            let classes := marks.image (parentMarkClass h01.le h12.le h23.le ωa)
            ((classes.filter fun C => @Decidable.decide
              (C.card ≤ D ∧
               (∃ a ∈ translateRegion z (Box d (10 * T)), ∃ ha : a ∈ Box d a₁,
                 ∃ m ∈ C, ∃ v ∈ markVerts m, (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) ∧
               ((∃ w ∈ translateRegion z (Box d (10 * T)),
                   (((translateRegion w (Box d r)).filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true).card : ℝ) <
                   u * ((translateRegion w (Box d r)).card : ℝ)) ∨
                ∃ c ∈ testCubes r₀ z,
                  let Tc := translateRegion c (Box d (2 * T))
                  let mk := Tc.filter fun a => @Decidable.decide (isM a) (Classical.propDecidable _) = true
                  let inC := Tc.filter fun a => @Decidable.decide
                    (∃ ha : a ∈ Box d a₁, ∃ m ∈ C, ∃ v ∈ markVerts m,
                      (annGraph d a₀ a₁).connRel freePartition ωa ⟨a, ha⟩ v) (Classical.propDecidable _) = true
                  2 * inC.card ≤ mk.card)) (Classical.propDecidable _) = true).card : ℝ)) := by
      simp_rw [← mul_assoc, mul_comm ((G_mid η_mid).fkProb _ _ _ _) (1 / (K_rad : ℝ)), mul_assoc, ← Finset.mul_sum]
      congr 1; unfold fkExpect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r₀ _ => Finset.sum_comm
    rw [h2, add_assoc]; refine add_le_add le_rfl ?_
    have h_ov_mul := (mul_le_mul_of_nonneg_left hoverlap hCD_nn).trans_eq (mul_assoc _ _ _).symm
    have h_sum_bd := hsum1.trans (add_le_add h_ov_mul le_rfl)
    refine (mul_le_mul_of_nonneg_left h_sum_bd (by positivity)).trans_eq ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    congr 1
    · rw [show 1 / (K_rad : ℝ) * C_D * (ov : ℝ) = C_D * (ov : ℝ) / (K_rad : ℝ) by ring]
    · rw [← mul_assoc, ← mul_assoc, show 1 / (K_rad : ℝ) * C_D * ((Box d a₁).card : ℝ) = C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ) by ring]
  exact hmid_step


end FkSlab
