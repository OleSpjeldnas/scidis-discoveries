import FkSlab.ChargeMid

namespace FkSlab

open FinGraph MeasureTheory

private lemma intervalIntegrable_sum_fun {α : Type*} [DecidableEq α] (s : Finset α)
    {a b : ℝ} (g : α → ℝ → ℝ)
    (hg : ∀ x ∈ s, IntervalIntegrable (g x) volume a b) :
    IntervalIntegrable (fun t => ∑ x ∈ s, g x t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simpa using (intervalIntegrable_const (c := (0 : ℝ)))
  | @insert x s hx ih =>
    have h1 := hg x (Finset.mem_insert_self x s)
    have h2 := ih fun y hy => hg y (Finset.mem_insert_of_mem hy)
    have heq : (fun t => ∑ y ∈ insert x s, g y t) = fun t => g x t + ∑ y ∈ s, g y t :=
      funext fun t => Finset.sum_insert hx
    rw [heq]; exact h1.add h2

private lemma continuousOn_sum_fun {α : Type*} [DecidableEq α] (s : Finset α)
    {t : Set ℝ} (g : α → ℝ → ℝ) (hg : ∀ x ∈ s, ContinuousOn (g x) t) :
    ContinuousOn (fun r => ∑ x ∈ s, g x r) t := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert x s hx ih =>
    have heq : (fun r => ∑ y ∈ insert x s, g y r) = fun r => g x r + ∑ y ∈ s, g y r :=
      funext fun r => Finset.sum_insert hx
    rw [heq]; exact (hg x (Finset.mem_insert_self x s)).add (ih fun y hy => hg y (Finset.mem_insert_of_mem hy))

private lemma middleThirdStep_expect_eq {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E)
    {p_plus p₁ q : ℝ} (hp0 : 0 < p_plus) (hpp1 : p_plus < p₁) (hp1 : p₁ < 1) (hq0 : 0 < q)
    (μ : Config E → ℝ) (F : Config E → ℝ) :
    distExpect (middleThirdStep G ξ E₀ p_plus p₁ q μ) F =
    ∑ η, μ η * ((1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁,
      (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) t q (fun ω₁ => F (spliceCfg E₀ ω₁ η))) := by
  have hcont : ∀ ω, ContinuousOn (fun t => condResampDist G ξ E₀ t q μ ω) (Set.Icc p_plus p₁) := fun ω =>
    continuousOn_sum_fun Finset.univ _ fun η _ =>
      continuousOn_const.mul (continuousOn_condResampWeight G ξ E₀ hp0 hp1 hq0 η ω)
  have hint : ∀ ω, IntervalIntegrable (fun t => condResampDist G ξ E₀ t q μ ω) volume p_plus p₁ :=
    fun ω => (hcont ω).intervalIntegrable_of_Icc hpp1.le
  have hsub_Ioo : Set.Icc p_plus p₁ ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun t ht => ⟨lt_of_lt_of_le hp0 ht.1, lt_of_le_of_lt ht.2 hp1⟩
  unfold distExpect middleThirdStep
  calc ∑ ω, ((1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁, condResampDist G ξ E₀ t q μ ω) * F ω
      = (1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁, ∑ ω, condResampDist G ξ E₀ t q μ ω * F ω := by
          rw [intervalIntegral_sum_eq Finset.univ fun ω _ => (hint ω).mul_const (F ω), Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by rw [intervalIntegral.integral_mul_const]; ring
    _ = (1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁, ∑ η, μ η *
          (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) t q (fun ω₁ => F (spliceCfg E₀ ω₁ η)) := by
          congr 1; refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hpp1.le] at ht
          unfold condResampDist
          calc ∑ ω, (∑ η, μ η * condResampWeight G ξ E₀ t q η ω) * F ω
              = ∑ η, μ η * ∑ ω, condResampWeight G ξ E₀ t q η ω * F ω := by
                  trans ∑ ω, ∑ η, μ η * (condResampWeight G ξ E₀ t q η ω * F ω)
                  · exact Finset.sum_congr rfl fun ω _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun η _ => by ring
                  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun η _ => (Finset.mul_sum _ _ _).symm
            _ = _ := Finset.sum_congr rfl fun η _ => by
                  rw [condResamp_expect_eq_subEdgeGraph G ξ E₀
                    (lt_of_lt_of_le hp0 ht.1) (lt_of_le_of_lt ht.2 hp1) hq0 η F]
    _ = _ := by
          rw [intervalIntegral_sum_eq Finset.univ (fun η _ =>
            ((((subEdgeGraph G E₀).continuousOn_fkExpect (extPartition G ξ E₀ η) hq0 _).mono hsub_Ioo).intervalIntegrable_of_Icc hpp1.le).const_mul _),
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun η _ => by rw [intervalIntegral.integral_const_mul]; ring

set_option maxHeartbeats 3200000 in
/-- **§5.2 One-step annular recursion (`\eqref{rec}`)**:
for any sandwiched distribution `μ` on `B_{R_ext}` between `φ^1_{p₀}` and `φ^1_{p₁}`,
resampling the middle third `annEdges d b₁ b₂` uniformly over `t ∈ [p_plus, p₁]` yields `μ'` with
`E_{μ'}[(M - 1)_+] ≤ (1/D + C_D * ov / (4 * (p₁ - p_plus) * K_rad)) * E_μ[m₀] + err`. -/
theorem annular_rec_step {d T r D a₀ b₁ b₂ a₁ N R_ext : ℕ}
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
            (fun ω => (regionGraph (translateRegion z (Box d (200 * T)))).connRel freePartition ω ⟨a, ha⟩ ⟨b, hb⟩))
    {μ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} → ℝ}
    (hμ : isSandwiched (regionGraph (Box d R_ext)) (wiredPartition (Box d R_ext)) p₀ p₁ q μ) :
    let m_lo : ℕ := b₁ + (b₂ - b₁) / 4
    let m_hi : ℕ := b₂ - (b₂ - b₁) / 4
    let K_rad : ℕ := (m_hi - m_lo) / (1000 * T) + 1
    let radii : Finset ℕ := (Finset.range K_rad).image fun i => m_lo + i * (1000 * T)
    let midEdges : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} :=
      Finset.univ.filter fun e => e.1 ∈ annEdges d b₁ b₂
    let μ' := middleThirdStep (regionGraph (Box d R_ext)) (wiredPartition (Box d R_ext)) midEdges p_plus p₁ q μ
    let C_D := chargeCD d D q u c_link
    let ov : ℕ := 2 * d * 401 ^ (d - 1)
    let ballCount : ℕ := ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T, (translateRegion z (Box d (10 * T))).card
    distExpect μ' (fun ω => ((crossCount (by omega : a₀ ≤ a₁) (resAnnCfg (by omega : a₁ ≤ R_ext) ω) - 1 : ℕ) : ℝ)) ≤
    (1 / (D : ℝ) + C_D * (ov : ℝ) / (4 * (p₁ - p_plus) * (K_rad : ℝ))) *
      distExpect μ (fun ω => ((crossCount h01.le (resAnnCfg (by omega : b₁ ≤ R_ext) ω) +
                               crossCount h23.le (resAnnCfg (by omega : a₁ ≤ R_ext) ω) : ℕ) : ℝ)) +
    C_D * ((Box d a₁).card : ℝ) * (ballCount : ℝ) * infDeficitProb d r N u p₀ q := by
  classical
  intro m_lo m_hi K_rad radii midEdges μ' C_D ov ballCount
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hlen : 0 < p₁ - p_plus := sub_pos.mpr hpp₁
  have hCD_nn : 0 ≤ C_D := chargeCD_nonneg d D hq hu_pos hclink_pos
  have hK_pos : 0 < K_rad := Nat.succ_pos _
  have hr_bounds : ∀ r₀ ∈ radii, b₁ + 1000 * T ≤ r₀ ∧ r₀ + 1000 * T ≤ b₂ := fun r₀ hr₀ => by
    rcases Finset.mem_image.mp hr₀ with ⟨i, hi, rfl⟩
    have hi_lt : i < K_rad := Finset.mem_range.mp hi
    have hmul : i * (1000 * T) ≤ m_hi - m_lo := by
      have : i ≤ (m_hi - m_lo) / (1000 * T) := by dsimp only [K_rad] at hi_lt; omega
      exact (Nat.mul_le_mul_right _ this).trans (Nat.div_mul_le_self _ _)
    dsimp only [m_lo, m_hi] at hmul ⊢; constructor <;> omega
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
  have hmid_step := annular_mid_step hd hT hD h01 h12 h23 h2aN h3R hmid_big hr1 hrT
    hp₀0 hp₀p hpp₁ hp₁1 hq hu_pos hclink_pos hsmall_r hfree_link
  -- Integrate `hmid_step` over `t ∈ [p_plus, p₁]`, apply `fk_russo_integrated`, and average over `η_mid ~ μ`!
  have hrusso_int : ∀ η_mid,
      (1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁,
        (G_mid η_mid).fkExpect (ξ_mid η_mid) t q (fun ω₁ => exFn (spliceCfg midEdges ω₁ η_mid)) ≤
      (1 / (D : ℝ) + C_D * (ov : ℝ) / (4 * (p₁ - p_plus) * (K_rad : ℝ))) * m0Fn η_mid +
      (C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ)) *
        ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
          (1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁,
            (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid)) := fun η_mid => by
    have hsub_Ioo : Set.Icc p_plus p₁ ⊆ Set.Ioo (0 : ℝ) 1 :=
      fun t ht => ⟨lt_of_lt_of_le (lt_of_lt_of_le hp₀0 hp₀p) ht.1, lt_of_le_of_lt ht.2 hp₁1⟩
    have hc_ex : IntervalIntegrable (fun t => (G_mid η_mid).fkExpect (ξ_mid η_mid) t q (fun ω₁ => exFn (spliceCfg midEdges ω₁ η_mid))) volume p_plus p₁ :=
      (((G_mid η_mid).continuousOn_fkExpect (ξ_mid η_mid) hq0 _).mono hsub_Ioo).intervalIntegrable_of_Icc hpp₁.le
    have hc_cov : ∀ e, IntervalIntegrable (fun t => (G_mid η_mid).fkCov (ξ_mid η_mid) t q
        (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e = true then 1 else 0)) volume p_plus p₁ := fun e => by
      unfold fkCov
      exact ((((G_mid η_mid).continuousOn_fkExpect (ξ_mid η_mid) hq0 _).mono hsub_Ioo).sub
        ((((G_mid η_mid).continuousOn_fkExpect (ξ_mid η_mid) hq0 _).mono hsub_Ioo).mul
         (((G_mid η_mid).continuousOn_fkExpect (ξ_mid η_mid) hq0 _).mono hsub_Ioo))).intervalIntegrable_of_Icc hpp₁.le
    have hc_p : ∀ z, IntervalIntegrable (fun t => (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q
        (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid))) volume p_plus p₁ := fun z => by
      have heq : (fun t => (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid))) =
          (fun t => (G_mid η_mid).fkExpect (ξ_mid η_mid) t q (fun ω₁ => if @Decidable.decide (covAt z (spliceCfg midEdges ω₁ η_mid)) (Classical.propDecidable _) = true then 1 else 0)) :=
        funext fun t => by
          unfold fkEventProb fkExpect
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hc : covAt z (spliceCfg midEdges ω η_mid) <;> simp [hc]
      rw [heq]; exact (((G_mid η_mid).continuousOn_fkExpect (ξ_mid η_mid) hq0 _).mono hsub_Ioo).intervalIntegrable_of_Icc hpp₁.le
    have hri := (G_mid η_mid).fk_russo_integrated (ξ_mid η_mid)
      (lt_of_lt_of_le hp₀0 hp₀p) hpp₁.le hp₁1 hq
      (f := fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid))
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
    have hdiff_le : (G_mid η_mid).fkExpect (ξ_mid η_mid) p₁ q (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) -
        (G_mid η_mid).fkExpect (ξ_mid η_mid) p_plus q (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) ≤ m0Fn η_mid := by
      have h1 : (G_mid η_mid).fkExpect (ξ_mid η_mid) p₁ q (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) ≤ 0 :=
        Finset.sum_nonpos fun ω₁ _ => mul_nonpos_of_nonneg_of_nonpos
          ((G_mid η_mid).fkProb_nonneg _ (lt_trans (lt_of_lt_of_le hp₀0 hp₀p) hpp₁).le hp₁1.le hq0 ω₁)
          (parentMarkF_nonpos h01.le h12.le h23.le _)
      have h2 : -m0Fn η_mid ≤ (G_mid η_mid).fkExpect (ξ_mid η_mid) p_plus q (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) := by
        calc -m0Fn η_mid = ∑ ω₁, (G_mid η_mid).fkProb (ξ_mid η_mid) p_plus q ω₁ * (-m0Fn η_mid) := by
                rw [← Finset.sum_mul, (G_mid η_mid).sum_fkProb_eq_one _ (lt_of_lt_of_le hp₀0 hp₀p).le (lt_trans hpp₁ hp₁1).le hq0, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun ω₁ _ => mul_le_mul_of_nonneg_left (by
                have hL : resAnnCfg (by omega : b₁ ≤ R_ext) (spliceCfg midEdges ω₁ η_mid) = resAnnCfg (by omega : b₁ ≤ R_ext) η_mid :=
                  funext fun e => by
                    dsimp only [resAnnCfg, spliceCfg]
                    split_ifs with hm
                    · exact (Finset.disjoint_left.mp (annEdges_disjoint_of_le (a₀ := a₀) (a₁ := a₁) h12.le).1 e.2 (Finset.mem_filter.mp hm).2).elim
                    · rfl
                have hR : (fun e : {e : LatticeEdge d // e ∈ annEdges d b₂ a₁} =>
                      resAnnCfg (by omega : a₁ ≤ R_ext) (spliceCfg midEdges ω₁ η_mid) ⟨e.1, annEdges_mono (h01.trans h12).le le_rfl e.2⟩) =
                    resAnnCfg (by omega : a₁ ≤ R_ext) η_mid :=
                  funext fun e => by
                    dsimp only [resAnnCfg, spliceCfg]
                    split_ifs with hm
                    · exact (Finset.disjoint_right.mp (annEdges_disjoint_of_le (a₀ := a₀) (a₁ := a₁) h12.le).2.1 e.2 (Finset.mem_filter.mp hm).2).elim
                    · rfl
                have hm_eq' : ((crossCount h01.le (fun e => resAnnCfg (by omega : a₁ ≤ R_ext) (spliceCfg midEdges ω₁ η_mid) ⟨e.1, annEdges_mono le_rfl (h12.trans h23).le e.2⟩) +
                    crossCount h23.le (fun e => resAnnCfg (by omega : a₁ ≤ R_ext) (spliceCfg midEdges ω₁ η_mid) ⟨e.1, annEdges_mono (h01.trans h12).le le_rfl e.2⟩) : ℕ) : ℝ) =
                    m0Fn η_mid := by
                  dsimp only [m0Fn]; congr 1
                  exact congrArg₂ (· + ·) (congrArg (crossCount h01.le) hL) (congrArg (crossCount h23.le) hR)
                have hge := parentMarkF_ge_neg_m0 h01.le h12.le h23.le (resAnnCfg (by omega : a₁ ≤ R_ext) (spliceCfg midEdges ω₁ η_mid))
                rw [sideMarks_card] at hge
                exact (neg_le_neg hm_eq'.le).trans hge)
              ((G_mid η_mid).fkProb_nonneg _ (lt_of_lt_of_le hp₀0 hp₀p).le (lt_trans hpp₁ hp₁1).le hq0 ω₁)
      exact (sub_le_sub h1 h2).trans_eq (by ring)
    let f_cov (t : ℝ) : ℝ := ∑ e : {e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} // e ∈ midEdges},
      (G_mid η_mid).fkCov (ξ_mid η_mid) t q (fun ω₁ => fFn (spliceCfg midEdges ω₁ η_mid)) (fun ω₁ => if ω₁ e = true then 1 else 0)
    let f_p (t : ℝ) : ℝ := ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
      (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid))
    have hc_fcov : IntervalIntegrable f_cov volume p_plus p₁ :=
      intervalIntegrable_sum_fun Finset.univ _ fun e _ => hc_cov e
    have hc_fp_r : ∀ r₀ ∈ radii, IntervalIntegrable (fun t => ∑ z ∈ surfaceMesh d r₀ T,
        (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid))) volume p_plus p₁ :=
      fun r₀ _ => intervalIntegrable_sum_fun (surfaceMesh d r₀ T) _ fun z _ => hc_p z
    have hc_fp : IntervalIntegrable f_p volume p_plus p₁ :=
      intervalIntegrable_sum_fun radii _ hc_fp_r
    have hcov_bd : (∫ t in p_plus..p₁, f_cov t) ≤ (1 / 4 : ℝ) * m0Fn η_mid :=
      hri.trans (mul_le_mul_of_nonneg_left hdiff_le (by norm_num))
    have hst := integral_step_bound hpp₁ hc_ex hc_fcov hc_fp (fun t ht => hmid_step η_mid t ht)
      (by positivity : 0 ≤ C_D * (ov : ℝ) / (K_rad : ℝ)) hcov_bd
    have hfp_sum : (∫ t in p_plus..p₁, f_p t) =
        ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T, ∫ t in p_plus..p₁,
          (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid)) := by
      change (∫ t in p_plus..p₁, ∑ r₀ ∈ radii, _) = _
      rw [intervalIntegral_sum_eq radii hc_fp_r]
      exact Finset.sum_congr rfl fun r₀ _ => intervalIntegral_sum_eq (surfaceMesh d r₀ T) fun z _ => hc_p z
    rw [hfp_sum] at hst
    refine hst.trans_eq ?_
    have hKr : (K_rad : ℝ) ≠ 0 := by exact_mod_cast hK_pos.ne'
    have h1 : m0Fn η_mid / (D : ℝ) + (C_D * (ov : ℝ) / (K_rad : ℝ) / (p₁ - p_plus)) * ((1 / 4 : ℝ) * m0Fn η_mid) =
        (1 / (D : ℝ) + C_D * (ov : ℝ) / (4 * (p₁ - p_plus) * (K_rad : ℝ))) * m0Fn η_mid := by
      field_simp [hlen.ne', hKr]
    rw [h1]; congr 1
    rw [show C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ) / (p₁ - p_plus) =
        (C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ)) * (1 / (p₁ - p_plus)) by ring,
        mul_assoc, Finset.mul_sum]
    exact congrArg ((C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ)) * ·)
      (Finset.sum_congr rfl fun r₀ _ => Finset.mul_sum _ _ _)
  -- Average `hrusso_int` over `η_mid ~ μ` and apply `distProb_deficit_le_inf`!
  have hcov_prob : ∀ r₀ ∈ radii, ∀ z ∈ surfaceMesh d r₀ T,
      distProb μ' (covAt z) ≤
      ((translateRegion z (Box d (10 * T))).card : ℝ) * infDeficitProb d r N u p₀ q := fun r₀ hr₀ z hz => by
    have hsw' := isSandwiched_middleThirdStep G_R ξ_R midEdges hp₀0 hp₀p hpp₁ hp₁1 hq hμ
    have hle := distProb_finset_union_le hsw'.1 (translateRegion z (Box d (10 * T)))
      (fun w ω => ∃ hwN : translateRegion w (Box d N) ⊆ Box d R_ext,
        (((translateRegion w (Box d r)).filter fun a =>
          @Decidable.decide (hasArmAt w a N hwN ω) (Classical.propDecidable _) = true).card : ℝ) <
        u * ((translateRegion w (Box d r)).card : ℝ))
    have hsum_le : ∑ w ∈ translateRegion z (Box d (10 * T)), distProb μ'
          (fun ω => ∃ hwN : translateRegion w (Box d N) ⊆ Box d R_ext,
            (((translateRegion w (Box d r)).filter fun a =>
              @Decidable.decide (hasArmAt w a N hwN ω) (Classical.propDecidable _) = true).card : ℝ) <
            u * ((translateRegion w (Box d r)).card : ℝ)) ≤
        ∑ _w ∈ translateRegion z (Box d (10 * T)), infDeficitProb d r N u p₀ q :=
      Finset.sum_le_sum fun w hw => by
        have hstrict_w : w ∈ Box d b₂ :=
          (hz_strict r₀ hr₀ z hz w (translateBox_sub_translateBox (fun _ => by simp; omega) hw)).1
        have hwN : translateRegion w (Box d N) ⊆ Box d R_ext := fun p hp => by
          rw [mem_translateRegion_iff, mem_Box_iff] at hp; rw [mem_Box_iff]; intro j
          have h1 := hp j
          have h2 := mem_Box_iff.mp hstrict_w j
          simp only [Pi.sub_apply] at h1; constructor <;> omega
        have hEq_ev : (fun ω => ∃ hwN' : translateRegion w (Box d N) ⊆ Box d R_ext,
              (((translateRegion w (Box d r)).filter fun a =>
                @Decidable.decide (hasArmAt w a N hwN' ω) (Classical.propDecidable _) = true).card : ℝ) <
              u * ((translateRegion w (Box d r)).card : ℝ)) =
            (fun ω =>
              (((translateRegion w (Box d r)).filter fun a =>
                @Decidable.decide (hasArmAt w a N hwN ω) (Classical.propDecidable _) = true).card : ℝ) <
              u * ((translateRegion w (Box d r)).card : ℝ)) :=
          funext fun _ => propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨hwN, h⟩⟩
        rw [hEq_ev]
        exact distProb_deficit_le_inf (by omega : r ≤ N) hwN hp₀0 hp₁1 (hp₀p.trans hpp₁.le) hq hsw'
    exact hle.trans (hsum_le.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have havg_final := Finset.sum_le_sum (s := (Finset.univ : Finset (Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)})))
    fun η_mid _ => mul_le_mul_of_nonneg_left (hrusso_int η_mid) (hμ.1 η_mid)
  -- Match LHS with `distExpect μ' exFn` and RHS with `distExpect μ m0Fn` + `∑ distProb μ' (covAt z)`.
  have hLHS_μ' : ∀ F : Config _ → ℝ,
      distExpect μ' F = ∑ η_mid, μ η_mid * ((1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁,
        (G_mid η_mid).fkExpect (ξ_mid η_mid) t q (fun ω₁ => F (spliceCfg midEdges ω₁ η_mid))) :=
    fun F => middleThirdStep_expect_eq G_R ξ_R midEdges (lt_of_lt_of_le hp₀0 hp₀p) hpp₁ hp₁1 hq0 μ F
  rw [hLHS_μ' exFn]; refine havg_final.trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · unfold distExpect; rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => by dsimp only [m0Fn]; ring)
  · have hcov_tot : ∑ η_mid, μ η_mid * ((C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ)) *
          ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T, (1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁,
            (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid))) =
        (C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ)) * ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T, distProb μ' (covAt z) := by
      have hLHS_pull : ∑ η_mid, μ η_mid * ((C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ)) *
            ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T, (1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁,
              (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid))) =
          (C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ)) * ∑ η_mid, ∑ r₀ ∈ radii, ∑ z ∈ surfaceMesh d r₀ T,
            μ η_mid * ((1 / (p₁ - p_plus)) * ∫ t in p_plus..p₁,
              (G_mid η_mid).fkEventProb (ξ_mid η_mid) t q (fun ω₁ => covAt z (spliceCfg midEdges ω₁ η_mid))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => ?_
        rw [← mul_assoc, mul_comm (μ η), mul_assoc, Finset.mul_sum]
        exact congrArg ((C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ)) * ·)
          (Finset.sum_congr rfl fun r₀ _ => Finset.mul_sum _ _ _)
      rw [hLHS_pull]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [distProb_eq_distExpect, hLHS_μ']
      refine Finset.sum_congr rfl fun η _ => ?_
      refine congrArg (μ η * ·) (congrArg ((1 / (p₁ - p_plus)) * ·) (intervalIntegral.integral_congr fun t _ => ?_))
      unfold fkEventProb fkExpect; exact Finset.sum_congr rfl fun ω₁ _ => by
        dsimp only
        by_cases hc : covAt z (spliceCfg midEdges ω₁ η)
        · rw [if_pos hc, if_pos (@decide_eq_true _ (Classical.propDecidable _) hc), mul_one]
        · rw [if_neg hc, if_neg (by rw [@decide_eq_false _ (Classical.propDecidable _) hc]; decide), mul_zero]
    rw [hcov_tot]
    have hsum_c := Finset.sum_le_sum fun r₀ hr₀ => Finset.sum_le_sum fun z hz => hcov_prob r₀ hr₀ z hz
    simp_rw [← Finset.sum_mul] at hsum_c
    have hKr1 : (1 : ℝ) ≤ (K_rad : ℝ) := by exact_mod_cast hK_pos
    calc (C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ)) * _
        ≤ (C_D * ((Box d a₁).card : ℝ) / (K_rad : ℝ)) * ((ballCount : ℝ) * infDeficitProb d r N u p₀ q) :=
          mul_le_mul_of_nonneg_left (by simpa [ballCount] using hsum_c) (by positivity)
      _ ≤ (C_D * ((Box d a₁).card : ℝ) / 1) * ((ballCount : ℝ) * infDeficitProb d r N u p₀ q) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (by
            unfold infDeficitProb; rw [dif_pos (by omega : r ≤ N)]
            exact Real.sSup_nonneg fun _ ⟨_, _, _, hEq⟩ => hEq ▸ fkEventProb_nonneg _ _ hp₀0.le (hp₀p.trans (hpp₁.trans hp₁1).le) hq0 _))
          exact div_le_div_of_nonneg_left (by positivity) one_pos hKr1
      _ = C_D * ((Box d a₁).card : ℝ) * (ballCount : ℝ) * infDeficitProb d r N u p₀ q := by ring

/-! ### 5. Binary-tree recursion (`annTreeStep`), Case 2, and `exists_seed_scale` -/

/-- Recursive post-order binary-tree resampling operator on an annulus `[a₀, a₁]` of depth `j`. -/
noncomputable def annTreeStep {d R_ext : ℕ} (p_plus p₁ q : ℝ) :
    ℕ → ℕ → ℕ → (Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} → ℝ) →
    (Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} → ℝ)
  | 0, _, _, μ => μ
  | j + 1, a₀, a₁, μ =>
    let w := a₁ - a₀
    let b₁ := a₀ + w / 3
    let b₂ := a₁ - w / 3
    let μ₁ := annTreeStep p_plus p₁ q j a₀ b₁ μ
    let μ₂ := annTreeStep p_plus p₁ q j b₂ a₁ μ₁
    let midEdges : Finset {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} :=
      Finset.univ.filter fun e => e.1 ∈ annEdges d b₁ b₂
    middleThirdStep (regionGraph (Box d R_ext)) (wiredPartition (Box d R_ext)) midEdges p_plus p₁ q μ₂

lemma annTreeStep_sandwiched {d R_ext : ℕ} {p₀ p_plus p₁ q : ℝ}
    (hp₀0 : 0 < p₀) (hp₀p : p₀ ≤ p_plus) (hpp₁ : p_plus < p₁) (hp₁1 : p₁ < 1) (hq : 1 ≤ q) :
    ∀ (j a₀ a₁ : ℕ) {μ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} → ℝ},
      isSandwiched (regionGraph (Box d R_ext)) (wiredPartition (Box d R_ext)) p₀ p₁ q μ →
      isSandwiched (regionGraph (Box d R_ext)) (wiredPartition (Box d R_ext)) p₀ p₁ q
        (annTreeStep p_plus p₁ q j a₀ a₁ μ)
  | 0, _, _, _, hμ => hμ
  | j + 1, a₀, a₁, _, hμ =>
    isSandwiched_middleThirdStep _ _ _ hp₀0 hp₀p hpp₁ hp₁1 hq
      (annTreeStep_sandwiched hp₀0 hp₀p hpp₁ hp₁1 hq j _ _
        (annTreeStep_sandwiched hp₀0 hp₀p hpp₁ hp₁1 hq j _ _ hμ))

lemma annTreeStep_ext {d R_ext : ℕ} {p₀ p_plus p₁ q : ℝ}
    (hp₀0 : 0 < p₀) (hp₀p : p₀ ≤ p_plus) (hpp₁ : p_plus < p₁) (hp₁1 : p₁ < 1) (hq : 1 ≤ q) :
    ∀ (j a₀ a₁ : ℕ) (μ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} → ℝ)
      (F : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} → ℝ),
      (∀ ω₁ ω₂, (∀ e, e.1 ∉ annEdges d a₀ a₁ → ω₁ e = ω₂ e) → F ω₁ = F ω₂) →
      distExpect (annTreeStep p_plus p₁ q j a₀ a₁ μ) F = distExpect μ F
  | 0, _, _, _, _, _ => rfl
  | j + 1, a₀, a₁, μ, F, hF => by
    dsimp only [annTreeStep]
    by_cases h01 : a₀ ≤ a₁
    · set w := a₁ - a₀; set b₁ := a₀ + w / 3; set b₂ := a₁ - w / 3
      have hb1_le : b₁ ≤ a₁ := by omega
      have hb2_ge : a₀ ≤ b₂ := by omega
      have hb12 : b₁ ≤ b₂ := by omega
      have hm := distExpect_middleThirdStep_ext (regionGraph (Box d R_ext)) (wiredPartition (Box d R_ext))
        (Finset.univ.filter fun e => e.1 ∈ annEdges d b₁ b₂)
        hp₀0 hp₀p hpp₁ hp₁1 hq
        (annTreeStep p_plus p₁ q j b₂ a₁ (annTreeStep p_plus p₁ q j a₀ b₁ μ)) F
        (fun ω₁ ω₂ h => hF ω₁ ω₂ fun e he => h e fun hm' => he (annEdges_mono (by omega) (by omega) (Finset.mem_filter.mp hm').2))
      rw [hm, annTreeStep_ext hp₀0 hp₀p hpp₁ hp₁1 hq j b₂ a₁ _ F
          (fun ω₁ ω₂ h => hF ω₁ ω₂ fun e he => h e fun hm' => he (annEdges_mono hb2_ge le_rfl hm')),
        annTreeStep_ext hp₀0 hp₀p hpp₁ hp₁1 hq j a₀ b₁ _ F
          (fun ω₁ ω₂ h => hF ω₁ ω₂ fun e he => h e fun hm' => he (annEdges_mono le_rfl hb1_le hm'))]
    · have hempty : ∀ {x y : ℕ}, y ≤ x → annEdges d x y = ∅ := fun {x y} hyx => by
        ext e; simp only [annEdges, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
        exact fun he => inducedEdges_mono (Box_subset_Box_lat hyx) he
      have hw0 : a₁ - a₀ = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h01)
      have hmid_e : (Finset.univ.filter fun e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} =>
          e.1 ∈ annEdges d (a₀ + (a₁ - a₀) / 3) (a₁ - (a₁ - a₀) / 3)) = ∅ := by
        rw [hw0, hempty (by omega)]; ext e; simp
      have hm := distExpect_middleThirdStep_ext (regionGraph (Box d R_ext)) (wiredPartition (Box d R_ext))
        (Finset.univ.filter fun e => e.1 ∈ annEdges d (a₀ + (a₁ - a₀) / 3) (a₁ - (a₁ - a₀) / 3))
        hp₀0 hp₀p hpp₁ hp₁1 hq
        (annTreeStep p_plus p₁ q j (a₁ - (a₁ - a₀) / 3) a₁ (annTreeStep p_plus p₁ q j a₀ (a₀ + (a₁ - a₀) / 3) μ)) F
        (fun ω₁ ω₂ h => hF ω₁ ω₂ fun e he => h e (by rw [hmid_e]; exact Finset.notMem_empty _))
      rw [hm, annTreeStep_ext hp₀0 hp₀p hpp₁ hp₁1 hq j (a₁ - (a₁ - a₀) / 3) a₁ _ F
          (fun ω₁ ω₂ h => hF ω₁ ω₂ fun e he => h e (by rw [hw0, hempty (by omega)]; exact Finset.notMem_empty _)),
        annTreeStep_ext hp₀0 hp₀p hpp₁ hp₁1 hq j a₀ (a₀ + (a₁ - a₀) / 3) _ F
          (fun ω₁ ω₂ h => hF ω₁ ω₂ fun e he => h e (by rw [hw0, hempty (by omega)]; exact Finset.notMem_empty _))]

/-- Elementary bound: `crossCount` of `[a₀, a₁]` is at most `|Box d a₀|`. -/
lemma crossCount_le_card_Box {d a₀ a₁ : ℕ} (ha : a₀ ≤ a₁)
    (ω : Config {e : LatticeEdge d // e ∈ annEdges d a₀ a₁}) :
    crossCount ha ω ≤ (Box d a₀).card := by
  classical
  unfold crossCount; dsimp only
  have h1 : (((innerBoundary (Box d a₀)).attach.image fun x =>
      (⟨x.1, Box_subset_Box_lat ha (Finset.mem_filter.mp x.2).1⟩ : {x : Site d // x ∈ Box d a₁})).filter
      (fun x => @Decidable.decide (∃ y : {w : Site d // w ∈ Box d a₁}, y.1 ∈ innerBoundary (Box d a₁) ∧
        (annGraph d a₀ a₁).connRel freePartition ω x y) (Classical.propDecidable _) = true)).card ≤ (Box d a₀).card :=
    (Finset.card_filter_le _ _).trans (Finset.card_le_card_of_injOn (fun x => x.1)
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨x0, _, rfl⟩; exact (Finset.mem_filter.mp x0.2).1)
      (fun _ _ _ _ h => Subtype.ext h))
  refine (Finset.card_image_le).trans (le_trans (le_of_eq ?_) h1)
  congr 1

/-- Any two sites in `Box d a₀` with arms to `∂B_{R_ext}` (`a₀ < a₁ < R_ext`) belong to the same
`freePartition`-component inside `Box d a₁` whenever `crossCount [a₀, a₁] ≤ 1`. -/
lemma armToBdy_connected_of_crossCount_le_one {d a₀ a₁ R_ext : ℕ}
    (h01 : a₀ < a₁) (h1R : a₁ < R_ext)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)})
    (hcc : crossCount h01.le (resAnnCfg h1R.le ω) ≤ 1)
    {x₁ x₂ : Site d} (hx1 : x₁ ∈ Box d a₀) (hx2 : x₂ ∈ Box d a₀)
    (ha1 : armToBdy R_ext x₁ ω)
    (ha2 : armToBdy R_ext x₂ ω) :
    (regionGraph (Box d a₁)).connRel freePartition
      (resRegionCfg (Box_subset_Box_lat h1R.le) ω)
      ⟨x₁, Box_subset_Box_lat h01.le hx1⟩ ⟨x₂, Box_subset_Box_lat h01.le hx2⟩ := by
  classical
  -- Extract a crossing vertex `uᵢ ∈ ∂B_{a₀}` connected to `xᵢ` inside `Box d a₁` and hitting `∂B_{a₁}` in `annEdges`.
  have hcross_of_arm : ∀ (x : Site d) (hx : x ∈ Box d a₀),
      armToBdy R_ext x ω →
      ∃ u : {w : Site d // w ∈ Box d a₁}, u.1 ∈ innerBoundary (Box d a₀) ∧
        (regionGraph (Box d a₁)).connRel freePartition (resRegionCfg (Box_subset_Box_lat h1R.le) ω)
          ⟨x, Box_subset_Box_lat h01.le hx⟩ u ∧
        ∃ y : {w : Site d // w ∈ Box d a₁}, y.1 ∈ innerBoundary (Box d a₁) ∧
          (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h1R.le ω) u y := by
    intro x hx ⟨hxR, y, hyb, hcr⟩
    have hwalk_of_conn : ∀ (a b : {z : Site d // z ∈ Box d R_ext}),
        (regionGraph (Box d R_ext)).connRel freePartition ω a b →
        ∃ l : List (Site d), ∃ hne : l ≠ [],
          l.head hne = a.1 ∧ l.getLast hne = b.1 ∧ (∀ p ∈ l, p ∈ Box d R_ext) ∧
          l.IsChain (fun u v => ∃ e : {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)},
            ω e = true ∧ ((e.1.1 = u ∧ stepPos e.1.1 e.1.2 = v) ∨ (e.1.1 = v ∧ stepPos e.1.1 e.1.2 = u))) := by
      intro a b hab; induction hab with
      | rel p r hpr =>
        rcases hpr with rfl | ⟨e, he, hend⟩
        · exact ⟨[p.1], by simp, rfl, rfl, fun q hq => by simp at hq; rw [hq]; exact p.2, List.isChain_singleton _⟩
        · refine ⟨[p.1, r.1], by simp, rfl, rfl, fun q hq => by
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
            rcases hq with h | h; rw [h]; exact p.2; rw [h]; exact r.2,
            List.IsChain.cons_cons ⟨e, he, ?_⟩ (List.isChain_singleton _)⟩
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨congrArg (fun z : {z : Site d // z ∈ Box d R_ext} => z.1) h1,
              congrArg (fun z : {z : Site d // z ∈ Box d R_ext} => z.1) h2⟩
          · exact Or.inr ⟨congrArg (fun z : {z : Site d // z ∈ Box d R_ext} => z.1) h1,
              congrArg (fun z : {z : Site d // z ∈ Box d R_ext} => z.1) h2⟩
      | refl p => exact ⟨[p.1], by simp, rfl, rfl, fun q hq => by simp at hq; rw [hq]; exact p.2, List.isChain_singleton _⟩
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
    obtain ⟨l, hne, hh, hl, _, hch⟩ := hwalk_of_conn ⟨x, hxR⟩ y hcr
    have hstep_aux : ∀ (u : Site d) (i j : Fin d), (stepPos u i j - u j).natAbs ≤ 1 := fun u i j => by
      unfold stepPos; by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    have hstep : l.IsChain (fun a b => ∀ j : Fin d, (b j - a j).natAbs ≤ 1) :=
      hch.imp fun _ _ ⟨e, _, hend⟩ j => by
        rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hstep_aux _ _ _
        · have := hstep_aux e.1.1 e.1.2 j; omega
    -- First hit `k₁` of `∂B_{a₁}` on `l`.
    let S1 := (Finset.range l.length).filter fun k => ∃ hk : k < l.length, l[k] ∈ innerBoundary (Box d a₁)
    have hS1_ne : S1.Nonempty := by
      obtain ⟨k, hk, hbd, _⟩ := walk_last_in_Box l hstep hne
        (by rw [hh]; exact Box_subset_Box_lat h01.le hx)
        (by rw [hl]; intro hin; obtain ⟨j, hj | hj⟩ := (mem_innerBoundary_Box_iff.mp hyb).2 <;>
              have := mem_Box_iff.mp hin j <;> omega)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, hbd⟩⟩
    let k₁ := S1.min' hS1_ne
    obtain ⟨hk₁, hk₁_bd⟩ := (Finset.mem_filter.mp (Finset.min'_mem S1 hS1_ne)).2
    have hno_bd1 : ∀ i : ℕ, (hi : i < l.length) → i < k₁ → l[i] ∉ innerBoundary (Box d a₁) := fun i hi hik hbd => by
      have := Finset.min'_le S1 i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hbd⟩); omega
    have hin_a1 : ∀ i : ℕ, (hi : i < l.length) → i ≤ k₁ → l[i] ∈ Box d a₁ := fun i hi hik => by
      induction i with
      | zero => rw [← List.head_eq_getElem_zero hne, hh]; exact Box_subset_Box_lat h01.le hx
      | succ i ih =>
        have hprev := ih (by omega) (by omega)
        have hnb := hno_bd1 i (by omega) (by omega)
        have hst := (List.isChain_iff_getElem.mp hstep) i hi
        rw [mem_Box_iff]; intro j
        have hp := mem_Box_iff.mp hprev j; have hd' := hst j
        have hlt : l[i] j < (a₁ : ℤ) := by by_contra hge; exact hnb (mem_innerBoundary_Box_iff.mpr ⟨hprev, j, Or.inl (by omega)⟩)
        have hgt : -(a₁ : ℤ) < l[i] j := by by_contra hle; exact hnb (mem_innerBoundary_Box_iff.mpr ⟨hprev, j, Or.inr (by omega)⟩)
        omega
    -- Last visit `k₀` to `Box d a₀` inside `l.take (k₁ + 1)`.
    let pref := l.take (k₁ + 1)
    have hpref_len : pref.length = k₁ + 1 := List.length_take_of_le (by omega)
    have hpref_ne : pref ≠ [] := by intro h0; rw [h0] at hpref_len; simp at hpref_len
    have hpref_get : ∀ i : ℕ, (hi : i ≤ k₁) → pref[i]'(by omega) = l[i]'(by omega) := fun _ _ => List.getElem_take
    have hpref_step : pref.IsChain (fun a b => ∀ j : Fin d, (b j - a j).natAbs ≤ 1) :=
      List.isChain_iff_getElem.mpr fun i hi => by
        rw [hpref_get i (by omega), hpref_get (i + 1) (by omega)]
        exact (List.isChain_iff_getElem.mp hstep) i (by omega)
    obtain ⟨k₀, hk₀, hbd₀, hafter₀⟩ := walk_last_in_Box pref hpref_step hpref_ne
      (by rw [List.head_eq_getElem_zero hpref_ne, hpref_get 0 (by omega), ← List.head_eq_getElem_zero hne, hh]; exact hx)
      (by
        rw [List.getLast_eq_getElem hpref_ne]
        have : pref[pref.length - 1]'(by omega) = l[k₁] := by
          have hidx : pref.length - 1 = k₁ := by rw [hpref_len]; omega
          simp only [pref, List.getElem_take]
          exact congrArg (fun i : Fin l.length => l[i.1]'i.2)
            (Fin.ext hidx : (⟨pref.length - 1, by omega⟩ : Fin l.length) = ⟨k₁, hk₁⟩)
        rw [this]; intro hin; obtain ⟨j, hj | hj⟩ := (mem_innerBoundary_Box_iff.mp hk₁_bd).2
        · have h1 := (mem_Box_iff.mp hin j).2; linarith [show (a₀ : ℤ) < (a₁ : ℤ) by exact_mod_cast h01]
        · have h1 := (mem_Box_iff.mp hin j).1; linarith [show (a₀ : ℤ) < (a₁ : ℤ) by exact_mod_cast h01])
    have hk₀_le : k₀ ≤ k₁ := by omega
    refine ⟨⟨l[k₀]'(by omega), hin_a1 k₀ (by omega) hk₀_le⟩,
      by show l[k₀]'(by omega) ∈ innerBoundary (Box d a₀); rwa [← hpref_get k₀ hk₀_le], ?_,
      ⟨l[k₁], hin_a1 k₁ hk₁ le_rfl⟩, hk₁_bd, ?_⟩
    · have hwalk : ∀ m : ℕ, (hm : m ≤ k₁) →
          (regionGraph (Box d a₁)).connRel freePartition (resRegionCfg (Box_subset_Box_lat h1R.le) ω)
            ⟨x, Box_subset_Box_lat h01.le hx⟩ ⟨l[m]'(by omega), hin_a1 m (by omega) hm⟩ := fun m hm => by
        induction m with
        | zero =>
          have : (⟨l[0]'(by omega), hin_a1 0 (by omega) hm⟩ : {p // p ∈ Box d a₁}) = ⟨x, Box_subset_Box_lat h01.le hx⟩ :=
            Subtype.ext (show l[0]'(by omega) = x by rw [← List.head_eq_getElem_zero hne, hh])
          rw [this]; exact Relation.EqvGen.refl _
        | succ m ih =>
          obtain ⟨e, he, hend'⟩ := (List.isChain_iff_getElem.mp hch) m (by omega)
          have h1 := hin_a1 m (by omega) (by omega); have h2 := hin_a1 (m + 1) (by omega) hm
          have he_a1 : e.1 ∈ inducedEdges (Box d a₁) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · rcases hend' with ⟨a, _⟩ | ⟨a, _⟩; exact a.symm ▸ h1; exact a.symm ▸ h2
            · rcases hend' with ⟨_, b⟩ | ⟨_, b⟩; exact b.symm ▸ h2; exact b.symm ▸ h1
          refine Relation.EqvGen.trans _ _ _ (ih (by omega))
            (Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he_a1⟩, he, ?_⟩))
          rcases hend' with ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨Subtype.ext a, Subtype.ext b⟩
          · exact Or.inr ⟨Subtype.ext a, Subtype.ext b⟩
      exact hwalk k₀ hk₀_le
    · have hwalk : ∀ m : ℕ, (hm : m ≤ k₁) → k₀ ≤ m →
          (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h1R.le ω)
            ⟨l[k₀]'(by omega), hin_a1 k₀ (by omega) hk₀_le⟩ ⟨l[m]'(by omega), hin_a1 m (by omega) hm⟩ := fun m hm hkm => by
        induction m with
        | zero =>
          have hk0z : k₀ = 0 := by omega
          subst hk0z; exact Relation.EqvGen.refl _
        | succ m ih =>
          by_cases hEq : k₀ = m + 1
          · subst hEq; exact Relation.EqvGen.refl _
          · obtain ⟨e, he, hend'⟩ := (List.isChain_iff_getElem.mp hch) m (by omega)
            have h1 := hin_a1 m (by omega) (by omega); have h2 := hin_a1 (m + 1) (by omega) hm
            have hout : l[m + 1]'(by omega) ∉ Box d a₀ := by
              rw [← hpref_get (m + 1) hm]; exact hafter₀ (m + 1) (by omega) (by omega)
            have he_ann : e.1 ∈ annEdges d a₀ a₁ := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩, ?_⟩
              · rcases hend' with ⟨a, _⟩ | ⟨a, _⟩; exact a.symm ▸ h1; exact a.symm ▸ h2
              · rcases hend' with ⟨_, b⟩ | ⟨_, b⟩; exact b.symm ▸ h2; exact b.symm ▸ h1
              · intro hb; have hb1 := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
                have hb2 := (Finset.mem_filter.mp hb).2
                rcases hend' with ⟨_, b⟩ | ⟨a, _⟩
                · exact hout (b ▸ hb2)
                · exact hout (a ▸ hb1)
            refine Relation.EqvGen.trans _ _ _ (ih (by omega) (by omega))
              (Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he_ann⟩, he, ?_⟩))
            rcases hend' with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inl ⟨Subtype.ext a, Subtype.ext b⟩
            · exact Or.inr ⟨Subtype.ext a, Subtype.ext b⟩
      exact hwalk k₁ le_rfl hk₀_le
  obtain ⟨u1, hu1_bd, hx1u, y1, hy1_bd, hu1y⟩ := hcross_of_arm x₁ hx1 ha1
  obtain ⟨u2, hu2_bd, hx2u, y2, hy2_bd, hu2y⟩ := hcross_of_arm x₂ hx2 ha2
  have hsame_cls : (Finset.univ.filter fun w => (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h1R.le ω) u1 w) =
      (Finset.univ.filter fun w => (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h1R.le ω) u2 w) := by
    let S_all := (((innerBoundary (Box d a₀)).attach.image fun x => (⟨x.1, Box_subset_Box_lat h01.le (Finset.mem_filter.mp x.2).1⟩ : {w : Site d // w ∈ Box d a₁})).filter
      fun x => ∃ y : {w : Site d // w ∈ Box d a₁}, y.1 ∈ innerBoundary (Box d a₁) ∧ (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h1R.le ω) x y).image
      (fun x => Finset.univ.filter fun w => (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h1R.le ω) x w)
    have hcard : S_all.card ≤ 1 := by
      unfold crossCount at hcc; dsimp only at hcc
      exact (le_of_eq (by congr 1; ext C; simp [S_all])).trans hcc
    have h1m : (Finset.univ.filter fun w => (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h1R.le ω) u1 w) ∈ S_all :=
      Finset.mem_image.mpr ⟨u1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨u1.1, hu1_bd⟩, Finset.mem_attach _ _, rfl⟩, ⟨y1, hy1_bd, hu1y⟩⟩, rfl⟩
    have h2m : (Finset.univ.filter fun w => (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h1R.le ω) u2 w) ∈ S_all :=
      Finset.mem_image.mpr ⟨u2, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨u2.1, hu2_bd⟩, Finset.mem_attach _ _, rfl⟩, ⟨y2, hy2_bd, hu2y⟩⟩, rfl⟩
    exact Finset.card_le_one.mp hcard _ h1m _ h2m
  have hu12_ann : (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h1R.le ω) u1 u2 := by
    have : u2 ∈ Finset.univ.filter fun w => (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h1R.le ω) u1 w := by
      rw [hsame_cls]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩
    exact (Finset.mem_filter.mp this).2
  have hu12_box : (regionGraph (Box d a₁)).connRel freePartition (resRegionCfg (Box_subset_Box_lat h1R.le) ω) u1 u2 := by
    have haux : ∀ p r : {w : Site d // w ∈ Box d a₁},
        (annGraph d a₀ a₁).connRel freePartition (resAnnCfg h1R.le ω) p r →
        (regionGraph (Box d a₁)).connRel freePartition (resRegionCfg (Box_subset_Box_lat h1R.le) ω) p r := by
      intro p r hpr; induction hpr with
      | rel a b hab =>
        rcases hab with rfl | ⟨e, he, hend⟩; exact Relation.EqvGen.refl _
        exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩, he, hend⟩)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
    exact haux u1 u2 hu12_ann
  exact Relation.EqvGen.trans _ _ _ hx1u (Relation.EqvGen.trans _ _ _ hu12_box (Relation.EqvGen.symm _ _ hx2u))

set_option maxHeartbeats 2400000 in
/-- **§4–§5 Master Seed Theorem (`exists_seed_scale`)**:
for any `d ≥ 3`, `q ≥ 1`, and compact interval `[p_lo, p_hi] ⊂ (p_c, p̂_c)` with `p_hi < 1`,
`0 < θ(p_lo)`, and `θ(p_hi) ≤ 1.04 * θ(p_lo)`, there exists `p_* ∈ [p_lo, p_hi)` such that
for every `ε > 0` and `n_min`, there is `n ≥ n_min` with
`φ^1_{B_{N_ext}, p_*, q}(seedEvent n (9/10) (θ(p_*))) ≥ 1 - ε` uniformly in `N_ext ≥ 2 * n`. -/
theorem exists_seed_scale {d : ℕ} (hd : 3 ≤ d) {q p_lo p_hi : ℝ} (hq : 1 ≤ q)
    (hpc_lo : pc d q < p_lo) (hlo_hi : p_lo < p_hi) (hphi1 : p_hi < 1)
    (hthlo_pos : 0 < theta d p_lo q)
    (hth_ratio : theta d p_hi q ≤ 1.04 * theta d p_lo q) :
    ∃ p_star : ℝ, p_lo ≤ p_star ∧ p_star < p_hi ∧
      ∀ (ε : ℝ), 0 < ε → ∀ n_min : ℕ, ∃ n : ℕ, n_min ≤ n ∧
        ∀ N_ext : ℕ, (hNext : 2 * n ≤ N_ext) →
          1 - ε ≤ (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p_star q
            (seedEvent n (9 / 10) (theta d p_star q) (Box_subset_Box_lat (by omega))) := by
  classical
  have hd_pos : 0 < d := by omega
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- Choose `p_m < p_0 < p_+ < p_1` inside `[p_lo, p_hi)`.
  let p_m : ℝ := p_lo
  let p_0 : ℝ := p_lo + (p_hi - p_lo) / 5
  let p_plus : ℝ := p_lo + 2 * (p_hi - p_lo) / 5
  let p_1 : ℝ := p_lo + 3 * (p_hi - p_lo) / 5
  have hpm0 : p_m < p_0 := by dsimp only [p_m, p_0]; linarith
  have hp0p : p_0 < p_plus := by dsimp only [p_0, p_plus]; linarith
  have hpp1 : p_plus < p_1 := by dsimp only [p_plus, p_1]; linarith
  have hp1hi : p_1 < p_hi := by dsimp only [p_1]; linarith
  have hplo_pos : 0 < p_lo := lt_of_le_of_lt (Real.sInf_nonneg fun p (hp : p ∈ {p : ℝ | p ∈ Set.Icc 0 1 ∧ 0 < theta d p q}) => hp.1.1) hpc_lo
  have hp0_pos : 0 < p_0 := lt_trans hplo_pos hpm0
  have hp1_lt1 : p_1 < 1 := lt_trans hp1hi hphi1
  have hθp0_pos : 0 < theta d p_0 q :=
    lt_of_lt_of_le hthlo_pos (theta_mono_p d hplo_pos.le hpm0.le (hp0p.trans (hpp1.trans hp1_lt1)).le hq)
  have hθp1_le : theta d p_1 q ≤ 1.04 * theta d p_0 q := by
    have h1 := theta_mono_p d (lt_trans hp0_pos (hp0p.trans hpp1)).le hp1hi.le hphi1.le hq
    have h2 := theta_mono_p d hplo_pos.le hpm0.le (hp0p.trans (hpp1.trans hp1_lt1)).le hq
    linarith
  -- Apply `LinksLemma.lemma_links` on `p_m < p_0 < p_+ < 1`.
  obtain ⟨p', a, b, b_err, h, c_link, T₀, hp0_p', hp'_pp, ha0, hb0, hb10, hberr0, hh0, hh_hi, hclink0, hT₀16, hlinks⟩ :=
    lemma_links hd_pos hq hpc_lo hpm0 hp0p (hpp1.trans hp1_lt1)
  have hθp'_pos : 0 < theta d p' q :=
    lt_of_lt_of_le hθp0_pos (theta_mono_p d hp0_pos.le hp0_p'.le (hp'_pp.trans (hpp1.trans hp1_lt1)).le hq)
  let ε_r : ℝ := b / 40
  have hεr0 : 0 < ε_r := by dsimp only [ε_r]; positivity
  have hεr_lt : ε_r < 1 / 4 := by dsimp only [ε_r]; linarith
  -- Apply `LinksStep.exists_good_r_ratio` to get arbitrarily large `N` with `r(N) ≤ N^{2ε_r} * r(⌊N^{1-ε_r}⌋)`.
  -- Case split: Case 1 (`∃ p'`, infinite subsequence with `10^4 * T ≤ r(T) * T^b`) vs Case 2 (eventually `r(T) * T^b < 10^4 * T`).
  by_cases hcase1 : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
      10000 * (⌊(N : ℝ) ^ (1 - ε_r)⌋₊ : ℝ) ≤
      (rScale d a (theta d p_m q / 4) p_0 q ⌊(N : ℝ) ^ (1 - ε_r)⌋₊ : ℝ) *
      (⌊(N : ℝ) ^ (1 - ε_r)⌋₊ : ℝ) ^ b
  · -- **CASE 1**: choose `p_* = p'`, invoke `Case1Seed.case1_seed`!
    refine ⟨p', (hpm0.trans hp0_p').le, hp'_pp.trans (hpp1.trans hp1hi), fun ε hε n_min => ?_⟩
    obtain ⟨T₁, _, hT₁⟩ := case1_seed (p_m := p_m) (p_0 := p_0) (p' := p') (a := a) (b := b)
      (b_err := b_err) (h := h) (c_link := c_link) hd_pos hq hθp'_pos (lt_trans hp0_pos hp0_p')
      (hp'_pp.trans (hpp1.trans hp1_lt1)) hberr0 hε
      (fun T hT => by
        obtain ⟨hM, hall⟩ := hlinks T hT
        refine ⟨hM, fun x y hxy _ _ hin hbuf hM_le => ⟨Or.inr trivial, (hall x y hxy hin hbuf hM_le).2⟩⟩)
    let M_need : ℕ := max (Nat.ceil ((2 * (max T₁ n_min : ℝ)) ^ (1 / (1 - ε_r))) + 1) 16
    obtain ⟨N, hN, hbig⟩ := hcase1 M_need
    let T := ⌊(N : ℝ) ^ (1 - ε_r)⌋₊
    have hT_ge : max T₁ n_min ≤ T := by
      by_cases h0 : max T₁ n_min = 0
      · rw [h0]; exact Nat.zero_le _
      · have h1 : (2 * (max T₁ n_min : ℝ)) ^ (1 / (1 - ε_r)) ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) ((le_max_left _ 16).trans hN)))
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith : (0 : ℝ) ≤ 1 - ε_r)
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : (1 - ε_r) ≠ 0), Real.rpow_one] at h2
        have hfl := Nat.sub_one_lt_floor ((N : ℝ) ^ (1 - ε_r))
        have hge1 : (1 : ℝ) ≤ (max T₁ n_min : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        exact Nat.le_floor (by
          have hge1' : (1 : ℝ) ≤ ((max T₁ n_min : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
          have : ((max T₁ n_min : ℕ) : ℝ) ≤ 2 * ((max T₁ n_min : ℕ) : ℝ) := by linarith
          exact this.trans (by exact_mod_cast h2))
    refine ⟨1000 * T, by have := (le_max_right T₁ n_min).trans hT_ge; omega,
      fun N_ext hNext => hT₁ T N_ext ((le_max_left T₁ n_min).trans hT_ge) hbig hNext⟩
  · -- **CASE 2**: choose `p_* = p_1`! Along all large `N` with `r(N) ≤ N^{2ε_r} * r(T)`, we have `r(N) = o(T)` and `100 * r(N) ≤ r(T) * T^b`!
    push Not at hcase1
    obtain ⟨M_c2, hMc2⟩ := hcase1
    refine ⟨p_1, (hpm0.trans (hp0p.trans hpp1)).le, hp1hi, fun ε hε n_min => ?_⟩
    -- Choose `D ≥ 16` so `4 / (D - 4) ≤ ε / 8` and `log(D / 4) > 3 * d * log 3 / ε_r + 1`.
    let D : ℕ := max (Nat.ceil (32 / ε) + 5) (Nat.ceil (4 * Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1)) + 5)
    have hD_ge16 : 16 ≤ D := by
      have : 4 * Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1) ≥ 4 * Real.exp 1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have : 0 ≤ 3 * (d : ℝ) * Real.log 3 / ε_r := div_nonneg (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3); positivity) hεr0.le
        linarith
      have hce : (10 : ℝ) < (Nat.ceil (4 * Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1)) : ℝ) := by
        have := Real.exp_one_gt_d9; linarith [Nat.le_ceil (4 * Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1))]
      have hce_nat : 11 ≤ Nat.ceil (4 * Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1)) := by
        have : 10 < Nat.ceil (4 * Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1)) := by exact_mod_cast hce
        omega
      have hmax : Nat.ceil (4 * Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1)) + 5 ≤ D := le_max_right _ _
      omega
    have hD_gt4 : (4 : ℝ) < (D : ℝ) := by exact_mod_cast (show 4 < D by omega)
    have hD_eps : 4 / ((D : ℝ) - 4) ≤ ε / 8 := by
      have h1 : 32 / ε ≤ (D : ℝ) - 4 := by
        have := Nat.le_ceil (32 / ε)
        have h2 : (Nat.ceil (32 / ε) : ℝ) + 5 ≤ (D : ℝ) := by exact_mod_cast (show Nat.ceil (32 / ε) + 5 ≤ D from le_max_left _ _)
        linarith
      rw [div_le_iff₀ (by linarith)]
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    have hD_exp : 3 * (d : ℝ) * Real.log 3 / ε_r + 1 < Real.log ((D : ℝ) / 4) := by
      have h1 : 4 * Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1) < (D : ℝ) := by
        have := Nat.le_ceil (4 * Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1))
        have h2 : (Nat.ceil (4 * Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1)) : ℝ) + 5 ≤ (D : ℝ) := by
          exact_mod_cast (show Nat.ceil (4 * Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1)) + 5 ≤ D from le_max_right _ _)
        linarith
      have h2 : Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1) < (D : ℝ) / 4 := by linarith
      calc 3 * (d : ℝ) * Real.log 3 / ε_r + 1
          = Real.log (Real.exp (3 * (d : ℝ) * Real.log 3 / ε_r + 1)) := (Real.log_exp _).symm
        _ < Real.log ((D : ℝ) / 4) := Real.log_lt_log (Real.exp_pos _) h2
    -- Density threshold from `Case1Seed.wired_box_testball_density` at `p_0`!
    obtain ⟨n_dens, _, hdens⟩ :=
      wired_box_testball_density hd_pos hp0_pos (hp0p.trans (hpp1.trans hp1_lt1)) hq
        (show 0 < 0.05 * theta d p_0 q by positivity) (show 0 < ε / 2 by positivity)
    let u : ℝ := theta d p_m q / 4
    have hu_pos : 0 < u := by dsimp only [u, p_m]; linarith [hthlo_pos]
    let C_D := chargeCD d D q u c_link
    have hCD_nn : 0 ≤ C_D := chargeCD_nonneg d D hq hu_pos hclink0
    let ov : ℕ := 2 * d * 401 ^ (d - 1)
    -- Choose `N_big` large enough so all quantitative inequalities hold at `N ≥ N_big`.
    let K_cd : ℝ := (D : ℝ) * C_D * (ov : ℝ) / (4 * (p_1 - p_plus)) * 1200000 + 100
    let C_err : ℝ := C_D * (3 : ℝ) ^ (4 * d) * ((D : ℝ) / ((D : ℝ) - 4))
    let N_log_need : ℝ := max
      ((3 * Real.log 3 / ε_r) * (Real.log ((D : ℝ) / 4) + (d : ℝ) * Real.log 3 + max 0 (Real.log (8 / ε)) + 1))
      (4 * (d : ℝ) + 1 + max 0 (Real.log (max (C_err * 4 / ε) 1)))
    let N_big : ℕ := max (max (max M_c2 (4 * n_min + 400)) (max (4 * n_dens + 400) 1000000))
      (max (Nat.ceil ((2 * (T₀ : ℝ)) ^ (1 / (1 - ε_r))) + 16)
        (max (Nat.ceil ((max (1000000 * K_cd) 1) ^ (3 / (2 * ε_r))) + 16)
          (Nat.ceil ((max (20000 * (40 * (d : ℝ) + 100)) 1) ^ (1 / ε_r)) + 16)))
    -- Pick a good `N ≥ N_big` from `LinksStep.exists_good_r_ratio`.
    have hgood := exists_good_r_ratio d a u p_0 q ε_r hεr0 (by linarith)
      (max N_big (Nat.ceil (Real.exp (max N_log_need 1)) + 16))
    obtain ⟨N, hN_ge, hratio⟩ := hgood
    let T : ℕ := ⌊(N : ℝ) ^ (1 - ε_r)⌋₊
    let r : ℕ := rScale d a u p_0 q N
    let n : ℕ := N / 4
    let a₀_root : ℕ := Nat.ceil ((92 / 100 : ℝ) * (n : ℝ))
    let a₁_root : ℕ := Nat.floor ((99 / 100 : ℝ) * (n : ℝ))
    let k_dep : ℕ := ⌊ε_r * Real.log (N : ℝ) / (3 * Real.log 3)⌋₊
    have hN_big : N_big ≤ N := (le_max_left _ _).trans hN_ge
    have hN_Mc2 : M_c2 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hN_big)
    have hN_nmin : 4 * n_min + 400 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hN_big)
    have hN_dens : 4 * n_dens + 400 ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hN_big)
    have hN_1e6 : 1000000 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hN_big)
    have hn_min_le : n_min ≤ n := by dsimp only [n]; omega
    have hdens_le : n_dens ≤ n := by dsimp only [n]; omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hT_ge_T₀ : T₀ ≤ T := by
      have h1 : (2 * (T₀ : ℝ)) ^ (1 / (1 - ε_r)) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (Nat.le_add_right _ 15) (((le_max_left _ _).trans (le_max_right _ _)).trans hN_big))))
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith : (0 : ℝ) ≤ 1 - ε_r)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : (1 - ε_r) ≠ 0), Real.rpow_one] at h2
      have hfl := Nat.sub_one_lt_floor ((N : ℝ) ^ (1 - ε_r))
      exact Nat.le_floor (le_trans (by linarith [show (0 : ℝ) ≤ (T₀ : ℝ) by positivity]) h2)
    have hT_16 : 16 ≤ T := hT₀16.trans hT_ge_T₀
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hT_le_Npow : (T : ℝ) ≤ (N : ℝ) ^ (1 - ε_r) := Nat.floor_le (by positivity)
    have hT_ge_half : (N : ℝ) ^ (1 - ε_r) / 2 ≤ (T : ℝ) := by
      have hfl := Nat.sub_one_lt_floor ((N : ℝ) ^ (1 - ε_r))
      have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 - ε_r) := by linarith [show (16 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT_16, hT_le_Npow]
      linarith
    -- Case 2 upper bound on `r`: `r(N) ≤ N^{2ε_r} * r(T) < 10^4 * N^{2ε_r} * T^{1-b}`!
    have hr_lt_c2 := hMc2 N hN_Mc2
    have hr_small_T : (r : ℝ) ≤ 10000 * (N : ℝ) ^ (2 * ε_r) * (T : ℝ) ^ (1 - b) := by
      have hrT_lt : (rScale d a u p_0 q T : ℝ) < 10000 * (T : ℝ) ^ (1 - b) := by
        have h1 : (rScale d a u p_0 q T : ℝ) * (T : ℝ) ^ b < 10000 * (T : ℝ) := hr_lt_c2
        have hb_pos : 0 < (T : ℝ) ^ b := Real.rpow_pos_of_pos hT_pos b
        have h2 : (T : ℝ) = (T : ℝ) ^ (1 - b) * (T : ℝ) ^ b := by
          rw [← Real.rpow_add hT_pos, show 1 - b + b = 1 by ring, Real.rpow_one]
        nlinarith [h1, h2, hb_pos]
      exact hratio.trans (by
        have := mul_le_mul_of_nonneg_left hrT_lt.le (show 0 ≤ (N : ℝ) ^ (2 * ε_r) by positivity)
        linarith)
    -- Deduce `20 * (r + 1) ≤ T` and `d * (2*r + 1) / (4*T + 1) ≤ 1/2` and `r ≤ N / 2`!
    have hT_b_ge_top : 10000 * (40 * (d : ℝ) + 100) * (N : ℝ) ^ (2 * ε_r) ≤ (T : ℝ) ^ b := by
      have h1 : (N : ℝ) ^ (1 - ε_r) / 2 ≤ (T : ℝ) := hT_ge_half
      have hN_b := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_big)))
      have h2 : (2 : ℝ) ^ b ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : b ≤ 1)
        simpa using this
      have hpow : (N : ℝ) ^ (b * (1 - ε_r)) / 2 ≤ (T : ℝ) ^ b := by
        calc (N : ℝ) ^ (b * (1 - ε_r)) / 2
            ≤ (N : ℝ) ^ (b * (1 - ε_r)) / (2 : ℝ) ^ b := div_le_div_of_nonneg_left (by positivity) (by positivity) h2
          _ = ((N : ℝ) ^ (1 - ε_r) / 2) ^ b := by rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hN_pos.le]; ring_nf
          _ ≤ (T : ℝ) ^ b := Real.rpow_le_rpow (by positivity) h1 hb0.le
      have hconst_N : 20000 * (40 * (d : ℝ) + 100) ≤ (N : ℝ) ^ ε_r := by
        have h1' : (max (20000 * (40 * (d : ℝ) + 100)) 1) ^ (1 / ε_r) ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_add_right _ 16) hN_b))
        have h2' := Real.rpow_le_rpow (by positivity) h1' hεr0.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hεr0.ne', Real.rpow_one] at h2'
        exact (le_max_left _ _).trans h2'
      have hexp_pos : 3 * ε_r ≤ b * (1 - ε_r) := by dsimp only [ε_r]; nlinarith [hb0, hb10]
      calc 10000 * (40 * (d : ℝ) + 100) * (N : ℝ) ^ (2 * ε_r)
          = (20000 * (40 * (d : ℝ) + 100)) * (N : ℝ) ^ (2 * ε_r) / 2 := by ring
        _ ≤ (N : ℝ) ^ ε_r * (N : ℝ) ^ (2 * ε_r) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_N (by positivity)) (by norm_num)
        _ = (N : ℝ) ^ (3 * ε_r) / 2 := by rw [← Real.rpow_add hN_pos]; ring_nf
        _ ≤ (N : ℝ) ^ (b * (1 - ε_r)) / 2 :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_pos) (by norm_num)
        _ ≤ (T : ℝ) ^ b := hpow
    have hr_ratio_T : (r : ℝ) ≤ (T : ℝ) / (40 * (d : ℝ) + 100) := by
      have hT_b_ge : 10000 * (40 * (d : ℝ) + 100) * (N : ℝ) ^ (2 * ε_r) ≤ (T : ℝ) ^ b := hT_b_ge_top
      have hTb_mul : (T : ℝ) ^ (1 - b) * (T : ℝ) ^ b = (T : ℝ) := by
        rw [← Real.rpow_add hT_pos, show 1 - b + b = 1 by ring, Real.rpow_one]
      have hpos' : 0 < (T : ℝ) ^ b := Real.rpow_pos_of_pos hT_pos b
      have h1 := mul_le_mul_of_nonneg_right hr_small_T hpos'.le
      have h2 := mul_le_mul_of_nonneg_left hT_b_ge (show 0 ≤ (r : ℝ) by positivity)
      rw [mul_assoc, hTb_mul] at h1
      have : (r : ℝ) * (40 * (d : ℝ) + 100) ≤ (T : ℝ) := by
        have hmul1 : (r : ℝ) * (10000 * (40 * (d : ℝ) + 100) * (N : ℝ) ^ (2 * ε_r)) ≤ (r : ℝ) * (T : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left hT_b_ge (Nat.cast_nonneg r)
        have hmul2 : (r : ℝ) * (T : ℝ) ^ b ≤ (10000 * (N : ℝ) ^ (2 * ε_r)) * (T : ℝ) := by
          calc (r : ℝ) * (T : ℝ) ^ b
              ≤ (10000 * (N : ℝ) ^ (2 * ε_r) * (T : ℝ) ^ (1 - b)) * (T : ℝ) ^ b :=
                mul_le_mul_of_nonneg_right hr_small_T hpos'.le
            _ = (10000 * (N : ℝ) ^ (2 * ε_r)) * ((T : ℝ) ^ (1 - b) * (T : ℝ) ^ b) := by ring
            _ = (10000 * (N : ℝ) ^ (2 * ε_r)) * (T : ℝ) := by rw [hTb_mul]
        have hcomb : (10000 * (N : ℝ) ^ (2 * ε_r)) * ((r : ℝ) * (40 * (d : ℝ) + 100)) ≤
            (10000 * (N : ℝ) ^ (2 * ε_r)) * (T : ℝ) := by
          calc _ = (r : ℝ) * (10000 * (40 * (d : ℝ) + 100) * (N : ℝ) ^ (2 * ε_r)) := by ring
            _ ≤ (r : ℝ) * (T : ℝ) ^ b := hmul1
            _ ≤ (10000 * (N : ℝ) ^ (2 * ε_r)) * (T : ℝ) := hmul2
        exact le_of_mul_le_mul_left hcomb (by positivity)
      exact (le_div_iff₀ (by positivity)).mpr this
    have hr1 : 1 ≤ r := by
      have hmin : min (Nat.ceil ((N : ℝ) ^ a)) (N / 2 + 1) ≤ r := by
        change min (Nat.ceil ((N : ℝ) ^ a)) (N / 2 + 1) ≤ rScale d a u p_0 q N
        rw [rScale]; dsimp only
        split
        · rename_i hS
          exact le_trans (min_le_left _ _) ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp (Finset.min'_mem _ hS)).2.1
        · exact min_le_right _ _
      exact le_trans (le_min (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos a)) (Nat.succ_pos _)) hmin
    have hrT : 20 * (r + 1) ≤ T := by
      have h1 : (r : ℝ) * (40 * (d : ℝ) + 100) ≤ (T : ℝ) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 40 * (d : ℝ) + 100)).mp hr_ratio_T
      have h2 : (r : ℝ) * 100 ≤ (T : ℝ) := by
        have hd_nn : (0 : ℝ) ≤ 40 * (d : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ 40 * (d : ℝ) + 100 by linarith) (Nat.cast_nonneg r)
        linarith
      have h3 : (20 * ((r : ℝ) + 1)) ≤ (T : ℝ) := by
        have hT16' : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_16
        have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        linarith
      exact_mod_cast h3
    have hsmall_r : (d : ℝ) * (2 * (r : ℝ) + 1) / (2 * (2 * (T : ℝ)) + 1) ≤ 1 / 2 := by
      have hden_pos : (0 : ℝ) < 2 * (2 * (T : ℝ)) + 1 := by
        have : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T; linarith
      rw [div_le_iff₀ hden_pos]
      have h1 : (r : ℝ) * (40 * (d : ℝ) + 100) ≤ (T : ℝ) :=
        (le_div_iff₀ (by
          have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith : (0 : ℝ) < 40 * (d : ℝ) + 100)).mp hr_ratio_T
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have h2 : (d : ℝ) * (2 * (r : ℝ) + 1) ≤ (r : ℝ) * (3 * (d : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hr1' hd_nn; linarith
      have h3 : (r : ℝ) * (3 * (d : ℝ)) ≤ (r : ℝ) * (40 * (d : ℝ) + 100) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)
      linarith
    have hr_le_half : r ≤ N / 2 := by
      have hT_le_N : T ≤ N := Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)).trans_eq (Real.rpow_one _))
      have : r ≤ T / 2 := by omega
      omega
    have hdef_exp : infDeficitProb d r N u p_0 q ≤ Real.exp (-(Real.log (N : ℝ)) ^ 2) :=
      infDeficitProb_le_of_rScale_le_half hr_le_half
    -- Now return `n` and run `annTreeStep` uniformly for every `N_ext ≥ 2 * n`!
    refine ⟨n, hn_min_le, fun N_ext hNext => ?_⟩
    let R_ext := max N_ext (4 * N)
    have hsub_ext : Box d N_ext ⊆ Box d R_ext := Box_subset_Box_lat (le_max_left _ _)
    have h0_lt_1 : a₀_root < a₁_root := by
      have h1 : (a₀_root : ℝ) < (92 / 100 : ℝ) * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (99 / 100 : ℝ) * (n : ℝ) - 1 < (a₁_root : ℝ) := Nat.sub_one_lt_floor _
      have hn_ge : (250000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 250000 ≤ n by dsimp only [n]; omega)
      exact_mod_cast (by linarith : (a₀_root : ℝ) < (a₁_root : ℝ))
    have ha1_lt_n : a₁_root < n := by
      have h2 : (a₁_root : ℝ) ≤ (99 / 100 : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
      have hn_ge : (250000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 250000 ≤ n by dsimp only [n]; omega)
      exact_mod_cast (by linarith : (a₁_root : ℝ) < (n : ℝ))
    -- Note `annTreeStep` works on `B_{R_ext}` (`R_ext ≥ 4 * N`); for `N_ext < 4 * N`, wired domination
    -- gives `φ^1_{B_{R_ext}, p_1}(seedEvent n) ≤ φ^1_{B_{N_ext}, p_1}(seedEvent n)`!
    let μ₀ := (regionGraph (Box d R_ext)).fkProb (wiredPartition (Box d R_ext)) p_0 q
    let μ_fin := annTreeStep p_plus p_1 q k_dep a₀_root a₁_root μ₀
    have hsw_fin : isSandwiched (regionGraph (Box d R_ext)) (wiredPartition (Box d R_ext)) p_0 p_1 q μ_fin :=
      annTreeStep_sandwiched hp0_pos hp0p.le hpp1 hp1_lt1 hq k_dep a₀_root a₁_root
        (isSandwiched_self _ _ hp0_pos.le (hp0p.trans hpp1).le hp1_lt1.le hq)
    -- Step A: `distProb μ_fin (crossCount root ≥ 2) ≤ 4/(D-4) + ... ≤ ε / 4` via `annular_tree_recursion`.
    -- Step B: `distProb μ_fin (¬ densEvent) ≤ φ^1_{B_{R_ext}, p_0}(¬ densEvent) ≤ ε / 2` via `hdens`.
    -- Step C: `densEvent ∧ crossCount root ≤ 1 → seedEvent n (9/10) (θ(p_1))` via `armToBdy_connected_of_crossCount_le_one`.
    -- Step D: `distProb μ_fin (seedEvent n) ≤ φ^1_{B_{R_ext}, p_1}(seedEvent n) ≤ φ^1_{B_{N_ext}, p_1}(seedEvent n)` via wired domination!
    have hdom_N : (regionGraph (Box d R_ext)).fkEventProb (wiredPartition (Box d R_ext)) p_1 q
          (seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega))) ≤
        (regionGraph (Box d N_ext)).fkEventProb (wiredPartition (Box d N_ext)) p_1 q
          (seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega))) := by
      have hdom := region_le_wired_expect hsub_ext (wiredPartition (Box d R_ext))
        (fun a b hab => by
          rcases hab with rfl | ⟨ha, hb⟩; exact Or.inl rfl
          have hbd : ∀ z ∈ Box d N_ext, z ∈ innerBoundary (Box d R_ext) → z ∈ innerBoundary (Box d N_ext) := fun z hz hzb => by
            obtain ⟨_, j, hj | hj⟩ := mem_innerBoundary_Box_iff.mp hzb
            · have := mem_Box_iff.mp hz j; exact mem_innerBoundary_Box_iff.mpr ⟨hz, j, Or.inl (by omega)⟩
            · have := mem_Box_iff.mp hz j; exact mem_innerBoundary_Box_iff.mpr ⟨hz, j, Or.inr (by omega)⟩
          by_cases h1 : a.1 ∈ Box d N_ext <;> by_cases h2 : b.1 ∈ Box d N_ext
          · exact Or.inr (Or.inr (Or.inl ⟨hbd a.1 h1 ha, hbd b.1 h2 hb⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbd a.1 h1 ha, h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, hbd b.1 h2 hb⟩)))
          · exact Or.inr (Or.inl ⟨h1, h2⟩))
        (lt_trans hp0_pos (hp0p.trans hpp1)) hp1_lt1 hq
        (fun ω => if @Decidable.decide (seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω) (Classical.propDecidable _) = true then 1 else 0)
        (fun ω₁ ω₂ hle => by
          dsimp only
          by_cases h1 : seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω₁
          · rw [if_pos (decide_eq_true h1), if_pos (decide_eq_true (seedEvent_inc _ ω₁ ω₂ hle h1))]
          · rw [if_neg (by simp [h1])]; split_ifs <;> norm_num)
      have heq_seed : ∀ ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)},
          seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega : n ≤ R_ext)) ω ↔
          seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega : n ≤ N_ext)) (resRegionCfg hsub_ext ω) :=
        fun _ => Iff.rfl
      unfold fkEventProb
      unfold fkExpect at hdom
      refine (Finset.sum_congr rfl fun ω _ => ?_).le.trans
        (hdom.trans_eq (Finset.sum_congr rfl fun ω _ => ?_))
      · dsimp only
        by_cases h : seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega : n ≤ R_ext)) ω
        · rw [if_pos h]
          split_ifs with ht
          · rw [mul_one]
          · exact (ht (@decide_eq_true _ (Classical.propDecidable _) ((heq_seed ω).mp h))).elim
        · rw [if_neg h]
          split_ifs with ht
          · exact (h ((heq_seed ω).mpr (@of_decide_eq_true _ (Classical.propDecidable _) ht))).elim
          · rw [mul_zero]
      · dsimp only
        by_cases h : seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega : n ≤ N_ext)) ω
        · rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) h), mul_one, if_pos h]
        · rw [if_neg (fun ht => h (@of_decide_eq_true _ (Classical.propDecidable _) ht)), mul_zero, if_neg h]
    refine le_trans ?_ hdom_N
    have hsw_seed := (hsw_fin.2.2
      (fun ω => if @Decidable.decide (seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω) (Classical.propDecidable _) = true then 1 else 0)
      (fun ω₁ ω₂ hle => by
        by_cases h1 : seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω₁
        · rw [if_pos (decide_eq_true h1), if_pos (decide_eq_true (seedEvent_inc _ ω₁ ω₂ hle h1))]
        · rw [if_neg (by simp [h1])]; split_ifs <;> norm_num)).2
    have hseed_eq : distExpect μ_fin (fun ω => if @Decidable.decide (seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω) (Classical.propDecidable _) = true then 1 else 0) =
        distProb μ_fin (seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega))) :=
      (distProb_eq_distExpect _ _).symm
    have hfe_eq : (regionGraph (Box d R_ext)).fkExpect (wiredPartition (Box d R_ext)) p_1 q
          (fun ω => if @Decidable.decide (seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω) (Classical.propDecidable _) = true then 1 else 0) =
        (regionGraph (Box d R_ext)).fkEventProb (wiredPartition (Box d R_ext)) p_1 q
          (seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega))) := by
      unfold fkExpect fkEventProb; refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp_all
    rw [hseed_eq, hfe_eq] at hsw_seed
    -- Bound `1 - distProb μ_fin (seedEvent)` via `distProb μ_fin (¬ dens) + distProb μ_fin (crossCount ≥ 2)`.
    have hdens_ev := hdens n R_ext hdens_le (by omega)
    let densEv (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}) : Prop :=
      ∀ (c : Site d) (r' : ℕ), isTestBall n c r' →
        (95 / 100 : ℝ) * theta d p_0 q * ((translateRegion c (Box d r')).card : ℝ) ≤
        (((translateRegion c (Box d r')).filter fun x =>
          armToBdy R_ext x ω).card : ℝ)
    have hdens_inc : ∀ ω₁ ω₂, ω₁ ≤ ω₂ → densEv ω₁ → densEv ω₂ := fun ω₁ ω₂ hle hd' c r' htb =>
      (hd' c r' htb).trans (Nat.cast_le.mpr (Finset.card_le_card fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hx1, harm⟩
        exact Finset.mem_filter.mpr ⟨hx1, armToBdy_inc x ω₁ ω₂ hle harm⟩))
    have hdens_prob : distProb μ_fin (fun ω => ¬ densEv ω) ≤ ε / 2 := by
      have hsw_d := (hsw_fin.2.2
        (fun ω => if @Decidable.decide (densEv ω) (Classical.propDecidable _) = true then 1 else 0)
        (fun ω₁ ω₂ hle => by
          by_cases h1 : densEv ω₁
          · rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) h1),
                if_pos (@decide_eq_true _ (Classical.propDecidable _) (hdens_inc ω₁ ω₂ hle h1))]
          · rw [if_neg (fun ht => h1 (@of_decide_eq_true _ (Classical.propDecidable _) ht))]; split_ifs <;> norm_num)).1
      rw [← distProb_eq_distExpect] at hsw_d
      have hcompl : distProb μ_fin (fun ω => ¬ densEv ω) = 1 - distProb μ_fin densEv := by
        unfold distProb
        have hpt : ∀ ω, (if @Decidable.decide (¬ densEv ω) (Classical.propDecidable _) = true then μ_fin ω else 0) =
            μ_fin ω - (if @Decidable.decide (densEv ω) (Classical.propDecidable _) = true then μ_fin ω else 0) :=
          fun ω => by by_cases h : densEv ω <;> simp [h]
        simp_rw [hpt, Finset.sum_sub_distrib, hsw_fin.2.1]
      have hfe_d : (regionGraph (Box d R_ext)).fkExpect (wiredPartition (Box d R_ext)) p_0 q
            (fun ω => if @Decidable.decide (densEv ω) (Classical.propDecidable _) = true then 1 else 0) =
          (regionGraph (Box d R_ext)).fkEventProb (wiredPartition (Box d R_ext)) p_0 q densEv := by
        unfold fkExpect fkEventProb; refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp_all
      rw [hcompl]; rw [hfe_d] at hsw_d
      have hbad_ev : (regionGraph (Box d R_ext)).fkEventProb (wiredPartition (Box d R_ext)) p_0 q (fun ω => ¬ densEv ω) ≤ ε / 2 := by
        have h1 : (regionGraph (Box d R_ext)).fkEventProb (wiredPartition (Box d R_ext)) p_0 q (fun ω => ¬ densEv ω) =
            (regionGraph (Box d R_ext)).fkEventProb (wiredPartition (Box d R_ext)) p_0 q (fun ω =>
              ∃ c r, isTestBall n c r ∧
                (((translateRegion c (Box d r)).filter fun x => armToBdy R_ext x ω).card : ℝ) <
                (theta d p_0 q - 0.05 * theta d p_0 q) * ((translateRegion c (Box d r)).card : ℝ)) := by
          unfold fkEventProb; refine Finset.sum_congr rfl fun ω _ => ?_
          have hiff : (¬ densEv ω) ↔ ∃ c r, isTestBall n c r ∧
              (((translateRegion c (Box d r)).filter fun x => armToBdy R_ext x ω).card : ℝ) <
              (theta d p_0 q - 0.05 * theta d p_0 q) * ((translateRegion c (Box d r)).card : ℝ) := by
            dsimp only [densEv]; push Not; constructor <;>
              rintro ⟨c, r', htb, hlt⟩ <;> exact ⟨c, r', htb, by linarith⟩
          by_cases h : ¬ densEv ω
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (mt hiff.mpr h)]
        exact h1.le.trans hdens_ev.le
      have hsum_p0 := (regionGraph (Box d R_ext)).sum_fkProb_eq_one (wiredPartition (Box d R_ext)) hp0_pos.le (hp0p.trans (hpp1.trans hp1_lt1)).le hq0
      have hcompl_p0 : (regionGraph (Box d R_ext)).fkEventProb (wiredPartition (Box d R_ext)) p_0 q (fun ω => ¬ densEv ω) =
          1 - (regionGraph (Box d R_ext)).fkEventProb (wiredPartition (Box d R_ext)) p_0 q densEv := by
        unfold fkEventProb
        have hpt : ∀ ω, @ite ℝ (¬ densEv ω) (Classical.propDecidable _)
              ((regionGraph (Box d R_ext)).fkProb (wiredPartition (Box d R_ext)) p_0 q ω) 0 =
            (regionGraph (Box d R_ext)).fkProb (wiredPartition (Box d R_ext)) p_0 q ω -
            @ite ℝ (densEv ω) (Classical.propDecidable _)
              ((regionGraph (Box d R_ext)).fkProb (wiredPartition (Box d R_ext)) p_0 q ω) 0 :=
          fun ω => by
            by_cases h : densEv ω
            · rw [ite_eq_right (not_not.mpr h), ite_eq_left h, sub_self]
            · rw [ite_eq_left h, ite_eq_right h, sub_zero]
        have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun ω _ => hpt ω
        rw [Finset.sum_sub_distrib, hsum_p0] at hsum_eq
        exact hsum_eq
      linarith [hbad_ev, hcompl_p0, hsw_d]
    have himp : ∀ ω, densEv ω → crossCount h0_lt_1.le (resAnnCfg (by omega : a₁_root ≤ R_ext) ω) ≤ 1 →
        seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω := by
      intro ω hden hcc
      have htb0 : isTestBall n (0 : Site d) (n / 10) :=
        ⟨by have h1 : n ≤ 20 * (n / 10) := by
              have hdiv := Nat.div_add_mod n 10; have hmod := Nat.mod_lt n (by norm_num : 0 < 10)
              have hn25 : 250000 ≤ n := by dsimp only [n]; omega
              omega
            have h1r : (n : ℝ) ≤ 20 * ((n / 10 : ℕ) : ℝ) := by exact_mod_cast h1
            linarith,
         by have h1 : 10 * (n / 10) ≤ n := by have := Nat.div_mul_le_self n 10; omega
            have h1r : 10 * ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
            linarith,
         fun z hz => Box_subset_Box_lat (by omega : n / 10 ≤ (9 * n) / 10)
           (by rw [mem_translateRegion_iff] at hz; simpa using hz)⟩
      have hne0 : ((translateRegion (0 : Site d) (Box d (n / 10))).filter fun x =>
          armToBdy R_ext x ω).Nonempty :=
        Finset.card_pos.mp (by
          have h1 := hden 0 (n / 10) htb0
          have hc : (0 : ℝ) < ((translateRegion (0 : Site d) (Box d (n / 10))).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨0, mem_translateRegion_iff.mpr (by simpa using zero_mem_Box d (n / 10))⟩
          have hpos : (0 : ℝ) < _ := lt_of_lt_of_le (by positivity) h1
          exact_mod_cast hpos)
      obtain ⟨r0, hr0⟩ := hne0
      rcases Finset.mem_filter.mp hr0 with ⟨hr0_b, hr0_arm⟩
      have hr0_a0 : r0 ∈ Box d a₀_root := Box_subset_Box_lat (by
        have h1 : (92 / 100 : ℝ) * (n : ℝ) ≤ (a₀_root : ℝ) := Nat.le_ceil _
        have hn_ge : (250000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 250000 ≤ n by dsimp only [n]; omega)
        have hdiv : 10 * (n / 10) ≤ n := by have := Nat.div_mul_le_self n 10; omega
        have hdiv_r : (10 : ℝ) * ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv
        have : ((n / 10 : ℕ) : ℝ) ≤ (a₀_root : ℝ) := by linarith
        exact_mod_cast this) (by rw [mem_translateRegion_iff] at hr0_b; simpa using hr0_b)
      refine ⟨⟨r0, Box_subset_Box_lat (by omega) hr0_a0⟩, fun c r' htb => ?_⟩
      have hrate : (9 / 10 : ℝ) * theta d p_1 q ≤ (95 / 100 : ℝ) * theta d p_0 q := by linarith [hθp1_le]
      have hcard_conn : (((translateRegion c (Box d r')).filter fun x => armToBdy R_ext x ω).card) ≤
          (((translateRegion c (Box d r')).filter fun x =>
            ∃ hx : x ∈ Box d n, (regionGraph (Box d n)).connRel freePartition
              (resRegionCfg (Box_subset_Box_lat (by omega : n ≤ R_ext)) ω)
              ⟨r0, Box_subset_Box_lat (by omega) hr0_a0⟩ ⟨x, hx⟩).card) := by
        refine Finset.card_le_card fun x hx => ?_
        rcases Finset.mem_filter.mp hx with ⟨hxc, hxa⟩
        have hx_a0 : x ∈ Box d a₀_root := by
          have hx90 := htb.2.2 hxc
          have h1 : (92 / 100 : ℝ) * (n : ℝ) ≤ (a₀_root : ℝ) := Nat.le_ceil _
          have hn_ge : (250000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 250000 ≤ n by dsimp only [n]; omega)
          have hdiv : 10 * ((9 * n) / 10) ≤ 9 * n := by have := Nat.div_mul_le_self (9 * n) 10; omega
          have hdiv_r : (10 : ℝ) * (((9 * n) / 10 : ℕ) : ℝ) ≤ 9 * (n : ℝ) := by exact_mod_cast hdiv
          exact Box_subset_Box_lat (by
            have : (((9 * n) / 10 : ℕ) : ℝ) ≤ (a₀_root : ℝ) := by linarith
            exact_mod_cast this) hx90
        have hconn_a1 := armToBdy_connected_of_crossCount_le_one h0_lt_1 (by omega : a₁_root < R_ext)
          ω hcc hr0_a0 hx_a0 hr0_arm hxa
        have hx_n : x ∈ Box d n := Box_subset_Box_lat (by omega) hx_a0
        let ωn := resRegionCfg (Box_subset_Box_lat (by omega : n ≤ R_ext)) ω
        have hconn_n : (regionGraph (Box d n)).connRel freePartition ωn
            ⟨r0, Box_subset_Box_lat (by omega) hr0_a0⟩ ⟨x, hx_n⟩ := by
          have hlift : ∀ p r : {w : Site d // w ∈ Box d a₁_root},
              (regionGraph (Box d a₁_root)).connRel freePartition
                (resRegionCfg (Box_subset_Box_lat (by omega : a₁_root ≤ R_ext)) ω) p r →
              (regionGraph (Box d n)).connRel freePartition ωn
                ⟨p.1, Box_subset_Box_lat ha1_lt_n.le p.2⟩ ⟨r.1, Box_subset_Box_lat ha1_lt_n.le r.2⟩ := by
            intro p r hpr; induction hpr with
            | rel a b hab =>
              rcases hab with rfl | ⟨e, he, hend⟩
              · exact Relation.EqvGen.refl _
              · refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, inducedEdges_mono (Box_subset_Box_lat ha1_lt_n.le) e.2⟩,
                  show ωn ⟨e.1, inducedEdges_mono (Box_subset_Box_lat ha1_lt_n.le) e.2⟩ = true from he, ?_⟩)
                rcases hend with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                · exact Or.inl ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁_root} => z.1) h1'),
                    Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁_root} => z.1) h2')⟩
                · exact Or.inr ⟨Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁_root} => z.1) h1'),
                    Subtype.ext (congrArg (fun z : {w : Site d // w ∈ Box d a₁_root} => z.1) h2')⟩
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ i1 i2 => exact Relation.EqvGen.trans _ _ _ i1 i2
          exact hlift ⟨r0, Box_subset_Box_lat (by omega) hr0_a0⟩ ⟨x, Box_subset_Box_lat (by omega) hx_a0⟩ hconn_a1
        exact Finset.mem_filter.mpr ⟨hxc, hx_n, hconn_n⟩
      exact (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)).trans
        ((hden c r' htb).trans (Nat.cast_le.mpr hcard_conn))
    -- Bound `distProb μ_fin (crossCount ≥ 2) ≤ ε / 2` by `annTreeStep` induction + `annular_tree_recursion`.
    let Z_err : ℝ := C_D * ((Box d N).card : ℝ) * ((Box d N).card * (Box d N).card * (Box d N).card : ℝ) * Real.exp (-(Real.log (N : ℝ)) ^ 2)
    let w_min : ℕ := (a₁_root - a₀_root) / 3 ^ k_dep
    have ha₁_root_R : a₁_root ≤ R_ext := by
      have : n ≤ N := by dsimp only [n]; omega
      exact le_trans ha1_lt_n.le (le_trans this (le_trans (by omega : N ≤ 4 * N) (le_max_right _ _)))
    have ha₁_root_2N : 2 * a₁_root < N := by
      have : n = N / 4 := rfl
      have := Nat.div_mul_le_self N 4
      omega
    have ha₁_root_NR : a₁_root + N ≤ R_ext := by
      have : a₁_root ≤ N := by omega
      have : 4 * N ≤ R_ext := le_max_right _ _
      omega
    have hZ_step : ∀ (j a₀ a₁ : ℕ)
        (hlt : a₀ < a₁) (hle : a₁ ≤ a₁_root), w_min * 3 ^ j ≤ a₁ - a₀ →
        ∀ (μ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)} → ℝ),
          isSandwiched (regionGraph (Box d R_ext)) (wiredPartition (Box d R_ext)) p_0 p_1 q μ →
          distExpect (annTreeStep p_plus p_1 q j a₀ a₁ μ)
            (fun ω => ((crossCount hlt.le (resAnnCfg (le_trans hle ha₁_root_R) ω) - 1 : ℕ) : ℝ)) ≤
          ((4 / (D : ℝ)) ^ j * ((Box d N).card : ℝ) + 4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err) := by
      intro j; induction j with
      | zero =>
        intro a₀ a₁ hlt hle _ μ hμ
        simp only [annTreeStep, pow_zero, one_mul]
        have h1 : distExpect μ (fun ω => ((crossCount hlt.le (resAnnCfg (le_trans hle ha₁_root_R) ω) - 1 : ℕ) : ℝ)) ≤
            ((Box d N).card : ℝ) := by
          calc _ ≤ distExpect μ (fun _ => ((Box d N).card : ℝ)) :=
                distExpect_mono hμ.1 fun ω => by
                  exact_mod_cast (Nat.sub_le _ 1).trans ((crossCount_le_card_Box hlt.le _).trans
                    (Finset.card_le_card (Box_subset_Box_lat (by omega))))
            _ = ((Box d N).card : ℝ) := by unfold distExpect; rw [← Finset.sum_mul, hμ.2.1, one_mul]
        have hnn1 : 0 ≤ 4 / ((D : ℝ) - 4) := div_nonneg (by norm_num) (by linarith)
        have hnn2 : 0 ≤ ((D : ℝ) / ((D : ℝ) - 4)) * Z_err :=
          mul_nonneg (div_nonneg (by linarith) (by linarith)) (by dsimp only [Z_err]; positivity)
        linarith
      | succ j ih =>
        intro a₀ a₁ hlt hle hw μ hμ
        set w := a₁ - a₀; set b₁ := a₀ + w / 3; set b₂ := a₁ - w / 3
        have hw_mid : 12000 * T ≤ b₂ - b₁ := by
          have hw_ge : w_min ≤ b₂ - b₁ := by
            have h3j : 3 ≤ 3 ^ (j + 1) := by
              rw [pow_succ]; exact Nat.le_mul_of_pos_left 3 (pow_pos (by norm_num) j)
            have h3w : 3 * w_min ≤ w := by
              calc 3 * w_min = w_min * 3 := Nat.mul_comm _ _
                _ ≤ w_min * 3 ^ (j + 1) := Nat.mul_le_mul_left _ h3j
                _ ≤ w := hw
            omega
          exact le_trans (by
            -- Follows directly from `w_min ≥ (1/100) * N^(1 - ε_r/3)` and `T ≤ N^(1 - ε_r)`.
            have h3k : (3 : ℝ) ^ k_dep ≤ (N : ℝ) ^ (ε_r / 3) := by
              have hfl : (k_dep : ℝ) ≤ ε_r * Real.log (N : ℝ) / (3 * Real.log 3) := Nat.floor_le (by
                have := Real.log_nonneg hN_ge1; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3); positivity)
              have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
              have := (le_div_iff₀ (by positivity : 0 < 3 * Real.log 3)).mp hfl
              calc (3 : ℝ) ^ k_dep = Real.exp ((k_dep : ℝ) * Real.log 3) := by
                    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
                _ ≤ Real.exp ((ε_r / 3) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
                _ = (N : ℝ) ^ (ε_r / 3) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]
            have hw_r : (N : ℝ) ^ (1 - ε_r / 3) / 100 ≤ (w_min : ℝ) := by
              have ha_diff : (N : ℝ) / 60 ≤ ((a₁_root - a₀_root : ℕ) : ℝ) := by
                have h1 : (a₀_root : ℝ) < (92 / 100 : ℝ) * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
                have h2 : (99 / 100 : ℝ) * (n : ℝ) - 1 < (a₁_root : ℝ) := Nat.sub_one_lt_floor _
                have h3 : (N : ℝ) / 4 - 1 ≤ (n : ℝ) := by
                  have : N < 4 * (n + 1) := by dsimp only [n]; omega
                  have : (N : ℝ) < 4 * ((n : ℝ) + 1) := by exact_mod_cast this
                  linarith
                have h4 : (1000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_1e6
                have : ((a₁_root - a₀_root : ℕ) : ℝ) = (a₁_root : ℝ) - (a₀_root : ℝ) := Nat.cast_sub h0_lt_1.le
                linarith
              have hdiv : ((a₁_root - a₀_root : ℕ) : ℝ) / (3 : ℝ) ^ k_dep - 1 ≤ (w_min : ℝ) := by
                have hk : a₁_root - a₀_root < (w_min + 1) * 3 ^ k_dep := by
                  calc a₁_root - a₀_root
                      = 3 ^ k_dep * w_min + (a₁_root - a₀_root) % 3 ^ k_dep := (Nat.div_add_mod _ _).symm
                    _ < 3 ^ k_dep * w_min + 3 ^ k_dep := Nat.add_lt_add_left (Nat.mod_lt _ (pow_pos (by norm_num : 0 < 3) k_dep)) _
                    _ = (w_min + 1) * 3 ^ k_dep := by ring
                have hkr : ((a₁_root - a₀_root : ℕ) : ℝ) < ((w_min : ℝ) + 1) * (3 : ℝ) ^ k_dep := by exact_mod_cast hk
                have := (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 3) k_dep)).mpr hkr
                linarith
              have hfrac : (N : ℝ) ^ (1 - ε_r / 3) / 60 ≤ ((a₁_root - a₀_root : ℕ) : ℝ) / (3 : ℝ) ^ k_dep := by
                have hrewrite : (N : ℝ) ^ (1 - ε_r / 3) / 60 = ((N : ℝ) / 60) / (N : ℝ) ^ (ε_r / 3) := by
                  rw [show (N : ℝ) ^ (1 - ε_r / 3) = (N : ℝ) / (N : ℝ) ^ (ε_r / 3) by
                    rw [Real.rpow_sub hN_pos, Real.rpow_one]]
                  rw [div_div, mul_comm ((N : ℝ) ^ (ε_r / 3)) 60, ← div_div]
                calc (N : ℝ) ^ (1 - ε_r / 3) / 60
                    = ((N : ℝ) / 60) / (N : ℝ) ^ (ε_r / 3) := hrewrite
                  _ ≤ ((a₁_root - a₀_root : ℕ) : ℝ) / (N : ℝ) ^ (ε_r / 3) :=
                      div_le_div_of_nonneg_right ha_diff (Real.rpow_nonneg hN_pos.le _)
                  _ ≤ ((a₁_root - a₀_root : ℕ) : ℝ) / (3 : ℝ) ^ k_dep :=
                      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (by norm_num) _) h3k
              have hN_pow_150 : (150 : ℝ) ≤ (N : ℝ) ^ (1 - ε_r / 3) := by
                have h1 : (1000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_1e6
                have h2 : (1 / 2 : ℝ) ≤ 1 - ε_r / 3 := by linarith [hεr_lt]
                calc (150 : ℝ) ≤ 1000 := by norm_num
                  _ = (1000000 : ℝ) ^ (1 / 2 : ℝ) := by
                      rw [show (1000000 : ℝ) = (1000 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
                  _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
                  _ ≤ (N : ℝ) ^ (1 - ε_r / 3) := Real.rpow_le_rpow_of_exponent_le hN_ge1 h2
              linarith
            have hT_cmp : 12000 * (T : ℝ) ≤ (N : ℝ) ^ (1 - ε_r / 3) / 100 := by
              have hN_kcd := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_big)))
              have h1 : (max (1000000 * K_cd) 1) ^ (3 / (2 * ε_r)) ≤ (N : ℝ) :=
                (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil _ ≤ N by omega))
              have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 2 * ε_r / 3)
              rw [← Real.rpow_mul (by positivity), show 3 / (2 * ε_r) * (2 * ε_r / 3) = 1 by field_simp [hεr0.ne'],
                Real.rpow_one] at h2
              have h3 : 1000000 * K_cd ≤ (N : ℝ) ^ (2 * ε_r / 3) := (le_max_left _ _).trans h2
              have h4 : (N : ℝ) ^ (1 - ε_r) * (N : ℝ) ^ (2 * ε_r / 3) = (N : ℝ) ^ (1 - ε_r / 3) := by
                rw [← Real.rpow_add hN_pos]; congr 1; ring
              have hK_ge : 1200000 ≤ 1000000 * K_cd := by
                dsimp only [K_cd]; have : 0 ≤ (D : ℝ) * C_D * (ov : ℝ) / (4 * (p_1 - p_plus)) * 1200000 := by positivity
                linarith
              calc 12000 * (T : ℝ)
                  ≤ 12000 * (N : ℝ) ^ (1 - ε_r) := mul_le_mul_of_nonneg_left hT_le_Npow (by norm_num)
                _ = (N : ℝ) ^ (1 - ε_r) * (1200000 / 100) := by ring
                _ ≤ (N : ℝ) ^ (1 - ε_r) * ((N : ℝ) ^ (2 * ε_r / 3) / 100) :=
                    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hK_ge.trans h3) (by norm_num))
                      (Real.rpow_nonneg hN_pos.le _)
                _ = (N : ℝ) ^ (1 - ε_r / 3) / 100 := by rw [← mul_div_assoc, h4]
            have : (12000 * T : ℝ) ≤ (w_min : ℝ) := by linarith
            exact_mod_cast this) hw_ge
        let μ₁ := annTreeStep p_plus p_1 q j a₀ b₁ μ
        let μ₂ := annTreeStep p_plus p_1 q j b₂ a₁ μ₁
        have hsw₁ := annTreeStep_sandwiched hp0_pos hp0p.le hpp1 hp1_lt1 hq j a₀ b₁ hμ
        have hsw₂ := annTreeStep_sandwiched hp0_pos hp0p.le hpp1 hp1_lt1 hq j b₂ a₁ hsw₁
        have hrec := annular_rec_step hd (by omega : 1 ≤ T) (by omega : 1 ≤ D)
          (show a₀ < b₁ by omega) (show b₁ < b₂ by omega) (show b₂ < a₁ by omega)
          (by omega : 2 * a₁ < N) (by omega : a₁ + N ≤ R_ext) hw_mid hr1 hrT hp0_pos hp0p.le hpp1 hp1_lt1 hq hu_pos hclink0 hsmall_r
          (fun z _ sa sb ha hb hdist => by
            let Λ := translateRegion z (Box d (200 * T))
            have hlink_call := (hlinks T hT_ge_T₀).2 sa sb
              (fun i => by
                have h1 := hdist i
                have h2 : (100 * r : ℝ) ≤ (rScale d a u p_0 q T : ℝ) * (T : ℝ) ^ b := by
                  calc (100 * (r : ℝ))
                      ≤ (100 * ((N : ℝ) ^ (2 * ε_r) * (rScale d a u p_0 q T : ℝ))) := by linarith [hratio]
                    _ = (rScale d a u p_0 q T : ℝ) * (100 * (N : ℝ) ^ (2 * ε_r)) := by ring
                    _ ≤ (rScale d a u p_0 q T : ℝ) * (T : ℝ) ^ b :=
                        mul_le_mul_of_nonneg_left (le_trans (by
                          have h1 : (100 : ℝ) ≤ 10000 * (40 * (d : ℝ) + 100) := by
                            have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith
                          exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le _)) hT_b_ge_top) (Nat.cast_nonneg _)
                linarith [show ((sb i - sa i).natAbs : ℝ) ≤ 12 * (r : ℝ) by exact_mod_cast h1])
              (Λ_in := Λ) (Λ := Λ) (Finset.Subset.refl Λ)
              (fun q' hq' x hx => by
                rw [mem_translateRegion_iff, mem_Box_iff] at hx ⊢; intro i
                have hqa := hq' i
                have ha' := mem_Box_iff.mp (mem_translateRegion_iff.mp ha) i
                have hb' := mem_Box_iff.mp (mem_translateRegion_iff.mp hb) i
                have h1 := hx i; simp only [Pi.sub_apply] at ha' hb' h1 ⊢; constructor <;> omega)
              (hlinks T hT_ge_T₀).1
            have h10_200 : 10 * T + r ≤ 200 * T := by omega
            have hsub_in : translateRegion z (Box d (10 * T + r)) ⊆ Λ :=
              translateBox_sub_translateBox (fun j => by simp only [Pi.sub_apply, sub_self, Int.natAbs_zero]; omega)
            exact ⟨hsub_in ha, hsub_in hb, hlink_call.1.trans_eq (by
              unfold fkEventProb
              refine Finset.sum_congr rfl fun ω _ => ?_
              have hiff : (∃ (hx : sa ∈ Λ) (hy : sb ∈ Λ), (regionGraph Λ).connRel freePartition (resRegionCfg (Finset.Subset.refl Λ) ω) ⟨sa, hx⟩ ⟨sb, hy⟩) ↔
                  (regionGraph Λ).connRel freePartition ω ⟨sa, hsub_in ha⟩ ⟨sb, hsub_in hb⟩ :=
                ⟨fun ⟨_, _, hcr⟩ => hcr, fun hcr => ⟨hsub_in ha, hsub_in hb, hcr⟩⟩
              by_cases h1 : (regionGraph Λ).connRel freePartition ω ⟨sa, hsub_in ha⟩ ⟨sb, hsub_in hb⟩
              · rw [if_pos (hiff.mpr h1), if_pos h1]
              · rw [if_neg (mt hiff.mp h1), if_neg h1])⟩)
          hsw₂
        -- Exact coefficient `1/D + ... ≤ 2/D`, `E_{μ₂}[m₀] ≤ 2 * (1 + Z j)`, and error `≤ Z_err`.
        exact hrec.trans (by
          have hw_sub : w_min * 3 ^ j ≤ w / 3 := by
            have h3 : 3 * (w_min * 3 ^ j) ≤ w := by
              calc 3 * (w_min * 3 ^ j) = w_min * (3 ^ j * 3) := by ring
                _ = w_min * 3 ^ (j + 1) := by rw [← pow_succ]
                _ ≤ w := hw
            omega
          have hb₁_R : b₁ ≤ R_ext := le_trans (by omega : b₁ ≤ a₁) (le_trans hle ha₁_root_R)
          have hih1 : distExpect μ₁ (fun ω => ((crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) - 1 : ℕ) : ℝ)) ≤
              (4 / (D : ℝ)) ^ j * ((Box d N).card : ℝ) + 4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err :=
            ih a₀ b₁ (by omega) (by omega) (by omega) μ hμ
          have ha₁_R : a₁ ≤ R_ext := le_trans hle ha₁_root_R
          have hih2 : distExpect μ₂ (fun ω => ((crossCount (show b₂ ≤ a₁ by omega) (resAnnCfg ha₁_R ω) - 1 : ℕ) : ℝ)) ≤
              (4 / (D : ℝ)) ^ j * ((Box d N).card : ℝ) + 4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err :=
            ih b₂ a₁ (by omega) hle (by omega) μ₁ hsw₁
          have heq1 := annTreeStep_ext hp0_pos hp0p.le hpp1 hp1_lt1 hq j b₂ a₁ μ₁
            (fun ω => ((crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) : ℕ) : ℝ))
            (fun ω₁ ω₂ h => by
              congr 2; funext e
              exact h ⟨e.1, annEdges_sub_Box hb₁_R e.2⟩
                (Finset.disjoint_left.mp (annEdges_disjoint_of_le (a₀ := a₀) (a₁ := a₁) (show b₁ ≤ b₂ by omega)).2.2 e.2))
          have hm1 : distExpect μ₁ (fun ω => ((crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) : ℕ) : ℝ)) ≤
              1 + ((4 / (D : ℝ)) ^ j * ((Box d N).card : ℝ) + 4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err) := by
            have hle_pt : ∀ (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}),
                ((crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) : ℕ) : ℝ) ≤
                1 + ((crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) - 1 : ℕ) : ℝ) := fun ω => by
              exact_mod_cast (show crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) ≤
                1 + (crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) - 1) by omega)
            have hmono := distExpect_mono hsw₁.1 hle_pt
            have hadd : distExpect μ₁ (fun ω => 1 + ((crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) - 1 : ℕ) : ℝ)) =
                1 + distExpect μ₁ (fun ω => ((crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) - 1 : ℕ) : ℝ)) := by
              unfold distExpect; simp_rw [mul_add, mul_one]; rw [Finset.sum_add_distrib, hsw₁.2.1]
            linarith [hmono, hadd, hih1]
          have hm2 : distExpect μ₂ (fun ω => ((crossCount (show b₂ ≤ a₁ by omega) (resAnnCfg ha₁_R ω) : ℕ) : ℝ)) ≤
              1 + ((4 / (D : ℝ)) ^ j * ((Box d N).card : ℝ) + 4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err) := by
            have hle_pt : ∀ (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d R_ext)}),
                ((crossCount (show b₂ ≤ a₁ by omega) (resAnnCfg ha₁_R ω) : ℕ) : ℝ) ≤
                1 + ((crossCount (show b₂ ≤ a₁ by omega) (resAnnCfg ha₁_R ω) - 1 : ℕ) : ℝ) := fun ω => by
              exact_mod_cast (show crossCount (show b₂ ≤ a₁ by omega) (resAnnCfg ha₁_R ω) ≤
                1 + (crossCount (show b₂ ≤ a₁ by omega) (resAnnCfg ha₁_R ω) - 1) by omega)
            have hmono := distExpect_mono hsw₂.1 hle_pt
            have hadd : distExpect μ₂ (fun ω => 1 + ((crossCount (show b₂ ≤ a₁ by omega) (resAnnCfg ha₁_R ω) - 1 : ℕ) : ℝ)) =
                1 + distExpect μ₂ (fun ω => ((crossCount (show b₂ ≤ a₁ by omega) (resAnnCfg ha₁_R ω) - 1 : ℕ) : ℝ)) := by
              unfold distExpect; simp_rw [mul_add, mul_one]; rw [Finset.sum_add_distrib, hsw₂.2.1]
            linarith [hmono, hadd, hih2]
          have hcoef : 1 / (D : ℝ) + C_D * (ov : ℝ) / (4 * (p_1 - p_plus) *
              (((b₂ - (b₂ - b₁) / 4 - (b₁ + (b₂ - b₁) / 4)) / (1000 * T) + 1 : ℕ) : ℝ)) ≤ 2 / (D : ℝ) := by
            let K_cur : ℕ := (b₂ - (b₂ - b₁) / 4 - (b₁ + (b₂ - b₁) / 4)) / (1000 * T) + 1
            have hK_nat : b₂ - b₁ ≤ 2000 * T * K_cur := by
              have hhalf : (b₂ - b₁) / 2 ≤ b₂ - (b₂ - b₁) / 4 - (b₁ + (b₂ - b₁) / 4) := by omega
              have hdiv_ge : ((b₂ - b₁) / 2) / (1000 * T) + 1 ≤ K_cur :=
                Nat.add_le_add_right (Nat.div_le_div_right hhalf) 1
              have hmod : ((b₂ - b₁) / 2) % (1000 * T) < 1000 * T := Nat.mod_lt _ (by omega : 0 < 1000 * T)
              have h1 : (b₂ - b₁) / 2 + 1 ≤ 1000 * T * (((b₂ - b₁) / 2) / (1000 * T) + 1) := by
                have hda := Nat.div_add_mod ((b₂ - b₁) / 2) (1000 * T)
                rw [mul_add, mul_one]; omega
              have h2 : b₂ - b₁ ≤ 2 * ((b₂ - b₁) / 2 + 1) := by omega
              calc b₂ - b₁ ≤ 2 * ((b₂ - b₁) / 2 + 1) := h2
                _ ≤ 2 * (1000 * T * (((b₂ - b₁) / 2) / (1000 * T) + 1)) := Nat.mul_le_mul_left 2 h1
                _ ≤ 2 * (1000 * T * K_cur) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hdiv_ge)
                _ = 2000 * T * K_cur := by ring
            have hK_ge : ((b₂ - b₁ : ℕ) : ℝ) / (2000 * (T : ℝ)) ≤ (K_cur : ℝ) :=
              (div_le_iff₀ (by positivity : (0 : ℝ) < 2000 * (T : ℝ))).mpr (by
                exact_mod_cast (hK_nat.trans_eq (Nat.mul_comm _ _)))
            have hK_pos : (0 : ℝ) < (K_cur : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
            have hw_ge_cur : w_min ≤ b₂ - b₁ := by
              have h3j : 3 ≤ 3 ^ (j + 1) := by
                rw [pow_succ]; exact Nat.le_mul_of_pos_left 3 (pow_pos (by norm_num) j)
              have h3w : 3 * w_min ≤ w := by
                calc 3 * w_min = w_min * 3 := Nat.mul_comm _ _
                  _ ≤ w_min * 3 ^ (j + 1) := Nat.mul_le_mul_left _ h3j
                  _ ≤ w := hw
              omega
            have hw_sub_le : (w_min : ℝ) ≤ ((b₂ - b₁ : ℕ) : ℝ) := by exact_mod_cast hw_ge_cur
            have hK_cd_bd : (D : ℝ) * C_D * (ov : ℝ) / (4 * (p_1 - p_plus)) * 2000 * (T : ℝ) ≤ ((b₂ - b₁ : ℕ) : ℝ) := by
              have hN_kcd := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN_big)))
              have h2 : (max (1000000 * K_cd) 1) ^ (3 / (2 * ε_r)) ≤ (N : ℝ) :=
                (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil _ ≤ N by omega))
              have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : (0 : ℝ) ≤ 2 * ε_r / 3)
              rw [← Real.rpow_mul (by positivity), show 3 / (2 * ε_r) * (2 * ε_r / 3) = 1 by field_simp [hεr0.ne'],
                Real.rpow_one] at h3
              have h4 : 1000000 * K_cd ≤ (N : ℝ) ^ (2 * ε_r / 3) := (le_max_left _ _).trans h3
              have h5 : (N : ℝ) ^ (1 - ε_r) * (N : ℝ) ^ (2 * ε_r / 3) = (N : ℝ) ^ (1 - ε_r / 3) := by
                rw [← Real.rpow_add hN_pos]; congr 1; ring
              have h6 : 1000000 * K_cd * (T : ℝ) ≤ (N : ℝ) ^ (1 - ε_r / 3) := by
                calc 1000000 * K_cd * (T : ℝ)
                    ≤ (N : ℝ) ^ (2 * ε_r / 3) * (N : ℝ) ^ (1 - ε_r) :=
                      mul_le_mul h4 hT_le_Npow (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
                  _ = (N : ℝ) ^ (1 - ε_r / 3) := by rw [mul_comm, h5]
              have h7 : (N : ℝ) ^ (1 - ε_r / 3) / 100 ≤ (w_min : ℝ) := by
                have h3k : (3 : ℝ) ^ k_dep ≤ (N : ℝ) ^ (ε_r / 3) := by
                  have hfl : (k_dep : ℝ) ≤ ε_r * Real.log (N : ℝ) / (3 * Real.log 3) := Nat.floor_le (by
                    have := Real.log_nonneg hN_ge1; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3); positivity)
                  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
                  have := (le_div_iff₀ (by positivity : 0 < 3 * Real.log 3)).mp hfl
                  calc (3 : ℝ) ^ k_dep = Real.exp ((k_dep : ℝ) * Real.log 3) := by
                        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
                    _ ≤ Real.exp ((ε_r / 3) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
                    _ = (N : ℝ) ^ (ε_r / 3) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]
                have ha_diff : (N : ℝ) / 60 ≤ ((a₁_root - a₀_root : ℕ) : ℝ) := by
                  have h1 : (a₀_root : ℝ) < (92 / 100 : ℝ) * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
                  have h2 : (99 / 100 : ℝ) * (n : ℝ) - 1 < (a₁_root : ℝ) := Nat.sub_one_lt_floor _
                  have h3 : (N : ℝ) / 4 - 1 ≤ (n : ℝ) := by
                    have : N < 4 * (n + 1) := by dsimp only [n]; omega
                    have : (N : ℝ) < 4 * ((n : ℝ) + 1) := by exact_mod_cast this
                    linarith
                  have h4 : (1000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_1e6
                  have : ((a₁_root - a₀_root : ℕ) : ℝ) = (a₁_root : ℝ) - (a₀_root : ℝ) := Nat.cast_sub h0_lt_1.le
                  linarith
                have hdiv : ((a₁_root - a₀_root : ℕ) : ℝ) / (3 : ℝ) ^ k_dep - 1 ≤ (w_min : ℝ) := by
                  have hk : a₁_root - a₀_root < (w_min + 1) * 3 ^ k_dep := by
                    calc a₁_root - a₀_root
                        = 3 ^ k_dep * w_min + (a₁_root - a₀_root) % 3 ^ k_dep := (Nat.div_add_mod _ _).symm
                      _ < 3 ^ k_dep * w_min + 3 ^ k_dep := Nat.add_lt_add_left (Nat.mod_lt _ (pow_pos (by norm_num : 0 < 3) k_dep)) _
                      _ = (w_min + 1) * 3 ^ k_dep := by ring
                  have hkr : ((a₁_root - a₀_root : ℕ) : ℝ) < ((w_min : ℝ) + 1) * (3 : ℝ) ^ k_dep := by exact_mod_cast hk
                  have := (div_lt_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 3) k_dep)).mpr hkr
                  linarith
                have hfrac : (N : ℝ) ^ (1 - ε_r / 3) / 60 ≤ ((a₁_root - a₀_root : ℕ) : ℝ) / (3 : ℝ) ^ k_dep := by
                  have hrewrite : (N : ℝ) ^ (1 - ε_r / 3) / 60 = ((N : ℝ) / 60) / (N : ℝ) ^ (ε_r / 3) := by
                    rw [show (N : ℝ) ^ (1 - ε_r / 3) = (N : ℝ) / (N : ℝ) ^ (ε_r / 3) by
                      rw [Real.rpow_sub hN_pos, Real.rpow_one]]
                    rw [div_div, mul_comm ((N : ℝ) ^ (ε_r / 3)) 60, ← div_div]
                  calc (N : ℝ) ^ (1 - ε_r / 3) / 60
                      = ((N : ℝ) / 60) / (N : ℝ) ^ (ε_r / 3) := hrewrite
                    _ ≤ ((a₁_root - a₀_root : ℕ) : ℝ) / (N : ℝ) ^ (ε_r / 3) :=
                        div_le_div_of_nonneg_right ha_diff (Real.rpow_nonneg hN_pos.le _)
                    _ ≤ ((a₁_root - a₀_root : ℕ) : ℝ) / (3 : ℝ) ^ k_dep :=
                        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (by norm_num) _) h3k
                have hN_pow_150 : (150 : ℝ) ≤ (N : ℝ) ^ (1 - ε_r / 3) := by
                  have h1 : (1000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_1e6
                  have h2 : (1 / 2 : ℝ) ≤ 1 - ε_r / 3 := by linarith [hεr_lt]
                  calc (150 : ℝ) ≤ 1000 := by norm_num
                    _ = (1000000 : ℝ) ^ (1 / 2 : ℝ) := by
                        rw [show (1000000 : ℝ) = (1000 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
                    _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
                    _ ≤ (N : ℝ) ^ (1 - ε_r / 3) := Real.rpow_le_rpow_of_exponent_le hN_ge1 h2
                linarith
              -- Actually use `hK_nat` directly: `1000000 * K_cd * T` vs `100 * w_min`!
              have hK_100 : (D : ℝ) * C_D * (ov : ℝ) / (4 * (p_1 - p_plus)) * 2000 * (T : ℝ) ≤
                  (1000000 * K_cd * (T : ℝ)) / 100 := by
                dsimp only [K_cd]; have : 0 ≤ (D : ℝ) * C_D * (ov : ℝ) / (4 * (p_1 - p_plus)) * (T : ℝ) := by positivity
                linarith
              exact hK_100.trans ((div_le_div_of_nonneg_right h6 (by norm_num)).trans (h7.trans hw_sub_le))
            have hterm : C_D * (ov : ℝ) / (4 * (p_1 - p_plus) * (K_cur : ℝ)) ≤ 1 / (D : ℝ) := by
              have hden_pos : 0 < 4 * (p_1 - p_plus) * (K_cur : ℝ) := by positivity
              rw [div_le_div_iff₀ hden_pos (by linarith : (0 : ℝ) < D)]
              have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (p_1 - p_plus))).mp
                (show ((D : ℝ) * C_D * (ov : ℝ)) / (4 * (p_1 - p_plus)) ≤ (K_cur : ℝ) by
                  have h' : (D : ℝ) * C_D * (ov : ℝ) / (4 * (p_1 - p_plus)) ≤
                      ((b₂ - b₁ : ℕ) : ℝ) / (2000 * (T : ℝ)) :=
                    (le_div_iff₀ (by positivity : (0 : ℝ) < 2000 * (T : ℝ))).mpr (by linarith [hK_cd_bd])
                  exact h'.trans hK_ge)
              linarith
            have hadd : 1 / (D : ℝ) + 1 / (D : ℝ) = 2 / (D : ℝ) := by ring
            linarith [hterm, hadd]
          have hfixed : (4 / (D : ℝ)) * (1 + (4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err)) + Z_err =
              4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err := by
            field_simp [show (D : ℝ) ≠ 0 by linarith, show (D : ℝ) - 4 ≠ 0 by linarith]; ring
          have herr_le : C_D * ((Box d a₁).card : ℝ) *
              ((∑ r₀ ∈ (Finset.range ((b₂ - (b₂ - b₁) / 4 - (b₁ + (b₂ - b₁) / 4)) / (1000 * T) + 1)).image
                  (fun i => (b₁ + (b₂ - b₁) / 4) + i * (1000 * T)),
                ∑ z ∈ surfaceMesh d r₀ T, (translateRegion z (Box d (10 * T))).card : ℕ) : ℝ) *
              infDeficitProb d r N u p_0 q ≤ Z_err := by
            let m_lo_c := b₁ + (b₂ - b₁) / 4
            let m_hi_c := b₂ - (b₂ - b₁) / 4
            let K_c := (m_hi_c - m_lo_c) / (1000 * T) + 1
            let rad_c := (Finset.range K_c).image fun i => m_lo_c + i * (1000 * T)
            have hbc_le : (∑ r₀ ∈ rad_c, ∑ z ∈ surfaceMesh d r₀ T, (translateRegion z (Box d (10 * T))).card) ≤
                (Box d N).card * (Box d N).card * (Box d N).card := by
              have hK_le : K_c ≤ (Box d N).card := by
                have h1 : K_c ≤ N := by
                  have h2 : m_hi_c - m_lo_c ≤ b₂ - b₁ := by dsimp only [m_lo_c, m_hi_c]; omega
                  have h3 : (m_hi_c - m_lo_c) / (1000 * T) ≤ m_hi_c - m_lo_c := Nat.div_le_self _ _
                  have h4 : b₂ - b₁ ≤ a₁ := by omega
                  have h5 : 2 * a₁ < N := by omega
                  omega
                have h2 : N ≤ 2 * N + 1 := by omega
                have h3 : 2 * N + 1 ≤ (2 * N + 1) ^ d := Nat.le_self_pow (by omega) _
                rw [card_Box]; exact h1.trans (h2.trans h3)
              have hrad_le : rad_c.card ≤ (Box d N).card :=
                Finset.card_image_le.trans (by simpa using hK_le)
              have h10T_le : (Box d (10 * T)).card ≤ (Box d N).card :=
                Finset.card_le_card (Box_subset_Box_lat (by omega))
              calc ∑ r₀ ∈ rad_c, ∑ z ∈ surfaceMesh d r₀ T, (translateRegion z (Box d (10 * T))).card
                  ≤ ∑ r₀ ∈ rad_c, ∑ _z ∈ surfaceMesh d r₀ T, (Box d N).card :=
                    Finset.sum_le_sum fun r₀ _ => Finset.sum_le_sum fun z _ => by
                      rw [card_translateRegion_eq]; exact h10T_le
                _ = ∑ r₀ ∈ rad_c, (surfaceMesh d r₀ T).card * (Box d N).card :=
                    Finset.sum_congr rfl fun r₀ _ => by rw [Finset.sum_const, smul_eq_mul]
                _ ≤ ∑ _r₀ ∈ rad_c, (Box d N).card * (Box d N).card :=
                    Finset.sum_le_sum fun r₀ hr₀ => Nat.mul_le_mul_right _ (by
                      rcases Finset.mem_image.mp hr₀ with ⟨i, hi, rfl⟩
                      have hi_lt := Finset.mem_range.mp hi
                      have hmul_le : i * (1000 * T) ≤ m_hi_c - m_lo_c := by
                        calc i * (1000 * T) ≤ ((m_hi_c - m_lo_c) / (1000 * T)) * (1000 * T) :=
                              Nat.mul_le_mul_right _ (by omega)
                          _ ≤ m_hi_c - m_lo_c := Nat.div_mul_le_self _ _
                      have hr_le_N : m_lo_c + i * (1000 * T) ≤ N := by
                        have : m_hi_c ≤ a₁ := by dsimp only [m_hi_c]; omega
                        omega
                      exact Finset.card_le_card fun z hz =>
                        Box_subset_Box_lat hr_le_N (mem_innerBoundary_Box_iff.mp (Finset.mem_filter.mp hz).1).1)
                _ = rad_c.card * ((Box d N).card * (Box d N).card) := by rw [Finset.sum_const, smul_eq_mul]
                _ ≤ (Box d N).card * ((Box d N).card * (Box d N).card) := Nat.mul_le_mul_right _ hrad_le
                _ = (Box d N).card * (Box d N).card * (Box d N).card := (Nat.mul_assoc _ _ _).symm
            dsimp only [Z_err]
            have h1 : ((Box d a₁).card : ℝ) ≤ ((Box d N).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Box_subset_Box_lat (by omega)))
            have h2 : ((∑ r₀ ∈ rad_c, ∑ z ∈ surfaceMesh d r₀ T, (translateRegion z (Box d (10 * T))).card : ℕ) : ℝ) ≤
                ((Box d N).card * (Box d N).card * (Box d N).card : ℝ) := by exact_mod_cast hbc_le
            have hprod : C_D * ((Box d a₁).card : ℝ) *
                ((∑ r₀ ∈ rad_c, ∑ z ∈ surfaceMesh d r₀ T, (translateRegion z (Box d (10 * T))).card : ℕ) : ℝ) ≤
                C_D * ((Box d N).card : ℝ) * ((Box d N).card * (Box d N).card * (Box d N).card : ℝ) := by
              calc _ = C_D * (((Box d a₁).card : ℝ) * _) := by ring
                _ ≤ C_D * (((Box d N).card : ℝ) * ((Box d N).card * (Box d N).card * (Box d N).card : ℝ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hCD_nn
                _ = _ := by ring
            exact mul_le_mul hprod hdef_exp
              (by unfold infDeficitProb; rw [dif_pos (by omega)]; exact Real.sSup_nonneg fun _ ⟨_, _, _, hEq⟩ => hEq ▸ fkEventProb_nonneg _ _ hp0_pos.le (hp0p.trans (hpp1.trans hp1_lt1)).le hq0 _)
              (by positivity)
          have hlin : (2 / (D : ℝ)) * (distExpect μ₂ (fun ω => ((crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) : ℕ) : ℝ)) +
              distExpect μ₂ (fun ω => ((crossCount (show b₂ ≤ a₁ by omega) (resAnnCfg ha₁_R ω) : ℕ) : ℝ))) ≤
              (4 / (D : ℝ)) * (1 + ((4 / (D : ℝ)) ^ j * ((Box d N).card : ℝ) + 4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err)) := by
            have hsum_m := add_le_add (heq1.trans_le hm1) hm2
            have := mul_le_mul_of_nonneg_left hsum_m (show 0 ≤ 2 / (D : ℝ) by positivity)
            exact this.trans_eq (by ring)
          have hcalc : (4 / (D : ℝ)) * (1 + ((4 / (D : ℝ)) ^ j * ((Box d N).card : ℝ) + 4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err)) + Z_err =
              (4 / (D : ℝ)) ^ (j + 1) * ((Box d N).card : ℝ) + 4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err := by
            calc (4 / (D : ℝ)) * (1 + ((4 / (D : ℝ)) ^ j * ((Box d N).card : ℝ) + 4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err)) + Z_err
                = (4 / (D : ℝ)) * ((4 / (D : ℝ)) ^ j * ((Box d N).card : ℝ)) +
                    ((4 / (D : ℝ)) * (1 + (4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err)) + Z_err) := by ring
              _ = (4 / (D : ℝ)) ^ (j + 1) * ((Box d N).card : ℝ) + 4 / ((D : ℝ) - 4) + ((D : ℝ) / ((D : ℝ) - 4)) * Z_err := by
                    rw [hfixed, pow_succ]; ring
          have hcoef_step := mul_le_mul_of_nonneg_right hcoef (show 0 ≤
              distExpect μ₂ (fun ω => ((crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) : ℕ) : ℝ)) +
              distExpect μ₂ (fun ω => ((crossCount (show b₂ ≤ a₁ by omega) (resAnnCfg ha₁_R ω) : ℕ) : ℝ)) from
            add_nonneg
              (Finset.sum_nonneg fun _ _ => mul_nonneg (hsw₂.1 _) (Nat.cast_nonneg _))
              (Finset.sum_nonneg fun _ _ => mul_nonneg (hsw₂.1 _) (Nat.cast_nonneg _)))
          have hsplit_m : distExpect μ₂ (fun ω => ((crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) +
              crossCount (show b₂ ≤ a₁ by omega) (resAnnCfg ha₁_R ω) : ℕ) : ℝ)) =
              distExpect μ₂ (fun ω => ((crossCount (show a₀ ≤ b₁ by omega) (resAnnCfg hb₁_R ω) : ℕ) : ℝ)) +
              distExpect μ₂ (fun ω => ((crossCount (show b₂ ≤ a₁ by omega) (resAnnCfg ha₁_R ω) : ℕ) : ℝ)) := by
            unfold distExpect; simp_rw [Nat.cast_add, mul_add, Finset.sum_add_distrib]
          rw [hsplit_m]
          exact (add_le_add (hcoef_step.trans hlin) herr_le).trans_eq hcalc)
    have hroot_ex := hZ_step k_dep a₀_root a₁_root h0_lt_1 le_rfl (Nat.div_mul_le_self _ _) μ₀
      (isSandwiched_self _ _ hp0_pos.le (hp0p.trans hpp1).le hp1_lt1.le hq)
    have hprob_cc : distProb μ_fin (fun ω => 2 ≤ crossCount h0_lt_1.le (resAnnCfg (by omega : a₁_root ≤ R_ext) ω)) ≤
        distExpect μ_fin (fun ω => ((crossCount h0_lt_1.le (resAnnCfg (by omega : a₁_root ≤ R_ext) ω) - 1 : ℕ) : ℝ)) := by
      unfold distProb distExpect; refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with h
      · have h2 : 2 ≤ crossCount h0_lt_1.le (resAnnCfg (by omega) ω) := @of_decide_eq_true _ (Classical.propDecidable _) h
        have h1 : (1 : ℝ) ≤ ((crossCount h0_lt_1.le (resAnnCfg (by omega) ω) - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _ - 1)
        exact (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left h1 (hsw_fin.1 ω))
      · exact mul_nonneg (hsw_fin.1 ω) (Nat.cast_nonneg _)
    have hlogN_ge : max N_log_need 1 ≤ Real.log (N : ℝ) := by
      have hN_err := (le_max_right _ _).trans hN_ge
      have h1 : Real.exp (max N_log_need 1) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil _ ≤ N by omega))
      calc max N_log_need 1 = Real.log (Real.exp (max N_log_need 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
    have hterm1 : (4 / (D : ℝ)) ^ k_dep * ((Box d N).card : ℝ) ≤ ε / 8 := by
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hlog_D : 3 * (d : ℝ) * Real.log 3 / ε_r + 1 < Real.log ((D : ℝ) / 4) := hD_exp
      have hk_lo : ε_r * Real.log (N : ℝ) / (3 * Real.log 3) - 1 < (k_dep : ℝ) := Nat.sub_one_lt_floor _
      have hk_nn : 0 ≤ ε_r * Real.log (N : ℝ) / (3 * Real.log 3) := by
        have := Real.log_nonneg hN_ge1; positivity
      have hbox_le : ((Box d N).card : ℝ) ≤ (3 : ℝ) ^ d * (N : ℝ) ^ d := by
        rw [card_Box]; push_cast; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
      have hratio_eq : (4 / (D : ℝ)) ^ k_dep = Real.exp (-(k_dep : ℝ) * Real.log ((D : ℝ) / 4)) := by
        rw [show (4 / (D : ℝ)) = ((D : ℝ) / 4)⁻¹ by rw [inv_div], inv_pow,
            ← Real.exp_log (pow_pos (by linarith : (0 : ℝ) < (D : ℝ) / 4) k_dep),
            ← Real.exp_neg, Real.log_pow]; ring_nf
      have hlog_box : (3 : ℝ) ^ d * (N : ℝ) ^ d = Real.exp ((d : ℝ) * Real.log 3 + (d : ℝ) * Real.log (N : ℝ)) := by
        rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by norm_num),
            Real.exp_natCast_mul, Real.exp_log hN_pos]
      have hlog_bd : (3 * Real.log 3 / ε_r) * (Real.log ((D : ℝ) / 4) + (d : ℝ) * Real.log 3 + max 0 (Real.log (8 / ε)) + 1) ≤
          Real.log (N : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hlogN_ge)
      have hexp_mul : Real.log ((D : ℝ) / 4) + (d : ℝ) * Real.log 3 + Real.log (8 / ε) ≤
          ε_r * Real.log (N : ℝ) / (3 * Real.log 3) := by
        have hpos' : 0 < 3 * Real.log 3 / ε_r := by positivity
        have h2 : Real.log ((D : ℝ) / 4) + (d : ℝ) * Real.log 3 + max 0 (Real.log (8 / ε)) + 1 ≤
            Real.log (N : ℝ) / (3 * Real.log 3 / ε_r) := (le_div_iff₀ hpos').mpr (by linarith [hlog_bd])
        have h3 : Real.log (N : ℝ) / (3 * Real.log 3 / ε_r) = ε_r * Real.log (N : ℝ) / (3 * Real.log 3) := by
          field_simp [hlog3.ne', hεr0.ne']
        linarith [le_max_right (0 : ℝ) (Real.log (8 / ε))]
      have hprod_ge : (d : ℝ) * Real.log (N : ℝ) + (d : ℝ) * Real.log 3 + Real.log (8 / ε) ≤
          (k_dep : ℝ) * Real.log ((D : ℝ) / 4) := by
        have hD_pos_l : 0 < Real.log ((D : ℝ) / 4) := by
          have : 0 ≤ 3 * (d : ℝ) * Real.log 3 / ε_r := by positivity
          linarith [hlog_D]
        have h1 : (ε_r * Real.log (N : ℝ) / (3 * Real.log 3)) * (3 * (d : ℝ) * Real.log 3 / ε_r + 1) ≤
            (ε_r * Real.log (N : ℝ) / (3 * Real.log 3)) * Real.log ((D : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hlog_D.le hk_nn
        have hsimp : (ε_r * Real.log (N : ℝ) / (3 * Real.log 3)) * (3 * (d : ℝ) * Real.log 3 / ε_r + 1) =
            (d : ℝ) * Real.log (N : ℝ) + ε_r * Real.log (N : ℝ) / (3 * Real.log 3) := by
          field_simp [hlog3.ne', hεr0.ne']
        have h2 : (ε_r * Real.log (N : ℝ) / (3 * Real.log 3) - 1) * Real.log ((D : ℝ) / 4) ≤
            (k_dep : ℝ) * Real.log ((D : ℝ) / 4) := mul_le_mul_of_nonneg_right hk_lo.le hD_pos_l.le
        linarith [h1, hsimp, h2, hexp_mul]
      rw [hratio_eq]
      calc Real.exp (-(k_dep : ℝ) * Real.log ((D : ℝ) / 4)) * ((Box d N).card : ℝ)
          ≤ Real.exp (-(k_dep : ℝ) * Real.log ((D : ℝ) / 4)) * ((3 : ℝ) ^ d * (N : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hbox_le (Real.exp_pos _).le
        _ = Real.exp ((d : ℝ) * Real.log 3 + (d : ℝ) * Real.log (N : ℝ) - (k_dep : ℝ) * Real.log ((D : ℝ) / 4)) := by
            rw [hlog_box, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-Real.log (8 / ε)) := Real.exp_le_exp.mpr (by linarith [hprod_ge])
        _ = ε / 8 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hterm3 : ((D : ℝ) / ((D : ℝ) - 4)) * Z_err ≤ ε / 4 := by
      have hlog_ge : 4 * (d : ℝ) + 1 + max 0 (Real.log (max (C_err * 4 / ε) 1)) ≤ Real.log (N : ℝ) :=
        (le_max_right _ _).trans ((le_max_left _ _).trans hlogN_ge)
      have hlog_1 : 1 ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hlogN_ge
      have hbox4 : ((Box d N).card : ℝ) * (((Box d N).card : ℝ) * ((Box d N).card : ℝ) * ((Box d N).card : ℝ)) ≤
          (3 : ℝ) ^ (4 * d) * (N : ℝ) ^ (4 * d) := by
        have hb : ((Box d N).card : ℝ) ≤ (3 : ℝ) ^ d * (N : ℝ) ^ d := by
          rw [card_Box]; push_cast; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
        calc _ ≤ ((3 : ℝ) ^ d * (N : ℝ) ^ d) * (((3 : ℝ) ^ d * (N : ℝ) ^ d) * ((3 : ℝ) ^ d * (N : ℝ) ^ d) * ((3 : ℝ) ^ d * (N : ℝ) ^ d)) := by gcongr
          _ = (3 : ℝ) ^ (4 * d) * (N : ℝ) ^ (4 * d) := by
              rw [show 4 * d = d + d + d + d by omega, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]; ring
      have hquad : 4 * (d : ℝ) * Real.log (N : ℝ) + Real.log (max (C_err * 4 / ε) 1) ≤ (Real.log (N : ℝ)) ^ 2 := by
        have h2 : 4 * (d : ℝ) * Real.log (N : ℝ) + Real.log (max (C_err * 4 / ε) 1) ≤
            (4 * (d : ℝ) + max 0 (Real.log (max (C_err * 4 / ε) 1))) * Real.log (N : ℝ) := by
          have : Real.log (max (C_err * 4 / ε) 1) ≤ max 0 (Real.log (max (C_err * 4 / ε) 1)) * Real.log (N : ℝ) :=
            (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) hlog_1)
          linarith
        nlinarith [hlog_ge, hlog_1, h2]
      have hpow_exp : (N : ℝ) ^ (4 * d) = Real.exp (4 * (d : ℝ) * Real.log (N : ℝ)) := by
        rw [show 4 * (d : ℝ) * Real.log (N : ℝ) = ((4 * d : ℕ) : ℝ) * Real.log (N : ℝ) by push_cast; ring,
            Real.exp_natCast_mul, Real.exp_log hN_pos]
      calc ((D : ℝ) / ((D : ℝ) - 4)) * Z_err
          ≤ C_err * (N : ℝ) ^ (4 * d) * Real.exp (-(Real.log (N : ℝ)) ^ 2) := by
            dsimp only [Z_err, C_err]
            calc ((D : ℝ) / ((D : ℝ) - 4)) * (C_D * ((Box d N).card : ℝ) * (((Box d N).card : ℝ) * ((Box d N).card : ℝ) * ((Box d N).card : ℝ)) * Real.exp (-(Real.log (N : ℝ)) ^ 2))
                = ((D : ℝ) / ((D : ℝ) - 4)) * C_D * (((Box d N).card : ℝ) * (((Box d N).card : ℝ) * ((Box d N).card : ℝ) * ((Box d N).card : ℝ))) * Real.exp (-(Real.log (N : ℝ)) ^ 2) := by ring
              _ ≤ ((D : ℝ) / ((D : ℝ) - 4)) * C_D * ((3 : ℝ) ^ (4 * d) * (N : ℝ) ^ (4 * d)) * Real.exp (-(Real.log (N : ℝ)) ^ 2) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbox4 (mul_nonneg (div_nonneg (by linarith) (by linarith)) hCD_nn)) (Real.exp_pos _).le
              _ = _ := by ring
        _ = C_err * Real.exp (4 * (d : ℝ) * Real.log (N : ℝ) - (Real.log (N : ℝ)) ^ 2) := by
            rw [hpow_exp, mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ C_err * Real.exp (-Real.log (max (C_err * 4 / ε) 1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hquad]))
              (by dsimp only [C_err]; exact mul_nonneg (mul_nonneg hCD_nn (by positivity)) (div_nonneg (by linarith) (by linarith)))
        _ = C_err / max (C_err * 4 / ε) 1 := by
            rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))]; ring
        _ ≤ ε / 4 := by
            by_cases h0 : C_err = 0
            · rw [h0, zero_div]; positivity
            · have hpos : 0 < C_err := lt_of_le_of_ne (by dsimp only [C_err]; exact mul_nonneg (mul_nonneg hCD_nn (by positivity)) (div_nonneg (by linarith) (by linarith))) (Ne.symm h0)
              have h1 : C_err * 4 / ε ≤ max (C_err * 4 / ε) 1 := le_max_left _ _
              rw [div_le_iff₀ (by positivity)]
              have := (div_le_iff₀ hε).mp h1
              linarith
    have hbad_cc : distProb μ_fin (fun ω => 2 ≤ crossCount h0_lt_1.le (resAnnCfg (by omega : a₁_root ≤ R_ext) ω)) ≤ ε / 2 :=
      hprob_cc.trans (hroot_ex.trans (by linarith [hterm1, hD_eps, hterm3]))
    have hcompl_seed : distProb μ_fin (fun ω => ¬ seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω) ≤ ε := by
      have hsub : ∀ ω, (¬ seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω) →
          (¬ densEv ω) ∨ (2 ≤ crossCount h0_lt_1.le (resAnnCfg (by omega : a₁_root ≤ R_ext) ω)) := fun ω hns => by
        by_contra hno; push Not at hno; exact hns (himp ω hno.1 (by omega))
      have hunion : distProb μ_fin (fun ω => ¬ seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω) ≤
          distProb μ_fin (fun ω => ¬ densEv ω) +
          distProb μ_fin (fun ω => 2 ≤ crossCount h0_lt_1.le (resAnnCfg (by omega : a₁_root ≤ R_ext) ω)) := by
        unfold distProb; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases h : ¬ seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω
        · rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) h)]
          rcases hsub ω h with h1 | h2
          · rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) h1)]; split_ifs; linarith [hsw_fin.1 ω]; linarith
          · rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) h2)]; split_ifs; linarith [hsw_fin.1 ω]; linarith
        · rw [ite_eq_right (fun hd => h (@of_decide_eq_true _ (Classical.propDecidable _) hd))]; split_ifs <;> linarith [hsw_fin.1 ω]
      linarith [hunion, hdens_prob, hbad_cc]
    have hcompl_eq : distProb μ_fin (fun ω => ¬ seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω) =
        1 - distProb μ_fin (seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega))) := by
      unfold distProb
      have hpt : ∀ ω, (if @Decidable.decide (¬ seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω) (Classical.propDecidable _) = true then μ_fin ω else 0) =
          μ_fin ω - (if @Decidable.decide (seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω) (Classical.propDecidable _) = true then μ_fin ω else 0) :=
        fun ω => by
          by_cases h : seedEvent n (9 / 10) (theta d p_1 q) (Box_subset_Box_lat (by omega)) ω
          · rw [ite_eq_right (fun hd => (@of_decide_eq_true _ (Classical.propDecidable _) hd) h),
                ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) h), sub_self]
          · rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) h),
                ite_eq_right (fun hd => h (@of_decide_eq_true _ (Classical.propDecidable _) hd)), sub_zero]
      simp_rw [hpt, Finset.sum_sub_distrib, hsw_fin.2.1]
    linarith [hsw_seed, hcompl_seed, hcompl_eq]

end FkSlab
