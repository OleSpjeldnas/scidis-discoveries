import FkSlab.LinksStep

/-!
# §3 Amplification, Joins (`lemma_links`), and §4 Case 1 (`FkSlab.LinksAmplify`)

Formalizes the remainder of §3 and §4 Case 1 from `proof.tex`:
1. `exists_good_partition_of_bad_measure`: partitions `[p_a, p_b]` into `K` consecutive
   subintervals `[α_r, β_r]` each containing Lebesgue measure `μ_piece` of a measurable
   good parameter set `𝒢`.
2. `fk_cov_le_cond_mean_osc_add_fill`: law of total covariance upper bound under
   exterior conditioning on `E₀ = inducedEdges (z + B_J)`:
     `Cov(1_A, ω_e) ≤ Δ_J + P(A_fill ∧ ¬A)`.
3. `ballConn` and `ballConn_fill_implies_U`: geometric proof that if `z + B_I` lies
   strictly inside `B_w` and disjoint from both endpoint balls `B_v(0)` and `B_v(L)`,
   then filling `z + B_J` can create a `B_w`-connection between the endpoint balls only
   when `eventU z (3*J) I` occurs.
4. `fk_box_amplification`: amplifies an axial step from `deficit_axial_step` to a
   `2m`-ball-to-`2m`-ball connection inside `B_{7T}` (within free `B_{10T}`) with
   failure probability `≤ T^(-c_2)` at `p_b`.
5. `lemma_links`: §3 *Joins* — deterministic station sequence + union bound using
   `TorusLocal.exists_good_local_param` and `PowerLaw.fk_power_law_h`.
6. `case1_seed`: §4 Case 1 — when `r(T) T^b ≥ 10^4 T`, establishes `\eqref{seed}` at `p_* = p'`.
-/

namespace FkSlab

open scoped Classical
open FinGraph MeasureTheory

/-! ### 0. Elementary `fkExpect` and `Box` helpers -/

lemma mem_Box_abs_iff {d r : ℕ} {x : Site d} :
    x ∈ Box d r ↔ ∀ j : Fin d, |x j| ≤ (r : ℤ) := by
  rw [mem_Box_iff]
  exact forall_congr' fun j => (abs_le).symm

lemma fkExpect_nonneg' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    {f : Config E → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ G.fkExpect ξ p q f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (G.fkProb_nonneg ξ hp0 hp1 hq0 ω) (hf ω)

lemma fkExpect_mono_fn' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q)
    {f g : Config E → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    G.fkExpect ξ p q f ≤ G.fkExpect ξ p q g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (G.fkProb_nonneg ξ hp0 hp1 hq0 ω)

lemma fkExpect_const' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (c : ℝ) :
    G.fkExpect ξ p q (fun _ => c) = c := by
  unfold fkExpect; rw [← Finset.sum_mul, G.sum_fkProb_eq_one ξ hp0 hp1 hq0, one_mul]

lemma fkExpect_sub' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) (p q : ℝ) (f g : Config E → ℝ) :
    G.fkExpect ξ p q (fun ω => f ω - g ω) = G.fkExpect ξ p q f - G.fkExpect ξ p q g := by
  unfold fkExpect
  exact (Finset.sum_congr rfl fun ω _ => mul_sub (G.fkProb ξ p q ω) (f ω) (g ω)).trans
    (Finset.sum_sub_distrib _ _)

lemma fkEventProb_eq_fkExpect' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) (p q : ℝ) (A : Config E → Prop) :
    G.fkEventProb ξ p q A = G.fkExpect ξ p q (fun ω => if A ω then (1 : ℝ) else 0) := by
  unfold fkEventProb fkExpect
  refine Finset.sum_congr rfl fun ω _ => by by_cases h : A ω <;> simp [h]

lemma fkEventProb_mono_p' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) {p₁ p₂ q : ℝ}
    (hp0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp1 : p₂ ≤ 1) (hq : 1 ≤ q)
    {A : Config E → Prop}
    (hA_inc : ∀ ω₁ ω₂ : Config E, (∀ e, ω₁ e = true → ω₂ e = true) → A ω₁ → A ω₂) :
    G.fkEventProb ξ p₁ q A ≤ G.fkEventProb ξ p₂ q A := by
  rw [fkEventProb_eq_fkExpect', fkEventProb_eq_fkExpect']
  exact G.fk_mono le_rfl hp0 h12 hp1 hq fun ω₁ ω₂ hle => by
    by_cases h1 : A ω₁
    · rw [ite_eq_left h1, ite_eq_left (hA_inc ω₁ ω₂ hle h1)]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num

/-! ### 1. Good-parameter partition of `[p_a, p_b]` -/

/-- Partition of `[p_a, p_b]` into `K` consecutive subintervals `[α r, α (r + 1)]`,
each containing Lebesgue measure `μ_piece` of a measurable set `𝒢 ⊆ [p_a, p_b]`. -/
lemma exists_good_partition_of_bad_measure {p_a p_b μ_piece : ℝ} (hpab : p_a ≤ p_b)
    (hμ_pos : 0 < μ_piece) {𝒢 : Set ℝ} (h𝒢_meas : MeasurableSet 𝒢)
    (K : ℕ) (hK_le : (K : ℝ) * μ_piece ≤ (volume (𝒢 ∩ Set.Icc p_a p_b)).toReal) :
    ∃ α : ℕ → ℝ,
      α 0 = p_a ∧
      (∀ r, r ≤ K → α r ∈ Set.Icc p_a p_b) ∧
      (∀ r, r < K → α r ≤ α (r + 1)) ∧
      (∀ r, r < K → ENNReal.ofReal μ_piece ≤ volume (𝒢 ∩ Set.Icc (α r) (α (r + 1)))) := by
  let φ (t : ℝ) : ℝ := (volume (𝒢 ∩ Set.Icc p_a t)).toReal
  have hfin : ∀ t : ℝ, t ∈ Set.Icc p_a p_b → volume (𝒢 ∩ Set.Icc p_a t) ≠ ⊤ := fun t ht =>
    ne_top_of_le_ne_top (by simp [Real.volume_Icc])
      (measure_mono Set.inter_subset_right)
  have hφ_mono : MonotoneOn φ (Set.Icc p_a p_b) := fun s hs t ht hst =>
    ENNReal.toReal_mono (hfin t ht) (measure_mono (Set.inter_subset_inter_right 𝒢 (Set.Icc_subset_Icc_right hst)))
  have hφ_lip : ∀ s ∈ Set.Icc p_a p_b, ∀ t ∈ Set.Icc p_a p_b, s ≤ t → φ t - φ s ≤ t - s := by
    intro s hs t ht hst
    have hsplit : 𝒢 ∩ Set.Icc p_a t ⊆ (𝒢 ∩ Set.Icc p_a s) ∪ Set.Ioc s t := by
      intro x ⟨hxG, hxa, hxt⟩
      by_cases hxs : x ≤ s
      · exact Or.inl ⟨hxG, hxa, hxs⟩
      · exact Or.inr ⟨lt_of_not_ge hxs, hxt⟩
    have hvol : volume (𝒢 ∩ Set.Icc p_a t) ≤ volume (𝒢 ∩ Set.Icc p_a s) + ENNReal.ofReal (t - s) := by
      calc volume (𝒢 ∩ Set.Icc p_a t)
          ≤ volume ((𝒢 ∩ Set.Icc p_a s) ∪ Set.Ioc s t) := measure_mono hsplit
        _ ≤ volume (𝒢 ∩ Set.Icc p_a s) + volume (Set.Ioc s t) := measure_union_le _ _
        _ = volume (𝒢 ∩ Set.Icc p_a s) + ENNReal.ofReal (t - s) := by rw [Real.volume_Ioc]
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin s hs, ENNReal.ofReal_ne_top⟩) hvol
    rw [ENNReal.toReal_add (hfin s hs) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] at hle
    linarith
  have hφ_cont : ContinuousOn φ (Set.Icc p_a p_b) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε, hε, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with hle | hle
    · have h1 := hφ_mono hx hy hle
      have h2 := hφ_lip x hx y hy hle
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
      linarith
    · have h1 := hφ_mono hy hx hle
      have h2 := hφ_lip y hy x hx hle
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
      linarith
  have hφ_a : φ p_a = 0 := by
    simp only [φ, Set.Icc_self]
    rw [measure_mono_null Set.inter_subset_right Real.volume_singleton, ENNReal.toReal_zero]
  have hφ_b : (K : ℝ) * μ_piece ≤ φ p_b := hK_le
  -- Construct `α r` inductively via IVT on `[α r, p_b]`.
  let α : ℕ → ℝ := fun r =>
    if r = 0 then p_a
    else if r ≤ K then sInf {t : ℝ | t ∈ Set.Icc p_a p_b ∧ (r : ℝ) * μ_piece ≤ φ t}
    else p_b
  refine ⟨α, by simp [α], ?_, ?_, ?_⟩
  · intro r hr
    dsimp only [α]
    by_cases h0 : r = 0
    · simp [h0, hpab]
    · simp only [h0, ↓reduceIte, hr]
      have hne : {t : ℝ | t ∈ Set.Icc p_a p_b ∧ (r : ℝ) * μ_piece ≤ φ t}.Nonempty :=
        ⟨p_b, ⟨hpab, le_rfl⟩, (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hμ_pos.le).trans hφ_b⟩
      have hbdd : BddBelow {t : ℝ | t ∈ Set.Icc p_a p_b ∧ (r : ℝ) * μ_piece ≤ φ t} :=
        ⟨p_a, fun _ ht => ht.1.1⟩
      exact ⟨le_csInf hne (fun _ ht => ht.1.1), csInf_le hbdd ⟨⟨hpab, le_rfl⟩,
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hμ_pos.le).trans hφ_b⟩⟩
  · intro r hr
    dsimp only [α]
    by_cases h0 : r = 0
    · subst h0
      simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show 1 ≤ K by omega]
      have hne : {t : ℝ | t ∈ Set.Icc p_a p_b ∧ ((1 : ℕ) : ℝ) * μ_piece ≤ φ t}.Nonempty :=
        ⟨p_b, ⟨hpab, le_rfl⟩, (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hμ_pos.le).trans hφ_b⟩
      exact le_csInf hne (fun _ ht => ht.1.1)
    · have hrK : r ≤ K := hr.le
      have hr1K : r + 1 ≤ K := hr
      simp only [h0, ↓reduceIte, hrK, show r + 1 ≠ 0 by omega, hr1K]
      have hne1 : {t : ℝ | t ∈ Set.Icc p_a p_b ∧ ((r + 1 : ℕ) : ℝ) * μ_piece ≤ φ t}.Nonempty :=
        ⟨p_b, ⟨hpab, le_rfl⟩, (mul_le_mul_of_nonneg_right (by exact_mod_cast hr1K) hμ_pos.le).trans hφ_b⟩
      have hbdd0 : BddBelow {t : ℝ | t ∈ Set.Icc p_a p_b ∧ (r : ℝ) * μ_piece ≤ φ t} :=
        ⟨p_a, fun _ ht => ht.1.1⟩
      refine csInf_le_csInf hbdd0 hne1 fun t ht => ⟨ht.1, ?_⟩
      have hmono_r : (r : ℝ) * μ_piece ≤ ((r + 1 : ℕ) : ℝ) * μ_piece := by
        push_cast; nlinarith
      exact hmono_r.trans ht.2
  · intro r hr
    have hval : ∀ k : ℕ, k ≤ K → φ (α k) = (k : ℝ) * μ_piece := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp [α, hφ_a]
      · have hα_eq : α k = sInf {t : ℝ | t ∈ Set.Icc p_a p_b ∧ (k : ℝ) * μ_piece ≤ φ t} := by
          simp [α, hk0, hk]
        let S : Set ℝ := {t : ℝ | t ∈ Set.Icc p_a p_b ∧ (k : ℝ) * μ_piece ≤ φ t}
        have hS_ne : S.Nonempty :=
          ⟨p_b, ⟨hpab, le_rfl⟩, (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hμ_pos.le).trans hφ_b⟩
        have hS_closed : IsClosed S := by
          have : S = {t ∈ Set.Icc p_a p_b | φ t ∈ Set.Ici ((k : ℝ) * μ_piece)} := rfl
          rw [this]
          exact hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        have hα_mem : α k ∈ S := by
          rw [hα_eq]; exact hS_closed.csInf_mem hS_ne ⟨p_a, fun _ ht => ht.1.1⟩
        apply le_antisymm _ hα_mem.2
        by_contra hgt; push Not at hgt
        have hα_gt_a : p_a < α k := by
          by_contra hle; push Not at hle
          have heq : α k = p_a := le_antisymm hle hα_mem.1.1
          rw [heq, hφ_a] at hgt
          have : 0 < (k : ℝ) * μ_piece := by positivity
          linarith
        have hε_pos : 0 < φ (α k) - (k : ℝ) * μ_piece := sub_pos.mpr hgt
        let t₀ : ℝ := max p_a (α k - (φ (α k) - (k : ℝ) * μ_piece) / 2)
        have ht₀_lt : t₀ < α k := max_lt hα_gt_a (by linarith)
        have ht₀_mem : t₀ ∈ Set.Icc p_a p_b := ⟨le_max_left _ _, ht₀_lt.le.trans hα_mem.1.2⟩
        have hlip := hφ_lip t₀ ht₀_mem (α k) hα_mem.1 ht₀_lt.le
        have hgap : α k - t₀ ≤ (φ (α k) - (k : ℝ) * μ_piece) / 2 := by
          have : α k - (φ (α k) - (k : ℝ) * μ_piece) / 2 ≤ t₀ := le_max_right _ _
          linarith
        have ht₀_in_S : t₀ ∈ S := ⟨ht₀_mem, by linarith⟩
        have hle_inf : α k ≤ t₀ := by rw [hα_eq]; exact csInf_le ⟨p_a, fun _ ht => ht.1.1⟩ ht₀_in_S
        linarith
    have hαr_mem : α r ∈ Set.Icc p_a p_b := by
      by_cases h0 : r = 0
      · subst h0; simp [α, hpab]
      · simp only [α, h0, ↓reduceIte, hr.le]
        have hne : {t : ℝ | t ∈ Set.Icc p_a p_b ∧ (r : ℝ) * μ_piece ≤ φ t}.Nonempty :=
          ⟨p_b, ⟨hpab, le_rfl⟩, (mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hμ_pos.le).trans hφ_b⟩
        exact ⟨le_csInf hne (fun _ ht => ht.1.1), csInf_le ⟨p_a, fun _ ht => ht.1.1⟩
          ⟨⟨hpab, le_rfl⟩, (mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hμ_pos.le).trans hφ_b⟩⟩
    have hαr1_mem : α (r + 1) ∈ Set.Icc p_a p_b := by
      simp only [α, show r + 1 ≠ 0 by omega, ↓reduceIte, show r + 1 ≤ K by omega]
      have hne : {t : ℝ | t ∈ Set.Icc p_a p_b ∧ ((r + 1 : ℕ) : ℝ) * μ_piece ≤ φ t}.Nonempty :=
        ⟨p_b, ⟨hpab, le_rfl⟩, (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hμ_pos.le).trans hφ_b⟩
      exact ⟨le_csInf hne (fun _ ht => ht.1.1), csInf_le ⟨p_a, fun _ ht => ht.1.1⟩
        ⟨⟨hpab, le_rfl⟩, (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hμ_pos.le).trans hφ_b⟩⟩
    have hsub_u : 𝒢 ∩ Set.Icc p_a (α (r + 1)) ⊆
        (𝒢 ∩ Set.Icc p_a (α r)) ∪ (𝒢 ∩ Set.Icc (α r) (α (r + 1))) := by
      intro x ⟨hxG, hxa, hxb⟩
      by_cases hxr : x ≤ α r
      · exact Or.inl ⟨hxG, hxa, hxr⟩
      · exact Or.inr ⟨hxG, (lt_of_not_ge hxr).le, hxb⟩
    have hvol_le : volume (𝒢 ∩ Set.Icc p_a (α (r + 1))) ≤
        volume (𝒢 ∩ Set.Icc p_a (α r)) + volume (𝒢 ∩ Set.Icc (α r) (α (r + 1))) :=
      (measure_mono hsub_u).trans (measure_union_le _ _)
    have hne_top_seg : volume (𝒢 ∩ Set.Icc (α r) (α (r + 1))) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono Set.inter_subset_right)
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin (α r) hαr_mem, hne_top_seg⟩) hvol_le
    rw [ENNReal.toReal_add (hfin (α r) hαr_mem) hne_top_seg] at htoReal
    have hdiff : μ_piece ≤ (volume (𝒢 ∩ Set.Icc (α r) (α (r + 1)))).toReal := by
      have hv0 := hval r hr.le
      have hv1 := hval (r + 1) hr
      dsimp only [φ] at hv0 hv1
      have : ((r + 1 : ℕ) : ℝ) * μ_piece = (r : ℝ) * μ_piece + μ_piece := by push_cast; ring
      linarith
    exact (ENNReal.ofReal_le_iff_le_toReal hne_top_seg).mpr hdiff

/-! ### 2. Law of total covariance upper bound under exterior conditioning -/

/-- **Upper bound on edge covariance by conditioning outside `E₀`**:
for an increasing event `A` and an edge `e ∈ E₀`,
  `Cov(1_A, ω_e) ≤ Δ_edge + P(A_fill ∧ ¬A)`,
where `A_fill(η)` asserts `A` holds when all edges of `E₀` are opened and outside edges are `η`,
and `Δ_edge` upper bounds the oscillation of the conditional edge mean `E[ω_e | η]`. -/
theorem fk_cov_le_osc_add_fill {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E) (e : E) (he : e ∈ E₀)
    {p q Δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (A : Config E → Prop) (hA_inc : ∀ ω₁ ω₂ : Config E, (∀ e', ω₁ e' = true → ω₂ e' = true) → A ω₁ → A ω₂)
    (hosc : ∀ η₁ η₂ : Config E,
      (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η₁) p q
        (fun ω₀ => if ω₀ ⟨e, he⟩ = true then (1 : ℝ) else 0) -
      (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η₂) p q
        (fun ω₀ => if ω₀ ⟨e, he⟩ = true then (1 : ℝ) else 0) ≤ Δ) :
    G.fkCov ξ p q (fun ω => if A ω then 1 else 0) (fun ω => if ω e = true then 1 else 0) ≤
      Δ + G.fkEventProb ξ p q (fun ω => A (spliceCfg E₀ (fun _ => true) ω) ∧ ¬ A ω) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let f : Config E → ℝ := fun ω => if A ω then 1 else 0
  let g : Config E → ℝ := fun ω => if ω e = true then 1 else 0
  let mf (η : Config E) : ℝ :=
    (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => f (spliceCfg E₀ ω₀ η))
  let mg (η : Config E) : ℝ :=
    (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => g (spliceCfg E₀ ω₀ η))
  have hmg_eq : ∀ η : Config E,
      mg η = (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
        (fun ω₀ => if ω₀ ⟨e, he⟩ = true then (1 : ℝ) else 0) := fun η => by
    unfold mg fkExpect; refine Finset.sum_congr rfl fun ω₀ _ => ?_
    simp [g, spliceCfg, he]
  have hmg_bounds : ∀ η : Config E, 0 ≤ mg η ∧ mg η ≤ 1 := fun η => by
    rw [hmg_eq]
    constructor
    · exact fkExpect_nonneg' (subEdgeGraph G E₀) (extPartition G ξ E₀ η) hp0.le hp1.le hq0 (fun _ => by split_ifs <;> norm_num)
    · have := fkExpect_mono_fn' (subEdgeGraph G E₀) (extPartition G ξ E₀ η) hp0.le hp1.le hq0
        (f := fun ω₀ => if ω₀ ⟨e, he⟩ = true then (1 : ℝ) else 0) (g := fun _ => 1)
        (fun _ => by split_ifs <;> norm_num)
      rwa [fkExpect_const' (subEdgeGraph G E₀) (extPartition G ξ E₀ η) hp0.le hp1.le hq0 1] at this
  have hmf_bounds : ∀ η : Config E, 0 ≤ mf η ∧ mf η ≤ 1 := fun η => by
    constructor
    · exact fkExpect_nonneg' (subEdgeGraph G E₀) (extPartition G ξ E₀ η) hp0.le hp1.le hq0 (fun _ => by dsimp only [f]; split_ifs <;> norm_num)
    · have := fkExpect_mono_fn' (subEdgeGraph G E₀) (extPartition G ξ E₀ η) hp0.le hp1.le hq0
        (f := fun ω₀ => f (spliceCfg E₀ ω₀ η)) (g := fun _ => 1)
        (fun _ => by dsimp only [f]; split_ifs <;> norm_num)
      rwa [fkExpect_const' (subEdgeGraph G E₀) (extPartition G ξ E₀ η) hp0.le hp1.le hq0 1] at this
  -- Tower law decomposition: `Cov(f, g) = E[Cov(f, g | η)] + Cov(mf, mg)`.
  have htower_fg := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 (fun ω => f ω * g ω)
  have htower_f := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 f
  have htower_g := fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0 g
  have hsplit : G.fkCov ξ p q f g =
      G.fkExpect ξ p q (fun η =>
        (subEdgeGraph G E₀).fkCov (extPartition G ξ E₀ η) p q
          (fun ω₀ => f (spliceCfg E₀ ω₀ η)) (fun ω₀ => g (spliceCfg E₀ ω₀ η))) +
      G.fkCov ξ p q mf mg := by
    have h1 : G.fkExpect ξ p q (fun η =>
        (subEdgeGraph G E₀).fkCov (extPartition G ξ E₀ η) p q
          (fun ω₀ => f (spliceCfg E₀ ω₀ η)) (fun ω₀ => g (spliceCfg E₀ ω₀ η))) =
        G.fkExpect ξ p q (fun ω => f ω * g ω) - G.fkExpect ξ p q (fun η => mf η * mg η) := by
      unfold fkCov mf mg
      rw [fkExpect_sub' G ξ p q, htower_fg]
    unfold fkCov at h1 ⊢
    rw [h1, htower_f, htower_g]; ring
  -- Term 1: bound conditional covariance by `P(A_fill ∧ ¬A | η)`.
  have hterm1 : G.fkExpect ξ p q (fun η =>
      (subEdgeGraph G E₀).fkCov (extPartition G ξ E₀ η) p q
        (fun ω₀ => f (spliceCfg E₀ ω₀ η)) (fun ω₀ => g (spliceCfg E₀ ω₀ η))) ≤
      G.fkEventProb ξ p q (fun ω => A (spliceCfg E₀ (fun _ => true) ω) ∧ ¬ A ω) := by
    have hpt : ∀ η : Config E,
        (subEdgeGraph G E₀).fkCov (extPartition G ξ E₀ η) p q
          (fun ω₀ => f (spliceCfg E₀ ω₀ η)) (fun ω₀ => g (spliceCfg E₀ ω₀ η)) ≤
        (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
          (fun ω₀ => if A (spliceCfg E₀ (fun _ => true) (spliceCfg E₀ ω₀ η)) ∧ ¬ A (spliceCfg E₀ ω₀ η) then 1 else 0) := by
      intro η
      let c_fill : ℝ := if A (spliceCfg E₀ (fun _ => true) η) then 1 else 0
      have hsplice_fill : ∀ ω₀ : Config E₀,
          spliceCfg E₀ (fun _ => true) (spliceCfg E₀ ω₀ η) = spliceCfg E₀ (fun _ => true) η := by
        intro ω₀; funext e'; dsimp only [spliceCfg]
        by_cases h' : e' ∈ E₀ <;> simp [h']
      have hdiff_eq : (subEdgeGraph G E₀).fkCov (extPartition G ξ E₀ η) p q
            (fun ω₀ => f (spliceCfg E₀ ω₀ η)) (fun ω₀ => g (spliceCfg E₀ ω₀ η)) =
          (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
            (fun ω₀ => (c_fill - f (spliceCfg E₀ ω₀ η)) * (mg η - g (spliceCfg E₀ ω₀ η))) := by
        unfold fkCov mg
        have hlin1 : (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
            (fun ω₀ => (c_fill - f (spliceCfg E₀ ω₀ η)) *
              ((subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q (fun ω₁ => g (spliceCfg E₀ ω₁ η)) -
                g (spliceCfg E₀ ω₀ η))) =
            c_fill * (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
              (fun ω₀ => (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q (fun ω₁ => g (spliceCfg E₀ ω₁ η)) -
                g (spliceCfg E₀ ω₀ η)) -
            (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q (fun ω₁ => g (spliceCfg E₀ ω₁ η)) *
              (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q (fun ω₀ => f (spliceCfg E₀ ω₀ η)) +
            (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
              (fun ω₀ => f (spliceCfg E₀ ω₀ η) * g (spliceCfg E₀ ω₀ η)) := by
          unfold fkExpect
          set mg0 := ∑ ω, (subEdgeGraph G E₀).fkProb (extPartition G ξ E₀ η) p q ω * g (spliceCfg E₀ ω η)
          calc ∑ ω₀ : Config E₀, (subEdgeGraph G E₀).fkProb (extPartition G ξ E₀ η) p q ω₀ *
                ((c_fill - f (spliceCfg E₀ ω₀ η)) * (mg0 - g (spliceCfg E₀ ω₀ η)))
              = ∑ ω₀ : Config E₀,
                  (c_fill * ((subEdgeGraph G E₀).fkProb (extPartition G ξ E₀ η) p q ω₀ * (mg0 - g (spliceCfg E₀ ω₀ η))) -
                  mg0 * ((subEdgeGraph G E₀).fkProb (extPartition G ξ E₀ η) p q ω₀ * f (spliceCfg E₀ ω₀ η)) +
                  (subEdgeGraph G E₀).fkProb (extPartition G ξ E₀ η) p q ω₀ * (f (spliceCfg E₀ ω₀ η) * g (spliceCfg E₀ ω₀ η))) :=
                Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hlin1]
        have hzero : (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q
            (fun ω₀ => (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η) p q (fun ω₁ => g (spliceCfg E₀ ω₁ η)) -
              g (spliceCfg E₀ ω₀ η)) = 0 := by
          rw [fkExpect_sub' (subEdgeGraph G E₀) _ p q,
            fkExpect_const' (subEdgeGraph G E₀) _ hp0.le hp1.le hq0]; ring
        rw [hzero]; ring
      rw [hdiff_eq]
      refine fkExpect_mono_fn' (subEdgeGraph G E₀) _ hp0.le hp1.le hq0 fun ω₀ => ?_
      rw [hsplice_fill ω₀]
      have hsub_nn : 0 ≤ c_fill - f (spliceCfg E₀ ω₀ η) := by
        dsimp only [c_fill, f]
        by_cases h1 : A (spliceCfg E₀ ω₀ η)
        · have h2 : A (spliceCfg E₀ (fun _ => true) η) := hA_inc _ _ (fun e' he' => by
            dsimp only [spliceCfg] at he' ⊢
            by_cases hm : e' ∈ E₀ <;> simp [hm] at he' ⊢; exact he') h1
          simp [h1, h2]
        · rw [if_neg h1]; split_ifs <;> norm_num
      have hg_sub_le : mg η - g (spliceCfg E₀ ω₀ η) ≤ 1 := by
        have hg0 : 0 ≤ g (spliceCfg E₀ ω₀ η) := by dsimp only [g]; split_ifs <;> norm_num
        linarith [(hmg_bounds η).2]
      calc (c_fill - f (spliceCfg E₀ ω₀ η)) * (mg η - g (spliceCfg E₀ ω₀ η))
          ≤ (c_fill - f (spliceCfg E₀ ω₀ η)) * 1 := mul_le_mul_of_nonneg_left hg_sub_le hsub_nn
        _ = if A (spliceCfg E₀ (fun _ => true) η) ∧ ¬ A (spliceCfg E₀ ω₀ η) then 1 else 0 := by
            rw [mul_one]; dsimp only [c_fill, f]
            by_cases h1 : A (spliceCfg E₀ (fun _ => true) η) <;> by_cases h2 : A (spliceCfg E₀ ω₀ η)
            · simp [h1, h2]
            · simp [h1, h2]
            · exfalso; exact h1 (hA_inc _ _ (fun e' he' => by
                dsimp only [spliceCfg] at he' ⊢
                by_cases hm : e' ∈ E₀ <;> simp [hm] at he' ⊢; exact he') h2)
            · simp [h1, h2]
    have havg := fkExpect_mono_fn' G ξ hp0.le hp1.le hq0 hpt
    have htow := (fkExpect_tower_exterior G ξ E₀ hp0 hp1 hq0
      (fun ω => if A (spliceCfg E₀ (fun _ => true) ω) ∧ ¬ A ω then (1 : ℝ) else 0)).symm
    have hcast : G.fkExpect ξ p q (fun ω => if A (spliceCfg E₀ (fun _ => true) ω) ∧ ¬ A ω then (1 : ℝ) else 0) =
        G.fkEventProb ξ p q (fun ω => A (spliceCfg E₀ (fun _ => true) ω) ∧ ¬ A ω) := by
      unfold fkExpect fkEventProb
      refine Finset.sum_congr rfl fun ω _ => by
        by_cases h : A (spliceCfg E₀ (fun _ => true) ω) ∧ ¬ A ω <;> simp [h]
    exact havg.trans_eq (htow.trans hcast)
  -- Term 2: `Cov(mf, mg) ≤ Δ` since `mf ∈ [0, 1]` and `osc(mg) ≤ Δ`.
  have hterm2 : G.fkCov ξ p q mf mg ≤ Δ := by
    have hosc_mean : ∀ η : Config E, |mg η - G.fkExpect ξ p q mg| ≤ Δ := fun η => by
      have h1 : mg η - G.fkExpect ξ p q mg ≤ Δ := by
        have heq_s : mg η - G.fkExpect ξ p q mg = G.fkExpect ξ p q (fun η' => mg η - mg η') := by
          rw [fkExpect_sub' G ξ p q, fkExpect_const' G ξ hp0.le hp1.le hq0]
        rw [heq_s]
        calc G.fkExpect ξ p q (fun η' => mg η - mg η')
            ≤ G.fkExpect ξ p q (fun _ => Δ) := fkExpect_mono_fn' G _ hp0.le hp1.le hq0 fun η' => by
              rw [hmg_eq η, hmg_eq η']; exact hosc η η'
          _ = Δ := fkExpect_const' G _ hp0.le hp1.le hq0 Δ
      have h2 : G.fkExpect ξ p q mg - mg η ≤ Δ := by
        have heq_s : G.fkExpect ξ p q mg - mg η = G.fkExpect ξ p q (fun η' => mg η' - mg η) := by
          rw [fkExpect_sub' G ξ p q, fkExpect_const' G ξ hp0.le hp1.le hq0]
        rw [heq_s]
        calc G.fkExpect ξ p q (fun η' => mg η' - mg η)
            ≤ G.fkExpect ξ p q (fun _ => Δ) := fkExpect_mono_fn' G _ hp0.le hp1.le hq0 fun η' => by
              rw [hmg_eq η', hmg_eq η]; exact hosc η' η
          _ = Δ := fkExpect_const' G _ hp0.le hp1.le hq0 Δ
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hcov_id : G.fkCov ξ p q mf mg =
        G.fkExpect ξ p q (fun η => mf η * (mg η - G.fkExpect ξ p q mg)) := by
      unfold fkCov fkExpect
      set Emg := ∑ η : Config E, G.fkProb ξ p q η * mg η
      simp_rw [show ∀ η : Config E, G.fkProb ξ p q η * (mf η * (mg η - Emg)) =
        G.fkProb ξ p q η * (mf η * mg η) - Emg * (G.fkProb ξ p q η * mf η) from fun _ => by ring]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [hcov_id]
    calc G.fkExpect ξ p q (fun η => mf η * (mg η - G.fkExpect ξ p q mg))
        ≤ G.fkExpect ξ p q (fun _ => Δ) := fkExpect_mono_fn' G _ hp0.le hp1.le hq0 fun η => by
          have h1 : mf η * (mg η - G.fkExpect ξ p q mg) ≤ mf η * Δ :=
            mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (hosc_mean η)) (hmf_bounds η).1
          have hΔ_nn : 0 ≤ Δ := by
            have := hosc η η; simp only [sub_self] at this; exact this
          exact h1.trans (by nlinarith [(hmf_bounds η).2])
      _ = Δ := fkExpect_const' G _ hp0.le hp1.le hq0 Δ
  linarith

/-- On a region `Λ` containing `z + B_J` (`J ≥ 1`), the oscillation of the conditional edge
mean of `e = (z, i)` given all edges outside `z + B_J` is at most `disc hd J p q`. -/
lemma fk_cond_edge_osc_le_disc {d J : ℕ} (hd : 0 < d) (hJ : 1 ≤ J)
    {Λ : Finset (Site d)} {z : Site d} (i : Fin d)
    (hsub : translateRegion z (Box d J) ⊆ Λ)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (η₁ η₂ : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) :
    let e_lat : LatticeEdge d := (z, i)
    let he_BJ : e_lat ∈ inducedEdges (translateRegion z (Box d J)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_translateRegion_iff.mpr (by change z - z ∈ Box d J; rw [sub_self]; exact zero_mem_Box d J),
         Finset.mem_univ _⟩,
        mem_translateRegion_iff.mpr (mem_Box_abs_iff.mpr fun j => by
          have : stepPos z i - z = Function.update (0 : Site d) i 1 := by
            funext k; dsimp only [stepPos]
            by_cases hk : k = i <;> simp [hk]
          change |(stepPos z i - z) j| ≤ (J : ℤ)
          rw [this]; by_cases hj : j = i <;> simp [hj]; omega)⟩
    let he_Λ : e_lat ∈ inducedEdges Λ := by
      rcases Finset.mem_filter.mp he_BJ with ⟨hp', hd'⟩
      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩
    let E₀ : Finset {e : LatticeEdge d // e ∈ inducedEdges Λ} :=
      (inducedEdges (translateRegion z (Box d J))).attach.image fun e' =>
        ⟨e'.1, by
          rcases Finset.mem_filter.mp e'.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩⟩
    let he_E₀ : ⟨e_lat, he_Λ⟩ ∈ E₀ :=
      Finset.mem_image.mpr ⟨⟨e_lat, he_BJ⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    (subEdgeGraph (regionGraph Λ) E₀).fkExpect (extPartition (regionGraph Λ) freePartition E₀ η₁) p q
      (fun ω₀ => if ω₀ ⟨⟨e_lat, he_Λ⟩, he_E₀⟩ = true then (1 : ℝ) else 0) -
    (subEdgeGraph (regionGraph Λ) E₀).fkExpect (extPartition (regionGraph Λ) freePartition E₀ η₂) p q
      (fun ω₀ => if ω₀ ⟨⟨e_lat, he_Λ⟩, he_E₀⟩ = true then (1 : ℝ) else 0) ≤
    disc hd J p q := by
  intro e_lat he_BJ he_Λ E₀ he_E₀
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  let BJ := translateRegion z (Box d J)
  let f_e : Config {e : LatticeEdge d // e ∈ inducedEdges BJ} → ℝ :=
    fun ω => if ω ⟨e_lat, he_BJ⟩ = true then 1 else 0
  let he0_mem : ((0 : Site d), i) ∈ inducedEdges (Box d J) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨zero_mem_Box d J, Finset.mem_univ _⟩,
      mem_Box_iff.mpr fun j => by
        dsimp only [stepPos]; by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]⟩
  let f_e0 : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d J)} → ℝ :=
    fun ω => if ω ⟨(0, i), he0_mem⟩ = true then 1 else 0
  have hmk_sub_eq : ∀ η : Config {e : LatticeEdge d // e ∈ inducedEdges Λ},
      let ξ_BJ : Setoid {x : Site d // x ∈ BJ} :=
        Setoid.comap (fun v : {x : Site d // x ∈ BJ} => (⟨v.1, hsub v.2⟩ : {x : Site d // x ∈ Λ}))
          (extPartition (regionGraph Λ) freePartition E₀ η)
      (subEdgeGraph (regionGraph Λ) E₀).fkExpect (extPartition (regionGraph Λ) freePartition E₀ η) p q
        (fun ω₀ => if ω₀ ⟨⟨e_lat, he_Λ⟩, he_E₀⟩ = true then (1 : ℝ) else 0) =
      (regionGraph BJ).fkExpect ξ_BJ p q f_e := by
    intro η ξ_BJ
    let eMap : {e : {e : LatticeEdge d // e ∈ inducedEdges Λ} // e ∈ E₀} ≃
        {e : LatticeEdge d // e ∈ inducedEdges BJ} :=
      { toFun := fun e => ⟨e.1.1, by
          obtain ⟨e', _, heq⟩ := Finset.mem_image.mp e.2
          have : e'.1 = e.1.1 := congrArg Subtype.val heq
          exact this ▸ e'.2⟩
        invFun := fun e => ⟨⟨e.1, by
          rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩⟩,
          Finset.mem_image.mpr ⟨e, Finset.mem_attach _ _, rfl⟩⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    have h := subEdgeGraph_ext_fkExpect_eq (regionGraph Λ) freePartition (regionGraph BJ) E₀
      (fun v => ⟨v.1, hsub v.2⟩)
      (fun u v h => Subtype.ext (congrArg (fun x : {w : Site d // w ∈ Λ} => x.1) h))
      eMap (fun _ => Or.inl ⟨rfl, rfl⟩) η (p := p) hq0 f_e
    refine Eq.trans ?_ h
    congr 1
  have hξ_bot : ∀ η : Config {e : LatticeEdge d // e ∈ inducedEdges Λ},
      (regionGraph BJ).fkExpect freePartition p q f_e ≤
      (subEdgeGraph (regionGraph Λ) E₀).fkExpect (extPartition (regionGraph Λ) freePartition E₀ η) p q
        (fun ω₀ => if ω₀ ⟨⟨e_lat, he_Λ⟩, he_E₀⟩ = true then (1 : ℝ) else 0) := by
    intro η
    rw [hmk_sub_eq η]
    exact (regionGraph BJ).fk_mono bot_le hp0.le le_rfl hp1.le hq fun ω₁ ω₂ hle => by
      dsimp only [f_e]; by_cases h1 : ω₁ ⟨e_lat, he_BJ⟩ = true
      · rw [if_pos h1, if_pos (hle _ h1)]
      · rw [if_neg h1]; split_ifs <;> norm_num
  have hξ_top : ∀ η : Config {e : LatticeEdge d // e ∈ inducedEdges Λ},
      (subEdgeGraph (regionGraph Λ) E₀).fkExpect (extPartition (regionGraph Λ) freePartition E₀ η) p q
        (fun ω₀ => if ω₀ ⟨⟨e_lat, he_Λ⟩, he_E₀⟩ = true then (1 : ℝ) else 0) ≤
      (regionGraph BJ).fkExpect (wiredPartition BJ) p q f_e := by
    intro η
    rw [hmk_sub_eq η]
    have hle_w : ∀ u v : {x : Site d // x ∈ BJ},
        (extPartition (regionGraph Λ) freePartition E₀ η).r ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩ →
        (wiredPartition BJ).r u v := by
      have hreach_bdy : ∀ a b : {x : Site d // x ∈ Λ},
          (extPartition (regionGraph Λ) freePartition E₀ η).r a b →
          a = b ∨ (a.1 ∈ BJ → a.1 ∈ innerBoundary BJ) ∧ (b.1 ∈ BJ → b.1 ∈ innerBoundary BJ) := by
        intro a b h; induction h with
        | rel a b hab =>
          rcases hab with hfree | ⟨e', he', hend⟩
          · exact Or.inl hfree
          · have he'_not : e' ∉ E₀ := by
              intro hm; simp [hm] at he'
            right
            have hstep : ∀ x y : {x : Site d // x ∈ Λ},
                (regionGraph Λ).src e' = x → (regionGraph Λ).dst e' = y →
                x.1 ∈ BJ → x.1 ∈ innerBoundary BJ := by
              intro x y hx hy hxB
              by_contra hnot
              have hyB : y.1 ∈ BJ := by
                rcases Finset.mem_filter.mp e'.2 with ⟨hp', hd'⟩
                have hs : stepPos e'.1.1 e'.1.2 = y.1 := congrArg Subtype.val hy
                have hs0 : e'.1.1 = x.1 := congrArg Subtype.val hx
                rw [← hs]
                rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hnot
                rw [mem_translateRegion_iff] at hxB ⊢
                refine mem_Box_iff.mpr fun j => ?_
                have hx_lt : ∀ k : Fin d, |x.1 k - z k| < (J : ℤ) := fun k => by
                  have hle : |x.1 k - z k| ≤ (J : ℤ) := mem_Box_abs_iff.mp hxB k
                  by_contra hge; push Not at hge
                  apply hnot
                  refine ⟨hxB, k, ?_⟩
                  rcases abs_eq (Nat.cast_nonneg J) |>.mp (le_antisymm hle hge) with hpos | hneg
                  · left; exact hpos
                  · right; exact hneg
                have hdiff : ∀ k : Fin d, |stepPos e'.1.1 e'.1.2 k - x.1 k| ≤ 1 := fun k => by
                  rw [hs0]; dsimp only [stepPos]
                  by_cases hk : k = e'.1.2 <;> simp [hk]
                have h1 := abs_lt.mp (hx_lt j)
                have h2 := abs_le.mp (hdiff j)
                rw [show (stepPos e'.1.1 e'.1.2 - z) j = stepPos e'.1.1 e'.1.2 j - z j from rfl]
                exact ⟨by omega, by omega⟩
              apply he'_not
              refine Finset.mem_image.mpr ⟨⟨e'.1, ?_⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
              have hs0 : e'.1.1 = x.1 := congrArg Subtype.val hx
              have hs1 : stepPos e'.1.1 e'.1.2 = y.1 := congrArg Subtype.val hy
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs0 ▸ hxB, Finset.mem_univ _⟩, hs1 ▸ hyB⟩
            have hstep_rev : ∀ x y : {x : Site d // x ∈ Λ},
                (regionGraph Λ).src e' = x → (regionGraph Λ).dst e' = y →
                y.1 ∈ BJ → y.1 ∈ innerBoundary BJ := by
              intro x y hx hy hyB
              by_contra hnot
              have hxB : x.1 ∈ BJ := by
                have hs : stepPos e'.1.1 e'.1.2 = y.1 := congrArg Subtype.val hy
                have hs0 : e'.1.1 = x.1 := congrArg Subtype.val hx
                rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff] at hnot
                rw [mem_translateRegion_iff] at hyB ⊢
                refine mem_Box_iff.mpr fun j => ?_
                have hy_lt : ∀ k : Fin d, |y.1 k - z k| < (J : ℤ) := fun k => by
                  have hle : |y.1 k - z k| ≤ (J : ℤ) := mem_Box_abs_iff.mp hyB k
                  by_contra hge; push Not at hge
                  apply hnot
                  refine ⟨hyB, k, ?_⟩
                  rcases abs_eq (Nat.cast_nonneg J) |>.mp (le_antisymm hle hge) with hpos | hneg
                  · left; exact hpos
                  · right; exact hneg
                have hdiff : ∀ k : Fin d, |y.1 k - x.1 k| ≤ 1 := fun k => by
                  rw [← hs, hs0]; dsimp only [stepPos]
                  by_cases hk : k = e'.1.2 <;> simp [hk]
                have h1 := abs_lt.mp (hy_lt j)
                have h2 := abs_le.mp (hdiff j)
                rw [show (x.1 - z) j = x.1 j - z j from rfl]
                exact ⟨by omega, by omega⟩
              apply he'_not
              refine Finset.mem_image.mpr ⟨⟨e'.1, ?_⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
              have hs0 : e'.1.1 = x.1 := congrArg Subtype.val hx
              have hs1 : stepPos e'.1.1 e'.1.2 = y.1 := congrArg Subtype.val hy
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs0 ▸ hxB, Finset.mem_univ _⟩, hs1 ▸ hyB⟩
            rcases hend with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact ⟨hstep a b ha hb, hstep_rev a b ha hb⟩
            · exact ⟨hstep_rev b a ha hb, hstep b a ha hb⟩
        | refl _ => exact Or.inl rfl
        | symm _ _ _ ih =>
          rcases ih with rfl | ⟨h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, h1⟩
        | trans _ _ _ _ _ ih1 ih2 =>
          rcases ih1 with rfl | ⟨h1, hb1⟩
          · exact ih2
          · rcases ih2 with rfl | ⟨_, h2⟩
            · exact Or.inr ⟨h1, hb1⟩
            · exact Or.inr ⟨h1, h2⟩
      intro u v huv
      rcases hreach_bdy _ _ huv with heq | ⟨hu, hv⟩
      · exact Or.inl (Subtype.ext (congrArg (fun x : {w : Site d // w ∈ Λ} => x.1) heq))
      · exact Or.inr ⟨hu u.2, hv v.2⟩
    exact (regionGraph BJ).fk_mono hle_w hp0.le le_rfl hp1.le hq fun ω₁ ω₂ hle => by
      dsimp only [f_e]; by_cases h1 : ω₁ ⟨e_lat, he_BJ⟩ = true
      · rw [if_pos h1, if_pos (hle _ h1)]
      · rw [if_neg h1]; split_ifs <;> norm_num
  have hsub_le := sub_le_sub (hξ_top η₁) (hξ_bot η₂)
  refine hsub_le.trans ?_
  have htr_box : translateRegion (-z) BJ = Box d J := by
    ext w; rw [mem_translateRegion_iff, mem_translateRegion_iff]
    have : w - -z - z = w := by funext k; simp
    rw [this]
  have hcd : (regionGraph BJ).fkExpect (wiredPartition BJ) p q f_e -
      (regionGraph BJ).fkExpect freePartition p q f_e = centralDisc hd J p q i := by
    unfold centralDisc; simp only [hJ, ↓reduceDIte]
    have h_eq : ∀ wired : Bool,
        (regionGraph BJ).fkExpect (if wired then wiredPartition BJ else freePartition) p q f_e =
        (regionGraph (Box d J)).fkExpect (if wired then wiredPartition (Box d J) else freePartition) p q f_e0 := by
      intro wired
      let iso0 := regionTranslateIso (-z) BJ wired
      have hv_iff : ∀ w : Site d, w ∈ translateRegion (-z) BJ ↔ w ∈ Box d J := fun w => by rw [htr_box]
      have he_iff : ∀ e : LatticeEdge d, e ∈ inducedEdges (translateRegion (-z) BJ) ↔ e ∈ inducedEdges (Box d J) :=
        fun e => by rw [htr_box]
      let iso : FinGraphIso (regionGraph BJ) (regionGraph (Box d J))
          (if wired then wiredPartition BJ else freePartition)
          (if wired then wiredPartition (Box d J) else freePartition) :=
        { vertEquiv :=
            { toFun := fun v => ⟨(iso0.vertEquiv v).1, (hv_iff _).mp (iso0.vertEquiv v).2⟩
              invFun := fun v => iso0.vertEquiv.symm ⟨v.1, (hv_iff _).mpr v.2⟩
              left_inv := fun v => iso0.vertEquiv.symm_apply_apply v
              right_inv := fun v => Subtype.ext (congrArg (fun x : {w : Site d // w ∈ translateRegion (-z) BJ} => x.1)
                (iso0.vertEquiv.apply_symm_apply ⟨v.1, (hv_iff _).mpr v.2⟩)) }
          edgeEquiv :=
            { toFun := fun e => ⟨(iso0.edgeEquiv e).1, (he_iff _).mp (iso0.edgeEquiv e).2⟩
              invFun := fun e => iso0.edgeEquiv.symm ⟨e.1, (he_iff _).mpr e.2⟩
              left_inv := fun e => iso0.edgeEquiv.symm_apply_apply e
              right_inv := fun e => Subtype.ext (congrArg (fun x : {e : LatticeEdge d // e ∈ inducedEdges (translateRegion (-z) BJ)} => x.1)
                (iso0.edgeEquiv.apply_symm_apply ⟨e.1, (he_iff _).mpr e.2⟩)) }
          part_iff := fun u v => by
            cases wired
            · constructor
              · intro h
                have huv : u = v := h
                subst huv; rfl
              · intro h
                have huv : (iso0.vertEquiv u).1 = (iso0.vertEquiv v).1 := congrArg (fun x : {w : Site d // w ∈ Box d J} => x.1) h
                exact iso0.vertEquiv.injective (Subtype.ext huv)
            · have hp := iso0.part_iff u v
              have hbd_eq : innerBoundary (translateRegion (-z) BJ) = innerBoundary (Box d J) :=
                congrArg innerBoundary htr_box
              refine hp.trans ?_
              constructor <;> intro h
              · rcases h with h1 | ⟨h1, h2⟩
                · exact Or.inl (Subtype.ext (congrArg (fun x : {w : Site d // w ∈ translateRegion (-z) BJ} => x.1) h1))
                · exact Or.inr ⟨hbd_eq ▸ h1, hbd_eq ▸ h2⟩
              · rcases h with h1 | ⟨h1, h2⟩
                · exact Or.inl (Subtype.ext (congrArg (fun x : {w : Site d // w ∈ Box d J} => x.1) h1))
                · exact Or.inr ⟨hbd_eq.symm ▸ h1, hbd_eq.symm ▸ h2⟩
          endpoints := fun e => by
            rcases iso0.endpoints e with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨Subtype.ext (congrArg (fun x : {w : Site d // w ∈ translateRegion (-z) BJ} => x.1) h1),
                           Subtype.ext (congrArg (fun x : {w : Site d // w ∈ translateRegion (-z) BJ} => x.1) h2)⟩
            · right; exact ⟨Subtype.ext (congrArg (fun x : {w : Site d // w ∈ translateRegion (-z) BJ} => x.1) h1),
                            Subtype.ext (congrArg (fun x : {w : Site d // w ∈ translateRegion (-z) BJ} => x.1) h2)⟩ }
      have hdiff_mem : ∀ w : Site d, w ∈ BJ →
          let s : Site d := w - z
          s ∈ Box d J := fun w hw => mem_translateRegion_iff.mp hw
      have h1 : ∀ ω : Config {e : LatticeEdge d // e ∈ inducedEdges BJ},
          f_e ω = f_e0 (iso.pushCfg ω) := by
        intro ω; dsimp only [FinGraphIso.pushCfg, f_e0, f_e]
        have hsymm : iso.edgeEquiv.symm ⟨(0, i), he0_mem⟩ = ⟨e_lat, he_BJ⟩ := by
          apply iso.edgeEquiv.injective
          rw [iso.edgeEquiv.apply_symm_apply]
          apply Subtype.ext
          have heq : (iso0.edgeEquiv ⟨e_lat, he_BJ⟩).1 = ((0 : Site d), i) := by
            apply Prod.ext
            · change -z + z = 0; exact neg_add_cancel z
            · rfl
          exact heq.symm
        exact congrArg (fun x => if ω x = true then (1 : ℝ) else 0) hsymm.symm
      rw [iso.fkExpect_eq p q f_e0]
      exact Finset.sum_congr rfl fun ω _ => by rw [h1 ω]
    have hw := h_eq true; simp only [↓reduceIte] at hw
    have hf := h_eq false; simp only [Bool.false_eq_true, ↓reduceIte] at hf
    rw [hw, hf]
  rw [hcd]
  exact Finset.le_sup' (f := fun j => centralDisc hd J p q j) (Finset.mem_univ i)

/-- Wrapper around `fk_cov_le_osc_add_fill` that avoids unfolding concrete `A` during unification. -/
lemma fk_cov_le_add_of_fill_le {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : FinGraph V E) (ξ : Setoid V) (E₀ : Finset E) (e : E) (he : e ∈ E₀)
    {p q Δ ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (A : Config E → Prop)
    (hA_inc : ∀ ω₁ ω₂ : Config E, (∀ e', ω₁ e' = true → ω₂ e' = true) → A ω₁ → A ω₂)
    (hosc : ∀ η₁ η₂ : Config E,
      (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η₁) p q
        (fun ω₀ => if ω₀ ⟨e, he⟩ = true then (1 : ℝ) else 0) -
      (subEdgeGraph G E₀).fkExpect (extPartition G ξ E₀ η₂) p q
        (fun ω₀ => if ω₀ ⟨e, he⟩ = true then (1 : ℝ) else 0) ≤ Δ)
    (hfill : G.fkEventProb ξ p q (fun ω => A (spliceCfg E₀ (fun _ => true) ω) ∧ ¬ A ω) ≤ ε) :
    G.fkCov ξ p q (fun ω => @ite ℝ (A ω) (Classical.propDecidable _) 1 0)
      (fun ω => if ω e = true then 1 else 0) ≤ Δ + ε :=
  (fk_cov_le_osc_add_fill G ξ E₀ e he hp0 hp1 hq A hA_inc hosc).trans (add_le_add_right hfill Δ)

/-! ### 3. Ball-to-ball connection event and the filling → `eventU` reduction -/

/-- Event that some site in `B_v(0)` is connected to some site in `target + B_v(0)`
via open edges inside `B_w` (viewed inside a larger region `Λ ⊇ B_w`). -/
def ballConn {d : ℕ} (target : Site d) (v w : ℕ) {Λ : Finset (Site d)}
    (hw : Box d w ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) : Prop :=
  let res (e : {e : LatticeEdge d // e ∈ inducedEdges (Box d w)}) : Bool :=
    ω ⟨e.1, by
      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw h1', h2'⟩, hw hd'⟩⟩
  ∃ (a b : {x : Site d // x ∈ Box d w}),
    a.1 ∈ Box d v ∧ b.1 ∈ translateRegion target (Box d v) ∧
    (regionGraph (Box d w)).connRel freePartition res a b

lemma ballConn_inc {d : ℕ} (target : Site d) (v w : ℕ) {Λ : Finset (Site d)}
    (hw : Box d w ⊆ Λ) :
    ∀ ω₁ ω₂ : Config {e : LatticeEdge d // e ∈ inducedEdges Λ},
      (∀ e, ω₁ e = true → ω₂ e = true) → ballConn target v w hw ω₁ → ballConn target v w hw ω₂ := by
  rintro ω₁ ω₂ hle ⟨a, b, ha, hb, hconn⟩
  exact ⟨a, b, ha, hb, connRel_mono_cfg _ _ (fun e he => hle _ he) hconn⟩

lemma ballConn_mono {d : ℕ} (target : Site d) {v₁ v₂ w₁ w₂ : ℕ}
    (hv : v₁ ≤ v₂) (hw12 : w₁ ≤ w₂)
    {Λ : Finset (Site d)} (hw₂ : Box d w₂ ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) :
    ballConn target v₁ w₁ (Finset.Subset.trans (Box_subset_Box_lat hw12) hw₂) ω →
    ballConn target v₂ w₂ hw₂ ω := by
  rintro ⟨a, b, ha, hb, hconn⟩
  have hsub := Box_subset_Box_lat (d := d) hw12
  refine ⟨⟨a.1, hsub a.2⟩, ⟨b.1, hsub b.2⟩, Box_subset_Box_lat hv ha, ?_, ?_⟩
  · rw [mem_translateRegion_iff] at hb ⊢; exact Box_subset_Box_lat hv hb
  · let res₂ : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d w₂)} := fun e =>
      ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₂ h1', h2'⟩, hw₂ hd'⟩⟩
    exact connRel_lift_region hsub res₂ hconn

/-- Helper: any open path in `Λ` from `u ∈ z + B_I` to `a ∉ z + B_I` contains a vertex
`b ∈ innerBoundary (z + B_I)` connected to `u` inside `z + B_I`. -/
lemma connRel_leaves_translateBox {d I : ℕ} {z : Site d} {Λ : Finset (Site d)}
    (hsub : translateRegion z (Box d I) ⊆ Λ)
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ})
    {u a : {x : Site d // x ∈ Λ}}
    (hu : u.1 ∈ translateRegion z (Box d I))
    (ha : a.1 ∉ translateRegion z (Box d I))
    (hconn : (regionGraph Λ).connRel freePartition ω u a) :
    let BI := translateRegion z (Box d I)
    let res : Config {e : LatticeEdge d // e ∈ inducedEdges BI} := fun e =>
      ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsub h1', h2'⟩, hsub hd'⟩⟩
    ∃ b : {x : Site d // x ∈ BI}, b.1 ∈ innerBoundary BI ∧
      (regionGraph BI).connRel freePartition res ⟨u.1, hu⟩ b := by
  intro BI res
  -- Induct on `connRel` tracking the property that if one endpoint is in `BI` and the other is
  -- outside `BI`, then the inside endpoint reaches `innerBoundary BI` inside `BI`.
  let P (x y : {x : Site d // x ∈ Λ}) : Prop :=
    (∀ hx : x.1 ∈ BI, y.1 ∉ BI → ∃ b : {x : Site d // x ∈ BI}, b.1 ∈ innerBoundary BI ∧
      (regionGraph BI).connRel freePartition res ⟨x.1, hx⟩ b) ∧
    (∀ hy : y.1 ∈ BI, x.1 ∉ BI → ∃ b : {x : Site d // x ∈ BI}, b.1 ∈ innerBoundary BI ∧
      (regionGraph BI).connRel freePartition res ⟨y.1, hy⟩ b) ∧
    (∀ hx : x.1 ∈ BI, ∀ hy : y.1 ∈ BI,
      (regionGraph BI).connRel freePartition res ⟨x.1, hx⟩ ⟨y.1, hy⟩ ∨
      ((∃ b : {x : Site d // x ∈ BI}, b.1 ∈ innerBoundary BI ∧
        (regionGraph BI).connRel freePartition res ⟨x.1, hx⟩ b) ∧
       (∃ b : {x : Site d // x ∈ BI}, b.1 ∈ innerBoundary BI ∧
        (regionGraph BI).connRel freePartition res ⟨y.1, hy⟩ b)))
  have hstep_bdy : ∀ (x y : {x : Site d // x ∈ Λ}) (e : {e : LatticeEdge d // e ∈ inducedEdges Λ}),
      ((regionGraph Λ).src e = x ∧ (regionGraph Λ).dst e = y) ∨
      ((regionGraph Λ).src e = y ∧ (regionGraph Λ).dst e = x) →
      x.1 ∈ BI → y.1 ∉ BI → x.1 ∈ innerBoundary BI := by
    intro x y e hend hx hy
    have hdiff : ∀ j : Fin d, |x.1 j - y.1 j| ≤ 1 := fun j => by
      have hs : ∀ a b : Site d, stepPos a e.1.2 = b → |a j - b j| ≤ 1 := fun a b h => by
        rw [← h]; dsimp only [stepPos]
        by_cases hj : j = e.1.2 <;> simp [hj]
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hs x.1 y.1 (by
          have h1' : e.1.1 = x.1 := congrArg (fun t : {w : Site d // w ∈ Λ} => t.1) h1
          have h2' : stepPos e.1.1 e.1.2 = y.1 := congrArg (fun t : {w : Site d // w ∈ Λ} => t.1) h2
          rwa [h1'] at h2')
      · have := hs y.1 x.1 (by
          have h1' : e.1.1 = y.1 := congrArg (fun t : {w : Site d // w ∈ Λ} => t.1) h1
          have h2' : stepPos e.1.1 e.1.2 = x.1 := congrArg (fun t : {w : Site d // w ∈ Λ} => t.1) h2
          rwa [h1'] at h2')
        rwa [abs_sub_comm] at this
    rw [mem_translateRegion_iff] at hy
    have hex_j : ∃ j : Fin d, (I : ℤ) < |y.1 j - z j| := by
      by_contra hall; push Not at hall
      exact hy (mem_Box_abs_iff.mpr fun j => hall j)
    obtain ⟨j, hj⟩ := hex_j
    rw [innerBoundary_translateRegion, mem_translateRegion_iff, mem_innerBoundary_Box_iff]
    rw [mem_translateRegion_iff] at hx
    have hxj : |x.1 j - z j| ≤ (I : ℤ) := mem_Box_abs_iff.mp hx j
    have hd1 : |x.1 j - y.1 j| ≤ 1 := hdiff j
    have heq_I : |x.1 j - z j| = (I : ℤ) := by
      have hx' := abs_le.mp hxj
      have hd' := abs_le.mp hd1
      by_contra hne
      have hy_le : |y.1 j - z j| ≤ (I : ℤ) := by
        rw [abs_le]
        have hxlt : |x.1 j - z j| < (I : ℤ) := lt_of_le_of_ne hxj hne
        have := abs_lt.mp hxlt
        constructor <;> omega
      linarith
    refine ⟨hx, j, ?_⟩
    rcases abs_eq (Nat.cast_nonneg I) |>.mp heq_I with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr hneg
  have hP : ∀ x y, (regionGraph Λ).connRel freePartition ω x y → P x y := by
    intro x y h; induction h with
    | rel x y hab =>
      rcases hab with rfl | ⟨e, he, hend⟩
      · refine ⟨fun hx hn => (hn hx).elim, fun hy hn => (hn hy).elim,
          fun _ _ => Or.inl (Relation.EqvGen.refl _)⟩
      · refine ⟨fun hx hy => ⟨⟨x.1, hx⟩, hstep_bdy x y e hend hx hy, Relation.EqvGen.refl _⟩,
          fun hy hx => ⟨⟨y.1, hy⟩, hstep_bdy y x e (hend.symm) hy hx, Relation.EqvGen.refl _⟩,
          fun hx hy => Or.inl ?_⟩
        have he_BI : e.1 ∈ inducedEdges BI := by
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1' : e.1.1 = x.1 := congrArg Subtype.val h1
            have h2' : stepPos e.1.1 e.1.2 = y.1 := congrArg Subtype.val h2
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1' ▸ hx, Finset.mem_univ _⟩, h2' ▸ hy⟩
          · have h1' : e.1.1 = y.1 := congrArg Subtype.val h1
            have h2' : stepPos e.1.1 e.1.2 = x.1 := congrArg Subtype.val h2
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1' ▸ hy, Finset.mem_univ _⟩, h2' ▸ hx⟩
        refine Relation.EqvGen.rel _ _ (Or.inr ⟨⟨e.1, he_BI⟩, he, ?_⟩)
        rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext (congrArg (fun t : {w : Site d // w ∈ Λ} => t.1) h1),
                        Subtype.ext (congrArg (fun t : {w : Site d // w ∈ Λ} => t.1) h2)⟩
        · exact Or.inr ⟨Subtype.ext (congrArg (fun t : {w : Site d // w ∈ Λ} => t.1) h1),
                        Subtype.ext (congrArg (fun t : {w : Site d // w ∈ Λ} => t.1) h2)⟩
    | refl _ =>
      exact ⟨fun hx hn => (hn hx).elim, fun hy hn => (hn hy).elim,
        fun _ _ => Or.inl (Relation.EqvGen.refl _)⟩
    | symm _ _ _ ih =>
      exact ⟨ih.2.1, ih.1, fun hx hy => (ih.2.2 hy hx).imp (fun h => Relation.EqvGen.symm _ _ h) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩)⟩
    | trans x y z _ _ ih1 ih2 =>
      refine ⟨?_, ?_, ?_⟩
      · intro hx hz
        by_cases hy : y.1 ∈ BI
        · rcases ih1.2.2 hx hy with hxy | ⟨hb, _⟩
          · obtain ⟨b, hb1, hb2⟩ := ih2.1 hy hz
            exact ⟨b, hb1, Relation.EqvGen.trans _ _ _ hxy hb2⟩
          · exact hb
        · exact ih1.1 hx hy
      · intro hz hx
        by_cases hy : y.1 ∈ BI
        · rcases ih2.2.2 hy hz with hyz | ⟨_, hb⟩
          · obtain ⟨b, hb1, hb2⟩ := ih1.2.1 hy hx
            exact ⟨b, hb1, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hyz) hb2⟩
          · exact hb
        · exact ih2.2.1 hz hy
      · intro hx hz
        by_cases hy : y.1 ∈ BI
        · rcases ih1.2.2 hx hy with hxy | ⟨hbx, _⟩
          · rcases ih2.2.2 hy hz with hyz | ⟨hby, hbz⟩
            · exact Or.inl (Relation.EqvGen.trans _ _ _ hxy hyz)
            · obtain ⟨b, hb1, hb2⟩ := hby
              exact Or.inr ⟨⟨b, hb1, Relation.EqvGen.trans _ _ _ hxy hb2⟩, hbz⟩
          · rcases ih2.2.2 hy hz with hyz | ⟨_, hbz⟩
            · rcases ih1.2.2 hx hy with hxy | ⟨_, hby⟩
              · exact Or.inl (Relation.EqvGen.trans _ _ _ hxy hyz)
              · obtain ⟨b, hb1, hb2⟩ := hby
                exact Or.inr ⟨hbx, ⟨b, hb1, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hyz) hb2⟩⟩
            · exact Or.inr ⟨hbx, hbz⟩
        · exact Or.inr ⟨ih1.1 hx hy, ih2.2.1 hz hy⟩
  exact (hP u a hconn).1 hu ha

/-- **Geometric filling lemma (§3 Amplification)**:
if `z + B_I` is either disjoint from `B_w`, contained in one of the two endpoint balls,
or contained in `B_w` and disjoint from both endpoint balls, then filling `E₀ = E(z + B_J)`
(with `J ≤ 3*J ≤ I`) can turn `¬ ballConn` into `ballConn` only when `eventU z (3*J) I` occurs. -/
theorem ballConn_fill_implies_U {d J I v w : ℕ} {target z : Site d}
    (hJI : J ≤ I) (h3JI : 3 * J ≤ I)
    {Λ : Finset (Site d)} (hw : Box d w ⊆ Λ)
    (hBI_sub : translateRegion z (Box d I) ⊆ Λ)
    (hsep_w : translateRegion z (Box d I) ⊆ Box d w ∨
      Disjoint (translateRegion z (Box d I)) (Box d w))
    (hsep_0 : translateRegion z (Box d I) ⊆ Box d v ∨
      Disjoint (translateRegion z (Box d I)) (Box d v))
    (hsep_t : translateRegion z (Box d I) ⊆ translateRegion target (Box d v) ∨
      Disjoint (translateRegion z (Box d I)) (translateRegion target (Box d v)))
    (ω : Config {e : LatticeEdge d // e ∈ inducedEdges Λ}) :
    let E₀ : Finset {e : LatticeEdge d // e ∈ inducedEdges Λ} :=
      (inducedEdges (translateRegion z (Box d J))).attach.image fun e' =>
        ⟨e'.1, by
          rcases Finset.mem_filter.mp e'.2 with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
          have hBJ_sub : translateRegion z (Box d J) ⊆ Λ :=
            Finset.Subset.trans (fun u hu => by
              rw [mem_translateRegion_iff] at hu ⊢; exact Box_subset_Box_lat hJI hu) hBI_sub
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBJ_sub h1', h2'⟩, hBJ_sub hd'⟩⟩
    ballConn target v w hw (spliceCfg E₀ (fun _ => true) ω) ∧ ¬ ballConn target v w hw ω →
    eventU z (3 * J) I hBI_sub ω := by
  intro E₀ ⟨hfill, hnot⟩
  let BJ := translateRegion z (Box d J)
  let BI := translateRegion z (Box d I)
  have hBJ_BI : BJ ⊆ BI := fun u hu => by
    rw [mem_translateRegion_iff] at hu ⊢; exact Box_subset_Box_lat hJI hu
  let res_w (cfg : Config {e : LatticeEdge d // e ∈ inducedEdges Λ})
      (e : {e : LatticeEdge d // e ∈ inducedEdges (Box d w)}) : Bool :=
    cfg ⟨e.1, by
      rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
      rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw h1', h2'⟩, hw hd'⟩⟩
  let res_fill := res_w (spliceCfg E₀ (fun _ => true) ω)
  let res_orig := res_w ω
  -- Helper: define `R_ext u v` = connected in `B_w` using open edges of `ω` NOT in `E₀`.
  let R_ext (u v : {x : Site d // x ∈ Box d w}) : Prop :=
    (regionGraph (Box d w)).connRel freePartition
      (fun e => if ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw h1', h2'⟩, hw hd'⟩⟩ ∈ E₀
        then false else res_orig e) u v
  have hR_to_orig : ∀ u v, R_ext u v → (regionGraph (Box d w)).connRel freePartition res_orig u v :=
    fun _ _ h => connRel_mono_cfg _ _ (fun e he => by split_ifs at he; exact he) h
  have hR_refl : ∀ u, R_ext u u := fun _ => Relation.EqvGen.refl _
  have hR_symm : ∀ u v, R_ext u v → R_ext v u := fun _ _ h => Relation.EqvGen.symm _ _ h
  have hR_trans : ∀ u v t, R_ext u v → R_ext v t → R_ext u t :=
    fun _ _ _ h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2
  -- Quotient relation `Q u v := R_ext u v ∨ (∃ x ∈ BJ, R_ext u x ∧ ∃ y ∈ BJ, R_ext v y)`.
  let Q (u v : {x : Site d // x ∈ Box d w}) : Prop :=
    R_ext u v ∨ (∃ x : {x : Site d // x ∈ Box d w}, x.1 ∈ BJ ∧ R_ext u x) ∧
                (∃ y : {x : Site d // x ∈ Box d w}, y.1 ∈ BJ ∧ R_ext v y)
  have hfill_to_Q : ∀ u v, (regionGraph (Box d w)).connRel freePartition res_fill u v → Q u v := by
    intro u v h; induction h with
    | rel u v hab =>
      rcases hab with rfl | ⟨e, he, hend⟩
      · exact Or.inl (hR_refl u)
      · by_cases hE : (⟨e.1, by
            rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
            rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw h1', h2'⟩, hw hd'⟩⟩ :
            {e : LatticeEdge d // e ∈ inducedEdges Λ}) ∈ E₀
        · obtain ⟨e', _, heq⟩ := Finset.mem_image.mp hE
          have he_in_BJ : e.1 ∈ inducedEdges BJ := (congrArg Subtype.val heq) ▸ e'.2
          rcases Finset.mem_filter.mp he_in_BJ with ⟨hp', hd'⟩
          rcases Finset.mem_product.mp hp' with ⟨h1', _⟩
          have huv_BJ : u.1 ∈ BJ ∧ v.1 ∈ BJ := by
            rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨(congrArg Subtype.val h1) ▸ h1', (congrArg Subtype.val h2) ▸ hd'⟩
            · exact ⟨(congrArg Subtype.val h2) ▸ hd', (congrArg Subtype.val h1) ▸ h1'⟩
          exact Or.inr ⟨⟨u, huv_BJ.1, hR_refl u⟩, ⟨v, huv_BJ.2, hR_refl v⟩⟩
        · have he_orig : res_orig e = true := by
            change spliceCfg E₀ (fun _ => true) ω _ = true at he
            dsimp only [spliceCfg] at he
            simp only [hE, ↓reduceDIte] at he
            exact he
          exact Or.inl (Relation.EqvGen.rel _ _ (Or.inr ⟨e, by simp [hE, he_orig], hend⟩))
    | refl u => exact Or.inl (hR_refl u)
    | symm _ _ _ ih =>
      rcases ih with h | ⟨h1, h2⟩
      · exact Or.inl (hR_symm _ _ h)
      · exact Or.inr ⟨h2, h1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨ha, hb⟩
      · rcases ih2 with h2 | ⟨hb, hc⟩
        · exact Or.inl (hR_trans _ _ _ h1 h2)
        · obtain ⟨x, hx1, hx2⟩ := hb
          exact Or.inr ⟨⟨x, hx1, hR_trans _ _ _ h1 hx2⟩, hc⟩
      · rcases ih2 with h2 | ⟨_, hc⟩
        · obtain ⟨y, hy1, hy2⟩ := hb
          exact Or.inr ⟨ha, ⟨y, hy1, hR_trans _ _ _ (hR_symm _ _ h2) hy2⟩⟩
        · exact Or.inr ⟨ha, hc⟩
  obtain ⟨a, b, ha_0, hb_t, hconn_ab⟩ := hfill
  have hQ_ab := hfill_to_Q a b hconn_ab
  rcases hQ_ab with hR_ab | ⟨⟨x, hx_BJ, hax⟩, ⟨y, hy_BJ, hby⟩⟩
  · exact (hnot ⟨a, b, ha_0, hb_t, hR_to_orig a b hR_ab⟩).elim
  -- Case A: `BI` disjoint from `B_w` — impossible since `x ∈ BJ ⊆ BI` and `x ∈ B_w`.
  rcases hsep_w with hBI_w | hdisj_w
  swap
  · exfalso; exact Finset.disjoint_left.mp hdisj_w (hBJ_BI hx_BJ) x.2
  -- Case B: `BI ⊆ B_v(0)` — then `y ∈ B_v(0)` connects to `b ∈ B_v(target)` in `ω`!
  rcases hsep_0 with hBI_0 | hdisj_0
  · exfalso; exact hnot ⟨y, b, hBI_0 (hBJ_BI hy_BJ), hb_t, hR_to_orig y b (hR_symm b y hby)⟩
  -- Case C: `BI ⊆ B_v(target)` — then `a ∈ B_v(0)` connects to `x ∈ B_v(target)` in `ω`!
  rcases hsep_t with hBI_t | hdisj_t
  · exfalso; exact hnot ⟨a, x, ha_0, hBI_t (hBJ_BI hx_BJ), hR_to_orig a x hax⟩
  -- Case D: `BI ⊆ B_w` and disjoint from both endpoint balls → `eventU z (3*J) I`!
  have ha_not : a.1 ∉ BI := fun hm => Finset.disjoint_right.mp hdisj_0 ha_0 hm
  have hb_not : b.1 ∉ BI := fun hm => Finset.disjoint_right.mp hdisj_t hb_t hm
  have harm_x := connRel_leaves_translateBox hBI_w res_orig (hBJ_BI hx_BJ) ha_not
    (hR_to_orig x a (hR_symm a x hax))
  have harm_y := connRel_leaves_translateBox hBI_w res_orig (hBJ_BI hy_BJ) hb_not
    (hR_to_orig y b (hR_symm b y hby))
  have hdisconn_xy : ¬ (regionGraph BI).connRel freePartition
      (fun e => ω ⟨e.1, by
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBI_sub h1', h2'⟩, hBI_sub hd'⟩⟩)
      ⟨x.1, hBJ_BI hx_BJ⟩ ⟨y.1, hBJ_BI hy_BJ⟩ := by
    intro hxy
    have hxy_w := connRel_lift_region hBI_w res_orig hxy
    exact hnot ⟨a, b, ha_0, hb_t,
      Relation.EqvGen.trans _ _ _ (hR_to_orig a x hax)
        (Relation.EqvGen.trans _ _ _ hxy_w (hR_to_orig y b (hR_symm b y hby)))⟩
  refine ⟨⟨x.1, hBJ_BI hx_BJ⟩, ⟨y.1, hBJ_BI hy_BJ⟩, ?_, ?_, harm_x, harm_y, hdisconn_xy⟩
  · rw [mem_translateRegion_iff] at hx_BJ ⊢; exact Box_subset_Box_lat (by omega : J ≤ 3 * J) hx_BJ
  · rw [mem_translateRegion_iff] at hy_BJ ⊢; exact Box_subset_Box_lat (by omega : J ≤ 3 * J) hy_BJ

/-! ### 4. Average-step inequality and `fk_box_amplification` -/

/-- Helper: `z + B_I` is either contained in `c + B_r` or disjoint from `c + B_r`
whenever the sup-distance `max_j |z j - c j|` avoids `[r - I, r + I]`. -/
lemma translateBox_sep_of_dist {d I r : ℕ} {z c : Site d} (hd : 0 < d)
    (hsep : (∀ j : Fin d, |z j - c j| + (I : ℤ) ≤ (r : ℤ)) ∨
      (∃ j : Fin d, (r : ℤ) + (I : ℤ) < |z j - c j|)) :
    translateRegion z (Box d I) ⊆ translateRegion c (Box d r) ∨
    Disjoint (translateRegion z (Box d I)) (translateRegion c (Box d r)) := by
  rcases hsep with hin | ⟨j, hout⟩
  · left; intro w hw
    rw [mem_translateRegion_iff] at hw ⊢
    refine mem_Box_abs_iff.mpr fun j => ?_
    have hwj : |w j - z j| ≤ (I : ℤ) := mem_Box_abs_iff.mp hw j
    have hzj := hin j
    change |w j - c j| ≤ (r : ℤ)
    have htri : |w j - c j| ≤ |w j - z j| + |z j - c j| := by
      have := abs_add_le (w j - z j) (z j - c j); simpa using this
    linarith
  · right; rw [Finset.disjoint_left]; intro w hw1 hw2
    rw [mem_translateRegion_iff] at hw1 hw2
    have h1 : |w j - z j| ≤ (I : ℤ) := mem_Box_abs_iff.mp hw1 j
    have h2 : |w j - c j| ≤ (r : ℤ) := mem_Box_abs_iff.mp hw2 j
    have htri : |z j - c j| ≤ |z j - w j| + |w j - c j| := by
      have := abs_add_le (z j - w j) (w j - c j); simpa using this
    rw [abs_sub_comm (z j) (w j)] at htri
    linarith

/-- For a fixed `z, c` and `I`, the number of radii `r ∈ S` for which `z + B_I`
fails to be separated from `c + B_r` is at most `2 * I + 1`. -/
lemma card_bad_radii_le {d I : ℕ} (hd : 0 < d) (z c : Site d) (S : Finset ℕ) :
    (S.filter fun r : ℕ => ¬ ((∀ j : Fin d, |z j - c j| + (I : ℤ) ≤ (r : ℤ)) ∨
      (∃ j : Fin d, (r : ℤ) + (I : ℤ) < |z j - c j|))).card ≤ 2 * I + 1 := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun j => |z j - c j|) hne
  let D : ℤ := |z j₀ - c j₀|
  have hD_nn : 0 ≤ D := abs_nonneg _
  let Dn : ℕ := D.toNat
  have hDn : (Dn : ℤ) = D := Int.toNat_of_nonneg hD_nn
  have hsub : (S.filter fun r : ℕ => ¬ ((∀ j : Fin d, |z j - c j| + (I : ℤ) ≤ (r : ℤ)) ∨
      (∃ j : Fin d, (r : ℤ) + (I : ℤ) < |z j - c j|))) ⊆
      Finset.Icc (Dn - I) (Dn + I) := by
    intro r hr
    have hbad := (Finset.mem_filter.mp hr).2
    push Not at hbad
    obtain ⟨⟨j₁, hj₁⟩, hle⟩ := hbad
    have h1 : (r : ℤ) < D + (I : ℤ) := lt_of_lt_of_le hj₁ (by linarith [hj₀ j₁ (Finset.mem_univ j₁)])
    have h2 : D ≤ (r : ℤ) + (I : ℤ) := hle j₀
    rw [Finset.mem_Icc]; omega
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

set_option maxHeartbeats 800000 in
/-- **One amplification step** over a parameter interval `[α, β] ⊆ [p_a, p_b]`:
given a good set `𝒢 ⊆ [α, β]` of measure `≥ μ_piece` on which `disc J ≤ Δ_J` and
`eventU z (3*J) I ≤ ε_U` uniformly for `z ∈ B_{8T}`, integrating `fk_level_set_ineq`
via Russo's formula yields
  `4 * P_α(ballConn v_lo w_lo) * (1 - P_β(ballConn v_hi w_hi)) ≤ P_β(ballConn v_hi w_hi) - P_α(ballConn v_lo w_lo)`
whenever the prefix covariance bound `b` is small enough and `μ_piece` is large enough. -/
theorem fk_ballConn_amplification_step {d J I T : ℕ} (hd : 0 < d) (hJ : 1 ≤ J) (h3JI : 3 * J ≤ I)
    (hIT : I ≤ 2 * T) {target : Site d} {v_lo v_hi w_lo w_hi : ℕ}
    (hv_lh : v_lo ≤ v_hi) (hw_lh : w_lo ≤ w_hi) (hw_hi_le : w_hi ≤ 7 * T)
    {q p_a p_b α β Δ_J ε_U b μ_piece : ℝ}
    (hpa0 : 0 < p_a) (hpa_α : p_a ≤ α) (hαβ : α ≤ β) (hβ_pb : β ≤ p_b) (hpb1 : p_b < 1)
    (hq : 1 ≤ q)
    {𝒢 : Set ℝ} (h𝒢_meas : MeasurableSet 𝒢)
    (h𝒢_disc : ∀ p ∈ 𝒢 ∩ Set.Icc α β, disc hd J p q ≤ Δ_J)
    (h𝒢_U : ∀ p ∈ 𝒢 ∩ Set.Icc α β, ∀ (z : Site d) (hz : z ∈ Box d (8 * T)),
      let hsubI : translateRegion z (Box d I) ⊆ Box d (10 * T) := fun x hx => by
        rw [mem_translateRegion_iff] at hx
        refine mem_Box_abs_iff.mpr fun j => ?_
        have h1 : |x j - z j| ≤ (I : ℤ) := mem_Box_abs_iff.mp hx j
        have h2 : |z j| ≤ (8 * T : ℤ) := mem_Box_abs_iff.mp hz j
        have htri : |x j| ≤ |x j - z j| + |z j| := by
          have := abs_add_le (x j - z j) (z j); simpa using this
        have hITz : (I : ℤ) ≤ 2 * (T : ℤ) := by exact_mod_cast hIT
        push_cast; linarith
      (regionGraph (Box d (10 * T))).fkEventProb freePartition p q (eventU z (3 * J) I hsubI) ≤ ε_U)
    (hμ_le : ENNReal.ofReal μ_piece ≤ volume (𝒢 ∩ Set.Icc α β))
    (hμ_nn : 0 ≤ μ_piece)
    (hb_pos : 0 < b)
    (hb_def : Δ_J + ε_U + (2 * (I : ℝ) + 1) *
        (2 / ((Finset.Icc v_lo v_hi).card : ℝ) + 1 / ((Finset.Icc w_lo w_hi).card : ℝ)) ≤ b)
    (hb_le : b ≤ (1 : ℝ) / 65536)
    (ha_small1 : 2 * (2 * b ^ ((1 : ℝ) / 4)) / ((p_a / (p_a + q * (1 - p_a))) * (1 - p_b)) < 1)
    (ha_small2 : (2 * (2 * b ^ ((1 : ℝ) / 4)) / ((p_a / (p_a + q * (1 - p_a))) * (1 - p_b))) ^ ((1 : ℝ) / 4) ≤
      4 * Real.log 3 / Real.log (((p_a / (p_a + q * (1 - p_a))) * (1 - p_b)) / (2 * (2 * b ^ ((1 : ℝ) / 4)))))
    (ha_small3 : 4 * (2 * b ^ ((1 : ℝ) / 4)) ≤ ((p_a / (p_a + q * (1 - p_a))) * (1 - p_b)) ^ 2)
    (hcoeff : (4 : ℝ) ≤ ((p_a / (p_a + q * (1 - p_a))) * (1 - p_b)) / (1024 * Real.log 3) *
      Real.log (1 / b) * μ_piece) :
    let G := regionGraph (Box d (10 * T))
    let hw_lo_sub : Box d w_lo ⊆ Box d (10 * T) := Box_subset_Box_lat (by omega)
    let hw_hi_sub : Box d w_hi ⊆ Box d (10 * T) := Box_subset_Box_lat (by omega)
    let z_lo := G.fkEventProb freePartition α q (ballConn target v_lo w_lo hw_lo_sub)
    let z_hi := G.fkEventProb freePartition β q (ballConn target v_hi w_hi hw_hi_sub)
    4 * z_lo * (1 - z_hi) ≤ z_hi - z_lo := by
  intro G hw_lo_sub hw_hi_sub z_lo z_hi
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hα0 : 0 < α := lt_of_lt_of_le hpa0 hpa_α
  have hβ1 : β < 1 := lt_of_le_of_lt hβ_pb hpb1
  let V := Finset.Icc v_lo v_hi
  let W := Finset.Icc w_lo w_hi
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := by
    exact_mod_cast (show 0 < V.card by rw [Nat.card_Icc]; omega)
  have hW_pos : (0 : ℝ) < (W.card : ℝ) := by
    exact_mod_cast (show 0 < W.card by rw [Nat.card_Icc]; omega)
  let pairSet := V ×ˢ W
  let A_pair (vw : ℕ × ℕ) (ω : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (10 * T))}) : Prop :=
    if h : vw.2 ≤ 10 * T then ballConn target vw.1 vw.2 (Box_subset_Box_lat h) ω else False
  have hA_inc : ∀ vw ∈ pairSet, ∀ ω₁ ω₂, (∀ e, ω₁ e = true → ω₂ e = true) →
      A_pair vw ω₁ → A_pair vw ω₂ := by
    intro vw hvw ω₁ ω₂ hle h1
    have hw10 : vw.2 ≤ 10 * T := (Finset.mem_Icc.mp (Finset.mem_product.mp hvw).2).2.trans (by omega)
    dsimp only [A_pair] at h1 ⊢; simp only [hw10, ↓reduceDIte] at h1 ⊢
    exact ballConn_inc target vw.1 vw.2 _ ω₁ ω₂ hle h1
  let F : Config {e : LatticeEdge d // e ∈ inducedEdges (Box d (10 * T))} → ℝ :=
    fun ω => (∑ vw ∈ pairSet, if A_pair vw ω then (1 : ℝ) else 0) / ((V.card : ℝ) * (W.card : ℝ))
  have hF_inc : IsIncreasing F := fun ω₁ ω₂ hle => by
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine Finset.sum_le_sum fun vw hvw => ?_
    by_cases h1 : A_pair vw ω₁
    · rw [if_pos h1, if_pos (hA_inc vw hvw ω₁ ω₂ hle h1)]
    · rw [if_neg h1]; split_ifs <;> norm_num
  have hF_bounds : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1 := fun ω => by
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
    · rw [div_le_one (by positivity)]
      calc ∑ vw ∈ pairSet, (if A_pair vw ω then (1 : ℝ) else 0)
          ≤ ∑ _vw ∈ pairSet, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (V.card : ℝ) * (W.card : ℝ) := by rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
  have hF_lo : ∀ ω, ballConn target v_lo w_lo hw_lo_sub ω → F ω = 1 := fun ω hlo => by
    have hall : ∀ vw ∈ pairSet, A_pair vw ω := fun vw hvw => by
      have hv := Finset.mem_Icc.mp (Finset.mem_product.mp hvw).1
      have hw := Finset.mem_Icc.mp (Finset.mem_product.mp hvw).2
      have hw10 : vw.2 ≤ 10 * T := hw.2.trans (by omega)
      dsimp only [A_pair]; simp only [hw10, ↓reduceDIte]
      exact ballConn_mono target hv.1 hw.1 (Box_subset_Box_lat hw10) ω hlo
    dsimp only [F]
    rw [Finset.sum_congr rfl fun vw hvw => if_pos (hall vw hvw),
      Finset.sum_const, Finset.card_product, nsmul_eq_mul, mul_one]
    push_cast; exact div_self (by positivity)
  have hF_hi : ∀ ω, ¬ ballConn target v_hi w_hi hw_hi_sub ω → F ω = 0 := fun ω hhi => by
    have hnone : ∀ vw ∈ pairSet, ¬ A_pair vw ω := fun vw hvw h1 => by
      have hv := Finset.mem_Icc.mp (Finset.mem_product.mp hvw).1
      have hw := Finset.mem_Icc.mp (Finset.mem_product.mp hvw).2
      have hw10 : vw.2 ≤ 10 * T := hw.2.trans (by omega)
      dsimp only [A_pair] at h1; simp only [hw10, ↓reduceDIte] at h1
      exact hhi (ballConn_mono target hv.2 hw.2 hw_hi_sub ω h1)
    dsimp only [F]
    rw [Finset.sum_congr rfl fun vw hvw => if_neg (hnone vw hvw), Finset.sum_const_zero, zero_div]
  have hF_ge_lo : ∀ p ∈ Set.Icc α β, z_lo ≤ G.fkExpect freePartition p q F := fun p hp => by
    have h1 : z_lo ≤ G.fkEventProb freePartition p q (ballConn target v_lo w_lo hw_lo_sub) :=
      fkEventProb_mono_p' G freePartition hα0.le hp.1 (hp.2.trans hβ1.le) hq (ballConn_inc target v_lo w_lo hw_lo_sub)
    rw [fkEventProb_eq_fkExpect'] at h1
    refine h1.trans (fkExpect_mono_fn' G freePartition (hα0.le.trans hp.1) (hp.2.trans hβ1.le) hq0 fun ω => ?_)
    by_cases h : ballConn target v_lo w_lo hw_lo_sub ω
    · rw [ite_eq_left h, hF_lo ω h]
    · rw [ite_eq_right h]; exact (hF_bounds ω).1
  have hF_le_hi : ∀ p ∈ Set.Icc α β, G.fkExpect freePartition p q F ≤ z_hi := fun p hp => by
    have h1 : G.fkExpect freePartition p q F ≤
        G.fkEventProb freePartition p q (ballConn target v_hi w_hi hw_hi_sub) := by
      rw [fkEventProb_eq_fkExpect']
      exact fkExpect_mono_fn' G freePartition (hα0.le.trans hp.1) (hp.2.trans hβ1.le) hq0 fun ω => by
        by_cases h : ballConn target v_hi w_hi hw_hi_sub ω
        · rw [ite_eq_left h]; exact (hF_bounds ω).2
        · rw [ite_eq_right h, hF_hi ω h]
    exact h1.trans (fkEventProb_mono_p' G freePartition (hα0.le.trans hp.1) hp.2 hβ1.le hq
      (ballConn_inc target v_hi w_hi hw_hi_sub))
  -- Order edges of `B_{8T}` first.
  let E_all := inducedEdges (Box d (10 * T))
  let E_8 := inducedEdges (Box d (8 * T))
  let P_pref (e : {e : LatticeEdge d // e ∈ E_all}) : Prop := e.1 ∈ E_8
  let S_pref := Finset.univ.filter P_pref
  let S_rest := Finset.univ.filter (fun e => ¬ P_pref e)
  let r := S_pref.card
  let m := Fintype.card {e : LatticeEdge d // e ∈ E_all}
  have hr_le : r ≤ m := Finset.card_le_univ _
  let e_pref : Fin r ≃ {e : {e : LatticeEdge d // e ∈ E_all} // P_pref e} :=
    (Fintype.equivFinOfCardEq (by simp [r, S_pref, Fintype.card_subtype])).symm
  let e_rest : Fin (m - r) ≃ {e : {e : LatticeEdge d // e ∈ E_all} // ¬ P_pref e} :=
    (Fintype.equivFinOfCardEq (by
      have hsum : S_pref.card + S_rest.card = m := by
        simpa [S_pref, S_rest, m] using Finset.card_filter_add_card_filter_not (s := Finset.univ) P_pref
      have hsr : S_rest.card = Fintype.card {e : {e : LatticeEdge d // e ∈ E_all} // ¬ P_pref e} := by
        simp [S_rest, Fintype.card_subtype]
      omega)).symm
  let ord : Fin m ≃ {e : LatticeEdge d // e ∈ E_all} :=
    (finCongr (Nat.add_sub_cancel' hr_le).symm).trans
      (finSumFinEquiv.symm.trans ((Equiv.sumCongr e_pref e_rest).trans (Equiv.sumCompl P_pref)))
  have hord_pref : ∀ k : Fin m, k.val < r → (ord k).1 ∈ E_8 := by
    intro k hk
    dsimp only [ord, Equiv.trans_apply]
    have hsum_eq : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hr_le).symm k) =
        Sum.inl ⟨k.val, hk⟩ := by
      apply finSumFinEquiv.injective; rw [finSumFinEquiv.apply_symm_apply]; ext; simp
    rw [hsum_eq]; exact (e_pref ⟨k.val, hk⟩).2
  have hF_pref : ∀ ω₁ ω₂, (∀ k : Fin m, k.val < r → ω₁ (ord k) = ω₂ (ord k)) → F ω₁ = F ω₂ := by
    intro ω₁ ω₂ hagree
    have hagree_8 : ∀ e : {e : LatticeEdge d // e ∈ E_all}, e.1 ∈ E_8 → ω₁ e = ω₂ e := by
      intro e he
      let k₀ : Fin r := e_pref.symm ⟨e, he⟩
      let k : Fin m := ⟨k₀.val, lt_of_lt_of_le k₀.isLt hr_le⟩
      have hord_k : ord k = e := by
        dsimp only [ord, Equiv.trans_apply]
        have hsum_eq : finSumFinEquiv.symm (finCongr (Nat.add_sub_cancel' hr_le).symm k) =
            Sum.inl k₀ := by
          apply finSumFinEquiv.injective; rw [finSumFinEquiv.apply_symm_apply]; ext; simp [k]
        rw [hsum_eq]; simp [k₀]
      rw [← hord_k]; exact hagree k k₀.isLt
    dsimp only [F]; congr 1
    refine Finset.sum_congr rfl fun vw hvw => ?_
    have hw7 : vw.2 ≤ 7 * T := (Finset.mem_Icc.mp (Finset.mem_product.mp hvw).2).2.trans hw_hi_le
    have hw10 : vw.2 ≤ 10 * T := hw7.trans (by omega)
    dsimp only [A_pair]; simp only [hw10, ↓reduceDIte]
    have hbc_eq : ballConn target vw.1 vw.2 (Box_subset_Box_lat hw10) ω₁ ↔
        ballConn target vw.1 vw.2 (Box_subset_Box_lat hw10) ω₂ := by
      unfold ballConn
      have hres_eq : (fun e : {e : LatticeEdge d // e ∈ inducedEdges (Box d vw.2)} =>
          ω₁ ⟨e.1, by
            rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
            rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat hw10 h1', h2'⟩, Box_subset_Box_lat hw10 hd'⟩⟩) =
          (fun e => ω₂ ⟨e.1, by
            rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
            rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Box_subset_Box_lat hw10 h1', h2'⟩, Box_subset_Box_lat hw10 hd'⟩⟩) := by
        funext e; refine hagree_8 _ ?_
        rcases Finset.mem_filter.mp e.2 with ⟨hp', hd'⟩
        rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Box_subset_Box_lat (by omega : vw.2 ≤ 8 * T) h1', h2'⟩,
          Box_subset_Box_lat (by omega : vw.2 ≤ 8 * T) hd'⟩
      rw [hres_eq]
    by_cases h : ballConn target vw.1 vw.2 (Box_subset_Box_lat hw10) ω₁
    · rw [if_pos h, if_pos (hbc_eq.mp h)]
    · rw [if_neg h, if_neg (fun hx => h (hbc_eq.mpr hx))]
  -- Prefix covariance bound on good parameters `p ∈ 𝒢 ∩ [α, β]`.
  have hcov_good : ∀ p ∈ 𝒢 ∩ Set.Icc α β,
      let cfe := (p_a / (p_a + q * (1 - p_a))) * (1 - p_b)
      (cfe / (1024 * Real.log 3)) * Real.log (1 / b) * z_lo * (1 - z_hi) ≤
      ∑ e : {e : LatticeEdge d // e ∈ E_all},
        G.fkCov freePartition p q F (fun ω => if ω e = true then 1 else 0) := by
    intro p hp cfe
    have hp0 : 0 < p := lt_of_lt_of_le hα0 hp.2.1
    have hp1 : p < 1 := lt_of_le_of_lt hp.2.2 hβ1
    have hb_cov : ∀ k : Fin m, k.val < r →
        G.fkCov freePartition p q F (fun ω => if ω (ord k) = true then 1 else 0) ≤ b := by
      intro k hk
      let e := ord k
      let z := e.1.1
      have hz_8 : z ∈ Box d (8 * T) := (Finset.mem_product.mp (Finset.mem_filter.mp (hord_pref k hk)).1).1
      have hsubI : translateRegion z (Box d I) ⊆ Box d (10 * T) := fun x hx => by
        rw [mem_translateRegion_iff] at hx
        refine mem_Box_abs_iff.mpr fun j => ?_
        have h1 : |x j - z j| ≤ (I : ℤ) := mem_Box_abs_iff.mp hx j
        have h2 : |z j| ≤ (8 * T : ℤ) := mem_Box_abs_iff.mp hz_8 j
        have htri : |x j| ≤ |x j - z j| + |z j| := by
          have := abs_add_le (x j - z j) (z j); simpa using this
        have hITz : (I : ℤ) ≤ 2 * (T : ℤ) := by exact_mod_cast hIT
        push_cast; linarith
      have hsubJ : translateRegion z (Box d J) ⊆ Box d (10 * T) :=
        Finset.Subset.trans (fun x hx => by
          rw [mem_translateRegion_iff] at hx ⊢; exact Box_subset_Box_lat (by omega : J ≤ I) hx) hsubI
      have hcov_lin : G.fkCov freePartition p q F (fun ω => if ω e = true then 1 else 0) =
          (∑ vw ∈ pairSet, G.fkCov freePartition p q
            (fun ω => if A_pair vw ω then 1 else 0)
            (fun ω => if ω e = true then 1 else 0)) / ((V.card : ℝ) * (W.card : ℝ)) := by
        unfold fkCov F fkExpect
        set ge := fun ω : Config {e : LatticeEdge d // e ∈ E_all} => if ω e = true then (1 : ℝ) else 0
        set Eg := ∑ ω, G.fkProb freePartition p q ω * ge ω
        have h1 : ∑ ω, G.fkProb freePartition p q ω *
            ((∑ vw ∈ pairSet, if A_pair vw ω then (1 : ℝ) else 0) / ((V.card : ℝ) * (W.card : ℝ)) * ge ω) =
            (∑ vw ∈ pairSet, ∑ ω, G.fkProb freePartition p q ω *
              ((if A_pair vw ω then (1 : ℝ) else 0) * ge ω)) / ((V.card : ℝ) * (W.card : ℝ)) := by
          rw [Finset.sum_div]
          calc ∑ ω, G.fkProb freePartition p q ω *
                ((∑ vw ∈ pairSet, if A_pair vw ω then (1 : ℝ) else 0) / ((V.card : ℝ) * (W.card : ℝ)) * ge ω)
              = ∑ ω, ∑ vw ∈ pairSet,
                  (G.fkProb freePartition p q ω * ((if A_pair vw ω then (1 : ℝ) else 0) * ge ω)) /
                    ((V.card : ℝ) * (W.card : ℝ)) := Finset.sum_congr rfl fun ω _ => by
                rw [← Finset.sum_div, show G.fkProb freePartition p q ω *
                    ((∑ vw ∈ pairSet, if A_pair vw ω then (1 : ℝ) else 0) / ((V.card : ℝ) * (W.card : ℝ)) * ge ω) =
                  (G.fkProb freePartition p q ω * ge ω * ∑ vw ∈ pairSet, if A_pair vw ω then (1 : ℝ) else 0) /
                    ((V.card : ℝ) * (W.card : ℝ)) by ring, Finset.mul_sum]
                congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = ∑ vw ∈ pairSet, ∑ ω,
                  (G.fkProb freePartition p q ω * ((if A_pair vw ω then (1 : ℝ) else 0) * ge ω)) /
                    ((V.card : ℝ) * (W.card : ℝ)) := Finset.sum_comm
            _ = ∑ vw ∈ pairSet,
                  (∑ ω, G.fkProb freePartition p q ω * ((if A_pair vw ω then (1 : ℝ) else 0) * ge ω)) /
                    ((V.card : ℝ) * (W.card : ℝ)) := Finset.sum_congr rfl fun _ _ => (Finset.sum_div _ _ _).symm
        have h2 : ∑ ω, G.fkProb freePartition p q ω *
            ((∑ vw ∈ pairSet, if A_pair vw ω then (1 : ℝ) else 0) / ((V.card : ℝ) * (W.card : ℝ))) =
            (∑ vw ∈ pairSet, ∑ ω, G.fkProb freePartition p q ω *
              (if A_pair vw ω then (1 : ℝ) else 0)) / ((V.card : ℝ) * (W.card : ℝ)) := by
          rw [Finset.sum_div]
          calc ∑ ω, G.fkProb freePartition p q ω *
                ((∑ vw ∈ pairSet, if A_pair vw ω then (1 : ℝ) else 0) / ((V.card : ℝ) * (W.card : ℝ)))
              = ∑ ω, ∑ vw ∈ pairSet,
                  (G.fkProb freePartition p q ω * (if A_pair vw ω then (1 : ℝ) else 0)) /
                    ((V.card : ℝ) * (W.card : ℝ)) := Finset.sum_congr rfl fun ω _ => by
                rw [← Finset.sum_div, show G.fkProb freePartition p q ω *
                    ((∑ vw ∈ pairSet, if A_pair vw ω then (1 : ℝ) else 0) / ((V.card : ℝ) * (W.card : ℝ))) =
                  (G.fkProb freePartition p q ω * ∑ vw ∈ pairSet, if A_pair vw ω then (1 : ℝ) else 0) /
                    ((V.card : ℝ) * (W.card : ℝ)) by ring, Finset.mul_sum]
            _ = ∑ vw ∈ pairSet, ∑ ω,
                  (G.fkProb freePartition p q ω * (if A_pair vw ω then (1 : ℝ) else 0)) /
                    ((V.card : ℝ) * (W.card : ℝ)) := Finset.sum_comm
            _ = ∑ vw ∈ pairSet,
                  (∑ ω, G.fkProb freePartition p q ω * (if A_pair vw ω then (1 : ℝ) else 0)) /
                    ((V.card : ℝ) * (W.card : ℝ)) := Finset.sum_congr rfl fun _ _ => (Finset.sum_div _ _ _).symm
        rw [h1, h2, div_mul_eq_mul_div, ← sub_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [hcov_lin]
      let sep (c : Site d) (rad : ℕ) : Prop :=
        (∀ j : Fin d, |z j - c j| + (I : ℤ) ≤ (rad : ℤ)) ∨
        (∃ j : Fin d, (rad : ℤ) + (I : ℤ) < |z j - c j|)
      have hterm : ∀ vw ∈ pairSet,
          G.fkCov freePartition p q (fun ω => if A_pair vw ω then 1 else 0)
            (fun ω => if ω e = true then 1 else 0) ≤
          (Δ_J + ε_U) + (if ¬ (sep 0 vw.1 ∧ sep target vw.1 ∧ sep 0 vw.2) then 1 else 0) := by
        intro vw hvw
        by_cases hgood : sep 0 vw.1 ∧ sep target vw.1 ∧ sep 0 vw.2
        · rw [ite_eq_right (not_not.mpr hgood), add_zero]
          have hw10 : vw.2 ≤ 10 * T := (Finset.mem_Icc.mp (Finset.mem_product.mp hvw).2).2.trans (by omega)
          let E₀ : Finset {e : LatticeEdge d // e ∈ E_all} :=
            (inducedEdges (translateRegion z (Box d J))).attach.image fun e' =>
              ⟨e'.1, by
                rcases Finset.mem_filter.mp e'.2 with ⟨hp', hd'⟩
                rcases Finset.mem_product.mp hp' with ⟨h1', h2'⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsubJ h1', h2'⟩, hsubJ hd'⟩⟩
          have he_BJ : e.1 ∈ inducedEdges (translateRegion z (Box d J)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨mem_translateRegion_iff.mpr (by change z - z ∈ Box d J; rw [sub_self]; exact zero_mem_Box d J),
               Finset.mem_univ _⟩,
              mem_translateRegion_iff.mpr (mem_Box_abs_iff.mpr fun j => by
                have hdiff : stepPos z e.1.2 - z = Function.update (0 : Site d) e.1.2 1 := by
                  funext k'; dsimp only [stepPos]; by_cases hk' : k' = e.1.2 <;> simp [hk']
                change |(stepPos z e.1.2 - z) j| ≤ (J : ℤ)
                rw [hdiff]; by_cases hj : j = e.1.2 <;> simp [hj]; omega)⟩
          have he_E₀ : e ∈ E₀ := Finset.mem_image.mpr ⟨⟨e.1, he_BJ⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
          have hosc : ∀ η₁ η₂,
              (subEdgeGraph G E₀).fkExpect (extPartition G freePartition E₀ η₁) p q
                (fun ω₀ => if ω₀ ⟨e, he_E₀⟩ = true then (1 : ℝ) else 0) -
              (subEdgeGraph G E₀).fkExpect (extPartition G freePartition E₀ η₂) p q
                (fun ω₀ => if ω₀ ⟨e, he_E₀⟩ = true then (1 : ℝ) else 0) ≤ Δ_J := fun η₁ η₂ =>
            (fk_cond_edge_osc_le_disc hd hJ e.1.2 hsubJ hp0 hp1 hq η₁ η₂).trans (h𝒢_disc p hp)
          have hfill_U : G.fkEventProb freePartition p q
              (fun ω => A_pair vw (spliceCfg E₀ (fun _ => true) ω) ∧ ¬ A_pair vw ω) ≤ ε_U := by
            have hmono_ev : G.fkEventProb freePartition p q
                (fun ω => A_pair vw (spliceCfg E₀ (fun _ => true) ω) ∧ ¬ A_pair vw ω) ≤
                G.fkEventProb freePartition p q (eventU z (3 * J) I hsubI) := by
              unfold fkEventProb; refine Finset.sum_le_sum fun ω _ => ?_
              have htr0 : ∀ rad : ℕ, translateRegion (0 : Site d) (Box d rad) = Box d rad := fun rad => by
                ext w; simp [mem_translateRegion_iff]
              have h0_s : translateRegion z (Box d I) ⊆ Box d vw.1 ∨
                  Disjoint (translateRegion z (Box d I)) (Box d vw.1) := by
                have := translateBox_sep_of_dist hd hgood.1; rwa [htr0] at this
              have hw_s : translateRegion z (Box d I) ⊆ Box d vw.2 ∨
                  Disjoint (translateRegion z (Box d I)) (Box d vw.2) := by
                have := translateBox_sep_of_dist hd hgood.2.2; rwa [htr0] at this
              have ht_s := translateBox_sep_of_dist hd hgood.2.1
              by_cases h1 : A_pair vw (spliceCfg E₀ (fun _ => true) ω) ∧ ¬ A_pair vw ω
              · rw [ite_eq_left h1]
                dsimp only [A_pair] at h1; simp only [hw10, ↓reduceDIte] at h1
                have hU := ballConn_fill_implies_U (by omega : J ≤ I) h3JI
                  (Box_subset_Box_lat hw10) hsubI hw_s h0_s ht_s ω h1
                rw [ite_eq_left hU]
              · rw [ite_eq_right h1]
                by_cases hU' : eventU z (3 * J) I hsubI ω
                · rw [ite_eq_left hU']; exact G.fkProb_nonneg _ hp0.le hp1.le hq0 ω
                · rw [ite_eq_right hU']
            exact hmono_ev.trans (h𝒢_U p hp z hz_8)
          have h_edge_eq : ∀ (f_a f_b : Config {e' : LatticeEdge d // e' ∈ E_all} → ℝ),
              (∀ ω, f_a ω = f_b ω) →
              G.fkCov freePartition p q f_a (fun ω => if ω e = true then 1 else 0) =
              G.fkCov freePartition p q f_b (fun ω => if ω e = true then 1 else 0) := by
            intro fa fb h; unfold fkCov fkExpect
            have h1 : ∀ ω, fa ω = fb ω := h
            simp only [h1]
          have hfin_cov := fk_cov_le_add_of_fill_le G freePartition E₀ e he_E₀ hp0 hp1 hq
            (A_pair vw) (hA_inc vw hvw) hosc hfill_U
          exact (h_edge_eq _ _ (fun ω => by by_cases h' : A_pair vw ω <;> simp [h'])).trans_le hfin_cov
        · rw [ite_eq_left (hgood : ¬ (sep 0 vw.1 ∧ sep target vw.1 ∧ sep 0 vw.2))]
          have hcov1 : G.fkCov freePartition p q (fun ω => if A_pair vw ω then 1 else 0)
              (fun ω => if ω e = true then 1 else 0) ≤ 1 := by
            unfold fkCov
            have h1 : G.fkExpect freePartition p q
                (fun ω => (if A_pair vw ω then (1 : ℝ) else 0) * (if ω e = true then 1 else 0)) ≤ 1 := by
              calc _ ≤ G.fkExpect freePartition p q (fun _ => 1) :=
                    fkExpect_mono_fn' G _ hp0.le hp1.le hq0 fun _ => by split_ifs <;> norm_num
                _ = 1 := fkExpect_const' G _ hp0.le hp1.le hq0 1
            have h2 : 0 ≤ G.fkExpect freePartition p q (fun ω => if A_pair vw ω then (1 : ℝ) else 0) :=
              fkExpect_nonneg' G _ hp0.le hp1.le hq0 fun _ => by split_ifs <;> norm_num
            have h3 : 0 ≤ G.fkExpect freePartition p q (fun ω => if ω e = true then (1 : ℝ) else 0) :=
              fkExpect_nonneg' G _ hp0.le hp1.le hq0 fun _ => by split_ifs <;> norm_num
            nlinarith
          have hΔ_nn : 0 ≤ Δ_J := (disc_nonneg hd J hp0.le hp1.le hq).trans (h𝒢_disc p hp)
          have hε_nn : 0 ≤ ε_U := (G.fkEventProb_nonneg _ hp0.le hp1.le hq0 _).trans (h𝒢_U p hp z hz_8)
          linarith
      have hbad_cnt : ((pairSet.filter fun vw => ¬ (sep 0 vw.1 ∧ sep target vw.1 ∧ sep 0 vw.2)).card : ℝ) ≤
          (2 * (I : ℝ) + 1) * (2 * (W.card : ℝ) + (V.card : ℝ)) := by
        have hsub : pairSet.filter (fun vw => ¬ (sep 0 vw.1 ∧ sep target vw.1 ∧ sep 0 vw.2)) ⊆
            ((V.filter fun v => ¬ sep 0 v) ×ˢ W) ∪
            ((V.filter fun v => ¬ sep target v) ×ˢ W) ∪
            (V ×ˢ (W.filter fun w => ¬ sep 0 w)) := by
          intro vw hvw
          rcases Finset.mem_filter.mp hvw with ⟨hmem, hnot⟩
          rcases Finset.mem_product.mp hmem with ⟨hv, hw⟩
          by_cases h1 : sep 0 vw.1
          · by_cases h2 : sep target vw.1
            · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hv, Finset.mem_filter.mpr ⟨hw, fun h3 => hnot ⟨h1, h2, h3⟩⟩⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hv, h2⟩, hw⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hv, h1⟩, hw⟩))
        have hc1 : (V.filter fun v => ¬ sep 0 v).card ≤ 2 * I + 1 := card_bad_radii_le hd z 0 V
        have hc2 : (V.filter fun v => ¬ sep target v).card ≤ 2 * I + 1 := card_bad_radii_le hd z target V
        have hc3 : (W.filter fun w => ¬ sep 0 w).card ≤ 2 * I + 1 := card_bad_radii_le hd z 0 W
        have hnat : (pairSet.filter fun vw => ¬ (sep 0 vw.1 ∧ sep target vw.1 ∧ sep 0 vw.2)).card ≤
            (2 * I + 1) * W.card + (2 * I + 1) * W.card + V.card * (2 * I + 1) := by
          calc _ ≤ (((V.filter fun v => ¬ sep 0 v) ×ˢ W) ∪ ((V.filter fun v => ¬ sep target v) ×ˢ W) ∪
                  (V ×ˢ (W.filter fun w => ¬ sep 0 w))).card := Finset.card_le_card hsub
            _ ≤ (((V.filter fun v => ¬ sep 0 v) ×ˢ W) ∪ ((V.filter fun v => ¬ sep target v) ×ˢ W)).card +
                (V ×ˢ (W.filter fun w => ¬ sep 0 w)).card := Finset.card_union_le _ _
            _ ≤ ((V.filter fun v => ¬ sep 0 v) ×ˢ W).card + ((V.filter fun v => ¬ sep target v) ×ˢ W).card +
                (V ×ˢ (W.filter fun w => ¬ sep 0 w)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ = (V.filter fun v => ¬ sep 0 v).card * W.card +
                (V.filter fun v => ¬ sep target v).card * W.card +
                V.card * (W.filter fun w => ¬ sep 0 w).card := by simp [Finset.card_product]
            _ ≤ (2 * I + 1) * W.card + (2 * I + 1) * W.card + V.card * (2 * I + 1) := by gcongr
        have hcast : ((pairSet.filter fun vw => ¬ (sep 0 vw.1 ∧ sep target vw.1 ∧ sep 0 vw.2)).card : ℝ) ≤
            (((2 * I + 1) * W.card + (2 * I + 1) * W.card + V.card * (2 * I + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast; linarith
      calc (∑ vw ∈ pairSet, G.fkCov freePartition p q
              (fun ω => if A_pair vw ω then 1 else 0) (fun ω => if ω e = true then 1 else 0)) /
            ((V.card : ℝ) * (W.card : ℝ))
          ≤ (∑ vw ∈ pairSet, ((Δ_J + ε_U) +
              (if ¬ (sep 0 vw.1 ∧ sep target vw.1 ∧ sep 0 vw.2) then (1 : ℝ) else 0))) /
            ((V.card : ℝ) * (W.card : ℝ)) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
        _ = (Δ_J + ε_U) +
              ((pairSet.filter fun vw => ¬ (sep 0 vw.1 ∧ sep target vw.1 ∧ sep 0 vw.2)).card : ℝ) /
              ((V.card : ℝ) * (W.card : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_boole, Finset.card_product,
              nsmul_eq_mul, add_div]
            congr 1; push_cast; field_simp
        _ ≤ (Δ_J + ε_U) + (2 * (I : ℝ) + 1) * (2 / (V.card : ℝ) + 1 / (W.card : ℝ)) := by
            gcongr
            calc ((pairSet.filter fun vw => ¬ (sep 0 vw.1 ∧ sep target vw.1 ∧ sep 0 vw.2)).card : ℝ) /
                  ((V.card : ℝ) * (W.card : ℝ))
                ≤ ((2 * (I : ℝ) + 1) * (2 * (W.card : ℝ) + (V.card : ℝ))) /
                  ((V.card : ℝ) * (W.card : ℝ)) := div_le_div_of_nonneg_right hbad_cnt (by positivity)
              _ = (2 * (I : ℝ) + 1) * (2 / (V.card : ℝ) + 1 / (W.card : ℝ)) := by field_simp
        _ ≤ b := hb_def
    have hlvl := fk_level_set_ineq G freePartition hpa0 (hpa_α.trans hp.2.1) (hp.2.2.trans hβ_pb) hpb1 hq
      ord hr_le hF_inc hF_bounds hF_pref hb_pos hb_cov hb_le ha_small1 ha_small2 ha_small3
    have hP1 : z_lo ≤ G.fkEventProb freePartition p q (fun ω => F ω = 1) := by
      have h1 : z_lo ≤ G.fkEventProb freePartition p q (ballConn target v_lo w_lo hw_lo_sub) :=
        fkEventProb_mono_p' G freePartition hα0.le hp.2.1 (hp.2.2.trans hβ1.le) hq
          (ballConn_inc target v_lo w_lo hw_lo_sub)
      refine h1.trans (Finset.sum_le_sum fun ω _ => ?_)
      by_cases h : ballConn target v_lo w_lo hw_lo_sub ω
      · rw [ite_eq_left h, ite_eq_left (hF_lo ω h)]
      · rw [ite_eq_right h]; split_ifs
        · exact G.fkProb_nonneg _ hp0.le hp1.le hq0 ω
        · exact le_rfl
    have hP0 : 1 - z_hi ≤ G.fkEventProb freePartition p q (fun ω => F ω = 0) := by
      have h1 : G.fkEventProb freePartition p q (ballConn target v_hi w_hi hw_hi_sub) ≤ z_hi :=
        fkEventProb_mono_p' G freePartition hp0.le hp.2.2 hβ1.le hq
          (ballConn_inc target v_hi w_hi hw_hi_sub)
      have hcompl : 1 - G.fkEventProb freePartition p q (ballConn target v_hi w_hi hw_hi_sub) ≤
          G.fkEventProb freePartition p q (fun ω => F ω = 0) := by
        have hsum1 : G.fkEventProb freePartition p q (ballConn target v_hi w_hi hw_hi_sub) +
            G.fkEventProb freePartition p q (fun ω => ¬ ballConn target v_hi w_hi hw_hi_sub ω) = 1 := by
          unfold fkEventProb; rw [← Finset.sum_add_distrib]
          exact (Finset.sum_congr rfl fun ω _ => by
            by_cases h : ballConn target v_hi w_hi hw_hi_sub ω <;> simp [h]).trans
            (G.sum_fkProb_eq_one freePartition hp0.le hp1.le hq0)
        have hle_ev : G.fkEventProb freePartition p q (fun ω => ¬ ballConn target v_hi w_hi hw_hi_sub ω) ≤
            G.fkEventProb freePartition p q (fun ω => F ω = 0) :=
          Finset.sum_le_sum fun ω _ => by
            by_cases h : ¬ ballConn target v_hi w_hi hw_hi_sub ω
            · rw [ite_eq_left h, ite_eq_left (hF_hi ω h)]
            · rw [ite_eq_right h]; split_ifs
              · exact G.fkProb_nonneg _ hp0.le hp1.le hq0 ω
              · exact le_rfl
        linarith
      linarith
    have hcfe_nn : 0 ≤ cfe / (1024 * Real.log 3) * Real.log (1 / b) := by
      have h1 : 0 < 1 - p_b := by linarith
      have h2 : 0 < p_a + q * (1 - p_a) := by nlinarith
      have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have h4 : 0 ≤ Real.log (1 / b) := Real.log_nonneg (by rw [one_le_div hb_pos]; linarith)
      positivity
    have hz_lo_nn : 0 ≤ z_lo := G.fkEventProb_nonneg _ hα0.le (hαβ.trans hβ1.le) hq0 _
    have h1z_hi_nn : 0 ≤ 1 - z_hi := by linarith [G.fkEventProb_le_one freePartition (hα0.le.trans hαβ) hβ1.le hq0 (ballConn target v_hi w_hi hw_hi_sub)]
    have hprod := mul_le_mul hP0 hP1 hz_lo_nn (G.fkEventProb_nonneg _ hp0.le hp1.le hq0 _)
    have hstep := mul_le_mul_of_nonneg_left hprod hcfe_nn
    calc cfe / (1024 * Real.log 3) * Real.log (1 / b) * z_lo * (1 - z_hi)
        = cfe / (1024 * Real.log 3) * Real.log (1 / b) * ((1 - z_hi) * z_lo) := by ring
      _ ≤ cfe / (1024 * Real.log 3) * Real.log (1 / b) *
            (G.fkEventProb freePartition p q (fun ω => F ω = 0) *
             G.fkEventProb freePartition p q (fun ω => F ω = 1)) := hstep
      _ ≤ ∑ e, G.fkCov freePartition p q F (fun ω => if ω e = true then 1 else 0) := by
            convert hlvl using 1; ring
  -- Integrate Russo's formula over `[α, β]`.
  have hrusso : (∫ p in α..β,
      ∑ e : {e : LatticeEdge d // e ∈ E_all},
        G.fkCov freePartition p q F (fun ω => if ω e = true then 1 else 0)) ≤
      (1 / 4 : ℝ) * (G.fkExpect freePartition β q F - G.fkExpect freePartition α q F) :=
    fk_russo_integrated G freePartition hα0 hαβ hβ1 hq hF_inc
  -- Lower bound `∫_{α}^{β} ∑ cov` by `volume (𝒢 ∩ [α, β]) * C_low`.
  set C_low := ((p_a / (p_a + q * (1 - p_a))) * (1 - p_b)) / (1024 * Real.log 3) *
    Real.log (1 / b) * z_lo * (1 - z_hi)
  have hC_nn : 0 ≤ C_low := by
    dsimp only [C_low]
    have h1 : 0 < 1 - p_b := by linarith
    have h2 : 0 < p_a + q * (1 - p_a) := by nlinarith
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h4 : 0 ≤ Real.log (1 / b) := Real.log_nonneg (by rw [one_le_div hb_pos]; linarith)
    have h5 : 0 ≤ z_lo := G.fkEventProb_nonneg _ hα0.le (hαβ.trans hβ1.le) hq0 _
    have h6 : 0 ≤ 1 - z_hi := by linarith [G.fkEventProb_le_one freePartition (hα0.le.trans hαβ) hβ1.le hq0 (ballConn target v_hi w_hi hw_hi_sub)]
    positivity
  have hcont_cov : ContinuousOn (fun p => ∑ e, G.fkCov freePartition p q F (fun ω => if ω e = true then 1 else 0)) (Set.Icc α β) := by
    have hsum : ∀ (u : Finset {e : LatticeEdge d // e ∈ E_all}), ContinuousOn
        (fun p => ∑ e ∈ u, G.fkCov freePartition p q F (fun ω => if ω e = true then 1 else 0)) (Set.Icc α β) := by
      intro u; induction u using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a s ha ih =>
        have h1 : ContinuousOn (fun p => G.fkCov freePartition p q F (fun ω => if ω a = true then 1 else 0)) (Set.Icc α β) :=
          ((G.continuousOn_fkExpect freePartition hq0 _).sub
            ((G.continuousOn_fkExpect freePartition hq0 _).mul (G.continuousOn_fkExpect freePartition hq0 _))).mono
            (fun p hp => ⟨hα0.trans_le hp.1, hp.2.trans_lt hβ1⟩)
        exact (h1.add ih).congr fun p _ => by simp only [Finset.sum_insert ha, Pi.add_apply]
    exact hsum Finset.univ
  have hint_ind : IntervalIntegrable (Set.indicator (𝒢 ∩ Set.Icc α β) (fun _ => C_low)) volume α β := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ]
    exact (integrableOn_const (C := C_low) (hs := by
      exact ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono (fun _ h => h)))).indicator
      (h𝒢_meas.inter measurableSet_Icc)
  have hint_low : C_low * μ_piece ≤ ∫ p in α..β,
      ∑ e : {e : LatticeEdge d // e ∈ E_all},
        G.fkCov freePartition p q F (fun ω => if ω e = true then 1 else 0) := by
    have h1 : (∫ p in α..β, Set.indicator (𝒢 ∩ Set.Icc α β) (fun _ => C_low) p) ≤
        ∫ p in α..β, ∑ e, G.fkCov freePartition p q F (fun ω => if ω e = true then 1 else 0) := by
      refine intervalIntegral.integral_mono_on hαβ hint_ind (hcont_cov.intervalIntegrable_of_Icc hαβ) fun p hp => ?_
      by_cases hG : p ∈ 𝒢 ∩ Set.Icc α β
      · rw [Set.indicator_of_mem hG]; exact hcov_good p hG
      · rw [Set.indicator_of_notMem hG]
        have hp0 : 0 < p := lt_of_lt_of_le hα0 hp.1
        have hp1 : p < 1 := lt_of_le_of_lt hp.2 hβ1
        exact Finset.sum_nonneg fun e _ => G.fk_fkg freePartition hp0.le hp1.le hq hF_inc
          (fun ω₁ ω₂ hle => by
            by_cases h1 : ω₁ e = true
            · rw [ite_eq_left h1, ite_eq_left (hle e h1)]
            · rw [ite_eq_right h1]; split_ifs <;> norm_num)
    have h2 : C_low * μ_piece ≤ ∫ p in α..β, Set.indicator (𝒢 ∩ Set.Icc α β) (fun _ => C_low) p := by
      rw [intervalIntegral.integral_of_le hαβ,
        MeasureTheory.setIntegral_indicator (h𝒢_meas.inter measurableSet_Icc),
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm C_low μ_piece]
      have hvol_eq : volume ((𝒢 ∩ Set.Icc α β) ∩ Set.Ioc α β) = volume (𝒢 ∩ Set.Icc α β) := by
        have hsub : (𝒢 ∩ Set.Icc α β) \ ((𝒢 ∩ Set.Icc α β) ∩ Set.Ioc α β) ⊆ {α} := by
          intro x ⟨hx, hnot⟩
          by_contra hne
          exact hnot ⟨hx, lt_of_le_of_ne hx.2.1 (Ne.symm hne), hx.2.2⟩
        have hnull : volume ((𝒢 ∩ Set.Icc α β) \ ((𝒢 ∩ Set.Icc α β) ∩ Set.Ioc α β)) = 0 :=
          measure_mono_null hsub Real.volume_singleton
        have hcov : 𝒢 ∩ Set.Icc α β ⊆ ((𝒢 ∩ Set.Icc α β) ∩ Set.Ioc α β) ∪
            ((𝒢 ∩ Set.Icc α β) \ ((𝒢 ∩ Set.Icc α β) ∩ Set.Ioc α β)) := fun x hx => by
          by_cases h : x ∈ (𝒢 ∩ Set.Icc α β) ∩ Set.Ioc α β
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
        apply le_antisymm (measure_mono Set.inter_subset_left)
        calc volume (𝒢 ∩ Set.Icc α β)
            ≤ volume ((𝒢 ∩ Set.Icc α β) ∩ Set.Ioc α β) +
                volume ((𝒢 ∩ Set.Icc α β) \ ((𝒢 ∩ Set.Icc α β) ∩ Set.Ioc α β)) :=
              (measure_mono hcov).trans (measure_union_le _ _)
          _ = volume ((𝒢 ∩ Set.Icc α β) ∩ Set.Ioc α β) := by rw [hnull, add_zero]
      have hne_top : volume (𝒢 ∩ Set.Icc α β) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono Set.inter_subset_right)
      change μ_piece * C_low ≤ (volume (Set.Ioc α β ∩ (𝒢 ∩ Set.Icc α β))).toReal * C_low
      rw [Set.inter_comm, hvol_eq]
      exact mul_le_mul_of_nonneg_right ((ENNReal.ofReal_le_iff_le_toReal hne_top).mp hμ_le) hC_nn
    exact h2.trans h1
  have hF_end : G.fkExpect freePartition β q F - G.fkExpect freePartition α q F ≤ z_hi - z_lo :=
    sub_le_sub (hF_le_hi β ⟨hαβ, le_rfl⟩) (hF_ge_lo α ⟨le_rfl, hαβ⟩)
  have hmul : 4 * z_lo * (1 - z_hi) ≤ C_low * μ_piece := by
    have hz_lo_nn : 0 ≤ z_lo := G.fkEventProb_nonneg _ hα0.le (hαβ.trans hβ1.le) hq0 _
    have h1z_hi_nn : 0 ≤ 1 - z_hi := by linarith [G.fkEventProb_le_one freePartition (hα0.le.trans hαβ) hβ1.le hq0 (ballConn target v_hi w_hi hw_hi_sub)]
    have := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hz_lo_nn h1z_hi_nn)
    dsimp only [C_low]; linarith
  have hz_nn : 0 ≤ z_lo * (1 - z_hi) :=
    mul_nonneg (G.fkEventProb_nonneg _ hα0.le (hαβ.trans hβ1.le) hq0 _)
      (by linarith [G.fkEventProb_le_one freePartition (hα0.le.trans hαβ) hβ1.le hq0 (ballConn target v_hi w_hi hw_hi_sub)])
  linarith
