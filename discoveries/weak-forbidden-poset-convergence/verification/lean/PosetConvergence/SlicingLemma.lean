import PosetConvergence.SlicingMain

open scoped BigOperators ENNReal
open MeasureTheory

namespace PosetConvergence

/-! ## Section 2 (final): Median tolerance, retained marks, deterministic freeness, and Slicing Lemma -/

/-! ### Median tolerance failure bound -/

lemma probPair_binomial_lower_chebyshev (m k : ℕ) (W β : ℝ) (hW : 0 < W)
    (g : Equiv.Perm (Fin m) → ℝ)
    (hgap : 1 / 2 < mixCDF W g β) :
    letI : Fact (0 < W) := ⟨hW⟩
    let p := mixCDF W g β
    let N := 2 * k + 1
    probPair m N W (fun σ u =>
      (Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i ≤ β)).card ≤ k)
    ≤ 1 / (4 * (N : ℝ) * (p - 1 / 2) ^ 2) := by
  letI : Fact (0 < W) := ⟨hW⟩
  intro p N
  -- Reduce to upper Chebyshev on negated function `g' = -g`, `α = -β`!
  let g' : Equiv.Perm (Fin m) → ℝ := fun σ => -g σ
  have hcdf_sym : ∀ t : ℝ, mixCDF W g' t = 1 - mixCDF W g (-t) := by
    intro t
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hunif_sym : ∀ x : ℝ, unifCDF W x + unifCDF W (-x) = 1 := by
      intro x
      by_cases h1 : x < -W
      · have : unifCDF W x = 0 := by
          dsimp [unifCDF]
          rw [min_eq_right (by rw [div_le_one (by linarith)]; linarith),
            max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
        have : unifCDF W (-x) = 1 := by
          dsimp [unifCDF]
          rw [min_eq_left (by rw [one_le_div (by linarith)]; linarith), max_eq_right (by norm_num)]
        linarith
      · by_cases h2 : W < x
        · have : unifCDF W x = 1 := by
            dsimp [unifCDF]
            rw [min_eq_left (by rw [one_le_div (by linarith)]; linarith), max_eq_right (by norm_num)]
          have : unifCDF W (-x) = 0 := by
            dsimp [unifCDF]
            rw [min_eq_right (by rw [div_le_one (by linarith)]; linarith),
              max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
          linarith
        · push Not at h1 h2
          rw [unifCDF_eq_on_Icc hW h1 h2, unifCDF_eq_on_Icc hW (by linarith) (by linarith)]
          field_simp [hW.ne']; ring
    rw [mixCDF, mixCDF]
    have hsum : ∑ σ : Equiv.Perm (Fin m), unifCDF W (t - g' σ) =
        ∑ σ : Equiv.Perm (Fin m), (1 - unifCDF W (-t - g σ)) := by
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      have := hunif_sym (t + g σ)
      have heq1 : t - g' σ = t + g σ := by dsimp [g']; ring
      have heq2 : -t - g σ = -(t + g σ) := by ring
      rw [heq1, heq2]; linarith
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div, div_self hfac_pos.ne']
  have hgap' : mixCDF W g' (-β) < 1 / 2 := by
    rw [hcdf_sym (-β), neg_neg]; linarith
  have hneg_mp : MeasurePreserving (fun u : Fin N → ℝ => fun i => -u i)
      (piUnifShift N W) (piUnifShift N W) := by
    have hmp1 : MeasurePreserving (fun x : ℝ => -x) (unifShiftMeasure W) (unifShiftMeasure W) := by
      refine ⟨measurable_neg, ?_⟩
      ext s hs
      rw [Measure.map_apply measurable_neg hs]
      simp only [unifShiftMeasure, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurable_neg hs), Measure.restrict_apply hs]
      congr 1
      have hset : (fun x : ℝ => -x) ⁻¹' s ∩ Set.Icc (-W) W =
          (fun x : ℝ => -x) ⁻¹' (s ∩ Set.Icc (-W) W) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [hset]
      exact (Measure.measurePreserving_neg volume).measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet
    refine ⟨measurable_pi_iff.mpr fun i => measurable_neg.comp (measurable_pi_apply i), ?_⟩
    have hmap := Measure.pi_map_pi (μ := fun _ : Fin N => unifShiftMeasure W)
      (f := fun _ : Fin N => fun x : ℝ => -x) (fun _ => measurable_neg.aemeasurable)
    simp only [hmp1.map_eq] at hmap
    exact hmap
  have heq_prob : probPair m N W (fun σ u =>
      (Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i ≤ β)).card ≤ k) =
      probPair m N W (fun σ u =>
        k + 1 ≤ (Finset.univ.filter (fun i : Fin N => shiftedVec g' σ u i < -β)).card) := by
    rw [probPair, probPair]; congr 1
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hpre : {u : Fin N → ℝ |
        (Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i ≤ β)).card ≤ k} =
        (fun u : Fin N → ℝ => fun i => -u i) ⁻¹'
        {u : Fin N → ℝ |
          k + 1 ≤ (Finset.univ.filter (fun i : Fin N => shiftedVec g' σ u i < -β)).card} := by
      ext u; simp only [Set.mem_setOf_eq, Set.mem_preimage]
      have hcomp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin N))) (fun i => shiftedVec g σ u i ≤ β)
      simp only [not_le, Fintype.card_fin] at hcomp
      have hfilt : Finset.univ.filter (fun i : Fin N => β < shiftedVec g σ u i) =
          Finset.univ.filter (fun i : Fin N => shiftedVec g' σ (fun j => -u j) i < -β) := by
        apply Finset.ext; intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [shiftedVec, g']
        constructor <;> intro h <;> linarith
      rw [hfilt, Finset.card_univ, Fintype.card_fin] at hcomp
      change (Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i ≤ β)).card +
        (Finset.univ.filter (fun i : Fin N => shiftedVec g' σ (fun j => -u j) i < -β)).card = 2 * k + 1 at hcomp
      omega
    have hm : MeasurableSet {u : Fin N → ℝ |
        k + 1 ≤ (Finset.univ.filter (fun i : Fin N => shiftedVec g' σ u i < -β)).card} := by
      have : Measurable (fun u : Fin N → ℝ =>
          ∑ i : Fin N, if shiftedVec g' σ u i < -β then 1 else 0) :=
        Finset.measurable_sum _ (fun i _ => Measurable.ite
          (measurableSet_lt (measurable_const.add (measurable_pi_apply i)) measurable_const)
          measurable_const measurable_const)
      have heq_s : {u : Fin N → ℝ |
          k + 1 ≤ (Finset.univ.filter (fun i : Fin N => shiftedVec g' σ u i < -β)).card} =
          (fun u : Fin N → ℝ => ∑ i : Fin N, if shiftedVec g' σ u i < -β then 1 else 0) ⁻¹'
          Set.Ici (k + 1) := by
        ext u; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ici, Finset.card_filter]
      rw [heq_s]; exact this measurableSet_Ici
    rw [hpre, hneg_mp.measure_preimage hm.nullMeasurableSet]
  rw [heq_prob]
  calc probPair m N W _
      ≤ 1 / (4 * (N : ℝ) * (1 / 2 - mixCDF W g' (-β)) ^ 2) :=
        probPair_binomial_upper_chebyshev m k W (-β) hW g' hgap'
    _ = 1 / (4 * (N : ℝ) * (p - 1 / 2) ^ 2) := by
        rw [hcdf_sym (-β), neg_neg]; congr 3; ring

/-- Median tolerance failure bound:
`P(|H_{i(x)} - θ| > η √m) ≤ 2 * W² / (N * (1 - 2δ)² * η² * m)`. -/
lemma probPair_median_tolerance_fail_le (m k : ℕ) (W δ θ Δ : ℝ)
    (hW : 0 < W) (hδ_nn : 0 ≤ δ) (hδ_lt : δ < 1 / 2) (hΔ_pos : 0 < Δ)
    (g : Equiv.Perm (Fin m) → ℝ)
    (hbad : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => W / 2 < |g σ|)).card : ℝ) /
      (m.factorial : ℝ) ≤ 2 * δ)
    (hθ_eq : mixCDF W g θ = 1 / 2)
    (hθ_lo : -W / 2 ≤ θ - Δ) (hθ_hi : θ + Δ ≤ W / 2) :
    letI : Fact (0 < W) := ⟨hW⟩
    let N := 2 * k + 1
    probPair m N W (fun σ u =>
      ∃ i : Fin N, isMedianIdx k (shiftedVec g σ u) i ∧
        Δ < |shiftedVec g σ u i - θ|)
    ≤ 2 * W ^ 2 / ((N : ℝ) * (1 - 2 * δ) ^ 2 * Δ ^ 2) := by
  letI : Fact (0 < W) := ⟨hW⟩
  intro N
  have h12δ_pos : 0 < 1 - 2 * δ := by linarith
  have hlo_gap : (1 - 2 * δ) * Δ / (2 * W) ≤ 1 / 2 - mixCDF W g (θ - Δ) := by
    have := mixCDF_sub_ge_on_half hW g hbad (s := θ - Δ) (t := θ)
      hθ_lo (by linarith) (by linarith)
    rw [hθ_eq] at this
    linarith [show ((1 - 2 * δ) / (2 * W)) * (θ - (θ - Δ)) = (1 - 2 * δ) * Δ / (2 * W) by ring]
  have hhi_gap : (1 - 2 * δ) * Δ / (2 * W) ≤ mixCDF W g (θ + Δ) - 1 / 2 := by
    have := mixCDF_sub_ge_on_half hW g hbad (s := θ) (t := θ + Δ)
      (by linarith) hθ_hi (by linarith)
    rw [hθ_eq] at this
    linarith [show ((1 - 2 * δ) / (2 * W)) * ((θ + Δ) - θ) = (1 - 2 * δ) * Δ / (2 * W) by ring]
  have hgap_pos : 0 < (1 - 2 * δ) * Δ / (2 * W) := by positivity
  have hsub : probPair m N W (fun σ u =>
      ∃ i : Fin N, isMedianIdx k (shiftedVec g σ u) i ∧ Δ < |shiftedVec g σ u i - θ|) ≤
      probPair m N W (fun σ u =>
        k + 1 ≤ (Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i < θ - Δ)).card) +
      probPair m N W (fun σ u =>
        (Finset.univ.filter (fun i : Fin N => shiftedVec g σ u i ≤ θ + Δ)).card ≤ k) := by
    refine le_trans (probPair_mono m N W ?_) (probPair_union_le m N W _ _)
    intro σ u ⟨i, hm, hdist⟩
    rcases lt_abs.mp hdist with hpos | hneg
    · right; exact median_gt_implies_few_le hm (by linarith)
    · left; exact median_lt_implies_many_lt hm (by linarith)
  have h1 := probPair_binomial_upper_chebyshev m k W (θ - Δ) hW g (by linarith)
  have h2 := probPair_binomial_lower_chebyshev m k W (θ + Δ) hW g (by linarith)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by dsimp [N]; omega)
  have hb1 : 1 / (4 * (N : ℝ) * (1 / 2 - mixCDF W g (θ - Δ)) ^ 2) ≤
      W ^ 2 / ((N : ℝ) * (1 - 2 * δ) ^ 2 * Δ ^ 2) := by
    have hsq : ((1 - 2 * δ) * Δ / (2 * W)) ^ 2 ≤ (1 / 2 - mixCDF W g (θ - Δ)) ^ 2 :=
      pow_le_pow_left₀ hgap_pos.le hlo_gap 2
    calc 1 / (4 * (N : ℝ) * (1 / 2 - mixCDF W g (θ - Δ)) ^ 2)
        ≤ 1 / (4 * (N : ℝ) * ((1 - 2 * δ) * Δ / (2 * W)) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = W ^ 2 / ((N : ℝ) * (1 - 2 * δ) ^ 2 * Δ ^ 2) := by
          field_simp [hN_pos.ne', h12δ_pos.ne', hΔ_pos.ne', hW.ne']; ring
  have hb2 : 1 / (4 * (N : ℝ) * (mixCDF W g (θ + Δ) - 1 / 2) ^ 2) ≤
      W ^ 2 / ((N : ℝ) * (1 - 2 * δ) ^ 2 * Δ ^ 2) := by
    have hsq : ((1 - 2 * δ) * Δ / (2 * W)) ^ 2 ≤ (mixCDF W g (θ + Δ) - 1 / 2) ^ 2 :=
      pow_le_pow_left₀ hgap_pos.le hhi_gap 2
    calc 1 / (4 * (N : ℝ) * (mixCDF W g (θ + Δ) - 1 / 2) ^ 2)
        ≤ 1 / (4 * (N : ℝ) * ((1 - 2 * δ) * Δ / (2 * W)) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = W ^ 2 / ((N : ℝ) * (1 - 2 * δ) ^ 2 * Δ ^ 2) := by
          field_simp [hN_pos.ne', h12δ_pos.ne', hΔ_pos.ne', hW.ne']; ring
  calc _ ≤ _ + _ := hsub
    _ ≤ W ^ 2 / ((N : ℝ) * (1 - 2 * δ) ^ 2 * Δ ^ 2) +
        W ^ 2 / ((N : ℝ) * (1 - 2 * δ) ^ 2 * Δ ^ 2) :=
        add_le_add (h1.trans hb1) (h2.trans hb2)
    _ = 2 * W ^ 2 / ((N : ℝ) * (1 - 2 * δ) ^ 2 * Δ ^ 2) := by ring

/-! ### Retained mark expectation lower bound via Fubini -/

/-- For a vertex with shifted height `g(σ)` and pruned mark count `mk(σ) ∈ [0, L]`,
let `G(σ, u)` be the event that the unique median index `i₀` satisfies
`|H_{i₀} - θ| ≤ Δ` (with `[θ - Δ, θ + Δ] ⊆ [-W/2, W/2]`) and `∀ j ≠ i₀, |H_j - H_{i₀}| > 2K + 1`.
Then `E[mk(σ_{i₀}) * 1_G] ≥ (r' - 2 L δ) * P[G]`. -/
lemma probPair_retained_marks_ge (m k : ℕ) (hk : 1 ≤ k) (W δ L θ Δ : ℝ)
    (hW : 0 < W) (hθ_lo : -W / 2 ≤ θ - Δ) (hθ_hi : θ + Δ ≤ W / 2) (K : ℕ)
    (g : Equiv.Perm (Fin m) → ℝ)
    (mk : Equiv.Perm (Fin m) → ℝ)
    (hmk_nn : ∀ σ, 0 ≤ mk σ) (hmk_le : ∀ σ, mk σ ≤ L)
    (hbad : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => W / 2 < |g σ|)).card : ℝ) /
      (m.factorial : ℝ) ≤ 2 * δ) :
    letI : Fact (0 < W) := ⟨hW⟩
    let N := 2 * k + 1
    let r' : ℝ := (∑ σ : Equiv.Perm (Fin m), mk σ) / (m.factorial : ℝ)
    let G_i (i : Fin N) (σ : Fin N → Equiv.Perm (Fin m)) (u : Fin N → ℝ) : Prop :=
      let y : Fin (2 * k) → ℝ := (shiftedVec g σ u) ∘ i.succAbove
      shiftedVec g σ u i ∈ Set.Icc (θ - Δ) (θ + Δ) ∧
      kthLo hk y < shiftedVec g σ u i ∧ shiftedVec g σ u i < kthHi hk y ∧
      ∀ r : Fin (2 * k), 2 * (K : ℝ) + 1 < |y r - shiftedVec g σ u i|
    (r' - 2 * L * δ) * ∑ i : Fin N, probPair m N W (G_i i) ≤
      ∑ i : Fin N,
        (∑ σ : Fin N → Equiv.Perm (Fin m),
          mk (σ i) * ((piUnifShift N W) {u | G_i i σ u}).toReal) /
        ((m.factorial : ℝ) ^ N) := by
  letI : Fact (0 < W) := ⟨hW⟩
  intro N r' G_i
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  -- Split `(σ, u)` into coordinate `i` and remaining `2k` coordinates!
  let eσ := (Fin.insertNthEquiv (fun _ : Fin (2 * k + 1) => Equiv.Perm (Fin m)) i).symm
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin N => unifShiftMeasure W) i
  -- Define the good target set `B(σ', v)` for coordinate `i`.
  let yOf (σ' : Fin (2 * k) → Equiv.Perm (Fin m)) (v : Fin (2 * k) → ℝ) : Fin (2 * k) → ℝ :=
    fun r => g (σ' r) + v r
  let B (σ' : Fin (2 * k) → Equiv.Perm (Fin m)) (v : Fin (2 * k) → ℝ) : Set ℝ :=
    Set.Icc (θ - Δ) (θ + Δ) ∩
    Set.Ioo (kthLo hk (yOf σ' v)) (kthHi hk (yOf σ' v)) ∩
    ⋂ r : Fin (2 * k), {t : ℝ | 2 * (K : ℝ) + 1 < |yOf σ' v r - t|}
  have hBm : ∀ σ' v, MeasurableSet (B σ' v) := by
    intro σ' v
    refine (measurableSet_Icc.inter measurableSet_Ioo).inter ?_
    refine MeasurableSet.iInter (fun r => ?_)
    exact measurableSet_lt measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  have hBsub : ∀ σ' v, B σ' v ⊆ Set.Icc (-W / 2) (W / 2) := by
    intro σ' v t ht
    obtain ⟨hlo, hhi⟩ := ht.1.1
    exact ⟨hθ_lo.trans hlo, hhi.trans hθ_hi⟩
  have hpow : (m.factorial : ℝ) ^ N = (m.factorial : ℝ) * (m.factorial : ℝ) ^ (2 * k) := by
    have : N = 1 + 2 * k := by dsimp [N]; omega
    conv_lhs => rw [this, pow_add, pow_one]
  -- Rewrite probability of `G_i i σ u` via Fubini!
  have hprob_fubini : ∀ (σ_i : Equiv.Perm (Fin m)) (σ' : Fin (2 * k) → Equiv.Perm (Fin m)),
      ((piUnifShift N W) {u | G_i i (eσ.symm (σ_i, σ')) u}).toReal =
      ∫ v, ((unifShiftMeasure W) ((fun a => g σ_i + a) ⁻¹' B σ' v)).toReal ∂(piUnifShift (2 * k) W) := by
    intro σ_i σ'
    let S : Set (ℝ × (Fin (2 * k) → ℝ)) := {p | g σ_i + p.1 ∈ B σ' p.2}
    have hpre : {u : Fin N → ℝ | G_i i (eσ.symm (σ_i, σ')) u} =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin N => ℝ) i) ⁻¹' S := by
      ext u; simp only [Set.mem_setOf_eq, Set.mem_preimage, S, B, G_i, yOf, shiftedVec,
        Set.mem_inter_iff, Set.mem_Ioo, Set.mem_iInter,
        MeasurableEquiv.piFinSuccAbove_apply]
      have hi : eσ.symm (σ_i, σ') i = σ_i := by
        dsimp [eσ, Fin.insertNthEquiv]
        exact Fin.insertNth_apply_same (α := fun _ => Equiv.Perm (Fin m)) i σ_i σ'
      have hsr : ∀ r : Fin (2 * k), eσ.symm (σ_i, σ') (i.succAbove r) = σ' r := fun r => by
        dsimp [eσ, Fin.insertNthEquiv]
        exact Fin.insertNth_apply_succAbove (α := fun _ => Equiv.Perm (Fin m)) i σ_i σ' r
      have hcomp_eq : (shiftedVec g (eσ.symm (σ_i, σ')) u ∘ i.succAbove) =
          (fun r => g (σ' r) + ((Fin.insertNthEquiv (fun _ : Fin N => ℝ) i).symm u).2 r) := by
        funext r
        change g (eσ.symm (σ_i, σ') (i.succAbove r)) + u (i.succAbove r) =
          g (σ' r) + (Fin.removeNth i u) r
        rw [hsr r, Fin.removeNth_apply]
      have h1_eq : ((Fin.insertNthEquiv (fun _ : Fin N => ℝ) i).symm u).1 = u i := rfl
      rw [hcomp_eq, h1_eq, hi]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, ⟨h2, h3⟩⟩, h4⟩,
             fun ⟨⟨h1, ⟨h2, h3⟩⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
    have hSm : MeasurableSet S := by
      have hc1 : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => g σ_i + p.1) :=
        continuous_const.add continuous_fst
      have hcy : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => yOf σ' p.2) :=
        continuous_pi (fun r => continuous_const.add ((continuous_apply r).comp continuous_snd))
      have hlo : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => kthLo hk (yOf σ' p.2)) :=
        (continuous_kthLo hk).comp hcy
      have hhi : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => kthHi hk (yOf σ' p.2)) :=
        (continuous_kthHi hk).comp hcy
      have hS_eq : S =
          ({p | g σ_i + p.1 ∈ Set.Icc (θ - Δ) (θ + Δ)} ∩
           ({p | kthLo hk (yOf σ' p.2) < g σ_i + p.1} ∩ {p | g σ_i + p.1 < kthHi hk (yOf σ' p.2)})) ∩
          (⋂ r : Fin (2 * k), {p | 2 * (K : ℝ) + 1 < |yOf σ' p.2 r - (g σ_i + p.1)|}) := by
        ext p; simp only [S, B, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_iInter, Set.mem_inter_iff]
      rw [hS_eq]
      refine ((measurableSet_Icc.preimage hc1.measurable).inter
              ((measurableSet_lt hlo.measurable hc1.measurable).inter
               (measurableSet_lt hc1.measurable hhi.measurable))).inter ?_
      refine MeasurableSet.iInter (fun r => ?_)
      exact measurableSet_lt measurable_const
        (continuous_abs.comp (((continuous_apply r).comp hcy).sub hc1)).measurable
    rw [hpre]
    have hmeas : (piUnifShift N W)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin N => ℝ) i) ⁻¹' S) =
        ((unifShiftMeasure W).prod (piUnifShift (2 * k) W)) S := by
      simpa [piUnifShift] using hmp.measure_preimage hSm.nullMeasurableSet
    rw [hmeas, Measure.prod_apply_symm hSm]
    have hto := integral_toReal (μ := piUnifShift (2 * k) W)
      (measurable_measure_prodMk_right hSm).aemeasurable
      (Filter.Eventually.of_forall (fun v => measure_lt_top (unifShiftMeasure W) _))
    exact hto.symm
  -- Apply `retained_marks_set_lower_bound` pointwise in `(σ', v)` and integrate!
  have hinner : ∀ σ' : Fin (2 * k) → Equiv.Perm (Fin m),
      (r' - 2 * L * δ) *
        ((∑ σ_i : Equiv.Perm (Fin m),
          ((piUnifShift N W) {u | G_i i (eσ.symm (σ_i, σ')) u}).toReal) / (m.factorial : ℝ)) ≤
      (∑ σ_i : Equiv.Perm (Fin m),
        mk σ_i * ((piUnifShift N W) {u | G_i i (eσ.symm (σ_i, σ')) u}).toReal) / (m.factorial : ℝ) := by
    intro σ'
    simp_rw [hprob_fubini]
    have hint_σ : ∀ σ_i : Equiv.Perm (Fin m),
        Integrable (fun v : Fin (2 * k) → ℝ =>
          ((unifShiftMeasure W) ((fun a => g σ_i + a) ⁻¹' B σ' v)).toReal)
          (piUnifShift (2 * k) W) := by
      intro σ_i
      have hSm : MeasurableSet {p : ℝ × (Fin (2 * k) → ℝ) | g σ_i + p.1 ∈ B σ' p.2} := by
        have hc1 : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => g σ_i + p.1) :=
          continuous_const.add continuous_fst
        have hcy : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => yOf σ' p.2) :=
          continuous_pi (fun r => continuous_const.add ((continuous_apply r).comp continuous_snd))
        have hlo : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => kthLo hk (yOf σ' p.2)) :=
          (continuous_kthLo hk).comp hcy
        have hhi : Continuous (fun p : ℝ × (Fin (2 * k) → ℝ) => kthHi hk (yOf σ' p.2)) :=
          (continuous_kthHi hk).comp hcy
        have hS_eq : {p : ℝ × (Fin (2 * k) → ℝ) | g σ_i + p.1 ∈ B σ' p.2} =
            ({p | g σ_i + p.1 ∈ Set.Icc (θ - Δ) (θ + Δ)} ∩
             ({p | kthLo hk (yOf σ' p.2) < g σ_i + p.1} ∩ {p | g σ_i + p.1 < kthHi hk (yOf σ' p.2)})) ∩
            (⋂ r : Fin (2 * k), {p | 2 * (K : ℝ) + 1 < |yOf σ' p.2 r - (g σ_i + p.1)|}) := by
          ext p; simp only [B, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_iInter, Set.mem_inter_iff]
        rw [hS_eq]
        refine ((measurableSet_Icc.preimage hc1.measurable).inter
                ((measurableSet_lt hlo.measurable hc1.measurable).inter
                 (measurableSet_lt hc1.measurable hhi.measurable))).inter ?_
        refine MeasurableSet.iInter (fun r => ?_)
        exact measurableSet_lt measurable_const
          (continuous_abs.comp (((continuous_apply r).comp hcy).sub hc1)).measurable
      refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun v => ?_)
      · exact (Measurable.ennreal_toReal (measurable_measure_prodMk_right hSm)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    have hL_eq : (r' - 2 * L * δ) *
        ((∑ σ_i, ∫ v, ((unifShiftMeasure W) ((fun a => g σ_i + a) ⁻¹' B σ' v)).toReal ∂(piUnifShift (2 * k) W)) /
          (m.factorial : ℝ)) =
        ∫ v, (r' - 2 * L * δ) *
          ((∑ σ_i, ((unifShiftMeasure W) ((fun a => g σ_i + a) ⁻¹' B σ' v)).toReal) /
            (m.factorial : ℝ)) ∂(piUnifShift (2 * k) W) := by
      rw [← integral_finsetSum _ (fun σ_i _ => hint_σ σ_i), ← integral_div, ← integral_const_mul]
    have hR_eq : (∑ σ_i, mk σ_i *
          ∫ v, ((unifShiftMeasure W) ((fun a => g σ_i + a) ⁻¹' B σ' v)).toReal ∂(piUnifShift (2 * k) W)) /
          (m.factorial : ℝ) =
        ∫ v, (∑ σ_i, mk σ_i *
          ((unifShiftMeasure W) ((fun a => g σ_i + a) ⁻¹' B σ' v)).toReal) /
          (m.factorial : ℝ) ∂(piUnifShift (2 * k) W) := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ (fun σ_i _ => (hint_σ σ_i).const_mul _), ← integral_div]
    rw [hL_eq, hR_eq]
    refine integral_mono ?_ ?_ (fun v => retained_marks_set_lower_bound hW g mk hmk_nn hmk_le hbad (B σ' v) (hBm σ' v) (hBsub σ' v))
    · exact ((integrable_finsetSum _ (fun σ_i _ => hint_σ σ_i)).div_const _).const_mul _
    · exact (integrable_finsetSum _ (fun σ_i _ => (hint_σ σ_i).const_mul _)).div_const _
  -- Sum over `σ'`!
  have hsum_L : probPair m N W (G_i i) =
      (∑ σ' : Fin (2 * k) → Equiv.Perm (Fin m),
        (∑ σ_i : Equiv.Perm (Fin m),
          ((piUnifShift N W) {u | G_i i (eσ.symm (σ_i, σ')) u}).toReal) / (m.factorial : ℝ)) /
      ((m.factorial : ℝ) ^ (2 * k)) := by
    rw [probPair, ← Equiv.sum_comp eσ.symm, Fintype.sum_prod_type, Finset.sum_comm, hpow]
    simp_rw [← Finset.sum_div]; ring
  have hsum_R : (∑ σ : Fin N → Equiv.Perm (Fin m),
        mk (σ i) * ((piUnifShift N W) {u | G_i i σ u}).toReal) / ((m.factorial : ℝ) ^ N) =
      (∑ σ' : Fin (2 * k) → Equiv.Perm (Fin m),
        (∑ σ_i : Equiv.Perm (Fin m),
          mk σ_i * ((piUnifShift N W) {u | G_i i (eσ.symm (σ_i, σ')) u}).toReal) / (m.factorial : ℝ)) /
      ((m.factorial : ℝ) ^ (2 * k)) := by
    rw [← Equiv.sum_comp eσ.symm, Fintype.sum_prod_type, Finset.sum_comm, hpow]
    have hsi : ∀ σ_i σ', eσ.symm (σ_i, σ') i = σ_i := fun σ_i σ' => by simp [eσ]
    simp_rw [hsi, ← Finset.sum_div]; ring
  rw [hsum_L, hsum_R, mul_div_assoc', Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ' _ => hinner σ')) (by positivity)

/-! ### Deterministic freeness of median-sliced retained points -/

/-- When a realization `(σ, u)` has no ties at any vertex `x ∈ B_m`, the retained points
`(x, ⌊H_{i(x)}(x)⌋ + s)` (for `x` passing isolation `(8)` and `s ∈ M'(σ_{i(x)} x)`)
avoid every `Q ∈ Qs` under `prodLt`. -/
theorem retained_points_avoid_Qs {m K N : ℕ} (hN_pos : 0 < N)
    (Qs : List FinPoset)
    (h : Finset (Fin m) → ℤ) (hanti : ∀ x y, x ⊆ y → h y ≤ h x)
    (u_a : ℝ)
    (M' : Finset (Fin m) → Finset ℤ)
    (hM'_bound : ∀ x, ∀ s ∈ M' x, |s| ≤ (K : ℤ))
    (comp : ∀ Q ∈ Qs, Finset (Fin Q.n))
    (hcomp_ne : ∀ Q hQ, (comp Q hQ).Nonempty)
    (hcomp_conn : ∀ Q hQ, ∀ x ∈ comp Q hQ, ∀ y ∈ comp Q hQ, CompPath Q.lt x y)
    (hcomp_closed : ∀ Q hQ, ∀ x ∈ comp Q hQ, ∀ y : Fin Q.n, CompPath Q.lt x y → y ∈ comp Q hQ)
    (hcomp_abs : ∀ Q hQ, ¬ HasWeakCopyRel (fun (a b : comp Q hQ) => Q.lt a.val b.val) prodLt
      (fun p => (p.2 - h p.1) ∈ M' p.1))
    (σ : Fin N → Equiv.Perm (Fin m)) (u : Fin N → ℝ)
    (kept : Finset (Fin m) → Prop)
    (idx : Finset (Fin m) → Fin N)
    (hmed : ∀ x, kept x →
      let H (i : Fin N) := (h (x.image (σ i)) : ℝ) - u_a + u i
      (Finset.univ.filter (fun j => H j < H (idx x))).card = N / 2)
    (hiso : ∀ x, kept x →
      let H (i : Fin N) := (h (x.image (σ i)) : ℝ) - u_a + u i
      ∀ j : Fin N, j ≠ idx x → |H j - H (idx x)| > 2 * (K : ℝ) + 1) :
    let retained (p : Finset (Fin m) × ℤ) : Prop :=
      kept p.1 ∧
      let H_sel := (h (p.1.image (σ (idx p.1))) : ℝ) - u_a + u (idx p.1)
      (p.2 - ⌊H_sel⌋) ∈ M' (p.1.image (σ (idx p.1)))
    ∀ Q ∈ Qs, ¬ HasWeakCopyRel Q.lt prodLt retained := by
  intro retained Q hQ ⟨f, hfinj, hfmem, hflt⟩
  obtain ⟨root, hroot⟩ := hcomp_ne Q hQ
  -- Apply `omitConnected` to the absent connected component `comp Q hQ`!
  let β := {p : Finset (Fin m) × ℤ // retained p}
  let idxβ (p : β) : ℕ := (idx p.val.1).val
  have hagree : ∀ p q : β, prodLt p.val q.val → idxβ p = idxβ q := by
    intro ⟨⟨x, px⟩, hx_kept, hx_mem⟩ ⟨⟨y, py⟩, hy_kept, hy_mem⟩ hlt
    have hxy : x ⊆ y := hlt.1
    have hple : px ≤ py := hlt.2.1
    let Hu (n : ℕ) : ℤ :=
      if hn : n < N then ⌊(h (x.image (σ ⟨n, hn⟩)) : ℝ) - u_a + u ⟨n, hn⟩⌋ else 0
    let Hv (n : ℕ) : ℤ :=
      if hn : n < N then ⌊(h (y.image (σ ⟨n, hn⟩)) : ℝ) - u_a + u ⟨n, hn⟩⌋ else 0
    have hmono : ∀ n < N, Hv n ≤ Hu n := by
      intro n hn
      simp only [Hu, Hv, hn, ↓reduceDIte]
      apply Int.floor_mono
      have hsub : x.image (σ ⟨n, hn⟩) ⊆ y.image (σ ⟨n, hn⟩) := Finset.image_subset_image hxy
      have := hanti _ _ hsub
      have : (h (y.image (σ ⟨n, hn⟩)) : ℝ) ≤ (h (x.image (σ ⟨n, hn⟩)) : ℝ) := by exact_mod_cast this
      linarith
    have hs_b := abs_le.mp (hM'_bound _ _ hx_mem)
    have ht_b := abs_le.mp (hM'_bound _ _ hy_mem)
    have hrankU := below_floor_eq_of_isolated_median
      (fun j => (h (x.image (σ j)) : ℝ) - u_a + u j) (idx x) K (hmed x hx_kept) (hiso x hx_kept)
    have hrankV := below_floor_eq_of_isolated_median
      (fun j => (h (y.image (σ j)) : ℝ) - u_a + u j) (idx y) K (hmed y hy_kept) (hiso y hy_kept)
    have hHu_i : Hu (idx x).val = ⌊(h (x.image (σ (idx x))) : ℝ) - u_a + u (idx x)⌋ := by
      simp [Hu, (idx x).isLt]
    have hHv_j : Hv (idx y).val = ⌊(h (y.image (σ (idx y))) : ℝ) - u_a + u (idx y)⌋ := by
      simp [Hv, (idx y).isLt]
    refine sameIndex Hu Hv N (idx x).val (idx y).val K
      (px - Hu (idx x).val) (py - Hv (idx y).val)
      (idx x).isLt (idx y).isLt hmono
      (by rw [hHu_i]; exact hs_b.1)
      (by rw [hHv_j]; exact ht_b.2)
      (by linarith)
      (fun n hn hne => by
        have hne' : (⟨n, hn⟩ : Fin N) ≠ idx x := fun e => hne (congrArg Fin.val e)
        have hfl := floor_isolation (hiso x hx_kept ⟨n, hn⟩ hne')
        simpa [Hu, hn, (idx x).isLt] using hfl)
      (fun n hn hne => by
        have hne' : (⟨n, hn⟩ : Fin N) ≠ idx y := fun e => hne (congrArg Fin.val e)
        have hfl := floor_isolation (hiso y hy_kept ⟨n, hn⟩ hne')
        simpa [Hv, hn, (idx y).isLt] using hfl)
      (by positivity)
      (by rw [hHu_i, hHv_j, hrankU, hrankV])
  refine omitConnected (fun (a b : comp Q hQ) => Q.lt a.val b.val)
    (fun (p q : β) => prodLt p.val q.val)
    ⟨root, hroot⟩
    (fun x => by
      have hp := hcomp_conn Q hQ root hroot x.val x.property
      have hlift : ∀ {y : Fin Q.n} (p : CompPath Q.lt root y) (hy : y ∈ comp Q hQ),
          CompPath (fun (a b : comp Q hQ) => Q.lt a.val b.val) ⟨root, hroot⟩ ⟨y, hy⟩ := by
        intro y p
        induction p with
        | here => intro _; exact CompPath.here
        | @step y z p edge ih =>
          intro hz
          have hy : y ∈ comp Q hQ := hcomp_closed Q hQ z hz y (CompPath.step CompPath.here edge.symm)
          exact CompPath.step (ih hy) edge
      exact hlift hp x.property)
    idxβ hagree
    (fun i g hginj hglt hgidx => by
      by_cases hi : i < N
      · let i₀ : Fin N := ⟨i, hi⟩
        let shift : ℤ := ⌊u i₀ - u_a⌋
        let mapPt (p : β) : Finset (Fin m) × ℤ := (p.val.1.image (σ i₀), p.val.2 - shift)
        apply hcomp_abs Q hQ
        refine ⟨fun a => mapPt (g a), ?_, ?_, ?_⟩
        · intro a b hab
          apply hginj
          have h1 := congrArg Prod.fst hab
          have h2 := congrArg Prod.snd hab
          have hx_eq : (g a).val.1 = (g b).val.1 := by
            have := congrArg (fun S => S.image (σ i₀).symm) h1
            dsimp [mapPt] at this
            simpa [Finset.image_image, Function.comp_def] using this
          have ht_eq : (g a).val.2 = (g b).val.2 := by dsimp [mapPt] at h2; omega
          exact Subtype.ext (Prod.ext hx_eq ht_eq)
        · intro a
          have hidxa : idx (g a).val.1 = i₀ := Fin.ext (hgidx a)
          have hmem := (g a).property.2
          dsimp only at hmem
          rw [hidxa] at hmem
          have hfl : ⌊(h ((g a).val.1.image (σ i₀)) : ℝ) - u_a + u i₀⌋ =
              h ((g a).val.1.image (σ i₀)) + shift := by
            have heq : (h ((g a).val.1.image (σ i₀)) : ℝ) - u_a + u i₀ =
                (h ((g a).val.1.image (σ i₀)) : ℝ) + (u i₀ - u_a) := by ring
            rw [heq]
            exact floor_int_add_real (h ((g a).val.1.image (σ i₀))) (u i₀ - u_a)
          rw [hfl] at hmem
          dsimp [mapPt]
          have : (g a).val.2 - shift - h ((g a).val.1.image (σ i₀)) =
              (g a).val.2 - (h ((g a).val.1.image (σ i₀)) + shift) := by ring
          rwa [this]
        · intro a b hab
          have hlt := hglt a b hab
          refine ⟨Finset.image_subset_image hlt.1, by have := hlt.2.1; dsimp [mapPt]; omega, ?_⟩
          intro heq
          apply hlt.2.2
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          have hx_eq : (g a).val.1 = (g b).val.1 := by
            have := congrArg (fun S => S.image (σ i₀).symm) h1
            dsimp [mapPt] at this
            simpa [Finset.image_image, Function.comp_def] using this
          exact Prod.ext hx_eq (by dsimp [mapPt] at h2; omega)
      · have h0 := hgidx ⟨root, hroot⟩
        exact hi (h0 ▸ (idx (g ⟨root, hroot⟩).val.1).isLt))
    (fun a => ⟨f a.val, hfmem a.val⟩)
    (fun a b hab => Subtype.ext (hfinj (congrArg Subtype.val hab)))
    (fun a b hab => hflt a.val b.val hab)

end PosetConvergence
