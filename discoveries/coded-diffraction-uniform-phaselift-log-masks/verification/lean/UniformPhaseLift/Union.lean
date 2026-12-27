import UniformPhaseLift.Sums
import UniformPhaseLift.Grid

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace UniformPhaseLift

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
  {v : X → ℂ} {M ε : ℝ} {κ : ℂ} {L n : ℕ}

lemma eta_nonneg_part (z : Fin n → ℂ) (i : ℕ) (hM : 0 ≤ M) (hε : 0 < ε) :
    M ^ 4 * ∑ j ∈ J z i, ‖z j‖ ^ 4 + √(∑ j ∈ J z i, ‖z j‖ ^ 4) ≤ eta M ε L z i := by
  unfold eta
  have := pm_nonneg z i
  have : 0 ≤ M * (ε * pm z i + 1 / (ε * L)) := by positivity
  linarith

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
lemma mean_level (h : Law ν v M κ) (hκ : Even n → κ = 0) (hL : 0 < L) (hn : 0 < n) (hε : 0 < ε)
    (z : Fin n → ℂ) (i : ℕ) :
    |∫ x, cav (L := L) v z (lev z (i + 1)) x ∂(P (Fin L × Fin n) ν)
        - Real.exp (-(pm z i) / 4) * ∫ x, cav v z (lev z i) x ∂(P (Fin L × Fin n) ν)| ≤ eta M ε L z i := by
  have hm := measurable_cav (L := L) h.meas z
  have hb : ∀ A, Bdd (cav (L := L) v z A) := fun A => ⟨1, fun x => abs_cav_le _ _ _⟩
  rw [← integral_merge ν (blk L (J z i)) (hm _) (hb _), ← integral_const_mul, ← integral_sub]
  · refine abs_integral_le_of_bdd fun y => ?_
    rw [← lev_succ]
    exact (mean_block h hκ hL hn z (lev_disj z i) y).trans
      (eta_nonneg_part z i (zero_le_one.trans h.one_le) hε)
  · have h2 : Measurable fun p : (Fin L × Fin n → X) × (Fin L × Fin n → X) =>
        cav v z (lev z (i + 1)) (merge (blk L (J z i)) p.1 p.2) := (hm _).comp (measurable_merge _)
    exact integrable_of_bdd (h2.stronglyMeasurable.integral_prod_right').measurable
      ⟨1, fun x => abs_integral_le_of_bdd fun _ => abs_cav_le _ _ _⟩
  · exact (integrable_of_bdd (hm _) (hb _)).const_mul _

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
lemma mean_chain (h : Law ν v M κ) (hκ : Even n → κ = 0) (hL : 0 < L) (hn : 0 < n) (hε : 0 < ε)
    (z : Fin n → ℂ) (i0 K : ℕ) :
    |∫ x, cav (L := L) v z (lev z (i0 + K)) x ∂(P (Fin L × Fin n) ν)
        - Real.exp (-(∑ i ∈ Finset.range K, pm z (i0 + i)) / 4)
          * ∫ x, cav v z (lev z i0) x ∂(P (Fin L × Fin n) ν)|
      ≤ ∑ i ∈ Finset.range K, eta M ε L z (i0 + i) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    set Q := ∑ i ∈ Finset.range k, pm z (i0 + i)
    set m0 := ∫ x, cav (L := L) v z (lev z i0) x ∂(P (Fin L × Fin n) ν)
    have e : Real.exp (-(Q + pm z (i0 + k)) / 4) = Real.exp (-(pm z (i0 + k)) / 4) * Real.exp (-Q / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (-(pm z (i0 + k)) / 4) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [pm_nonneg z (i0 + k)])
    have hc := mean_level (ε := ε) h hκ hL hn hε z (i0 + k)
    have h2 : |Real.exp (-(pm z (i0 + k)) / 4) * ∫ x, cav (L := L) v z (lev z (i0 + k)) x ∂(P (Fin L × Fin n) ν)
        - Real.exp (-(Q + pm z (i0 + k)) / 4) * m0|
        ≤ ∑ i ∈ Finset.range k, eta M ε L z (i0 + i) := by
      rw [e, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans ih
    have := abs_sub_le (∫ x, cav (L := L) v z (lev z (i0 + k + 1)) x ∂(P (Fin L × Fin n) ν))
      (Real.exp (-(pm z (i0 + k)) / 4) * ∫ x, cav (L := L) v z (lev z (i0 + k)) x ∂(P (Fin L × Fin n) ν))
      (Real.exp (-(Q + pm z (i0 + k)) / 4) * m0)
    rw [← add_assoc i0 k 1]
    linarith

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
lemma cav_conc (h : Law ν v M κ) (hL : 0 < L) (z : Fin n → ℂ) (A : Finset (Fin n)) {V t : ℝ}
    (hV0 : 0 < V) (ht : 0 ≤ t) (hV : 4 * M ^ 2 * (∑ j ∈ A, ‖z j‖ ^ 2) / L ≤ V) :
    P (Fin L × Fin n) ν {x | t ≤ |cav v z A x - ∫ x', cav v z A x' ∂(P (Fin L × Fin n) ν)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / V)) := by
  obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure (P (Fin L × Fin n) ν)
  have := cav_block_conc h hL z A A subset_rfl y hV0 ht hV
  have e : ∀ x, cav v z A (merge (blk L A) y x) = cav v z A x := fun x =>
    cav_congr (fun _ _ => rfl) fun l j hj => merge_mem (mem_blk.2 hj)
  simpa only [e] using this

/-- The support. -/
noncomputable def supp (z : Fin n → ℂ) : Finset (Fin n) := Finset.univ.filter fun j => z j ≠ 0

omit [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
lemma cav_univ {z : Fin n → ℂ} {A : Finset (Fin n)} (hA : supp z ⊆ A) (x : Fin L × Fin n → X) :
    cav v z Finset.univ x = cav v z A x := by
  have hS : ∀ l k, S v z Finset.univ x l k = S v z A x l k := by
    intro l k
    unfold S
    refine (Finset.sum_subset (Finset.subset_univ A) fun j _ hj => ?_).symm
    have : z j = 0 := by
      by_contra h
      exact hj (hA (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    simp [this]
  unfold cav; simp only [hS]

/-- Truncation to a level set. -/
noncomputable def tr (z : Fin n → ℂ) (i : ℕ) : Fin n → ℂ := fun j => if j ∈ lev z i then z j else 0

lemma lev_tr (z : Fin n → ℂ) {i i' : ℕ} (h : i' ≤ i) : lev (tr z i) i' = lev z i' := by
  ext j
  by_cases hj : j ∈ lev z i
  · simp only [mem_lev, tr, hj, ite_true]
  · have h1 : j ∉ lev z i' := fun h' => hj (lev_mono z h h')
    simp only [h1, iff_false]
    simp only [mem_lev, tr, hj, ite_false, norm_zero, not_lt]
    exact (le_of_eq (zero_pow two_ne_zero)).trans (pow_nonneg (by norm_num) _)

lemma supp_tr (z : Fin n → ℂ) (i : ℕ) : supp (tr z i) = lev z i := by
  ext j
  simp only [supp, tr, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, ite_eq_right_iff, not_forall,
    exists_prop, and_iff_left_iff_imp]
  intro h h0
  rw [mem_lev, h0] at h
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  exact absurd h (not_lt.2 (pow_nonneg (by norm_num) _))

lemma tr_mass {z : Fin n → ℂ} {ρ : ℝ} (hz : ∑ j, ‖z j‖ ^ 2 ≤ ρ) (i : ℕ) : ∑ j, ‖tr z i j‖ ^ 2 ≤ ρ := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans hz
  unfold tr; split_ifs
  · exact le_rfl
  · simp

lemma card_lev_le {z : Fin n → ℂ} {ρ : ℝ} (hz : ∑ j, ‖z j‖ ^ 2 ≤ ρ) (i : ℕ) :
    ((lev z i).card : ℝ) ≤ ρ * 2 ^ i := by
  have h1 : ((lev z i).card : ℝ) * (1 / 2 : ℝ) ^ i ≤ ρ := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ (fun j => ‖z j‖ ^ 2) _ fun j hj => (mem_lev.1 hj).le).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity).trans hz
  have h2 : (2 : ℝ) ^ i * (1 / 2) ^ i = 1 := by rw [← mul_pow]; norm_num
  calc ((lev z i).card : ℝ) = ((lev z i).card : ℝ) * (1 / 2) ^ i * 2 ^ i := by
        rw [mul_assoc, mul_comm ((1 / 2 : ℝ) ^ i), h2, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **Union bound over all signals.** Outside one small event, every grid vector admits a full chain and its
coarse part is concentrated. -/
theorem union_chains (hlaw : Law ν v M κ) (hv : Continuous v) (hκ : Even n → κ = 0) (hL : 0 < L)
    (hn : 0 < n) (hε : 0 < ε) {ρ b c δ : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ) (G : Finset ℂ) (h0 : (0 : ℂ) ∈ G)
    (hb : (G.card : ℝ) * Real.exp (-b) * n ≤ 1) (hb0 : 0 ≤ b) (hc : 1 ≤ c) (i0 K : ℕ)
    (hbase : ∀ N : ℕ, (N : ℝ) ≤ ρ * 2 ^ i0 →
      2 * Real.exp (-2 * δ ^ 2 / (4 * M ^ 2 * ρ / L)) ≤ Real.exp (-(b * N + c))) :
    ∃ B : Set (Fin L × Fin n → X), MeasurableSet B ∧
      P (Fin L × Fin n) ν B ≤ ENNReal.ofReal (3 * (K + 1) * Real.exp (-c)) ∧
      ∀ d ∉ B, ∀ z : Fin n → ℂ, (∀ j, z j ∈ G) → ∑ j, ‖z j‖ ^ 2 ≤ ρ →
        |cav v z (lev z i0) d - ∫ x, cav (L := L) v z (lev z i0) x ∂(P (Fin L × Fin n) ν)| ≤ δ ∧
        ∃ d', Chain v M ε (fun N => b * N + c) i0 z K d d' := by
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hlaw.one_le
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set h : ℕ → ℝ := fun N => b * N + c with hh
  have hh1 : ∀ N, 1 ≤ h N := fun N => by simp only [hh]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
  set GV := (Fintype.piFinset (fun _ : Fin n => G)).filter fun z => ∑ j, ‖z j‖ ^ 2 ≤ ρ with hGV
  set B0 : (Fin n → ℂ) → Set (Fin L × Fin n → X) := fun z => {d | supp z = lev z i0 ∧
    δ ≤ |cav v z (lev z i0) d - ∫ x, cav (L := L) v z (lev z i0) x ∂(P (Fin L × Fin n) ν)|} with hB0
  set B1 : (Fin n → ℂ) → ℕ → Set (Fin L × Fin n → X) := fun z k => {d | supp z = lev z (i0 + k + 1) ∧
    (∃ d', Chain v M ε h i0 z k d d') ∧ ¬ ∃ d', Chain v M ε h i0 z (k + 1) d d'} with hB1
  set B := ⋃ z ∈ GV, (B0 z ∪ ⋃ k ∈ Finset.range K, B1 z k) with hB
  have hP0 : ∀ z ∈ GV, P (Fin L × Fin n) ν (B0 z) ≤ ENNReal.ofReal (Real.exp (-h (supp z).card)) := by
    intro z hz
    have hzρ := (Finset.mem_filter.1 hz).2
    by_cases hs : supp z = lev z i0
    · refine (measure_mono (show B0 z ⊆ {d | δ ≤ |cav v z (lev z i0) d
          - ∫ x, cav (L := L) v z (lev z i0) x ∂(P (Fin L × Fin n) ν)|} from fun d hd => hd.2)).trans ((cav_conc hlaw hL z (lev z i0)
        (V := 4 * M ^ 2 * ρ / L) (by positivity) hδ ?_).trans ?_)
      · have : ∑ j ∈ lev z i0, ‖z j‖ ^ 2 ≤ ρ :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity).trans hzρ
        gcongr
      · refine ENNReal.ofReal_le_ofReal ?_
        rw [hs]; exact hbase _ (card_lev_le hzρ i0)
    · have : B0 z = ∅ := by ext d; simp [hB0, hs]
      rw [this, measure_empty]; exact zero_le
  have hP1 : ∀ z k, P (Fin L × Fin n) ν (B1 z k) ≤ ENNReal.ofReal (Real.exp (-h (supp z).card)) := by
    intro z k
    by_cases hs : supp z = lev z (i0 + k + 1)
    · rw [hs]
      exact (measure_mono (show B1 z k ⊆ {d | (∃ d', Chain v M ε h i0 z k d d') ∧
        ¬ ∃ d', Chain v M ε h i0 z (k + 1) d d'} from fun d hd => hd.2)).trans (chain_step hlaw hv hκ hL hn hε k (hh1 _))
    · have : B1 z k = ∅ := by ext d; simp [hB1, hs]
      rw [this, measure_empty]; exact zero_le
  have hPz : ∀ z ∈ GV, P (Fin L × Fin n) ν (B0 z ∪ ⋃ k ∈ Finset.range K, B1 z k)
      ≤ ENNReal.ofReal ((K + 1) * Real.exp (-h (supp z).card)) := by
    intro z hz
    refine (measure_union_le _ _).trans ?_
    have h1 : P (Fin L × Fin n) ν (⋃ k ∈ Finset.range K, B1 z k)
        ≤ ENNReal.ofReal (K * Real.exp (-h (supp z).card)) := by
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ => hP1 z k).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    refine (add_le_add (hP0 z hz) h1).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hPB : P (Fin L × Fin n) ν B ≤ ENNReal.ofReal (3 * (K + 1) * Real.exp (-c)) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hPz).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ z ∈ GV, Real.exp (-h (supp z).card) ≤ 3 * Real.exp (-c) := by
      have h3 : ∀ z : Fin n → ℂ, Real.exp (-h (supp z).card)
          = Real.exp (-b * ((supp z).card : ℝ)) * Real.exp (-c) := by
        intro z; rw [← Real.exp_add]; congr 1; simp only [hh]; ring
      simp_rw [h3]
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
        positivity).trans (sum_weights n G h0 hb)
    calc _ ≤ ((K : ℝ) + 1) * (3 * Real.exp (-c)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  obtain ⟨B', hBB', hB'm, hB'P⟩ := exists_measurable_superset (P (Fin L × Fin n) ν) B
  refine ⟨B', hB'm, hB'P.trans_le hPB, fun d hd z hzG hzρ => ?_⟩
  have hdB : d ∉ B := fun h' => hd (hBB' h')
  simp only [hB, mem_iUnion, mem_union, not_exists, not_or] at hdB
  have htr : ∀ i, tr z i ∈ GV := by
    intro i
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, tr_mass hzρ i⟩
    unfold tr; split_ifs
    · exact hzG j
    · exact h0
  have hzt : ∀ i, ∀ j ∈ lev z i, z j = tr z i j := fun i j hj => by simp only [tr, hj, ite_true]
  constructor
  · have h1 := (hdB _ (htr i0)).1
    simp only [hB0, mem_ofPred_eq, not_and, not_le] at h1
    have h2 := h1 (by rw [supp_tr, lev_tr z le_rfl])
    have h3 : ∀ x, cav (L := L) v (tr z i0) (lev (tr z i0) i0) x = cav v z (lev z i0) x := by
      intro x
      rw [lev_tr z le_rfl]
      exact cav_congr (fun j hj => (hzt i0 j hj).symm) fun _ _ _ => rfl
    simp only [h3] at h2
    exact h2.le
  · have key : ∀ k ≤ K, ∃ d', Chain v M ε h i0 z k d d' := by
      intro k
      induction k with
      | zero => intro _; exact ⟨d, rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨d1, hd1⟩ := ih (by omega)
        have h1 := (hdB _ (htr (i0 + k + 1))).2 k (Finset.mem_range.2 (by omega))
        simp only [hB1, mem_ofPred_eq, not_and, not_not] at h1
        have h2 := h1 (by rw [supp_tr, lev_tr z le_rfl]) ⟨d1, hd1.congr
          (fun i hi => (lev_tr z (by omega)).symm)
          (fun j hj => hzt _ j (lev_mono z (by omega) hj))⟩
        obtain ⟨d2, hd2⟩ := h2
        refine ⟨d2, hd2.congr (fun i hi => lev_tr z (by omega)) fun j hj => ?_⟩
        have hj' : j ∈ lev z (i0 + k + 1) := by
          have := lev_tr z (i := i0 + k + 1) (i' := i0 + (k + 1)) (by omega)
          rw [this] at hj; exact hj
        exact (hzt _ j hj').symm
    exact key K le_rfl

omit [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- A full chain and a concentrated coarse part force the average to be close to its mean. -/
lemma close_of_chain (hlaw : Law ν v M κ) (hκ : Even n → κ = 0) (hL : 0 < L) (hn : 0 < n) (hε : 0 < ε)
    {h : ℕ → ℝ} {i0 K : ℕ} {z : Fin n → ℂ} (hs : supp z ⊆ lev z (i0 + K)) {d d' : Fin L × Fin n → X}
    (hc : Chain v M ε h i0 z K d d') {δ e η : ℝ}
    (h0 : |cav v z (lev z i0) d - ∫ x, cav (L := L) v z (lev z i0) x ∂(P (Fin L × Fin n) ν)| ≤ δ)
    (hη : ∑ i ∈ Finset.range K, eta M ε L z (i0 + i) ≤ η)
    (he : ∑ i ∈ Finset.range K, 4 * M ^ 2 * (1 / 2) ^ (i0 + i) * Rb h L z (i0 + i) ≤ e * L) :
    |cav v z Finset.univ d - ∫ x, cav (L := L) v z Finset.univ x ∂(P (Fin L × Fin n) ν)|
      ≤ √e + 2 * η + δ := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  simp_rw [cav_univ (v := v) (L := L) hs]
  have h1 := hc.cav_close
  have h2 := mean_chain (L := L) hlaw hκ hL hn hε z i0 K
  have h3 : |cav v z (lev z (i0 + K)) d - cav v z (lev z (i0 + K)) d'| ≤ √e := by
    refine (cav_sub_le hL hn z _ d d').trans (Real.sqrt_le_sqrt ?_)
    rw [div_le_iff₀ hLr]
    refine le_trans ?_ ((hc.energy (zero_le_one.trans hlaw.one_le) hlaw.bd).trans he)
    unfold En
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => by positivity
  set g := Real.exp (-(∑ i ∈ Finset.range K, pm z (i0 + i)) / 4)
  have hg : g ≤ 1 := Real.exp_le_one_iff.2 (by
    have := Finset.sum_nonneg (s := Finset.range K) fun i _ => pm_nonneg z (i0 + i)
    linarith)
  have hg0 : 0 < g := Real.exp_pos _
  have h4 : |g * cav v z (lev z i0) d - g * ∫ x, cav (L := L) v z (lev z i0) x ∂(P (Fin L × Fin n) ν)| ≤ δ := by
    rw [← mul_sub, abs_mul, abs_of_pos hg0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hg).trans h0
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end UniformPhaseLift
