import UniformPhaseLift.Block
import UniformPhaseLift.Hamming

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace UniformPhaseLift

variable {n : ℕ}

/-- Coordinates whose squared modulus exceeds `2^{-i}`. -/
noncomputable def lev (z : Fin n → ℂ) (i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => (1 / 2 : ℝ) ^ i < ‖z j‖ ^ 2

lemma mem_lev {z : Fin n → ℂ} {i : ℕ} {j : Fin n} : j ∈ lev z i ↔ (1 / 2 : ℝ) ^ i < ‖z j‖ ^ 2 := by
  simp [lev]

lemma lev_mono (z : Fin n → ℂ) {i i' : ℕ} (h : i ≤ i') : lev z i ⊆ lev z i' := by
  intro j hj
  rw [mem_lev] at hj ⊢
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans_lt hj

/-- The `i`-th dyadic block. -/
noncomputable def J (z : Fin n → ℂ) (i : ℕ) : Finset (Fin n) := lev z (i + 1) \ lev z i

lemma lev_disj (z : Fin n → ℂ) (i : ℕ) : Disjoint (lev z i) (J z i) := Finset.disjoint_sdiff

lemma lev_succ (z : Fin n → ℂ) (i : ℕ) : lev z i ∪ J z i = lev z (i + 1) :=
  Finset.union_sdiff_of_subset (lev_mono z (Nat.le_succ i))

lemma sq_le_of_mem_J {z : Fin n → ℂ} {i : ℕ} {j : Fin n} (h : j ∈ J z i) : ‖z j‖ ^ 2 ≤ (1 / 2 : ℝ) ^ i := by
  have := (Finset.mem_sdiff.1 h).2
  rw [mem_lev, not_lt] at this; exact this

lemma lt_sq_of_mem_J {z : Fin n → ℂ} {i : ℕ} {j : Fin n} (h : j ∈ J z i) :
    (1 / 2 : ℝ) ^ (i + 1) < ‖z j‖ ^ 2 := mem_lev.1 (Finset.mem_sdiff.1 h).1

/-- Mass of a block. -/
noncomputable def pm (z : Fin n → ℂ) (i : ℕ) : ℝ := ∑ j ∈ J z i, ‖z j‖ ^ 2

lemma pm_nonneg (z : Fin n → ℂ) (i : ℕ) : 0 ≤ pm z i := Finset.sum_nonneg fun _ _ => by positivity

/-- Allowed deviation at a block. -/
noncomputable def eta (M ε : ℝ) (L : ℕ) (z : Fin n → ℂ) (i : ℕ) : ℝ :=
  M ^ 4 * ∑ j ∈ J z i, ‖z j‖ ^ 4 + √(∑ j ∈ J z i, ‖z j‖ ^ 4) + M * (ε * pm z i + 1 / (ε * L))

/-- Upper bound for the number of entries in a block. -/
noncomputable def Vb (L : ℕ) (z : Fin n → ℂ) (i : ℕ) : ℝ :=
  L * (2 ^ (i + 1) * (pm z i + (1 / 2) ^ i))

/-- Allowed Hamming distance at a block. -/
noncomputable def Rb (h : ℕ → ℝ) (L : ℕ) (z : Fin n → ℂ) (i : ℕ) : ℝ :=
  2 * √(Vb L z i * h (lev z (i + 1)).card)

lemma card_J_le (z : Fin n → ℂ) (i : ℕ) : ((J z i).card : ℝ) ≤ 2 ^ (i + 1) * pm z i := by
  have h1 : ((J z i).card : ℝ) * (1 / 2 : ℝ) ^ (i + 1) ≤ pm z i := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun j hj => (lt_sq_of_mem_J hj).le
  have h2 : (2 : ℝ) ^ (i + 1) * (1 / 2) ^ (i + 1) = 1 := by rw [← mul_pow]; norm_num
  calc ((J z i).card : ℝ) = 2 ^ (i + 1) * (((J z i).card : ℝ) * (1 / 2) ^ (i + 1)) := by
        rw [mul_left_comm, h2, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

variable {X : Type*} {v : X → ℂ} {M ε : ℝ} {κ : ℂ} {L : ℕ}

/-- `Chain k d d'`: `d'` arises from `d` by modifying the blocks `i0, …, i0 + k - 1` so that every step follows
the Gaussian prediction, with a controlled number of changes per block. -/
def Chain (v : X → ℂ) (M ε : ℝ) (h : ℕ → ℝ) (i0 : ℕ) (z : Fin n → ℂ) :
    ℕ → (Fin L × Fin n → X) → (Fin L × Fin n → X) → Prop
  | 0, d, d' => d' = d
  | k + 1, d, d' => ∃ y, Chain v M ε h i0 z k d y ∧ (∀ p, p.2 ∉ J z (i0 + k) → d' p = y p) ∧
      |cav v z (lev z (i0 + k + 1)) d' - Real.exp (-(pm z (i0 + k)) / 4) * cav v z (lev z (i0 + k)) y|
        ≤ eta M ε L z (i0 + k) ∧
      (ndiff (blk L (J z (i0 + k))) d d' : ℝ) ≤ Rb h L z (i0 + k)

variable {h : ℕ → ℝ} {i0 : ℕ} {z : Fin n → ℂ}

lemma Chain.cav_close : ∀ {k : ℕ} {d d' : Fin L × Fin n → X}, Chain v M ε h i0 z k d d' →
    |cav v z (lev z (i0 + k)) d'
        - Real.exp (-(∑ i ∈ Finset.range k, pm z (i0 + i)) / 4) * cav v z (lev z i0) d|
      ≤ ∑ i ∈ Finset.range k, eta M ε L z (i0 + i)
  | 0, d, d', hc => by
    have : d' = d := hc
    subst this; simp
  | k + 1, d, d', ⟨y, hy, _, hc, _⟩ => by
    have ih := hy.cav_close
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    set Q := ∑ i ∈ Finset.range k, pm z (i0 + i)
    have e : Real.exp (-(Q + pm z (i0 + k)) / 4) = Real.exp (-(pm z (i0 + k)) / 4) * Real.exp (-Q / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (-(pm z (i0 + k)) / 4) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [pm_nonneg z (i0 + k)])
    have h2 : |Real.exp (-(pm z (i0 + k)) / 4) * cav v z (lev z (i0 + k)) y
        - Real.exp (-(Q + pm z (i0 + k)) / 4) * cav v z (lev z i0) d|
        ≤ ∑ i ∈ Finset.range k, eta M ε L z (i0 + i) := by
      rw [e, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans ih
    have := abs_sub_le (cav v z (lev z (i0 + k + 1)) d')
      (Real.exp (-(pm z (i0 + k)) / 4) * cav v z (lev z (i0 + k)) y)
      (Real.exp (-(Q + pm z (i0 + k)) / 4) * cav v z (lev z i0) d)
    rw [← add_assoc i0 k 1]
    linarith

/-- Energy of the modification. -/
noncomputable def En (v : X → ℂ) (z : Fin n → ℂ) (d d' : Fin L × Fin n → X) : ℝ :=
  ∑ p, ‖v (d p) - v (d' p)‖ ^ 2 * ‖z p.2‖ ^ 2

lemma Chain.energy (hM : 0 ≤ M) (hv : ∀ x, ‖v x‖ ≤ M) :
    ∀ {k : ℕ} {d d' : Fin L × Fin n → X}, Chain v M ε h i0 z k d d' →
      En v z d d' ≤ ∑ i ∈ Finset.range k, 4 * M ^ 2 * (1 / 2) ^ (i0 + i) * Rb h L z (i0 + i)
  | 0, d, d', hc => by
    have : d' = d := hc
    subst this; simp [En]
  | k + 1, d, d', ⟨y, hy, hoff, _, hR⟩ => by
    classical
    have ih := hy.energy hM hv
    rw [Finset.sum_range_succ]
    set T := blk L (J z (i0 + k))
    have h1 : En v z d d' ≤ En v z d y
        + ∑ p ∈ T.filter (fun p => d p ≠ d' p), 4 * M ^ 2 * (1 / 2 : ℝ) ^ (i0 + k) := by
      unfold En
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => p ∈ T ∧ d p ≠ d' p), add_comm]
      refine add_le_add ?_ ?_
      · refine le_trans (Finset.sum_le_sum (g := fun p => ‖v (d p) - v (y p)‖ ^ 2 * ‖z p.2‖ ^ 2)
          fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hp
        by_cases hpT : p ∈ T
        · rw [← hp hpT]; simp; positivity
        · rw [hoff p (fun h' => hpT (mem_blk.2 h'))]
      · have : Finset.univ.filter (fun p => p ∈ T ∧ d p ≠ d' p) = T.filter (fun p => d p ≠ d' p) := by
          ext p; simp
        rw [this]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpJ := mem_blk.1 (Finset.mem_filter.1 hp).1
        have h2 : ‖v (d p) - v (d' p)‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [hv (d p), hv (d' p)])
        have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        calc _ ≤ (2 * M) ^ 2 * (1 / 2 : ℝ) ^ (i0 + k) :=
              mul_le_mul h3 (sq_le_of_mem_J hpJ) (by positivity) (by positivity)
          _ = _ := by ring
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h4 : ((T.filter (fun p => d p ≠ d' p)).card : ℝ) ≤ Rb h L z (i0 + k) := by
      refine le_trans (le_of_eq ?_) hR
      unfold ndiff; congr
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 4 * M ^ 2 * (1 / 2 : ℝ) ^ (i0 + k) by positivity)
    linarith

/-- The chain depends on `z` only through the levels involved. -/
lemma Chain.congr {z z' : Fin n → ℂ} : ∀ {k : ℕ}, (∀ i ≤ i0 + k, lev z i = lev z' i) →
    (∀ j ∈ lev z (i0 + k), z j = z' j) → ∀ {d d' : Fin L × Fin n → X},
    Chain v M ε h i0 z k d d' → Chain v M ε h i0 z' k d d'
  | 0, _, _, d, d', hc => hc
  | k + 1, hl, hz, d, d', ⟨y, hy, hoff, hc, hR⟩ => by
    have hJ : J z (i0 + k) = J z' (i0 + k) := by
      unfold J; rw [hl (i0 + k + 1) le_rfl, hl (i0 + k) (by omega)]
    have hzJ : ∀ j ∈ J z (i0 + k), z j = z' j := fun j hj => hz j (Finset.mem_sdiff.1 hj).1
    have hp : pm z (i0 + k) = pm z' (i0 + k) := by
      unfold pm; rw [← hJ]; exact Finset.sum_congr rfl fun j hj => by rw [hzJ j hj]
    have h4 : ∑ j ∈ J z (i0 + k), ‖z j‖ ^ 4 = ∑ j ∈ J z' (i0 + k), ‖z' j‖ ^ 4 := by
      rw [← hJ]; exact Finset.sum_congr rfl fun j hj => by rw [hzJ j hj]
    refine ⟨y, hy.congr (fun i hi => hl i (by omega))
      (fun j hj => hz j (lev_mono z (by omega) hj)), ?_, ?_, ?_⟩
    · rw [← hJ]; exact hoff
    · rw [← hp, ← hl (i0 + k + 1) le_rfl, ← hl (i0 + k) (by omega)]
      rw [← cav_congr (z := z) (A := lev z (i0 + k + 1)) (x := d') hz (fun _ _ _ => rfl),
        ← cav_congr (z := z) (x := y) (fun j hj => hz j (lev_mono z (by omega) hj)) (fun _ _ _ => rfl)]
      unfold eta at hc ⊢
      rw [← h4, ← hp]; exact hc
    · unfold Rb Vb at hR ⊢
      rw [← hJ, ← hp, ← hl (i0 + k + 1) le_rfl]; exact hR

lemma merge_merge {ι : Type*} [DecidableEq ι] (T : Finset ι) (w x x' : ι → X) :
    merge T (merge T w x) x' = merge T w x' := by
  ext i; by_cases hi : i ∈ T <;> simp [hi]

lemma ndiff_congr {ι : Type*} {T : Finset ι} {x x' a a' : ι → X} (hx : ∀ i ∈ T, x i = x' i)
    (ha : ∀ i ∈ T, a i = a' i) : ndiff T x a = ndiff T x' a' := by
  classical
  unfold ndiff
  congr 1
  exact Finset.filter_congr fun i hi => by rw [hx i hi, ha i hi]

/-- Resampling coordinates outside the levels involved preserves chains. -/
lemma Chain.resample (T : Finset (Fin L × Fin n)) (x : Fin L × Fin n → X) :
    ∀ {k : ℕ}, (∀ p ∈ T, p.2 ∉ lev z (i0 + k)) → ∀ {d d' : Fin L × Fin n → X},
      Chain v M ε h i0 z k d d' → Chain v M ε h i0 z k (merge T d x) (merge T d' x)
  | 0, _, d, d', hc => by
    have : d' = d := hc
    subst this; rfl
  | k + 1, hT, d, d', ⟨y, hy, hoff, hc, hR⟩ => by
    have hT' : ∀ p ∈ T, p.2 ∉ lev z (i0 + k) := fun p hp h' => hT p hp (lev_mono z (by omega) h')
    have hcav : ∀ {A : Finset (Fin n)} (w : Fin L × Fin n → X), (∀ p ∈ T, p.2 ∉ A) →
        cav v z A (merge T w x) = cav v z A w := by
      intro A w hA
      exact cav_congr (fun _ _ => rfl) fun l j hj => merge_not_mem fun hp => hA _ hp hj
    refine ⟨merge T y x, hy.resample T x hT', ?_, ?_, ?_⟩
    · intro p hp
      by_cases hpT : p ∈ T
      · simp [hpT]
      · simp [hpT, hoff p hp]
    · rw [hcav (A := lev z (i0 + k + 1)) d' hT, hcav y hT']; exact hc
    · have hJ : ∀ p ∈ blk L (J z (i0 + k)), p ∉ T := fun p hp hpT =>
        hT p hpT (Finset.mem_sdiff.1 (mem_blk.1 hp)).1
      rw [ndiff_congr (x' := d) (a' := d') (fun p hp => merge_not_mem (hJ p hp))
        (fun p hp => merge_not_mem (hJ p hp))]
      exact hR

section prob

variable [TopologicalSpace X] [T2Space X] [CompactSpace X]

omit [T2Space X] [CompactSpace X] in
lemma continuous_cav (hv : Continuous v) (z : Fin n → ℂ) (A : Finset (Fin n)) :
    Continuous (cav (L := L) v z A) := by
  have hS : ∀ l k, Continuous fun x : Fin L × Fin n → X => S v z A x l k := fun l k =>
    continuous_finsetSum _ fun j _ => (hv.comp (continuous_apply (l, j))).mul continuous_const
  unfold cav avg
  exact (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ =>
    Real.continuous_cos.comp (Complex.continuous_re.comp (hS l k))).div_const _

lemma isClosed_chain (hv : Continuous v) : ∀ k,
    IsClosed {q : (Fin L × Fin n → X) × (Fin L × Fin n → X) | Chain v M ε h i0 z k q.1 q.2}
  | 0 => isClosed_eq continuous_snd continuous_fst
  | k + 1 => by
    have ih := isClosed_chain hv k
    -- triples `(d, d', y)`
    set C : Set (((Fin L × Fin n → X) × (Fin L × Fin n → X)) × (Fin L × Fin n → X)) :=
      {q | Chain v M ε h i0 z k q.1.1 q.2} ∩ ({q | ∀ p, p.2 ∉ J z (i0 + k) → q.1.2 p = q.2 p} ∩
        ({q | |cav v z (lev z (i0 + k + 1)) q.1.2
            - Real.exp (-(pm z (i0 + k)) / 4) * cav v z (lev z (i0 + k)) q.2| ≤ eta M ε L z (i0 + k)} ∩
          {q | (ndiff (blk L (J z (i0 + k))) q.1.1 q.1.2 : ℝ) ≤ Rb h L z (i0 + k)})) with hC
    have hCc : IsClosed C := by
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact ih.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      · simp only [ofPred_forall]
        refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
        exact isClosed_eq ((continuous_apply p).comp (continuous_snd.comp continuous_fst))
          ((continuous_apply p).comp continuous_snd)
      · have h1 := (continuous_cav (L := L) hv z (lev z (i0 + k + 1))).comp
          (continuous_snd.comp continuous_fst : Continuous fun q :
            ((Fin L × Fin n → X) × (Fin L × Fin n → X)) × (Fin L × Fin n → X) => q.1.2)
        have h2 := (continuous_cav (L := L) hv z (lev z (i0 + k))).comp
          (continuous_snd : Continuous fun q :
            ((Fin L × Fin n → X) × (Fin L × Fin n → X)) × (Fin L × Fin n → X) => q.2)
        exact isClosed_le ((h1.sub (continuous_const.mul h2)).abs) continuous_const
      · by_cases hR : 0 ≤ Rb h L z (i0 + k)
        · have h1 := (isClosed_ndiff (X := X) (blk L (J z (i0 + k))) ⌊Rb h L z (i0 + k)⌋₊).preimage
            (continuous_fst : Continuous fun q :
              ((Fin L × Fin n → X) × (Fin L × Fin n → X)) × (Fin L × Fin n → X) => q.1)
          convert h1 using 1
          ext q
          simp only [mem_ofPred_eq, mem_preimage, Nat.le_floor_iff hR]
        · convert isClosed_empty using 1
          ext q
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          exact (not_le.1 hR).trans_le (Nat.cast_nonneg _)
    have h2 := (hCc.isCompact.image continuous_fst).isClosed
    convert h2 using 1
    ext ⟨d, d'⟩
    simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right, Chain]
    rfl

variable [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]
  {ν : Measure X} [IsProbabilityMeasure ν]

lemma measurableSet_exists_chain (hv : Continuous v) (k : ℕ) :
    MeasurableSet {d : Fin L × Fin n → X | ∃ d', Chain v M ε h i0 z k d d'} := by
  have h1 := ((isClosed_chain (L := L) (M := M) (ε := ε) (h := h) (i0 := i0) (z := z) hv k).isCompact.image
    continuous_fst).isClosed.measurableSet
  convert h1 using 1
  ext d; simp

/-- **One level.** A chain extends by one block except with probability `exp (-H)`. -/
theorem chain_step (hlaw : Law ν v M κ) (hv : Continuous v) (hκ : Even n → κ = 0) (hL : 0 < L) (hn : 0 < n)
    (hε : 0 < ε) (k : ℕ) (hH : 1 ≤ h (lev z (i0 + k + 1)).card) :
    P (Fin L × Fin n) ν {d | (∃ d', Chain v M ε h i0 z k d d') ∧ ¬ ∃ d', Chain v M ε h i0 z (k + 1) d d'}
      ≤ ENNReal.ofReal (Real.exp (-h (lev z (i0 + k + 1)).card)) := by
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hlaw.one_le
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set B := {d : Fin L × Fin n → X | (∃ d', Chain v M ε h i0 z k d d') ∧
    ¬ ∃ d', Chain v M ε h i0 z (k + 1) d d'} with hB
  have hBm : MeasurableSet B :=
    (measurableSet_exists_chain hv k).inter (measurableSet_exists_chain hv (k + 1)).compl
  set i := i0 + k with hi
  set T := blk L (J z i) with hT
  refine measure_le_of_sections ν T hBm fun w => ?_
  by_cases hex : ∃ x0, merge T w x0 ∈ B
  swap
  · push Not at hex
    have : {x | merge T w x ∈ B} = ∅ := by ext x; simpa using hex x
    rw [this, measure_empty]; exact zero_le
  obtain ⟨x0, ⟨y0, hy0⟩, _⟩ := hex
  set A := {x : Fin L × Fin n → X | |cav v z (lev z i ∪ J z i) (merge T y0 x)
        - Real.exp (-(∑ j ∈ J z i, ‖z j‖ ^ 2) / 4) * cav v z (lev z i) y0| ≤ eta M ε L z i} with hA
  have hcm : Continuous fun x : Fin L × Fin n → X => merge T y0 x := by
    refine continuous_pi fun p => ?_
    by_cases hp : p ∈ T
    · simp only [merge, hp, ite_true]; exact continuous_apply p
    · simp only [merge, hp, ite_false]; exact continuous_const
  have hAc : IsClosed A :=
    isClosed_le ((((continuous_cav hv z _).comp hcm).sub continuous_const).abs) continuous_const
  have hp0 := pm_nonneg z i
  have hhalf : ENNReal.ofReal (1 / 2) ≤ P (Fin L × Fin n) ν A := by
    refine good_half hlaw hκ hL hn z (lev_disj z i) y0 (τ := M * (ε * pm z i + 1 / (ε * L)))
      (by positivity) ?_ le_rfl
    have e : 4 * M ^ 2 * (∑ j ∈ J z i, ‖z j‖ ^ 2) / L = M ^ 2 * (4 * (ε * pm z i) * (1 / (ε * L))) := by
      unfold pm; field_simp
    rw [e, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg (ε * pm z i - 1 / (ε * L))]
  have hV0 : 0 < Vb L z i := by unfold Vb; positivity
  have hTV : (T.card : ℝ) ≤ Vb L z i := by
    have h1 := card_J_le z i
    have h2 : (T.card : ℝ) = L * (J z i).card := by simp [hT, blk]
    rw [h2]; unfold Vb
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) hLr.le
    exact mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) < (1 / 2) ^ i by positivity]) (by positivity)
  refine (measure_mono ?_).trans (hamming_enlarge ν T hAc hhalf hV0 hTV hH)
  rintro x ⟨_, hno⟩ ⟨a, haA, had⟩
  refine hno ⟨merge T y0 a, merge T y0 x, ?_, ?_, ?_, ?_⟩
  · have := hy0.resample T x (fun p hp => fun h' => (Finset.mem_sdiff.1 (mem_blk.1 hp)).2 h')
    rwa [merge_merge] at this
  · intro p hp
    have : p ∉ T := fun h' => hp (mem_blk.1 h')
    simp [this]
  · have h1 : cav v z (lev z i) (merge T y0 x) = cav v z (lev z i) y0 :=
      cav_congr (fun _ _ => rfl) fun l j hj => merge_not_mem fun h' =>
        (Finset.mem_sdiff.1 (mem_blk.1 h')).2 hj
    rw [h1, ← lev_succ]; exact haA
  · rw [ndiff_congr (x' := x) (a' := a) (fun p hp => merge_mem hp) (fun p hp => merge_mem hp)]
    exact had

end prob

end UniformPhaseLift
