import UniformPhaseLift.Law
import UniformPhaseLift.Fourier

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace UniformPhaseLift

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
  {v : X → ℂ} {M : ℝ} {κ : ℂ} {L n : ℕ}

/-- The coded transform of `z` restricted to `A`: `∑ j ∈ A, conj (f_k j) d_{lj} z_j`. -/
noncomputable def S (v : X → ℂ) (z : Fin n → ℂ) (A : Finset (Fin n)) (x : Fin L × Fin n → X)
    (l : Fin L) (k : Fin n) : ℂ := ∑ j ∈ A, v (x (l, j)) * (E n j k * z j)

omit [MeasurableSpace X] in
lemma S_eq_lin (z : Fin n → ℂ) (A : Finset (Fin n)) (x : Fin L × Fin n → X) (l : Fin L) (k : Fin n) :
    S v z A x l k = lin v (({l} : Finset (Fin L)) ×ˢ A) (fun p => E n p.2 k * z p.2) x := by
  simp [S, lin]

/-- Average of `cos (Re ·)` of the coded transform. -/
noncomputable def cav (v : X → ℂ) (z : Fin n → ℂ) (A : Finset (Fin n)) (x : Fin L × Fin n → X) : ℝ :=
  avg fun l k => Real.cos (S v z A x l k).re

lemma measurable_S (hv : Measurable v) (z : Fin n → ℂ) (A : Finset (Fin n)) (l : Fin L) (k : Fin n) :
    Measurable fun x : Fin L × Fin n → X => S v z A x l k := by
  simp_rw [S_eq_lin]; exact measurable_lin hv _ _

lemma measurable_cav (hv : Measurable v) (z : Fin n → ℂ) (A : Finset (Fin n)) :
    Measurable (cav (L := L) v z A) := by
  unfold cav avg
  refine Measurable.div_const (Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun k _ => ?_) _
  have := measurable_S (L := L) hv z A l k
  fun_prop

omit [MeasurableSpace X] in
lemma abs_cav_le (z : Fin n → ℂ) (A : Finset (Fin n)) (x : Fin L × Fin n → X) : |cav v z A x| ≤ 1 := by
  refine (abs_avg_le _).trans ((avg_mono (g := fun _ _ => 1) fun l k => Real.abs_cos_le_one _).trans ?_)
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h; simp [avg]
  · rcases Nat.eq_zero_or_pos n with h' | h'
    · subst h'; simp [avg]
    · rw [avg_const h h']

lemma abs_cos_sub_cos (a b : ℂ) : |Real.cos a.re - Real.cos b.re| ≤ ‖a - b‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm (a - b))
  rw [Complex.sub_re]
  have := Real.lipschitzWith_cos.dist_le_mul a.re b.re
  simpa [Real.dist_eq] using this

/-- Orthogonality in frequency: the averaged squared transform is a sum over coordinates. -/
lemma energy_eq (hn : 0 < n) (b : Fin L → Fin n → ℂ) (z : Fin n → ℂ) (A : Finset (Fin n)) :
    (avg fun l k => ‖∑ j ∈ A, b l j * (E n j k * z j)‖ ^ 2)
      = (∑ l, ∑ j ∈ A, ‖b l j‖ ^ 2 * ‖z j‖ ^ 2) / L := by
  have h1 : ∀ l, ∑ k, ‖∑ j ∈ A, b l j * (E n j k * z j)‖ ^ 2 = n * ∑ j ∈ A, ‖b l j‖ ^ 2 * ‖z j‖ ^ 2 := by
    intro l
    have := parseval hn 1 (fun j j' h => not_dvd_one j j' h) A (fun j => b l j * z j)
    simp only [pow_one, norm_mul, mul_pow] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    exact Finset.sum_congr rfl fun j _ => by ring
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [avg, h1, ← Finset.mul_sum]
  rw [mul_comm (L : ℝ), mul_div_mul_left _ _ hn']

omit [MeasurableSpace X] in
/-- `cav` is Lipschitz for the energy distance between mask arrays. -/
lemma cav_sub_le (hL : 0 < L) (hn : 0 < n) (z : Fin n → ℂ) (A : Finset (Fin n)) (x y : Fin L × Fin n → X) :
    |cav v z A x - cav v z A y|
      ≤ √((∑ l, ∑ j ∈ A, ‖v (x (l, j)) - v (y (l, j))‖ ^ 2 * ‖z j‖ ^ 2) / L) := by
  unfold cav
  rw [← avg_sub]
  refine (abs_avg_le_sqrt hL hn _).trans (Real.sqrt_le_sqrt ?_)
  have he := energy_eq (L := L) hn (fun l j => v (x (l, j)) - v (y (l, j))) z A
  refine le_trans (avg_mono (g := fun l k =>
    ‖∑ j ∈ A, (v (x (l, j)) - v (y (l, j))) * (E n j k * z j)‖ ^ 2) fun l k => ?_) (le_of_eq he)
  have h1 := abs_cos_sub_cos (S v z A x l k) (S v z A y l k)
  have h2 : S v z A x l k - S v z A y l k
      = ∑ j ∈ A, (v (x (l, j)) - v (y (l, j))) * (E n j k * z j) := by
    unfold S; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2] at h1
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

omit [MeasurableSpace X] in
lemma cav_congr {z z' : Fin n → ℂ} {A : Finset (Fin n)} {x y : Fin L × Fin n → X}
    (hz : ∀ j ∈ A, z j = z' j) (h : ∀ l, ∀ j ∈ A, x (l, j) = y (l, j)) :
    cav v z A x = cav v z' A y := by
  have hS : ∀ l k, S v z A x l k = S v z' A y l k := fun l k =>
    Finset.sum_congr rfl fun j hj => by rw [hz j hj, h l j hj]
  unfold cav
  simp only [hS]

omit [IsProbabilityMeasure ν] in
/-- Changing one entry changes `cav` by `O(|z_j| / L)`. -/
lemma cav_update (h : Law ν v M κ) (z : Fin n → ℂ) (A : Finset (Fin n))
    (x : Fin L × Fin n → X) (p : Fin L × Fin n) (u u' : X) :
    |cav v z A (Function.update x p u) - cav v z A (Function.update x p u')|
      ≤ if p.2 ∈ A then 2 * M * ‖z p.2‖ / L else 0 := by
  obtain ⟨l0, j0⟩ := p
  have hn : 0 < n := j0.pos
  have hL : 0 < L := l0.pos
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  by_cases hj : j0 ∈ A
  · simp only [hj, ite_true]
    unfold cav
    rw [← avg_sub]
    refine (abs_avg_le _).trans ?_
    have hpt : ∀ l k, |Real.cos (S v z A (Function.update x (l0, j0) u) l k).re
        - Real.cos (S v z A (Function.update x (l0, j0) u') l k).re|
        ≤ if l = l0 then 2 * M * ‖z j0‖ else 0 := by
      intro l k
      by_cases hl : l = l0
      · subst hl
        simp only [ite_true]
        refine (abs_cos_sub_cos _ _).trans ?_
        have : S v z A (Function.update x (l, j0) u) l k - S v z A (Function.update x (l, j0) u') l k
            = (v u - v u') * (E n j0 k * z j0) := by
          unfold S
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j0]
          · simp; ring
          · intro j _ hjj
            have hne : ((l, j) : Fin L × Fin n) ≠ (l, j0) := by simp [hjj]
            rw [Function.update_of_ne hne, Function.update_of_ne hne, sub_self]
          · intro h'; exact absurd hj h'
        rw [this, norm_mul, norm_mul, norm_E, one_mul]
        refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
        linarith [h.bd u, h.bd u']
      · simp only [hl, ite_false]
        have : S v z A (Function.update x (l0, j0) u) l k = S v z A (Function.update x (l0, j0) u') l k := by
          unfold S
          refine Finset.sum_congr rfl fun j _ => ?_
          have hne : ((l, j) : Fin L × Fin n) ≠ (l0, j0) := by simp [hl]
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
        rw [this]; simp
    refine (avg_mono hpt).trans (le_of_eq ?_)
    simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp
  · simp only [hj, ite_false]
    rw [cav_congr (z' := z) (y := Function.update x (l0, j0) u') (fun _ _ => rfl)]
    · simp
    · intro l j hjA
      have hne : ((l, j) : Fin L × Fin n) ≠ (l0, j0) := by
        simp only [ne_eq, Prod.mk.injEq, not_and]; rintro _ rfl; exact hj hjA
      rw [Function.update_of_ne hne, Function.update_of_ne hne]

/-- The coordinates of all masks with index in `J`. -/
def blk (L : ℕ) (J : Finset (Fin n)) : Finset (Fin L × Fin n) := Finset.univ ×ˢ J

lemma mem_blk {J : Finset (Fin n)} {p : Fin L × Fin n} : p ∈ blk L J ↔ p.2 ∈ J := by simp [blk]

/-- Averaging `cav` over a fresh block multiplies it by the Gaussian factor, up to a small error. -/
theorem mean_block (h : Law ν v M κ) (hκ : Even n → κ = 0) (hL : 0 < L) (hn : 0 < n)
    (z : Fin n → ℂ) {A J : Finset (Fin n)} (hAJ : Disjoint A J) (y : Fin L × Fin n → X) :
    |∫ x, cav v z (A ∪ J) (merge (blk L J) y x) ∂(P (Fin L × Fin n) ν)
        - Real.exp (-(∑ j ∈ J, ‖z j‖ ^ 2) / 4) * cav v z A y|
      ≤ M ^ 4 * ∑ j ∈ J, ‖z j‖ ^ 4 + √(∑ j ∈ J, ‖z j‖ ^ 4) := by
  have hv := h.meas
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsplit : ∀ x l k, S v z (A ∪ J) (merge (blk L J) y x) l k
      = S v z A y l k + lin v (({l} : Finset (Fin L)) ×ˢ J) (fun p => E n p.2 k * z p.2) x := by
    intro x l k
    rw [← S_eq_lin]; unfold S
    rw [Finset.sum_union hAJ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [merge_not_mem]; rw [mem_blk]; exact Finset.disjoint_left.1 hAJ hj
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [merge_mem]; rw [mem_blk]; exact hj
  set c : Fin n → ℝ := fun k => ∏ j ∈ J, chi ν v (E n j k * z j) with hc
  have hint : ∀ l k, ∫ x, Real.cos (S v z (A ∪ J) (merge (blk L J) y x) l k).re ∂(P (Fin L × Fin n) ν)
      = Real.cos (S v z A y l k).re * c k := by
    intro l k
    simp_rw [hsplit, Complex.add_re]
    rw [integral_cos_lin h]
    simp [hc]
  have hE : ∫ x, cav v z (A ∪ J) (merge (blk L J) y x) ∂(P (Fin L × Fin n) ν)
      = avg fun l k => Real.cos (S v z A y l k).re * c k := by
    unfold cav avg
    rw [integral_div]
    have hi : ∀ l k, Integrable (fun x => Real.cos (S v z (A ∪ J) (merge (blk L J) y x) l k).re)
        (P (Fin L × Fin n) ν) := by
      intro l k
      have := (measurable_S (L := L) hv z (A ∪ J) l k).comp
        ((measurable_merge (blk L J)).comp (measurable_const.prodMk measurable_id : Measurable fun x => (y, x)))
      refine integrable_of_bdd ?_ ⟨1, fun _ => Real.abs_cos_le_one _⟩
      exact Real.measurable_cos.comp (Complex.measurable_re.comp this)
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => hi l k]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun k _ => hi l k]
    exact Finset.sum_congr rfl fun k _ => hint l k
  set g := Real.exp (-(∑ j ∈ J, ‖z j‖ ^ 2) / 4) with hg
  have h4 : ∀ k, |c k - g| ≤ M ^ 4 * ∑ j ∈ J, ‖z j‖ ^ 4 + ‖κ‖ * ‖∑ j ∈ J, E n j k ^ 2 * z j ^ 2‖ / 4 := by
    intro k
    have := prod_chi_approx h J (fun j => E n j k * z j)
    simpa only [norm_mul, norm_E, one_mul, mul_pow] using this
  have hQ : (avg fun (_ : Fin L) k => ‖κ‖ * ‖∑ j ∈ J, E n j k ^ 2 * z j ^ 2‖ / 4)
      ≤ √(∑ j ∈ J, ‖z j‖ ^ 4) := by
    rcases Nat.even_or_odd n with he | ho
    · rw [hκ he]; simp only [norm_zero, zero_mul, zero_div]
      rw [avg_const hL hn]; exact Real.sqrt_nonneg _
    · have h5 := parseval hn 2 (fun j j' h => not_dvd_two ho j j' h) J (fun j => z j ^ 2)
      have h6 : (avg fun (_ : Fin L) k => ‖∑ j ∈ J, E n j k ^ 2 * z j ^ 2‖ ^ 2) = ∑ j ∈ J, ‖z j‖ ^ 4 := by
        unfold avg
        simp only [h5]
        have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_pow]
        field_simp
      have h7 := abs_avg_le_sqrt hL hn fun (_ : Fin L) k => ‖∑ j ∈ J, E n j k ^ 2 * z j ^ 2‖
      rw [h6] at h7
      refine le_trans (avg_mono fun l k => ?_) ((le_abs_self _).trans h7)
      have h8 := norm_nonneg (∑ j ∈ J, E n j k ^ 2 * z j ^ 2)
      nlinarith [h.kle, norm_nonneg κ, mul_le_mul_of_nonneg_right h.kle h8]
  rw [hE]
  have h9 : (avg fun l k => Real.cos (S v z A y l k).re * c k) - g * cav v z A y
      = avg fun l k => Real.cos (S v z A y l k).re * (c k - g) := by
    unfold cav
    rw [← avg_const_mul, ← avg_sub]
    congr 1; ext l k; ring
  rw [h9]
  refine (abs_avg_le _).trans ?_
  calc _ ≤ avg fun (_ : Fin L) k => M ^ 4 * ∑ j ∈ J, ‖z j‖ ^ 4
        + ‖κ‖ * ‖∑ j ∈ J, E n j k ^ 2 * z j ^ 2‖ / 4 := by
        refine avg_mono fun l k => ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (h4 k)
    _ ≤ _ := by rw [avg_add, avg_const hL hn]; linarith

/-- McDiarmid for `cav` over one block. -/
lemma cav_block_conc (h : Law ν v M κ) (hL : 0 < L) (z : Fin n → ℂ) (A J : Finset (Fin n))
    (hJA : J ⊆ A) (y : Fin L × Fin n → X) {V t : ℝ} (hV0 : 0 < V) (ht : 0 ≤ t)
    (hV : 4 * M ^ 2 * (∑ j ∈ J, ‖z j‖ ^ 2) / L ≤ V) :
    P (Fin L × Fin n) ν {x | t ≤ |cav v z A (merge (blk L J) y x)
        - ∫ x', cav v z A (merge (blk L J) y x') ∂(P (Fin L × Fin n) ν)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / V)) := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hm : Measurable fun x => cav v z A (merge (blk L J) y x) :=
    (measurable_cav h.meas z A).comp
      ((measurable_merge (blk L J)).comp (measurable_const.prodMk measurable_id : Measurable fun x => (y, x)))
  refine mcdiarmid_two ν hm ⟨1, fun x => abs_cav_le _ _ _⟩
    (c := fun p => if p.2 ∈ J then 2 * M * ‖z p.2‖ / L else 0) ?_ ?_ hV0 ht
  · intro x p u u'
    by_cases hp : p.2 ∈ J
    · have hu : ∀ u, merge (blk L J) y (Function.update x p u)
          = Function.update (merge (blk L J) y x) p u := by
        intro u; ext q
        by_cases hq : q = p
        · subst hq; simp [merge, mem_blk, hp]
        · simp [merge, Function.update_of_ne hq]
      rw [hu, hu]
      have := cav_update h z A (merge (blk L J) y x) p u u'
      simpa only [hp, hJA hp, ite_true] using this
    · have hu : ∀ u, merge (blk L J) y (Function.update x p u) = merge (blk L J) y x := by
        intro u; ext q
        by_cases hq : q = p
        · subst hq; simp [merge, mem_blk, hp]
        · simp [merge, Function.update_of_ne hq]
      rw [hu, hu]; simp [hp]
  · refine le_trans (le_of_eq ?_) hV
    rw [Fintype.sum_prod_type]
    simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp; ring

/-- A typical resampling of a block follows the Gaussian prediction. -/
theorem good_half (h : Law ν v M κ) (hκ : Even n → κ = 0) (hL : 0 < L) (hn : 0 < n)
    (z : Fin n → ℂ) {A J : Finset (Fin n)} (hAJ : Disjoint A J) (y : Fin L × Fin n → X) {η τ : ℝ}
    (hτ0 : 0 < τ) (hτ : 4 * M ^ 2 * (∑ j ∈ J, ‖z j‖ ^ 2) / L ≤ τ ^ 2)
    (hη : M ^ 4 * ∑ j ∈ J, ‖z j‖ ^ 4 + √(∑ j ∈ J, ‖z j‖ ^ 4) + τ ≤ η) :
    ENNReal.ofReal (1 / 2) ≤ P (Fin L × Fin n) ν {x | |cav v z (A ∪ J) (merge (blk L J) y x)
        - Real.exp (-(∑ j ∈ J, ‖z j‖ ^ 2) / 4) * cav v z A y| ≤ η} := by
  have h1 := cav_block_conc h hL z (A ∪ J) J Finset.subset_union_right y (pow_pos hτ0 2) hτ0.le hτ
  have h2 := mean_block h hκ hL hn z hAJ y
  set B := {x | τ ≤ |cav v z (A ∪ J) (merge (blk L J) y x)
        - ∫ x', cav v z (A ∪ J) (merge (blk L J) y x') ∂(P (Fin L × Fin n) ν)|} with hB
  have hm : Measurable fun x => cav v z (A ∪ J) (merge (blk L J) y x) :=
    (measurable_cav h.meas z _).comp
      ((measurable_merge (blk L J)).comp (measurable_const.prodMk measurable_id : Measurable fun x => (y, x)))
  have hBm : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
  have h3 : P (Fin L × Fin n) ν B ≤ ENNReal.ofReal (1 / 2) := by
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have e : -2 * τ ^ 2 / τ ^ 2 = -2 := by field_simp
    rw [e]
    have h4 := Real.add_one_le_exp (1 : ℝ)
    have h5 : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-2 : ℝ), Real.exp_pos (1 : ℝ),
      mul_le_mul h4 h4 (by norm_num) (Real.exp_pos (1 : ℝ)).le]
  have h6 : ENNReal.ofReal (1 / 2) ≤ P (Fin L × Fin n) ν Bᶜ := by
    rw [prob_compl_eq_one_sub hBm]
    refine le_trans (le_of_eq ?_) (tsub_le_tsub_left h3 1)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  refine h6.trans (measure_mono fun x hx => ?_)
  simp only [hB, mem_compl_iff, mem_ofPred_eq, not_le] at hx ⊢
  have := abs_sub_le (cav v z (A ∪ J) (merge (blk L J) y x))
    (∫ x', cav v z (A ∪ J) (merge (blk L J) y x') ∂(P (Fin L × Fin n) ν))
    (Real.exp (-(∑ j ∈ J, ‖z j‖ ^ 2) / 4) * cav v z A y)
  linarith

end UniformPhaseLift
