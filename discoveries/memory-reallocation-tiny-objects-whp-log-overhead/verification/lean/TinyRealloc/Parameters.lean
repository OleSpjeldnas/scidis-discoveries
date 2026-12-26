import TinyRealloc.Step
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Size

/-!
# Parameters

The layout fits into `[0, M)`, and only logarithmically many scales use elastic regions.
-/

namespace TinyRealloc

open Finset

namespace Par

variable {P : Par}

/-! ## The length of the layout -/

theorem sum_two_pow (m l : ℕ) (hm : 0 < m) :
    ∑ c ∈ range (l * m), 2 ^ (c / m + 1) = 2 * m * (2 ^ l - 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have h1 : ∀ k ∈ range m, 2 ^ ((l * m + k) / m + 1) = 2 ^ (l + 1) := by
      intro k hk
      rw [mul_comm l m, Nat.mul_add_div hm, Nat.div_eq_of_lt (mem_range.mp hk), Nat.add_zero]
    rw [sum_congr rfl h1, sum_const, card_range, smul_eq_mul]
    obtain ⟨a, ha⟩ : ∃ a, 2 ^ l = a + 1 := ⟨2 ^ l - 1, by have := Nat.two_pow_pos l; omega⟩
    rw [pow_succ, ha, show (a + 1) * 2 - 1 = 2 * a + 1 by omega, Nat.add_sub_cancel]
    ring

theorem Y_le (he : 0 < P.e) {θ : ℕ} (hθ : θ < P.n) (F : Live) :
    P.e * P.Y θ F ≤ (P.e + 1) * ∑ i ∈ range P.lo, scaleVol F i +
      P.e * (32 * P.e * P.n * (2 ^ P.lo - 1)) := by
  have ht := t_pos he
  set C := P.lo * (2 * P.t) with hC
  have h1 : P.Y θ F ≤ ∑ c ∈ range C, cnt P.t F (P.decode c) * width P.t (P.decode c) +
      ∑ c ∈ range C, 2 * P.n * 2 ^ (c / (2 * P.t) + 1) := by
    unfold Y off
    rw [← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    unfold len
    have h2 : P.cap θ (cnt P.t F (P.decode c)) * P.n ≤ cnt P.t F (P.decode c) + 2 * P.n := by
      have := Nat.div_mul_le_self (cnt P.t F (P.decode c) + θ) P.n
      unfold cap
      rw [Nat.add_mul, Nat.one_mul]
      omega
    refine (Nat.mul_le_mul_right _ h2).trans ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (width_le_pow _ _)) _
  have h2 : ∑ c ∈ range C, 2 * P.n * 2 ^ (c / (2 * P.t) + 1) =
      32 * P.e * P.n * (2 ^ P.lo - 1) := by
    rw [← mul_sum, sum_two_pow _ _ (by omega)]
    unfold t
    ring
  have h3 : ∑ c ∈ range C, cnt P.t F (P.decode c) * width P.t (P.decode c) ≤
      ∑ j ∈ F.support, if scale (F j) < P.lo then P.widthOf F j else 0 := by
    simp only [cnt, sum_mul]
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    calc _ ≤ ∑ c ∈ range C, if c = P.code (cls P.t (F j)) then P.widthOf F j else 0 := by
          refine sum_le_sum fun c _ => ?_
          by_cases hc : cls P.t (F j) = P.decode c
          · have h4 : c = P.code (cls P.t (F j)) := by
              rw [hc]
              exact (Nat.div_add_mod' c (2 * P.t)).symm
            rw [ite_eq_left h4, ← hc, ite_eq_left rfl, Nat.one_mul]
            rfl
          · rw [ite_eq_right hc, Nat.zero_mul]
            exact Nat.zero_le _
      _ ≤ _ := by
          rw [sum_ite_eq']
          split_ifs with h4 h5
          · exact le_rfl
          · refine absurd ?_ h5
            by_contra h6
            have h7 := Nat.mul_le_mul_right (2 * P.t) (not_lt.mp h6)
            have h8 := mem_range.mp h4
            have h9 : (cls P.t (F j)).1 = scale (F j) := rfl
            unfold code at h8
            rw [h9] at h8
            omega
          · exact Nat.zero_le _
          · exact le_rfl
  have h4 : P.e * (∑ j ∈ F.support, if scale (F j) < P.lo then P.widthOf F j else 0) ≤
      (P.e + 1) * ∑ i ∈ range P.lo, scaleVol F i := by
    simp only [scaleVol]
    rw [sum_comm, mul_sum, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [sum_ite_eq]
    simp only [mem_range]
    split_ifs
    · have h5 := mul_width_le P.t (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
      change P.t * P.widthOf F j ≤ _ at h5
      unfold t at h5
      nlinarith
    · simp
  calc P.e * P.Y θ F ≤ P.e * (∑ j ∈ F.support, (if scale (F j) < P.lo then P.widthOf F j else 0) +
        32 * P.e * P.n * (2 ^ P.lo - 1)) :=
        Nat.mul_le_mul_left _ (h1.trans (Nat.add_le_add h3 h2.le))
    _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_right h4 _

theorem regions_le (P : Par) (F : Live) :
    P.e * ∑ i ∈ Ico P.lo P.hi, P.T F i ≤ (P.e + 1) * ∑ i ∈ Ico P.lo P.hi, scaleVol F i +
      P.e * ((8 * P.e + 15) * (8 * P.e) * (2 ^ P.hi - 1)) := by
  have h1 : ∑ i ∈ Ico P.lo P.hi, 2 ^ i ≤ 2 ^ P.hi - 1 := by
    refine (sum_le_sum_of_subset (s := Ico P.lo P.hi) (t := range P.hi) fun i hi =>
      mem_range.mpr (mem_Ico.mp hi).2).trans (le_of_eq ?_)
    have := sum_two_pow 1 P.hi one_pos
    simp only [mul_one, Nat.div_one, pow_succ, ← sum_mul] at this
    omega
  have h2 : ∀ i, P.e * P.T F i ≤
      (P.e + 1) * scaleVol F i + P.e * ((8 * P.e + 15) * (8 * P.e)) * 2 ^ i := by
    intro i
    have := Nat.mul_div_le (scaleVol F i) P.e
    unfold T S t
    calc _ = P.e * scaleVol F i + P.e * (scaleVol F i / P.e) +
          P.e * ((8 * P.e + 15) * (8 * P.e)) * 2 ^ i := by ring
      _ ≤ _ := by rw [Nat.add_mul P.e 1, Nat.one_mul]; omega
  rw [mul_sum]
  refine (sum_le_sum fun i _ => h2 i).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine Nat.add_le_add_left ?_ _
  rw [mul_assoc P.e]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)

theorem sum_scaleVol (F : Live) :
    ∑ i ∈ range P.lo, scaleVol F i + ∑ i ∈ Ico P.lo P.hi, scaleVol F i ≤ volume F := by
  have h1 : ∑ i ∈ range P.lo, scaleVol F i + ∑ i ∈ Ico P.lo P.hi, scaleVol F i =
      ∑ i ∈ range (max P.lo P.hi), scaleVol F i := by
    rcases le_total P.lo P.hi with h | h
    · rw [max_eq_right h, sum_range_add_sum_Ico _ h]
    · rw [max_eq_left h, Ico_eq_empty_of_le h, sum_empty, Nat.add_zero]
  rw [h1]
  simp only [scaleVol]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_ite_eq]
  split_ifs <;> omega

theorem Tot_le (he : 0 < P.e) {θ : ℕ} (hθ : θ < P.n) (F : Live) :
    P.e * P.Tot θ F ≤ (P.e + 1) * volume F + P.e * (32 * P.e * P.n * (2 ^ P.lo - 1) +
      (8 * P.e + 15) * (8 * P.e) * (2 ^ P.hi - 1)) := by
  have h1 := Y_le he hθ F
  have h2 := regions_le P F
  have h3 := Nat.mul_le_mul_left (P.e + 1) (sum_scaleVol (P := P) F)
  unfold Tot
  rw [Nat.mul_add] at h3 ⊢
  rw [Nat.mul_add]
  omega

end Par

/-! ## The choice of the parameters -/

/-- The parameters for a memory of size `M`. -/
noncomputable def par (c : ℝ) (M : ℕ) (ε : ℝ) : Par where
  e := ⌈8 / ε⌉₊
  n := ⌈ε ^ (-c)⌉₊
  lo := Nat.log 2 ⌊ε * M / (256 * ⌈ε ^ (-c)⌉₊ * ⌈8 / ε⌉₊)⌋₊
  hi := Nat.size ⌊ε ^ 4 * M⌋₊

theorem two_pow_size_le (X : ℕ) : 2 ^ X.size - 1 ≤ 2 * X := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  · have h1 : 0 < X.size := Nat.size_pos.mpr hX
    have h2 : 2 ^ (X.size - 1) ≤ X := Nat.lt_size.mp (by omega)
    have h3 : 2 ^ X.size = 2 * 2 ^ (X.size - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega

theorem scale_lt_size {x X : ℕ} (hx : 0 < x) (h : x ≤ X) : scale x < X.size :=
  Nat.lt_size.mpr ((pow_scale_le hx).trans h)

section

variable {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε) (hε' : ε < 1 / 2 ^ 18) (M : ℕ)

include hε

theorem par_e_pos : 0 < (par c M ε).e := Nat.ceil_pos.mpr (by positivity)

theorem par_n_pos : 0 < (par c M ε).n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hε _)

include hε'

theorem par_e_bounds : 8 ≤ ε * (par c M ε).e ∧ ε * (par c M ε).e ≤ 9 := by
  have h1 := Nat.le_ceil (8 / ε)
  have h2 := Nat.ceil_lt_add_one (a := 8 / ε) (by positivity)
  have h3 : ε * (8 / ε) = 8 := by field_simp
  constructor
  · calc (8 : ℝ) = ε * (8 / ε) := h3.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hε.le
  · calc ε * (par c M ε).e ≤ ε * (8 / ε + 1) := mul_le_mul_of_nonneg_left h2.le hε.le
      _ = 8 + ε := by rw [mul_add, h3, mul_one]
      _ ≤ 9 := by norm_num at hε'; linarith

/-- The layout fits into the memory. -/
theorem Tot_le_memory {θ : ℕ} (hθ : θ < (par c M ε).n) {F : Live}
    (hF : (volume F : ℝ) ≤ (1 - ε) * M) : (par c M ε).Tot θ F ≤ M := by
  have he := par_e_pos (c := c) hε M
  have hn := par_n_pos (c := c) hε M
  obtain ⟨e1, e2⟩ := par_e_bounds (c := c) hε hε' M
  have h1 := Par.Tot_le he hθ F
  have hlo : 2 ^ (par c M ε).lo - 1 ≤ ⌊ε * M / (256 * (par c M ε).n * (par c M ε).e)⌋₊ := by
    change 2 ^ Nat.log 2 _ - 1 ≤ _
    set q := ⌊ε * M / (256 * (par c M ε).n * (par c M ε).e)⌋₊ with hq
    rcases Nat.eq_zero_or_pos q with h | h
    · have : Nat.log 2 q = 0 := by rw [h]; simp
      change 2 ^ Nat.log 2 q - 1 ≤ q
      rw [this]; simp
    · exact (Nat.sub_le _ _).trans (Nat.pow_log_le_self 2 h.ne')
  have hhi : 2 ^ (par c M ε).hi - 1 ≤ 2 * ⌊ε ^ 4 * M⌋₊ := two_pow_size_le _
  generalize (par c M ε).Tot θ F = T at *
  generalize 2 ^ (par c M ε).lo - 1 = a at *
  generalize 2 ^ (par c M ε).hi - 1 = b at *
  generalize (par c M ε).e = e at *
  generalize (par c M ε).n = n at *
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have ha : (a : ℝ) * (256 * n * e) ≤ ε * M := by
    rw [← le_div_iff₀ (by positivity)]
    exact (Nat.cast_le.mpr hlo).trans (Nat.floor_le (by positivity))
  have hb : (b : ℝ) ≤ 2 * (ε ^ 4 * M) := by
    refine (Nat.cast_le.mpr hhi).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
  have h2 : (e : ℝ) * T ≤ (e + 1) * volume F +
      e * (32 * e * n * a + (8 * e + 15) * (8 * e) * b) := by exact_mod_cast h1
  -- the three kinds of waste
  have w1 : (volume F : ℝ) ≤ e * (ε * M / 8) := by
    have : (volume F : ℝ) ≤ M := by nlinarith
    nlinarith
  have w2 : 32 * (e : ℝ) * n * a ≤ ε * M / 8 := by nlinarith
  have w3 : (8 * (e : ℝ) + 15) * (8 * e) * b ≤ ε * M / 8 := by
    have h3 : (8 * (e : ℝ) + 15) * (8 * e) * b ≤
        (8 * (e : ℝ) + 15) * (8 * e) * (2 * (ε ^ 4 * M)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have h4 : (8 * (e : ℝ) + 15) * (8 * e) * (2 * (ε ^ 4 * M)) =
        16 * ((8 * (ε * e) + 15 * ε) * (ε * e)) * ε * (ε * M) := by ring
    have h5 : (8 * (ε * e) + 15 * ε) * (ε * e) ≤ 73 * 9 := by
      norm_num at hε'
      exact mul_le_mul (by linarith) e2 (by positivity) (by norm_num)
    have h6 : 16 * ((8 * (ε * e) + 15 * ε) * (ε * e)) * ε ≤ 1 / 8 := by
      norm_num at hε'
      nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ ε * M)
    linarith
  have h3 : (e : ℝ) * T ≤ e * M := by
    calc (e : ℝ) * T ≤ (e + 1) * volume F +
          e * (32 * e * n * a + (8 * e + 15) * (8 * e) * b) := h2
      _ ≤ e * volume F + e * (ε * M / 8) + e * (ε * M / 8 + ε * M / 8) := by
          have := mul_le_mul_of_nonneg_left (add_le_add w2 w3) heR.le
          linarith
      _ = e * (volume F + 3 * (ε * M) / 8) := by ring
      _ ≤ e * M := by
          refine mul_le_mul_of_nonneg_left ?_ heR.le
          have : 0 ≤ ε * M := by positivity
          linarith
  exact_mod_cast le_of_mul_le_mul_left h3 heR

/-- Few scales use elastic regions. -/
theorem two_pow_scales_le : 2 ^ ((par c M ε).hi - (par c M ε).lo) ≤ (par c M ε).n := by
  have he := par_e_pos (c := c) hε M
  have hn := par_n_pos (c := c) hε M
  obtain ⟨e1, e2⟩ := par_e_bounds (c := c) hε hε' M
  rcases Nat.le_total (par c M ε).hi (par c M ε).lo with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    exact hn
  have hhi : 2 ^ (par c M ε).hi - 1 ≤ 2 * ⌊ε ^ 4 * M⌋₊ := two_pow_size_le _
  have hlo : ⌊ε * M / (256 * (par c M ε).n * (par c M ε).e)⌋₊ < 2 ^ ((par c M ε).lo + 1) :=
    Nat.lt_pow_succ_log_self one_lt_two _
  have hsplit : 2 ^ (par c M ε).hi = 2 ^ ((par c M ε).hi - (par c M ε).lo) * 2 ^ (par c M ε).lo := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rcases Nat.eq_zero_or_pos ((par c M ε).hi - (par c M ε).lo) with h0 | h0
  · rw [h0]; exact hn
  have hb1 : 2 ^ 1 ≤ 2 ^ ((par c M ε).hi - (par c M ε).lo) := Nat.pow_le_pow_right two_pos h0
  have hX : 2 ^ (par c M ε).hi ≤ 2 * ⌊ε ^ 4 * M⌋₊ := by
    have h1 : 2 ^ (par c M ε).hi = 2 * 2 ^ ((par c M ε).hi - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  rw [hsplit] at hX
  rw [pow_succ] at hlo
  generalize 2 ^ ((par c M ε).hi - (par c M ε).lo) = b at *
  generalize 2 ^ (par c M ε).lo = a at *
  generalize (par c M ε).e = e at *
  generalize (par c M ε).n = n at *
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : ε * M < a * 2 * (256 * n * e) := by
    rw [← div_lt_iff₀ (by positivity)]
    exact_mod_cast (Nat.floor_lt (by positivity)).mp hlo
  have h2 : (b : ℝ) * a ≤ 2 * (ε ^ 4 * M) := by
    have h3 : ((b * a : ℕ) : ℝ) ≤ ((2 * ⌊ε ^ 4 * M⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hX
    push_cast at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  have haR : (0 : ℝ) < a := by
    have : (0 : ℝ) < a * 2 * (256 * n * e) := lt_of_le_of_lt (by positivity) h1
    by_contra hcon
    have h3 : (a : ℝ) = 0 := le_antisymm (not_lt.mp hcon) (Nat.cast_nonneg a)
    rw [h3] at this
    simp at this
  have h3 : (b : ℝ) * a ≤ n * a := by
    calc (b : ℝ) * a ≤ 2 * (ε ^ 4 * M) := h2
      _ = 2 * ε ^ 3 * (ε * M) := by ring
      _ ≤ 2 * ε ^ 3 * (a * 2 * (256 * n * e)) := mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ = 1024 * (ε * e) * ε ^ 2 * (n * a) := by ring
      _ ≤ 1 * (n * a) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h4 : ε ^ 2 ≤ 1 / 2 ^ 18 := by
            norm_num at hε' ⊢
            nlinarith
          calc 1024 * (ε * e) * ε ^ 2 ≤ 1024 * 9 * (1 / 2 ^ 18) :=
                mul_le_mul (mul_le_mul_of_nonneg_left e2 (by norm_num)) h4 (by positivity)
                  (by norm_num)
            _ ≤ 1 := by norm_num
      _ = n * a := one_mul _
  exact_mod_cast le_of_mul_le_mul_right h3 haR

include hc

/-- The number of scales with elastic regions is logarithmic in `1 / ε`. -/
theorem scales_le : (((par c M ε).hi - (par c M ε).lo : ℕ) : ℝ) ≤ 3 * c * Real.log (1 / ε) := by
  have h1 : (2 : ℝ) ^ ((par c M ε).hi - (par c M ε).lo) ≤ 2 * ε ^ (-c) := by
    have h2 : ((2 ^ ((par c M ε).hi - (par c M ε).lo) : ℕ) : ℝ) ≤ (par c M ε).n :=
      Nat.cast_le.mpr (two_pow_scales_le hε hε' M)
    push_cast at h2
    have h3 : (1 : ℝ) ≤ ε ^ (-c) := by
      refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε ?_ (by linarith)
      norm_num at hε'
      linarith
    have h4 := Nat.ceil_lt_add_one (a := ε ^ (-c)) (by linarith)
    refine h2.trans (h4.le.trans ?_)
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hε _).ne',
    Real.log_rpow hε] at h2
  have h3 : Real.log (1 / ε) = - Real.log ε := by rw [one_div, Real.log_inv]
  have h4 := Real.log_two_gt_d9
  have h5 := Real.log_two_lt_d9
  have h6 : 1 ≤ Real.log (1 / ε) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    refine (Real.exp_one_lt_d9.le).trans ?_
    rw [le_div_iff₀ hε]
    norm_num at hε'
    nlinarith
  rw [h3] at h6 ⊢
  generalize Real.log ε = y at *
  generalize Real.log 2 = z at *
  generalize (((par c M ε).hi - (par c M ε).lo : ℕ) : ℝ) = d at *
  have h7 : 1 ≤ c * -y := by nlinarith
  nlinarith

end

/-! ## The placement for large `ε` -/

/-- Store the objects without gaps in the order of their identifiers. -/
def compact (F : Live) (i : ℕ) : ℕ := ∑ j ∈ F.support with j < i, F j

theorem compact_valid {F : Live} {M : ℕ} (h : volume F ≤ M) : ValidPlacement M F (compact F) := by
  have key : ∀ i ∈ F.support, ∀ K ⊆ F.support, (∀ j ∈ F.support, j ≤ i → j ∈ K) →
      compact F i + F i ≤ ∑ j ∈ K, F j := by
    intro i hi K _ hK
    unfold compact
    rw [add_comm, ← sum_insert (by simp : i ∉ F.support.filter fun j => j < i)]
    refine sum_le_sum_of_subset fun j hj => ?_
    rcases mem_insert.mp hj with rfl | hj
    · exact hK j hi le_rfl
    · obtain ⟨h1, h2⟩ := mem_filter.mp hj
      exact hK j h1 h2.le
  constructor
  · intro i hi
    exact (key i hi F.support subset_rfl fun j hj _ => hj).trans h
  · have h2 : ∀ i ∈ F.support, ∀ i' ∈ F.support, i < i' → compact F i + F i ≤ compact F i' := by
      intro i hi i' _ hlt
      exact key i hi _ (filter_subset _ _) fun j hj hji =>
        mem_filter.mpr ⟨hj, lt_of_le_of_lt hji hlt⟩
    intro i hi i' hi' hne
    change Disjoint (Set.Ico _ _) (Set.Ico _ _)
    rw [Set.disjoint_left]
    intro a ha ha'
    rw [Set.mem_Ico] at ha ha'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := h2 i hi i' hi' hlt
      omega
    · have := h2 i' hi' i hi hlt
      omega

end TinyRealloc
