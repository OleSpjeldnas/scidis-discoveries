import UniformPhaseLift.Grid
import UniformPhaseLift.Fourier

/-! Elementary real estimates used to choose constants in the uniform law. -/

namespace UniformPhaseLift

lemma log_two_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]

lemma nat_le_exp (c : ℕ) {t : ℝ} (ht : Real.log 2 ≤ t) : (c : ℝ) ≤ Real.exp (c * t) := by
  have h1 : (c : ℝ) ≤ 2 ^ c := by exact_mod_cast (Nat.lt_two_pow_self (n := c)).le
  have h2 : (2 : ℝ) ^ c = Real.exp (c * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2] at h1
  exact h1.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg c)))

lemma num_level {M ε δ a2 K W L : ℝ} (hM : 0 < M) (hε : 0 < ε) (hL : 0 < L)
    (h : 80 * M * a2 * W ≤ L * (ε * δ)) (hK : K ≤ a2 * W) : M * K / (ε * L) ≤ δ / 80 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h7 := mul_le_mul_of_nonneg_left hK (show 0 ≤ 80 * M by positivity)
  linarith

lemma num_entropy {a β L t W N : ℝ} (ha : 0 < a) (hW : t ≤ W) (hN : 0 ≤ N) (h : a * W ≤ L * β ^ 2) :
    a * t * N + a * W ≤ β ^ 2 * L * (N + 1) := by
  have h2 : a * t * N ≤ a * W * N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW ha.le) hN
  have h3 := mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ N + 1 by positivity)
  linarith

lemma num_base {a t W N N0 g L : ℝ} (ha : 0 < a) (ht : Real.log 2 ≤ t) (hW : t ≤ W) (hN : N ≤ N0) (hN0 : 0 < N0)
    (h : (a * (N0 + 1) + 1) * W ≤ L * g) :
    2 * Real.exp (-(g * L)) ≤ Real.exp (-(a * t * N + a * W)) := by
  have ht0 : 0 < t := by linarith [log_two_gt]
  have h2 : a * t * N ≤ a * N0 * W := by
    calc a * t * N ≤ a * t * N0 := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = a * N0 * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)
  calc 2 * Real.exp (-(g * L)) = Real.exp (Real.log 2 + -(g * L)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

lemma num_prob {a a2 t W K : ℝ} (ht : 1 / 2 < t) (hW : t ≤ W) (hK0 : 0 ≤ K) (hK : K ≤ a2 * t)
    (ha : a2 + 20 ≤ a) (ha2 : 0 < a2) :
    3 * (K + 1) * Real.exp (-(a * W)) ≤ Real.exp (-(4 * W)) := by
  have h1 : K + 1 ≤ Real.exp ((a2 + 2) * t) := by
    have := Real.add_one_le_exp ((a2 + 2) * t); linarith
  have h2 : (3 : ℝ) ≤ Real.exp (4 * t) := by
    have := Real.add_one_le_exp (4 * t); linarith
  have h3 : (a - 4) * t ≤ (a - 4) * W := mul_le_mul_of_nonneg_left hW (by linarith)
  have h4 : (a2 + 6) * t ≤ (a - 4) * t := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  calc 3 * (K + 1) * Real.exp (-(a * W))
      ≤ Real.exp (4 * t) * Real.exp ((a2 + 2) * t) * Real.exp (-(a * W)) := by gcongr
    _ = Real.exp (4 * t + (a2 + 2) * t + -(a * W)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- Number of dyadic levels needed to resolve the grid. -/
lemma num_K {n K2 q : ℕ} {t : ℝ} (hq : q = n * K2) (hn : (n : ℝ) = Real.exp t) (ht : Real.log 2 ≤ t)
    (hq0 : 0 < q) : ∃ K : ℕ, (K : ℝ) ≤ (8 + 4 * K2) * t ∧ (1 / 2 : ℝ) ^ K < 1 / (q : ℝ) ^ 2 := by
  have hth : 1 / 2 < t := log_two_gt.trans_le ht
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have h0 : 0 ≤ (4 + 4 * (K2 : ℝ)) * t := by positivity
  refine ⟨⌈(4 + 4 * K2) * t⌉₊ + 1, ?_, ?_⟩
  · have := (Nat.ceil_lt_add_one h0).le
    push_cast; linarith
  · have h1 : (q : ℝ) ≤ Real.exp ((1 + K2) * t) := by
      rw [hq, Nat.cast_mul, hn, add_mul, one_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (nat_le_exp K2 ht) (Real.exp_pos _).le
    have h2 : (q : ℝ) ^ 2 ≤ Real.exp ((2 + 2 * K2) * t) := by
      calc _ ≤ (Real.exp ((1 + K2) * t)) ^ 2 := pow_le_pow_left₀ hqr.le h1 2
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : (4 + 4 * (K2 : ℝ)) * t + 1 ≤ ((⌈(4 + 4 * K2) * t⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil ((4 + 4 * (K2 : ℝ)) * t)]
    have h3 : (2 + 2 * (K2 : ℝ)) * t < ((⌈(4 + 4 * K2) * t⌉₊ + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ Real.log 2 by linarith [log_two_gt])
      have h6 := mul_le_mul_of_nonneg_left log_two_gt.le h0
      linarith [log_two_gt]
    have h7 : (q : ℝ) ^ 2 < 2 ^ (⌈(4 + 4 * K2) * t⌉₊ + 1) := by
      have : (2 : ℝ) ^ (⌈(4 + 4 * K2) * t⌉₊ + 1)
          = Real.exp (((⌈(4 + 4 * K2) * t⌉₊ + 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [this]; exact h2.trans_lt (Real.exp_lt_exp.2 h3)
    rw [one_div_pow]
    exact one_div_lt_one_div_of_lt (by positivity) h7

lemma num_card {n K2 K3 c1 q : ℕ} {t a : ℝ} (hq : q = n * K2) (hn : (n : ℝ) = Real.exp t) (hq0 : 0 < q)
    (ht : Real.log 2 ≤ t) (hK3 : (1 : ℝ) ≤ K3) (hc1 : (c1 : ℝ) = 9 * K2 ^ 2 * K3 ^ 2) (ha : (c1 : ℝ) + 3 ≤ a) :
    ((grid q (q * K3)).card : ℝ) * Real.exp (-(a * t)) * n ≤ 1 := by
  have ht0 : 0 < t := by linarith [log_two_gt]
  have hG : ((grid q (q * K3)).card : ℝ) ≤ c1 * n ^ 2 := by
    have h1 : ((grid q (q * K3)).card : ℝ) ≤ (2 * (q * K3 : ℕ) + 1) ^ 2 := by exact_mod_cast card_grid q (q * K3)
    refine h1.trans ?_
    have h2 : (1 : ℝ) ≤ q * K3 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq0
      nlinarith
    calc ((2 : ℝ) * (q * K3 : ℕ) + 1) ^ 2 ≤ (3 * (q * K3)) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          push_cast; linarith
      _ = _ := by rw [hc1, hq]; push_cast; ring
  have h1 := nat_le_exp c1 ht
  have h2 : ((grid q (q * K3)).card : ℝ) * n ≤ Real.exp ((c1 + 3) * t) := by
    calc _ ≤ ((c1 : ℝ) * (n : ℝ) ^ 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg n)
      _ ≤ (Real.exp (c1 * t) * (n : ℝ) ^ 2) * (n : ℝ) := by gcongr
      _ = _ := by
          rw [hn, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  calc _ = (((grid q (q * K3)).card : ℝ) * n) * Real.exp (-(a * t)) := by ring
    _ ≤ Real.exp ((c1 + 3) * t) * Real.exp (-(a * t)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp ((c1 + 3) * t + -(a * t)) := (Real.exp_add _ _).symm
    _ ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_le_mul_of_nonneg_right ha ht0.le; linarith)

lemma num_mass {n q : ℕ} (hn : 0 < n) (hnq : n ≤ q) {y z : Fin n → ℂ} {ρ : ℝ} (hy : ∑ j, ‖y j‖ ^ 2 ≤ ρ)
    (h : ∀ j, ‖y j - z j‖ ≤ 2 / q) : ∑ j, ‖z j‖ ^ 2 ≤ 2 * ρ + 8 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnqr : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hqr : (0 : ℝ) < q := by linarith
  have h1 : ∀ j, ‖z j‖ ^ 2 ≤ 2 * ‖y j‖ ^ 2 + 8 / n := by
    intro j
    have h2 : ‖z j‖ ≤ ‖y j‖ + 2 / q := by
      have := norm_sub_norm_le (z j) (y j)
      rw [norm_sub_rev] at this; linarith [h j]
    have h3 : (2 / (q : ℝ)) ^ 2 ≤ 4 / n := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hnr]
      nlinarith
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 : (8 : ℝ) / n = 2 * (4 / n) := by ring
    rw [h5]
    nlinarith [sq_nonneg (‖y j‖ - 2 / q)]
  calc _ ≤ ∑ j, (2 * ‖y j‖ ^ 2 + 8 / n) := Finset.sum_le_sum fun j _ => h1 j
    _ = 2 * ∑ j, ‖y j‖ ^ 2 + 8 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; field_simp
    _ ≤ _ := by linarith

lemma num_eta {M ρ' δ θ ε A : ℝ} {i0 : ℕ} (hM : 0 < M) (hρ : 0 < ρ') (hδ : 0 < δ) (hθ : θ = δ / (40 * ρ'))
    (hε : ε = δ / (80 * M * ρ')) (hi0 : (1 / 2 : ℝ) ^ i0 < δ / 40 / (M ^ 4 * ρ' + 1 / θ)) (hA : A ≤ δ / 80) :
    M ^ 4 * ((1 / 2) ^ i0 * ρ') + (θ * ρ' / 2 + (1 / 2) ^ i0 / θ) + (M * ε * ρ' + A) ≤ δ / 16 := by
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have h1 : M ^ 4 * ((1 / 2) ^ i0 * ρ') + (1 / 2) ^ i0 / θ ≤ δ / 40 := by
    rw [lt_div_iff₀ (by positivity)] at hi0
    calc _ = (1 / 2 : ℝ) ^ i0 * (M ^ 4 * ρ' + 1 / θ) := by ring
      _ ≤ _ := hi0.le
  have h2 : θ * ρ' / 2 = δ / 80 := by rw [hθ]; field_simp; norm_num
  have h3 : M * ε * ρ' = δ / 80 := by rw [hε]; field_simp
  linarith

end UniformPhaseLift
