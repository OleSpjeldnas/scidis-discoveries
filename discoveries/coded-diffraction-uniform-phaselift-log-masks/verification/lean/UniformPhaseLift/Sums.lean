import UniformPhaseLift.Chain

open MeasureTheory Set

namespace UniformPhaseLift

variable {n : ℕ} {z : Fin n → ℂ} {i0 : ℕ}

lemma sum_pm (z : Fin n → ℂ) (i0 K : ℕ) :
    ∑ k ∈ Finset.range K, pm z (i0 + k) + ∑ j ∈ lev z i0, ‖z j‖ ^ 2 = ∑ j ∈ lev z (i0 + K), ‖z j‖ ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← add_assoc i0 K 1, ← lev_succ, Finset.sum_union (lev_disj z _), ← ih]
    unfold pm; ring

lemma sum_pm_le {ρ : ℝ} (hz : ∑ j, ‖z j‖ ^ 2 ≤ ρ) (i0 K : ℕ) : ∑ k ∈ Finset.range K, pm z (i0 + k) ≤ ρ := by
  have h1 := sum_pm z i0 K
  have h2 : 0 ≤ ∑ j ∈ lev z i0, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h3 : ∑ j ∈ lev z (i0 + K), ‖z j‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  linarith

lemma sum_geom (i0 K : ℕ) : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (i0 + k) ≤ 2 * (1 / 2) ^ i0 := by
  have : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (i0 + k) = 2 * (1 / 2) ^ i0 - 2 * (1 / 2) ^ (i0 + K) := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih, ← add_assoc, pow_succ]; ring
  rw [this]; linarith [show (0 : ℝ) < (1 / 2) ^ (i0 + K) by positivity]

lemma sum_tail {t : ℝ} (ht : 0 ≤ t) (i0 K : ℕ) :
    ∑ k ∈ Finset.range K, (if (1 / 2 : ℝ) ^ (i0 + k + 1) < t then (1 / 2 : ℝ) ^ (i0 + k) else 0) ≤ 4 * t := by
  have key : ∑ k ∈ Finset.range K, (if (1 / 2 : ℝ) ^ (i0 + k + 1) < t then (1 / 2 : ℝ) ^ (i0 + k) else 0)
      ≤ 2 * min ((1 / 2 : ℝ) ^ i0) (2 * t) - 2 * min ((1 / 2 : ℝ) ^ (i0 + K)) (2 * t) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hp : (0 : ℝ) < (1 / 2) ^ (i0 + K) := by positivity
      have e : (1 / 2 : ℝ) ^ (i0 + (K + 1)) = (1 / 2) ^ (i0 + K) / 2 := by rw [← add_assoc, pow_succ]; ring
      have e' : (1 / 2 : ℝ) ^ (i0 + K + 1) = (1 / 2) ^ (i0 + K) / 2 := by rw [pow_succ]; ring
      rw [e, e']
      split_ifs with h
      · rw [min_eq_left (show (1 / 2 : ℝ) ^ (i0 + K) / 2 ≤ 2 * t by linarith)]
        rw [min_eq_left (show (1 / 2 : ℝ) ^ (i0 + K) ≤ 2 * t by linarith)] at ih
        linarith
      · have : min ((1 / 2 : ℝ) ^ (i0 + K) / 2) (2 * t) ≤ min ((1 / 2 : ℝ) ^ (i0 + K)) (2 * t) :=
          min_le_min_right _ (by linarith)
        linarith
  have h1 : min ((1 / 2 : ℝ) ^ i0) (2 * t) ≤ 2 * t := min_le_right _ _
  have h2 : 0 ≤ min ((1 / 2 : ℝ) ^ (i0 + K)) (2 * t) := le_min (by positivity) (by linarith)
  linarith

lemma sum_card {ρ : ℝ} (hz : ∑ j, ‖z j‖ ^ 2 ≤ ρ) (i0 K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (i0 + k) * ((lev z (i0 + k + 1)).card : ℝ) ≤ 4 * ρ := by
  have h1 : ∀ k, (1 / 2 : ℝ) ^ (i0 + k) * ((lev z (i0 + k + 1)).card : ℝ)
      = ∑ j, (if (1 / 2 : ℝ) ^ (i0 + k + 1) < ‖z j‖ ^ 2 then (1 / 2 : ℝ) ^ (i0 + k) else 0) := by
    intro k
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ j, 4 * ‖z j‖ ^ 2 := Finset.sum_le_sum fun j _ => sum_tail (by positivity) i0 K
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

lemma sum_four_le (z : Fin n → ℂ) (i : ℕ) : ∑ j ∈ J z i, ‖z j‖ ^ 4 ≤ (1 / 2) ^ i * pm z i := by
  unfold pm; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have := sq_le_of_mem_J hj
  calc ‖z j‖ ^ 4 = ‖z j‖ ^ 2 * ‖z j‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)

lemma sqrt_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (a - b)]

/-- Total allowed deviation. -/
lemma sum_eta_le {M ε θ ρ : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hθ : 0 < θ) (_hρ : 0 ≤ ρ)
    (hz : ∑ j, ‖z j‖ ^ 2 ≤ ρ) (L i0 K : ℕ) :
    ∑ k ∈ Finset.range K, eta M ε L z (i0 + k)
      ≤ M ^ 4 * ((1 / 2) ^ i0 * ρ) + (θ * ρ / 2 + (1 / 2) ^ i0 / θ) + (M * ε * ρ + M * K / (ε * L)) := by
  have hpt : ∀ k, eta M ε L z (i0 + k) ≤ M ^ 4 * ((1 / 2) ^ i0 * pm z (i0 + k))
      + (θ * pm z (i0 + k) / 2 + (1 / 2) ^ (i0 + k) / (2 * θ)) + (M * ε * pm z (i0 + k) + M / (ε * L)) := by
    intro k
    have hp := pm_nonneg z (i0 + k)
    have h4 := sum_four_le z (i0 + k)
    have hpow : (1 / 2 : ℝ) ^ (i0 + k) ≤ (1 / 2) ^ i0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h1 : ∑ j ∈ J z (i0 + k), ‖z j‖ ^ 4 ≤ (1 / 2) ^ i0 * pm z (i0 + k) :=
      h4.trans (mul_le_mul_of_nonneg_right hpow hp)
    have h2 : √(∑ j ∈ J z (i0 + k), ‖z j‖ ^ 4) ≤ θ * pm z (i0 + k) / 2 + (1 / 2) ^ (i0 + k) / (2 * θ) := by
      refine (Real.sqrt_le_sqrt h4).trans ?_
      have e : (1 / 2 : ℝ) ^ (i0 + k) * pm z (i0 + k) = (θ * pm z (i0 + k)) * ((1 / 2) ^ (i0 + k) / θ) := by
        field_simp
      rw [e]
      refine (sqrt_mul_le (by positivity) (by positivity)).trans (le_of_eq ?_)
      field_simp
    unfold eta
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ M ^ 4 by positivity)
    have e2 : M * (ε * pm z (i0 + k) + 1 / (ε * L)) = M * ε * pm z (i0 + k) + M / (ε * L) := by ring
    linarith
  refine (Finset.sum_le_sum fun k _ => hpt k).trans ?_
  have hS := sum_pm_le hz i0 K
  have hG := sum_geom i0 K
  set Sg := ∑ k ∈ Finset.range K, pm z (i0 + k)
  have e : ∑ k ∈ Finset.range K, (M ^ 4 * ((1 / 2) ^ i0 * pm z (i0 + k))
      + (θ * pm z (i0 + k) / 2 + (1 / 2) ^ (i0 + k) / (2 * θ)) + (M * ε * pm z (i0 + k) + M / (ε * L)))
      = M ^ 4 * ((1 / 2) ^ i0 * Sg) + (θ * Sg / 2 + (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (i0 + k)) / (2 * θ))
        + (M * ε * Sg + M * K / (ε * L)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Sg]
    ring
  rw [e]
  have g1 : M ^ 4 * ((1 / 2) ^ i0 * Sg) ≤ M ^ 4 * ((1 / 2) ^ i0 * ρ) := by gcongr
  have g2 : θ * Sg / 2 ≤ θ * ρ / 2 := by gcongr
  have g3 : (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (i0 + k)) / (2 * θ) ≤ (1 / 2) ^ i0 / θ := by
    rw [div_le_div_iff₀ (by positivity) hθ]; nlinarith
  have g4 : M * ε * Sg ≤ M * ε * ρ := by gcongr
  linarith

/-- Total energy of the modification: no logarithm is lost. -/
lemma sum_energy_le {M ρ β : ℝ} (hβ : 0 ≤ β) (hz : ∑ j, ‖z j‖ ^ 2 ≤ ρ) {L : ℕ} (hL : 0 < L)
    {h : ℕ → ℝ} (hh : ∀ N, h N ≤ β ^ 2 * L * (N + 1)) (i0 K : ℕ) :
    ∑ k ∈ Finset.range K, 4 * M ^ 2 * (1 / 2) ^ (i0 + k) * Rb h L z (i0 + k)
      ≤ 8 * M ^ 2 * β * (5 * ρ + 4) * L := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hpt : ∀ k, 4 * M ^ 2 * (1 / 2) ^ (i0 + k) * Rb h L z (i0 + k)
      ≤ 8 * M ^ 2 * β * L * (pm z (i0 + k) + 2 * (1 / 2) ^ (i0 + k)
        + (1 / 2) ^ (i0 + k) * ((lev z (i0 + k + 1)).card : ℝ)) := by
    intro k
    set i := i0 + k
    set N : ℝ := ((lev z (i + 1)).card : ℝ) with hN
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have hp := pm_nonneg z i
    have hq : (0 : ℝ) < (1 / 2) ^ i := by positivity
    have h22 : (2 : ℝ) ^ (i + 1) * (1 / 2) ^ i = 2 := by
      rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
    have hV0 : 0 ≤ Vb L z i := by unfold Vb; positivity
    have h1 : (1 / 2 : ℝ) ^ i * √(Vb L z i * h (lev z (i + 1)).card)
        ≤ β * L * √(2 * (pm z i + (1 / 2) ^ i) * ((1 / 2) ^ i * (N + 1))) := by
      have h2 : Vb L z i * h (lev z (i + 1)).card ≤ Vb L z i * (β ^ 2 * L * (N + 1)) :=
        mul_le_mul_of_nonneg_left (hh _) hV0
      have e1 : (1 / 2 : ℝ) ^ i * √(Vb L z i * (β ^ 2 * L * (N + 1)))
          = β * L * √(2 * (pm z i + (1 / 2) ^ i) * ((1 / 2) ^ i * (N + 1))) := by
        rw [← Real.sqrt_sq (show 0 ≤ (1 / 2 : ℝ) ^ i by positivity),
          ← Real.sqrt_sq (show 0 ≤ β * L by positivity), ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_mul (by positivity)]
        congr 1
        rw [Real.sqrt_sq (show 0 ≤ (1 / 2 : ℝ) ^ i by positivity)]
        unfold Vb
        linear_combination (β ^ 2 * L ^ 2 * (pm z i + (1 / 2) ^ i) * (N + 1) * (1 / 2) ^ i) * h22
      rw [← e1]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) hq.le
    have h3 : √(2 * (pm z i + (1 / 2) ^ i) * ((1 / 2) ^ i * (N + 1)))
        ≤ pm z i + (1 / 2) ^ i + (1 / 2) ^ i * (N + 1) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_nonneg (pm z i + (1 / 2) ^ i), sq_nonneg ((1 / 2) ^ i * (N + 1))]
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 (show 0 ≤ β * L by positivity))
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 8 * M ^ 2 by positivity)
    unfold Rb
    calc _ = 8 * M ^ 2 * ((1 / 2 : ℝ) ^ i * √(Vb L z i * h (lev z (i + 1)).card)) := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  refine (Finset.sum_le_sum fun k _ => hpt k).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have g1 := sum_pm_le hz i0 K
  have g2 := sum_geom i0 K
  have g3 := sum_card hz i0 K
  have g4 : (1 / 2 : ℝ) ^ i0 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : 8 * M ^ 2 * β * (5 * ρ + 4) * L = 8 * M ^ 2 * β * L * (5 * ρ + 4) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end UniformPhaseLift
