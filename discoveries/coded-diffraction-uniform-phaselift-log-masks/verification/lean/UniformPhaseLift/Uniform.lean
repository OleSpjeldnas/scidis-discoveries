import UniformPhaseLift.Union
import UniformPhaseLift.Numeric

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace UniformPhaseLift

lemma cav_round {X : Type*} {v : X → ℂ} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ x, ‖v x‖ ≤ M) {L n : ℕ}
    (hL : 0 < L) (hn : 0 < n) {y z : Fin n → ℂ} {r : ℝ} (h : ∀ j, ‖y j - z j‖ ≤ r) (x : Fin L × Fin n → X) :
    |cav v y Finset.univ x - cav v z Finset.univ x| ≤ M * n * r := by
  unfold cav
  rw [← avg_sub]
  refine (abs_avg_le _).trans ((avg_mono (g := fun _ _ => M * n * r) fun l k => ?_).trans
    (le_of_eq (avg_const hL hn _)))
  refine (abs_cos_sub_cos _ _).trans ?_
  have e : S v y Finset.univ x l k - S v z Finset.univ x l k
      = ∑ j, v (x (l, j)) * (E n j k * (y j - z j)) := by
    unfold S; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _j : Fin n, M * r := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, norm_E, one_mul]
        exact mul_le_mul (hv _) (h j) (norm_nonneg _) hM
    _ = _ := by simp; ring

/-- **The uniform law.** With `L ≥ C ω log n` masks, the average of `cos (Re ŷ)` is within `δ` of its mean for
all `y` of bounded energy simultaneously, except with probability `n^{-4ω}`. -/
theorem uniform_cos {M ρ δ : ℝ} (hM : 1 ≤ M) (hρ : 0 ≤ ρ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ ω : ℝ, 1 ≤ ω → ∀ L : ℕ, C * ω * Real.log n ≤ L →
      ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [CompactSpace X]
        [SecondCountableTopology X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
        (v : X → ℂ) (κ : ℂ), Law ν v M κ → Continuous v → (Even n → κ = 0) →
      ∃ B : Set (Fin L × Fin n → X), MeasurableSet B ∧
        P (Fin L × Fin n) ν B ≤ ENNReal.ofReal (Real.exp (-(4 * ω * Real.log n))) ∧
        ∀ d ∉ B, ∀ y : Fin n → ℂ, ∑ j, ‖y j‖ ^ 2 ≤ ρ →
          |cav v y Finset.univ d - ∫ x, cav (L := L) v y Finset.univ x ∂(P (Fin L × Fin n) ν)| ≤ δ := by
  have hM0 : 0 < M := by linarith
  obtain ⟨K2, hK2⟩ := exists_nat_ge (max (16 * M / δ) 1)
  obtain ⟨K3, hK3⟩ := exists_nat_ge (√ρ + 1)
  have hK2a : 16 * M / δ ≤ K2 := (le_max_left _ _).trans hK2
  have hK2b : (1 : ℝ) ≤ K2 := (le_max_right _ _).trans hK2
  have hK3a : (1 : ℝ) ≤ K3 := by linarith [Real.sqrt_nonneg ρ]
  obtain ⟨ρ', hρ'⟩ : ∃ r, r = 2 * ρ + 8 := ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := by rw [hρ']; positivity
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ, (c1 : ℝ) = 9 * K2 ^ 2 * K3 ^ 2 := ⟨9 * K2 ^ 2 * K3 ^ 2, by push_cast; ring⟩
  have hc10 : (0 : ℝ) ≤ c1 := Nat.cast_nonneg _
  obtain ⟨a2, ha2⟩ : ∃ r : ℝ, r = 8 + 4 * K2 := ⟨_, rfl⟩
  have ha20 : 0 < a2 := by rw [ha2]; positivity
  obtain ⟨a, ha⟩ : ∃ r : ℝ, r = c1 + a2 + 20 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨θ, hθ⟩ : ∃ r, r = δ / (40 * ρ') := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ r, r = δ / (80 * M * ρ') := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨i0, hi0⟩ : ∃ i0 : ℕ, (1 / 2 : ℝ) ^ i0 < δ / 40 / (M ^ 4 * ρ' + 1 / θ) :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ r, r = (δ / 8) ^ 2 / (8 * M ^ 2 * (5 * ρ' + 4)) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  obtain ⟨g, hg⟩ : ∃ r, r = δ ^ 2 / (128 * M ^ 2 * ρ') := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  obtain ⟨N0, hN0⟩ : ∃ r : ℝ, r = ρ' * 2 ^ i0 := ⟨_, rfl⟩
  have hN00 : 0 < N0 := by rw [hN0]; positivity
  have p1 : 0 < a / β ^ 2 := by positivity
  have p2 : 0 < 80 * M * a2 / (ε * δ) := by positivity
  have p3 : 0 < (a * (N0 + 1) + 1) / g := by positivity
  refine ⟨a / β ^ 2 + 80 * M * a2 / (ε * δ) + (a * (N0 + 1) + 1) / g, by linarith, ?_⟩
  intro n hn ω hω L hL X _ _ _ _ _ _ ν _ v κ hlaw hv hκ
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hnr0 : (0 : ℝ) < n := by linarith
  have ht2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnr
  have hnt : (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hnr0).symm
  rw [mul_assoc] at hL
  rw [mul_assoc 4 ω]
  generalize Real.log n = t at hL ht2 hnt ⊢
  have hth : 1 / 2 < t := log_two_gt.trans_le ht2
  have ht0 : 0 < t := by linarith
  have hW : t ≤ ω * t := le_mul_of_one_le_left ht0.le hω
  generalize ω * t = W at hL hW ⊢
  have hW0 : 0 < W := by linarith
  have q1 := mul_pos p1 hW0
  have q2 := mul_pos p2 hW0
  have q3 := mul_pos p3 hW0
  have hLr : (0 : ℝ) < L := by linarith
  have hLp : 0 < L := by exact_mod_cast hLr
  have hC1 : a * W ≤ L * β ^ 2 := by
    have : a / β ^ 2 * W ≤ L := by linarith
    rwa [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
  have hC2 : 80 * M * a2 * W ≤ L * (ε * δ) := by
    have : 80 * M * a2 / (ε * δ) * W ≤ L := by linarith
    rwa [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
  have hC3 : (a * (N0 + 1) + 1) * W ≤ L * g := by
    have : (a * (N0 + 1) + 1) / g * W ≤ L := by linarith
    rwa [div_mul_eq_mul_div, div_le_iff₀ hg0] at this
  clear hL p1 p2 p3 q1 q2 q3
  -- grid
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = n * K2 := ⟨_, rfl⟩
  have hK2n : 0 < K2 := by exact_mod_cast (show (0 : ℝ) < K2 by linarith)
  have hq0 : 0 < q := by rw [hq]; exact Nat.mul_pos hn0 hK2n
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqe : (q : ℝ) = n * K2 := by rw [hq]; push_cast; ring
  have hnq : n ≤ q := by rw [hq]; exact Nat.le_mul_of_pos_right n hK2n
  obtain ⟨K, hKle, hKbig⟩ := num_K hq hnt ht2 hq0
  rw [← ha2] at hKle
  have hb := num_card (a := a) hq hnt hq0 ht2 hK3a hc1 (by linarith)
  have hcge : 1 ≤ a * W := by
    have h1 : 20 * W ≤ a * W := mul_le_mul_of_nonneg_right (by linarith) hW0.le
    linarith
  have hbase : ∀ N : ℕ, (N : ℝ) ≤ ρ' * 2 ^ i0 →
      2 * Real.exp (-2 * (δ / 8) ^ 2 / (4 * M ^ 2 * ρ' / L)) ≤ Real.exp (-(a * t * N + a * W)) := by
    intro N hN
    have e1 : -2 * (δ / 8) ^ 2 / (4 * M ^ 2 * ρ' / L) = -(g * L) := by rw [hg]; field_simp; ring
    rw [e1]
    exact num_base ha0 ht2 hW (hN.trans_eq hN0.symm) hN00 hC3
  obtain ⟨B, hBm, hBP, hB⟩ := union_chains (L := L) hlaw hv hκ hLp hn0 hε0 hρ'0 (by positivity : 0 ≤ δ / 8)
    _ (zero_mem_grid _ _) hb (by positivity) hcge i0 K hbase
  refine ⟨B, hBm, hBP.trans (ENNReal.ofReal_le_ofReal
    (num_prob hth hW (Nat.cast_nonneg K) hKle (by linarith) ha20)), ?_⟩
  intro d hd y hy
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℂ, ∀ j, z j = rnd q (y j) := ⟨_, fun _ => rfl⟩
  have hr : ∀ j, ‖y j - z j‖ ≤ 2 / q := fun j => by rw [hz]; exact rnd_sub hq0 _
  have hyj : ∀ j, ‖y j‖ ≤ √ρ := fun j => Real.le_sqrt_of_sq_le
    ((Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)).trans hy)
  have hzG : ∀ j, z j ∈ grid q (q * K3) := fun j => by
    rw [hz]; exact rnd_mem hq0 (by linarith [hyj j])
  have hzρ : ∑ j, ‖z j‖ ^ 2 ≤ ρ' := by rw [hρ']; exact num_mass hn0 hnq hy hr
  obtain ⟨h0, d', hd'⟩ := hB d hd z hzG hzρ
  have hs : supp z ⊆ lev z (i0 + K) := by
    intro j hj
    refine lev_mono z (Nat.le_add_left K i0) (mem_lev.2 (hKbig.trans_le ?_))
    exact grid_nonzero hq0 (hzG j) (Finset.mem_filter.1 hj).2
  have hη : ∑ i ∈ Finset.range K, eta M ε L z (i0 + i) ≤ δ / 16 :=
    (sum_eta_le hM0.le hε0 hθ0 hρ'0.le hzρ L i0 K).trans
      (num_eta hM0 hρ'0 hδ hθ hε hi0 (num_level hM0 hε0 hLr hC2
        (hKle.trans (mul_le_mul_of_nonneg_left hW ha20.le))))
  have he := sum_energy_le (M := M) hβ0.le hzρ hLp (h := fun N => a * t * N + a * W)
    (fun N => num_entropy ha0 hW (Nat.cast_nonneg N) hC1) i0 K
  have hfin := close_of_chain hlaw hκ hLp hn0 hε0 hs hd' h0 hη he
  have hsq : √(8 * M ^ 2 * β * (5 * ρ' + 4)) = δ / 8 := by
    have : 8 * M ^ 2 * β * (5 * ρ' + 4) = (δ / 8) ^ 2 := by rw [hβ]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  rw [hsq] at hfin
  have hround : ∀ x : Fin L × Fin n → X,
      |cav v y Finset.univ x - cav v z Finset.univ x| ≤ δ / 8 := by
    intro x
    refine (cav_round hM0.le hlaw.bd hLp hn0 hr x).trans ?_
    rw [div_le_iff₀ hδ] at hK2a
    have : M * n * (2 / q) = 2 * M / K2 := by rw [hqe]; field_simp
    rw [this, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hint : |∫ x, cav (L := L) v y Finset.univ x ∂(P (Fin L × Fin n) ν)
      - ∫ x, cav (L := L) v z Finset.univ x ∂(P (Fin L × Fin n) ν)| ≤ δ / 8 := by
    have i1 : ∀ w : Fin n → ℂ, Integrable (cav (L := L) v w Finset.univ) (P (Fin L × Fin n) ν) :=
      fun w => integrable_of_bdd (measurable_cav hlaw.meas _ _) ⟨1, fun x => abs_cav_le _ _ _⟩
    rw [← integral_sub (i1 y) (i1 z)]
    exact abs_integral_le_of_bdd hround
  have h1 := hround d
  clear hB hround he hη hs hbase
  rw [abs_le] at h1 hint hfin ⊢
  constructor <;> linarith [h1.1, h1.2, hint.1, hint.2, hfin.1, hfin.2]

end UniformPhaseLift
