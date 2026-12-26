import Switch.Classes
import Switch.CutCount
import Switch.Concentration
import Switch.Flow
import Switch.Koenig
import Switch.Dyadic
import Switch.Levels
import Switch.Targets
import Switch.SelFacts
import Switch.Scheme
import Switch.ProbTools
import Switch.Residual
import Switch.Terminal
import Switch.PolicyMain
import Switch.Stationary

/-! # Main theorem: near-linear queue scaling for every admissible rate matrix -/

open scoped BigOperators ENNReal

namespace Switch

theorem policyStatement : PolicyStatement :=
  policy classes
    (scheme levels (targets (concentration cutCount probTools)) (selFacts flow)
      (concentration cutCount probTools) probTools)
    (dyadic koenig) koenig (terminal probTools) (residual probTools) probTools

/-- `Q*(n, λ) ≤ C (1 + ln 2n)^3 n / (1 - ρ(λ))` with an absolute constant `C`. -/
theorem Qstar_le_polylog :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ lam : Fin n → Fin n → ℝ,
      (∀ i j, 0 ≤ lam i j ∧ lam i j ≤ 1) → 0 < load lam → load lam < 1 →
      Qstar lam ≤ ENNReal.ofReal (C * (1 + Real.log (2 * n)) ^ 3 * n / (1 - load lam)) := by
  obtain ⟨C, hC, h⟩ := policyStatement
  refine ⟨2 * C, by linarith, ?_⟩
  intro n hn lam hlam h0 h1
  have hrow : ∀ i, ∑ j, lam i j ≤ load lam := fun i =>
    (le_ciSup (f := fun i => ∑ j, lam i j) (Set.finite_range _).bddAbove i).trans (le_max_left _ _)
  have hcol : ∀ j, ∑ i, lam i j ≤ load lam := fun j =>
    (le_ciSup (f := fun j => ∑ i, lam i j) (Set.finite_range _).bddAbove j).trans (le_max_right _ _)
  have hA : Adm lam := ⟨fun i j => (hlam i j).1, fun i j => (hlam i j).2,
    fun i => (hrow i).trans h1.le, fun j => (hcol j).trans h1.le⟩
  have hlt : ∀ i j, lam i j < 1 := fun i j =>
    lt_of_le_of_lt ((Finset.single_le_sum (f := fun j => lam i j) (fun j _ => (hlam i j).1)
      (Finset.mem_univ j)).trans (hrow i)) h1
  have hΛ := one_le_Lam' hn
  set ε := min (1 - load lam) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hd : ∀ v, degR lam v ≤ 1 - ε := by
    intro v
    have h2 : ε ≤ 1 - load lam := min_le_left _ _
    cases v with
    | inl i => exact (hrow i).trans (by linarith)
    | inr j => exact (hcol j).trans (by linarith)
  obtain ⟨ψ, B0, hψ⟩ := h n hn lam hA ε hε0 (min_le_right _ _) hd
  have hb : 0 ≤ C * Lam n ^ 3 * n / ε := by positivity
  obtain ⟨π, _, hπ⟩ := stationary probTools n lam hA.nonneg hlt ψ _ B0 hb hψ
  refine (iInf_le _ π).trans (hπ.trans (ENNReal.ofReal_le_ofReal ?_))
  have h3 : (1 - load lam) / 2 ≤ ε := le_min (by linarith) (by linarith)
  have h4 : 0 < (1 - load lam) / 2 := by linarith
  calc C * Lam n ^ 3 * n / ε ≤ C * Lam n ^ 3 * n / ((1 - load lam) / 2) := by gcongr
    _ = 2 * C * (1 + Real.log (2 * n)) ^ 3 * n / (1 - load lam) := by unfold Lam; field_simp

/-- **Main theorem.** For every `δ > 0` there is `c = c(δ)` such that for all `n ≥ 1` and all rate
matrices `λ ∈ [0,1]^{n×n}` with `0 < ρ(λ) < 1`: `Q*(n, λ) ≤ c n^(1+δ) / (1 - ρ(λ))`. -/
theorem optimal_scaling :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ lam : Fin n → Fin n → ℝ,
      (∀ i j, 0 ≤ lam i j ∧ lam i j ≤ 1) → 0 < load lam → load lam < 1 →
      Qstar lam ≤ ENNReal.ofReal (c * (n : ℝ) ^ (1 + δ) / (1 - load lam)) := by
  intro δ hδ
  obtain ⟨C, hC, h⟩ := Qstar_le_polylog
  refine ⟨C * (2 + 3 / δ) ^ 3, by positivity, ?_⟩
  intro n hn lam hlam h0 h1
  refine (h n hn lam hlam h0 h1).trans (ENNReal.ofReal_le_ofReal ?_)
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h2 : 1 + Real.log (2 * n) ≤ (2 + 3 / δ) * (n:ℝ) ^ (δ / 3) := by
    have h3 : Real.log n ≤ (n:ℝ) ^ (δ / 3) / (δ / 3) :=
      Real.log_le_rpow_div hn0.le (by positivity)
    have h4 : (1:ℝ) ≤ (n:ℝ) ^ (δ / 3) := Real.one_le_rpow hnR (by positivity)
    have h5 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [Real.log_mul (by norm_num) hn0.ne']
    have h6 : (n:ℝ) ^ (δ / 3) / (δ / 3) = 3 / δ * (n:ℝ) ^ (δ / 3) := by field_simp
    rw [h6] at h3
    nlinarith
  have h7 : 0 ≤ 1 + Real.log (2 * n) := zero_le_one.trans (one_le_Lam' hn)
  have h8 : ((n:ℝ) ^ (δ / 3)) ^ 3 = (n:ℝ) ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
  have h9 : (1 + Real.log (2 * n)) ^ 3 ≤ (2 + 3 / δ) ^ 3 * (n:ℝ) ^ δ := by
    calc _ ≤ ((2 + 3 / δ) * (n:ℝ) ^ (δ / 3)) ^ 3 := by gcongr
      _ = _ := by rw [mul_pow, h8]
  have h10 : (0:ℝ) < 1 - load lam := by linarith
  have h11 : (n:ℝ) ^ (1 + δ) = n * (n:ℝ) ^ δ := by rw [Real.rpow_add hn0, Real.rpow_one]
  rw [h11]
  have h12 : C * (1 + Real.log (2 * n)) ^ 3 * n ≤ C * ((2 + 3 / δ) ^ 3 * (n:ℝ) ^ δ) * n := by gcongr
  calc _ ≤ C * ((2 + 3 / δ) ^ 3 * (n:ℝ) ^ δ) * n / (1 - load lam) := by gcongr
    _ = _ := by ring

/-- The hypotheses are satisfiable by a non-uniform rate matrix of size 2, and the bound is then finite. -/
theorem nonvacuity_witness :
    ∃ (n : ℕ) (lam : Fin n → Fin n → ℝ), 2 ≤ n ∧ (∀ i j, 0 ≤ lam i j ∧ lam i j ≤ 1) ∧
      0 < load lam ∧ load lam < 1 ∧ (∃ i j i' j', lam i j ≠ lam i' j') ∧ Qstar lam ≠ ⊤ := by
  let lam : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 / 2 else 1 / 4
  have hrow : ∀ i, ∑ j, lam i j = 3 / 4 := by
    intro i; fin_cases i <;> simp [lam, Fin.sum_univ_two] <;> norm_num
  have hcol : ∀ j, ∑ i, lam i j = 3 / 4 := by
    intro j; fin_cases j <;> simp [lam, Fin.sum_univ_two] <;> norm_num
  have hload : load lam = 3 / 4 := by simp [load, hrow, hcol]
  have hb : ∀ i j, 0 ≤ lam i j ∧ lam i j ≤ 1 := by
    intro i j; simp only [lam]; split <;> norm_num
  obtain ⟨C, _, h⟩ := Qstar_le_polylog
  refine ⟨2, lam, le_rfl, hb, by rw [hload]; norm_num, by rw [hload]; norm_num,
    ⟨0, 0, 0, 1, by norm_num [lam]⟩, ?_⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (h 2 (by norm_num) lam hb (by rw [hload]; norm_num) (by rw [hload]; norm_num))

end Switch
