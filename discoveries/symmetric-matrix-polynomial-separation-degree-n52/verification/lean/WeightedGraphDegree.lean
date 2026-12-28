import WeightedGraphDegree.Defs
import WeightedGraphDegree.UpperBound
import WeightedGraphDegree.LowerBound

open Filter Topology

namespace WeightedGraphDegree

/-- The separating degree `D(S_n, H_n)`: for `n ≥ 3`, the least `d : ℕ` such that
    `S_n`-invariant real polynomials (invariant on all real matrices) of total degree `≤ d`
    separate all `S_n`-conjugacy orbits of real symmetric `n × n` matrices; `0` for `n < 3`. -/
noncomputable def separatingDegree (n : ℕ) : ℕ :=
  if h : 3 ≤ n then
    @Nat.find (fun d => Sep n d) (Classical.decPred _) ⟨20 * n ^ 2, sep_upper n h⟩
  else 0

lemma sep_separatingDegree (n : ℕ) (hn : 3 ≤ n) : Sep n (separatingDegree n) := by
  classical
  simp only [separatingDegree, hn, ↓reduceDIte]
  exact @Nat.find_spec (fun d => Sep n d) (Classical.decPred _) ⟨20 * n ^ 2, sep_upper n hn⟩

lemma separatingDegree_le (n d : ℕ) (hn : 3 ≤ n) (hd : Sep n d) :
    separatingDegree n ≤ d := by
  classical
  simp only [separatingDegree, hn, ↓reduceDIte]
  exact @Nat.find_min' (fun d => Sep n d) (Classical.decPred _) ⟨20 * n ^ 2, sep_upper n hn⟩ d hd

/-- Upper bound on the separating degree: `D(S_n, H_n) ≤ 20 * n ^ 2` for every `n ≥ 3`. -/
theorem separatingDegree_le_20n2 (n : ℕ) (hn : 3 ≤ n) :
    separatingDegree n ≤ 20 * n ^ 2 :=
  separatingDegree_le n (20 * n ^ 2) hn (sep_upper n hn)

/-- Consecutive-block lower bound: for `n ≥ 3` and `p = (n - 1) / 2`,
    `p * (p + 1) ≤ D(S_n, H_n)`. -/
theorem separatingDegree_ge_consecutive (n : ℕ) (hn : 3 ≤ n) :
    ((n - 1) / 2) * ((n - 1) / 2 + 1) ≤ separatingDegree n := by
  set p := (n - 1) / 2 with hp_def
  have hp : 1 ≤ p := by omega
  have hpn : p + (p + 1) ≤ n := by omega
  by_contra hlt
  push Not at hlt
  exact not_sep_lower n p hp hpn (separatingDegree n) hlt (sep_separatingDegree n hn)

/-- Explicit quadratic lower bound: `n ^ 2 ≤ 8 * D(S_n, H_n)` for every `n ≥ 3`. -/
theorem n_sq_le_eight_separatingDegree (n : ℕ) (hn : 3 ≤ n) :
    n ^ 2 ≤ 8 * separatingDegree n := by
  set p := (n - 1) / 2 with hp_def
  have hlow : p * (p + 1) ≤ separatingDegree n := separatingDegree_ge_consecutive n hn
  have h1 : n ≤ 2 * (p + 1) := by omega
  have h2 : n ^ 2 ≤ 4 * (p + 1) ^ 2 := by nlinarith
  have h3 : (p + 1) ^ 2 ≤ 2 * (p * (p + 1)) := by
    have hp : 1 ≤ p := by omega
    nlinarith
  omega

lemma separatingDegree_pos (n : ℕ) (hn : 3 ≤ n) : 0 < separatingDegree n := by
  have h := n_sq_le_eight_separatingDegree n hn
  nlinarith

/-- Single log-ratio bound: `|log D(n) / log n - 2| ≤ log 20 / log n` for `n ≥ 3`. -/
theorem abs_log_ratio_sub_two_le (n : ℕ) (hn : 3 ≤ n) :
    |Real.log (separatingDegree n : ℝ) / Real.log (n : ℝ) - 2| ≤
      Real.log 20 / Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hD_pos : (0 : ℝ) < (separatingDegree n : ℝ) := by
    exact_mod_cast separatingDegree_pos n hn
  have hup_nat : separatingDegree n ≤ 20 * n ^ 2 := separatingDegree_le_20n2 n hn
  have hlow_nat : n ^ 2 ≤ 20 * separatingDegree n := by
    have := n_sq_le_eight_separatingDegree n hn
    omega
  have hup : (separatingDegree n : ℝ) ≤ 20 * (n : ℝ) ^ 2 := by exact_mod_cast hup_nat
  have hlow : (n : ℝ) ^ 2 ≤ 20 * (separatingDegree n : ℝ) := by exact_mod_cast hlow_nat
  have hlog_up : Real.log (separatingDegree n : ℝ) ≤ Real.log 20 + 2 * Real.log (n : ℝ) := by
    calc Real.log (separatingDegree n : ℝ)
        ≤ Real.log (20 * (n : ℝ) ^ 2) := Real.log_le_log hD_pos hup
      _ = Real.log 20 + Real.log ((n : ℝ) ^ 2) :=
          Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 20 + 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_low : 2 * Real.log (n : ℝ) - Real.log 20 ≤ Real.log (separatingDegree n : ℝ) := by
    have h1 : Real.log ((n : ℝ) ^ 2) ≤ Real.log (20 * (separatingDegree n : ℝ)) :=
      Real.log_le_log (by positivity) hlow
    rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hD_pos)] at h1
    norm_num at h1
    linarith
  rw [abs_le]
  constructor
  · have hsub : -Real.log 20 ≤ Real.log (separatingDegree n : ℝ) - 2 * Real.log (n : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hsub (le_of_lt hlogn_pos)
    have hrhs : (-Real.log 20) / Real.log (n : ℝ) = -(Real.log 20 / Real.log (n : ℝ)) := by ring
    have hlhs : (Real.log (separatingDegree n : ℝ) - 2 * Real.log (n : ℝ)) / Real.log (n : ℝ) =
        Real.log (separatingDegree n : ℝ) / Real.log (n : ℝ) - 2 := by
      field_simp [ne_of_gt hlogn_pos]
    linarith
  · have hsub : Real.log (separatingDegree n : ℝ) - 2 * Real.log (n : ℝ) ≤ Real.log 20 := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hsub (le_of_lt hlogn_pos)
    have hlhs : (Real.log (separatingDegree n : ℝ) - 2 * Real.log (n : ℝ)) / Real.log (n : ℝ) =
        Real.log (separatingDegree n : ℝ) / Real.log (n : ℝ) - 2 := by
      field_simp [ne_of_gt hlogn_pos]
    linarith

/-- Main theorem: the separating degree exponent of `D(S_n, H_n)` is `2`,
    i.e., `log D(S_n, H_n) / log n → 2` as `n → ∞`, witnessed by explicit bounds
    `n² / 8 ≤ D(S_n, H_n) ≤ 20 n²` for every `n ≥ 3`. -/
theorem exponent_two :
    Tendsto (fun n : ℕ => Real.log (separatingDegree n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 2) := by
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound_zero : Tendsto (fun n : ℕ => Real.log 20 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  rw [Metric.tendsto_atTop]
  rw [Metric.tendsto_atTop] at hbound_zero
  intro ε hε
  obtain ⟨N, hN⟩ := hbound_zero ε hε
  refine ⟨max N 3, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right N 3) hn
  have hnN : N ≤ n := le_trans (le_max_left N 3) hn
  have hdist : dist (Real.log 20 / Real.log (n : ℝ)) 0 < ε := hN n hnN
  rw [Real.dist_eq, sub_zero] at hdist
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnonneg : 0 ≤ Real.log 20 / Real.log (n : ℝ) :=
    div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt hlogn_pos)
  rw [abs_of_nonneg hnonneg] at hdist
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_log_ratio_sub_two_le n hn3) hdist

/-- Combined theorem: both explicit bounds for all `n ≥ 3` and convergence
    of `log D(n) / log n` to `2`. Note that `lower_bound_pair` even refutes separation by
    polynomials invariant only on symmetric matrices. -/
theorem symmetric_matrix_polynomial_separation_exponent_two :
    (∀ n : ℕ, 3 ≤ n →
      n ^ 2 ≤ 8 * separatingDegree n ∧ separatingDegree n ≤ 20 * n ^ 2) ∧
    (∀ n : ℕ, 3 ≤ n →
      ∃ A B : Fin n × Fin n → ℝ,
        IsSymm A ∧ IsSymm B ∧ NonConjugate A B ∧
        ∀ P : MvPolynomial (Fin n × Fin n) ℝ,
          IsSymmInvariant P → P.totalDegree < ((n - 1) / 2) * ((n - 1) / 2 + 1) →
          MvPolynomial.eval A P = MvPolynomial.eval B P) ∧
    Tendsto (fun n : ℕ => Real.log (separatingDegree n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 2) :=
  ⟨fun n hn => ⟨n_sq_le_eight_separatingDegree n hn, separatingDegree_le_20n2 n hn⟩,
   fun n hn => lower_bound_pair n ((n - 1) / 2) (by omega) (by omega),
   exponent_two⟩

/-- Symmetric-array-only variant: `SymmSep n d` allows polynomials invariant only on
    symmetric real arrays. The exact same bounds `n² ≤ 8 D_symm(n)` and `D_symm(n) ≤ 20 n²`
    hold for all `n ≥ 3`, so `log D_symm(n) / log n → 2` as well. -/
def SymmSep (n d : ℕ) : Prop :=
  ∀ A₀ A₁ : Fin n × Fin n → ℝ,
    IsSymm A₀ → IsSymm A₁ → NonConjugate A₀ A₁ →
    ∃ P : MvPolynomial (Fin n × Fin n) ℝ,
      IsSymmInvariant P ∧ P.totalDegree ≤ d ∧ MvPolynomial.eval A₀ P ≠ MvPolynomial.eval A₁ P

lemma sep_to_symmSep {n d : ℕ} (h : Sep n d) : SymmSep n d := by
  intro A₀ A₁ h₀ h₁ hnc
  obtain ⟨P, hPinv, hPdeg, hPne⟩ := h A₀ A₁ h₀ h₁ hnc
  exact ⟨P, hPinv.toSymm, hPdeg, hPne⟩

noncomputable def symmSeparatingDegree (n : ℕ) : ℕ :=
  if h : 3 ≤ n then
    @Nat.find (fun d => SymmSep n d) (Classical.decPred _)
      ⟨20 * n ^ 2, sep_to_symmSep (sep_upper n h)⟩
  else 0

theorem symmSeparatingDegree_bounds (n : ℕ) (hn : 3 ≤ n) :
    n ^ 2 ≤ 8 * symmSeparatingDegree n ∧ symmSeparatingDegree n ≤ 20 * n ^ 2 := by
  classical
  have hspec : SymmSep n (symmSeparatingDegree n) := by
    simp only [symmSeparatingDegree, hn, ↓reduceDIte]
    exact @Nat.find_spec (fun d => SymmSep n d) (Classical.decPred _)
      ⟨20 * n ^ 2, sep_to_symmSep (sep_upper n hn)⟩
  have hup : symmSeparatingDegree n ≤ 20 * n ^ 2 := by
    simp only [symmSeparatingDegree, hn, ↓reduceDIte]
    exact @Nat.find_min' (fun d => SymmSep n d) (Classical.decPred _)
      ⟨20 * n ^ 2, sep_to_symmSep (sep_upper n hn)⟩ (20 * n ^ 2)
      (sep_to_symmSep (sep_upper n hn))
  set p := (n - 1) / 2
  have hlow_p : p * (p + 1) ≤ symmSeparatingDegree n := by
    by_contra hlt
    push Not at hlt
    obtain ⟨A, B, hA, hB, hnc, hsame⟩ := lower_bound_pair n p (by omega) (by omega)
    obtain ⟨P, hPinv, hPdeg, hPne⟩ := hspec A B hA hB hnc
    exact hPne (hsame P hPinv (lt_of_le_of_lt hPdeg hlt))
  have hlow : n ^ 2 ≤ 8 * symmSeparatingDegree n := by
    have h1 : n ≤ 2 * (p + 1) := by omega
    have h2 : n ^ 2 ≤ 4 * (p + 1) ^ 2 := by nlinarith
    have h3 : (p + 1) ^ 2 ≤ 2 * (p * (p + 1)) := by
      have hp : 1 ≤ p := by omega
      nlinarith
    omega
  exact ⟨hlow, hup⟩

theorem symmSeparatingDegree_exponent_two :
    Tendsto (fun n : ℕ => Real.log (symmSeparatingDegree n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 2) := by
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound_zero : Tendsto (fun n : ℕ => Real.log 20 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  rw [Metric.tendsto_atTop]
  rw [Metric.tendsto_atTop] at hbound_zero
  intro ε hε
  obtain ⟨N, hN⟩ := hbound_zero ε hε
  refine ⟨max N 3, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right N 3) hn
  have hnN : N ≤ n := le_trans (le_max_left N 3) hn
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨hlow_n, hup_n⟩ := symmSeparatingDegree_bounds n hn3
  have hD_pos_nat : 0 < symmSeparatingDegree n := by nlinarith
  have hD_pos : (0 : ℝ) < (symmSeparatingDegree n : ℝ) := by exact_mod_cast hD_pos_nat
  have hup : (symmSeparatingDegree n : ℝ) ≤ 20 * (n : ℝ) ^ 2 := by exact_mod_cast hup_n
  have hlow : (n : ℝ) ^ 2 ≤ 20 * (symmSeparatingDegree n : ℝ) := by exact_mod_cast (by omega : n ^ 2 ≤ 20 * symmSeparatingDegree n)
  have hlog_up : Real.log (symmSeparatingDegree n : ℝ) ≤ Real.log 20 + 2 * Real.log (n : ℝ) := by
    calc Real.log (symmSeparatingDegree n : ℝ)
        ≤ Real.log (20 * (n : ℝ) ^ 2) := Real.log_le_log hD_pos hup
      _ = Real.log 20 + Real.log ((n : ℝ) ^ 2) := Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 20 + 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_low : 2 * Real.log (n : ℝ) - Real.log 20 ≤ Real.log (symmSeparatingDegree n : ℝ) := by
    have h1 : Real.log ((n : ℝ) ^ 2) ≤ Real.log (20 * (symmSeparatingDegree n : ℝ)) :=
      Real.log_le_log (by positivity) hlow
    rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hD_pos)] at h1
    norm_num at h1
    linarith
  have habs : |Real.log (symmSeparatingDegree n : ℝ) / Real.log (n : ℝ) - 2| ≤
      Real.log 20 / Real.log (n : ℝ) := by
    rw [abs_le]
    have hsub1 : -Real.log 20 ≤ Real.log (symmSeparatingDegree n : ℝ) - 2 * Real.log (n : ℝ) := by linarith
    have hsub2 : Real.log (symmSeparatingDegree n : ℝ) - 2 * Real.log (n : ℝ) ≤ Real.log 20 := by linarith
    have hdiv1 := div_le_div_of_nonneg_right hsub1 (le_of_lt hlogn_pos)
    have hdiv2 := div_le_div_of_nonneg_right hsub2 (le_of_lt hlogn_pos)
    have heq : (Real.log (symmSeparatingDegree n : ℝ) - 2 * Real.log (n : ℝ)) / Real.log (n : ℝ) =
        Real.log (symmSeparatingDegree n : ℝ) / Real.log (n : ℝ) - 2 := by
      field_simp [ne_of_gt hlogn_pos]
    have hneg : (-Real.log 20) / Real.log (n : ℝ) = -(Real.log 20 / Real.log (n : ℝ)) := by ring
    exact ⟨by linarith, by linarith⟩
  have hdist : dist (Real.log 20 / Real.log (n : ℝ)) 0 < ε := hN n hnN
  rw [Real.dist_eq, sub_zero] at hdist
  have hnonneg : 0 ≤ Real.log 20 / Real.log (n : ℝ) :=
    div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt hlogn_pos)
  rw [abs_of_nonneg hnonneg] at hdist
  rw [Real.dist_eq]
  exact lt_of_le_of_lt habs hdist

end WeightedGraphDegree

#print axioms WeightedGraphDegree.small_filter_step
#print axioms WeightedGraphDegree.large_filter_step
#print axioms WeightedGraphDegree.sep_upper
#print axioms WeightedGraphDegree.lower_bound_pair
#print axioms WeightedGraphDegree.not_sep_lower
#print axioms WeightedGraphDegree.separatingDegree_le_20n2
#print axioms WeightedGraphDegree.n_sq_le_eight_separatingDegree
#print axioms WeightedGraphDegree.abs_log_ratio_sub_two_le
#print axioms WeightedGraphDegree.exponent_two
#print axioms WeightedGraphDegree.symmetric_matrix_polynomial_separation_exponent_two
#print axioms WeightedGraphDegree.symmSeparatingDegree_bounds
#print axioms WeightedGraphDegree.symmSeparatingDegree_exponent_two
