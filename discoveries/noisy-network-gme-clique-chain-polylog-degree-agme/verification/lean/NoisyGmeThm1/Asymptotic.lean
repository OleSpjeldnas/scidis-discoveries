import NoisyGmeThm1.Main

/-! Degree equality and asymptotic consequences of the pointwise bound in Theorem 1. -/

open Filter Asymptotics

namespace NoisyGmeThm1

noncomputable abbrev graphOrder (n : ℕ) := Fintype.card (GVert (n + 2) (mParam (n + 2)))

theorem degree_eq (n : ℕ) (hn : 1 ≤ n) :
    (Gseq n).maxDegree = 3 * mParam (n + 2) - 1 :=
  cliqueChain_maxDegree (by omega) (Nat.add_le_add_right (Nat.one_le_pow _ _ (by decide)) 2)

/-- The explicit upper bound itself grows at most as the claimed power of the logarithm. -/
theorem degree_bound_bigO :
    (fun n => 15 * (max 128 (4 * Real.log (graphOrder n : ℝ) / Real.log (4 / 3))) ^
      (Real.log 5 / Real.log 2) + 5) =O[atTop]
    (fun n => Real.log (graphOrder n : ℝ) ^ (Real.log 5 / Real.log 2)) := by
  let c := Real.log 5 / Real.log 2
  let b := Real.log (4 / 3)
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hc : 0 ≤ c := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have ht : Tendsto (fun n => Real.log (graphOrder n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp theorem_1.2.1)
  refine isBigO_iff.mpr ⟨15 * (4 / b) ^ c + 5, ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (32*b))] with n h1 h2
  let t := Real.log (graphOrder n : ℝ)
  change 1 ≤ t at h1
  change 32*b ≤ t at h2
  have hm : 128 ≤ 4*t/b := (le_div_iff₀ hb).mpr (by linarith)
  have hp : 1 ≤ t ^ c := Real.one_le_rpow h1 hc
  have ht0 : 0 ≤ t := by linarith
  change ‖15 * (max 128 (4*t/b)) ^ c + 5‖ ≤ _ * ‖t ^ c‖
  rw [max_eq_right hm, show 4*t/b = (4/b)*t by ring,
    Real.mul_rpow (by positivity) ht0, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity : 0 ≤ t^c)]
  linarith

theorem degree_bigO :
    (fun n => ((Gseq n).maxDegree : ℝ)) =O[atTop]
    (fun n => Real.log (graphOrder n : ℝ) ^ (Real.log 5 / Real.log 2)) := by
  refine IsBigO.trans ?_ degree_bound_bigO
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [one_mul]
  refine le_trans ?_ (Real.le_norm_self _)
  rw [Real.norm_of_nonneg (by positivity)]
  exact theorem_1.2.2.1 n hn

end NoisyGmeThm1
