import PutinarCornerLB.QReduction

/-!
# Main theorem: `sosdeg_g(g₁ g₂ + ε) ≥ c ε^{-1/4}` at every transversal corner

From `reduction`: `c_* < ε · (max d 1)⁴` for every certificate degree `d`. With `ε₀ = c_*`
this forces `d ≥ 1`, and then `c_*^{1/4} ε^{-1/4} ≤ d`.
-/

noncomputable section

namespace PutinarCornerLB

theorem localBranchA_holds : LocalBranchA := by
  intro n m g z hc
  obtain ⟨K, ρ0, hK, hρ0, hred⟩ := reduction g z hc
  have hcs : 0 < cstarOf K ρ0 := cstarOf_pos hK hρ0
  refine ⟨cstarOf K ρ0 ^ ((1 : ℝ) / 4), by positivity, cstarOf K ρ0, hcs, ?_⟩
  intro ε hε hεlt d hcert
  have key := hred ε hε d hcert
  have hd1 : 1 ≤ d := by
    by_contra h
    push Not at h
    have h1 : max d 1 = 1 := by omega
    rw [h1] at key
    norm_num at key
    linarith
  have hmax : max d 1 = d := by omega
  rw [hmax] at key
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have h1 : cstarOf K ρ0 / ε < (d : ℝ) ^ 4 := by rw [div_lt_iff₀ hε]; linarith
  have h2 : (cstarOf K ρ0 / ε) ^ ((1 : ℝ) / 4) ≤ ((d : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) h1.le (by norm_num)
  have h3 : ((d : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
  have h4 : cstarOf K ρ0 ^ ((1 : ℝ) / 4) * ε ^ (-(1 / 4 : ℝ)) =
      (cstarOf K ρ0 / ε) ^ ((1 : ℝ) / 4) := by
    rw [Real.div_rpow hcs.le hε.le, Real.rpow_neg hε.le]
    ring
  rw [h4]
  linarith

theorem branchA_holds : BranchA := by
  intro n m g z _ _ hc
  exact localBranchA_holds n m g z hc

end PutinarCornerLB

#print axioms PutinarCornerLB.localBranchA_holds
#print axioms PutinarCornerLB.branchA_holds
