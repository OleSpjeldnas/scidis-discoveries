import NoisyGmeThm1.GraphBase
open scoped Matrix ComplexOrder BigOperators
open Matrix
namespace NoisyGmeThm1

noncomputable def noisyBell (ρ : ℕ) :=
  ∑ P : Pauli, (bellWeight (9 / 10) ρ P : ℂ) • bellState P

/-- Keep just the all-identity term in the Bell mixture. -/
theorem chain_bound {V : Type} [Fintype V] [DecidableEq V] {L : ℕ} {a : Fin (L + 1) → V}
    (ha : Function.Injective a) (ρ : ℕ) {i j : V} (hij : i ≠ j)
    {Φ : Matrix (∀ v, chainSpace a v) (∀ v, chainSpace a v) ℂ →ₗ[ℂ]
      Matrix (∀ v, pairSpace i j v) (∀ v, pairSpace i j v) ℂ}
    (hl : IsLOCC Φ) (hact : pairOut hij (Φ (chainState ha (fun _ => phi2Proj))) = phi2Proj) :
    1 - (L : ℝ) * epsConc (9/10) ρ ≤
      bellFid (pairOut hij (Φ (chainState ha (fun _ => noisyBell ρ)))) := by
  let w (f : Fin L → Pauli) := ∏ r : Fin L, bellWeight (9/10) ρ (f r)
  let M (f : Fin L → Pauli) := chainState ha (fun r => bellState (f r))
  let F := bellFidLinear.comp (((pairOut hij).comp Φ).restrictScalars ℝ)
  have hexp : chainState ha (fun _ => noisyBell ρ) =
      ∑ f : Fin L → Pauli, w f • M f := by
    have hp : piTensor (fun _ : Fin L => noisyBell ρ) =
        ∑ f : Fin L → Pauli, (w f : ℂ) • piTensor (fun r => bellState (f r)) := by
      ext x y
      simp only [noisyBell, piTensorRect_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [w, Complex.ofReal_prod, Finset.prod_mul_distrib]
    unfold chainState
    rw [hp, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, Complex.coe_smul]
    rfl
  change _ ≤ F _
  rw [hexp, map_sum]
  have hpos (f : Fin L → Pauli) : 0 ≤ F (w f • M f) := by
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (Finset.prod_nonneg fun r _ =>
      bellWeight_nonneg (by norm_num) (by norm_num) ρ (f r)) ?_
    change 0 ≤ bellFid (pairOut hij (Φ (M f)))
    exact bellFid_nonneg (reindexLin_posSemidef (pairSpaceEquiv hij)
      (hl.posSemidef (reindexLin_posSemidef (chainEquiv ha).symm
        (piTensor_posSemidef fun r => (bellState_isDensity (f r)).1))))
  let I : Fin L → Pauli := fun _ => .I
  have hI : F (M I) = 1 := by
    change bellFid (pairOut hij (Φ (chainState ha (fun _ => bellState .I)))) = 1
    simp only [bellState_I, hact]
    rw [← bellState_I, bellFid_bellState_I]
  refine le_trans ?_ (Finset.single_le_sum (fun f _ => hpos f) (Finset.mem_univ I))
  rw [map_smul, smul_eq_mul, hI, mul_one]
  simp only [w, I, bellWeight_I_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := epsConc_le_one (by norm_num : (0 : ℝ) ≤ 9/10) (by norm_num : (9/10 : ℝ) ≤ 1) ρ
  simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : -2 ≤ -epsConc (9/10) ρ) L
end NoisyGmeThm1
