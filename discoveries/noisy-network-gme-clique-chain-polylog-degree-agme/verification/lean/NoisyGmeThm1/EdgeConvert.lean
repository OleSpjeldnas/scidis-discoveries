import NoisyGmeThm1.Channels
open scoped Matrix ComplexOrder BigOperators
open Matrix
namespace NoisyGmeThm1
theorem edge_convert {V : Type} [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b)
    {p0val p : ℝ} (hp0_pos : 0 < p0val) (hp0 : p0val ≤ p) {d : ℕ} (hd : 2 ≤ d) :
      ∃ φ : Matrix (∀ v, edgeSpace a b d v)
                   (∀ v, edgeSpace a b d v) ℂ →ₗ[ℂ]
            Matrix (∀ v, pairSpace a b v)
                   (∀ v, pairSpace a b v) ℂ,
        IsLOCC φ ∧
        φ (reindexLin (edgeSpaceEquiv hab d).symm (isoState p d)) =
        reindexLin (pairSpaceEquiv hab).symm (isoState p0val 2) := by
    have hp_pos : 0 < p := lt_of_lt_of_le hp0_pos hp0
    have hlam0 : 0 ≤ p0val / p := div_nonneg hp0_pos.le hp_pos.le
    have hlam1 : p0val / p ≤ 1 := (div_le_one hp_pos).mpr hp0
    let eCast : ∀ v, updType (edgeSpace a b d) b (Fin d) v ≃ edgeSpace a b d v := fun v =>
      if hv : v = b then Equiv.cast (by simp [updType, edgeSpace, hv])
      else Equiv.cast (by simp [updType, hv])
    let deg : Matrix (∀ v, edgeSpace a b d v) (∀ v, edgeSpace a b d v) ℂ →ₗ[ℂ]
              Matrix (∀ v, edgeSpace a b d v) (∀ v, edgeSpace a b d v) ℂ :=
      (reindexLin (Equiv.piCongrRight eCast)).comp
        (localCPTP (H := edgeSpace a b d) b (fun k =>
          Matrix.of fun (r : Fin d) (s : edgeSpace a b d b) =>
            depolKraus (p0val / p) d k r (cast (by simp [edgeSpace]) s)))
    have hdeg_locc : IsLOCC deg := by
      refine IsLOCC.comp (IsLOCC.localCPTP_isLOCC b _ ?_) (IsLOCC.reindex _)
      have h := depolKraus_TP (by omega : 1 ≤ d) hlam0 hlam1
      ext x₁ x₂
      have := congr_fun (congr_fun h (cast (by simp [edgeSpace]) x₁))
        (cast (by simp [edgeSpace]) x₂)
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
        Matrix.one_apply] at this ⊢
      convert this using 1; simp [cast_inj]
    have hdeg_act : deg (reindexLin (edgeSpaceEquiv hab d).symm (isoState p d)) =
        reindexLin (edgeSpaceEquiv hab d).symm (isoState p0val d) := by
      have hdep : onRight (depol (p0val / p) d) (isoState p d) = isoState p0val d := by
        rw [onRight_depol_isoState (by omega : 1 ≤ d), div_mul_cancel₀ p0val hp_pos.ne']
      rw [← hdep]
      ext x₁ x₂
      simp only [deg, LinearMap.comp_apply, reindexLin_apply, localCPTP, loccBind,
        LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply, localConjLin, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.sum_apply, Matrix.mul_apply, piTensorRect_apply, conjTranspose_apply, of_apply,
        onRight_apply, ← depolKraus_eq_depol (by omega : 1 ≤ d) hlam0 hlam1]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hrow : ∀ (x : ∀ v, edgeSpace a b d v) (y : ∀ v, edgeSpace a b d v),
          (∏ v, localKrausTuple b (Matrix.of fun (r : Fin d) (s : edgeSpace a b d b) => depolKraus (p0val / p) d k r (cast (by simp [edgeSpace]) s)) v ((Equiv.piCongrRight eCast).symm x v) (y v)) =
          if (edgeSpaceEquiv hab d y).1 = (edgeSpaceEquiv hab d x).1 then
            depolKraus (p0val / p) d k (edgeSpaceEquiv hab d x).2 (edgeSpaceEquiv hab d y).2
          else 0 := by
        intro x y
        by_cases ha : (edgeSpaceEquiv hab d y).1 = (edgeSpaceEquiv hab d x).1
        · rw [if_pos ha, Finset.prod_eq_single b]
          · simp [localKrausTuple, updGetT, edgeSpaceEquiv, hab.symm, eCast, Equiv.cast]
          · intro v _ hv
            by_cases hva : v = a
            · subst v
              simp [edgeSpaceEquiv, cast_inj] at ha
              simp [localKrausTuple, updGetH, hab, eCast, Equiv.cast, ha]
            · haveI : Subsingleton (edgeSpace a b d v) := by
                simp [edgeSpace, hva, hv]; infer_instance
              simp only [localKrausTuple, dif_neg hv, updGetH, of_apply]
              exact ite_eq_left (Subsingleton.elim _ _)
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [ite_eq_right ha]
          refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
          simp [edgeSpaceEquiv, cast_inj] at ha
          simp [localKrausTuple, hab, updGetH, eCast, Equiv.cast, Ne.symm ha]
      conv_lhs =>
        enter [2, w₂]
        rw [hrow _ w₂]
        enter [1, 2, w₁]
        rw [hrow _ w₁]
      rw [← (edgeSpaceEquiv hab d).symm.sum_comp, Fintype.sum_prod_type,
          Finset.sum_eq_single (edgeSpaceEquiv hab d x₂).1]
      · refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [← (edgeSpaceEquiv hab d).symm.sum_comp, Fintype.sum_prod_type,
            Finset.sum_eq_single (edgeSpaceEquiv hab d x₁).1]
        · simp
        · intro a₁ _ ha₁; simp [ha₁]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a₂ _ ha₂; simp [ha₂]
      · intro h; exact (h (Finset.mem_univ _)).elim
    refine ⟨(quditToQubitLOCC a b hab d hd).comp deg,
      IsLOCC.comp hdeg_locc (quditToQubitLOCC_isLOCC a b hab d hd), ?_⟩
    simp only [LinearMap.comp_apply, hdeg_act]
    have hq := quditToQubitLOCC_isoState a b hab d hd p0val
    ext p₁ p₂
    have := congr_fun (congr_fun hq (pairSpaceEquiv hab p₁)) (pairSpaceEquiv hab p₂)
    simpa [pairOut, reindexLin_apply] using this
end NoisyGmeThm1
