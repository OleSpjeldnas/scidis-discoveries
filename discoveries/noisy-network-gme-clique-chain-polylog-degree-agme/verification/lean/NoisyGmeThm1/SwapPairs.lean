import NoisyGmeThm1.Channels
open scoped Matrix ComplexOrder BigOperators
open Matrix
namespace NoisyGmeThm1
private lemma piCR_apply {ι : Type*} {α β : ι → Type*} (e : ∀ i, α i ≃ β i)
    (f : ∀ i, α i) (i : ι) : Equiv.piCongrRight e f i = e i (f i) := rfl

private lemma piCR_symm_apply {ι : Type*} {α β : ι → Type*} (e : ∀ i, α i ≃ β i)
    (g : ∀ i, β i) (i : ι) : (Equiv.piCongrRight e).symm g i = (e i).symm (g i) := rfl

private lemma castEquiv_apply {α β : Type _} (h : α = β) (x : α) :
    Equiv.cast h x = cast h x := rfl

private lemma castEquiv_symm_apply {α β : Type _} (h : α = β) (y : β) :
    (Equiv.cast h).symm y = cast h.symm y := rfl

private lemma trans_symm_apply {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ) (z : γ) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

private def prodUnitEquiv (α : Type*) : α × Unit ≃ α where
  toFun p := p.1
  invFun a := (a, ())
  left_inv p := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
private def unitProdEquiv (α : Type*) : Unit × α ≃ α where
  toFun p := p.2
  invFun a := ((), a)
  left_inv p := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

/-- Swap two independently routed pairs, grouping the two registers at the midpoint. -/
theorem swapPairs {V : Type} [Fintype V] [DecidableEq V] {x y z : V}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (a : ℝ) :
    ∃ Φ : Matrix (∀ v, pairSpace x y v × pairSpace y z v) (∀ v, pairSpace x y v × pairSpace y z v) ℂ →ₗ[ℂ]
      Matrix (∀ v, pairSpace x z v) (∀ v, pairSpace x z v) ℂ,
    IsLOCC Φ ∧
    Φ (reindexLin (piProdEquiv (pairSpace x y) (pairSpace y z)).symm
      (tensor (reindexLin (pairSpaceEquiv hxy).symm (isoState a 2))
              (reindexLin (pairSpaceEquiv hyz).symm (isoState a 2)))) =
      reindexLin (pairSpaceEquiv hxz).symm (isoState (a*a) 2) := by
      let eMerge : ∀ v, pairSpace x y v × pairSpace y z v ≃ swapInSpace x y z v := fun v =>
        if hy : v = y then
          (Equiv.prodCongr (Equiv.cast (by simp [pairSpace, hy]) : pairSpace x y v ≃ Fin 2)
            (Equiv.cast (by simp [pairSpace, hy]) : pairSpace y z v ≃ Fin 2)).trans
            (Equiv.cast (by simp [swapInSpace, hy]))
        else if hx : v = x then
          (Equiv.prodCongr (Equiv.cast (by simp [pairSpace, hx]) : pairSpace x y v ≃ Fin 2)
            (Equiv.cast (by simp [pairSpace, hx, hxy, hxz]) : pairSpace y z v ≃ Unit)).trans
            ((prodUnitEquiv (Fin 2)).trans (Equiv.cast (by simp [swapInSpace, hx, hxy])))
        else if hz : v = z then
          (Equiv.prodCongr (Equiv.cast (by simp [pairSpace, hz, hxz.symm, hyz.symm]) : pairSpace x y v ≃ Unit)
            (Equiv.cast (by simp [pairSpace, hz]) : pairSpace y z v ≃ Fin 2)).trans
            ((unitProdEquiv (Fin 2)).trans (Equiv.cast (by simp [swapInSpace, hz, hyz.symm])))
        else
          (Equiv.prodCongr (Equiv.cast (by simp [pairSpace, hx, hy]) : pairSpace x y v ≃ Unit)
            (Equiv.cast (by simp [pairSpace, hy, hz]) : pairSpace y z v ≃ Unit)).trans
            ((prodUnitEquiv Unit).trans (Equiv.cast (by simp [swapInSpace, hy, hx, hz])))
      refine ⟨(swapLOCC x y z hxy hyz hxz).comp (reindexLin (Equiv.piCongrRight eMerge)),
        IsLOCC.comp (IsLOCC.reindex eMerge) (swapLOCC_isLOCC x y z hxy hyz hxz), ?_⟩
      have hmerge :
          reindexLin (Equiv.piCongrRight eMerge)
            (reindexLin (piProdEquiv (pairSpace x y) (pairSpace y z)).symm
              (tensor (reindexLin (pairSpaceEquiv hxy).symm (isoState a 2))
                      (reindexLin (pairSpaceEquiv hyz).symm (isoState a 2)))) =
          reindexLin (swapInPairEquiv hxy hyz hxz).symm (tensor (isoState a 2) (isoState a 2)) := by
        ext p q
        simp only [reindexLin_apply, tensor_apply, Equiv.symm_symm]
        have h1 : ∀ r : ∀ v, swapInSpace x y z v,
            (pairSpaceEquiv hxy) ((piProdEquiv (pairSpace x y) (pairSpace y z) ((Equiv.piCongrRight eMerge).symm r)).1) =
              (swapInPairEquiv hxy hyz hxz r).1 := by
          intro r
          apply Prod.ext
          · simp only [pairSpaceEquiv, swapInPairEquiv, swapInSplit, eMerge, piProdEquiv,
              Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_fn_mk, Equiv.symm_symm,
              piCR_apply, piCR_symm_apply, Equiv.arrowProdEquivProdArrow_apply,
              teleOutEquiv, teleInEquiv, trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
              dite_eq_right hxy, dite_eq_right hxz, ↓reduceDIte, prodUnitEquiv, unitProdEquiv,
              Equiv.symm_mk, Equiv.prodCongr_symm, cast_cast, cast_eq] <;> rfl
          · simp only [pairSpaceEquiv, swapInPairEquiv, swapInSplit, eMerge, piProdEquiv,
              Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_fn_mk, Equiv.symm_symm,
              piCR_apply, piCR_symm_apply, Equiv.arrowProdEquivProdArrow_apply,
              teleOutEquiv, teleInEquiv, trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
              ↓reduceDIte, prodUnitEquiv, Equiv.symm_mk, Equiv.prodCongr_symm,
              cast_cast, cast_eq] <;> rfl
        have h2 : ∀ r : ∀ v, swapInSpace x y z v,
            (pairSpaceEquiv hyz) ((piProdEquiv (pairSpace x y) (pairSpace y z) ((Equiv.piCongrRight eMerge).symm r)).2) =
              (swapInPairEquiv hxy hyz hxz r).2 := by
          intro r
          apply Prod.ext
          · simp only [pairSpaceEquiv, swapInPairEquiv, swapInSplit, eMerge, piProdEquiv,
              Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_fn_mk, Equiv.symm_symm,
              piCR_apply, piCR_symm_apply, Equiv.arrowProdEquivProdArrow_apply,
              teleOutEquiv, teleInEquiv, trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
              ↓reduceDIte, prodUnitEquiv, Equiv.symm_mk, Equiv.prodCongr_symm,
              cast_cast, cast_eq] <;> rfl
          · simp only [pairSpaceEquiv, swapInPairEquiv, swapInSplit, eMerge, piProdEquiv,
              Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_fn_mk, Equiv.symm_symm,
              piCR_apply, piCR_symm_apply, Equiv.arrowProdEquivProdArrow_apply,
              teleOutEquiv, teleInEquiv, trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
              dite_eq_right hyz.symm, dite_eq_right hxz.symm, ↓reduceDIte,
              unitProdEquiv, prodUnitEquiv, Equiv.symm_mk, Equiv.prodCongr_symm,
              cast_cast, cast_eq] <;> rfl
        rw [h1 p, h1 q, h2 p, h2 q]
      rw [LinearMap.comp_apply, hmerge]
      ext u v
      have h := congr_fun (congr_fun (swapLOCC_isoState x y z hxy hyz hxz a a)
        (pairSpaceEquiv hxz u)) (pairSpaceEquiv hxz v)
      simpa [pairOut, reindexLin_apply] using h

end NoisyGmeThm1
