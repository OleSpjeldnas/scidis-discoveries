import NoisyGmeThm1.NetConvert
open scoped Matrix ComplexOrder BigOperators
open Matrix
namespace NoisyGmeThm1

/-- Locally gather the two endpoints' qubits in the code's register order. -/
def groupReg {V : Type} [DecidableEq V] (x y : V) (ρ : ℕ) (v : V) :
    (CodeIdx ρ → pairSpace x y v) ≃ distInSpace x y ρ v where
  toFun f := if h : v = x ∨ v = y then
    cast (by simp [distInSpace, h]) (fun t : CodeIdx ρ =>
      cast (by simp [pairSpace, h] : pairSpace x y v = Fin 2) (f t))
    else cast (by simp [distInSpace,h]) ()
  invFun g t := if h : v = x ∨ v = y then
    cast (by simp [pairSpace,h]) ((cast (by simp [distInSpace,h] :
      distInSpace x y ρ v = (CodeIdx ρ → Fin 2)) g) t)
    else cast (by simp [pairSpace,h]) ()
  left_inv f := funext fun t => by
    by_cases h : v = x ∨ v = y
    · simp [h]
    · haveI : Subsingleton (pairSpace x y v) := by simp [pairSpace, h]; infer_instance
      exact Subsingleton.elim _ _
  right_inv g := by
    by_cases h : v = x ∨ v = y
    · simp [h]
    · haveI : Subsingleton (distInSpace x y ρ v) := by simp [distInSpace, h]; infer_instance
      exact Subsingleton.elim _ _

theorem groupPairs {V : Type} [Fintype V] [DecidableEq V] {R : Type} [Fintype R] [DecidableEq R]
    (x y : R → V) (hne : ∀ r, x r ≠ y r) (ρ : ℕ) (p : ℝ) :
    ∃ Φ : Matrix (∀ v, ∀ t : R × CodeIdx ρ, pairSpace (x t.1) (y t.1) v)
        (∀ v, ∀ t : R × CodeIdx ρ, pairSpace (x t.1) (y t.1) v) ℂ →ₗ[ℂ]
      Matrix (∀ v, ∀ r, distInSpace (x r) (y r) ρ v) (∀ v, ∀ r, distInSpace (x r) (y r) ρ v) ℂ,
    IsLOCC Φ ∧
    Φ (reindexLin piCommG.symm (piTensor (fun t : R × CodeIdx ρ =>
        reindexLin (pairSpaceEquiv (hne t.1)).symm (isoState p 2)))) =
      reindexLin piCommG.symm (piTensor (fun r : R =>
        reindexLin (distInEquiv (hne r) ρ).symm
          (piTensor (fun _ : CodeIdx ρ => isoState p 2)))) := by
  let E (v : V) : (∀ t : R × CodeIdx ρ, pairSpace (x t.1) (y t.1) v) ≃
      (∀ r, distInSpace (x r) (y r) ρ v) :=
    { toFun := fun f r => groupReg (x r) (y r) ρ v (fun t => f (r,t))
      invFun := fun g t => (groupReg (x t.1) (y t.1) ρ v).symm (g t.1) t.2
      left_inv := fun f => funext fun ⟨r,t⟩ => by simp
      right_inv := fun g => funext fun r => (groupReg (x r) (y r) ρ v).apply_symm_apply (g r) }
  refine ⟨_, IsLOCC.reindex E, ?_⟩
  apply reindex_forward
  intro f g
  simp only [reindexLin_apply, Equiv.symm_symm, piTensorRect_apply, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun r _ => ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  have heq (u : ∀ v, ∀ b : R × CodeIdx ρ, pairSpace (x b.1) (y b.1) v) :
      pairSpaceEquiv (hne r) (fun v => u v (r,t)) =
        distInEquiv (hne r) ρ (fun v => groupReg (x r) (y r) ρ v (fun s => u v (r,s))) t := by
    apply Prod.ext <;> simp [distInEquiv, pairSpaceEquiv, groupReg]
  exact congrArg₂ (fun a b => isoState p 2 a b) (heq f) (heq g)
end NoisyGmeThm1
