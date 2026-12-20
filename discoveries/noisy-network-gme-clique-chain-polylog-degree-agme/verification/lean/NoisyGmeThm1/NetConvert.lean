import NoisyGmeThm1.EdgeConvert
import NoisyGmeThm1.GraphBase
open scoped Matrix ComplexOrder BigOperators
open Matrix
namespace NoisyGmeThm1

lemma reindex_forward {A B : Type} (e : A ≃ B) (M : Matrix A A ℂ) (N : Matrix B B ℂ)
    (h : ∀ x y, M x y = N (e x) (e y)) : reindexLin e M = N := by
  ext x y
  simpa [reindexLin_apply] using h (e.symm x) (e.symm y)

theorem netConvert {V : Type} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) {p0val p : ℝ} (hp0_pos : 0 < p0val) (hp0 : p0val ≤ p) :
    ∃ Φ : Matrix (∀ v, netSpace G d v) (∀ v, netSpace G d v) ℂ →ₗ[ℂ]
      Matrix (∀ v, ∀ e : G.edgeSet, pairSpace (edgeLo G e) (edgeHi G e) v)
        (∀ v, ∀ e : G.edgeSet, pairSpace (edgeLo G e) (edgeHi G e) v) ℂ,
      IsLOCC Φ ∧ Φ (networkState G d p) =
        reindexLin piCommG.symm (piTensor (fun e : G.edgeSet =>
          reindexLin (pairSpaceEquiv (edgeLo_ne_edgeHi G e)).symm (isoState p0val 2))) := by
  have hstep0_edge := fun e : G.edgeSet => edge_convert (edgeLo_ne_edgeHi G e) hp0_pos hp0 hd
  choose φ0 hφ0_locc hφ0_act using hstep0_edge
  obtain ⟨Φ0, hΦ0_locc, hΦ0_act⟩ := exists_mapPi_LOCC φ0 hφ0_locc
  let eNetToPi0 (v : V) : netSpace G d v ≃
      (∀ e : G.edgeSet, edgeSpace (edgeLo G e) (edgeHi G e) d v) :=
    { toFun := fun f e =>
        if h : v ∈ (e.1 : Sym2 V) then
          cast (by
            rw [edge_eq G e] at h
            simp [edgeSpace, Sym2.mem_iff.mp h]) (f ⟨e, h⟩)
        else
          cast (by
            rw [edge_eq G e] at h
            simp [edgeSpace, Sym2.mem_iff] at h
            simp [edgeSpace, h.1, h.2]) ()
      invFun := fun g ⟨e, he⟩ =>
        cast (by
          rw [edge_eq G e] at he
          simp [edgeSpace, Sym2.mem_iff.mp he]) (g e)
      left_inv := fun f => funext fun ⟨e, he⟩ => by simp [he]
      right_inv := fun g => funext fun e => by
        by_cases h : v ∈ (e.1 : Sym2 V)
        · simp [h]
        · simp [h]; rw [edge_eq G e] at h
          have : Subsingleton (edgeSpace (edgeLo G e) (edgeHi G e) d v) := by
            simp [edgeSpace, Sym2.mem_iff] at h ⊢; simp [h.1, h.2]; infer_instance
          exact Subsingleton.elim _ _ }
  refine ⟨Φ0.comp (reindexLin (Equiv.piCongrRight eNetToPi0)),
    IsLOCC.comp (IsLOCC.reindex eNetToPi0) hΦ0_locc, ?_⟩
  have hin : reindexLin (Equiv.piCongrRight eNetToPi0) (networkState G d p) =
      reindexLin piCommG.symm (piTensor (fun e : G.edgeSet =>
        reindexLin (edgeSpaceEquiv (edgeLo_ne_edgeHi G e) d).symm (isoState p d))) := by
    apply reindex_forward
    intro x y
    simp only [networkState, reindexLin_apply, piTensorRect_apply, Equiv.symm_symm]
    refine Finset.prod_congr rfl fun e _ => ?_
    have hx (f : ∀ v, netSpace G d v) : netEquiv G d f e =
        edgeSpaceEquiv (edgeLo_ne_edgeHi G e) d (fun v => eNetToPi0 v (f v) e) := by
      have hfun (v : V) (he : v ∈ e.val) : eNetToPi0 v (f v) e =
          cast (by rw [edge_eq G e] at he; simp [edgeSpace, Sym2.mem_iff.mp he]) (f v ⟨e, he⟩) := by
        change (if h : v ∈ e.val then _ else _) = _
        rw [dif_pos he]
      apply Prod.ext <;> simp only [edgeSpaceEquiv,Equiv.coe_fn_mk, hfun _ (edgeLo_mem G e), hfun _ (edgeHi_mem G e), cast_cast, cast_eq] <;> rfl
    exact congrArg₂ (fun a b => isoState p d a b) (hx x) (hx y)
  rw [LinearMap.comp_apply, hin, hΦ0_act]
  exact congrArg (fun M => reindexLin piCommG.symm (piTensor M)) (funext hφ0_act)
end NoisyGmeThm1
