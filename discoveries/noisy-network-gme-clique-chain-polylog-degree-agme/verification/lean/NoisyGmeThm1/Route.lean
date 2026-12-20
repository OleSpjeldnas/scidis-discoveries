import NoisyGmeThm1.NetConvert
import NoisyGmeThm1.SwapPairs
open scoped Matrix ComplexOrder BigOperators
open Matrix
namespace NoisyGmeThm1

section
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def pairReg {x y : V} (h : x ≠ y) (p : ℝ) :=
  reindexLin (pairSpaceEquiv h).symm (isoState p 2)

theorem pairReg_order {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y)
    (he : s(a,b) = s(x,y)) (p : ℝ) :
    ∃ E : ∀ v, pairSpace a b v ≃ pairSpace x y v,
      ∀ f g, pairReg hab p f g =
        pairReg hxy p (fun v => E v (f v)) (fun v => E v (g v)) := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨fun _ => Equiv.refl _, fun _ _ => rfl⟩
  · let E (v : V) : pairSpace a b v ≃ pairSpace b a v :=
      Equiv.cast (by simp [pairSpace,or_comm])
    refine ⟨E, fun f g => ?_⟩
    have heq (u : ∀ v, pairSpace a b v) :
        pairSpaceEquiv hxy (fun v => E v (u v)) = (pairSpaceEquiv hab u).swap := by
      apply Prod.ext <;> simp [pairSpaceEquiv,E,Equiv.cast] <;> exact cast_cast _ _ _
    simp only [pairReg,reindexLin_apply,Equiv.symm_symm,heq]
    exact (congr_fun (congr_fun (isoState_swap p 2) (pairSpaceEquiv hab f))
      (pairSpaceEquiv hab g)).symm
end

set_option maxHeartbeats 1200000 in
/-- Select two disjoint families of edges and group the corresponding registers locally. -/
theorem routePairs {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : Type} [Fintype T] [DecidableEq T]
    (x y z : T → V) (hxy : ∀ t, x t ≠ y t) (hyz : ∀ t, y t ≠ z t)
    (e : T ⊕ T → G.edgeSet) (hinj : Function.Injective e)
    (hl : ∀ t, (e (.inl t)).val = s(x t,y t)) (hr : ∀ t, (e (.inr t)).val = s(y t,z t))
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ Φ : Matrix (∀ v, ∀ i : G.edgeSet, pairSpace (edgeLo G i) (edgeHi G i) v)
        (∀ v, ∀ i : G.edgeSet, pairSpace (edgeLo G i) (edgeHi G i) v) ℂ →ₗ[ℂ]
      Matrix (∀ v, ∀ t, pairSpace (x t) (y t) v × pairSpace (y t) (z t) v)
        (∀ v, ∀ t, pairSpace (x t) (y t) v × pairSpace (y t) (z t) v) ℂ,
      IsLOCC Φ ∧
      Φ (reindexLin piCommG.symm (piTensor (fun i : G.edgeSet => pairReg (edgeLo_ne_edgeHi G i) p))) =
        reindexLin piCommG.symm (piTensor (fun t : T =>
          reindexLin (piProdEquiv (pairSpace (x t) (y t)) (pairSpace (y t) (z t))).symm
            (tensor (pairReg (hxy t) p) (pairReg (hyz t) p)))) := by
  classical
  let keep (i : G.edgeSet) := i ∈ Set.range e
  letI : Fintype {i // keep i} := Subtype.fintype keep
  let E : T ⊕ T ≃ {i // keep i} := Equiv.ofInjective e hinj
  let H (i : G.edgeSet) := pairSpace (edgeLo G i) (edgeHi G i)
  let A (v : V) := ∀ t, pairSpace (x t) (y t) v × pairSpace (y t) (z t) v
  let B (v : V) := ∀ i : {i // ¬ keep i}, H i.val v
  letI : ∀ v, Fintype (A v) := fun v => by unfold A; infer_instance
  letI : ∀ v, DecidableEq (A v) := fun v => by unfold A; infer_instance
  letI : ∀ v, Fintype (B v) := fun v => by unfold B H; infer_instance
  letI : ∀ v, DecidableEq (B v) := fun v => by unfold B H; infer_instance
  choose L hL using fun t => pairReg_order (edgeLo_ne_edgeHi G (e (.inl t))) (hxy t)
    ((edge_eq G _).symm.trans (hl t)) p
  choose R hR using fun t => pairReg_order (edgeLo_ne_edgeHi G (e (.inr t))) (hyz t)
    ((edge_eq G _).symm.trans (hr t)) p
  let split (v : V) : (∀ i, H i v) ≃ A v × B v :=
    (Equiv.piEquivPiSubtypeProd keep (fun i => H i v)).trans
      (Equiv.prodCongr
        ((Equiv.piCongrLeft (fun i : {i // keep i} => H i.val v) E).symm.trans
          ((Equiv.sumPiEquivProdPi (fun i => H (e i) v)).trans
            ((Equiv.arrowProdEquivProdArrow T (fun t => H (e (.inl t)) v)
              (fun t => H (e (.inr t)) v)).symm.trans
              (Equiv.piCongrRight fun t => Equiv.prodCongr (L t v) (R t v)))))
        (Equiv.refl _))
  obtain ⟨D,hD,hact⟩ := exists_discard_factor_LOCC A B
  refine ⟨D.comp (reindexLin (Equiv.piCongrRight split)),
    IsLOCC.comp (IsLOCC.reindex split) hD, ?_⟩
  let M := reindexLin piCommG.symm (piTensor (fun t : T =>
    reindexLin (piProdEquiv (pairSpace (x t) (y t)) (pairSpace (y t) (z t))).symm
      (tensor (pairReg (hxy t) p) (pairReg (hyz t) p))))
  let N := reindexLin piCommG.symm (piTensor (fun i : {i // ¬ keep i} =>
    pairReg (edgeLo_ne_edgeHi G i.val) p))
  have htr : N.trace = 1 := by
    unfold N
    rw [reindexLin_trace, piTensor_trace]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [pairReg, reindexLin_trace]
    exact (isoState_isDensity (by decide : 1 ≤ 2) hp hp').2
  have hs : reindexLin (Equiv.piCongrRight split)
        (reindexLin piCommG.symm (piTensor (fun i : G.edgeSet => pairReg (edgeLo_ne_edgeHi G i) p))) =
      reindexLin (piProdEquiv A B).symm (tensor M N) := by
    apply reindex_forward
    intro f g
    simp only [M,N,reindexLin_apply,Equiv.symm_symm,piTensorRect_apply,tensor_apply]
    rw [← Fintype.prod_subtype_mul_prod_subtype keep]
    apply congrArg₂ (· * ·)
    · refine Eq.trans (E.prod_comp (fun i => pairReg (edgeLo_ne_edgeHi G i.val) p (piCommG f i.val) (piCommG g i.val))).symm ?_
      rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      exact congrArg₂ (· * ·) (hL t (fun v => f v (e (.inl t))) (fun v => g v (e (.inl t))))
        (hR t (fun v => f v (e (.inr t))) (fun v => g v (e (.inr t))))
    · rfl
  rw [LinearMap.comp_apply, hs, hact, htr, one_smul]
end NoisyGmeThm1
