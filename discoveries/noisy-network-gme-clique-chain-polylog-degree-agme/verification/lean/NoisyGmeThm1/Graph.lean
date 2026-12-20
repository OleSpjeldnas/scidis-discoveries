import NoisyGmeThm1.Detours
import NoisyGmeThm1.Code513
import NoisyGmeThm1.ChainBound
open scoped Matrix ComplexOrder BigOperators
open Matrix
namespace NoisyGmeThm1

/-- A chain can be read from either end because the target Bell state is symmetric. -/
theorem chain_oriented {V : Type} [Fintype V] [DecidableEq V] {L : ℕ} (hL : 1 ≤ L)
    {a : Fin (L + 1) → V} (ha : Function.Injective a) {i j : V} (hij : i ≠ j)
    (he : s(a 0, a (Fin.last L)) = s(i,j)) (ρ : ℕ) :
    ∃ Φ : Matrix (∀ v, chainSpace a v) (∀ v, chainSpace a v) ℂ →ₗ[ℂ]
      Matrix (∀ v, pairSpace i j v) (∀ v, pairSpace i j v) ℂ,
    IsLOCC Φ ∧
    1 - (L : ℝ) * epsConc (9/10) ρ ≤
      bellFid (pairOut hij (Φ (chainState ha (fun _ => noisyBell ρ)))) := by
  have hne : a 0 ≠ a (Fin.last L) := fun h => by
    have h' : (0 : ℕ) = L := congr_arg Fin.val (ha h)
    omega
  obtain ⟨C,hC,hc⟩ := exists_swapChainLOCC hL a ha
  obtain ⟨E,hE⟩ := pairReg_order hne hij he 1
  have hiso : isoState 1 2 = phi2Proj := by simp [isoState, phiPlus_two_eq_phi2Proj]
  have hreg : C (chainState ha (fun _ => phi2Proj)) = pairReg hne 1 := by
    ext f g
    have h := congr_fun (congr_fun hc (pairSpaceEquiv hne f)) (pairSpaceEquiv hne g)
    simpa [pairOut, pairReg, reindexLin_apply, hiso] using h
  have her : reindexLin (Equiv.piCongrRight E) (pairReg hne 1) = pairReg hij 1 :=
    reindex_forward _ _ _ hE
  refine ⟨_, hC.comp (IsLOCC.reindex E), chain_bound ha ρ hij (hC.comp (IsLOCC.reindex E)) ?_⟩
  rw [LinearMap.comp_apply, hreg, her]
  ext f g
  simp [pairOut,pairReg,reindexLin_apply,hiso]

theorem distillChain {V : Type} [Fintype V] [DecidableEq V] {L : ℕ}
    {a : Fin (L + 1) → V} (ha : Function.Injective a) (ρ : ℕ) :
    ∃ Φ : Matrix (∀ v, ∀ r : Fin L, distInSpace (a r.castSucc) (a r.succ) ρ v)
        (∀ v, ∀ r : Fin L, distInSpace (a r.castSucc) (a r.succ) ρ v) ℂ →ₗ[ℂ]
      Matrix (∀ v, chainSpace a v) (∀ v, chainSpace a v) ℂ,
    IsLOCC Φ ∧
    Φ (reindexLin piCommG.symm (piTensor (fun r : Fin L =>
        reindexLin (distInEquiv (fun h => Fin.ne_of_lt r.castSucc_lt_succ (ha h)) ρ).symm
          (piTensor (fun _ : CodeIdx ρ => isoState (9/10) 2))))) =
      chainState ha (fun _ => noisyBell ρ) := by
  have hne (r : Fin L) : a r.castSucc ≠ a r.succ :=
    fun h => Fin.ne_of_lt r.castSucc_lt_succ (ha h)
  choose Δ hΔ hact using fun r : Fin L => lemma_5_1 _ _ (hne r) ρ
    (by norm_num : (0 : ℝ) ≤ 9/10) (by norm_num : (9/10 : ℝ) ≤ 1)
  obtain ⟨P,hP,hp⟩ := exists_mapPi_LOCC Δ hΔ
  refine ⟨P,hP,?_⟩
  refine Eq.trans (hp (fun r => reindexLin (distInEquiv (hne r) ρ).symm
    (piTensor (fun _ : CodeIdx ρ => isoState (9/10) 2)))) ?_
  ext f g
  simp only [chainState, reindexLin_apply, Equiv.symm_symm, piTensorRect_apply]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h := congr_fun (congr_fun (hact r) (pairSpaceEquiv (hne r) (fun v => f v r)))
    (pairSpaceEquiv (hne r) (fun v => g v r))
  simp only [pairOut,reindexLin_apply,Equiv.symm_apply_apply] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **Lemma 6.2** (`proof.md` §6): For every `k ≥ 2`, `ρ ≥ 1`, `m = 5^ρ + 2`, `d ≥ 2`,
`p ∈ [3/√10, 1]`, and distinct `i, j ∈ G(k, m)`, there exists an LOCC channel `Λ_ij` outputting a
two-qubit state on `(i, j)` with Bell fidelity at least `1 - (k - 1) ε_ρ`, where
`ε_ρ = epsConc (9 / 10) ρ`. -/
theorem lemma_6_2 {k ρ d : ℕ} (hk : 2 ≤ k) (hρ : 1 ≤ ρ) (hd : 2 ≤ d)
    {p : ℝ} (hp0 : 3 / Real.sqrt 10 ≤ p) (hp1 : p ≤ 1)
    {i j : GVert k (5 ^ ρ + 2)} (hij : i ≠ j) :
    ∃ Λ : Matrix (∀ v, netSpace (cliqueChain k (5 ^ ρ + 2)) d v)
                 (∀ v, netSpace (cliqueChain k (5 ^ ρ + 2)) d v) ℂ →ₗ[ℂ]
          Matrix (∀ v, pairSpace i j v) (∀ v, pairSpace i j v) ℂ,
      IsLOCC Λ ∧
      1 - ((k : ℝ) - 1) * epsConc (9 / 10) ρ ≤
        bellFid (pairOut hij (Λ (networkState (cliqueChain k (5 ^ ρ + 2)) d p))) := by
  have hm : 1 ≤ 5 ^ ρ + 2 := Nat.le_add_left_of_le (by decide : 1 ≤ 2)
  have ha := relayVert_injective hm hij
  have he : s(relayVert hm i j 0, relayVert hm i j (Fin.last (numHops i j))) = s(i,j) := by
    rw [relayVert_zero, relayVert_last]
    unfold orientPair
    split <;> first | rfl | exact Sym2.eq_swap
  obtain ⟨C,hC,hc⟩ := detours hd hp0 hp1 hij hm
  obtain ⟨D,hD,hd'⟩ := distillChain ha ρ
  obtain ⟨S,hS,hs⟩ := chain_oriented (numHops_pos i j) ha hij he ρ
  refine ⟨_, (hC.comp hD).comp hS, ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hc, hd']
  have hle : (numHops i j : ℝ) ≤ (k : ℝ) - 1 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (numHops_le hk i j)
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hle
    (epsConc_nonneg (by norm_num) (by norm_num) ρ)) _) hs

end NoisyGmeThm1
