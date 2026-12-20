import NoisyGmeThm1.Route
import NoisyGmeThm1.Group
open scoped Matrix ComplexOrder BigOperators
open Matrix
namespace NoisyGmeThm1

set_option maxHeartbeats 1600000 in
/-- Route edge-disjoint detours, swap at each midpoint, and group all pairs per hop. -/
theorem detours {k ρ d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp0 : 3 / Real.sqrt 10 ≤ p) (hp1 : p ≤ 1)
    {i j : GVert k (5 ^ ρ + 2)} (hij : i ≠ j) (hm : 1 ≤ 5 ^ ρ + 2) :
    let a := relayVert hm i j
    ∃ Φ : Matrix (∀ v, netSpace (cliqueChain k (5 ^ ρ + 2)) d v)
        (∀ v, netSpace (cliqueChain k (5 ^ ρ + 2)) d v) ℂ →ₗ[ℂ]
        Matrix (∀ v, ∀ r : Fin (numHops i j), distInSpace (a r.castSucc) (a r.succ) ρ v)
          (∀ v, ∀ r : Fin (numHops i j), distInSpace (a r.castSucc) (a r.succ) ρ v) ℂ,
      IsLOCC Φ ∧
      Φ (networkState (cliqueChain k (5 ^ ρ + 2)) d p) =
      reindexLin piCommG.symm (piTensor (fun r : Fin (numHops i j) =>
        reindexLin (distInEquiv (fun h => Fin.ne_of_lt r.castSucc_lt_succ
          (relayVert_injective hm hij h)) ρ).symm
          (piTensor (fun _ : CodeIdx ρ => isoState (9/10) 2)))) := by
  intro a
  let V := GVert k (5 ^ ρ + 2)
  let G := cliqueChain k (5 ^ ρ + 2)
  let T := Fin (numHops i j) × CodeIdx ρ
  let x (t : T) := a t.1.castSucc
  let y (t : T) := hopMid t.1 (codeIdxEquivFin ρ t.2)
  let z (t : T) := a t.1.succ
  haveI : Nonempty V := ⟨i⟩
  have hxy (t : T) : x t ≠ y t := (hopMid_ne_endpoints hij t.1 _).1.symm
  have hyz (t : T) : y t ≠ z t := (hopMid_ne_endpoints hij t.1 _).2
  have hrel (r : Fin (numHops i j)) : a r.castSucc ≠ a r.succ :=
    fun h => Fin.ne_of_lt r.castSucc_lt_succ (relayVert_injective hm hij h)
  let e : T ⊕ T → G.edgeSet := Sum.elim
    (fun t => hopEdgeMap hij (t.1,t.2,false)) (fun t => hopEdgeMap hij (t.1,t.2,true))
  have hinj : Function.Injective e := by
    rintro (⟨r,t⟩|⟨r,t⟩) (⟨s,u⟩|⟨s,u⟩) h <;>
      simp only [e,Sum.elim_inl,Sum.elim_inr] at h <;>
      have he := hopEdgeMap_injective hij h <;> simp_all only [Prod.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, Sum.inl.injEq, Sum.inr.injEq]
  let p₀ : ℝ := 3 / Real.sqrt 10
  have hp₀ : 0 < p₀ := by unfold p₀; positivity
  have hs : p₀ * p₀ = 9 / 10 := by
    unfold p₀; rw [← sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
  obtain ⟨C,hC,hc⟩ := netConvert G hd hp₀ hp0
  obtain ⟨D,hD,hd'⟩ := routePairs G x y z hxy hyz e hinj (fun _ => rfl) (fun _ => rfl)
    hp₀.le (hp0.trans hp1)
  choose S hS hs' using fun t => swapPairs (hxy t) (hyz t) (hrel t.1) p₀
  obtain ⟨P,hP,hp⟩ := exists_mapPi_LOCC S hS
  obtain ⟨B,hB,hb⟩ := groupPairs (fun r : Fin (numHops i j) => a r.castSucc)
    (fun r => a r.succ) hrel ρ (9/10)
  refine ⟨_, ((hC.comp hD).comp hP).comp hB, ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hc]
  unfold pairReg at hd'
  rw [hd', hp]
  simp_rw [hs', hs]
  exact hb
end NoisyGmeThm1
