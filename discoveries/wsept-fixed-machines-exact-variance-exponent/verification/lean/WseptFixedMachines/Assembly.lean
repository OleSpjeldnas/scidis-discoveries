import WseptFixedMachines.Exponent
import WseptFixedMachines.GapGeneral

/-!
# Assembly of the fixed-m WSEPT exponent theorem

Scope: this file alone does not formalize stochastic scheduling; the other modules supply that model. It checks
* `upper_assembly`: the final deterministic chain of the upper bound for one equal-ratio instance. It takes the
  probabilistic lemmas as explicit hypotheses: `hL1` (Lst ≤ OPT + G · max E S_j, from start/size independence and
  own ≤ OPT), `hBLK` (max E S_j ≤ C_B √OPT), and the WRK / HSB / moment hypotheses of `WseptExponent.main` on
  Q(u) = Σ_j P(P_j > u) with `G = ∫ Q`. From these it derives Lst ≤ (1 + C_B · C_M(Δ)) · OPT.
* `ratio_reduction`: the finite Abel-summation step of reduction R. WSEPT = Σ_t d_t Lst_t and Σ_t d_t V_t ≤ OPT with
  d_t ≥ 0, together with Lst_t ≤ ρ V_t, give WSEPT ≤ ρ OPT.
* `main`: the conjunction of the above with the unconditional lower-bound family `WseptGapGeneral.main`.
-/

namespace WseptAssembly

open MeasureTheory Set

/-- Upper-bound assembly for one equal-ratio instance (conditional on the start/size, blocking, work, single-big-job and moment bounds). -/
theorem upper_assembly (m : ℕ) (hm : 2 ≤ m) (Q : ℝ → ℝ) (O cH cW Δ tstar CB Lst G ES : ℝ)
    (hO : 0 < O) (hcH : 0 < cH) (hcW : 0 < cW) (hΔ : 0 ≤ Δ) (ht : 0 ≤ tstar)
    (hQnn : ∀ u, 0 ≤ Q u) (hQanti : AntitoneOn Q (Set.Ioi 0))
    (hQint : MeasureTheory.IntegrableOn Q (Set.Ioi 0))
    (huQint : MeasureTheory.IntegrableOn (fun u => u * Q u) (Set.Ioi 0))
    (hWRK : ∫ u in (0:ℝ)..tstar, Q u ≤ Real.sqrt (O / cW))
    (hHSB : ∀ u, tstar ≤ u → 0 < u → cH * u ^ 2 * Q u ^ (m + 1) ≤ O)
    (hmom : ∫ u in Set.Ioi 0, u * Q u ≤ (Δ + 1) * O / 2)
    (hG : G = ∫ u in Set.Ioi 0, Q u) (hCB : 0 ≤ CB)
    (hL1 : Lst ≤ O + G * ES) (hBLK : ES ≤ CB * Real.sqrt O) :
    Lst ≤ (1 + CB * WseptExponent.CM m cH cW Δ) * O := by
  have hmass := WseptExponent.main m hm Q O cH cW Δ tstar hO hcH hcW hΔ ht hQnn hQanti hQint huQint hWRK hHSB hmom
  rw [← hG] at hmass
  have hG0 : 0 ≤ G := by
    rw [hG]; exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun u _ => hQnn u)
  have hs : 0 ≤ Real.sqrt O := Real.sqrt_nonneg O
  have hsq : Real.sqrt O * Real.sqrt O = O := Real.mul_self_sqrt hO.le
  have h1 : G * ES ≤ G * (CB * Real.sqrt O) := mul_le_mul_of_nonneg_left hBLK hG0
  have h2 : G * (CB * Real.sqrt O) ≤ (WseptExponent.CM m cH cW Δ * Real.sqrt O) * (CB * Real.sqrt O) :=
    mul_le_mul_of_nonneg_right hmass (mul_nonneg hCB hs)
  have h3 : (WseptExponent.CM m cH cW Δ * Real.sqrt O) * (CB * Real.sqrt O)
      = CB * WseptExponent.CM m cH cW Δ * O := by
    linear_combination (WseptExponent.CM m cH cW Δ * CB) * hsq
  nlinarith [h1, h2, h3]

/-- Reduction R, finite Abel-summation step. -/
theorem ratio_reduction (n : ℕ) (d Lst V : Fin n → ℝ) (W O ρ : ℝ) (hd : ∀ t, 0 ≤ d t)
    (hW : W = ∑ t, d t * Lst t) (hOPT : ∑ t, d t * V t ≤ O) (hρ : 0 ≤ ρ)
    (hLV : ∀ t, Lst t ≤ ρ * V t) : W ≤ ρ * O := by
  rw [hW]
  calc ∑ t, d t * Lst t ≤ ∑ t, d t * (ρ * V t) :=
        Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hLV t) (hd t))
    _ = ρ * ∑ t, d t * V t := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => by ring)
    _ ≤ ρ * O := mul_le_mul_of_nonneg_left hOPT hρ

/-- Conjunction: conditional upper-bound chain, reduction step, and the unconditional lower-bound family. -/
theorem main (m : ℕ) (hm : 2 ≤ m) :
    (∀ (Q : ℝ → ℝ) (O cH cW Δ tstar CB Lst G ES : ℝ),
      0 < O → 0 < cH → 0 < cW → 0 ≤ Δ → 0 ≤ tstar →
      (∀ u, 0 ≤ Q u) → AntitoneOn Q (Set.Ioi 0) →
      MeasureTheory.IntegrableOn Q (Set.Ioi 0) →
      MeasureTheory.IntegrableOn (fun u => u * Q u) (Set.Ioi 0) →
      ∫ u in (0:ℝ)..tstar, Q u ≤ Real.sqrt (O / cW) →
      (∀ u, tstar ≤ u → 0 < u → cH * u ^ 2 * Q u ^ (m + 1) ≤ O) →
      ∫ u in Set.Ioi 0, u * Q u ≤ (Δ + 1) * O / 2 →
      G = ∫ u in Set.Ioi 0, Q u → 0 ≤ CB →
      Lst ≤ O + G * ES → ES ≤ CB * Real.sqrt O →
      Lst ≤ (1 + CB * WseptExponent.CM m cH cW Δ) * O) ∧
    (∀ (k : ℕ), 2 ≤ k →
      ((k : ℚ) ^ (m - 1) + 2 * (m : ℚ)) / ((m : ℚ) * ((m : ℚ) + 1) + 3) *
        WseptGapGeneral.E m k (fun ω => WseptGapGeneral.cost (by omega : 0 < m) (WseptGapGeneral.altJobs m k ω)) ≤
        WseptGapGeneral.E m k (fun ω => WseptGapGeneral.cost (by omega : 0 < m) (WseptGapGeneral.wseptJobs m k ω)) ∧
      (WseptGapGeneral.secondB m k - WseptGapGeneral.meanB m k ^ 2) / WseptGapGeneral.meanB m k ^ 2
        = (k : ℚ) ^ (2 * m) - 1) := by
  refine ⟨fun Q O cH cW Δ tstar CB Lst G ES hO hcH hcW hΔ ht hQnn hQanti hQint huQint hWRK hHSB hmom hG hCB hL1 hBLK =>
    upper_assembly m hm Q O cH cW Δ tstar CB Lst G ES hO hcH hcW hΔ ht hQnn hQanti hQint huQint hWRK hHSB hmom hG
      hCB hL1 hBLK, fun k hk => WseptGapGeneral.main m k hm hk⟩

end WseptAssembly
