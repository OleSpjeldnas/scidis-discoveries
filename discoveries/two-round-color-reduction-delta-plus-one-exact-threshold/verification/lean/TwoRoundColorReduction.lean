import TwoRoundColorReduction.Model
import TwoRoundColorReduction.Algorithms
import TwoRoundColorReduction.TreeExtraction
import TwoRoundColorReduction.Pi15Core
import TwoRoundColorReduction.Impossibility

namespace TwoRoundColorReduction

/-- Main theorem: For every `Δ ≥ 4`, the exact largest input palette `m*(Δ)` admitting
    a deterministic two-round anonymous LOCAL `m'`-to-`(Δ + 1)` color reduction on all
    finite graphs of maximum degree at most `Δ` is
    `mStar Δ = if Δ = 4 then 8 else if Δ = 5 then 9 else Δ + 3`. -/
theorem exact_threshold (Δ : Nat) (hΔ : 4 ≤ Δ) :
    Nonempty (TwoRoundAlgo Δ (mStar Δ)) ∧
    ∀ m' : Nat, mStar Δ < m' → ¬ Nonempty (TwoRoundAlgo Δ m') :=
  ⟨exists_algo_at_mStar Δ hΔ, no_algo_above_mStar Δ hΔ⟩

/-- Nonvacuity witness: there exists `Δ ≥ 4` (namely `Δ = 4`) with `mStar 4 = 8`, `mStar 5 = 9`,
    `mStar 6 = 9`, an inhabited `TwoRoundAlgo 4 8`, and no `TwoRoundAlgo 4 9`. -/
theorem nonvacuity :
    ∃ Δ : Nat, 4 ≤ Δ ∧ mStar Δ = 8 ∧ mStar 5 = 9 ∧ mStar 6 = 9 ∧
      Nonempty (TwoRoundAlgo Δ 8) ∧ ¬ Nonempty (TwoRoundAlgo Δ 9) :=
  ⟨4, by omega, rfl, rfl, rfl,
    exists_algo_at_mStar 4 (by omega),
    no_algo_above_mStar 4 (by omega) 9 (by decide)⟩

end TwoRoundColorReduction
