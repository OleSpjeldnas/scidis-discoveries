# Verification

Verification instructions and check inventory for `randomized-nonclairvoyant-scheduling-cube-root-tradeoff`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py randomized-nonclairvoyant-scheduling-cube-root-tradeoff --publish
```

To run the underlying native checks directly without the wrapper:

```bash
lake build CubeRootScheduling
lake env lean --stdin <<'EOF'
import CubeRootScheduling
open CubeRootScheduling
#check @Upper.cubeRootScheduler_explicit_bounds
#check @Upper.dyadicProbeScheduler_consistency
#check @Upper.dyadicProbeScheduler_robustness
#check @Lower.randomized_nonclairvoyant_lower_bound_general
#check @Lower.randomized_nonclairvoyant_lower_bound_measurable_rates
#print Upper.CausalRandomizedScheduler
#print Upper.IsCausalAt
#print Lower.GeneralCausalRandomizedScheduler
#print optCost
#print axioms Upper.cubeRootScheduler_explicit_bounds
#print axioms Lower.randomized_nonclairvoyant_lower_bound_general
EOF
```

## Requirements

- Python 3.10+ with `PyYAML` (for `tools/verify.py`).
- Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` with cached Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, configured in the repository root `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`).

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | `lean-formalized` | `CubeRootScheduling` (`CubeRootScheduling.Upper.cubeRootScheduler_explicit_bounds`) | `PASS` (no `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only) |
| `T2` | `lean-formalized` | `CubeRootScheduling` (`CubeRootScheduling.Upper.dyadicProbeScheduler_consistency`) | `PASS` (same axiom check) |
| `T3` | `lean-formalized` | `CubeRootScheduling` (`CubeRootScheduling.Upper.dyadicProbeScheduler_robustness`) | `PASS` (same axiom check) |
| `T4` | `lean-formalized` | `CubeRootScheduling` (`CubeRootScheduling.Lower.randomized_nonclairvoyant_lower_bound_general`) | `PASS` (same axiom check) |
| `T5` | `lean-formalized` | `CubeRootScheduling` (`CubeRootScheduling.Lower.randomized_nonclairvoyant_lower_bound_measurable_rates`) | `PASS` (same axiom check) |
| `T6` | `analytical-proof` | Section 4.8 of [`../paper.md`](../paper.md) | `MANUAL REVIEW` |

## How to inspect the evidence

- **Optimum:** `optCost` in [`lean/CubeRootScheduling/Opt.lean`](lean/CubeRootScheduling/Opt.lean) is $\frac12(\sum_{i,j}\min(p_i,p_j)+\sum_ip_i)$. `optCost_eq_spt` proves that it equals the SPT cost $\sum_i(n-i)p_{(i)}$. Section 2 of the paper proves that SPT is optimal; this step is not formalized.
- **Upper-bound model:** read `Piece`, `completionTime`, `IsCausalAt`, `CausalRandomizedScheduler` and `expectedCost` in [`lean/CubeRootScheduling/Upper/Defs.lean`](lean/CubeRootScheduling/Upper/Defs.lean). The seed space for each `(n, y)` is finite and uniform. `completionTime` takes the infimum over a set that could be empty, which Lean evaluates to `0`; the `completes` field rules this case out for positive sizes.
- **Scheduler:** `dyadicProbeScheduler` and its components (`regime1Step`, `activeScales`, `tau`, `buildRegime2From`, `execPlan`) are in [`lean/CubeRootScheduling/Upper/Alg.lean`](lean/CubeRootScheduling/Upper/Alg.lean). Causality is proved there, not assumed.
- **Lower-bound model:** read `GeneralSchedule`, `completionTime`, `GeneralCausalRandomizedScheduler` and `MeasurableRateCausalScheduler` in [`lean/CubeRootScheduling/Lower/GeneralDefs.lean`](lean/CubeRootScheduling/Lower/GeneralDefs.lean). Completion times take values in `[0, ∞]`. Causality is the condition that runs on `p` and `q` coincide on `[0, T]` whenever, under `q`, every job has received less than `min (p k) (q k)` before `T`.
- **Witness instance:** `stairY` and `stairP` in [`lean/CubeRootScheduling/Lower/LowerBound.lean`](lean/CubeRootScheduling/Lower/LowerBound.lean).
- **Existential form:** `Upper.randomized_nonclairvoyant_scheduling_cube_root_tradeoff` restates `T1` with witnesses `ε₀ = 1/8`, `γ = 1/6`, `C = 1000`. Its statement requires only `0 < ε₀` and `0 < γ`; it is not a separate published claim.
- **Axiom audit:** confirm that `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

## Scope and limitations

- The upper and lower bounds are formalized in different classes. That the upper-bound scheduler lies in the general class (`T6`) is argued in Section 4.8 of the paper, not checked by Lean.
- The check does not establish historical novelty, which rests on manual literature inspection up to the publication date.
