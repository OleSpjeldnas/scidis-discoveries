# Verification

Verification instructions and check inventory for `one-bit-probe-membership-sharp-error-lower-bound`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py one-bit-probe-membership-sharp-error-lower-bound --publish
```

To run the underlying native checks directly without the wrapper:

```bash
lake build OneProbeSharpError
lake env lean --stdin <<'EOF'
import OneProbeSharpError
#check @OneProbeSharpError.main
#print OneProbeSharpError.Scheme
#print axioms OneProbeSharpError.main
EOF
```

## Requirements

- Python 3.10+ with `PyYAML` (for `tools/verify.py`).
- Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` with cached Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, configured in the repository root `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`).

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | `lean-formalized` | `OneProbeSharpError` (`OneProbeSharpError.main`) | `PASS` (no `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only) |
| `T2` | `analytical-proof` | Section 4.7 of [`../paper.md`](../paper.md) | `MANUAL REVIEW` |

## How to inspect the evidence

- **Model audit:** read `Outcome`, `answer`, `mismatch` and `Scheme` at the top of [`lean/OneProbeSharpError.lean`](lean/OneProbeSharpError.lean). `Scheme.error` is required only for sets with at most `r` elements, and for every item separately. Query weights are arbitrary nonnegative reals summing to one over `4m + 2` outcomes.
- **Statement audit:** compare the `#check` output for `OneProbeSharpError.main` with `T1`. `Real.log` is the natural logarithm.
- **Axiom audit:** confirm that `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
- **Corollary:** `T2` needs the upper bound in Theorem 1 of Buhrman, Miltersen, Radhakrishnan and Venkatesh, [doi:10.1137/S0097539702405292](https://doi.org/10.1137/S0097539702405292).

## Scope and limitations

- Lean checks the lower bound. It does not check the published upper bound or the asymptotic comparison in `T2`.
- No Lean nonvacuity witness is included. The characteristic vector with `m = n` satisfies the hypotheses with zero error, as explained in Section 2 of the paper.
- The check does not establish historical novelty, which rests on manual literature inspection.
