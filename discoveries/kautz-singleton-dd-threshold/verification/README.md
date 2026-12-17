# Verification

## Run

Run the publication verifier from the repository root.

```bash
python3 tools/verify.py kautz-singleton-dd-threshold --publish
```

These commands build the shared target and print the declaration and its axioms.

```bash
lake build KautzSingletonDD
lake env lean --stdin <<'LEAN'
import KautzSingletonDD
#check @KautzSingletonDD.ks_dd_achievability
#print axioms KautzSingletonDD.ks_dd_achievability
LEAN
```

## Requirements

- Python 3.10 or later with PyYAML for the verifier.
- Lean 4.36.0 and Lake through the root toolchain. The root Lake manifest pins Mathlib and its transitive dependencies.

## What is checked

| Claim | Evidence | Check |
| --- | --- | --- |
| T1 | [Root theorem](lean/KautzSingletonDD.lean), `KautzSingletonDD.ks_dd_achievability` | The verifier builds the target, checks the declaration's module and proposition type, and audits its axioms. |
| T2 | [Manuscript, Section 4.4](../paper.md#44-asymptotic-comparison-t2) | Read the limit argument and compare the coefficient with the cited randomized-design theorem. |

## How to inspect the evidence

- [Design.lean](lean/KautzSingletonDD/Design.lean) defines `ev`, `ksMem`, `PD`, and `DDdeclared` and proves the polynomial agreement and interpolation bounds.
- [Coverage.lean](lean/KautzSingletonDD/Coverage.lean) defines `uprob` by exact subset counts and proves `coverage_bound` for simultaneous hits.
- In the [root module](lean/KautzSingletonDD.lean), `ddErrProb` applies `uprob` to the event that the declared set differs from the true set. Compare the type of `ks_dd_achievability` with [T1](../paper.md#t1), especially the order of the block-length rule and error-tolerance quantifiers. The axiom audit permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Scope and limitations

The original formalization passed a clean-room Lean kernel replay and a standard-axiom audit of the end-to-end theorem and ten supporting declarations. The study also received documented internal AI-assisted review. The public verifier checks T1 against the ported source and leaves T2's comparison with published literature to manual review. The original verification did not configure a separate machine-checked witness that instantiates the theorem's hypotheses. The mathematical scope and finite-size limitations are described in the [manuscript](../paper.md).
