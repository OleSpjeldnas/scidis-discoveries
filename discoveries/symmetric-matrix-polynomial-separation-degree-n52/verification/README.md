# Verification guide

## Run

For a fresh checkout, you can fetch precompiled dependencies from the package's `verification/lean` directory before running the verifier.

```sh
grep -h '^import Mathlib' WeightedGraphDegree.lean WeightedGraphDegree/*.lean | cut -d' ' -f2 | xargs lake exe cache get
```

From the repository root run

```sh
python3 tools/verify.py symmetric-matrix-polynomial-separation-degree-n52
```

## Requirements

Use Python 3 with PyYAML, Lean 4.36.0 and Lake with the package’s pinned Mathlib dependencies.

## What is checked

The package-local target WeightedGraphDegree compiles the proofs. The verifier checks the declarations named in discovery.yaml and their axiom dependencies. The permitted axioms are propext, Classical.choice and Quot.sound.

## How to inspect the evidence

Read lean/WeightedGraphDegree/Defs.lean for the action, invariance and small filters. Follow large_filter_step, inner_round and outer_loop in UpperBound.lean and lower_bound_pair in LowerBound.lean in that directory. In lean/WeightedGraphDegree.lean inspect symmetric_matrix_polynomial_separation_exponent_two for T1 and symmSeparatingDegree_bounds and symmSeparatingDegree_exponent_two for T2. The final axiom commands also cover intermediate lemmas.

## Scope and limitations

Check C1 and C2 manually in Section 4 of the paper. In particular, track degree under variable identification and quadratic substitution. The build does not assess literature priority, runtime or the optimal constant.
