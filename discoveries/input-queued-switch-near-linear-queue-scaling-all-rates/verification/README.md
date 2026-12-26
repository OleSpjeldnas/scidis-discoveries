# Verification

## Run

For a first build, run `lake exe cache get` inside `verification/lean` to fetch precompiled Mathlib dependencies. This helps keep the build within the verifier’s timeout.

From the public repository root run

```sh
python3 tools/verify.py input-queued-switch-near-linear-queue-scaling-all-rates
```

## Requirements

Use Python 3 with PyYAML, Lake, Lean 4.36.0 and the Mathlib revision pinned in the package’s local workspace under `verification/lean`. Initial dependency installation requires network access.

## What is checked

The verifier builds the Switch library and audits the declarations for T1 and T2. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The same entry module proves `nonvacuity_witness` with diagonal rates 1/2 and off-diagonal rates 1/4 in dimension two.

## How to inspect the evidence

Start in `lean/Switch/Defs.lean` with the service update, product arrival law, `PosRec`, `statLaw`, `cost` and `Qstar`. In `lean/Switch.lean`, follow `policyStatement` to the causal construction in `Switch/PolicyMain.lean`. Read `Switch/Stationary.lean` for the stationary transfer and invariance proof. Check the quantifier order in `Qstar_le_polylog` and the logarithm estimate in `optimal_scaling`.

## Scope and limitations

Review C1 by comparing the definition of the exponent in the paper with equations (2) and (8) of Shah, Tsitsiklis and Zhong. Lean checks the two upper bounds. The external lower bound, interpretation of the model and literature assessment require separate inspection.
