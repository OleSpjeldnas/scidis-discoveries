# Verification guide

## Run

From the repository root run

```sh
python3 tools/verify.py migration-elimination-restricted-assignment-sqrt-m-copies
```

For a direct build use `lake build MigrationTreeCopies` from this package’s `verification/lean/` directory.

## Requirements

Use Python 3 with PyYAML, Lake, Lean 4.36.0 and the local manifest's Mathlib dependencies. Initial dependency setup may require network access.

## What is checked

The verifier builds the Lean target and audits the declarations for T1 and T2 against the standard axiom list of `propext`, `Classical.choice` and `Quot.sound`. C1 requires manual review.

## How to inspect the evidence

Read [the module](lean/MigrationTreeCopies.lean) starting with `IntervalSchedule` and `Nonmigration`. Check the distinct eligibility requirement in `IntegralTwoChoice`. Follow `forced_overlap` through `Forest.extend_trace` and `trace_capacity`. Compare the two schedules in namespace `Job` with `exact_family`. The specialization `nonvacuity_witness` gives five machines. Inspect `no_log_bound_two_choice` for the order of quantifiers and `no_log_bound` for the unrestricted implication.

## Scope and limitations

The kernel checks existence and impossibility for the stated schedule definitions. Independently check in Section 4 of [the paper](../paper.md) that idle machines preserve eligibility and that the floor grows at square-root rate. Literature comparisons and the job count are outside the declared formal results.
