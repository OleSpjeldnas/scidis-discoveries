# Verification

## Run

Run `python3 tools/verify.py deterministic-nonclairvoyant-vector-bin-packing-linear-ratio --publish` from the repository root.

## Requirements

Python 3 and the pinned Lean toolchain through elan and Lake.

## What is checked

| Claim | Declaration | Evidence |
| --- | --- | --- |
| T1 | `DVBP.exists_deterministic_linear_policy` | Compilation and axiom audit |

## How to inspect the evidence

Inspect ValidInstanceMM, the causal view, the pool invariants, the block closure rule and the sampled usage definition before reading exists_deterministic_linear_policy.

## Scope and limitations

The declaration has rational times and demands, and uses the sampled comparator. A comparator moving within a cell can have a different usage integral from its sampled value. The constants are large. The source policy replays history, so incremental running-time claims are outside this package.
