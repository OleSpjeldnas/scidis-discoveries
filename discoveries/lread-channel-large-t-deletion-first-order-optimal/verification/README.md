# Verification

## Run

From the public repository root run:

```sh
python3 tools/verify.py lread-channel-large-t-deletion-first-order-optimal --publish
```

## Requirements

Python with the repository verifier dependencies, and Lean 4.36.0 via Elan. The local Lean workspace uses the standard library.

## What is checked

| Claim | File | Declaration |
| --- | --- | --- |
| T1 | [LReadMain.lean](lean/LReadMain.lean) | `lread_t_deletion_first_order_optimal` |

## How to inspect the evidence

Read the final declaration in the entry module alongside the channel definitions in [LReadChannel.lean](lean/LReadChannel.lean). The verifier builds the target and audits the declaration's axioms transitively. The result also received internal model review.

## Scope and limitations

The declaration proves existence and the stated power inequality. Taking logarithms gives the redundancy interpretation. The external converse and the feasibility of practical encoding and decoding are outside the declaration.
