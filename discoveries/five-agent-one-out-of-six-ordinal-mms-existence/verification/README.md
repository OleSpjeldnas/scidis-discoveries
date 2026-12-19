# Verification

## Run

Run `python3 tools/verify.py five-agent-one-out-of-six-ordinal-mms-existence --publish` from the repository root.

## Requirements

Python 3 and the pinned Lean toolchain through elan and Lake.

## What is checked

| Claim | Declaration | Evidence |
| --- | --- | --- |
| T1 | `OrdinalMMS5.five_agent_one_out_of_six_mms` | Compilation and axiom audit |

## How to inspect the evidence

Inspect the normalization and four-agent reduction, the two divider constructions, the matching invariant and the final assembly theorem.

## Scope and limitations

This is an existence theorem for exactly five agents. The proof supplies no running-time guarantee. The known failure of one-out-of-five maximin shares, used to interpret the denominator as tight, is separate from the Lean theorem. For the structural case analysis, the formal source controls the statement, indices and branch conditions.
