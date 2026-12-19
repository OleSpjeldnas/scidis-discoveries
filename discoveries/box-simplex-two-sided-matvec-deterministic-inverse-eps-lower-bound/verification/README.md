# Verification

## Run

Run `python3 tools/verify.py box-simplex-two-sided-matvec-deterministic-inverse-eps-lower-bound --publish` from the repository root.

## Requirements

Python 3 and the pinned Lean toolchain through elan and Lake.

## What is checked

| Claim | Declaration | Evidence |
| --- | --- | --- |
| T1 | `BoxSimplex.main` | Compilation and axiom audit |

## How to inspect the evidence

Inspect NormOK and EpsSubopt, the definition of the transcript, the adversary lemma and the final dimension arithmetic.

## Scope and limitations

The declaration uses exactly T calls and dimensions at most ε⁻². Padding a shorter transcript and extending the dimensions are outside this declaration. Randomized algorithms, smaller dimensions, stronger oracles and matching upper bounds for this exact oracle remain outside the result.
