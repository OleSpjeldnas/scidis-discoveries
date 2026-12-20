# Verification

## Run

From the repository root run `python3 tools/verify.py cryoem-equal-shell-projected-third-moment-generic-identifiability --publish`.

## Requirements

Python 3.10 or later. The certificate program uses the standard library.

## What is checked

| Claim | Evidence |
|---|---|
| T1 | Analytical proof in [the paper](../paper.md) |
| C1 | Exact rational elimination in [verify_certificates.py](verify_certificates.py) |

## How to inspect the evidence

Read the degree rescaling and rank argument in the paper. In the program, `verify_exact_jacobian_rank_q` checks the eight stated ranks. The other routines check bounded instances of the triangularity and nonvanishing identities.

## Scope and limitations

The executable checks finite instances. The uniform theorem and the fourth-shell collision argument are analytical and were internally reviewed.
