# Verification

## Run

From the discovery directory run `python3 verification/check.py`. Expect `CHECKS PASSED`. From the repository root use `python3 tools/verify.py normwrank-polynomial-radius-linear-sos-degree`.

## Requirements

Python 3.9 or later with the standard library and assertions enabled.

## What is checked

The script checks constants, two recurrence evaluations, 20 scaled Jacobi kernels, Chebyshev coefficient identities for indices 1 through 101, and 651 assignments across 30 block profiles. It also tests a broken kernel normalization and detects omitted injections in five profiles.

## How to inspect the evidence

Compare `kernel` with step 2 of T1, `census` with steps 4 and 5, and `trace_checks` with step 6. Inspect the degree restrictions on Gram substitutions and the positivity argument in steps 1 and 3 manually. For T2 follow the normalization through the weighted maximum and check the final geometric series separately.

## Scope and limitations

The grouping comparison uses two rows at one point. It tests equality of forms only. Both analytical claims require manual review, including all universal bounds and the entire separate proof of T2.
