# Verification

## Run

From the repository root, run `python3 tools/verify.py pac-verification-2d-rectangles-sqrtk-verifier --publish`.

## Requirements

Use Python 3 and the public repository’s verifier dependencies. The argument itself is written mathematics and requires no Lean toolchain.

## What is checked

| Claim | Evidence |
| --- | --- |
| T1 | Section 4 of [paper.md](../paper.md) |

## How to inspect the evidence

Check the quantile and rounding lemmas, the sparse signed discrepancy tester and the final soundness case split. The package verifier checks the declared files and claim mapping.

## Scope and limitations

The automated verifier does not check the universal mathematical argument. Internal model reviewers checked the written proof. The statement is a verifier sample bound and allows exact real messages and exhaustive search.
