# Verification Notes: `unit-disk-min-sum-mrmp-fptas-fixed-k`

## Run

From the repository root:

```bash
python3 tools/verify.py unit-disk-min-sum-mrmp-fptas-fixed-k --publish
```

To run the supporting script directly:

```bash
python3 discoveries/unit-disk-min-sum-mrmp-fptas-fixed-k/verification/verify_checks.py
```

## Requirements

- Python 3.10+ (standard library only: `fractions`, `heapq`, `math`).
- No external packages, network access, or theorem prover are required.

## What is checked

| Claim | Method | Script / Artifact | What the check verifies |
| --- | --- | --- | --- |
| `T1` | `analytical-proof` | `paper.md` (§4) | Not machine-checked. Complete written proof of Theorem 1 via Lemmas 1–4, Theorem 5, and Lemmas 6–7. |
| `T2` | `analytical-proof` | `paper.md` (§4) | Not machine-checked. Complete written proof of Theorem 5 (polynomial-size $(1+\varepsilon)$-quasiconvex semi-algebraic cell cover). |
| `C1` | `exact-computation` | `verification/verify_checks.py` | Supporting deterministic checks: exact rational verification of $(1+\varepsilon/4)(1+2\varepsilon/5) < 1+\varepsilon$, parameter ratios for Lemmas 4 and 6, Theorem 5 recurrence exponents for $k = 1, \dots, 5$, grazing-fraction stress tests (15 tests), clamped-lift stress tests (4 cases), and two illustrative $k = 2$ instances. |

## How to inspect the evidence

- `paper.md` contains the full self-contained proofs of Lemmas 1–7, Theorem 5 (`T2`), and Theorem 1 (`T1`).
- `verification/verify_checks.py` prints five deterministic summary lines (`INEQ`, `GRAZING`, `CLAMPED_LIFT`, `K2_INSTANCES`, and `ALL SUPPORTING CHECKS PASSED`). `tools/verify.py` checks these lines exactly against `discovery.yaml`.
- The recurrence table printed by `INEQ` reports `(B(2k), E(2k))` for $k = 1, 2, 5$: `(17, 2)`, `(711, 22)`, and `(33860037, 2026)`.

## Scope and limitations

- The Python script provides supporting sanity and numerical stress-test evidence only. It does **not** prove the universal theorems `T1` or `T2`, and it does **not** implement or run the Theorem 5 semi-algebraic cell cover.
- The two $k = 2$ checks are illustrative only: the symmetric disk swap has no walls, restricts waypoints to symmetric configurations, and does not execute the algorithm of Theorem 1.
- Neither `T1` nor `T2` is machine-checked in Lean. Both rely on cited standard theorems from Basu–Pollack–Roy (2006) whose exact constants were not independently audited (only finiteness and polynomiality for fixed $(d, D)$ are used).
- No external peer review or human mathematical review has been performed. Verification consists of the deterministic script above plus internal model-based review.
