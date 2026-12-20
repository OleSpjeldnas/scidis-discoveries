# Verification

Verification instructions and check inventory for `pure-unlearning-smooth-sc-sco-condition-number-lower-bound`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py pure-unlearning-smooth-sc-sco-condition-number-lower-bound
```

Or run the self-contained verification script directly from `discoveries/pure-unlearning-smooth-sc-sco-condition-number-lower-bound/`:

```bash
python3 verification/verify.py
```

Optionally pass `--out /path/to/certificate.json` to emit the full canonical JSON check breakdown.

## Requirements

- Python 3.10+ (standard library only for `verification/verify.py`; `PyYAML` for `tools/verify.py`)
- No network access, external packages, or GPU required

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | `analytical-proof` | Written proof in `../paper.md` (Section 4) | Manual inspection (no automated theorem prover run in this package) |
| `T2` | `analytical-proof` | Written proof in `../paper.md` (Sections 3 & 4.5) | Manual inspection |
| `C1` | `exact-computation` | `python3 verification/verify.py` | `PASS` (361,800 positive checks, 0 failures, 14/14 negative controls rejected, `endpoint_holds: true`) |

## How to inspect the evidence

- **Analytical proof (`T1`, `T2`)**: Read `../paper.md` Section 4 line by line, paying special attention to Lemma 2 (open-ball Hessian $\beta I$ and global gradient bound), Lemma 3 (uniform domination for all Borel $P$), Lemma 6 (use of $N = n - m, U \equiv \emptyset$), Lemma 7 (total padded request rule $U_u(Z)$), and Section 4.4 (the three-case analysis including $\alpha = 0$).
- **Exact-rational script (`C1`)**: Inspect `verification/verify.py`. Every pass/fail predicate uses `fractions.Fraction` or Python `int` arithmetic with no floating-point comparisons. Irrational powers and square roots are eliminated by raising both sides to integer powers. Run with `--out` to inspect counts per check name and verify all 14 negative controls (`N1`–`N13`, including `N2b`).

## Scope and limitations

- The automated script verifies finite parameter grids, exact algebraic identities, 1-D/2-D Huber loss properties, exact binomial tails, an exhaustive binary request-rule census for even $n \le 12$ (5,460 configurations), and negative-control rejection.
- It does *not* mechanically verify the measure-theoretic arguments (Lemmas 3 and 7) or general-$d$ volumetric packing (Lemma 8). Those rest on the written proof in `../paper.md`.
- Source fidelity of Assumption 1 and Definitions 1–2 to arXiv:2606.01527 is not checked automatically.
