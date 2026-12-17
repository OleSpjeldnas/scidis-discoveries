# Verification

Verification instructions and check inventory for `switched-debruijn-lmi-necessity`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py switched-debruijn-lmi-necessity
```

To run the underlying exact rational verifier directly from `discoveries/switched-debruijn-lmi-necessity/`:

```bash
python3 verification/verify_certificates.py
```

The script prints a deterministic JSON report to stdout and exits `0` if and only if all checks pass.

## Requirements

- Python 3.10+ (standard library only for `verification/verify_certificates.py`: `argparse`, `fractions`, `hashlib`, `itertools`, `json`, `random`, `sys`)
- `PyYAML` (required only by the repository wrapper `tools/verify.py`)

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | `analytical-proof` | `paper.md` Sections 4.1–4.4 | `MANUAL REVIEW` (hand-written mathematical proof; not machine-checked) |
| `T2` | `analytical-proof` | `paper.md` Section 4.5 | `MANUAL REVIEW` (hand-written proof; Remark 5 conflict unresolved) |
| `C1` | `exact-computation` | `python3 verification/verify_certificates.py` | `PASS` (exit code 0; 26 JSON assertions verified) |

Specifically, `verification/verify_certificates.py` verifies in exact `fractions.Fraction` arithmetic using unpivoted symmetric Gaussian elimination (`pd_min_pivot`):

- **Three full-pipeline instances** (`I1_mixed_B1_zero` with $T=3$, `I2_mode_dependent_embedding` with $T=1$, `I3_M3_mixed` with $T=4$): checks basis-contraction leaf bound $\|X_w\|_F^2 \le 1/2$, positivity of all 399 FTG($T$) LMIs, positivity of all 263 De Bruijn($T$) LMIs (13), and deterministic SHA-256 digests of the constructed $(\mathcal{P}_{\hat\imath}, \mathcal{K}_{\hat\imath})$ certificates.
- **Random interior-LMI stress test**: 60 seeded trials ($M \le 3$, $n \le 3$, $m \le 2$, random zero entries in $B_h$, discontinuous piecewise-linear $\Phi$, 261 non-leaf LMIs) checking Lemma 1(a).
- **Fixed-order $l=0$ counterexample**: exact check of $\|A_1\|_\infty = \|A_2\|_\infty = 3/4 < 1$, $90^\circ$ rotation conjugation $R A_1 R^\top = A_2$, $R A_2 R^\top = A_1$, and $I_2 - A_1 A_1^\top \not\succ 0$ ($\|A_1\|_2^2 = 9/8 > 1$).

## How to inspect the evidence

- **Mathematical proofs (`T1`, `T2`)**: Inspect Lemmas 0, 1, 2 and the main proofs in `../paper.md` Sections 4.1–4.5.
- **Exact rational implementation (`C1`)**: Inspect `verification/verify_certificates.py`. Every matrix product, LMI block, and Gaussian elimination pivot operates exclusively on `fractions.Fraction` objects, eliminating floating-point rounding.
- **Output digests**: Confirm `debruijn_solution_sha256` values match `e93375ce...` (`I1`), `7c28c860...` (`I2`), and `19aece41...` (`I3`).

## Scope and limitations

- Automated execution covers only the finite worked instances, random interior trials, and $l=0$ counterexample in `C1`.
- The universal theorems `T1` and `T2` are not formalized in Lean 4 or any proof assistant; their validity rests on human/manual inspection of the analytical proof in `../paper.md`.
- Full-text priority and scope reconciliation with Lee and Khargonekar (2009, DOI `10.1109/TAC.2009.2012966`) regarding Remark 5 remain unverified because that reference is paywalled.
