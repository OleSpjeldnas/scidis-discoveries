# Verification

Verification instructions and check inventory for `cryoem-heterogeneous-projected-cubic-capacity-sharp-threshold`.

## Run

From the repository root:

```bash
python3 tools/verify.py cryoem-heterogeneous-projected-cubic-capacity-sharp-threshold --publish
```

To run the exact computations directly (from `discoveries/cryoem-heterogeneous-projected-cubic-capacity-sharp-threshold/`):

```bash
python3 verification/verify_census.py combinatorics   # claim C1, about 1 s
python3 verification/verify_census.py jacobian        # claim C2, under 1 s
```

## Requirements

- Python 3.10 or later; `verify_census.py` uses only the standard library (integers, fractions, a seeded `random.Random`).
- `PyYAML` for `tools/verify.py`.
- Do not run with `python -O`: the checks are assertions, and the script refuses to run without them.

## What is checked

| Claim ID | Method | Target / Command | Expected outcome |
| :--- | :--- | :--- | :--- |
| `T1`, `T2`, `T3`, `T4`, `T5`, `N1`, `N2` | `analytical-proof` | [paper.md](../paper.md), Section 4 | Manual reading |
| `C1` | `exact-computation` | `python3 verification/verify_census.py combinatorics` | Six count lines and `C1 PASS` |
| `C2` | `exact-computation` | `python3 verification/verify_census.py jacobian` | Four rank lines and `C2 PASS` |

## How to inspect the evidence

- `degree_census(a, L)` starts from all zero-sum equatorial mode triples, checks that their least-degree triples are the blocks of display (2) in the paper, checks the subset inequality $\mathrm{int}(B)\cdot N_L\le m_L\cdot n(B)$ of Section 4.8 on every subset of degrees, and compares the mode-class count on $R\le4$ shells with $D_3(R)$, asserting a difference of $a(R^3+R^2)$.
- `incidence_checks`, `split_checks` and `rounding_checks` test the codimension inequality and the constants of Section 4.9, and the conversion $20\lceil\sqrt K\rceil+3\le43\sqrt K$, in exact arithmetic.
- `low_band(S, K)` builds the exact integer Jacobian of the pooled $L=2$, $a=1$ third moment in the forms $x^\top Yz$ and $\mathrm{tr}(Y_1Y_2Y_3)$, and `rank_mod` computes its rank modulo $1{,}000{,}003$. The two small `rank_mod` assertions test the elimination routine itself.
- Section 4.14 of the paper gives the domain-coverage argument for each computation: every instance in the stated finite domain is enumerated, and a rank modulo a prime is a lower bound for the generic rank, which the analytic upper bounds then match.

## Scope and limitations

- The computations cover finite ranges only: cutoffs $2\le L\le12$, $R\le4$ shells for the class count, $S\le84$ for the codimension inequality, and four Jacobian instances at $L=2$. They cross-check the proof and do not certify the general theorems.
- All theorem claims (`T1`–`T5`, `N1`, `N2`) rest on the written proof in the paper. That proof received blinded internal proof review by AI models from two different model families; it is not machine-checked, and no human or external review has been performed.
- The sharp bound of `T1` is nonvacuous only for $R>512{,}000$; no computation probes that regime.
