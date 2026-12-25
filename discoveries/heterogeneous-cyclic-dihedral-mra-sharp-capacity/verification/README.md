# Verification

Verification instructions and check inventory for `heterogeneous-cyclic-dihedral-mra-sharp-capacity`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py heterogeneous-cyclic-dihedral-mra-sharp-capacity --publish
```

To run the underlying scripts directly, from `discoveries/heterogeneous-cyclic-dihedral-mra-sharp-capacity/`:

```bash
python3 verification/verify_determinants.py   # claim C1, under a second
python3 verification/finite_diagnostics.py    # auxiliary diagnostics for T1, T2, N1, a few seconds
```

## Requirements

- Python 3.10+ with `PyYAML` (for `tools/verify.py` only).
- Both scripts use only the Python standard library (`fractions`, `itertools`, `collections`, `math`). No other packages, data files or hardware are needed.

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `C1` | `exact-computation` | `python3 verification/verify_determinants.py` | `PASS`: the 24-system reduction holds and all six determinants equal the stated nonzero integers |
| `T1` | `analytical-proof` | Sections 4.3–4.6, 4.8, 4.9 of [`../paper.md`](../paper.md); auxiliary `finite_diagnostics.py` | `MANUAL REVIEW` (auxiliary check must pass) |
| `T2` | `analytical-proof` | Sections 4.7–4.9; auxiliary `finite_diagnostics.py` | `MANUAL REVIEW` (auxiliary check must pass) |
| `N1` | `analytical-proof` | Sections 2.3 and 4.2; auxiliary `finite_diagnostics.py` | `MANUAL REVIEW` (auxiliary check must pass) |
| `T3` | `analytical-proof` | Section 4.9 | `MANUAL REVIEW` |
| `T4` | `analytical-proof` | Section 4.10 | `MANUAL REVIEW` |
| `T5` | `analytical-proof` | Section 4.11 | `MANUAL REVIEW` |

## How to inspect the evidence

- **Determinant certificate (`C1`).** In `verify_determinants.py`, compare `AWAY` with the away vectors (6) of the paper and `matrix()` with the row formula (7). Rows are ordered by `x`, then `y`. The six column groups are `ij, ik, ji, jk, ki, kj`, and the carry is `h0 = (x + y + z - r0)/6`. `det_bareiss()` performs fraction-free elimination over the integers with row pivoting and asserts that every division is exact. `det_fraction()` recomputes the determinant over the rationals. Both must equal the integers in `EXPECTED`, which are the values printed in Section 3 of the paper.
- **Coverage of all cases.** `check_reduction()` checks, for each of the 24 pairs `(r, nu)` (residue `r = wp - 6 floor(wp/6)` and number `nu` of nonnegative blocks), that the block system has the same offsets as `M_r0` with `r0 = (r - nu) mod 6`, a carry between 0 and 3, and a constant carry difference across all 36 rows. Section 4.6 of the paper explains why this, together with the six nonzero values, covers every length, both group actions, every sign pattern and every cell of the construction.
- **Control.** The script confirms that each determinant vanishes at `X = Y = 1`, so the carry shifts are essential.
- **Diagnostics (`T1`, `T2`, `N1`).** `finite_diagnostics.py` replays, at small or moderate lengths, combinatorial facts that the paper proves in general. It checks the orbit counts of Section 2.3 for p = 3..90, the role bookkeeping of Section 4.5 at 72 lengths, and the spare and step coverage of Section 4.8 for p = 60..360. It also checks the location facts and graph connectivity of Section 4.7 for h = 1..15, including a control at h = 5, p = 540 where the deleted-Nyquist variant fails at the unadjusted length. Each printed line is asserted by `discovery.yaml`.

## Scope and limitations

- The automated checks establish only the six determinant values and the finite reduction behind `C1`. Every theorem (`T1`–`T5`, `N1`) rests on the hand-written proof in the paper, which has not been machine-checked. This includes the stationarity argument, the Gauss-sum estimate, the reflection bookkeeping, the short-length winding argument and the global identification step.
- The diagnostics run at lengths far below the range p > (384b)² of `T1`. They are consistency checks, not evidence for the theorems.
- The checks do not establish historical novelty, which rests on a partial screen of the literature and of works citing Bandeira et al. (see Sections 1.2 and 5 of the paper).
