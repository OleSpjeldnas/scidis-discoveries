# Verification guide

## Run

From the repository root run

```sh
python3 tools/verify.py stembridge-monomial-character-interval-products
```

From the discovery directory run the auxiliary checks directly with

```sh
python3 -B verification/verify_all.py
```

## Requirements

Python 3.10 or later suffices for the scripts, which use the standard library. The repository wrapper also needs PyYAML.

## What is checked

- Ten products on two to four positions test routing up to matrix size 25.
- Full strand expansions for sizes 2, 3 and 4 check all shapes.
- Word reduction runs through size 6, the annulus quiver through 7, rotations through 5 and wall and source chart tests through 4.

## How to inspect the evidence

Read the cases in `verify_embedding.py` alongside Part 9. Its `Phi` groups by cycle type and expands power sums in the complete basis. In `verify_direct.py`, inspect `step` for subset enumeration and `check` for endpoint filtering. Compare the routines in `verify_cluster_steps.py` with Parts 2, 3 and 7. The direct run reports 2, 11 and 184 monomials and finishes with `ALL CHECKS PASSED`.

Adding `--negative-control` deliberately corrupts inputs. Expect three rejection messages and exit status 1. Status 0 in this mode indicates a missed corruption.

## Scope and limitations

The checks are auxiliary to T1 and T2. The two strand tests share character arithmetic. The finite cases cannot verify the scattering diagram arguments or the cited results. Both claims require manual review.
