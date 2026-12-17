# Verification

Verification instructions and check inventory for `binary-locally-dense-code-pi2-complete`.

## Run

From the repository root:

```bash
python3 tools/verify.py binary-locally-dense-code-pi2-complete
```

Or run the census directly from `discoveries/binary-locally-dense-code-pi2-complete/`:

```bash
python3 verification/census.py
```

## Requirements

Python 3 with the standard library only for `census.py`. `tools/verify.py` additionally needs PyYAML. The census runs in well under a second.

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | analytical proof | Proof in `paper.md` §4 | Manual review; not machine-checked |
| `C1` | exact computation | `python3 verification/census.py` | Exit 0 and the line `== SUMMARY: ALL PASS ==`, plus the pinned census lines listed in `discovery.yaml` |

The census has four groups: (1) exact-fraction constants of the distance bound and the choice of t(α) on 24 values of α; (2) the idealized gadget (all rows of F₂ᴷ) for (K, t) ∈ {(2,2), (3,2), (3,3), (2,4), (3,4)}; (3) small-bias (AGHP) instances at Q ∈ {8, 16}; (4) the end-to-end reduction from covering radius on 470 small instances at each of α = 3/4 (t = 2) and α = 3/5 (t = 4), compared with brute-force decisions.

## How to inspect the evidence

Read `paper.md` §4.8 for what each census group covers. The script prints every check as `[PASS]` or `[FAIL]` with its parameters. `paper.md` §4.1–§4.7 contains the proof of `T1`.

## Scope and limitations

- `T1` is a hand proof and is not machine-checked. The census does not prove it.
- The end-to-end census uses idealized zero-bias replicated rows, with t = 2 for α = 3/4 (below the production t ≥ 4) and t = 4 for α = 3/5. The real small-bias construction at bias 1/64 is never run end to end; its bias and distance mechanics are exercised only at small Q (8 and 16).
- The script has two minor defects (a degenerate surrogate case and a non-strict assertion) that do not affect any claim.
