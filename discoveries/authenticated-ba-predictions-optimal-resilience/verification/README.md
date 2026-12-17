# Verification

Verification instructions and check inventory for `authenticated-ba-predictions-optimal-resilience`.

## Run

From the repository root:

```bash
python3 tools/verify.py authenticated-ba-predictions-optimal-resilience
```

Or run the census directly from `discoveries/authenticated-ba-predictions-optimal-resilience/`:

```bash
python3 verification/census.py
```

## Requirements

Python 3 with the standard library only for `census.py`. `tools/verify.py` additionally needs PyYAML. The census runs in about 18 seconds.

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | analytical proof | Proof in `paper.md` §4 | Manual review; not machine-checked |
| `C1` | exact computation | `python3 verification/census.py` | Exit 0; the line `CHECKS {...}` with all ten checks true and a summary line with `"cases_checked": 26999098` and `"endpoint_holds": true`, as pinned in `discovery.yaml` |

The census has seven groups: GC (graded consensus, exhaustive abstract adversary, n ∈ {3, 4}); GC3 (three honest processes); WIN (window counting, all labelings, n ≤ 9); ADM (window and candidate-set arithmetic, n ∈ [64, 5000]); FALL (fallback arithmetic, n ∈ [3, 5000]); END (the explicit round bound, exhaustive for n ≤ 80 and at every breakpoint for n ≤ 3000); and SIM (48 king-selection simulations at n ∈ {65, 129}, f = t).

## How to inspect the evidence

Read `paper.md` §4.8 for the domain each group covers and what it does not. The script prints one `SIM {...}` line per simulation, then the `CHECKS` line and a summary. `paper.md` §4.1–§4.7 contains the proof of `T1`.

## Scope and limitations

- `T1` is a hand proof and is not machine-checked. The census does not prove it.
- Beyond the checked domains (n > 9 for window counting, n > 5000 or 3000 for the arithmetic, n > 4 for graded consensus) the statements rest on the written proof only.
- The simulations are sanity evidence only and omit selective round-3 disclosures. The common-proposal conclusion of the window lemma and the full signed protocol are not exercised by the script.
