# Exact Global Edit Distance on Apple Silicon ARM64 (NEON)

Header-only C++20 implementation and reproducible verification package for score-only exact unit-cost global edit distance on uppercase `A/C/G/T` strings (lengths 0–55,000 per side) using ARM64 NEON.

## Headline Numbers (Single Apple M3 Pro Thread, 640-Record Genomic File)

| Comparison (process time, median) | Candidate (ms) | Comparator (ms) | Ratio (`comp / cand`) |
|---|---:|---:|---:|
| **vs. reviewer-tuned BiWFA/A\*PA2 dispatcher** (compact / larger, 15 rounds) | 200.404 / 200.469 | 254.821 / 250.039 | **1.272× / 1.247×** |
| vs. hybrid using candidate `upper::chain` (compact / larger, 15 rounds) | 200.404 / 200.469 | 237.402 / 235.764 | 1.185× / 1.176× |
| vs. best of 11 fixed external configs (trimmed A\*PA2 simple-inc, rebuild) | 200.438 | 395.833 | **1.975×** |
| vs. best of 11 fixed external configs (original supplied data) | 200.591 | 396.634 | 1.977× |
| Suffix-guide ablation vs. gap-only pruning (`noseed`) | 200.438 | 213.640 | **1.066×** (+6.18% saved) |

## Explicit Caveats and Losing Regimes

- **Losing regimes:** loses on 10 kb chimpanzee (`panTro6`) pairs (**0.846×** vs. raw BiWFA, API), short (<2 kb) highly divergent ($\ge 15\%$) pairs (**0.914×** vs. trimmed BiWFA, API), and synthetic 50 kb pairs with 200 end-clustered edits where trimmed BiWFA is **2.786×** faster end to end (ratio **0.359×**).
- **Strict scope:** score-only unit-cost global edit distance on uppercase `A/C/G/T` (no traceback, affine gap costs, ambiguous bases, or multithreading). Low-level headers assume validated inputs.
- **Provenance & economics:** single 640-record file (639 distinct ordered pairs) on one Apple M3 Pro; tuned dispatcher thresholds are post-selection on the same file; 8 original stdout/stderr build receipts listed in `FINAL.sha256` are absent from the source archive; no AddressSanitizer pass or formal proof is claimed; no realized economic savings or adoption are demonstrated.
- **Provisional priority (2026-12-29):** to our knowledge, this specific combination of a backward 768-row / 128-diagonal missing-6-mer table with $W$-Lipschitz smoothing and a right-boundary reach test inside a 12-lane NEON Myers kernel has not been published elsewhere; no "first" claim is made.

## Package Layout

- `src/` — header-only C++20 implementation (`exact.hpp`, `bi.hpp`, `bits.hpp`, `hint.hpp`, `upper.hpp`, `strip.hpp`) and independent unbanded Wagner–Fischer oracle (`oracle.hpp`).
- `verification/` — deterministic C++20 exactness/boundary runner (`run_exact_check.py`) and pure-Python archived recomputation scripts (`recompute_benchmarks.py`, `recompute_negative_regimes.py`).
- `artifacts/` — compact SHA-256-pinned summary and crossover TSVs from the original evaluation and independent clean rebuild.
- `paper.md` — full technical write-up, claims (`C1`, `M1`, `N1`), prior work, and limitations.
- `card.json` — explainer card (`scidis-card-v1`, without `importance`).

## Quick Verification

```bash
python3 verification/run_exact_check.py
python3 verification/recompute_benchmarks.py
python3 verification/recompute_negative_regimes.py
```

See [verification/README.md](verification/README.md) for details.
