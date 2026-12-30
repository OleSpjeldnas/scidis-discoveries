# Verification Instructions

All scripts run from the root of this discovery directory (`exact-global-edit-distance-arm64-neon/`). No prebuilt binaries or multi-megabyte raw sequence archives are bundled.

## 1. Exactness & Admissibility Check (C++20 / ARM64 NEON)

Requires `clang++` (or `g++`) with C++20 support on an ARM64/NEON host (tested on Apple M3 Pro, Apple clang 17.0.0).

```bash
python3 verification/run_exact_check.py
```

This compiles `verification/check_exact.cpp` and `verification/check_edges.cpp` against `src/exact.hpp` and `src/oracle.hpp` inside a temporary directory (leaving no binaries in the package), runs both, and verifies:
- Agreement with an independent unbanded Wagner–Fischer oracle (`src/oracle.hpp`) and scalar row recurrence.
- Feasibility of the constructive 12-mer upper bound (`d <= K <= max(n, m)`).
- Admissibility of the backward 6-mer suffix lower bound across 768-row block boundaries.
- Exactness of the guided, gap-only, static-band, bridge, and bidirectional wavefront solvers at distinct budgets (`d - 1`, `d`, `d + 1`, `K`, `max(n, m)`, and random below-`d`).
- Extreme-length boundary cases up to 55,000 characters per side.

## 2. Archived Benchmark Recomputation (Pure Python)

```bash
python3 verification/recompute_benchmarks.py
python3 verification/recompute_negative_regimes.py
```

Both scripts use only the Python standard library and recompute all reported medians, ratios, ablation effects, losing-regime ratios, and synthetic clustered-edit stress ratios directly from the SHA-256-verified TSV files in `artifacts/`.

## Scope Notes

- Full raw-timing reproduction against Edlib 1.2.7, WFA2 2.3.6/BiWFA, and A*PA2 requires the pinned external source archives and Rust nightly toolchain on Apple M3 Pro, which are intentionally excluded from this compact package.
- As documented in `paper.md`, 8 original run `stdout.log`/`stderr.log` receipts listed in `FINAL.sha256` are missing from the source archive, and AddressSanitizer did not start under macOS in the original evaluation; no ASan pass or formal proof is claimed.
