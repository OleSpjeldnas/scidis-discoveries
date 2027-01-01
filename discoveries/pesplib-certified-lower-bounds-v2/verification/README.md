# Verification Guide

## 1. Local Table & Manifest-Metadata Check (Zero Network)

```bash
python3 verification/verify_tables.py
```

Checks only table arithmetic across all 22 standalone rows of `results/summary_22.tsv` vs. `verification/comparators.tsv` (`flipcut_lb`, `prior_lit_lb`, `listed_ub`), LB gains, own gaps, `gap@B`, primal excess, and manifest-row completeness for all 88 entries in `results/certificates_manifest.tsv` (printing a JSON summary). The `split` column values (`dev_2`, `fresh_12`, `v1_attempted_8`) are retained solely as immutable archive subdirectory path keys matching `certificates.tar.gz`; they are not freshness or held-out claims. This script does **not** replay certificates, hash files on disk, or verify `certificates.tar.gz`.

To check the 6 shipped source/checker files recorded in `results/FREEZE_V2.sha256` (note: `checker/checker_v2.py` ships relocated at `verification/checker_v2.py` with identical SHA-256; the 5 entries `bin/dual_v2`, `bin/prim_v2`, `run_v2.sh`, `queue_v2.sh`, and `PROTOCOL_V2.md` are withheld/unshipped, so `shasum -c results/FREEZE_V2.sha256` fails on 6 paths):

```bash
shasum -a 256 src/core.hpp src/clu.hpp src/hard.hpp src/dual_v2.cpp src/prim_v2.cpp verification/checker_v2.py
```

## 2. Full 22-Instance Exact Certificate Replay

All 66 certificate and solution files (`cert.bin`, `cert.json`, `sol.txt` across 22 instances; `1,997,806,750` bytes uncompressed, excluding the 22 `summary.txt` logs and raw upstream inputs) are packaged deterministically as `certificates.tar.gz` for release hosting (**planned URL—not yet uploaded; returns 404 until uploaded after approval**):

- **Planned release URL:** `https://github.com/OleSpjeldnas/scidis-discoveries/releases/download/pesplib-certificates-v2/certificates.tar.gz`
- **Size:** `777048568` bytes (`741.05 MiB`)
- **SHA-256:** `ae3d74baad065f8496b4a7aa7d5400355792528ac43a8d5be67a43a0a1ca5bce`
- **Official checker (`verification.cpp`, compiled with `-std=c++98`):** `https://timpasslib.aalto.fi/data/verification.cpp` (SHA-256 `7f126918a188ec58f89af092b4b3ac3b74d3b82d3e60b8cba92ab585c1230c8b`)

Requires Python 3 with NumPy (default `--checker-python` is `sys.executable`) and `clang++` or `g++` (default `--cxx`). Optional: fetch the 22 official raw `.txt` files separately via `python3 verification/fetch_pesplib.py --out /path/to/pesplib_raw`.

### Offline Replay (Recommended Before Release Upload)

```bash
python3 verification/replay_certificates.py \
  --certificates-archive /path/to/certificates.tar.gz \
  --pesplib-data-dir /path/to/pesplib_raw \
  --verification-cpp /path/to/verification.cpp \
  --checker-python /path/to/python-with-numpy \
  --jobs 4
```

### Online Replay (Only After the Planned Release Asset Is Uploaded)

```bash
python3 verification/replay_certificates.py --jobs 4
```

What each script verifies:
- `replay_certificates.py` enforces HTTPS-only downloads and rejects non-HTTPS redirects when downloading `certificates.tar.gz` (once uploaded) and `verification.cpp`.
- `fetch_pesplib.py` downloads `set-01.tar.gz`, `set-02.tar.gz`, and `set-03.tar.gz` from `https://timpasslib.aalto.fi/data/pesplib/` via `urllib.request.urlretrieve` (without a custom HTTPS-only redirect handler) and verifies pinned archive SHA-256 digests plus all 22 per-file `verification/raw.sha256` digests (raw upstream files are not redistributed because upstream archives carry no SPDX header).
- `replay_certificates.py` verifies exact `certificates.tar.gz` byte size (`777048568`) and SHA-256 (`ae3d74baad065f8496b4a7aa7d5400355792528ac43a8d5be67a43a0a1ca5bce`), extracts fail-closed into a temporary directory accepting only the exact 66 regular files in `results/certificates_manifest.tsv` (`cert.bin`, `cert.json`, `sol.txt`) with exact header sizes and per-file SHA-256 digests (no symlinks, directories, traversal, duplicates, or extra files).
- Replays `verification/checker_v2.py lb` (exact integer arithmetic with range-guarded NumPy int64 tables and Python integer totals), `verification/checker_v2.py ub`, and official `verification.cpp` (`-std=c++98`) across all 22 instances with bounded concurrency (`--jobs`, default `min(4, cpu_count)`), asserts exact equality with `results/summary_22.tsv` (`v2_lb`, `v2_ub`, `clusters`, `copies`, `virt_pairs`, `Timetable is feasible.`, `LB <= UB`), and removes temporary extractions automatically (unless `--keep-temp` is passed).

## 3. Building the MIT-Licensed Solver from Source

```bash
clang++ -O3 -mcpu=native -ffast-math -std=c++20 -Wall -Wextra -Wno-sign-compare src/dual_v2.cpp -o bin/dual_v2
clang++ -O3 -mcpu=native -std=c++20 -Wall -Wextra -Wno-sign-compare src/prim_v2.cpp -o bin/prim_v2
```

On Linux toolchains, append `-pthread` if needed. In `dual_v2.cpp`, `-ffast-math` applies to the FP32 heuristic warm phase and soft re-anneal that propose prices; hard sweeps use exact `int64` arithmetic (one `double` mean centers each update shift), and `prim_v2.cpp` omits `-ffast-math`. Because `dual_v2` uses multi-threaded (`--threads 2`) wall-clock budgets (`--from-raw 900 --soft-sec 360`), re-running from source produces new certified bounds rather than bit-identical certificates; exact replay of the reported numbers uses the pinned `certificates.tar.gz` archive above.
