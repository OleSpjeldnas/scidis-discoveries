# Exact Integer-Checked Lower-Bound Certificates for All 22 PESPlib Benchmarks

## Scope & Headline Claim

This package publishes **22 standalone exact numeric lower-bound (LB) certificates** on all 22 official PESPlib periodic-timetabling benchmarks (`T = 60`), compared against dated external exact baselines checked on **2027-01-01**.

**What is claimed (and nothing broader):**

- **C1 (22 standalone LB certificates vs. external baselines):** All **22/22** exact integer-checked LB certificates exceed `joangorting/pesplib-railway-bounds` v1.0.0 (`daa12f9b`, pushed 2026-12-29, HEAD checked 2027-01-01; matched to its committed receipts, instance hashes, and objective—its verifier is not bundled or run by this package's replay scripts) by **+7.92%** (`BL1`: `5,158,907` vs. `4,780,172`) to **+15.65%** (`R4L4`: `24,210,295` vs. `20,934,844`), and exceed the earlier published literature maximums listed in `verification/comparators.tsv` on all **22/22** instances by **+12.49%** (`R1L1`) to **+34.79%** (`R4L4`).
- **C2 (primal losses and unmet gap benchmark):** All **22/22** verified companion primal upper bounds from `prim_v2` trail the TimPassLib listed incumbent `B` by **+3.25%** (`R4L4v`) to **+22.18%** (`BL4`), and **0/22** instances reach a `<= 10%` own-gap benchmark (own gap **20.24%–34.50%**; gap at listed `B` **15.22%–32.37%**; five unlisted Dec 19–24, 2026 submissions in `mobluehq-llc/planning-records-dec-2026` tighten `gap@B` by `0.00–0.03 pp` on `R2L2`, `R3L4`, `R4L1`, `R4L2`, `R4L3`). That `<= 10%` was the original target rests on an unshipped internal protocol; the gaps themselves are computed directly from the archived certificates and solutions.

**Explicit non-claims:** These are **22 standalone numeric certificate results only**. We make **no** claims of held-out freshness, prior-version comparison, algorithm novelty, runtime advantage, general PESP performance, or solver superiority.

## Dated External Comparators (Checked 2027-01-01)

To our knowledge as of **2027-01-01**, no published source reports stronger certified full-instance lower bounds across these 22 PESPlib benchmarks:

- **Primary exact certified baseline:** Anders Houlberg, `joangorting/pesplib-railway-bounds` v1.0.0 (commit `daa12f9b41e3598493dffb6da00accc5e916dbc9`, pushed 2026-12-29, verified HEAD 2027-01-01; 8.3 MB total; Lean 4.36.0 soundness proof plus C++20/Python verifiers; comparator values matched to its committed receipts, instance hashes, and objective—its verifier is not bundled or run by this package's replay scripts).
- **Earlier literature maximums** (all strictly below `pesplib-railway-bounds` on all 22): Lindner & Masing (*Math. Prog.* 2025/2026, `10.1007/s10107-025-02220-5`), Masing, Lindner & Ebert (*OR Forum* 2023, `10.1007/s43069-023-00229-0`), Lindner, Liebchen & Masing (ATMOS 2021), Lindner & Liebchen (ATMOS 2020), PESPlib web table (`R1L1v`, 2021-07-06), and Masing (2025 Ph.D. dissertation, Table 8.2 reproduces MLE23).
- **Subinstance preprint:** Riedmüller & Lindner (`arXiv:2510.12466`, Oct 2025) evaluates `cXPESP` LP bounds on *subinstances* of `R1L1` (1, 2, 5, 10 lines), not full 22 PESPlib instances.
- **Primal incumbents:** TimPassLib (`https://timpasslib.aalto.fi/pesplib.html`, checked 2027-01-01; notes *"Lower bounds are not verified."*) plus five unlisted Dec 19–24, 2026 primal records in `mobluehq-llc/planning-records-dec-2026` (no PESPlib lower bounds; objectives not recomputed here).

## Solver Authorship vs. Certificate Results Authorship

- **Solver pipeline (`src/*`, mixed authorship across three model families):**
  - **Anthropic (Claude Opus):** Cycle-cluster dual solver foundation (`src/clu.hpp`, initial `src/core.hpp` and primal/dual ancestors) and pre-launch dual patch integrated into `src/dual_v2.cpp` (`--soft-sec`, `warm_e1 = 0.01`, restoring `-ffast-math`).
  - **OpenAI (Astra):** Residual ceiling diagnosis, exact-integer hard half-difference polish ancestor (`src/hard.hpp` ancestor), shared virtual fill design, and pre-run code reviews (`saturation`/`scaled` guards, UBSan fixes).
  - **Google (Gemini Helium):** `src/dual_v2.cpp` / `src/prim_v2.cpp` integration, `src/core.hpp` and `src/hard.hpp` integration, and `verification/checker_v2.py`.
- **Certificate results & execution:** **Google (Gemini Helium)** built and ran `dual_v2` and `prim_v2` to produce the 22 archived certificates and solutions, recorded `results/FREEZE_V2.sha256`, and authored `verification/checker_v2.py`.

## Search vs. Exact Verification & What Ships

In `dual_v2`, the warm phase (`src/clu.hpp`, `src/dual_v2.cpp`) and soft re-anneal use FP32 heuristic DP and messages (`-ffast-math`) only to propose cluster decompositions and prices; those prices are rounded to the `1/16` integer grid and re-evaluated in exact integers. Hard sweeps (`src/hard.hpp`) use exact `int64` DP, messages, residuals, and objective evaluation (one `double` mean centers each update shift), and `verification/checker_v2.py` replays certificates in exact integer arithmetic with range-guarded NumPy int64 tables and Python integer totals.

**Shipped vs. unshipped files:** This package ships all 5 solver source files (`src/*`), `verification/checker_v2.py`, tables, and manifests. It does **not** ship compiled binaries (`bin/dual_v2`, `bin/prim_v2`), internal run scripts (`run_v2.sh`, `queue_v2.sh`), internal protocols/reports, prior-version certificates, or the 22 `summary.txt` logs. Public readers therefore cannot verify unshipped freeze entries, prior run exposure, wall-time/RSS/load figures, or target history from this package alone; running `shasum -c results/FREEZE_V2.sha256` fails on 6 entries (5 unshipped plus `checker/checker_v2.py`, which ships at `verification/checker_v2.py` with identical SHA-256). The `split` column values (`dev_2`, `fresh_12`, `v1_attempted_8`) in `results/summary_22.tsv` and `results/certificates_manifest.tsv` are retained strictly as immutable archive subdirectory path keys matching `certificates.tar.gz`—they are not freshness or held-out claims.

## Pinned Certificate Archive & Verification

The 66 certificate and solution files (`cert.bin`, `cert.json`, `sol.txt` × 22 instances; `1,997,806,750` bytes uncompressed; no raw upstream data or run logs) are packaged deterministically for release hosting (**planned URL—not yet uploaded; returns 404 until uploaded after approval**):

- **Planned release URL:** `https://github.com/OleSpjeldnas/scidis-discoveries/releases/download/pesplib-certificates-v2/certificates.tar.gz`
- **Size:** `777,048,568` bytes (`741.05 MiB`)
- **SHA-256:** `ae3d74baad065f8496b4a7aa7d5400355792528ac43a8d5be67a43a0a1ca5bce`

```bash
# 1. Offline table arithmetic and manifest-metadata check only (zero network; does not replay certificates)
python3 verification/verify_tables.py

# 2. Verify the 6 shipped files against results/FREEZE_V2.sha256
#    (checker/checker_v2.py is located at verification/checker_v2.py in this package)
shasum -a 256 src/core.hpp src/clu.hpp src/hard.hpp src/dual_v2.cpp src/prim_v2.cpp verification/checker_v2.py

# 3. Full 22-instance exact replay (offline before release upload)
python3 verification/replay_certificates.py \
  --certificates-archive /path/to/certificates.tar.gz \
  --pesplib-data-dir /path/to/pesplib_raw \
  --verification-cpp /path/to/verification.cpp \
  --jobs 4

# Online option (only after the planned release asset is uploaded):
# python3 verification/replay_certificates.py --jobs 4
```

See [paper.md](paper.md) for the complete 22-instance table, verification details, and limitations, and [verification/README.md](verification/README.md) for full replay and build details. Raw PESPlib `.txt` archives carry no SPDX header and are not redistributed.
