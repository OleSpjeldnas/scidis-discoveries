# Exact Integer-Checked Lower-Bound Certificates for All 22 PESPlib Benchmarks

## Abstract

We report **22 standalone exact integer-checked dual lower-bound (LB) certificates** across all 22 official PESPlib railway, bus, and vehicle-rail periodic-timetabling benchmarks (`T = 60`: `BL1`–`BL4`, `R1L1`–`R4L4`, `R1L1v`, `R4L4v`), produced by Google Gemini Helium runs of `dual_v2` using MIT-licensed solver code with mixed contributions across Anthropic Claude Opus, OpenAI Astra, and Google Gemini Helium. Against the strongest dated exact certified baseline checked on **2027-01-01** (`joangorting/pesplib-railway-bounds` v1.0.0, commit `daa12f9b`, pushed 2026-12-29; matched to its committed receipts, instance hashes, and objective—its verifier is not bundled or run by this package's replay scripts), all **22/22** archived certificates achieve higher exact lower bounds: **+7.92%** (`BL1`: `5,158,907` vs. `4,780,172`) to **+15.65%** (`R4L4`: `24,210,295` vs. `20,934,844`). Against the earlier published literature maximums listed in `verification/comparators.tsv`, all **22/22** are higher by **+12.49%** (`R1L1`) to **+34.79%** (`R4L4`). The solver uses FP32 heuristic phases to propose prices, followed by exact `int64` hard sweeps and exact integer certificate replay with range-guarded NumPy int64 tables and Python integer totals. **Scope limit:** this claim is restricted strictly to these 22 standalone dated numeric LB certificates; we make **no** claims of held-out freshness, prior-version comparison, algorithm novelty, runtime advantage, general PESP performance, or solver superiority. All **22/22** companion primal upper bounds from `prim_v2` trail TimPassLib listed incumbents (**+3.25% to +22.18%** excess), and **0/22** reach a `<= 10%` own-gap benchmark (own gap `20.24%–34.50%`, gap at listed `B` `15.22%–32.37%`). All 66 certificate and solution files (`cert.bin`, `cert.json`, `sol.txt` × 22; `1,997,806,750` B uncompressed) are packaged deterministically as `certificates.tar.gz` (`777,048,568` B, SHA-256 `ae3d74baad065f8496b4a7aa7d5400355792528ac43a8d5be67a43a0a1ca5bce`) for the planned release URL (not yet uploaded; returns 404 until uploaded after approval) and exact offline replay against official inputs and checker.

## 1. Problem, Dated Comparators, and Priority

The Periodic Event Scheduling Problem (PESP) seeks event potentials `pi_v in Z_60` (by total unimodularity of the constraint matrix with integer bounds, integer potentials suffice) minimizing weighted slack `sum W_a (D_a - L_a)` subject to `L_a <= D_a <= U_a` and `D_a = (pi_head - pi_tail) mod 60`.

- **Exact certified baseline (all 22 instances):** `joangorting/pesplib-railway-bounds` v1.0.0 (Anders Houlberg, ORCID `0009-0001-5943-3957`, commit `daa12f9b41e3598493dffb6da00accc5e916dbc9`, pushed 2026-12-29; checked HEAD 2027-01-01). It provides 22/22 solver-free rational flip-cut certificates (`8.3 MB` total, Lean 4.36.0 soundness proof plus C++20/Python verifiers), leaving `22.04%–41.52%` gaps to TimPassLib listed incumbents. All 22 comparator values in `verification/comparators.tsv` match its committed receipts (and instance hashes and objective match); its verifier is not bundled or run by this package's replay scripts.
- **Earlier published literature maximums:** Lindner & Masing (*Mathematical Programming* 2025/2026, `DOI: 10.1007/s10107-025-02220-5`), Masing, Lindner & Ebert (*OR Forum* 2023, `DOI: 10.1007/s43069-023-00229-0`), Lindner, Liebchen & Masing (ATMOS 2021), Lindner & Liebchen (ATMOS 2020), PESPlib web table (`R1L1v`, 2021-07-06), and Masing (2025 Ph.D. dissertation, Table 8.2 reproduces MLE23). All are strictly below `pesplib-railway-bounds` on all 22 instances.
- **Other external literature (checked 2027-01-01):** Live TimPassLib (`https://timpasslib.aalto.fi/pesplib.html`) lists no newer lower bounds and notes *"Lower bounds are not verified."* Riedmüller & Lindner (`arXiv:2510.12466`, Oct 2025) study `cXPESP` column generation on *subinstances* of `R1L1` (1, 2, 5, 10 lines), not full 22 PESPlib instances.
- **Primal incumbents (`B`):** Listed values on `timpasslib.aalto.fi/pesplib.html` (checked 2027-01-01). Five newer unlisted *primal* records sent Dec 19–24, 2026 by Adam Faust (`mobluehq-llc/planning-records-dec-2026`; no PESPlib lower bounds, objectives not recomputed here) tighten `B` slightly on `R2L2` (`38,770,727`), `R3L4` (`31,550,230`), `R4L1` (`46,345,460`), `R4L2` (`46,051,456`), and `R4L3` (`43,240,650`), changing `gap@B` by `0.0008–0.0254` percentage points (`<= 0.03 pp`).

To our knowledge as of **2027-01-01**, no published source reports stronger certified full-instance numeric lower bounds across these 22 PESPlib benchmarks.

## 2. Solver Pipeline & Exact Certificate Verification

The dual certificate values stand purely on the archived certificates replayed against the official raw PESPlib `.txt` inputs (`verification/raw.sha256`); intermediate experiments, logs, and prior-version runs are not shipped, and no claim rests on run history or solver provenance alone.

1. **Exact reduction (`src/core.hpp`):** Degree `<= 2` event elimination via exact min-plus convolution over `Z_60` and single-residue contraction, guarded before reduction by `D * sum(W * min(59, U - L)) < 2^48` in checked `__int128` arithmetic (and exact Python `int` in `verification/checker_v2.py`) so no finite cost saturates `INF = 2^50` before or after scaling by `D = 16`.
2. **Dual certificate generation (`src/dual_v2.cpp`, `src/clu.hpp`, `src/hard.hpp`):** Width-2 cycle-cluster decomposition separates **floating-point heuristic price search** from **exact-integer evaluation**:
   - *Floating-point heuristic phases (propose prices only; never certify a bound):* The warm phase (`src/clu.hpp`, `src/dual_v2.cpp`, compiled with `-ffast-math`) and the soft re-anneal (`--soft-sec`, messages capped at 100 average weights above minimum) use **FP32 messages and DP**. As noted in `src/dual_v2.cpp`, the re-anneal is heuristic only: its prices are rounded to the `1/16` integer grid and re-evaluated in exact integers.
   - *Exact-integer phases:* Hard half-difference sweeps (`src/hard.hpp`) perform exact `int64` (`1/16`-unit) DP, message updates, residuals, and objective evaluation, using one `double` mean solely to center each update shift (`std::llround(sum / nfin)`). Independent certificate replay (`verification/checker_v2.py`) performs exact integer arithmetic with range-guarded NumPy int64 tables and Python integer totals (with integer ceiling). Shared virtual fill chords (`--share-fills 2`) have zero base cost `c_e(r) = 0`.
3. **Companion primal heuristic (`src/prim_v2.cpp`):** Combines multi-start annealed blocked Gibbs over random induced forests, Dinic fixed-winding min-weight closure descent, and exact tree-DP moves.
4. **Exact certificate replay (`verification/replay_certificates.py`, `verification/checker_v2.py`):** Reads offline (`--certificates-archive`) or downloads (HTTPS-only, rejecting non-HTTPS redirects; **planned release URL not yet uploaded**) the pinned `certificates.tar.gz` (`777,048,568` B, SHA-256 `ae3d74baad065f8496b4a7aa7d5400355792528ac43a8d5be67a43a0a1ca5bce`), extracts strictly the 66 manifest-pinned regular files (`cert.bin`, `cert.json`, `sol.txt`), verifies all 22 official TimPassLib raw files against `verification/raw.sha256`, checks exact integer LB and UB in `checker_v2.py`, and verifies primal feasibility and objective equality using the official PESPlib `verification.cpp` (`-std=c++98`, SHA-256 `7f126918a188ec58f89af092b4b3ac3b74d3b82d3e60b8cba92ab585c1230c8b`). Note: `checker_v2.py` has no machine-checked formal proof (unlike `pesplib-railway-bounds` v1.0.0's Lean 4.36.0 verifier proof) and shares author provenance with the certificate execution; its soundness rests on the code argument (exact reductions, range guard before scaling, support taken before scaling, zero-cost virtual chords over all 60 residues, exact cluster minimization, and integer ceiling).

## 3. Complete 22-Instance Results

Full machine-readable metadata (including cluster counts, copies, virtual pairs, unlisted Dec 2026 primal incumbents, and unverified run-log accounting metadata such as wall times, peak RSS, load averages, and timestamps) is in `results/summary_22.tsv`. Rows are listed alphabetically; all 22 instances are reported together as standalone certificate results.

| Instance | Certified LB | Flip-Cut LB | Gain vs. Flip-Cut | Prior Lit LB | Certified UB | Listed B | UB Excess | Own Gap | Gap@B |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `BL1` | 5,158,907 | 4,780,172 | +7.92% | 4,252,778 (LM25) | 6,512,590 | 6,133,852 | +6.17% | 20.79% | 15.89% |
| `BL2` | 5,326,771 | 4,898,308 | +8.75% | 4,299,517 (LM25) | 6,678,677 | 6,282,830 | +6.30% | 20.24% | 15.22% |
| `BL3` | 5,259,794 | 4,870,910 | +7.98% | 4,290,946 (LM25) | 6,713,384 | 6,337,431 | +5.93% | 21.65% | 17.00% |
| `BL4` | 4,788,605 | 4,434,121 | +7.99% | 3,923,974 (LM25) | 7,056,036 | 5,775,151 | +22.18% | 32.13% | 17.08% |
| `R1L1` | 23,512,402 | 21,144,554 | +11.20% | 20,901,883 (LLM21) | 33,402,983 | 29,824,049 | +12.00% | 29.61% | 21.16% |
| `R1L1v` | 33,906,330 | 31,164,614 | +8.80% | 29,620,775 (PESP21) | 44,991,349 | 42,391,128 | +6.13% | 24.64% | 20.02% |
| `R1L2` | 23,421,233 | 21,000,219 | +11.53% | 19,886,799 (MLE23) | 31,039,702 | 30,055,723 | +3.27% | 24.54% | 22.07% |
| `R1L3` | 22,344,817 | 20,129,029 | +11.01% | 19,323,821 (MLE23) | 30,944,151 | 28,339,653 | +9.19% | 27.79% | 21.15% |
| `R1L4` | 20,448,889 | 18,125,807 | +12.82% | 17,283,850 (MLE23) | 27,333,040 | 25,877,852 | +5.62% | 25.19% | 20.98% |
| `R2L1` | 30,150,554 | 26,926,527 | +11.97% | 25,929,643 (MLE23) | 41,315,825 | 39,943,601 | +3.44% | 27.02% | 24.52% |
| `R2L2` | 29,594,077 | 26,532,179 | +11.54% | 25,642,692 (MLE23) | 40,618,899 | 38,783,647 | +4.73% | 27.14% | 23.69% |
| `R2L3` | 27,969,296 | 24,829,519 | +12.65% | 23,941,492 (MLE23) | 41,130,043 | 36,765,606 | +11.87% | 32.00% | 23.93% |
| `R2L4` | 23,458,730 | 21,194,998 | +10.68% | 19,793,447 (MLE23) | 34,253,334 | 31,497,313 | +8.75% | 31.51% | 25.52% |
| `R3L1` | 31,161,599 | 28,228,910 | +10.39% | 26,825,864 (MLE23) | 45,437,096 | 42,089,847 | +7.95% | 31.42% | 25.96% |
| `R3L2` | 31,873,267 | 28,757,424 | +10.83% | 27,178,406 (MLE23) | 45,125,854 | 43,281,389 | +4.26% | 29.37% | 26.36% |
| `R3L3` | 27,581,851 | 24,674,489 | +11.78% | 23,007,043 (MLE23) | 40,267,787 | 37,654,146 | +6.94% | 31.50% | 26.75% |
| `R3L4` | 23,158,147 | 20,373,691 | +13.67% | 17,432,725 (MLE23) | 33,536,753 | 31,553,558 | +6.29% | 30.95% | 26.61% |
| `R4L1` | 34,498,028 | 30,925,087 | +11.55% | 29,174,444 (MLE23) | 51,233,611 | 46,345,944 | +10.55% | 32.67% | 25.56% |
| `R4L2` | 34,001,693 | 30,327,744 | +12.11% | 28,664,399 (MLE23) | 49,213,779 | 46,062,018 | +6.84% | 30.91% | 26.18% |
| `R4L3` | 30,499,357 | 27,102,495 | +12.53% | 24,293,621 (MLE23) | 45,727,244 | 43,245,224 | +5.74% | 33.30% | 29.47% |
| `R4L4` | 24,210,295 | 20,934,844 | +15.65% | 17,961,400 (LL20) | 36,964,785 | 35,799,285 | +3.26% | 34.50% | 32.37% |
| `R4L4v` | 46,651,576 | 42,661,486 | +9.35% | 38,307,814 (LM25) | 62,047,599 | 60,097,211 | +3.25% | 24.81% | 22.37% |

### C1 — 22 Standalone Lower-Bound Certificates vs. External Baselines

- **All 22/22** exact integer-checked LB certificates exceed `joangorting/pesplib-railway-bounds` v1.0.0 (`daa12f9b`, 2026-12-29) by **+7.92%** (`BL1`, `7.9230%`) to **+15.65%** (`R4L4`, `15.6459%`), narrowing gaps at listed `B` from `22.04%–41.52%` to `15.22%–32.37%`.
- **All 22/22** exceed the earlier published literature maximums listed in `verification/comparators.tsv` by **+12.49%** (`R1L1`, `12.4894%`) to **+34.79%** (`R4L4`, `34.7907%`).

### C2 — Primal Losses and Unmet Optimality-Gap Benchmark

- All **22/22** verified companion primal upper bounds from `prim_v2` are worse than TimPassLib listed incumbents (`+3.25%` on `R4L4v` to `+22.18%` on `BL4`).
- **0/22** instances meet a `<= 10%` own-gap benchmark (own gap `20.24%–34.50%`, gap at listed `B` `15.22%–32.37%`). That `<= 10%` was the original target rests on an unshipped internal protocol; the gaps themselves are computed from the archived certificates and solutions.

## 4. Shipped Files vs. `results/FREEZE_V2.sha256` and Archive Paths

`results/FREEZE_V2.sha256` lists 11 entries recorded at `2026-12-31 18:10:16 EST`:
- All 5 source files (`src/core.hpp`, `src/clu.hpp`, `src/hard.hpp`, `src/dual_v2.cpp`, `src/prim_v2.cpp`) ship in place and match their listed SHA-256 digests.
- `checker/checker_v2.py` ships relocated at `verification/checker_v2.py` with identical SHA-256 (`43e4351f908fc3624fc888aa5484adbeb05905f12da155d8cc752375fccfd937`).
- The remaining 5 entries (`bin/dual_v2`, `bin/prim_v2`, `run_v2.sh`, `queue_v2.sh`, `PROTOCOL_V2.md`) are not shipped, so running `shasum -c results/FREEZE_V2.sha256` directly from the package root fails on 6 entries.

Inside the immutable `certificates.tar.gz` sidecar (and correspondingly in the `split` column of `results/summary_22.tsv` and `results/certificates_manifest.tsv`), the 22 instances sit under three retained subdirectory names: `dev_2/`, `fresh_12/`, and `v1_attempted_8/`. Those strings are preserved strictly as immutable archive path keys so `verification/replay_certificates.py` resolves all 66 archived files without altering the sidecar; they are **not** freshness, blind-sample, or held-out claims.

## 5. Limitations, Non-Claims, and Archive Integrity

1. **Standalone numeric certificates only:** No claim is made of held-out freshness, prior-version improvement, algorithm novelty, runtime advantage, general PESP performance, or solver superiority. No matched-budget dual rival sweep (HiGHS, SCIP, OR-Tools, `PESP_solver`, `cXPESP`, or matched-budget baseline rerun) was run, and `prim_v2` loses on 22/22 UBs.
2. **External release archive required for exact replay (planned URL, not yet uploaded):** The 66 certificate/solution files (`1,997,806,750` B raw; `777,048,568` B gzip, SHA-256 `ae3d74baad065f8496b4a7aa7d5400355792528ac43a8d5be67a43a0a1ca5bce`) exceed git repository per-file and total size limits, and are not bit-regenerable from source due to multi-threaded wall-clock budgets. `verification/replay_certificates.py` pins the planned release asset URL (`https://github.com/OleSpjeldnas/scidis-discoveries/releases/download/pesplib-certificates-v2/certificates.tar.gz`, which returns 404 until uploaded after approval) and supports offline replay via `--certificates-archive`.
3. **Unshipped internal records & checker provenance:** Compiled binaries, driver scripts, internal protocols/reports, prior-version certificates, and all 22 `summary.txt` logs are not shipped. Public readers therefore cannot verify run history, prior exposure, unshipped freeze entries, wall-time/RSS/load figures, or original target history from this packet alone. In addition, `verification/checker_v2.py` has no machine-checked formal proof (unlike the baseline's Lean 4.36.0 verifier proof) and shares author provenance with the certificate execution.
4. **Primal shortfall & missing combined-cost evaluation:** Every verified primal UB loses to listed `B` (`+3.25%` to `+22.18%`). Combining the dual certifier with incumbent primal source `B` (charging both costs) was not run.
5. **Certificate size vs. baseline:** The archived certificates (`777.05 MB` / `741.05 MiB` gzip) are ~94× larger than `pesplib-railway-bounds` v1.0.0 (`8.3 MB`).
6. **Data rights:** Raw PESPlib `.txt` archives carry no SPDX header and TimPassLib displays no explicit redistribution license (checked 2027-01-01). Raw inputs are not redistributed; `verification/fetch_pesplib.py` fetches and verifies them against `verification/raw.sha256`.

## 6. Provenance: Solver Authors vs. Certificate Results Authors

- **Solver pipeline (`src/*`, mixed authorship across three model families):**
  - **Anthropic (Claude Opus):** Cycle-cluster dual solver foundation (`src/clu.hpp`, initial `src/core.hpp` and primal/dual ancestors) and pre-launch dual patch integrated into `src/dual_v2.cpp` (`--soft-sec`, `warm_e1 = 0.01`, restoring `-ffast-math`).
  - **OpenAI (Astra):** Residual ceiling diagnosis, exact-integer hard half-difference polish ancestor (`src/hard.hpp` ancestor), shared virtual fill design, and pre-run code reviews (`saturation`/`scaled` guards, UBSan fixes).
  - **Google (Gemini Helium):** `src/dual_v2.cpp` / `src/prim_v2.cpp` integration, `src/core.hpp` and `src/hard.hpp` integration, and `verification/checker_v2.py`.
- **Certificate results & execution:** **Google (Gemini Helium)** executed the 22 `dual_v2` and `prim_v2` runs that produced the archived certificates and solutions, recorded `results/FREEZE_V2.sha256`, and authored `verification/checker_v2.py`.
