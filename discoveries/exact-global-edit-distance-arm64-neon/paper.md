# Exact Global Edit Distance on Apple Silicon ARM64 (NEON)

**Status:** Active, internally reviewed · **Date:** 2026-12-29 · **Scope:** Single-threaded score-only global Levenshtein distance on uppercase `A/C/G/T` (lengths 0–55,000 per side).

## Abstract

We present and evaluate a compact, header-only C++20 implementation (`src/exact.hpp`) for exact unit-cost global edit distance (score only; no traceback or affine gap costs) targeting Apple Silicon ARM64 NEON. The solver combines common-end trimming, a bounded bidirectional wavefront with early abandonment, a collinear 12-mer constructive upper bound, and a 12-lane NEON Myers bit-vector dynamic program pruned by a backward table of locally absent 6-mers over 768-row blocks and 128-diagonal buckets with $W$-Lipschitz smoothing and a right-boundary reach test.

On one preselected 640-record real genomic benchmark (240 hg38 vs. hs1/panTro6/rheMac10 assembly windows and 400 `pa-bench` ONT records; 639 distinct ordered pairs) timed on a single Apple M3 Pro thread, the clean-rebuild solver completes the full scoring process in **200.438 ms** median versus **395.833 ms** for the fastest of 11 fixed external configurations across Edlib 1.2.7, WFA2 2.3.6/BiWFA, and A\*PA2 (trimmed A\*PA2 simple-incremental), a **1.975×** throughput ratio (original supplied raw data: **1.977×**; in-memory API: **2.391×**; per-pair hindsight over 11 fixed arms: **1.589×**). Against a stronger post-selection BiWFA/A\*PA2 hybrid dispatcher constructed by the independent reviewer using only the two input strings and common-end trimming, the process ratio narrows to **1.247–1.272×** (**1.272×** compact executable, **1.247×** larger executable; in-memory API: **1.380×**), and to **1.176–1.185×** when borrowing the candidate's own upper bound. A local ablation attributes **1.066×** over gap-only pruning (6.18% elapsed-time reduction) to the backward suffix guide itself.

The solver does **not** dominate uniformly: it loses on 10 kb chimpanzee (`panTro6`) pairs (**0.846×** vs. raw BiWFA), short (<2 kb) highly divergent ($\ge 15\%$) pairs (**0.914×** vs. trimmed BiWFA), and a controlled synthetic counterexample of 50 kb pairs with 200 edits clustered at the ends where early wavefront abandonment triggers the bit-vector fallback and trimmed BiWFA is **2.786×** faster end to end (ratio **0.359×**). Eight original run stdout/stderr receipts listed in `FINAL.sha256` are missing from the source archive, macOS AddressSanitizer did not start (no ASan pass is claimed), and no realized economic savings or whole-pipeline speedups are demonstrated. As of **2026-12-29**, to our knowledge this specific combination of components has not been published elsewhere; no "first" claim, asymptotic advance, or formal proof is made.

---

## 1. Problem Formulation and Scope

Given two uppercase DNA strings $A$ (length $n$) and $B$ (length $m$) over $\{A, C, G, T\}$ with $0 \le n, m \le 55{,}000$, compute the exact global unit-cost Levenshtein edit distance $d(A, B)$ where a match costs $0$ and each insertion, deletion, or substitution costs $1$.

Explicit scope boundaries:
- **Score only:** no path/CIGAR traceback, affine gap penalties, local/semi-global modes, or ambiguous bases (`N` or lowercase).
- **Input validation:** the low-level headers assume validated uppercase `A/C/G/T` within length bounds; the two-bit encoding `(c >> 1) & 3` aliases non-DNA characters, so callers must validate inputs externally.
- **Single-threaded, one hardware target:** timed on one Apple M3 Pro thread (ARM64 NEON, macOS 26.6.2, Apple clang 17.0.0) with macOS user-initiated QoS, no core pinning, and potentially warm filesystem caches.
- **Already-paired input:** end-to-end process timing covers launch, parsing/validation of the 12,596,412-byte TSV, all solver preparation, scoring, output to a pipe, and exit. Source acquisition, pairing, compilation, and reference checking are outside the timer.

## 2. Algorithm and Pruning Design

The solver lives in seven small C++20 headers under `src/`: `strip.hpp`, `bi.hpp`, `bits.hpp`, `hint.hpp`, `upper.hpp`, `exact.hpp`, and the independent verification oracle `oracle.hpp`.

1. **Common-end trimming (`strip.hpp`):** strips equal prefixes and suffixes using 8-byte XOR plus count-trailing-zeros loops. Empty remainders return $|A| + |B|$.
2. **Bounded bidirectional wavefront (`bi.hpp`):** attempts exact meeting search up to budget $L = \min(\max(n, m), 135 + \lfloor \max(n, m) / 29 \rfloor)$ when $|\Delta| \le L$ ($\Delta = m - n$). Four neighboring diagonals advance simultaneously via NEON `vmaxq_s32`/`vaddq_s32`, with distinct non-alphabet pad bytes (`0` vs. `1`) stopping equal runs and an amended reverse buffer allocation spanning `max(n, m)` plus padding so the origin `B + n` stays in bounds even for $n > m$. An optional progress check at radii $s = 48$ and $s = 192$ (for $n > 2{,}200$) may abandon the wavefront early and transfer control to the exact fallback.
3. **Constructive collinear 12-mer upper bound (`upper.hpp`):** hashes source 12-mers at stride 9, retains unique byte-verified hits in a longest strictly increasing subsequence, prefers nearby collinear pairs, bridges gaps via exact small wavefront ($s \le 48$), simple substitution-plus-length-change script, or sloped 4-lane bit-vector rectangles, and caps the total at $\max(n, m)$. Every anchor is optional: the final DP can improve upon the script, so $d \le K \le \max(n, m)$ holds even for adversarial repeats.
4. **Backward missing-6-mer suffix lower bound (`hint.hpp`):** partitions the necessary static band $[lo, hi]$ into buckets of width $W = 128$ across row blocks of height $H = 768$. For each block and starting bucket, it forms the union of target 6-mer bitsets (4,096 possible words) covering the expanded window of width $W + H + \lfloor H / 6 \rfloor$ rounded up to a multiple of $W$, and counts absent disjoint source 6-mers using NEON `vbicq_u64`/`vcntq_u8`/`vaddlvq_u8`. Adjacent transitions pay the missing-word count $c$; distant transitions pay $(|q - p| - 1) W$ via prefix/suffix minima. Downward smoothing maintains $W$-Lipschitz continuity across buckets while preserving admissibility.
5. **12-lane NEON Myers bit-vector DP (`bits.hpp`):** evaluates the exact unit-cost recurrence within budget $K$ using 64-row lanes paired into `uint64x2_t` registers with staggered column ticks. At each 768-row block boundary, active left and right endpoints are pruned against `guide.suffix(...)`, and the next block's right limit uses `guide.reach(...)` derived from the unit horizontal-step lower bound $g_R + (y - x)$. On a partial final block, the left scan uses the padded score minus dummy rows (a valid lower bound because deleting dummy rows is feasible) while the right scan checks the true endpoint first.

These notes summarize the design argument; they are **not** a machine-checked formal proof of the C++20 implementation.

## 3. Claims

<a id="c1"></a>
### Claim C1 — Exactness and Admissibility on Valid Domain (Bundled Suite)

For uppercase `A/C/G/T` string pairs of length 0 to 55,000 per side under unit-cost global edit distance (score only, no traceback or affine gap costs), `src/exact.hpp` matches an independent unbanded Wagner–Fischer oracle (`src/oracle.hpp`), satisfies constructive upper-bound feasibility ($d \le K \le \max(n, m)$), and satisfies backward 6-mer suffix-bound admissibility across the bundled deterministic C++20 test suite (`4,704` cases, `130,330` threshold tests, `821,366` admissibility points, and `40` extreme-length boundary pairs). No formal proof or AddressSanitizer pass is claimed; callers must validate alphabet and length because the two-bit encoding aliases non-`A/C/G/T` symbols.

*Note on prior full-benchmark exactness:* During the original 640-record evaluation and independent clean rebuild, the unbanded Wagner–Fischer oracle evaluated 235,285,479,167 interior cells and matched all candidate and comparator outputs with SHA-256 `7a66f139f86ebaac0614e1c51840e7dc0bf5dbfc5b655036e82c257d8cbe3ce1`. An independent seeded differential harness (`7,603` cases including `6,144` generated cases and `1,332,911` boundary-point suffix bounds) also found zero discrepancies. Neither the raw genomic dataset nor the ASan-stalled attempt is bundled here; `verification/run_exact_check.py` executes the fast deterministic C++20 suite directly from source.

<a id="m1"></a>
### Claim M1 — Single-Threaded Throughput vs. Fixed Menu and Tuned Hybrid Dispatcher

On one preselected 640-record real genomic benchmark (240 hg38 vs. hs1/panTro6/rheMac10 assembly windows and 400 `pa-bench` ONT records; 639 distinct ordered pairs; single Apple M3 Pro thread, macOS user-initiated QoS, score-only end-to-end process timing), the clean-rebuild candidate takes **200.438 ms** median versus **395.833 ms** for the fastest of 11 fixed external configurations (trimmed A\*PA2 simple-incremental), a **1.975×** ratio (original supplied raw timings: **1.977×**; in-memory API ratio: **2.391×**; per-pair hindsight over 11 fixed arms: **1.589×**).

Against a stronger post-selection BiWFA/A\*PA2 hybrid dispatcher built by the independent reviewer using only the two input strings and common-end trimming (15 shuffled crossover rounds per executable), the process ratio narrows to **1.247–1.272×** (**1.272×** compact executable, **1.247×** larger executable; in-memory API: **1.380×**) and to **1.176–1.185×** when borrowing the candidate's own upper bound. A local ablation isolates the backward suffix guide's contribution at **1.066×** throughput over gap-only pruning (6.18% elapsed-time reduction; static band to guided: **1.229×**). Eight original run stdout/stderr build receipts listed in `FINAL.sha256` are missing from the source archive, and no realized economic savings, adoption, or whole-pipeline speedup are demonstrated.

<a id="n1"></a>
### Claim N1 — Losing Regimes and Clustered-Edit Counterexample

The candidate does not dominate uniformly across workloads. In the 640-record API evaluation, it loses on 10 kb chimpanzee (`panTro6`) pairs (**0.846×** vs. raw BiWFA) and on short (<2 kb), highly divergent ($\ge 15\%$) pairs (**0.914×** vs. trimmed BiWFA). On a controlled synthetic counterexample of 72 50 kb pairs with 200 edits clustered at the ends (zero trimmable flanks, exact distance 200), early wavefront abandonment triggers the guided DP fallback and trimmed BiWFA is **2.786×** faster end to end (ratio **0.359×**; 10 kb clustered: **0.456×**). Simply disabling early abandonment hurts the 640-record benchmark by **+18.15%** (199.988 ms to 236.287 ms).

---

## 4. Empirical Results Summary

All ratios below are comparator time divided by candidate time (values $> 1$ favor the candidate). Process numbers use medians of whole-file fresh processes; API numbers sum per-record median call times.

### 4.1 Fixed External Menu (640-Record Clean Rebuild)

| Arm (score-only, single thread, native `-O3`) | Process median (ms) | Peak RSS (bytes) | Ratio vs. candidate |
|---|---:|---:|---:|
| **Candidate (`src/exact.hpp`)** | **200.438** | 20,529,152 | 1.000× |
| Candidate, gap-only pruning (`noseed`) | 213.640 | 20,152,320 | 1.066× |
| Candidate, static band (`fixed`) | 246.370 | 20,135,936 | 1.229× |
| Trimmed A\*PA2 simple-incremental (best fixed) | 395.833 | 23,068,672 | **1.975×** |
| Trimmed A\*PA2 full | 461.285 | 25,149,440 | 2.301× |
| Trimmed BiWFA (WFA2 2.3.6 ultralow) | 687.197 | 18,956,288 | 3.428× |
| Trimmed Edlib 1.2.7 (NW, automatic $k=-1$) | 790.646 | 19,431,424 | 3.945× |
| Trimmed one-way WFA2 2.3.6 (high) | 1,039.792 | 18,530,304 | 5.188× |
| Untrimmed A\*PA2 simple | 4,068.563 | 20,234,240 | 20.298× |

In the original supplied process table (`artifacts/heldout_process.tsv`), candidate median was 200.591 ms vs. 396.634 ms for trimmed A\*PA2 simple-incremental (**1.977×**). Across the 640 records, trimming solved 29, the wavefront solved 482 (17.174 ms API in rebuild), and the bit-vector DP handled 129 (124.743 ms API in rebuild).

### 4.2 Stronger Post-Selection Controls (15 Shuffled Crossover Rounds)

The independent reviewer built a string-only dispatcher (`22,384,155,0,130,75`) using common-end trimming, score-only BiWFA for length $\le 1{,}500$ or sampled 16-mer hash overlap $\ge 75\%$, and A\*PA2 simple-incremental (width 384, growth 1.30, initial increment $\max(1, \lfloor 0.155 \cdot \max(n, m) \rfloor - |m - n|)$) otherwise. Because its thresholds were selected on the same 640 records, these are **post-selection** comparisons controlling timing noise but not selection bias.

| Crossover Executable (15 rounds) | Candidate (ms) | Comparator (ms) | Ratio vs. candidate |
|---|---:|---:|---:|
| Compact executable, tuned BiWFA/A\*PA2 dispatcher | 200.404 | 254.821 | **1.272×** |
| Larger executable, tuned BiWFA/A\*PA2 dispatcher | 200.469 | 250.039 | **1.247×** |
| Compact executable, hybrid using candidate `upper::chain` | 200.404 | 237.402 | 1.185× |
| Larger executable, hybrid using candidate `upper::chain` | 200.469 | 235.764 | 1.176× |
| Original rebuilt executable, trimmed A\*PA2 inc | 200.200 | 392.311 | 1.960× |

### 4.3 Losing Regimes and Synthetic Counterexample

| Regime / Condition | Pairs | Candidate (ms) | Comparator | Ratio (`comp / cand`) |
|---|---:|---:|---|---:|
| Chimpanzee (`panTro6`), 10 kb (API) | 32 | 1.783 | Raw BiWFA (1.508 ms) | **0.846×** |
| Short ($<2$ kb), divergence $\ge 15\%$ (API) | 18 | 0.318 | Trimmed BiWFA (0.291 ms) | **0.914×** |
| Synthetic 10 kb, 200 spread edits (process) | 192 | 24.086 | Trimmed BiWFA (25.324 ms) | 1.051× |
| Synthetic 10 kb, 200 end-clustered edits (process) | 192 | 54.951 | Trimmed BiWFA (25.042 ms) | **0.456×** |
| Synthetic 50 kb, 200 spread edits (process) | 72 | 35.756 | Trimmed BiWFA (36.803 ms) | 1.029× |
| Synthetic 50 kb, 200 end-clustered edits (process) | 72 | 102.379 | Trimmed BiWFA (36.753 ms) | **0.359×** (BiWFA **2.786×** faster) |

In the 50 kb clustered condition, all 72 pairs abandon the wavefront at radius 48 and fall back to the guided DP. Switching off early abandonment reduces clustered 50 kb process time from 101.926 ms to 35.155 ms, but hurts the 640-record benchmark from 199.988 ms to 236.287 ms (**+18.15%**).

## 5. Prior Work, Provisional Priority, and Limitations

### Prior Work & Provisional Priority

Each broad ingredient has substantial prior art:
- **Edlib** (Šošić & Šikić, 2017): Myers bit-vectors with Ukkonen-style banding.
- **BiWFA** (Marco-Sola et al., 2023): bidirectional wavefront alignment for exact distance.
- **BWA §2.5** (Li & Durbin, 2009): lower-bound array pruning a backward search.
- **A\*PA** (Groot Koerkamp & Ivanov, 2024): missing-seed, chaining, and gap-aware lower bounds with match pruning.
- **A\*PA2** (Groot Koerkamp, WABI 2024): large bit-parallel SIMD blocks, band search, reuse, gap-chaining heuristics, and pre-pruning (closest conceptual comparison).
- **QuickEd** (Doblas et al., 2025): coupling a fast bound with exact bounded alignment.
- **Block Aligner** (Liu & Steinegger, 2023): adaptive SIMD blocks, though approximate.

**Provisional priority statement (2026-12-29):** As of 2026-12-29, to our knowledge based on reviewing the prior work above, the specific combination of a backward table of locally absent 6-mers over 768-row blocks and 128-diagonal buckets, $W$-Lipschitz downward smoothing, and a right-boundary reach test inside a 12-lane ARM64 NEON Myers bit-vector kernel has not been published elsewhere. We make **no "first" claim**, no new worst-case complexity bound (runtime remains quadratic for wide budgets), and no biological discovery claim.

### Limitations, Provenance Gaps, and Economic Accounting

- **Missing build receipts:** Eight original run `stdout.log`/`stderr.log` files listed in `FINAL.sha256` were absent from the reviewed source archive, so original execution chronology and prior non-access could not be independently re-verified from those logs.
- **Sanitizer gap:** AddressSanitizer stalled during macOS libc interceptor startup in both the original evaluation and the independent review; a hardened libc++ + UBSan/bounds/object-size/pointer-overflow run passed, but **no ASan pass** is claimed.
- **Dataset overlap & single benchmark:** The 4,880,000 reported hg38 source bases cover 2,857,081 distinct reference positions (58.55%). One ONT-1k pair is duplicated (`639` distinct ordered pairs across `640` records). No second hardware device or independently sampled genomic test set was evaluated.
- **Projection vs. realized value:** Linearly extrapolating the single-batch time difference gives ~305.3 serial seconds saved per million pairs versus the fixed winner, or ~77.5–85.0 seconds per million versus the tuned dispatcher (reversed on the clustered-edit counterexample). These are **projections only**; there is no measured downstream adoption, energy reduction, revenue, or realized economic value.
