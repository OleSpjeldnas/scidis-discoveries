# Exact Size Threshold (n=8) and Forced Recurrence (n=11) for Discrete Reduce-Max Bamboo Garden Trimming

*29 December 2026.*

## Abstract

In the discrete **Reduce-Max** bamboo garden trimming problem, $n$ bamboos start at height $0$ and grow daily by fixed positive real rates $h_1, \dots, h_n$ summing to $S = \sum_{i=1}^n h_i$; after observing the maximum height on each day, one maximizer is cut to $0$. We determine the exact minimum number of bamboos needed to exceed $2S$ and resolve the fixed-instance recurrence question posed by Jasińska and Kuszmaul (`arXiv:2612.39661`, §2.1). First, for every $1 \le n \le 7$, every positive real rate vector, every legal tie-breaking sequence, and every day $t \ge 1$, every pre-cut height is strictly below $2S$ (supremum $2$ for $2 \le n \le 7$ and $1$ for $n = 1$). The universal Lean theorem `Small.at_most_seven` relies on 7 `native_decide` axioms (one per $n \in \{1,\dots,7\}$), while its soundness theorem `Small.safe` uses only standard axioms; independently, exact arbitrary-precision integer Python verification checks all 26,621 preorder nodes of the minimal Farkas certificates (and all 20,541 nodes of the extended volume-and-age certificates). Second, at $n = 8$, a tie-free garden attains `46740/23369 > 2` transiently on day 59 and extends to all $n \ge 8$ by padding, pinning the minimum violation size at $n = 8$. Third, at $n = 11$, a fixed tie-free garden repeats its post-cut state with period 967 and attains `42268/21133 > 2` on precisely the days $1602 + 967k$ ($k \ge 0$), persisting under unnormalized coordinatewise perturbations strictly below $1/4000$. This shows $n = 11$ is sufficient for forced recurrence under all tie rules; the exact minimum forced-recurrence size remains open in $[8, 11]$. Fourth, a distinct $n = 8$ garden recurs at `7280/3639` on precisely days $190 + 283k$ ($k \ge 0$) under a chosen stationary tie rule with 21 exceptions, without forcing violations across all tie rules.

## 1. Problem, Prior Work, and Contribution

A discrete bamboo garden consists of $n \ge 1$ bamboos with fixed positive real growth rates $h = (h_1, \dots, h_n)$ and total growth $S = \sum_{i=1}^n h_i$. Dividing all rates and heights by $S$ yields the unit-growth convention. At each day $d = 1, 2, \dots$ (corresponding to zero-based step $t = d - 1$), each bamboo grows by $h_i$, the maximum height is observed, and one maximizer is reset to $0$. **Reduce-Max** requires no global coordination or rate sorting—only cutting a current maximizer—and leaves ties unconstrained unless a tie-breaking rule is fixed.

Prior upper bounds for normalized discrete Reduce-Max include $9$ (Bilò et al. [1]) and $4 - \max_i h_i$ (John Kuszmaul [2]); pinwheel-based algorithms achieve better guarantees such as $12/7$ (van Ee [3]) and a deadline-driven hybrid achieves $2$ (Jasińska and Kuszmaul [4], §2.2), but guarantees for freely chosen schedules do not constrain Reduce-Max.

Two December 2026 preprints frame the exact questions resolved here:

- **Jasińska and Kuszmaul (December 2026, `arXiv:2612.39661`, Theorem 1 and §2.1, pp. 4–5) [4]** exhibit a 2,702-bamboo instance attaining normalized height $2.076$ three times before remaining strictly below $2$ thereafter (building on the February 2026 construction of Jasińska, Kuszmaul, and Lee [5], Theorem 7). On page 5, they explicitly ask whether a **single fixed instance** can force infinitely many excursions above $2$.
- **Jung (27 December 2026, v1.2.1, §8, p. 11; also v1.1.1 and v1.2.0) [6]** gives a 10-bamboo transient violation (`12800/6331`), strict safety through $n = 3$, and a largest known normalized violation of `67437/30931` $\approx 2.18024$ at $n = 5{,}903$. Propositions C–E of Jung v1.2.1 introduce rational LP dual certificates for a 97-cut word, padding to larger $n$, bounded searches, and backward branching through $n = 3$, placing the minimum violation size in $[4, 10]$ and explicitly leaving small sizes and fixed-instance recurrence open.

Other December 2026 public reports address related but distinct quantifiers: unrefereed GitHub issues #276 and #292 [7] (24 December 2026) discuss the reciprocal-charging $e$ bound, arbitrarily many violations on **varying** gardens, and a 32-stalk example with three distinct rates; ShaoweiWangGZHU (26 December 2026) [8] reports a 33-bamboo finite violation (`604650/300000`).

**Contribution and attribution.** Building on the backward-branching, Farkas/LP-dual certificate, and padding ideas present in Jung v1.2.1 [6], we supply (i) complete exclusion certificates for all $n \le 7$, (ii) a tie-free transient violation at $n = 8$, (iii) a tie-free periodic violating orbit at $n = 11$ answering Jasińska and Kuszmaul's fixed-instance recurrence question [4], and (iv) a periodic violating orbit at $n = 8$ under a chosen stationary tie rule. We claim no novelty for generic LP certificates, backward branching, padding, the $e$ upper bound, or the first counterexample to backlog $2$. None of our examples improves Jung's `67437/30931` lower bound on the unrestricted worst-case ratio.

**Provisional priority statement (29 December 2026).** As of 29 December 2026, to our knowledge, based on searches of arXiv, Zenodo/DataCite, OpenAlex, and public issue records, no prior source establishes the exact minimum violation size $n = 8$, exhibits a fixed garden forcing infinitely many violations under all tie rules, or exhibits a recurring violating orbit at $n = 8$ under a stationary tie rule. Because the relevant literature is only days old and indexing lags behind preprint releases, independent concurrent or unpublished work cannot be ruled out.

## 2. Setup, Definitions, and Notation

Let $p(t) = (p_1(t), \dots, p_n(t)) \in \mathbb{R}_{\ge 0}^n$ denote the labeled post-cut height vector after $t$ cuts, with $p(0) = 0$. On day $d = t + 1 \ge 1$:

1. Observe $x(d) = p(t) + h$.
2. Choose any index $w \in \{0, \dots, n-1\}$ (labels are $0$-indexed) satisfying $x_w(d) \ge x_j(d)$ for all $j$.
3. Set $p_w(t+1) = 0$ and $p_j(t+1) = x_j(d)$ for all $j \ne w$.

All threshold inequalities compare the **pre-cut** maximum $\max_j x_j(d)$ against $2S = 2\sum_{i=1}^n h_i$. Because every $h_i > 0$, each height $x_i(d)$ equals $h_i \cdot a_i(d)$, where the **age** $a_i(d) \in \mathbb{Z}_{\ge 1}$ is the number of days elapsed since bamboo $i$ was last cut (starting at $a(1) = (1, \dots, 1)$; after cutting $w$, $a_w(d+1) = 1$ and $a_j(d+1) = a_j(d) + 1$ for $j \ne w$). A decision on day $d$ is **tie-free** (unique winner) if $x_w(d) > x_j(d)$ for all $j \ne w$. For integer rate vectors, the **winning margin** is $\min_{j \ne w} (x_w(d) - x_j(d))$.

## 3. Main Results

<a id="c1"></a>

### C1. Universal strict safety for n <= 7

For every integer $1 \le n \le 7$, every positive real rate vector $h = (h_1, \dots, h_n)$ with sum $S = \sum_{i=1}^n h_i$, every legal discrete Reduce-Max cut sequence (under arbitrary tie breaking), and every day $t \ge 1$,
$$
x_i(t) < 2S \qquad \text{for all } i \in \{0, \dots, n-1\}.
$$
For $n = 1$, the daily maximum is exactly $S$. For $2 \le n \le 7$, the worst-case normalized supremum is $2$: taking one rate $M$ and $n-1$ unit rates, a unit bamboo is eventually cut and on the next day the fast bamboo attains $2M$, so $2M/(M + n - 1) \to 2$ as $M \to \infty$.

**Verification and axiom status.** The standalone exact-integer checker `verification/verify.py` verifies all **26,621** preorder nodes of the minimal Farkas certificates (`minimal-1.gz`–`minimal-7.gz`) and all **20,541** preorder nodes of the extended volume-and-age certificates (`proof-2.gz`–`proof-7.gz`). In `verification/lean/Small.lean`, the soundness theorem `Small.safe` uses only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) over any linearly ordered field; the universal theorem `Small.at_most_seven` additionally invokes **7 `native_decide` axioms** (one declaration `Small.okN._native.native_decide.ax_1_1` per $n \in \{1, \dots, 7\}$). Kernel-only elimination of those 7 native assumptions for $n \in \{5, 6, 7\}$ remains outstanding.

<a id="c2"></a>

### C2. Exact minimum size n = 8 for a violation

For every integer $n \ge 8$, there exists a fixed positive-rate bamboo garden whose discrete Reduce-Max trajectory exceeds $2S$ regardless of tie choices. At $n = 8$, the integer rates
$$
(11685,\, 3187,\, 2656,\, 2274,\, 1925,\, 797,\, 423,\, 422), \qquad S = 23{,}369,
$$
have a unique maximum on every day (minimum winning margin $2$ over days $1$–$59$ and $1$ through the first state collision $p(260) = p(388)$, period $128$) and exceed $2S = 46{,}738$ uniquely on day $59$ with pre-cut height vector
$$
(46740,\, 3187,\, 5312,\, 6822,\, 9625,\, 4782,\, 4230,\, 3376),
$$
giving normalized peak $46{,}740/23{,}369 > 2$. The subsequent $128$-day cycle peaks at $35{,}055$, so this violation is transient. Appending $n - 8$ positive rates summing to $1/2$ preserves all decisions through day $59$ and keeps $46{,}740 > 2(23{,}369 + 1/2)$, establishing $n \ge 8$. Combined with C1, **the exact minimum size for a violation is $n = 8$**.

<a id="c3"></a>

### C3. Fixed-instance forced recurrence at n = 11

At $n = 11$, the fixed integer-rate garden
$$
(10567,\, 2882,\, 2402,\, 2202,\, 1001,\, 725,\, 333,\, 318,\, 262,\, 232,\, 209), \qquad S = 21{,}133,
$$
has a unique maximum on every day (zero ties and minimum winning margin $1$ across days $1$–$1902$), repeats the exact post-cut state
$$
p(935) = p(1902) = (10567,\, 14410,\, 4804,\, 8808,\, 7007,\, 6525,\, 13653,\, 5406,\, 13100,\, 5568,\, 0)
$$
(pre-cut age vector $(2, 6, 3, 5, 8, 10, 42, 18, 51, 25, 1)$ on days $936$ and $1903$, period $967$), and exceeds $2S = 42{,}266$ on precisely the days $1602 + 967k$ ($k \ge 0$) with normalized peak $42{,}268/21{,}133 > 2$ and asymptotic violating frequency $1/967$. The violation persists under any perturbation of each unnormalized rate strictly smaller than $1/4000$ (hence defines an open set of normalized gardens). Thus **$n = 11$ is sufficient for forced recurrence under all tie rules; the exact minimum forced-recurrence size remains open in $[8, 11]$**.

<a id="c4"></a>

### C4. Recurrence at n = 8 under a chosen stationary tie rule

At $n = 8$, the distinct integer-rate garden
$$
(1820,\, 780,\, 520,\, 208,\, 144,\, 88,\, 61,\, 18), \qquad S = 3{,}639,
$$
paired with a deterministic stationary tie-breaking policy defined by $21$ exceptional age vectors deviating from lowest-index tie breaking (off the table, pick the lowest maximizer), traverses a $189$-cut prefix (35 tied days, no violations) to the pre-cut age vector $(4, 1, 2, 3, 5, 6, 9, 15)$ with height vector $(7280, 780, 1040, 624, 720, 528, 549, 270)$, then repeats a $283$-cut cycle (44 tied days) returning to the same state. Its pre-cut maximum exceeds $2S = 7{,}278$ on precisely the days $190 + 283k$ ($k \ge 0$) at normalized peak $7{,}280/3{,}639 > 2$. Because this policy depends on the chosen tie rule—and indeed every fixed static priority order on these eight labels fails to produce any violation (maximum $5{,}460 \le 2S$)—this example does not narrow the $[8, 11]$ forced-recurrence interval.

## 4. Method, Certificates, and Proofs

### 4.1 Backward Farkas exclusion trees (C1)

Suppose for contradiction that a legal trajectory reaches $\max_i x_i \ge 2S$ for the **first** time, and stop on that day. Index a suffix in reverse time by its chosen winners $w_0, \dots, w_{L-1}$, starting with the violating winner $w_0$. Let $p_{d,i}$ denote the pre-growth height of bamboo $i$ on reverse day $d$, and $x_{d,i} = p_{d,i} + h_i$.

Every height in the suffix is a linear form in the $2n$ unknowns $h_i$ and $p_i = p_{L-1,i}$: if $s > d$ is the least index with $w_s = i$, then $p_{d,i} = (s - d - 1)h_i$; otherwise $p_{d,i} = p_i + (L - 1 - d)h_i$. Rescaling so that every $h_i \ge 1$ (or directly tracking strict positivity of one rate row in Lean without rescaling), the following linear forms must all be nonnegative:

- Rate positivity: $h_i - 1 \ge 0$ (or $h_i > 0$ in `Small.lean`).
- Pre-growth nonnegativity: $p_{d,i} \ge 0$.
- Greedy optimality: $x_{d,w_d} - x_{d,i} \ge 0$ for $i \ne w_d$.
- First-crossing threshold: $x_{0,w_0} - 2S \ge 0$ at $d = 0$, and $2S - x_{d,w_d} \ge 0$ for $d > 0$.
- *(Extended proof `proof-*.gz` only)* Volume bound: $(n-1)S - \sum_i p_{d,i} \ge 0$ (by induction: if the maximum is at most $S$, each of the $n-1$ survivors is at most $S$; otherwise removing the maximum offsets more than one day's growth).
- *(Extended proof `proof-*.gz` only)* Age bound at $d = 0$: $p_{0,w_0} - 2h_{w_0} \ge 0$ (for $n \ge 2$, $h_{w_0} < S$, so age $1$ or $2$ cannot reach $2S$).

Each preorder certificate stream (`proof-*.gz` and `minimal-*.gz`) encodes a rooted tree of canonicalized suffixes with $w_0 = 0$:

- A **leaf** stores positive integer multipliers on the listed nonnegative rows whose weighted sum cancels every $h_i$ and $p_i$ coefficient and leaves a strictly negative constant (in `Small.lean`, a unit-weighted strictly positive rate row plus nonnegative multiples of the remaining rows cancels all coefficients, contradicting positivity).
- An **internal node** (marker `.`) first gives a refutation for the day-one start by additionally allowing $-\sum_i p_i \ge 0$, and then recursively provides subtrees for every already-named label (including repeats of the immediately preceding winner) plus one fresh label if fewer than $n$ labels have appeared. By simultaneous permutation invariance of the unknown rates and heights, this exhausts all possible predecessors without any bound on elapsed time, maximum age, rate denominators, or rationality.

| $n$ | Minimal nodes (`minimal-*.gz` / `tree-*.txt`) | Internal | Longest internal / leaf | Extended nodes (`proof-*.gz`) |
|---:|---:|---:|---:|---:|
| 1 | 2 | 1 | 1 / 2 | — |
| 2 | 5 | 2 | 2 / 3 | 1 |
| 3 | 12 | 4 | 4 / 5 | 12 |
| 4 | 54 | 14 | 8 / 9 | 54 |
| 5 | 299 | 61 | 12 / 13 | 239 |
| 6 | 2,333 | 392 | 16 / 17 | 1,793 |
| 7 | 23,916 | 3,428 | 32 / 33 | 18,442 |
| **Total** | **26,621** | **3,902** | | **20,541** |

At $n = 7$, symmetry pruning accounts for all $7^{33} = 7{,}730{,}993{,}719{,}707{,}444{,}524{,}137{,}094{,}407$ labeled suffixes of length $33$. The standalone checker `verification/verify.py` validates every node, requires exact cancellation and no trailing bytes, and uses only Python arbitrary-precision integers.

### 4.2 Tie-free witnesses, padding, and perturbation stability (C2, C3)

For the $n = 8$ witness (C2), days $55$–$59$ cut labels $0, 3, 2, 1, 0$:

| Day | Winner | Age | Height | Margin |
|---:|---:|---:|---:|---:|
| 55 | 0 | 3 | 35,055 | 7,767 |
| 56 | 3 | 13 | 29,562 | 346 |
| 57 | 2 | 12 | 31,872 | 2 |
| 58 | 1 | 11 | 35,057 | 2 |
| 59 | 0 | 4 | **46,740** | 37,115 |

On day $58$, label $1$ defeats label $0$ by $35{,}057$ to $35{,}055$, delaying label $0$ to age $4$. The post-cut state repeats at $p(260) = p(388) = (11685, 6374, 10624, 11370, 13475, 7173, 0, 9706)$ (period $128$, pre-cut ages $(2, 3, 5, 6, 8, 10, 1, 24)$ on day $389$). To extend to any $n > 8$, append $n - 8$ positive rates summing to $1/2$: through day $59$ no added bamboo exceeds $59/2$, whereas each day's original winner is at least $11{,}685$, so all decisions through day $59$ remain unique and unchanged, and $46{,}740 > 2(23{,}369 + 1/2)$.

For the $n = 11$ witness (C3), days $1598$–$1602$ cut labels $0, 3, 2, 1, 0$:

| Day | Winner | Age | Height | Margin |
|---:|---:|---:|---:|---:|
| 1598 | 0 | 3 | 31,701 | 7,479 |
| 1599 | 3 | 12 | 26,424 | 2 |
| 1600 | 2 | 12 | 28,824 | 4 |
| 1601 | 1 | 11 | 31,702 | 1 |
| 1602 | 0 | 4 | **42,268** | 31,609 |

Every day $1$–$1902$ has a unique winner with minimum margin $1$, and the only violation in that span is day $1602$ (strictly inside the repeating block starting at day $936$). By induction from $p(935) = p(1902)$, every legal tie rule must follow the identical sequence forever, giving violations at precisely days $1602 + 967k$ ($k \ge 0$) with limiting frequency $1/967$.

**Perturbation stability.** Perturb each unnormalized rate $h_i$ by $|\delta_i| < 1/4000$. By induction on days $1$–$1902$, assuming earlier decisions are unchanged, any pairwise height comparison $a_u h_u - a_v h_v$ changes by at most $(a_u + a_v)/4000 \le 3804/4000 < 1$ (since no bamboo's age exceeds $1902$). Because every unperturbed winning margin is at least $1$, no winner can change. The peak surplus $x_0(1602) - 2S$ changes by at most $(1902 + 22)/4000 < 2$, remaining strictly positive. Since the cut sequence through day $1902$ is unchanged, the age vectors on days $936$ and $1903$ remain equal, so the perturbed garden also has forced unique-winner violations on a periodic schedule (though the exact ratio varies with the perturbation).

### 4.3 Stationary-tie orbit at n = 8 (C4)

`verification/cycle.py` checks a $189$-cut prefix and $283$-cut cycle for `(1820, 780, 520, 208, 144, 88, 61, 18)` ($S = 3{,}639$). Because every rate is strictly positive, the age vector uniquely determines the labeled height vector. On the union of the prefix and cycle walks (458 distinct states; first post-cut state repeat occurs at $p(175) = p(458)$), each state has a unique chosen maximizer, extended off the walk by lowest-index tie breaking. `verification/lean/Orbit.lean` encodes this rule explicitly via the $21$ exceptions to lowest-index tie breaking and proves legality for all days and the infinite progression of peaks $7{,}280/3{,}639$ on days $190 + 283k$ ($k \ge 0$). Note that days $16$ and $29$ have the same leader set $\{0, 2\}$ with choices $2$ and $0$ respectively, so no function of the tied index set alone generates this orbit; moreover, checking all $8! = 40{,}320$ static total priority orders on this garden produces maximum height $5{,}460 \le 2S$ in every trajectory.

## 5. Limitations and Open Questions

1. **Lean native axioms for $n \le 7$.** `Small.at_most_seven` in `verification/lean/Small.lean` depends on 7 `native_decide` axioms (`Small.okN._native.native_decide.ax_1_1` for $n = 1, \dots, 7$), so it trusts Lean's native compiler/evaluator on the string parser and certificate checker in addition to the kernel. The soundness theorem `Small.safe` uses only standard axioms, and `verification/verify.py` independently validates every node in arbitrary-precision integer arithmetic, but a purely kernel-checked formal proof eliminating the 7 native assumptions for $n \in \{5, 6, 7\}$ remains open.
2. **Minimum forced-recurrence size.** This work establishes $n = 11$ as sufficient for forced recurrence under all tie rules. The exact minimum size for forced recurrence remains open in $[8, 11]$.
3. **Worst-case normalized ratio.** None of the three examples improves Jung's `67437/30931` $\approx 2.18024$ lower bound at $n = 5{,}903$ [6]. The unrestricted supremum of discrete Reduce-Max remains open between `67437/30931` and $e$ (or $4 - \max_i h_i$ [2] in peer-reviewed literature).
4. **Technological/economic scope.** These small gardens are reproducible regression tests for exact vs. rounded comparison logic (given $1$-unit winning margins), single-reset semantics, and cycle detection. No speedup, production reliability gain, cost saving, or operational improvement is claimed; alternative policies such as the deadline-driven hybrid of [4, §2.2] already guarantee backlog at most $2$.
5. **Same-author solver/checker caveat.** The certificate generator (`generate.py`) and primary verifier (`verify.py`) share the package's verification directory and were produced in the same codebase.

## 6. Provenance, Verification Summary, and References

- **Standalone exact-integer Python verification** (standard library only): `verification/verify.py` (26,621 minimal + 20,541 extended certificate nodes), `verification/forced.py` ($n = 8$ and $n = 11$ tie-free witnesses), `verification/cycle.py` ($n = 8$ stationary-tie orbit), plus `verification/generate.py`, `verification/prepare.py`, and `verification/makeOrbit.py` for certificate and Lean-source regeneration.
- **Clean Lean 4.37.1 proofs** (`verification/lean/`): `Eight.lean` (`Eight.violation`: no axioms; `Eight.unique`: standard axioms), `Forced.lean` (`Forced.verified`: no axioms; `Forced.unique`, `Forced.infinitely_many_peaks`: standard axioms), `Orbit.lean` (`Orbit.greedy`, `Orbit.infinitely_many_peaks`: standard axioms), and `Small.lean` (`Small.safe`: standard axioms; `Small.at_most_seven`: standard axioms plus 7 `native_decide` axioms). Exploratory Lean files containing failing probes are excluded.

### References

[1] Davide Bilò, Luciano Gualà, Stefano Leucci, Guido Proietti, and Giacomo Scornavacca. *Cutting Bamboo Down to Size*. arXiv:2005.00168 (2020). https://arxiv.org/abs/2005.00168

[2] John Kuszmaul. *Bamboo Trimming Revisited: Simple Algorithms Can Do Well Too*. arXiv:2201.07350 (2022), Theorem 2.1. https://arxiv.org/abs/2201.07350

[3] Martijn van Ee. *A 12/7-approximation algorithm for the discrete Bamboo Garden Trimming problem*. arXiv:2004.11731 (2020), Corollary 1. https://arxiv.org/abs/2004.11731

[4] Kalina Jasińska and John Kuszmaul. *Greedy is not Optimal for Bamboo Garden Trimming*. arXiv:2612.39661 (December 2026), Theorem 1 and §§2.1–2.2. https://arxiv.org/pdf/2612.39661

[5] Kalina Jasińska, John Kuszmaul, and Gyudong Lee. *Strengths and Limitations of Greedy in Cup Games*. arXiv:2602.18610v1 (February 2026), §4, Theorem 7. https://arxiv.org/pdf/2602.18610v1

[6] Jung. *Backlog Lower Bounds for Greedy Bamboo Garden Trimming*, v1.2.1 (27 December 2026), Propositions C–E and §8, p. 11. https://zenodo.org/records/25675697/files/Jung_2026_greedy-bamboo-trimming-bounds.pdf (earlier versions: v1.1.1 https://doi.org/10.5281/zenodo.25650808, v1.2.0 https://doi.org/10.5281/zenodo.25669444).

[7] Public issue reports #276 and #292, `the-omega-institute/trureturing-research` (24 December 2026, unrefereed). https://github.com/the-omega-institute/trureturing-research/issues/276 and https://github.com/the-omega-institute/trureturing-research/issues/292

[8] ShaoweiWangGZHU. *A Thirty-Three-Bamboo Counterexample Refuting Backlog Two for the Reduce-Max Trimming Algorithm* (26 December 2026). https://doi.org/10.5281/zenodo.25653866
