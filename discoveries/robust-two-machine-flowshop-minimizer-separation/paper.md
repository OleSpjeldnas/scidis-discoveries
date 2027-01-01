# Minimizer Separation, Ratio Bounds, and the Exact 3/2 Worst-Case Ratio of Dual-Threshold Johnson for Unit-Budget Two-Machine Flow Shops

**Discovery date:** 2026-12-29 · **Revised:** 2027-01-01 · **Status:** Analytical proofs with exact witness verification, piecewise exact continuous certificate, and exhaustive minimum-weight census

## 1. Introduction and External Position

Consider a two-machine permutation flow shop with jobs $1, \dots, n$, **positive integer** base processing times $(a_j, b_j) \in \mathbb{Z}_{\ge 1}^2$, nonnegative integer delays $(x_j, y_j) \in \mathbb{Z}_{\ge 0}^2$, and independent unit uncertainty budgets ($\Gamma_1 = \Gamma_2 = 1$). A scenario chooses at most one job on machine 1 to delay by $x_j$ and independently at most one job on machine 2 to delay by $y_j$ (allowing the same job or no delay on either machine). For a permutation $\pi$, let $R(\pi)$ be the maximum makespan over all scenarios, $R^* = \min_\pi R(\pi)$, and $W = \arg\min_\pi R(\pi)$.

For any threshold pair $t = (u, v) \in \mathbb{R}_{\ge 0}^2$, define transformed nominal processing times $a'_j = a_j + (x_j - u)_+$ and $b'_j = b_j + (y_j - v)_+$ (where $(s)_+ = \max(s, 0)$). Let $F_t(\pi)$ be the resulting makespan, $M_t = \min_\pi F_t(\pi)$, $N(t) = \arg\min_\pi F_t(\pi)$, and $H_t = \min_{\pi \in W} F_t(\pi)$. Define the discrete threshold grid $Q' = (\{0\} \cup \{x_j\}) \times (\{0\} \cup \{y_j\})$.

### Comparison with arXiv:2602.22110 (v1 through v5)

The closest prior work is Goldberg, Hermelin, Poss, and Shabtay, *Robust Permutation Flow Shop Under Budgeted Uncertainty* ([arXiv:2602.22110](https://arxiv.org/abs/2602.22110)):
- **v1** (25 February 2026; §1.4, p. 4, Theorem 1 and eq. (3), p. 8) applied Bertsimas–Sim-style duality to reduce the robust problem to nominal instances over $Q'$. (v2 was posted 5 March 2026; **v3** and **v4** were withdrawn on 24 May 2026 and 17 December 2026, respectively.)
- **v5** (28 December 2026; PDF title page lists Goldberg, Hermelin, Poss, and Shabtay, while the arXiv abstract metadata omits Poss) replaces the withdrawn reduction with: (i) NP-hardness for two machines under general budgets (Corollary 6, from Partition with $\Gamma_1 = \Gamma_2 = n'$), (ii) a proof that every permutation is an $m$-approximation for $m$ machines (Theorem 8, hence a $2$-approximation for $m = 2$), (iii) a PTAS for two machines (Theorem 9 / Corollary 10), (iv) exact worst-case ratio $2$ for three Johnson heuristics `J-nom`, `J-box`, and `J-top` (Lemma 18), and (v) the **dual-threshold Johnson (DTJ)** heuristic (Section 4.3, p. 23), which computes a Johnson permutation $\sigma_\theta$ for $(p_{1j} + (\hat{p}_{1j} - \theta_1)_+, p_{2j} + (\hat{p}_{2j} - \theta_2)_+)$ at every $\theta \in \Theta_1 \times \Theta_2 = Q'$ and returns the one minimizing the robust makespan.
- **v5 Remark 19** exhibits a 7-job instance with $\Gamma = (4, 2)$ where $\mathrm{OPT} = 181$ and DTJ returns makespan $241$ (ratio $241/181 \approx 1.3315$). That $241$ depends on Johnson tie-breaking (it is reproduced by index tie-breaking, whereas favorable Johnson ties give $218/181 \approx 1.2044$), so $1.3315$ is not directly comparable to tie-free worst-case lower bounds. In v5 Section 6 (p. 25), the authors state: *"no tight example is known for the factor-2 guarantee of dual-threshold Johnson. It remains open whether its approximation-factor guarantee can be shown to be strictly smaller than 2."*

v5 allows nonnegative integer base times $p_{ij} \in \mathbb{N} = \{0, 1, 2, \dots\}$, nonnegative integer delays $\hat{p}_{ij} \in \mathbb{N}$, and general budgets $\Gamma \in \mathbb{N}^2$. Our core model ($a_j, b_j \in \mathbb{Z}_{\ge 1}$, $x_j, y_j \in \mathbb{Z}_{\ge 0}$, $\Gamma = (1, 1)$) sits strictly inside v5's model.

We establish three complementary sets of results:
1. **Minimizer separation and sharp boundaries (`C1`, `C2`, `T1`):** Full-tie separation of $W$ from $N(t)$ persists at unit budgets $\Gamma = (1, 1)$, with sharp job-count boundary $n = 3$, sharp positive-integer-base weight $17$ on $Q'$ (whereas all 12 weight-17 witnesses overlap at a real threshold pair), real-threshold separation over all $(u, v) \in \mathbb{R}_{\ge 0}^2$ via `continuous.txt` (weight $31$, exact minimum gap $1/2$) and with strictly positive pairwise-distinct delays per machine via `distinct.txt`, and complementary integer-base binary-delay / spread-$\le 1$ overlap theorems.
2. **Worst-case nominal-minimizer cost bounds (`T2`):** Under favorable ties after choosing the best threshold, the supremum of the robust makespan ratio lies in $[4/3, 3/2]$ on $Q'$ and $[5/4, 3/2]$ on $\mathbb{R}_{\ge 0}^2$ (lower bounds persisting with strictly positive pairwise-distinct delays per machine). Under adverse ties over *all* nominal minimizers (including non-Johnson orders), the supremum is exactly $2$ on both domains (upper bound credited to v5 Theorem 8).
3. **Exact tight $3/2$ worst-case ratio of v5's dual-threshold Johnson at $\Gamma = (1, 1)$ (`T3`):** Motivated by a 6-job structural lead flagged during independent internal review (`review-lead-6job.txt`: $\mathrm{OPT} = 1480$, best-tie $\mathrm{DTJ} = 2130$, ratio $2130/1480 \approx 1.4392$), we completely resolve the worst-case approximation ratio of DTJ for independent unit budgets $\Gamma = (1, 1)$:
   - **Upper bound ($3/2$):** For every instance with nonnegative real processing times and delays $(a_j, b_j, x_j, y_j) \in \mathbb{R}_{\ge 0}^4$, $\Gamma = (1, 1)$, and **every** tie-breaking rule in Johnson's algorithm (including arbitrary $J_1/J_2$ assignment of jobs with $\alpha^\theta_j = \beta^\theta_j$), $C_{\max}^{(1,1)}(\sigma_{\mathrm{DTJ}}) \le \frac{3}{2}\,\mathrm{OPT}$ (already achieved at a single threshold pair in $Q'$).
   - **Matching lower bound ($3/2$, tie-free):** The explicit $(k+2)$-job family $F_{k,m}$ ($k \ge 2$, $m \ge (k+1)^2$, positive integer base times, nonnegative integer delays, even $x_j \equiv 0$) yields a **unique, strictly tie-free** Johnson permutation at every threshold pair in $\Theta_1 \times \Theta_2 = Q'$ and achieves $C_{\max}^{(1,1)}(\sigma_{\mathrm{DTJ}})/\mathrm{OPT} \to (3k+1)/(2k+1) \to 3/2$ as $m, k \to \infty$ (with $F_{4,10000}$ giving $130016/90026 \approx 1.4442$ and $F_{100,20000}$ giving $6025152/4025354 \approx 1.4968$). A scaled variant $F^{\mathrm{dist}}_{k,m}$ achieves the same tie-free limit $3/2$ with strictly positive, pairwise-distinct delays on both machines.
   - This completely resolves v5 Section 6's question **for unit budgets $\Gamma = (1, 1)$** (exact tight ratio $3/2$) and raises the best known general-budget DTJ lower bound to $3/2$ (leaving general $\Gamma$ open inside $[3/2, 2]$).

### Literature Check and Priority

To our knowledge (external search checked 2027-01-01 via the arXiv submission history and API for `flow shop` / `flowshop` with `budgeted uncertainty`, `Johnson`, and `dual-threshold`, plus web search covering Juvin, Houssin, and Lopez 2023/2025, Levorato et al. 2022/2024, and Ying 2015), no published source after arXiv:2602.22110v5 (28 Dec 2026) establishes these full-tie separations at $\Gamma = (1, 1)$, the positive-integer-base weight-17 census, real-threshold separations, the spread-$\le 1$ overlap theorem, the best-tie cost bounds, or the exact tight $3/2$ ratio for DTJ at unit budgets. This is a dated provisional priority statement, not a claim of being first.

## 2. Scope, Model Boundaries, and Limitations

- **Version history disclosed:** arXiv:2602.22110v3 (24 May 2026) and v4 (17 Dec 2026) were withdrawn prior to our 29 Dec 2026 discovery, and v5 (28 Dec 2026) also predates it. We make no claim to have discovered those withdrawals, and we credit the general factor-2 upper bound (for arbitrary budgets $\Gamma$) to v5 Theorem 8.
- **Unit budgets vs. general budgets in `T3`:** Our exact tight $3/2$ characterization of DTJ holds specifically for independent **unit budgets** $\Gamma = (1, 1)$ (where it works over all nonnegative reals and every Johnson tie-breaking rule). For **general budgets** $\Gamma \in \mathbb{N}^2$, our proof of the $3/2$ upper bound does not directly apply because a single threshold $u$ only zeroes excess delays of all jobs in $L$ when $\Gamma_1 = 1$. Thus for general budgets, DTJ's worst-case ratio is only known to lie in $[3/2, 2]$ and remains open.
- **Weight 17 applies only to $Q'$ with positive integer base times:** All 12 weight-17 separations on $Q'$ overlap at real pair $(1, 0)$ or $(0, 1)$ (`instance.txt` overlaps at $(1, 0)$). Real-threshold separation is established at weight $31$ (`continuous.txt`); the minimum weight for real-threshold separation with positive integer base times is unknown (strictly above $17$, at most $31$). When zero base times are allowed (as in v5's $\mathbb{N}$), `zero-base-w11.txt` separates on $Q'$ at weight $11$.
- **Integer base times are required for binary / spread-$\le 1$ overlap:** Halving `simple.txt` gives half-integer base times with binary delays that separate on all of $Q'$ (exact gap $1/2$).
- **One-machine binary caveat:** Overlap when only one machine has binary delays requires identically zero delays on the *other* machine; `one-binary-unrestricted.txt` (`(5,3,0,4),(4,4,1,0),(4,2,0,4)`) has binary $x_j \in \{0, 1\}$ and unrestricted $y_j$, and separates on all of $Q'$.
- **Open ratio gaps in `T2`:** Exact favorable-tie suprema over *all* nominal minimizers (not restricted to Johnson orders) remain open inside $[4/3, 3/2]$ on $Q'$ and $[5/4, 3/2]$ on $\mathbb{R}_{\ge 0}^2$.
- **Credit for the 6-job lead:** The structure of $F_{k,m}$ was independently derived by analyzing and generalizing a 6-job numerical lead flagged during independent internal review of an earlier revision (`review-lead-6job.txt`: $\mathrm{OPT} = 1480$, best-tie $\mathrm{DTJ} = 2130$, ratio $2130/1480 \approx 1.4392$).
- **Residual verification uncertainty:** We did not audit v5's NP-hardness or PTAS proofs, nor re-read full PDFs of Levorato et al. (2022, 2024), Juvin et al. (2025), or Ying (2015). There is no Lean formalization and no empirical workload claim.
- **Authorship:** Core results (`C1`, `C2`, `T1`, `T2`, and the `grid` $4/3$ family) discovered 2026-12-29 (`2026-12-30T03:06–03:31Z`) during an autonomous Scienceworks research run; revised to engage arXiv:2602.22110v5 and expanded with the tight $3/2$ DTJ theorem (`T3`) and upgraded verification on 2027-01-01.

## 3. Main Claims

<a id="c1"></a>
### C1 (Exact witnesses, piecewise real certificate, tight DTJ checks, and controls)

Independent pure-Python verification (`verification/verify.py`, cross-checking **every** Johnson permutation and retaining all nominal ties) confirms:
- `instance.txt` (`(1,2,2,0),(1,3,3,0),(2,1,0,2)`, positive integer base times, weight 17): $R^* = 10$, $W = \{312\}$, positive gaps $(1, 2, 1, 1, 1, 1)$ across all 6 pairs in $Q'$, and overlap at real pair $(1, 0)$ (makespan $10$).
- `simple.txt` (`(1,2,2,0),(2,3,0,0),(2,3,2,0)`): minimum possible 2-pair grid, $R^* = 10$, $W = \{213\}$, gaps $(1, 1)$.
- Eight additional positive-integer-base separation witnesses (`one-sided.txt`, `positive.txt`, `continuous.txt`, `distinct.txt`, `grid.txt`, `grid-distinct.txt`, `ratio.txt`, `ratio-distinct.txt`) separate across every pair in $Q'$; four controls (`toy4.txt`, `binary.txt`, `shifted.txt`, `ties.txt`) overlap.
- Three model-boundary witnesses verify the caveats: `one-binary-unrestricted.txt` (binary $x$, unrestricted $y$, separates on $Q'$ with gaps $(1,2,1,2)$), `zero-base-w11.txt` (zero base times allowed, weight $11$, separates on $Q'$ with gaps $(1,2,1,1,1,1)$), and `simple.txt` halved (half-integer base times, binary delays, separates on $Q'$ with exact gaps $(1/2, 1/2)$).
- All 12 weight-17 positive-integer-base $Q'$-separations overlap at $(1, 0)$ or $(0, 1)$.
- Genuine **piecewise-affine exact path-line verification** (7 certified subintervals on $[0, 5]$ plus the constant tail $u \ge 5$) proves `continuous.txt` (weight 31, $y \equiv 0$) maintains exact minimum gap $1/2$ across **all** $(u, v) \in \mathbb{R}_{\ge 0}^2$.
- Family checks confirm exact robust/best/adverse costs (and zero-tie DTJ uniqueness on `grid` and `grid-distinct`) for all $m \in \{3, \dots, 30, 10000\}$.
- Exact checks for the tight DTJ family $F_{k,m}$ and its distinct-delay variant $F^{\mathrm{dist}}_{k,m}$ confirm strict tie-freeness (no $\alpha_j = \beta_j$ boundary ties, distinct keys in $J_1$ and $J_2$) and exact formulas for all $k \in \{2, \dots, 30\}$ at $m = (k+1)^2$ (brute-force $\mathrm{OPT}$ verified for $k \le 4$), witness `dtj-tight-k4.txt` ($F_{4,10000}$: exact $\mathrm{OPT} = 90026$, $\mathrm{DTJ} = 130016$), witness `dtj-tight-distinct-k4.txt` ($F^{\mathrm{dist}}_{4,1000}$: exact $\mathrm{OPT} = 162470$, $\mathrm{DTJ} = 234299$), high-$k$ instances $F_{50,10000}$ ($1511327/1011429$), $F_{100,20000}$ ($6025152/4025354$), and $F^{\mathrm{dist}}_{20,4000}$ ($12211643/8213702$), the prior 6-job review lead (`review-lead-6job.txt`: $\mathrm{OPT} = 1480$, best-tie $\mathrm{DTJ} = 2130$), and a deterministic 5,000-trial stress test of the $3/2$ DTJ upper bound (0 violations).
- On v5 Remark 19 ($n = 7$, $\Gamma = (4, 2)$), $\mathrm{OPT} = 181$, favorable-tie DTJ gives $218$, index-tie DTJ gives $241$ (matching v5), and $W$ overlaps $N(t)$ at $2/42$ pairs of $Q'$.
- A deliberately wrong expectation control (`toy4.txt` tested as a separation) is rejected.

<a id="c2"></a>
### C2 (Sharp minimum integer weight 17 for positive integer base times on $Q'$)

Exhaustive enumeration via `verification/run_census.py` (compiling and running `verification/search_census.cpp`) over all sorted job multisets with $3 \le n \le 8$, **positive integer base processing times** $(a_j, b_j) \in \mathbb{Z}_{\ge 1}^2$, nonnegative integer delays $(x_j, y_j) \in \mathbb{Z}_{\ge 0}^2$, and integer weight $\sum_{j=1}^n (a_j + b_j + x_j + y_j) \le 17$ finds $0$ separations among $155{,}558$ multisets of weight $\le 16$, and exactly $12$ separations among $195{,}648$ multisets of weight $17$ (all at $n = 3$), matching `verification/expected_sums.txt`. Together with `T1` ($n \le 2$ always overlaps), integer weight $17$ is sharp for $Q'$-separation with positive integer base times. (It is **not** a lower bound for real-threshold separation, since all 12 hits overlap at $(1, 0)$ or $(0, 1)$, nor for models allowing zero base times, where `zero-base-w11.txt` separates on $Q'$ at weight $11$.)

<a id="t1"></a>
### T1 (Sharp boundaries, real-threshold separation, and integer-base binary-delay overlap)

1. **Job-count boundary:** Every instance with $n \le 2$ has $W \cap N(t) \ne \emptyset$ for some $t \in Q'$. Conversely, for every $n \ge 3$ there exists a positive-integer-base instance with $W \cap N(t) = \emptyset$ for all $t \in Q'$.
2. **Real thresholds and distinct positive delays:** Three jobs suffice for separation over **all** $(u, v) \in \mathbb{R}_{\ge 0}^2$ via `continuous.txt` (weight $31$, minimum gap $1/2$), and with strictly positive, pairwise-distinct delays within each machine via `distinct.txt`.
3. **Binary-delay overlap (integer base times required):** For **positive integer base times** and nonnegative integer delays (in fact, any integer base times and integer delays): (a) if both machines have binary delays $\{0, 1\}$ (or delays of spread $\max - \min \le 1$ on each machine), some $t \in Q'$ yields a nominal minimizer at base times intersecting $W$; (b) if one machine has binary delays $\{0, 1\}$ and **the other machine has identically zero delays**, then $W \cap N(t) \ne \emptyset$ at $t = (1, 0)$ or $(0, 1)$ (or $(0, 0)$ if all delays vanish).

<a id="t2"></a>
### T2 (Worst-case robust cost-ratio suprema)

For a threshold domain $T \in \{Q', \mathbb{R}_{\ge 0}^2\}$, define

$$R_T := \min_{t \in T} \min_{\pi \in N(t)} R(\pi), \qquad D_T := \min_{t \in T} \max_{\pi \in N(t)} R(\pi).$$

Over all instances with positive integer base times, nonnegative integer delays, and independent unit budgets:
- **Favorable ties:** $4/3 \le \sup (R_{Q'}/R^*) \le 3/2$ and $5/4 \le \sup (R_{\mathbb{R}_{\ge 0}^2}/R^*) \le 3/2$. Both lower bounds persist for instances with strictly positive, pairwise-distinct delays within each machine.
- **Adverse ties:** $\sup (D_{Q'}/R^*) = \sup (D_{\mathbb{R}_{\ge 0}^2}/R^*) = 2$ (upper bound by v5 Theorem 8).

By `T3`, the $3/2$ upper bound is in fact constructively achieved by DTJ under **every** Johnson tie-breaking rule (whereas arbitrary non-Johnson nominal minimizers can still reach factor $2$ under adverse ties via `ties.txt`).

<a id="t3"></a>
### T3 (Exact tight 3/2 worst-case ratio of v5's dual-threshold Johnson at unit budgets)

Let $\sigma_{\mathrm{DTJ}}$ denote the schedule returned by the dual-threshold Johnson heuristic (DTJ) of Goldberg, Hermelin, Poss, and Shabtay (arXiv:2602.22110v5, §4.3, p. 23). Under independent **unit uncertainty budgets** ($\Gamma = (1, 1)$):
1. **Upper bound ($3/2$):** For every instance with nonnegative real processing times and delays $(a_j, b_j, x_j, y_j) \in \mathbb{R}_{\ge 0}^4$ and **every** tie-breaking rule in Johnson's algorithm (including arbitrary assignment of jobs with $\alpha^\theta_j = \beta^\theta_j$ to $J_1$ or $J_2$), $C_{\max}^{(1,1)}(\sigma_{\mathrm{DTJ}}) \le \frac{3}{2}\,\mathrm{OPT}$ (already achieved at a single threshold pair in $Q'$).
2. **Matching tie-free lower bound ($3/2$):** The explicit $(k+2)$-job family $F_{k,m}$ ($k \ge 2$, $m \ge (k+1)^2$, positive integer base times, nonnegative integer delays, $x_j \equiv 0$) produces a **unique, strictly tie-free** Johnson permutation at every threshold pair in $\Theta_1 \times \Theta_2 = Q'$ and satisfies
   $$\frac{C_{\max}^{(1,1)}(\sigma_{\mathrm{DTJ}})}{\mathrm{OPT}} \ge \frac{(3k+1)m + \frac{k(k+1)}{2} + k + 2}{(2k+1)m + \frac{k(k+1)}{2} + 3k + 4} \xrightarrow{m \to \infty} \frac{3k+1}{2k+1} \xrightarrow{k \to \infty} \frac{3}{2}.$$
   The scaled variant $F^{\mathrm{dist}}_{k,m}$ achieves the same tie-free limit $3/2$ with strictly positive, pairwise-distinct delays on both machines.

Hence for $\Gamma = (1, 1)$, the **exact tight** worst-case approximation ratio of DTJ is **$3/2$** (under every Johnson tie rule, whether over positive integer base times or nonnegative reals, and with or without distinct positive delays). Consequently, for **general budgets** $\Gamma \in \mathbb{N}^2$, DTJ's worst-case ratio now lies in $[3/2, 2]$ (upper bound by v5 Theorem 8), with tightness for general $\Gamma$ remaining open.

## 4. Proofs

Write $P_k, S_k$ for the prefix and suffix of permutation $\pi$ at cut $k$, **both including** the job at position $k$. Unrolling the two-machine recurrence gives makespan $\max_k (\sum_{i \in P_k} a_i + \sum_{i \in S_k} b_i)$. Since maximizing over scenarios and cuts commutes and the two unit budgets are independent,

$$R(\pi) = \max_k \left( \sum_{i \in P_k} a_i + \sum_{i \in S_k} b_i + \max_{i \in P_k} x_i + \max_{i \in S_k} y_i \right),$$

where empty maxima are $0$. For nominal times at $t = (u, v)$, replace $\max x$ and $\max y$ by $\sum_{i \in P_k}(x_i - u)_+$ and $\sum_{i \in S_k}(y_i - v)_+$, respectively.

For any multiset $D$ of nonnegative delays, $\max D = \min_{u \ge 0} [u + \sum_{d \in D} (d - u)_+]$, with equality on the interval between the two largest entries of $D$. Thus $F_t(\pi) + u + v \ge R(\pi)$ for all $\pi$ and $t$, and equation (3) of arXiv:2602.22110v1 exchanges $\max_k$ and $\min_t$, giving only an upper bound.

### 4.1 Proof of T1

**Job-count boundary.** For $n = 1$, take $t = (0, 0)$. For $n = 2$, let $d_1, d_2 \ge 0$ be the two delays on a machine and set $u = \min(d_1, d_2) \in \{0\} \cup \{d_1, d_2\}$. For every nonempty subset $S \subseteq \{1, 2\}$:
- if $|S| = 1$, say $S = \{i\}$, then $u + (d_i - u)_+ = u + (d_i - u) = d_i = \max_{j \in S} d_j$ since $d_i \ge u$;
- if $|S| = 2$, then $u + (d_1 - u)_+ + (d_2 - u)_+ = u + 0 + (\max(d_1, d_2) - u) = \max(d_1, d_2) = \max_{j \in S} d_j$.

Applying this on both machines at $t = (\min x, \min y) \in Q'$ yields $F_t(\pi) + u + v = R(\pi)$ for **every** permutation $\pi$, hence $N(t) = W$.

For $n > 3$, insert $n - 3$ labeled jobs $(1, 1, 0, 0)$ into `instance.txt`. Under any fixed scenario or nominal transformation, inserting $(1, 1, 0, 0)$ adds exactly $1$ to every old cut, while the new cut is dominated by the next cut (since $a_{\text{next}} \ge 1$) or, at the end, by the previous cut (since $b_{\text{prev}} \ge 1$). Scenarios project onto old scenarios (dropping zero delays) and $Q'$ is unchanged. Hence both $R$ and every $F_t$ shift by $+1$, so deleting the added jobs maps the new minimizer sets onto the old ones. Thus separation persists for every $n \ge 3$.

**Real thresholds and distinct delays.** For `continuous.txt` (`(5,6,0,0),(1,2,5,0),(2,5,5,0)`, weight $31$), the unique robust winner is $123$ ($R^* = 18$; all others $\ge 19$). For any $(u, v) \in \mathbb{R}_{\ge 0}^2$, let $z = (5 - u)_+ \in [0, 5]$. Then

$$F_t(123) = \max(18, 13 + 2z), \qquad F_t(312) = 15 + z, \qquad F_t(123) - F_t(312) \ge \max(3 - z, z - 2) \ge \frac{1}{2}.$$

For `distinct.txt` (scale `continuous.txt` by $25$ and add $j$ to both delays of job $j$), every delay list is strictly positive and pairwise distinct. Comparing $F_t$ to $25 F_{t/25}$ changes each $(x_j - u)_+$ or $(y_j - v)_+$ by at most $3$ (monotonicity and 1-Lipschitzness), so each 4-operation path changes by at most $12$. Thus $F_t(123) - F_t(312) \ge 25/2 - 12 = 1/2 > 0$ for all $(u, v) \in \mathbb{R}_{\ge 0}^2$. Robust costs rise by at most $6$ over the scaled values, preserving the unique winner $123$ (old margin $1 \to 25 > 12$).

**Binary delays (one machine, integer base times).** Suppose machine 1 has $x_j \in \{0, 1\}$ and machine 2 has $y_j = 0$ for all $j$. Let $C_0(\pi)$ be the base makespan and $m = \min_\pi C_0(\pi)$. Then $C_0 \le R \le C_0 + 1$ pointwise. If some $\pi \in W$ has $C_0(\pi) = m$, we are done at $t = (1, 0)$ (or $(0, 0)$ if all $x_j = 0$). Otherwise every $\pi \in W$ has $C_0(\pi) \ge m + 1$ (using integrality of base times), so $R^* \ge m + 1$, forcing every base minimizer to satisfy $R(\pi) \le m + 1 = R^*$ and hence belong to $W$. Machine 2 binary with $x \equiv 0$ follows by reversing permutations and swapping machines.

**Binary delays (both machines, integer base times).** Suppose $x_j, y_j \in \{0, 1\}$ for all $j$. Then $m \le R^* \le m + 2$. If $R^* = m$, every $\pi \in W$ has $C_0 = m$. If $R^* = m + 2$, every base minimizer has $R \le m + 2 = R^*$. Suppose $R^* = m + 1$ and choose $\pi \in W$ minimizing first $C_0(\pi)$ and then the number of cuts achieving $C_0(\pi)$. Suppose for contradiction that $h := C_0(\pi) = m + 1$.

Write $B = \sum_i b_i$. The base cut height at job $j$ is $h_j = B + a_j + \sum_{i \prec j}(a_i - b_i)$. Let $j$ be the *first* cut with $h_j = h$. Since $R(\pi) = m + 1 = h$, all $x_i = 0$ for $i \preceq j$ and all $y_i = 0$ for $i \succeq j$. Call a job a *loss* if $a > b$, a *strict gain* if $a < b$, and *neutral* if $a = b$.
- Moving an earlier loss $i \prec j$ with $b_i < b_j$ to immediately after $j$ decreases every crossed base height by $a_i - b_i \ge 1$ and gives new height $h - b_j + b_i \le h - 1$ at $i$; all changed cuts have $x$-free prefixes, so $R \le h = R^*$.
- Moving a later strict gain $i \succ j$ with $a_i < a_j$ to immediately before $j$ decreases every crossed base height by $b_i - a_i \ge 1$ and gives new height $h - a_j + a_i \le h - 1$ at $i$; all changed cuts have $y$-free suffixes, so $R \le h = R^*$.

Either move strictly lowers $C_0$ or the multiplicity of height $h$, contradicting the choice of $\pi$. At least one move exists:
1. If $a_j \le b_j$ and some earlier loss exists, take the last earlier loss $i$; intervening jobs have $a \le b$, so $0 < h - h_i \le a_j - b_i$, giving $b_i < b_j$ (first move applies). If no earlier loss exists, some later strict gain must satisfy $a_i < a_j$: otherwise, in any permutation, the first element among $\{j\} \cup \{\text{later strict gains}\}$ has $a \ge a_j$ and only nonnegative $(a - b)$ terms outside the original prefix before $j$, forcing $C_0 \ge h > m$.
2. If $a_j > b_j$ and some later strict gain exists, take the first later strict gain $i$; intervening jobs have $a \ge b$, so $0 \ge h_i - h \ge a_i - b_j$, giving $a_i \le b_j < a_j$ (second move applies). If no later strict gain exists and no earlier loss has $b_i < b_j$, then in any permutation the last element among $\{j\} \cup \{\text{earlier losses}\}$ has $b \ge b_j$ and, in the reverse cut formula $\sum a + b_{\text{cur}} + \sum_{\text{after}}(b - a)$, only nonpositive $(b - a)$ terms outside the original suffix after $j$, forcing $C_0 \ge h > m$.

If delays have spread $\le 1$ per machine, subtracting $(\min x, \min y)$ leaves binary delays while shifting every robust cut by the same constant and leaving base times unchanged. $\square$

### 4.2 Proof of T2

**Upper bound $3/2$.** This follows immediately from `T3` (Section 4.3), which proves the stronger fact that **every** Johnson permutation $\sigma_t$ (hence some $\pi \in N(t)$) at a single threshold pair $t = (\max_{i \in L} x_i, \max_{j \in J} y_j) \in Q'$ satisfies $R(\sigma_t) \le \frac{3}{2} R^*$. Hence $R_{\mathbb{R}_{\ge 0}^2} \le R_{Q'} \le \frac{3}{2} R^*$.

**Lower bounds ($4/3$ on $Q'$, $5/4$ on $\mathbb{R}_{\ge 0}^2$, distinct positive delays).**
- *Grid ($4/3$):* For $m \ge 3$, use jobs $1 = (1, m, m, 0)$, $2 = (m, m+1, m, 0)$, $3 = (2, m+1, 0, 0)$ (`grid.txt` has $m = 10000$). Direct evaluation of all 6 permutations yields $R(312) = 3m + 4$, $R(321) = R(123) = R(132) = 4m + 3$, and $R(213) = R(231) = 5m + 2$. Thus $W = \{312\}$ uniquely with $R^* = 3m + 4$, and every other permutation has $R \ge 4m + 3$. At $(0, 0)$, $F(312) = 4m + 4 > 4m + 3 = F(321)$. At $(m, 0)$, $F(312) = 3m + 4 > 3m + 3 = F(123)$. Thus $R_{Q'}/R^* = (4m + 3)/(3m + 4) \to 4/3$.
- *Real ($5/4$):* For $m \ge 3$, use `(2, m+2, 0, 0), (1, m+1, m, 0), (1, m, 2m+1, 0), (m, m+1, 2m, 0)` (`ratio.txt` has $m = 10000$). Unique robust winner is $1234$ ($R^* = 4m + 6$; all others $\ge 5m + 4$). For $u \ge m$, every cut of $2143$ is at most its value at $u = m$, namely $(4m+5, 3m+6, 4m+4, 4m+5)$, strictly below the first cut $4m+6$ of $1234$. For $0 \le u \le m$, each cut of $2143$ grows by at most $3(m - u)$, while the last cut of $1234$ is $4m + 6 + 3(m - u)$. Hence $1234$ is excluded by at least $1$ at every $(u, v) \in \mathbb{R}_{\ge 0}^2$, and $R_{\mathbb{R}_{\ge 0}^2}/R^* = R_{Q'}/R^* = (5m + 4)/(4m + 6) \to 5/4$.
- *Distinct positive delays:* Scale either family by $41$ and add $j$ to both delays of job $j$ (`grid-distinct.txt`, `ratio-distinct.txt`). Comparing real $t$ to $t/41$ (or grid coordinate to its source coordinate, $0 \mapsto 0$) shifts each excess by at most $4$, each path by at most $20$, and robust costs by at most $8$, preserving the unique winner and the asymptotic ratios $4/3$ and $5/4$.

**Adverse ties (exact supremum $2$).** By v5 Theorem 8 (directly, every cut is at most $U(\text{all}) + V(\text{all}) \le 2r$), every permutation satisfies $R(\pi) \le 2r$, so $D_T / R^* \le 2$. For the matching lower bound (`ties.txt`), take two jobs $(1, 1, 0, m)$ ($Y$) and two jobs $(1, 1, m, 0)$ ($X$). Then $R^* = 5 + m$ (attained by $YYXX$). At every $(u, v)$, letting $s = (m - u)_+$ and $z = (m - v)_+$, both $YYXX$ and $YXYX$ meet the lower bound $5 + \max(2z, 2s)$, yet $R(YXYX) = 5 + 2m$. Thus $D_T / R^* \ge (5 + 2m)/(5 + m) \to 2$ on both domains. $\square$

### 4.3 Proof of T3

In arXiv:2602.22110v5 (§1.1 p. 6, §2.2 p. 7, §4.3 p. 23), DTJ evaluates a Johnson permutation $\sigma_\theta$ on surrogate times $(\alpha^\theta_j, \beta^\theta_j) = (a_j + (x_j - \theta_1)_+, b_j + (y_j - \theta_2)_+)$ at every $\theta = (\theta_1, \theta_2) \in \Theta_1 \times \Theta_2 = Q'$, where $\Theta_1 = \{0\} \cup \{x_j\}$ and $\Theta_2 = \{0\} \cup \{y_j\}$, and returns the candidate minimizing the robust makespan.

#### Part 1: Exact $3/2$ upper bound (for all nonnegative reals and every Johnson tie rule)

For any subset $S \subseteq [n]$, define $U(S) = \sum_{i \in S} a_i + \max_{i \in S} x_i$ and $V(S) = \sum_{i \in S} b_i + \max_{i \in S} y_i$ (empty sums and maxima equal $0$). Fix any instance with $(a_j, b_j, x_j, y_j) \in \mathbb{R}_{\ge 0}^4$ and $\Gamma = (1, 1)$. Let $\pi^* = (\pi^*_1, \dots, \pi^*_n)$ be an optimal permutation with $r := R(\pi^*) = \mathrm{OPT}$. From the first and last cuts of $\pi^*$, $V([n]) \le r$ and $U([n]) \le r$.

Let $p \in \{0, 1, \dots, n\}$ be the largest index such that $U(\{\pi^*_1, \dots, \pi^*_p\}) \le r/2$ (valid since $U(\emptyset) = 0 \le r/2$). Partition $[n] = L \sqcup J$ with $L := \{\pi^*_1, \dots, \pi^*_p\}$ and $J := \{\pi^*_{p+1}, \dots, \pi^*_n\}$, and set $\alpha := U(L)$ and $\beta := V(J)$. Then $\alpha \le r/2$. Moreover, $\beta \le r/2$: if $p = n$, then $J = \emptyset$ and $\beta = 0$; if $p < n$, maximality of $p$ gives $U(\{\pi^*_1, \dots, \pi^*_{p+1}\}) > r/2$, so cut $p + 1$ of $\pi^*$ yields $r \ge U(\{\pi^*_1, \dots, \pi^*_{p+1}\}) + V(J) > r/2 + \beta$.

Set $u := \max_{i \in L} x_i$ and $v := \max_{j \in J} y_j$ (empty maxima $0$), so $t = (u, v) \in \Theta_1 \times \Theta_2 = Q'$. Write $a'_i = a_i + (x_i - u)_+$ and $b'_i = b_i + (y_i - v)_+$. By choice of $(u, v)$, $a'_i = a_i$ for all $i \in L$ and $b'_j = b_j$ for all $j \in J$. Furthermore, for any nonempty subsets $P, S \subseteq [n]$:
- If $i^* \in \arg\max_{i \in P} x_i$, then either $i^* \in L$ (so $x_{i^*} \le u$) or $i^* \in J$ (so $x_{i^*} \le u + (x_{i^*} - u)_+ \le u + \sum_{j \in P \cap J} (x_j - u)_+$). Hence
  $$U(P) \le u + \sum_{i \in P \cap L} a_i + \sum_{j \in P \cap J} a'_j.$$
- Symmetrically,
  $$V(S) \le v + \sum_{j \in S \cap J} b_j + \sum_{i \in S \cap L} b'_i.$$

Let $\sigma = (\sigma_1, \dots, \sigma_n)$ be **any** Johnson permutation on $(a', b')$, corresponding to any partition $[n] = J_1 \sqcup J_2$ with $a'_i \le b'_i$ for all $i \in J_1$, $b'_i \le a'_i$ for all $i \in J_2$, all of $J_1$ preceding $J_2$, $J_1$ ordered by nondecreasing $a'$, and $J_2$ ordered by nonincreasing $b'$. (This allows arbitrary tie-breaking and arbitrary assignment of boundary jobs with $a'_i = b'_i$.) Fix any cut $k \in \{1, \dots, n\}$ with $q = \sigma_k$, $P = \{\sigma_1, \dots, \sigma_k\}$, and $S = \{\sigma_k, \dots, \sigma_n\}$, noting $P \cup S = [n]$ and $P \cap S = \{q\}$.

**Case A: $q \in J_1$.** Then $P \subseteq J_1$, so every $j \in P \cap J$ satisfies $a'_j \le b'_j = b_j$.
- *Subcase A1 ($q \in L$):* Since $P \cap J \subseteq P \setminus \{q\}$,
  $$U(P) \le \left(u + \sum_{i \in P \cap L} a_i\right) + \sum_{j \in P \cap J} a'_j \le \left(u + \sum_{i \in L} a_i\right) + \sum_{j \in P \setminus \{q\}} b_j = \alpha + \sum_{j \in P \setminus \{q\}} b_j.$$
  Since $(P \setminus \{q\}) \sqcup S = [n]$, adding $V(S) = \sum_{j \in S} b_j + \max_{j \in S} y_j$ gives $U(P) + V(S) \le \alpha + V([n]) \le \alpha + r \le \frac{3}{2} r$.
- *Subcase A2 ($q \in J$ and $S \cap L \cap J_1 \ne \emptyset$):* Pick any $w \in S \cap L \cap J_1$. Since $w \in L$ and $q \in J$, we have $w \in L \setminus P$; since $q$ precedes $w$ in $J_1$, we have $a'_q \le a'_w = a_w$. Thus $u + \sum_{i \in P \cap L} a_i + a'_q \le u + \sum_{i \in L} a_i = \alpha$. Bounding $a'_j \le b_j$ for every $j \in (P \setminus \{q\}) \cap J$ gives
  $$U(P) \le \alpha + \sum_{j \in P \setminus \{q\}} b_j,$$
  so $U(P) + V(S) \le \alpha + V([n]) \le \alpha + r \le \frac{3}{2} r$.
- *Subcase A3 ($q \in J$ and $S \cap L \cap J_1 = \emptyset$):* Every $i \in S \cap L$ lies in $J_2$, so $b'_i \le a'_i = a_i$. Every $j \in (P \setminus \{q\}) \cap J$ lies in $J_1 \cap J$, so $a'_j \le b_j$. Moreover, $q \in J_1 \cap J$, so $a'_q \le b'_q = b_q \le V(J) = \beta$. Because $q \in J$, we have $(P \cap L) \sqcup (S \cap L) = L$ and $((P \setminus \{q\}) \cap J) \sqcup (S \cap J) = J$. Adding the bounds on $U(P)$ and $V(S)$ yields
  $$U(P) + V(S) \le \left(u + \sum_{i \in L} a_i\right) + \left(v + \sum_{j \in J} b_j\right) + a'_q \le \alpha + \beta + \beta = \alpha + 2\beta \le \frac{3}{2} r.$$

**Case B: $q \in J_2$.** Every job in $S$ lies in $J_2$, so every $i \in S \cap L$ satisfies $b'_i \le a'_i = a_i$.
- *Subcase B1 ($q \in J$):* $V(S) \le \beta + \sum_{i \in S \setminus \{q\}} a_i$, giving $U(P) + V(S) \le \beta + U([n]) \le \beta + r \le \frac{3}{2} r$.
- *Subcase B2 ($q \in L$ and $P \cap J \cap J_2 \ne \emptyset$):* Pick $w \in P \cap J \cap J_2$. Then $w \in J \setminus S$ and $w$ precedes $q$ in $J_2$, so $b'_q \le b'_w = b_w$. Thus $v + \sum_{j \in S \cap J} b_j + b'_q \le \beta$, and bounding $b'_i \le a_i$ for $i \in (S \setminus \{q\}) \cap L$ gives $V(S) \le \beta + \sum_{i \in S \setminus \{q\}} a_i$, hence $U(P) + V(S) \le \beta + U([n]) \le \beta + r \le \frac{3}{2} r$.
- *Subcase B3 ($q \in L$ and $P \cap J \cap J_2 = \emptyset$):* Every $j \in P \cap J$ lies in $J_1$, so $a'_j \le b_j$; every $i \in (S \setminus \{q\}) \cap L$ lies in $J_2$, so $b'_i \le a_i$; and $q \in J_2 \cap L$, so $b'_q \le a'_q = a_q \le U(L) = \alpha$. Since $q \in L$, we obtain $U(P) + V(S) \le 2\alpha + \beta \le \frac{3}{2} r$.

Thus $R(\sigma) \le \frac{3}{2} r$ for every cut, and hence $C_{\max}^{(1,1)}(\sigma_{\mathrm{DTJ}}) \le R(\sigma) \le \frac{3}{2}\,\mathrm{OPT}$.

#### Part 2: Matching tie-free $3/2$ lower bound family $F_{k,m}$

Analyzing the 6-job structural lead flagged during independent internal review (`review-lead-6job.txt`: $\mathrm{OPT} = 1480$, best-tie $\mathrm{DTJ} = 2130$, ratio $2130/1480 \approx 1.4392$) reveals an exact two-threshold mechanism: an anchor job $L$ with large $b_L$ and $y_L$, $k$ small middle jobs $M_1, \dots, M_k$ with $a_r$ slightly below $a_L$, tiny decreasing $b_r$, and large decreasing $y_r$, and a right anchor job $R$ with large $a_R$ and $b_R$ slightly above all $b_r$.

For any integers $k \ge 2$ and $m \ge (k+1)^2$, define the $(k+2)$-job instance $F_{k,m}$ with $\Gamma = (1, 1)$ and $x_j = 0$ for all $j$:
- Job $L$: $(a_L, b_L, 0, y_L) = (m + k + 1,\; m + k + 2,\; 0,\; (2k-1)m)$,
- Job $M_r$ ($1 \le r \le k$): $(a_r, b_r, 0, y_r) = (m + r,\; k + 1 - r,\; 0,\; km + (k+2)(k-r))$,
- Job $R$: $(a_R, b_R, 0, y_R) = (km,\; k + 1,\; 0,\; 0)$.

All base times are positive integers and all delays are nonnegative integers. Write $B_M := \sum_{r=1}^k b_r = \frac{k(k+1)}{2}$ and $A_M := \sum_{r=1}^k a_r = km + B_M$. Since $m \ge (k+1)^2 > k + 2$, we have $0 < y_k < y_{k-1} < \dots < y_1 < y_L$, so $\Theta_1 = \{0\}$ and $\Theta_2 = \{0, y_k, \dots, y_1, y_L\}$.

**Upper bound on $\mathrm{OPT}$.** Evaluate the sequence $\pi^* = (L, M_1, \dots, M_k, R)$:
- Cut at $L$: $a_L + b_L + B_M + b_R + y_L = (2k+1)m + B_M + 3k + 4$.
- Cut at $M_r$ ($2 \le r \le k$) minus cut at $M_{r-1}$ equals $a_r - b_{r-1} + (y_r - y_{r-1}) = (m+r) - (k+2-r) - (k+2) = m + 2r - 2k - 4 \ge m - 2k > 0$ (since $m \ge (k+1)^2 > 2k$). Thus the maximum among $M_1, \dots, M_k$ occurs at $M_k$, giving $a_L + A_M + b_k + b_R + y_k = (2k+1)m + B_M + 2k + 3$.
- Cut at $R$: $a_L + A_M + a_R + b_R = (2k+1)m + B_M + 2k + 2$.

Hence $\mathrm{OPT} \le R(\pi^*) = (2k+1)m + B_M + 3k + 4$.

**Unique tie-free Johnson order and lower bound at every $(0, v) \in Q'$.** Since $x_j \equiv 0$, $\alpha_j = a_j$ for all $v$, and $\beta_j(v) = b_j + (y_j - v)_+$. Note $m \ge (k+1)^2 = k^2 + 2k + 1$:
1. **$v = 0$:** For every $M_r$, $\beta_r \ge km + 1 \ge 2m + 1 > m + k \ge \alpha_r$ (so $M_r \in J_1$). For $L$, $\beta_L = (m+k+2) + (2k-1)m > m+k+1 = \alpha_L$ (so $L \in J_1$). For $R$, $\beta_R = k+1 < km = \alpha_R$ (so $R \in J_2$). In $J_1$, $\alpha_1 < \dots < \alpha_k < \alpha_L$ strictly. Thus $\sigma_{(0,0)} = (M_1, \dots, M_k, L, R)$ uniquely (no ties anywhere), and its cut at $L$ equals
   $$(A_M + a_L) + (b_L + b_R + y_L) = (3k+1)m + B_M + 3k + 4.$$
2. **$v = y_j$ ($1 \le j \le k$):** Since $y_L > y_j$, $\beta_L > b_L > \alpha_L$ (so $L \in J_1$). For $R$, $\beta_R = k+1 < km = \alpha_R$ (so $R \in J_2$). For $r \in \{j, \dots, k\}$, $y_r \le y_j$, so $\beta_r = k+1-r \le k < k+1 = \beta_R < m+r = \alpha_r$ (so $M_r \in J_2$, strictly decreasing below $\beta_R$). For $r \in \{1, \dots, j-1\}$, $y_r - y_j = (k+2)(j-r)$, so $\beta_r = (k+1-r) + (k+2)(j-r)$:
   - $\beta_r \ge 1 + (k+2) = k+3 > k+1 = \beta_R$,
   - $\beta_r \le k + (k+2)(k-1) = k^2 + 2k - 2 < m < m+r = \alpha_r$ (so $M_r \in J_2$),
   - $\beta_r$ is strictly decreasing in $r$ (step $k+3$).
   Thus $\sigma_{(0,y_j)} = (L, M_1, \dots, M_{j-1}, R, M_j, \dots, M_k)$ uniquely (no ties anywhere). Its last job is $M_k$, so the cut at $M_k$ equals
   $$(a_L + A_M + a_R) + (b_k + y_k) = (3k+1)m + B_M + k + 2.$$
3. **$v = y_L$:** $\beta_L = b_L > \alpha_L$ (so $L \in J_1$), while $\beta_R = k+1 < \alpha_R$ and $\beta_r = k+1-r < \alpha_r$ for all $r$ (so $J_2 = \{R, M_1, \dots, M_k\}$ with strictly decreasing $\beta$). Thus $\sigma_{(0,y_L)} = (L, R, M_1, \dots, M_k)$ uniquely, and its cut at $M_k$ equals $(3k+1)m + B_M + k + 2$.

Therefore, under **every** tie-breaking rule and boundary convention,
$$\frac{C_{\max}^{(1,1)}(\sigma_{\mathrm{DTJ}})}{\mathrm{OPT}} \ge \frac{(3k+1)m + \frac{k(k+1)}{2} + k + 2}{(2k+1)m + \frac{k(k+1)}{2} + 3k + 4} \xrightarrow{m \to \infty} \frac{3k+1}{2k+1} \xrightarrow{k \to \infty} \frac{3}{2}.$$

#### Part 3: Strictly positive pairwise-distinct delays on both machines ($F^{\mathrm{dist}}_{k,m}$)

Let $S := 2k + 10$ and assign indices $i \in \{1, \dots, k+2\}$ in the order $(L, M_1, \dots, M_k, R)$. Define $(a''_j, b''_j, x''_j, y''_j) = (S a_j, S b_j, i, S y_j + i)$ from $F_{k,m}$. All delays are strictly positive and pairwise distinct on both machines, with $0 < y''_R < y''_{M_k} < \dots < y''_{M_1} < y''_L$. For every $(u, v) \in \Theta''_1 \times \Theta''_2$:
- $\alpha''_j(u) \in [Sa_j, Sa_j + k + 2]$ preserves the exact strict order of $a_j$ (since $S > k + 2$).
- At $v \in \{0, y''_R\}$, every $M_r$ and $L$ satisfies $b_j + y_j \ge a_j + 1$, so $\beta''_j \ge S(a_j+1) - (k+1) = Sa_j + k + 9 > \alpha''_j$, while $\beta''_R \le S(a_R - 1) + (k+2) < Sa_R \le \alpha''_R$; unique order $(M_1, \dots, M_k, L, R)$.
- At $v = y''_{M_j}$, $L$ stays in $J_1$ ($\beta''_L > Sb_L = S(a_L+1) > \alpha''_L$), $R$ and all $M_r$ stay in $J_2$, and the shifts $r - j \in [-(k-1), k-1]$ are strictly dominated by $S = 2k + 10$, preserving the exact strict order $(L, M_1, \dots, M_{j-1}, R, M_j, \dots, M_k)$.
- At $v = y''_L$, $\beta''_L = Sb_L > \alpha''_L$ and $\beta''_j = Sb_j < Sa_j \le \alpha''_j$ for all other jobs; unique order $(L, R, M_1, \dots, M_k)$.

Because robust costs of $\pi^*$ increase by at most $2(k+2)$ over $S \cdot R(\pi^*)$ while every DTJ candidate has robust makespan at least $S \cdot ((3k+1)m + B_M + k + 2)$, the exact tie-free ratio converges to $(3k+1)/(2k+1) \to 3/2$ as $m, k \to \infty$.

Combining Parts 1–3 with v5 Theorem 8 gives exact tight ratio $3/2$ for $\Gamma = (1, 1)$ and $[3/2, 2]$ for general budgets $\Gamma \in \mathbb{N}^2$. $\square$

## 5. References

1. N. Goldberg, D. Hermelin, M. Poss, and D. Shabtay. *Robust Permutation Flow Shop Under Budgeted Uncertainty.* [arXiv:2602.22110v5](https://arxiv.org/abs/2602.22110v5), 28 Dec 2026 (v1 25 Feb 2026, v2 5 Mar 2026, v3 withdrawn 24 May 2026, v4 withdrawn 17 Dec 2026; arXiv HTML abstract metadata lists Goldberg, Hermelin, and Shabtay while the v5 PDF title page also lists Poss).
2. C. Juvin, L. Houssin, and P. Lopez. Constraint programming for the robust two-machine flow-shop scheduling problem with budgeted uncertainty. *CPAIOR 2023*, LNCS 13884:354–369, 2023.
3. C. Juvin, L. Houssin, and P. Lopez. Flow-shop and job-shop robust scheduling problems with budgeted uncertainty. *European Journal of Operational Research*, 326(1):54–68, 2025.
4. M. Levorato, R. Figueiredo, and Y. Frota. Exact solutions for the two-machine robust flow shop with budgeted uncertainty. *European Journal of Operational Research*, 300(1):46–57, 2022.
5. M. Levorato, D. Sotelo, R. Figueiredo, and Y. Frota. Efficient solutions to the $m$-machine robust flow shop under budgeted uncertainty. *Annals of Operations Research*, 338(1):765–799, 2024.
6. K.-C. Ying. Scheduling the two-machine flowshop to hedge against processing time uncertainty. *Journal of the Operational Research Society*, 66(9):1413–1425, 2015.
