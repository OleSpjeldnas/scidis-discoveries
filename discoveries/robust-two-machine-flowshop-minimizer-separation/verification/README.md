# Verification Guide

Run both scripts from the package root directory:

```sh
python3 verification/verify.py
python3 verification/run_census.py
```

- `verification/verify.py` (Python 3.8+, standard library only):
  - Independently recomputes exact robust and nominal makespans, cross-checks **every** Johnson permutation (all tie orderings), full tie sets, gaps, and best/adverse robust costs for all 14 positive-integer-base witness files in `verification/witnesses/` (10 separations and 4 overlap controls).
  - Verifies three model-boundary counterexamples: `one-binary-unrestricted.txt` (binary $x$, unrestricted $y$, separates on $Q'$), `zero-base-w11.txt` (zero base times allowed, weight 11, separates on $Q'$), and `simple.txt` halved (half-integer base times with binary delays, separates on $Q'$ with exact `Fraction` gaps $1/2$).
  - Directly checks that `instance.txt` overlaps at $(1, 0)$ and that all 12 weight-17 positive-integer-base $Q'$-separations overlap at $(1, 0)$ or $(0, 1)$.
  - Runs a genuine piecewise-affine exact rational certificate on `continuous.txt` (weight 31, $y \equiv 0$) by constructing every path line $L_{p,k}(u)$ on each elementary interval between delay breakpoints, collecting all pairwise path-line intersections, certifying active-line domination at every subinterval's midpoint and endpoints, and proving minimum gap $1/2$ across all $(u, v) \in \mathbb{R}_{\ge 0}^2$ (including $u \ge 5$).
  - Checks exact closed-form values for the `grid`, `grid-distinct`, `ratio`, and `ties` families for all $m \in \{3, \dots, 30, 10000\}$, including uniqueness (zero Johnson ties) and exact robust cost of every DTJ candidate on `grid` and `grid-distinct`.
  - Verifies the **tight DTJ $3/2$ family** $F_{k,m}$ and its strictly positive distinct-delay variant $F^{\mathrm{dist}}_{k,m}$:
    - `dtj-tight-k4.txt` ($F_{4,10000}$, brute-force exact $\mathrm{OPT} = 90026$ over all $6! = 720$ permutations, strictly tie-free $\mathrm{DTJ} = 130016$, ratio $130016/90026 \approx 1.4442 > 2130/1480$).
    - `dtj-tight-distinct-k4.txt` ($F^{\mathrm{dist}}_{4,1000}$, strictly positive pairwise-distinct delays on both machines, brute-force exact $\mathrm{OPT} = 162470$, strictly tie-free $\mathrm{DTJ} = 234299$, ratio $234299/162470 \approx 1.4421 > 2130/1480$).
    - `review-lead-6job.txt` (prior 6-job review lead: exact $\mathrm{OPT} = 1480$, best-tie $\mathrm{DTJ} = 2130$ across all Johnson tie orders).
    - Strict tie-freeness (no $\alpha_j = \beta_j$ boundary ties, distinct $\alpha$ in $J_1$, distinct $\beta$ in $J_2$) and exact closed-form bounds for all $k \in \{2, \dots, 30\}$ at minimal threshold $m = (k+1)^2$ (with brute-force $\mathrm{OPT}$ for $k \le 4$), high-$k$ instances $F_{50,10000}$ ($1511327/1011429 \approx 1.4942$) and $F_{100,20000}$ ($6025152/4025354 \approx 1.4968$), and distinct-delay instances up to $F^{\mathrm{dist}}_{20,4000}$ ($12211643/8213702 \approx 1.4867$).
    - Deterministic seeded stress test of the exact $3/2$ upper bound for DTJ at $\Gamma = (1, 1)$ across 5,000 random instances ($n \in \{1, \dots, 10\}$, allowing zero base times, checking both boundary assignments and forward/reverse tie orderings; 0 violations).
  - Checks `arXiv:2602.22110v5` Remark 19 ($n = 7$, $\Gamma = (4, 2)$): $\mathrm{OPT} = 181$, favorable-tie DTJ value $218$, index-tie DTJ value $241$, and overlap on $2/42$ pairs of $Q'$.
  - Verifies rejection of a deliberately wrong expectation control (`toy4.txt` tested as separation).
- `verification/run_census.py`: compiles `verification/search_census.cpp` with `-std=c++17 -O3` in a temporary directory (deleted immediately after execution), runs `./search sums`, and compares the output byte for byte against `verification/expected_sums.txt`, confirming 0 separations across 155,558 multisets below weight 17 and exactly 12 separations across 195,648 multisets at weight 17 (all at $n = 3$) over positive integer base times and nonnegative integer delays. Typical runtime is under 1 second.
