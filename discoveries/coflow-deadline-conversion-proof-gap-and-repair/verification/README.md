# Verification

Run both scripts from the package root (Python 3.8+, standard library only):

```bash
python3 verification/verify.py
python3 verification/verify_modern.py --json
```

## `verification/verify.py` (`C1`, `T1`, `T2`, `T3`, and negative control)

Uses exact rational arithmetic (`fractions.Fraction`) and exact quadratic-field arithmetic (`Q[sqrt(2)]`) to verify:

1. **Instance U** (simple bipartite graph, 4 coflows, 8 edges, weights `(100, 10, 1, 1)`, `r_j = 0`, `Delta(E) = 3`, `T = 6`): `(LP D)` feasibility, a full complementary-slackness dual uniqueness certificate (`LP_D = 124`), `E[sum w_j C_j(theta)/theta] = 275/2 > 136 = 2*LP_D - sum w_j`, direct refutation of Schnaars (2026) Lemma 2.9 (`15/8` vs. `3/2`, and `15/4` vs. `3` for coflows 3 and 4), exact rounded expectation `11/4 + pi^2/6` (plus Abel-summation identity and rational LB `> 4`), Im et al.'s coupled LP values `c_3 = c_4 = 5/2` on `x*` (objective `125` on `x*`, proving coupled-LP optimum `> 124 = LP_D`), literal `[t, t+1)` prose-shift values, and deterministic edgewise repair on `(LP I)` blocks and unit slots.
2. **Instance W** (simple bipartite graph, 3 coflows, 9 edges, weights `(101, 100, 1)`, `r_j = 0`, `Delta(E) = 6`, `T = 12`): `(LP D)` feasibility and optimality (`609/2`), exhaustive integer `OPT = 307`, unrounded violation `E[C_1(theta)/theta] = 471/100 > 4 = 2*c_1`, exact ordering `407 < 412 < 578 < 609 < 614 < 478 + (50/3)*pi^2` (and `578 + 202 = 780 > 614`), rational LB `> 637`, passing optimal tie choice (`x_{2,A} = 1`), Im et al. `c_1 = 29/10`, and deterministic edgewise repair.
3. **Instance R** (`r = (0, 2, 5)`, `Delta(E) = 3`, `T = 11`): exact vanishing on `(0, r_j]`, masses `>= 1`, `(LP R)` block capacities, discrete-time slot capacities with completion by `ceil(2*c_j - 1) < 2*c_j`, `sum w_j (C_j + 1) = 2 * sum w_j c_j = 108`, closed-form single-edge release-date masses (`1`, `27/26`), and sparse-gap integration.
4. **Reviewer regression checks**: exact `Q[sqrt(2)]` irrational block value `11/47 + (15/47)*sqrt(2)`, short-horizon path (`T = 2 = Delta`, `sum w(C+1) >= 606 > 410 = 2*OPT`), and slack non-optimal feasible point (`200 > 2 = 2*OPT`).
5. **Fukunaga (2022) Theorems 5 and 9 repair checks (`T2`)**: exact `T1(b)` schedules on Instances U and W, half-slot sharpening on Instance U edge A, Fukunaga Lemma 7 non-integer discrepancy at `c_i = 3/2`, zero-weight tightening and empty-coflow strictness, multigraph parallel-edge summed-weight fractional matching in `H'_S`, Algorithm 2 greedy matching for `r_i = 0` and shifted `r_i = 7`, and 250 random bipartite multigraph trials (seed `20270101`).
6. **Rohwedder–Schnaars (2025) `109/28` proof repair checks (`T3`)**: exact Lemma 20 convex combination (`51/56`, `5/56`, `109/56`, `109/28 < 3.893`), closed-form `tau = 5` optimality over `tau in [2, 50]`, all 5 averaging cases for `tau in [2, 12]`, `next_lam(r) <= r + tau` for integer `r in [0, 100]` (plus `r = 1/2` failure), Lemma 21 `<= 1/2` star phrasing bug (`|X| = 6, nu = 9 < 10`), feasible `(LP R)` half-slot split regression for `f in {1/4, 1/2}`, Instance U/W `T1(a)` checks, 300 random multigraph trials verifying `T1(a) -> (LP R) -> half-slot -> shifted (LP CBF_R)`, and empty-coflow strictness (`0 = 0` equality possible when `LP_D = 0`).
7. **Negative control**: shrinking `b_e` from `3` to `2` on a slot-2 edge yields mass `1/2 < 1` and is rejected.

## `verification/verify_modern.py` (`T4`: `58/21` and `1821/575` constructive bounds)

Uses exact rational arithmetic (`fractions.Fraction`) to verify composing `T1(a)` with Cherniavskii et al. (`arXiv:2610.16068v1`):

1. **`Claim 4.1` and Appendix A**: exact weights summing to `21`, ceiling-sum identities, and `21 * D_j <= 29 * (C_j + 1)` across 591 rational `C_j >= 1` (tight at `1, 2`; coefficient `58/21 < 2.77`).
2. **`Claim 5.3` and Appendix B**: exact weights summing to `575`, virtual endpoints, `S_{k-1} >= m - 1`, `Table 4`, and `Q(m) <= 900*m + 921` for `m = 1..500` (tight at `1..7`; coefficient `1821/575 < 3.17`).
3. **End-to-end exact pipelines**: `T1(a)` -> explicit `(LP R)` block feasibility -> `Theorem 4` iterated rounding (exact RREF kernel sliding for small instances; BFS pivoting is used in the polynomial-time proof) -> König bipartite multigraph edge coloring -> Gale–Shapley stable matchings -> Galvin's list coloring -> all 6 no-release (`IRA`/`KIRA`) and 7 release-date (`SARA`/`LARA`/`KLARA`) schedules on Instance U, Instance W, and 40 random bipartite multigraph trials (including parallel edges and `r_j in [0, 8]`).
4. **Local `r_max + w` compression & cluster decomposition**: astronomical gap (`10^30`) plus mid-gap mass strictly in `(r_max + w, r_split]`, exact tight gap (`r_max + w == r_split`), endpoints-free integer compression where **no** slot in `W = {r_max + 1, ..., r_max + w}` is globally empty, 3-cluster greedy local-gap decomposition, and empty-set no-op guards.
5. **Empty / no-edges / `LP D = 0` cases, `Lemma 5.3` quantifier check, and exact coefficient ordering**: all-empty coflows (`S > 0` and `S = 0`), mixed empty (`r_j = 0, w_j > 0`) + zero-weight nonempty coflow (`LP D = 0`, equality `0 = 0`), single-edge cluster (`w = 1`), `Lemma 5.3` quantifier verification, and `58/21 < 140/41 < 109/28 < 4`, `1821/575 < 109/28 < 4 < 109/25`.
