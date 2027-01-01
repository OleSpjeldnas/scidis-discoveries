# Minimizer Separation, Ratio Bounds, and the Exact 3/2 Worst-Case Ratio of Dual-Threshold Johnson for Unit-Budget Two-Machine Flow Shops

In the two-machine permutation flow shop with **positive integer** base processing times $(a_j, b_j)$, nonnegative integer delays $(x_j, y_j)$, and independent unit uncertainty budgets ($\Gamma_1 = \Gamma_2 = 1$), a unique robust makespan optimum can miss **every** transformed nominal minimizer (including all ties) at **every** threshold pair in $Q' = (\{0\} \cup \{x_j\}) \times (\{0\} \cup \{y_j\})$—sharply starting at 3 jobs and weight 17—and, via a separate 3-job witness of weight 31 (`continuous.txt`), at **every** nonnegative real threshold pair $(u, v) \in \mathbb{R}_{\ge 0}^2$. Moreover, we determine the **exact tight worst-case approximation ratio $3/2$** of the dual-threshold Johnson (DTJ) heuristic of Goldberg, Hermelin, Poss, and Shabtay ([arXiv:2602.22110v5](https://arxiv.org/abs/2602.22110v5), 28 Dec 2026) at unit budgets $\Gamma = (1, 1)$—under every Johnson tie-breaking rule, and raising the general-budget DTJ lower bound to $3/2$.

## Summary of Results

| Result | Statement |
|---|---|
| Primary $Q'$ witness | 3 jobs, positive integer base times, weight 17 (`(1,2,2,0),(1,3,3,0),(2,1,0,2)`): $R^* = 10$, $W = \{312\}$, positive gaps $(1,2,1,1,1,1)$ across all 6 pairs in $Q'$ (overlaps at real pair $(1,0)$) |
| Sharp $Q'$ boundaries | $n \le 2$ always overlaps on $Q'$; separation holds for every $n \ge 3$; minimum integer weight for **positive integer base times** on $Q'$ is **17** (0 hits in 155,558 multisets below 17; 12 hits in 195,648 at 17, all at $n = 3$, and all 12 overlap at $(1,0)$ or $(0,1)$). With zero base times allowed, `zero-base-w11.txt` separates on $Q'$ at weight 11. Minimum grid size is 2 pairs (`simple.txt`) |
| Real-threshold separation | `continuous.txt` (3 jobs, weight 31) and `distinct.txt` (strictly positive, pairwise-distinct delays per machine) separate over all $(u, v) \in \mathbb{R}_{\ge 0}^2$ (minimum real gap exactly $1/2$ for `continuous.txt` and at least $1/2$ for `distinct.txt`). Minimum weight for real-threshold separation is unknown ($> 17$, $\le 31$) |
| Binary-delay overlap | **Integer base times** + binary delays on both machines (or per-machine delay spread $\le 1$) always guarantee overlap at base times; one machine binary with the *other machine identically zero* also always overlaps. Non-integer base times (`simple.txt` halved) and unrestricted delays on the other machine (`one-binary-unrestricted.txt`) both break overlap |
| Robust cost-ratio suprema | Favorable ties: $\sup R_{Q'}/R^* \in [4/3, 3/2]$, $\sup R_{\mathbb{R}_{\ge 0}^2}/R^* \in [5/4, 3/2]$; adverse ties over all nominal minimizers: $\sup D_T / R^* = 2$ on both domains (upper bound credited to v5 Theorem 8). By `T3`, the $3/2$ upper bound is achieved constructively by DTJ under every Johnson tie rule |
| v5 DTJ exact ratio at $\Gamma=(1,1)$ (`T3`) | **Upper bound:** $C_{\max}^{(1,1)}(\sigma_{\mathrm{DTJ}}) \le \frac{3}{2}\,\mathrm{OPT}$ for all $(a_j, b_j, x_j, y_j) \in \mathbb{R}_{\ge 0}^4$ and every Johnson tie rule. **Lower bound (tie-free):** explicit $(k+2)$-job family $F_{k,m}$ ($k \ge 2$, $m \ge (k+1)^2$) hits $(3k+1)/(2k+1) \to 3/2$ with zero ties everywhere ($F_{4,10000}$: $130016/90026 \approx 1.4442$; $F_{100,20000}$: $6025152/4025354 \approx 1.4968$; distinct-delay $F^{\mathrm{dist}}_{20,4000}$: $12211643/8213702 \approx 1.4867$). Thus DTJ's exact ratio is **$3/2$** for $\Gamma=(1,1)$ and lies in **$[3/2, 2]$** for general $\Gamma$ |

## Relation to Prior Work

Goldberg, Hermelin, Poss, and Shabtay, *Robust Permutation Flow Shop Under Budgeted Uncertainty* ([arXiv:2602.22110v5](https://arxiv.org/abs/2602.22110v5), 28 Dec 2026; PDF lists all four authors, arXiv abstract metadata omits Poss), replaced the withdrawn nominal-instance reduction of v1 (25 Feb 2026, §1.4 p. 4 Theorem 1; v3/v4 withdrawn 24 May and 17 Dec 2026) with NP-hardness for two machines under general budgets, a PTAS, a proof that every permutation is an $m$-approximation (Theorem 8), exact ratio $2$ for three Johnson heuristics (`J-nom`, `J-box`, `J-top`, Lemma 18), and the dual-threshold Johnson heuristic (DTJ, §4.3). Their Remark 19 gives a 7-job non-exactness example ($\Gamma = (4,2)$, $\mathrm{OPT} = 181$, DTJ $= 241$, ratio $\approx 1.3315$, which depends on tie-breaking: index tie-breaking gives $241$, favorable Johnson ties give $218/181 \approx 1.2044$, and $W$ overlaps $N(t)$ on $2/42$ pairs of $Q'$), and Section 6 asks whether DTJ's factor-2 guarantee can be strictly below $2$.

Our package resolves this question for **unit budgets** $\Gamma = (1, 1)$ by proving DTJ's exact tight worst-case ratio is **$3/2$** under every Johnson tie rule (and raises the general-budget lower bound to $3/2$, leaving general $\Gamma$ open inside $[3/2, 2]$). The parametric family $F_{k,m}$ was independently derived by analyzing and generalizing a 6-job structural lead flagged during independent internal review (`review-lead-6job.txt`: $\mathrm{OPT} = 1480$, best-tie $\mathrm{DTJ} = 2130$, ratio $2130/1480 \approx 1.4392$). We also establish unit-budget full-tie minimizer separations, sharp positive-integer-base boundaries, real-threshold separations, integer-base binary/spread-$\le 1$ overlap theorems, and best-tie nominal-minimizer ratio bounds.

## Claims and Evidence

| Claim | Kind | Verification |
|---|---|---|
| `C1` | Negative | Pure Python checker [verification/verify.py](verification/verify.py): 10 separations, 4 overlap controls, 3 model-boundary witnesses, all-12 weight-17 real overlaps, piecewise-affine exact path-line certificate on `continuous.txt` (7 subintervals, min gap $1/2$), `grid`/`ratio`/`ties` family checks, tight DTJ family checks ($k \in \{2,\dots,30\}$, `dtj-tight-k4.txt`, `dtj-tight-distinct-k4.txt`, $F_{50,10000}$, $F_{100,20000}$, $F^{\mathrm{dist}}_{20,4000}$), `review-lead-6job.txt`, 5,000-trial $3/2$ upper-bound stress check, v5 Remark 19 check (`OPT=181`, favorable `218`, index `241`), negative control |
| `C2` | Construction | Exhaustive C++17 census [verification/run_census.py](verification/run_census.py) (`search_census.cpp`, ~1 s) over positive integer base times and nonnegative integer delays: 0 separations in 155,558 multisets below weight 17; 12 in 195,648 at weight 17 (all $n = 3$) |
| `T1` | Theorem | Analytical proof in [paper.md](paper.md#t1) + witness and model-boundary checks |
| `T2` | Theorem | Analytical proof in [paper.md](paper.md#t2) (factor-2 upper bound credited to v5 Theorem 8; $3/2$ upper bound follows from `T3`) + family checks |
| `T3` | Theorem | Analytical proofs in [paper.md](paper.md#t3) establishing DTJ's exact tight ratio **$3/2$** at $\Gamma = (1, 1)$ (universal $3/2$ upper bound + tie-free matching families $F_{k,m}$ and $F^{\mathrm{dist}}_{k,m}$) + exact witness and family checks |

## Verification

Run from this directory:

```sh
python3 verification/verify.py
python3 verification/run_census.py
```

`verify.py` uses Python 3.8+ standard library only (~6 s). `run_census.py` compiles and runs `verification/search_census.cpp` using `c++`/`clang++`/`g++` (`-std=c++17 -O3`) in a temporary directory and deletes all build artifacts afterward (~1–2 s).

## Priority, Authorship, and Limits

- **Discovery date:** 2026-12-29 (`2026-12-30T03:06–03:31Z`); revised against arXiv:2602.22110v5 and expanded with the tight $3/2$ DTJ theorem (`T3`) on 2027-01-01.
- **Authorship:** Produced during Scienceworks autonomous research runs; the tight DTJ family $F_{k,m}$ and matching $3/2$ upper bound were derived on 2027-01-01 following a 6-job lead flagged during independent internal review (`review-lead-6job.txt`, ratio $2130/1480$).
- **Originality status:** To our knowledge (targeted search checked 2027-01-01 against arXiv:2602.22110v5, arXiv API, and web search; Juvin et al. 2023/2025, Levorato et al. 2022/2024, and Ying 2015 as context), no published source establishes these unit-budget full-tie separations, sharp positive-integer-base weight-17 boundary, real-threshold separations, spread-$\le 1$ overlap theorem, best-tie ratio bounds, or the exact tight $3/2$ ratio for DTJ at $\Gamma = (1, 1)$. Dated provisional priority, not a claim of being first.
- **Limits:** Exact tight $3/2$ ratio for DTJ holds for **unit budgets $\Gamma = (1, 1)$**; general-budget DTJ tightness remains open inside $[3/2, 2]$. Weight 17 is sharp only for $Q'$ with positive integer base times (minimum real-threshold weight is unknown in $(17, 31]$). Exact favorable-tie suprema over arbitrary non-Johnson nominal minimizers remain open inside $[4/3, 3/2]$ and $[5/4, 3/2]$. v5's NP-hardness/PTAS proofs were not audited, and full PDFs of Levorato et al. (2022, 2024), Juvin et al. (2025), and Ying (2015) were not re-read. No Lean formalization or empirical workload claim.
