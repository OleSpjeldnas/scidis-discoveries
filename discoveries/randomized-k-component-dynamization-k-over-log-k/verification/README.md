# Verification

Verification instructions and check inventory for `randomized-k-component-dynamization-k-over-log-k`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py randomized-k-component-dynamization-k-over-log-k --publish
```

To run the auxiliary regression checks directly (from `discoveries/randomized-k-component-dynamization-k-over-log-k/`):

```bash
python3 verification/verify_k_comp_sublinear.py
```

The script takes a few seconds, prints a summary and exits with status 1 on any failed check. It writes no files.

## Requirements

- Python 3.10 or later. The script uses the standard library only (`fractions`, `math`, `random`).
- `PyYAML` for `tools/verify.py`.

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | `analytical-proof` | Section 4 of [`../paper.md`](../paper.md); auxiliary `python3 verification/verify_k_comp_sublinear.py` | `MANUAL REVIEW` (auxiliary checks must pass and print the summary lines listed in `discovery.yaml`) |

The auxiliary script has six blocks:

| Block | Arithmetic | What it checks | Paper step |
| :--- | :--- | :--- | :--- |
| 1 | exact (`Fraction`) | DP equals a brute force over a cover family containing all partitions (20 vectors, $n=4$, $k\le3$); quadrangle inequality for all index quadruples (60 vectors, $n=9$, $j\le4$) | Lemmas 1(4), 2 |
| 2 | floating point | Random-shift identity integrated over all breakpoints of $\theta$ (75 instances) | Lemma 4 |
| 3 | floating point | Closed-form ODE, primal at most $c_j$ times dual, dual load at most $W_{\mathrm{ep}}$ (160 epochs) | Lemmas 3, 5 |
| 4 | floating point | Simulation of $\mathcal{A}_k$, $k\in\{2,3,4\}$: valid covers, empirical mean below $c(k)\,\mathrm{OPT}_k$ (4,200 steps) | Proposition 1 |
| 5 | floating point | $\beta_j\le1/(4k^2-1)$ and $c_k+a_k\le U(k)$ for $k\le500$; $U(k)$ up to $10^9$ | Section 4.10 |
| 6 | floating point | First $k$ with $c_k+a_k<k$ (166) and with $U(k)<k$ (352), scanning $k\le5000$ | Section 5, item 1 |

## How to inspect the evidence

- **Proof.** The argument is Sections 4.1 to 4.10 of the paper. The key steps are Fact R (restriction), Lemma 2 (quadrangle inequality), Lemma 4 (the shift probabilities $p_t(a)$ and summation by parts), Lemma 5 Step 2 (the dual packing integral $\ln((1+\beta_j)/\beta_j) = c_{j-1}/\gamma$) and Lemma 6 (the boundary probability $\min(1,\log_\gamma(W_t/W_{t-1}))$). The newest-first optimality of offline solutions is cited from Mathieu et al., Theorem 4.1.
- **Script.** `opt_k_dp_exact` and `brute_force_opt_k_exact` implement the interval optimum and a brute-force optimum over covers built by adding, in a fixed order, sets that each cover a new item. That family contains every partition into at most $k$ sets (so every newest-first solution) but not every cover, so agreement with the optimum over all covers rests on Mathieu et al., Theorem 4.1. `exact_ode_step` is the piecewise closed-form solution of ODE (1). `RecursiveAlgorithmAj` simulates the algorithm. `params_for_k`, `recurrence_value` and `closed_form_U` evaluate $c_k$, $a_k$ and $U(k)$. All checks go through `check`, which `python -O` does not disable.
- **Expected output.** `discovery.yaml` asserts the count lines of blocks 1 to 4, the two crossover lines of block 6 and `ALL_CHECKS_PASSED=true`.

## Scope and limitations

- The theorem is a universal statement over all $k$, $n$ and weights. It rests on the written proof, which is not machine-checked. Blinded internal review covered an earlier draft; Section 6.1 of the paper lists the later passages, including the block-6 crossover scan, that were not re-reviewed. The script checks no infinite domain and is not part of the proof.
- Blocks 2 to 6 use binary64 floating point. The simulator in block 4 uses tolerance cutoffs: it skips the update (1) when its coefficient falls below $10^{-30}$, and it fails with an overflow error for weights near $10^{308}$. It therefore departs from the exact-arithmetic algorithm at extreme weights.
- Block 3 uses ad hoc parameters rather than those of the theorem, and its final comparison is with a standalone epoch optimum rather than with the time slice of a global optimum used in Lemma 5.
- Block 4 covers only $k\le4$, where $c(k)>k$, so it says nothing about sublinearity. Its input format has no empty batches (one weight per step), and its harness would divide by zero on an all-zero instance, where $\mathrm{OPT}_k=0$.
- The crossover values of block 6 are numerical and cover $k\le5000$ only.
- The check does not establish novelty, which rests on a literature screen up to the publication date.
