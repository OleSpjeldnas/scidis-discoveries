# Near-Tight Square-Root Round Lower Bound for Parallel Sampling via Exact Counting and Conditional-Marginal Oracles

We prove that the $\widetilde{O}(n^{1/2})$ adaptive round complexity of parallel sampling via autospeculation (Anari, Baronio, Chen, Haqi, Koehler, Li, and Vuong, STOC 2026) is tight up to polylogarithmic factors for general distributions on $\{0,1\}^n$. This improves the unconditional lower bound from $\widetilde{\Omega}(n^{1/3})$ (Anari, Gao, and Rubinstein, STOC 2024; arXiv:2408.09442 v1 PDF, Theorem 33) to $\Omega(\sqrt{n}/\log_2^3 n)$, ruling out any $O(n^{1/2-\delta})$-round approximate sampler in the worst case.

## Claims

- **`T1` (Main Lower Bound).** For every constant $c > 0$ there exist $a_c > 0$ and $n_0(c)$ such that for every $n \ge n_0(c)$, there is a finite-support prior over rational full-support distributions $\mu$ on $\{0,1\}^n$ for which every randomized algorithm making at most $n^c$ exact counting queries (or exact conditional-marginal queries, where every conditioning event has strictly positive probability under $\mu$) per adaptive round and halting within $\lfloor a_c \sqrt{n}/\log_2^3 n \rfloor$ rounds suffers average total-variation error $1 - o(1)$. Hence some fixed $\mu$ in the prior yields $\mathrm{TV}(\mathrm{ALG}^\mu, \mu) > 1/10$, and no $O(n^{1/2-\delta})$-round sampler achieves $\mathrm{TV} \le 1/10$ with failure probability $\le 0.01$.
- **`T2` (Sparse-Cylinder Estimates for Smooth Laws).** For any fixed $\rho \in (0,1/2)$, any $\rho$-smooth full-support distribution $\pi$ on $\{0,1\}^n$, and any linear combination $g$ of $q \ge 1$ cylinder indicators, with $d = O_\rho(\log(q+2))$ and $K = (n+q+2)^{O_\rho(\log(q+2))}$: (i) $\mathbb{E}_\pi[|g|] \le K \max_{|u|\le d}|\mathbb{E}_\pi[g[u]]|$; and (ii) there exists a nonnegative linear combination $P$ of at most $K$ cylinders (list independent of $\pi$ and row coefficients; coefficients independent of $\pi$) with $|g| \le P$ pointwise and $\mathbb{E}_\pi[P] \le K \mathbb{E}_\pi[|g|]$.
- **`T3` (Weak-Bias, Superpolynomial-Query, and Independent-Noise Tradeoff).** There is a universal $a > 0$ such that for $z \in (0,1/2]$, $N \ge 1$, and $L = \lceil\log_2(n(N+1))\rceil$ with $z\sqrt{n}/L^3 \to \infty$, $\lfloor az\sqrt{n}/L^3\rfloor$ rounds with at most $N$ exact counting, conditional-marginal, or linear cylinder-sum queries per round suffer average TV error $1 - o(1)$ even when every one-site conditional bias is at most $z$ and $\mu = K_{1/2-z}\tau$ lies in the image of a binary symmetric channel at flip rate $1/2 - z$.
- **`T4` (Linear Hamming Separation).** Under the same priors as `T1` (resp. `T3`), every coupling between the algorithm output and a true target draw places Hamming distance above $n/1000$ (resp. $zn/2000$) with probability $1 - o(1)$ on average.

## Proof Overview

The full proof in [paper.md](paper.md) proceeds in four steps: (1) proving `T2` via a common-refresh coupled Gibbs sweep and majority-split monomial projection; (2) constructing a hidden-graph clique law $\nu$ under constant-rate noise and proving an adaptive fragment-sampling observation lemma that hides cliques of size $p/3$ through $\lfloor p/(10D)\rfloor$ rounds; (3) perturbing $\nu$ by a single random Gaussian combination of low-order overwrites and simulating exact batched counts via adaptive triangular whitening and finite rational lattice discretization (establishing `T1`, `T3`, and `T4`).

## Verification and Scope

Run `python3 verification/identities.py` (Python 3 standard library only). The script verifies exact finite algebraic and combinatorial identities (`394` projection classes, `92` coupled-sweep states, `2800` fragment splits, `81` inverse-channel cases, exact rational constant inequalities including $H_2(1/16) < 1/2$, and a $2\times 2$ Schur complement). There is no Lean 4 formalization; full validity rests on analytical proof review. As of `2027-01-01`, to our knowledge based on targeted literature searches, these bounds are new; priority remains provisional. The optimal polylogarithmic exponent remains open.

## Citation

```bibtex
@misc{scidis2027parallelsampling,
  title  = {Near-Tight Square-Root Round Lower Bound for Parallel Sampling via Exact Counting and Conditional-Marginal Oracles},
  author = {{scidis}},
  year   = {2027},
  month  = jan,
  note   = {scidis-discoveries package \texttt{parallel-sampling-sqrt-n-round-lower-bound}, v1.0.0}
}
```
