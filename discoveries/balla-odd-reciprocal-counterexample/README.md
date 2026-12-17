# Infinite Counterexample Family to Balla's Odd-Reciprocal Equiangular Lines Conjecture via Symplectic Generalized Quadrangles

Combinatorics · Spectral Graph Theory · Formal Verification · Research Result · 2026-12-17 · v1.0.0

> For every $m \ge 2$, the bipartite incidence graph of the symplectic generalized quadrangle $W(2^{2m+1})$ yields $n = 2(q+1)(q^2+1)$ equiangular lines at angle $\arccos(1/(2k+1))$ ($k = 2^{m+1} \ge 8$) in dimension $d = n - q(q+1)^2/2$, refuting Balla's odd-reciprocal conjecture (Ge–Liu Conjecture 5.1) for infinitely many $k$. Lean 4 proves the strict violation for every $m \ge 2$; the $4/3$ asymptotic ratio and embedding intervals follow separately from closed-form counts.

## Why this matters

Let $N_\alpha(d)$ be the maximum number of equiangular lines in $\mathbb{R}^d$ with angle $\arccos(\alpha)$. Balla (2025, Conjecture 1.7) conjectured a general upper bound on $N_\alpha(d)$ for all $d \ge 1$ when the spectral radius order is finite, highlighting the odd-reciprocal case $1/\alpha = 2k+1$. After refuting Balla's general conjecture at irrational cosines, Ge and Liu (2026) cited Balla's remark when stating Conjecture 5.1: $N_{1/(2k+1)}(d) \le \max\{\binom{4k^2+4k}{2}, \lfloor(k+1)(d-1)/k\rfloor\}$ for all $k, d \ge 1$. Previously known only for $k = 1, 2$, Conjecture 5.1 fails for infinitely many $k = 2^{m+1}$ ($m \ge 2$), with a gap growing linearly in $d$.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | Strict violation $\mathrm{ballaBound}(k, d) < n$ for all $m \ge 2$, $k = 2^{m+1}$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `C1` | $W(\mathbb{F}_q)$ incidence construction yielding $n$ lines in $\mathbb{R}^d$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `T2` | Infinitude of $k$, $4/3$ ratio to conjectured max, embedding intervals | `analytical-proof` | `MANUAL REVIEW` (+ script) |

## How it works

Set $q = 2^{2m+1}$ and $k = 2^{m+1} = \sqrt{2q}$. The incidence matrix $N$ of $W(q)$ is $(q+1)$-regular on $n = 2(q+1)(q^2+1)$ vertices and satisfies $B = NN^\top = qI + C$ and $B^2 = 2qB + (q+1)J_P$. Its bipartite adjacency $A$ has second eigenvalue $k$ with multiplicity $f = q(q+1)^2/2$, so $G = \frac{2}{2k+1}(kI - A + \tfrac{1}{2}J)$ is PSD of rank at most $d = n - f$. At $m = 2$ ($k = 8$, $\alpha = 1/17$), $n = 67{,}650$ in dimension $d = 50{,}226$ exceeds $\max\{41{,}328, 56{,}503\} = 56{,}503$. See [paper.md](paper.md) for full proofs.

## Scope and limitations

- **Covered $k$ only:** Only $k = 2^{m+1}$ ($m \ge 2$) is covered; all other $k \ge 3$ remain open ($k = 1, 2$ are unaffected).
- **Intermediate regime:** Each $k$ gives one dimension $d$ and embedding interval ($50{,}226 \le d' \le 60{,}134$ for $k=8$); Balla–Bucić still gives the linear bound for sufficiently large $d$.
- **Prior art & formalization boundaries:** Uses classical GQ spectra and Ge–Liu's Lemma 10, with priority from a bounded search. Lean proves `T1` and `C1` (`propext`, `Classical.choice`, `Quot.sound` only, no separate nonvacuity witness); `T2` is proved analytically.

## Verify this result

```bash
python3 tools/verify.py balla-odd-reciprocal-counterexample --publish
```

See [verification/README.md](verification/README.md) for direct Lean commands and [`verification/check_instances.py`](verification/check_instances.py).

## Read further

- [paper.md](paper.md) · [discovery.yaml](discovery.yaml) · [verification/README.md](verification/README.md)

## Citation, provenance, and history

Developed via AI-assisted research and formalization (`review_status: internally-reviewed`: automated Lean checks and blinded internal refereeing; no external reproduction or peer review performed). Manuscript text: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/); verification code: MIT.

```bibtex
@misc{exoweight_balla_odd_reciprocal_counterexample_2026,
  title  = {Infinite Counterexample Family to Balla's Odd-Reciprocal Equiangular Lines Conjecture via Symplectic Generalized Quadrangles},
  author = {Exoweight},
  year   = {2026},
  month  = {12},
  note   = {Exoweight Discoveries, version 1.0.0, published 2026-12-17}
}
```

See [HISTORY.md](../../HISTORY.md) and `status` in [discovery.yaml](discovery.yaml).
