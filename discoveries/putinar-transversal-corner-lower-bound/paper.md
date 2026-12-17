# Putinar Degree Lower Bound Ω(ε^{-1/4}) for g₁g₂ + ε at Transversal Corners

Research result · 2026-12-17 · v1.0.0

## Abstract

Let $g_1,\dots,g_{m+2}$ be real polynomials in $n$ variables, and let $z$ be a transversal corner: $g_1(z)=g_2(z)=0$, the gradients $\nabla g_1(z),\nabla g_2(z)$ are linearly independent, and $g_j(z)>0$ for $j\ge3$. We prove that there are constants $c,\varepsilon_0>0$, depending on $(g,z)$, such that every certificate $g_1g_2+\varepsilon=\sigma_0+\sum_i\sigma_i g_i$ with sums of squares $\sigma_i$ and all summands of degree at most $d$ has $d\ge c\,\varepsilon^{-1/4}$ whenever $0<\varepsilon<\varepsilon_0$. This is the lower half of Conjecture 2 of Baldi and Kočvara. The proof is formalized in Lean 4 with Mathlib and needs no Archimedean hypothesis. For Archimedean quadratic modules, a written transfer argument combines it with the upper bound of Blomenhofer et al. to give the rate $\Theta(\varepsilon^{-1/4})$.

## 1. Problem, Prior Work, and Contribution

For polynomials $g=(g_1,\dots,g_m)$, the truncated quadratic module $Q_d(g)$ consists of all $\sigma_0+\sum_i\sigma_i g_i$ with $\sigma_i$ sums of squares, $\deg\sigma_0\le d$ and $\deg(\sigma_i g_i)\le d$. When $Q(g)$ is Archimedean, Putinar's theorem places every polynomial that is strictly positive on $S(g)=\{g_i\ge0\}$ in $Q(g)$. If $g_1g_2\ge0$ on $S(g)$ but $g_1g_2\notin Q(g)$, the degree needed for $g_1g_2+\varepsilon$ must blow up as $\varepsilon\to0^+$. How fast it grows is the question here.

Blomenhofer et al. [2] prove an $O(\varepsilon^{-1/4})$ upper bound under a constraint-qualification hypothesis and an $\Omega(\varepsilon^{-1/4})$ lower bound for the hypercube (their Theorem 2.12). Baldi and Kočvara [1, Section 2.4], using high-precision semidefinite programming experiments, conjecture that the rate $\Theta(\varepsilon^{-1/4})$ holds at every transversal corner. The upper bound part is derived from [2]. The general lower bound was open.

**Contribution.** T1 proves the lower bound at every transversal corner in a local form that needs neither an Archimedean hypothesis nor $n\ge2$ as a separate assumption. T2 records the matching upper bound for Archimedean modules, so the conjectured rate holds.

## 2. Setup, Definitions, and Assumptions

Generators are indexed $g_1,g_2,g_3,\dots,g_{m+2}$. A polynomial is *SOS* if it is a finite sum of squares of real polynomials. $Q_d(g)$ is as above, with total degree. A point $z$ is a *transversal corner* of $g$ if $g_1(z)=g_2(z)=0$, the gradients of $g_1$ and $g_2$ at $z$ are linearly independent, and $g_j(z)>0$ for all $j\ge3$. $Q(g)=\bigcup_dQ_d(g)$ is *Archimedean* if $N-\sum_ix_i^2\in Q(g)$ for some $N$.

The only analytic input is that the $g_j$ are polynomials, so they are $C^2$ near $z$.

## 3. Main Results

<a id="t1"></a>
### T1. Local degree lower bound

For every $n$, every tuple $g$ of polynomials in $n$ variables, and every transversal corner $z$ of $g$, there exist $c>0$ and $\varepsilon_0>0$ such that, for every $\varepsilon\in(0,\varepsilon_0)$ and every $d\in\mathbb N$,
$$g_1g_2+\varepsilon\in Q_d(g)\ \Longrightarrow\ d\ge c\,\varepsilon^{-1/4}.$$
No Archimedean hypothesis is assumed. The Lean theorem is `PutinarCornerLB.localBranchA_holds`. The version with an Archimedean hypothesis and $n\ge2$, `PutinarCornerLB.branchA_holds`, follows immediately. Both depend only on `propext`, `Classical.choice`, and `Quot.sound`.

<a id="t2"></a>
### T2. Tight rate for Archimedean quadratic modules

Let $n\ge2$, let $Q(g)$ be Archimedean, and let $z$ be a transversal corner of $g$. Then the minimal degree $d_\varepsilon$ with $g_1g_2+\varepsilon\in Q_{d_\varepsilon}(g)$ satisfies $d_\varepsilon=\Theta(\varepsilon^{-1/4})$ as $\varepsilon\to0^+$. The certificate exists for each $\varepsilon>0$ by Putinar's theorem, since $g_1g_2+\varepsilon>0$ on $S(g)$ whenever $g_1g_2\ge0$ there.

## 4. Method, Construction, and Evidence

### 4.1 Reduction to a plane (T1)

Choose directions $e_1,e_2$ with $\nabla g_i(z)\cdot e_j=-\delta_{ij}$, which exist by independence of the gradients. Put $G_i(x,y)=g_i(z+xe_1+ye_2)$. A restriction of a polynomial identity to an affine plane does not raise degrees and keeps sums of squares as sums of squares. Taylor's theorem gives $K$ such that $|G_1+x|,|G_2+y|\le K(x^2+y^2)$ in a box of radius $\rho$ around the origin, where also $G_j>0$ for $j\ge3$. A certificate of $g_1g_2+\varepsilon$ becomes a planar identity $G_1G_2+\varepsilon=s_0+s_1G_1+s_2G_2+\sum_{j\ge3}s_jG_j$.

### 4.2 Choice of scales and the lower bound at an outside point

Wherever $G_2\ge0$ in the box, the terms $s_0$, $s_2G_2$ and $s_jG_j$ ($j\ge3$) are nonnegative, so the identity gives $s_1G_1\le G_1G_2+\varepsilon$. Put $r=\max(d,1)$, $q=\rho^2/(10^6r)$ and $a=q^2$, and assume $10^6\varepsilon\le a^2$. At the outside point $(a,-a)$ one has $G_1\le-3a/4$ and $G_2\ge3a/4$. Dividing the inequality by the negative number $G_1$ then forces $s_1(a,-a)\ge a/2$.

### 4.3 Univariate and damped Markov bounds

Take a scalar projection $\Phi$ of a Gram representation of $s_1$, so that $\Phi^2\le s_1$ and $\Phi(a,-a)^2=s_1(a,-a)$. On every line, $\Phi$ restricts to a polynomial of degree at most $r$, so Markov-type inequalities control its derivative and its increments. Along the diagonal $(-t,-t)$, both $G_i$ lie in $[3t/4,5t/4]$, and the certificate inequality bounds $s_1(-t,-t)\le a+2t$ for $t\in[3a,\rho]$. Along the tilted chord $u\mapsto(a-u,-a-u/2)$ it gives $s_1\le2a+2u$ for $u\in[4a,\rho]$. A Fejér-kernel damping, with $D(u)=Q_m(1-2u/\lambda)/m^2$, $D(0)=1$, $0\le D\le1$ and $uD(u)\le\lambda/m^2$, converts the derivative bound along the diagonal into a bound on $s_1$ at the corner. Increment bounds along the two segments, which meet at $(-3a,-3a)$, carry the upper bound back to $(a,-a)$ and give $\Phi(a,-a)^2<a/2$. This contradicts Section 4.2 unless $\varepsilon r^4>c_*$, where $c_*=(\rho^2/10^6)^4/10^6$ and $\rho=\min(\rho_0,1/(8K),1)$ with $\rho_0$ the radius of the positivity box. Hence $d\ge c\,\varepsilon^{-1/4}$ with $c=c_*^{1/4}$ and $\varepsilon_0=c_*$.

### 4.4 Formalization (T1)

The Lean sources in [verification/lean](verification/lean/) follow this plan: `QUnivariate` (Markov bounds and Chebyshev extension), `QDamping` (the Fejér kernel and damped Markov bounds), `QPlanar` (the planar contradiction), `QReduction` (restriction to the plane, Taylor bound, dual directions), `QStatement` (definitions and the two statements), and `QMain` (the theorems). The proof imports Markov-type lemmas from the Lucas-Slot `OptimalConvergenceRates` Lean package [3].

### 4.5 Upper bound and transfer (T2)

Theorem 2.19 of [2] assumes the linear independence constraint qualification at every feasible point, so it cannot be applied to $g$ directly, where independence is assumed only at $z$. We transfer it as follows.

1. In $\mathbb R^2$, consider $f=uv+\varepsilon$ on the quarter-disk with generators $u$, $v$, $R-u^2-v^2$. The qualification holds everywhere, so [2] gives a certificate of degree at most $C\varepsilon^{-1/4}$ with constants independent of $\varepsilon$.
2. Since $Q(g)$ is Archimedean, there is a fixed certificate $R-g_1^2-g_2^2=\tau_0+\sum_j\tau_jg_j$ of degree $D_0$, for a large enough $R$.
3. Substitute $u=g_1$ and $v=g_2$. A square in $(u,v)$ becomes a square in $g$. The terms $\sigma_1(g_1,g_2)g_1$ and $\sigma_2(g_1,g_2)g_2$ lie in $Q(g)$. The term $\sigma_3(g_1,g_2)(R-g_1^2-g_2^2)$ equals $\sigma_3(g_1,g_2)(\tau_0+\sum_j\tau_jg_j)$, a sum of products of squares with generators. Hence $g_1g_2+\varepsilon\in Q(g)$.
4. With $k=\max(\deg g_1,\deg g_2)$ the degree is at most $kC\varepsilon^{-1/4}+D_0=O(\varepsilon^{-1/4})$.

Together with T1, $d_\varepsilon=\Theta(\varepsilon^{-1/4})$. This argument is written out and checked by review, but it is not formalized in Lean and has not been independently refereed.

### 4.6 Necessity of the hypotheses

Taking $g_1=g_2=x$ violates independence, and then $g_1g_2=x^2$ is already a square, so a bounded-degree certificate exists. Taking $g_3=xy$ at the origin violates positivity of $g_3(z)$. Then $g_1g_2=g_3$ lies in $Q_2(g)$ when $g_1=x$, $g_2=y$. Each hypothesis of T1 therefore cannot be dropped.

## 5. Limitations and Open Questions

- The constants $c$ and $\varepsilon_0$ are tiny, are not optimized, and depend on $(g,z)$. T1 is an asymptotic statement, and the proof gives no useful finite-size bound.
- The tight $\Theta(\varepsilon^{-1/4})$ rate in T2 holds only for Archimedean $Q(g)$, and its upper half rests on the cited theorem plus the written transfer argument. T1 bounds the degree of any certificate that exists. It does not assert existence when $Q(g)$ is not Archimedean.
- Only the product form $g_1g_2+\varepsilon$ is treated. Other targets, such as $g_1^ag_2^b+\varepsilon$ or corners of more than two constraints, are not covered.
- The Lean proof depends on lemmas imported from an external package [3] at a pinned revision, and the local workspace uses Lean 4.35.0 with its own Mathlib pin.
- The question comes from a recent preprint, and the forward-citation search was partial. Concurrent or subsequent work could affect priority.

## 6. Provenance, Verification Summary, and References

The Lean formalization executed a supplied proof outline, and the argument was AI-assisted. The original sources passed an offline clean-room kernel replay with `leanchecker` on Lean 4.35.0 and an axiom audit. The study also received a prior-art challenge and two internal AI-assisted blind referee reviews from different model families, which found no blocking defects. The [verification guide](verification/README.md) explains how to rebuild and audit the Lean evidence.

| Claim | Evidence | Evidence location |
| --- | --- | --- |
| T1 | Lean formalization | `PutinarCornerLB.localBranchA_holds` in [QMain.lean](verification/lean/PutinarCornerLB/QMain.lean) |
| T2 | Analytical proof | Section 4.5 |

### References

1. Baldi and Kočvara. *Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*. [arXiv:2612.07255v1](https://arxiv.org/abs/2612.07255v1), 2026.
2. Blomenhofer, Gribling, Henrion, Korda, Kumar, Magron, Slot, Vargas, and Vera. *Optimal degree bounds for sum-of-squares representations*. [arXiv:2610.24638](https://arxiv.org/abs/2610.24638), 2026.
3. Lucas Slot. *OptimalConvergenceRates*, a Lean 4 library, Apache-2.0, pinned at revision `f1bdf2466c1816f1036275d10931b73e04b359bb`. [GitHub repository](https://github.com/Lucas-Slot/OptimalConvergenceRates).
