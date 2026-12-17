# Definite Defectives on Kautz–Singleton Matches the Random-Design Achievability Constant

Research result · 2026-12-17 · v1.0.0

## Abstract

Consider noiseless nonadaptive group testing on $N=q^k$ items with a uniformly random $d$-element defective set, fixed integer $k\ge 2$, and $d/q\to\ln 2$. Definite Defectives (DD) recovers the defective set on the explicit Kautz–Singleton design with vanishing error using a sufficient coefficient arbitrarily close to $(1-1/k)/\ln 2$ multiplying $d\log_2 N$. The uniform finite-field bound behind this result is formalized in Lean and holds for any choice of distinct evaluation points. The coefficient matches the published randomized-design achievability benchmark in this regime. The minimum sufficient test count for DD on Kautz–Singleton remains open.

## 1. Problem, Prior Work, and Contribution

Nonadaptive group testing fixes the pools before observing any outcomes. We ask how many pools an explicit polynomial design needs when the defective set is uniform and the decoder is DD.

Johnson, Aldridge, and Scarlett [1] gave an achievability bound for DD on random near-constant-column designs (Theorem 3, preprint originally circulated in 2016). Inan, Kairouz, Wootters, and Özgür [2] established order-optimal probabilistic group testing with the explicit Kautz–Singleton construction (2018 preprint). Tran and Scarlett [3] subsequently proved a sufficient coefficient of $1/\ln 2$ for DD on that explicit design in the admissible regime. They asked whether the smaller randomized-design DD coefficient for fixed sparsity exponents can also be achieved (Theorem 4, Section III-E, and Conclusion of their 2026 preprint).

T1 proves a uniform error and test-count bound for the explicit design. T2 takes its sequence limit and answers the comparison for $\theta=1/k$ at load $d/q\to\ln 2$.

## 2. Setup, Definitions, and Assumptions

Let $F$ be a finite field of size $q$. The item set $I=F^k$ consists of the coefficient vectors of the $N=q^k$ polynomials of degree below $k$, including the zero polynomial. For an injective evaluation map $a$ from $m$ coordinates to $F$, there is one test $(j,v)$ per coordinate $j$ and value $v\in F$. Item $f$ is in test $(j,v)$ exactly when $f(a_j)=v$. There are $T=mq$ tests and each item belongs to exactly $m$ of them.

The defective set $S$ is a uniform $d$-subset of $I$. A test is positive if it contains a member of $S$. An item is a possible defective if every test containing it is positive. DD declares an item if it is a possible defective and some test contains it as the only possible defective. A coordinate is private for $f\in S$ if the test $(j,f(a_j))$ contains no other member of $S$. Write $P_e$ for the probability that the set DD declares differs from $S$. For $0\le d\le N$ this is the number of failing $d$-subsets divided by $\binom Nd$. The formal definition uses total real division and also accepts natural numbers outside the sampling range. The field-size and load conditions imply $d\le N$ for all sufficiently large $q$.

The Lean code represents items as functions from a finite index type to the field, represents tests as pairs of a coordinate and a field value, and takes decidable equality on $F$ as a typeclass. It uses the natural logarithm $\ln$ for load and $\log_2$ for normalized test counts.

## 3. Main Results

<a id="t1"></a>
### T1. Uniform finite-field achievability bound

For every integer $k\ge2$ and real $\varepsilon>0$ there is a rule $m\colon\mathbb N\to\mathbb N$ with the following property. For every real $\delta>0$ there are $Q_0\in\mathbb N$ and $\xi>0$ such that for every finite field $F$ of cardinality $q\ge Q_0$ and every natural number $d$ satisfying $|d/q-\ln 2|\le\xi$,
$$
m(q)\le q,\qquad m(q)q\le \left(\frac{1-1/k}{\ln 2}+\varepsilon\right)d\log_2(q^k).
$$
For every injective evaluation map from $m(q)$ coordinates to $F$, the exact DD error probability on this design is at most $\delta$. The rule is chosen before the error tolerance, and the cutoffs are uniform across fields and injective evaluation maps. This is the statement of `KautzSingletonDD.ks_dd_achievability`.

<a id="t2"></a>
### T2. Asymptotic benchmark comparison

For every fixed integer $k\ge2$ and $\varepsilon>0$, along any sequence of prime powers $q\to\infty$ with $d/q\to\ln 2$, the rule in T1 yields $P_e\to0$ uniformly over injective evaluation maps. Eventually the design uses at most $((1-1/k)/\ln 2+\varepsilon)d\log_2 N$ tests for $N=q^k$. The leading sufficient coefficient equals the random near-constant-column DD coefficient at $\theta=1/k$. At $k=2$ it halves the sufficient coefficient previously proved for DD on the explicit design in [3]. The sequence limit and benchmark comparison are derived analytically in Section 4.4.

## 4. Method, Construction, and Evidence

### 4.1 Reducing DD errors to two events

Every defective is a possible defective. If DD declares an item, the test certifying it is positive and thus contains an actual defective. That defective is a possible defective and must be the declared item, by uniqueness. Thus a failure means some $f\in S$ is undeclared. Every private test of this $f$ must contain another possible defective, which is necessarily outside $S$.

Fix a natural number $r\ge1$ and let $U=(k-1)r$. Either $f$ has fewer than $U$ private coordinates, or at least $r$ distinct nondefective possible defectives agree with $f$ at some coordinate. This follows because each distinct polynomial can mask at most $k-1$ private coordinates because its difference from $f$ has at most $k-1$ roots. The first event forces a set of $m-U+1$ tests of $f$ to be covered by $S\setminus\{f\}$ for $m\ge U$. The second event supplies a set $G$ of $r$ maskers. All tests of these maskers that do not contain $f$ must be covered by $S\setminus\{f\}$.

### 4.2 Uniform coverage estimate

The Lean coverage lemma works with a pool $V$, a uniform $n$-subset, and a set $Y$ of tests. Here $V$ removes $f$ and, when applicable, the maskers $G$ from $I$. Conditional on $f\in S$ and $G\cap S=\varnothing$, deleting $f$ leaves a uniform $(d-1)$-subset of $V$. The probability of the conditioning event is at most $d/N$.

If a test contains at most $b$ items of $V$, and any two tests intersect in at most $c_2$ items, then at most $C=|Y|^2c_2$ items of $V$ belong to two or more tests in $Y$. Condition on the sampled subset of those items. The remaining sampled items come from a smaller pool where the test bins are disjoint. The uniform-subset occupancy inequality bounds the probability of hitting all remaining bins by the product of the individual hit bounds. With $L=|V|-C-n$ and $p'=1-(1-b/L)^n$, each factor is at most $p'$ under the lemma's hypotheses. If the conditioned subset contains $j$ items and each can cover at most $K$ tests in $Y$, at least $|Y|-Kj$ bins remain. Summing over $j$ by the subset counting bound gives a geometric correction. In the notation of `KautzSingletonDD.coverage_bound`, the resulting bound is $(p')^{|Y|}/(1-t)$ where $t=nC/((|V|-n)(p')^K)<1$.

One prescribed evaluation gives $q^{k-1}$ choices for a polynomial, and two evaluations at different coordinates give $q^{k-2}$, by interpolation. Distinct tests at the same coordinate are disjoint. Thus one can take $b=q^{k-1}$ and $c_2=q^{k-2}$. With $n=d-1$ and $|Y|=O(\ln q)$, the multi-test correction tends to zero for fixed $K$ in a sufficiently small load window around $\ln 2$. The agreement bound supplies $K=k-1$ for tests of $f$, and $K=(k-1)r$ for tests of $G$.

### 4.3 Applying the estimate and setting the test budget

Choose a small fixed $s>0$ depending on $k$ and $\varepsilon$. Put $\lambda=\ln 2+s$, $p_*=1-e^{-\lambda}$, $r=\lceil 2/s\rceil$, and
$$
m(q)=\left\lceil\frac{(k-1+s)\ln q}{\ln(1/p_*)}\right\rceil.
$$
The proof uses $\xi=s/4$ and takes $q$ large enough to bound $p'$ by $p_*$ and $1/(1-t)$ by $2$ in each coverage application. The condition on $d/q$ supplies the lower and upper bounds on $n$ for these estimates.

For the first event there are at most $m^U$ choices of the nonprivate coordinates of $f$. The coverage bound contributes a multiple of $p_*^m$, with a factor depending only on $U$ for the missing coordinates. For the second event there are at most $(m q^{k-1})^r$ choices of $G$. The union of masker tests not containing $f$ has at least $rm-B$ tests, where $B=(r+r^2)(k-1)$ bounds the loss to agreements with $f$ and intersections between masker test collections. Coverage contributes a multiple of $p_*^{rm}$. In both events the factor $d/N$ from conditioning, summed over $N$ choices of $f$, gives $d$. For fixed $k,s$ the two contributions are bounded up to constant factors by
$$
d\,m^U p_*^m
\qquad\text{and}\qquad
d\,(m q^{k-1}p_*^m)^r.
$$
Since $p_*^m\le q^{-(k-1+s)}$, $d=O(q)$, and $sr\ge2$, both bounds vanish, even with the powers of $\ln q$ from $m$. These estimates are uniform over the evaluation points.

As $s\downarrow0$, $\ln(1/p_*)\to\ln 2$ and the coefficient of $\ln q$ in $m(q)$ tends to $(k-1)/\ln 2$. The proof first fixes $s$ small enough to absorb the worst-case lower load $\ln 2-s/4$ and leave room beneath the budget with slack $\varepsilon$. It then takes $q$ large enough to absorb the ceiling and make the uniform error at most $\delta$. The root Lean module proves the explicit inequalities in this argument and supplies the rule used in T1.

### 4.4 Asymptotic comparison (T2)

Fix $k$ and $\varepsilon$ and take the rule from T1. Given any $\delta>0$, use its cutoffs $Q_0,\xi$. Along the specified sequence, both $q\ge Q_0$ and $|d/q-\ln 2|\le\xi$ hold eventually. T1 then supplies the budget inequality and bounds every evaluation map's error by $\delta$. Since $\delta$ is arbitrary, the supremum of the errors tends to zero. Injective maps exist eventually by $m(q)\le q$.

Here $d=\Theta(q)=\Theta(N^{1/k})$. For $d=\Theta(N^\theta)$, $\log_2 d=\theta\log_2 N+O(1)$ and $\log_2(N/d)=(1-\theta)\log_2 N+O(1)$. Theorem 3 of [1] gives a sufficient test count for the near-constant-column design of $(1+\eta)d\max\{\log_2(N/d),\log_2 d\}/\ln 2$ for fixed $\eta>0$. Taking arbitrarily small positive slack gives the leading sufficient coefficient $\max\{\theta,1-\theta\}/\ln 2$. At $\theta=1/k\le1/2$ this equals $(1-1/k)/\ln 2$. Comparing with the coefficient $1/\ln 2$ in [3] gives the factor $1-1/k$, which equals $1/2$ for $k=2$.

## 5. Limitations and Open Questions

- The bound is sufficient for Kautz–Singleton with DD under noiseless, uniform-defective sampling at $d/q\to\ln 2$. It covers only the discrete exponents $1/k$ for fixed integers $k\ge2$. A matching Kautz–Singleton converse, other loads, growing $k$, other sparsity exponents, and other decoders are outside the result. The randomized benchmark is an achievability result for its own ensemble.
- Small slack can require very large $q$. The proof's cutoffs are existential in T1, and the error estimates carry powers of $\ln q$ whose exponents grow as the slack decreases. The original finite-field simulations at $k=2,3$ served as qualitative checks. They provide no estimate of the asymptotic threshold or uniform comparison of finite-size performance.
- The assessment summary omitted the definition chain for DD, test membership, and polynomial evaluation. The public sources expose those definitions directly. The original automated checks did not configure a separate witness for the hypotheses. An elementary example of an admissible sequence is $q=2^j$ and $d=\lfloor q\ln 2\rfloor$ as $j\to\infty$.
- The cited question comes from a recent preprint. The forward-citation search had limited secondary-source coverage, leaving priority subject to concurrent or subsequent work.

## 6. Provenance, Verification Summary, and References

The research and formalization were AI-assisted. The original Lean sources passed clean-room kernel replay and an axiom audit of the end-to-end theorem and ten supporting declarations. Two internal AI-assisted reviews from different model families cleared the result within the stated scope. The [verification guide](verification/README.md) maps the ported declarations to the claims and documents how to audit them. The uniform quantitative statement is the Lean claim. The sequence limit and external benchmark comparison are analytical.

| Claim | Evidence | Evidence location |
| --- | --- | --- |
| T1 | Lean formalization | `KautzSingletonDD.ks_dd_achievability` in [KautzSingletonDD.lean](verification/lean/KautzSingletonDD.lean) |
| T2 | Analytical proof | Section 4.4 |

### References

1. Oliver Johnson, Matthew Aldridge, and Jonathan Scarlett. *Performance of group testing algorithms with near-constant tests-per-item*. [arXiv:1612.07122](https://arxiv.org/abs/1612.07122), originally circulated 2016. [IEEE Transactions on Information Theory](https://doi.org/10.1109/TIT.2018.2861772).
2. Huseyin Inan, Peter Kairouz, Mary Wootters, and Ayfer Özgür. *On the Optimality of the Kautz–Singleton Construction in Probabilistic Group Testing*. [arXiv:1808.01457](https://arxiv.org/abs/1808.01457), originally circulated 2018.
3. Trung-Khang Tran and Jonathan Scarlett. *Improved Constants in the Kautz–Singleton Construction for Probabilistic Group Testing*. [arXiv:2611.25468v2](https://arxiv.org/abs/2611.25468v2), 2026.
