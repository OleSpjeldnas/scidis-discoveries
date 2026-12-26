# Scale-Free Optimality and a 1.576 Lower Bound for Universally Truthful Two-Machine Scheduling

## Abstract

Can a scheduling mechanism exploit the absolute size of reported costs? On two machines, allowing this dependence leaves the infimum of universal guarantees across all job counts unchanged. We compare decisions at different scales by balancing one large job against many small ones. Averaging over nested blocks recovers scale-free threshold rules. A seven-point inequality gives the lower bound $197/125$, and two separate arguments give explicit bounds at fixed job counts.

## 1. Problem, Prior Work, and Contribution

A universally truthful scheduler must make truthful reporting optimal for each realization of its randomness. Truthfulness in expectation requires only optimal expected utility. Li [1] gives a two-machine optimum near 1.506 for the latter condition. Lu [2, Theorem 3] established a many-job lower bound of 1.5625 under scale invariance and conjectured that his bounds extend beyond it. We establish the many-job conclusion by deriving inequalities for scale-free rules from arbitrary universal guarantees. The resulting lower bound falls within 0.01006 of the upper bound in [3].

## 2. Setup, Definitions, and Assumptions

There are two machines and m jobs. Job j costs $x_j$ > 0 on machine one and $y_j$ > 0 on machine two.
A deterministic mechanism maps reports (x, y) to the set A(x, y) of jobs given to machine one and to
two real payments. It is truthful if, for every report of the other machine, reporting its own true
costs maximises each machine's payment minus the total cost of the jobs it receives. A universally
truthful mechanism is a probability law, independent of the reports, over truthful deterministic
mechanisms. For each fixed (x, y) and each set S the event A(x, y) = S is measurable. No
independence across jobs, symmetry, scale invariance, seedwise ratio bound or support condition is
assumed. The makespan is max(x(A), y($A^c$)), and OPT is its minimum over all sets. A mechanism on m
jobs has ratio R if its expected makespan is at most R·OPT at every positive (x, y).

A deterministic mechanism is scale-free if A(cx, cy) = A(x, y) for all c > 0.

Let U be the infimum of the R such that for every m there is a universally truthful mechanism on m
jobs with ratio R. Mechanisms for different m need not be related. Let V be the same infimum when
every deterministic mechanism in the support must also be scale-free.

The uniform theorem uses probability spaces in Lean's first type universe. For T3 and T4 we instead allow nonnegative real reports, require integrable makespans at every profile and require allocation events to be measurable at each fixed positive rational profile. Here $R$ is nonnegative. Restriction to positive reports preserves dominant-strategy incentive compatibility and the comparison with each integral schedule.

## 3. Main Results

<a id="t1"></a>

### T1. Uniform optimality

For positive real costs on two unrelated machines, the infima U and V of uniform expected makespan ratios against integral OPT for universal and scale-free universal truthfulness satisfy U = V and U ≥ 197/125.

<a id="t2"></a>

### T2. Approximation by scale-free rules

If a universally truthful ratio R is achievable for every job count on positive reports, then for every $\epsilon$ > 0 and each job count a scale-free universally truthful law achieves R + $\epsilon$.

<a id="t3"></a>

### T3. Three tests

Under the nonnegative-report assumptions of Section 2, every universal guarantee R for m ≥ 2 satisfies R ≥ (95m−130)/(63(m−1)).

<a id="t4"></a>

### T4. Neighboring scales

Under the nonnegative-report assumptions of Section 2, every universal guarantee R for m ≥ 2 satisfies R ≥ (15501m−30000)/(10000(m−1)).

<a id="c1"></a>

### C1. Consequences for prior bounds

The uniform universal bound exceeds Lu’s many-job threshold of 25/16 and, using Li’s two-machine optimum, strictly separates universal truthfulness from truthfulness in expectation.

## 4. Method, Construction, and Evidence

### Uniform guarantees

For any finite set of ratios we first obtain a distribution over decreasing tables. The following functions describe the two possible orientations of the large job.

For positive $a,b$ and $M,N$ in the unit interval define

$$
c_A(a, b; M, N) = 1 + aM + bN - (1 + b)MN,
$$

$$
c_B(a, b; M, N) = 1 + aM + bN - (1 + a)MN,
$$

$$
c(a, b; M, N)   = \max(c_A, c_B) = 1 + aM + bN - (1 + \min(a, b))MN.
$$

### Step 1. Thresholds for almost every seed

A bound on the expectation gives no uniform bound for a single
seed, so the needed statement is proved here directly.

Restrict reports to positive rationals. For fixed y truthfulness of machine one gives a price $P_y$(S)
for each set S that occurs, and A(x, y) maximises $P_y$(S) − x(S).

*Every set occurs.* Fix y and S. Let x be 1/n on S and n off S, and let z be y/2 on S and 1/n off S.
At (x, z) the optimum is at most m/n, while any outcome other than S costs at least a positive constant,
so the outcome is S except with probability O(1/n). At (x, y) the optimum is bounded, so the outcome is
contained in S except with probability O(1/n). If both hold, truthfulness of machine two between z and
y forces the outcome at (x, y) to be S. Letting n grow, almost surely S occurs at y. This holds for all
rational y and all S simultaneously, off a null set.

Hence $D_y$(S, j) = $P_y$(S $\cup$ j) − $P_y$(S), for j not in S, is defined, and it is positive because j is
received at some positive cost.

*Small prices.* At x = $\delta$, y = $\eta$ (all coordinates) the outcome is empty except with probability
at most Rm$\eta$/$\delta$. When it is empty, $P_y$(W) − $P_y$($\emptyset$) ≤ $\delta$|W| for all W, and since $P_y$ is increasing,
$D_y$(S, j) ≤ $\delta$m for all S, j. So almost surely for every e > 0 some y has all $D_y$(S, j) ≤ e.

*Order.* If $y_j$ < $z_j$ then $D_y$(S, j) ≤ $D_z$(S, j), whatever the other coordinates are. Take w larger than
both on S, smaller than both off S $\cup$ j, with $w_j$ strictly between. To isolate the marginal, set first-machine costs on S below every marginal in the three menus and those outside S and j above every marginal. Vary the remaining rational cost arbitrarily close to the price difference from either side. An outcome S $\cup$ j at y persists
at w by truthfulness of machine two, because costs rise on jobs it does not have and fall on jobs it has.
This gives $D_y$(S, j) ≤ $D_w$(S, j). An outcome S at z persists at w, which gives $D_w$(S, j) ≤ $D_z$(S, j).

*Independence of S.* For k $\ne$ j not in S,

$$
D_w(S \cup  k, j) + D_w(S, k) = D_w(S \cup  j, k) + D_w(S, j).
$$

Choose $w_j$ strictly between $y_j$ and $z_j$ and $w_k$ below the k-th coordinate of a vector with prices at
most e. The two k-terms lie in [0, e]. With the order property, $D_y$(S, j) ≤ $D_z$(S $\cup$ k, j) + e and
$D_y$(S $\cup$ k, j) ≤ $D_z$(S, j) + e. Let e $\to$ 0 and induct: if $y_j$ < $z_j$ then $D_y$(S, j) ≤ $D_z$(S', j) for all S, S'.

Define $T_j$(c) as the supremum of $D_y$(S, j) over S and $y_j$ < c. Let the table give job j to machine one
exactly when $x_j$ < $T_j$($y_j$). Take $x^n$ = x + 1/n and $y^n$ slightly below y, increasing to y. For almost
every seed, A($x^n$, $y^n$) equals the table outcome at (x, y) for all large n. By dominated convergence the
expected makespan of the table at (x, y) is at most R·OPT(x, y).

So from now on, job j's outcome depends only on ($x_j$, $y_j$), and it is decreasing in $x_j$.

### Step 2. One large job and many small ones

Let G be a finite set of positive rationals. Choose an integer N ≥ 2 such that gN and N/g are integers
for all g in G. Level s has scale  $\lambda_s$ = $N^{-s}$. Let $f_j$(s, g) be 1 if the table gives job j to machine one
at costs (g $\lambda_s$,  $\lambda_s$), and 0 otherwise. It is decreasing in g.

Let t < s and g, h in G. Put a = 1/g, b = h.

*Large job first type.* One job has costs (g $\lambda_t$,  $\lambda_t$). Exactly n = g$N^{s-t}$ other jobs have costs
(h $\lambda_s$,  $\lambda_s$). All remaining jobs have costs ($\delta$, $\delta$). The n small jobs have total cost u = g $\lambda_t$ on machine
two, so OPT ≤ u + m$\delta$. Let M indicate that the large job goes to machine two and $N_j$ that small job j goes
to machine one. If M = 0 the load of machine one is at least $u+b\sum_j\lambda_s N_j$. If M = 1 the load of machine
two is at least $au+\sum_j\lambda_s(1-N_j)$. In both cases

$$
\mathrm{makespan} \ge  \sum _j \lambda _s c_A(a, b; M, N_j).
$$

Divide by u and let $\delta$ $\to$ 0: the average over the small jobs j of E $c_A$(a, b; M, $N_j$) is at most R.

*Large job second type.* One job has costs (h $\lambda_t$,  $\lambda_t$) and $N^{s-t}$/g jobs have costs (g $\lambda_s$,  $\lambda_s$). In
the same way, the average over small jobs j of E $c_B$(a, b; $M_j$, N) is at most R, where now $M_j$ refers to
the small jobs and N to the large one.

The makespan bound is linear in the small jobs. This is the point of the construction: the outcome of
the large job at scale  $\lambda_t$ is tested against small jobs at an unrelated scale  $\lambda_s$, for every s > t.

Average over all assignments of the m labels to these roles. With $F_s$(g) the average of $f_j$(s, g) over j,

$$
E c_A(a, b; 1 - F_t(g), F_s(h)) \le  R + (1 + a + b)/m,
$$

$$
E c_B(a, b; 1 - F_s(g), F_t(h)) \le  R + (1 + a + b)/m,       t < s,
$$

where the error is the contribution of coinciding labels.

### Step 3. Dyadic blocks

Use levels 0, ..., $2^I$ − 1. For i ≤ I let $F_{i,u}$ be the average of $F_s$ over the block
u$2^i$ ≤ s < (u+1)$2^i$. The two halves of the parent block (i+1, u) are (i, 2u) and (i, 2u+1).
Put $\Pi$ = $F_{i+1,u}$ and $\delta$ = ($F_{i,2u}$ − $F_{i,2u+1}$)/2, so the halves are $\Pi$ + $\delta$ and $\Pi$ − $\delta$.

Every level in the left half precedes every level in the right half. The inequalities of Step 2 are affine
in each argument, so averaging gives for all i, u

$$
E c_A(a, b; 1 - (\Pi  + \delta )(g), (\Pi  - \delta )(h)) \le  R + (1 + a + b)/m,
$$

$$
E c_B(a, b; 1 - (\Pi  - \delta )(g), (\Pi  + \delta )(h)) \le  R + (1 + a + b)/m.
$$

For fixed g the mean over blocks of $F_{i,u}$(g)² drops by exactly the mean of $\delta$(g)² from level i to i+1. It
starts at most 1 and stays nonnegative. So the sum over i < I and g in G of the mean of E $\delta$(g)² is at most |G|,
and some i has mean at most |G|/I. By |$\delta$| ≤ ($\eta$² + $\delta$²)/(2$\eta$) the mean of E|$\delta$(g)| is then at most $\eta$ as soon as
I ≥ |G|/$\eta$². Since $c_A$ and $c_B$ are Lipschitz on [0, 1]² with constant 2(1 + a + b), replacing the halves by $\Pi$
costs at most 4(1 + a + b)$\eta$.

For a fixed finite grid choose the depth first, then take enough labels for the largest test and the desired collision error. Draw a parent block uniformly at the selected depth and sample the original seed. The parent average has finite range because it averages finitely many bits. The larger orientation depends only on a and b, so the two expectation bounds control the expected maximum.

**Proposition.** For every finite G and $\epsilon$ > 0 there is m such that every universally truthful
mechanism on m jobs with ratio R yields a finitely supported law on decreasing functions F: G $\to$ [0, 1] with

$$
E c(1/g, h; 1 - F(g), F(h)) \le  R + \epsilon    \quad(g,h\in G).
$$

### Step 4. Back to a mechanism

Take G = {$q^k$ : |k| ≤ K}, q > 1 rational, and the law of the Proposition with bound R' = R + $\epsilon$. Given F, draw
independent thresholds $z_1$, ..., $z_m$ in G with P($z_j$ > $q^k$) = F($q^k$) for −K ≤ k < K and $z_j$ ≤ $q^K$, and give job j
to machine one exactly when $x_j$ < $z_j$ $y_j$. For fixed thresholds this is truthful with the usual critical
prices, and it is scale-free. Let $\widetilde F$(r) = P($z_j$ > r | F). It is 1 for r < $q^{-K}$, F($q^k$) on [$q^k$, $q^{k+1}$)
and 0 for r ≥ $q^K$.

*All ratios.* Write $\tau$ = $q^{-K}$. For all real a, b > 0,

$$
E c(a, b; 1 - \widetilde F(1/a), \widetilde F(b)) \le  R' + (q - 1)R' + 2(R' + 1)\tau .
$$

For M, N in [0, 1] both $c_A$ and $c_B$ are nondecreasing in a and in b, and c ≥ aM and c ≥ bN. The grid inequalities
therefore give E g F(g) ≤ R' and E(1 − F(g))/g ≤ R' for every g in G. Replace a first and b second.

- If 1/a lies in a cell [$q^i$, $q^{i+1}$), then $\widetilde F$(1/a) = F($q^i$) and a ≤ $q^{-i}$, so replacing a by $q^{-i}$ does not
  decrease c.
- If 1/a < $\tau$, then $\widetilde F$(1/a) = 1 and c = 1 + bN. With $M_0$ = 1 − F($\tau$) this is at most c(1/$\tau$, b; $M_0$, N) + $M_0$, and
  E $M_0$ ≤ R'$\tau$.
- If 1/a ≥ 1/$\tau$, then $\widetilde F$(1/a) = 0. Moving M from 1 − F(1/$\tau$) to 1 raises c($\tau$, b; M, N) by at most $\tau$.
- If b lies in a cell [$q^k$, $q^{k+1}$), then $\widetilde F$(b) = F($q^k$). Replacing b by $q^k$ costs at most (q − 1)$q^k$F($q^k$), whose
  expectation is at most (q − 1)R'.
- If b < $\tau$ or b ≥ 1/$\tau$, the same two arguments with the roles of the machines exchanged cost at most $\tau$ and at most
  F(1/$\tau$), and E F(1/$\tau$) ≤ R'$\tau$.

*All instances.* Let S be optimal at (x, y), with OPT = u. Suppose S and its complement are nonempty, with
$\alpha$ = x(S) ≤ u and $\beta$ = y($S^c$) ≤ u. For i in S let $M_i$ indicate that i goes to machine two and $a_i$ = $y_i$/$x_i$. For
k outside S let $N_k$ indicate that k goes to machine one and $b_k$ = $x_k$/$y_k$. With weights $w_{ik}$ = $x_{i}y_k$/($\alpha \beta$),
which sum to one,

$$
L_1 / u \le  \sum  w_{ik} (1 - M_i + b_kN_k),
$$

$$
L_2 / u \le  \sum  w_{ik} (1 - N_k + a_iM_i).
$$

A maximum of averages is at most the average of the maxima, and
max(1 − M + bN, 1 − N + aM) = c(a, b; M, N) for M, N in {0, 1}. Given F the decisions of i and k are independent, so
the expected makespan is at most u times the bound above. If S is everything, the makespan is at most $\sum$ $x_i$(1 + $a_iM_i$), and 1 + aM = c(a, b; M, 0) is the
value of c at any b ≥ $q^K$, where $\widetilde F$(b) = 0. The case of empty S is symmetric.

Choose the grid error arbitrarily small, then q close to one, then K large enough that $\tau$ is arbitrarily small. This gives ratio R + $\epsilon$' for every $\epsilon$' > 0 and every m, hence V ≤ U.

### Step 5. The number

Let G = {2/3, 5/7, 4/5, 1, 5/4, 7/5, 3/2}, listed as $g_0$ < ... < $g_6$. The weights in
`verification/certificate.json` are nonnegative and sum to one, and for all 1 ≥ $F_0$ ≥ ... ≥ $F_6$ ≥ 0

$$
\sum  w_{ik} c(1/g_i, g_k; 1 - F_i, F_k) \ge  197/125.
$$

In the simplex coordinates $p_0$ = 1 − $F_0$, $p_r$ = $F_{r-1}$ − $F_r$, $p_7$ = $F_6$ the difference of the two sides is a
quadratic form equal to a positive definite form plus (9/200)$p_3p_4$. All entries are rational and the
decomposition is checked exactly. Taking the expectation over the law of the Proposition gives
197/125 ≤ R + $\epsilon$ for every $\epsilon$ > 0.

For no jobs both loads vanish. The cheapest-machine rule with critical payments witnesses feasibility at ratio two. Its total load is minimal and bounded by twice optimal makespan. Thus the two feasible sets are nonempty. Inclusion gives $U \le V$, and Step 4 gives the reverse inequality by taking arbitrarily small slack for each feasible R. Step 5 supplies a common lower bound, proving T1. For C1, $1.576>1.5625$ and Li's external value [1] is below 1.506. Only the former comparison answers the many-job part of Lu's conjecture.

### Fixed job counts

For the two finite bounds we use the following rational reduction and count distinct labels exactly. Symbols in these arguments are local to each proof.

Write A(x,y) for machine one's bundle. Machine two's two incentive
inequalities imply

$$
(y-z) \cdot  (1_{A(x,z)}-1_{A(x,y)}) \le  0.
$$

For fixed y and desired S choose 0 < k < min y. Set x to a on S and b
elsewhere, with b ≥ k. Set z to k on S and a elsewhere. Consider the sum
of the costs at (x,y) and (x,z) divided respectively by b and k. Its
expectation is at most R sum(y)/b + R m a/k using the empty and S
comparators. This can be arbitrarily small. Almost surely some positive
rational a,b make the sum less than 1. Indeed the indicator of failure
for all tests is dominated by each normalized sum. The countable tests
admit simultaneous measurable versions. Thus A(x,y) $\subseteq$ S and A(x,z) = S.
A proper subset violates the displayed inequality. Intersect over all y,S.

Dominant-strategy incentive compatibility makes the first payment equal for equal bundles at fixed y. Denote it
by P(S,y). Truth selects a maximizer of P(S,y)−x(S). Every marginal
D(S,j,y) = P(S+j,y)−P(S,y) is positive for j outside S by attainment of
S+j. Also, for every rational e > 0 almost surely some y has **all**
marginals ≤ e. Fix x constant a with ma < e and test constant y tending
to zero. The probability of winning any job is at most R m $y_1$/a. Thus
some test gives the empty set. At that menu, comparison with every bundle
bounds its price above by P($\emptyset$,y)+ma, and attainment bounds it below by
P($\emptyset$,y). Intersect over e. These arguments use fixed allocation evaluations
only. Prices and optimizing reports need never be integrated.

### One-sided reduction

If $y_j$ < $z_j$ then D(S,j,y) ≤ D(S,j,z). Otherwise take $x_j$ rational strictly
between the reversed prices. Set all other x entries on S below every
relevant marginal of both menus and those off S above all of them. A
maximizer must be S+j at y and S at z, violating machine two's inequality.

Here is the finite comparison that implements passage to left limits.
For k outside S+j choose $w_j$ strictly between $y_j$ and $z_j$. Choose $w_k$ below
the k-coordinate of a menu with all marginals at most e. By the order just
proved the two k-marginals at w are in (0,e]. The price identity

$$
D(S+k,j,w)-D(S,j,w) = D(S+j,k,w)-D(S,k,w)
$$

bounds the absolute difference by e. Induction on S, inserting w between
the endpoints and taking e arbitrarily small, gives both comparisons
between the empty and S contexts across any strict j-coordinate increase.

Define $T_j$(c) as the supremum of D($\emptyset$,j,w) over $w_j$ < c. This is nondecreasing,
finite by comparison at c, and nonempty for positive c. At reports
(x+t,y/(1+t)) with t = 1/(n+1), any job with $x_j$ < $T_j$($y_j$) eventually has
every marginal above its perturbed cost, by a single witness in the
supremum. For $x_j$ ≥ $T_j$($y_j$), every marginal at the perturbed profile is
at most the supremum by interpolation and strictly below the raised cost.
Hence allocations stabilize to a job-local table at all rational profiles
on one full-measure set. Ties of the original rule can depend on context.

For every real function of a finite bundle the evaluations converge almost
surely and are bounded by its finite maximum absolute value. Dominated
convergence gives integrability of the table observable and convergence of
expectations. For any allocation, original cost is at most 1+t times
perturbed cost, and perturbed cost is at most original cost plus mt.
This transfers every comparator bound to the table. For two active labels
pad every other job on both rows by t. The active cost is unchanged and
bounded by total cost. The comparator increases by at most mt. Send t to zero.

### Proof of T3 by three tests

Write D=(1,1), X=(6/5,1). For each ordered pair of distinct labels the
normalized makespans, in routing order 00,01,10,11 with 1 denoting machine
one, are

| profiles | 00 | 01 | 10 | 11 | weight |
|---|---:|---:|---:|---:|---:|
| DD | 2 | 1 | 1 | 2 | 40 |
| DX | 2 | 6/5 | 1 | 11/5 | 20 |
| XX | 5/3 | 1 | 1 | 2 | 3 |

The split with the first label on machine one costs 1,1,6/5 respectively.
Each weighted sum has expectation at most 63R. The same holds after swapping
both input rows and output machines. For one orientation write d,p for
the **counts** sent to machine one on D,X. Summing over all ordered pairs,
including formal repeats, gives exactly

$$
95m^2 - 20m(d-m/2) + 5(4(d-m/2)+p)^2.
$$

The two orientations have complementary D counts. Adding cancels the
linear term. Replace each diagonal by its upper bound 130. Integration
yields 190m² ≤ 2m(130+63(m−1)R), as asserted. No symmetry of the law
or independence across labels was used.

### Proof of T4 by neighboring scales

Apply the same one-sided reduction and padding argument.

Use the table at an arbitrary rational scale y with x=3y/4, z=4y/3.
For job i let its bits D, P, U be indicators of machine one at cost
pairs (y,y), (z,y), (y,x). In the reverse orientation swap the two
coordinates of each pair and use the indicator of machine two.
Let d,p,u be the counts in the first orientation and m−d,q,v in the
reverse. Monotonicity of the table in both arguments gives

$$
0 \le  p,u \le  d,     0 \le  q,v \le  m-d.
$$

Crucially p,q are the next scale's u,v. Equality of the current and next
counts is neither needed nor assumed.

For each ordered pair i,j of different labels in either orientation use
these three profiles and divide by the cost of the indicated split.
The last column is a lower bound on the normalized makespan, with bits
of i,j as arguments. The first and third formulas are equalities.

| i | j | split (machine one job, cost) | polynomial | weight |
|---|---|---|---|---|
| (z,y) | (y,y) | j, y | A(P,D)=2−2P/3−D+2PD | 1152 |
| (z,y) | (2z,z) | i, z | B(P)=7/4−3P/4 | 780 |
| (z,y) | (y,x) | j, y | C(P,U)=7/4−5P/12−3U/4+7PU/4 | 48 |

The reverse orientation also swaps the comparator. In order 00,01,10,11
the costs are (2,1,4/3,7/3), (7/4,2,1,3), (7/4,1,4/3,7/3).
All three polynomials are bounded above by 3 on binary arguments. Include
formal repeats i=j when summing the polynomials over labels. After summing
over both orientations we obtain

$$
G = 6354m^2 + 1152(2d-m)(p-q) - 221m(p+q) - 36m(u+v) + 84(pu+qv).
$$

Replacing every diagonal score by 5940 per orientation only increases G.
The resulting charge has expectation at most 3960m(3+(m−1)R).

### Rational certificate

Put L=3960·15501/10000, b=7m/25, H(p,q)=max(0,min(p,q)−b) and
$\Phi$(p,q)=204m H(p,q)−36m(p+q). We claim

$$
G + \Phi (p,q) - \Phi (u,v) \ge  Lm^2.
$$

Swap orientations if needed to take t=2d−m ≥ 0 and e=m−d=(m−t)/2.
Set w=min(u,v) in [0,e]. The interaction is at least 84w(p+q).
After subtracting Lm² it therefore suffices to bound below by zero

$$
(6354-L)m^2 + 1152t(p-q) + (84w-257m)(p+q) + 204Z
$$

with Z=m(H(p,q)−max(0,w−b)). The minimum over w is bounded below by
the smaller of the values at w=0 and w=e, using e−b even when negative
in place of max(0,e−b) for the second value. Indeed for w≤b use w=0.
For w>b the expression is affine and either decreases to e or is bounded
below by its value at b, itself no smaller than the value at zero.

Increasing q to e does not increase this expression. The hinge has
slope at most one and 84w−257m+204m ≤ −11m. For p use three endpoints
0,b,d with outgoing hinge values 0,0,e−b respectively. The last value
can underestimate the true hinge if e<b. On [0,b] this bound follows
by affinity and on [b,d] by concavity of min(p,e)−b, a lower bound
for the hinge. The Lean proof implements these comparisons by signs
of the affine slopes, including all degenerate intervals.

Each endpoint leaves a quadratic a t² + 2r tm + c m². In order of
increasing p, first w=0 then w=e, the exact LDL factors are

| a | r/a | c−r²/a |
|---|---|---|
|576|−895/2304|215683/1152000|
|576|−6247/57600|48204431/5760000|
|1152|−17/384|19619/16000|
|597|−775/2388|411331/1194000|
|597|−767/11940|669211/1194000|
|1152|−7/384|3539/16000|

Thus the six diagonal blocks are positive definite by completing the
square, which proves the claim.

### Removing the boundary terms

Sum along k successive scales starting with x=1 and multiplying by 4/3.
Only the initial and final potentials survive. Each is in [−72m²,204m²].
Hence almost surely the total charge is at least kLm²−276m². Its expectation
is at most k·3960m(3+(m−1)R). This argument integrates only the charges.
Taking arbitrarily large k gives the stated finite bound. Taking arbitrarily
large m gives R ≥ 15501/10000 for every uniform guarantee, hence also for
their greatest lower bound $U_2$. Existence of that infimum is a premise
of the final GLB formulation. In the usual model the class is nonempty
by the cheapest-machine allocation with threshold payments (ratio ≤2 by
total work). No upper bound or optimality is claimed here.

## 5. Limitations and Open Questions

The exact universal ratio remains open in $[1.576,1.58606]$ using [3]. The equality concerns guarantees across job counts. It gives neither equality at a fixed count nor an explicit count at which 1.576 takes effect. Lu's two-job conjecture (1.506) remains outside this result. The reduction concerns two machines and provides no efficient or explicit conversion of an individual mechanism.

Both automated reviewers of the uniform proof and the literature checker belonged to the same model family, with one reviewer also sharing the checker's model. Earlier checks by another family stalled on inaccessible papers. A separate assessment saw only part of the proof through the level tests. The main evidence for correctness is kernel checking. Priority remains provisional because the search covered arXiv:2611.05142 only through its abstract and capped secondary forward citations.

## 6. Provenance, Verification Summary, and References

The three included Lean modules reproduce the uniform reduction and the two finite arguments, with distinct namespaces. The source studies recorded kernel replay and standard axiom checks. The rational certificate has a separate arithmetic replay. The literature comparisons rely on external papers.

### References

1. Yunpeng Li. [Sharp Bounds for Truthful-in-Expectation Scheduling](https://arxiv.org/abs/2611.05134). Abstract.
2. Pinyan Lu. [On 2-Player Randomized Mechanisms for Scheduling](https://api.crossref.org/works/10.1007/978-3-642-10841-9_5). WINE 2009, Theorem 3 and introductory discussion.
3. Xujin Chen, Donglei Du and Luis F. Zuluaga. [Copula-based Randomized Mechanisms for Truthful Scheduling on Two Unrelated Machines](https://arxiv.org/abs/1306.3909). Abstract.
