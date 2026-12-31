# A density criterion and recursive annular resampling for random-cluster slabs

30 December 2026

## 1. Abstract

We prove equality of the wired bulk and free two-dimensional slab thresholds. A deficit in the density of sites reaching the boundary forces a free two-point estimate through the conditional law of the unexplored components. A sharp-threshold argument amplifies this estimate into free connections over a distance larger than the density scale. We use these connections in a recursive resampling of concentric annuli. Each update has a bounded cost in expected crossing count, measured using the crossings of its two unchanged side annuli. The last step transfers an expected deletion distance to free boundary conditions and constructs paths in a finite square array, including its boundary.

## 2. Model and thresholds

For the nearest-neighbor graph induced by a finite region $\Lambda$, let
$o(\omega)$ and $c(\omega)$ count open and closed edges. Write $k^\xi_\Lambda(\omega)$
for the number of connected components after the boundary identifications $\xi$,
including isolated vertices. The normalizing constant $Z^\xi_{\Lambda,p,q}$
makes the following weights sum to one.

$$
\phi^\xi_{\Lambda,p,q}(\omega)
= (Z^\xi_{\Lambda,p,q})^{-1} p^{o(\omega)} (1-p)^{c(\omega)}
q^{k^\xi_\Lambda(\omega)}.
$$

Free boundary conditions ($0$) identify no vertices. Wired boundary conditions
($1$) identify all boundary vertices. Write $\phi^1_{p,q}$ for the infinite
wired limit on $\mathbb Z^d$. The bulk threshold is

$$
p_c(q,d) = \inf\{p\in[0,1]:\phi^1_{p,q}(0\leftrightarrow\infty)>0\}.
$$

For integers $L\ge0$ and $N\ge1$ set
$S(L,N)=\{-L,\ldots,L\}^{d-2}\times\{-N,\ldots,N\}^2$.
The thickness is chosen once, before taking either infimum below.

$$
\widehat p_c(q,d) = \inf\left\{p\in[0,1]:
\exists L\in\mathbb Z_{\ge0},\quad
\inf_{N\ge1}\inf_{x\in S(L,N)}
\phi^0_{S(L,N),p,q}(0\leftrightarrow x)>0\right\}.
$$

Let $B_k=[-k,k]^d\cap\mathbb Z^d$. In the wired infinite-volume law,
$G_k$ is the maximum number of pairwise edge-disjoint open paths from
$B_k$ to infinity and $\mathbb E_p$ denotes expectation.

## 3. Claims

### T1

For every real q ≥ 1 and integer d ≥ 3, the nearest-neighbor random-cluster model on ℤᵈ satisfies p̂_c(q,d) = p_c(q,d), where p̂_c uses free boundary conditions φ⁰ on two-dimensional slabs S(L,N) and p_c uses the wired infinite-volume law φ¹.

### C1

For every real q ≥ 1, integer d ≥ 3 and p ∈ (p_c(q,d), 1], there is a constant c(p,q,d) > 0 such that E_p G_k ≥ c(p,q,d) k^(d−2) for all sufficiently large integers k, where G_k is the maximum number of edge-disjoint open paths from B_k to infinity under φ¹.

## 4. Proof

The section, lemma and equation numbers below follow the typeset manuscript.

### 1. Statement and preliminaries

Consider nearest-neighbour edges in $\mathbb Z^d$. Write $B_n=[-n,n]^d\cap\mathbb Z^d$, taking integer parts of noninteger radii, and $\partial B_n$ for the inner vertex boundary. A box carries its induced edges. For $p\in[0,1]$ on a finite graph with identifications $\xi$ the law $\phi^\xi_{\Lambda,p,q}$ is given by

$$
 \phi^\xi_{\Lambda,p,q}(\omega)=(Z^\xi_{\Lambda,p,q})^{-1}
 p^{o(\omega)}(1-p)^{c(\omega)}q^{k^\xi_{\Lambda}(\omega)},
$$

where $Z^\xi_{\Lambda,p,q}$ normalizes the weights to sum to one. Here $o,c$ count open and closed edges and $k^\xi_{\Lambda}$ counts connected components after identification, including isolated vertices. Write $0,1$ for free and wired boundary conditions (respectively, no boundary identifications and identification of all boundary vertices) and $\phi_p=\phi^1_{p,q}$ for the infinite wired limit, suppressing $q$. Set $\theta(p)=\phi_p(0\leftrightarrow\infty)$ and $p_c=\inf\{p:\theta(p)>0\}$. For integers $L\ge0$, $N\ge1$ let $S(L,N)=([-L,L]^{d-2}\times[-N,N]^2)\cap\mathbb Z^d$, with lattice intersections understood throughout. Define

$$
 \widehat p_c=\inf\{p:\ \exists L,\ \inf_{N\ge1}\inf_{x\in S(L,N)}
       \phi^0_{S(L,N),p,q}(0\leftrightarrow x)>0\}.
$$

**Theorem 1.** **T1.** For every real $q\ge1$ and integer $d\ge3$, the free two-dimensional slab threshold $\widehat p_c(q,d)$ equals the wired bulk threshold $p_c(q,d)$.

**C1.** For the same $q,d$ let $G_k$ be the maximum number of edge-disjoint open paths from $B_k$ to infinity. For each $p>p_c$ there is $c(p,q,d)>0$ such that $\mathbb E_p G_k\ge c(p,q,d)k^{d-2}$ under $\phi_p$ for all sufficiently large integers $k$.

The cases $q=1$ and $q=2$ are due to Grimmett–Marstrand [4] and Bodineau [5] respectively. See also Severo [6] for the FK-Ising case. Duminil-Copin and Tassion [7] treat integer $q\ge2$ on $\mathbb Z^r\times(\mathbb Z/2n\mathbb Z)^{d-r}$ with $d>r\ge3$. Here the two unbounded directions are approximated by finite squares with free boundaries, including their edges and corners.

The direction $\widehat p_c\ge p_c$ follows by domination by the infinite wired law and taking targets tending to infinity. Assume a strict gap for the rest of the proof until the final flow assertion. We work in a compact nondegenerate interval strictly inside the gap. We shorten the interval so that $\theta$ at its right endpoint is at most $1.04$ times its value at the left endpoint. This is possible since $\theta$ is the decreasing limit of continuous finite wired arm probabilities, hence upper semicontinuous. Being nondecreasing, it is therefore right-continuous. Choose the left endpoint first, where $\theta>0$. Constants may depend on the fixed interval, on $d,q$, and on fixed interior parameter choices. Distances are in sup norm. We use $\log$ for the natural logarithm. An arm to radius $n$ is a path to the boundary inside the indicated box. All paths are physical unless the quotient graph is specified.

We use FKG, the domain Markov property, monotonicity in the parameter and boundary partition, free and wired domain comparison, and translation ergodicity of the wired limit [1]. To recall their basis, fixing exterior edges leaves the FK weights with connected exterior vertices identified, by counting components. In particular the conditional open probability is $p$ for already joined endpoints and $p/(p+q(1-p))$ otherwise. These probabilities are increasing in exterior, wiring and parameter. Updating edges cyclically from independent uniforms therefore couples ordered laws monotonically, and preserves positive association starting from a fixed state, since every update is increasing in the other edges and a fresh uniform. The finite chains converge by strict positivity. Comparison with the extreme exterior partitions gives domain comparison and the decreasing wired limit, translation invariant by exhaustion. For an increasing local event $A$, conditioning on a distant local event $B$ of positive probability gives at most the wired probability of $A$ in an intervening box containing its support, by finite approximation. The same holds for $B^c$ when it has positive probability. Enlarging that box proves mixing by squeezing, first for increasing cylinder events and then by linear combinations and approximation, giving ergodicity. We use the monotone coupling characterization of stochastic order. The connection inequality used below is due to Jiang–Lang–Sun [2, Corollary 1]. On any finite free FK graph and for a *single* vertex $x$ and nonempty sets $A,Y$,

$$
\phi(x\leftrightarrow Y)\ \ge\ \phi(x\leftrightarrow A)\min_{a\in A}\phi(a\leftrightarrow Y).\tag{1}
$$

We use this on a finite quotient graph. Appendix A includes a scalar proof for completeness. Parallel edges and loops cause no difficulty.

For a fixed finite FK law the derivative of $\mathbb E_p f$ for a fixed observable is $\sum_e\operatorname{Cov}_p(f,\omega_e)/(p(1-p))$. For a decreasing event $A$ of positive probability,

$$
-\frac{d}{dp}\log\phi_p^\xi(A)
 =\frac{\sum_e(\mathbb E_p^\xi\omega_e-\mathbb E_p^\xi[\omega_e\mid A])}{p(1-p)} .\tag{2}
$$

The numerator is the expected number of changed edges in a monotone coupling with the conditioned law. In a box of radius $R$, integrating the sum of wired minus free edge means over the interval costs at most $CR^{d-1}$. Indeed, after division by $p(1-p)$ this sum differentiates the log ratio of partition functions, bounded in absolute value by $|\partial B_R|\log q$. For a central edge the integrated difference is $O(1/R)$. For $R\ge3$ and any edge $\{u,u+e_i\}$ of the same orientation in $B_{\lfloor R/3\rfloor}$, that smaller box lies in $u+B_R$ since $2\lfloor R/3\rfloor+1\le R$. Its edge discrepancy is thus at least the central discrepancy by domain comparison. Sum and use the surface bound. We use the maximum over orientations, denoted $\Delta_R(p)$, with the same integral bound. Translations give the following useful uniform comparison. On any set of $v$ edges at distance at least $2R$ from a free box boundary, a monotone coupling to infinite wired FK disagrees with probability at most $v\Delta_R(p)$. The same single-edge sandwich works for periodic tori on scales below their injectivity radius.

### 2. Two local estimates

Let $\mathcal U(k,n)$ mean that two distinct components in $B_n$ meet both $B_k$ and $\partial B_n$. Put $h_k(p)=\phi_p(B_k\not\leftrightarrow\infty)$.

**Lemma 2.** On any compact parameter interval $I\subset(p_c,1)$,

$$
 \int_I\phi_p(\mathcal U(k,n))\,dp\le C k^{3d^2}/n,\quad 1\le k\le n .
$$

If $0<3d^2\delta<1/2$, then for almost every $p\in I$, $\phi_p(\mathcal U(\lfloor n^\delta\rfloor,n))\le C(p)n^{-1/2}$ at all scales. For every $p>p_c$ there is $c>0$ with $h_k(p)\le C k^{-c}$.

**Proof.** First, in free $B_R$ with $R=\lceil C k^d\rceil$ any two vertices of $B_k$ are connected with probability at least $c k^{-2d(d-1)}$ uniformly on $I$. Take a fixed interval strictly between $p_c$ and $\min I$. At some parameter there, comparing free $B_s$ with infinite wired on the central $B_k$ costs $O(k^d/s)$ by the integrated estimate. Take $s=\lceil C'k^d\rceil$ large enough to get a center arm to each radius $r\le k$ with probability at least a constant. By symmetry and a union bound some vertex on the positive first face at radius $r$ has connection probability at least $c k^{1-d}$. Reflect in the plane through it perpendicular to the first axis. Domain comparison and FKG give a step of length $2r$ with probability at least $c^2 k^{-2(d-1)}$. Use at most one such step and one finite-energy unit step per coordinate, enlarging the common box to $B_R$, to get the assertion.

In a wired approximation containing $Q=B_{\lfloor n/3\rfloor}$ let $f$ be minus the number of components of $Q$ meeting its boundary. It is increasing and has range $O(n^{d-1})$. For $z$ within half the radius of $Q$, $x,y\in z+B_k$, condition outside $H=z+B_R\subset Q$. If $n<12R+12$ the asserted integral bound is already trivial. Write $\mu$ for the conditional law, $E$ for $x\leftrightarrow y$ in $H$, and $\mathcal D$ for their belonging to distinct components meeting $\partial Q$ in $Q$. Then

$$
 \sum_{e\in H}\operatorname{Cov}_\mu(f,\omega_e)\ge
 \operatorname{Cov}_\mu(f,\mathbf{1}_E)\ge\mu(E)\mu(\mathcal D).
$$

For the first inequality use FKG with $f$ and the increasing function $\sum_{e\in H}\omega_e-\mathbf{1}_E$. For the second couple $\mu$ below $\mu(\cdot\mid E)$. On $\mathcal D$ at least two boundary components merge. The conditional connection probability is bounded below by the free estimate. On averaging, the left covariances can only increase by FKG and the monotonicity of both conditional means in the exterior. Indeed the total covariance is the expected conditional covariance plus the covariance of those means. A translate of $\mathcal U(k,n)$ centered at $z$ forces some such $\mathcal D$. Sum over $O(k^{2d})$ pairs and all centers, with edge overlap $O(R^d)$. Integrate using the derivative of $\mathbb E f$, pass to the infinite limit, and divide by order $n^d$ centers using translation invariance. This gives the stated exponent. Apply Markov and summability on dyadic $n$ with inner radius $\lceil(2n)^\delta\rceil$, then use monotonicity in both radii. For $n\le r<2n$ with $n$ dyadic we have $\mathcal U(\lfloor r^\delta\rfloor,r)\subseteq \mathcal U(\lceil(2n)^\delta\rceil,n)$ for large $n$. Distinct arms at a larger outer radius remain distinct when truncated to a smaller outer box containing their starting sites.

Here are details of the sharp-threshold estimate used twice below. Take a finite FK law with parameter in a fixed compact subinterval of $(0,1)$. Constants here depend only on this interval and $q$. For an increasing Boolean event $A$ supported on an initial segment of an edge ordering, put $\Sigma_A=\sum_e\operatorname{Cov}(\mathbf{1}_A,\omega_e)$ over *all* edges. Take the maximum $a$ only over the supporting prefix. For small $a>0$,

$$
\Sigma_A\ge c\operatorname{Var}(\mathbf{1}_A)\log(1/a).\tag{3}
$$

Sample edges sequentially using independent uniforms and upper intervals of the conditional open probabilities. The event is increasing in the uniforms. The probability $I_e$ of a nonconstant fibre in one uniform equals the mean difference of future success probabilities given the prefix and the two possible edge states, by common future uniforms. The single-edge formula bounds the conditional edge variance away from zero uniformly in the prefix and graph size. FKG for the prefix applied to both conditional means therefore gives $I_e\le C\operatorname{Cov}(\mathbf{1}_A,\omega_e)$. Later uniforms have zero influence. Thus if $a=0$ all fibres are almost surely constant and $\operatorname{Var}(\mathbf{1}_A)=0$. Write uniforms in independent binary digits. The probability $\mathcal I_{ej}$ of a change on flipping digit $j$ is at most $2^{1-j}I_e$. On a nonconstant fibre with threshold $\tau$ the flip moves the uniform $U_e$ by $\pm2^{-j}$, so a change requires $|U_e-\tau|\le2^{-j}$, also for dyadic $\tau$. Thus $\mathcal I=\sum \mathcal I_{ej}\le C\Sigma_A<\infty$ and $\ell=\max \mathcal I_{ej}\le Ca$. For the digit representation $g=\mathbf{1}_A$, Fourier expansion on the unbiased cube and the Bonami–Beckner inequality [3] give

$$
 \sum_F |F|\widehat g(F)^2=\mathcal I/4,\qquad
 \sum_F |F|3^{-|F|}\widehat g(F)^2
 \le\sum_i\|D_i g\|_{4/3}^2\le\sqrt\ell\, \mathcal I/4,
$$

where $D_i$ is half the value at sign $+1$ minus half that at $-1$, and $F$ runs over finite digit sets. For clarity, the multiplier $3^{-|F|/2}$ maps $L^{4/3}$ to $L^2$ contractively by duality from its $L^2$ to $L^4$ bound. For the latter, split a polynomial into $a+\sigma b$ in the last sign and denote the transformed coefficients by $A,B$. Its transformed fourth moment is $\mathbb E(A^4+2A^2 B^2+B^4/9)\le(\|A\|_4^2+\|B\|_4^2)^2$, so induction proves the bound. In detail, for $g_M$ the conditional expectation on the first $M$ digits in a fixed enumeration and $i\le M$, removing the $i$th sign gives

$$
 \|T_{3^{-1/2}}D_i g_M\|_2^2
 =\sum_{i\in F\subseteq[M]}3^{1-|F|}\widehat g(F)^2
 \le\|D_i g_M\|_{4/3}^2\le\|D_i g\|_{4/3}^2,
$$

where $T_\rho$ multiplies degree $k$ by $\rho^k$. The last inequality is conditional Jensen. Pass to the limit by $L^2$ convergence and sum by Tonelli, with $\mathcal I\le C\Sigma_A<\infty$. Using $3^{-|F|}$ leaves a factor of three to spare. Split the nonconstant spectrum at $\lfloor\log(1/\ell)/(4\log 3)\rfloor$ to prove (3).

For an increasing average $F\in[0,1]$ of indicators, suppose the maximum supporting-prefix edge covariance with $F$ is $\le R^{-\gamma}$ for a fixed $\gamma>0$. The sum below still includes all edges, and $c$ may now also depend on $\gamma$. For levels $t\in[1/4,1/2]$ except a set of length $O(R^{-\gamma/4})$, the mass of $|F-t|\le R^{-\gamma/2}$ is at most $R^{-\gamma/4}$ by Fubini. Covariances of level indicators are nonnegative and integrate to the covariance with $F$. Averaging over this window and bounding variation by its mass shows that each good level has maximum prefix covariance $O(R^{-\gamma/4})$. Integrating (3) gives

$$
\sum_e\operatorname{Cov}(F,\omega_e)\ge c\log R\,\mathbb P(F=0)\mathbb P(F=1).\tag{4}
$$

On a large periodic torus average the indicators of an arm from $z+B_k$ to $z+\partial B_M$ over $z\in B_k$, $M>4k$. Write $F$ for this average and $A_0$ for the arm event at $z=0$. Translation invariance gives

$$
 \Sigma=\sum_e\operatorname{Cov}(\mathbf{1}_{A_0},\omega_e)=\sum_e\operatorname{Cov}(F,\omega_e),
 \qquad \operatorname{Cov}(F,\omega_e)\le\Sigma/|B_k|
$$

since the translates of a fixed edge are distinct and all terms are nonnegative. Take $R=k$ and $\gamma=d/2$. If $\Sigma>k^{d/2}$, (4) already holds for large $k$, and otherwise the prefix bound applies. An arm from 0 to radius $2M$ ensures $F=1$. No arm from $B_{2k}$ to radius $\lfloor M/2\rfloor$ ensures $F=0$. Integrate on $[a,b]\subset I$ and send the torus size to infinity. For almost all parameters all fixed local marginals converge to wired infinite FK by the integrated single-edge estimate and monotonicity of $\Delta_R$ in $R$. Use endpoints in this full-measure set and bounded convergence on the right. Let $M\to\infty$ and use $\theta(a)>0$ to obtain

$$
 h_k(a)-h_k(b)\ge c\log k\int_a^b h_{2k}(p)\,dp .
$$

Iterate after dropping $h_k(b)$ on the left. The ordered simplex gives $1\ge(c(b-a)\log k)^j h_{2^j k}(b)/j!$. Taking $j=\lfloor c(b-a)\log k/2\rfloor$ gives $h_{2^j k}(b)\le2^{-j}$. These radii have bounded successive ratios, proving the power bound at $b$ and above. The interval can be chosen below any desired parameter. ∎

### 3. Deficits and links in free boxes

Choose $p_-<p_0<p_+<p_1$ in the interior of the interval in Section 1. Put $u=\theta(p_-)/4$. For $a>0$ small, define $r(T)$ as the first integer $s\in[\lceil T^a\rceil,\lfloor T/2\rfloor]$ such that

$$
\phi_{p_0}\big(\#\{x\in B_s:x\leftrightarrow\partial B_T\text{ in }B_T\}
                    <u|B_s|\big)\le e^{-(\log T)^2}.\tag{5}
$$

If none exists set $r(T)=\lfloor T/2\rfloor+1$.

**Lemma 3.** For suitable fixed $a,b,h>0$, pairs at distance at most $r(T)T^b$ have connection probability at least $c>0$ at $p_+$ in any free box containing a coordinate-ordered path between them with its $30T$ neighbourhood, for all large $T$. Moreover at some fixed $p'\in(p_0,p_+)$ in infinite wired FK, the probability that both points have arms to radius $\lfloor T^h\rfloor$ but are disconnected inside this box is $o(1)$ uniformly for these pairs.

**Proof.** *Deficits.* Fix $\lceil T^a\rceil\le s<r(T)$ and let $A$ be the event on the left of (5). In a sufficiently large finite wired approximation its probability is at least $e^{-(\log T)^2}/2$. By (2) at some $t\in[p_-,p_0]$ coupling the conditioned sample below the unconditional costs $O(\log^2 T)$ expected changed edges. By domination of the infinite wired law, at least $3u|B_s|$ sites in expectation lose their arm to $\partial B_T$. In the conditioned restriction every component containing such sites avoids the boundary and is incident to a changed edge, as seen by following a former arm until its first lost edge. The number of these components is therefore at most twice the number of changes. By Cauchy–Schwarz, the expected sum of squares of their populations in $B_s$ is at least $c|B_s|^2/\log^2 T$.

Bound this sum by the sum over *all* nonboundary components. Expose the exterior of $B_T$ and explore the union of the clusters from its boundary. The conditioning event is decided, so the remaining vertices carry ordinary free FK on their induced domain. By enlargement and parameter monotonicity,

$$
 \sum_{x,y\in B_s}\phi^0_{B_T,p_0,q}(x\leftrightarrow y)
       \ge c|B_s|^2/\log^2 T .
$$

Discarding pairs closer than $s/\log^3 T$ leaves a pair with probability $\ge c/\log^2 T$. For this pair $x,y$ take an axis $i$ attaining $|x_i-y_i|=\|x-y\|_\infty$. Reflect $x$ across the plane through $y$ normal to this axis. Both boxes fit in $x+B_{6T}$. As in Lemma 2, FKG yields an axial step of length $L_s=2\|x-y\|_\infty$, so

$$
2s/\log^3 T\le L_s\le 4s\tag{6}
$$

with connection probability $\ge c/\log^4 T$ in free $B_{6T}$ from its center in every signed axial direction at $p_0$.

*Amplification.* Take $\delta>0$ as in Lemma 2, then choose

$$
 0<h<1/(4d),\quad 0<a<h\delta/4,\quad 0<g<a/2,\quad
 0<l<g\delta/4,\quad 0<i<l/2,\quad 0<j<i\delta/2.
$$

Write $M,M_0,m,I,J$ for the integer parts of $T$ raised to $h,g,l,i,j$ respectively. Translate the start of a step in (6) to $0$ and orient the step along $e_1$. Both $B_{10T}$ and $B_{8T}$ below are centered at this start. In free $B_{10T}$ consider the connection between the two endpoint balls of radius $v$ inside $B_w$ centered at the starting point, where $m\le v\le2m$ and $6T\le w\le7T$. Work on a fixed nontrivial closed interval $[p_a,p_b]\subset(p_0,p_+)$. Outside a set of parameters of length $o(1)$, uniformly for all $z\in B_{8T}$,

$$
\Delta_J(p)\le T^{-j/2},\qquad
 \phi^0_{B_{10T},p,q}(\mathcal U(3J,I)\text{ at }z)\le T^{-\chi}\tag{7}
$$

for some $\chi>0$. Indeed a common upper bound for the second probabilities is the infinite wired probability plus $C I^d\Delta_{\lfloor T/2\rfloor}$. Its integral is $O(J^{3d^2}/I+I^d/T)$ by Lemma 2. Apply Markov's inequality to the common bound.

Order the edges of $B_{8T}$ first in (3). For such an edge with endpoint $z$ farther than $2I+5$ from each of $\partial B_w$, $\partial B_v(0)$ and $\partial B_v(L_s e_1)$, the covariance with the connection indicator is polynomially small. Condition outside $z+B_J$. The conditional edge mean varies by at most $\Delta_J$. For the conditional covariance use the indicator with the $J$-box filled, fixed under this conditioning. Subtracting it shows that the conditional covariance is bounded by the conditional probability that the event fails but would hold upon filling. If $z+B_I$ is inside the path domain and disjoint from the endpoint balls, a path after filling supplies two exterior arms from the first entrance and last exit of the $J$-box to the $I$-boundary. They are in different components there, since otherwise the original connection held. If the $I$-box is inside an endpoint ball or outside the path domain, filling cannot create the event. This proves the assertion by (7) after averaging.

Divide each radius interval into $\lfloor\log^2 T\rfloor$ successive subintervals of comparable lengths. For each corresponding pair take the average $F$ over its two independent uniform integer radii. The fraction of radii excluded for any edge is $O(I\log^2 T/m)$. Hence the prefix covariances are polynomially small. By (4) on the good parameters,

$$
 \frac{d}{dp}\mathbb E F\ge c\log T\,
       \mathbb P(\text{small event})\mathbb P(\text{large event fails}),
$$

using the two lower and the two upper endpoints respectively. Let $\mathcal G$ be the good parameter set. Starting at $p_a$, take successive intervals $[\alpha_j,\beta_j]$ with $\alpha_{j+1}=\beta_j$, each containing $\rho/\log T$ length of good times, with $c\rho\ge4$. This is possible by continuity of $t\mapsto\operatorname{Leb}(\mathcal G\cap[p_a,t])$ and gives order $\log T$ pieces. Since the derivative is nonnegative everywhere, we can restrict the lower bound on its integral to the good times. Use a successive radius pair per piece. If the small event starts at probability $z$ and the large ends at $z'$, monotonicity and integration give $z'-z\ge c\rho z(1-z')$. This at least doubles the probability until it reaches $1/2$, then at least halves failure per piece. Indeed $z'\le1/2$ implies $z'\ge3z$ and $z\ge1/2$ implies $1-z\ge3(1-z')$. The next starting probability is at least the preceding ending probability. The initial lower bound is $c/\log^4 T$, so only $O(\log\log T)$ startup pieces are needed. Thus at the end of the interval each step joins the two $2m$-balls inside the $7T$-box with failure at most $T^{-c_2}$ for some $c_2>0$.

*Joins.* Choose $p'$ above the amplification interval but below $p_+$ at which the almost-everywhere estimate in Lemma 2 holds and $\Delta_R(p')=O(R^{-1/2})$ at all large radii. The latter follows by Markov and summability on dyadic scales, then monotonicity. All estimates for a prescribed $M$-box in infinite wired law transfer to free law in the buffered domain at cost $O(M^d T^{-1/2})$. In particular every prescribed station has some site within its $2m$-ball with an arm to the station's $M$-boundary except with polynomially small probability, using $h_m$ in infinite volume. Every step exits the $M_0$-box at both ends since its length is much greater than $M_0$. Consequently its path joins the station arm at each end except on $\mathcal U(2m,M_0)$ there. The same applies to any prescribed endpoint having an $M$-arm. Residual steps of length $\le8\lceil T^a\rceil$ are handled by the two station arms themselves. For large $T$,

$$
 8\lceil T^a\rceil+2m\le\lfloor M/2\rfloor^\delta,\qquad
 M-8\lceil T^a\rceil-2m>M/2
$$

by $a<h\delta/4$ and $l<a$. Both must exit the half-$M$ box about the first station and both start inside the ball of radius $\lfloor\lfloor M/2\rfloor^\delta\rfloor$ there. Lemma 2 again bounds failure by a negative power, including the case of prescribed endpoint arms.

For remaining axial length $v\ge8\lceil T^a\rceil$ take $s=\min(r(T)-1,\lfloor v/4\rfloor)$ and subtract $L_s$. If $r(T)\le2\lceil T^a\rceil$ simply use $O(T^b+1)$ residual steps of length at most $8\lceil T^a\rceil$ throughout. Otherwise the largest step scale costs $O(T^b\log^3 T)$ steps and once $s=\lfloor v/4\rfloor$ each step removes a fraction at least $c/\log^3 T$. Thus $O(T^b\log^3 T+\log^4 T)$ steps suffice, including residuals, over all axes. Take $b>0$ smaller than the fixed error exponents. The stations are deterministic functions of the pair and the chosen step lengths, independent of the sampled edges. All required comparisons fit in the buffer. A union bound proves the second assertion in both laws at $p'$. In free law each endpoint has an $M$-arm with probability at least $\theta(p_-)/2$ by the local comparison. FKG and monotonicity prove the first assertion. ∎

### 4. Two compatible scales

The event $G_n(\kappa,\theta)$ below always carries density arguments, unlike the path count $G_k$ in C1. For a box $B_n$ call the balls in $B_{0.9n}$ with radii between $n/20$ and $n/10$ its test balls. Write $G_n(\kappa,\theta)$ for the event that one component in $B_n$ contains at least $\kappa\theta |b|$ sites in each test ball $b$. We seek an interior parameter $p_*$ and unbounded scales with

$$
\phi_{p_*}(G_n(0.9,\theta(p_*)))\longrightarrow1 .\tag{8}
$$

Ergodicity gives density at least $0.99\theta(p)$ of infinite sites in every test ball simultaneously with probability tending to one. Take a fixed sufficiently fine mesh of cubes of side proportional to $n$, discard cubes straddling the boundary of a test ball and apply the ergodic theorem to the finitely many cubes using translation invariance.

Decrease $b$ to be $<1/10$ and choose $0<\varepsilon<b/20$. For arbitrarily large $N$, with $T=\lfloor N^{1-\varepsilon}\rfloor$, one has $r(N)\le N^{2\varepsilon}r(T)$. Otherwise iterate the strict reverse inequality until a fixed large threshold. It would give $\log r(N)\ge2\log N-O(\log\log N)$, since there are $O(\log\log N)$ iterations with bounded logarithmic rounding loss, contradicting $r(N)\le N$.

*Case 1.* If $r(T)T^b\ge10^4 T$ along a subsequence, use Lemma 3 with $n=1000T$ at $p'$. Uniformly for pairs in $B_{0.91n}$ the probability both are infinite but disconnected inside $B_n$ is $o(1)$. Thus with high probability only $o(n^{2d})$ ordered pairs of infinite sites are disconnected. For their counts $m_i$ by component and $m=\sum m_i$, this count is $m^2-\sum m_i^2\ge m(m-\max m_i)$. Ergodicity gives $m$ of order $n^d$ and the test-ball assertion above, so (8) follows.

*Case 2.* Otherwise along the sequence

$$
 r=r(N)=o(T),\qquad 100r\le r(T)T^b .
$$

In particular $r$ is not a fallback. Every specified $r$-ball has at least $u|B_r|$ sites reaching the boundary of its concentric $N$-box except with probability at most $e^{-(\log N)^2}$ at $p_0$ in infinite wired FK, hence also in larger finite wired approximations. We call this coverage. At $p_+$ the free link bound applies throughout each ball and between nearby balls with a $40T$ buffer.

### 5. An annular estimate

In Case 2, independently of the scale in Case 1, put $n=\lfloor N/4\rfloor$. Consider annuli $[a_0,a_1]$ with integer endpoints in $[0.92n,0.99n]$. Their edges are those in $B_{a_1}$ except those in $B_{a_0}$. A crossing is a distinct physical component of this graph meeting both vertex spheres. Divide the radial interval into three consecutive thirds, rounding endpoints. Freeze the exterior of the middle third. Each crossing of either side third is one mark, and $m_0$ denotes the total number of marks. In the middle third sample conditional FK with this frozen exterior at parameter $t$ uniform in $[p_+,p_1]$. Paths outside the parent annulus affect the sampling partition but do not count as physical connections in the parent. Let $f$ be minus the number of distinct physical parent components containing marks. It is increasing with range at most $m_0$. A class is the set of marks in one such component. A class is small if it has at most $D$ marks, for a large fixed integer $D$.

#### 5.1 A local estimate with fixed exterior

Write $b_1,b_2$ for the division radii. Take $H=z+B_{200T}$ strictly inside the middle third, with core $z+B_{10T}$. Every vertex of $H$ has norm strictly between $b_1$ and $b_2$. Thus no edge of $H$ lies on either interface sphere, irrespective of the assignment of tangential edges by the annulus convention. At fixed $t$ condition further on all edges outside $H$ and write $\mu$ for this law on its inner edges. In the parent with those edges removed group marks already physically connected. Call these groups labels and weight each by its number of marks. For physical connectivity contract all exterior components in the parent, retaining also the labels not touching $H$ as isolated vertices. In the sampling law any *extra* identifications affecting $H$ can be represented using only labels. To leave the parent from $H$ by exterior edges one must cross a side third, hence meet a mark.

Call a site marked if its physical parent component contains a mark. Write $L_H$ for the event that every $r$-ball centered in the core contains at least $u|B_r|$ marked sites. Coverage of these balls implies $L_H$, since an arm to the concentric $N$-boundary must leave the parent across a side third. Choose between one and $2d+1$ fixed test cubes of radius $2T$ contained in the core. On $L_H$ each has marked fraction at least $u/2$ by packing disjoint $r$-balls, as $r=o(T)$. A small class is defective at $H$ if its component touches the core and either $L_H$ fails or the class does not contain a strict majority of the marked sites of some test cube.

**Lemma 4.** Fix $D$ and take sufficiently large $N$ on the Case 2 sequence, $T=\lfloor N^{1-\varepsilon}\rfloor$, $r=r(N)=o(T)$ and $100r\le r(T)T^b$. Use the parent annulus, strictly interior $H$ and core above. Fix $t\in[p_+,p_1]$ and one to $2d+1$ test cubes of radius $2T$ contained in the core before sampling the edges of $H$. Uniformly in these choices and in every frozen exterior, including its sampling partition, we have

$$
 \mathbb E_\mu\#\{\text{defective small classes}\}
 \le C_D\sum_{e\in H}\operatorname{Cov}_\mu(f,\omega_e)+C_D m_0\mu(L_H^c).
$$

**Proof.** Consider a label $X$ of weight at most $D$ and write $C_X$ for its physical class and $|C_X|$ for the weight. We use boundedly many increasing Boolean functions $g$ of the physical partition per $X$, each able to change from zero to one only at a merger involving $X$ whose class had previous weight at most $K=8D^2$. Then $\operatorname{Var}_\mu(g)\le\sum_{e\in H}\operatorname{Cov}_\mu(g,\omega_e)$ by FKG with $\sum_e\omega_e-g$. Summed over all $X$ and their functions, these variances cost at most the first term of the asserted bound. Indeed a single merger involves at most $2K$ eligible labels from the two former classes, counting only sides of weight at most $K$. There are at most $8D$ functions per label as seen below. Merging with an unmarked component changes none of these functions. Hence $2K(8D)f$ minus the sum of the functions is increasing by checking one edge at a time. Apply FKG again.

If $\mu(|C_X|>D)\ge1/8$, the variance of that indicator bounds the chance of a small class up to a factor eight. Otherwise let $\mathcal S$ consist of $X$ and all labels $y$ with $\mu(X\leftrightarrow y)\ge1/4$, using physical paths. On $|C_X|\le D$ each such partner contributes probability at least $1/8$, so $\# \mathcal S\le8D$ and each weight is $\le D$. Let $Y$ be the set of remaining labels and $g=\mathbf{1}_{\{X\leftrightarrow Y\}}$. Then $\mu(g=0)\ge (3/4)2^{-8D}$. Indeed group labels of $Y$ greedily until the chance of hitting each group reaches $1/4$, so it is $<1/2$, leaving at most one remainder. Each complete group is hit with probability at least $1/8$ on $|C_X|\le D$, so there are at most $8D$ complete groups. Apply FKG to all decreasing avoidance events. Thus $\operatorname{Var}_\mu(g)$ controls $\mu(g=1)$ up to a constant depending on $D$. For each $y\in \mathcal S\setminus\{X\}$ the variance of $g\vee\mathbf{1}_{\{X\leftrightarrow y\}}$ controls $\mu(g=0,X\not\leftrightarrow y)$ since its success probability is at least $1/4$. These functions have the required increment property since $g=0$ implies $C_X\subseteq \mathcal S$, of weight at most $8D^2$. It remains to bound defects on $C_X=\mathcal S$.

Modify the sampling identifications by separating $\mathcal S$ from all others and wiring it together as a single vertex $x$, preserving the identifications among $Y$. Call this law $\nu$. Both density ratios are bounded by $q^{4\#\mathcal S}\le q^{32D}$ (including normalization), since at most $2\#\mathcal S$ elementary detachments and identifications suffice, each affecting the component count by at most one. In this quotient $x\leftrightarrow Y$ is exactly the event some label of $\mathcal S$ physically touches one of $Y$. By FKG in $\mu$ the physical event has probability at most $4^{\#\mathcal S}\mu(g=1)$. Intersect it with all the increasing events $X\leftrightarrow y$, $y\in \mathcal S$. Thus $v=\nu(x\leftrightarrow Y)\le C_D\mu(g=1)$. Off $x\leftrightarrow Y$, the sites connected to $x$ are exactly those physically attached to $\mathcal S$, and similarly for $Y$. Their union is the marked set even on $x\leftrightarrow Y$, by considering first hits. If $Y$ is empty all connections to it are absent.

We may pay a constant times $v+\nu(L_H^c)$, so suppose both are small enough that $v<c(u/4)^2$ and $\nu(L_H^c)\le1/2$, where $c$ is the free link lower bound. For each $r$-ball centered in the core, the mean fractions of sites connected to $x$ and to $Y$ sum to at least $u/2$. Each ball therefore has a site with $x$ probability at least $u/4$ or a site with $Y$ probability at least $u/4$. Opposite types cannot occur at centers within $10r$. FKG and Lemma 3 inside $H$ would give $v\ge c(u/4)^2$. By connectedness all balls have the same type.

For type $Y$ every core site $a$ has $\nu(a\leftrightarrow Y)\ge cu/4$ by the free link and FKG. Here $Y$ is nonempty. Apply (1) to the free FK law on the quotient with the single source $x$ and the entire core as $A$ to get $\nu(x\leftrightarrow A)\le4v/(cu)$. On $\{C_X=\mathcal S\}$, if the class of $X$ touches the core then $x\leftrightarrow A$ in this quotient. Thus in the type $Y$ case the probability under $\mu$ of a remaining defect is at most $q^{4\#\mathcal S}4v/(cu)$ by the density ratio.

For type $x$ every such site has $\nu(a\leftrightarrow x)\ge cu/4$, so $\nu(a\leftrightarrow Y)\le4v/(cu)$ by FKG. The expected fraction attached to $Y$ in each test cube is $O(v)$. By Markov the probability of a fraction at least $u/4$ in any of these boundedly many cubes is $O(v)$. Otherwise, on $L_H$, $x\not\leftrightarrow Y$ and $C_X=\mathcal S$, the class of $X$ holds a strict majority in every cube. In this type $x$ case, comparing densities bounds the remaining probability of a defective class of $X$ by $C_D(\mu(g=1)+\mu(L_H^c))$. In the case of $v$ or $\nu(L_H^c)$ above the fixed small thresholds this bound already follows by increasing $C_D$. Every small class has a label of weight at most $D$, and there are at most $m_0$ labels. Summation and the variance bound prove the lemma. ∎

#### 5.2 From local majorities to a recursion

Assume $w=a_1-a_0\ge N^{1-\varepsilon/2}$. Choose integer radii spaced by $1000T$ in the central half of the middle third. At radius $r_0$ use one common partition of $[-r_0,r_0]$ with integer spacings in $[T,2T]$ on every axis, including both endpoints. On each face take the product mesh in its free coordinates. The meshes agree on edges and corners. Joining consecutive points along each face coordinate gives a connected surface graph of degree at most $2d$. Use the mesh points as centers $z$. Take for test cubes the $2T$-cube at $z$ and those at all its mesh neighbours. They fit in the core. These cores cover the sphere, and the $H$ boxes have bounded overlap over all radii. Their centers are at least $w/12-O(1)>200T$ from both interface spheres for large $N$.

At each such radius every crossing touches a core. If a small crossing class is never defective on that mesh it holds a majority in every center's test cube. Start at a core touched by the crossing and propagate, since a strict majority in a neighbour's cube ensures a site in that core. Two such classes are impossible. Every crossing has marks. Thus for the parent crossing count $M$, at each radius

$$
 (M-1)_+\le m_0/D+\sum_{z\text{ on mesh}}
                   \#\{\text{defective small classes at }H_z\}.
$$

Apply Lemma 4. At fixed original exterior of the middle third and fixed $t$, averaging the local covariances back to the middle law can only increase them, by FKG of the exterior and monotonicity of both conditional means. Sum over radii using bounded overlap. The sum of middle covariances divided by $t(1-t)$ differentiates $\mathbb E_t f$ with the original marks fixed, so its integral is at most $m_0$. There are at least $cw/T$ radii. Averaging also over the original frozen exterior gives

$$
\mathbb E(M-1)_+\le (1/D+C_D T/w)\mathbb E m_0+o(N^{-100d})\tag{9}
$$

provided the resulting full law dominates infinite wired FK at $p_0$ for coverage. Indeed all counts of marks, centers and balls are at most polynomial and each coverage failure costs at most $e^{-(\log N)^2}$. We have made no claim of uniform coverage for individual exteriors.

Start in a wired box $B_{R_{\rm ext}}$, $R_{\rm ext}>4N$, at $p_0$. At each operation replace only the middle third edges as specified above using an independent uniform $t\in[p_+,p_1]$. Throughout, the full law lies between finite wired FK at $p_0$ and $p_1$ in stochastic order. For either comparison couple the exterior marginals monotonically, then use monotonicity of the conditional FK laws in exterior and parameter. The old full sample need not be ordered with the new one. This proves the required coverage after every update.

Take the root annulus $[\lceil0.92n\rceil,\lfloor0.99n\rfloor]$ and make a binary tree by taking the two side thirds as children for $k=\lfloor\varepsilon\log N/(3\log3)\rfloor$ generations. Widths are at least $c N^{1-\varepsilon/3}$ even after rounding. Process each nonleaf after its children. Later operations leave its physical crossing count unchanged, as their updated edge sets are disjoint from the completed annulus. Thus $m_0$ is exactly the sum of the child counts at their completion. For fixed $D$ and large $N$ the coefficient in (9) is at most $2/D$. If $Z_j$ is the maximum expected excess $(M-1)_+$ at completion $j$ levels above the leaves, then

$$
 Z_0\le C N^d,\qquad Z_{j+1}\le (4/D)(1+Z_j)+o(N^{-100d}).
$$

Choose $D$ arbitrarily large with $\log(D/4)>3d\log(3)/\varepsilon$, so $(4/D)^k N^d=o(1)$. The limsup of the probability of two or more root crossings is at most $4/(D-4)$.

Couple the final configuration above the restriction of infinite wired FK at $p_0$. If at most one root crossing occurs, all lower infinite sites in $B_{0.91n}$ belong to the same physical component in $B_n$ whenever there are any. Indeed each path out contains a crossing after its last visit to the inner sphere before hitting the outer one. By ergodicity these sites supply at least $0.99\theta(p_0)$ of every test ball with probability $1-o(1)$, exceeding $0.9\theta(p_1)$. The resulting dominant-component event is increasing. Dominate the final law by wired FK at $p_1$ and send $R_{\rm ext}\to\infty$ at fixed $N$. Its limsup failure probability along the sequence is bounded by $4/(D-4)$ for arbitrarily large fixed $D$. This proves (8) with $p_*=p_1$ in the remaining case.

### 6. From one scale to free slabs

Write $\theta=\theta(p_*)$ and $G_n(\kappa)=G_n(\kappa,\theta)$. Fix $P>p_*$ still in the interval under consideration, so that $\theta(P)\le1.04\theta$. We grow a grid of overlapping boxes and use a deletion distance to transfer the result to free boundary conditions.

For a nontrivial increasing event $G$ on a finite edge set let $\mathcal D_{\rm del}(G)$ be the minimum number of open edges whose deletion makes it fail, zero if already false. This function is increasing and $1$-Lipschitz under single-edge changes. In a finite FK law with fixed boundary, (2) and the monotone coupling therefore give

$$
-\frac{d}{dt}\log\mathbb P_t(G^c)\ \ge\
 \frac{\mathbb E_t \mathcal D_{\rm del}(G)}{t(1-t)}\ \ge\ 4\mathbb E_t \mathcal D_{\rm del}(G).\tag{10}
$$

The integrated bound with mean distance at the lower endpoint passes to the infinite wired limit for local events by finite approximation.

Choose a fixed $R_{\rm arm}$ so large that the probability at $P$ of an arm to $R_{\rm arm}$ in infinite wired FK is at most $1.045\theta$, and then $R>R_{\rm arm}$ so the bound with $1.05$ holds in wired $B_R$. Let $M_n$ assert that in each test ball $b$ at most $1.1\theta|b|$ sites have an arm to distance $R_{\rm arm}$ from themselves. Uniformly at parameters at most $P$ in any ordinary FK domain containing $B_{2n}$ with arbitrary boundary condition,

$$
\mathbb P(M_n^c)\le e^{-c n^d}.\tag{11}
$$

Indeed split sites into residue classes modulo $2R+3$. Within each class the $R$-boxes are disjoint and each conditional success probability given the outside is at most $1.05\theta$. Use binomial domination, the exponential tail bound for binomial variables, and a union bound over classes and polynomially many balls. If the cap is at least the full volume it is trivial. The same bound holds in infinite wired FK. For large $n$ every component witnessing $G_n(\kappa)$ for $\kappa\ge0.7$ has diameter greater than $2R_{\rm arm}$ by testing opposite balls, so all its sites have such arms.

**Lemma 5.** There are $c_0,c_1,C>0$ such that for $0<s\le1/10$, integers $\lambda,n\ge C/s$, $\kappa\in[0.7,1]$, and $t\in[p_*,P]$ in infinite wired FK,

$$
 \phi_t(G_n(\kappa)^c)+e^{-c n^d}\le c_0 s^2/\lambda
 \quad\Longrightarrow\quad
 \mathbb E_t \mathcal D_{\rm del}(G_{\lambda n}(\kappa(1-s)))\ge c_1s^2\lambda^{d-1}.
$$

**Proof.** Put $h=\lfloor n/40\rfloor$, $r=\lfloor(5h-1)/2\rfloor$. On $h\mathbb Z^d\cap B_{0.9\lambda n}$ call a center fine if both $G_n(\kappa)$ and $M_n$ hold there. Each $n$-box is contained in $B_{\lambda n}$. Adjacent fine centers share a component in the union of their boxes. The $r$-ball about one is a test ball in both, and $2\kappa>1.1$. Delete a minimum set destroying $G_{\lambda n}(\kappa(1-s))$ and keep only fine centers whose $n$-boxes are untouched. Adjacent retained centers still share their component.

Take two independent uniform grid points and follow a coordinate-ordered path between them. Its length in vertices is at most $C'\lambda$. The chance of visiting each given vertex is at most $C'\lambda^{1-d}$, since on each segment the other coordinates are independent uniform. Each deleted edge affects boundedly many centers. Thus the mean probability of visiting a nonretained center, over samples and paths, is at most

$$
 C'\big(c_0s^2+\lambda^{1-d}\mathbb E_t \mathcal D_{\rm del}(G_{\lambda n}(\kappa(1-s)))\big).
$$

If the conclusion fails, there is a realization and a starting point from which at least a fraction $1-C'(c_0+c_1)s^2$ of all grid points are joined by retained paths. One component after deletion contains at least $\kappa\theta|B_r|$ sites in each of their $r$-balls.

For each large test ball $b$ the number of grid centers whose $r$-balls fit in $b$ before any losses is at least $(|b|/h^d)(1-C''/\lambda)$ by discarding a boundary strip of width $O(h+r)$. Missing centers cost at most $(|b|/h^d)C''(c_0+c_1)s^2$, since $b$ has volume at least a fixed fraction of the whole box. Each site is counted at most $5^d\le |B_r|h^{-d}(1+C''/n)$ times since $5h-1\le2r+1\le5h$. Thus in every $b$ the component has density at least

$$
 \kappa\theta\big(1-C'''(1/\lambda+1/n+(c_0+c_1)s^2)\big).
$$

Choose $c_0,c_1$ small and $C$ large. This contradicts destruction of the event. ∎

Set $s_i=2^{-i-6}$, $\lambda_i=\Lambda_0\,16^i$, $\eta_i=(P-p_*)2^{-i-4}$, $i\ge0$, for a large integer $\Lambda_0$. Start at a sufficiently large $n_0$ from (8), $t_0'=p_*$, $\kappa_0=0.9$ and iterate

$$
 n_{i+1}=\lambda_i n_i,\quad t_{i+1}'=t_i'+\eta_i,\quad
 \kappa_{i+1}=\kappa_i(1-s_i)>0.87.
$$

The hypotheses of Lemma 5 hold at every step. Indeed (8) gives the initial choice. By (10) the next failure probability is at most $\exp(-4\eta_i c_1 s_i^2\lambda_i^{d-1})$, at most $c_0s_{i+1}^2/(2\lambda_{i+1})$ uniformly for $\Lambda_0$ large, since the exponent grows at least geometrically in $i$. The cap error fits the other half for $n_0$ large, and the size conditions persist. In particular at $t_0=p_*+(P-p_*)/4$ in infinite wired FK, with $m=n_{i+1}$ and $G=G_m(\kappa_{i+1})$,

$$
 \mathbb E_{t_0}\mathcal D_{\rm del}(G)\ge f_i:=c_1 s_i^2\lambda_i^{d-1},\qquad
 f_i/\log m\longrightarrow\infty
$$

by monotonicity and $\log m=O_{n_0,\Lambda_0}(1+i^2)$.

Fix $t_0<t_1<P$. In $B_U$, $U=\lceil m^{d+1}\rceil$, integrate the sum of wired minus free edge means over $[t_0,t_1]$ at cost $O(U^{d-1})$. Packing disjoint $m$-boxes gives one such box at some intermediate parameter with total discrepancy $O(m^d/U)$. In wired law the mean distance for the translated event there is at least $f_i$ by domination of infinite wired FK. The monotone coupling and the Lipschitz bound give at least $f_i/2$ in free law. Recenter the $m$-box and enlarge the translated domain to free $B_{2U}$. Raise the parameter to $t_1$, and integrate (10) up to $P$. In any domain containing $B_{2U}$ at $P$, even conditionally on all outside edges, we obtain

$$
 \mathbb P_P(G^c)\le\exp(-2(P-t_1)f_i).
$$

This and (11) beat every inverse power of $U$.

#### 6.1 The square of good centers

Fix a sufficiently late $i$. In the free slab $S(4U,N^\prime)$ with $N^\prime\ge4U$ use centers with the first $d-2$ coordinates zero and the last two in $U[-J_{\rm grid},J_{\rm grid}]^2$ on the grid of spacing $U$, where $J_{\rm grid}=\lfloor(N^\prime-3U)/U\rfloor$. All $3U$-boxes fit. A center is good if $G$ and $M_m$ hold at every lattice translate centered in its $U$-box. This is decided inside its $3U$-box with conditional failure probability at most $\delta_i=o(1)$ given all edges outside that box, by a union bound over $(2U+1)^d$ translates. In each $U$-box all chosen components connect by taking unit lattice steps and using the overlap argument of Lemma 5. Neighbouring $U$-boxes overlap, so their components connect if both centers are good.

Any $k$ prescribed bad centers have joint probability at most $\delta_i^{k/169}$. Greedily select centers at mutual grid sup distance at least seven, losing at most $13^2$ per choice, then condition successively outside their disjoint $3U$-boxes. An edge between two boxes belongs to neither induced edge set, so previously tested bad events remain measurable under each conditioning. We detail the site separation argument to include square boundary sites. If two specified centers lack a nearest-neighbour good path, either an endpoint is bad or there is a minimal separating set of bad sites. Such a set is star-connected (steps of sup norm one). Indeed take the component of the first endpoint after removing the separator, and the component of the second in the complement of this first component. Every separating site is adjacent to the first and belongs to the second by minimality. Fill the other complementary components into the first. Both sides are connected, so their edge cut is a bond. Its edges are connected via common unit faces. Otherwise a nonempty proper part meets every unit-square boundary evenly, hence every cycle evenly by the cycle basis of the square. It would itself be a cut by assigning vertex parity along paths, contrary to minimality. The boundary sites on the second side are exactly the separator, which proves star-connectedness.

A star-connected $k$-set has coordinate spans at most $k-1$. If $k<2J_{\rm grid}+1$ the complement of its bounding rectangle in the square is connected since a whole row and column remain. Its rectangle must therefore contain an endpoint for separation. For larger $k$ every site is within $k$ of either endpoint. Including singleton bad endpoints, there are at most $2(2k+1)^2$ choices for a root and $8^{2k}$ sets per root by depth-first traversal of a spanning tree. The sum over $k\ge1$ of the product of these counts with $\delta_i^{k/169}$ is less than $1/2$ for sufficiently late fixed $i$.

Take the origin center and the center nearest a given $x$ in the slab, clipping to the permitted square. Their respective distances from $0,x$ are at most $4U$. Hence with probability at least $1/2$ the two corresponding $m$-boxes are physically connected inside the slab. This last event is increasing. Require all edges open in the two $6U$-boxes about $0,x$ intersected with the slab. These intersections are connected rectangles containing the respective $m$-boxes. FKG and finite energy give a positive lower bound depending only on $P,q,d,U$ for $0\leftrightarrow x$. For $N^\prime<4U$ opening the entire slab costs a bounded amount. This proves $\widehat p_c\le P$, contradicting the gap.

Finally, at every $p>p_c$ the increasing set defining $\widehat p_c$ contains $p$. Fix its thickness and uniform connection bound. Pack at least $c k^{d-2}$ disjoint translates of the corresponding infinite slab with their origins in $B_k$ by varying the first $d-2$ coordinates. By free comparison and continuity from above each origin has probability bounded below of an infinite open path inside its own slab under $\phi_p$. The paths in distinct slabs are disjoint, so linearity of expectation proves the flow assertion of Theorem 1, also for every finite horizon beyond $k$. ∎

**Provenance.** The grid construction in Section 6 adapts an earlier one-scale criterion developed in the scidis project. Its proof here is self-contained and uses neither a four-point determinant conjecture nor a finite enumeration.

### Appendix A. A scalar proof of the finite connection inequality

Notation in the appendix is local. In particular $U,S,K,L$ denote vertex sets, $D_j$ is an event, and $n$ is a list length. Here is a derivation of (1) using signed vertex weights. The deletion coupling and alternating cluster explorations are due to Jiang–Lang–Sun [2], following Blanc-Renaudie's argument [8] for the Bernoulli inequality conjectured by Kozma and Nitzan [9] for a singleton target. The signed sums below let us work directly with the target inequality. All graphs in this appendix are finite with free boundary conditions and edge parameters strictly between zero and one, which suffices by continuity. Write $C_U$ for the union of the clusters of $U$, $C_v=C_{\{v\}}$ for single vertices, and $\mathbb E^K$ for expectation after forcing every edge incident to $K$ closed (keeping its vertices). After exploring all edges incident to $C_U$, the remaining law is free on the complement.

Suppose $x\notin A$ (otherwise (1) is immediate). Order the distinct vertices of $A$ arbitrarily and put $x$ last, obtaining $v_1,\ldots,v_n$. Use subscripts $j$ for list indices from here on, writing $U_j=\{v_i:i<j\}$, $C_j=C_{v_j}$ and $D_j=\{v_j\notin C_{U_j}\}$. Give $x$ weight one and unlisted vertices weight zero. Choose real weights $w(v)$ of the other listed vertices in reverse order so that, writing $W(S)$ for their total signed weight in $S$ including the weight at $x$,

$$
  \mathbb E[W(C_j)\mid D_j]=0\qquad(j<n).
$$

This is triangular with diagonal one. We claim for all nonnegative increasing functions $F$ of a vertex set that

$$
\mathbb E[\mathbf{1}_{D_j} W(C_j)F(C_j)]\ge0 \quad(1\le j\le n).\tag{12}
$$

Indeed this holds at $n$ since $W(C_n)=1$ on $D_n$. For the descending induction step abbreviate $U=U_j$, $b=v_j$, $g(S)=\mathbb E^S F(C_b)$, and

$$
 Z=\mathbf{1}_{D_j}\big(F(C_b)-g(C_U)\big),\qquad
 \Psi(K)=-\mathbb E^K Z .
$$

Given the exploration from $U$, $Z$ has mean zero under the original law. We first verify that $\Psi$ is nonnegative and increasing.

For $K\subseteq L$ couple the samples with deletions $L,K$ by exposing the same edges with fresh common uniforms and the respective conditional probabilities. First finish exploring $S_L=C_U$ in the $L$ sample. Now add an auxiliary sample with deletions $S_L$ using the same uniforms on subsequent queries. Finish exploring $S_K=C_U$ in the $K$ sample, and complete the unqueried edges. At each query the unexposed laws are the respective conditional FK laws. The choice of next edge depends only on past queries and uniforms, and the new uniform is independent. The $L$ sample is below the $K$ sample, hence $S_L\subseteq S_K$, and after the first stage the $L$ sample off $S_L$ is below the auxiliary one by free comparison. Write $X_L,X_K,Y'$ for $F(C_b)$ in the three samples respectively. Thus

$$
 \Psi(L)=\mathbb E[\mathbf{1}_{\{b\notin S_L\}}(Y'-X_L)]
       \ge\mathbb E[\mathbf{1}_{\{b\notin S_K\}}(Y'-X_K)]\ge\Psi(K).
$$

For the last inequality condition at the end of the second exploration. On $b\notin S_K$ the conditional auxiliary mean is at least $g(S_K)$. Indeed, all edges off $S_K$ are still unqueried, with possible boundary identifications, and excursions through $S_K$ can only help. This proves the inequality, and $\Psi(\varnothing)=0$.

Split the total weight outside $C_U$ by the first listed vertex of each remaining cluster. Its product with $Z$ has mean zero, so

$$
 \mathbb E[\mathbf{1}_{D_j}W(C_j)Z]
 =-\sum_{i>j}\mathbb E[\mathbf{1}_{D_i} W(C_i) Z]
 = \sum_{i>j}\mathbb E[\mathbf{1}_{D_i} W(C_i)\Psi(C_i)]\ge0 .
$$

Indeed on $D_i$ the cluster $C_i$ avoids both $U$ and $b$, so conditioning on that cluster gives the deletion expectation of $Z$. The inequality is the induction hypothesis.

Set $(\mathcal T F)(S)=\mathbb E^S[g(C_U)]$. This preserves nonnegativity and monotonicity since $g$ decreases with the deletion set and $C_U$ decreases stochastically under further deletions. Conditioning on $C_j$ on $D_j$ shows that the left side of (12) for $F$ is at least that for $\mathcal T F$, by the preceding display. This Markov operator sends each starting set to the singleton $\{b\}$ with probability at least the product of the incident closed-edge lower bounds. After sampling $C_U$, sample the $b$-cluster with $C_U$ deleted. Thus its iterates contract oscillation geometrically by subtracting this common atom. The signed conditional mean is zero, so the right-hand comparison tends to zero on iteration. This proves (12).

For $j<n$ take $F(S)=\mathbf{1}_{\{|S|>1\}}$ in (12). The zero conditional mean gives $-w(v_j)\mathbb P(C_j=\{v_j\})\ge0$, so $w(v_j)\le0$. Splitting the total weight by the first listed vertex of each cluster and taking expectations gives $1+\sum_{j<n}w(v_j)=\mathbb P(D_n)$. Finally sum (12) with $F(S)=\mathbf{1}_{\{S\cap Y\ne\varnothing\}}$. Each listed vertex contributes its weight precisely when it connects to $Y$, giving

$$
 \mathbb P(x\leftrightarrow Y)\ge\sum_{j<n}(-w(v_j))\mathbb P(v_j\leftrightarrow Y)
 \ge \mathbb P(x\leftrightarrow A)\min_{a\in A}\mathbb P(a\leftrightarrow Y),
$$

as required.

## 5. Formalization and verification

Both headline theorems (`T1` and `C1`) are formalized in Lean 4 for T1 and in finite-box wired-measure form for C1 (with the infinite-volume flow statement derived in the paper) in Lean 4 (`leanprover/lean4:v4.37.1`) with Mathlib under `verification/lean/` (**37 modules**, **50,650 lines** total, `autoImplicit = false`). Every module compiles with zero errors, zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`. Both headline declarations depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

- `FkSlab.phat_c_eq_pc` (`T1`, in `FkSlab/Main.lean`):
  `∀ {d : ℕ}, 3 ≤ d → ∀ {q : ℝ}, 1 ≤ q → FkSlab.phat_c d q = FkSlab.pc d q`
- `FkSlab.flow_lower_bound_C1` (`C1`, in `FkSlab/Main.lean`):
  `∀ {d : ℕ}, 3 ≤ d → ∀ {q p : ℝ}, 1 ≤ q → FkSlab.pc d q < p → p ≤ 1 → ∃ L c, 0 < c ∧ ∀ (k M : ℕ), 2 * L + 1 ≤ k → k ≤ M → c * ↑k ^ (d - 2) ≤ (FkSlab.regionGraph (FkSlab.Box d M)).fkExpect (FkSlab.wiredPartition (FkSlab.Box d M)) p q fun ω => ↑(FkSlab.maxEdgeDisjointPaths d k M ω)`

Formalization confirmed the proof structure with no fatal mathematical bug. It introduced a few minor algebraic tightenings and bookkeeping fixes:

1. `FkSlab.FinGraph.fk_sharp_threshold` (`FkSlab/Local.lean`): tightened the smallness condition from $2a \le \sqrt{c_{\mathrm{fe}}}$ to $4a \le c_{\mathrm{fe}}^2$ (still satisfied for all sufficiently small $a$ depending only on $p_-, p_+, q$).
2. `FkSlab.ChargeLattice.lemma_charge`: made the radius hypothesis `1 ≤ r` explicit.
3. `FkSlab/ChargeTree.lean`: boundary fix in `mesh1D`.
4. `FkSlab/ChargeAnnulus.lean` (`distProb_deficit_le_inf`): strict `0 < p₀`, `p₁ < 1` and box enlargement `M := 2 * R_ext`.
5. `FkSlab/GridMain.lean` (`phat_c_le_pc_of_seed`): constant gap `(P - p_star) / 4`, exponent `K_u := d + 4` (from `d + 3`), and factor `64 * C_rhs` (from `16 * C_rhs`) in the iteration cap.
6. `FkSlab/ChargeMain.lean` (`exists_seed_scale`): bumped the normalization error term `Z_err` to `C_D * |B_N|^4 * exp(-log^2 N)`.

Exact-arithmetic Python checks for finite instances of the Jiang–Lang–Sun scalar inequality and Lemma 4’s density ratio and variance charge are also included in `verification/verify_finite_lemmas.py`.

## References

[1] G. Grimmett, *The Random-Cluster Model*, Springer, 2006.

[2] J. Jiang, S. Lang and Y. Sun, *A connection inequality for the random-cluster model*, 2026, <https://arxiv.org/abs/2610.26419>.

[3] R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014.

[4] G. R. Grimmett and J. M. Marstrand, *The supercritical phase of percolation is well behaved*, Proc. R. Soc. London A 430 (1990), 439–457.

[5] T. Bodineau, *Slab percolation for the Ising model*, Probab. Theory Related Fields 132 (2005), 83–118.

[6] F. Severo, *Slab percolation for the Ising model revisited*, Electron. Commun. Probab. 29 (2024), no. 22, <https://arxiv.org/abs/2312.06831>.

[7] H. Duminil-Copin and V. Tassion, *A note on Schramm's locality conjecture for random-cluster models*, 2017 preprint, <https://arxiv.org/abs/1707.07626>.

[8] A. Blanc-Renaudie, *Notes on Kozma and Nitzan's proof of $\theta(p_c)=0$*, 2026, <https://arxiv.org/abs/2610.10502>.

[9] G. Kozma and S. Nitzan, *A reduction of the $\theta(p_c)=0$ problem to a conjectured inequality*, 2024, <https://arxiv.org/abs/2401.12397>.
