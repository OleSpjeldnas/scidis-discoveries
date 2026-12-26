# A Disk-Valued Borell Inequality and the Rank-Two MAX-CUT Threshold

## Abstract

Normalized planar projection minimizes Gaussian stability among measurable disk-valued maps in every dimension at least two for correlations from $-3/4$ to zero. The interval includes the worst correlation for rank-two Laplacian rounding. A dictatorship test at that single correlation gives a matching approximation threshold of about $0.93494222826$ under the Unique Games Conjecture.

## 1. Problem, Prior Work, and Contribution

Assign a unit planar vector to each vertex. An edge earns its full weight for opposite vectors and zero for identical vectors. How much of the optimum can an algorithm guarantee? Briët, de Oliveira Filho and Vallentin (BOV, §6) analyze a random projection whose worst edge determines the guarantee. Hwang, Neeman, Parekh, Thompson and Wright (HNPTW, Conjecture 3.4 and Appendix C) connect the converse to vector Gaussian stability.

The key step here is to subtract a constant before estimating the radial operator. Centering leaves the pairing unchanged and reduces its squared norm by a rank-one correction. Eleven modes and a summable remainder then suffice. Allowing values inside the disk makes the result applicable to averages in the reduction.

## 2. Setup, Definitions, and Assumptions

Let $\gamma_n$ denote standard Gaussian probability and $T_u f(x)=
\mathbb E f(ux+\sqrt{1-u^2}Z)$ with $Z\sim\gamma_n$ independent.
Write $S_u(f)=\langle f,T_u f\rangle_{L^2(\gamma_n)}$ using real inner products.
Put $h(x)=(x_1,x_2)/\sqrt{x_1^2+x_2^2}$ with any unit value on the null axis,
and $\Phi(u)=F_2(u)=S_u(h)$.
Equivalently, $S_u(f)=\mathbb E\langle f(X),f(Y)\rangle$ for jointly standard Gaussian inputs with cross covariance $uI_n$. Let $B^2$ be the closed unit disk and define
$$
\alpha_2=\min_{-1\le u<1}\frac{1-F_2(u)}{1-u}.
$$
Only the complexity result assumes the bipartite Unique Games Conjecture (UGC), specified in Part C.

## 3. Main Results

<a id="t1"></a>
### T1. Gaussian stability

For $n\ge2$, every measurable $f:\mathbb R^n\to B^2$ satisfies $S_\rho(f)\ge F_2(\rho)$ for $-3/4\le\rho\le0$, with equality for $h$. The unique minimizing correlation for the ratio is $\rho_2\approx-0.6171263244078255$ and $\alpha_2\approx0.9349422282617332$.

<a id="t2"></a>
### T2. Conditional hardness

Assuming UGC, for every fixed $\epsilon>0$ with $\alpha_2+\epsilon\le1$, approximating rank-two MAX-CUT within $\alpha_2+\epsilon$ on finite loopless graphs with nonnegative rational weights is NP-hard.

<a id="a1"></a>
### A1. Finite certificate

For the integer arrays defined in Part B.3, $M_{00}=29$, the weight list has length eleven, and every index $0\le i<11$ satisfies $v_i>0$ and
$$
1000\sum_{j=0}^{10}|\mathrm{entry}(i,j)|v_j
<983(25\cdot29\cdot4^{42})v_i.
$$
Here entry denotes the integer right side of the scaled matrix identity.

## 4. Method, Construction, and Evidence

Section numbers within each part are local. Part A uses the radial estimate proved in Part B. Part C uses T1 only at the optimizer.

### Part A. Gaussian stability

#### 1. The projection and its exact ratio

For $0<q<1$ put $w=1-q^2$, $a=q/\sqrt w$, $\beta=2/(\sqrt\pi a)$ and
$t=(x_1^2+x_2^2)/2$. Rotation and reflection in the plane give
$T_q h(x)=Y(t)h(x)$ almost everywhere. To calculate $Y$, set $c=a\sqrt{2t}$
and $V=(c,0)+N$ for a standard planar Gaussian $N$. Then
$$
 Y(t)=\mathbb E\frac{V_1}{|V|}
 =\frac c{\sqrt{2\pi}}\int_0^\infty
 \frac{u^{-1/2}}{(1+u)^2}\exp\left(-\frac{c^2u}{2(1+u)}\right)du
 =\frac{\sqrt t}{\beta}\mathbb E e^{-a^2tU}.
$$
Indeed integrate $e^{-u|V|^2/2}$ against $u^{-1/2}du/\sqrt{2\pi}$ to obtain
$1/|V|$. Absolute exchange follows from $|V_1|/|V|\le1$. Completing the square
gives the displayed integrand since the tilted first-coordinate mean is $c/(1+u)$.
Then $v=u/(1+u)$ gives $U\sim{\rm Beta}(1/2,3/2)$ with density
$2\sqrt{(1-v)/v}/\pi$. In particular $0<Y\le1$ for $t>0$.

The law of $t$ is $d\nu=e^{-t}dt$. Integrating first in $t$,
$$
 \Phi(q)=\int Y\,d\nu=\frac{\pi a}{4}\mathbb E(1+a^2U)^{-3/2}
 =\frac{\pi q}4(1-q^2)\mathbb E(1-q^2(1-U))^{-3/2}.
$$
With $d_j=\binom{2j}j/4^j$, the coefficients of $(1-z)^{-3/2}$ are
$(2j+1)d_j$, and $\mathbb E(1-U)^j=(2j+1)d_j/(j+1)$ by the beta integral
(or successive integration by parts). The series has nonnegative terms.
Multiplying by $1-q^2$ replaces $(2j+1)^2d_j^2/(j+1)$ by its difference
from the preceding coefficient, namely $d_j^2/(j+1)$ for $j\ge1$ by
$2jd_j=(2j-1)d_{j-1}$ (RankTwoBorell.projectionSeries). The constant is one. Thus
$$
 \Phi(q)=\frac{\pi q}4\sum_{j\ge0} c_j q^{2j},\qquad c_j=d_j^2/(j+1).
$$
Oddness of $h$ gives oddness of $\Phi$. Dominated convergence in the defining
coupling gives continuity up to $\Phi(1)=1$. Since $\Phi(q)/q$ increases to one,
the target ratio is at least one for nonnegative correlations including zero.
At $-q$ it is $A(q)=(1+\Phi(q))/(1+q)$, strictly below one for $0<q<1$
and one at $q=0,1$. The derivative of $A$ has the sign of
$$
 H(q)=(1+q)\Phi'(q)-1-\Phi(q)
 =\frac\pi4\sum_{j\ge0} c_j q^{2j}[1+2j(1+q)]-1 .
$$
On $(0,1)$, $H'=(1+q)\Phi''>0$ by the positive series.

##### Rational enclosure

Let $D_0=10^{70}$ and
$$
 p=6171263244078255047513881640529479696466579979242455324595935802715254,\quad
 l=p/D_0,\quad u=(p+1)/D_0 .
$$
RankTwoBorell.errorBounds, RankTwoBorell.rootSigns and RankTwoBorell.ratioBounds implement the
following explicit integer comparisons. For $d=5,239$, take the first 80 terms of
$\arctan(1/d)$, rounding the magnitudes down in units of $10^{-95}$.
There are 40 terms of each sign. Subtracting 40 units and adding 41 units
encloses the true value by the alternating bound $1/(161d^{161})<10^{-95}$.
Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ follows by doubling
twice (tangents $5/12$ and $120/119$) and subtracting the second angle
to obtain tangent one in $(0,\pi/2)$. This gives bounds $\pi_- ,\pi_+$
strictly between 3 and $22/7$.

For each endpoint $v=l,u$ form $S(v)$ and $P(v)$ by summing the first 210
terms of the series for $4\Phi(v)/(\pi v)$ and $4(H(v)+1)/\pi$, respectively.
Round each full summand down to the same units. RankTwoBorell.roundedSum uses the
factorial quotient $(2j)!/(j!)^2$, an integer by the binomial formula.
Each sum is a lower bound. An upper bound adds
$\delta=210\cdot10^{-95}+10^{-78}$ since $c_j\le1$, $v^2<2/5$ and
$$
 \sum_{j\ge210}(1+4j)(2/5)^j
 =\frac{(2/5)^{210}}{1-2/5}\left[1+4\left(210+\frac{2/5}{1-2/5}\right)\right]
 <10^{-78}.
$$
The exact comparisons are $\pi_+(P(l)+\delta)<4<\pi_-P(u)$.
Hence $H(l)<0<H(u)$, giving one root $q_*$, the unique minimum of $A$,
and $.617<l<q_*<u<.618$. By monotonicity of $\Phi$ and the positive denominators,
$$
 \frac{L}{D_0}<\frac{1+\pi_- l S(l)/4}{1+u}
 \le \alpha_2=A(q_*)\le
 \frac{1+\pi_+ u(S(u)+\delta)/4}{1+l}<\frac{L+2}{D_0},
$$
where $L=9349422282617332363211799290375930992822751738249768502787919783443566$.
Thus $-u<\rho_2=-q_*<-l$. RankTwoBorell.enclose checks the last implications given
the series bounds and monotonicity. For its real-line monotonicity hypothesis,
restrict $H$ to $[.617,.618]$ and continue with slope one on both exterior rays.

#### 2. From arbitrary inputs to centered planar maps

Fix any $0<q\le3/4$. For even and odd parts $f_e,f_o$ under $x\mapsto-x$,
simultaneous reflection cancels the mixed terms, so
$S_{-q}(f)=S_q(f_e)-S_q(f_o)$. For any square-integrable map $g$,
$S_q(g)\ge0$ by writing the pair as
$\sqrt q\,Z+\sqrt{1-q}\,N_i$ for independent standard $Z,N_1,N_2$ and
conditioning on $Z$, giving an expected squared norm.
The odd part is centered and has values in the closed unit disk by the triangle inequality.

Use Hwang, Neeman, Parekh, Thompson and Wright,
[arXiv:2111.01254v3, Theorem 6.1 and the definition immediately above it, PDF p. 28](https://arxiv.org/pdf/2111.01254v3#page=28).
For $0<q<1$ the maximum of $S_q$ over mean-zero maps into the **ball**
$B^k$ exists and, for $k\le n$, an orthogonal change of input coordinates
makes a maximizer depend only on the first $k$. Here $k=2$, $n\ge2$, and
the joint Gaussian law is invariant under the common orthogonal change.
The planar representative remains centered and disk-valued by the product law.
Consequently $S_q(f_o)$ is bounded above by the centered planar maximum.
This step uses no negative-correlation dimension theorem (see their §6.7).

#### 3. The planar maximum

Let $g$ be a centered disk-valued map on the plane. Given radii $r,s>0$
of the standard planar pair at correlation $q$, each angle is uniform and the
difference has density proportional to $\exp(z\cos\theta)$, $z=qrs/w$,
by the joint Gaussian density. Define $I_j(z)$ to be the $j$-th cosine
coefficient integrated against normalized arc length. Expanding
$\exp(z e^{i\theta}/2)\exp(z e^{-i\theta}/2)$ gives for $j\ge0$
$$
 I_j(z)=\sum_{k\ge0}\frac{(z/2)^{2k+j}}{k!(k+j)!}
 =\frac{(z/2)^j}{\sqrt\pi\,\Gamma(j+1/2)}
 \int_{-1}^1 e^{zv}(1-v^2)^{j-1/2}\,dv .
$$
The second equality follows by integrating even powers with beta integral
$B(k+1/2,j+1/2)$ and canceling factorials. Integration by parts on
$(1-v^2)^{j+1/2}$ gives $I_{j+1}/I_j$ as the average of $v$
under the displayed positive integrand, strictly below one and positive by the series.
Thus angular convolution has norm at most $\lambda=I_1/I_0$ on mean-zero
functions. Indeed the Fourier multipliers are $I_{|j|}/I_0$, and the expansion
of the kernel is absolutely convergent for fixed radii. Bessel's inequality for
finite orthogonal Fourier sums and a limit suffice for this bound.

Write $t=r^2/2$, $t'=s^2/2$ and $m(t)$ for the uniform shell mean of $g$.
At radius $r$ the remainder has mean zero and squared norm at most
$1-|m(t)|^2$. Conditional on both radii, Cauchy–Schwarz and $2ab\le a^2+b^2$
bound the stability integrand after angular averaging by
$$
 m(t)\cdot m(t')+\lambda\left[1-\frac{|m(t)|^2+|m(t')|^2}{2}\right].
$$
For $h$ the conditional expectation is exactly $\lambda$, the mean cosine
of the angle difference. In particular $\mathbb E(\lambda\mid t)=Y(t)$ by §1.
Use exchangeability, then the radial diagonalization in Part B §1.
Since $\int m\,d\nu=0$ removes $L_0$, we get
$$
 S_q(g)-\Phi(q)\le
 \sum_{j\ge1}q^{2j}\left|\int m L_j\,d\nu\right|^2-\int Y|m|^2\,d\nu
 \le -(1-.999)\int Y|m|^2\,d\nu\le0
$$
by (R) on each component. All shell quantities exist almost everywhere by
disintegration of the density, and the original integrands are bounded.

#### 4. Conclusion

The centered planar maximum is $\Phi(q)$, attained by $h$. By §2,
$S_{-q}(f)\ge-\Phi(q)=\Phi(-q)$ (RankTwoBorell.parityReduction checks the scalar
implication). Its $m$ is the centered planar maximum, $F=\Phi(q)$,
$s$ is the displayed radial sum and $y$ the weighted integral for a
maximizer. The dimension theorem supplies $\mathrm{odd}\le m$ and
RankTwoBorell.shell bounds the angular product using the two remainder norms. This holds for every $0<q\le3/4$, in particular at $q_*$ from §1.
At zero, independence gives $|\mathbb E f|^2\ge0=\Phi(0)$.
The isolated endpoint $-1$ is trivial by the unit bound. The interval
$(-1,-3/4)$ remains open in this argument.

### Part B. The centered radial inequality

Use $d\nu(t)=e^{-t}dt$ on $(0,\infty)$, $L_j(t)=\sum_{k=0}^j\binom jk(-t)^k/k!$,
$0<q\le b=3/4$, $a=q/\sqrt{1-q^2}$, $\beta=2/(\sqrt\pi a)$ and
$$
Y(t)=\frac{\sqrt t}{\beta}\mathbb E\, e^{-a^2tU},
\qquad U\sim{\rm Beta}(1/2,3/2).
$$
For every real $m\in L^2(\nu)$ with $\int m\,d\nu=0$,
$$
\sum_{j\ge1} q^{2j}\left(\int m L_j\,d\nu\right)^2
 \le \frac{999}{1000}\int Y m^2\,d\nu. \tag{R}
$$

#### 1. Spectral and moment identities

Summing the binomial formula gives $A_z(t)=\sum L_j(t)z^j=(1-z)^{-1}\exp(-tz/(1-z))$.
In each generating integral below, termwise integration near zero is justified
by bounding the absolute series by $(1-|z|)^{-1}\exp(t|z|/(1-|z|))$.
Even two such factors at $|z|,|w|<1/4$ leave exponential decay.
Integrating $A_z A_w$ against $\nu$ and against $t\nu$ gives respectively
$$
 (1-zw)^{-1},\qquad (1-z)(1-w)/(1-zw)^2.
$$
Thus the $L_j$ are orthonormal and $\int t L_j^2 d\nu=2j+1$.
They span the polynomials by their leading coefficients. If $v\in L^2(\nu)$
is orthogonal to all of them, $\int v(t)e^{zt}d\nu$ is analytic on $\Re z<1/2$
by Cauchy–Schwarz, also after any fixed number of derivatives on compact subsets.
All derivatives at zero vanish. The identity theorem gives zero at $z=-n$ for
every integer $n\ge0$. The finite signed pushforward of $v\nu$ by $t\mapsto e^{-t}$
therefore annihilates every polynomial on $[0,1]$. Polynomials approximate every
continuous function there, as seen by averaging its values at $k/N$ with
binomial $(N,x)$ probabilities and using uniform continuity and variance
$x(1-x)/N$ for $k/N$. Continuous cutoffs converging to interval indicators now
give zero measure. The map has a measurable inverse on its range, so $v=0$.

Let $R_q$ be conditional expectation of a function of $|Z'|^2/2$ given
$t=|Z|^2/2$ for a standard Gaussian pair in the plane with correlation $q$.
Both marginals are $\nu$ by polar coordinates. Completing the square with
$Z'=qZ+\sqrt{1-q^2}N$ for independent standard $N$ gives
$$
 R_q(e^{-u\,\cdot})(t)=\frac{\exp[-q^2tu/(1+(1-q^2)u)]}{1+(1-q^2)u}.
$$
Substitute $u=z/(1-z)$ to obtain $R_q A_z=A_{q^2z}$
(the two rational identities are in RankTwoBorell.laguerreTransform).
The conditional Gaussian has the requisite small exponential moments.
Coefficient comparison gives $R_q L_j=q^{2j} L_j$.
Conditional Jensen makes $R_q$ a contraction, so this diagonalization
extends from polynomials to all of $L^2(\nu)$.

For $d_j=\binom{2j}j/4^j$, the series of $(1-z)^{-1/2}$ has coefficients
$d_j\in(0,1]$. The same product integral with weight $1/\sqrt{\pi t}$ gives
$$
 \int A_z A_w\,\frac{d\nu}{\sqrt{\pi t}}
 =[(1-z)(1-w)(1-zw)]^{-1/2}.
$$
Its diagonal coefficient is $\sum_{k=0}^j d_k d_{j-k}^2\le\sum_{k=0}^j d_k d_{j-k}=1$.
With the extra factor $t$ the integral is
$\sqrt{(1-z)(1-w)}/[2(1-zw)^{3/2}]$.
These follow by substitution in the Gaussian integral and its first derivative.

#### 2. A uniform Laplace estimate

For every $s\ge0$,
$$
 (1+s/4)\mathbb E e^{-sU}\ge1.
$$
Multiply through by $e^s$. Write $A_j=\mathbb E(1-U)^j$. The beta integral
gives $A_0=1$ and $(2j+2)A_j=(2j+1)A_{j-1}$ for $j\ge1$.
The left coefficient of $s^j/j!$ is one at zero and for $j\ge1$ is
$$
 R_j=A_j+(j/4)A_{j-1}=A_{j-1}\frac{j^2+5j+2}{4(j+1)}.
$$
Here $R_1=1$ and $R_{j+1}\ge R_j$. After clearing the positive
denominators the sign is that of
$(2j+1)(j^2+7j+8)-2(j+2)(j^2+5j+2)=j(j-1)$
(RankTwoBorell.betaStep, betaCoefficients). The convergent series have
nonnegative terms, so comparison proves the assertion.

Keep the first $q^2$ **inside** the reciprocal estimate. Put $D=8/25$.
Taking $s=a^2t$ gives, for all $t>0$,
$$
 \frac{q^2}{Y(t)}\le
 \frac{2q\sqrt{1-q^2} + q^3 t/(2\sqrt{1-q^2})}{\sqrt{\pi t}}
 \le W(t):=\frac{1+Dt}{\sqrt{\pi t}} .
$$
The constant term uses $2uv\le u^2+v^2$, the slope uses
$b^6<4D^2(1-b^2)$. In weightBounds and majorant, the variable
$w$ denotes $\sqrt{1-q^2}$ and $r=\sqrt{\pi t}$.
This single comparison covers the entire indicated interval.

#### 3. Subtract a constant before bounding the norm

Write $E=\int Ym^2\,d\nu$, $z_j=q b^{j-1}\int mL_j\,d\nu$ for $j\ge1$,
and $P=\sum_{j\ge1} u_j b^{j-1}L_j$ for any finite vector $u$.
For any real $c$, centering and weighted Cauchy–Schwarz give
$$
 (\textstyle\sum u_j z_j)^2=(q\int m(P-c)\,d\nu)^2
 \le E\int W(P-c)^2\,d\nu.
$$
All moments exist, including at zero. Put $H_{ij}=\int W L_iL_j\,d\nu$.
The minimizing $c$ is $\int WP\,d\nu/H_{00}$, so the right side becomes
$E\sum B_{ij}u_i u_j$ with
$$
 B_{ij}=b^{i+j-2}(H_{ij}-H_{i0}H_{0j}/H_{00}),\qquad i,j\ge1
$$
(centering, schur, projectedEntry). Use $u_j=z_j$ for $1\le j\le11$,
zero elsewhere. Then $S=\sum_{j=1}^{11}z_j^2$ satisfies $S^2\le E Q$,
$Q=\sum_{i,j=1}^{11} B_{ij}z_i z_j$.

Here are the exact entries for the check. Set $c_j=4^j d_j$,
$e_0=1$, $e_j=c_j-4c_{j-1}$ for $j>0$ in this paragraph.
These are the scaled coefficients of the inverse square root and
square root of $1-z$. By the last two generating integrals of §1,
$$
 M_{ij}=25\cdot4^{i+j}H_{ij}
 =\sum_{k=0}^{\min(i,j)}4^kc_k
 [25c_{i-k}c_{j-k}+4(2k+1)e_{i-k}e_{j-k}].
$$
Indeed the slope is $D/2=4/25$ after integration and each term
has denominator $4^{i+j-k}$ before scaling (momentTerm).
$M_{00}=29$. With zero-based $i,j=0,\ldots,10$,
$$
 (25\cdot29\cdot4^{42}) B_{i+1,j+1}=
 3^{i+j}4^{40-2(i+j)}
 (29 M_{i+1,j+1}-M_{i+1,0}M_{0,j+1}).
$$
This is entryScale with $u=4^i,v=4^j,t=3^{i+j}$ and the three $M$
entries. The exponents are nonnegative. For
$$
 v=(100000,38222,22752,14167,9232,6195,4242,2946,2067,1463,1042)
$$
rowCertificate checks positive weights and all eleven strict inequalities
$\sum_j|B_{ij}|v_j<(983/1000)v_i$ by this common denominator.
For each ordered pair bound $2B_{ij}z_i z_j$ by
$|B_{ij}|(v_j z_i^2/v_i+v_i z_j^2/v_j)$ by a square.
Symmetry and summation give $Q\le .983 S$, hence $S\le .983 E$
also if $S=0$ (pairBound, weightedBlock, dualBlock).

#### 4. The infinite complement

For each $j\ge12$ take $u$ supported at $j$ with entry one, $c=0$.
By §1, $\sqrt t\le(1+t)/2$ and $1/\sqrt\pi<3/5$,
$$
 z_j^2\le E x^{j-1} H_{jj}\le
 E x^{j-1}(1+3D(j+1)/5),\qquad x=b^2=9/16.
$$
The scalar comparison is diagonal. All finite partial sums of these
multipliers are bounded by
$$
 \frac{x^{11}}{1-x}\left(1+\frac{3D}{5}
             \left(13+\frac{x}{1-x}\right)\right)<.016
$$
by traceStep, finiteTail and tailBounds. Pass to the increasing limit.
There are no cross terms between blocks in the sum of squares.
Since $q^{2j}\le q^2 b^{2j-2}$, radialSum gives (R).

#### 5. A genuine limit to this method

Even replacing $.999$ by $1$ and using the **exact** $Y$ cannot prove
(R) for $0<w=1-q^2\le2^{-34}$. Take $m=L_1=1-t$, centered with norm
one. In the beta density bound $\sqrt{1-u}$ by $e^{-u/2}$ and extend
the resulting positive integral to infinity. At $s=q^2t/w$ this yields
$Y\le\sqrt{s/(s+1/2)}$ by the gamma integral, in particular
$Y^2(2t+w)\le2t$ since $q^2\le1$.
On $w\le t\le1/4$ we have $(1-Y)t\ge w/6$ and
$e^{-t}(1-t)^2\ge(1-t)^3\ge(3/4)^3$ (dyadic).
For $k=0,\ldots,31$ integrate over $[2^k w,2^{k+1}w]$,
bounding $1/t$ below by the reciprocal of the upper endpoint. Thus
$$
 \int(1-Y)m^2\,d\nu\ge 32(3/4)^3 w/12>w
$$
(obstruction). So $E<1-w=q^2$, the left side of (R). Clipping $m$
at growing heights and subtracting its new mean preserves the strict
failure eventually by $L^2$ convergence and contraction of $R_q$.
Scale by the essential supremum to obtain a bounded witness. This
refutes the auxiliary radial estimate alone. The angular bound in §3
of Part A is one-sided, so no counterexample to Borell follows.
The endpoint $3/4$ is the extent of this certificate. We do not determine
the supremum of viable endpoints over all radial estimates.

### Part C. The reduction at one correlation

#### 1. Problem and comparator

For finite loopless undirected graphs with nonnegative rational edge weights,
maximize $\sum_{ij}w_{ij}(1-\langle f_i,f_j\rangle)/2$ over $f_i\in S^1$,
counting edges once. Normalizing by total weight gives the same relative
approximation problem. The graph Laplacian paired with the Gram matrix
is four times this objective. We prove promise NP-hardness under UGC
for each fixed ratio $R=\alpha_2+\epsilon\le1$, $\epsilon>0$. Ratios
above one are impossible on positive instances. A factor guarantee means
a feasible value or an estimate in $[R\,\mathrm{OPT},\mathrm{OPT}]$.
We draw no separate conclusion about randomized complexity classes.

[Briët, de Oliveira Filho and Vallentin, §6](https://arxiv.org/pdf/0910.5765v3)
give the projection guarantee for Laplacians. For unit SDP vectors
with dot product $u$, two independent standard Gaussian rows give
two standard planar images with cross covariance $uI_2$. Normalization
therefore gives expected edge value $(1-\Phi(u))/2$ versus $(1-u)/2$
in the SDP. At $u=1$ both vanish. Sum with nonnegative weights to
get at least $\alpha_2$ times the SDP, hence at least that fraction
of OPT in expectation, up to arbitrary optimization precision.
This identifies their $E_2$ with $\Phi$ and $v(2)$ with $\alpha_2$
of Part A §1. We claim the matching hardness threshold for this
graph problem. The more general PSD problem has a different guarantee.
We do not attribute a matching integrality-gap construction to BOV §6.

[HNPTW v3](https://arxiv.org/pdf/2111.01254v3), Definition C.1 and
Theorem C.2, use this same ratio. Theorem C.4(3) imports the conjectural
argument from §§10–11, with details omitted for rank two. We supply
those details below. In particular we prove the needed specialization
of their Theorem 10.1 directly. We never invoke C.4 or assume Conjecture 3.4.

#### 2. A disk-valued dictatorship test

Fix $\rho=\rho_2$, $q=-\rho\in(0,1)$, $F=\Phi(\rho)$,
$c=(1-\rho)/2$, $s=(1-F)/2=\alpha_2 c$.
Independently in each of $M$ positions sample unbiased signs $X_i,Y_i$
with pair probabilities $(1+\rho xy)/4$ at $(x,y)$.
Define $S(f)=\mathbb E\langle f(X),f(Y)\rangle$. The test score is
$(1-S(f))/2$ and the dictator $(X_i,0)$ scores $c$ (RankTwoBorell.dictator).
For every $\eta>0$ there are $m\ge1$ and $\tau>0$, independent of $M$,
such that for every disk-valued $f$ on this cube,
$$
 \max_i I_i(f)\le\tau\quad\Longrightarrow\quad S(f)\ge F-\eta,\qquad
 I_i(f)=\sum_{A\ni i,\ |A|\le m}\|\widehat f(A)\|^2.
$$

Use uniform Walsh coefficients as in HNPTW §7.7, Definitions 7.18–19.
The products $\chi_A=\prod_{i\in A}X_i$ form an orthonormal basis by
independence, zero means and counting. Thus Parseval gives total squared
coefficient mass at most one. For the two strings the cross moments vanish
unless both sets equal $A$, when the moment is $\rho^{|A|}$.
Consequently $S(f)=\sum_A \rho^{|A|}\|\widehat f(A)\|^2$, without a
centering requirement.

Choose $0<\lambda<1$ near one with $(1-\lambda^2)/(1-q)\le\eta/2$.
Smooth by replacing $\widehat f(A)$ by $\lambda^{|A|}\widehat f(A)$
to get the multilinear polynomial $P$. On the cube this is a conditional
average after multiplying by independent signs of mean $\lambda$, so
it stays in the disk. With $r=\lambda^2$,
$q^k(1-r^k)\le(1-r)/(1-q)$ by induction (smoothing). Even with
negative correlation, $S(P)\le S(f)+\eta/2$ (smoothSum).

Apply [Isaksson–Mossel v3, Theorem 3.6 and Lemma 3.8](https://arxiv.org/pdf/0903.3362v3)
in the joint form used in their proof of Theorem 7.1, equations (30)–(33).
Here is the entire interface.

* Each independent block is $(1,X_i,Y_i)$ with minimum atom
  $a=(1-q)/4>0$. The two nonconstant entries are centered with covariance
  matrix having diagonal one and off-diagonal $\rho$. Matching Gaussian
  blocks $(1,G_i,H_i)$ exist since $|\rho|<1$. Independence is across
  positions. Within a block covariance matching suffices (their Definition 3.2
  and Theorem 3.6). Each component below uses only one of the two signs.
* Use the four real outputs $(P(X),P(Y))$. All are multilinear in the
  blocks. Each variance is at most one. Put $\gamma=1-\lambda$ and
  $\tau=a^{18m}$. The theorem's cutoff
  $\log(1/\tau)/(18\log(1/a))$ equals the integer $m$. The variance
  above it is at most $\lambda^{2m}$ per output by Parseval (spectralTail
  with $r=\lambda^2$). Each degree-at-most-$m$ block influence is bounded
  by the corresponding unsmoothed vector sum $I_i(f)$ (spectralTail
  with cutoff zero after scaling, or termwise $\lambda^{2k}\le1$).
  In particular the paired coordinates do not double a component's influence.
* Let $\Pi$ be nearest-point projection to the closed disk. This nonempty
  compact convex set satisfies Lemma 3.8, so the projection is 1-Lipschitz.
  The test function $\Psi(x,y)=\langle\Pi x,\Pi y\rangle$ is
  $\sqrt2$-Lipschitz on $\mathbb R^4$ by expanding the difference and
  using the two unit bounds. The theorem bounds the absolute expectation
  change by $C_4\sqrt2\,\tau^{\gamma/(18\log(1/a))}$, tending to zero
  as $m\to\infty$. Choose $m$ so it is at most $\eta/2$.
  There is no assumption on the range of the Gaussian polynomial.
* Projection fixes the cube outputs. On Gaussian inputs the score inside
  the expectation is the dot product of **one and the same** measurable
  disk map $\Pi P$ at correlation $\rho$. If $M=1$ add one unused
  independent pair. By Part A the Gaussian expectation is at least $F$.
  In RankTwoBorell.lowInfluence take $G$ equal to that Gaussian expectation,
  $T=S(P)$, $S=S(f)$ and score $(1-S)/2$. The one-sided inequality
  $G\le T+\eta/2$ and the smoothing bound give the implication.

This uses precisely a disk inequality in all dimensions at the single
correlation. No assertion on nearby Gaussian correlations, a truncation
back to the sphere, or an independent majority-is-stablest hypothesis
enters the argument.

#### 3. Parameter order and the game

Assume HNPTW Definition 11.1 and Conjecture 11.2, the bipartite UGC.
For each sufficiently small $g>0$ there is a constant label count $M$
making it NP-hard to distinguish value at least $1-g$ from at most $g$,
where value is the maximum fraction of satisfied permutation constraints.
The displayed choice in their proof of Theorem 11.3 (p. 57) uses
$g=\epsilon\delta^2/(16M)$ while choosing $M$ from $g$. UGC supplies no
growth bound permitting this order. Their estimate before (48) already
bounds the list size by $2m/\delta$. The weaker $2M/\delta$ used in
(48) loses the needed independence. We instead decode directly by
influence mass, as follows.

Fix $0<12\eta<\epsilon$, then $m,\tau$ as above, then choose a rational
$0<g\le\min(\eta,\eta\tau/(2m))$, **then** $M$ by UGC. Discard isolated
vertices. Write $\pi_e$ for the constraint carrying labels from $u$ to
$v$ along an edge $e=(u,v)$. Sample $u$ proportional to degree, then two
incident constraints $e=(u,v),e'=(u,w)$ independently and uniformly.
Each individual constraint is marginally uniform over all edges. Use
vertices $(v,z)$, $z\in\{\pm1\}^M$, and sample the ordered pair
$$
 (v,X\circ\pi_e^{-1}),\qquad (w,Y\circ\pi_{e'}^{-1}).
$$
Here $(X\circ\pi^{-1})_j=X_{\pi^{-1}(j)}$. For now work in this ideal
distribution with the original real $\rho$.

In YES choose an optimal labeling $L$ and assign $(z_{L(v)},0)$.
With probability at least $1-2g$ both sampled constraints are satisfied
by the union bound. Conditional on any such pair both read the label
$L(u)$ and their expected edge value is $c$. Other edges contribute
nonnegatively. Thus the score is at least $c-2\eta$ (completeness).

In NO take **any** assignment $f_v$ of unit vectors. At $u$ set
$h_u(x)=\mathbb E_{e\mid u} f_v(x\circ\pi_e^{-1})$ in the disk.
Conditional independence and bilinearity give the exact conditional
score $A_u=(1-S(h_u))/2$ (independentMeans in each coordinate), even
when two draws can coincide. For every $i$,
$$
 I_i(h_u)\le\mathbb E_{e\mid u} I_{\pi_e(i)}(f_v).
$$
Indeed the coefficient at $T$ after permutation is the original one
at $\pi_e(T)$ by substitution into the Walsh expansion. This bijection
preserves size and carries membership of $i$ to membership of $\pi_e(i)$
(relabel). Average coefficients, apply meanSquare and sum over sets
and components (transfer).

At each $u$ select a label maximizing $I_i(h_u)$. At every $v$ sample
one label with mass at least $I_j(f_v)/m$ on $j$, assigning leftover
mass to label one. This is possible since
$\sum_j I_j(f_v)=\sum_{|T|\le m}|T|\|\widehat f_v(T)\|^2\le m$
(influenceBudget and decoderMass). This distribution depends only on $v$.
Let $p_u$ denote the conditional probability a uniform incident edge is
satisfied with these labels. For the selected $i$, $I_i(h_u)\le m p_u$
by transfer. Thus
$$
 A_u\le s+\eta/2+(m/\tau)p_u.
$$
If the maximum influence is small use §2. Otherwise the last term alone
exceeds one (decode). The expected fraction satisfied is at most $g$
since every deterministic labeling has that bound (RankTwoBorell.mixedLabels
with the product law on whole labelings and conditional satisfied fractions
at each left vertex). Averaging over $u$
gives score at most $s+\eta/2+mg/\tau\le s+\eta$ (RankTwoBorell.gameSound with $I$ the maximum influence, using soundness and gameGap).

#### 4. Rational graphs and a strict gap

Only now fix rational $\rho'\in(-1,0)$ with
$|\rho'-\rho|\le 2\eta/M$ by RankTwoBorell.rationalNoise with $M \ge 1$ and $\eta > 0$. Keep the first signs and couple the second
signs by common uniform thresholds for agreement. Each position differs
with probability $|\rho'-\rho|/2$. A union bound and scores in $[0,1]$
bound the change by $\eta$ for every assignment. In RankTwoBorell.coupling use the finite law of the
coupled strings and edge choices, the two scores, and one mismatch
indicator per position. RankTwoBorell.perturbation applies with
$\delta=|\rho'-\rho|$ and loss the absolute difference in mean scores.
This approximation requires no stability modulus for high-degree functions.
Sum the resulting rational probabilities of ordered pairs into undirected
weights, counting both orientations, then delete self-loops. Their score is
identically zero for unit assignments. No conditioning is done.
There are distinct endpoints with positive probability, for instance
drawing the same constraint twice with different strings.
If an algorithm uses normalized weights, multiply its answer by the
known retained total weight.

For fixed $\epsilon$ all parameters including $M$ and $\rho'$ are constants.
Enumerating degree-squared choices and $4^M$ sign pairs per choice costs
polynomial time. Rational probabilities use products of the input degrees,
the number of constraints and fixed denominators. Even summing by products
of all polynomially many denominators uses polynomially many bits.
The unnormalized YES and NO thresholds are $L=c-3\eta>0$ and
$U=s+2\eta$. We have
$$
 R L-U=\epsilon c-(3R+2)\eta\ge\epsilon/2-5\eta>0
$$
Apply RankTwoBorell.promiseThresholds with $(c,S,\alpha,\epsilon,\eta)
=(c,s,\alpha_2,\epsilon,\eta)$. Indeed $c\ge1/2$, $\alpha_2\ge0$,
$0<12\eta<\epsilon$, $R\le1$ and $s=\alpha_2 c$. It invokes RankTwoBorell.ratioGap
with $\mathrm{yes}=L$, $\mathrm{no}=U$ (both error bounds hold with equality),
then RankTwoBorell.rationalGap at $(L,U,R)$ using $U<RL$ and $R>0$.
We obtain fixed rationals $a<L$, $U<b<Ra$. In YES an $R$-approximation
returns at least $RL>Ra>b$, while in NO its value is at most $U<b$.
Thus comparison with $b$ suffices, with fixed positive slack even for
finite precision. The constants depend on the fixed factor alone. This proves §1.

## 5. Limitations and Open Questions

The interval $(-1,-3/4)$ remains open here. Part B.5 rules out this radial estimate near the endpoint. It leaves the original inequality undecided there. We give no classification of extremizers.

Hardness depends on UGC. The reduction follows the standard HNPTW and Heilman pattern. We have not independently verified a suggested parameter-order issue in HNPTW Theorem 11.3 and rely on no such objection. Part C orders the parameters directly.

The Gaussian analysis, invariance interface and complexity reduction are written proofs relying in particular on HNPTW Theorem 6.1 and Isaksson–Mossel Theorem 3.6. Lean checks scalar and finite steps with their stated hypotheses.

## 6. Provenance, Verification Summary, and References

This manuscript incorporates the disk extension of the circle argument and the single-correlation reduction. Both underwent internal review. The accompanying Lean module contains 51 supporting theorems. A1 isolates the unconditional integer check. The separate Python calculation expands Laguerre polynomials into monomials and recomputes the projected rows and tail using exact fractions.

### References

* Yeongwoo Hwang, Joe Neeman, Ojas Parekh, Kevin Thompson and John Wright. [Unique Games hardness of Quantum Max-Cut, and a conjectured vector-valued Borell’s inequality](https://arxiv.org/pdf/2111.01254v3). Theorem 6.1, §11 and Appendix C.
* Marcus Isaksson and Elchanan Mossel. [Maximally Stable Gaussian Partitions with Discrete Applications](https://arxiv.org/pdf/0903.3362v3). Theorem 3.6 and Lemma 3.8.
* Jop Briët, Fernando Mário de Oliveira Filho and Frank Vallentin. [The positive semidefinite Grothendieck problem with rank constraint](https://arxiv.org/pdf/0910.5765v3). Section 6.
