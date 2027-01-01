# Global Uniqueness of the Figure-Eight Action Minimizer for Homogeneous Potentials

**scidis** · 2027-01-01 · v1.0.0

## Abstract

We consider the planar three-body problem with unit masses and attractive homogeneous potential $U_\alpha(q) = \sum_{1 \le i < j \le 3} |q_i - q_j|^{-\alpha}$ for real $\alpha > 0$. Let $H$ be the space of $T$-periodic $H^1$ loops invariant under the order-12 Chenciner–Montgomery ($D_6$) symmetry group of the figure eight (collisions, uncentered loops, and nonzero angular momentum all permitted). We prove analytically—with no computer-assisted inequalities or interval arithmetic—that for every $T > 0$ and every real $\alpha > 0$ (in particular every $\alpha \in [1, 2]$), the action $A_\alpha(q) = \int_0^T (\frac12 \sum_{i=1}^3 |q_i'|^2 + U_\alpha(q))\,dt$ restricted to $H$ attains its minimum at exactly four loops: a collision-free figure-eight choreography $x_8^\alpha$ consisting of two simple lobes meeting transversely at the origin, its rotation by $\pi$, and their reflections in the coordinate axes. At $\alpha = 1$, $x_8^1$ coincides up to these four isometries with the computer-certified Newtonian minimizer of Stavriianov (`arXiv:2612.12537`, Theorem 1). As a corollary of Fujiwara–Montgomery (`arXiv:math/0308252v2`, Section 5, Theorem 3) applied to $x_8^\alpha$, each lobe of $x_8^\alpha$ is convex (in fact, has strictly signed curvature along $(0, T/2)$ and bounds a strictly convex compact region, for which we also give an alternative self-contained Riccati proof). We also prove via an explicit time-dependent Riccati Hamilton–Jacobi calibration that a collision-free critical orbit in $H$ is globally minimizing if and only if it has no collinear configuration in the open fundamental twelfth-period segment $(0, T/12)$; that every minimizer has Morse index and nullity $0$ in $H$; that after normalizing the terminal isosceles signs, $\alpha \mapsto x_8^\alpha$ is real analytic on $(0, \infty)$; and that for $\alpha \in [1, 2]$ an explicit exponent-independent quadratic $H^1$ stability bound and action gap (far too weak for practical numerical use) separate the four minimizers from collisions and all other equivariant collision-free homotopy classes.

---

## 1. Introduction and Prior Work

Moore [1] discovered numerically and Chenciner and Montgomery [2] proved variationally that the planar equal-mass Newtonian three-body problem ($\alpha = 1$) admits a collision-free periodic choreography shaped like a figure eight, obtained by minimizing the Lagrangian action over $T$-periodic $H^1$ loops invariant under a dihedral symmetry group of order $12$ (denoted $D_6$ in [2, 7] and $D_{12}$ in [3]). Fujiwara and Montgomery [4, Section 5, Theorem 3] (`arXiv:math/0308252v2`) proved convexity of the lobes for any three-body potential $V = \sum_{i<j} f(r_{ij})$ with $f'(r) > 0$ and $r^{-1} f'(r)$ strictly decreasing and any $D_6$-invariant, collision-free planar solution that is never collinear or isosceles inside a fundamental domain (their Corollary 1 listed only $\alpha > 2$ and an open interval around $\alpha = 1$ because those were the exponents where they cited existence). Thus lobe convexity for $x_8^\alpha$ (Corollary T3) is a corollary of their theorem rather than a new convexity result; we include an alternative self-contained Riccati proof in §7. Fukuda, Fujiwara, and Ozaki [5] studied Morse-index bifurcations numerically across homogeneous potentials $-r^{-\alpha}$ ($\alpha \ge 0$), reporting only two Morse-index-changing points ($\alpha = 0.9966$ with symmetry $D_y$ and $\alpha = 1.3424$ with non-choreographic symmetry $D$, bifurcating to $D_x$ and $D_2$); that no bifurcations occur inside the full $D_6$ symmetry sector is inferred from those lower reported symmetry types rather than proved directly.

Whether the action minimizer in $H$ is unique remained open for 26 years:

- **Strong-force endpoint ($\alpha = 2$).** Montgomery [6, Section 2.1 Corollary] showed that for zero energy, zero angular momentum, and equal masses under $1/r^2$, the Jacobi–Maupertuis metric on the thrice-punctured shape sphere has negative Gaussian curvature everywhere except the two Lagrange points, implying uniqueness *within a fixed free homotopy class* modulo rotation and scaling. This does not by itself exclude colliding competitors, nonzero-angular-momentum loops, or competing $D_6$-equivariant homotopy classes winding around binary collisions.
- **Newtonian endpoint ($\alpha = 1$).** Stavriianov [7, Theorem 1] (posted 2026-12-08) proved uniqueness in $H$ for $\alpha = 1$ via a computer-assisted Hamilton–Jacobi calibration in shape space using 13,248 cells ($\approx 1.3 \times 10^9$ interval sub-boxes) and certified tube/field checks, establishing Morse index and nullity $0$ in $H$. In Section 10, Open Question (3), Stavriianov explicitly asked: *"is there a proof for all $\alpha \in [1, 2]$, joining the Newtonian case to the strong force?"*
- **Subsequent December 2026 literature.** A dated search of arXiv (`math.DS`, `math-ph`, `math.AP`, `math.OC`, `physics.class-ph`) conducted on 2027-01-01 found two subsequent preprints touching the figure eight or strong-force three-body problem: Maissouradze [8] (`arXiv:2612.29181`, 2026-12-12) computing Morse indices of the Newtonian figure eight on full spatial and choreographic loop spaces (not uniqueness in $H$), and Stavriianov [9] (`arXiv:2612.42198`, 2026-12-25) analyzing two-letter orbits for unequal masses $(1, 1, m)$ at $\alpha = 2$, zero energy, and zero angular momentum. To our knowledge as of 2027-01-01, no published or preprint proof resolves uniqueness in $H$ across $\alpha \in [1, 2]$ (or $\alpha > 0$), and no purely analytical proof covers $\alpha = 1$.

Whereas Stavriianov [7, Section 3.1, Lemma 3] builds a computer-verified, time-dependent piecewise-polynomial subsolution $S(t, x) = t^{1/3} w(x / t^{4/3})$ in shape space for the single Newtonian exponent $\alpha = 1$, our proof obtains uniqueness for every $\alpha > 0$—and a purely analytical proof at $\alpha = 1$—from two elementary ingredients:

1. **Enlarging the target plane to $\mathbb{R}^4$** with an orthogonally split terminal condition. For any regularized potential $(x_{ij} + \epsilon)^{-\alpha/2}$, the free initial Euler condition confines the Cauchy data to at most two dimensions, collapsing the minimizer back to the plane while freeing two orthogonal directions. Differentiating along an orthogonal copy of any competitor yields a virial inequality that rules out all collisions (including endpoints) as $\epsilon \downarrow 0$ and gives an exact convex action-gap identity over all of $\mathbb{R}^4$.
2. **A time-dependent Riccati Hamilton–Jacobi calibration** $M(t) = (X(t)|_D)^{-1} X'(t)$ on the centered label plane $D = \mathbf{1}^\perp$. Its explicit time dependence accommodates negative energy for every $\alpha \in (0, 2)$ as well as zero energy at $\alpha = 2$, yields the converse minimality criterion, provides an alternative self-contained proof of strict convexity of both lobes (complementing Corollary T3 from Fujiwara–Montgomery [4, Theorem 3]), establishes nondegeneracy and real-analytic continuation, and delivers explicit (though numerically far too weak to be practical) uniform $H^1$ stability constants across $\alpha \in [1, 2]$.

---

## 2. Exact Symmetry Class and Segment Enlargement

Fix $T > 0$ and real $\alpha > 0$, and put $L = T/12$ and $\beta = \alpha/2 > 0$. Write $q = (q_1, q_2, q_3)$ for ordered triples of planar positions, $R = \operatorname{diag}(1, -1)$ for reflection in the horizontal axis, and $P_{ij}$ for the operator exchanging labels $i$ and $j$.

Define the two adjacent time mirrors on $T$-periodic loops by
$$
  (\tau_0 \cdot q)(t) = -P_{12}\, q(-t), \qquad
  (\tau_1 \cdot q)(t) = R P_{23}\, q(2L - t).
  \tag{1}
$$
Both are involutions ($\tau_0^2 = \tau_1^2 = \mathrm{id}$). Their product $\sigma = \tau_1 \tau_0$ acts as
$$
  (\sigma \cdot q)(t) = -R P_{23} P_{12}\, q(t - 2L) = -R\,(q_2, q_3, q_1)(t - 2L),
$$
so $\sigma$-invariance reads $q(t + 2L) = -R(q_2(t), q_3(t), q_1(t))$. In particular,
$$
  q(t + 4L) = (q_3(t), q_1(t), q_2(t)), \qquad
  q(t + 6L) = -R\,q(t), \qquad
  q(t + 12L) = q(t).
$$
Since $\tau_0 \sigma \tau_0^{-1} = \sigma^{-1}$ and $\sigma$ has order $6$, the group $G = \langle \tau_0, \tau_1 \rangle$ is dihedral of order $12$ ($D_6$).

**Equivalence with Chenciner–Montgomery / Stavriianov [2, 7].** In [7, Section 2.2], the symmetry group of [2] is generated by
$$
  (\mathfrak{s} \cdot x)(t) = (\Sigma x_3, \Sigma x_1, \Sigma x_2)(t - 2L), \qquad
  (\mathfrak{r} \cdot x)(t) = (-x_1, -x_3, -x_2)(-t),
$$
where $\Sigma = \operatorname{diag}(-1, 1) = -R$. Define the relabeling-and-time-reversal isomorphism $\Phi$ by $(\Phi \cdot x)(t) = (x_2(-t), x_3(-t), x_1(-t))$. Direct computation (also checked by exact group closure in `verification/check_identities.py`) gives
$$
  \Phi \mathfrak{r} \Phi^{-1} = \tau_0, \qquad
  \Phi \mathfrak{s}^{-1} \Phi^{-1} = \sigma, \qquad
  \Phi (\mathfrak{r}\mathfrak{s}) \Phi^{-1} = \tau_1,
$$
so $\Phi \langle \mathfrak{s}, \mathfrak{r} \rangle \Phi^{-1} = G$. Thus $H = \{q \in H^1(\mathbb{R}/T\mathbb{Z}, (\mathbb{R}^2)^3) : g \cdot q = q \;\forall g \in G\}$ is *exact* equality (up to fixed relabeling and time reversal) with the space $\mathcal{H}$ of [2, 7]. Since $G$ acts faithfully on $\mathbb{R}/T\mathbb{Z}$ and planar orthogonal maps act trivially on time, an isometry $O \in O(2)$ preserves $H$ if and only if it preserves the fixed-point subspaces of $\tau_0$ and $\tau_1$, i.e., commutes with $R$. These are precisely the four elements of $\mathcal{G} = \{I, -I, R, -R\}$: identity, rotation by $\pi$, reflection in the horizontal axis, and reflection in the vertical axis.

**Reduction to the twelfth-period segment.** The twelve images of $[0, L]$ under $G$ tile $\mathbb{R}/T\mathbb{Z}$ with disjoint interiors. Restricting to $[0, L]$ gives a bijection between $H$ and $H^1([0, L], (\mathbb{R}^2)^3)$ segments satisfying the endpoint conditions
$$
  q(0) \in E := \{q : q_3 = 0,\; q_1 = -q_2\}, \qquad
  q(L) \in B := \{q : R q_1 = q_1,\; R q_2 = q_3\}.
  \tag{2}
$$
Indeed, (2) guarantees continuous gluing at $t = 0$ (via $\tau_0$), at $t = L$ (via $\tau_1$), and at $t = 2L$ (since $q(2L^-) = R P_{23} q(0) = (Rq_1(0), 0, -Rq_1(0)) = -R(q_2(0), q_3(0), q_1(0)) = q(2L^+)$), with no velocity constraints required for $H^1$; periodicity follows from $\sigma^6 = \mathrm{id}$. Every tile contributes the same action, so $A_\alpha(q) = 12 F_0(q|_{[0,L]})$, where
$$
  K(q) = \frac12 \int_0^L \sum_{i=1}^3 |q_i'|^2\,dt, \qquad
  x_{ij}(q) = |q_i - q_j|^2, \qquad
  F_\epsilon(q) = K(q) + \sum_{1 \le i < j \le 3} \int_0^L (x_{ij}(q) + \epsilon)^{-\beta}\,dt
$$
for $\epsilon \ge 0$, with the convention $0^{-\beta} = +\infty$.

**Centering.** Let $m = (q_1 + q_2 + q_3)/3$. Since $-P_{12}$ sends $m \mapsto -m$ and $R P_{23}$ sends $m \mapsto Rm$, the centered segment $q - m$ satisfies (2) with unchanged potential, while $K(q) = K(q - m) + \frac32 \int_0^L |m'|^2\,dt$. Because $q(0) \in E$ forces $m(0) = 0$, we have $\int_0^L |m'|^2\,dt = 0 \iff m \equiv 0$. Hence all minimizers of $F_0$ are centered, and for centered configurations ($q_1 + q_2 + q_3 = 0$), the condition $q(L) \in B$ is equivalent to
$$
  q_1(L) \in \mathbb{R} e_1, \qquad q_2(L) - q_3(L) \in \mathbb{R} e_2,
$$
since $q_2(L) + q_3(L) = -q_1(L) \in \mathbb{R} e_1$ automatically forces $R(q_2 + q_3) = q_2 + q_3$ and $R(q_2 - q_3) = -(q_2 - q_3)$, which together are equivalent to $R q_2 = q_3$.

**Enlargement to $\mathbb{R}^4$.** Let $\mathbb{R}^4 = U \oplus V$ with perpendicular 2-planes $U, V$, and fix unit vectors $u_1 \in U$, $v_1 \in V$ so that the original physical plane is $\Pi = \operatorname{span}\{u_1, v_1\}$. Fix also unit vectors $u_2 \in U \cap u_1^\perp$ and $v_2 \in V \cap v_1^\perp$, setting $\Pi^\perp = \operatorname{span}\{u_2, v_2\}$. Define the enlarged admissible Hilbert space
$$
  \mathcal{X}_4 = \bigl\{q \in H^1([0, L], (\mathbb{R}^4)^3) : q_1 + q_2 + q_3 = 0,\; q_3(0) = 0,\; q_1(0) = -q_2(0),\; q_1(L) \in U,\; q_2(L) - q_3(L) \in V\bigr\},
$$
and the centered planar admissible subspace $\mathcal{X} = \{q \in \mathcal{X}_4 : q(t) \in \Pi \;\forall t\}$. The endpoint conditions intersect trivially: a constant path in $\mathcal{X}_4$ has $q_1 = -q_2 \in U$ and $q_2 - q_3 = -q_1 \in V$, hence $q_1 \in U \cap V = \{0\}$ and $q \equiv 0$. By compact embedding $H^1([0, L]) \hookrightarrow C^0([0, L])$, the derivative norm $\|q'\|_{L^2} = \sqrt{2 K(q)}$ is an equivalent norm on $\mathcal{X}_4$ (if unit-norm $q^{(n)} \in \mathcal{X}_4$ had $\|(q^{(n)})'\|_{L^2} \to 0$, a uniformly convergent subsequence would limit to a nonzero constant in $\mathcal{X}_4$, impossible).

**Gram matrix identity.** For any centered $q = (q_1, q_2, q_3)$ in any Euclidean space, let $G(q) = (q_i \cdot q_j)_{i,j=1}^3$, $D(q) = (x_{ij}(q))_{i,j=1}^3$, and $H_0 = I_3 - \frac13 \mathbf{1}\mathbf{1}^\top$. Since $D = r\mathbf{1}^\top + \mathbf{1}r^\top - 2G$ with $r_i = |q_i|^2$ and $H_0 \mathbf{1} = 0$, $H_0 G H_0 = G$, we have
$$
  G(q) = -\frac12 H_0 D(q) H_0.
  \tag{3}
$$
In particular, $G(q)$ determines $D(q)$ and conversely. Also, by centering,
$$
  x_{12}(q) - x_{13}(q) = -3\,q_1 \cdot (q_2 - q_3), \qquad
  x_{13}(q) - x_{23}(q) = 3\,(|q_1|^2 - |q_2|^2) = -3\,(2 q_1 + q_3) \cdot q_3.
  \tag{4}
$$

---

## 3. Main Results

<a id="t1"></a>
**Theorem T1 (Global uniqueness and figure-eight identification).** *For every $T > 0$ and every real $\alpha > 0$ (in particular every $\alpha \in [1, 2]$), in the planar three-body problem with masses $1, 1, 1$ and potential $U_\alpha(q) = \sum_{1 \le i < j \le 3} |q_i - q_j|^{-\alpha}$, the action $A_\alpha(q) = \int_0^T (\frac12 \sum_{i=1}^3 |q_i'|^2 + U_\alpha(q))\,dt$ on the space $H$ of $T$-periodic $H^1$ loops invariant under the order-12 Chenciner–Montgomery ($D_6$) symmetry group (collisions, uncentered loops, and nonzero angular momentum all permitted) attains its minimum at exactly four loops: a collision-free figure-eight choreography $x_8^\alpha$ consisting of two simple lobes meeting transversely at the origin, its rotation by $\pi$, and their reflections in the horizontal and vertical axes. At $\alpha = 1$, $x_8^1$ coincides up to these four isometries with the certified Newtonian minimizer of Stavriianov (`arXiv:2612.12537`, Theorem 1).*

<a id="t2"></a>
**Theorem T2 (Quadratic calibration converse, nondegeneracy, and analytic continuation).** *For every $T > 0$ and every real $\alpha > 0$, a collision-free critical orbit of $A_\alpha$ in $H$ is globally minimizing in $H$ if and only if it has no collinear configuration in the open fundamental twelfth-period segment $(0, T/12)$ (established via an explicit time-dependent Riccati Hamilton–Jacobi calibration). Every minimizer has Morse index and nullity $0$ in $H$, and after normalizing the terminal isosceles signs ($p, z > 0$), the map $\alpha \mapsto x_8^\alpha$ is real analytic on $(0, \infty)$.*

<a id="t3"></a>
**Corollary T3 (Strict convexity of the lobes; corollary of Fujiwara–Montgomery [4, Theorem 3]).** *For every $T > 0$ and every real $\alpha > 0$, as a corollary of Fujiwara–Montgomery [4, Section 5, Theorem 3] (`arXiv:math/0308252v2`) applied to $x_8^\alpha$, each of the two simple lobes of the minimizing figure-eight choreography $x_8^\alpha$ is convex (in fact, has strictly signed curvature along its entire open arc $(0, T/2)$ and bounds a strictly convex compact region, as also proved independently without citing [4] in §7).*

<a id="t4"></a>
**Theorem T4 (Explicit uniform $H^1$ stability and action gap on $[1, 2]$).** *For every $T > 0$ and every real $\alpha \in [1, 2]$, with $L = T/12$ and the explicit exponent-independent constants*
$$
  C = \frac{5}{4L} + \frac{13L}{4}, \qquad
  \Omega = \frac{25}{8L}, \qquad
  d = \frac{L}{100C}, \qquad
  b_0 = 5\sqrt{(C+1)L}, \qquad
  \rho = 2b_0^2,
$$
$$
  P = \sqrt{\frac{2C}{L}} + 2b_0\Omega, \qquad
  J = \frac{2b_0 L}{d^2}, \qquad
  A_0 = \sqrt{2L}(1 + PJ),
$$
$$
  A_1 = \sqrt{\frac{2}{L}}\left(\frac{2J}{L}\right)^2\!\left(\sqrt{\frac{4\rho^3}{3}} + (2b_0 + A_0)A_0\sqrt{L}\right), \qquad
  \Lambda = \max\!\left\{\sqrt{2 + 2\Omega A_0^2} + \sqrt{2C}\,A_1,\; 2\sqrt{2(C+1)}\right\},
$$
*every $Y \in H$ satisfies*
$$
  A_\alpha(Y) - A_\alpha(x_8^\alpha) \ge \Lambda^{-2} \min_{O \in \{I, -I, R, -R\}} \int_0^T \sum_{i=1}^3 \bigl|Y_i' - O(x_8^\alpha)_i'\bigr|^2\,dt.
$$
*Moreover, whenever $A_\alpha(Y) - A_\alpha(x_8^\alpha) < 12 d^2 / (25 L \Lambda^2)$, the loop $Y$ is collision-free and equivariantly homotopic (via straight-line interpolation in $H$) to one of the four minimizers. These constants are explicit but far too weak for practical numerical use (e.g., at $L = 1$, $\Lambda \approx 1.0 \times 10^{32}$, $\Lambda^{-2} \approx 9.9 \times 10^{-65}$, and the action gap is $\approx 2.3 \times 10^{-70}$, vs. $A_\alpha(x_8^\alpha) \le 12C = 54$).*

---

## 4. Existence, Collision Exclusion, and Counting (Part of T1)

**Regularized minimization in $\mathbb{R}^4$.** Fix $\epsilon > 0$. Since $F_\epsilon \ge 0$ is weakly lower semicontinuous in $K$, continuous under uniform convergence in the regularized potential, and coercive on $\mathcal{X}_4$ (by equivalence of $\|q'\|_{L^2}$ and $\|q\|_{H^1}$), the direct method gives a minimizer $q_\epsilon \in \mathcal{X}_4$. For any compactly supported centered variation $\eta$, the first variation vanishes; since the right-hand side of
$$
  q_i'' = 2\beta \sum_{j \ne i} (q_j - q_i)\,(x_{ij} + \epsilon)^{-1-\beta}
  \tag{5}
$$
is antisymmetric in $(i, j)$ and hence sums to zero over $i$, the Lagrange multiplier for centering vanishes and $q_\epsilon$ solves (5) weakly. By $H^1 \hookrightarrow C^0$ and bootstrapping, $q_\epsilon \in C^\infty([0, L], (\mathbb{R}^4)^3)$ (in fact real analytic) solves (5) classically up to both endpoints.

Integrating by parts against any centered $\eta \in \mathcal{X}_4$ with $\eta(L) = 0$ gives $\sum_{i=1}^3 q_{\epsilon,i}'(0) \cdot \eta_i(0) = 0$. Since $\eta_1(0) = -\eta_2(0) \in \mathbb{R}^4$ is arbitrary and $\eta_3(0) = 0$, this yields $q_{\epsilon,1}'(0) = q_{\epsilon,2}'(0)$. By centering,
$$
  q_{\epsilon,1}'(0) = q_{\epsilon,2}'(0) = -\tfrac12 q_{\epsilon,3}'(0).
  \tag{6}
$$
Consequently all three initial positions and all three initial velocities of $q_\epsilon$ lie in $S = \operatorname{span}\{q_{\epsilon,1}(0), q_{\epsilon,3}'(0)\}$, which has $\dim S \le 2$. Orthogonal reflection fixing $S$ pointwise preserves (5) and the Cauchy data at $t = 0$, so Picard–Lindelöf uniqueness forces $q_\epsilon(t) \in S$ for all $t \in [0, L]$.

At $t = L$, the vectors $q_{\epsilon,1}(L) \in U$ and $q_{\epsilon,2}(L) - q_{\epsilon,3}(L) \in V$ lie in $S$ and are orthogonal. Choose an orthonormal pair $\{f_1, f_2\}$ spanning a 2-plane containing $S$ with $q_{\epsilon,1}(L) \in \mathbb{R} f_1$ and $q_{\epsilon,2}(L) - q_{\epsilon,3}(L) \in \mathbb{R} f_2$ (possible whether one or both vectors vanish). Extend $f_1 \mapsto u_1, f_2 \mapsto v_1$ to an orthogonal transformation $O \in O(4)$, and set $u_\epsilon = O q_\epsilon$. Then $u_\epsilon \in \mathcal{X}$ (planar, centered, satisfying both endpoint conditions) and still minimizes $F_\epsilon$ over the entire enlarged space $\mathcal{X}_4$.

**Orthogonal-copy virial inequality.** For any planar $v = v^{(1)} u_1 + v^{(2)} v_1 \in \mathcal{X}$, define its orthogonal copy $\tilde v = v^{(1)} u_2 + v^{(2)} v_2 \in \mathcal{X}_4$ lying in $\Pi^\perp$. For every $h \ge 0$, the path $u_\epsilon + \sqrt{h}\,\tilde v$ belongs to $\mathcal{X}_4$, and pointwise orthogonality gives $K(u_\epsilon + \sqrt{h}\,\tilde v) = K(u_\epsilon) + h K(v)$ and $x_{ij}(u_\epsilon + \sqrt{h}\,\tilde v) = x_{ij}(u_\epsilon) + h x_{ij}(v)$. Since $\epsilon > 0$ keeps denominators bounded below by $\epsilon$, differentiating $F_\epsilon(u_\epsilon + \sqrt{h}\,\tilde v)$ at $h = 0^+$ yields
$$
  K(v) \ge \beta \sum_{1 \le i < j \le 3} \int_0^L \bigl(x_{ij}(u_\epsilon) + \epsilon\bigr)^{-1-\beta} x_{ij}(v)\,dt \qquad \forall v \in \mathcal{X}.
  \tag{7}
$$

**Collision-free trial path and passage to $\epsilon \downarrow 0$.** Writing $s = t/L \in [0, 1]$, define the fixed admissible planar trial $v_* \in \mathcal{X}$ by
$$
  v_{*,1}(t) = u_1, \qquad
  v_{*,2}(t) = (-1 + s/2) u_1 + s v_1, \qquad
  v_{*,3}(t) = -v_{*,1}(t) - v_{*,2}(t).
$$
Its squared distances are
$$
  x_{12}(v_*) = \tfrac54(s - \tfrac45)^2 + \tfrac{16}{5} \ge 1, \qquad
  x_{13}(v_*) = 1 + s + \tfrac54 s^2 \ge 1, \qquad
  x_{23}(v_*) = 5(s - \tfrac15)^2 + \tfrac45 \ge \tfrac45,
  \tag{8}
$$
and its kinetic energy is $K(v_*) = \frac12 \int_0^L 2\bigl((\frac{1}{2L})^2 + (\frac{1}{L})^2\bigr)\,dt = \frac{5}{4L}$. Thus $K(u_\epsilon) \le F_\epsilon(u_\epsilon) \le F_0(v_*) < \infty$ uniformly in $\epsilon > 0$. By weak compactness in $\mathcal{X}$ and compact embedding into $C^0$, along a sequence $\epsilon_n \downarrow 0$ we have $u_{\epsilon_n} \rightharpoonup u$ weakly in $\mathcal{X}$ and uniformly on $[0, L]$.

Applying Fatou's lemma to (7) with $v = v_*$ and using $x_{ij}(v_*) \ge \frac45$ gives $\int_0^L x_{ij}(u)^{-1-\beta}\,dt < \infty$ for each pair $(i, j)$. If $x_{ij}(u)(t_0) = 0$ at any $t_0 \in [0, L]$ (endpoint included), then Cauchy–Schwarz gives
$$
  x_{ij}(u)(t) = \left|\int_{t_0}^t (u_i' - u_j')\,d\tau\right|^2 \le |t - t_0| \int_0^L 2\bigl(|u_i'|^2 + |u_j'|^2\bigr)\,d\tau \le 4 K(u)\,|t - t_0|.
$$
Since $\beta > 0$, $|t - t_0|^{-1-\beta}$ is nonintegrable on $[0, L]$ for every $t_0 \in [0, L]$, a contradiction. Hence $u$ is collision-free on $[0, L]$. For every $w \in \mathcal{X}_4$, lower semicontinuity of $K$, uniform convergence of $u_{\epsilon_n}$ away from collision, and $F_{\epsilon_n}(w) \le F_0(w)$ yield
$$
  F_0(u) \le \liminf_{n \to \infty} F_{\epsilon_n}(u_{\epsilon_n}) \le \liminf_{n \to \infty} F_{\epsilon_n}(w) \le F_0(w),
$$
so the planar path $u \in \mathcal{X}$ minimizes $F_0$ over the entire enlarged space $\mathcal{X}_4$.

**Exact action-gap identity over $\mathcal{X}_4$.** Because $x_{ij}(u)$ is uniformly bounded below by a positive constant on $[0, L]$, uniform convergence lets us pass to the limit in (7), obtaining $Q_u(v) \ge 0$ for every $v \in \mathcal{X}$, where
$$
  Q_u(w) := K(w) - \beta \sum_{1 \le i < j \le 3} \int_0^L x_{ij}(u)^{-1-\beta} x_{ij}(w)\,dt.
$$
For any $w \in \mathcal{X}_4$, decompose $w = w^{(1)} + w^{(2)}$ orthogonally with $w^{(1)} \in \mathcal{X}$ (in $\Pi$) and $w^{(2)} \in \mathcal{X}_4$ lying in $\Pi^\perp$ (which is isometric to a copy of $\mathcal{X}$). Both kinetic energy and squared distances split additively, so $Q_u(w) = Q_u(w^{(1)}) + Q_u(w^{(2)}) \ge 0$ for **every** $w \in \mathcal{X}_4$. Moreover, differentiating $F_0(cu) = c^2 K(u) + c^{-2\beta} \sum_{i<j}\int_0^L x_{ij}(u)^{-\beta}\,dt$ at $c = 1$ gives $Q_u(u) = 0$. Setting $f(s) = s^{-\beta}$ ($f(0) = +\infty$, $f'(s) = -\beta s^{-1-\beta}$, $f''(s) = \beta(1+\beta) s^{-2-\beta} > 0$ on $(0, \infty)$), and writing $x = x_{ij}(u), y = x_{ij}(w)$, we obtain for every $w \in \mathcal{X}_4$ (in the extended-real sense if $w$ has collisions):
$$
  F_0(w) - F_0(u) = Q_u(w) + \sum_{1 \le i < j \le 3} \int_0^L \bigl[f(y) - f(x) - f'(x)(y - x)\bigr]\,dt.
  \tag{9}
$$
Both terms on the right are nonnegative, and by strict convexity of $f$ on $(0, \infty)$ (plus $+\infty$ at $y = 0$), the integrand vanishes if and only if $y = x$. Therefore **every minimizer $w \in \mathcal{X}_4$ has identical squared distances $x_{ij}(w) \equiv x_{ij}(u)$ on $[0, L]$**. In particular, every minimizer in $\mathcal{X}$ is collision-free, real analytic on $[0, L]$, solves (5) with $\epsilon = 0$, satisfies the initial condition (6), and has conserved total angular momentum $\mathcal{J}(q) = \sum_{i=1}^3 q_i \wedge q_i' \equiv 0$ (here $a \wedge b = a_1 b_2 - a_2 b_1$), since $\mathcal{J}' = 0$ by (5) and $\mathcal{J}(0) = q_1(0)\wedge q_1'(0) + (-q_1(0))\wedge q_1'(0) + 0 = 0$.

**Exact count of four lifts.** Let $u, v \in \mathcal{X}$ be any two minimizers. By $x_{ij}(u) \equiv x_{ij}(v)$ and (3), $G(u(t)) \equiv G(v(t))$ for all $t \in [0, L]$. Since $u_3(0) = v_3(0) = 0$ and both are smooth, letting $t \downarrow 0$ in the Gram matrix of $(q_1(t), q_3(t)/t)$ shows that the $2 \times 2$ Gram matrices of $(u_1(0), u_3'(0))$ and $(v_1(0), v_3'(0))$ coincide.

We claim $u_1(0)$ and $u_3'(0)$ are linearly independent. Otherwise both lie on a single line $\ell$ through the origin, so by (2) and (6) all initial positions and velocities lie on $\ell$. Reflection in $\ell$ preserves (5) with $\epsilon = 0$ and the Cauchy data at $0$, so uniqueness forces $u(t) \in \ell$ for all $t \in [0, L]$. Since $u$ is collision-free, the strict ordering of the three bodies along $\ell$ is constant. At $t = 0$, $u_3(0) = 0$ lies strictly between $u_1(0) = -u_2(0) \ne 0$, so label $3$ is middle. At $t = L$, $u_1(L) \in \ell \cap \mathbb{R} e_1$ and $u_2(L) - u_3(L) \in \ell \cap \mathbb{R} e_2$. Since $u$ has no collision, $u_2(L) - u_3(L) \ne 0$, forcing $\ell = \mathbb{R} e_2$ and hence $u_1(L) = 0$ with $u_2(L) = -u_3(L) \ne 0$, so label $1$ is middle—a contradiction.

Thus $(u_1(0), u_3'(0))$ is a basis of $\mathbb{R}^2$, and there is a unique $O \in O(2)$ sending $(u_1(0), u_3'(0)) \mapsto (v_1(0), v_3'(0))$. By (2) and (6), $Ou$ and $v$ share identical Cauchy data at $0$, so ODE uniqueness gives $v \equiv Ou$ on $[0, L]$. Since $u_2(L) - u_3(L)$ is nonzero and lies on $\mathbb{R} e_2$, the requirement $O(u_2(L) - u_3(L)) \in \mathbb{R} e_2$ forces $O$ to preserve $\mathbb{R} e_2$ and therefore also $\mathbb{R} e_1$. Hence $O \in \mathcal{G} = \{I, -I, R, -R\}$. All four elements of $\mathcal{G}$ preserve $\mathcal{X}$, commute with $G$, preserve $F_0$, and yield distinct loops by linear independence of $(u_1(0), u_3'(0))$. This proves there are **exactly** four global minimizers in $H$ for every $T > 0$ and $\alpha > 0$.

---

## 5. Exact Quadratic Calibration Converse (Part of T2)

Let $X = [q_1\ q_2\ q_3] \in \mathcal{X}$ be any collision-free critical segment of $F_0$. (Any collision-free critical loop in $H$ is centered by testing with its center $m$, which satisfies $m(0) = 0$, and restricts to such an $X$.) It satisfies (5) with $\epsilon = 0$, the initial natural condition (6), and by integrating by parts against $\eta(0) = 0$, $\eta_1(L) = \gamma_1 e_1$, $\eta_2(L) = -\frac{\gamma_1}{2} e_1 + \gamma_2 e_2$, $\eta_3(L) = -\frac{\gamma_1}{2} e_1 - \gamma_2 e_2$ ($\gamma_1, \gamma_2 \in \mathbb{R}$):
$$
  q_1'(L) \in \mathbb{R} e_2, \qquad q_2'(L) - q_3'(L) \in \mathbb{R} e_1.
  \tag{10}
$$
It has zero angular momentum $\mathcal{J}(X) = 0$ and extends smoothly (real-analytically) across $t = 0$ and $t = L$ to a classical solution in $H$. (For instance, at $t = L$, $-R q_1'(L) = q_1'(L)$, $-R(q_2'(L) + q_3'(L)) = q_2'(L) + q_3'(L)$, and $-R(q_3'(L) - q_2'(L)) = q_2'(L) - q_3'(L)$, so $-RP_{23}q'(L) = q'(L)$.)

**Noncollinearity.** As in §4, no collision-free critical segment $X$ has fixed-line motion. Moreover, $X(L)$ is noncollinear for *every* collision-free critical segment: if $X(L)$ were collinear, then $q_1(L) = 0$ and $q_2(L) = -q_3(L) = z e_2$ with $z \ne 0$. Then $0 = \mathcal{J}(X) = z e_2 \wedge (q_2'(L) - q_3'(L))$, which together with (10) forces $q_2'(L) - q_3'(L) = 0$ and hence $q_2'(L) = q_3'(L) = -\frac12 q_1'(L) \in \mathbb{R} e_2$, placing all Cauchy data at $L$ in $\mathbb{R} e_2$, a contradiction. For a global minimizer, interior collinearity at any $d \in (0, L)$ is likewise impossible: reflecting $X|_{[0,d]}$ in the line of $X(d)$ preserves $E$ and $F_0$ and joins continuously, yielding another minimizer whose smoothness forces all velocities at $d$ into that line, again yielding fixed-line motion.

**Riccati calibration.** Conversely, suppose $X \in \mathcal{X}$ is a collision-free critical segment with no collinearity on $(0, L)$ (hence none on $(0, L]$). Write $D = \mathbf{1}^\perp \subset \mathbb{R}^3$, and rewrite (5) at $\epsilon = 0$ as
$$
  X'' = X B, \qquad
  B_{ij} = \omega_{ij} := 2\beta x_{ij}(X)^{-1-\beta} \;(i \ne j), \qquad
  B_{ii} = -\sum_{j \ne i} \omega_{ij},
$$
so $B$ is symmetric, $B\mathbf{1} = 0$, and $z^\top B z = -\sum_{i<j}\omega_{ij}(z_i - z_j)^2 < 0$ for all nonzero $z \in D$. For every $t \in (0, L]$, $X(t)|_D : D \to \mathbb{R}^2$ is a linear isomorphism. Define $M(t) : \mathbb{R}^3 \to D$ by
$$
  M(t)|_D = (X(t)|_D)^{-1} X'(t)|_D, \qquad M(t)\mathbf{1} = 0,
$$
so $X' = XM$ on $(0, L]$. Note that $X'X^\top = XMX^\top$ has skew part $-\mathcal{J}(X) = 0$, so $XMX^\top$ is symmetric; since $X|_D$ is an isomorphism and $M, M^\top$ both vanish on $\mathbf{1}$ and map into $D$, $M$ is symmetric. Differentiating $X' = XM$ gives the Riccati equation
$$
  M' = B - M^2, \qquad M'|_D < 0 \quad\text{on }(0, L].
  \tag{11}
$$
At $t = L$, the symmetry relations $X(L) = R X(L) P_{23}$ and $X'(L) = -R X'(L) P_{23}$ give $X(L) M(L) = -X(L) P_{23} M(L) P_{23}$, hence by injectivity on $D$,
$$
  P_{23} M(L) P_{23} = -M(L),
$$
which implies $M_{23}(L) = 0$, $M_{11}(L) = 0$, and $\operatorname{tr} M(L) = 0$.

To control $t \downarrow 0$, take the orthonormal basis $n = (1, -1, 0)^\top/\sqrt{2}$, $m = (1, 1, -2)^\top/\sqrt{6}$ of $D$. By (2) and (6), with linearly independent $a = \sqrt{2}\,q_1(0)$ and $b = -\sqrt{\frac32}\,q_3'(0)$,
$$
  Xn = a + O(t^2), \qquad Xm = tb + O(t^2), \qquad X'n = O(t), \qquad X'm = b + O(t).
$$
Thus $[Xn,\ Xm/t]$ has uniformly bounded inverse near $t = 0$. Writing $M|_D = \operatorname{diag}(1, 1/t) [Xn, Xm/t]^{-1} [X'n, X'm]$ shows that in basis $(n, m)$, the entries of $M|_D$ obey $n^\top M n = O(t)$, $n^\top M m = O(1)$, and $m^\top M m = O(1/t)$ as $t \downarrow 0$.

Now let $Y$ be any centered $H^1$ segment (in $\mathbb{R}^2$ or $\mathbb{R}^4$) satisfying $Y(0)m = 0$ and having $G_Y(L) = Y(L)^\top Y(L)$ commute with $P_{23}$ (in particular any $Y \in \mathcal{X}_4$, since $x_{12}(L) = x_{13}(L)$ implies $G_Y(L)$ commutes with $P_{23}$). Then:
- At $t = L$, $\operatorname{tr}(Y M Y^\top) = \operatorname{tr}(M(L) G_Y(L)) = \operatorname{tr}(P_{23} M(L) P_{23} G_Y(L)) = -\operatorname{tr}(M(L) G_Y(L)) = 0$.
- As $\eta \downarrow 0$, $|Y(\eta)n| = O(1)$ and $|Y(\eta)m| \le \sqrt{\eta} \bigl(\int_0^\eta |Y'(s)m|^2\,ds\bigr)^{1/2} = o(\sqrt{\eta})$, so $\operatorname{tr}(Y(\eta)M(\eta)Y(\eta)^\top) = O(\eta) + o(\sqrt{\eta}) + O(1/\eta)\,o(\eta) \to 0$.

Using symmetry of $M$ and (11),
$$
  \|Y' - YM\|_F^2 = \|Y'\|_F^2 + \operatorname{tr}(Y B Y^\top) - \frac{d}{dt}\operatorname{tr}(Y M Y^\top)
$$
on $(0, L]$, where $\operatorname{tr}(YBY^\top) = -\sum_{i<j}\omega_{ij} x_{ij}(Y)$. Integrating over $[\eta, L]$, multiplying by $\frac12$, and sending $\eta \downarrow 0$ (using monotone convergence on the nonnegative left-hand side and uniform boundedness of $B$) gives
$$
  Q_X(Y) := K(Y) - \frac12 \sum_{1 \le i < j \le 3} \int_0^L \omega_{ij}\,x_{ij}(Y)\,dt
          = \frac12 \int_0^L \|Y' - YM\|_F^2\,dt \ge 0,
  \tag{12}
$$
with $Q_X(X) = 0$. (Explicitly, $\mathcal{S}(t, Y) = \frac12 \operatorname{tr}(Y M(t) Y^\top) + \int_0^t \sum_{i<j}[f(x_{ij}) - f'(x_{ij})x_{ij}]\,ds$ is a time-dependent Hamilton–Jacobi subsolution on centered configurations satisfying $\mathcal{S}_t + \frac12 \|\nabla_Y \mathcal{S}\|_F^2 = \sum_{i<j}[f(x_{ij}) + f'(x_{ij})(y_{ij} - x_{ij})] \le \sum_{i<j} f(y_{ij})$, with equality along $X$; the constant energy satisfies $HL = (\beta - 1)\int_0^L \sum_{i<j} f(x_{ij})\,dt$.) Since $\frac12 \omega_{ij} = -f'(x_{ij}(X))$ and $Q_X(X) = 0$, identity (9) holds with $u$ replaced by $X$ for every $Y \in \mathcal{X}_4$, giving $F_0(Y) \ge F_0(X)$. Thus **$X$ is globally minimizing in $H$**. Together with the noncollinearity of global minimizers proved above, this establishes the iff characterization in Theorem T2.

---

## 6. Identification of the Figure-Eight Choreography (Part of T1)

Let $q \in \mathcal{X}$ be a minimizer and abbreviate $(a, b, c) = (x_{12}(q), x_{13}(q), x_{23}(q))$. By (2), $a(0) > b(0) = c(0)$ and $a(L) = b(L)$.

**Non-equilaterality at $L$.** Suppose $a(L) = b(L) = c(L)$. By (4), $P_{12}q$ starts in $E$ and satisfies $x_{12}(L) = x_{13}(L)$, so a single constant $O \in O(2)$ aligns $P_{12}q$ into $\mathcal{X}$ with unchanged action. Minimality and uniqueness of squared distances give $b \equiv c$ on $[0, L]$. At $t = L$, (2) and (10) give $c'(L) = 2(q_2 - q_3)\cdot(q_2' - q_3') = 0$, while $P_{23}$ symmetry of the extended solution gives $a'(L) + b'(L) = 0$. From $b' \equiv c'$ we obtain $a'(L) = b'(L) = c'(L) = 0$, hence $G'(L) = 0$. Letting $C = X'(L)|_D (X(L)|_D)^{-1}$ (so $C X(L) = X'(L)$), we get $X(L)^\top(C + C^\top)X(L) = 0$, whence $C$ is skew ($C = \omega J$ with $J$ the positive quarter-turn). Then $0 = \mathcal{J}(q) = \omega \sum_{i=1}^3 |q_i(L)|^2$ forces $\omega = 0$ and $q'(L) = 0$. By uniqueness for (5) at $\epsilon = 0$, the equilateral rest data are invariant under a cyclic label shift combined with a $2\pi/3$ rotation, so $q$ stays equilateral on $[0, L]$, contradicting $a(0) > b(0) = c(0)$.

**Strict ordering of the squared distances.** We claim $a \ne c$ on $(0, L]$. If $a(d) = c(d)$ for some $d \in (0, L)$, then $G(P_{13}q(d)) = G(q(d))$, so there exists $O_d \in O(2)$ with $O_d P_{13} q(d) = q(d)$. Define $v \in H^1([0, L], (\mathbb{R}^2)^3)$ by $v = q$ on $[0, d]$ and $v = O_d P_{13} q$ on $[d, L]$; it is centered, starts in $E$, and has the same integrated kinetic and potential action as $q$. Writing $(A, A, C) = (a(L), b(L), c(L))$ with $A \ne C$ (by non-equilaterality), the two paths $P_{12}q$ and $P_{12}v$ both start in $E$ and have terminal squared-distance triples $(A, C, A)$ and $(C, A, A)$, respectively. Form the stacked path $w = \frac{1}{\sqrt{2}}(P_{12}q, P_{12}v) \in H^1([0, L], (\mathbb{R}^4)^3)$, where the two components occupy $\Pi$ and $\Pi^\perp$. It starts in $E$, is centered, has $K(w) = K(q)$, and has terminal squared distances $\bigl(\frac{A+C}{2}, \frac{A+C}{2}, A\bigr)$, so $w_1(L) \perp (w_2(L) - w_3(L))$ by (4). Applying a single constant $O \in O(4)$ sends $w$ into $\mathcal{X}_4$ without changing its action. Since $A \ne C$, the squared distances of $P_{12}q$ and $P_{12}v$ differ on a neighborhood of $L$, so strict convexity of $f(s) = s^{-\beta}$ gives
$$
  F_0(Ow) = F_0(w) < \frac12\bigl(F_0(P_{12}q) + F_0(P_{12}v)\bigr) = F_0(q),
$$
contradicting global minimality of $q$ over $\mathcal{X}_4$. Since $a(0) > c(0)$ and $a(L) \ne c(L)$, continuity implies $a > c$ on $[0, L]$, and in particular $a(L) = b(L) > c(L)$.

Next, $b(d) = c(d)$ cannot hold at $d \in (0, L)$: choosing $O_d \in O(2)$ with $O_d P_{12} q(d) = q(d)$ and applying $O_d P_{12}$ on $[0, d]$ yields an admissible minimizer (as $P_{12}$ preserves $E$). Smoothness forces $O_d P_{12} q'(d) = q'(d)$, so ODE uniqueness yields $O_d P_{12} q \equiv q$ and $b \equiv c$, contradicting $b(L) > c(L)$. Similarly, $a(d) = b(d)$ cannot hold at $d \in (0, L)$: choosing $O_d \in O(2)$ with $O_d P_{23} q(d) = q(d)$, replacing $q$ by $O_d P_{23} q$ on $[d, L]$, and applying $O_d^{-1}$ globally preserves $E$ (by $O(2)$-invariance) and $B$ (by $P_{23}$-invariance). Smoothness and ODE uniqueness yield $a \equiv b$, contradicting $a(0) > b(0)$. Continuity therefore establishes
$$
  a > b > c \quad\text{on }(0, L), \qquad a = b > c \quad\text{at }t = L.
  \tag{13}
$$

**One crossing and two simple lobes.** Using the four symmetries $\mathcal{G}$, normalize $q$ so that
$$
  q_1(L) = (p, 0), \qquad q_2(L) = (-p/2, z), \qquad q_3(L) = (-p/2, -z), \qquad p, z > 0.
  \tag{14}
$$
The common oriented area $\Delta = q_1 \wedge q_2 = q_2 \wedge q_3 = q_3 \wedge q_1$ satisfies $\Delta(L) = pz > 0$, hence $\Delta > 0$ on $(0, L]$ by noncollinearity (in particular $q_i(t) \ne 0$ on $(0, L]$). For cyclic indices $(1, 2, 3)$, the individual angular momenta $\ell_i = q_i \wedge q_i'$ satisfy
$$
  \ell_i' = q_i \wedge q_i'' = \Delta(\omega_{i,i+1} - \omega_{i,i-1}).
$$
By (13), $\omega_{12} < \omega_{13} < \omega_{23}$ on $(0, L)$, so $\ell_1' < 0$, $\ell_2' > 0$, and $\ell_3' < 0$ on $(0, L)$. Since $\ell_3(0) = 0$, $\ell_2(L) = (Rq_3(L)) \wedge (-Rq_3'(L)) = \ell_3(L)$, and $\ell_1 + \ell_2 + \ell_3 = 0$, we get
$$
  \ell_1 > 0 \text{ on }[0, L], \qquad \ell_2 < 0 \text{ on }[0, L], \qquad \ell_3 < 0 \text{ on }(0, L].
  \tag{15}
$$

Choose continuous polar angles $\theta_1, \theta_2, \theta_3$ on $(0, L]$ ending at $(0, \pi - \delta, \pi + \delta)$, where $\delta = \arctan(2z/p) \in (0, \pi/2)$ (in fact $\delta < \pi/3$ because $a(L) > c(L)$ implies $p > 2z/\sqrt{3}$). Since $\theta_i' = \ell_i / |q_i|^2$, $\theta_1$ strictly increases while $\theta_2, \theta_3$ strictly decrease. Positivity of $\Delta$ keeps all three cyclic gaps $\theta_2 - \theta_1$, $\theta_3 - \theta_2$, and $\theta_1 + 2\pi - \theta_3$ inside $(0, \pi)$, bounding all three monotone angles. As $t \downarrow 0$, $q_1(0) = -q_2(0) \ne 0$ implies $\theta_2(0) - \theta_1(0) = \pi$. Setting $\eta = -\theta_1(0)$, strict monotonicity gives $0 < \eta < \delta$, $\theta_1(t) \in (-\eta, 0)$, $\theta_2(t) \in (\pi - \delta, \pi - \eta)$, and $\theta_3(t) \in (\pi + \delta, 2\pi - \eta)$ on $(0, L)$. Thus $q_1$ lies in open quadrant IV, $q_2$ in open quadrant II, and $q_3$ in the open lower half-plane on $(0, L)$. By (4) and (13), $q_1 \cdot q_3 < -|q_3|^2/2 < 0$ on $(0, L)$; since $q_{1,x} > 0$ and $q_{1,y} q_{3,y} > 0$, this forces $q_{3,x} < 0$, so $q_3(t)$ lies in open quadrant III on $(0, L)$.

Since $q_3'(0) \ne 0$ (by independence of $q_1(0), q_3'(0)$), its direction is $\theta_3(0) = \lim_{t \downarrow 0} \theta_3(t) \in (\pi + \delta, 2\pi - \eta]$, giving $q_{3,y}'(0) < 0$. Dividing $q_1(t)\cdot q_3(t) < -|q_3(t)|^2/2$ by $t > 0$ and letting $t \downarrow 0$ yields $q_1(0)\cdot q_3'(0) \le 0$. Because $q_{1,x}(0) > 0$ and $q_{1,y}(0) q_{3,y}'(0) > 0$, we obtain $q_{3,x}'(0) < 0$ as well, hence $\theta_3(0) \in (\pi + \delta, 3\pi/2)$.

Using (1), on the three subintervals of $(0, 3L]$ the third body traces $q_3(t)$ on $(0, L]$, $R q_2(2L - t)$ on $[L, 2L]$, and $-R q_1(t - 2L)$ on $[2L, 3L]$. Its continuous polar angle is given successively by $\theta_3(t)$, $2\pi - \theta_2(2L - t)$, and $\pi - \theta_1(t - 2L)$, matching at the joins and strictly decreasing across $(\pi, \theta_3(0)) \subset (\pi, 3\pi/2)$ to $\pi$ at $t = 3L$. Thus $q_3|_{(0, 3L]}$ is injective in the third quadrant. By (1), $q_3(6L - t) = R q_3(t)$ and $q_3(6L + t) = -R q_3(t)$. Therefore $q_3|_{(0, 6L)}$ is a simple lobe strictly in $\{x < 0\}$ (polar angle strictly decreasing across $(2\pi - \theta_3(0), \theta_3(0))$ of width $< \pi$), and $q_3|_{(6L, 12L)}$ is its reflection across the vertical axis strictly in $\{x > 0\}$. The two lobes meet only at the origin, with transverse tangents $q_3'(0)$ and $q_3'(6L) = -R q_3'(0)$ (since $q_{3,x}'(0) < 0$ and $q_{3,y}'(0) < 0$, we have $q_3'(0) \wedge (-R q_3'(0)) = +2 q_{3,x}'(0) q_{3,y}'(0) > 0$). Finally, $q(t + 4L) = (q_3(t), q_1(t), q_2(t))$ shows all three bodies follow this same figure-eight trace at shifts of $T/3$. This completes the proof of Theorem T1; at $\alpha = 1$, coincidence with Stavriianov's certified minimizer [7, Theorem 1] (up to $\mathcal{G}$) follows immediately from uniqueness in $H$.

*(Remark: at $\alpha = 2$, $\beta = 1$ gives energy $H = 0$, and Lagrange–Jacobi gives $I'' = 4H = 0$; since $I'(0) = I'(L) = 0$ by time-reversal symmetry, the moment of inertia $I$ is constant, connecting directly to Montgomery's geodesic characterization [6].)*

---

## 7. Strict Convexity of the Two Lobes (Corollary T3 and Alternative Proof)

**Direct deduction from Fujiwara–Montgomery [4, Section 5, Theorem 3].** In the sign convention of [4] (`arXiv:math/0308252v2`), the potential is $V = -U_\alpha = \sum_{i<j} f(r_{ij})$ with $f(r) = -r^{-\alpha}$. For every real $\alpha > 0$, both potential hypotheses of [4, Section 5, Theorem 3] hold on $(0, \infty)$: (iv) $f'(r) = \alpha r^{-\alpha-1} > 0$, and (v) $g(r) = r^{-1} f'(r) = \alpha r^{-\alpha-2}$ is strictly decreasing. For the minimizing choreography $x_8^\alpha$, the three solution hypotheses also hold: (i) $D_6$-invariance (Theorem T1), (ii) never collinear on $(0, L)$ (§5) and never isosceles on $(0, L)$ by (13) ($a > b > c$), hence never collinear or isosceles on the interior of any fundamental domain $(mL, (m+1)L)$ by $D_6$-invariance, and (iii) collision-free (§4). Therefore convexity of each lobe of $x_8^\alpha$ follows immediately from [4, Section 5, Theorem 3]. (Their Corollary 1 cited existence only for $\alpha > 2$ and an open interval around $\alpha = 1$.)

**Alternative self-contained proof.** For completeness, we also derive strictly signed curvature along $(0, 6L)$ (including the join at $2L$) and strict convexity with no straight boundary segments directly from the Riccati matrix $M$ of the normalized minimizer $X$ in §5. Write $\lambda_{ij} = M_{ij}$ ($i \ne j$) for the off-diagonal entries of $M$. Since $M\mathbf{1} = 0$, we have $q_i' = \sum_{j \ne i} \lambda_{ij}(q_j - q_i)$ and hence $\ell_i = \Delta(\lambda_{i,i+1} - \lambda_{i,i-1})$. By (15) and $\Delta > 0$,
$$
  \lambda_{12} > \lambda_{23} > \lambda_{13} \qquad\text{on }(0, L].
$$
From (11) and $\lim_{t \downarrow 0} n^\top M n = 0$, we get $n^\top M n = -\frac12(4\lambda_{12} + \lambda_{13} + \lambda_{23}) < 0$ on $(0, L]$, which forces $\lambda_{12} > 0$. Likewise $(\operatorname{tr} M)' = \operatorname{tr}(M'|_D) < 0$ and $\operatorname{tr} M(L) = 0$ yield $\operatorname{tr} M = -2(\lambda_{12} + \lambda_{13} + \lambda_{23}) \ge 0$ on $(0, L]$ (strict on $(0, L)$), forcing $\lambda_{13} < 0$ on $(0, L]$. Taking the $(2, 3)$ entry of $M' = B - M^2$ gives
$$
  \lambda_{23}' = \omega_{23} - \lambda_{12}\lambda_{13} + (\lambda_{12} + \lambda_{13} + 2\lambda_{23})\lambda_{23}.
$$
Since $\omega_{23} - \lambda_{12}\lambda_{13} > 0$ on $(0, L]$ and $\lambda_{23}(L) = 0$, multiplying by the positive integrating factor $\exp\bigl(\int_t^L (\lambda_{12} + \lambda_{13} + 2\lambda_{23})\,ds\bigr)$ and integrating from $t$ to $L$ yields $\lambda_{23} < 0$ on $(0, L)$.

For cyclic indices, $(q_{i+1} - q_i) \wedge (q_{i-1} - q_i) = 3\Delta$, so
$$
  q_i' \wedge q_i'' = 3\Delta(\lambda_{i,i+1}\omega_{i,i-1} - \lambda_{i,i-1}\omega_{i,i+1}).
$$
Using $\lambda_{12} > 0 > \lambda_{23} > \lambda_{13}$ on $(0, L)$, $\lambda_{23}(L) = 0$, and $\omega_{23} > \omega_{13} > \omega_{12} > 0$ on $(0, L)$ with $\omega_{23} > \omega_{13} = \omega_{12} > 0$ at $t = L$, we obtain on $(0, L]$:
- $q_1' \wedge q_1'' = 3\Delta(\lambda_{12}\omega_{13} - \lambda_{13}\omega_{12}) > 0$;
- $q_2' \wedge q_2'' = 3\Delta(\lambda_{23}\omega_{12} - \lambda_{12}\omega_{23}) < 0$;
- $q_3' \wedge q_3'' = 3\Delta(\lambda_{13}\omega_{23} - \lambda_{23}\omega_{13}) < 0$.

At $t = 0$, $q_2''(0) = -(2\omega_{12} + \omega_{23})q_2(0)$, so $q_2'(0) \wedge q_2''(0) = (2\omega_{12} + \omega_{23})\ell_2(0) < 0$. Writing $\gamma(t) = q_3(t)$ on the open left lobe $(0, 6L)$, the symmetry formulas $\gamma(t) = Rq_2(2L - t)$ on $[L, 2L]$, $\gamma(t) = -Rq_1(t - 2L)$ on $[2L, 3L]$, and $\gamma(t) = R\gamma(6L - t)$ on $[3L, 6L)$ imply (using $\det R = -1$, $\det(-R) = -1$) that $\gamma'(t) \wedge \gamma''(t) < 0$ everywhere on $(0, 6L)$, including the join at $2L$. In particular $\gamma'(t) \ne 0$ and the curvature is strictly negative throughout $(0, 6L)$.

Let $\chi = \theta_3(0) - \pi \in (\delta, \pi/2)$. The continuous velocity angle $\psi(t)$ of $\gamma'(t)$, chosen in $(\theta(t) - \pi, \theta(t))$ since $\gamma \wedge \gamma' < 0$ on $(0, 6L)$, decreases strictly from $\psi(0^+) = \pi + \chi$ through $\psi(3L) = \pi/2$ to $\psi(6L^-) = -\chi$, since $\gamma'(6L) = -R\gamma'(0) = (-\gamma_x'(0), \gamma_y'(0))$. At the origin, the tangent turns clockwise by $\pi - 2\chi \in (0, \pi)$, completing one full clockwise turn of $2\pi$. For any $s \in (0, 6L)$, put $g(t) = \gamma'(s) \wedge (\gamma(t) - \gamma(s))$ for $t \in [s, s + 6L]$ (identifying $t \sim t - 6L$). Then $g(s) = g(s + 6L) = 0$ and $g'(t) = |\gamma'(s)||\gamma'(t)|\sin(\psi(t) - \psi(s))$. As $t$ increases across $(s, s + 6L)$, the angle difference $\psi(t) - \psi(s)$ decreases strictly from $0$ to $-2\pi$ (with one downward jump of $\pi - 2\chi$ at $t = 6L$), so $g'(t)$ changes sign at most once, from negative to positive. Hence $g(t) < 0$ for all $t \in (s, s + 6L)$: every smooth tangent strictly supports the lobe. At the origin, the vertical axis $x = 0$ strictly supports the lobe since $\gamma_x(t) < 0$ on $(0, 6L)$. Every point of the Jordan curve $\Gamma = \gamma([0, 6L])$ is therefore an extreme point of the compact convex hull $\operatorname{conv}(\Gamma)$ (which has nonempty interior), so $\Gamma \hookrightarrow \partial\operatorname{conv}(\Gamma) \cong S^1$ is a continuous injection and hence a homeomorphism. The lobe bounds a strictly convex compact region with no straight boundary segments; the right lobe is its reflection $-R\Gamma$. This completes the alternative proof of Corollary T3.

---

## 8. Nondegeneracy and Real-Analytic Continuation (Proof of T2, concluded)

For a centered variation $Y \in \mathcal{X}$ around a minimizer $X \in \mathcal{X}$, since $Q_X \ge 0$ and $Q_X(X) = 0$ imply $DQ_X(X) = 0$, expanding (9) and (12) to second order yields
$$
  F_0''(X)[Y, Y] = \int_0^L \|Y' - YM\|_F^2\,dt + \sum_{1 \le i < j \le 3} \int_0^L f''(x_{ij})\bigl[2(q_i - q_j)\cdot(Y_i - Y_j)\bigr]^2\,dt \ge 0.
  \tag{16}
$$
If $F_0''(X)[Y, Y] = 0$, then $Y' = YM$ a.e. on $(0, L)$, so $C(t) := Y(t)|_D (X(t)|_D)^{-1}$ satisfies $C' = (Y' - YM)|_D (X|_D)^{-1} = 0$ a.e. on $(0, L]$ and is therefore a constant $2 \times 2$ matrix $C$, giving $Y \equiv CX$ on $[0, L]$. Moreover, all linearized squared distances vanish, so $0 = X^\top(C + C^\top)X$ on $(0, L]$. Surjectivity of $X(L)|_D$ forces $C = \omega J$. At $t = L$, admissibility requires $\omega J(q_2(L) - q_3(L)) \in \mathbb{R} e_2$; since $q_2(L) - q_3(L) = 2z e_2 \ne 0$, this forces $\omega = 0$ and $Y \equiv 0$. Adding center variations $c(t)\mathbf{1}^\top$ with $c(0) = 0$ contributes a decoupled positive term $3\int_0^L |c'(t)|^2\,dt$. Thus every minimizer has **Morse index $0$ and nullity $0$** in $H$.

Endow $\mathcal{X}$ with the derivative inner product $\langle Y, Z \rangle = \int_0^L \langle Y', Z' \rangle_F\,dt$. By compact embedding $\mathcal{X} \hookrightarrow C^0$ and boundedness of the potential Hessian along the collision-free minimizer $X$, the Hessian operator $D^2 F_{0,\alpha}(X) : \mathcal{X} \to \mathcal{X}$ has the form identity plus compact self-adjoint. Trivial kernel implies it is invertible. On the open collision-free subset $\mathcal{U}_{\mathrm{cf}} = \{Y \in \mathcal{X} : \min_{i<j, t} x_{ij}(Y)(t) > 0\}$, the map $(Y, \alpha) \mapsto \nabla F_{0,\alpha}(Y)$ is jointly real analytic on $\mathcal{U}_{\mathrm{cf}} \times (0, \infty)$ (locally expanding $\log x_{ij}(Y)$ and $\exp((-\alpha/2 - 1)\log x_{ij}(Y))$ in the $C^0$ norm).

Fix any $\alpha_* \in (0, \infty)$, and let $X_{\alpha_*} \in \mathcal{X}$ be the unique minimizer normalized by (14) ($p, z > 0$). By the analytic implicit function theorem, there exist $\epsilon > 0$ and a real-analytic curve $\alpha \mapsto \tilde X_\alpha \in \mathcal{U}_{\mathrm{cf}}$ on $(\alpha_* - \epsilon, \alpha_* + \epsilon)$ of critical points with $\tilde X_{\alpha_*} = X_{\alpha_*}$. Because $\tilde X_\alpha \to X_{\alpha_*}$ in $H^1$ (hence in $C^0$) and equation (5) gives uniform convergence $\tilde X_\alpha'' \to X_{\alpha_*}''$, we also have uniform convergence $\tilde X_\alpha' \to X_{\alpha_*}'$ (by averaging $\tilde X_\alpha'(t) - \tilde X_\alpha'(s) = \int_s^t \tilde X_\alpha''(\tau)\,d\tau$ over $s \in [0, L]$). At $t = 0$, $\Delta(\tilde X_\alpha)(0) = 0$ and $\Delta(\tilde X_\alpha)'(0) = q_{\alpha,3}'(0) \wedge q_{\alpha,1}(0) \to \Delta(X_{\alpha_*})'(0) > 0$ (by independence of $q_3'(0), q_1(0)$ and positivity of $\Delta(X_{\alpha_*})$ on $(0, L]$). Shrinking $\epsilon > 0$ keeps $\Delta(\tilde X_\alpha)' > 0$ on some $[0, \eta]$ and $\Delta(\tilde X_\alpha) > 0$ on $[\eta, L]$, so $\tilde X_\alpha$ has no interior collinearity on $(0, L]$, and keeps $p(\tilde X_\alpha), z(\tilde X_\alpha) > 0$. By the converse in §5, $\tilde X_\alpha$ is a global minimizer, and by uniqueness (§4) and the sign normalization (14), $\tilde X_\alpha = X_\alpha$ for every $\alpha \in (\alpha_* - \epsilon, \alpha_* + \epsilon)$. Since $\alpha_* \in (0, \infty)$ is arbitrary, $\alpha \mapsto X_\alpha$ is real analytic on all of $(0, \infty)$. This completes the proof of Theorem T2.

---

## 9. Explicit Uniform Separation for $\alpha \in [1, 2]$ (Proof of T4)

Assume $1 \le \alpha \le 2$ (so $\frac12 \le \beta \le 1$) and let $X \in \mathcal{X}$ be the normalized minimizer (14) with $p, z > 0$. Define $C, \Omega, d, b_0, \rho, P, J, A_0, A_1, \Lambda$ as in Theorem T4.

1. **Action, virial, and distance lower bound.** By (8), for $\beta \le 1$ the trial $v_*$ satisfies $U_\alpha(v_*) \le 1 + 1 + (4/5)^{-1} = 13/4$, so $K(X) \le F_0(X) \le F_0(v_*) \le \frac{5}{4L} + \frac{13L}{4} = C$. From (7) in the limit with $v = v_*$ (using $x_{ij}(v_*) \ge 4/5$ and $1 \le 2\beta \le 2$),
   $$
     \sum_{1 \le i < j \le 3} \int_0^L x_{ij}(X)^{-1-\beta}\,dt
     \le \sum_{1 \le i < j \le 3} \int_0^L \omega_{ij}\,dt
     \le 2\beta \cdot \frac{5}{4\beta} K(v_*) = \frac{25}{8L} = \Omega.
   $$
   Let $r = \min_{i<j, t \in [0,L]} |q_i(t) - q_j(t)|$ be attained at pair $(i, j)$ and time $s$. Note $CL > 5/4$, so $d = L/(100C) < 1/125 < 1/2$. If $r \le 1/2$, set $\tau = r^2/(4C) < L/(16CL) < L$. For $|t - s| \le \tau$, Cauchy–Schwarz gives $|q_i(t) - q_j(t)| \le r + 2\sqrt{C|t - s|} \le 2r \le 1$. Choosing a subinterval of length $\tau$ inside $[0, L]$ and using $2 + 2\beta \ge 3$ gives $\Omega \ge \tau (2r)^{-3} = 1/(32Cr)$, hence $r \ge 1/(32C\Omega) = L/(100C) = d$. Thus all pair distances satisfy $|q_i(t) - q_j(t)| \ge d$ on $[0, L]$, and hence on all of $[0, T]$ by symmetry.

2. **Embedding bound.** For any $W \in \mathcal{X}$, $W_{1,y}(L) = 0$ gives $|W_{1,y}(0)| \le \sqrt{L}\|W_{1,y}'\|_2 \le \sqrt{2K(W)L}$. Also $W_{2,x}(L) - W_{3,x}(L) = 0$ and $W_2(0) - W_3(0) = -W_1(0)$ give $|W_{1,x}(0)| \le \sqrt{L}\|(W_2' - W_3')\|_2 \le 2\sqrt{K(W)L}$. Hence $\|W(0)\|_F = \sqrt{2}|W_1(0)| \le \sqrt{12 K(W)L}$, and $\|W(t) - W(0)\|_F \le \sqrt{2K(W)L}$, yielding
   $$
     \|W\|_\infty := \max_{t \in [0, L]} \|W(t)\|_F \le (\sqrt{12} + \sqrt{2})\sqrt{K(W)L} \le 5\sqrt{K(W)L}.
     \tag{17}
   $$

3. **Derivative and inverse bounds.** $\|X'\|_2 = \sqrt{2K(X)} \le \sqrt{2C}$, so $\|X'(t_0)\|_F \le \sqrt{2C/L}$ for some $t_0 \in [0, L]$. Since $z^\top(-B)z = \sum_{i<j}\omega_{ij}(z_i - z_j)^2 \le 2(\sum_{i<j}\omega_{ij})\|z\|^2$, we have $\|B\|_{\mathrm{op}} \le 2\sum_{i<j}\omega_{ij}$, hence $\int_0^L \|X''\|_F\,dt \le 2b_0\Omega$ and $\|X'\|_\infty \le P$. Next, $\det(X|_D) = \sqrt{3}\,\Delta$ (in basis $(n, m)$) gives $\Delta' = \Delta \operatorname{tr} M$ and, using $(\operatorname{tr} A)^2 - \operatorname{tr}(A^2) = 2\det A$ for $2 \times 2$ matrices,
   $$
     \Delta'' = \Delta\bigl(\operatorname{tr} B + 2\det(M|_D)\bigr) < 0 \qquad\text{on }(0, L],
   $$
   since $\operatorname{tr} B < 0$ and the symmetric $2 \times 2$ matrix $M|_D$ has $\operatorname{tr}(M|_D) \ge 0$ and a negative direction $n^\top M n < 0$, forcing $\det(M|_D) < 0$. By concavity and $\Delta(0) = 0$, $\Delta(t) \ge (t/L)\Delta(L)$. At $t = L$, $2z \ge d$ and $p > 2z/\sqrt{3} \ge d/\sqrt{3}$, so $\sqrt{3}\,\Delta(L) = \sqrt{3}\,pz > d^2/2$. Since $\|X(t)|_D\|_F = \|X(t)\|_F \le b_0$, for any $2 \times 2$ matrix $A$ we have $\|A^{-1}\|_{\mathrm{op}} \le \|A\|_F / |\det A|$, yielding
   $$
     \bigl\|(X(t)|_D)^{-1}\bigr\|_{\mathrm{op}} \le \frac{b_0}{\sqrt{3}\,\Delta(t)} \le \frac{J}{t}, \qquad 0 < t \le L.
     \tag{18}
   $$

4. **Quadratic stability estimate.** Let $Y \in \mathcal{X}$ and $g = F_0(Y) - F_0(X)$. Suppose first $g \le 1$. Then $K(Y) \le C + 1$, so $\|Y\|_\infty \le b_0$ and $\|X\|_\infty \le b_0$, hence all squared distances of $X$ and $Y$ lie in $[0, \rho]$ with $\rho = 2b_0^2 > 62 > 1$. For $0 < s \le \rho$ and $\beta \in [\frac12, 1]$, $f''(s) = \beta(1+\beta)s^{-2-\beta} \ge \frac34 \rho^{-3}$, so $f(y) - f(x) - f'(x)(y - x) \ge \frac{3}{8\rho^3}(y - x)^2$ for all $0 \le y \le \rho$, $0 < x \le \rho$. Writing $Z = Y' - YM$ and using (3) (which gives $\|Y^\top Y - X^\top X\|_F^2 = \frac14\|H_0(D(Y)-D(X))H_0\|_F^2 \le \frac12 \sum_{i<j}(x_{ij}(Y) - x_{ij}(X))^2$) together with (9) and (12) yields
   $$
     \|Z\|_2 \le \sqrt{2g}, \qquad \|Y^\top Y - X^\top X\|_2 \le \sqrt{\frac{4\rho^3 g}{3}},
     \tag{19}
   $$
   where $\|\cdot\|_2$ is the $L^2([0, L])$ norm of Frobenius norm.

   Put $D_0 = Y(L)|_D (X(L)|_D)^{-1}$, which is diagonal in standard basis $(e_1, e_2)$ by (14) and $Y \in \mathcal{X}$. Set $E = Y - D_0 X \in \mathcal{X}$; then $E(L) = 0$ and $E' - EM = Z$. For $0 < t \le s \le L$, $\frac{d}{ds}(Y(s)|_D(X(s)|_D)^{-1}) = Z(s)|_D(X(s)|_D)^{-1}$ and, writing $X(t) = X(s) + (X(t) - X(s))$, (18) gives $\|(X(s)|_D)^{-1}X(t)\|_{\mathrm{op}} \le 1 + (J/s)(sP) = 1 + PJ$. Integrating from $t$ to $L$ and applying Cauchy–Schwarz and (19) gives $\|E\|_\infty \le A_0\sqrt{g}$. Since $x_{ij}(E) \le 2\|E\|_F^2 \le 2A_0^2 g$, (12) gives
   $$
     \|E'\|_2^2 \le 2Q_X(E) + \sum_{i<j} \int_0^L \omega_{ij} x_{ij}(E)\,dt \le (2 + 2\Omega A_0^2)g.
   $$
   Next, $X^\top(D_0^\top D_0 - I)X = (Y - E)^\top(Y - E) - X^\top X = (Y^\top Y - X^\top X) - Y^\top E - E^\top Y + E^\top E$. Using $g \le 1$, its $L^2([L/2, L])$ norm is at most $\bigl(\sqrt{4\rho^3/3} + (2b_0 + A_0)A_0\sqrt{L}\bigr)\sqrt{g}$. On $[L/2, L]$, (18) gives $\|(X(t)|_D)^{-1}\|_{\mathrm{op}} \le 2J/L$, so integrating over $[L/2, L]$ yields $\|D_0^\top D_0 - I\|_F \le A_1\sqrt{g}$. Picking $O \in \mathcal{G}$ with diagonal entries matching the signs of $D_0$ gives $|d_i - s_i| = ||d_i| - 1| = |d_i^2 - 1|/(|d_i| + 1) \le |d_i^2 - 1|$, hence $\|D_0 - O\|_F \le \|D_0^\top D_0 - I\|_F \le A_1\sqrt{g}$. Therefore
   $$
     \|(Y - OX)'\|_2 \le \|E'\|_2 + \|D_0 - O\|_{\mathrm{op}}\|X'\|_2 \le \bigl(\sqrt{2 + 2\Omega A_0^2} + \sqrt{2C}\,A_1\bigr)\sqrt{g} \le \Lambda\sqrt{g}.
   $$
   If instead $g > 1$, then for any $O \in \mathcal{G}$, $\|(Y - OX)'\|_2 \le \sqrt{2(C + g)} + \sqrt{2C} \le 2\sqrt{2(C+1)}\sqrt{g} \le \Lambda\sqrt{g}$.

5. **Full loops, uncentered paths, and homotopy gap.** For an uncentered $Y \in H$, write its segment as $\tilde Y + m$ with $\tilde Y \in \mathcal{X}$ and $m(0) = 0$. Since $\Lambda > 2\sqrt{2} > \sqrt{2}$, we have $\|(\tilde Y + m - OX)'\|_2^2 = \|(\tilde Y - OX)'\|_2^2 + 3\|m'\|_2^2 \le \Lambda^2(F_0(\tilde Y) - F_0(X) + \frac32\|m'\|_2^2) = \Lambda^2(F_0(Y) - F_0(X))$. Multiplying by $12$ and using commutation of $\mathcal{G}$ with $G$ yields
   $$
     A_\alpha(Y) - A_\alpha(x_8^\alpha) \ge \Lambda^{-2} \min_{O \in \mathcal{G}} \int_0^T \sum_{i=1}^3 \bigl|Y_i' - O(x_8^\alpha)_i'\bigr|^2\,dt.
   $$
   Finally, if $A_\alpha(Y) - A_\alpha(x_8^\alpha) = 12g < 12 d^2 / (25 L \Lambda^2)$, then for the optimal $O \in \mathcal{G}$, the centered difference $W = \tilde Y - OX \in \mathcal{X}$ satisfies $\|W'\|_2 \le \Lambda\sqrt{g} < d/(5\sqrt{L})$. By (17), $\|W\|_\infty \le 5\sqrt{K(W)L} = 5\sqrt{L/2}\,\|W'\|_2 < d/\sqrt{2}$. Since pair differences are translation-invariant, $|(Y_i - Y_j) - (OX_i - OX_j)| = |W_i - W_j| \le \sqrt{2}\,\|W\|_\infty < d$ everywhere on $[0, L]$, and hence on all of $[0, T]$ by symmetry. Because $|OX_i - OX_j| \ge d$ everywhere on $[0, T]$, the straight-line homotopy $(1 - s)Ox_8^\alpha + sY$ ($s \in [0, 1]$) stays inside $H$ and has strictly positive pair distances $> d - sd \ge 0$ for all $s \in [0, 1]$. Thus $Y$ is collision-free and equivariantly homotopic in $H$ to $Ox_8^\alpha$. This proves Theorem T4.

*Quantitative remark.* The constants above are explicit and exponent-independent on $[1, 2]$, but far too weak for practical numerical use. For instance, at $L = 1$ ($T = 12$), one has $C = 9/2$, $d = 1/450 \approx 2.22 \times 10^{-3}$, $b_0 \approx 11.7$, $\rho = 275$, $J \approx 4.75 \times 10^6$, $A_0 \approx 5.12 \times 10^8$, $A_1 \approx 3.35 \times 10^{31}$, $\Lambda \approx 1.00 \times 10^{32}$, $\Lambda^{-2} \approx 9.91 \times 10^{-65}$, and a homotopy action gap of $12 d^2 / (25 L \Lambda^2) \approx 2.35 \times 10^{-70}$ (compared with $A_\alpha(x_8^\alpha) \le 12C = 54$).

---

## 10. Scope, Limitations, and References

**Scope and limitations.** Claims T1–T4 apply to the equal-mass planar three-body problem in the order-12 Chenciner–Montgomery symmetry class $H$. They do not establish uniqueness among non-minimizing critical orbits in $H$ (which may have interior collinearities in $(0, T/12)$), nor minimality over strictly larger loop spaces (such as the $\mathbb{Z}_3$ choreography group without time-reversal symmetries). Lobe convexity (Corollary T3) is not claimed as a new theorem: it follows directly from Fujiwara–Montgomery [4, Section 5, Theorem 3], with §7 giving an alternative proof. The explicit stability constants in T4 are far too weak for practical numerical use. All proofs are analytical and require no computer-assisted inequalities; however, no machine-checked formalization (e.g., in Lean) is included.

**Originality note (dated 2027-01-01).** Literature searches across arXiv (`math.DS`, `math-ph`, `math.AP`, `math.OC`, `physics.class-ph`) through 2026-12-31 confirm the cited prior work below; Fujiwara–Montgomery [4] already settles lobe convexity for all $\alpha > 0$ given an eight solution, so our originality claim covers T1, T2, and T4 only. To our knowledge as of 2027-01-01, no prior proof covers uniqueness in $H$ for all $\alpha \in [1, 2]$ (or $\alpha > 0$) or provides a purely analytical proof at $\alpha = 1$.

**References**

1. C. Moore, *Braids in classical dynamics*, Phys. Rev. Lett. **70** (1993), 3675–3679.
2. A. Chenciner and R. Montgomery, *A remarkable periodic solution of the three-body problem in the case of equal masses*, Ann. of Math. (2) **152** (2000), 881–901 (`arXiv:math/0011268`).
3. D. L. Ferrario and S. Terracini, *On the existence of collisionless equivariant minimizers for the classical $n$-body problem*, Invent. Math. **155** (2004), 305–362.
4. T. Fujiwara and R. Montgomery, *Convexity in the figure eight solution to the three-body problem*, Pacific J. Math. **219** (2005), 271–283 (`arXiv:math/0308252v2`).
5. H. Fukuda, T. Fujiwara, and H. Ozaki, *Morse index and bifurcation for figure-eight choreographies of the equal mass three-body problem*, J. Phys. A **52** (2019), 185201 (`arXiv:1901.00115`).
6. R. Montgomery, *Fitting hyperbolic pants to a three-body problem*, Ergodic Theory Dynam. Systems **25** (2005), 921–947 (`arXiv:math/0405014`).
7. O. Stavriianov, *The figure eight is the unique action minimiser in its symmetry class*, `arXiv:2612.12537v1` (2026-12-08).
8. G. Maissouradze, *Morse indices and angular momentum of the Newtonian figure-eight*, `arXiv:2612.29181v1` (2026-12-12).
9. O. Stavriianov, *Waists at binary collisions and a mass threshold for two-letter orbits of the strong-force three-body problem*, `arXiv:2612.42198v1` (2026-12-25).
