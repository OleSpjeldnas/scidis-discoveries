# 3D Clamped-Plate Ball Minimality: Positive Regimes and Failure Just Beyond $p = 3$ Near $q = 1$

## Abstract

For nonempty bounded open sets $\Omega \subset \mathbb{R}^3$ (with equal-volume centered ball $\Omega^*$ of radius $R = (3|\Omega|/(4\pi))^{1/3}$) and exponents $1 \le p, q \le \infty$ in the compact Sobolev embedding range $1/q < 1/p + 2/3$, we study the nonlinear clamped-plate eigenvalue
$$\Gamma_{p,q}(\Omega) := \inf_{0 \neq u \in W_0^{2,q}(\Omega) \cap L^p(\Omega)} \frac{\|\Delta u\|_{L^q(\Omega)}}{\|u\|_{L^p(\Omega)}}$$
(with $W_0^{2,q}$ replaced by the clamped endpoint space $W_C^{2,\infty}(\Omega)$ when $q = \infty$; for $1 \le q < \infty$ this agrees with the infimum over $C_c^\infty(\Omega)$). Prior published work established ball minimality at $(p,q) = (2,2)$ in $\mathbb{R}^2$ and $\mathbb{R}^3$ (Ashbaugh–Benguria, 1995), at $(1,1)$ in the plane ($n = 2$) (Parini–Ruf–Tarsi, 2015, cited in Bucur–Laugesen [25]; Katzourakis–Parini, 2017, note in their introduction that in the clamped case the ball positivity and Faber–Krahn results for $p = 1$ were shown only in dimension $n = 2$), at $(\infty,\infty)$ among $C^{1,1}$ domains in all dimensions (Katzourakis–Parini, 2017, cited in Bucur–Laugesen [17, Thm. 1.2]), and along $p = \infty$, $q > n/2$ in $\mathbb{R}^n$, $n \ge 3$ (Bucur–Laugesen, 2026, `arXiv:2610.29840v1`, Thm. 2), while uniform-load mean deflection was proved in all dimensions (Ashbaugh–Bucur–Laugesen–Leylekian, 2025, `arXiv:2501.15026`). Moreover, three recent preprints precede parts of this study:

- On **21 October 2026**, D. Bucur and R. S. Laugesen (`arXiv:2610.29783v1`, Thm. 3) proved a paired $L^p$ comparison in $\mathbb{R}^n$ ($n \ge 3$) for mean-zero bang-bang Dirichlet Poisson sources whenever $(3n-1)/4 \le p \le \infty$ (at $n = 3$, $p \ge 2$). By a standard extreme-point reduction over mean-zero sources with $|f| \le 1$ a.e. (Section 4.3), **`T3` ($q = \infty$, $2 \le p < \infty$, real) follows as a routine corollary**; it is therefore **demoted to a cited corollary with no novelty claim** (and Conjecture 13 of `arXiv:2610.29783v1`, the 3D clamped $L^2$ paired comparison, remains open and is not settled by `T1`).
- On **31 December 2026**, H. Mortazavi (`arXiv:2612.50271v1`, Thm. 1 at $\tau = 0$) proved the sharp real static-compliance inequality $(\int_\Omega |v|\,dx)^2 \le K_0 \int_\Omega |\Delta v|^2\,dx$ on every open set of finite volume in every $n \ge 2$, with equality characterized; at $n = 3$, $K_0 = \frac{4\pi R^7}{1575} = \frac{|\Omega|R^4}{525}$. (Mortazavi and Uyar's README also cite Z. He, Zenodo `doi:10.5281/zenodo.24797578` / version record `24797579`, both of which are removed tombstones as of 18 December 2026—HTTP 410, reason `spam`, note `User was blocked`—unread and not relied upon here.)
- On **19 December 2026**, Ali Uyar (`doi:10.5281/zenodo.25418350`, Lean 4.37.0) publicly refuted Bucur–Laugesen's Conjecture 3 in $\mathbb{R}^3$ using an explicit equal-volume oblate ellipsoid for $3 - 10^{-300} \le p < 3$ and $1 \le q < 1 + \delta_p$ (including strictly interior $1 < p, q < \infty$), introducing the opposite-pole dipole test with harmonic-moment correction. We do **not** claim priority over the bare refutation of Conjecture 3, and we credit Uyar for the dipole-plus-harmonic-correction mechanism.

As of 1 January 2027, to our knowledge based on targeted literature searches, we establish **three** new headline results (`T1` for $2 < p < \infty$, `T4`, and `T5`, priority provisional), all without sign-definiteness assumptions on minimizers:

- **T1 ($q = 2$, $2 \le p < \infty$; new beyond prior $(2,2)$):** ball minimality for real and complex displacements (Section 4.1; independent second proof in Appendix A with interval certificate `C1`).
- **T4 (large finite $p$ for every $3/2 < q < \infty$; new):** ball minimality for real displacements whenever $p\delta \ge 4K(r)$ (Section 4.4).
- **T5 (failure persists just beyond $p = 3$ near $q = 1$; new):** building on Uyar's dipole-with-harmonic-moment-correction mechanism for $p < 3$, symmetry breaking persists near $(3,1)$ for $r(p-3) \le 3 - \sigma$, and explicitly for $r \ge 10^{60}$, $0 \le r(p-3) \le 1/10$ (Section 5; exact rational margins `C2`).

Two additional results in this paper are **demoted with no novelty claim**:

- **T2 ($(p,q) = (1,2)$, static compliance):** $(\int_\Omega |u|\,dx)^2 \le \frac{|\Omega|R^4}{525}\int_\Omega |\Delta u|^2\,dx = \frac{4\pi R^7}{1575}\int_\Omega |\Delta u|^2\,dx$ is **demoted to a cited alternative proof** (real case: Mortazavi, 2026; our chord/rearrangement proof in Section 4.2 also handles complex-valued functions directly without losing a constant, and Appendix B gives an alternative real proof).
- **T3 ($(p,q) = (p, \infty)$, $2 \le p < \infty$, bounded Laplacian):** **demoted to a cited corollary** of Theorem 3 of Bucur–Laugesen (`arXiv:2610.29783v1`, 21 Oct 2026), with an explicit extreme-point derivation and our retained alternative direct proof in Section 4.3.

None of `T1`–`T5` is formalized in Lean or another proof assistant. Equation numbering is local to each proof subsection.

---

## 1. Context, Admissibility, and Prior Work

1. **Linear Rayleigh conjecture in $\mathbb{R}^3$ and higher dimensions.** Ashbaugh and Benguria (1995) proved $\Gamma_{2,2}(\Omega) \ge \Gamma_{2,2}(\Omega^*)$ in $\mathbb{R}^2$ and $\mathbb{R}^3$ (independently of Nadirashvili, 1995, in $\mathbb{R}^2$). Dai, Sun, and Zhang (2026) posted proofs of the linear $(2,2)$ conjecture in dimensions $4$ and $5$ (`arXiv:2611.29957`, submitted 23 November 2026, revised 11 December 2026) and in dimensions $6$ and higher (`arXiv:2612.19965`, submitted 12 December 2026, revised 26 December 2026).
2. **Nonlinear clamped quotients and mean-zero Poisson comparison.** Bucur and Laugesen (2026, `arXiv:2610.29840v1`) proved ball minimality for all $1 \le p, q \le \infty$ in $\mathbb{R}^2$ (Theorem 1) and for $p = \infty$, $q > n/2$ in $\mathbb{R}^n$, $n \ge 3$ (Theorem 2), and posed Conjecture 3 asking whether ball minimality holds across the full compact Sobolev embedding range $1/q < 1/p + 2/n$ in $n \ge 3$. In the companion paper (`arXiv:2610.29783v1`, 21 October 2026), Theorem 3 establishes a paired $L^p$ comparison in $\mathbb{R}^n$ ($n \ge 3$) for mean-zero bang-bang Dirichlet Poisson sources whenever $(3n-1)/4 \le p \le \infty$ (at $n = 3$, $p \ge 2$), from which `T3` follows as a routine corollary (Section 4.3). Notably, Conjecture 13 of `arXiv:2610.29783v1`—the 3D clamped $L^2$ paired comparison $\int_\Omega u^2\,dx \le \max\{\int_B v^2\,dx, \int_B w^2\,dx\}$ for $f = -\Delta u$ and Dirichlet ball solutions $-\Delta v = f^*$, $-\Delta w = (-f)^*$—remains **open** and is **not** settled by `T1`.
3. **Uniform-load mean deflection vs. arbitrary-sign compliance (prior work).** Ashbaugh, Bucur, Laugesen, and Leylekian (2025, `arXiv:2501.15026`) maximized the mean deflection of a clamped plate under uniform transverse load in every dimension, which bounds $\Gamma_{1,2}^{\mathrm{mean}}(\Omega) := \inf_{\int u \neq 0} \|\Delta u\|_2 / |\int u| \ge \Gamma_{1,2}^{\mathrm{mean}}(\Omega^*)$. On the ball $B$, Boggio's positivity theorem gives $G_B > 0$ and hence $\Gamma_{1,2}(B) = \Gamma_{1,2}^{\mathrm{mean}}(B)$. On a general non-ball domain $\Omega \subset \mathbb{R}^3$, however, the biharmonic Green function can change sign, so $\Gamma_{1,2}(\Omega) \le \Gamma_{1,2}^{\mathrm{mean}}(\Omega)$ runs in the wrong direction and does not imply the arbitrary-sign bound `T2`. On **31 December 2026**, H. Mortazavi (`arXiv:2612.50271v1`, Thm. 1 at $\tau = 0$) proved the sharp real arbitrary-sign compliance inequality $(\int_\Omega |v|\,dx)^2 \le K_0 \int_\Omega |\Delta v|^2\,dx$ for all open sets of finite volume in every dimension $n \ge 2$ (and more generally under tension $\tau \ge 0$ in all $n \ge 2$ and compression below the buckling load of the ball for $n \le 16$), with equality characterized ($\Omega = B_m \setminus N$ up to translation, $N$ relatively closed of $H^2$-capacity zero). At $n = 3$, $K_0 = \frac{4\pi R^7}{1575} = \frac{|\Omega|R^4}{525}$. (Mortazavi and Uyar's repository README also cite Z. He, *Sharp compliance of clamped plates under variable loads*, Zenodo 2026, `doi:10.5281/zenodo.24797578`, version record `24797579`; both Zenodo records are removed tombstones as of 18 December 2026—HTTP 410, removal reason `spam`, note `User was blocked`—so their content is unread and we do not rely on them.) Accordingly, `T2` is demoted to a cited alternative proof with no novelty claim. Notice also that the standard two-ball nodal relaxation fails strictly at $(1,2)$: testing equal half-volume balls with the radial Dirichlet solution of $-\Delta w = (R^2 - |x|^2)/6$ yields a squared ratio to $\Gamma_{1,2}(B)$ of $2^{4/3} \cdot (3/10)$, whose cube is $54/125 < 1$ (verified in `C2`).
4. **Prior refutation of Conjecture 3 and dipole mechanism (19 December 2026).** Ali Uyar (`doi:10.5281/zenodo.25418350`, Lean 4.37.0 repository `https://github.com/aliuyar1234/bucur-laugesen-clamped-quotient-lean4`) publicly proved (kernel-checked across four proof checkers) that for the equal-volume oblate ellipsoid $G = \{x \in \mathbb{R}^3 : \|x\|^2 + (a^6 - 1)x_2^2 < a^2\}$ (with 0-indexed third coordinate $x_2$, i.e., semiaxes $a, a, a^{-2}$) and $a = 1 + 1/3{,}600{,}000$, every $3 - 10^{-300} \le p < 3$ admits $\delta_p > 0$ such that $\Gamma_{p,q}(G) < \Gamma_{p,q}(B)$ for all $1 \le q < 1 + \delta_p$ with $1/q < 1/p + 2/3$, including strictly interior $1 < p, q < \infty$. Uyar's proof introduced the idea of testing an opposite-pole dipole with harmonic-moment correction for $p < 3$ near $q = 1$. Our package does **not** claim priority over this refutation or over the dipole-with-harmonic-correction idea; `T5` extends this mechanism to prove that symmetry breaking persists just beyond $p = 3$ near $(3,1)$, while `T1` (for $2 < p < \infty$) and `T4` establish new positive regimes.
5. **Additional endpoint results.** For completeness, prior published results for $\Gamma_{p,q}$ also include $(p,q) = (1,1)$ **in the plane ($n = 2$)** (Parini, Ruf, and Tarsi, 2015, cited in Bucur–Laugesen [25, Thm. 1.2 and Cor. 7.3]; Katzourakis and Parini, 2017, note in their introduction that in the clamped case, positivity of the first eigenfunction in a ball and the Faber–Krahn inequality for $p = 1$ were shown only in dimension $n = 2$; we do not claim $(1,1)$ is known in $\mathbb{R}^3$) and $(p,q) = (\infty, \infty)$ among $C^{1,1}$ domains in all dimensions (Katzourakis and Parini, 2017, cited in Bucur–Laugesen [17, Thm. 1.2]).

---

## 2. Preliminaries and Admissibility

For $1 \le q < \infty$, $W_0^{2,q}(\Omega)$ is the closure of $C_c^\infty(\Omega)$ in $W^{2,q}(\Omega)$, and in the compact Sobolev embedding range $1/q < 1/p + 2/3$ the infima over $W_0^{2,q}(\Omega) \cap L^p(\Omega)$ and $C_c^\infty(\Omega)$ coincide (for $q = 1$, $p < 3$, via the $L^1 \to L^p$ boundedness of the Newton potential on bounded sets). For $q = \infty$, Section 4.3 explicitly covers both standard interpretations of $W_C^{2,\infty}(\Omega)$: $\bigcap_{1 < r < \infty} W_0^{2,r}(\Omega)$ with $\Delta u \in L^\infty(\Omega)$, and globally $C^{1,1}$ zero extensions with bounded weak Laplacian.

In `T1`–`T4`, volume is normalized to $4\pi/3$ (so $|\Omega| = 1$ in ball-volume units $d\mu = 3\,dx/(4\pi)$) where indicated, and the radial volume coordinate on the unit ball $B = B_1(0)$ is $s = |x|^3$ (or $x = r^3$). In `T5` and Section 4.2, ordinary Euclidean volume $dx$ is used.

---

## 3. Main Results

### <a id="t1"></a>T1. Quadratic bending energy ($q = 2$, all finite $p \ge 2$; new beyond prior $(2,2)$)

For every nonempty bounded open set $\Omega \subset \mathbb{R}^3$ (with equal-volume ball $\Omega^*$) and every finite $p \ge 2$, $\Gamma_{p,2}(\Omega) \ge \Gamma_{p,2}(\Omega^*)$ over $W_0^{2,2}(\Omega)$ (both real and complex functions), without sign assumptions on minimizers. (The linear case $(p,q) = (2,2)$ is prior work of Ashbaugh–Benguria, 1995; `T1` is new for $2 < p < \infty$. Conjecture 13 of `arXiv:2610.29783v1`—the 3D clamped $L^2$ paired comparison—remains open and is not settled by `T1`.) Proof in Section 4.1; independent second proof in Appendix A with interval certificate `C1`.

### <a id="t2"></a>T2. Static compliance ($(p, q) = (1, 2)$) — *demoted: cited alternative proof (no novelty claim)*

For every nonempty bounded open set $\Omega \subset \mathbb{R}^3$ (with equal-volume centered ball $\Omega^* = B_R(0)$ of radius $R = (3|\Omega|/(4\pi))^{1/3}$) and every $u \in W_0^{2,2}(\Omega)$ (real or complex), without sign assumptions,
$$\left(\int_\Omega |u|\,dx\right)^2 \le \frac{|\Omega|R^4}{525} \int_\Omega |\Delta u|^2\,dx = \frac{4\pi R^7}{1575} \int_\Omega |\Delta u|^2\,dx = \frac{1}{120}\left(\int_{\Omega^*}(R^2 - |x|^2)^2\,dx\right)\int_\Omega |\Delta u|^2\,dx,$$
with equality on $\Omega^*$; equivalently $\Gamma_{1,2}(\Omega) \ge \Gamma_{1,2}(\Omega^*)$. The real case is prior work of H. Mortazavi (`arXiv:2612.50271v1`, 31 December 2026, Thm. 1 at $\tau = 0, n = 3$, with equality cases characterized). We include the chord/rearrangement proof in Section 4.2 (which also covers complex-valued $u$ directly without losing a constant) and the real implicit-transform proof in Appendix B solely as alternative proofs, with no novelty claim for `T2`.

### <a id="t3"></a>T3. Bounded Laplacian ($q = \infty$, $2 \le p < \infty$) — *demoted: cited corollary of Bucur–Laugesen `arXiv:2610.29783v1` (no novelty claim)*

For every nonempty bounded open set $\Omega \subset \mathbb{R}^3$ (with equal-volume ball $\Omega^*$) and every finite $p \ge 2$, $\Gamma_{p,\infty}(\Omega) \ge \Gamma_{p,\infty}(\Omega^*)$ for real displacements, under both the $\bigcap_{1 < r < \infty} W_0^{2,r}(\Omega)$ and globally $C^{1,1}$ zero-extension interpretations of $W_C^{2,\infty}(\Omega)$ with bounded weak Laplacian. This follows as a routine extreme-point corollary of Theorem 3 of Bucur–Laugesen (`arXiv:2610.29783v1`, 21 October 2026), which more generally yields the analogue for all $n \ge 3$ and $(3n-1)/4 \le p \le \infty$. Both the explicit derivation from Theorem 3 and our retained alternative direct proof are given in Section 4.3, with no novelty claim for `T3`.

### <a id="t4"></a>T4. Explicit finite-$p$ region for every $3/2 < q < \infty$ (new)

For every nonempty bounded open set $\Omega \subset \mathbb{R}^3$ (with equal-volume ball $\Omega^*$) and every pair $3/2 < q < \infty$, $1 < p < \infty$ satisfying $p\delta \ge 4K(r)$ — where $r = q/(q-1)$, $\delta = 2/3 - 1/q + 1/p > 0$, $K(r) = \max(1, 3/(2r))$ for $1 < r \le 2$, and $K(r) = 1 + 9/(4r^2)$ for $2 < r < 3$ — one has $\Gamma_{p,q}(\Omega) \ge \Gamma_{p,q}(\Omega^*)$ for real displacements without sign assumptions (in particular, all sufficiently large finite $p$ for each $3/2 < q < \infty$, including $q = 2, p \ge 18$). Proof in Section 4.4.

### <a id="t5"></a>T5. Symmetry breaking persists just beyond $p = 3$ near $q = 1$ (new)

Ball minimality for $\Gamma_{p,q}$ in $\mathbb{R}^3$ (over $W_0^{2,q}(\Omega)$ or $C_c^\infty(\Omega)$, real or complex) fails not only for $p < 3$ near $q = 1$ (prior work: Uyar, 19 December 2026, who introduced the opposite-pole dipole test with harmonic-moment correction) but also just beyond $p = 3$ near $(3,1)$: for every $0 < \sigma < 3$ there exists $\eta > 0$ such that for every pair $0 < q - 1 < \eta$, $|p - 3| < \eta$ with $r(p - 3) \le 3 - \sigma$ ($r = q/(q-1)$), there exist equal-volume analytic strictly convex domains $\Omega$ arbitrarily close to $\Omega^*$ with $\Gamma_{p,q}(\Omega) < \Gamma_{p,q}(\Omega^*)$. Explicitly, this holds for all $r \ge 10^{60}$ and $0 \le r(p - 3) \le 1/10$. Proof in Section 5; exact rational margin checks in `C2`.

### <a id="c1"></a>C1. Directed-rounding interval certificate for Appendix A

The standard-library Python script `verification/verify_q2_boxes.py` certifies the scalar inequality used in Appendix A's independent second proof of `T1` across the closed rectangle $1/32 \le z \le 1/2$, $2^{-40} \le b \le 1/2$ using 5,792 exact directed-rounding `Decimal` dyadic boxes. Supporting check only; does not prove `T1` without the analytical reduction.

### <a id="c2"></a>C2. Exact rational, polynomial, and truncated-series checks, $R^4$ scaling regression, and explicit `T5` margins

The standard-library Python script `verification/verify_checks.py` verifies exact rational `Fraction` identities supporting `T1` (ratio $1/2$, $H = 793/525$, and quadratic variation coefficients $26/9$ and $-65/36$ computed via exact truncated binomial-series arithmetic in $\mathbb{Q}[\epsilon]/(\epsilon^3)$ from the §4.1 formula), `T2` (unit-ball constant $1/525$, nonunit-radius $R^4$ scaling regression at $R = 1/2, 1, 2, 10$ confirming exact equality with $|\Omega|R^4/525 = 4\pi R^7/1575$ and ratio $R^4$, including $16$ at $R = 2$, against the unscaled $|\Omega|/525$, two-ball failure $54/125 < 1$, and exact bivariate polynomial verification over $\mathbb{Q}[t, z]$ of both Appendix B transform identities with a negative control rejecting the cubic mutation $(t - 1/10)(t - 7/10)(t - 6/5)$), `T3` (derivative lower bound positivity), and `T5` (explicit numerical inequalities for $r \ge 10^{60}$, $0 \le r(p-3) \le 1/10$, including cutoff/mollifier bounds, rescaling factor $> 0.999$, $0.999 < H_*/C < 1$, $\|w\|_{3r/2}/S_r < 0.401$, $\|F\|_{3r/2} < 4C$, the $A_r$ bound, and exact ratio $27/16$ at $\beta = 3$). Supporting checks only; do not prove `T1`–`T5` by themselves.

---

## 4. Proofs of Positive Regimes (T1–T4)

### 4.1 Proof of T1: Quadratic Bending Energy ($q = 2$, All Finite $p \ge 2$)

**Theorem.** In dimension three, for $q=2$ and every $2\le p<\infty$ the ball comparison holds without a sign restriction. This proof analyzes the two-ball relaxation in this part of the parameter range.

#### Reduction

Use volume units $4\pi/3$, so $|\Omega|=1$ in these units. On the unit ball the radial volume coordinate is $x=r^3$ with measure $dx$. Take real smooth compactly supported $u$, and let $H$ denote the signed decreasing rearrangement on $(0,1)$ of $-\Delta u$. In particular $\int H=0$. Write $F(x)=\int_0^x H$. Let $a,b=1-a$ be the positive and remaining volumes. The subscripts $a,b$ label the two profiles even when volumes coincide. With
$$
 W_a(x)=\int_x^a F(s)k(s)\,ds,\quad
 W_b(x)=\int_x^b F(1-s)k(s)\,ds,\qquad k(s)=1/(9s^{4/3}),
$$
the integral of $|u|^p$ is at most $\int_0^a W_a^p+\int_0^b W_b^p$. Indeed on a positive regular superlevel with volume $s(t)$ the scaled area is at least $3s^{2/3}$, while its square is at most $-s'(t)\int_{u>t}(-\Delta u)\le -s'(t) F(s)$ by coarea, Cauchy–Schwarz and integration by parts. Integrating $1\le-s'(t)k(s)F(s)$ gives the bound since $s$ decreases and any singular variation can only increase the available integral. Use $-u$ for the other sign with source rearrangement $-H(1-s)$ and enlarge its endpoint to $b$ if necessary.

Relax to arbitrary mean-zero $H$ of $L^2$ norm one, maximizing $\int |W_a|^p+\int |W_b|^p$ jointly in $a\in[0,1]$ and $H$. A maximum exists. Indeed $|F(x)|\le\sqrt{\min(x,1-x)}$ gives integrable domination after multiplying by $k$ at the relevant endpoint, so weak subsequential convergence of $H$ and convergence of $a$ suffice by dominated convergence. Replacing $F$ by $|F|$ preserves its derivative norm and improves both absolute outputs, so take nonnegative $F$. If $a=1$ the radial output on the unit ball is clamped, solving $-\Delta W=H$ with both traces zero by the radial formula. It belongs to $H^2_0$ by approximating $H$ by smooth radial mean-zero data (the identity $\|D^2 W\|_2=\|H\|_2$ and Poincaré give convergence). The case $a=0$ is the same. Thus it suffices to exclude all interior maxima.

#### Operators and stationarity

Let $T$ be radial Dirichlet inverse of $-\Delta$ on the unit ball,
$$
 Tg(x)=\int_x^1 k(s)\int_0^s g(y)\,dy\,ds,\quad
 \phi=T1=(1-r^2)/6,\quad m_g=\int_0^1 \phi g,\qquad K=T^2-\phi\otimes\phi.
$$
Write $U_a(x)=W_a(ax)$ and $U_b(x)=W_b(bx)$, and use measure $a\,dx,b\,dx$ on the pair. With oriented inputs $H_a(x)=H(ax)$ and $H_b(x)=-H(1-bx)$, the operator $L$ sending inputs to outputs acts by $a^{2/3}T,b^{2/3}T$, on the subspace orthogonal to $(1,-1)$. Its adjoint applies these same operators followed by orthogonal projection. Thus
$$
 (LL^*g)_a=a^{4/3}Kg_a+a^{2/3} b(a^{2/3}m_{g_a}+b^{2/3}m_{g_b})\phi, \tag{3}
$$
and similarly interchanging $a,b$.

At a maximum set $d=p-1\ge 1$ and $g_i=U_i^d$. By Hölder duality, the input is a common positive multiple of $L^*g$, and $U=c LL^*g$ for some $c>0$. In particular both outputs are strictly positive in $[0,1)$ since $K$ is positive there, as proved below. Also $F(a)>0$ because the integral of the first oriented input is proportional to $ab(a^{2/3}m_{g_a}+b^{2/3}m_{g_b})$. Differentiating the objective with respect to the split at fixed original $H$ therefore requires
$$
 a^{-1/3}\int_0^1 g_a=b^{-1/3}\int_0^1 g_b=:\mu. \tag{4}
$$
Set $h_i=g_i/\int g_i,\ M=a m_{h_a}+b m_{h_b},\ R=a/b$, taking $a\ge b$. Thus
$$
 U_i=c\mu i^{5/3}(Kh_i+\tau_i \phi),\qquad
 \tau_a=M/R,\quad\tau_b=RM. \tag{5}
$$

#### Monotonicity of the normalized shapes

For nonnegative densities write $h\succeq l$ when $h(x)l(y)\ge h(y)l(x)$ for $x<y$, i.e. the ratio is decreasing (non-strictly). This implies larger expectation for decreasing functions by integrating the cross inequality, also after tilting both densities by the same positive weight and renormalizing.

The kernel
$$
 K(x,y)=\int_x^1\int_y^1 k(s)k(t)(\min(s,t)-st)\,dt\,ds
$$
is positive inside and continuous up to the endpoints by integrability, including at $(0,0)$. It is decreasing in each variable and has nonnegative two-by-two minors for increasing rows and columns. Indeed each integration kernel $\mathbf1_{x<s}$ has that property, as does $\min(s,t)-st$ by checking ratios of two rows (constant, increasing for the later/earlier row, then constant). Products under integration preserve it by the two-by-two determinant formula, integrating products of minors over ordered intermediate variables. Thus $Kh/Kl$ decreases when $h\succeq l$. Moreover $K(x,y)/\phi(y)$ decreases in $y$ as it is a weighted tail average in $t$ with weights $tk(t)$ of a decreasing function, using that $(\min(s,t)-st)/t$ decreases. Consequently $Kh/\phi$ decreases in $x$, and $h\succeq l$ implies $m_h\ge m_l$ and $Kh/m_h\ge Kl/m_l$ pointwise.

For $\tau>0$, a density solving
$$
 h=\frac{(Kh+\tau\phi)^d}{\int(Kh+\tau\phi)^d} \tag{6}
$$
is unique. To see this, $w=Kh+\tau\phi$ satisfies $\Delta^2 w=h=w^d/D$ where $D=\int w^d$, with $w(1)=0$, $w'(1)=-\tau/3$ in radius, and $(\Delta w)'(1)=1/3$. The radial formulas give regularity up to the center. Normalize to $v(r)=w(r/B)/w(0)$ with $B^4=w(0)^{d-1}/D$. Then $\Delta^2v=v^d$ up to the first zero $B$, $v(0)=1$, and
$$
 \tau=-v'(B)/(B^2 (\Delta v)'(B))
      =-v'(B)/\int_0^B r^2 v(r)^d\,dr .
$$
The initial value $\Delta v(0)$ determines the solution uniquely by integrating the radial Laplacian twice (local contraction for a bounded range by the $O(r^4)$ double inverse bound and local Lipschitz nonlinearity, then ordinary uniqueness). For two solutions with strictly larger initial Laplacian for the first, the difference $z=v_1-v_2$ remains positive away from zero up to the smaller first zero. Indeed $\Delta z$ starts positive and increases while $z>0$, hence $z'/r$ is positive increasing as a scaled radial average. Thus $B_1>B_2$ and $z'(r)\ge 2z(r)/r$. Also $-v_1'(r)/r$ decreases since $\Delta v_1$ increases. Put $P=-v_1'(B_1)/B_1>0$. Then $z(B_2)=v_1(B_2)\ge P(B_1^2-B_2^2)/2$ and
$$
 -v_2'(B_2)=-v_1'(B_2)+z'(B_2)\ge P B_1^2/B_2>-v_1'(B_1).
$$
The denominator for $v_2$ is also strictly smaller, so equal $\tau$ is impossible. For identical normalized solutions $h$ is fixed by normalization of the $d$th power.

Furthermore $\tau_1\le\tau_2$ implies $h_1\succeq h_2$ for solutions. Iterate the right side of (6) starting at the constant density. The map preserves the simultaneous order on inputs and parameters. For $h\succeq l$, the ratio $(Kh+\tau_1\phi)/(Kl+\tau_2\phi)$ is a weighted average of $Kh/Kl\ge1$ and $\tau_1/\tau_2\le 1$, where the first quantity and its weight $Kl/(Kl+\tau_2\phi)$ are decreasing. At fixed parameter the iterates therefore increase in the order from the constant start. They converge since integrals against decreasing continuous functions converge monotonically, while the iterates after the first are precompact in the uniform topology by continuity of $K$, boundedness on densities and the positive denominator bound from $\tau\phi$. The limit is the unique solution. This proves the asserted order.

#### Excluding unequal radii

Suppose $R>1$. By (5) and (6), $h_a\succeq h_b$. Let $k_0=Kh_b/(m_{h_b}\phi)$, a decreasing function. Then $Kh_a\ge M k_0\phi$ and $Kh_b\le M k_0\phi$. Also $h_b\succeq\phi/\int\phi$ by (6) since $d\ge1$ and $Kh_b/\phi$ decreases. By the weighted order and $K1=(1-r^2)^2/120$,
$$
 \frac{\int k_0\phi}{\int\phi}
 =\frac{\int h_b K1}{m_{h_b}\int\phi}
 \ge\frac{\int\phi K1}{\int\phi^2\int\phi}=\frac12 .
$$
The ratio of $L^d$ norms of $\phi(k_0+1/R)$ and $\phi(k_0+R)$ is at least the ratio of their integrals. In fact apply Jensen to the decreasing ratio under the probability proportional to $[\phi(k_0+R)]^d$, which favors smaller $x$ at least as much as the probability proportional to $\phi(k_0+R)$. Using (5) now gives
$$
 \frac{\|U_a\|_d}{\|U_b\|_d}
 \ge R^{5/3}\frac{1/2+1/R}{1/2+R}
 > R^{1/3}\ge R^{1/(3d)} .
$$
The strict inequality is $(x-1)^3(x+1)>0$ with $x=R^{1/3}$. This contradicts (4).

#### Excluding equal radii

At $a=b$, (4)–(6) and uniqueness force both densities equal to $h$, satisfying $h\propto (T^2h)^d$. We need
$$
 \frac{m_h^2}{Q}<\frac85, \qquad Q=\int h Kh .
$$
Indeed $h\succeq T^2h$ since $T^2h$ decreases, and $T$ preserves this order by the same two-by-two argument applied to its kernel $\int_{\max(x,y)}^1 k(s)ds$. Hence $h\succeq (T^2)^n h$ for every $n$. Up to positive scaling the latter converge in $L^2$ to $e(r)=\sin(\pi r)/r$: under multiplication by $r$ the radial Dirichlet inverse is the ordinary one-dimensional Dirichlet inverse with sine eigenbasis and multipliers $(j\pi)^{-2}$, and the first coefficient is positive. Thus $h\succeq e$ a.e. by subsequential convergence. Applying weighted order twice to $K(x,y)/(\phi(x)\phi(y))$ gives
$$
 Q/m_h^2\ge \frac{\int e Ke}{m_e^2}=\frac{\pi^2}{6}-1>\frac58
$$
using $Te=e/\pi^2$, $\int e=3/\pi$, and $\int e^2=3/2$.

Consider the squared dual quotient $\langle g,LL^*g\rangle/\|g\|_{p'}^2$ with the same weighted pair measure as before. The balanced candidate attains the global maximum of this quotient if it maximizes the primal norm. Perturb to $a=(1+\epsilon)/2,\ b=(1-\epsilon)/2$, using test data $g_a=(1+\epsilon/2)h,\ g_b=(1-\epsilon/2)h$. Put $t_a=1+\epsilon/2, t_b=1-\epsilon/2$. By (3), the numerator is
$$
 (a^{7/3}t_a^2+b^{7/3}t_b^2)Q+ab(a^{2/3}t_a+b^{2/3}t_b)^2 m_h^2.
$$
The denominator is at most $\|h\|_{p'}^2(a t_a^2+b t_b^2)=\|h\|_{p'}^2(1+5\epsilon^2/4)$ since $p'\le2$, with equality at zero. Dividing by this upper bound yields
$$
 \frac{2^{-4/3}}{\|h\|_{p'}^2}
 \left[ Q+m_h^2+\epsilon^2\left(\frac{26}{9}Q-\frac{65}{36}m_h^2\right)+O(\epsilon^4)\right].
$$
The quadratic coefficient is positive by the strict ratio bound. This excludes the last interior case. The reduction and density in $W^{2,2}_0$ finish the theorem. For complex inputs, apply the real result to the two components and use the triangle inequality in $L^{p/2}$ on the sum of squares.

*Remark (relation to Conjecture 13 of `arXiv:2610.29783v1`).* Theorem `T1` maximizes over all mean-zero sources $H \in L^2$ of unit norm rather than comparing $\|u\|_{L^2(\Omega)}$ against the two specific Dirichlet ball solutions for $f^*$ and $(-f)^*$. Consequently, `T1` does **not** settle Conjecture 13 of Bucur–Laugesen (`arXiv:2610.29783v1`), the 3D clamped $L^2$ paired comparison, which remains open.

### 4.2 Alternative Proof of T2: Static Compliance ($(p, q) = (1, 2)$, Real and Complex)

*Note (prior work).* For real-valued $u \in H_0^2(\Omega)$, inequality (8) below (with equality cases) is a special case ($\tau = 0, n = 3$) of Theorem 1 of H. Mortazavi (`arXiv:2612.50271v1`, 31 December 2026). We retain this self-contained chord/rearrangement argument strictly as a cited alternative proof (no novelty claim); it also applies directly to complex-valued $u \in W_0^{2,2}(\Omega)$ without losing a constant.

**Theorem.** For every nonempty bounded open \(\Omega\subset\mathbb R^3\), with \(B\) the equal-volume centered ball of radius \(R\), one has
\[
 \left(\int_\Omega |u|\,dx\right)^2
 \le \frac1{120}\int_B(R^2-|x|^2)^2dx\ \int_\Omega|\Delta u|^2dx
 =\frac{|\Omega|R^4}{525}\int_\Omega|\Delta u|^2dx
 =\frac{4\pi R^7}{1575}\int_\Omega|\Delta u|^2dx,
 \qquad u\in W^{2,2}_0(\Omega).
 \tag{8}
\]
Equality is attained on the ball. In this argument all integrals are with ordinary Lebesgue measure unless noted otherwise.

#### One-dimensional inequality and angular averaging

It suffices to prove (8) for smooth compactly supported functions by density. For \(x\in\Omega\) and unit \(e\) let \(d_+,d_-\) denote the distances to the first exit along \(e,-e\) respectively. They are measurable, since containment of a compact segment in the open domain is an open condition. Put \(K(x,e)=d_+d_-\), and denote normalized spherical averaging by brackets \(\langle \cdot\rangle\).

On an open interval \((0,L)\), set \(v(t)=t^2(L-t)^2\). For a smooth compactly supported real \(f=vw\) integration by parts gives
\[
 \int |f''|^2-\int\frac{v''''}v f^2
 =\int v^2(w'')^2+\int(2(v')^2-4vv'')(w')^2 \ge0 .
\]
The last coefficient equals \(-8(\sqrt v)^3(\sqrt v)''\ge0\), and \(v''''=24\). Restricting \(u\) to the component intervals of lines in direction \(e\), summing and integrating transversely gives
\[
 \int_\Omega |\partial_{ee}u|^2\ge 24\int_\Omega |u|^2 K(x,e)^{-2}dx .
\]
Each restriction has compact support in its interval because the support stays a positive distance from the complement. For complex functions one can add the estimates on real and imaginary parts. Averaging the left side gives \(\frac15\int|\Delta u|^2\), by Plancherel for the zero extension and \(\langle(e\cdot\xi)^4\rangle=|\xi|^4/5\), since the first coordinate of a uniform direction in dimension three is uniform on \([-1,1]\). Thus
\[
 120\int_\Omega |u|^2/H(x)\,dx\le\int_\Omega |\Delta u|^2dx,\qquad
 H(x)=\langle K(x,e)^{-2}\rangle^{-1} .
\]
Cauchy-Schwarz reduces (8) to \(\int_\Omega H\le \int_B(R^2-|x|^2)^2dx\).

#### Rearranging the chord products

By convexity of \(t\mapsto t^{-4/3}\),
\[
 H(x) \le \langle K(x,e)^{3/2}\rangle^{4/3}.
\]
Write \(f=\mathbf1_\Omega\). Extending each ray beyond its first exit in a nonnegative integral gives
\[
 \begin{aligned}
 \langle K^{3/2}\rangle
 &\le \frac9{16\pi}\int_{S^2}\int_{s,t>0} (st)^{1/2} f(x-se) f(x+te) \,ds\,dt\,d\sigma(e)\\
 &=\frac9{16\pi}\int_0^1 [\theta(1-\theta)]^{1/2}
 \int_{\mathbb R^3} f(x-\theta y) f(x+(1-\theta)y) \,dy\,d\theta
 =:P_f(x).
 \end{aligned}
\]
Here \(d\sigma\) is surface area, \(s=\theta r\), \(t=(1-\theta)r\), \(ds\,dt=r\,dr\,d\theta\), \(y=re\). The exponent \(3/2\) exactly supplies the radial Jacobian. For a ball, both steps are equalities inside since the chord has no gaps and \(K(x,e)=R^2-|x|^2\) in every direction. Moreover \(P_{\mathbf1_B}=0\) outside the closed ball, by convexity.

For any bounded measurable set \(A\), changing variables \(v=x-\theta y,\ w=x+(1-\theta)y\), of unit Jacobian, gives
\[
 \int_A P_f=\frac9{16\pi}\int_0^1[\theta(1-\theta)]^{1/2}
 \iint f(v)f(w)\mathbf1_A((1-\theta)v+\theta w)\,dv\,dw\,d\theta .
\]
The inner integral increases weakly on replacing each indicator by that of a centered ball of equal measure (a proof is below). Consequently \(\int_A P_f\le\int_{A^*}P_{\mathbf1_B}\). Both functions are bounded with bounded support, by the formula and boundedness of the domain. Taking \(A=\{P_f>s\}\) shows
\[
 \int(P_f-s)_+\le\int(P_{\mathbf1_B}-s)_+\qquad(s>0).
\]
Integrate against \((4/9)s^{-2/3}ds\) to deduce \(\int P_f^{4/3}\le\int P_{\mathbf1_B}^{4/3}\). This proves (8). The ball function \((R^2-|x|^2)^2\) belongs to the clamped space by cutting off in a vanishing boundary layer, and has bi-Laplacian 120. Integration by parts verifies equality in (8). Thus the quotient comparison holds at \((p,q)=(1,2)\) without assuming positivity on any domain.

#### Proof of the rearrangement used above

The assertion for the inner integral reduces by positive dilations to the usual three-factor inequality for \(\iint f(v)g(w)h(v+w)\,dv\,dw\). Here is a self-contained argument.

In one dimension take three bounded sets of lengths \(A,B,C\), the first two positive. Parameterize the first two by their increasing quantiles on \((0,A),(0,B)\) in length measure. Each quantile pushes length to the restricted length measure and increases at least as fast as its argument, since an interval contains at most its length of mass. Slice the parameter rectangle \((u,v)\) by \(t=\min(v,A-u)\). For each \(0<t<\min(A,B)\) traverse the row \(v=t,0<u<A-t\), then the column \(u=A-t,t<v<B\). This disintegrates area as path length times \(dt\), directly by Fubini on the two regions. Along the path the sum of the two quantiles increases by at least distance traveled. The path length falling into the third set is at most \(\min(C,A+B-2t)\), by covering the set with intervals. For centered intervals the sum traverses the centered interval of length \(A+B-2t\) at unit speed, giving equality in this upper bound. Integrating proves the inequality. The zero-length cases are immediate. Layer cake extends it to bounded nonnegative functions with bounded support.

For compactly supported nonnegative Lipschitz functions in three dimensions, rearrange on every line parallel to a given direction by centering all superlevel intervals on the orthogonal plane through zero. The inequality on lines and Fubini imply that simultaneous such Steiner symmetrization of the three functions cannot decrease the integral. Their supports remain in a common centered closed ball and their Lipschitz constants do not increase. To verify the latter, if a positive superlevel set at height \(a\) enlarged by an open ball of radius \(r\) lies in one at height \(b\), this inclusion of the enlargement persists after centering. Indeed two parallel fibers a transverse distance \(d<r\) apart require enlargement by the interval of radius \(\sqrt{r^2-d^2}\); enlarging a nonempty bounded open subset of a line by an interval increases its length by at least the interval length, as seen by adjoining the two exterior ends. Centered fibers therefore satisfy that inclusion. Apply this with \(a-b\) the Lipschitz constant times \(r\), and vary the heights. Centering of the open superlevels defines a function by nesting and continuity of lengths from below as heights decrease.

Take the uniform closure of triples obtained by any finite number of simultaneous centerings. It is compact by equicontinuity and the common support bound. It is stable under each further centering because order of functions is preserved and uniform distance cannot increase (compare superlevels at heights differing by that distance). Each triple has the same individual value distributions as the original, by uniform convergence on the fixed ball. Choose a triple in the closure minimizing the sum of the three second moments \(\int |x|^2 f(x)dx\) and analogues. Each centering decreases each moment weakly, by layer cake and the strict minimum of the integral of squared distance on a line at a centered interval of prescribed length. Equality forces the function to be unchanged almost everywhere, hence everywhere by continuity. Thus all three functions are fixed by every centering. Reflection symmetry in all planes through zero and monotonicity along diameters make them exactly their radial decreasing rearrangements. The integral is continuous on the closure, proving the assertion for Lipschitz functions.

Finally approximate indicators by compactly supported Lipschitz functions between zero and one in \(L^1\), with a common support bound. Rearrangement contracts \(L^1\) distance by layer cake, since centered superlevel sets are nested across each pair at a fixed height. The trilinear integral converges by telescoping differences and bounding each by the corresponding \(L^1\) error times a uniform bound on another factor's integral and the remaining supremum norm. This proves the required set inequality.

### 4.3 Cited Corollary T3: Bounded Laplacian ($q = \infty$, $2 \le p < \infty$) — *demoted: no novelty claim*

*Note (prior work and demotion).* Theorem `T3` is a routine corollary of Theorem 3 of Bucur and Laugesen (`arXiv:2610.29783v1`, 21 October 2026), which establishes paired $L^p$ comparison for mean-zero bang-bang Dirichlet Poisson sources in $\mathbb{R}^n$ ($n \ge 3$) whenever $(3n-1)/4 \le p \le \infty$ (at $n = 3$, this is $2 \le p \le \infty$). We therefore **demote `T3` to a cited corollary with no novelty claim**. Below we give the explicit derivation of `T3` from Theorem 3 (which applies verbatim to all $n \ge 3$ and $(3n-1)/4 \le p \le \infty$), followed by our retained alternative direct proof. The signed nodal reduction in the direct proof is still used by Theorem `T4` (Section 4.4) and Appendix A, and its monotonicity step $M(a,p) + M(1-a,p) \le M(1,p)$ is the $\theta = 1/2$ case of inequality (31), $J_p(a) \le \max\{J_p(0), J_p(1)\}$, in Section 8 of `arXiv:2610.29783v1`.

#### Explicit derivation from Bucur–Laugesen (`arXiv:2610.29783v1`, Theorem 3)

Let $\Omega \subset \mathbb{R}^3$ be a nonempty bounded open set, $B = B_R(0)$ the equal-volume centered ball, and $2 \le p < \infty$. Set
$$K := \left\{f \in L^\infty(\Omega) : |f| \le 1 \text{ a.e. on } \Omega,\ \int_\Omega f\,dx = 0\right\},$$
and let $G : L^2(\Omega) \to H_0^1(\Omega)$ be the Dirichlet solution map sending $f$ to the unique weak solution $u = Gf \in H_0^1(\Omega)$ of $-\Delta u = f$ in $\Omega$.

1. **Admissible clamped functions lie in $G(K)$.** Take any real clamped $u \in W_C^{2,\infty}(\Omega)$ normalized to $\|\Delta u\|_{L^\infty(\Omega)} \le 1$. Under the intersection interpretation $u \in \bigcap_{1 < r < \infty} W_0^{2,r}(\Omega)$, we have $u \in H_0^2(\Omega) \subset H_0^1(\Omega)$, and approximating $u$ in $H^2(\Omega)$ by $C_c^\infty(\Omega)$ functions gives $\int_\Omega (-\Delta u)\,dx = 0$ and $u = G(-\Delta u)$. Under the globally $C^{1,1}$ zero-extension interpretation, the zero extension $\tilde{u} \in C^{1,1}(\mathbb{R}^3)$ satisfies $\tilde{u} = 0$ and $\nabla \tilde{u} = 0$ outside $\Omega$, hence $D^2 \tilde{u} = 0$ a.e. outside $\Omega$; applying the divergence theorem on a large ball $B_M \supset \overline{\Omega}$ gives $\int_\Omega (-\Delta u)\,dx = \int_{B_M} (-\Delta \tilde{u})\,dx = 0$. Since $\tilde{u}$ is continuous in $H^1(\mathbb{R}^3)$ and vanishes outside $\Omega$, the truncations $(u - \varepsilon)_+ - (-u - \varepsilon)_+$ have compact support in $\Omega$ and converge to $u$ in $H^1(\Omega)$ as $\varepsilon \downarrow 0$, so $u \in H_0^1(\Omega)$ and again $u = G(-\Delta u)$ with $-\Delta u \in K$.
2. **Convexity and weak-* compactness/continuity.** The set $K$ is convex, bounded in $L^\infty(\Omega)$, and weak-* closed (testing against $\mathbf{1}_\Omega \in L^1(\Omega)$ preserves $\int_\Omega f\,dx = 0$, and $|\int_\Omega f\phi\,dx| \le \|\phi\|_{L^1(\Omega)}$ for all $\phi \in L^1(\Omega)$ preserves $|f| \le 1$ a.e.), hence weak-* compact by Banach–Alaoglu (and metrizable since $L^1(\Omega)$ is separable). The functional $\Phi(f) := \|Gf\|_{L^p(\Omega)}$ is convex by linearity of $G$ and convexity of $\|\cdot\|_{L^p(\Omega)}$. It is also weak-* continuous on $K$: if $f_k \stackrel{*}{\rightharpoonup} f$ in $K$, then $f_k \rightharpoonup f$ weakly in $L^2(\Omega)$ (since $|\Omega| < \infty$). Testing $-\Delta(Gf_k) = f_k$ with $Gf_k$ and applying Poincaré's inequality bounds $(Gf_k)$ in $H_0^1(\Omega)$, so Rellich–Kondrachov yields $Gf_k \to Gf$ strongly in $L^2(\Omega)$ (as any subsequential limit solves the same weak Dirichlet equation). Moreover, taking a quadratic barrier $\psi(x) = (R_M^2 - |x|^2)/6$ on a ball $B_M \supset \overline{\Omega}$ with $-\Delta \psi = 1 \ge |f_k|$ on $\Omega$ and testing $-\Delta(\pm Gf_k - \psi) = \pm f_k - 1 \le 0$ with $(\pm Gf_k - \psi)_+ \in H_0^1(\Omega)$ gives $|Gf_k| \le R_M^2/6$ a.e. on $\Omega$. Dominated convergence (along subsequences, hence for the full sequence) yields $Gf_k \to Gf$ strongly in $L^p(\Omega)$ for every finite $1 \le p < \infty$, so $\Phi(f_k) \to \Phi(f)$.
3. **Reduction to bang-bang extreme points.** By Bauer's maximum principle (convex weak-* continuous functional on a compact convex set in $(L^\infty(\Omega), w^*)$), $\Phi$ attains its maximum on $K$ at an extreme point $f_* \in K$. Every extreme point of $K$ satisfies $|f_*| = 1$ a.e. on $\Omega$: otherwise, for some $\varepsilon > 0$ the set $S = \{x \in \Omega : |f_*(x)| \le 1 - \varepsilon\}$ has positive measure, and splitting $S = S_1 \sqcup S_2$ into two disjoint measurable subsets of equal positive measure produces $h = \varepsilon(\mathbf{1}_{S_1} - \mathbf{1}_{S_2}) \not\equiv 0$ with $\int_\Omega h\,dx = 0$ and $f_* \pm h \in K$, contradicting extremality.
4. **Application of Theorem 3.** Write $f_* = \mathbf{1}_E - \mathbf{1}_{\Omega \setminus E}$ with $E = \{f_* = 1\}$. Zero mean gives $|E| = |\Omega \setminus E| = |\Omega|/2$, so $f_*$ is a mean-zero bang-bang source with $A_0 = B_0 = 1$ and equal phase volumes. By Theorem 3 of Bucur–Laugesen (`arXiv:2610.29783v1`) at $n = 3$ (where $(3n-1)/4 = 2 \le p < \infty$), $\|Gf_*\|_{L^p(\Omega)} \le \max(\|v\|_{L^p(B)}, \|w\|_{L^p(B)})$, where $v, w \in H_0^1(B)$ solve $-\Delta v = f_*^*$ and $-\Delta w = (-f_*)^*$ on $B$. Because $A_0 = B_0 = 1$ and $|E| = |\Omega \setminus E|$, we have $f_*^* = (-f_*)^* = \mathbf{1}_{B_1} - \mathbf{1}_{B \setminus B_1}$ with $B_1 = B_{r_1}(0)$, $r_1 = 2^{-1/3}R$, so $v = w$ is radial.
5. **Clamped admissibility of $v$ on $B$.** Solving $r^{-2}(r^2 v'(r))' = -f_*^*(r)$ with $v(R) = 0$ gives $v'(r) = -r/3$ for $0 \le r \le r_1$ and $v'(r) = (r^3 - R^3)/(3r^2)$ for $r_1 < r \le R$. Hence $v'(R) = 0$ (zero normal derivative, matching $\int_B f_*^*\,dx = 0$), $v'$ is continuous across $r_1$, and $v''$ is bounded on $(0, R) \setminus \{r_1\}$ with $v$ smooth near $0$. Therefore $v$ extended by zero lies in $C^{1,1}(\mathbb{R}^3)$ and in $\bigcap_{1 < r < \infty} W_0^{2,r}(B)$ with $\|\Delta v\|_{L^\infty(B)} = 1$, so $v$ is admissible under both interpretations of $W_C^{2,\infty}(B)$. Consequently,
$$\|u\|_{L^p(\Omega)} = \|G(-\Delta u)\|_{L^p(\Omega)} \le \|Gf_*\|_{L^p(\Omega)} \le \|v\|_{L^p(B)} \le \frac{1}{\Gamma_{p,\infty}(B)},$$
which yields $\Gamma_{p,\infty}(\Omega) \ge \Gamma_{p,\infty}(B)$ (and the exact same argument holds in any dimension $n \ge 3$ for $(3n-1)/4 \le p < \infty$, with $p = \infty$ already covered by Theorem 2 of `arXiv:2610.29840v1`).

#### Alternative direct proof (nodal reduction reused in Section 4.4 and Appendix A)

**Signed nodal reduction.** Scale space to volume \(4\pi/3\), measure all integrals in units of that volume using \(d\mu=3dx/(4\pi)\). All quotient comparisons are unaffected, since both domains have identical volume and scale. Take \(u\) smooth with compact support, \(f=-\Delta u\), and write \(f^\downarrow\) for its signed decreasing rearrangement on \(0<s<1\). Then
\[
 F(s)=\int_0^s f^\downarrow(r)dr
\]
is nonnegative and concave with \(F(0)=F(1)=0\), by integration over the whole space. Rearrange the positive and negative parts of \(u\) separately. Their decreasing volume profiles satisfy
\[
 9u_+^\downarrow(s)\le U_a(s)=\int_s^a F(t)t^{-4/3}dt,\qquad
 9u_-^\downarrow(s)\le V_b(s)=\int_s^b F(1-t)t^{-4/3}dt.
\]
Here \(a,b\) dominate their respective support measures and \(a+b=1\), with profiles zero after these measures \(a,b\).

Indeed for positive regular levels \(z\) of \(u\), \(m(z)=\mu\{u>z\}\) satisfies by coarea, isoperimetry and Cauchy-Schwarz
\[
 9m(z)^{4/3}\le -m'(z)\int_{\{u>z\}} f\,d\mu\le -m'(z) F(m(z)).
\]
Integrate from \(0\) to any \(z< u_+^\downarrow(s)\), dropping the nonnegative contribution of singular decreases and jumps of \(m\) in the integral of \(-m' F(m)m^{-4/3}\). This gives the first assertion by Sard's theorem. For the second use \(-f\), whose top integral at \(t\) is \(F(1-t)\). For \(u\) compactly supported in the smooth category no regularity of the domain enters.

For \(1<q<\infty\), \(|F'|_q=|f|_q\); any bound proved on smooth tests in these variables passes by approximation and Fatou to \(W^{2,q}_0\). Conversely a concave \(F\) as above with \(F'\in L^q\) produces a single radial clamped test \(U_1(|x|^3)/9\) on the unit ball, with Laplacian \(-F'(|x|^3)\). Indeed radial integration gives the formula, and smooth mean-zero decreasing sources can be used by approximation. More explicitly, approximate \(F'\) in \(L^q\) by smooth decreasing functions constant near zero and one, subtracting their means. The resulting radial solutions are smooth up to the boundary with vanishing value and first derivatives, hence in \(W_0^{2,q}\) by cutting off a boundary layer, and converge pointwise at positive radii. Fatou suffices to realize the associated lower bound on the reciprocal ball quotient.

For the clamped \(q=\infty\) case use the zero extension, with bounded weak Laplacian and vanishing first derivatives on the exterior. The same conclusions needed below hold by finite Sobolev approximation if membership in \(W_0^{2,r}\) for every finite \(r\) is used as the clamped condition. Alternatively if clamping is expressed via a globally \(C^{1,1}\) zero extension, mollify the extension. For completeness in this latter case apply the level argument above to the mollifications only above level \(\varepsilon>0\). By uniform convergence their positive and negative superlevel sets there lie inside the corresponding sign sets of \(u\). With \(|\Delta u|_\infty\le1\), the flux over any such set of measure \(m\) is at most \(m\) and also at most \(1-m+o(1)\), by mean zero and convergence of the Laplacians in \(L^1\) to a function vanishing a.e. outside \(\Omega\). Integrate starting at \(\varepsilon\), take the mollifier radius to zero, then \(\varepsilon\downarrow0\). Uniform convergence controls rearrangements of the positive truncations. The same proof applies for the finite-Sobolev interpretation by uniform continuity of the zero extension. Thus one can take \(F(t)=\min(t,1-t)\) in both bounds. The radial solution for this data has a globally \(C^{1,1}\) zero extension, is in every finite \(W_0^{2,r}\) on the ball and has Laplacian bounded by one. If desired the source can be smoothed symmetrically around \(1/2\) without increasing that bound.

#### Exact moment comparison at infinity

In the rest of this proof \(F(t)=\min(t,1-t)\), so \(V_b=U_b\). Write
\[
 M(c,k)=\int_0^c U_c(s)^kds,\qquad
 M(c,1)=\int_0^c F(t)t^{-1/3}dt .
\]
By symmetry let \(1/2\le a<1\), \(b=1-a\). Then
\[
 M(a,1) \ge (3/5)a^{4/3}b^{1/3}=(a/b)^{4/3} M(b,1).
\]
There is equality at \(a=1/2\). The derivative of the difference with respect to \(a\), multiplied by \(5x^{2/3}/a^{2/3}\) with \(x=b/a\), equals \(5x^{5/3}-4x+1\). Its minimum is \(1-(8/5)(12/25)^{3/2}>0\).

To raise the exponent, \(R(s)=U_a(as)/U_b(bs)\) is nonincreasing on \(0<s<1\). Indeed it is a weighted tail average of \((b/a)^{1/3}F(at)/F(bt)\), nonincreasing because \(F(bt)=bt\) and \(F\) is concave. On the probability space weighted by \(U_b(bs)^k ds\) for \(k\ge1\), the average of \(R\) is at least its average weighted by \(U_b(bs)ds\), by nonnegative covariance of two decreasing functions \(R,U_b(bs)^{k-1}\). This last average is \(\ge(a/b)^{1/3}\) by the preceding estimate. Jensen gives
\[
 M(a,k)/M(b,k)\ge(a/b)^{1+k/3}\ge(a/b)^{4/3}.
\]
For every finite \(p\ge2\), differentiation under the integral yields
\[
 \frac{d}{da}\big[M(a,p)+M(1-a,p)\big]
 =p b\big[a^{-4/3}M(a,p-1)-b^{-4/3}M(b,p-1)\big]\ge0 .
\]
Continuity at \(a=1\) now gives the desired bound by \(M(1,p)\). The case \(p=\infty\) follows directly by domination by \(U_1\). Since \(U_1/9\) in the volume coordinate is admissible on the ball with Laplacian of norm one, the normalized reciprocal quotient on any domain is at most that on the ball.

### 4.4 Proof of T4: Explicit Finite-$p$ Region for Every $3/2 < q < \infty$

Use the volume convention and signed nodal reduction of Section 4.3. Let \(3/2<q<\infty\), \(1<p<\infty\),
\[
 r=q/(q-1),\qquad \delta=2/3-1/q+1/p>0,\qquad
 D(c)=\max_{|F'|_q\le1, F(0)=F(1)=0}\left|\int_s^c F(t)t^{-4/3}dt\right|_{L^p(0,c)},\quad 0<c\le1,
\]
over absolutely continuous functions. This is a one-sided norm, with the full energy including the unused interval. A maximum exists by weak compactness and dominated convergence, since \(|F(t)|\le t^{1/r}\) makes the integrand uniformly integrable up to zero. By taking \(|F|\) assume a nonnegative maximizer, of unit energy.

The conclusion below yields the parent inequality whenever
\[
 p\delta \ge 4K(r),\qquad
 K(r)=\begin{cases}
 \max(1,3/(2r)),&1<r\le2,\\
 1+9/(4r^2),&2<r<3.
 \end{cases}                                                     \tag{1}
\]
In particular it gives every fixed \(q>3/2\) all sufficiently large finite \(p\), and covers \(q=2, p\ge18\). The separate endpoint \(q=\infty\) has a stronger bound in Section 4.3.

#### Differential identity for the one-sided norm

Write \(U\) for the integral at the maximizing \(F\), \(g=(U/D(c))^{p-1}\), \(G=\int_0^c g>0\), with \(g\) set to zero beyond \(c\). Then
\[
 T(s)=\mathbf1_{s<c}\int_s^c t^{-4/3}\left(\int_0^t g\right)dt,\qquad
 D(c)=|T-k|_r,\qquad
 F'=\operatorname{sgn}(T-k)|T-k|^{r-1}/D(c)^{r-1}.
\]
Indeed \(\int U g=\int F'T\) by Fubini and \(|g|_{p'}=1\). The scalar \(k>0\) minimizing \(|T-k|_r\) makes the displayed right side for \(F'\) have mean zero and norm one, hence admissible. Hölder equality gives both assertions; in particular \(F\) is concave. Thus \(D(1)/9\) is a lower bound on the normalized reciprocal quotient on the ball by Section 4.3.

Writing \(J\) for the corresponding dual minimum raised to the \(r\)-th power in rescaled variables gives
\[
 D(c)^r=c^{r\delta}\sup_{h\ge0, |h|_{L^{p'}(0,1)}=1}
 \min_{l\in\mathbb R}
 \left(\int_0^1|T_1 h-l|^r +(1/c-1)|l|^r\right),
 \qquad T_1 h(s)=\int_s^1t^{-4/3}\int_0^t h(v)dv\,dt.
\]
Here \(h(t)=c^{1/p'}g(ct)\) attains the supremum, \(l=c^{1/3-1/p}k\), and \(J\) is the parenthesis at that optimum. This follows directly by change of variables, since each nonnegative dual test gives a lower bound, with equality as proved above. The logarithm of \(D\) is locally Lipschitz for \(0<c\le1\): this follows also from the primal formula, extending each output by zero and bounding its \(L^p\) change by a uniform multiple of the change of \(c\) on compact subintervals.

At each differentiability point \(0<c<1\), holding the chosen primal \(F\) fixed when varying \(c\) gives
\[
 \frac{D'}{D}=c^{-4/3}F(c)G/D(c)
 =c^{-4/3}(1-c)k^{r-1}G/D(c)^r.
\]
This uses differentiation of the \(p\)-moment, with zero endpoint term. Holding the chosen dual \(h\) fixed instead gives
\[
 c\frac{D'}{D}=\delta-\frac{l^r}{rcJ}
 =\delta-\frac{k^r}{rD(c)^r}.
\]
Both fixed-test functions touch from below, so their derivatives agree with that of \(D\). Differentiation of the scalar minimum requires only continuity of its unique minimizer, by coercivity and strict convexity, then sandwiching difference quotients using the two minimizers. Elimination yields the identity
\[
 c\frac{D'}{D}=\frac{\delta(1-c)}{1-c+m/r},\qquad m=c^{1/3} k/G. \tag{2}
\]

#### Explicit center bounds

The variable \(m\) is the minimizing \(L^r\) center of \(c^{1/3}T/G\) under uniform measure on \((0,1)\). The variable being centered is zero with probability \(1-c\) and otherwise bounded above in a coupling by \(X=3(t^{-1/3}-1)\), \(t\) uniform on \((0,1)\), by bounding the inner integral by \(G\). Centers are monotone under pointwise order by their defining signed-moment equation. For the dominating variable \(Y\) equal to zero with probability \(1-c\) and distributed as \(X\) otherwise, one has \(\mathbb P(Y>x)=c(1+x/3)^{-3}\) for \(x\ge0\).

For \(1<r\le2\) the center of \(Y\) is at most the mean \(3c/2\). For \(2\le r<3\) it is at most \(3\sqrt c\). To see both, at any \(z>0\) the difference of the two tails \(\mathbb P(Y>z+t)-\mathbb P(Y<z-t)\) for \(0<t<z\) is
\[
 c\left((1+(z+t)/3)^{-3}+(1+(z-t)/3)^{-3}\right)-1,
\]
increasing there, and is positive for \(t>z\). Hence if its integral weighted by \(t^{R-2}\) is nonpositive so is that with weight \(t^{r-2}\) for \(1<r\le R\), by a single sign change. These integrals times \(r-1\) (respectively \(R-1\)) give the signed moments defining the centers. Take \(R=2\) at the mean for the first case. For \(R=3\), direct tail integration gives
\[
 \mathbb E[\operatorname{sgn}(Y-z)|Y-z|^2]
 =18c/(1+z/3)-9c+3cz-z^2.
\]
At \(z=3\sqrt c\) this is nonpositive since \(2/(1+t)-2+t\le0\) for \(0\le t\le1\). This proves the assertions.

Thus \(1-c+m/r\le K(r)\), by maximizing \(1-c+(3/r)\sqrt c\) in the second case. Integrating (2) gives
\[
 D(c)/D(1)\le (ce^{1-c})^{\delta/K(r)}.
\]
Finally \((ae^b)^4+(be^a)^4\le1\) for \(a+b=1, a,b\ge0\). For \(a\ge b>0\) the derivative in \(a\) of the sum is nonnegative since \((a/b)^2\ge e^{4(a-b)}\), by \(\log(a/b)\ge2(a-b)\). At the endpoint the sum is one. Under (1), \(D(a)^p+D(b)^p\le D(1)^p\), with \(D(0)=0\), so both nodal bounds together prove the sharp comparison. Only the radial lower bound for the reciprocal quotient on the ball is used, with no assumption on signs of optimizers.

---

## 5. Proof of T5: Symmetry Breaking Persists Just Beyond $p = 3$ Near $q = 1$

**Theorem.** Given $0<\sigma<3$, there exists $\eta>0$ such that the proposed inequality fails for **every** pair
$$
 0<q-1<\eta,\qquad |p-3|<\eta,\qquad r(p-3)\le 3-\sigma,\quad r=q/(q-1).
$$
The counterexamples can be taken to be analytic strictly convex domains arbitrarily close to the unit ball with its volume. This includes $p=3$ and a neighborhood just above $p=3$ near $q=1$. These pairs satisfy $3/p+2-3/q=(3-r(p-3)/p)/r>0$. Failure for $p<3$ near $(3,1)$ was previously established and formalized in Lean 4 by Uyar (19 December 2026, `doi:10.5281/zenodo.25418350`) on an explicit oblate ellipsoid for $3-10^{-300}\le p<3$, $1\le q<1+\delta_p$. Theorem T5 proves that symmetry breaking persists just beyond $p=3$ near $(3,1)$.

We give the self-contained proof below, combining a regularized opposite-pole dipole test with harmonic dual correction (a mechanism introduced by Uyar, 19 December 2026, `doi:10.5281/zenodo.25418350`, for $p < 3$ near $q = 1$), boundary trace bootstrap, Calderón–Zygmund boundary-layer Hessian control, shape stationarity, rotation invariance of the boundary sign, and a sharp asymptotic high-moment bound that remains finite at and above $p=3$. Throughout this section, $N_y(x) = 1/(4\pi|x-y|)$ is the Newtonian potential in $\mathbb{R}^3$, and $P_x(n) = (1-|x|^2)/(4\pi|n-x|^3)$ is the Poisson kernel of the unit ball $B=B_1(0)$.

Suppose otherwise and take a sequence $r\to\infty$, $p\to3$, $\beta_r=r(p-3)\to\beta\in[-\infty,3-\sigma]$ along which the ball does not admit such improvements. All arguments at fixed exponents are for sufficiently late terms, with constants allowed to depend on those exponents. Write $C=1/\Gamma_{p,q}(B)$ with ordinary volume on the unit ball $B$.

### Extremal and harmonic correction

A real minimizing $u\in W^{2,q}_0(B)$ exists. Real and complex constants agree by phase rotation: apply the real inequality to $\Re(e^{i\theta}u)$, take the $L^p$ norm over uniform $\theta\in[0,2\pi)$, and apply Minkowski's integral inequality (valid since $p\ge q$, so $p/q\ge 1$) to move that $L^p_\theta$ norm inside the $L^q_x$ norm of $\Delta u$; the common positive angular factor $c_p = (\frac{1}{2\pi}\int_0^{2\pi}|\cos\theta|^p\,d\theta)^{1/p}$ cancels from both sides. Here are the compactness details. The potential $N_0*f$ for $f=-\Delta u$ gives $u$ on zero extensions by approximation from interior tests. On $B$ this map is compact from $L^q(B)$ to $L^m(B)$ for each finite $m\ge q$ with $1/m>1/q-2/3$, by Young's inequality after approximating the kernel on distances $\le2$ by smooth kernels in $L^a$, $1/a=1+1/m-1/q>1/3$ (smooth kernels give uniformly precompact outputs). Young's inequality here follows by writing the integrand in absolute value as $(|N|^a|f|^q)^{1/m}|N|^{1-a/m}|f|^{1-q/m}$ and using Hölder followed by integration. The first derivative is bounded in $L^q$ using the locally integrable gradient kernel. The whole-space Hessian bound
$$
 \|D^2(N_0*f)\|_q\le c_q\|f\|_q \tag{7}
$$
is justified below. Thus a minimizing sequence normalized in $L^p$ is bounded in $W^{2,q}_0$, giving existence by weak compactness and the compactness just proved, and $0<C<\infty$.

Write
$$
 \int |u|^p=1,\quad E=\int|f|^q=C^{-q},\quad F=|f|^{q-2}f/E,\quad g=|u|^{p-2}u.
$$
Testing the first variation with interior functions gives $-\Delta F=g$. Let $w$ solve the zero-Dirichlet problem $-\Delta w=g$, using the kernel
$$
 G(x,y)=\frac1{4\pi}\left[|x-y|^{-1}-(|x-y|^2+(1-|x|^2)(1-|y|^2))^{-1/2}\right].
$$
This is nonnegative and bounded by $N_y$, with harmonic second term by reflection to $y/|y|^2$ (constant for $y=0$) and zero boundary value. We have
$$
 |w(x)|\le c d(x)^\alpha,\qquad d(x)=1-|x|,\quad \alpha>0,\qquad w\in H^1_0(B).
 \tag{8}
$$
Indeed the available $m<3r/(r-3)$ above can be taken $>\max(p,3(p-1)/2)$ since $\beta_r\le3$. So $g\in L^{b'}$ for some $3/2<b<3$, choosing $b'$ just above $3/2$. For $|x-y|>d(x)$ the formula and $1-|y|\le d(x)+|x-y|$ give $G(x,y)\le c d(x)/|x-y|^2$. On smaller distances use $N_y$. Integration of these bounds to power $b$ in $y$ gives $\alpha=3/b-1$. Approximation of $g$ in $L^{b'}$ by smooth interior functions gives (8) including the energy assertion, by testing the equations for differences with their solutions and using the uniform sup bound.

The function $h=w-F\in L^r$ is harmonic by the distributional equation. It has a smooth representative since local mollifications are harmonic and therefore reproduced by convolution against any fixed smooth radial probability kernel on sufficiently small balls, an identity passing to the limit. We have
$$
 \|F\|_r=C,\quad f=E^{r-1}P(F),\quad P(t)=|t|^{r-2}t,\qquad
 \int_B P(F)H=0 \quad\text{for every harmonic } H\in L^r(B). \tag{9}
$$
This follows by approximation of $u$ by interior tests. In particular $C\le\|w\|_r$ by pairing with $P(F)$.

### Trace of the source

Put $L_s=\{0<d<s\}$ in $B$, $J(s)=\int_{L_s}(1+|h|^r)$ and $h_s(x)=h((1-s)x)$. By change of variables $\int_B(|h|^r-|h_s|^r)\ge J(s)-O(s)$. By convexity it is at most $r\int_B P(h)(h-h_s)$. Add the vanishing integral with $rP(F)$ by (9). The mean value bound and (8) give
$$
 J(s)\le c s+c\int_B d^\alpha (1+|h|)^{r-2}|h-h_s|.
$$
If $J(t)=O(t^\lambda)$ for $0\le\lambda\le1$ (initially zero exponent), then on $L_{2s}$ both $h$ and $h_s$ have $r$th integrals $O(s^\lambda)$ by change of variables. Hölder bounds the contribution there by $O(s^\gamma)$ with $\gamma=\alpha+1/r+(1-1/r)\lambda$. On $t\le d<2t$, $2s\le t\le1/8$, $\|h-h_s\|_r\le c(s/t)t^{\lambda/r}$ by integrating the radial derivative on the shrink. Indeed on slightly enlarged shells the derivative is convolution with the derivative of a smooth radial probability bump of radius $t/4$, of derivative $L^1$ norm $O(1/t)$, using the mean value property. Thus each such contribution is $O(s t^{\gamma-1})$. The remaining interior contributes $O(s)$. Summing dyadically improves the exponent to $\min(1,\lambda+\alpha/2)$, since $\gamma\ge\lambda+\alpha$ with any borderline logarithm absorbed. Iteration proves $J(s)=O(s)$.

Spherical $r$th means of $h$ increase by subharmonicity, hence are bounded near radius one by the last estimate. Thus $h$ is the Poisson extension of a trace $h_0\in L^r(S^2)$ and $h((1-s)\cdot)\to h_0$ strongly there. Indeed, take a weak limit of spherical restrictions, use the Poisson formula on interior balls to identify $h$, and then the Poisson approximate identity (contraction by Jensen and convergence for continuous data). The formula on interior balls follows from Green's identity with $G$ above, whose negative outward normal derivative on $S^2$ is the Poisson kernel $P_x(n)=(1-|x|^2)/(4\pi|n-x|^3)$. By (8) and continuity of the power map $L^r\to L^q$ from Hölder and the mean value inequality, the strong radial $L^q$ trace of $f$ is
$$
 b_0=-E^{r-1}P(h_0). \tag{10}
$$

### Hessian control

For completeness, each component $T=\partial_{ij}N_0*$ in (7) has $L^2$ norm at most one by Plancherel with multiplier $-\xi_i\xi_j/|\xi|^2$ (also obtained by taking the Fourier transform of $e^{-t|x|}N_0(x)$ by angular integration, giving $(t^2+|\xi|^2)^{-1}$ before differentiation, and sending $t\downarrow0$). Off zero the kernel has gradient bounded by $c|x|^{-4}$. For bounded compactly supported input $J$ and level $a>0$, take maximal dyadic cubes with mean $|J|>a$. The means are at most $8a$ and total volume at most $\|J\|_1/a$. Replacing $J$ there by its averages gives a function bounded by $8a$ a.e. by differentiation, with no larger $L^1$ norm. The $L^2$ bound controls the volume where its image exceeds $a$ in absolute value by $8\|J\|_1/a$. The removed pieces have zero mean per cube. Outside the concentric tenfold enlargement the $L^1$ norm of each image is bounded by a constant times that piece's $L^1$ norm, by subtracting the kernel at the cube center $z$ and integrating $c\operatorname{diam}(Q)|x-z|^{-4}$. Sum by $L^2$ convergence and Fatou, adding the enlarged volumes, to get a weak $(1,1)$ bound. Apply it to $J\mathbf1_{|J|>a}$ and the $L^2$ bound to the rest. Then
$$
 |\{|TJ|>2a\}|\le c(a^{-1}\int_{|J|>a}|J|+a^{-2}\int_{|J|\le a}|J|^2).
$$
Integration against $a^{q-1}da$ yields (7) since $1<q<2$, and density extends it.

For a clamped zero extension $U$ and $J=-\Delta U$, (7) implies
$$
 \limsup_{s\downarrow0}s^{-1/q}\|D^2U\|_{L^q(L_s)}
 \le c_q\limsup_{s\downarrow0}s^{-1/q}\|J\|_{L^q(L_s)}.
$$
Indeed compare $D^2U(x)$ to $D^2U(x+3sn)=0$, $n=x/|x|$, using the uniformly bounded inverse Jacobian. For the contribution of $J\mathbf1_{L_{8s}}$ use (7) at both points. For the rest the kernel difference is bounded by $cs/|x-y|^4$ since $|x-y|\ge7s$. On dyadic shells $2^ks\le|x-y|<2^{k+1}s$ only $y\in L_{(2^{k+1}+1)s}$ contribute. Young gives an $L^q(L_s)$ bound of $c2^{-k}\|J\|_{L^q(L_{(2^{k+1}+1)s})}$. Divide by $s^{1/q}$ and sum, using summability of $2^{-k(1-1/q)}$ and uniform boundedness of the normalized source norms if their limsup is finite.

Subtract from $u$ a smooth clamped function $-d^2 b(n)/2$ near the sphere cut off near zero, with $b$ smooth. Its source trace is $b$ and Hessian trace $-b n\otimes n$. By approximating $b_0$ in $L^q$ by $b$ and using (10) the preceding bound gives
$$
 \int_{L_s}|D^2u+b_0(n)n\otimes n|^q=o(s),\qquad
 \int_{L_s}|\nabla u-d b_0(n)n|^q=o(s^{1+q}).
 \tag{11}
$$
The second estimate and $\int_{L_s}|u|^q=O(s^{1+2q})$ follow by radial integration from zero exterior values and Hölder, justified along almost all rays by Sobolev slicing or smooth approximation. Moreover $\int_{L_s}|u|^p=o(s)$. Indeed multiply the zero extension by a smooth cutoff to the layer of width $2s$, one on $L_s$, with first two derivative bounds $c/s,c/s^2$. Its Laplacian has $L^q$ norm $O(s^{1/q})$ by (10)–(11). The potential bound to $L^p$ gives $O(s^{p/q})$ for the integral, sufficient since $p>q$.

### Stationarity and sign of the trace

For a smooth compactly supported vector field $X$, transport $u$ by composition with the inverse of $I+tX$. This is admissible on the image domain by smooth approximation. Use fields whose boundary values are $Y(n)=\varphi(n)n$ with $\varphi$ a spherical polynomial. The deformed ball then has radial graph $1+t\varphi(n)$, which is analytic and strictly convex for sufficiently small $|t|$ because the degree-two homogeneous defining function $|x|^2/(1+t\varphi(x/|x|))^2$ extends $C^1$ across the origin and has positive definite Hessian uniformly away from the origin by homogeneity and $C^2$ closeness on $S^2$ to $|x|^2$. Under our assumption the derivative at zero of the transported quotient to power $q$ agrees with that of the same-volume ball optimum, since equality holds at zero and both directions are available. The derivative of the transported negative Laplacian pulled back to $B$ is $2D^2u:DX+\nabla u\cdot\Delta X$, by the chain rule with smooth coefficients and convergence in $L^q$. Change of variables and dilation therefore give
$$
 \int_B |f|^q\operatorname{div}X
 +q\int_B |f|^{q-2}f(2D^2u:DX+\nabla u\cdot\Delta X)
 -\frac{qE}p\int_B |u|^p\operatorname{div}X
 = \frac{3-2q-3q/p}{3|B|}E\int_{S^2}\varphi.
$$
Use $X=Y(n)\zeta(d/s)$ extended across the sphere, $\zeta$ smooth supported in $(-1,1)$ with $\zeta(0)=1$. Then $DX=-Y\otimes n\,\zeta'/s+O(1)$ and $\Delta X=Y\zeta''/s^2+O(1/s)$. By (10)–(11) and Hölder in $dx/s$, the left side tends to
$$
 \int_{S^2}\varphi |b_0|^q\int_0^1 [-\zeta'(z)+q(2\zeta'(z)+z\zeta''(z))]dz
 =(1-q)\int_{S^2}\varphi |b_0|^q.
$$
Spherical polynomials are uniformly dense in the continuous functions, so
$$
 |b_0|^q=\frac{2q+3q/p-3}{3|B|(q-1)}E,\qquad
 |h_0|=H_*,\qquad H_*^r=\frac{3-\beta_r/p}{3|B|} C^r. \tag{12}
$$
In particular $H_*/C\to1$ along the sequence even if $\beta=-\infty$, since $\beta_r=o(r)$. Also $h$ and $F$ are now bounded by the Poisson formula and (8).

We prove that $h_0$ has just one sign. Denote composition with a rotation of angle $\theta$ by the subscript $R$. Subtract (9) for the rotated and original functions, testing with $h_R-h$, to get
$$
 \int (P(F_R)-P(F))(F_R-F)=\int(P(F_R)-P(F))(w_R-w).
$$
With $W=(|F_R|+|F|)^{r-2}$ the integrand on the left is at least $c_r W|F_R-F|^2$, while $|P(F_R)-P(F)|\le c'_r W|F_R-F|$. This follows by integration along the segment, using the first quarter from the larger absolute endpoint for the lower bound. For $V(a)=|a|^{r/2-1}a$, $|V(a)-V(b)|^2\le c_r(|a|+|b|)^{r-2}|a-b|^2$. Thus by Cauchy–Schwarz, boundedness and $w\in H^1$, the angular difference quotients of $V(F)$ are bounded in $L^2$ about each fixed coordinate axis.

These quotients converge strongly there. A weak subsequential limit gives the distributional angular derivative by testing, and the difference equals the integral of that derivative rotated through the intervening angles, first by testing and then as an $L^2$ identity. Strong continuity of rotations gives the convergence. Hence $|F_R-F|^r/\theta^2$ is uniformly integrable as $\theta\to0$, since $|a-b|^r\le c_r|V(a)-V(b)|^2$ by convexity of powers. The analogous assertion holds for $|w_R-w|^r/\theta^2$ using boundedness and strong convergence of its angular difference quotients in $L^2$. Therefore $|h_R-h|^r/\theta^2$ is uniformly integrable and tends pointwise to zero inside the ball by smoothness and $r>2$. It follows that
$$
 \|h_R-h\|_r=o(|\theta|^{2/r}).
$$
This holds uniformly over axes by decomposing any small rotation into three coordinate rotations of angles $O(|\theta|)$, using the inverse function theorem at the identity and rotation invariance of norms.

Set $H_s(n)=h((1-s)n)$. By monotonicity of spherical means for the harmonic differences,
$$
 \|(H_s)_R-H_s\|_{L^r(S^2)}\le c s^{-1/r}|\theta|^{2/r}\omega(|\theta|),
$$
where $\omega$ is bounded and tends to zero at zero. Also $H_{2s}$ is the Poisson average of $H_s$ at radius $(1-2s)/(1-s)$. To estimate the differences in this average, uniform probability on a spherical cap of angular radius $z\le1$ about $n$ is dominated by twice the distribution of $Rn$ for rotation of angle $z$ about a uniformly random axis. Indeed $n\cdot Rn=\cos z+(1-\cos z)U^2$ for $U$ uniform on $[-1,1]$ by the rotation formula, with axial symmetry and density of $U^2$ at least $1/2$. Thus Minkowski bounds the $L^r$ norm in $n$ of the cap average of $|H_s(m)-H_s(n)|$ by twice the preceding estimate with $\theta=z$. On the cap of radius $s$ the Poisson kernel is bounded by a constant times the cap probability density. On rings $z/2<\operatorname{dist}(n,m)\le z$, $z=2^js\le1$, $j\ge1$, it is bounded by $cs/z$ times the radius-$z$ cap density, directly from the kernel formula. Remaining angles have total mass $O(s)$. Therefore
$$
 \|H_s-H_{2s}\|_r\le c s^{1/r}\sum_{j\ge0:2^js\le1}2^{-j(1-2/r)}\omega(2^js)+O(s)=o(s^{1/r}).
$$
Telescoping toward the strong trace gives $\|H_s-h_0\|_r=o(s^{1/r})$. Taking $s=|\theta|$ gives $\|(h_0)_R-h_0\|_r^r=o(|\theta|)$. As $h_0$ takes only the values $\pm H_*$, the corresponding $L^1$ increment is $(2H_*)^{1-r}$ times this $r$th power. Subdivision of any rotation into equal small steps now shows invariance under every rotation. Thus its harmonic extension $h$ is radial and smooth at zero, hence constant. Change sign if necessary to make $h=H_*$.

### Asymptotic moment bounds

Set $t=3/2$. For finite $\beta$ define
$$
 S_r=[(4\pi)^{1-p}r]^{1/p},\qquad
 K_\beta(j)=\max_{a\ge0} e^{-3a/j}\left(\int_0^a e^{\beta z}dz\right)^{1/3},\quad j=1,t .
$$
We prove
$$
 \liminf C/S_r\ge 2^{-2/3}K_\beta(1),\qquad
 \limsup \|w\|_{tr}/S_r\le K_\beta(t). \tag{13}
$$

For the lower bound define $P_d=N_{de/2}-N_{-de/2}$ for a fixed unit vector $e$, take a $C^2$ radial cutoff $\chi$ equal to $0$ on $|x|\le 1/2$, $1$ on $|x|\ge 3/4$, and $10z^3-15z^4+6z^5$ ($z=4|x|-2$) in between (satisfying $|\nabla\chi|\le 10^3$, $|\Delta\chi|\le 10^5$), and set $V_d(x)=P_d(x)-\frac{d x\cdot e}{4\pi}-\chi(x)\bigl(P_d(x)-\frac{d x\cdot e}{4\pi|x|^3}\bigr)$ on $B$ (extended by zero outside), with $d=1/r$, convolved with a fixed smooth radial probability density rescaled to radius $\rho=e^{-ar}$ for fixed $a>0$. Indeed $V_d$ equals $d\frac{x\cdot e}{4\pi}(|x|^{-3}-1)$ near $\partial B$ (zero trace, outward normal derivative magnitude $\frac{3d}{4\pi}|n\cdot e|$ with surface integral $\frac{3}{2}d$), and on the transition annulus $1/2\le |x|\le 3/4$ the Taylor remainder $P_d-\frac{d x\cdot e}{4\pi|x|^3}$ and its gradient are bounded in norm by $10^{10}d^3$ (as every spatial derivative of $|x|^{-1}$ of order $k\le 4$ is bounded by $10^5|x|^{-1-k}$, with pole distances $>0.49$); hence $\|\Delta V_d\|_{\mathrm{TV}}\le 2+\frac{3}{2}d+10^{20}d^3$ (see `verification/verify_checks.py`). Only this measure bound is used here, since $V_d$ itself is outside $L^p$ for $p\ge 3$. The result is an interior test on the radius $1+2\rho$ ball. Its Laplacian norm in $L^q$ is at most $(2+O(d))\rho^{-3/r}(1+o(1))$ by Minkowski since the fixed density's $L^q$ norm tends to one. On both annuli of radii $\rho<s<d^2$ centered at the two poles the value agrees with $V_d$ by harmonicity, and has magnitude at least $(1-O(d))/(4\pi s)$ since the opposite pole costs $O(1/d)$. The p-th integral is therefore at least
$$
 2(1-O(d))(4\pi)^{1-p}\int_\rho^{d^2}s^{2-p}ds
 =2(1-O(d))S_r^p \int_{-2\log d/r}^a e^{\beta_r z}dz.
$$
Volume rescaling changes the quotient by a factor tending to one. Optimizing over $a$ gives the first bound.

For the upper bound use only $\|g\|_{p'}=1$ and $|w|\le N_0*|g|$ with zero extension of $g$. For $0<\rho\le1$, the decreasing rearrangement of $|w|$ at volume $m=\rho^3$ satisfies
$$
 w^*(m)\le \left[(4\pi)^{1-p}\int_\rho^2 s^{2-p}ds\right]^{1/p}+\tfrac12 \rho^{2-3/p'}.
$$
Indeed the first term bounds the contribution from distances $\ge\rho$ by Hölder. The nearer kernel has $L^1$ norm $\rho^2/2$, giving the second term by Minkowski and Chebyshev. Put $\rho=e^{-ar}$. After dividing by $S_r$, the bound is
$$
 B_r(a)=\left[\int_{-\log 2/r}^a e^{\beta_r z}dz\right]^{1/p}
 +\frac{e^{\beta_r a/p}}{2S_r}.
$$
It converges on compact intervals uniformly to $(\int_0^a e^{\beta z}dz)^{1/3}$. For $a\ge0$ it is bounded by $c(1+a)e^{1.2a}$ since $\beta_r\le3$ and $p\to3$. Integration in $m$ gives
$$
 \|w\|_{tr}/S_r \le
 \left[(|B|-1)B_r(0)^{tr}+3r\int_0^\infty (e^{-3a/t}B_r(a))^{tr}da\right]^{1/(tr)}.
$$
On bounded intervals the limsup is controlled by the maximum of the limit after multiplication by $e^{-3a/t}$. The tail from $M$ upwards is bounded after taking roots by $O(e^{-0.4M})$ by the exponential estimate. This proves (13).

For finite $\beta$, the upper coefficient for arbitrary $g$ of unit $L^{p'}$ norm is sharp. Take $\rho=e^{-ar}$ for fixed $a>0$, $Z=N_0\mathbf1_{\rho<|x|<1/2}$, $g=(Z/\|Z\|_p)^{p-1}$. On $|x|<\rho/r$, $w(x)\ge (1-1/r)\|Z\|_p-O(1)$ since the reflected kernel is bounded and $\|g\|_1=O(1)$. Dividing by $S_r$ and taking the $L^{tr}$ norm on this small ball recovers the expression defining $K_\beta(t)$ at $a$.

When $\beta=-\infty$ put instead $S_r=[(4\pi)^{1-p}/(3-p)]^{1/p}$. We have (13) with both $K$ values replaced by one. For the upper bound use $\|w\|_\infty\le 2^{(3-p)/p}S_r$ by Hölder. For the lower take $d=3-p$ and $\rho=\exp(-\sqrt{r/d})$ in the same dipole test. Then $rd\to\infty$, $\rho^{-3/r}\to1$, $\rho^d\to0$, $(d^2)^d\to1$, so the annular integral again gives the claimed bound.

### Contradiction

By (9), $F=w-H_*$ and $\int P(F)=0$, hence
$$
 J=\int |F|^{r-1}=2\int(w-H_*)_+^{r-1}.
$$
By (12), (13) and $C\le\|w\|_r$, we have $C\asymp S_r$ and $\|F\|_{tr}=O(S_r)$. Hölder between exponents $r-1$ and $tr$ gives
$$
 J\ge C^{r-1}(C/\|F\|_{tr})^{t/(t-1)}.
$$
On the other hand $(x-H_*)_+^{r-1}\le H_*^{r-1-tr} x^{tr} A_r$ for $x\ge0$, where
$$
 A_r=\max_{z\ge1}(z-1)^{r-1}/z^{tr}
 =\frac{(r-1)^{r-1}(tr-r+1)^{tr-r+1}}{(tr)^{tr}}.
$$
Combine these estimates for $J$, take $r$th roots and use $H_*/C\to1$. It follows that
$$
 1\le \frac{(t-1)^{t-1}}{t^t}
 \left(2^{2/3}\frac{K_\beta(t)}{K_\beta(1)}\right)^t,
 \quad\text{or equivalently}\quad
 \frac{K_\beta(t)^3}{K_\beta(1)^3}\ge \frac{27}{16}. \tag{14}
$$
This already fails for $\beta=-\infty$. For finite $\beta$, maximizing in $a$ gives
$$
 K_\beta(j)^3=\frac j9 \exp(\psi(\beta j/9)),\qquad
 \psi(z)=(1/z-1)\log(1-z),\quad \psi(0)=-1.
$$
Indeed $e^{-\beta a}=1-\beta j/9$ at the maximum for $\beta\ne0$. The ratio on the left of (14) is strictly increasing in $\beta\le3$ because $z\psi'(z)=-1-\log(1-z)/z$ is strictly increasing for $z<1$ by the integral $-\log(1-z)/z=\int_0^1 (1-zu)^{-1}du$, giving a positive derivative for the log ratio at nonzero $\beta$ and continuity at zero. At $\beta=3$ the ratio is exactly $27/16$. Since $\beta\le3-\sigma$, this contradicts (14).

Thus for all the asserted pairs sufficiently near the corner, stationarity cannot hold for all spherical polynomial deformations of a ball minimizer. A nonzero first variation with the favorable sign supplies improvements for all sufficiently small deformation amplitudes, and rescaling gives equal volume.

**Limit of this test.** At $\beta=3$ itself, the two sides of (14) match. This test alone does not determine that curve or larger limiting slopes.

### Explicit range at and above three

For $r\ge10^{60}$ and $0\le\beta_r\le1/10$ one can make the contradiction numerical. Here (7)–(12) apply unchanged if no arbitrarily small improving deformations exist. We have $3\le p\le 3+1/(10r)<3.001$ and $S_r>10^{18}$. In the lower test for (13) use $a=1/9$, $d=1/r$, $\rho=e^{-r/9}$. Use the cutoff measure bound $\|\Delta V_d\|_{\mathrm{TV}}\le 2+1.5d+10^{20}d^3$ above and a smooth radial probability mollifier supported on $B_\rho$ with supremum at most $10^{20}\rho^{-3}$ (obtained by smoothing the uniform density on radius $0.9\rho$ by a radial probability on radius $0.05\rho$, which bounds the density by $(4\pi\cdot 0.9^3/3)^{-1}\rho^{-3}<\rho^{-3}<10^{20}\rho^{-3}$). On the two annuli the factor relative to a pole is at least $1-3d$ by $s\le d^2$. Thus the p-th integral divided by $S_r^p$ is at least $2(1-3d)^p(1/9-2\log r/r)>.222$. The source norm is at most
$$
 (2+1.5d+10^{20}d^3)(10^{20}\rho^{-3})^{1/r}<2.794.
$$
The rescaling factor $(1+2\rho)^{-3/r+\beta_r/(pr)}\ge (1+2\rho)^{-3/r}>2^{-3/r}\ge 1-3/r$ exceeds $.999$, giving $C>.216 S_r$.

For $t=3/2$, the moment estimate uses
$$
 e^{-3a/t}B_r(a)\le e^{-.01a} e^{-1.95a}((a+1/r)^{1/p}+10^{-18})\le .4 e^{-.01a},
$$
since $e^{1.95/r}(1/(1.95 p e))^{1/p}<.399$ with $e$ here Euler's number. Thus $\|w\|_{tr}/S_r\le .4(|B|+200)^{1/(tr)}<.401$. By (12), $.999<H_*/C<1$, so $\|F\|_{tr}\le\|w\|_{tr}+H_*|B|^{1/(tr)}<2C+2C=4C$. The bounds on $J$ then force
$$
 1/64\le 4\left[.385(\tfrac{.401}{.216})^{3/2}(.999)^{-1/2-1/r}\right]^r
 <4(.98)^r,
$$
impossible. Here $A_r\le2[(t-1)^{t-1}/t^t]^r$ by $(1+2/r)^{r/2+1}/2<2$. This gives explicit exponent pairs but no fixed deformation direction.

Exact rational checks of the numerical inequalities in this explicit range ($r\ge 10^{60}$, $0\le \beta_r\le 1/10$)—including the cutoff and mollifier bounds, $S_r>10^{18}$, rescaling factor $>.999$, $C>.216 S_r$, tail bound $\|w\|_{tr}<.401 S_r$, $.999<H_*/C<1$, $\|F\|_{tr}<4C$, the $A_r$ bound, the final contradiction $1/64<4(.98)^r$, and the exact identity $K_3(3/2)^3/K_3(1)^3=27/16$—are implemented in `verification/verify_checks.py` (claim `C2`).


---

## Appendix A. Independent Second Proof of Theorem T1 (and Certificate C1)

The following proof independently establishes `T1` ($q = 2$, all $2 \le p < \infty$, real displacements; complex case follows from the real result on real and imaginary parts via the triangle inequality in $L^{p/2}$) using the differential identity of Section 4.4 and the exhaustive 5,792-box directed-rounding `Decimal` certificate in `verification/verify_q2_boxes.py` (claim `C1`).

Throughout this argument \(p<\infty\); the infinity case is immediate from the nodal bounds by comparing each to its full radial extension. Use Section 4.3 and the exact identity (2) of Section 4.4. We sharpen it by controlling the distribution of the optimizing load. A separate quadratic estimate retains part of the competition for energy between the lobes.

### The diagonal terms

Put \(z=1/p,\ \nu=1/3+2z=2\delta\), and let \(C=D(1)\) for these exponents. The improved bound is
\[
 D(c)^2/C^2 \le L(c)^\nu,\qquad
 L(c)=c\left(\frac{1-kc}{1-k}\right)^{(1-k)/k},\qquad
 k=\frac14+\frac{9z^2}{(2+2z)(2+3z)}. \tag{3}
\]
In fact for \(r=2\) in Section 4.4 the minimizing center is the mean. In its notation with the optimizing load \(g\),
\[
 m=\frac32 c\left(1-\frac{\int_0^1 t^{2/3}g(ct)dt}{\int_0^1g(ct)dt}\right).
\]
This is Fubini's theorem. We claim the ratio of integrals is at least
\[
 \frac{\int_0^1 t^{2/3}(1-t^{1/3})^{2p-2}dt}{\int_0^1(1-t^{1/3})^{2p-2}dt}
 =\frac{12}{(2p+2)(2p+3)}.                                      \tag{4}
\]

To prove this, the optimizing \(U(cs)\) of Section 4.4, up to a positive factor independent of \(s\), is
\[
 \int_0^1 K_c(s,t)g(ct)dt,\qquad
 K_c(s,t)=\int_s^1\int_t^1
 [\min(x,y)-cxy]x^{-4/3}y^{-4/3}dy\,dx .
\]
Indeed for \(q=2\), \(F'=(T-\int T)/D(c)\). Integrating this in the expression for \(U\) gives the kernel after rescaling, since the centered indicators of \((0,cx)\) and \((0,cy)\) have inner product \(c[\min(x,y)-cxy]\). Fubini holds first at positive lower limits, and the kernel is bounded even at zero by direct integration.

Write \(S(s)=3(1-s^{2/3})/2\). Then \(K_c=K_1+(1-c)S\otimes S\), and
\[
 K_1(s,0)=\frac{27}{4}(1-s^{1/3})^2 .
\]
For each \(t\), \(K_1(s,t)/K_1(s,0)\) is nondecreasing in \(s\) on the interior. Here are details to justify monotonicity. In the inner integral the kernel \(\min(x,y)-xy\) equals \((1-x)(1-y)\min(x/(1-x),y/(1-y))\). When \(x\) increases from \(x_1\) to \(x_2\), its ratio of new to old values is nondecreasing in \(y\), by the three intervals split at \(x_1,x_2\). Thus the fraction of the inner integral lying above \(t\) is nondecreasing in \(x\), by nonnegative covariance of two nondecreasing functions under the old normalized weight. The ratio for \(K_1\) follows by taking a weighted tail average in \(x\). Also \(S(s)/K_1(s,0)\) is increasing. Consequently \(U(cs)/(1-s^{1/3})^2\) is nondecreasing. Raising to the power \(p-1\) and using covariance with \(s^{2/3}\) proves (4), whose integral evaluation follows by substituting \(s=x^3\) and integrating by parts.

Hence \(1-c+m/2\le1-kc\). Integrating (2) of Section 4.4 gives (3), since
\[
 \int_c^1\frac{1-t}{t(1-kt)}dt=-\log L(c).
\]

### The cross term

On a pair of fractions \(a,b>0\) with \(a+b=1\), take nonnegative dual loads \(g,h\) on \((0,a),(0,b)\) of respective \(L^{p'}\) norms \(x,y\). Let \(T_a g,T_b h\) denote the functions called \(T\) in Section 4.4 with these lengths, extended by zero on the rest of the unit interval. Dual pairing with the outputs \(U_a,V_b\) gives
\[
 \int U_a g+\int V_b h=\int_0^1 F'(s)[T_a g(s)-T_b h(1-s)]ds .
\]
The squared norm of the bracket after centering is the sum of the two separate variances plus \(2(\int T_a g)(\int T_b h)\), since the supports are disjoint. Separate variances are at most \(D(a)^2x^2,D(b)^2y^2\) respectively, by the dual formula. By Fubini and Hölder
\[
 \int T_a g\le a^{2/3+z} x \|S\|_p.
\]
We have the uniform bound
\[
 \|S\|_p^2/C^2 \le 793/525 =: H .                                  \tag{5}
\]
Indeed use \(v(\rho)=(1-\rho^2)^2(1-\rho^2/3)\) as a radial clamped test in radius \(\rho=s^{1/3}\). Radial integration with \(F'=-\Delta v\) in volume coordinates gives \(C\ge9\|v\|_p/\|\Delta v\|_2\). The ratio \(\|v\|_p/\|S\|_p\) is nondecreasing for \(p\ge2\), since \(v/S\) and \(S\) both decrease. Specifically use the probability measure proportional to \(S^p\), compare its average of \((v/S)^2\) to that under the weight \(S^2\) by covariance, then use monotonicity of probability norms. At \(p=2\),
\[
 \frac{\|\Delta v\|_2^2\|S\|_2^2}{81\|v\|_2^2}=793/525,
\]
by polynomial integration using \(\int_0^1 s^{2j/3}ds=3/(3+2j)\) and \(\Delta\rho^{2j}=2j(2j+1)\rho^{2j-2}\).

Thus Cauchy-Schwarz for the pairing and duality of the positive outputs prove the desired inequality if
\[
 L(a)^\nu x^2 + L(b)^\nu y^2+2H(ab)^{2/3+z}xy
 \le (x^s+y^s)^{2/s},\qquad s=p'=1/(1-z).                         \tag{6}
\]
Indeed the RHS is the squared dual norm, and the estimate gives the normalized comparison with \(C/9\), realized as a lower bound on the reciprocal quotient of the ball. Zero fractions follow directly.

### A two-variable scalar certificate for (6)

By Section 4.4 it suffices to treat \(1/32\le z\le1/2\), since even \(0<z\le1/18\) was already covered. By exchanging sides arrange \(a\ge b\); assigning the larger load norm to \(a\) only increases the LHS since \(L\) is increasing. By homogeneity take \(x=1,\ y=t\in(0,1]\), with zero cases immediate. Set
\[
 A=1-L(a)^\nu,\quad B=1-L(b)^\nu,\quad E=4^{1-z}-2.
\]
Then \((1+t^s)^{2/s}-1-t^2\ge E t^s\), by concavity of \((1+u)^{2/s}-1-u^{2/s}\) between \(u=0,1\). For any \(d\in[0,1]\) apply AM-GM separately to \((1-d)A+Bt^2\) and \(dA+Et^s\) (weights \(z,1-z\) for the latter). It suffices to have
\[
 \sqrt{(1-d)AB}+\frac12(dA/z)^z(E/(1-z))^{1-z}
 > H(ab)^{2/3+z}.                                                  \tag{7}
\]
We verify this with an explicit small-end estimate and a finite interval check `verification/verify_q2_boxes.py`.

For \(0<b\le2^{-40}\), use \(-\log L(a)\ge b^2/2\) by the integral representation and \(\nu\ge1/3\), so \(A\ge b^2/12\), and \(L(b)\le eb\) by the formula or the integral, so \(B\ge1/2\). If \(z\ge9/20\) take \(d=0\), giving LHS at least \(b/\sqrt{24}\), sufficient since \(2/3+z\ge1+7/60\). Otherwise take \(d=1\). Here \(E\ge2^{11/10}-2>1/10\), so LHS is at least \(b^{2z}/(20\sqrt{12})\), sufficient since \(2/3-z>13/60\).

On the remaining closed rectangle the checker proves (7) on 5792 boxes. To specify the proof algorithm, divide \(b\) initially into dyadic intervals \([2^{-j},2^{1-j}]\) for \(j=2,\ldots,40\). On each rectangle \([z_0,z_1]\times[b_0,b_1]\) take \(d=\min(0.65,1.7(1-z_0-z_1))\). Lower-bound \(A,B\) by using \(z_0\) for both and respectively \(b_0,b_1\) for \(b\). This is valid because \(k,\nu\) increase with \(z\), and \(L\) decreases with \(k\) by the integral formula. Use \(E(z_1)\) for the lower surplus. With those constants the weighted geometric mean in (7) has concave logarithm as a function of \(z\), so take the lesser endpoint value (or zero for zero surplus). Upper-bound the RHS at \(b_1,z_0\). If the comparison fails, bisect in \(z\) if \(3(z_1-z_0)>(b_1-b_0)/b_1\), otherwise in \(b\). The checker uses exact dyadic endpoints and directed enclosures via Decimal, stepping out by one representable value after rounded operations including correctly rounded exp, ln and sqrt. All endpoint bisections are guarded to stay exact. No sampling or optimizer output is used as a proof.

---

## Appendix B. Alternative Real Proof of T2 (Cited Prior Work) and Exact Checks C2

The following proof gives a self-contained alternative derivation of the real case of the corrected bound in `T2` ($(p, q) = (1, 2)$; prior work: H. Mortazavi, `arXiv:2612.50271v1`, 31 December 2026, Thm. 1 at $\tau = 0, n = 3$; no novelty claim) via an implicit first-order transform, Pólya–Szegő rearrangement, and a Hardy-type identity. Supporting exact rational `Fraction` checks of constants in `T1`–`T3` (including exact truncated $O(\epsilon^2)$ binomial-series computation of the `T1` coefficients $26/9$ and $-65/36$), exact bivariate polynomial verification over $\mathbb{Q}[t, z]$ of both transform identities below (with a negative control rejecting the cubic mutation $(t-1/10)(t-7/10)(t-6/5)$), nonunit-radius $R^4$ scaling regressions for `T2` (including $R = 1/2, 1, 2, 10$), and the explicit numerical margins in `T5` are provided in `verification/verify_checks.py` (claim `C2`).

**Statement (prior work, real case).** For every nonempty bounded open set in three dimensions the sharp comparison holds at $(p,q)=(1,2)$ for real displacements. For the unit-ball volume $|\Omega|=V=4\pi/3$ ($R=1$), the sharp bound is
$$
 \left(\int_\Omega |u|\right)^2\le \frac{V}{525}\int_\Omega(\Delta u)^2.
$$
By dilation to arbitrary radius $R$ ($|\Omega| = V R^3$), the sharp bound for any nonempty bounded open $\Omega \subset \mathbb{R}^3$ is
$$
 \left(\int_\Omega |u|\right)^2\le \frac{V R^7}{525}\int_\Omega(\Delta u)^2 = \frac{|\Omega| R^4}{525}\int_\Omega(\Delta u)^2 = \frac{4\pi R^7}{1575}\int_\Omega(\Delta u)^2.
$$
The proof uses an implicit first-order transform that handles the nonzero gradient of a sign-changing displacement at zero. All integrals below use ordinary Euclidean volume. No assumption on a minimizer is needed.

### Pointwise estimate

Take real $u\in C_c^\infty(\Omega)$, extended by zero. Use $v=|u|,\ g=|\nabla u|$ and define $t\ge 0$ by
$$
 v=\frac{t(2+3t)}{40}-\frac{g^2}{5t}
$$
at $(v,g)\ne(0,0)$, setting $t=0$ otherwise. The right side increases strictly from a nonpositive limit to infinity. This defines a Lipschitz function of $(v,g)$ on the closed quadrant. Indeed for $t>0$ put $z=4g^2/t^2$ and $d=1+3t+z$. The partial derivatives of $t$ in $v,g$ are $20/d,\ 4\sqrt z/d$, both bounded. Continuity at the origin follows from the defining equation. Thus $t$ is Lipschitz with compact support in $\Omega$.

On $\{v>0\}$ the following holds a.e., with $m(t)=(2+3t)/8$:
$$
 |D^2 u|^2-30v+t\Delta v+\nabla t\cdot\nabla v
 \ \ge\ m(t)|\nabla t|^2-\tfrac32t-3t^2. \tag{1}
$$
At $g>0$, use the frame starting in the direction of $\nabla v$. Write the Hessian of $v$ in blocks $h,\ell^T,\ell,B$ with $h$ scalar. Then
$$
 \nabla t=\frac{2\sqrt z}{d}(5t+2h,\,2\ell),
 \qquad \nabla t\cdot\nabla v=\frac{tz}{d}(5t+2h).
$$
These identities hold also at $g=0$ using any frame, by differentiation in $g^2$. Use $|B|^2+t\,{\rm tr}(B)\ge-t^2/2$. Putting $L=h+5t/2$, the left side minus the right side of (1) is bounded below by
$$
 (1+A)|\ell|^2+A L^2-2t(2-z/d)L+4t^2+\tfrac32tz,
 \qquad A=1-\frac{(4+6t)z}{d^2}.
$$
This is nonnegative since $d^2 A=(1-z)^2+6t+9t^2>0$ and
$$
 d^2\left[A(4t^2+\tfrac32tz)-t^2(2-z/d)^2\right]
 =\tfrac32tz(1-t-z)^2.
$$

The integral on $\{v>0\}$ of $t\Delta v+\nabla t\cdot\nabla v$ is nonpositive. Multiply this expression by a smooth nondecreasing cutoff in $v$ vanishing below $\epsilon$ and equal to one above $2\epsilon$. Integration by parts gives minus the integral of $t g^2$ times the derivative of the cutoff. Pass to the limit by dominated convergence since $\Delta v$ off zero is bounded. Almost everywhere on the zero set both $g$ and $t$ vanish and hence also $\nabla t=0$ there. Using $\int|D^2u|^2=\int(\Delta u)^2$ by integration by parts yields
$$
 \int_\Omega ((\Delta u)^2-30|u|)
 \ \ge\ \int_\Omega (m(t)|\nabla t|^2-\tfrac32t-3t^2). \tag{2}
$$

### First-order comparison

By Schwarz symmetrization of $Z(t)=\int_0^t\sqrt{m(a)}\,da$ and the Pólya–Szegő inequality, the right side of (2) can only decrease upon replacing $t$ by its radial decreasing rearrangement on $B_1$. Equimeasurability handles the lower-order terms. Here and below these standard first-order rearrangement facts follow from coarea, Cauchy–Schwarz on the regular levels and the Euclidean isoperimetric inequality, with approximation in $H^1_0$.

On $B_1$ take $s=1-|x|^2$. It minimizes that functional among all bounded nonnegative $H^1_0$ functions. Write $U(t)=3t/2+3t^2,\ S=Z(s)$. As a function of $Z(t)^2$ the quantity $U(t)$ is concave. Its slope $U'(t)/(2Z(t)\sqrt{m(t)})$ decreases since $U'(t)/t$ decreases and $Z(t)/t$ and $\sqrt m$ increase. Directly,
$$
 -\Delta S=6\sqrt{m(s)}-\frac{2(1-s)m'(s)}{\sqrt{m(s)}}=\frac{U'(s)}{2\sqrt{m(s)}}.
$$
For any compactly supported test $Y$ on the ball, integration by parts gives
$$
 \int (|\nabla Y|^2-(-\Delta S)Y^2/S)=\int S^2|\nabla(Y/S)|^2\ge0.
$$
The inequality extends to $H^1_0$ by approximation and Fatou, with equality for $S$ by direct integration. Apply this with $Y=Z(t)$ and use concavity, namely
$U(t)-U(s)\le(-\Delta S)(Y^2-S^2)/S$.
This proves the claim.

The value at $s$ is $-3V/7$, by integration using $\int s=2V/5,\ \int s^2=8V/35$ and $|\nabla s|^2=4(1-s)$. Thus $\int (\Delta u)^2-30\int |u|\ge-3V/7$. Optimizing in a scalar multiple of $u$ gives the stated sharp bound. Density extends it to $W^{2,2}_0$. On the ball equality is realized by $s^2/8$, which has both traces zero and $\Delta^2(s^2/8)=15$, $\int s^2/8=V/35$. It is in the prescribed space by shrinking its $H^2$ zero extension and mollifying.

---

## References

- M. S. Ashbaugh and R. D. Benguria (1995), *On Rayleigh's conjecture for the clamped plate and its generalization to three dimensions*, Duke Math. J. 78(1), 1–17.
- M. S. Ashbaugh, D. Bucur, R. S. Laugesen, and R. Leylekian (2025), *Fourth order Saint-Venant inequalities: maximizing compliance and mean deflection among clamped plates*, `arXiv:2501.15026`.
- D. Bucur and R. S. Laugesen (21 October 2026), *Elliptic rearrangement for Poisson equations with mean-zero data*, `arXiv:2610.29783v1`.
- D. Bucur and R. S. Laugesen (21 October 2026), *Rayleigh's conjecture for vibrating plates: simpler planar proof and nonlinear extensions*, `arXiv:2610.29840v1`.
- G. Dai, Y. Sun, and Y. Zhang (2026), *Rayleigh's conjecture for clamped plates in dimensions four and five*, `arXiv:2611.29957` (v1: 23 November 2026; v2: 11 December 2026).
- G. Dai, Y. Sun, and Y. Zhang (2026), *Rayleigh's conjecture for clamped plate in dimensions six and higher*, `arXiv:2612.19965` (v1: 12 December 2026; v2: 26 December 2026).
- N. Katzourakis and E. Parini (2017), *The eigenvalue problem for the infinity bilaplacian*, NoDEA Nonlinear Differential Equations Appl. 24(6), article 68, `doi:10.1007/s00030-017-0492-4`.
- H. Mortazavi (31 December 2026), *Sharp Saint-Venant inequalities for clamped plates under tension and compression*, `arXiv:2612.50271v1`.
- N. S. Nadirashvili (1995), *Rayleigh's conjecture on the principal frequency of the clamped plate*, Arch. Ration. Mech. Anal. 129(1), 1–10.
- E. Parini, B. Ruf, and C. Tarsi (2015), *Higher order functional inequalities related to the clamped 1-biharmonic operator*, Ann. Mat. Pura Appl. (4) 194(6), 1835–1858, `doi:10.1007/s10231-014-0447-x`.
- A. Uyar (19 December 2026), *The ball need not minimize the clamped quotient*, Zenodo, `doi:10.5281/zenodo.25418350` (Lean 4.37.0 formalization: `https://github.com/aliuyar1234/bucur-laugesen-clamped-quotient-lean4`).

## Authorship and Limitations

- **Originality note (as of 1 January 2027):** Targeted literature searches found no published proof of `T1` (for $2 < p < \infty$), `T4`, or `T5` (failure just beyond $p = 3$ near $(3,1)$); priority remains provisional (no MathSciNet/zbMATH search was performed). Neither `T2` nor `T3` is claimed as new: the real static-compliance bound `T2` is a special case ($\tau = 0, n = 3$) of Mortazavi (31 December 2026, `arXiv:2612.50271v1`, Thm. 1; §4.2 also handles complex functions), and the bounded-Laplacian bound `T3` is a routine corollary of Theorem 3 of Bucur–Laugesen (21 October 2026, `arXiv:2610.29783v1`), with an explicit extreme-point derivation given in §4.3. Conjecture 3's refutation for $p < 3$ near $q = 1$ and the opposite-pole dipole test with harmonic-moment correction are credited to Uyar (19 December 2026, `doi:10.5281/zenodo.25418350`). (Mortazavi and Uyar's repository README also cite Z. He, Zenodo `doi:10.5281/zenodo.24797578` / version record `24797579`; both Zenodo records are removed tombstones as of 18 December 2026—HTTP 410, reason `spam`, note `User was blocked`—unread and not relied upon here.)
- **Machine verification:** None of `T1`–`T5` is formalized in Lean or another proof assistant. Claims `C1` and `C2` provide standard-library exact-arithmetic checks of finite/algebraic components only (including exact polynomial verification in $\mathbb{Q}[t, z]$ with a negative control for the Appendix B transform identities).
- **Open regions:** Conjecture 13 of `arXiv:2610.29783v1` (3D clamped $L^2$ paired comparison, not settled by `T1`); $1 < p < 2$ at $q = 2$; $q = 3/2$; $1 < q < 3/2$ outside `T5`; the critical slope $r(p - 3) \ge 3$ near $(3, 1)$; complex extensions of `T3` and `T4`; and an explicit deformation amplitude for `T5`.
