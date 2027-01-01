# Subexponential degree bounds for regional planar quadratic Lyapunov certificates

## Abstract

We study the worst-case minimum total degree $D^*_{2,2,R,K}(\chi)$ of a strict polynomial Lyapunov function on the closed Euclidean disk $B_R \subset \mathbb{R}^2$ over the full regional, condition-budget class $\mathcal{F}_{2,2,R,K}(\chi)$ of real planar quadratic vector fields introduced by Zhao, Zhao, and Gan (2026). Fields in $\mathcal{F}_{2,2,R,K}(\chi)$ satisfy $f(0) = 0$ and $\|\phi_t(z)\| \le K e^{-\lambda t}\|z\|$ for all $z \in B_R$ and $t \ge 0$ for some $\lambda > 0$ with $L/\lambda \le \chi$, where $L = \max_{B_R}\|Df\|$, without requiring global exponential stability or forward invariance of $B_R$. We prove that for every fixed $K > 1$ and $R > 0$,
$$\log D^*_{2,2,R,K}(\chi) = o(\chi) \qquad (\chi \to \infty).$$
We further prove that the certificate polynomial can simultaneously be chosen globally positive definite and radially unbounded on $\mathbb{R}^2$ while retaining strict decrease on $B_R \setminus \{0\}$. The proof combines a quantitative interior speed bound and boundary-interpolating Bernstein approximation, signed spatially attenuated finite-time flow integrals with reverse-time terminal control via trigonometric interpolation, $C^8$ local invariant graphs with shrinking boundary patches at degenerate tangencies, and a complete classification of limiting planar quadratic phase portraits. The result is non-effective in the threshold for $\chi$ and gives no polynomial rate.

---

## 1. Problem formulation and prior work

Let $f : \mathbb{R}^n \to \mathbb{R}^n$ be a real polynomial vector field of total degree at most $d$ with $f(0) = 0$, and denote its flow by $\phi_t$. Write $B_R = \{z \in \mathbb{R}^n : \|z\| \le R\}$ for the closed Euclidean ball of radius $R > 0$, and use Euclidean norms on vectors and induced operator norms on matrices and multilinear maps. Following Zhao, Zhao, and Gan (2026, Section 2, eq. (1)–(3)), $f$ belongs to the regional, condition-budget class $\mathcal{F}_{n,d,R,K}(\chi)$ (for fixed $n, d \ge 1$, $R > 0$, $K \ge 1$, and $\chi \ge 1$) if every forward trajectory starting in $B_R$ exists for all $t \ge 0$ and satisfies
$$\|\phi_t(z)\| \le K e^{-\lambda t}\|z\| \qquad (z \in B_R,\ t \ge 0) \tag{1}$$
for some $\lambda > 0$ such that
$$L := \max_{z \in B_R} \|Df(z)\|, \qquad L/\lambda \le \chi.$$
Neither global exponential stability nor forward invariance of $B_R$ is required. Differentiating (1) at $z = 0$ yields $\|e^{t Df(0)}\| \le K e^{-\lambda t}$ for all $t \ge 0$, which forces $L \ge \|Df(0)\| \ge \lambda > 0$ and hence $\chi \ge 1$.

A **strict polynomial Lyapunov function** on $B_R$ is a real polynomial $V : \mathbb{R}^n \to \mathbb{R}$ satisfying
$$V(0) = 0, \qquad V(z) > 0, \qquad \mathcal{L}_f V(z) := \nabla V(z) \cdot f(z) < 0 \qquad (z \in B_R \setminus \{0\}). \tag{2}$$
Degrees are total degrees; no restrictions are placed on coefficients, conditioning, decrease margins, or certificate templates. Define
$$D^*_{n,d,R,K}(\chi) = \sup_{f \in \mathcal{F}_{n,d,R,K}(\chi)} \min\{\deg V : V \text{ satisfies (2)}\}.$$

**Prior work.** Peet (2009) proved regional polynomial converse Lyapunov existence on bounded sets, and Peet and Papachristodoulou (2012) constructed sum-of-squares (SOS) Lyapunov functions with a single-exponential degree bound in a Lipschitz-to-decay ratio on an enlarged ball. Zhao, Zhao, and Gan (2026) formulated the exact condition-budget class $\mathcal{F}_{n,d,R,K}(\chi)$ and proved two main theorems:

- *Theorem 1:* For every $K > 1$ and $\varepsilon > 0$ with $a = \log K / \pi$ and $J(x,y) = (-y,x)$, the globally exponentially stable planar quadratic field $f(z) = y(aI+J)z - \varepsilon z$ admits no global positive definite polynomial with nonpositive Lie derivative.
- *Theorem 2:* For all fixed $n, d, R, K$ and $\chi \ge 1$, $D^{*,\mathrm{SOS}}_{n,d,R,K}(\chi) \le \exp(C_{n,d,K}(1+\chi))$ (with globally coercive $V(z) \ge \frac{1}{16}\|z\|^2$ and $\mathcal{L}_f V(z) \le -\frac{L}{2}\|z\|^2$ on $B_R$). Moreover, for every fixed $K > 1$, if $(n \ge 8,\ d \ge 103)$ or $(n \ge 102,\ d \ge 9)$, then $\exp(c_K \chi) \le D^{\mathrm{inv}}_{n,d,R,K}(\chi) \le D^*_{n,d,R,K}(\chi) \le \exp(C'_{n,d,K}\chi)$ for all sufficiently large $\chi$, yielding sharp $\exp(\Theta(\chi))$ regional degree complexity. They explicitly note that this "does not settle every low-dimensional, low-degree class."

Related results by Ahmadi, Krstić, and Parrilo (2011), Ahmadi and Parrilo (2013), Liu and Fitzsimmons (2026), and Gasanov (2026) concern nonexistence, qualitative unboundedness, or o-minimal/semialgebraic definability without an exponential-stability condition budget. To our knowledge as of 2027-01-01, no subexponential upper bound for $\mathcal{F}_{2,2,R,K}(\chi)$ has appeared in the literature.

---

## 2. Normalization, notation, and proof overview

Throughout the proof, write $D = B_1 = \{z \in \mathbb{R}^2 : \|z\| \le 1\}$ for the closed unit disk, $D^\circ = \{z \in \mathbb{R}^2 : \|z\| < 1\}$ for its interior, and $S^1 = \{z \in \mathbb{R}^2 : \|z\| = 1\}$ for its boundary. We write $|z|$ for the Euclidean norm $\|z\|$ and $u \cdot v$ for the Euclidean inner product.

Given $f \in \mathcal{F}_{2,2,R,K}(\chi)$, rescale space and time by replacing $f$ with $\tilde{f}(z) = f(Rz)/(RL)$. Since $L > 0$, this substitution preserves total polynomial degree, $f(0) = 0$, strictness of (2) (setting $\widehat{V}(z) = V(z/R)$ preserves $\deg V$ and multiplies $\mathcal{L}_f V$ by $L > 0$), global positivity, and radial unboundedness. In the normalized variables,
$$\max_{z \in D} \|D\tilde{f}(z)\| = 1, \qquad |\phi_t(z)| \le K e^{-t/\chi}|z| \qquad (z \in D,\ t \ge 0). \tag{3}$$
(Even if the decay bound were assumed only on $D^\circ$, continuous dependence on initial conditions and bounded continuation on finite intervals extend it to $D$.)

We argue by contradiction. Suppose Claim C1 fails for some fixed $K > 1$ and $R > 0$. Since $f(z) = -z$ belongs to $\mathcal{F}_{2,2,R,K}(\chi)$ for every $\chi \ge 1$ and requires $\deg V \ge 2$ (no affine function with $V(0)=0$ is strictly positive on $B_R \setminus \{0\}$), failure of $\log D^*_{2,2,R,K}(\chi) = o(\chi)$ means there exists $c > 0$, a sequence $\chi_j \to \infty$, and normalized fields $f_j$ satisfying (3) with $X_j := \chi_j$ such that every strict polynomial Lyapunov function $V$ on $D$ for $f_j$ satisfies $\deg V \ge e^{c X_j}$.

Because the space of real planar polynomials of degree at most $2$ vanishing at $0$ is finite-dimensional and $\max_D \|Df_j\| = 1$, norm equivalence gives uniform coefficient bounds on $\{f_j\}$. Passing to a subsequence (still indexed by $j$), $f_j \to F$ coefficientwise, hence in $C^\infty$ on every compact subset of $\mathbb{R}^2$, where $F$ is a real planar quadratic polynomial with $F(0) = 0$ and $\max_D \|DF\| = 1$. Notice:

- Every $f_j$ has no equilibrium in $D \setminus \{0\}$ and no nonconstant periodic orbit meeting $D$, since both violate (3).
- $Df_j(0)$ is Hurwitz for every $j$, and the spectral abscissa $\alpha(DF(0))$ (maximum real part of eigenvalues) satisfies $\alpha(DF(0)) \le 0$.
- Every forward trajectory $\Phi_t(z)$ of $F$ starting at $z \in D$ exists for all $t \ge 0$ and satisfies $|\Phi_t(z)| \le K|z|$ (by convergence of trajectories on finite time intervals and bounded continuation).

**Subexponential notation.** Along the chosen sequence (or a fixed further subsequence), we write $S$ (or $S_0, S_1, \dots$) for a positive quantity $\ge 1$ depending on $j$ (and on fixed parameters $K, c, F$, and later fixed $b, e > 0$) such that $\log S = o(X_j)$ as $j \to \infty$; $S$ may increase from line to line. Correspondingly, $1/S$ denotes a positive lower bound with $\log(1/S) = o(X_j)$. Failure of a lower bound $a_j \ge 1/S$ means that along some further subsequence, $a_j \le e^{-\alpha X_j}$ for some fixed $\alpha > 0$; we call such quantities **exponentially small**. We routinely omit the subscript $j$ on $X = X_j$ and $f = f_j$ when clear from context.

**Overview of the proof.**
1. **Section 4** proves a quantitative speed lower bound $|f(z)| \ge \min(|z|, 1-|z|)/(8(1+T_0)^{2n})$ for normalized quadratic fields in any dimension $n$, together with an all-zero-initial-data variant involving $a_+(z) = \max(0, \alpha(Df(z)))$. Using rational circle parameterization and Hermite interpolation at the four (possibly colliding or nonreal) boundary roots of one component, we turn any $C^6$ function $W$ on $[-2,2]^2$ satisfying $W(0) = 0$, $\nabla W(0) = 0$, $W \ge m|z|^2$, and $-\mathcal{L}_f W \ge m|f|^2$ on $D$ into a strict polynomial Lyapunov function of degree $O((1+T_0)^8 (1+\|W\|_{C^6}/m)^2)$. Thus it suffices to build a $C^6$ Lyapunov function $W$ with $m \ge 1/S$ and $\|W\|_{C^6} \le S e^{\eta X}$ for arbitrarily small $\eta > 0$.
2. **Section 5** introduces the signed, spatially attenuated finite-time flow integral $U(z) = \int_0^T e^{-Q_t(z)} g(\Psi_t(z))\,dt$ for a truncated flow $\Psi$ of either $+f$ or $-f$. Using lifted empirical measures, Poincaré recurrence, and the planar recurrence theorem (every regular recurrent orbit is periodic), we bound $\|U\|_{C^6} \le S e^{6 e T}$ whenever $q$ diverges on fixed neighborhoods of the exterior of $D$ and of all equilibria in $D$ whose signed Jacobian has spectral abscissa $> e$. For reverse time ($-f$), a trigonometric-interpolation estimate on $S^1$ supplies the terminal bound $Q_T \ge \log 2$ on $|z| \ge r$ outside small boundary neighborhoods $E_j$.
3. **Sections 6–7** construct $C^6$ local nonincreasing patches with squared-speed margin $-\mathcal{L}_f P \ge |f|^2/S$ at boundary sources, hyperbolic saddles, tangent center points (using a $C^8$ local invariant graph theorem and finite contact order $2 \le m \le 6$; for isolated tangent center points in reverse time, a shrinking-ball cover avoids any separation assumption on critical points), and segments along lines of equilibria (using the normal nullcline and a drift-correcting coordinate $\sigma$ with no division by slow drift speeds).
4. **Section 8** classifies every limiting planar quadratic field $F$ into three exhaustive cases (image in a line; full span with no line of zeros; full span with a line of zeros) and selects either forward or reverse time so that all excluded singularities are covered, all inner cutoff errors are confined to $|z| < r/2$ in reverse time, and $|f| \ge 1/S$ holds off the inner patch neighborhoods on compact annuli and on $S^1$.
5. **Section 9** builds an origin patch $P_0$ for reverse time (using a Lyapunov matrix for $DF(0) - \frac{b}{2}I$ on $|z| \le Ke$), fixes $(b, e)$ strictly before $S$ is finalized, and combines $W = A + MP$ (forward) or $W = A + MP + NP_0$ (reverse) to obtain $\|W\|_{C^6} \le S e^{6\max(eC_-, bC_+) X}$ and reach a contradiction with $\deg V \ge e^{cX}$.
6. **Section 10** adds $e^{-5T_0}|z|^{2N}$ to establish global positive definiteness and radial unboundedness (Claim C2).

---

## 3. Main theorems

<a id="c1"></a>

**Theorem C1 (Subexponential regional degree complexity for planar quadratic fields).** *Fix $K > 1$ and $R > 0$. Over the full regional, condition-budget class $\mathcal{F}_{2,2,R,K}(\chi)$ of Zhao, Zhao, and Gan (2026) — real polynomial vector fields $f : \mathbb{R}^2 \to \mathbb{R}^2$ of total degree at most $2$ with $f(0) = 0$ satisfying (1) for some $\lambda > 0$ with $L/\lambda \le \chi$, $L = \max_{B_R}\|Df\|$, without assuming global exponential stability or forward invariance of $B_R$ — the worst-case minimum total degree satisfies*
$$\log D^*_{2,2,R,K}(\chi) = o(\chi) \qquad (\chi \to \infty).$$
*Equivalently, for every $c > 0$ there exists $\chi_0 = \chi_0(K, R, c) < \infty$ such that for all $\chi \ge \chi_0$, every $f \in \mathcal{F}_{2,2,R,K}(\chi)$ admits a real polynomial $V$ of total degree strictly less than $e^{c\chi}$ satisfying $V(0) = 0$, $V(z) > 0$, and $\nabla V(z)\cdot f(z) < 0$ for all $z \in B_R \setminus \{0\}$. The proof is non-effective in $\chi_0$ and provides no polynomial rate.*

<a id="c2"></a>

**Theorem C2 (Global positive definiteness and radial unboundedness).** *Fix $K > 1$, $R > 0$, and $c > 0$. For all sufficiently large $\chi$ depending only on $K, R, c$, every $f \in \mathcal{F}_{2,2,R,K}(\chi)$ admits a real polynomial $V$ of total degree strictly less than $e^{c\chi}$ such that*
$$V(0) = 0, \qquad V(z) > 0 \quad (z \in \mathbb{R}^2 \setminus \{0\}), \qquad \lim_{|z|\to\infty} V(z) = +\infty,$$
*and $\nabla V(z)\cdot f(z) < 0$ for all $z \in B_R \setminus \{0\}$.*

---

## 4. Quantitative speed bounds and boundary-interpolating approximation

### 4.1. Quantitative speed lower bounds in any dimension

**Lemma 4.1.** *Let $n \ge 1$, $K > 1$, $X \ge 1$, and let $f : \mathbb{R}^n \to \mathbb{R}^n$ be a real polynomial vector field of degree at most $2$ with $f(0) = 0$, $\max_{B_1}\|Df\| = 1$, and $|\phi_t(z)| \le K e^{-t/X}|z|$ for all $z \in B_1$ and $t \ge 0$. Set $T_0 = X \log(8K)$ and $M_0 = (1+T_0)^n$. Then for every $z \in B_1$:*
1. *(Interior bound)* $|f(z)| \ge \dfrac{\min(|z|,\, 1-|z|)}{8 M_0^2}$.
2. *(Boundary-capable bound)* $|f(z)| \ge \dfrac{|z|}{8 M_0^2 e^{2 a_+(z) T_0}}$, *where $a_+(z) = \max(0, \alpha(Df(z)))$.*

*Proof.* Since $f$ has degree at most $2$, write $f(z) = A_0 z + Q(z)$ with $Q$ homogeneous quadratic. For any unit vectors $v, w \in \mathbb{R}^n$, $Df(v)w - Df(-v)w = 2 D^2 f[v,w]$, so $\max_{B_1}\|Df\| = 1$ implies $\|D^2 f[v,w]\| \le 1$ globally.

Fix $z \in B_1$ and set $A = Df(z)$, so $\|A\| \le 1$. By complex unitary Schur triangularization, write $A = U R_{\mathrm{tri}} U^*$ with $U$ unitary and $R_{\mathrm{tri}}$ upper triangular; since $\|R_{\mathrm{tri}}\| = \|A\| \le 1$, every entry satisfies $|(R_{\mathrm{tri}})_{ij}| \le 1$ and every diagonal entry $\mu_i = (R_{\mathrm{tri}})_{ii}$ is an eigenvalue of $A$.

*Part 1.* For any continuous forcing $g : [0, T_0] \to \mathbb{R}^n$, define a real linear right inverse $B$ to $u \mapsto u' - A u$ on $[0, T_0]$ as follows. Set $\tilde{g} = U^* g$ and solve $v_i' - \mu_i v_i = \tilde{g}_i + \sum_{j>i} (R_{\mathrm{tri}})_{ij} v_j$ sequentially for $i = n, n-1, \dots, 1$:
- if $\operatorname{Re} \mu_i \le 0$, set $v_i(t) = \int_0^t e^{\mu_i(t-s)}\bigl(\tilde{g}_i(s) + \sum_{j>i} (R_{\mathrm{tri}})_{ij} v_j(s)\bigr)\,ds$;
- if $\operatorname{Re} \mu_i > 0$, set $v_i(t) = -\int_t^{T_0} e^{\mu_i(t-s)}\bigl(\tilde{g}_i(s) + \sum_{j>i} (R_{\mathrm{tri}})_{ij} v_j(s)\bigr)\,ds$.

In both cases the exponential kernel has modulus at most $1$. Writing $s_k = \sum_{j=n-k+1}^n \|v_j\|_\infty$ (with $s_0 = 0$), we obtain
$$\|v_{n-k}\|_\infty \le T_0\bigl(\|\tilde{g}\|_\infty + s_k\bigr) \implies 1 + s_{k+1} \le (1+T_0)(1+s_k).$$
By induction, $s_n \le (1+T_0)^n - 1 < M_0$, so setting $B(g) = \operatorname{Re}(U v)$ gives a real solution to $u' - Au = g$ with $\|B(g)\|_\infty \le \|Uv\|_\infty = \|v\|_\infty \le M_0 \|g\|_\infty$.

Now put $\ell = \min(|z|, 1-|z|) \in [0, 1/2]$. If $\ell = 0$ there is nothing to prove; assume $\ell > 0$ and suppose for contradiction that $|f(z)| < \ell/(8M_0^2)$. Define $g(u) = f(z+u) - Au = f(z) + \frac{1}{2} D^2 f[u,u]$. On the closed ball $\mathcal{B} = \{u \in C([0,T_0],\mathbb{R}^n) : \|u\|_\infty \le r_0\}$ with $r_0 = \ell/(4M_0)$, for all $u_1, u_2 \in \mathcal{B}$,
$$|g(u_1) - g(u_2)| = \tfrac{1}{2}|D^2 f[u_1 - u_2, u_1 + u_2]| \le r_0 |u_1 - u_2|.$$
Hence $u \mapsto B(g(u))$ has Lipschitz constant $\le M_0 r_0 = \ell/4 \le 1/8 < 1$ on $\mathcal{B}$, and maps $\mathcal{B}$ into itself because
$$\|B(g(u))\|_\infty \le M_0 |f(z)| + \tfrac{\ell}{4} r_0 < \tfrac{\ell}{8M_0} + \tfrac{\ell}{16M_0} < \tfrac{\ell}{4M_0} = r_0.$$
By the Banach fixed-point theorem, there is a fixed point $u \in \mathcal{B}$. Then $y(t) = z + u(t)$ solves $y' = u' = Au + g(u) = f(z + u) = f(y)$, starts at $y(0) \in B_1$ (since $|y(0)| \le |z| + \ell/(4M_0) \le |z| + (1-|z|)/4 < 1$), satisfies $|y(0)| \le \frac{5}{4}|z|$, and satisfies $|y(T_0)| \ge \frac{3}{4}|z|$. Yet (3) gives $|y(T_0)| \le K e^{-T_0/X}|y(0)| = \frac{1}{8}|y(0)| \le \frac{5}{32}|z| < \frac{3}{4}|z|$, a contradiction.

*Part 2.* Take all initial data equal to zero in the triangular solve: $v_i(t) = \int_0^t e^{\mu_i(t-s)}(\tilde{g}_i(s) + \sum_{j>i} (R_{\mathrm{tri}})_{ij} v_j(s))\,ds$. Put $a_+ = a_+(z) \ge 0$ and use the weighted norm $\|w\|_{a_+} = \sup_{t \in [0,T_0]} e^{-a_+ t}|w(t)|$. Since $\operatorname{Re}\mu_i - a_+ \le 0$, multiplying by $e^{-a_+ t}$ gives $\|v_{n-k}\|_{a_+} \le T_0(\|\tilde{g}\|_{a_+} + \sum_{j>n-k} \|v_j\|_{a_+})$, so the same induction yields $\|B(g)\|_{a_+} \le M_0 \|g\|_{a_+} \le M_0 \|g\|_\infty$ and therefore $\|B(g)\|_\infty \le M_0 e^{a_+ T_0} \|g\|_\infty$. Setting $r_0 = |z|/(4 M_0 e^{a_+ T_0})$, if $|f(z)| < |z|/(8 M_0^2 e^{2 a_+ T_0})$ (so $|z| > 0$), then $u \mapsto B(g(u))$ is a contraction on $\|u\|_\infty \le r_0$ with fixed point $u$. Since $B(g)$ vanishes at $t = 0$, $y(0) = z \in B_1$, so $y(t) = \phi_t(z)$ satisfies $|y(T_0)| \ge \frac{3}{4}|z|$, contradicting $|y(T_0)| \le K e^{-T_0/X}|z| = \frac{1}{8}|z|$. $\square$

**Corollary 4.2.** *Along any sequence $z_j \in D$ converging to a nonzero equilibrium $p$ of $F$ with $\alpha(DF(p)) \le 0$, $|f_j(z_j)|$ cannot be exponentially small.*

*Proof.* If $|f_j(z_j)| \le e^{-\alpha X_j}$ for some fixed $\alpha > 0$, then since $a_+(z_j) \to 0$ as $z_j \to p$ and $|z_j| \to |p| > 0$, Lemma 4.1(2) gives $|f_j(z_j)| \ge |p|/(16 (1+T_0)^4 e^{2 a_+(z_j) T_0})$ with $2 a_+(z_j) \log(8K) < \alpha/2$ for all late $j$, a contradiction. $\square$

### 4.2. Boundary-interpolating polynomial approximation

**Lemma 4.3.** *Let $f$ be a normalized planar quadratic field satisfying (3) with $T_0 = X\log(8K)$. Suppose $W \in C^6([-2,2]^2)$ satisfies $W(0) = 0$, $\nabla W(0) = 0$, and*
$$W(z) \ge m|z|^2, \qquad -\mathcal{L}_f W(z) \ge m|f(z)|^2 \qquad (z \in D)$$
*for some $m > 0$. Then there exists a real polynomial $V$ satisfying $V(0) = 0$, $V(z) \ge \frac{m}{2}|z|^2$, and $-\mathcal{L}_f V(z) \ge \frac{m}{2}|f(z)|^2$ on $D$, with*
$$\deg V \le C_{\mathrm{app}}(1+T_0)^8 \bigl(1 + \|W\|_{C^6([-2,2]^2)} / m\bigr)^2,$$
*where $C_{\mathrm{app}} > 0$ depends only on $K$. Moreover, for any prescribed tolerance $\varepsilon_{\mathrm{corr}} \in (0, 1)$, choosing $\deg V$ sufficiently large (still bounded by $C_{\mathrm{app}}(1+T_0)^8(1 + \|W\|_{C^6}/\min(m, \varepsilon_{\mathrm{corr}}))^2$) additionally ensures $\|V - W\|_{C^1([-2,2]^2)} \le \varepsilon_{\mathrm{corr}}$.*

*Proof.* We first establish a uniform boundary-gradient correction operator.

**Claim (Uniform boundary correction).** *There exists a constant $C_3 > 0$ (depending only on $K$ and the class of normalized planar quadratics) such that for every normalized planar quadratic $f$ and every $E \in C^5([-2,2]^2)$, there is a real polynomial $P_E$ of total degree at most $5$ such that $E_* := E - P_E$ satisfies*
$$E_*(0) = 0, \quad \nabla E_*(0) = 0, \quad \|E_*\|_{C^5([-2,2]^2)} \le C_3 \|E\|_{C^5([-2,2]^2)}, \quad |\nabla E_*(z)| \le C_3 \|E\|_{C^5([-2,2]^2)} |f(z)| \ \ (z \in S^1).$$

*Proof of Claim.* If no uniform $C_3$ existed, choose a sequence of normalized quadratics $f_j$ (and errors $E_j$ normalized to $\|E_j\|_{C^5} = 1$) requiring costs tending to infinity. Pass to a subsequence with $f_j \to F$, where $\max_D \|DF\| = 1$ and $F(0) = 0$.

At least one scalar component $F_k$ does not vanish identically on $S^1$. Indeed, any real quadratic vanishing on $x^2 + y^2 = 1$ has Fourier expansion in $\{1, \cos\theta, \sin\theta, \cos 2\theta, \sin 2\theta\}$ identically zero, which forces it to be a constant multiple of $x^2 + y^2 - 1$; vanishing at $0$ makes that constant zero. Rotate coordinates (preserving norms and degrees) so that $F_k(1,0) \ne 0$. Using the rational parameterization
$$Z(t) = \left(\frac{t^2 - 1}{1 + t^2},\ \frac{2t}{1 + t^2}\right) \in S^1, \qquad \lim_{t \to \pm\infty} Z(t) = (1,0),$$
form the quartic polynomials
$$p_j(t) = (1 + t^2)^2 (f_j)_k(Z(t)).$$
Their leading coefficients equal $(f_j)_k(1,0) \to F_k(1,0) \ne 0$, so for all late $j$, $|(f_j)_k(1,0)| \ge |F_k(1,0)|/2 > 0$, and the four complex roots $t_{1,j}, \dots, t_{4,j}$ of $p_j$ (counted with multiplicity) are uniformly bounded. Passing to a subsequence, each $t_{i,j}$ converges to a finite complex limit $t_i^*$.

Choose a fixed orthonormal frame $(u, y)$ centered at the origin such that distinct points among the limiting circle points $\{Z(\operatorname{Re} t_i^*)\}_{i=1}^4$ have distinct $y$-coordinates, and the coordinate $y$ has nonzero derivative along $S^1$ at each such point (this excludes only finitely many axis directions). List the distinct limiting circle points as $q_1, \dots, q_s$ ($s \le 4$). Around each $q_\alpha$, $S^1$ is locally a smooth graph $u = \gamma_\alpha(y)$ over a small open interval $I_\alpha$ containing $y(q_\alpha)$, chosen so the closures $\overline{I_\alpha}$ are pairwise disjoint. Fix smaller open intervals $J_\alpha \Subset I_\alpha$ containing $y(q_\alpha)$ and smooth bump functions $\chi_\alpha$ equal to $1$ on $J_\alpha$ and compactly supported in $I_\alpha$. Put $y_{i,j} = y(Z(\operatorname{Re} t_{i,j}))$; for all late $j$, every $y_{i,j}$ lies in the corresponding $J_\alpha$.

For any $E \in C^5([-2,2]^2)$, define $\tilde{\phi} \in C^4(\mathbb{R})$ by $\tilde{\phi}(y) = \sum_{\alpha=1}^s \chi_\alpha(y) E_u(\gamma_\alpha(y), y)$ (extended by $0$ outside $\bigcup I_\alpha$). Let $B(y)$ be the unique real polynomial of degree at most $3$ that Hermite-interpolates $\tilde{\phi}$ at the four (possibly repeated) nodes $y_{1,j}, \dots, y_{4,j}$, matching derivatives through order $\mathrm{mult}(y) - 1$ at each distinct node. By the Hermite–Genocchi formula, every Newton divided difference of order $r \le 3$ of $\tilde{\phi}$ satisfies $|\tilde{\phi}[y_{i_0,j}, \dots, y_{i_r,j}]| \le \frac{1}{r!}\|\tilde{\phi}^{(r)}\|_\infty$, regardless of node collisions. Since the nodes lie in a fixed compact interval and the bumps $\chi_\alpha$ and graphs $\gamma_\alpha$ are fixed, the coefficients of $B$ are bounded by $C \|E\|_{C^5}$.

Next define $\tilde{\psi} \in C^4(\mathbb{R})$ by $\tilde{\psi}(y) = \sum_{\alpha=1}^s \chi_\alpha(y)\bigl(E_y(\gamma_\alpha(y), y) - \gamma_\alpha(y) B'(y)\bigr)$ (zero outside $\bigcup I_\alpha$). Let $A'(y)$ be the unique real polynomial of degree at most $3$ Hermite-interpolating $\tilde{\psi}$ at $y_{1,j}, \dots, y_{4,j}$, and set $A(y) = \int_0^y A'(w)\,dw$ (degree $\le 4$). Again $\|\tilde{\psi}\|_{C^4} \le C' \|E\|_{C^5}$, so the coefficients of $A$ are bounded by $C'' \|E\|_{C^5}$.

Consider the residual $R(u, y) = E(u, y) - A(y) - u B(y)$, where $A(y) + u B(y)$ has total degree at most $4$. On each arc $\mathcal{A}_\alpha = \{(\gamma_\alpha(y), y) : y \in J_\alpha\}$ (where $\chi_\alpha = 1$), we have $R_u(\gamma_\alpha(y), y) = \tilde{\phi}(y) - B(y)$ and $R_y(\gamma_\alpha(y), y) = \tilde{\psi}(y) - A'(y)$. By the fourth-order Hermite interpolation remainder,
$$|\nabla R(\gamma_\alpha(y), y)| \le C_1 \|E\|_{C^5} \prod_{i=1}^4 |y - y_{i,j}|.$$
Since $\|Z'(t)\| = \frac{2}{1+t^2} \le 2$ for all $t \in \mathbb{R}$, for any $Z(t) \in \mathcal{A}_\alpha$,
$$|y(Z(t)) - y_{i,j}| \le |Z(t) - Z(\operatorname{Re} t_{i,j})| \le 2|t - \operatorname{Re} t_{i,j}| \le 2|t - t_{i,j}|.$$
Since each $J_\alpha$ stays a fixed distance from $(1,0)$ (recall all $t_i^*$ are finite), $|t|$ is uniformly bounded on $\bigcup_\alpha Z^{-1}(\mathcal{A}_\alpha)$, and hence
$$\prod_{i=1}^4 |y(Z(t)) - y_{i,j}| \le 16 \prod_{i=1}^4 |t - t_{i,j}| = \frac{16}{|(f_j)_k(1,0)|} |p_j(t)| \le C_2 |(f_j)_k(Z(t))| \le C_2 |f_j(Z(t))|.$$
On the compact complement $S^1 \setminus \bigcup_\alpha \mathcal{A}_\alpha$ (which includes $(1,0)$), $|F_k(z)|$ has a strictly positive minimum $c_0 > 0$, so $|f_j(z)| \ge c_0/2$ for all late $j$, while $|\nabla R(z)| \le C \|E\|_{C^5} \le (2C/c_0)\|E\|_{C^5} |f_j(z)|$.

Finally, let $L_R(z) = R(0) + \nabla R(0) \cdot z$ be the affine jet of $R$ at $0$, and set
$$E_*(z) = R(z) - (1 - |z|^2)^2 L_R(z), \qquad P_E(z) = A(y) + u B(y) + (1 - |z|^2)^2 L_R(z).$$
Then $\deg P_E \le 5$, $E_*(0) = 0$, $\nabla E_*(0) = 0$, and on $S^1$ both $(1-|z|^2)^2$ and its gradient $-4(1-|z|^2)z$ vanish, so $\nabla E_* = \nabla R$ on $S^1$. Moreover $\|E_*\|_{C^5([-2,2]^2)} \le C_* \|E\|_{C^5([-2,2]^2)}$ with $C_*$ independent of $j$ and $E$, contradicting unboundedness of the required cost. This proves the Claim.

*Completion of the proof of Lemma 4.3.* Let $E_*$ be given by the Claim for any $E \in C^5([-2,2]^2)$. We bound $|\nabla E_*(z)|$ relative to $|f(z)|$ on all of $D$:
- If $|z| \le 1/2$: since $\nabla E_*(0) = 0$, $|\nabla E_*(z)| \le C_3 \|E\|_{C^5} |z|$. By Lemma 4.1(1), $|z| \le 8(1+T_0)^4 |f(z)|$.
- If $1/2 \le |z| \le 1$: let $\hat{z} = z/|z| \in S^1$, so $|z - \hat{z}| = 1 - |z|$. Using $\max_D \|Df\| = 1$,
  $$|\nabla E_*(z)| \le |\nabla E_*(\hat{z})| + \|\nabla^2 E_*\|_\infty (1-|z|) \le C_3 \|E\|_{C^5}(|f(\hat{z})| + 1-|z|) \le C_3 \|E\|_{C^5}(|f(z)| + 2(1-|z|)).$$
  By Lemma 4.1(1), $1 - |z| \le 8(1+T_0)^4 |f(z)|$.

Combining both cases yields $|\nabla E_*(z)| \le C_5 (1+T_0)^4 \|E\|_{C^5} |f(z)|$ for all $z \in D$, and Taylor's theorem at $0$ gives $|E_*(z)| \le C_6 \|E\|_{C^5} |z|^2$ on $D$, with $C_5, C_6$ depending only on $K$.

Now let $W_n$ be the tensor Bernstein polynomial of bidegree $(n, n)$ approximating $W$ on $[-2,2]^2$ ($n > 5$), and set $E = W - W_n$. Rescaling $[-2,2]^2$ to $[0,1]^2$, each partial derivative of order $k = \alpha + \beta \le 5$ of the Bernstein operator satisfies the falling-factorial identity
$$\partial_x^\alpha \partial_y^\beta (B_{n,n} \widetilde{W})(x,y) = \frac{n!}{(n-\alpha)! n^\alpha} \frac{n!}{(n-\beta)! n^\beta} \sum_{i=0}^{n-\alpha}\sum_{j=0}^{n-\beta} \bigl(n^\alpha n^\beta \Delta_{1/n,x}^\alpha \Delta_{1/n,y}^\beta \widetilde{W}(i/n, j/n)\bigr) b_{i,n-\alpha}(x) b_{j,n-\beta}(y).$$
Each scaled difference equals an integral average of $\partial_x^\alpha \partial_y^\beta \widetilde{W}$ over a shift of size at most $k/n$. The falling-factorial prefactor is $1 + O(1/n)$. Comparing the shifted evaluation point with $(x,y)$ via the Lipschitz bound $\|\widetilde{W}\|_{C^6}$, using $|i/n - i/(n-\alpha)| \le \alpha/n$, and applying Cauchy–Schwarz to the binomial random variable $i \sim \mathrm{Bin}(n-\alpha, x)$,
$$\mathbb{E}\left|\frac{i}{n-\alpha} - x\right| \le \sqrt{\frac{x(1-x)}{n-\alpha}} \le \frac{1}{2\sqrt{n-\alpha}},$$
gives $\|E\|_{C^5([-2,2]^2)} \le C_7 \|W\|_{C^6([-2,2]^2)} / \sqrt{n}$.

Set $V = W - E_* = W_n + P_E$, a real polynomial of total degree at most $\max(5, 2n)$. Choose $n > 5$ so that
$$\|E\|_{C^5([-2,2]^2)} \le \min\left(\frac{m}{2 C_6},\ \frac{m}{2 C_5 (1+T_0)^4},\ \frac{\varepsilon_{\mathrm{corr}}}{C_3}\right),$$
taking $\varepsilon_{\mathrm{corr}} = 1$ if not otherwise specified. Then $V(0) = 0$, $V(z) \ge \frac{m}{2}|z|^2$ on $D$, $-\mathcal{L}_f V(z) \ge \frac{m}{2}|f(z)|^2$ on $D$, and $\|V - W\|_{C^1([-2,2]^2)} \le \|E_*\|_{C^5} \le \varepsilon_{\mathrm{corr}}$. The degree bound follows immediately from $\sqrt{n} \asymp (1+T_0)^4 \|W\|_{C^6} / \min(m, \varepsilon_{\mathrm{corr}})$. $\square$

---

## 5. Signed spatially attenuated flow integrals and reverse terminal control

Fix a small parameter $e > 0$ (chosen in Section 9 after $c$ and $b$), and put
$$r = \frac{e}{4K}, \qquad C_+ = \log(4K), \qquad C_- = 2\log\left(\frac{4K}{r}\right) = 2\log\left(\frac{16K^2}{e}\right).$$
Assume $e$ is small enough that $r < 1/2$. We will select one of two signs for each limiting field $F$:
- **Forward choice:** $G_j = f_j$, $G = F$, $g(z) = |z|^2$, $T = C_+ X$.
- **Reverse choice:** $G_j = -f_j$, $G = -F$, $g(z) = 1$, $T = C_- X$.

Truncate $G_j$ and $G$ by a fixed smooth radial cutoff equal to $1$ on $B_{K+1}$ and $0$ outside $B_{K+2}$. Denote the resulting global flow of the truncated $G_j$ (resp. $G$) by $\Psi_{j,t}$ (resp. $\Psi_t$). Because every forward trajectory of $f_j$ from $D$ remains inside $B_K \subset B_{K+1}$ for all $t \ge 0$, truncation leaves all forward trajectories from $D$ unchanged.

### 5.1. Planar recurrence

**Lemma 5.1 (Planar recurrence).** *Every regular (nonstationary) positively recurrent orbit of a $C^1$ planar vector field $G$ is periodic.*

*Proof.* Let $\gamma(t) = \Psi_t(p)$ be nonstationary with $\gamma(t_k) \to p$ for some sequence $t_k \to +\infty$, and suppose for contradiction that $\gamma$ is nonperiodic. In a flow box $B \cong [-\delta_1, \delta_1] \times [-\delta_2, \delta_2]$ around $p = (0,0)$, the flow moves horizontally as $(s, y) \mapsto (s + t, y)$. Let $\Sigma = \{0\} \times [-\delta_2, \delta_2]$. Adjusting each late $t_k$ by at most $\delta_1$ produces times $\tau_k \to +\infty$ with $\gamma(\tau_k) = (0, y_k) \in \Sigma$ and $y_k \to 0$. By nonperiodicity, $y_k \ne 0$. Passing to a subsequence and reflecting $y$ if needed, assume $y_k > 0$ and $y_k \downarrow 0$.

The set $\{t \in [\delta_1, \tau_1] : \gamma(t) \in \{0\} \times [0, y_1]\}$ is compact and nonempty, so it has a minimum $t_* \in (\delta_1, \tau_1]$. Put $w = \gamma(t_*) = (0, y_*)$ with $0 < y_* \le y_1$. The orbit arc $\Gamma = \{\gamma(t) : 0 \le t \le t_*\}$ and the closed segment $I = \{0\} \times [0, y_*]$ meet only at their endpoints $p$ and $w$, forming a Jordan curve $J \subset \mathbb{R}^2$.

By the Jordan curve theorem, $\mathbb{R}^2 \setminus J$ has two connected components. Along the open segment $I^\circ = \{0\} \times (0, y_*)$, the outgoing side $\{s > 0\}$ lies in one component $U_{\mathrm{out}}$ and the incoming side $\{s < 0\}$ lies in the other component $U_{\mathrm{in}}$. In a small disk around the corner $w = (0, y_*)$, $J$ consists of the downward ray $\{0\} \times (y_* - \varepsilon, y_*]$ and the incoming horizontal ray $(-\varepsilon, 0] \times \{y_*\}$. Their complement in the disk splits into the quadrant $\{s < 0,\ y < y_*\}$ (adjacent to the incoming side of $I^\circ$) and a connected $270^\circ$ sector containing both the outgoing side $\{s > 0,\ y < y_*\}$ of $I^\circ$ and the outgoing orbit ray $\{(s, y_*) : 0 < s < \varepsilon\}$. Thus $\gamma(t) \in U_{\mathrm{out}}$ for $t \in (t_*, t_* + \delta_1)$.

For all $t > t_*$, $\gamma(t) \notin \Gamma$ by uniqueness and nonperiodicity. If $\gamma$ ever met $I$ again after $t_*$, the first return $t_{**} > t_* + \delta_1$ would lie in $I^\circ$. Then $\gamma((t_*, t_{**}))$ would stay in $U_{\mathrm{out}}$, yet immediately before $t_{**}$ the trajectory lies on the incoming side $\{s < 0\} \subset U_{\mathrm{in}}$ of $I^\circ$, a contradiction. Therefore $\gamma(t) \notin I$ for all $t > t_*$, contradicting $\gamma(\tau_k) = (0, y_k) \in I$ for large $k$. $\square$

### 5.2. Attenuated integral derivative bounds

**Lemma 5.2 (Neutrality of periodic orbits in $D$).** *Every nonconstant periodic orbit of the limiting field $F$ contained entirely in $D$ has both monodromy eigenvalues equal to $1$. The same holds for $G = -F$.*

*Proof.* One eigenvalue of the monodromy matrix $M_p = D\Phi_{\tau_p}(x)$ is $1$ (with eigenvector $F(x) \ne 0$). By Liouville's formula, the second eigenvalue $\mu_2 = \det M_p = \exp(\int_0^{\tau_p} \operatorname{div} F(\Phi_s(x))\,ds)$ is positive and equals the derivative $P'(0)$ of the Poincaré return map on a short transverse section $\Sigma$ through $x$.

If the orbit meets $D^\circ$, pick $x \in D^\circ$. If $\mu_2 \ne 1$, then $s \mapsto P(s) - s$ has a simple zero at $s = 0$, so by the implicit function theorem the perturbed return map for $f_j$ has a fixed point $s_j \to 0$ for all late $j$, yielding a nonconstant periodic orbit of $f_j$ meeting $D^\circ$, contradicting (3).

If instead the orbit lies entirely in $S^1$, being a compact $1$-dimensional submanifold of the connected $1$-manifold $S^1$, it equals all of $S^1$. Thus $z \cdot F(z) = 0$ for all $z \in S^1$. Write $z \cdot F(z) = r_2(z) + r_3(z)$ with $r_2$ homogeneous of degree $2$ and $r_3$ homogeneous of degree $3$. Evaluating at $\pm z$ separates $r_2$ and $r_3$, so both vanish on $S^1$ and hence identically on $\mathbb{R}^2$. Therefore $z \cdot F(z) \equiv 0$ everywhere, so every trajectory stays on its circle $|z| = \text{const}$. Since $F$ is nonvanishing on $S^1$, nearby circles are also periodic orbits, so on a short radial section the return map is the identity and $\mu_2 = P'(1) = 1$. Negating $F$ inverts $M_p$, preserving both eigenvalues equal to $1$. $\square$

**Proposition 5.3 (Signed attenuated integral bound).** *Let $q = q_j \ge 0$ be smooth functions with $\|q_j\|_{C^6(\mathbb{R}^2)} \le S$ (and $q_j$ uniformly diverging to $+\infty$ on every compact subset of $B_{K+2} \setminus D$, and also on a fixed open neighborhood $U_p$ of every equilibrium $p \in D$ of $F$ with $\alpha(DG(p)) > e$). Define*
$$Q_t(z) = \int_0^t q_j(\Psi_{j,s}(z))\,ds, \qquad U(z) = \int_0^T e^{-Q_t(z)} g(\Psi_{j,t}(z))\,dt.$$
*Then for all $z \in \mathbb{R}^2$ and $0 \le t \le T$,*
$$\|D\Psi_{j,t}(z)\| e^{-Q_t(z)/12} \le S e^{e t}, \tag{4}$$
*and consequently on $[-2,2]^2$,*
$$\|U\|_{C^6([-2,2]^2)} \le S e^{6 e T}. \tag{5}$$

*Proof.* First prove (4). Outside $B_{K+2}$ the truncated field vanishes, so $D\Psi_{j,t} = I$ and (4) holds trivially. Suppose for contradiction that there exist fixed $\alpha > 0$, a subsequence (still indexed $j$), points $z_j \in B_{K+2}$, times $t_j \in [0, T_j]$ ($T_j = C_\pm X_j$), and unit vectors $v_j \in S^1$ such that
$$\log |D\Psi_{j,t_j}(z_j) v_j| - \tfrac{1}{12} Q_{t_j}(z_j) - e t_j \ge \alpha X_j.$$
Put $x_j(s) = \Psi_{j,s}(z_j) \in B_{K+2}$, $u_j(s) = D\Psi_{j,s}(z_j) v_j / |D\Psi_{j,s}(z_j) v_j| \in S^1$, and $\varphi_j(x, u) = u^T DG_j(x) u$. By the variational equation, $\frac{d}{ds} \log |D\Psi_{j,s}(z_j) v_j| = \varphi_j(x_j(s), u_j(s))$. Let $M_G = \sup_{j, B_{K+2}} \|DG_j\| < \infty$. Then $M_G t_j \ge \alpha X_j$, so $t_j \ge (\alpha / M_G) X_j \to \infty$, and
$$\frac{1}{t_j} \int_0^{t_j} q_j(x_j(s))\,ds = \frac{Q_{t_j}(z_j)}{t_j} \le 12 M_G.$$
Define empirical probability measures $\mu_j$ on the compact set $B_{K+2} \times S^1$ by $\int \psi\,d\mu_j = \frac{1}{t_j}\int_0^{t_j} \psi(x_j(s), u_j(s))\,ds$, and pass to a weak-* convergent subsequence $\mu_j \rightharpoonup \mu$.

For any fixed $\tau \in \mathbb{R}$, the lifted flows converge uniformly on $B_{K+2} \times S^1$ while shifting the integral by $\tau$ changes the time average by at most $2|\tau|\|\psi\|_\infty / t_j \to 0$. Hence $\mu$ is invariant under the limiting lifted flow $\widetilde{\Psi}_\tau$. For any compact set $K_0$ contained in $(B_{K+2} \setminus D) \cup \bigcup_{\alpha(DG(p))>e} U_p$, we have $\inf_{K_0} q_j \to \infty$, so Markov's inequality gives $\mu_j(K_0 \times S^1) \le 12 M_G / \inf_{K_0} q_j \to 0$. By the Portmanteau theorem and compact exhaustion, the base projection $\pi$ of $\mu$ is supported in $D \setminus \bigcup_{\alpha(DG(p))>e} U_p$. Since $\varphi_j \to \varphi(x,u) := u^T DG(x) u$ uniformly,
$$\int \varphi\,d\mu \ge e + \frac{\alpha X_j}{t_j} \ge e + \frac{\alpha}{C_\pm} > e.$$

On the other hand, apply Poincaré recurrence to the time-$1$ map $\Psi_1$ preserving $\pi$: $\pi$-almost every $x$ is positively recurrent and has its entire orbit inside $D \setminus \bigcup_{\alpha(DG(p))>e} U_p$.
- If $G(x) = 0$, then $D\Psi_N(x) = e^{N DG(x)}$, so $\limsup_{N\to\infty} \frac{1}{N}\log |D\Psi_N(x) u| \le \alpha(DG(x)) \le e$.
- If $G(x) \ne 0$, Lemma 5.1 implies the orbit of $x$ is periodic, contained in $D$. By Lemma 5.2, both eigenvalues of its monodromy matrix equal $1$, so Jordan normal form gives $\|D\Psi_N(x)\| \le C(1+N)$ and hence $\limsup_{N\to\infty} \frac{1}{N}\log |D\Psi_N(x) u| \le 0 \le e$.

By invariance of $\mu$ and reverse Fatou applied to the uniformly bounded averages $\frac{1}{N}\int_0^N \varphi(\widetilde{\Psi}_s(x,u))\,ds = \frac{1}{N}\log |D\Psi_N(x)u|$, we obtain $\int \varphi\,d\mu \le e$, contradicting $\int \varphi\,d\mu > e$. This proves (4).

For higher derivatives $1 \le m \le 6$, we prove by induction that
$$\|D^m \Psi_{j,t}(z)\| + \|D^m Q_t(z)\| \le S e^{m e t + m Q_t(z)/12} \qquad (0 \le t \le T).$$
For $m = 1$, this follows from (4) and differentiating $Q_t(z) = \int_0^t q_j(\Psi_{j,s}(z))\,ds$ using $\|Dq_j\|_\infty \le S$, $T = O(X) \le S$, and monotonicity of $e s + Q_s/12$. For $2 \le m \le 6$, the $m$-th variational equation has linear part $DG_j(\Psi_{j,t}) D^m \Psi_{j,t}$ and forcing terms formed by bounded field derivatives ($D^r G_j$, $2 \le r \le m$) contracted with lower flow derivatives $D^{\ell_1}\Psi_{j,t} \cdots D^{\ell_r}\Psi_{j,t}$ satisfying $\ell_1 + \dots + \ell_r = m$. By induction, the forcing at time $s$ has norm $\le S e^{m e s + m Q_s/12}$. Propagating from $s$ to $t$ via $D\Psi_{j,t-s}(\Psi_{j,s}(z))$ costs at most $S e^{e(t-s) + (Q_t - Q_s)/12}$ by (4). Since $m \ge 2$ and $e s + Q_s/12$ is nondecreasing,
$$e(t-s) + \frac{Q_t - Q_s}{12} + m e s + \frac{m Q_s}{12} \le m e t + \frac{m Q_t}{12}.$$
Integrating over $s \in [0, t]$ yields the flow bound, and applying Faà di Bruno inside $Q_t(z) = \int_0^t q_j(\Psi_{j,s}(z))\,ds$ yields the $Q_t$ bound.

Finally, differentiating $e^{-Q_t(z)} g(\Psi_{j,t}(z))$ to order $m \le 6$ via Leibniz and Faà di Bruno yields a sum of terms bounded by $e^{-Q_t(z)} \cdot S e^{m e t + m Q_t(z)/12} = S e^{m e t} e^{-(1 - m/12) Q_t(z)} \le S e^{m e t}$, because $m \le 6$ gives $1 - m/12 \ge 1/2 > 0$ and $Q_t \ge 0$. Integrating over $t \in [0, T]$ gives (5). $\square$

**Transport identity.** Translating the integral in time yields
$$\mathcal{L}_{G_j} U(z) = -g(z) + q_j(z) U(z) + e^{-Q_T(z)} g(\Psi_{j,T}(z)). \tag{6}$$
In the **forward choice** ($G_j = f_j$, $g(z) = |z|^2$, $T = C_+ X$), wherever $q_j(z) = 0$ on $D$ we have $e^{-Q_T(z)} |\Psi_{j,T}(z)|^2 \le K^2 e^{-2 C_+} |z|^2 = \frac{1}{16}|z|^2$, so $\mathcal{L}_{f_j} U(z) \le -\frac{1}{2}|z|^2$. Moreover, since $G_j(0) = 0$ and $\|G_j(w)\| \le M_1 |w|$ uniformly, $|\Psi_{j,t}(z)| \ge e^{-M_1 t}|z|$. Integrating over $t \in [0, \min(T, (1+\|q_j\|_\infty)^{-1})]$ (where $e^{-Q_t} \ge e^{-1}$) gives $U(z) \ge |z|^2 / S$ on $D$.

### 5.3. Reverse terminal estimate

**Proposition 5.4 (Reverse terminal control).** *Consider the reverse choice ($G_j = -f_j$, $g = 1$, $T = C_- X = 2 X \log(4K/r)$ with $0 < r < 1/2$). Suppose there is a subset $E_j \subset S^1$ and a bound $m_j \in (0, 1]$ with $m_j \ge 1/S$ such that $|f_j(z)| \ge m_j$ for all $z \in S^1 \setminus E_j$. Let $0 < h_j \le (m_j/X)^{16}$ with $1/h_j \le S$, and assume $q_j(w) \ge X/h_j$ whenever $|w| \ge 1 + h_j$ or $\operatorname{dist}(w, E_j) \le 4 h_j$. Then for all sufficiently large $j$ and every $z \in D$ with $|z| \ge r$, we have $Q_T(z) \ge \log 2$, and hence $\mathcal{L}_{f_j}(-U)(z) = \mathcal{L}_{-f_j} U(z) \le -\frac{1}{2}$ wherever $q_j(z) = 0$.*

*Proof.* First, for every $z \in D$ with $|z| \ge r$ and every $t \in [T/2, T]$, the point $w = \Psi_{j,t}(z)$ lies strictly outside $D$. Indeed, if $w \in D$, then the forward trajectory $s \mapsto \phi_{t-s}(w)$ stays in $B_K \subset B_{K+1}$ where $G_j = -f_j$, so by ODE uniqueness $\Psi_{j,s}(z) = \phi_{t-s}(w)$ for $s \in [0, t]$ and hence $|z| = |\phi_t(w)| \le K e^{-T/(2X)} |w| \le K \cdot \frac{r}{4K} = \frac{r}{4} < r$, a contradiction.

For large $j$, $T/2 - 2 \ge 1$. Let $M_2 = \sup_{j, B_{K+2}} |G_j| < \infty$. If there exists $t \in [T/2 + 1, T - 1]$ such that either $|\Psi_{j,t}(z)| \ge 1 + 2h_j$ or $\operatorname{dist}(\Psi_{j,t}(z), E_j) \le 2h_j$, then for all $s$ with $|s - t| \le h_j / M_2$ (note $h_j / M_2 \le 1$ for large $j$), we have $|\Psi_{j,s}(z) - \Psi_{j,t}(z)| \le h_j$, so $q_j(\Psi_{j,s}(z)) \ge X/h_j$. Integrating over this subinterval gives $Q_T(z) \ge 2X/M_2 \ge \log 2$ for large $j$.

Otherwise, for all $t \in [T/2 + 1, T - 1]$, we have $1 < |\Psi_{j,t}(z)| < 1 + 2h_j$ and $\operatorname{dist}(\Psi_{j,t}(z), E_j) > 2h_j$. In particular, the radial projection $\hat{z}(t) = \Psi_{j,t}(z)/|\Psi_{j,t}(z)|$ satisfies $|\Psi_{j,t}(z) - \hat{z}(t)| < 2h_j$, so $\hat{z}(t) \in S^1 \setminus E_j$ and $|f_j(\hat{z}(t))| \ge m_j$. Pick a unit interval $[t_0, t_0+1] \subset [T/2+1, T-1]$ and put $\rho(t) = |\Psi_{j,t}(z)|^2 \in (1, 1 + 5h_j)$ (for small $h_j$). Since $\Psi_{j,t}(z) \in B_{K+1}$, $|\rho''(t)| \le M_3$ uniformly. On the middle half $[t_0 + 1/4, t_0 + 3/4]$, Taylor's theorem with step $\tau = \sqrt{h_j} \le 1/4$ gives
$$|\rho'(t)| \le \frac{5h_j}{\sqrt{h_j}} + \frac{M_3}{2}\sqrt{h_j} = O(\sqrt{h_j}).$$
Since $\rho'(t) = -2\Psi_{j,t}(z)\cdot f_j(\Psi_{j,t}(z))$, we have $|\Psi_{j,t}(z)\cdot f_j(\Psi_{j,t}(z))| = O(\sqrt{h_j})$. Meanwhile, $|f_j(\Psi_{j,t}(z))| \ge m_j - O(h_j) \ge m_j/2$ for large $j$ (as $h_j \le m_j X^{-16}$). Since $\sqrt{h_j} \le (m_j/X)^8 \ll m_j$, the angular velocity $\theta'(t)$ satisfies $|\theta'(t)| \ge \frac{1}{|\Psi_{j,t}(z)|}\sqrt{|f_j|^2 - O(h_j)} \ge m_j/4$ with constant sign on $[t_0+1/4, t_0+3/4]$. Thus $\theta(t)$ covers an arc $I_\theta$ of length at least $m_j/8$ (note $m_j/8 \le 1/8 < 1$).

By radial comparison ($|\Psi_{j,t}(z) - \hat{z}(t)| < 2h_j$), the real trigonometric polynomial $p(\theta) = (\cos\theta, \sin\theta)\cdot f_j(\cos\theta, \sin\theta)$ satisfies $|p(\theta)| = O(\sqrt{h_j})$ on $I_\theta$. Since $\deg f_j \le 2$, $w \mapsto w^3 p(\theta)$ ($w = e^{i\theta}$) is a complex polynomial of degree at most $6$. Choose $7$ equally spaced angles $\theta_0, \dots, \theta_6 \in I_\theta$ with spacing $\Delta = m_j / 48$. For $a \ne b$, $|e^{i\theta_a} - e^{i\theta_b}| = 2\sin(|\theta_a - \theta_b|/2) \ge \frac{2}{\pi}\Delta = c_0 m_j$ (as $|\theta_a - \theta_b| \le 1/8 < \pi$), while $|w - e^{i\theta_b}| \le 2$ for all $w \in S^1$. Lagrange interpolation yields
$$\sup_{\theta \in \mathbb{R}} |p(\theta)| \le 7 \cdot O(\sqrt{h_j}) \left(\frac{2}{c_0 m_j}\right)^6 = O(\sqrt{h_j} m_j^{-6}) = O(X^{-8}),$$
since $h_j \le (m_j/X)^{16}$.

Write $z \cdot f_j(z) = r_2(z) + r_3(z)$ with $r_2, r_3$ homogeneous of degrees $2, 3$ (there is no linear term because $f_j(0) = 0$). Separating by $p(\theta) \pm p(\theta+\pi)$ gives $|r_2(u)|, |r_3(u)| \le \sup |p|$ on $S^1$, hence $|z \cdot f_j(z)| \le 2\sup |p|$ on $D$. However, starting from $|z_0| = 1/(2K)$, the forward orbit stays in $B_{1/2} \subset D$ for $t \in [0, t_1]$ with $t_1 = X\log(2K)$ and satisfies $|\phi_{t_1}(z_0)| \le |z_0|/2$. Thus
$$\frac{3}{4}|z_0|^2 \le |z_0|^2 - |\phi_{t_1}(z_0)|^2 = -2\int_0^{t_1} \phi_t(z_0)\cdot f_j(\phi_t(z_0))\,dt \le 4 t_1 \sup |p|,$$
forcing $\sup |p| \ge c_4/X$ for a constant $c_4 = c_4(K) > 0$. This contradicts $O(X^{-8})$ for large $j$. $\square$

---

## 6. Pointwise patches at boundary equilibria

A **patch** is a smooth (at least $C^6$) function $P$ on $[-2,2]^2$ with $\|P\|_{C^6} \le S$, vanishing near $0$, and nonincreasing along $f_j$ on $D$ (except for inner cutoff errors confined to $|z| < r/2$ in the reverse-time tubes of Section 7). A patch is **strict** on a region $\Omega \subset D$ if $-\mathcal{L}_{f_j} P \ge |f_j|^2 / S$ on $\Omega$.

To convert a uniformly bounded local smooth function $H$ satisfying $\mathcal{L}_{f_j} H \ge |f_j|^2/S$ into a nonnegative nonincreasing patch, fix a smooth bump $\eta : \mathbb{R} \to [0, 1]$ equal to $1$ on $(-\infty, \ell/2]$ and $0$ on $[\ell, \infty)$ (with $\ell \ge 1/S$ and $\|\eta^{(k)}\|_\infty \le C_k \ell^{-k}$), and define
$$\Pi(H) = \int_H^\infty \eta(s)\,ds.$$
Then $\Pi(H) \ge 0$, $-\mathcal{L}_{f_j}\Pi(H) = \eta(H)\mathcal{L}_{f_j} H \ge 0$, and $\Pi(H) \equiv 0$ wherever $H \ge \ell$; moreover, wherever $H \le \ell/4$, we have $\Pi(H) \ge \ell/4 \ge 1/S$ (since $\Pi(H) \ge \ell/2 - H$ whenever $H \le \ell/2$) and $-\mathcal{L}_{f_j}\Pi(H) \ge |f_j|^2/S$. When $H \ge 2\ell$ on the entire boundary of a closed chart (and $\|\nabla H\|_\infty \le C$), $\Pi(H)$ vanishes identically on a buffer of width $\ge \ell/C \ge 1/S$ inward from that boundary, allowing smooth extension by zero to $[-2,2]^2$ with $C^6$ norm $\le S$ (since $\eta^{(k)} \equiv 0$ on $(-\infty, \ell/2]$ for all $k \ge 1$ and $H$ is uniformly bounded). For boundary charts meeting $S^1 = \partial D$ (Section 6.3), we extend slightly outside $D$ with $H \ge 2\ell$ on the three remaining edges and multiply by a smooth cutoff $\theta(x)$ equal to $1$ on $D$ and $0$ near the exterior edge.

### 6.1. Nonsingular boundary equilibria

If $p \in D \setminus \{0\}$ is an equilibrium of $F$ with invertible $DF(p)$, the implicit function theorem continues $p$ to an equilibrium $p_j \to p$ of $f_j$. Since $f_j$ has no nonzero equilibrium in $D$, we have $p_j \notin D$ and thus $p \in S^1$.

- **Sinks ($\operatorname{Re}\lambda_1, \operatorname{Re}\lambda_2 < 0$).** Impossible. A fixed positive definite matrix $M$ solving $DF(p)^T M + M DF(p) = -I$ yields a trapping $M$-ellipsoid of fixed radius around $p_j$ for all late $j$, which intersects $D$ and prevents convergence to $0$.
- **Purely imaginary pair ($\pm i\omega$).** No patch is needed; $\alpha(DF(p)) = \alpha(-DF(p)) = 0 \le e$, and Corollary 4.2 excludes exponentially small speeds tending to $p$.
- **Sources ($\operatorname{Re}\lambda_1, \operatorname{Re}\lambda_2 > 0$).** Let $M$ be the positive definite solution of $DF(p)^T M + M DF(p) = I$. In a fixed small neighborhood of $p$, $H(z) = (z - p_j)^T M (z - p_j)$ satisfies $\mathcal{L}_{f_j} H \ge c_1 |z - p_j|^2 \ge c_2 |f_j|^2$ for all late $j$. Applying $\Pi$ with fixed small $\ell$ gives a fixed nonnegative nonincreasing patch strict on a fixed smaller neighborhood of $p$.

### 6.2. Local $C^8$ invariant graphs (saddles and center points)

**Lemma 6.1 (Local invariant graph).** *Let $p \in D \setminus \{0\}$ be an equilibrium of $F$ whose linearization $DF(p)$ has real eigenvalues $\tau > 0$ and $\lambda \le 0$. In fixed affine coordinates $(u_1, u_2)$ centered at $p$ with axes along the $\tau$- and $\lambda$-eigenvectors, there exist $\rho_0 > 0$ and $C^8$ functions $\gamma_j : \mathbb{R} \to \mathbb{R}$ converging in $C^8_{\mathrm{loc}}(\mathbb{R})$ to a $C^8$ function $\gamma$ with $\gamma(0) = \gamma'(0) = 0$, such that within $B(0, \rho_0/2)$ the graph $u_1 = \gamma_j(u_2)$ is locally positively invariant under $f_j$ and contains every equilibrium of $f_j$ in $B(0, \rho_0/2)$.*

*Proof.* Write the field in these coordinates as $A u + N_j(u)$ with $A = \operatorname{diag}(\tau, \lambda)$ and $N_j(u) = f_j(p+u) - Au$. Multiply $N_j$ by a fixed smooth cutoff equal to $1$ on $B(0, \rho_0/2)$ and $0$ off $B(0, \rho_0)$. Denote the cut-off remainder again by $N_j$ (and $N$ for $F$). Since $N(0) = 0$ and $DN(0) = 0$, shrinking $\rho_0$ first and then taking $j$ large makes $\|DN_j\|_\infty \le \varepsilon_0$ arbitrarily small while keeping $\|D^k N_j\|_\infty$ uniformly bounded for all $2 \le k \le 9$.

Let $P, Q$ project onto the second ($\lambda$) and first ($\tau$) coordinates. For $t \ge 0$ and continuous $g$, define
$$(B g)(t) = \int_0^t e^{\lambda(t-s)} P g(s)\,ds - \int_t^\infty e^{\tau(t-s)} Q g(s)\,ds.$$
Choose $d > 0$ with $9 d < \tau$. In the weighted norm $\|g\|_\mu = \sup_{t \ge 0} e^{-\mu t}|g(t)|$, for each $k \in \{1, \dots, 9\}$ (since $\lambda \le 0 < kd < \tau$),
$$\|B g\|_{kd} \le \left(\frac{1}{kd} + \frac{1}{\tau - kd}\right) \|g\|_{kd}.$$
Choose $\varepsilon_0$ small enough that $\varepsilon_0 \bigl(\frac{1}{kd} + \frac{1}{\tau - kd}\bigr) < \frac{1}{2}$ for all $k = 1, \dots, 9$. For each $s \in \mathbb{R}$, the operator $u \mapsto (0, e^{\lambda t} s) + B(N_j(u))$ is a contraction of factor $< 1/2$ on $\{u \in C([0,\infty),\mathbb{R}^2) : \|u\|_d < \infty\}$ (note $N_j$ is globally bounded). Let $u(t; s)$ be its unique fixed point and put $\gamma_j(s) = u_1(0; s)$.

For any shift $\sigma \ge 0$, direct substitution shows that $w(t) = u(t+\sigma; s)$ solves $w(t) = (0, e^{\lambda t} u_2(\sigma; s)) + B(N_j(w))(t)$ with $\|w\|_d \le e^{d\sigma}\|u\|_d < \infty$; uniqueness gives $u_1(\sigma; s) = \gamma_j(u_2(\sigma; s))$, proving positive invariance (and local invariance under $f_j$ in $B(0, \rho_0/2)$). Any equilibrium $u_* \in B(0, \rho_0/2)$ defines a constant solution $u(t) \equiv u_*$ (since $\int_0^t e^{\lambda(t-s)}(-\lambda u_{*,2})\,ds = (1-e^{\lambda t})u_{*,2}$ and $-\int_t^\infty e^{\tau(t-s)}(-\tau u_{*,1})\,ds = u_{*,1}$), so $u_{*,1} = \gamma_j(u_{*,2})$.

For regularity, Picard-iterate from $u^{(0)}(t; s) = (0, e^{\lambda t} s)$. For $k = 1$, $\|\partial_s u^{(m+1)}\|_d \le 1 + \frac{1}{2}\|\partial_s u^{(m)}\|_d$, giving uniform bound $2$. Inductively for $k = 2, \dots, 9$, differentiating yields $\partial_s^k u^{(m+1)} = B\bigl(DN_j(u^{(m)})\partial_s^k u^{(m)} + R_k^{(m)}\bigr)$, where $R_k^{(m)}$ sums products $(D^r N_j)(u^{(m)})[\partial_s^{\ell_1} u^{(m)}, \dots, \partial_s^{\ell_r} u^{(m)}]$ with $2 \le r \le k$ and $\ell_1 + \dots + \ell_r = k$. Because weights add ($\prod e^{\ell_i d t} = e^{kdt}$), $\|R_k^{(m)}\|_{kd}$ is uniformly bounded, and the contraction factor $< 1/2$ keeps $\|\partial_s^k u^{(m)}\|_{kd}$ uniformly bounded in $m, j, s$. (The exponential decay in the unstable tail justifies differentiating under the integral sign.) Moreover $|\gamma_j^{(m)}(s)| \le \|B(N_j(u^{(m)}))\|_d$ is uniformly bounded. By Arzelà–Ascoli on compact intervals and uniqueness of the fixed point, $\gamma_j \in C^8(\mathbb{R})$ and $\gamma_j \to \gamma$ in $C^8_{\mathrm{loc}}(\mathbb{R})$. For $F$, $u^{(m)}(t; 0) \equiv 0$ and $DN(0) = 0$ imply $\partial_s u^{(m)}(t; 0) = (0, e^{\lambda t})$ for all $m$, so $\gamma(0) = \gamma'(0) = 0$. $\square$

**Consequence (Graph speed bound).** Suppose $h$ is a $C^8$ local defining function for the graph $u_1 = \gamma_j(u_2)$ with nonzero derivative along $u_1$ and $C^8$ convergence. By invariance, $\mathcal{L}_{f_j} h$ vanishes on $h = 0$, so Hadamard's lemma gives
$$\mathcal{L}_{f_j} h = \alpha_j h, \qquad \alpha_j(u) = \int_0^1 \partial_{u_1}(\mathcal{L}_{f_j} h)\bigl(\gamma_j(u_2) + s h,\ u_2\bigr)\,ds \in C^6,$$
with $\alpha_j \ge c_2 > 0$ uniformly on a small fixed chart (as $\alpha_j(p) \to \tau > 0$). Thus $\operatorname{dist}(\cdot, \text{graph}) = O(|f_j|)$.

**Lemma 6.2.** *Under Lemma 6.1, no sequence of graph points $z_j \in D$ converging to $p$ can have exponentially small speed $|f_j(z_j)|$. Consequently, if a sequence $z_j \in D$ converges to $p$ with exponentially small speed, then $p \in S^1$ and the limiting graph is tangent to $S^1$ at $p$.*

*Proof.* Along the graph, the coordinate $s = u_2$ obeys $\dot{s} = v_j(s)$ with $v_j \in C^8$ converging in $C^1$ to $v$, where $v'(0) = \lambda \le 0$ (since $\gamma'(0) = 0$). If $|f_j(z_j)| \le e^{-\alpha X_j}$ for some fixed $\alpha > 0$ along a subsequence of graph points $z_j \to p$, choose a fixed $\varepsilon_\alpha > 0$ so small that $v_j'(s) \le \alpha / (2 C_0')$ on $|s| \le \varepsilon_\alpha$ for all late $j$, where $C_0' = \log(8K)$. Since $\frac{d}{dt} v_j(s(t)) = v_j'(s(t)) v_j(s(t))$, as long as $|s(t)| \le \varepsilon_\alpha$ and $t \le C_0' X_j$, we have $|v_j(s(t))| \le |v_j(s_j)| e^{\alpha t/(2 C_0')} \le C e^{-\alpha X_j / 2}$. Thus $|s(t) - s_j| \le C C_0' X_j e^{-\alpha X_j/2} < \varepsilon_\alpha / 2$ for late $j$, so the trajectory never exits $|s| \le \varepsilon_\alpha$ through time $C_0' X_j$, and $|z(C_0' X_j) - z_j| \to 0$. Yet $|z(C_0' X_j)| \le K e^{-C_0'} |z_j| = \frac{1}{8}|z_j|$ while $|z_j| \to |p| > 0$, a contradiction.

For the second assertion, if either $p \in D^\circ$ or the limiting graph crossed $S^1$ transversely at $p$, then for any $z_j \in D$ converging to $p$ with exponentially small speed there would exist a graph point $w_j \in D$ within $O(|f_j(z_j)|)$ of $z_j$ (by uniform transversality in the boundary case). By Lipschitz continuity of $f_j$, $|f_j(w_j)|$ would still be exponentially small, contradicting the first assertion. $\square$

### 6.3. Tangencies, finite contact order, and patches

Suppose $p \in S^1$ has eigenvalues $\tau > 0$ and $\lambda \le 0$ with limiting graph tangent to $S^1$ at $p$. Set $x = 1 - |z|^2$ and let $y$ be a linear tangential coordinate centered at $p$. Since $\nabla x(p) = -2p$ is normal to $S^1$ and the $\tau$-eigenvector is transverse to $S^1$, the implicit function theorem expresses the graph $u_1 = \gamma_j(u_2)$ on a small fixed closed chart $\widetilde{C}_0 = \{-x_{\mathrm{out}} \le x \le x_0,\ |y| \le y_0\}$ (with $x_0, x_{\mathrm{out}}, y_0 \in (0, 1/2)$ fixed small so that $z \mapsto (x, y)$ is a smooth diffeomorphism onto $\widetilde{C}_0$ and $\widetilde{C}_0 \subset \{1/2 < |z|^2 < 3/2\} \subset (-2, 2)^2 \setminus B_r$) as $h := x + \delta_j(y) = 0$, where $\delta_j \in C^8$ converges in $C^8$ to $\delta$ with $\delta(0) = \delta'(0) = 0$. Write $C_0 = \widetilde{C}_0 \cap D = \{0 \le x \le x_0,\ |y| \le y_0\}$. On $\widetilde{C}_0$, the equations take the form
$$\mathcal{L}_{f_j} h = \alpha_j h, \qquad \mathcal{L}_{f_j} y = v_j(y) + \beta_j(x, y) h, \tag{7}$$
with $\alpha_j \ge c_2 > 0$, $\beta_j$ uniformly bounded, $v_j \in C^8$, and $|f_j|$ uniformly comparable to $|h| + |v_j|$ on $C_0$.

**Lemma 6.3 (Finite contact order).** *There exists an integer $m \in \{2, 3, 4, 5, 6\}$ such that, after shrinking $C_0$, $|\delta_j^{(m)}(y)| \ge c_3 > 0$ uniformly on $C_0$ for all late $j$. In particular, $p$ is an isolated contact: $\delta(y) \ne 0$ for small $y \ne 0$.*

*Proof.* On $x = 0$, (7) for $F$ yields $\mathcal{L}_F x = \alpha \delta(y) - \delta'(y) \mathcal{L}_F y$, where $\mathcal{L}_F y = O(y)$ because $F(p) = 0$. If $\delta^{(k)}(0) = 0$ for all $0 \le k \le 6$, then since $\delta \in C^8$, we have $\delta(y) = o(y^6)$ and $\delta'(y) = o(y^5)$, so the real trigonometric polynomial $p(\theta) = -2 z \cdot F(z) = \mathcal{L}_F x|_{x=0}$ satisfies $p(\theta) = o((\theta - \theta_0)^6)$ at the angle $\theta_0$ of $p$. Hence the complex polynomial $e^{3i\theta} p(\theta)$ of degree at most $6$ has a zero of multiplicity at least $7$ at $e^{i\theta_0}$ and vanishes identically. By parity and homogeneity (as in Lemma 5.2), $z \cdot F(z) \equiv 0$ everywhere, which implies $p \cdot DF(p) w = 0$ for all $w \in \mathbb{R}^2$, i.e., $\operatorname{im} DF(p) \subset T_p S^1$. This is impossible: $DF(p)$ has distinct eigenvalues $\tau > 0$ and $\lambda \le 0$, with its $\lambda$-eigenvector in $T_p S^1$, so its $\tau$-eigenvector is linearly independent of $T_p S^1$ and lies in $\operatorname{im} DF(p)$. $\square$

For any base ordinate $y_*$ and small $b_0 > 0$, define on $C_0$:
$$H(x, y) = h^2 + b_0 \int_{y_*}^y v_j(w)\,dw.$$
By (7) and Young's inequality, for $b_0 \le 2 c_2 / (\sup \|\beta_j\|_\infty^2 + 1)$,
$$\mathcal{L}_{f_j} H = 2\alpha_j h^2 + b_0 v_j^2 + b_0 \beta_j h v_j \ge c_2 h^2 + \frac{b_0}{2} v_j^2 \ge \frac{b_0}{2}(h^2 + v_j^2) \ge c_4 b_0 |f_j|^2. \tag{8}$$

We apply (8) in two regimes:

- **Fixed exterior patch (hyperbolic saddles and exterior center contacts).** Suppose $\delta(y) > 0$ for all $y \ne 0$ in $[-y_0, y_0]$. This holds automatically for every hyperbolic saddle ($\lambda < 0$): first, a hyperbolic saddle $p \in S^1$ cannot have its limiting stable graph transverse to $S^1$ (otherwise points on the stable curve in $D$ near $p$ would converge to the continued saddle outside $D$, contradicting (3); Lemma 6.2 also rules this out), so the stable graph is tangent to $S^1$; second, points on the stable curve $x = -\delta_j(y)$ converge to the continued saddle outside $D$ and thus cannot enter $D$, forcing $\delta_j > 0$ on $[-y_0, y_0]$, $\delta \ge 0$, and hence $\delta(y) > 0$ for $y \ne 0$ by Lemma 6.3. Put $\delta_{\min} = \min\{\delta(-y_0), \delta(y_0)\} > 0$, and fix $x_1 \in (0, \min(x_{\mathrm{out}}, \delta_{\min}/4))$. Since $\delta_j \to \delta$ uniformly on $[-y_0, y_0]$ and $\delta \ge 0$, for all late $j$ we have $\delta_j(\pm y_0) \ge \frac{3}{4}\delta_{\min}$ (so $x_1 < \frac{1}{2}\min\{\delta_j(-y_0), \delta_j(y_0)\}$) and $\delta_j(y) \ge -x_0/2$ on $[-y_0, y_0]$. On the extended closed rectangle $\widetilde{C}_1 = \{-x_1 \le x \le x_0,\ |y| \le y_0\} \subset \widetilde{C}_0$, the three edges $x = x_0$ ($|y| \le y_0$) and $y = \pm y_0$ ($-x_1 \le x \le x_0$) satisfy
  $$h(x, \pm y_0) = x + \delta_j(\pm y_0) \ge -x_1 + \tfrac{3}{4}\delta_{\min} \ge \tfrac{1}{2}\delta_{\min}, \qquad h(x_0, y) = x_0 + \delta_j(y) \ge \tfrac{1}{2} x_0.$$
  Set $h_{\min} = \min(\frac{1}{2}\delta_{\min}, \frac{1}{2} x_0) > 0$ and $y_* = 0$. Fix $b_0 > 0$ small enough that (8) holds on $C_0$ and $b_0 \sup_{|y| \le y_0} |\int_0^y v_j(w)\,dw| \le \frac{1}{2} h_{\min}^2$ for all late $j$ (possible since $v_j$ is uniformly bounded on $[-y_0, y_0]$). Then $H \ge \frac{1}{2} h_{\min}^2 =: c_5 > 0$ on $x = x_0$ ($|y| \le y_0$) and on $y = \pm y_0$ ($-x_1 \le x \le x_0$). Apply $\Pi$ with fixed $\ell = c_5/2$, so that $\Pi(H) \equiv 0$ on a fixed-width buffer inward from those three edges (including for $x \in [-x_1, 0]$), since $\|\nabla H\|_\infty \le C_H$ uniformly on $\widetilde{C}_1$. To extend smoothly across $x = 0$ without requiring $H \ge 2\ell$ outside $D$, fix a smooth cutoff $\theta \in C^\infty(\mathbb{R}, [0, 1])$ with $\theta(x) = 1$ for $x \ge 0$ and $\theta(x) = 0$ for $x \le -x_1/2$ (hence $0$ for $x \le -x_1$ and on a neighborhood of $x = -x_1$), with $\|\theta^{(k)}\|_\infty \le C_k x_1^{-k}$. Define
  $$P(z) = \begin{cases} \theta(x)\,\Pi(H(x, y)) & (z \in \widetilde{C}_1), \\ 0 & (z \in [-2,2]^2 \setminus \widetilde{C}_1). \end{cases}$$
  Then $P$ vanishes identically on an open neighborhood of $\partial \widetilde{C}_1$, so $P \in C^6([-2,2]^2)$. Since $x_1, \ell, b_0$ are fixed, $H$ is uniformly bounded in $C^8(\widetilde{C}_1)$, and the chart map $z \mapsto (x, y)$ is smooth with uniformly bounded derivatives, Leibniz and Faà di Bruno give $\|P\|_{C^6([-2,2]^2)} \le C \|\theta\|_{C^6} \|\Pi(H)\|_{C^6(\widetilde{C}_1)} \le C' x_1^{-6}(1 + \ell^{-5}) = O(1) \le S$. On $D = \{x \ge 0\}$, $\theta(x) \equiv 1$, so $P = \Pi(H)$ identically (nothing on $D$ changes): $P$ is nonnegative, nonincreasing along $f_j$ on $D$, supported in $\widetilde{C}_1 \subset (-2, 2)^2 \setminus B_r$, and strict on a fixed smaller neighborhood of $p$ in $D$ (as $H(0, 0) = \delta_j(0)^2 \to 0$).

- **Shrinking-ball cover (isolated tangent center point, reverse time only).** Suppose $p$ is isolated among zeros of $F$, $\lambda = 0$, and $\delta$ may take either sign. Shrink $\widetilde{C}_0$ (hence $C_0 = \widetilde{C}_0 \cap D$) so that $C_0$ contains no equilibrium of $F$ other than $p$. By Lemma 6.2 and compactness, the minimum speed on the graph in $C_0 \cap D$,
  $$m_{\mathrm{graph}, j} := \inf\{|f_j(z)| : z \in C_0 \cap D,\ h(z) = 0\},$$
  satisfies $m_{\mathrm{graph}, j} \ge 1/S$. (Otherwise a subsequence of graph points with exponentially small speeds would converge to an equilibrium of $F$ in $C_0 \cap D$, which must be $p$, contradicting Lemma 6.2.)

  By Lipschitz continuity of $v_j$ and the comparability of $|f_j|$ with $|h|+|v_j|$, there is a fixed constant $C' \ge 1$ such that if $y_* \in [-y_0/2, y_0/2]$ satisfies $|v_j(y_*)| \le d_j^{m+1}$ and $\delta_j(y_0') = 0$ for some $|y_0' - y_*| \le d_j$, then the graph point $(0, y_0') \in C_0 \cap S^1 \subset D$ has speed $|f_j(0, y_0')| \le C' d_j$. Set
  $$d_j = \min\left(\frac{1}{X_j},\ \frac{y_0}{4},\ \frac{m_{\mathrm{graph}, j}}{2 C'}\right).$$
  Then $d_j \to 0$ and $1/d_j \le S$. Call an ordinate $y_* \in [-y_0/2, y_0/2]$ **qualifying** if
  $$0 < \delta_j(y_*) \le d_j^{m+1} \qquad \text{and} \qquad |v_j(y_*)| \le d_j^{m+1}.$$
  For every qualifying $y_*$, $\delta_j$ stays strictly positive throughout $[y_* - d_j, y_* + d_j] \subset [-y_0, y_0]$. On each of the two subintervals $I_L = [y_* - d_j, y_* - d_j/2]$ and $I_R = [y_* + d_j/2, y_* + d_j]$ of length $d_j/2$, consider the $m$-th forward difference of $\delta_j$ with step $\sigma = d_j / (2m)$. Since $\delta_j^{(m)}$ has constant sign and magnitude $\ge c_3$ on $C_0$,
  $$2^m \max_{y \in I_{L,R}} \delta_j(y) \ge \left|\sum_{k=0}^m (-1)^{m-k} \binom{m}{k} \delta_j(a + k\sigma)\right| = \sigma^m \left|\int_{[0,1]^m} \delta_j^{(m)}(a + \sigma(s_1+\dots+s_m))\,ds\right| \ge c_3 \left(\frac{d_j}{2m}\right)^m.$$
  Thus we can pick $y_L \in I_L$ and $y_R \in I_R$ with $\delta_j(y_L), \delta_j(y_R) \ge c_6 d_j^m$ ($c_6 = c_3 / (4m)^m$).

  Set $c_7 = \min(c_6/2, 1) > 0$ and $x_1 = c_7 d_j^m$. For all late $j$ (as $d_j \to 0$), we have $d_j \le \min(1, x_0)$ and $x_1 \le x_{\mathrm{out}}$, so the extended rectangle $\widetilde{\mathcal{R}} = \{-x_1 \le x \le d_j,\ y_L \le y \le y_R\}$ lies inside $\widetilde{C}_0 \subset (-2, 2)^2 \setminus B_r$. Put $\mathcal{R} = \widetilde{\mathcal{R}} \cap D = \{0 \le x \le d_j,\ y_L \le y \le y_R\}$. On the three edges $x = d_j$ ($y \in [y_L, y_R]$) and $y = y_L, y_R$ ($x \in [-x_1, d_j]$) of $\widetilde{\mathcal{R}}$, we have $h \ge c_7 d_j^m$: at $y = y_{L,R}$, $h = x + \delta_j(y_{L,R}) \ge -c_7 d_j^m + c_6 d_j^m \ge \frac{c_6}{2} d_j^m \ge c_7 d_j^m$; at $x = d_j$, since $\delta_j > 0$ on $[y_L, y_R]$, $d_j \le 1$, and $m \ge 2$, $h = d_j + \delta_j(y) > d_j \ge d_j^m \ge c_7 d_j^m$. Since $|v_j(y_*)| \le d_j^{m+1}$ and $|y - y_*| \le d_j$, we have $|v_j(w)| \le C_v d_j$ on $[y_L, y_R]$ and $|\int_{y_*}^y v_j(w)\,dw| \le C_v d_j^2$ for a fixed constant $C_v > 0$. Choosing $b_0 = c_8 d_j^{2m}$ with fixed $c_8 > 0$ satisfying $c_8 C_v \le \frac{1}{2} c_7^2$ ensures (for late $j$, where $d_j \le 1$ and $b_0$ satisfies the Young condition for (8) on $\mathcal{R}$) that $|b_0 \int_{y_*}^y v_j| \le c_8 C_v d_j^{2m+2} \le \frac{1}{2} c_7^2 d_j^{2m}$, so $H \ge \frac{1}{2} c_7^2 d_j^{2m}$ on all three edges $x = d_j$ and $y = y_L, y_R$ of $\widetilde{\mathcal{R}}$. Apply $\Pi$ with $\ell = \frac{1}{4} c_7^2 d_j^{2m}$ (note $\ell \le 1$ for late $j$). Since $\|\nabla H\|_\infty \le C_H$ uniformly on $\widetilde{C}_0$, $\Pi(H) \equiv 0$ whenever chart distance inside $\widetilde{\mathcal{R}}$ to those three edges is $< \ell/C_H$ (a buffer of width $\asymp d_j^{2m} \ge 1/S$). Fix a smooth step $\theta_0 \in C^\infty(\mathbb{R}, [0, 1])$ with $\theta_0(u) = 1$ for $u \ge 0$ and $\theta_0(u) = 0$ for $u \le -1/2$, set $\theta(x) = \theta_0(x/x_1)$ (so $\theta(x) = 1$ for $x \ge 0$, $\theta(x) = 0$ for $x \le -x_1/2$, and $\|\theta^{(k)}\|_\infty \le C_k x_1^{-k} = C_k c_7^{-k} d_j^{-mk}$), and define
  $$P_i(z) = \begin{cases} \theta(x)\,\Pi(H(x, y)) & (z \in \widetilde{\mathcal{R}}), \\ 0 & (z \in [-2,2]^2 \setminus \widetilde{\mathcal{R}}). \end{cases}$$
  Then $P_i$ vanishes identically on an open neighborhood of $\partial \widetilde{\mathcal{R}}$, so $P_i \in C^6([-2,2]^2)$. Since $\|\Pi(H)\|_{C^6(\widetilde{\mathcal{R}})} \le C(1 + \ell^{-5}) \le C' d_j^{-10m}$ (as $|H|$ and $\|H\|_{C^6}$ are uniformly bounded on $\widetilde{C}_0$ and $\eta^{(r)}$ for $r \le 5$ is bounded by $C_r \ell^{-r}$), Leibniz and Faà di Bruno (with smooth uniformly bounded chart map $z \mapsto (x, y)$) give
  $$\|P_i\|_{C^6([-2,2]^2)} \le C'' \|\theta\|_{C^6} \|\Pi(H)\|_{C^6(\widetilde{\mathcal{R}})} \le C''' d_j^{-16m} \le S$$
  (since $1/d_j \le S$ and $m \le 6$). On $D = \{x \ge 0\}$, $\theta(x) \equiv 1$, so $P_i = \Pi(H)$ identically (nothing on $D$ changes): $P_i$ is nonnegative, nonincreasing along $f_j$ on $D$, and has strict margin $\ge c_4 b_0 |f_j|^2 \ge |f_j|^2 / S$ wherever $H \le \ell/4$ on $\mathcal{R}$.

  Let $C_{\mathrm{ch}} \ge 1$ bound the Lipschitz constant of the physical-to-chart map $z \mapsto (x, y)$ on $\widetilde{C}_0$, and put $C_h = (1 + \sup_j \|\delta_j'\|_\infty) C_{\mathrm{ch}}$. At the center $z_* = (0, y_*)$, $H(z_*) = \delta_j(y_*)^2 \le d_j^{2m+2} \le \ell/16$ for late $j$. Setting $\rho_j = c_9 d_j^m$ with fixed $c_9 > 0$ satisfying $4 C_h^2 c_9^2 \le \frac{1}{32} c_7^2$, for every $z \in B(z_*, \rho_j) \cap D$ (Euclidean ball) and late $j$ we have $|(x, y) - (0, y_*)| \le C_{\mathrm{ch}} c_9 d_j^m < d_j/2$ (as $m \ge 2$ and $d_j \to 0$), so $z \in \mathcal{R} \subset \widetilde{\mathcal{R}}$; moreover $|h(z)| \le d_j^{m+1} + C_h c_9 d_j^m \le 2 C_h c_9 d_j^m$ and $|b_0 \int_{y_*}^y v_j| \le c_8 C_v C_{\mathrm{ch}} c_9 d_j^{3m+1} \le \frac{1}{32} c_7^2 d_j^{2m}$, giving $H(z) \le \frac{1}{16} c_7^2 d_j^{2m} = \ell/4$.

  Choose a maximal subset $\{z_{i,j} = (0, y_{i,j})\}$ of qualifying centers with pairwise Euclidean separation at least $\rho_j / (10 C_{\mathrm{ch}})$. By planar packing in a bounded region, the cardinality is at most $C \rho_j^{-2} \le C' d_j^{-2m} \le S$. Form the sum $P_{\mathrm{cl}} = \sum_i P_i$ of these patches. Then $P_{\mathrm{cl}} \in C^6([-2,2]^2)$ with $\|P_{\mathrm{cl}}\|_{C^6([-2,2]^2)} \le C'''' d_j^{-18m} \le S$, $P_{\mathrm{cl}}$ is nonnegative and nonincreasing on $D$, and $P_{\mathrm{cl}}$ is strict on $\bigcup_i B(z_{i,j}, \rho_j) \cap D$. Crucially, every sequence $z_j \in C_0 \cap D$ with exponentially small speed eventually lies in $\bigcup_i B(z_{i,j}, \rho_j/3)$: indeed $z_j \to p$, so $|y_j| < y_0/2$, $|x_j + \delta_j(y_j)| = |h(z_j)| \le C|f_j(z_j)|$ is exponentially small, $\delta_j(y_j) > 0$ (otherwise the graph point $(-\delta_j(y_j), y_j) \in D$ would contradict Lemma 6.2), hence $0 \le x_j, \delta_j(y_j), |v_j(y_j)|$ are all exponentially small, so $y_j$ is qualifying and lies within Euclidean distance $< \rho_j/3$ of some chosen $z_{i,j}$ by maximality. No lower separation bound between critical points of $\delta_j$ is needed.

---

## 7. Tube patches along lines of equilibria

Suppose $F$ vanishes along a line $L$, and on a fixed compact segment $I_{\mathrm{seg}} \subset L$ (in Section 8, chosen slightly larger than the closed target segment so the target segment lies in the relative interior of $I_{\mathrm{seg}}$) the nonzero normal eigenvalue $\tau$ of $DF$ has one strict sign (either $\tau < 0$ or $\tau > 0$). Choose orthonormal coordinates $(s, t)$ with $L = \{t = 0\}$ and $I_{\mathrm{seg}}$ in the $s$-axis. In this section, a dot denotes differentiation along the auxiliary field
$$\widetilde{G}_j = \begin{cases} +f_j & \text{if } \tau < 0, \\ -f_j & \text{if } \tau > 0, \end{cases}$$
so that the limiting normal eigenvalue along $I_{\mathrm{seg}}$ is strictly negative ($\le -2c_0 < 0$).

On a slightly enlarged $s$-interval $I_{\mathrm{ext}}$ and small outer half-width $w > 0$, the implicit function theorem solves $\dot{t} = 0$ as a unique smooth graph $t = a_j(s)$ converging in $C^\infty$ to $0$. Set $h = t - a_j(s)$ and $v_j(s) = \dot{s}(s, a_j(s))$, so $v_j \to 0$ in $C^\infty$. By Hadamard division,
$$\dot{s} = v_j(s) + B_j(s, h) h, \qquad \dot{t} = A_j(s, h) h,$$
with $A_j \le -c_0 < 0$, $B_j$ uniformly bounded, and all derivatives uniformly bounded on the tube. In particular, $|f_j|$ is uniformly comparable to $|h| + |v_j|$.

Fix a base point $s_* \in I_{\mathrm{seg}}$ and define
$$H_0(s, t) = h^2 - b_1 \int_{s_*}^s v_j(u)\,du.$$
Differentiating gives $\dot{h} = (A_j - a_j' B_j) h - a_j' v_j$, hence
$$\dot{H}_0 = 2(A_j - a_j' B_j) h^2 - (2 a_j' + b_1 B_j) h v_j - b_1 v_j^2.$$
Choose $b_1 > 0$ small first to absorb $b_1 B_j h v_j$ by Young's inequality, then take $j$ large so $a_j'$ is small. This yields $\dot{H}_0 \le -c_1(h^2 + v_j^2) \le -c_2 |f_j|^2$ for all late $j$, with no sign assumption on $v_j$.

**Closing the high-$s$ end.** If the high-$s$ end of $I_{\mathrm{seg}}$ lies beyond $D$ (so $L$ crosses $S^1$ transversely there), we extend $I_{\mathrm{ext}}$ slightly past $I_{\mathrm{seg}}$ outside $D$, set $H = H_0$, and (after shrinking $w$ so the cutoff band lies wholly outside $D$) multiply $\Pi(H)$ by a smooth cutoff in $s$ equal to $1$ on $I_{\mathrm{seg}}$ and on the tube's intersection with $D$, and equal to $0$ on a neighborhood of the high-$s$ endpoint of $I_{\mathrm{ext}}$ (as at the low-$s$ end below and as for $\theta(x)$ in Section 6.3). If instead the high-$s$ end lies in $D$, assume there is a fixed compact strip $J_{\mathrm{step}} \subset I_{\mathrm{ext}}$ strictly past $I_{\mathrm{seg}}$ on which $v_j(s) < 0$ for all late $j$. Define the corrected coordinate
$$\sigma(s, t) = s - \gamma_j(s) h, \qquad \gamma_j(s) = \frac{B_j(s, 0)}{A_j(s, 0) - a_j'(s) B_j(s, 0)}.$$
Computing $\dot{\sigma}$ cancels the $O(h)$ term independent of $v_j$:
$$\dot{\sigma} = \bigl(1 - \gamma_j' h + \gamma_j a_j'\bigr) v_j + \bigl[B_j(s,h) - \gamma_j(A_j(s,h) - a_j' B_j(s,h)) - \gamma_j' B_j(s,h) h\bigr] h = \bigl(1 - \gamma_j' h + \gamma_j a_j'\bigr) v_j + O(h^2).$$
Fix a smooth nondecreasing step function $J_{\mathrm{st}}$ from $0$ to $1$ transitioning strictly inside $J_{\mathrm{step}}$. Shrink the outer half-width $w$ (before fixing $d_{\mathrm{tube}}$) so that whenever $J_{\mathrm{st}}'(\sigma) \ne 0$, we have $s \in J_{\mathrm{step}}$, $|\gamma_j'(s) h| \le 1/4$ on the tube for all late $j$ (possible since $\gamma_j'$ is uniformly bounded and $a_j \to 0$ uniformly), $w < r/12$ if a low-end origin cutoff is used below, and $w < \operatorname{dist}(0, L)/4$ if $0 \notin L$. Define
$$H = H_0 + d_{\mathrm{tube}} J_{\mathrm{st}}(\sigma).$$
For all late $j$ (so that $|\gamma_j a_j'| \le 1/4$), the coefficient $1 - \gamma_j' h + \gamma_j a_j'$ is at least $1/2 > 0$. Wherever $J_{\mathrm{st}}'(\sigma) \ne 0$, we have $s \in J_{\mathrm{step}}$ and hence $v_j(s) < 0$, so $\dot{\sigma} \le C_1 h^2 \le C_1(h^2 + v_j^2)$ and therefore
$$\dot{H} \le -c_1(h^2 + v_j^2) + d_{\mathrm{tube}} \|J_{\mathrm{st}}'\|_\infty \cdot C_1 (h^2 + v_j^2) \le -\frac{c_1}{2}(h^2 + v_j^2) \le -\frac{c_2}{2}|f_j|^2$$
once $d_{\mathrm{tube}} > 0$ is fixed sufficiently small to satisfy both $d_{\mathrm{tube}} \|J_{\mathrm{st}}'\|_\infty C_1 \le c_1/2$ and $d_{\mathrm{tube}} < w^2$. (When $H = H_0$ with the high-$s$ exterior cutoff, simply pick any fixed $d_{\mathrm{tube}} \in (0, w^2)$.)

Because $\int_{s_*}^s v_j \to 0$ uniformly as $j \to \infty$, for all late $j$ we have $|b_1 \int_{s_*}^s v_j| < d_{\mathrm{tube}}/16$, and hence:
- on the lateral edges $|h| \ge 3w/4$: $H \ge \frac{9}{16} w^2 - \frac{1}{16} d_{\mathrm{tube}} > \frac{1}{2} d_{\mathrm{tube}}$;
- past the step ($J_{\mathrm{st}}(\sigma) = 1$): $H \ge \frac{15}{16} d_{\mathrm{tube}} > \frac{1}{2} d_{\mathrm{tube}}$;
- on the inner target tube ($s \in I_{\mathrm{seg}}$ before the step, $|t| \le \sqrt{d_{\mathrm{tube}}}/16$, where $|a_j| \le \sqrt{d_{\mathrm{tube}}}/16$ for late $j$): $H \le \frac{1}{64} d_{\mathrm{tube}} + \frac{1}{16} d_{\mathrm{tube}} < \frac{1}{8} d_{\mathrm{tube}}$.

Apply $\Pi$ with $\ell = d_{\mathrm{tube}}/2$, and set
$$P_{\mathrm{tube}} = \begin{cases} -\Pi(H) & \text{if } \tau < 0, \\ +\Pi(H) & \text{if } \tau > 0. \end{cases}$$
In both cases $P_{\mathrm{tube}}$ is nonincreasing along $f_j$ on $D$ (since any exterior $s$-cutoff equals $1$ on $D$, and on the tube $\mathcal{L}_{f_j}(-\Pi(H)) = \eta(H)\dot{H} \le 0$ for $\tau < 0$ and $\mathcal{L}_{f_j}(+\Pi(H)) = -\eta(H)(-\dot{H}) = \eta(H)\dot{H} \le 0$ for $\tau > 0$), has fixed strict margin $-\mathcal{L}_{f_j} P_{\mathrm{tube}} \ge c_3 |f_j|^2$ on the inner target tube (which contains an open neighborhood of the closed target segment whenever $I_{\mathrm{seg}}$ is slightly enlarged), and extends smoothly by $0$ across the lateral edges and past both $s$-ends (via the step or exterior $s$-cutoff at the high-$s$ end, and via the low-$s$ cutoff below). Its $C^6([-2,2]^2)$ norm is $O(1) \le S$ because $I_{\mathrm{seg}}, I_{\mathrm{ext}}, w, d_{\mathrm{tube}}, \ell$ and any $s$-cutoffs are fixed independent of $j$. For $\tau > 0$, $P_{\mathrm{tube}} \ge d_{\mathrm{tube}}/8$ on the inner target tube; for $\tau < 0$, $P_{\mathrm{tube}} \le 0$.

**Closing the low-$s$ end.** If the low-$s$ end extends beyond $D$ (transverse crossing of $S^1$), multiply by a smooth cutoff in $s$ equal to $1$ on $I_{\mathrm{seg}}$ and on the tube's intersection with $D$, and equal to $0$ on a neighborhood of the low-$s$ endpoint of $I_{\mathrm{ext}}$, with its transition wholly outside $D$ (possible after shrinking $w$). If instead $0 \in L$ and $\tau < 0$ (used only in reverse time), let $s$ measure distance along the ray from $0$ and cut off smoothly from $0$ to $1$ on $r/4 \le s \le r/3$ with $w < r/12$; then the cutoff error is strictly supported inside $|z| \le \sqrt{(r/3)^2 + (r/12)^2} < r/2$ and vanishes identically on $|z| \le r/8$.

---

## 8. Phase-portrait classification and time-direction selection

Fix $e > 0$ small (to be specified in Section 9). For the **forward choice** we must cover every zero in $D$ with an eigenvalue of real part $> e$ by a fixed inner neighborhood where $q_j \to \infty$. For the **reverse choice** we cover the origin by a fixed inner ball containing $|z| \le r/2$ and cover every zero in $D \setminus B_{r/2}$ with an eigenvalue of real part $< -e$ by fixed inner neighborhoods where $q_j \to \infty$. In all cases, we include fixed patches (Section 6.1, 6.3) for all nonzero sources and hyperbolic saddles in $D$.

Write $F(z) = Az + Q(z)$ with $Q$ homogeneous quadratic. We partition all possible limiting fields $F$ into three exhaustive cases.

### Case 1: Image of $F$ contained in a line through $0$

Choose orthonormal coordinates so $F(x, y) = (P(x, y), 0)$ with $P(x, y) = a x^2 + b(y) x + c(y)$. We choose **forward time**.
- If $a = 0$, the eigenvalues of $DF(x, y)$ are $b(y)$ and $0$. For any $|y| < 1$, if $b(y) > 0$, then on the horizontal line through $(0, y)$ the scalar ODE $\dot{x} = b(y)x + c(y)$ has at most one root, so some initial point in $D^\circ$ escapes to $\infty$, contradicting $|{\Phi_t(z)}| \le K|z|$. Thus $b(y) \le 0$ on $[-1, 1]$ by continuity, and no point in $D$ has a positive eigenvalue.
- If $a \ne 0$, orient $x$ so that $a > 0$. For every $|y| < 1$, $P(\cdot, y)$ must have real roots with larger root $R(y) \ge \sqrt{1 - y^2}$; otherwise a point $(x, y) \in D^\circ$ to the right of all roots satisfies $\dot{x} = P(x, y) > 0$ and escapes to $+\infty$. By continuity, real roots persist at $|y| = 1$ with $R(\pm 1) \ge 0$. Any zero $p = (x_0, y_0) \in D$ with a positive eigenvalue has $\partial_x P(p) = 2ax_0 + b(y_0) > 0$, so $x_0 = R(y_0)$ is a simple larger root. We cannot have $|y_0| = 1$, because smoothness of $R(y)$ near a simple root gives $R(y) = O(1 - |y|)$, violating $R(y) \ge \sqrt{1 - y^2}$ as $|y| \uparrow 1$. Thus $|y_0| < 1$ and $p$ lies on the right semicircle $x_0 = R(y_0) = \sqrt{1 - y_0^2}$. Moreover, $P$ cannot vanish identically on $S^1$ (since $P(0,0) = 0$ and $\deg P \le 2$ force $P \equiv 0$, contradicting $a > 0$), so there are only finitely many such contacts. At each contact, the graph $x = R(y)$ consists of equilibria of $F$, hence coincides with the limiting center graph of Lemma 6.1, is tangent to $S^1$, and lies strictly outside $D$ on both sides locally (by real analyticity of $R(y) - \sqrt{1-y^2}$). Apply the fixed exterior patch of Section 6.3 (with its smooth exterior cutoff $\theta(x)$) at each contact.

### Case 2: Image of $F$ spans $\mathbb{R}^2$, no affine line of zeros

Every nonzero equilibrium $p$ of $F$ satisfies $Ap \ne 0$ (otherwise $F(tp) = t Ap + t^2 Q(p) = 0$ for all $t \in \mathbb{R}$, giving a line of zeros). Hence $Q(p) = -Ap$, so the line $\mathbb{R} p$ is a projective root of the homogeneous binary cubic $C(u) = \det(Au, Q(u))$.

If $F$ has any nonzero equilibrium, then $C(u) \not\equiv 0$: indeed $A = 0$ is impossible, $\operatorname{rank} A = 1$ would force $\operatorname{im} Q$ into the same $1$-dimensional image as $A$, and invertible $A$ would imply $x (A^{-1} Q)_2 = y (A^{-1} Q)_1$, so by coprimality $A^{-1} Q(u) = \ell(u) u$ for a linear form $\ell$, yielding either no nonzero zeros ($\ell \equiv 0$) or the line of zeros $1 + \ell(u) = 0$.

Each projective root $\mathbb{R} p$ gives at most one nonzero equilibrium (since $t Ap + t^2 Q(p) = 0$ with $Ap \ne 0$ has at most one nonzero root $t$). Thus there are at most $3$ nonzero equilibria. At any nonzero equilibrium $p$ with singular $DF(p)$, differentiate $C$ in a direction $w$ independent of $p$: using $Q(p) = -Ap$,
$$DC(p)w = \det(Aw, -Ap) + \det(Ap, DQ(p)w) = \det(Ap, DF(p)w).$$
Since $DF(p)p = Ap + 2Q(p) = -Ap \ne 0$ and $\operatorname{rank} DF(p) = 1$, we have $\operatorname{im} DF(p) = \mathbb{R}(Ap)$, so $DC(p)w = 0$. By Euler's identity $DC(p)p = 3 C(p) = 0$, so $DC(p) = 0$ and $\mathbb{R} p$ is a root of $C$ of multiplicity at least $2$. Therefore **$F$ has at most one nonzero singular equilibrium**.

- If $F$ has a nonzero singular equilibrium $p \in D$ with eigenvalues $\tau > 0$ and $\lambda = 0$, choose **reverse time**. (Its reverse eigenvalues are $-\tau < 0$ and $0$, so $\alpha(-DF(p)) = 0 \le e$.) If $p \in S^1$ with limiting center graph tangent to $S^1$, apply the shrinking-ball cover of Section 6.3 at $p$; otherwise no patch is needed at $p$. No other nonzero singular equilibrium exists.
- Otherwise, choose **forward time**. (No nonzero singular equilibrium has a positive eigenvalue; all nonsingular positive equilibria are sources or saddles, covered by fixed patches.)

### Case 3: Image of $F$ spans $\mathbb{R}^2$, with an affine line $L$ of zeros

Factor $F = \ell B$ with $\ell$ affine vanishing on $L$ and $B$ an affine vector field. Off $L$, any zero $q$ of $B$ must be nondegenerate (if $B(q) = 0$ and $\det DB = 0$, then $\operatorname{im} F \subset \operatorname{im} B = \operatorname{im} DB$ has dimension at most $1$, contradicting full span), so $B$ has at most one zero. Any nonzero zero $q \in D$ of $B$ is a nonsingular equilibrium of $F$ and therefore lies on $S^1$ (not a sink, by Section 6.1): if it is a source or saddle it is covered by a fixed patch, while if it has purely imaginary eigenvalues ($\pm i\omega$) it needs no patch ($\alpha(\pm DF(q)) = 0 \le e$, with Corollary 4.2 ruling out exponentially small speeds). (When $0 \notin L$, this unique zero is $0$ itself, so $F$ has no nonzero zero off $L$.) On $L$, the eigenvalues of $DF$ are $0$ and the affine function $\tau = \nabla \ell \cdot B$.

- **Subcase 3a: $L \cap D^\circ = \emptyset$.** Choose **forward time**. If $L$ is tangent to $S^1$ at a point $p$ with $\tau(p) > 0$, the limiting center graph of Lemma 6.1 is the line $L$ itself, which lies strictly outside $D$ on both sides; apply the fixed exterior patch of Section 6.3 (with its smooth exterior cutoff $\theta(x)$).
- **Subcase 3b: $L$ crosses $D^\circ$ and $\tau \le 0$ on $L \cap D$.** Choose **forward time**. No point on $L \cap D$ has a positive eigenvalue.
- **Subcase 3c: $L$ crosses $D^\circ$ and $\tau \ge 0$ on $L \cap D$ (positive somewhere).** Choose **reverse time**. Every point on $L \cap D$ has reverse eigenvalues $0$ and $-\tau \le 0$, so $\alpha(-DF) = 0 \le e$. At any endpoint in $L \cap S^1$ with $\tau > 0$, the center direction (along $L$) is transverse to $S^1$, so Lemma 6.2 rules out exponentially small speeds; at an endpoint with $\tau = 0$, Corollary 4.2 rules them out.
- **Subcase 3d: $L$ crosses $D^\circ$ and $\tau$ changes sign strictly inside $L \cap D^\circ$.**
  - *If $0 \in L$:* Choose **reverse time**. Then $L$ is a diameter (hence transverse to $S^1$ at both endpoints), $\tau(0) \le 0$ (since $\alpha(DF(0)) \le 0$), and $B(0) = 0$ is not required. On each ray from $0$ where the compact target segment $I_{\mathrm{tgt}} = \{z \in L \cap D : \tau(z) \le -e,\ |z| \ge r/2\}$ is nonempty, cover it by an attracting tube patch of Section 7 with $s$ increasing away from $0$, taking $I_{\mathrm{seg}}$ slightly larger than $I_{\mathrm{tgt}}$ (with low endpoint $5r/12 \in (r/3, \sqrt{(r/2)^2 - (r/12)^2})$, so $I_{\mathrm{tgt}}$ lies in the relative interior of $I_{\mathrm{seg}}$ and the low-end cutoff on $r/4 \le s \le r/3$ is identically $1$ on a neighborhood of $I_{\mathrm{seg}}$; with $w < r/12$, cutoff errors stay in $|z| < r/2$ and vanish on $|z| \le r/8$).
    - If $\tau < 0$ at the ray's boundary endpoint on $S^1$, extend the high endpoint of $I_{\mathrm{seg}}$ slightly beyond $D$ (keeping $\tau < 0$ on $I_{\mathrm{ext}}$) and close it with the exterior $s$-cutoff of Section 7, with no step needed. (In particular, if $\tau(0) = 0$, then on the negative ray $\tau(z) < 0$ up to $S^1$ and $|\tau(z)| \le |z|$ on $D$ since $|\tau(z)| \le \|DF(z)\| \le 1$, so $\tau \le -e$ automatically implies $|z| \ge e > r/2$.)
    - If instead $\tau$ vanishes at an interior point $s_* \in (0, 1]$ on the ray, then necessarily $\tau(0) < 0$, and the point $s_e = s_*(1 - e/|\tau(0)|)$ where $\tau(s_e) = -e$ satisfies $r/2 < s_e < s_* \le 1$ by the smallness condition on $e$ in Section 9, step 4 (and also whenever the target segment $\{|z| \ge r/2,\ \tau \le -e\}$ is nonempty, since $\tau$ is strictly increasing along the ray), so there is an open interval $(s_e, s_*) \subset D^\circ$ where $\tau < 0$. Choose the step strip $J_{\mathrm{step}} \subset (s_e, s_*)$ and take the high endpoint of $I_{\mathrm{seg}}$ strictly inside $(s_e, \min J_{\mathrm{step}})$ (keeping $I_{\mathrm{seg}}$ strictly before $J_{\mathrm{step}}$ while covering $s_e$ in its interior). Along the normal nullcline $t = a_j(s)$ (which extends through $s = 0$ with $a_j(0) = 0$ because $\partial_t \dot{t}(0,0) \to \tau(0) < 0$), implicit differentiation gives $v_j(0) = 0$ and
      $$v_j'(0) = \partial_s \dot{s}(0) - \frac{\partial_s \dot{t}(0)}{\partial_t \dot{t}(0)}\partial_t \dot{s}(0) = \frac{\det Df_j(0)}{\partial_t \dot{t}(0)} < 0,$$
      since $Df_j(0)$ is Hurwitz ($\det Df_j(0) > 0$) and $\partial_t \dot{t}(0) < 0$. Because $f_j$ has no nonzero zero in $D^\circ$, $v_j(s)$ cannot vanish on $(0, s_*)$ for late $j$, so $v_j(s) < 0$ throughout $J_{\mathrm{step}}$.
  - *If $0 \notin L$:* Since $F(0) = 0$ and $\ell(0) \ne 0$, we have $B(0) = 0$, so $B$ is linear and invertible (by full span). Take an oriented orthonormal frame $(e_u, e_t)$ with $L = \{t = t_0\}$, $\ell(z) = \kappa(t - t_0)$ with $\kappa > 0$, and coordinate $u$ along $L$ oriented so that $\tau(u) = \kappa(e_t \cdot B(u e_u + t_0 e_t))$ is strictly increasing across the fold $u_0 \in L \cap D^\circ$ where $\tau(u_0) = 0$. Fix two compact interior test strips $J_- \subset \{u \in L \cap D^\circ : -e < \tau(u) < 0\}$ and $J_+ \subset \{u \in L \cap D^\circ : 0 < \tau(u) < e\}$ separating the fold $u_0$ from the target segments $\{\tau \le -e\} \cap D$ and $\{\tau \ge e\} \cap D$ (if nonempty).

    We prove that the forward drifts $w_j(u) = e_u \cdot f_j(u, a_j(u))$ on the normal nullclines $t = a_j(u)$ have **opposite signs** on $J_-$ and $J_+$ for all late $j$. Let $I \subset L \cap D^\circ$ be a compact segment containing $J_-, u_0, J_+$. Since $0 \notin L$ and $B$ is invertible, $B \ne 0$ on $I$. For $g_j(u, t) := B(z) \cdot f_j(z)$, the limit is $g(u, t) = \kappa(t - t_0)|B(z)|^2$, so $\partial_t g(u, t_0) = \kappa |B(u, t_0)|^2 > 0$ uniformly on $I$. By the implicit function theorem, for all late $j$ there is a smooth graph $t = \gamma_j(u)$ on $I$ converging in $C^1$ to $t_0$ such that $B \cdot f_j = 0$ on $z_\gamma(u) = (u, \gamma_j(u)) \in D^\circ$. Since $f_j \ne 0$ and $B \ne 0$ and $B \perp f_j$ on $z_\gamma(I)$, $\det(B, f_j)(z_\gamma(u))$ has a constant strict sign $\sigma_j \in \{+1, -1\}$ on $I$.

    At any $u \in J_- \cup J_+$, on the normal nullcline $z_a(u) = (u, a_j(u))$ we have $f_j(z_a) = w_j(u) e_u$, so $|g_j(u, a_j(u))| = |w_j(u)| |B(z_a)\cdot e_u| = O(|w_j(u)|)$. Since $\partial_t g_j \ge c_1 > 0$ uniformly, $|\gamma_j(u) - a_j(u)| = O(|w_j(u)|)$. Because $\det(B, F) = \ell \det(B, B) \equiv 0$, we have $\det(B, f_j) \to 0$ in $C^1$, so $\sup |\partial_t \det(B, f_j)| = o(1)$. Therefore
    $$\det(B, f_j)(z_\gamma) = \det(B(z_a), w_j(u) e_u) + o(|w_j(u)|) = w_j(u)\bigl(-\tau(u)/\kappa + o(1)\bigr) + o(|w_j(u)|),$$
    using $\det(B(u, t_0), e_u) = -e_t \cdot B(u, t_0) = -\tau(u)/\kappa$. Since $|\tau(u)|$ is bounded below on $J_- \cup J_+$ and $w_j(u) \ne 0$, we get $\sigma_j = -\operatorname{sgn}(w_j(u))\operatorname{sgn}(\tau(u))$ uniformly on $J_- \cup J_+$ for all late $j$.

    Pass to a subsequence on which $\sigma_j = \sigma \in \{+1, -1\}$ is constant:
    - If $\sigma = -1$, then $w_j < 0$ on $J_-$ (pointing away from $u_0$). Choose **reverse time**, and if $\{\tau \le -e\} \cap D \ne \emptyset$, cover it by an attracting tube of Section 7 with $s = u$ (increasing toward $u_0$), tube half-width $w < \operatorname{dist}(0, L)/4$, step strip $J_{\mathrm{step}} = J_-$ (where auxiliary drift is $+w_j < 0$), and $I_{\mathrm{seg}}$ slightly larger than the target segment: low endpoint slightly beyond $D$ (closed with the exterior $s$-cutoff of Section 7, keeping $\tau < 0$ on $I_{\mathrm{ext}}$) and high endpoint strictly between the target's $\tau = -e$ endpoint and $\min J_-$ (in coordinate $s = u$).
    - If $\sigma = +1$, then $w_j < 0$ on $J_+$ (pointing toward $u_0$). Choose **forward time**, and if $\{\tau \ge e\} \cap D \ne \emptyset$, cover it by a repelling tube of Section 7 (auxiliary field $-f_j$) with $s = -u$ (increasing from the positive disk endpoint toward $u_0$), tube half-width $w < \operatorname{dist}(0, L)/4$, step strip $J_{\mathrm{step}} = J_+$ (where auxiliary drift is $ds/dt = -(-w_j) = w_j < 0$), and $I_{\mathrm{seg}}$ slightly larger than the target segment: low endpoint slightly beyond $D$ (closed with the exterior $s$-cutoff of Section 7, keeping $\tau > 0$ on $I_{\mathrm{ext}}$) and high endpoint strictly between the target's $\tau = e$ endpoint and $\min(-J_+)$ (in coordinate $s = -u$).

This exhausts all cases. Notice that inner cutoff errors occur **only** in the reverse choice for Subcase 3d with $0 \in L$, and negative patch values occur **only** in the reverse choice for Subcase 3d (attracting tubes with $\tau < 0$, whether $0 \in L$ or $0 \notin L$).

**Lemma 8.1 (Speed lower bound off inner patch neighborhoods).** *In every case above, on any fixed compact annulus $\{z \in D : r_0 \le |z| \le 1\}$ ($r_0 > 0$) minus the union of the inner neighborhoods of the boundary point patches (fixed small balls for fixed patches; balls $B(z_{i,j}, \rho_j/3)$ for any shrinking-ball cover), we have $|f_j(z)| \ge 1/S$. In particular, for the reverse choice, setting $E_j$ to be the intersection of $S^1$ with the union of the inner boundary point patch neighborhoods yields $|f_j(z)| \ge m_j \ge 1/S$ on $S^1 \setminus E_j$.*

*Proof.* If not, there exist $\alpha > 0$, a subsequence, and points $z_j$ in the specified set with $|f_j(z_j)| \le e^{-\alpha X_j}$. Passing to a further subsequence, $z_j \to q \in D \setminus \{0\}$ with $F(q) = 0$. If $\alpha(DF(q)) \le 0$, Corollary 4.2 gives a contradiction. Otherwise $q$ is either covered by a fixed inner ball (impossible), or is an interior or transverse-center equilibrium (ruled out by Lemma 6.2), or is the unique isolated tangent center point in Case 2 (ruled out by the covering property of $\bigcup_i B(z_{i,j}, \rho_j/3)$ proved in Section 6.3). $\square$

---

## 9. Origin patch and diagonal assembly

We finalize the parameter order (with **zero circularity**) along our putative counterexample sequence with exponent $c > 0$:

1. Fix $K > 1, R > 0, c > 0$, and pass to the coefficientwise convergent subsequence $f_j \to F$.
2. Fix $b > 0$ small enough that $12 b C_+ < c/2$ (recall $C_+ = \log(4K)$).
3. Since $\alpha(DF(0)) \le 0$, the matrix $DF(0) - \frac{b}{2} I$ is Hurwitz. Fix a positive definite symmetric matrix $M_{\mathrm{orig}}$ solving
   $$(DF(0) - \tfrac{b}{2} I)^T M_{\mathrm{orig}} + M_{\mathrm{orig}} (DF(0) - \tfrac{b}{2} I) = -I,$$
   so that $DF(0)^T M_{\mathrm{orig}} + M_{\mathrm{orig}} DF(0) \le b M_{\mathrm{orig}}$.
4. Fix $e > 0$ small enough that:
   - $12 e C_- < c/2$, where $C_- = 2\log(16 K^2/e)$ (possible since $\lim_{e\downarrow 0} e\log(1/e) = 0$),
   - $K e < 1$ (so $B_{Ke} \subset D^\circ$, and in particular $e < 1$ and $r = e/(4K) < 1/2$),
   - if $F$ falls in Case 3 with a line of zeros $L$ such that $0 \notin L$, then $r < \operatorname{dist}(0, L)/2$ ($F$ and $L$ are already fixed in step 1, so there is no circularity),
   - if $F$ falls in Case 3 with $0 \in L$, $\tau(0) < 0$, and $\tau$ vanishes at a point $s_* \in (0, 1]$ along a ray of $L$ from $0$, then $e < \min(|\tau(0)|/2,\ 2K s_*)$, so that $s_e = s_*(1 - e/|\tau(0)|)$ satisfies $s_e > s_*/2 > r > r/2$ (again $F, L, \tau, s_*$ are fixed in step 1, so there is no circularity),
   - $\frac{C_+ e^2}{16} < \frac{1}{4}\log(3/2)$,
   - for all late $j$ and all $|w| \le K e$, $Df_j(w)^T M_{\mathrm{orig}} + M_{\mathrm{orig}} Df_j(w) \le 2 b M_{\mathrm{orig}}$ (by continuity of $DF$ and $C^1$ convergence $f_j \to F$).
5. With $K, c, F, b, e$ now fixed, apply Section 8 (passing to a subsequence for the sign $\sigma$ if in Subcase 3d with $0 \notin L$) to fix the time direction and construct all outer patches (Sections 6–7). Let $P$ be the sum of all outer patches.

### 9.1. Origin patch for the reverse choice

In the reverse choice, fix a smooth function $g_0 : \mathbb{R}^2 \to [0, 1]$ with $g_0(w) = 0$ for $|w| \le e/4$ and $g_0(w) = 1$ for $|w| \ge e/2$. For $|z| \le e$, define
$$W_0(z) = \int_0^{C_+ X} \left(\frac{|\phi_t(z)|^2}{X} + g_0(\phi_t(z))\right) dt.$$
- *Decrease:* Since $|\phi_{C_+ X}(z)| \le K e^{-C_+} |z| = |z|/4 \le e/4$, we have $g_0(\phi_{C_+ X}(z)) = 0$ and
  $$\mathcal{L}_{f_j} W_0(z) = -\frac{|z|^2}{X} - g_0(z) + \frac{|\phi_{C_+ X}(z)|^2}{X} \le -\frac{15}{16}\frac{|z|^2}{X} - g_0(z) \le -\frac{|z|^2}{2X}.$$
- *Upper bound on $|z| \le r$:* For all $t \ge 0$, $|\phi_t(z)| \le K|z| \le Kr = e/4$, so $g_0(\phi_t(z)) \equiv 0$ and $W_0(z) \le K^2 C_+ |z|^2 \le \frac{C_+ e^2}{16} < \frac{1}{4}\log(3/2)$.
- *Lower bound on $3e/4 \le |z| \le e$:* For every $t \ge 0$, $|\phi_t(z)| \le K|z| \le Ke < 1$ (by step 4), so the trajectory stays in $B_{Ke} \subset D^\circ$ where $|f_j(w)| \le |w|$. Grönwall gives $|\phi_t(z)| \ge e^{-t}|z| \ge e/2$ for all $t \in [0, \log(3/2)]$, so $g_0(\phi_t(z)) = 1$ on $[0, \log(3/2)]$ and $W_0(z) \ge \log(3/2)$ (for large $j$ with $C_+ X \ge \log(3/2)$).
- *Saturation:* Pick a fixed smooth nondecreasing function $\sigma_{\mathrm{sat}}$ with $\sigma_{\mathrm{sat}}(s) = s$ for $s \le \frac{1}{2}\log(3/2)$, $0 \le \sigma_{\mathrm{sat}}'(s) \le 1$, and $\sigma_{\mathrm{sat}}(s) = c_{\mathrm{sat}} > 0$ constant for $s \ge \frac{3}{4}\log(3/2)$. Set $P_0(z) = \sigma_{\mathrm{sat}}(W_0(z))$ on $|z| \le e$ and $P_0(z) = c_{\mathrm{sat}}$ for $|z| > e$. Then $P_0 \in C^6([-2,2]^2)$ satisfies $P_0(0) = 0$, $\nabla P_0(0) = 0$, $P_0 \ge 0$, $-\mathcal{L}_{f_j} P_0 \ge 0$ on $D$, $-\mathcal{L}_{f_j} P_0 \ge |z|^2/(2X)$ on $|z| \le r$, and $P_0(z) \ge c_0 |z|^2 / X$ on $D$ (integrating $|\phi_t(z)|^2/X \ge e^{-2t}|z|^2/X$ over $t \in [0, 1]$ on $|z| \le e$, and using $P_0 = c_{\mathrm{sat}}$ on $|z| \ge e$).
- *$C^6$ norm:* Along any trajectory from $|z| \le e$, $|\phi_t(z)| \le Ke < 1$ for all $t \ge 0$ (so the trajectory exists in $B_{Ke} \subset D^\circ$ by step 4). By choice of $e$ in step 4, any solution $v' = Df_j(\phi_t(z)) v$ satisfies $\frac{d}{dt}(v^T M_{\mathrm{orig}} v) \le 2b (v^T M_{\mathrm{orig}} v)$, so $\|D\phi_{t-s}(\phi_s(z))\| \le C_b e^{b(t-s)}$. The same variation-of-constants induction as in Proposition 5.3 yields $\|D^m \phi_t(z)\| \le C_m (1+t)^{p_m} e^{m b t}$ for $1 \le m \le 6$, hence $\|W_0\|_{C^6(|z|\le e)} \le S e^{6 b C_+ X}$. Since $\sigma_{\mathrm{sat}}$ is fixed smooth and orders add in Faà di Bruno,
  $$\|P_0\|_{C^6([-2,2]^2)} \le S e^{6 b C_+ X}. \tag{9}$$

### 9.2. Nested neighborhoods, cutoffs, and assembly

For each outer patch, choose three strictly nested neighborhoods (inner $\Subset$ middle $\Subset$ largest) contained inside its strict region:
- For fixed point patches and compact tube target segments: fixed nested open sets with fixed positive gaps, with the inner open set containing the covered equilibrium or closed target segment including its endpoints (for tubes, the strict region contains an open neighborhood of the closed target segment because $I_{\mathrm{seg}}$ is chosen slightly larger in Sections 7–8).
- For shrinking-ball patches (Section 6.3): concentric Euclidean balls $B(z_{i,j}, \rho_j/3) \Subset B(z_{i,j}, \rho_j/2) \Subset B(z_{i,j}, 3\rho_j/4)$.
- For the reverse choice, also include three fixed concentric origin balls $B_{r_1} \Subset B_{r_2} \Subset B_{r_3}$ with $r/2 < r_1 < r_2 < r_3 < r$.

Note that every outer patch (including the Section 6.3 patches with exterior cutoff $\theta(x)$) belongs to $C^6([-2,2]^2)$ with $\|P\|_{C^6([-2,2]^2)} \le S$, and all outer patch supports stay outside $B_r$ (fixed point patches and shrinking-ball patches around $S^1$ lie in $\{1/2 < |z|^2 < 3/2\} \subset (-2, 2)^2 \setminus B_r$; for Case 3d with $0 \notin L$, $w < \operatorname{dist}(0, L)/4$ and $r < \operatorname{dist}(0, L)/2$ keep every tube in $|z| > \frac{3}{4}\operatorname{dist}(0, L) > r$), except any reverse-time attracting tubes for $0 \in L$, which vanish identically on $|z| \le r/8$.

Define $0 \le \zeta \le 1$ smooth as a product of cutoff factors (at most $S$ factors, each with $C^6$ norm $\le S$), equal to $0$ on the union of all middle neighborhoods and $1$ outside the union of all largest neighborhoods. Since the product rule of order $6$ sums at most $S^6$ terms, $\|\zeta\|_{C^6} \le S$.

Define $q_j \ge 0$ as a sum of bumps supported inside the middle neighborhoods (and extending across $S^1$), equal to the required height on slightly enlarged inner neighborhoods, plus an exterior cutoff equal to $0$ on $D$:
- **Forward choice:** bump height $X$, exterior cutoff constant equal to $X$ on $|z| \ge 1 + 1/X$.
- **Reverse choice:** let $E_j$ be the intersection of $S^1$ with the inner boundary point patch neighborhoods and let $m_j \ge 1/S$ be given by Lemma 8.1. Choose $h_j \in (0, (m_j/X)^{16}]$ with $1/h_j \le S$ and $h_j$ smaller than one-tenth of every inner-to-middle enlargement buffer (so $\operatorname{dist}(w, E_j) \le 4h_j$ keeps $w$ inside the enlarged inner neighborhoods where $q_j \ge X/h_j$). Use bump height $X/h_j$ and exterior cutoff constant equal to $X/h_j$ on $|z| \ge 1 + h_j$.

In both choices, all derivatives of order $\ge 1$ of $q_j$ vanish outside $B_2$ and $\|q_j\|_{C^6(\mathbb{R}^2)} \le S$, $\zeta q_j \equiv 0$ on $D$, and $q_j \to +\infty$ uniformly on compact subsets of $B_{K+2} \setminus D$ and on fixed open neighborhoods of every equilibrium in $D$ with $\alpha(DG(p)) > e$. Thus Proposition 5.3 applies.

Set $A = \zeta U$ (forward) or $A = -\zeta U$ (reverse). Because $\zeta q_j = 0$ on $D$ and $0 \le U \le T \le S$, the transport identity (6) gives
$$|\mathcal{L}_{f_j} A(z)| = |\mathcal{L}_{f_j} \zeta(z)| U(z) + \zeta(z) |g(z) - e^{-Q_T(z)} g(\Psi_{j,T}(z))| \le S \qquad (z \in D),$$
independent of the derivative-growth factor $e^{6eT}$.

We now assemble
$$W = \begin{cases} A + M P & \text{(forward choice)}, \\ A + M P + N P_0 & \text{(reverse choice)}, \end{cases}$$
choosing $M \ge 1$ first and (in reverse) $N \ge 1$ second, both bounded by $S$:

- **Transition regions** (inside some largest neighborhood, outside all middle neighborhoods, and with $|z| \ge r$ in reverse): every such point lies in the strict region of some outer patch, outside all inner patch neighborhoods, so by Lemma 8.1 and the patch margins, $-\mathcal{L}_{f_j} P \ge |f_j|^2/S_0 \ge 1/S_1$. Choose $M = \lceil 2 S_1 (S + 1) \rceil \le S$, giving $-\mathcal{L}_{f_j}(A + MP) \ge 1$ on all these transition regions.
- **Middle neighborhoods** (with $|z| \ge r$ in reverse): here $\zeta = 0$ and $\nabla \zeta = 0$, so $A = 0$, $\mathcal{L}_{f_j} A = 0$, and $-\mathcal{L}_{f_j} W \ge M (-\mathcal{L}_{f_j} P) \ge |f_j|^2 / S$.
- **Outside all largest neighborhoods** (with $|z| \ge r$ in reverse): here $\zeta = 1$ and $q_j = 0$, so $-\mathcal{L}_{f_j} A \ge |z|^2/2 \ge |f_j|^2/2$ (forward, using $|f_j(z)| \le |z|$ on $D$) or $-\mathcal{L}_{f_j} A \ge 1/2 \ge |f_j|^2/2$ (reverse, by Proposition 5.4), while $-\mathcal{L}_{f_j} P \ge 0$ and $-\mathcal{L}_{f_j} P_0 \ge 0$.
- **Reverse origin region ($|z| \le r$):**
  - On $|z| \le r/8$, $A \equiv 0$ and $P \equiv 0$, so $W = N P_0$ satisfies $W(0) = 0$, $\nabla W(0) = 0$, $W \ge c_0 |z|^2/X$, and $-\mathcal{L}_{f_j} W \ge N |z|^2/(2X) \ge |f_j|^2 / S$.
  - On $r/8 \le |z| \le r_2$, $A \equiv 0$ while $P$ may have $|P| \le S$ and $\mathcal{L}_{f_j} P \le S$ (from low-end tube cutoffs on $|z| < r/2$). On $r_2 \le |z| \le r$, $-\mathcal{L}_{f_j} P \ge 0$, $|P| \le S$, $|A| \le S$, and $|\mathcal{L}_{f_j} A| \le S$. Since $P_0 \ge c_0 (r/8)^2 / X$ and $-\mathcal{L}_{f_j} P_0 \ge (r/8)^2 / (2X)$ throughout $r/8 \le |z| \le r$, choosing $N \ge 1$ of size $\le S$ sufficiently large relative to $M, S, X, r$ yields both $W \ge \frac{N}{2} c_0 |z|^2 / X$ (on all of $r/8 \le |z| \le 1$, since $P_0 \ge c_0 |z|^2/X$ everywhere on $D$ and $A, MP$ are bounded by $S$) and $-\mathcal{L}_{f_j} W \ge \frac{N}{2} |z|^2 / (2X) \ge |f_j|^2 / S$ on $r/8 \le |z| \le r$.
- **Forward positivity:** In forward time, $A \ge 0$ and $P \ge 0$. Where $\zeta = 1$, $W \ge U \ge |z|^2/S$. Where $\zeta < 1$, the point lies in the largest neighborhood (inside the strict region) of some forward outer patch, where $P_k \ge 1/S$, so $W \ge P_k \ge 1/S \ge |z|^2/S$.

Therefore in both choices we have constructed $W \in C^6([-2,2]^2)$ with
$$W(0) = 0, \qquad \nabla W(0) = 0, \qquad W(z) \ge \frac{|z|^2}{S}, \qquad -\mathcal{L}_{f_j} W(z) \ge \frac{|f_j(z)|^2}{S} \qquad (z \in D),$$
and, by (5) and (9),
$$\|W\|_{C^6([-2,2]^2)} \le S e^{6 \max(e C_-,\ b C_+) X}.$$
Applying Lemma 4.3 yields a strict polynomial Lyapunov function $V$ for $f_j$ on $D$ (since $f_j$ has no nonzero zero in $D$) with
$$\log \deg V \le 12 \max(e C_-,\ b C_+) X + o(X).$$
By steps 2 and 4, $12 \max(e C_-, b C_+) < c/2$, so $\deg V < e^{cX}$ for all sufficiently large $j$, contradicting our hypothesis. Rescaling back to $B_R$ completes the proof of Theorem C1. $\square$

---

## 10. Extension to globally positive definite, radially unbounded certificates (Theorem C2)

*Proof of Theorem C2.* Suppose Theorem C2 fails for some fixed $K > 1$, $R > 0$, and $c > 0$. Take the same rescaled counterexample sequence $f_j \to F$ with $X = X_j \to \infty$, now assuming every globally positive definite, radially unbounded polynomial strictly decreasing on $D$ has degree $\ge e^{cX}$.

Set $\eta = \min(c, \log(8K)) / 8$, and choose $b, e > 0$ in Section 9 small enough that $12 \max(e C_-, b C_+) < \eta / 2$. Applying Lemma 4.3 with $\varepsilon_{\mathrm{corr}} = 1$ gives a polynomial $V$ of degree $d_V \le e^{\eta X}$ (for large $j$) satisfying $V(0) = 0$, $V(z) \ge |z|^2/S$, $-\mathcal{L}_{f_j} V(z) \ge |f_j(z)|^2/S$ on $D$, and $\|V\|_{C^1([-2,2]^2)} \le \|W\|_{C^1} + 1 \le e^{\eta X}$ (since $6 \max(eC_-, bC_+) < \eta/4 < \eta$).

With $T_0 = X\log(8K)$ and $a_+(z) = \max(0, \alpha(Df_j(z))) \le \|Df_j(z)\| \le 1$, Lemma 4.1(2) yields
$$-\mathcal{L}_{f_j} V(z) \ge \frac{|f_j(z)|^2}{S} \ge \frac{e^{-4 T_0}}{S'} |z|^2 \qquad (z \in D).$$
Set $\rho = \min\!\bigl(1/2,\ (2 S e^{\eta X})^{-1}\bigr)$, so $1/\rho \le 2 S e^{\eta X}$. For any $z$ with $1 \le |z| \le 1 + \rho$, comparing with $\hat{z} = z/|z| \in S^1$ gives
$$V(z) \ge V(\hat{z}) - \|V\|_{C^1} \rho \ge \frac{1}{S} - e^{\eta X} \rho \ge \frac{1}{2S} > 0.$$

To bound $V$ on $|z| = s > 1 + \rho$, take any unit vector $u \in S^1$ and consider the univariate polynomial $p(t) = V(tu)$ of degree at most $d_V$. On $[-1, 1]$, $|p(t)| \le \|V\|_{C^1} \le e^{\eta X}$. Interpolating $p$ at the $d_V + 1$ equally spaced nodes $t_k = -1 + 2k/d_V$ ($k = 0, \dots, d_V$) gives, for every $s \ge 1$ (since $|s - t_j| \le s + 1 \le 2s$ and $\prod_{j\ne k}|t_k - t_j| = (2/d_V)^{d_V} k!(d_V - k)!$),
$$|V(s u)| = |p(s)| \le e^{\eta X} (2s)^{d_V} \left(\frac{d_V}{2}\right)^{d_V} \frac{1}{d_V!} \sum_{k=0}^{d_V} \binom{d_V}{k} = e^{\eta X} \frac{d_V^{d_V}}{d_V!} (2s)^{d_V} \le e^{\eta X} (2 e_0 s)^{d_V},$$
where $e_0 = \exp(1)$ and we used $d_V^{d_V}/d_V! \le \sum_{m=0}^\infty d_V^m/m! = e_0^{d_V}$. (Note $d_V \ge 2$ since $V(0)=0$ and $V > 0$ off $0$.)

Define $\widetilde{V}(z) = V(z) + e^{-5 T_0} |z|^{2N}$, choosing an integer $N > d_V$ so that
$$e^{-5 T_0} (1+\rho)^{2N - d_V} \ge 2 e^{\eta X} (2 e_0)^{d_V}.$$
Using $\log(1+\rho) \ge \rho/2$ for $0 < \rho \le 1/2$, we may take
$$N = \left\lceil \frac{d_V}{2} + \frac{5 T_0 + \eta X + d_V \log(2 e_0) + \log 2}{\rho} \right\rceil + 1 \le S'' e^{2\eta X}.$$
Then:
- $\widetilde{V}(0) = 0$; on $0 < |z| \le 1 + \rho$, both terms are strictly positive; on $|z| = s > 1 + \rho$, $\widetilde{V}(z) \ge s^{d_V} e^{\eta X} (2 e_0)^{d_V} \to +\infty$ as $s \to \infty$.
- On $D$, since $|f_j(z)| \le |z|$ and $N \ge 1$, $|\mathcal{L}_{f_j}(e^{-5 T_0}|z|^{2N})| \le 2 N e^{-5 T_0} |z|^{2N} \le 2 N e^{-5 T_0} |z|^2$. Since $2\eta \le \frac{1}{4}\log(8K) < \log(8K)$, we have $2 N S' e^{-T_0} \le 2 S' S'' e^{(2\eta - \log(8K)) X} \to 0$, so $-\mathcal{L}_{f_j} \widetilde{V}(z) \ge \frac{e^{-4 T_0}}{2 S'} |z|^2 > 0$ on $D \setminus \{0\}$ for all late $j$.
- Finally, $\deg \widetilde{V} = 2N \le 2 S'' e^{2\eta X} < e^{3\eta X} < e^{cX}$ for large $j$, a contradiction. Rescaling back to $B_R$ finishes the proof. $\square$

---

## 11. Failure of unlocalized shortcuts and scope limitations

### 11.1. Why localization and attenuation are necessary

The uniform polynomial interior speed bound of Lemma 4.1(1) cannot be extended to the boundary by dropping $1 - |z|$, nor does the unattenuated forward squared-norm integral have subexponential $C^1$ norm even when $D$ is forward invariant.

Take $a = 1 + \delta$ with $\delta \downarrow 0$ and
$$\dot{x} = -x(a - x), \qquad \dot{y} = -y.$$
Here $L = \max_D \|Df\| = a + 2$, $D$ is forward invariant, and the exact flow from $(u, v)$ is $x(t) = u e^{-at} / (1 - u(1 - e^{-at})/a)$, $y(t) = v e^{-t}$. For $|u| \le 1$, $|x(t)| \le \min(1,\ a e^{-at}/\delta)|u|$. Setting $t_0 = \log(a/\delta)/a$ and $\lambda = \log(K)/t_0 \le 1$ (for small $\delta$), every trajectory obeys (1) with budget $X = (a+2)t_0 / \log K = \Theta(\log(1/\delta))$. Yet:
- at the boundary point $(1, 0)$, the normalized speed is $\delta/(a+2) = \exp(-\Omega(X))$, exponentially small in $X$;
- on the time interval $[t_0, t_0 + 1]$ (contained in the normalized horizon $C_+ X$), at $u = 1$ we have $x(t) = \Omega(1)$ and $\partial_u x(t) = e^{-at}/(1 - (1 - e^{-at})/a)^2 = \Omega(1/\delta)$, while $x(t) \partial_u x(t) \ge 0$ everywhere. Thus the initial $x$-derivative of the unattenuated integral $\int_0^T |\phi_t|^2\,dt$ at $(1, 0)$ is at least $c/\delta = \exp(\Omega(X))$.

(For this family, $V(z) = |z|^2$ is a degree-$2$ certificate; the obstruction is purely to unattenuated derivative bounds.)

Similarly, on the Theorem 1 family $f(z) = y(aI+J)z - \varepsilon z$ of Zhao, Zhao, and Gan (2026), the line of zeros $y = 0$ of the limiting field $y(aI+J)z$ has normal eigenvalue $x$ (perturbed normal eigenvalue $x - \varepsilon$) and perturbed tangential drift $-\varepsilon x < 0$ for $x > 0$, illustrating both the sign lemma of Section 8 and why a cutoff separating high-rate and zero-rate parts of a zero line cannot avoid the line itself.

### 11.2. Scope and open problems

- **Non-effectiveness.** Because compactness is applied to a putative counterexample sequence $\chi_j \to \infty$, the proof yields no explicit threshold $\chi_0(K, R, c)$ and no explicit rate $o(\chi)$ (e.g., whether $D^*_{2,2,R,K}(\chi)$ is polynomial in $\chi$ remains open).
- **No multiplier-degree bound.** Theorems C1 and C2 bound $\deg V$ itself, not the degree of Putinar/SOS multipliers certifying $-\mathcal{L}_f V > 0$ on $B_R \setminus \{0\}$.
- **Verification status.** This is a written analytic proof accompanied by auxiliary Python checks of algebraic identities and concrete witnesses (`verification/check_witnesses.py`). It has no Lean 4 formalization and has not yet undergone human peer review.
- **Authorship disclosure.** Drafted and revised with AI research assistance (OpenAI reasoning model for the source mathematical proof; Google Gemini model for independent audit, exposition hardening, and auxiliary witness verification).

---

## References

- Ahmadi, A. A., and Parrilo, P. A. (2013). *Stability of polynomial differential equations: Complexity and converse Lyapunov questions.* arXiv:1308.6833.
- Ahmadi, A. A., Krstić, M., and Parrilo, P. A. (2011). *A globally asymptotically stable polynomial vector field with no polynomial Lyapunov function.* In 50th IEEE CDC-ECC, pp. 7579–7580.
- Gasanov, M. V. (2026). *Converse Lyapunov theorems for planar singularities and two oscillatory modes.* arXiv:2612.28914v1 (published 2026-12-17).
- Liu, J., and Fitzsimmons, M. (2026). *A globally asymptotically stable planar homogeneous polynomial vector field with no polynomial Lyapunov function.* arXiv:2607.16171v1 (published 2026-07-17).
- Peet, M. M. (2009). *Exponentially stable nonlinear systems have polynomial Lyapunov functions on bounded regions.* IEEE Trans. Automat. Control, 54(5):979–987. doi:10.1109/TAC.2009.2017116.
- Peet, M. M., and Papachristodoulou, A. (2012). *A converse sum of squares Lyapunov result with a degree bound.* IEEE Trans. Automat. Control, 57(9):2281–2293. doi:10.1109/TAC.2012.2190163.
- Zhao, Y., Zhao, T., and Gan, T. (2026). *Limits of polynomial converse Lyapunov theory: Global nonexistence and exponential degree complexity.* arXiv:2612.03890v1 (published 2026-12-02).
