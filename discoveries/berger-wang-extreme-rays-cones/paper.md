# An Exact Extreme-Ray Dichotomy for the Nonlinear Berger–Wang Formula on Finite-Dimensional Cones

**Abstract.** We refute the general Berger–Wang equality $J(\mathcal{A}) = \sup_{m\ge 1}\sup_{g\in\mathcal{A}^m} r(g)^{1/m}$ for bounded equicontinuous families of continuous, positively homogeneous, order-preserving self-maps on some nonpolyhedral finite-dimensional cones, and we establish an exact classification of the cones on which the equality holds universally. First, on every standard closed Lorentz cone $L_d = \{(T,z)\in\mathbb{R}\times\mathbb{R}^{d-1}: T \ge |z|\}$ with $d \ge 3$ (ambient norm $\|(T,z)\| = \max(|T|,|z|)$), we construct two continuous, positively homogeneous (degree $1$), order-preserving self-maps of norm at most $1$ satisfying $J \ge 2^{-12}$ and $\sup_{m\ge 1}\sup_{g\in\mathcal{A}^m} r(g)^{1/m} \le 2^{-39}$, with arbitrary separation ($J \to 1$, $P \le 2h \to 0$) across a two-parameter family (and identical radii for infinite families obtained by adjoining positive scalar multiples in $(0,1]$). Second, for every nonzero closed convex pointed cone $K$ in a finite-dimensional real normed space $X$, the equality holds for every nonempty bounded equicontinuous family $\mathcal{A}$ of continuous, positively homogeneous, order-preserving self-maps of $K$ if and only if $K$ has at most countably many extreme rays; whenever $K$ has uncountably many extreme rays, two maps suffice for failure, achieving $(1-\eta)e^{-3t} \le J \le 1$ and $P \le 2\eta$ for any $0 < \eta < 1/4$ and $t > 0$ (with $\|f_i\|_M \le 1$ in the mass norm induced by a strictly positive linear functional $M$). Third, on every nonzero finite-dimensional closed convex pointed cone $K$, $P(\mathcal{A}) = 0$ forces $J(\mathcal{A}) = 0$ (including infinite families, without assuming continuity of $r$), and in the uncountable case the attainable pairs $(J,P)$ are precisely $(0,0)$ and all $0 < P \le J < \infty$, each realized using at most two maps.

---

## 1. Context and Prior Position

The classical Berger–Wang formula (Berger and Wang, *Linear Algebra Appl.* 166, 1992, 21–27) equates the joint spectral radius and the generalized spectral radius for bounded sets of matrices. Lins and Peperko (*The Berger-Wang formula for order-preserving homogeneous maps on cones*, arXiv:2509.02787v1, 2025-09-02; *Linear Algebra Appl.* 753, 2027, 82–104, online Aug 2026) extended this equality to bounded equicontinuous families of continuous, positively homogeneous (degree $1$), order-preserving self-maps on closed polyhedral cones in finite dimension (Theorem 2.1), and on solid closed cones under a primitivity hypothesis (Corollary 4.6); they also showed that dropping equicontinuity breaks equality even on $\mathbb{R}_{\ge 0}^2$ (Example 2.7), and explicitly asked in Question 2.10 whether the Berger–Wang formula holds on nonpolyhedral finite-dimensional closed cones assuming only that the family is bounded and equicontinuous. Relatedly, Deidda, Guglielmi, and Tudisco (*Nonlinear Joint Spectral Radius*, arXiv:2507.11314v1, 2025-07-15) established equality under an interior-eigenvector hypothesis (Corollary 5.22) and likewise noted that whether equicontinuity alone suffices remains open. In nonlinear Perron–Frobenius theory, Lemmens and Nussbaum (*Continuity of the cone spectral radius*, arXiv:1107.4532v2, *Proc. Amer. Math. Soc.* 141(8), 2013, 2741–2754) proved continuity of the cone spectral radius at any continuous order-preserving homogeneous map with at most countable cone spectrum (Theorem 2.5) and showed that on a finite-dimensional polyhedral cone every such map has a finite cone spectrum (at most $m-1$ elements for $m$ faces), whereas nonpolyhedral cones admit maps with countably infinite cone spectra; more recently, Lu and Zhang (*Continuity of the cone spectral radius in finite dimensions and on Banach lattices*, arXiv:2612.41643v1, 2026-12-25) proved continuity of the cone spectral radius on all finite-dimensional closed cones (Theorem A; statement inspected, proof not re-verified here, and their paper does not address the Berger–Wang formula). Together, Lemmens–Nussbaum Theorem 2.5 and Lu–Zhang Theorem A already cover the continuity step inside Part A of Theorem C2.

Question 2.10 of Lins and Peperko was left open by these positive results. A literature search dated 2027-01-01 found no published counterexample or countable-extreme-ray characterization resolving the bounded equicontinuous, nonprimitive regime on nonpolyhedral cones. (The full text of the August 2026 journal revision of Lins and Peperko, doi:10.1016/j.laa.2026.08.025, was paywalled and not inspected; priority is therefore stated provisionally.)

---

## 2. Definitions and Notation

Let $X$ be a finite-dimensional real normed space and let $K \subseteq X$ be a nonzero closed convex pointed cone ($K + K \subseteq K$, $tK \subseteq K$ for $t \ge 0$, $K \cap (-K) = \{0\}$). Write $x \le_K y$ (or $x \le y$) for $y - x \in K$.

Let $\mathcal{A}$ be a nonempty family of continuous maps $f : K \to K$ that are:
- **positively homogeneous of degree $1$:** $f(tx) = tf(x)$ for all $t \ge 0$ and $x \in K$;
- **order-preserving:** $f(x) \le_K f(y)$ whenever $x, y \in K$ satisfy $x \le_K y$;
- **bounded:** $\sup_{f\in\mathcal{A}} \|f\|_K < \infty$, where $\|g\|_K = \sup\{\|g(x)\| : x \in K,\, \|x\| = 1\}$;
- **equicontinuous on $K$:** for every $x \in K$ and $\varepsilon > 0$ there exists $\delta > 0$ such that $\|f(y) - f(x)\| < \varepsilon$ for all $f \in \mathcal{A}$ and $y \in K$ with $\|y - x\| < \delta$.

For each integer $m \ge 1$, let $\mathcal{A}^m$ denote the set of all $m$-fold compositions $f_{i_m} \circ \cdots \circ f_{i_1}$ with $f_{i_j} \in \mathcal{A}$ (repetition allowed). Define the cone spectral radius of a map $g$, the joint spectral radius $J(\mathcal{A})$, and the generalized (periodic) spectral radius $P(\mathcal{A})$ by
$$
r(g) = \lim_{k\to\infty} \|g^k\|_K^{1/k}, \qquad
J(\mathcal{A}) = \lim_{m\to\infty} \sup_{g\in\mathcal{A}^m} \|g\|_K^{1/m}, \qquad
P(\mathcal{A}) = \sup_{m\ge 1} \sup_{g\in\mathcal{A}^m} r(g)^{1/m}.
$$
Homogeneity implies $\|g_1 g_2\|_K \le \|g_1\|_K \|g_2\|_K$. Thus the sequences $m \mapsto \sup_{g\in\mathcal{A}^m}\|g\|_K$ and $k \mapsto \|g^k\|_K$ are submultiplicative, so both limits exist by subadditivity of the logarithm (and equal their respective infima $\inf_{m\ge 1} (\cdot)^{1/m}$), with value $0$ if any term vanishes. All three quantities $r(g)$, $J(\mathcal{A})$, and $P(\mathcal{A})$ are independent of the choice of equivalent norm on $\operatorname{span}(K)$, and boundedness and equicontinuity are likewise invariant under equivalent norms.

For any $m \ge 1$, $g \in \mathcal{A}^m$, and $k \ge 1$, we have $\|g^k\|_K \le \sup_{w\in\mathcal{A}^{km}} \|w\|_K$. Taking $(km)$-th roots and letting $k \to \infty$ gives $r(g)^{1/m} \le J(\mathcal{A})$, and hence
$$
P(\mathcal{A}) \le J(\mathcal{A}).
$$
In particular, $J(\mathcal{A}) = 0$ always implies $P(\mathcal{A}) = J(\mathcal{A}) = 0$.

Unless stated otherwise, $\log$ denotes the natural logarithm.

---

## 3. Main Results

### C1

**Theorem C1 (Explicit Lorentz counterexample).** For every integer $d \ge 3$, let $K = \{(T,z) \in \mathbb{R} \times \mathbb{R}^{d-1} : T \ge |z|\}$ be the standard closed Lorentz cone with Euclidean spatial norm $|\cdot|$ and ambient norm $\|(T,z)\| = \max(|T|,|z|)$. For any parameters $0 < h \le 1/16$ and $0 < c \le 1/2$, there exists a pair $\mathcal{A} = \{f_0, f_1\}$ of continuous, positively homogeneous (degree $1$), order-preserving self-maps of $K$ with $\|f_i\|_K \le 1$ (hence finite, bounded, equicontinuous, and nonprimitive) such that
$$
P(\mathcal{A}) \le 2h, \qquad
-\log J(\mathcal{A}) \le -\log(1-h) + \sum_{r\ge 0} 2^{-r} \log\!\Big(1 + c\big(\log 64 + 2(N_r - 1)\log(1/h)\big)\Big),
$$
where $N_r = (r+1)(2^{r+1}+1)$. In particular:
1. Choosing $h = 2^{-40}$ and $c = 1/2$ yields $J(\mathcal{A}) \ge 2^{-12}$ and $P(\mathcal{A}) \le 2^{-39}$, refuting the universal Berger–Wang equality on every $L_d$ ($d \ge 3$).
2. Choosing $h = 2^{-k}$ and $c = k^{-2}$ for $k \ge 4$ yields $P(\mathcal{A}) \le 2^{1-k} \to 0$ and $J(\mathcal{A}) \to 1$ as $k \to \infty$.
3. Adjoining $\{t f_i : 0 < t \le 1,\, i \in \{0,1\}\}$ produces an infinite bounded equicontinuous family with identical $J$ and $P$.

### C2

**Theorem C2 (Exact extreme-ray dichotomy).** Let $K$ be a nonzero closed convex pointed cone in a finite-dimensional real normed space $X$. The Berger–Wang equality
$$
J(\mathcal{A}) = P(\mathcal{A})
$$
holds for every nonempty bounded equicontinuous family $\mathcal{A}$ of continuous, positively homogeneous (degree $1$), order-preserving self-maps of $K$ if and only if $K$ has at most countably many extreme rays.

Whenever $K$ has uncountably many extreme rays, two maps suffice for failure: given any $0 < \eta < 1/4$ and $t > 0$, there exists a pair $\mathcal{A} = \{f_0, f_1\}$ of continuous, positively homogeneous, order-preserving self-maps of $K$ satisfying $\|f_i\|_M \le 1$ (in the norm induced by a linear functional $M$ strictly positive on $K \setminus \{0\}$),
$$
(1-\eta)e^{-3t} \le J(\mathcal{A}) \le 1, \qquad \text{and} \qquad P(\mathcal{A}) \le 2\eta.
$$
Because $J$ and $P$ are norm-independent, these spectral bounds hold for every norm on $X$. Note that nonpolyhedral cones with countably infinitely many extreme rays exist already in $\mathbb{R}^3$ (for example, $\operatorname{cone}(\{(1,1,0)\} \cup \{(1,\cos(1/n),\sin(1/n)) : n \ge 1\})$), strictly separating Theorem C2 from the polyhedral case.

### C3

**Theorem C3 (Zero-radius equivalence and exact attainable rate pairs).** Let $K$ be a nonzero closed convex pointed cone in a finite-dimensional real normed space $X$.
1. For every nonempty bounded equicontinuous family $\mathcal{A}$ of continuous, positively homogeneous (degree $1$), order-preserving self-maps of $K$ (including infinite families, without assuming continuity of $r$), $P(\mathcal{A}) = 0$ implies $J(\mathcal{A}) = 0$.
2. When $K$ has uncountably many extreme rays, the set of attainable pairs $(J(\mathcal{A}), P(\mathcal{A}))$ over such families is precisely
   $$
   \{(0,0)\} \cup \{(j,p) \in \mathbb{R}^2 : 0 < p \le j < \infty\},
   $$
   and every attainable pair is realized by a family of at most two maps.

---

## 4. Proofs

### 4.1 Proof of Theorem C1

The cone $K = \{(T,z) \in \mathbb{R}\times\mathbb{R}^{d-1} : T \ge |z|\}$ is solid, closed, convex, and pointed, with ambient norm $\|(T,z)\| = T$ on $K$. By strict convexity of the Euclidean unit ball, its extreme rays are generated by $(1,p)$ for $|p|=1$, so it has infinitely many extreme rays. Every nonzero point in $K$ has the unique representation $T(1,p)$ with $T > 0$ and $|p| \le 1$.

**Step 1: Symbolic coding and forbidden set.** Fix $0 < h \le 1/16$ and $0 < c \le 1/2$. Set $b_0 = 1/4$, $b_1 = 2/3$, $B_i(x) = b_i + hx$ ($i = 0,1$), and define
$$
E(t) = \big(t, \sqrt{1-t^2}, 0, \dots, 0\big) \in \mathbb{R}^{d-1}, \qquad P_i(p) = E(B_i(p_1)) \quad (|p| \le 1).
$$
For $x \in [-1,1]$, both $B_0(x) \in [1/4 - h, 1/4 + h]$ and $B_1(x) \in [2/3 - h, 2/3 + h]$ lie in $[0, 3/4]$. On $[0, 3/4]$, we have $|E'(t)| = (1-t^2)^{-1/2} \le 4/\sqrt{7} < 2$. Hence each $P_i$ maps the closed unit ball to the unit sphere and is $2h$-Lipschitz:
$$
|P_i(p') - P_i(p)| \le 2|B_i(p'_1) - B_i(p_1)| = 2h|p'_1 - p_1| \le 2h|p' - p|.
$$

For a one-sided binary string $s = s_1 s_2 \cdots \in \{0,1\}^{\mathbb{N}}$, define
$$
\pi(s) = \sum_{j\ge 1} h^{j-1} b_{s_j} \in [0, 3/4], \qquad q(s) = E(\pi(s)).
$$
Then $P_i(q(s)) = q(is)$ for $i = 0,1$. Note that $B_0([0,1]) = [1/4, 1/4+h]$ and $B_1([0,1]) = [2/3, 2/3+h]$ are separated by gap $5/12 - h > 1/4$. Consequently, if two strings $s, s'$ disagree at some position among the first $N$ (with first disagreement at $k \le N$), then
$$
|q(s) - q(s')| \ge |\pi(s) - \pi(s')| \ge h^{k-1}(5/12 - h) > h^{N-1}/4.
$$

Let $\mathcal{Z} \subseteq \{0,1\}^{\mathbb{N}}$ consist of the all-zero string $0^\infty$ together with all strings beginning with $0^r 1$ (for some $r \ge 0$) that contain no run of $r+1$ consecutive zeros anywhere. Any string outside $\mathcal{Z}$ violates this rule at a finite position, so $\{0,1\}^{\mathbb{N}} \setminus \mathcal{Z}$ is open and $\mathcal{Z}$ is compact. Therefore $F = q(\mathcal{Z})$ is compact by continuity of $q$. Moreover, every periodic binary string has a rotation belonging to $\mathcal{Z}$: this is immediate for $0^\infty$, and otherwise choose a rotation beginning with a longest run of zeros (which is followed by a $1$).

**Step 2: Definition of the maps.** For $|p| \le 1$, set
$$
V(p) = 1 - |p|^2, \qquad
u(p) = \min_{q \in F} \frac{1 - p\cdot q}{2} = \frac{V(p) + \operatorname{dist}(p,F)^2}{4},
$$
where the second equality uses $|q| = 1$ for $q \in F$. Both functions are continuous with values in $[0,1]$. Define
$$
a(p) = \frac{1-h}{1 - c\log u(p)} \quad (u(p) > 0), \qquad a(p) = 0 \quad (u(p) = 0).
$$
Since $u(p) \in (0,1]$ implies $-\log u(p) \ge 0$, we have $a(p) \in [0, 1-h]$, with $a(p) = 0$ if and only if $p \in F$, and $a$ is continuous on the closed unit ball (as $u \to 0^+$ forces $a \to 0$). Set $f_i(0) = 0$ and
$$
f_i\big(T(1,p)\big) = T\big(a(p) + hV(p),\; a(p)P_i(p)\big), \qquad i = 0,1.
$$
Because $|P_i(p)| = 1$ and $V(p) \ge 0$, the time coordinate satisfies $T a(p) \le T(a(p)+hV(p)) \le T((1-h)+h) = T$. Thus each $f_i$ maps $K$ into $K$ (preserving the interior), is positively homogeneous of degree $1$, has $\|f_i\|_K \le 1$, and is continuous on $K$ (continuity at $0$ follows from $\|f_i(x)\| \le \|x\|$). As a finite family of continuous maps, $\mathcal{A} = \{f_0, f_1\}$ is bounded and equicontinuous. It is nonprimitive because boundary extreme rays $(1,p)$ ($|p|=1$) map to $a(p)(1, P_i(p))$, which remain on the boundary or vanish.

**Step 3: Order preservation.** Let $x, y \in K$ with $x \le_K y$. If $x = 0$, then $f_i(0) = 0 \le_K f_i(y)$. Otherwise write $x = T(1,p)$ and $y = S(1,p')$ with $0 < T \le S$. If $T = S$, then $0 = S - T \ge |Sp' - Tp| = T|p' - p|$ forces $p' = p$, so $x = y$. Assume now $0 < T < S$ and put $\lambda = T/S \in (0,1)$. The inequality $S - T \ge |Sp' - Tp|$ divides by $S$ to give $|p' - \lambda p| \le 1 - \lambda$, so $p' = \lambda p + (1-\lambda)w$ for some $w \in \mathbb{R}^{d-1}$ with $|w| \le 1$.

Write $a = a(p)$ and $a' = a(p')$. From the affine-minimum formula for $u$ and $1 - w\cdot q \ge 0$,
$$
u(p') = \min_{q\in F}\Big(\lambda \frac{1-p\cdot q}{2} + (1-\lambda)\frac{1-w\cdot q}{2}\Big) \ge \lambda u(p).
$$
We claim $a' \ge \sqrt{\lambda}\, a$. This is trivial if $a = 0$. If $u(p) > 0$, then $1 - c\log u(p) \ge 1$ and $1 + s \le e^s$ with $c \le 1/2$ yield
$$
1 - c\log u(p') \le 1 - c\log u(p) + c\log(1/\lambda) \le \big(1 - c\log u(p)\big)\big(1 + c\log(1/\lambda)\big) \le \big(1 - c\log u(p)\big)\lambda^{-1/2},
$$
so $a' \ge \sqrt{\lambda}\, a$. Setting $A = a' - \lambda a$ and $D = V(p') - \lambda V(p)$, we obtain
$$
A \ge (1 - \sqrt{\lambda})a' = \frac{1-\lambda}{1+\sqrt{\lambda}}a' \ge \frac{1-\lambda}{2}a',
$$
and, using $\lambda|p|^2 + (1-\lambda)|w|^2 - |p'|^2 = \lambda(1-\lambda)|w - p|^2 = \frac{\lambda}{1-\lambda}|p' - p|^2$,
$$
D = (1-\lambda)V(w) + \frac{\lambda}{1-\lambda}|p' - p|^2 \ge 0.
$$
Hence the time component $(f_i(y) - f_i(x))_T / S = A + hD$ is nonnegative. For the spatial norm, since $|P_i(p')| = |P_i(p)| = 1$, $a \le 1$, and $4h^2 \le h$ (as $h \le 1/16$),
$$
\begin{aligned}
|a'P_i(p') - \lambda a P_i(p)|^2
&= (a' - \lambda a)^2 + \lambda a'a\,|P_i(p') - P_i(p)|^2 \\
&\le A^2 + 4h^2 \lambda a' |p' - p|^2 \\
&\le A^2 + h\lambda a'|p' - p|^2 \\
&= A^2 + 2h\Big(\frac{1-\lambda}{2}a'\Big)\Big(\frac{\lambda}{1-\lambda}|p' - p|^2\Big) \le A^2 + 2hAD \le (A + hD)^2.
\end{aligned}
$$
Thus $f_i(x) \le_K f_i(y)$. (Remark: deleting the term $hV(p)$ breaks monotonicity, as seen on the comparable pair $(1,0) \le_K (2, e_1/2)$, where $2 - 1 = 1 \ge 1/2 = |e_1/2|$ and $(2, e_1/2) = 2(1, e_1/4)$ has normalized point $p' = e_1/4$, so $a(0), a(e_1/4) > 0$ and $P_i(0) \ne P_i(e_1/4)$ produce nonzero outputs on distinct extreme rays.)

**Step 4: Upper bound on all periodic growth rates.** Write $M(p) = a(p) + hV(p) \in [0,1]$. Along any step with nonzero output, $T_{j+1} = T_j M(p_j)$ and $p_{j+1} = (a(p_j)/M(p_j))P_{i_j}(p_j)$, so $|p_{j+1}| = a(p_j)/M(p_j)$ and
$$
T_{j+1}V(p_{j+1}) = T_j M(p_j)\frac{M(p_j)^2 - a(p_j)^2}{M(p_j)^2} = h T_j V(p_j)\left(1 + \frac{a(p_j)}{M(p_j)}\right) \le 2h T_j V(p_j).
$$
Moreover,
$$
|p_{j+1} - P_{i_j}(p_j)| = 1 - |p_{j+1}| = \frac{1 - |p_{j+1}|^2}{1 + |p_{j+1}|} \le V(p_{j+1}).
$$
Starting from $T_0 = 1, p_0 = 0$ (where $V(p_0) = 1$) gives $T_n \ge T_n V(p_n) \ge h^n$ for every length-$n$ word, so no product is identically zero.

Fix any word $g$ of length $m \ge 1$, and extend its sequence of generator indices periodically to $(i_j)_{j\in\mathbb{Z}}$ in order of application. Set $p_j^* = q(i_{j-1}i_{j-2}\cdots)$. Then $(p_j^*)_{j\in\mathbb{Z}}$ is $m$-periodic, satisfies $P_{i_j}(p_j^*) = p_{j+1}^*$, and visits $F$ at least once in every block of $m$ consecutive indices.

Suppose for contradiction that $r(g)^{1/m} > 2h$. Choose $\rho$ with $2h < \rho < r(g)^{1/m}$ and parameters $0 < \theta < \eta < 1$ such that $(2h)^\theta < \rho$. For arbitrarily large multiples $n$ of $m$, there exists a unit start $(1, p_0) \in K$ whose trajectory under $g^{n/m}$ satisfies $T_n \ge \rho^n$. Because mass is nonincreasing ($T_{j+1} \le T_j$), every $j$ with $\lceil \theta n \rceil \le j \le n$ satisfies $T_j \ge T_n \ge \rho^n$ and hence
$$
V(p_j) \le \frac{(2h)^j}{T_j} \le \frac{(2h)^{\theta n}}{\rho^n} =: \delta_n.
$$
For $\lceil \theta n \rceil \le j < n$, the triangle inequality and $2h$-Lipschitz bound give
$$
|p_{j+1} - p_{j+1}^*| \le |p_{j+1} - P_{i_j}(p_j)| + |P_{i_j}(p_j) - P_{i_j}(p_j^*)| \le \delta_n + 2h|p_j - p_j^*|.
$$
Since $|p_{\lceil\theta n\rceil} - p_{\lceil\theta n\rceil}^*| \le 2$, iterating yields
$$
\sup_{\lceil\eta n\rceil \le j < n} |p_j - p_j^*| \le 2(2h)^{\lceil\eta n\rceil - \lceil\theta n\rceil} + \frac{\delta_n}{1 - 2h} \longrightarrow 0 \qquad (n \to \infty).
$$
The integer interval $[\lceil\eta n\rceil, n)$ contains at least $\lfloor (n - \lceil\eta n\rceil)/m \rfloor \ge (1-\eta)n/(2m)$ disjoint blocks of length $m$ for all sufficiently large $n$, hence at least $(1-\eta)n/(2m)$ indices $j$ with $p_j^* \in F$. Because $M$ is uniformly continuous on the closed unit ball and vanishes on $F$, $\varepsilon_n := \max\{M(p_j) : \lceil\eta n\rceil \le j < n,\, p_j^* \in F\} \to 0$. All other multipliers are at most $1$, so $T_n \le \varepsilon_n^{(1-\eta)n/(2m)}$, whence $T_n^{1/n} \le \varepsilon_n^{(1-\eta)/(2m)} \to 0$, contradicting $T_n^{1/n} \ge \rho > 0$. Therefore $P(\mathcal{A}) \le 2h$.

**Step 5: Lower bound on the joint spectral radius.** Let $\nu_2(k)$ denote the $2$-adic valuation of $k \ge 1$ (largest integer $e$ with $2^e \mid k$), and form the infinite binary string $s = C_1 C_2 C_3 \cdots$, where $C_k = 0^{\nu_2(k)} 1$. Write $s^{(j)} = s_j s_{j+1}\cdots$ for the suffix starting at position $j \ge 1$. If position $j$ lies in chunk $C_k$, let $r_j \ge 0$ be the number of zeros remaining in $C_k$ from position $j$ up to the terminating $1$ (so $r_j = 0$ if $s_j = 1$). Put $r = r_j$. Then $s^{(j)}$ begins with $0^r 1$. Let $k'$ be the least multiple of $2^{r+1}$ strictly greater than $k$, so $k' - k \le 2^{r+1}$. Every strictly intervening index $m \in (k, k')$ satisfies $\nu_2(m) \le r$ and hence $|C_m| = \nu_2(m) + 1 \le r+1$, while $C_{k'}$ begins with $0^{r+1}$. Counting the remainder of $C_k$, the at most $2^{r+1}-1$ intervening chunks, and the first $r+1$ zeros of $C_{k'}$, the string $s^{(j)}$ contains a run of $r+1$ zeros within its first
$$
N_r = (r+1)(2^{r+1} + 1)
$$
symbols. Every string agreeing with $s^{(j)}$ on its first $N_r$ symbols therefore lies outside $\mathcal{Z}$. By Step 1, $\operatorname{dist}(q(s^{(j)}), F) \ge h^{N_r-1}/4$, and since $V(q(s^{(j)})) = 0$,
$$
u\big(q(s^{(j)})\big) = \frac{\operatorname{dist}(q(s^{(j)}), F)^2}{4} \ge \frac{h^{2(N_r-1)}}{64}.
$$
Hence the multiplier $a(q(s^{(j)}))$ satisfies
$$
-\log a\big(q(s^{(j)})\big) \le -\log(1-h) + \log\!\Big(1 + c\big(\log 64 + 2(N_{r_j} - 1)\log(1/h)\big)\Big).
$$

Among positions $j \in \{1, \dots, n+1\}$, any chunk $C_k$ intersecting this range has $k \le n+1$ (since $|C_k| \ge 1$). Within a single chunk $C_k$, the values of $r_j$ are strictly decreasing ($\nu_2(k), \dots, 0$), so $r_j = r$ occurs at most once in $C_k$ and only when $2^r \mid k$. Thus at most $\lfloor (n+1)/2^r \rfloor$ positions in $\{1, \dots, n+1\}$ satisfy $r_j = r$.

For any $n \ge 1$, start at the unit sphere point $(1, q(s^{(n+1)}))$ and apply the length-$n$ word $f_{s_1} \circ f_{s_2} \circ \cdots \circ f_{s_n}$. Because $V = 0$ on the unit sphere, each step multiplies the mass by $a(q(s^{(j)}))$ and prepends $s_{j-1}$ to the coded string, encountering precisely the suffixes $j = n+1, n, \dots, 2$. Taking $-\frac{1}{n}\log$ of the final mass and letting $n \to \infty$ gives
$$
-\log J(\mathcal{A}) \le -\log(1-h) + \sum_{r\ge 0} 2^{-r} \log\!\Big(1 + c\big(\log 64 + 2(N_r - 1)\log(1/h)\big)\Big).
$$

For the specific choice $h = 2^{-40}, c = 1/2$, we have for every $r \ge 0$ (using $N_r \ge 3$ and $r+1 \le 2^r$, so $N_r \le 2^{2r+2}$):
$$
a\big(q(s^{(j)})\big) \ge \frac{1 - 2^{-40}}{1 + 3\log 2 + 40(N_r - 1)\log 2} \ge \frac{1}{64 N_r},
$$
because $64(1 - 2^{-40}) > 63 > 1 + 40\log 2$ and $N_r \ge 3$. Thus $-\log_2 a(q(s^{(j)})) \le 6 + \log_2 N_r \le 8 + 2r$. Since $\sum_{j=2}^{n+1} r_j \le \sum_{r\ge 1} r \lfloor (n+1)/2^r \rfloor \le (n+1)\sum_{r\ge 1} r 2^{-r} = 2(n+1)$, the total base-$2$ log loss is at most $8n + 4(n+1) = 12n + 4$, giving $J(\mathcal{A}) \ge 2^{-12} > 2^{-39} \ge P(\mathcal{A})$.

For $h = 2^{-k}, c = k^{-2}$ ($k \ge 4$), since $c = k^{-2} \le 1/16 < 1/4$, $c\log 64 = 6k^{-2}\log 2 \le 6(\log 2)/4$, $c\log(1/h) = k^{-2}(k\log 2) = (\log 2)/k \le (\log 2)/4$, and $N_r \le 2^{2r+2}$ for all $r \ge 0$, each $r$-th summand satisfies
$$
2^{-r}\log\!\Big(1 + c\big(\log 64 + 2(N_r - 1)\log(1/h)\big)\Big)
\le 2^{-r}\log\!\Big(1 + \frac{\log 2}{4}\big(6 + 2(2^{2r+2}-1)\big)\Big)
\le (2\log 2)(1+r)2^{-r},
$$
where the last inequality uses $6 + 2(2^{2r+2}-1) = 4 + 2^{2r+3} \le 3\cdot 2^{2r+2}$ and $(\log 2)/4 < 1/4$, so $1 + \frac{\log 2}{4}(6 + 2(2^{2r+2}-1)) \le 1 + 3\cdot 2^{2r} \le 4\cdot 2^{2r} = 2^{2r+2}$. Since the right-hand side is summable over $r \ge 0$, $-\log(1 - 2^{-k}) \to 0$, and each summand tends to $0$ as $k \to \infty$, dominated convergence yields $-\log J(\mathcal{A}) \to 0$, so $J(\mathcal{A}) \to 1$ while $P(\mathcal{A}) \le 2^{1-k} \to 0$.

Finally, adjoining $\{t f_i : 0 < t \le 1,\, i \in \{0,1\}\}$ gives an infinite family that remains bounded (norm $\le 1$) and equicontinuous (since $\|tf_i(y) - tf_i(x)\| \le \max_{i=0,1}\|f_i(y) - f_i(x)\|$), and by homogeneity every scaled composition has norm and spectral radius at most that of the corresponding unscaled composition, leaving $J$ and $P$ unchanged. $\square$

---

### 4.2 Proof of Theorem C2

Work in $V = \operatorname{span}(K)$ with $d = \dim V \ge 1$. Because $K$ is closed and pointed, $0$ does not lie in the compact convex hull $\operatorname{conv}\{x \in K : \|x\| = 1\}$ (if $0 = \sum \lambda_j x_j$ with $\lambda_j > 0$ and $x_j \in K \setminus \{0\}$, then $x_1 = -\sum_{j>1}(\lambda_j/\lambda_1)x_j \in K \cap (-K) = \{0\}$). By Hahn–Banach strict separation, there exists a linear functional $M : V \to \mathbb{R}$ strictly positive on $K \setminus \{0\}$. Set
$$
B = \{x \in K : M(x) = 1\}, \qquad \|g\|_M = \sup_{x \in B} M(g(x)).
$$
Then $B$ is a compact convex base of $K$, and $M$ is uniformly comparable to $\|\cdot\|$ on $K$, so $\|\cdot\|_M$ preserves $J$, $P$, and $r(g)$ as well as boundedness and equicontinuity. Fix $e \in B \cap \operatorname{int}_V(K)$. (If $d = 1$, $K$ is a single ray, $B = \{e\}$, every map is scalar multiplication $x \mapsto cx$, and $J = P = \sup c$ immediately; we assume $d \ge 1$ and verify all steps uniformly.)

**Lemma 1 (Eigenvectors and regularized continuity).** Every continuous, positively homogeneous, order-preserving map $g : K \to K$ admits an eigenvector $x \in B$ with $g(x) = r(g)x$. Moreover, for $g_t(x) := g(x) + t M(x) e$ ($t \ge 0$), the map $t \mapsto r(g_t)$ is continuous on $[0,\infty)$.

*Proof.* For $t > 0$, $M(g_t(x)) \ge t > 0$ on $B$, so $x \mapsto g_t(x)/M(g_t(x))$ is a continuous self-map of the compact convex set $B$. By Brouwer's fixed-point theorem, there exists $x_t \in B$ with $g_t(x_t) = \lambda_t x_t$, where $\lambda_t = M(g_t(x_t)) \ge t > 0$. Since $x_t = \lambda_t^{-1} g_t(x_t) \ge (t/\lambda_t)e \in \operatorname{int}_V(K)$, compactness of $B$ yields $C > 0$ such that $y \le C x_t$ for all $y \in B$. Iterating gives $g_t^k(y) \le C \lambda_t^k x_t$, so $r(g_t) \le \lambda_t$; applying $g_t^k$ to $x_t$ yields $r(g_t) \ge \lambda_t$. Thus $r(g_t) = \lambda_t$.

For $g$, $r(g) = \inf_{k\ge 1} \|g^k\|_M^{1/k}$. Uniform convergence on $B$ extends to uniform convergence on bounded subsets of $K$ by homogeneity and passes through fixed finite compositions by continuity, so $h \mapsto \|h^k\|_M^{1/k}$ is continuous in the uniform norm on $B$. Hence $r$ is upper semicontinuous in the uniform norm on $B$. Since $g \le g_t$ implies $r(g) \le r(g_t)$ and $g_t \to g$ uniformly on $B$ as $t \downarrow 0$, we obtain $\lim_{t\downarrow 0} r(g_t) = r(g)$. Taking a convergent subsequence $x_{t_j} \to x \in B$ gives $g(x) = r(g)x$.

For $s, t > 0$, $\min(1, s/t) g_t \le g_s \le \max(1, s/t) g_t$. By homogeneity and order preservation, an induction gives $\min(1, s/t)^k g_t^k \le g_s^k \le \max(1, s/t)^k g_t^k$ for every $k \ge 1$. Taking $k$-th roots yields $\min(1, s/t) r(g_t) \le r(g_s) \le \max(1, s/t) r(g_t)$, proving continuity of $t \mapsto r(g_t)$ on $(0,\infty)$, hence on $[0,\infty)$. $\square$

**Lemma 2 (Scalar extension lemma).** Let $C \subseteq B$ be a compact hereditary subset (meaning $y \in C$, $x \in B$, $y \ge sx$ for $s > 0$ implies $x \in C$), let $u : C \to [0,1]$ be continuous with $u(y) \ge s u(x)$ whenever $y, x \in C$ and $y \ge sx$ ($s \ge 0$), and let $E \subseteq B$ be a compact subset disjoint from $C$. Then there exists a continuous, positively homogeneous (degree $1$), order-preserving function $U : K \to \mathbb{R}$ satisfying $0 \le U \le M$, $U = u$ on $C$, $U = 1$ on $E$, and $U > 0$ on $B \setminus C$.

*Proof.* First, we prove an interpolation step: given any compact constraint set $\Gamma \subseteq B \times [0,1]$ such that $sa \le u(y)$ for all $(x,a) \in \Gamma$, $y \in C$, and $s \ge 0$ with $y \ge sx$, and given any $\delta > 0$, there exists a continuous homogeneous order-preserving $H : K \to \mathbb{R}$ with $0 \le H \le M$, $H(x) \ge a$ for all $(x,a) \in \Gamma$, and $H(y) \le u(y) + \delta$ for all $y \in C$. (If $C = \emptyset$, take $H = M$; if $\Gamma = \emptyset$, take $H = 0$.)

Fix $(x,a) \in \Gamma$ and $y \in C$. Because $K$ is closed and $M(x) = M(y) = 1$, the set $\{s \ge 0 : y \ge sx\}$ is closed and contained in $[0,1]$, so its maximum $s_{\max}$ is attained. By compatibility, $s_{\max} a \le u(y) < u(y) + \delta$. Choose $b > a$ (with $b > 0$) such that $s_{\max} b < u(y) + \delta$, and set $\alpha = (u(y) + \delta)/b > s_{\max}$. Then $y - \alpha x \notin K$. By Hahn–Banach separation of the point $y - \alpha x$ from the closed convex cone $K$, there exist a linear functional $\varphi : V \to \mathbb{R}$ and $\gamma \in \mathbb{R}$ with $\varphi(y - \alpha x) < \gamma \le \varphi(z)$ for all $z \in K$. Because $K$ is a cone, $\gamma \le 0$ and $\varphi \ge 0$ on $K$. Hence $\varphi(y) < \alpha \varphi(x)$, which implies $\varphi(x) > 0$ (since $\varphi(y) \ge 0$ and $\alpha > 0$). Rescaling $\ell_{x,a,y} := (b/\varphi(x))\varphi$ gives a nonnegative linear functional on $K$ with $\ell_{x,a,y}(x) = b > a$ and $\ell_{x,a,y}(y) < \alpha b = u(y) + \delta$.

For fixed $(x,a) \in \Gamma$, continuity gives open neighborhoods of each $y \in C$ on which $\ell_{x,a,y} < u + \delta$; taking a finite subcover and the pointwise minimum produces a continuous homogeneous monotone $h_{x,a}$ with $h_{x,a}(x) > a$ and $h_{x,a}(y) < u(y) + \delta$ for all $y \in C$. By continuity, $h_{x,a}(x') > a'$ on an open neighborhood of $(x,a)$ in $\Gamma$. Taking a finite subcover of $\Gamma$ and setting $H = \min(M, \max_k h_{x_k,a_k})$ yields $H(x') \ge a'$ on $\Gamma$ (since $a' \le 1 = M(x')$) and $H(y) \le u(y) + \delta$ on $C$, with $0 \le H \le M$.

Now set $U_0 = M$ and $\varepsilon_n = 2^{-n}$. Inductively maintain $u \le U_n \le u + \varepsilon_n$ on $C$ and $U_n = 1$ on $E$. Define the compact constraint set
$$
\Gamma_n = \{(x, u(x)) : x \in C\} \cup (E \times \{1\}) \cup \big\{\big(x, \max(U_n(x) - \varepsilon_n, 0)\big) : x \in B\big\}.
$$
To check compatibility of $(x,a) \in \Gamma_n$ with $y \in C$ and $y \ge sx$ ($s > 0$): on the first piece, $sa = su(x) \le u(y)$ by hypothesis; the second piece is vacuous since heredity implies $x \in C$, contradicting $E \cap C = \emptyset$; on the third piece, heredity gives $x \in C$, so $a \le u(x)$ by the induction bound and hence $sa \le su(x) \le u(y)$. Apply interpolation with $\delta = \varepsilon_{n+1}$ to obtain $H_{n+1}$ and set $U_{n+1} = \min(H_{n+1}, U_n)$. Then $u \le U_{n+1} \le u + \varepsilon_{n+1}$ on $C$, $U_{n+1} = 1$ on $E$, and $U_n - \varepsilon_n \le U_{n+1} \le U_n$ on $B$. Thus $U_n$ converges uniformly on $B$ to a continuous homogeneous order-preserving $U_E : K \to [0, M]$ equal to $u$ on $C$ and $1$ on $E$.

Finally, $B \setminus C$ is a locally compact metric space, hence $\sigma$-compact: write $B \setminus C = \bigcup_{m=1}^\infty K_m$ with $K_m$ compact and disjoint from $C$. For each $m$, apply the construction above to $E \cup K_m$ to obtain $U^{(m)}$. The uniformly convergent series $U = \sum_{m=1}^\infty 2^{-m} U^{(m)}$ satisfies all required properties, including strict positivity on $B \setminus C$. $\square$

#### Part A: At most countably many extreme rays implies $J = P$

Suppose $B$ has at most countably many extreme points. Every nonempty face $F$ of $B$ is compact and convex and satisfies $F = B \cap \operatorname{aff}(F)$: indeed, for $x \in B \cap \operatorname{aff}(F)$ and $y \in \operatorname{relint}(F)$, small $\varepsilon > 0$ puts $y + \varepsilon(y-x) \in F$, so $y = \frac{\varepsilon}{1+\varepsilon}x + \frac{1}{1+\varepsilon}(y+\varepsilon(y-x)) \in F$ forces $x \in F$ by the face property. By the finite-dimensional extreme point theorem, $F = \operatorname{conv}(\operatorname{ext}(F))$ with $\operatorname{ext}(F) \subseteq \operatorname{ext}(B)$, so $\operatorname{aff}(F) = \operatorname{aff}(S)$ for some subset $S \subseteq \operatorname{ext}(B)$ of size at most $d$. Since $\operatorname{ext}(B)$ is countable, $B$ has at most countably many faces.

The relative interiors $\operatorname{relint}(F)$ of the nonempty faces partition $B$ into countably many Borel sets (each $\operatorname{relint}(F)$ is relatively open in compact $F$, hence $F_\sigma$). Any two points $x, y \in \operatorname{relint}(F)$ mutually dominate positive multiples of one another in cone order (since $x + \varepsilon(x-y) \in F \subset K$ for small $\varepsilon > 0$). If $g(x) = \lambda x$ and $g(y) = \mu y$ for a continuous homogeneous order-preserving $g$, then $x \ge cy$ ($c > 0$) gives $\lambda^k x = g^k(x) \ge c \mu^k y$; applying $M$ and taking $k$-th roots gives $\lambda \ge \mu$, and symmetrically $\lambda = \mu$. Thus $g$ has at most countably many eigenvalues on $B$.

This continuity step is already known and not claimed as new: because $g$ has at most countably many eigenvalues on $B$ (a countable cone spectrum), continuity of $r$ at $g$ follows from Lemmens and Nussbaum [2, Theorem 2.5] (and is also covered by Lu and Zhang [5, Theorem A] for all finite-dimensional closed cones, though we have not re-verified their proof). For completeness, we include the short self-contained deduction from Lemma 1: since upper semicontinuity was established in Lemma 1, suppose for contradiction that $g_j \to g$ uniformly on $B$ with $r(g_j) \le a < r(g)$. Pick $\delta > 0$ such that $e + v \in K$ for all $v \in V$ with $\|v\| \le \delta$, and let $\varepsilon_j = \sup_{x\in B}\|g(x) - g_j(x)\| \to 0$. Putting $t_j = (\varepsilon_j + 1/j)/\delta \to 0$, we have $(g_j)_{t_j}(x) - g(x) = t_j(e + t_j^{-1}(g_j(x) - g(x))) \in K$ for all $x \in B$, so $r((g_j)_{t_j}) \ge r(g)$. For every $b \in (a, r(g))$, Lemma 1 and the intermediate value theorem yield $s_j \in (0, t_j)$ with $r((g_j)_{s_j}) = b$. By Lemma 1, let $x_j \in B$ satisfy $(g_j)_{s_j}(x_j) = b x_j$. Any subsequential limit $x \in B$ satisfies $g(x) = bx$ (since $s_j \to 0$ and $g_j \to g$ uniformly on $B$). Thus every $b \in (a, r(g))$ is an eigenvalue of $g$, contradicting countability.

By boundedness and equicontinuity, the uniform closure $A$ of $\mathcal{A}|_B$ in $C(B, K)$ is compact by Arzelà–Ascoli. Homogeneous extensions preserve continuity (including at $0$ by uniform boundedness), order, and uniform convergence of finite compositions. By continuity of $\|\cdot\|_M$ and $r$, replacing $\mathcal{A}$ by $A$ leaves both $J$ and $P$ unchanged.

Assume $J > 0$ (as $J = 0$ is immediate). On the compact metric product space $\Omega = (B \times A)^{\mathbb{Z}}$ with left shift $\sigma$, consider the closed trajectory set
$$
\mathcal{T} = \big\{((x_i, f_i))_{i\in\mathbb{Z}} \in \Omega : f_i(x_i) = m_i x_{i+1} \text{ for all } i \in \mathbb{Z}\big\}, \qquad m_i = M(f_i(x_i)).
$$
For each $n \ge 1$, compactness of $A^n$ and submultiplicativity yield an $n$-step word $(g_0,\dots,g_{n-1})$ in $A$ and start $y_0 \in B$ with $M(g_{n-1}\cdots g_0(y_0)) \ge J^n$. Extend this trajectory forward arbitrarily subject to $f_i(x_i) = m_i x_{i+1}$ and fill negative indices arbitrarily in $B \times A$ to obtain $\omega^{(n)} \in \Omega$. Let $\mu_n = \frac{1}{n}\sum_{j=0}^{n-1} \delta_{\sigma^j \omega^{(n)}}$, and extract a weak-$*$ subsequential limit $\mu$. By telescoping, $\mu$ is $\sigma$-invariant. For each fixed $i \in \mathbb{Z}$, the closed constraint $\{f_i(x_i) = m_i x_{i+1}\}$ has $\mu_n$-measure at least $1 - \max(0,-i)/n \to 1$, so by the Portmanteau theorem and countable intersection, $\mu(\mathcal{T}) = 1$. For each $k > 0$, $\max(\log m_0, -k)$ is continuous on $\Omega$ (with $\log 0 = -\infty$), so
$$
\int \max(\log m_0, -k)\,d\mu = \lim \int \max(\log m_0, -k)\,d\mu_n \ge \liminf \frac{1}{n}\sum_{j=0}^{n-1}\log m_j(\omega^{(n)}) \ge \log J.
$$
Since $m_0 \le C$ uniformly, monotone convergence applied to $\log C - \max(\log m_0, -k) \ge 0$ gives $\log m_0 \in L^1(\mu)$ and $\int \log m_0\,d\mu \ge \log J$; by $\sigma$-invariance, $m_i > 0$ for all $i \in \mathbb{Z}$ $\mu$-a.s.

By Birkhoff's pointwise ergodic theorem, the set $S = \{\omega \in \mathcal{T} : \lim_{n\to\infty}\frac{1}{n}\sum_{i=0}^{n-1}\log m_i(\omega) \ge \log J\}$ has $\mu(S) > 0$. Apply Poincaré recurrence to the countable collection of Borel events $\{x_0 \in \operatorname{relint}(F) \cap U\}$, where $F$ ranges over the countably many nonempty faces of $B$ and $U$ ranges over a countable open basis of $B$. Thus there exists $\omega \in S$ with $m_i > 0$ for all $i$ and a sequence $n_k \to \infty$ such that $x_{n_k} \in \operatorname{relint}(F)$ (where $F$ is the unique face with $x_0 \in \operatorname{relint}(F)$) and $x_{n_k} \to x_0$. For large $k$, $2x_{n_k} - x_0 = x_0 + 2(x_{n_k} - x_0)$ lies in $\operatorname{aff}(F)$ arbitrarily close to $x_0 \in \operatorname{relint}(F)$, hence lies in $F \subset K$. Setting $g_k = f_{n_k - 1}\cdots f_0 \in A^{n_k}$, we obtain
$$
g_k(x_0) = \Big(\prod_{i=0}^{n_k - 1} m_i\Big) x_{n_k} \ge \frac{1}{2}\Big(\prod_{i=0}^{n_k - 1} m_i\Big) x_0.
$$
Iterating and applying $M$ gives
$$
r(g_k)^{1/n_k} \ge 2^{-1/n_k} \exp\!\left(\frac{1}{n_k}\sum_{i=0}^{n_k - 1}\log m_i\right).
$$
Letting $k \to \infty$ yields $P = P(A) \ge J$, and hence $J = P$.

#### Part B: Uncountably many extreme rays implies failure with two maps

Suppose $B$ has uncountably many extreme points. Equip $\operatorname{span}(K)$ with a Euclidean norm $|\cdot|$ (used for geometric distances and balls below; $M$ remains the mass functional). Choose a face $D$ of $B$ of minimal dimension with uncountably many extreme points; necessarily $\dim D \ge 2$. Let $\mathcal{L}$ be the space of affine functions $l : D \to \mathbb{R}$ with $\min_D l = 0$ and $\max_D l = 1$. Since $D$ lies in $\{M = 1\}$, each $l \in \mathcal{L}$ extends uniquely to a linear functional on $\operatorname{span}(\operatorname{cone}(D))$ that is nonnegative on $\operatorname{cone}(D)$. Because $D$ contains an affinely spanning simplex, $\mathcal{L}$ is compact and admits a uniform Euclidean Lipschitz bound $L \ge 1$ on $D$.

**Step 1: Cantor family of proper exposed faces.** Every extreme point $x \in \operatorname{ext}(D)$ lies in $\operatorname{relbd}(D)$, so by the supporting hyperplane theorem in $\operatorname{aff}(D)$ there exists a normalized $l \in \mathcal{L}$ with $l(x) = 0$. Its zero set $F = \{y \in D : l(y) = 0\}$ is a proper exposed face of $D$ containing $x$. By minimality of $D$, each proper exposed face has only countably many extreme points; hence there are uncountably many distinct proper exposed faces of $D$. For each such face $F$, choose $l \in \mathcal{L}$ with zero set $F$, a point $q \in \operatorname{relint}(F)$, and a radius $\rho_F > 0$ such that the closed $\dim(F)$-ball of radius $\rho_F$ centered at $q$ in $\operatorname{aff}(F)$ lies in $F$ (for $\dim F = 0$, $F = \{q\}$ and take $\rho_F = 1$). By a countable partition on $(\dim F, \lceil 1/\rho_F \rceil)$, there exist a fixed dimension $k \in \{0, \dots, \dim D - 1\}$, a fixed radius $r > 0$, and an uncountable set $\mathcal{S}$ of triples $(l, F, q)$ with pairwise distinct $k$-dimensional faces $F$.

Consider the compact metric product $X = \mathcal{L} \times \mathcal{K}(D) \times D$, where $\mathcal{K}(D)$ carries the Hausdorff metric (compact by Blaschke selection / Arzelà–Ascoli on distance functions). Let $Y \subseteq X$ be the set of triples $(l, F, q)$ satisfying: (i) $F$ is convex; (ii) $F \subseteq \{l = 0\}$; (iii) $\dim\operatorname{aff}(F) \le k$; (iv) $F$ contains a closed $k$-ball of radius $r$ centered at $q$ (meaning $q \in F$ if $k = 0$, and for $k \ge 1$, there exists an orthonormal $k$-frame $(v_1,\dots,v_k)$ in the direction space of $\operatorname{aff}(D)$ such that $q + u \in F$ for all $u \in \operatorname{span}(v_1,\dots,v_k)$ with $|u| \le r$). Conditions (i)–(iii) are closed (for (iii), $k+2$ affinely independent points persist under Hausdorff perturbations), and (iv) is closed by compactness of the Stiefel manifold of orthonormal $k$-frames. Together, (iii) and (iv) imply $\dim\operatorname{aff}(F) = k$ and $q \in \operatorname{relint}(F)$. For each integer $j \ge 1$, the failure set $C_j = \{(l,F,q) \in Y : \exists x \in D,\; l(x) = 0,\; \operatorname{dist}(x,F) \ge 1/j\}$ is closed by compactness of $D$, so $G_j = Y \setminus C_j$ is open, and $\bigcap_{j\ge 1} G_j$ is precisely the set of triples with $F = \{l = 0\}$.

Every point of $\mathcal{S}$ lies in $Y \cap \bigcap_{j\ge 1} G_j$. Build a binary tree of open subsets $V_w \subseteq Y$ ($|w| \ge 0$, starting with $V_\emptyset = Y$) such that each $V_w$ contains uncountably many points of $\mathcal{S}$. Given $V_w$ ($|w| = n-1$), since $Y$ is second-countable, all but countably many points of $\mathcal{S} \cap V_w$ are condensation points of $\mathcal{S} \cap V_w$. Pick two condensation points $z_0, z_1 \in \mathcal{S} \cap V_w$ with distinct faces $F_0 \ne F_1$, and choose open balls $V_{w0}, V_{w1}$ about $z_0, z_1$ of diameter at most $2^{-n}$ whose closures lie in $V_w \cap G_n$ and have disjoint face-coordinate projections. Setting $T = \bigcap_{n=1}^\infty \bigcup_{|w|=n} \overline{V_w}$ produces a compact set $T \subseteq Y \cap \bigcap_{j\ge 1} G_j$ homeomorphic to $\{0,1\}^{\mathbb{N}}$, with triples $(l_z, F_z, q_z)$ whose faces $F_z$ are pairwise distinct for distinct $z \in T$.

Set $O = \bigcup_{z\in T} \operatorname{relbd}(F_z)$. (When $k = 0$, $O = \emptyset$.) Every face of $F_z$ is a face of $D$ and hence of $B$, so $O$ is hereditary. We verify $O$ is compact when $k > 0$: if $x_m \in \operatorname{relbd}(F_{z_m})$ converges to $x \in D$, pass to a subsequence with $z_m \to z \in T$ (so $F_{z_m} \to F_z$ in Hausdorff metric and $x \in F_z$), orthonormal $k$-frames spanning the direction spaces of $F_{z_m}$ (from condition (iv)) converging to an orthonormal $k$-frame spanning the direction space $W$ of $F_z$, and supporting unit normals $n_m$ in the direction spaces of $F_{z_m}$ (satisfying $n_m \cdot (y - x_m) \ge 0$ for all $y \in F_{z_m}$) converging to a unit vector $n \in W$. In the limit, $n \cdot (y - x) \ge 0$ for all $y \in F_z$, so $x \in \operatorname{relbd}(F_z) \subseteq O$. Moreover, if $q_z \in F_{z'}$ for $z' \ne z$, then the face $F_z \cap F_{z'}$ meets $\operatorname{relint}(F_z)$ and therefore equals $F_z$, forcing $F_z \subseteq F_{z'}$; since both have dimension $k$, $\operatorname{aff}(F_z) = \operatorname{aff}(F_{z'})$ and $F_z = D \cap \operatorname{aff}(F_z) = F_{z'}$, contradicting distinctness. Hence the compact set $\{q_z : z \in T\}$ is disjoint from $O$.

By Lemma 2 with $C = O$, $u = 0$, and $E = \{q_z : z \in T\}$, obtain a continuous homogeneous monotone $a_0 : K \to [0, M]$ vanishing on $O$ and equal to $1$ at every $q_z$. (If $k = 0$, $a_0 = M$.) Fix $e_D \in \operatorname{relint}(D)$ and $R > 0$ such that the closed relative ball of radius $R$ about $e_D$ in $\operatorname{aff}(D)$ is contained in $D$.

**Step 2: Recursive partition, selectors, and code shrinking.** Fix $0 < \eta < 1/4$ and $t > 0$. We recursively choose nonempty relatively clopen subsets $T_w \subseteq T$ indexed by finite binary words $w$, with $T_\emptyset = T$, $T_{w0}, T_{w1}$ disjoint subsets of $T_w$. Let $T_0, T_1$ be any two nonempty disjoint relatively clopen subsets of $T$. Given $T_w$ for all $|w| = n \ge 1$, set
$$
T_{n,b} = \bigcup_{|w|=n,\, w_n = b} T_w, \qquad u_{n,b}(x) = \min_{z \in T_{n,b}} l_z(x) \quad (x \in D,\; b = 0,1).
$$
Each $u_{n,b} : D \to [0,1]$ is continuous and satisfies the compatibility hypothesis of Lemma 2 on the compact hereditary face $D$ (if $y, x \in D$ and $y \ge sx$ with $s \ge 0$, pick $z^* \in T_{n,b}$ attaining $u_{n,b}(y) = l_{z^*}(y)$; then $l_{z^*}(y) \ge s l_{z^*}(x) \ge s u_{n,b}(x)$). Apply Lemma 2 (with $C = D$, $E = \emptyset$) to extend $u_{n,b}$ to continuous homogeneous monotone $U_{n,b} : K \to [0, M]$ strictly positive on $B \setminus D$. Put
$$
S_n = U_{n,0} + U_{n,1}, \qquad H_n = \frac{U_{n,0} U_{n,1}}{S_n}
$$
(defining $H_n = 0$ where $S_n = 0$). Since $0 \le H_n \le \min(U_{n,0}, U_{n,1}) \le S_n/2$ and $(u,v) \mapsto uv/(u+v)$ is increasing in both arguments, $H_n$ is continuous, homogeneous, and order-preserving. If $x \in B$ satisfies $S_n(x) = 0$, then $x \in D$ (as $U_{n,b} > 0$ outside $D$) and $x \in F_{z_0} \cap F_{z_1}$ for some $z_0 \in T_{n,0}$, $z_1 \in T_{n,1}$; since $T_{n,0} \cap T_{n,1} = \emptyset$, $F_{z_0} \ne F_{z_1}$, so $x \in \operatorname{relbd}(F_{z_0}) \subseteq O$. Consequently $S_n > 0$ on the compact set $\{x \in B : a_0(x) \ge 2^{-n}\}$. Choose $C_n \ge 1$ so that $C_n S_n \ge 1$ on $\{x \in B : a_0(x) \ge 2^{-n}\}$, and then choose $d_n > 0$ satisfying
$$
9 C_n d_n \le \eta R\, 2^{-n}, \qquad 3 L C_n d_n \le \eta\, 2^{-n}, \qquad d_n \le 2^{-n}.
$$
Inside each $T_w$ ($|w| = n$), because $T$ is a Cantor set and $z \mapsto q_z$ is continuous, choose a nonempty relatively clopen subset $W_w \subseteq T_w$ of diameter at most $2^{-n}$ on which $|q_z - q_{z'}| \le d_n$ for all $z, z' \in W_w$, and split $W_w$ into two nonempty disjoint relatively clopen subsets $T_{w0}, T_{w1}$.

For every $s \in \{0,1\}^{\mathbb{N}}$, let $z(s)$ be the unique point in $\bigcap_{n\ge 1} T_{s_1\cdots s_n}$, and write $q(s), l_s, F_s$ for its coding data. If $s, s'$ first differ at position $n \ge 1$, then for either $i \in \{0,1\}$, $is$ and $is'$ share the length-$n$ prefix $w = is_1\cdots s_{n-1}$, so $z(is), z(is') \in W_w$ and hence $|q(is) - q(is')| \le d_n$.

Define
$$
A_0 = \min\Big\{a_0,\; \inf_{n\ge 1} C_n S_n\Big\}.
$$
For any $x \in B$ and $N \ge 1$, either $a_0(x) \ge 2^{-N}$ (so $C_n S_n(x) \ge 1 \ge a_0(x)$ for all $n > N$, and truncating the infimum at $N$ does not change $A_0(x)$) or $a_0(x) < 2^{-N}$ (so both $A_0(x)$ and its truncation lie in $[0, 2^{-N})$). Thus $A_0$ is a uniform limit of continuous functions, hence continuous, homogeneous, monotone, and in $[0, M]$. At every $q_z$, $a_0(q_z) = 1 \ge 2^{-n}$ implies $C_n S_n(q_z) \ge 1$ for all $n$, so $A_0(q_z) = 1$.

Define $\psi(v) = \max(0, \min(1, 3v-1))$ and set $p_n(x) = \psi(U_{n,0}(x)/S_n(x))$ (with $p_n(x) = 0$ if $S_n(x) = 0$). Note that $\psi$ is $3$-Lipschitz, satisfies $1 - \psi(1-v) = \psi(v)$ and $0 \le \psi(v) \le 3v$ for $v \in [0,1]$, vanishes on $[0, 1/3]$, and equals $1$ on $[2/3, 1]$. For any $x \le y$ in $K$, we claim
$$
S_n(x)\,|p_n(y) - p_n(x)| \le 9\big(H_n(y) - H_n(x)\big). \tag{1}
$$
This is trivial when $S_n(x) = 0$. Otherwise write $u_1 = U_{n,0}(x) \le u_2 = U_{n,0}(y)$, $v_1 = U_{n,1}(x) \le v_2 = U_{n,1}(y)$, and $g(u,v) = uv/(u+v)$, $\rho(u,v) = \psi(u/(u+v))$. First vary $u$ from $u_1$ to $u_2$ with $v_1$ fixed: $g(u_2,v_1) - g(u_1,v_1) = v_1 \Delta r$ where $\Delta r = \frac{u_2}{u_2+v_1} - \frac{u_1}{u_1+v_1} \ge 0$; if $\rho(u_2,v_1) \ne \rho(u_1,v_1)$, then $u_1/(u_1+v_1) < 2/3$, so $v_1 > S_n(x)/3$, giving $S_n(x)|\rho(u_2,v_1) - \rho(u_1,v_1)| \le 3 S_n(x)\Delta r \le 9v_1\Delta r = 9(g(u_2,v_1) - g(u_1,v_1))$. Next vary $v$ from $v_1$ to $v_2$ with $u_2$ fixed: $g(u_2,v_2) - g(u_2,v_1) = u_2 \Delta r'$ where $\Delta r' = \frac{u_2}{u_2+v_1} - \frac{u_2}{u_2+v_2} \ge 0$; if $\rho(u_2,v_2) \ne \rho(u_2,v_1)$, then $u_2/(u_2+v_1) > 1/3$, so $3u_2 > u_2 + v_1 \ge u_1 + v_1 = S_n(x)$, giving $S_n(x)|\rho(u_2,v_2) - \rho(u_2,v_1)| \le 3S_n(x)\Delta r' \le 9u_2\Delta r' = 9(g(u_2,v_2) - g(u_2,v_1))$. Summing via the triangle inequality proves (1).

**Step 3: Gate, maps, order check, and transverse contraction.** Using the compact set $\mathcal{Z} \subseteq \{0,1\}^{\mathbb{N}}$ and sets $E_r$ ($r \ge 0$) of strings beginning with $0^r 1$ and containing a run of $r+1$ zeros within their first $N_r = (r+1)(2^{r+1}+1)$ symbols (each $E_r$ is nonempty, compact, and disjoint from $\mathcal{Z}$), apply Lemma 2 to extend $x \mapsto \min_{s\in\mathcal{Z}} l_s(x)$ from $D$ to a continuous homogeneous monotone $U_{\mathcal{Z}} : K \to [0, M]$ strictly positive on $B \setminus D$. By disjointness of $q_s$ from $F_{s'}$ ($s' \ne s$), $U_{\mathcal{Z}}(q(s)) = 0 \iff s \in \mathcal{Z}$. Put $v_r = \min_{s\in E_r} U_{\mathcal{Z}}(q(s)) > 0$ and define the gate
$$
G(x) = \sup_{r\ge 0} e^{-t(r+1)} \min\!\big(M(x),\, U_{\mathcal{Z}}(x)/v_r\big), \qquad
a(x) = (1-\eta)\min\!\big(A_0(x), G(x)\big).
$$
Since the $r$-th term is bounded by $e^{-t(r+1)} \to 0$ uniformly on $B$, $G$ and $a$ are continuous, homogeneous, monotone, and lie in $[0, M]$ (with $a \le (1-\eta)M$ and $a \le C_n S_n$ for all $n$). Moreover, $G$ vanishes on $q(\mathcal{Z})$, while for $s \in E_r$ we have $U_{\mathcal{Z}}(q(s))/v_r \ge 1 = M(q(s))$ and $A_0(q(s)) = 1$, giving $a(q(s)) \ge (1-\eta)e^{-t(r+1)}$.

For each $x \in K$ and $i \in \{0,1\}$, let $P_i(x) \in D$ be the expectation of $q(is)$ when the bits $(s_n)_{n\ge 1}$ are independent Bernoulli random variables with $\mathbb{P}(s_n = 1) = p_n(x)$. Coupling $x$ and $y$ using the same i.i.d. $\operatorname{Unif}[0,1]$ sequence gives
$$
|P_i(y) - P_i(x)| \le \sum_{n\ge 1} d_n |p_n(y) - p_n(x)|.
$$
Set $H = \sum_{n\ge 1} 2^{-n} H_n$ (uniformly convergent on $B$, with $0 \le H \le M/2 \le M$) and define
$$
f_i(x) = a(x) P_i(x) + \eta H(x) e_D, \qquad i = 0,1.
$$
Whenever $a(x_0) > 0$, all $S_n(x_0) > 0$, so every $p_n$ is continuous near $x_0$ and $P_i$ is continuous at $x_0$ by summable domination ($\sum d_n \le 1$). Where $a(x_0) = 0$, boundedness of $P_i \in D$ ensures $a P_i \to 0$. Thus $f_0, f_1 : K \to \operatorname{cone}(D) \subseteq K$ are continuous (including at $0$), positively homogeneous, and satisfy $M(f_i(x)) = a(x) + \eta H(x) \le (1-\eta)M(x) + \eta M(x) = M(x)$, so $\|f_i\|_M \le 1$.

For order preservation, let $x \le y$ in $K$ and write $\Delta H = H(y) - H(x) \ge 0$. Decompose
$$
f_i(y) - f_i(x) = (a(y) - a(x))P_i(y) + \big[a(x)(P_i(y) - P_i(x)) + \eta \Delta H\, e_D\big].
$$
The first term lies in $\operatorname{cone}(D)$. For the bracket, if $\Delta H = 0$, then every $H_n(y) = H_n(x)$, so by (1) and $a(x) \le C_n S_n(x)$ we get $a(x)|p_n(y) - p_n(x)| = 0$ for all $n$, making the bracket $0$. If $\Delta H > 0$, then (1), $a(x) \le C_n S_n(x)$, and $9 C_n d_n \le \eta R\, 2^{-n}$ give
$$
a(x)|P_i(y) - P_i(x)| \le \sum_{n\ge 1} 9 C_n d_n \big(H_n(y) - H_n(x)\big) \le \eta R\,\Delta H.
$$
Since $P_i(y) - P_i(x)$ lies in the direction space of $\operatorname{aff}(D)$, the relative ball property gives $e_D + \frac{a(x)}{\eta \Delta H}(P_i(y) - P_i(x)) \in D$, so the bracket lies in $\operatorname{cone}(D) \subseteq K$. Hence $f_i(x) \le f_i(y)$.

To bound transverse mass, set $V(x) = \min_{s} l_s(x) \ge 0$ for $x \in \operatorname{cone}(D)$, and choose a minimizing string $s^*$. For every $n \ge 1$, $z(s^*) \in T_{n, s^*_n}$, so $U_{n, s^*_n}(x) = u_{n, s^*_n}(x) \le l_{s^*}(x) = V(x)$, giving $H_n(x) \le V(x)$ and $H(x) \le V(x)$. When $a(x) > 0$ (so $S_n(x) > 0$ for all $n$), using $1 - \psi(1-v) = \psi(v) \le 3v$, the mismatch probability $\mathbb{P}(s_n \ne s^*_n)$ is at most $3 U_{n, s^*_n}(x)/S_n(x)$. Hence
$$
a(x)|P_i(x) - q(is^*)| \le \sum_{n\ge 1} C_n S_n(x) d_n \cdot \frac{3 U_{n, s^*_n}(x)}{S_n(x)} \le 3 V(x) \sum_{n\ge 1} C_n d_n,
$$
which also holds trivially when $a(x) = 0$. Since $l_{is^*} \ge 0$ on $\operatorname{cone}(D)$, $l_{is^*}(q(is^*)) = 0$, $l_{is^*}$ is $L$-Lipschitz on $D$, and $l_{is^*}(e_D) \le 1$, we obtain
$$
V(f_i(x)) \le l_{is^*}(f_i(x)) \le L a(x)|P_i(x) - q(is^*)| + \eta H(x) \le \Big(3L\sum_{n\ge 1} C_n d_n + \eta\Big)V(x) \le 2\eta V(x). \tag{2}
$$
In particular, if $x \in \operatorname{cone}(D) \setminus \{0\}$ has $V(x) = 0$ and $f_i(x) \ne 0$, then $H(x) = 0$, $a(x) > 0$, and $P_i(x) = q(is^*)$, so $f_i(x) = a(x) q(is^*)$. Moreover, if $x = M(x)q(s)$, then $s^*$ is uniquely equal to $s$ (since $x/M(x) \in F_s \cap F_{s'}$ for $s' \ne s$ would put $x/M(x) \in O$, forcing $a_0(x) = 0$ and $f_i(x) = 0$).

**Step 4: Spectral bounds.** Let $g = f_{i_m}\circ\cdots\circ f_{i_1}$ be any word of length $m \ge 1$. Suppose $r(g) > (2\eta)^m$. By Lemma 1, take $x \in B$ with $g(x) = r(g)x$. Since $f_i(K) \subseteq \operatorname{cone}(D)$, we have $x \in D$. Iterating (2) yields $r(g)V(x) = V(g(x)) \le (2\eta)^m V(x)$, forcing $V(x) = 0$. All intermediate outputs along the cycle are nonzero and have $V = 0$; after the first step, every normalized state is a coded point $q(w_j)$ and each subsequent step prepends the applied letter $i_{j+1}$. Since the cycle returns to $x$, $x$ itself is a coded point $q(s_0)$ satisfying $q(s_0) = q(i_m\cdots i_1 s_0)$. By distinctness of the faces $F_z$, $q$ is injective, so $s_0 = (i_m\cdots i_1)^\infty$ is periodic. Thus some cyclic phase has $w_j \in \mathcal{Z}$, where both $H(q(w_j)) = 0$ and $G(q(w_j)) = 0$, forcing $f_{i_{j+1}}(q(w_j)) = 0$, a contradiction. Therefore $P(\mathcal{A}) \le 2\eta$.

For the lower bound on $J(\mathcal{A})$, apply $f_{s_1}\circ\cdots\circ f_{s_n}$ to $q(s^{(n+1)})$ using the chunk string $s = C_1 C_2\cdots$ of Theorem C1. Each suffix $s^{(j)}$ ($2 \le j \le n+1$) belongs to $E_{r_j}$ and satisfies $V(q(s^{(j)})) = 0$, hence $H(q(s^{(j)})) = 0$ and $a(q(s^{(j)})) \ge (1-\eta)e^{-t(r_j+1)}$. Using $\sum_{j=2}^{n+1}(r_j+1) \le n + 2(n+1) = 3n + 2$, the final mass is at least $(1-\eta)^n e^{-t(3n+2)}$. Taking $n$-th roots and letting $n \to \infty$ gives $(1-\eta)e^{-3t} \le J(\mathcal{A}) \le 1$. $\square$

---

### 4.3 Proof of Theorem C3

**Part 1: $P = 0 \implies J = 0$ on every cone.** Let $K$ be any nonzero finite-dimensional closed convex pointed cone, work in $V = \operatorname{span}(K)$ of dimension $d \ge 1$ with mass functional $M$ and base $B$, and fix $b \in B \cap \operatorname{int}_V(K)$. For $y \in K$, let $F(y) = \{w \in K : w \le \alpha y \text{ for some }\alpha > 0\}$ be the minimal cone face containing $y$ (with $F(0) = \{0\}$, and $y \in \operatorname{relint} F(y)$ when $y \ne 0$).

Assume $P(\mathcal{A}) = 0$. For any word $g$ in $\mathcal{A}$, choose $c > 0$ with $g(b) \le cb$. Then $g^{j+1}(b) \le c g^j(b)$, so the faces $F(g^j(b))$ decrease with $j$. If $F(g^{j+1}(b)) = F(g^j(b)) \ne \{0\}$, then $g^{j+1}(b) \ge c' g^j(b)$ for some $c' > 0$, whence iteration yields $r(g) \ge c' > 0$, contradicting $P = 0$. Strict inclusions strictly decrease dimension, so $g^d(b) = 0$. Because every $x \in B$ is dominated by a positive multiple of $b$, $g^d = 0$ identically on $K$. Passing to the compact uniform closure $A$ of $\mathcal{A}|_B$ on $B$ (by Arzelà–Ascoli, extending homogeneously), uniform convergence of fixed finite compositions preserves $g^d = 0$ for every word $g$ in $A$.

Suppose for contradiction that $J = J(\mathcal{A}) = J(A) > 0$. Construct the $\sigma$-invariant probability $\mu$ on $\mathcal{T} \subseteq (B \times A)^{\mathbb{Z}}$ exactly as in Theorem C2, Part A (this uses only compactness and submultiplicativity, not countability of extreme rays). Then $m_i > 0$ for all $i \in \mathbb{Z}$, $\mu$-a.s. Define
$$
u_{j,k} = f_{j-1}\cdots f_{j-k}(b) \qquad (j \in \mathbb{Z},\; k \ge 1).
$$
Since $b \in \operatorname{int}_V(K)$, some $c_0 > 0$ satisfies $x_{j-k} \le c_0 b$, so $(\prod_{i=j-k}^{j-1} m_i) x_j \le c_0 u_{j,k}$, forcing $u_{j,k} \ne 0$ $\mu$-a.s. For fixed $j$, the faces $E_{j,k} = F(u_{j,k})$ decrease in $k$ (by domination of $f_{j-k-1}(b)$ by $b$) and therefore stabilize at a nonzero face $E_j$ from some first finite index $D_j(\omega) \ge 1$ onward. Each event $\{D_j \le k\}$ is Borel, since it equals
$$
\bigcap_{l \ge k} \bigcup_{N \ge 1} \big\{\omega \in \mathcal{T} : N u_{j,l}(\omega) - u_{j,k}(\omega) \in K\big\}.
$$
Picking $k \ge \max(D_j, D_{j+1}-1)$, we have $u_{j,k} \in \operatorname{relint}(E_j)$ and $f_j(u_{j,k}) = u_{j+1,k+1} \in \operatorname{relint}(E_{j+1})$. By mutual domination on $\operatorname{relint}(E_j)$ and domination on $E_j$, each $f_j$ maps $E_j$ into $E_{j+1}$ and $\operatorname{relint}(E_j)$ into $\operatorname{relint}(E_{j+1})$.

By Poincaré recurrence on the countable family of Borel sets $\{D_0 \le k\} \cap U$ ($k \ge 1$, $U$ in a countable open basis of $\Omega$), choose a typical $\omega \in \mathcal{T}$ with all $m_i > 0$, all $D_j < \infty$, and recurrent in every $\{D_0 \le k\} \cap U$ containing it. Fix $k = D_0(\omega)$ and select a return $p \ge k$ with $D_p(\omega) \le k$. Put $h = f_{p-1}\cdots f_0$. Then $h(b) = u_{p,p} \in E_p$ (as $p \ge k \ge D_p$), so $h(K) \subseteq E_p$ by domination; moreover, $u_{0,k} \in \operatorname{relint}(E_0)$ implies $h(u_{0,k}) \in \operatorname{relint}(E_p)$. Along a sequence of returns $n > p$ with $D_n(\omega) \le k$ and $\sigma^n \omega \to \omega$, continuity of the finite composition gives $u_{n,k}(\omega) = u_{0,k}(\sigma^n\omega) \to u_{0,k}(\omega)$, so $h(u_{n,k}) \to h(u_{0,k}) \in \operatorname{relint}(E_p)$. Because all $h(u_{n,k})$ lie in $E_p$ and $\operatorname{relint}(E_p)$ is relatively open in $E_p$, some such $n > p$ satisfies $h(u_{n,k}) \in \operatorname{relint}(E_p)$. Setting $W = f_{n-1}\cdots f_0 = (f_{n-1}\cdots f_p) \circ h$, we obtain
$$
W(u_{n,k}) \in \operatorname{relint}(E_n).
$$
Since $D_n(\omega) \le k$, we also have $u_{n,k} \in E_n$, so $W(u_{n,k})$ dominates a positive multiple of $u_{n,k}$. Iteration forces $r(W) > 0$, contradicting $W^d = 0$. Hence $P = 0 \implies J = 0$.

**Part 2: Exact attainable pairs.** When $K$ has uncountably many extreme rays, $(0,0)$ is attained by the zero map, and every diagonal pair $(c,c)$ ($c > 0$) is attained by the single scalar map $x \mapsto cx$. By Part 1 and $P \le J$, no pair with $P = 0 < J$ or $P > J$ is attainable.

Given any $0 < P_* \le J_* < \infty$, fix $t = 1$ and choose $0 < \eta < 1/4$ small enough that $2\eta / ((1-\eta)e^{-3}) < P_*/J_*$. Take the pair $(f_0, f_1)$ constructed in Theorem C2, Part B, and define for $v \in [0,1]$:
$$
f_i^v(x) = v a(x) P_i(x) + \eta H(x) e_D, \qquad i = 0,1.
$$
Because $f_i^v = v f_i^1 + (1-v) f_i^0$ is a convex combination of order-preserving homogeneous maps, $\mathcal{A}^v = \{f_0^v, f_1^v\}$ satisfies all hypotheses for every $v \in [0,1]$. At $v = 0$, both maps equal $f_0^0(x) = \eta H(x) e_D$. Since every face $F_z$ is proper in $D$ and $e_D \in \operatorname{relint}(D)$, compactness of $T$ gives $u_{n,b}(e_D) > 0$ for all $n, b$, hence $H(e_D) > 0$. For every $x \in B$ and $k \ge 1$, $(f_0^0)^k(x) = \eta H(x) (\eta H(e_D))^{k-1} e_D$ with $H(x) \le 1$, while $(f_0^0)^k(e_D) = (\eta H(e_D))^k e_D$. Thus $J(0) = P(0) = \eta H(e_D) > 0$.

For $0 < v \le w \le 1$, we have $f_i^v \le f_i^w \le (w/v) f_i^v$ in cone order. By homogeneity and monotonicity, every length-$m$ composition obeys $g^v \le g^w \le (w/v)^m g^v$, so $J(v) \le J(w) \le (w/v) J(v)$ and $P(v) \le P(w) \le (w/v) P(v)$. Hence $J$ and $P$ are continuous on $(0,1]$. At $v = 0$, $J(0) = P(0) \le P(v) \le J(v)$, and $J(v)$ is upper semicontinuous at $0$ (as an infimum of continuous finite-length bounds $v \mapsto \sup_{g\in(\mathcal{A}^v)^m}\|g\|_M^{1/m}$), so $J(v) \to J(0)$ and $P(v) \to P(0)$ as $v \downarrow 0$. Therefore $v \mapsto P(v)/J(v)$ is continuous on $[0,1]$, equals $1$ at $v = 0$, and is strictly less than $P_*/J_*$ at $v = 1$. By the intermediate value theorem, some $v \in [0,1]$ satisfies $P(v)/J(v) = P_*/J_*$ (with $v = 0$ giving the single-map diagonal case when $P_* = J_*$, already realized above by $x \mapsto J_* x$). Rescaling both maps by $J_*/J(v)$ realizes $(J_*, P_*)$. $\square$

---

## 5. Verification Scope, Limits, and Literature Notes

- **Proof verification status:** Theorems C1, C2, and C3 are established by the complete analytical proofs in Section 4. No Lean or other interactive proof-assistant formalization is included in this package; formal kernel verification remains open.
- **Supplementary finite checks:** `verification/verify_berger_wang.py` deterministically verifies the algebraic identities, branch/Lipschitz inequalities, symbolic periodic exclusion (all binary periods $\le 12$), chunk-string witness occurrences (positions $1$–$2000$) and $r$-sum bound (positions $2$–$20001$), exact logarithmic inequalities ($r \le 100$), order-preservation algebra on 5,000 sampled comparable pairs in $L_3$ (evaluating $u$ on a 3-point reference subset of $F$ rather than all of $F$), the $hV(p)$-deletion check on $(1,0) \le_K (2,e_1/2)$ (normalized $p' = e_1/4$: distinct output extreme rays $P_i(0) \ne P_i(e_1/4)$ at $h = 2^{-40}$, and the cone-order violation $|2a'P_i(e_1/4) - aP_i(0)| > 2a' - a$ using the 3-point surrogate $u_{\mathrm{ref}}$ at $h = 1/16$ to avoid float64 cancellation; analytically $u(p) \ge V(p)/4 > 0$ for $|p| < 1$), the dominated series bound for $h = 2^{-k}, c = k^{-2}$, selector inequality (1) on a dense grid, and distinctness of a 51-point sample of extreme points for the countable-ray cone in $\mathbb{R}^3$. For C2, the script is supplementary only: it exercises inequality (1) and that sample of the countable-ray example, not Lemmas 1–2 or the Part B maps. These finite checks do not prove the universal statements.
- **Scope:** This package claims only C1, C2, and C3. Exact numerical values of $J$ for the constructed pairs, regularity criteria on arbitrary cones (e.g., the Lipschitz question for general cones), and independent alternative constructions (such as a moment-cone counterexample with exact $r(g) = 2^{-40m}$ or cone-concave interior real-analytic counterexamples) are outside the claims of this package.
- **References (searched 2027-01-01):**
  1. M. A. Berger and Y. Wang, *Bounded semigroups of matrices*, Linear Algebra Appl. 166 (1992), 21–27.
  2. B. Lemmens and R. Nussbaum, *Continuity of the cone spectral radius*, Proc. Amer. Math. Soc. 141(8) (2013), 2741–2754, arXiv:1107.4532v2 (Theorem 2.5 covers continuity of $r$ at maps with countable cone spectrum).
  3. P. Deidda, N. Guglielmi, and F. Tudisco, *Nonlinear Joint Spectral Radius*, arXiv:2507.11314v1 (submitted 2025-07-15).
  4. B. Lins and A. Peperko, *The Berger-Wang formula for order-preserving homogeneous maps on cones*, arXiv:2509.02787v1 (submitted 2025-09-02; Question 2.10, Theorem 2.1, Corollary 4.6, Example 2.7); Linear Algebra Appl. 753 (2027), 82–104 (online Aug 2026; doi:10.1016/j.laa.2026.08.025). The paywalled journal revision full text was not inspected.
  5. Y. Lu and L. Zhang, *Continuity of the cone spectral radius in finite dimensions and on Banach lattices*, arXiv:2612.41643v1 (submitted 2026-12-25). Statement inspected, proof not re-verified here; cited only for Theorem A, the continuity of the cone spectral radius on all finite-dimensional closed cones.
