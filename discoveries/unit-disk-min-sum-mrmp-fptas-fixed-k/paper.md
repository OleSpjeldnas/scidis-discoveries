# Fixed-$k$ Unit-Disk Min-Sum Motion Planning Admits a Deterministic Unicriteria FPTAS

## Abstract

We prove that Min-Sum motion planning for any fixed number $k \ge 1$ of labeled translating unit-disk robots in a compact planar polygonal workspace $W$ with $n$ vertices admits a deterministic unicriteria fully polynomial-time approximation scheme (FPTAS) under the exact contact convention (closed workspace, disjoint open disk interiors, with no clearance or radius relaxation) in the unit-cost exact Real-RAM model. For every fixed $k \ge 1$ and every $\varepsilon \in (0, 1)$, the algorithm runs in $f(k) \cdot n^{c(k)} \cdot (1/\varepsilon)^{d(k)}$ time and either correctly certifies infeasibility or outputs a collision-free piecewise-algebraic motion plan of Min-Sum cost at most $(1 + \varepsilon)\,\mathrm{opt}(I)$. This resolves the open question posed by Bandyapadhyay, Lochet, Saurabh, and Xue (`arXiv:2610.20244v2`, Sec. 8). The core geometric engine replaces the finite convex covers unavailable for curved disk configuration spaces with a polynomial-size $(1 + \varepsilon)$-quasiconvex closed semi-algebraic cell cover of any bounded semi-algebraic set in $\mathbb{R}^d$. The proof is written by hand (not machine-checked), the fixed-$k$ exponents are astronomically large ($B(2k) \sim 6^{2k}$, $E(2k) \sim 2^{2k}$), and no bit-complexity bound is claimed.

---

## 1. Problem, Prior Work, and Contribution

Multi-robot motion planning (MRMP) asks to route $k$ labeled robots inside a compact planar polygonal workspace $W \subset \mathbb{R}^2$ with $n$ vertices from a start configuration $s$ to a target configuration $t$ while avoiding collisions among robots and with $\partial W$. Under the **Min-Sum** objective, we minimize the total Euclidean distance traveled across all $k$ robots.

**Prior work.** Agarwal, Halperin, Sharir, and Steiger [AHSS24] gave a near-optimal Min-Sum algorithm for two square robots in a polygonal environment. Agarwal, Holmgren, and Steiger [AHS26] obtained near-optimal Min-Sum motion planning for translating unit disks in a planar polygonal environment, but with a bicriteria radius relaxation rather than exact contact. Bandyapadhyay, Lochet, Saurabh, and Xue [BLSX26] proved an FPTAS for fixed-$k$ polygonal robots by constructing a polynomial-size **convex** cover of the semi-linear free space. They observed that for unit-disk robots with $k \ge 2$, the curved quadratic contact boundaries ($\|p_i - p_j\|_2^2 = 4$ and $\|p_i - v\|_2^2 = 1$) preclude any finite cover by convex sets, and explicitly asked in Sec. 8 whether fixed-$k$ unit-disk Min-Sum MRMP admits an FPTAS.

**Contribution.** We answer this question in the affirmative by establishing two analytical theorems and a supporting deterministic verification suite:

1. **Theorem 1 (`#t1`):** A deterministic unicriteria FPTAS for fixed-$k$ translating unit-disk Min-Sum MRMP under exact contact in the unit-cost exact Real-RAM model, running in time $f(k) \cdot n^{c(k)} \cdot (1/\varepsilon)^{d(k)}$.
2. **Theorem 5 (`#t2`):** A general inductive $(1 + \varepsilon)$-quasiconvex closed cover theorem for any bounded semi-algebraic set $X \subset \mathbb{R}^d$ defined by $m$ polynomials of degree at most $D \ge 2$, with cover size and construction time $A(d, D) \cdot m^{B(d, D)} \cdot (1/\varepsilon)^{E(d, D)}$, where $E(d, D) = O(d \cdot 2^d)$ and $B(d, D) = O(6^d)$.
3. **Supporting checks (`#c1`):** A deterministic standard-library Python script checking the exact-rational approximation ratio, parameter inequalities for Lemmas 4 and 6, the recurrence exponent table for $k = 1, \dots, 5$, adversarial grazing and clamped-lift stress tests, and two illustrative $k = 2$ zero-clearance instances.

---

## 2. Setup, Definitions, and Assumptions

Let $W \subset \mathbb{R}^2$ be a compact planar polygonal workspace (possibly with polygonal holes) with $n$ vertices, and let $k \ge 1$ be a fixed integer. We consider $k$ labeled translating unit-disk robots $D_1, \dots, D_k$ of radius $1$. When robot $i$ is centered at $p_i \in \mathbb{R}^2$, it occupies the closed unit disk $D(p_i) = \{x \in \mathbb{R}^2 : \|x - p_i\|_2 \le 1\}$.

Under the exact **closed-workspace / disjoint-open-interior** contact convention (no clearance $\delta > 0$ and no radius relaxation):
- A joint configuration $p = (p_1, \dots, p_k) \in (\mathbb{R}^2)^k = \mathbb{R}^{2k}$ is **collision-free** ($p \in \mathcal{F}$) if and only if:
  1. $D(p_i) \subseteq W$ for all $i \in \{1, \dots, k\}$ (equivalently, $p_i \in F := W \ominus D(0)$), and
  2. $\mathrm{int}(D(p_i)) \cap \mathrm{int}(D(p_j)) = \emptyset$ for all $1 \le i < j \le k$, i.e., $\|p_i - p_j\|_2 \ge 2$.
  Wall contact and pairwise disk–disk tangency ($\|p_i - p_j\|_2 = 2$) are permitted.
- Given start and target configurations $s, t \in \mathbb{R}^{2k}$, a **motion plan** is a continuous rectifiable curve $\pi = (\pi_1, \dots, \pi_k) : [0, 1] \to \mathcal{F}$ with $\pi(0) = s$ and $\pi(1) = t$.
- Equip $\mathbb{R}^{2k}$ with the **Min-Sum norm** $\|v\|_+ := \sum_{i=1}^k \|v_i\|_2$ for $v = (v_1, \dots, v_k) \in (\mathbb{R}^2)^k$, and write $d_+(p, q) := \|p - q\|_+$. The **Min-Sum cost** of $\pi$ is
  $$\mathrm{cost}(\pi) = \sum_{i=1}^k \mathrm{len}_2(\pi_i) = \mathrm{len}_+(\pi) := \sup_{0 = \tau_0 < \tau_1 < \dots < \tau_r = 1} \sum_{j=1}^r \|\pi(\tau_j) - \pi(\tau_{j-1})\|_+.$$
- Let $\mathrm{opt}(I) := \inf_\pi \mathrm{cost}(\pi)$ over all collision-free motion plans $\pi$ from $s$ to $t$ (with $\mathrm{opt}(I) = +\infty$ if $s$ and $t$ lie in different connected components of $\mathcal{F}$).

A subset $C \subseteq \mathbb{R}^d$ is **$(1 + \varepsilon)$-quasiconvex** (in Euclidean norm) if for every $p, q \in C$ there exists a piecewise-algebraic curve $\gamma : [0, 1] \to C$ from $p$ to $q$ with $\mathrm{len}_2(\gamma) \le (1 + \varepsilon)\|q - p\|_2$.

For any $\alpha \ge 0$ and $s = (s_1, \dots, s_k) \in \mathbb{R}^{2k}$, define the closed $\ell_\infty$-box
$$\square_\alpha(s) := \big\{p = (p_1, \dots, p_k) \in \mathbb{R}^{2k} : \|p_i - s_i\|_\infty \le \alpha \text{ for all } i \in \{1, \dots, k\}\big\}.$$

**Model of computation.** We work in the standard unit-cost exact **Real-RAM** model of computational geometry (as in [BLSX26] and [BPR06]), where elementary arithmetic operations, exact comparisons of finite sums of real algebraic distances, and exact real algebraic root isolation / Thom-encoding sign evaluations of bounded-degree polynomials take $O(1)$ time. No bit-complexity claim is made.

---

## 3. Main Results

<a id="t1"></a>
### Claim T1 — Unicriteria FPTAS for Fixed-$k$ Unit-Disk Min-Sum MRMP (Theorem 1)

For every fixed integer $k \ge 1$, there exist computable constants $f(k), c(k), d(k) > 0$ and a deterministic algorithm that, given any compact planar polygonal workspace $W$ with $n$ vertices, configurations $s, t \in \mathbb{R}^{2k}$, and $\varepsilon \in (0, 1)$, runs in unit-cost exact Real-RAM time
$$f(k) \cdot n^{c(k)} \cdot (1/\varepsilon)^{d(k)}$$
and either correctly reports that no collision-free motion plan from $s$ to $t$ exists in $\mathcal{F}$, or outputs an explicit collision-free piecewise-algebraic motion plan $\pi : [0, 1] \to \mathcal{F}$ from $s$ to $t$ satisfying $\mathrm{cost}(\pi) \le (1 + \varepsilon)\,\mathrm{opt}(I)$.

*Evidence status:* Written analytical proof in Section 4 (not machine-checked).

<a id="t2"></a>
### Claim T2 — Polynomial-Size $(1 + \varepsilon)$-Quasiconvex Semi-Algebraic Cover (Theorem 5)

For every fixed dimension $d \ge 1$ and degree bound $D \ge 2$ (families of degree $\le 1$ are subsumed by $D = 2$), there exist computable constants $A(d, D), B(d, D), E(d, D) > 0$ such that for any bounded semi-algebraic set $X \subset \mathbb{R}^d$ defined by a Boolean formula of size $\mathrm{poly}(m)$ over $m \ge 1$ polynomials $\mathcal{P}$ of degree $\le D$ and any $\varepsilon \in (0, 1)$, one can deterministically construct in time $A(d, D)\cdot m^{B(d, D)} \cdot (1/\varepsilon)^{E(d, D)}$ a family $\mathcal{C}_\varepsilon$ of closed semi-algebraic cells satisfying:
1. $\overline{X} = \bigcup_{C \in \mathcal{C}_\varepsilon} C$ (in particular, if $X$ is closed, $X = \bigcup_{C \in \mathcal{C}_\varepsilon} C$), and each $C \in \mathcal{C}_\varepsilon$ is the closure $C = \overline{C^\circ}$ of a $(1 + \varepsilon)$-quasiconvex subset $C^\circ \subseteq X$;
2. each $C \in \mathcal{C}_\varepsilon$ is $(1 + \varepsilon)$-quasiconvex in Euclidean norm, with an explicit recursive algebraic clamped-lift realization returning a piecewise-algebraic curve of $O_{d,D}(1)$ pieces between any $p, q \in C$;
3. $|\mathcal{C}_\varepsilon| \le A(d, D) \cdot m^{B(d, D)} \cdot (1/\varepsilon)^{E(d, D)}$, with $E(d, D) = O(d \cdot 2^d)$ and $B(d, D) = O(6^d)$; and each $C \in \mathcal{C}_\varepsilon$ is defined by $O_{d,D}(m^{B'(d,D)})$ polynomials of degree $O_{d,D}(1)$.

*Evidence status:* Written analytical proof in Section 4 (not machine-checked).

<a id="c1"></a>
### Claim C1 — Supporting Deterministic Verification Checks

A self-contained standard-library script (`verification/verify_checks.py`) deterministically verifies:
1. Exact rational positivity of $(1 + \varepsilon) - (1 + \varepsilon/4)(1 + 2\varepsilon/5)$ on 7 sample values $\varepsilon \in (0, 1)$, floating-point grid checks of Lemma 4 (max overhead/$\varepsilon = 0.273029 < 0.31$) and Lemma 6 (max overhead/$\varepsilon = 0.209063 < 0.25$), and the Theorem 5 recurrence exponent table for $k = 1, \dots, 5$;
2. 15 numerical grazing-fraction stress tests for Lemma 2 across ultra-thin ellipses ($\delta \in \{10^{-2}, 10^{-4}, 10^{-6}\}$), a near-tangent unit-disk boundary circle, and a cuspidal cubic;
3. 4 numerical stress tests of Lemma 4's algebraic clamped lift (including the $\lambda$-shrunken open-band lift) across moderate and steep slopes; and
4. 2 illustrative $k = 2$ zero-clearance unit-disk instances (a width-$2$ corridor and a symmetric two-disk swap).

*Evidence status:* Exact/deterministic computation for the script assertions only. This claim is supporting sanity evidence and does **not** prove `T1` or `T2`.

---

## 4. Method, Construction, and Evidence

The proof proceeds in six modular steps: exact semi-algebraic encoding (Lemma 1), grazing-direction measure bound (Lemma 2), deterministic two-sided direction net (Lemma 3), purely algebraic clamped-lift lemma (Lemma 4), inductive $(1 + \varepsilon)$-quasiconvex semi-algebraic cover (Theorem 5, proving `T2`), and end-to-end FPTAS via Euclidean-to-Min-Sum conversion (Lemma 6), single-cover bottleneck bracketing (Lemma 7), and portal-graph Dijkstra (proving `T1`).

### 4.1 Exact Semi-Algebraic Formulation (Lemma 1)

**Lemma 1 (Exact Semi-Algebraic Representation).**
*For any compact polygonal workspace $W \subset \mathbb{R}^2$ with $n$ vertices, fixed $k \ge 1$, $s \in \mathbb{R}^{2k}$, and $\alpha \ge 0$, the set $X = \mathcal{F} \cap \square_\alpha(s) \subset \mathbb{R}^{2k}$ is a compact semi-algebraic set defined by a quantifier-free Boolean formula of size $O(kn + k^2)$ over a family $\mathcal{P}$ of $m = O(kn + k^2)$ polynomials in $\mathbb{R}[x_1, \dots, x_{2k}]$, each of total degree at most $2$. Moreover, $\mathcal{P}$ and the formula can be constructed in $O(n \log n + kn + k^2)$ time.*

**Proof.**
First, for any $p_i \in \mathbb{R}^2$, we claim $D(p_i) \subseteq W \iff (p_i \in W \wedge \mathrm{dist}(p_i, \partial W) \ge 1)$.
- ($\Rightarrow$) If $D(p_i) \subseteq W$, then $p_i \in W$, and the open unit disk $B(p_i, 1) \subset D(p_i) \subseteq W$ is an open subset of $W$, so $B(p_i, 1) \subseteq \mathrm{int}(W)$, whence $B(p_i, 1) \cap \partial W = \emptyset$ and $\mathrm{dist}(p_i, \partial W) \ge 1$.
- ($\Leftarrow$) If $p_i \in W$ and $\mathrm{dist}(p_i, \partial W) \ge 1$, then $B(p_i, 1)$ is connected, meets $W$ at $p_i$, and is disjoint from $\partial W$; therefore $B(p_i, 1) \subseteq W$. Because $W$ is closed, $D(p_i) = \overline{B(p_i, 1)} \subseteq W$.

Next, triangulate $W$ into $q = O(n)$ closed triangles $T_1, \dots, T_q$ in $O(n \log n)$ time. Each condition $p_i \in T_r$ is a conjunction of $3$ closed linear half-plane inequalities, so $p_i \in W = \bigcup_{r=1}^q T_r$ uses $3q = O(n)$ linear polynomials per robot.

Since $\partial W$ is the union of its $n$ closed boundary edges $E(W)$ (assuming without loss of generality that consecutive polygon vertices are distinct), $\mathrm{dist}(p_i, \partial W) \ge 1 \iff \bigwedge_{e \in E(W)} \mathrm{dist}(p_i, e) \ge 1$. For a single edge $e = [u, v]$ with unit normal $\hat{n}_e$, define the linear slab functions $L_u(p_i) = (p_i - u)\cdot (v - u)$ and $L_v(p_i) = (p_i - v)\cdot (u - v)$. A point $p_i$ projects orthogonally onto the open segment $(u, v)$ iff $L_u(p_i) > 0$ and $L_v(p_i) > 0$, in which case $\mathrm{dist}(p_i, e) = |(p_i - u)\cdot \hat{n}_e|$. Outside the slab, $\mathrm{dist}(p_i, e) = \min(\|p_i - u\|_2, \|p_i - v\|_2)$. Hence
$$\mathrm{dist}(p_i, e) \ge 1 \iff \big(\|p_i - u\|_2^2 \ge 1 \wedge \|p_i - v\|_2^2 \ge 1\big) \wedge \big(L_u(p_i) \le 0 \vee L_v(p_i) \le 0 \vee (p_i - u)\cdot \hat{n}_e \ge 1 \vee (p_i - u)\cdot \hat{n}_e \le -1\big),$$
which uses $6$ polynomials of degree $\le 2$ per edge per robot ($6kn$ polynomials total).

Pairwise disjointness of open disk interiors is $\|p_i - p_j\|_2^2 - 4 \ge 0$ for all $1 \le i < j \le k$ ($\binom{k}{2}$ degree-$2$ polynomials). Membership in $\square_\alpha(s)$ adds $4k$ linear polynomials. Thus $m = O(kn + k^2)$ polynomials of degree $\le 2$ suffice. Since $\mathcal{F}$ is closed and $\square_\alpha(s)$ is compact, $X$ is compact. $\blacksquare$

### 4.2 Elementary Grazing-Direction Measure Bound (Lemma 2)

Let $d \ge 2$ and let $P \in \mathbb{R}[x_1, \dots, x_d]$ be a nonzero polynomial of total degree $\le D$, with zero set $Z = \{x \in \mathbb{R}^d : P(x) = 0\}$. Let $P_{\mathrm{red}}$ be the square-free part of $P$ (same zero set $Z$, total degree $\le D$). Define $\mathrm{Sing}(Z) := \{z \in Z : \nabla P_{\mathrm{red}}(z) = 0\}$ and $Z_{\mathrm{reg}} := Z \setminus \mathrm{Sing}(Z)$. For $z \in Z_{\mathrm{reg}}$, let $n(z) := \nabla P_{\mathrm{red}}(z) / \|\nabla P_{\mathrm{red}}(z)\|_2$ be the unit normal.

For any point $x_0 \in \mathbb{R}^d \setminus Z$ and $\eta \in (0, 1)$, define the **$\eta$-grazing direction set** from $x_0$ as
$$B_Z(x_0, \eta) := \Big\{v \in S^{d-1} : \exists r > 0 \text{ with } x_0 + rv \in \mathrm{Sing}(Z) \text{ or } \big(x_0 + rv \in Z_{\mathrm{reg}} \text{ and } |v \cdot n(x_0 + rv)| < \eta\big)\Big\}.$$

**Lemma 2 (Grazing-Direction Measure Bound).**
*For every $d \ge 2$, $D \ge 1$, nonzero polynomial $P \in \mathbb{R}[x_1, \dots, x_d]$ of degree $\le D$, point $x_0 \in \mathbb{R}^d \setminus Z$, and $\eta \in (0, 1)$,*
$$\frac{\mathrm{Vol}_{d-1}(B_Z(x_0, \eta))}{\mathrm{Vol}_{d-1}(S^{d-1})} \le C_A(d, D) \cdot \eta,$$
*where $C_A(d, D)$ depends only on $d$ and $D$.*

**Proof.**
Translate coordinates so that $x_0 = 0$; then $P_{\mathrm{red}}(0) \ne 0$. If $\eta \ge 1/2$, the bound holds trivially with $C_A(d, D) \ge 2$, so assume $\eta \in (0, 1/2)$.

**Step 1 (Dimension reduction $d \to 2$ via Fubini on $UT(S^{d-1})$).**
Since $P_{\mathrm{red}}$ is square-free, $\mathrm{Sing}(Z)$ has real dimension $\le d - 2$, so its radial projection $\rho(\mathrm{Sing}(Z)) = \{z/\|z\|_2 : z \in \mathrm{Sing}(Z)\}$ has $(d-1)$-dimensional measure $0$ on $S^{d-1}$. Likewise, by Sard's theorem applied to the smooth radial projection $\rho : Z_{\mathrm{reg}} \to S^{d-1}$, the set of critical values $\{v \in S^{d-1} : \exists z \in Z_{\mathrm{reg}} \cap \mathbb{R}_{>0}v \text{ with } v \cdot n(z) = 0\}$ has $(d-1)$-dimensional measure $0$.

For every remaining $v \in B_Z(0, \eta)$, there exists $z = r v \in Z_{\mathrm{reg}}$ ($r > 0$) with $0 < |v \cdot n(z)| < \eta$. Since $v \cdot \nabla P_{\mathrm{red}}(rv) \ne 0$, the implicit function theorem gives a locally smooth root branch $r(\tilde{v}) > 0$ on a neighborhood of $v$ in $S^{d-1}$ with $P_{\mathrm{red}}(r(\tilde{v})\tilde{v}) = 0$. Differentiating along any unit tangent vector $u \in T_v S^{d-1}$ (so $u \perp v$) yields
$$\nabla P_{\mathrm{red}}(z) \cdot \big((D_u r(v)) v + r(v) u\big) = 0 \implies D_u(\ln r(v)) = -\frac{n(z) \cdot u}{n(z) \cdot v}.$$
Thus the spherical gradient $w := \nabla_{S^{d-1}} \ln r(v) \in T_v S^{d-1}$ has Euclidean norm
$$\|w\|_2 = \frac{\sqrt{1 - (n(z)\cdot v)^2}}{|n(z)\cdot v|} > \frac{\sqrt{1 - \eta^2}}{\eta}.$$

Let $u$ be uniform on the unit sphere $S^{d-2}_v = \{u \in T_v S^{d-1} : \|u\|_2 = 1\}$, and let $u_1 = (w / \|w\|_2) \cdot u$.
- If $d = 2$, $|u_1| = 1 \ge \frac{1}{\sqrt{2(d-1)}}$ with probability $1$.
- If $d \ge 3$, letting $g = (g_1, \dots, g_{d-1}) \sim \mathcal{N}(0, I_{d-1})$ so $u \stackrel{d}{=} g/\|g\|_2$ is independent of $\|g\|_2$, we have $\mathbb{E}[u_1^2] = \frac{1}{d-1}$ and $\mathbb{E}[u_1^4] = \frac{\mathbb{E}[g_1^4]}{\mathbb{E}[\|g\|_2^4]} = \frac{3}{(d-1)(d+1)}$. By the Paley–Zygmund inequality applied to $Y = u_1^2 \ge 0$:
  $$\Pr_{u \in S^{d-2}_v}\left[|u_1| \ge \frac{1}{\sqrt{2(d-1)}}\right] = \Pr\left[Y \ge \frac{1}{2}\mathbb{E}[Y]\right] \ge \frac{(\mathbb{E}[Y])^2}{4\mathbb{E}[Y^2]} = \frac{d+1}{12(d-1)} > \frac{1}{12}.$$

Let $M := \frac{\sqrt{1-\eta^2}}{\eta\sqrt{2(d-1)}}$. Let $UT(S^{d-1}) = \{(v, u) \in S^{d-1} \times S^{d-1} : v \perp u\}$ carry its unique $O(d)$-invariant probability measure $\mu_{UT}$, and let $\mathcal{E}(M) \subseteq UT(S^{d-1})$ be the set of pairs $(v, u)$ for which some positive simple root $r(v)$ of $P_{\mathrm{red}}(rv) = 0$ satisfies $|D_u \ln r(v)| > M$. Disintegrating $\mu_{UT}$ by $v \sim \mathrm{Unif}(S^{d-1})$ and $u \sim \mathrm{Unif}(S^{d-2}_v)$ gives
$$\mu_{UT}(\mathcal{E}(M)) \ge \frac{1}{12} \frac{\mathrm{Vol}_{d-1}(B_Z(0, \eta))}{\mathrm{Vol}_{d-1}(S^{d-1})}.$$
On the other hand, $\mu_{UT}$ is also obtained by sampling an oriented $2$-plane $\Pi \subset \mathbb{R}^d$ uniformly from the oriented Grassmannian $\widetilde{\mathrm{Gr}}(2, d)$ and then sampling $(v(\theta), u(\theta)) = (\cos\theta\,e_1 + \sin\theta\,e_2, -\sin\theta\,e_1 + \cos\theta\,e_2)$ uniformly on $S^1_\Pi = S^{d-1} \cap \Pi$. For every $\Pi$, $P_\Pi := P_{\mathrm{red}}|_{\Pi}$ is a bivariate polynomial of degree $\le D$ with $P_\Pi(0) = P_{\mathrm{red}}(0) \ne 0$, and any simple root $r(v)$ of $P_{\mathrm{red}}(rv) = 0$ is a root of the square-free part $P_{\Pi,\mathrm{red}}(rv) = 0$ with $D_u \ln r(v) = r'(\theta)/r(\theta)$. Hence it suffices to prove the $d = 2$ bound: for every square-free bivariate polynomial $P(x, y)$ of degree $\le D$ with $P(0, 0) \ne 0$ and every $M \ge 2$, the set
$$E_{2\mathrm{D}}(M) := \Big\{\theta \in [0, 2\pi) : \exists \text{ simple positive root } r(\theta) \text{ of } P(r\cos\theta, r\sin\theta) = 0 \text{ with } \Big|\frac{r'(\theta)}{r(\theta)}\Big| > M\Big\}$$
has Lebesgue measure $\mathrm{meas}(E_{2\mathrm{D}}(M)) \le C_5(D) / M$. (For $\eta \in (0, 1/2)$, $M \ge \frac{\sqrt{3}}{2\eta\sqrt{2(d-1)}}$, and the bound for $M < 2$ is absorbed into $C_A(d, D)$ since $\eta \ge \frac{\sqrt{3}}{4\sqrt{2(d-1)}}$.)

**Step 2 (Elementary proof of the $d = 2$ bound).**
Cover $[0, 2\pi)$ by $4$ rotated copies of $[-\pi/4, \pi/4]$. By rotational symmetry, it suffices to bound $\mathrm{meas}(E_{2\mathrm{D}}(M) \cap [-\pi/4, \pi/4])$. Substitute $t = \tan\theta \in [-1, 1]$ and $u = r\cos\theta > 0$ (so $x = u$, $y = ut$). Since $\frac{dt}{d\theta} = \sec^2\theta \in [1, 2]$, $\frac{d\theta}{dt} = \cos^2\theta \le 1$, and $\frac{d}{d\theta}\ln u = \frac{r'(\theta)}{r(\theta)} - \tan\theta$, for $M \ge 2$ we have
$$\Big|\frac{r'(\theta)}{r(\theta)}\Big| > M \implies \Big|\frac{d}{d\theta}\ln u\Big| > M - 1 \ge \frac{M}{2} \implies \Big|\frac{u'(t)}{u(t)}\Big| = \cos^2\theta\Big|\frac{d}{d\theta}\ln u\Big| > \frac{M}{4} =: M'.$$
Write $Q(u, t) := P(u, ut) = \sum_{k=0}^D h_k(t) u^k$, where each $h_k \in \mathbb{R}[t]$ has $\deg(h_k) \le D$ and $h_0(t) = P(0, 0) \ne 0$ is a nonzero constant. Let $E_+(M') \subseteq [-1, 1]$ be the set of $t$ where some simple positive root $u(t)$ of $Q(u, t) = 0$ satisfies $u'(t)/u(t) > M'$ (and $E_-(M')$ for $u'(t)/u(t) < -M'$, bounded identically under $t \mapsto -t$).

*Component count:* By the implicit function theorem, $u'(t) = -Q_t(u, t) / Q_u(u, t)$, so $u'(t)/u(t) = M'$ iff $R(u, t) := Q_t(u, t) + M' u Q_u(u, t) = 0$. The polynomials $Q$ and $R$ share no common factor of positive degree in $\mathbb{C}[u, t]$: an irreducible factor $F(u, t)$ dividing $Q$ cannot depend on $t$ alone (since $Q(0, t) = h_0(t) = P(0, 0)$ is a nonzero constant), cannot be $u$ (again since $h_0 \ne 0$), and therefore has a generic smooth complex branch $u(t) \not\equiv 0$; if $F \mid R$ as well, then $u'(t)/u(t) \equiv M'$, forcing $u(t) = c e^{M' t}$ ($c \ne 0$) to be algebraic over $\mathbb{C}(t)$, which is impossible. By Bézout's theorem, $Q = R = 0$ has at most $(\deg Q)(\deg R) \le (2D)^2 = 4D^2$ solutions. Together with $\{-1, 1\}$, the roots of the leading coefficient of $Q$, and the roots of $\mathrm{Disc}_u(Q)(t)$ (at most $O(D^2)$ points), these partition $[-1, 1]$ into $O(D^2)$ open subintervals on each of which the $\le D$ positive root branches of $Q(u, t) = 0$ are smooth, non-crossing, and of constant sign for $u'(t)/u(t) - M'$. Hence $E_+(M')$ is a union of at most $K(D) = O(D^3)$ intervals $I$ on each of which a single smooth positive branch $u(t) > 0$ satisfies $u'(t)/u(t) > M'$.

*Length bound on a single interval $I = [t_1, t_2]$ of length $\Delta = t_2 - t_1$:*
At every $t \in I$, $\sum_{k=0}^D h_k(t) u(t)^k = 0$ with $h_0(t) \ne 0$. Let $k_1(t) \in \{0, \dots, D\}$ maximize $|h_k(t) u(t)^k|$ and let $k_2(t) \ne k_1(t)$ maximize $|h_k(t) u(t)^k|$ over $k \ne k_1(t)$. By the triangle inequality,
$$|h_{k_2}(t) u(t)^{k_2}| \le |h_{k_1}(t) u(t)^{k_1}| = \Big|\sum_{k \ne k_1} h_k(t) u(t)^k\Big| \le D |h_{k_2}(t) u(t)^{k_2}|.$$
Hence both $h_{k_1}(t), h_{k_2}(t)$ are nonzero and, taking logarithms and dividing by $|k_2 - k_1| \ge 1$,
$$\Big|\ln u(t) - F_{k_1(t), k_2(t)}(t)\Big| \le \ln D, \qquad F_{j, k}(t) := \frac{1}{k - j}\ln\Big|\frac{h_j(t)}{h_k(t)}\Big|.$$
Partition $I$ into the $\binom{D+1}{2}$ measurable sets $A_{j,k} = \{t \in I : \{k_1(t), k_2(t)\} = \{j, k\}\}$ ($0 \le j < k \le D$), and choose $(j, k)$ with $\mathrm{meas}(A_{j,k}) \ge \Delta / \binom{D+1}{2}$. Neither $h_j$ nor $h_k$ is identically zero; factor them over $\mathbb{C}$ as $h_j(t) = c_j \prod_{r=1}^{d_j}(t - \alpha_r)$ and $h_k(t) = c_k \prod_{s=1}^{d_k}(t - \beta_s)$ ($d_j, d_k \le D$). Let $R := \{\mathrm{Re}(\alpha_r)\} \cup \{\mathrm{Re}(\beta_s)\} \subset \mathbb{R}$, so $|R| \le 2D$.

Set $\rho := \frac{\Delta}{8D\binom{D+1}{2}}$ and remove the open intervals $(w - \rho, w + \rho)$ ($w \in R$) from $I$. The total removed measure is at most $4D\rho = \frac{\Delta}{2\binom{D+1}{2}}$, so $A'_{j,k} := A_{j,k} \setminus \bigcup_{w \in R}(w - \rho, w + \rho)$ has measure at least $\frac{\Delta}{2\binom{D+1}{2}}$ and is covered by at most $2D + 1$ connected components of $I \setminus \bigcup_{w \in R}(w - \rho, w + \rho)$. By pigeonhole, some single connected component $J$ satisfies $\mathrm{meas}(A'_{j,k} \cap J) \ge \frac{\Delta}{2(2D+1)\binom{D+1}{2}}$. Pick $a, b \in A'_{j,k} \cap J$ with $b - a \ge \frac{\Delta}{4(2D+1)\binom{D+1}{2}} =: c_1(D)\Delta$.

Since $u'(t)/u(t) > M'$ on $[a, b] \subseteq I$,
$$\ln u(b) - \ln u(a) > M'(b - a) \ge c_1(D) M' \Delta.$$
Conversely, because $a, b \in A'_{j,k}$,
$$\ln u(b) - \ln u(a) \le |F_{j,k}(b) - F_{j,k}(a)| + 2\ln D.$$
For every complex root $\alpha = x_0 + i y_0$ of $h_j$ or $h_k$, since $a, b$ lie in the same connected component $J$ of $\mathbb{R} \setminus (x_0 - \rho, x_0 + \rho)$, both $a - x_0$ and $b - x_0$ have the same sign with $|a - x_0|, |b - x_0| \ge \rho$ and $|b - a| \le \Delta$. Therefore
$$\frac{|b - \alpha|^2}{|a - \alpha|^2} = \frac{(b - x_0)^2 + y_0^2}{(a - x_0)^2 + y_0^2} \le \max\!\left(1, \frac{(b - x_0)^2}{(a - x_0)^2}\right) \le \left(1 + \frac{\Delta}{\rho}\right)^2,$$
and symmetrically $|a - \alpha| / |b - \alpha| \le 1 + \Delta/\rho$. Thus $|\ln|b - \alpha| - \ln|a - \alpha|| \le \ln(1 + \Delta/\rho) = \ln(1 + 8D\binom{D+1}{2})$. Summing over all $d_j + d_k \le 2D$ roots gives
$$c_1(D) M' \Delta < 2D\ln\!\left(1 + 8D\binom{D+1}{2}\right) + 2\ln D \implies \Delta \le \frac{C_4(D)}{M'}.$$
Summing over all $\le K(D)$ intervals of $E_+(M')$ and $E_-(M')$ and all $4$ quadrants yields $\mathrm{meas}(E_{2\mathrm{D}}(M)) \le C_5(D)/M$, completing the proof. $\blacksquare$

### 4.3 Deterministic Direction Net on $S^{d-1}$ (Lemma 3)

Let $\mathcal{P} = \{P_1, \dots, P_m\} \subset \mathbb{R}[x_1, \dots, x_d]$ be a family of $m \ge 1$ nonzero polynomials of degree $\le D$, with zero sets $Z_i = \{P_i = 0\}$. For any $x_0 \in \mathbb{R}^d \setminus Z$ and $\eta \in (0, 1)$, define the **two-sided $\eta$-grazing direction set**
$$\widetilde{B}_Z(x_0, \eta) := B_Z(x_0, \eta) \cup (-B_Z(x_0, \eta)).$$
By Lemma 2 and central symmetry of $S^{d-1}$, $\mathrm{Vol}_{d-1}(\widetilde{B}_Z(x_0, \eta)) / \mathrm{Vol}_{d-1}(S^{d-1}) \le 2 C_A(d, D) \cdot \eta$.

**Lemma 3 (Deterministic Two-Sided Non-Grazing Direction Net).**
*For every fixed $d \ge 2$ and $D \ge 1$, there exist explicit constants $c_\eta(d, D) > 0$ and $C_{\mathrm{net}}(d, D) > 0$ such that for $\eta = \frac{c_\eta(d, D)}{m} \in (0, 1/2)$ and $M = \lceil C_{\mathrm{net}}(d, D) \cdot m \rceil$, the deterministic direction set $\mathcal{V}_M \subset S^{d-1}$ obtained by projecting the centers of the $2d M^{d-1}$ grid $(d-1)$-cubes on the $2d$ faces of $\partial[-1, 1]^d$ radially onto $S^{d-1}$ satisfies:*
1. $|\mathcal{V}_M| = 2d M^{d-1} = O_{d,D}(m^{d-1})$, and
2. *for every point $x \in \mathbb{R}^d \setminus \bigcup_{i=1}^m Z_i$, there exists $v \in \mathcal{V}_M$ such that $v \notin \bigcup_{i=1}^m \widetilde{B}_{Z_i}(x, \eta)$.*

**Proof.**
Fix $x \in \mathbb{R}^d \setminus \bigcup_{i=1}^m Z_i$, and let $\pi : \partial[-1, 1]^d \to S^{d-1}$ be the radial projection $\pi(y) = y / \|y\|_2$. Its Jacobian determinant on each face of $\partial[-1, 1]^d$ is $\|y\|_2^{-d} \in [d^{-d/2}, 1]$. Setting $B := \pi^{-1}\!\big(\bigcup_{i=1}^m \widetilde{B}_{Z_i}(x, \eta)\big) \subseteq \partial[-1, 1]^d$, Lemma 2 implies that the fraction of the $(d-1)$-dimensional area of $\partial[-1, 1]^d$ occupied by $B$ is at most
$$\frac{\mathrm{Area}(B)}{2d \cdot 2^{d-1}} \le \frac{d^{d/2}\mathrm{Vol}_{d-1}(S^{d-1})}{2d \cdot 2^{d-1}} \cdot 2 m C_A(d, D) \eta =: 2 C'_A(d, D) m \eta.$$
Choosing $c_\eta(d, D) := \min\big(\frac{1}{8 C'_A(d, D)}, \frac{1}{3}\big)$ gives $\mathrm{Area}(B) / \mathrm{Area}(\partial[-1, 1]^d) \le 1/4$.

Next, bound the number of grid $(d-1)$-cubes on $\partial[-1, 1]^d$ that intersect the boundary of $B$. Fix any face $F \cong [-1, 1]^{d-1}$ of $\partial[-1, 1]^d$, and for each $i \in \{1, \dots, m\}$, replace $P_i$ by its square-free part and set $B_{i, F} := F \cap \pi^{-1}(\widetilde{B}_{Z_i}(x, \eta))$. Because $P_i(x) \ne 0$, the value $r = 0$ never satisfies $P_i(x + ry) = 0$; hence $y \in B_{i, F}$ if and only if
$$\exists r \in \mathbb{R}:\quad P_i(x + ry) = 0 \;\wedge\; \Big(\|\nabla P_i(x + ry)\|_2^2 = 0 \;\vee\; \big(y \cdot \nabla P_i(x + ry)\big)^2 < \eta^2 \|y\|_2^2 \|\nabla P_i(x + ry)\|_2^2\Big).$$
This first-order formula has a single existentially quantified variable $r$ and $3$ polynomials in $(r, y)$ of total degree at most $4D$. By one-variable quantifier elimination / Collins CAD projection in $r$ [BPR06, Thm. 14.16 & Alg. 11.2], $B_{i, F}$ is defined by a quantifier-free Boolean formula over a finite family $\mathcal{H}_{i, F}$ of at most $N_1(D)$ polynomials in the $(d-1)$ face coordinates $y \in F$, each of total degree at most $D_1(D)$. Discard every polynomial in $\mathcal{H}_{i, F}$ that vanishes identically on $F$, leaving $\mathcal{H}^*_{i, F}$ with $|\mathcal{H}^*_{i, F}| \le N_1(D)$. On each connected component of $F \setminus \bigcup_{H \in \mathcal{H}^*_{i, F}} \{y \in F : H(y) = 0\}$, every polynomial in $\mathcal{H}_{i, F}$ has constant sign, so membership in $B_{i, F}$ is constant on that component. Therefore
$$\partial_F (B \cap F) \subseteq \bigcup_{i=1}^m \bigcup_{H \in \mathcal{H}^*_{i, F}} \{y \in F : H(y) = 0\}.$$

Let $f(k, M, D_1)$ be the maximum number of grid $k$-cubes in an $M \times \dots \times M$ grid on $[-1, 1]^k$ intersected by $\{H = 0\}$ for a nonzero polynomial $H$ of degree $\le D_1$.
- For $k = 1$, a nonzero univariate polynomial of degree $\le D_1$ has at most $D_1$ roots, so $f(1, M, D_1) \le 2D_1$.
- For $k \ge 2$, any grid $k$-cube $Q$ meeting $\{H = 0\}$ either meets $\{H = 0\}$ on one of the $k(M+1)$ grid $(k-1)$-hyperplanes (at most $D_1$ hyperplanes contained in $\{H = 0\}$, each touching $\le 2 M^{k-1}$ cubes; each remaining hyperplane meets at most $2 f(k-1, M, D_1)$ cubes), or contains an entire connected component of $\{H = 0\}$ in $\mathrm{int}(Q)$ (at most $D_1(2D_1 - 1)^{k-1} \le (2D_1)^k$ by the Milnor–Thom theorem [BPR06, Thm. 7.21]).
Thus $f(k, M, D_1) \le 2D_1 M^{k-1} + 2k(M+1) f(k-1, M, D_1) + (2D_1)^k$, so by induction $f(k, M, D_1) \le C_{\mathrm{grid}}(k, D_1) M^{k-1}$ for all $M \ge 1$.

Applying this on each of the $2d$ faces ($k = d - 1$) to every $H \in \bigcup_{i=1}^m \mathcal{H}^*_{i, F}$, at most $2d \cdot m N_1(D) C_{\mathrm{grid}}(d-1, D_1(D)) M^{d-2}$ grid cubes meet $\partial_F(B \cap F)$. Choosing $C_{\mathrm{net}}(d, D) := 4 N_1(D) C_{\mathrm{grid}}(d-1, D_1(D))$ ensures that at most $1/4$ of the $2d M^{d-1}$ grid cubes meet the boundary of $B$. Since at most $1/4$ lie inside $B$, at least $1/2$ are disjoint from $B$, so some projected center $v \in \mathcal{V}_M$ satisfies $v \notin \bigcup_{i=1}^m \widetilde{B}_{Z_i}(x, \eta)$. $\blacksquare$

### 4.4 Purely Algebraic Clamped-Lift Lemma (Lemma 4)

**Lemma 4 (Purely Algebraic Clamped-Lift Lemma).**
*Let $U \subseteq \mathbb{R}^{d-1}$ be a $(1 + \varepsilon')$-quasiconvex set with $\varepsilon' \in (0, 1/2]$, and let $\phi_-, \phi_+ : U \to \mathbb{R}$ be semi-algebraic functions with $\phi_- \le \phi_+$ such that for every $x'_0 \in U$ there exist an open neighborhood $N \subseteq \mathbb{R}^{d-1}$ of $x'_0$ and $C^1$ functions $\tilde{\phi}_-, \tilde{\phi}_+ : N \to \mathbb{R}$ agreeing with $\phi_-, \phi_+$ on $U \cap N$ and satisfying, for some $L \ge 1$, $\theta > 0$, and constant vectors $g_-, g_+ \in \mathbb{R}^{d-1}$ with $\|g_\pm\|_2 \le L$:*
$$\|\nabla \tilde{\phi}_\pm(x')\|_2 \le L \quad \text{and} \quad \|\nabla \tilde{\phi}_\pm(x') - g_\pm\|_2 \le \theta \qquad \text{for all } x' \in U \cap N.$$
*Then:*
1. *$\phi_-$ and $\phi_+$ extend uniquely and continuously to semi-algebraic functions on $\overline{U}$, with*
   $$|\phi_\pm(b) - \phi_\pm(a)| \le L(1+\varepsilon')\|b - a\|_2 \quad \text{and} \quad |(\phi_\pm(b) - g_\pm \cdot b) - (\phi_\pm(a) - g_\pm \cdot a)| \le \theta(1+\varepsilon')\|b - a\|_2$$
   *for all $a, b \in \overline{U}$.*
2. *For every $p = (p', y_p)$ and $q = (q', y_q)$ in the closed band $\overline{C} := \{(x', y) : x' \in \overline{U},\; \phi_-(x') \le y \le \phi_+(x')\}$ and every piecewise-algebraic curve $x'(t)$ in $\overline{U}$ from $p'$ to $q'$ of length $S \le (1+\varepsilon')\|q' - p'\|_2$, define the **algebraic clamped lift** $(x'(t), y(t))$ by:*
   - *if $p' = q'$, the vertical segment $t \mapsto (p', (1-t)y_p + t y_q)$;*
   - *if $p' \ne q'$, letting $D_x = \|q' - p'\|_2$, $u' = (q' - p')/D_x$, $m_0 = (y_q - y_p)/D_x$,*
     $$\bar{y}(t) := y_p + m_0 (x'(t) - p') \cdot u', \qquad y(t) := \min\!\big(\phi_+(x'(t)),\, \max(\phi_-(x'(t)),\, \bar{y}(t))\big).$$
   *Then $(x'(t), y(t))$ is a piecewise-algebraic curve in $\overline{C}$ from $p$ to $q$ of Euclidean length*
   $$\mathrm{len}_2(x', y) \le \Big(1 + (2 + 6L)\varepsilon' + (1 + 2L)\sqrt{2\varepsilon'(1+\varepsilon')} + 2\theta(1+\varepsilon')^2\Big)\|q - p\|_2.$$
3. *For any $\varepsilon \in (0, 1)$, choosing $\theta = \frac{\varepsilon}{10}$ and $\varepsilon' = \min\!\big(\frac{\varepsilon}{20},\, \frac{\varepsilon^2}{400(1 + 2L)^2}\big)$ makes $\overline{C}$ a $(1 + \varepsilon)$-quasiconvex set.*
4. *If $\phi_-(x') < \phi_+(x')$ for all $x' \in U$, then the open band $C^\circ := \{(x', y) : x' \in U,\; \phi_-(x') < y < \phi_+(x')\}$ is also $(1 + \varepsilon)$-quasiconvex (with the same $\theta, \varepsilon'$); and if $\phi_- \equiv \phi_+$ on $U$, then the graph $C^\circ := \{(x', \phi_-(x')) : x' \in U\}$ is $(1 + \varepsilon)$-quasiconvex.*

**Proof.**
**(1)** For any $a, b \in U$, $(1+\varepsilon')$-quasiconvexity gives a piecewise-algebraic curve $\gamma : [0, 1] \to U$ from $a$ to $b$ of length $\le (1+\varepsilon')\|b - a\|_2$. By compactness of $[0, 1]$, finitely many open subintervals cover $[0, 1]$ on each of which $\gamma$ lies in some $U \cap N_r$ with a local $C^1$ extension $\tilde{\phi}_\pm$. Integrating $\nabla \tilde{\phi}_\pm$ and $\nabla(\tilde{\phi}_\pm - g_\pm \cdot x')$ along $\gamma$ gives the two Lipschitz bounds on $U$. Extending uniquely by continuity to $\overline{U}$ preserves both Lipschitz constants, $\phi_- \le \phi_+$, and semi-algebraicity (the graph of the extension is the closure of the graph over $U$).

**(2)** The case $p' = q'$ is immediate. For $p' \ne q'$, $(x'(t), y(t))$ lies in $\overline{C}$, connects $p$ to $q$, and is piecewise-algebraic (compositions of continuous semi-algebraic functions with $x'(t)$, closed under pointwise $\min/\max$).

Reparameterize $x'$ by Euclidean arc length $s \in [0, S]$ ($S \le (1+\varepsilon') D_x$), and decompose $v(s) = \dot{x}'(s) = \alpha(s) u' + v_\perp(s)$ with $v_\perp(s) \perp u'$. Since $\int_0^S v(s)\,ds = D_x u'$:
$$\int_0^S (1 - \alpha(s))\,ds = S - D_x \le \varepsilon' D_x, \qquad \int_0^S \|v_\perp(s)\|_2\,ds \le \sqrt{S \int_0^S 2(1 - \alpha(s))\,ds} \le \sqrt{2\varepsilon'(1+\varepsilon')}\, D_x,$$
and $\int_0^S |\alpha(s)|\,ds \le (1 + 2\varepsilon')D_x$. For the unclamped lift $\bar{y}'(s) = m_0 \alpha(s)$,
$$\int_0^S \sqrt{1 + \bar{y}'(s)^2}\,ds \le \Big(1 + 2\varepsilon' + \sqrt{2\varepsilon'(1+\varepsilon')}\Big)\|q - p\|_2.$$
For the clamping excess, $\sqrt{1 + y'(s)^2} - \sqrt{1 + \bar{y}'(s)^2} \le (|y'(s)| - |\bar{y}'(s)|)_+$. Let $\psi_\pm(s) := \phi_\pm(x'(s))$. By Part (1), $|\psi'_\pm(s)| \le L(1+\varepsilon')$ and $\psi'_\pm(s) = g_\pm \cdot v(s) + e_\pm(s)$ with $|e_\pm(s)| \le \theta(1+\varepsilon')$ a.e. By Stampacchia's lemma, only the open sets $U_+ := \{\bar{y} > \psi_+\}$ and $U_- := \{\bar{y} < \psi_-\}$ contribute.

- *Case A ($|m_0| \le 2L$):* Put $\gamma_\pm := m_0 - g_\pm \cdot u'$ ($|\gamma_\pm| \le 3L$). On any connected component $(a, b)$ of $U_+$, $\bar{y}(a) = \psi_+(a)$ and $\bar{y}(b) = \psi_+(b)$, so
  $$0 = \int_a^b (\bar{y}'(s) - \psi'_+(s))\,ds = \int_a^b \big(\gamma_+ \alpha(s) - g_+ \cdot v_\perp(s) - e_+(s)\big)\,ds.$$
  Adding $|\gamma_+|\int_a^b (1 - \alpha(s))\,ds$ to both sides yields $|\gamma_+|(b - a) \le 3L\int_a^b(1-\alpha)\,ds + \int_a^b(L\|v_\perp\|_2 + \theta(1+\varepsilon'))\,ds$. Hence
  $$\int_a^b (|\psi'_+(s)| - |\bar{y}'(s)|)_+\,ds \le 3L\int_a^b (1 - \alpha(s))\,ds + 2L\int_a^b \|v_\perp(s)\|_2\,ds + 2\theta(1+\varepsilon')(b - a).$$
  The identical bound holds on $U_-$. Summing over all components gives excess $\le (3L\varepsilon' + 2L\sqrt{2\varepsilon'(1+\varepsilon')} + 2\theta(1+\varepsilon')^2) D_x$.

- *Case B ($|m_0| > 2L$):* Since $\varepsilon' \le 1/2$, $|y'(s)| \le \frac{3}{2}L$ on $U_+ \cup U_-$. When $|\alpha(s)| \ge 3/4$, $|\bar{y}'(s)| > \frac{3}{2}L \ge |y'(s)|$. On $B = \{|\alpha(s)| < 3/4\}$, $1 - \alpha(s) > 1/4$, so $\mathrm{meas}(B) \le 4\varepsilon' D_x$ and the excess is at most $\frac{3}{2}L \cdot 4\varepsilon' D_x = 6L\varepsilon' D_x$.

Combining both cases with the unclamped bound and $D_x \le \|q - p\|_2$ proves Part (2).

**(3)** For $\theta = \varepsilon/10$ and $\varepsilon' = \min(\varepsilon/20, \varepsilon^2 / (400(1+2L)^2))$ ($\varepsilon \in (0, 1)$, $L \ge 1$), the total overhead is $< (0.01 + 0.073 + 0.2205)\varepsilon = 0.3035\varepsilon < \varepsilon$.

**(4)** If $\phi_- \equiv \phi_+$, Part (2) lifts directly inside the graph. If $\phi_- < \phi_+$ on $U$, for any $p, q \in C^\circ$ with $p' \ne q'$, choose a rational $\lambda \in (0, 1/2)$ strictly smaller than $\min\!\big(\frac{y_p - \phi_-(p')}{\phi_+(p') - \phi_-(p')}, \frac{\phi_+(p') - y_p}{\phi_+(p') - \phi_-(p')}, \frac{y_q - \phi_-(q')}{\phi_+(q') - \phi_-(q')}, \frac{\phi_+(q') - y_q}{\phi_+(q') - \phi_-(q')}\big)$ and set $\phi_\pm^\lambda := (1-\lambda)\phi_\pm + \lambda\phi_\mp$, $g_\pm^\lambda := (1-\lambda)g_\pm + \lambda g_\mp$. By convexity of $\|\cdot\|_2$, the local $C^1$ extensions satisfy $\|\nabla \tilde{\phi}_\pm^\lambda\|_2 \le L$, $\|g_\pm^\lambda\|_2 \le L$, and $\|\nabla \tilde{\phi}_\pm^\lambda - g_\pm^\lambda\|_2 \le \theta$. Applying Parts (2)–(3) to $(\phi_-^\lambda, \phi_+^\lambda, g_\pm^\lambda)$ gives a piecewise-algebraic curve strictly inside $C^\circ$ of length $\le (1+\varepsilon)\|q - p\|_2$. $\blacksquare$

### 4.5 Proof of Theorem 5 (`#t2`)

**Proof (Inductive $(1 + \varepsilon)$-Quasiconvex Semi-Algebraic Cover).**
By induction on $d \ge 1$.

**Base case ($d = 1$).** The $m$ univariate polynomials of degree $\le D$ have at most $mD$ real roots total, partitioning $\mathbb{R}$ into at most $2mD + 1$ points and open intervals of constant sign. The closures of intervals in $X$ (plus isolated points) form a $1$-quasiconvex cover of $\overline{X}$ computed in $O(mD \log(mD)) = O_D(m^2)$ time ($B(1, D) = 2$, $E(1, D) = 0$).

**Inductive step ($d \ge 2$).** Assume Theorem 5 holds in dimension $d - 1$. Discard identically zero polynomials from $\mathcal{P}$, and write $\overline{X} = \overline{\mathrm{int}(X)} \cup \overline{X_{\mathrm{low}}}$, where $X_{\mathrm{low}} := X \cap \bigcup_{i=1}^m \{P_i = 0\}$.

**Part A (Covering $\overline{\mathrm{int}(X)}$).**
Apply Lemma 3 to obtain $\eta = c_\eta(d, D)/m \in (0, 1/2)$ and $\mathcal{V}_M \subset S^{d-1}$ of size $O_{d,D}(m^{d-1})$. Set $L_d := \sqrt{1 - \eta^2}/\eta = O_{d,D}(m)$, $\theta := \varepsilon/10$, and $\varepsilon' := \min(\varepsilon/20, \varepsilon^2 / (400(1+2L_d)^2)) = \Omega_{d,D}(\varepsilon^2 / m^2)$. Cover $B_{d-1}(0, L_d)$ by a deterministic grid $\mathcal{G}(L_d, \theta)$ of radius-$\theta$ balls of size $O_{d,D}((m/\varepsilon)^{d-1})$.

For each $v \in \mathcal{V}_M$, rotate orthogonally so $v = e_d$, write $x = (x', y) \in \mathbb{R}^{d-1} \times \mathbb{R}$, and replace each $P_i$ by its square-free part. For every tuple $\tau = (v, i, j, \sigma_-, \sigma_+, g_-, g_+)$ with $i, j \in \{1, \dots, m\}$, Thom sign vectors $\sigma_-, \sigma_+ \in \{-1, 0, +1\}^{D-1}$ satisfying $(\sigma_-)_1, (\sigma_+)_1 \in \{-1, +1\}$, and $g_-, g_+ \in \mathcal{G}(L_d, \theta)$, define $U_\tau \subseteq \mathbb{R}^{d-1}$ as the set of $x'$ such that:
1. $P_i(x', y_-) = 0$ has a real root $y_-$ with derivative sign vector $(\mathrm{sgn}\,\partial_y^r P_i(x', y_-))_{r=1}^{D-1} = \sigma_-$, $|\partial_y P_i(x', y_-)| \ge \eta\|\nabla P_i(x', y_-)\|_2$, and $\|\nabla \phi_-(x') - g_-\|_2 \le \theta$ ($\nabla \phi_- = -\nabla_{x'} P_i / \partial_y P_i$);
2. $P_j(x', y_+) = 0$ has a real root $y_+$ with sign vector $\sigma_+$, $|\partial_y P_j(x', y_+)| \ge \eta\|\nabla P_j(x', y_+)\|_2$, and $\|\nabla \phi_+(x') - g_+\|_2 \le \theta$;
3. $y_- < y_+$, $\{x'\} \times (y_-, y_+) \subseteq \mathrm{int}(X)$, and $\prod_{\ell=1}^m P_\ell(x', y) \ne 0$ for all $y \in (y_-, y_+)$.

*Well-definedness, weak-Thom continuity, and local $C^1$ regularity:* By Thom's Lemma [BPR06, Prop. 2.27], $(\sigma_-)_1 \ne 0$ ensures a unique real root $y_- = \phi_-(x')$ for each $x' \in U_\tau$ (and similarly $y_+ = \phi_+(x')$). If $x'_r \in U_\tau$ converges to $x' \in U_\tau$, boundedness of $X \subseteq [-R, R]^d$ implies $|y_-(x'_r)| \le R$. Any subsequential limit $b$ satisfies $P_i(x', b) = 0$ and the weak sign conditions $\sigma_\ell \cdot \partial_y^\ell P_i(x', b) \ge 0$ ($\sigma_\ell \ne 0$) and $\partial_y^\ell P_i(x', b) = 0$ ($\sigma_\ell = 0$) for $1 \le \ell \le D - 1$. Since $\partial_y^D P_i(x', y)$ is constant in $y$, downward induction on $\ell = D - 1, \dots, 1$ shows that the set $W_{\sigma_-}(x')$ satisfying these weak conditions is a single interval $I_1$ on which $P_i(x', \cdot)$ is monotone. Because $y_* = \phi_-(x') \in I_1$ satisfies $P_i(x', y_*) = 0$ and $\partial_y P_i(x', y_*) \ne 0$, $P_i(x', \cdot)$ is strictly monotone near $y_*$, so $b = y_*$. Thus $\phi_-$ (and identically $\phi_+$) is continuous on $U_\tau$.

For any $x'_0 \in U_\tau$, since $\partial_y P_i(x'_0, \phi_-(x'_0)) \ne 0$, the implicit function theorem yields an open neighborhood $N_0$ of $x'_0$, an open interval $J_0 \ni \phi_-(x'_0)$, and a unique $C^1$ function $\tilde{\phi}_- : N_0 \to J_0$ with $P_i(x', y) = 0 \iff y = \tilde{\phi}_-(x')$ on $N_0 \times J_0$. By continuity of $\phi_-$, there is an open neighborhood $N \subseteq N_0$ with $\phi_-(U_\tau \cap N) \subseteq J_0$, forcing $\phi_- = \tilde{\phi}_-$ on $U_\tau \cap N$ with $\|\nabla \tilde{\phi}_-\|_2 \le L_d$ and $\|\nabla \tilde{\phi}_- - g_-\|_2 \le \theta$. Thus Lemma 4 applies on $U_\tau$.

*Semi-algebraic projection and recursion:* $U_\tau$ uses two quantifier blocks ($\exists(y_-, y_+)\,\forall y$) over $3$ variables and $O(m)$ polynomials of degree $O(D)$. Quantifier elimination [BPR06, Thm. 14.16] describes $U_\tau \subset \mathbb{R}^{d-1}$ by at most $m_{d-1} = O_{d,D}(m^6)$ polynomials of degree $D_{d-1} = D^{O(1)}$ in time $O_{d,D}(m^{6d})$. Applying the $(d-1)$-dimensional induction hypothesis with accuracy $\varepsilon'$ gives a cover $\mathcal{V}_\tau$ of $\overline{U_\tau}$, and Lemma 4(1)–(4) lifts each $V = \overline{V^\circ} \in \mathcal{V}_\tau$ to a $(1+\varepsilon)$-quasiconvex closed band $\overline{C}_{\tau, V} = \{(x', y) : x' \in V,\, \phi_-(x') \le y \le \phi_+(x')\} = \overline{C^\circ_{\tau, V}} \subseteq \overline{\mathrm{int}(X)}$.

*Coverage:* For any $x \in \mathrm{int}(X) \setminus \bigcup_{\ell=1}^m Z_\ell$, Lemma 3 yields $v \in \mathcal{V}_M$ avoiding the two-sided grazing union $\bigcup_{\ell=1}^m \widetilde{B}_{Z_\ell}(x, \eta)$, so the maximal open segment in $\mathrm{int}(X) \setminus \bigcup_\ell Z_\ell$ through $x$ along $v$ has finite non-grazing endpoints on some $Z_i, Z_j$, placing $x \in \overline{C}_{\tau, V}$ for some $\tau, V$. By density, $\mathcal{C}_{\mathrm{full}} := \{\overline{C}_{\tau, V}\}$ covers $\overline{\mathrm{int}(X)}$.

**Part B (Covering $\overline{X_{\mathrm{low}}}$).**
Form the derivative closure $\mathcal{P}^{(D)} := \{\partial^\beta P_i : 1 \le i \le m,\, |\beta| < D,\, \partial^\beta P_i \not\equiv 0\}$ of size $O_{d,D}(m)$. For any $x \in X_{\mathrm{low}}$, choosing a non-constant $\partial^\beta P_i$ vanishing at $x$ with maximal $|\beta| < D$ guarantees $\nabla(\partial^\beta P_i)(x) \ne 0$. Hence $x$ lies in
$$S_{Q, r} := \Big\{x \in X : Q(x) = 0,\; \Big|\frac{\partial Q}{\partial x_r}(x)\Big| \ge \frac{1}{\sqrt{d}}\|\nabla Q(x)\|_2,\; \nabla Q(x) \ne 0\Big\}$$
for some $Q \in \mathcal{P}^{(D)}$ and $r \in \{1, \dots, d\}$. On $S_{Q, r}$, $x_r = \phi(x_{\setminus r})$ has $\|\nabla \phi\|_2 \le L_{\mathrm{low}} := \sqrt{d - 1}$ (independent of $m$). Partitioning $B_{d-1}(0, L_{\mathrm{low}})$ into $O_d((1/\theta)^{d-1})$ balls of radius $\theta = \varepsilon/10$ and partitioning by Thom encoding $\sigma \in \{-1, 0, +1\}^{D-1}$ ($\sigma_1 \ne 0$), one-variable quantifier elimination [BPR06, Thm. 14.16] yields base sets $W_{Q, r, \sigma, \nu} \subset \mathbb{R}^{d-1}$ defined by $O_{d,D}(m^2)$ polynomials of degree $D^{O(1)}$. Applying the $(d-1)$-dimensional induction hypothesis with $\varepsilon'_{\mathrm{low}} = \min(\varepsilon/20, \varepsilon^2 / (400(1+2L_{\mathrm{low}})^2))$ and lifting via Lemma 4(1)–(4) ($\phi_- = \phi_+ = \phi_\sigma$) produces $(1+\varepsilon)$-quasiconvex graphs covering $\overline{X_{\mathrm{low}}}$.

**Part C (Size and runtime recurrence).**
Part A issues $O_{d,D}(m^{3d-1}(1/\varepsilon)^{2d-2})$ recursive calls with $m_{d-1} = O_{d,D}(m^6)$ and $1/\varepsilon' = O_{d,D}(m^2/\varepsilon^2)$. Part B issues $O_{d,D}(m(1/\varepsilon)^{d-1})$ calls with $m_{d-1} = O_{d,D}(m^2)$ and $1/\varepsilon'_{\mathrm{low}} = O_{d,D}(1/\varepsilon^2)$. Unrolling the recurrence with base $B(1, D) = 2$, $E(1, D) = 0$:
$$E(d) = (2d - 2) + 2E(d - 1) = O(d \cdot 2^d), \qquad B(d) = (3d - 1) + 6B(d - 1) + 2E(d - 1) = O(6^d),$$
yields $|\mathcal{C}_\varepsilon| \le A(d, D) m^{B(d, D)} (1/\varepsilon)^{E(d, D)}$ with construction time of the same polynomial form. $\blacksquare$

### 4.6 Euclidean-to-Min-Sum Conversion, Bottleneck Bracket, and Proof of Theorem 1 (`#t1`)

**Lemma 6 (Euclidean to Min-Sum Conversion).**
*If a curve $\sigma$ in $\mathbb{R}^{2k}$ from $p$ to $q$ satisfies $\mathrm{len}_2(\sigma) \le (1 + \eta_1)\|q - p\|_2$, then*
$$\mathrm{len}_+(\sigma) \le \Big(1 + 2\eta_1 + \sqrt{2k\,\eta_1(1 + \eta_1)}\Big)\|q - p\|_+.$$
*In particular, for $\eta_1 := \frac{\varepsilon^2}{64k}$ ($\varepsilon \in (0, 1)$, $k \ge 1$), $\mathrm{len}_+(\sigma) \le (1 + \varepsilon/4)\|q - p\|_+$.*

**Proof.** Parameterize $\sigma$ by Euclidean arc length $s \in [0, L]$ ($L \le (1+\eta_1)D_2$, $D_2 = \|q - p\|_2$) and write $\dot{\sigma}(s) = \alpha(s) u + w_\perp(s)$ with $u = (q - p)/D_2$ and $w_\perp \perp u$. Since $\|v\|_2 \le \|v\|_+ \le \sqrt{k}\|v\|_2$,
$$\mathrm{len}_+(\sigma) \le \|u\|_+\int_0^L |\alpha(s)|\,ds + \sqrt{k}\int_0^L \|w_\perp(s)\|_2\,ds \le \Big(1 + 2\eta_1 + \sqrt{2k\eta_1(1+\eta_1)}\Big)\|q - p\|_+.$$
For $\eta_1 = \varepsilon^2 / (64k)$ and $\varepsilon \in (0, 1)$, $2\eta_1 + \sqrt{2k\eta_1(1+\eta_1)} \le (0.03125 + 0.1782)\varepsilon < \varepsilon/4$. $\blacksquare$

**Lemma 7 (Feasibility and Single-Cover Bottleneck Bracket).**
*Given $W, s, t$ for fixed $k \ge 1$:*
1. *Connectivity of $s, t$ in $\mathcal{F}$ is decidable in $O_k(n^{O(k)})$ time.*
2. *If $s \ne t$ are connected in $\mathcal{F}$, apply Theorem 5 once to the compact set $\mathcal{F} \subseteq W^k$ with $\varepsilon_{\mathrm{coarse}} = 1/2$ to obtain a $(3/2)$-quasiconvex closed cover $\mathcal{C}_{1/2}$ of size $M_0 = f_0(k) n^{c_0(k)}$. Form the graph $H$ on $\{s, t\} \cup \mathcal{C}_{1/2}$ with edges $(s, C)$ of weight $0$ ($s \in C$), $(C, t)$ of weight $\|t - s\|_\infty$ ($t \in C$), and $(C, C')$ of weight $a(C, C') := \min_{z \in C \cap C'} \|z - s\|_\infty$ ($C \cap C' \ne \emptyset$). Then $H$ and its minimum-bottleneck $s$–$t$ path value $a_{\mathrm{bot}} > 0$ are computable exactly in time $f'_0(k) n^{c'_0(k)}$, and*
   $$0 < \|t - s\|_\infty \le a_{\mathrm{bot}} \le \mathrm{opt}(I) \le 5k M_0 a_{\mathrm{bot}}.$$

**Proof.**
**(1)** Compute the Basu–Pollack–Roy roadmap $\mathcal{R}(\mathcal{F}, \{s, t\})$ [BPR06, Thm. 16.14] in time $m^{O(k)} = O_k(n^{O(k)})$ and check whether $s, t$ share a connected component.

**(2)** Non-emptiness of $C \cap C'$ is tested via [BPR06, Thm. 13.22], and $a(C, C')$ is obtained as the left endpoint of the closed half-line $\{\alpha \ge 0 : \exists z \in C \cap C',\, \|z - s\|_\infty \le \alpha\}$ via quantifier elimination [BPR06, Thm. 14.16] and Thom-encoding comparison [BPR06, Ch. 10]. Bottleneck Dijkstra takes $O(M_0^2)$ comparisons.

Clearly $a_{\mathrm{bot}} \ge \|t - s\|_\infty > 0$. For any collision-free plan $\pi : [0, 1] \to \mathcal{F}$ of cost $T$, apply **latest-exit greedy shortcutting**: set $\tau_0 = 0$; while $\tau_j < 1$, pick $C_{j+1} \in \mathcal{C}_{1/2}$ containing $\pi(\tau_j)$ maximizing $\tau_{\max}(C) := \max\{\tau \in [\tau_j, 1] : \pi(\tau) \in C\}$, and set $\tau_{j+1} := \tau_{\max}(C_{j+1})$. By pigeonhole and closedness of cells, $\tau_{j+1} > \tau_j$ strictly and the chosen cells $C_1, \dots, C_q$ are pairwise distinct ($q \le M_0$). Since $\|z_j - s\|_\infty \le \mathrm{len}_+(\pi) = T$ for every transition point $z_j = \pi(\tau_j) \in C_j \cap C_{j+1}$, the path $s - C_1 - \dots - C_q - t$ has bottleneck $\le T$, so $a_{\mathrm{bot}} \le \mathrm{opt}(I)$.

Conversely, given a minimum-bottleneck path $s - C_1 - \dots - C_r - t$ ($r \le M_0$), pick $w_j \in C_j \cap C_{j+1}$ with $\|w_j - s\|_\infty = a(C_j, C_{j+1}) \le a_{\mathrm{bot}}$ ($w_0 = s, w_r = t$). Each consecutive pair lies in $\square_{a_{\mathrm{bot}}}(s)$, so $\|w_j - w_{j-1}\|_2 \le 2\sqrt{2k}\,a_{\mathrm{bot}}$. By $(3/2)$-quasiconvexity in $C_j$, joining $w_{j-1}$ to $w_j$ yields a path of Min-Sum length at most $\sqrt{k} \cdot \frac{3}{2} \cdot 2\sqrt{2k}\,a_{\mathrm{bot}} = 3\sqrt{2}\,k a_{\mathrm{bot}} < 5k a_{\mathrm{bot}}$. Concatenating gives $\mathrm{opt}(I) \le 5k M_0 a_{\mathrm{bot}}$. $\blacksquare$

**Proof of Theorem 1 (`#t1`).**
Check $s, t \in \mathcal{F}$ (if $s = t$, return the constant path). Run Lemma 7 to decide connectivity and obtain $a_{\mathrm{bot}} > 0$ and $M_0$. Set $\eta_1 := \varepsilon^2 / (64k)$ and $B_{\max} := \lceil \log_2(5k M_0) \rceil$.

For each scale $b = 1, \dots, B_{\max} + 1$, let $\alpha := 2^b a_{\mathrm{bot}}$ and run Theorem 5 on $X = \mathcal{F} \cap \square_\alpha(s)$ with accuracy $\eta_1$ to get a $(1+\eta_1)$-quasiconvex cover $\mathcal{C}$ of size $M$. Subdivide $\square_\alpha(s)$ into a grid of side length $\delta := \frac{\varepsilon\alpha}{16kM}$. For each grid cube $Q_\beta$ and pair $\{C, C'\} \subseteq \mathcal{C}$ (including $C = C'$), if $Q_\beta \cap C \cap C' \ne \emptyset$ compute one sample point $x_{\beta, C, C'}$ via [BPR06, Thm. 13.22]. Form the graph $G_b$ on $\{s, t\} \cup \{x_{\beta, C, C'}\}$ with edge weight $d_+(u, v)$ whenever $u, v$ share a witness cell $C_{u, v} \in \mathcal{C}$, and run Dijkstra from $s$ to $t$ to obtain shortest-path weight $W_b$. Select $b_{\min}$ minimizing $W_b$ (comparing exact sums of Euclidean distances) and realize each edge inside its witness cell via the recursive clamped lift of Theorem 5.

*Approximation and runtime:* By Lemma 7, some $b^* \in \{1, \dots, B_{\max} + 1\}$ satisfies $\mathrm{opt}(I) < \alpha^* := 2^{b^*} a_{\mathrm{bot}} \le 2\,\mathrm{opt}(I)$. For any $\zeta \in (0, \alpha^* - \mathrm{opt}(I))$, a plan $\pi_\zeta$ of cost $\le \mathrm{opt}(I) + \zeta$ lies in $\square_{\alpha^*}(s)$. Latest-exit shortcutting produces $r \le M$ cells with transition points $z_j \in C_j \cap C_{j+1}$; snapping each $z_j$ to a portal vertex $v_j$ in the same grid cube shifts it by $d_+(v_j, z_j) \le k\sqrt{2}\delta$, giving
$$W_{b^*} \le \mathrm{opt}(I) + \zeta + 2Mk\sqrt{2}\cdot\frac{\varepsilon\alpha^*}{16kM} = \mathrm{opt}(I) + \zeta + \frac{\sqrt{2}}{8}\varepsilon\alpha^*.$$
Letting $\zeta \to 0^+$ and using $\alpha^* \le 2\,\mathrm{opt}(I)$ gives $W_{b_{\min}} \le W_{b^*} \le (1 + \frac{\sqrt{2}}{4}\varepsilon)\mathrm{opt}(I) < (1 + \frac{2}{5}\varepsilon)\mathrm{opt}(I)$. By Lemma 6, realizing each edge inflates its Min-Sum cost by at most $1 + \varepsilon/4$, so
$$\mathrm{cost}(\pi) \le \Big(1 + \frac{\varepsilon}{4}\Big)\Big(1 + \frac{2\varepsilon}{5}\Big)\mathrm{opt}(I) = \Big(1 + \frac{13}{20}\varepsilon + \frac{1}{10}\varepsilon^2\Big)\mathrm{opt}(I) < (1 + \varepsilon)\,\mathrm{opt}(I)$$
for all $\varepsilon \in (0, 1)$. Each of the $B_{\max} + 1 = O_k(\log n)$ scales runs in time $f_1(k) n^{c_1(k)} (1/\varepsilon)^{d_1(k)}$ (including Theorem 5, $O_k((M/\varepsilon)^{2k} M^2)$ sample queries, and Dijkstra), yielding total time $f(k)\cdot n^{c(k)}\cdot (1/\varepsilon)^{d(k)}$. $\blacksquare$

### 4.7 Domain-Coverage Argument for Claim C1

The deterministic verification script `verification/verify_checks.py` checks only the **finite** assertions enumerated in `C1`:
- **Exact rational ratio check:** Tests 7 representative fractions $\varepsilon \in \{1/1000, \dots, 999/1000\}$; universal positivity for all $\varepsilon \in (0, 1)$ follows analytically because $(1+\varepsilon) - (1+\varepsilon/4)(1+2\varepsilon/5) = \varepsilon(7/20 - \varepsilon/10) \ge \varepsilon/4 > 0$ on $(0, 1)$.
- **Grid checks of Lemmas 4 and 6:** Evaluate the closed-form bounds over finite $(L, \varepsilon)$ and $(k, \varepsilon)$ grids as sanity checks against algebraic typos; universal validity follows from the proofs in Sections 4.4 and 4.6.
- **Recurrence table:** Computes the exact integer recurrence $(B(2k), E(2k))$ for $k = 1, \dots, 5$, yielding `(17, 2)`, `(711, 22)`, `(26065, 114)`, `(940331, 494)`, and `(33860037, 2026)`.
- **Grazing, clamped-lift, and $k = 2$ stress tests:** Sample finite families (15 grazing tests, 4 clamped-lift cases, 2 illustrative $k = 2$ instances). These cannot exhaust the continuous space of polynomials, dimensions, or workspaces and therefore do **not** certify `T1` or `T2`.

---

## 5. Limitations and Open Questions

1. **Real-RAM model only (no bit-complexity bound):** The runtime bound $f(k)\cdot n^{c(k)}\cdot (1/\varepsilon)^{d(k)}$ assumes unit-cost exact Real-RAM operations, including $O(1)$ comparison of sums of square roots and Thom-encoding operations on bounded-degree real algebraic numbers. No bit-complexity claim is made under Turing or word-RAM models.
2. **Astronomical exponents:** The recurrence yields $B(2k) \sim 6^{2k}$ and $E(2k) \sim 2^{2k}$ (e.g., $B(4) = 711$, $B(6) = 26{,}065$, $B(8) = 940{,}331$, $B(10) = 33{,}860{,}037$), compared to $n^{O(k^2)}$ for polygonal robots in [BLSX26]. The result establishes existence of an FPTAS for every fixed $k$, not a practical algorithm.
3. **Hand proof, not machine-checked:** Neither `T1` nor `T2` is formalized in Lean. The proof relies on cited results from Basu–Pollack–Roy [BPR06] (Prop. 2.27, Thm. 7.21, Thm. 13.22, Thm. 14.16, Thm. 16.14, Ch. 10) whose exact constants were not independently audited; only finiteness and polynomiality for fixed $(d, D)$ are load-bearing. One internal reviewer recommended a second independent re-derivation of Lemma 2 Step 2 and Theorem 5 Part A.
4. **Illustrative scope of the $k = 2$ swap test:** In `verification/verify_checks.py`, the $k = 2$ tangency-swap check has no walls, restricts waypoints to symmetric configurations, and does not execute the algorithm of Theorem 1; it is illustrative only.
5. **Novelty relative to Lipschitz decomposition literature:** The comparison between Theorem 5 and classical Lipschitz / $L$-regular cell decompositions (Kurdyka; Pawłucki–Valette) is argued only by a remark.
6. **Literature-screen limits:** The forward-citation screen was partial, two priors were inspected as metadata only, and the open question in [BLSX26] is very recent, so concurrent-work risk remains.

---

## 6. Provenance, Verification Summary, and References

**Verification provenance.** The written proofs of `T1` and `T2` were reviewed internally by two independent blind model-based referee passes, both of which found no blocking defects and re-derived the encoding, grazing bound, direction net, clamped-lift constants, cover recurrence, scale bracket, and final ratio $(1+\varepsilon/4)(1+2\varepsilon/5) < 1+\varepsilon$. An internal priority check qualified the target as an open problem. The deterministic script `verification/verify_checks.py` (`C1`) replays the supporting sanity checks using Python's standard library only. **No human mathematical review or external peer review has been performed.**

**AI involvement.** All problem formulation, proof drafting, internal referee checks, and supporting script authoring were carried out by automated AI research systems under the scidis project.

### References

- **[BLSX26]** S. Bandyapadhyay, W. Lochet, S. Saurabh, J. Xue, *FPTAS for Polygonal Multi-Robot Motion Planning*, `arXiv:2610.20244v2` (2026).
- **[AHS26]** P. K. Agarwal, A. Holmgren, A. Steiger, *Near-Optimal Min-Sum Motion Planning in a Planar Polygonal Environment*, SODA 2026 (`arXiv:2510.21639`).
- **[AHSS24]** P. K. Agarwal, D. Halperin, M. Sharir, A. Steiger, *Near-Optimal Min-Sum Motion Planning for Two Square Robots in a Polygonal Environment*, SODA 2024 (`arXiv:2310.20615`).
- **[BPR06]** S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer (2006).
