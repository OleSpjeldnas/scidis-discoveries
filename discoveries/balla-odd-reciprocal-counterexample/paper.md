# Infinite Counterexample Family to Balla's Odd-Reciprocal Equiangular Lines Conjecture via Symplectic Generalized Quadrangles

**Slug:** `balla-odd-reciprocal-counterexample` · **Category:** Research Result · **Published:** `2026-12-17` · **Version:** `1.0.0`

## Abstract

Let $N_\alpha(d)$ denote the maximum number of equiangular lines in $\mathbb{R}^d$ with common angle $\arccos(\alpha)$. Balla (2025, Conjecture 1.7) conjectured an upper bound on $N_\alpha(d)$ for all $d \ge 1$ whenever the spectral radius order $\kappa_{(1-\alpha)/(2\alpha)}$ is finite, and highlighted the odd-reciprocal case $1/\alpha = 2k+1$ as especially interesting. After refuting Balla's general conjecture for infinitely many irrational cosines, Ge and Liu (2026) cited Balla's passage and stated the odd-reciprocal specialization $\alpha = 1/(2k+1)$ as Conjecture 5.1: $N_{1/(2k+1)}(d) \le \max\left\{\binom{4k^2+4k}{2}, \left\lfloor \frac{(k+1)(d-1)}{k} \right\rfloor\right\}$ for all $k \ge 1$ and $d \ge 1$. We refute this conjecture across infinitely many $k = 2^{m+1}$ ($m \ge 2$). Using the bipartite point–line incidence graph of the symplectic generalized quadrangle $W(q)$ over $\mathbb{F}_q$ with $q = 2^{2m+1}$, we construct $n = 2(q+1)(q^2+1)$ equiangular lines at angle $\arccos(1/(2k+1))$ in dimension $d = n - q(q+1)^2/2$, starting at $m = 2$ ($k = 8$, $\alpha = 1/17$) with $67{,}650$ lines in dimension $50{,}226$ against $\max\{41{,}328, 56{,}503\} = 56{,}503$. Lean 4 proves the strict violation for every $m \ge 2$; the $4/3$ asymptotic ratio of $n$ to the conjectured maximum, the linear additive gap, and the isometric embedding intervals follow separately from the closed-form counts. Only $k = 2^{m+1}$ ($m \ge 2$) is covered, leaving all other $k \ge 3$ open.

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

A system of lines through the origin in $\mathbb{R}^d$ is *equiangular* with common angle $\arccos(\alpha)$ ($\alpha \in (0, 1)$) if it can be represented by unit vectors $v_1, \dots, v_n \in \mathbb{R}^d$ such that $|\langle v_i, v_j \rangle| = \alpha$ for all $i \neq j$. Determining $N_\alpha(d)$, the maximum cardinality of such a system, is a central problem in extremal combinatorics and discrete geometry.

For fixed $\alpha \in (0, 1)$, let $\lambda = \frac{1-\alpha}{2\alpha}$ and let $\kappa_\lambda$ be the *spectral radius order* of $\lambda$—the smallest integer $r$ such that some graph on $r$ vertices has largest adjacency eigenvalue $\lambda$ (or $\infty$ if none exists). When $\alpha = 1/(2k+1)$ is an odd reciprocal ($k \in \mathbb{Z}_{\ge 1}$), one has $\lambda = k$, achieved by the complete graph $K_{k+1}$ and by no graph on $\le k$ vertices (whose maximum degree is at most $k-1$), so $\kappa_k = k + 1$. Substituting $\alpha = 1/(2k+1)$ and $\kappa_k = k+1$ into Balla's general bound yields

$$N_{1/(2k+1)}(d) \le \max\left\{\binom{4k^2+4k}{2},\ \left\lfloor \frac{(k+1)(d-1)}{k} \right\rfloor\right\},$$

since $\frac{(1-\alpha^2)(1-2\alpha^2)}{2\alpha^4} = \binom{(2k+1)^2 - 1}{2} = \binom{4k^2+4k}{2}$. The open problem is whether this inequality holds for every integer $k \ge 1$ and every dimension $d \ge 1$.

### 1.2 Closest prior work

1. **Fixed-angle asymptotics and early odd reciprocals.** Lemmens and Seidel (1973) determined $N_{1/3}(d)$ ($k=1$) for all $d \ge 1$, confirming the bound for $k=1$. Jiang, Tidor, Yao, Zhang, and Zhao (2021) proved that for every $\alpha \in (0, 1)$ with $\kappa_\lambda < \infty$, $N_\alpha(d) = \left\lfloor \frac{\kappa_\lambda (d-1)}{\kappa_\lambda - 1} \right\rfloor$ for all doubly-exponentially large $d > 2^{2^{C \kappa_\lambda / \alpha}}$. Cao, Koolen, Lin, and Yu (2022) proved the $k=2$ ($\alpha = 1/5$) case for all $d \ge 1$. Balla and Bucić (2024) improved the large-dimension threshold for $\alpha = 1/(2k+1)$ to $d > 2^{(2k+1)^{20}}$.
2. **Balla's general conjecture and Ge–Liu (2026).** Using matrix orthogonal projection, Balla (2025, Conjecture 1.7) conjectured that $N_\alpha(d) \le \max\left\{\frac{(1-\alpha^2)(1-2\alpha^2)}{2\alpha^4}, \left\lfloor \frac{\kappa_\lambda(d-1)}{\kappa_\lambda - 1} \right\rfloor\right\}$ holds for all $d \ge 1$ whenever $\kappa_\lambda < \infty$, and explicitly noted that even if false in general, the case where $1/\alpha$ is an odd integer would be very interesting. Subsequently, Ge and Liu (2026) proved Balla's conjecture for $\alpha = 1/(1+2\sqrt{3})$ and $\alpha = \sqrt{5}-2$ (matching the $\alpha = 1/(1+2\sqrt{2})$ case resolved by Gossett, Jiang, Teets, and Wellner, 2026), disproved Balla's general conjecture for infinitely many irrational cosines $\alpha_n = 1/(1 + 4\cos(\pi/n))$ via $2n$-cycles (exceeding the linear term by $+1$), and cited Balla's odd-reciprocal remark when formulating Conjecture 5.1 for $\alpha = 1/(2k+1)$.
3. **Where prior results stop.** Neither the irrational-cosine counterexamples of Ge and Liu nor Balla–Bucić's exponential-regime theorem resolved Conjecture 5.1 in intermediate dimensions. Because $2n$-cycles have degree $2$ and second eigenvalue $2\cos(\pi/n) < 2$, they cannot produce integer second eigenvalues $k \ge 3$ with high multiplicity.

### 1.3 Summary of contributions

We resolve Conjecture 5.1 negatively across an infinite family of odd reciprocals:

- **Formalized counterexample family (`T1`, Lean 4):** For every $m \ge 2$ and $k = 2^{m+1}$, there exist $d \ge 1$ and $n$ realizing $n$ equiangular lines in $\mathbb{R}^d$ at cosine $1/(2k+1)$ with $n > \max\left\{\binom{4k^2+4k}{2}, \left\lfloor \frac{(k+1)(d-1)}{k} \right\rfloor\right\}$.
- **Formalized GQ incidence-graph construction (`C1`, Lean 4):** For any finite field $\mathbb{F}_q$ and integer $k$ with $k^2 = 2q$ and $2 \mid q(q+1)^2$, the bipartite incidence graph of $W(q)$ produces $n = 2(q+1)(q^2+1)$ equiangular vectors in dimension $d = n - q(q+1)^2/2$ at cosine $1/(2k+1)$.
- **Asymptotic ratio and embedding intervals (`T2`, analytical proof):** From the closed-form counts $n$ and $d$, $k = 2^{m+1}$ is strictly increasing, $n/d \to 4/3$ while $(k+1)/k \to 1$ and $\binom{4k^2+4k}{2}/d \to 0$, so $n$ divided by the conjectured maximum tends to $4/3$ and the additive gap grows linearly in $d$; furthermore, each construction refutes an interval of dimensions $d' \ge d$ by isometric embedding.

## 2. Setup, Definitions, and Assumptions

Let $\mathbb{R}^d$ carry the standard Euclidean inner product $\langle u, v \rangle = \sum_{i=0}^{d-1} u_i v_i$ (`Balla.dot`). We define:

- **`Balla.HasEquiangularLines d alpha n`:** There exists a family $V : \mathrm{Fin}\ n \to (\mathrm{Fin}\ d \to \mathbb{R})$ such that $\langle V_i, V_i \rangle = 1$ for all $i$ and $|\langle V_i, V_j \rangle| = \alpha$ for all $i \neq j$. Whenever $0 < \alpha < 1$ (which holds for $\alpha = 1/(2k+1)$ with $k \ge 1$), no two vectors $V_i, V_j$ ($i \neq j$) can be collinear, so $V$ represents $n$ distinct equiangular lines in $\mathbb{R}^d$.
- **`Balla.ballaBound k d`:** For $k, d \in \mathbb{N}$,
  $$\mathrm{ballaBound}(k, d) := \max\left\{\binom{4k^2 + 4k}{2},\ \left\lfloor \frac{(k+1)(d-1)}{k} \right\rfloor\right\},$$
  using natural-number truncated subtraction $d - 1$ (which coincides with integer subtraction whenever $d \ge 1$, proved explicitly in `T1`) and floor division by $k \ge 3$.

For a finite field $\mathbb{F}_q$, equip $\mathbb{F}_q^4$ with the nondegenerate alternating symplectic bilinear form
$$\omega(u, v) = u_0 v_1 - u_1 v_0 + u_2 v_3 - u_3 v_2.$$
The *symplectic generalized quadrangle* $W(q)$ has point set $P$ consisting of all $1$-dimensional subspaces of $\mathbb{F}_q^4$ (`Point F`) and line set $L$ consisting of all $2$-dimensional totally isotropic subspaces of $\mathbb{F}_q^4$ (`Line F`), with incidence given by subspace inclusion $p \le \ell$.

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): Infinite family of odd-reciprocal counterexamples (Lean-formalized)

For every integer $m \ge 2$, let $k = 2^{m+1}$. Then $k \ge 3$, and there exist integers $d \ge 1$ and $n$ such that $\mathbb{R}^d$ admits a system of $n$ equiangular unit vectors with common angle $\arccos(1/(2k+1))$ (`Balla.HasEquiangularLines d (1 / (2 * k + 1)) n`) satisfying the strict violation
$$\max\left\{\binom{4k^2 + 4k}{2},\ \left\lfloor \frac{(k+1)(d-1)}{k} \right\rfloor\right\} < n.$$
*(Lean 4 proves this exact quantified statement unconditionally for every $m \ge 2$; the $4/3$ asymptotic ratio, distinctness of $k$, and embedding intervals are established separately in `T2`.)*

<a id="c1"></a>
### Construction 1 (`C1`): Symplectic generalized quadrangle realization (Lean-formalized)

For any finite field $\mathbb{F}_q$ of order $q$ and any natural number $k$ satisfying $k^2 = 2q$ and $2 \mid q(q+1)^2$, the bipartite point–line incidence graph of $W(q)$ yields $n = 2(q+1)(q^2+1)$ unit vectors in $\mathbb{R}^d$ of dimension
$$d = n - \frac{q(q+1)^2}{2}$$
with pairwise inner product absolute values $|\langle v_i, v_j \rangle| = \frac{1}{2k+1}$ for all $i \neq j$ (which define $n$ distinct equiangular lines whenever $k \ge 1$). In particular, taking $\mathbb{F}_q = \mathrm{GF}(2^{2m+1})$ ($q = 2^{2m+1}$) and $k = 2^{m+1}$ satisfies $k^2 = 2q$ and $2 \mid q(q+1)^2$ for every $m \ge 0$, starting in the counterexample regime at $m = 2$ with $q = 32$, $k = 8$, $\alpha = 1/17$, $n = 67{,}650$, and $d = 50{,}226 > \max\{41{,}328, 56{,}503\} = 56{,}503$.

<a id="t2"></a>
### Theorem 2 (`T2`): Asymptotic ratio, linear gap, and embedding intervals (analytical proof)

From the closed-form parameters $q = 2^{2m+1}$, $k = 2^{m+1}$, $n = 2(q+1)(q^2+1)$, and $d = n - q(q+1)^2/2$ for $m \ge 2$:
1. **Infinitude of distinct angles:** The sequence $k = 2^{m+1}$ ($m \ge 2$) is strictly increasing, producing infinitely many distinct odd reciprocals $1/(2k+1) \in \{1/17, 1/33, 1/65, \dots\}$.
2. **Asymptotic ratio $4/3$ and linear gap:** As $m \to \infty$, $n/d \to 4/3$, whereas the linear bound's slope $(k+1)/k \to 1$ and the binomial term $\binom{4k^2+4k}{2} = \Theta(q^2)$ satisfies $\binom{4k^2+4k}{2}/d \to 0$ (and $n / \binom{4k^2+4k}{2} \to \infty$). Consequently, the ratio of $n$ to $\mathrm{ballaBound}(k, d)$ tends to $4/3$, and the additive gap $n - \lfloor (k+1)(d-1)/k \rfloor$ grows linearly in $d$ as $\frac{1}{3}d - O(d^{5/6})$.
3. **Isometric embedding intervals:** Since $N_\alpha(d')$ is nondecreasing in $d'$, for each $m \ge 2$ the same $n$ lines refute the conjectured bound in every dimension $d'$ satisfying
   $$d \le d' \le 1 + \left\lfloor \frac{kn - 1}{k + 1} \right\rfloor.$$
   For $m = 2$ ($k = 8$), this gives the interval $50{,}226 \le d' \le 60{,}134$ (e.g., at $d' = 50{,}227$, the conjectured bound is $56{,}504 < 67{,}650$).

## 4. Method, Construction, and Evidence

### 4.1 Incidence geometry and spectrum of $W(q)$

Let $\mathbb{F}_q$ be a finite field of order $q \ge 2$.
1. **Point and line counts:** Each $r$-dimensional subspace of $\mathbb{F}_q^4$ contains $q^r - 1$ nonzero vectors, and each $1$-dimensional subspace contains $q - 1$ nonzero vectors, so $|P| = (q^4 - 1)/(q - 1) = (q+1)(q^2+1)$. Every line $\ell \in L$ has $q + 1$ points. Through any point $p = \mathrm{span}(u)$, the orthogonal complement $u^\perp = \{v \in \mathbb{F}_q^4 : \omega(u, v) = 0\}$ has dimension $3$ by nondegeneracy of $\omega$, and $u \in u^\perp$ since $\omega$ is alternating. Any vector $v \in u^\perp \setminus p$ spans with $u$ a $2$-dimensional totally isotropic subspace $\ell = \mathrm{span}(u, v)$, and each such $\ell$ contains $q^2 - q$ vectors outside $p$, so the number of lines through $p$ is $(q^3 - q)/(q^2 - q) = q + 1$. Double counting point–line flags gives $|L| = |P| = (q+1)(q^2+1)$.
2. **Collinearity and spectral identity:** Two distinct points $p_1, p_2 \in P$ lie on a common line if and only if they are $\omega$-orthogonal (in which case $\mathrm{span}(u_1, u_2)$ is the unique line containing both). Letting $N \in \mathbb{R}^{P \times L}$ be the point–line incidence matrix and $C \in \mathbb{R}^{P \times P}$ the indicator matrix of $\omega$-orthogonality (with $1$ on the diagonal), $B := N N^\top$ satisfies
   $$B = q I_P + C.$$
   Moreover, for $p_1 = p_2 = \mathrm{span}(u_1)$, the number of points $p_3 \perp p_1$ is $(q^3 - 1)/(q - 1) = q^2 + q + 1$; for $p_1 \neq p_2$, nondegeneracy implies $u_1^\perp \neq u_2^\perp$, so $\dim(u_1^\perp \cap u_2^\perp) = 2$ and there are $(q^2 - 1)/(q - 1) = q + 1$ common perpendicular points. Hence
   $$C^2 = q^2 I_P + (q + 1) J_P, \qquad B^2 = (q I_P + C)^2 = 2q B + (q + 1) J_P,$$
   where $J_P$ is the all-ones matrix on $P$. By $(q+1)$-biregularity, $N \mathbf{1}_L = (q+1)\mathbf{1}_P$ and $N^\top \mathbf{1}_P = (q+1)\mathbf{1}_L$, so $B \mathbf{1}_P = (q+1)^2 \mathbf{1}_P$.

### 4.2 Positive semidefinite Gram matrix and rank bound

Let $A = \begin{pmatrix} 0 & N \\ N^\top & 0 \end{pmatrix}$ be the adjacency matrix of the bipartite incidence graph on $P \sqcup L$ of size $n = |P| + |L| = 2(q+1)(q^2+1)$, and assume $k \in \mathbb{N}$ satisfies $k^2 = 2q$ and $2 \mid q(q+1)^2$. Define
$$M := k I - A + \tfrac{1}{2} J, \qquad G := \frac{2}{2k+1} M.$$
By construction, $G$ is symmetric with diagonal entries $\frac{2}{2k+1}(k + \frac{1}{2}) = 1$ and off-diagonal entries $\frac{2}{2k+1}(\frac{1}{2} - A_{xy}) = \pm \frac{1}{2k+1}$.

- **Positive semidefiniteness of $M$:** Write any vector $x = (u, w) \in \mathbb{R}^P \oplus \mathbb{R}^L$ as $u = c_1 \mathbf{1}_P + u_0$ and $w = c_2 \mathbf{1}_L + w_0$ with $\sum_p u_0(p) = \sum_\ell w_0(\ell) = 0$. Since $N\mathbf{1}_L = (q+1)\mathbf{1}_P$ and $N^\top \mathbf{1}_P = (q+1)\mathbf{1}_L$, cross terms vanish and the quadratic form splits as
  $$x^\top M x = \frac{|P|}{2}\Big[(k - q - 1 + |P|)(c_1 + c_2)^2 + (k + q + 1)(c_1 - c_2)^2\Big] + \Big[k(\|u_0\|^2 + \|w_0\|^2) - 2\langle N^\top u_0, w_0 \rangle\Big].$$
  In the first bracket, $|P| = (q+1)(q^2+1) \ge q + 1$ gives $k - q - 1 + |P| \ge 0$ and $k + q + 1 \ge 0$. In the second bracket, let $y = N^\top u_0$. Since $J_P u_0 = 0$, the identity $B^2 = k^2 B + (q+1)J_P$ implies $B^2 u_0 = k^2 B u_0$. Thus
  $$\|y\|^2 = \langle u_0, B u_0 \rangle, \qquad \|B u_0\|^2 = \langle u_0, B^2 u_0 \rangle = k^2 \|y\|^2.$$
  By Cauchy–Schwarz, $\|y\|^4 = \langle u_0, B u_0 \rangle^2 \le \|u_0\|^2 \|B u_0\|^2 = k^2 \|u_0\|^2 \|y\|^2$, so $\|y\|^2 \le k^2 \|u_0\|^2$ (trivially if $y = 0$). Applying Cauchy–Schwarz and AM–GM once more yields $2|\langle y, w_0 \rangle| \le 2\|y\|\|w_0\| \le 2k\|u_0\|\|w_0\| \le k(\|u_0\|^2 + \|w_0\|^2)$, proving $M \succeq 0$ and hence $G \succeq 0$.
- **Rank bound:** Let $c := (q+1)^2 / |P|$ and define $P_1 := \frac{1}{k^2}(B - c J_P)$. Using $B J_P = J_P B = (q+1)^2 J_P$ and $J_P^2 = |P| J_P$, direct expansion gives $P_1^2 = P_1$ and $J_P P_1 = 0$. Its trace equals its range dimension (via the complementary decomposition $\mathbb{R}^P = \mathrm{range}(P_1) \oplus \ker(P_1)$):
  $$f := \operatorname{rank}(P_1) = \operatorname{tr}(P_1) = \frac{|P|(q+1) - (q+1)^2}{2q} = \frac{q(q+1)^2}{2} \in \mathbb{Z}.$$
  For every $w \in \mathrm{range}(P_1)$, we have $B w = k^2 w$ and $J_P w = 0$. Hence the injective linear map $\varphi(w) := (k w, N^\top w) \in \mathbb{R}^P \oplus \mathbb{R}^L$ satisfies $A \varphi(w) = (N N^\top w, k N^\top w) = k \varphi(w)$ and $J \varphi(w) = 0$ (as $\sum N^\top w = (q+1)\sum w = 0$), so $\varphi(\mathrm{range}(P_1)) \subseteq \ker(M)$. By rank–nullity, $\operatorname{rank}(G) = \operatorname{rank}(M) \le n - f = d$.
- **Gram realization:** Diagonalizing the real symmetric PSD matrix $G = U \operatorname{diag}(\lambda_1, \dots, \lambda_n) U^\top$ and keeping only the $r = \operatorname{rank}(G) \le d$ positive eigenvalues produces $n$ vectors $v_i \in \mathbb{R}^d$ (padded with zeros from $r$ to $d$) satisfying $\langle v_i, v_j \rangle = G_{ij}$, proving `HasEquiangularLines d (1/(2k+1)) n`.

### 4.3 Strict violation inequalities and closed-form asymptotics

For $m \ge 2$, take $\mathbb{F}_q = \mathrm{GF}(2^{2m+1})$, so $q = 2^{2m+1} \ge 32$ and $k = 2^{m+1} \ge 8$ satisfy $k^2 = 2q$ and $2 \mid q(q+1)^2$.

1. **Strict violation of both terms (proved in Lean for all $m \ge 2$):**
   - Since $q \ge 32$ and $k^2 = 2q$, we have $4k \le q$, so $T := 4k^2 + 4k = 8q + 4k \le 9q$. Hence $\binom{T}{2} = \frac{T(T-1)}{2} < \frac{81 q^2}{2} < 2(q+1)(q^2+1) = n$.
   - Since $f = q(q+1)^2/2$ and $n = 2(q+1)(q^2+1)$, we have $d = n - f \ge 1$ and $(k+1)f = \frac{k+1}{2} q(q+1)^2 > 2(q+1)(q^2+1) = n$ for all $k \ge 8$ (indeed $9q(q+1) > 4q^2 + 4$). Therefore $(k+1)d = (k+1)(n-f) < kn$, giving $\lfloor (k+1)(d-1)/k \rfloor \le \lfloor (k+1)d/k \rfloor < n$ (moreover, $(k+1)(d-1) < kn \iff n < (k+1)(f+1)$).
   - *Boundary behavior:* At $m = 0$ ($q=2, k=2$), $n = 30$ and $d = 21$, which ties the linear term $\lfloor 3 \cdot 20 / 2 \rfloor = 30$ and falls below $\binom{24}{2} = 276$. At $m = 1$ ($q=8, k=4$), $n = 1{,}170$ and $d = 846$, exceeding the linear term $1{,}056$ but falling below $\binom{80}{2} = 3{,}160$. Thus $m \ge 2$ is sharp.
2. **Closed-form asymptotics and embedding interval (analytical proof `T2`):**
   - Expanding in powers of $q$:
     $$n = 2q^3 + 2q^2 + 2q + 2, \qquad f = \frac{1}{2}q^3 + q^2 + \frac{1}{2}q, \qquad d = \frac{3}{2}q^3 + q^2 + \frac{3}{2}q + 2.$$
     Therefore $n/d \to \frac{2}{3/2} = \frac{4}{3}$ as $m \to \infty$, while $(k+1)/k = 1 + 2^{-(m+1)} \to 1$ and $\binom{4k^2+4k}{2}/d = \Theta(q^2)/\Theta(q^3) \to 0$ (while $n/\binom{4k^2+4k}{2} = \Theta(q) \to \infty$). Hence for all $m \ge 2$, $\mathrm{ballaBound}(k, d) = \lfloor (k+1)(d-1)/k \rfloor$, and
     $$\lim_{m \to \infty} \frac{n}{\mathrm{ballaBound}(k, d)} = \frac{4}{3}, \qquad n - \left\lfloor \frac{(k+1)(d-1)}{k} \right\rfloor = f - \frac{d-1}{k} + O(1) \sim \frac{1}{3}d.$$
   - Because any $n$ unit vectors in $\mathbb{R}^d$ embed isometrically into $\mathbb{R}^{d'}$ for $d' \ge d$ by appending zero coordinates, $N_{1/(2k+1)}(d') \ge n$ for all $d' \ge d$. Since $\binom{4k^2+4k}{2} < n$, we have $\mathrm{ballaBound}(k, d') < n$ iff $\lfloor (k+1)(d'-1)/k \rfloor < n \iff (k+1)(d'-1) \le kn - 1 \iff d' \le 1 + \lfloor (kn - 1)/(k + 1) \rfloor$.

| $m$ | $q$ | $k$ | $\alpha$ | $n$ (lines) | $d$ (dim) | $\binom{4k^2+4k}{2}$ | $\lfloor\frac{(k+1)(d-1)}{k}\rfloor$ | Margin | Ratio $n/\mathrm{bound}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 2 | 2 | $1/5$ | 30 | 21 | 276 | 30 | $-246$ | 0.109 |
| 1 | 8 | 4 | $1/9$ | 1,170 | 846 | 3,160 | 1,056 | $-1,990$ | 0.370 |
| 2 | 32 | 8 | $1/17$ | 67,650 | 50,226 | 41,328 | 56,503 | $+11,147$ | 1.197 |
| 3 | 128 | 16 | $1/33$ | 4,227,330 | 3,162,306 | 591,328 | 3,359,949 | $+867,381$ | 1.258 |
| 4 | 512 | 32 | $1/65$ | 268,960,770 | 201,589,506 | 8,918,976 | 207,889,177 | $+61,071,593$ | 1.294 |

### 4.4 Formalization and computational verification

The Lean 4 formalization under `verification/lean/` (`leanprover/lean4:v4.36.0`, pinned Mathlib `fc4f59e5`) comprises three modules with zero `sorry` and only the standard axioms `[propext, Classical.choice, Quot.sound]`:
- `BallaOddReciprocal/BallaDefs.lean`: `Balla.dot`, `Balla.HasEquiangularLines`, `Balla.ballaBound`, `Balla.hasEquiangularLines_of_psd_rank`, and `Balla.balla_arithmetic_bounds`.
- `BallaOddReciprocal/SymplecticGQ.lean`: $W(F)$ over any finite field `F`, incidence counts, `Bmat_mul_Bmat`, elementary orthogonal-decomposition PSD proof `Mmat_posSemidef` / `Gmat_posSemidef`, idempotent trace/rank `trace_eq_finrank_range_of_idempotent`, `Gmat_rank_le`, and `Balla.SymplecticGQ.hasEquiangularLines_of_symplecticGQ` (`C1`).
- `BallaOddReciprocal.lean`: instantiates `F := GaloisField 2 (2 * m + 1)` and combines `hasEquiangularLines_of_symplecticGQ` with `balla_arithmetic_bounds` to prove `balla_odd_reciprocal_counterexample_infinite` (`T1`).

The auxiliary Python script `verification/check_instances.py` checks exact integer values for $m = 0 \dots 5$, the $m=2$ embedding interval $[50{,}226, 60{,}134]$, and numerical convergence of $n/\mathrm{bound} \to 4/3$ at $m = 40$.

## 5. Limitations and Open Questions

1. **Restricted $k$ subfamily:** Only $k = 2^{m+1}$ with $m \ge 2$ is covered. Every other integer $k \ge 3$—starting with $k = 3$ ($\alpha = 1/7$), $k = 4$ ($\alpha = 1/9$, where $W(8)$ falls short of the binomial term), $k = 5, 6, 7$—remains open. (The previously resolved cases $k = 1, 2$ are unaffected.)
2. **Dimension regime and consistency with known bounds:** For each covered $k$, the construction produces one dimension $d$ and its embedding interval $d \le d' \le 1 + \lfloor (kn-1)/(k+1) \rfloor$. Outside this interval, the construction makes no claim: for small $d' \le 4k^2+4k-1$, Gerzon's bound $N_\alpha(d') \le d'(d'+1)/2 \le \binom{4k^2+4k}{2}$ already gives Conjecture 5.1 (e.g., $d' \le 287$ for $k = 8$), and for large $d > 2^{(2k+1)^{20}}$, Balla and Bucić (2024) prove $N_{1/(2k+1)}(d) = \lfloor (k+1)(d-1)/k \rfloor$. Thus our counterexamples inhabit the intermediate regime, and exact values of $N_{1/(2k+1)}(d)$ remain undetermined.
3. **Prior art and classical ingredients:** The mathematical ingredients—symplectic generalized quadrangle spectra and the regular-graph-to-lines Gram reduction (Ge–Liu Lemma 10)—are classical. Priority rests on a bounded literature search in which six potentially relevant papers were inspected by title or without full text; independent historical priority has not been exhaustively established.
4. **Formalization scope boundaries:**
   - Distinctness/infinitude of $k = 2^{m+1}$ across $m \ge 2$ is immediate by inspection but is not stated as an explicit Lean conjunct.
   - The $4/3$ asymptotic ratio, linear additive gap, and embedding intervals (`T2`) are analytical consequences of the closed-form counts and are not formalized in Lean.
   - No separate nonvacuity witness was configured in the Lean audit, although `T1` applies directly at $m = 2$.
   - Fidelity of `Balla.ballaBound` to Conjecture 5.1 rests on reading the preprint `arXiv:2606.29392v1`.
5. **Unchecked observation on Ge–Liu Question 2:** Because the additive gap $n - \lfloor (k+1)(d-1)/k \rfloor \sim d/3$ grows without bound along the family (already $+11{,}147$ at $m=2$), this family appears to answer Ge–Liu's Question 2 (whether an absolute additive constant $C$ suffices in Balla's bound) negatively, assuming `ballaBound` matches their odd-reciprocal specialization with $\kappa_k = k+1$. That implication was not formally checked in the study or its internal review.

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

The construction, Lean 4 formalization, and analytical bounds were developed through AI-assisted mathematical research and formal verification. The Lean modules were compiled against Lean 4 (`v4.36.0`) and pinned Mathlib (`fc4f59e5`) and audited for zero `sorry` and standard axioms only (`[propext, Classical.choice, Quot.sound]`). Two independent blinded internal referees from distinct model families reviewed the mathematical derivation and Lean source (`review_status: internally-reviewed`), independently re-deriving the $W(q)$ incidence spectrum, PSD decomposition, rank bound, and arithmetic inequalities. No external reproduction or external journal peer review has been performed.

### 6.2 Verification summary

| Claim ID | Kind | Evidence method | Paper anchor |
| :--- | :--- | :--- | :--- |
| `T1` | `theorem` | `lean-formalized` | `#t1` |
| `C1` | `construction` | `lean-formalized` | `#c1` |
| `T2` | `theorem` | `analytical-proof` | `#t2` |

### 6.3 References

1. I. Balla, *Equiangular lines via matrix projection*, Advances in Mathematics 482 (2025), Paper No. 110620, 51 pp., arXiv:2110.15842.
2. I. Balla and M. Bucić, *Equiangular lines in the exponential regime*, arXiv:2409.16219, 2024.
3. M.-Y. Cao, J. H. Koolen, Y.-C. R. Lin, and W.-H. Yu, *The Lemmens-Seidel conjecture and forbidden subgraphs*, Journal of Combinatorial Theory, Series A (2022), arXiv:2003.07511.
4. C. Ge and S. Liu, *New bounds for equiangular lines and Balla's conjecture*, arXiv:2606.29392v1, 2026.
5. Gossett, Jiang, Teets, and Wellner, *Classification of equiangular lines with fixed angle $\arccos(1/(1+2\sqrt{2}))$*, arXiv:2603.02469, 2026.
6. Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed angle*, Annals of Mathematics (2021), arXiv:1907.12466.
7. P. W. H. Lemmens and J. J. Seidel, *Equiangular lines*, 1973.
