# The sharp Hornich-Hlawka exponent in real finite-dimensional sequence spaces

## Abstract

We prove the Hornich-Hlawka inequality at $p_0=\log 3/\log(3/2)$ in every finite-dimensional real $\ell_{p_0}$ space. Four dual balls replace the original three vectors. Weighting their distances separates coordinates and reduces the proof to a scalar inequality with five free parameters. Analytic estimates treat degenerating weights, and interval bounds including local Hessian tests cover the remaining domain. A three-coordinate example makes the endpoint sharp. Lee's reduction supplies the classification below it.

## 1. Problem, Prior Work, and Contribution

Marinescu and Niculescu [1, Problem 1] proposed failure in dimension three for every $p>2$. Lee [2, Theorem 1.1] reduced the unresolved interval to one space and conjectured success there [2, Conjecture 4.9]. We prove that conjecture directly in every finite dimension. The key choice is a common set of three pairing weights for all coordinates. This removes the dimension from the verification problem before any subdivision.

## 2. Setup, Definitions, and Assumptions

For $1\le p<\infty$ put $\|v\|_p=(\sum_{k=1}^N|v_k|^p)^{1/p}$ on $\mathbb R^N$, with the maximum norm at infinity. A space is Hornich-Hlawka if the inequality in T1 holds for its norm for every triple. The endpoint calculation assumes directed binary64 rounding under the compilation conditions below.

## 3. Main Results

<a id="t1"></a>

### T1. Endpoint

**Theorem (Sharp Hornich-Hlawka Inequality in $\ell_{p_0}(\mathbb{R}^N)$).** Let
$$
p_0 = \frac{\log 3}{\log 3 - \log 2} \approx 2.709511291351454,\qquad r = p_0 - 1 = \frac{\log 2}{\log 3 - \log 2},\qquad q_0 = \frac{p_0}{p_0 - 1} = \frac{\log 3}{\log 2}.
$$
For every integer $N \ge 1$ (in particular $N = 3$) and all $x, y, z \in \mathbb{R}^N$, with $\|v\|_{p_0} = (\sum_{k=1}^N |v_k|^{p_0})^{1/p_0}$,
$$
\|x\|_{p_0} + \|y\|_{p_0} + \|z\|_{p_0} + \|x+y+z\|_{p_0} \ge \|x+y\|_{p_0} + \|y+z\|_{p_0} + \|z+x\|_{p_0}.
$$

<a id="c1"></a>

### C1. Classification

For every $N\ge3$ the admissible exponents are precisely $[1,p_0]$. Indeed, use the three permutations of $(-1,1,1)$ padded with zeros. Each pair sums to twice a coordinate vector and the total is $(1,1,1,0,\dots)$. Thus the required inequality becomes $4\cdot 3^{1/p}\ge6$, with equality at $p_0$ and strict failure above it, including the maximum norm. T1 in dimension three and [2, Theorem 1.1] give $2<p\le p_0$. The known range $1\le p\le2$ completes the assertion [2, Table 1].

## 4. Method, Construction, and Evidence

The six numbered parts below use local numbering. Parts 1 and 2 reduce T1 to a sufficient scalar inequality. Part 3 identifies the domain, Parts 4 and 5 handle its difficult regions, and Part 6 describes the arithmetic. File names refer to the verification directory.


### 1. Primal-to-Dual 4-Ball Intersection Equivalence

Let $(X, \|\cdot\|)$ be any finite-dimensional real Banach space with dual $(X^*, \|\cdot\|_*)$ and closed dual unit ball $B_{X^*} = \{u \in X^* : \|u\|_* \le 1\}$.

**Proposition 1.1 (4-Ball Intersection Characterization).** *The Hornich-Hlawka inequality*
$$
\|x\| + \|y\| + \|z\| + \|x+y+z\| \ge \|x+y\| + \|y+z\| + \|z+x\|
\qquad (\forall x,y,z \in X)
$$
*holds if and only if for every triple $u_1, u_2, u_3 \in B_{X^*}$, the four dual unit balls centered at $w_1 = u_2+u_3$, $w_2 = u_3+u_1$, $w_3 = u_1+u_2$, and $w_4 = 0$ have nonempty intersection:*
$$
\bigcap_{i=1}^4 (w_i + B_{X^*}) \neq \emptyset.
$$

*Proof.* Consider the linear operator $T : (X^*)^4 \to (X^*)^3$ defined by
$$
T(v_1, v_2, v_3, v_4) = (v_1 + v_4,\; v_2 + v_4,\; v_3 + v_4).
$$
Its adjoint $T^* : X^3 \to X^4$ satisfies, for all $(x,y,z) \in X^3$ and $(v_1,v_2,v_3,v_4) \in (X^*)^4$,
$$
\langle T(v_1,v_2,v_3,v_4), (x,y,z)\rangle = \langle v_1, x\rangle + \langle v_2, y\rangle + \langle v_3, z\rangle + \langle v_4, x+y+z\rangle,
$$
so $T^*(x,y,z) = (x, y, z, x+y+z)$. Let $K = T(B_{X^*}^4) \subset (X^*)^3$. Since $B_{X^*}^4$ is compact and convex, $K$ is compact, convex, and centrally symmetric. Its support function $h_K : X^3 \to \mathbb{R}$ is
$$
h_K(x,y,z) = \sup_{v_i \in B_{X^*}} \langle T(v_1,v_2,v_3,v_4), (x,y,z)\rangle = \|x\| + \|y\| + \|z\| + \|x+y+z\|.
$$
Similarly, let $S : (X^*)^3 \to (X^*)^3$ be $S(u_1,u_2,u_3) = (u_2+u_3, u_3+u_1, u_1+u_2)$, with $S^*(x,y,z) = (y+z, z+x, x+y)$. The compact convex set $L = S(B_{X^*}^3) \subset (X^*)^3$ has support function
$$
h_L(x,y,z) = \|y+z\| + \|z+x\| + \|x+y\|.
$$
By the Hahn-Banach separation theorem for compact convex sets, $h_L \le h_K$ on $X^3$ if and only if $L \subseteq K$. Unpacking $S(u_1,u_2,u_3) \in T(B_{X^*}^4)$: for every $u_1,u_2,u_3 \in B_{X^*}$, there exist $v_1,v_2,v_3,v_4 \in B_{X^*}$ such that $v_1+v_4 = u_2+u_3$, $v_2+v_4 = u_3+u_1$, $v_3+v_4 = u_1+u_2$. Setting $v = v_4 \in B_{X^*}$ (so $\|v - 0\|_* \le 1$), the remaining conditions read $w_i - v = v_i \in B_{X^*}$ for $i=1,2,3$, which is equivalent to $v \in \bigcap_{i=1}^4 (w_i + B_{X^*})$. $\square$

---

### 2. Sion Minimax, Coordinate Separation, Explicit Harmonic Weights, and $L_{q_0}/L_{p_0}$ Duality

Now specialize to $X = \ell_{p_0}(\mathbb{R}^N)$, so $X^* = \ell_{q_0}(\mathbb{R}^N)$ with $1/p_0 + 1/q_0 = 1$ and $q_0 = \log 3 / \log 2 \in (1, 2)$.

#### 2.1 Minimax and Dimension-Independent Coordinate Separation

Given $u_1, u_2, u_3 \in B_{\ell_{q_0}^N}$, the 4-ball intersection condition $\bigcap_{i=1}^4 (w_i + B_{\ell_{q_0}^N}) \neq \emptyset$ is equivalent to
$$
\inf_{v \in \mathbb{R}^N} \max_{1 \le i \le 4} \|v - w_i\|_{q_0}^{q_0} \le 1.
$$
Let $\Delta_4 = \{\alpha \in \mathbb{R}_{\ge 0}^4 : \sum_{i=1}^4 \alpha_i = 1\}$ be the standard 3-simplex, and define the compact convex ball $B_R = \{v \in \mathbb{R}^N : \|v\|_{q_0} \le R\}$ with $R = 4$. Since $u_1, u_2, u_3 \in B_{\ell_{q_0}^N}$, the triangle inequality gives $\|w_i\|_{q_0} \le 2$ for every $i \in \{1,2,3,4\}$. Consider the function
$$
\mathcal{L}(v, \alpha) = \sum_{i=1}^4 \alpha_i \|v - w_i\|_{q_0}^{q_0}.
$$
At $v = 0 \in B_R$, we have $\max_{1 \le i \le 4} \|0 - w_i\|_{q_0}^{q_0} \le 2^{q_0}$ and $\mathcal{L}(0, \alpha) = \sum_{i=1}^4 \alpha_i \|w_i\|_{q_0}^{q_0} \le 2^{q_0}$ for every $\alpha \in \Delta_4$. Conversely, for any $v \in \mathbb{R}^N \setminus B_R$ (so $\|v\|_{q_0} > 4$), the reverse triangle inequality gives $\|v - w_i\|_{q_0} \ge \|v\|_{q_0} - \|w_i\|_{q_0} > 4 - 2 = 2$ for all $i \in \{1,2,3,4\}$, and hence both
$$
\max_{1 \le i \le 4} \|v - w_i\|_{q_0}^{q_0} > 2^{q_0} \ge \max_{1 \le i \le 4} \|0 - w_i\|_{q_0}^{q_0}
\qquad \text{and} \qquad
\mathcal{L}(v, \alpha) = \sum_{i=1}^4 \alpha_i \|v - w_i\|_{q_0}^{q_0} > 2^{q_0} \ge \mathcal{L}(0, \alpha)
$$
uniformly for **every** $\alpha \in \Delta_4$. Consequently, the single common compact convex ball $B_R$ ($R = 4$) contains the minimizers of both $v \mapsto \max_i \|v - w_i\|_{q_0}^{q_0}$ and $v \mapsto \mathcal{L}(v, \alpha)$ for every $\alpha \in \Delta_4$, so $\inf_{v \in \mathbb{R}^N} \max_i \|v - w_i\|_{q_0}^{q_0} = \inf_{v \in B_R} \sup_{\alpha \in \Delta_4} \mathcal{L}(v, \alpha)$ and $\inf_{v \in B_R} \mathcal{L}(v, \alpha) = \inf_{v \in \mathbb{R}^N} \mathcal{L}(v, \alpha)$ for all $\alpha \in \Delta_4$. Because $\mathcal{L}$ is continuous, convex in $v \in B_R$, and affine (hence concave) in $\alpha \in \Delta_4$, Sion's minimax theorem yields
$$
\inf_{v \in \mathbb{R}^N} \max_{1 \le i \le 4} \|v - w_i\|_{q_0}^{q_0} = \inf_{v \in B_R} \sup_{\alpha \in \Delta_4} \mathcal{L}(v, \alpha) = \sup_{\alpha \in \Delta_4} \inf_{v \in B_R} \mathcal{L}(v, \alpha) = \sup_{\alpha \in \Delta_4} \inf_{v \in \mathbb{R}^N} \sum_{i=1}^4 \alpha_i \|v - w_i\|_{q_0}^{q_0}.
$$
Because $\|v - w_i\|_{q_0}^{q_0} = \sum_{k=1}^N |v_k - w_{i,k}|^{q_0}$ separates additively across coordinates $k = 1, \dots, N$, the inner infimum decouples completely:
$$
\inf_{v \in \mathbb{R}^N} \sum_{i=1}^4 \alpha_i \|v - w_i\|_{q_0}^{q_0} = \sum_{k=1}^N E(\alpha, z^{(k)}),
$$
where $z^{(k)} = (u_{1,k}, u_{2,k}, u_{3,k}) \in \mathbb{R}^3$ and, for any $z = (z_1, z_2, z_3) \in \mathbb{R}^3$,
$$
E(\alpha, z) := \inf_{v \in \mathbb{R}} \sum_{i=1}^4 \alpha_i |v - w_i(z)|^{q_0}, \qquad w_1(z) = z_2+z_3,\; w_2(z) = z_3+z_1,\; w_3(z) = z_1+z_2,\; w_4(z) = 0.
$$
Consequently, if for every $\alpha \in \operatorname{int}(\Delta_4)$ there exist nonnegative weights $\theta_1(\alpha), \theta_2(\alpha), \theta_3(\alpha) \ge 0$ with $\sum_{j=1}^3 \theta_j(\alpha) = 1$ such that
$$
E(\alpha, z) \le \sum_{j=1}^3 \theta_j(\alpha) |z_j|^{q_0} \qquad (\forall z \in \mathbb{R}^3),
$$
then summing over $k=1,\dots,N$ yields
$$
\sum_{k=1}^N E(\alpha, z^{(k)}) \le \sum_{j=1}^3 \theta_j(\alpha) \|u_j\|_{q_0}^{q_0} \le \sum_{j=1}^3 \theta_j(\alpha) = 1
$$
for all $\alpha \in \operatorname{int}(\Delta_4)$, and hence for all $\alpha \in \Delta_4$ by continuity of $\alpha \mapsto \inf_v \mathcal{L}(v, \alpha)$ (Proposition 2.3 below). This simultaneously proves the Hornich-Hlawka inequality in $\ell_{p_0}(\mathbb{R}^N)$ for **every** $N \ge 1$.

#### 2.2 Lagrange / Fenchel Duality and $L_{q_0}/L_{p_0}$ Equivalence

**Proposition 2.1.** *Fix $\alpha \in \operatorname{int}(\Delta_4)$ and $\theta \in \operatorname{int}(\Delta_3)$. Then $E(\alpha, z) \le \sum_{j=1}^3 \theta_j |z_j|^{q_0}$ holds for all $z \in \mathbb{R}^3$ if and only if for all $y = (y_1, y_2, y_3, y_4) \in \mathbb{R}^4$ with $y_1 + y_2 + y_3 + y_4 = 0$,*
$$
F(\alpha, y) := \sum_{i=1}^4 \alpha_i^{-r} |y_i|^{p_0} - \theta_1^{-r} |y_2+y_3|^{p_0} - \theta_2^{-r} |y_3+y_1|^{p_0} - \theta_3^{-r} |y_1+y_2|^{p_0} \ge 0,
$$
*where $r = p_0 - 1 = 1/(q_0 - 1)$.*

*Proof.* Let $H_0 = \{y \in \mathbb{R}^4 : \sum_{i=1}^4 y_i = 0\}$. For any $v \in \mathbb{R}$ and any $y \in H_0$, $\sum_{i=1}^4 y_i v = 0$, so by Hölder's inequality ($1/p_0 + 1/q_0 = 1$),
$$
\sum_{i=1}^4 y_i w_i(z) = \sum_{i=1}^4 y_i (w_i(z) - v) \le \left(\sum_{i=1}^4 \alpha_i^{-r} |y_i|^{p_0}\right)^{1/p_0} \left(\sum_{i=1}^4 \alpha_i |v - w_i(z)|^{q_0}\right)^{1/q_0}.
$$
Because $v \mapsto \sum_{i=1}^4 \alpha_i |v - w_i(z)|^{q_0}$ is strictly convex and $C^1$ (since $q_0 > 1$), its unique minimizer $v^*$ satisfies the first-order optimality condition $\sum_{i=1}^4 \alpha_i |w_i(z) - v^*|^{q_0-1}\operatorname{sgn}(w_i(z)-v^*) = 0$. Choosing $y_i^* = \alpha_i |w_i(z) - v^*|^{q_0-1}\operatorname{sgn}(w_i(z)-v^*) \in H_0$ achieves equality in Hölder's inequality (noting $(q_0-1)p_0 = q_0$ and $p_0 - r = 1$). Therefore,
$$
E(\alpha, z)^{1/q_0} = \sup_{\substack{y \in H_0 \\ \sum_{i=1}^4 \alpha_i^{-r}|y_i|^{p_0} \le 1}} \sum_{i=1}^4 y_i w_i(z).
$$
Now note that $\sum_{i=1}^4 y_i w_i(z) = (y_2+y_3) z_1 + (y_3+y_1) z_2 + (y_1+y_2) z_3$. Taking the supremum over $z \in \mathbb{R}^3$ subject to $\sum_{j=1}^3 \theta_j |z_j|^{q_0} \le 1$, Hölder's inequality ($L_{q_0}/L_{p_0}$ duality on $\mathbb{R}^3$ with weights $\theta_j$) gives
$$
\sup_{\sum_{j=1}^3 \theta_j |z_j|^{q_0} \le 1} \sum_{i=1}^4 y_i w_i(z) = \left(\theta_1^{-r} |y_2+y_3|^{p_0} + \theta_2^{-r} |y_3+y_1|^{p_0} + \theta_3^{-r} |y_1+y_2|^{p_0}\right)^{1/p_0}.
$$
Interchanging the two suprema shows that $\sup_{\sum \theta_j |z_j|^{q_0} \le 1} E(\alpha, z) \le 1$ if and only if for every $y \in H_0$,
$$
\theta_1^{-r} |y_2+y_3|^{p_0} + \theta_2^{-r} |y_3+y_1|^{p_0} + \theta_3^{-r} |y_1+y_2|^{p_0} \le \sum_{i=1}^4 \alpha_i^{-r} |y_i|^{p_0},
$$
which is precisely $F(\alpha, y) \ge 0$. $\square$

#### 2.3 Explicit Harmonic Weights $\theta_j(\alpha)$

For $\alpha = (\alpha_1, \alpha_2, \alpha_3, \alpha_4) \in \operatorname{int}(\Delta_4)$, define $S(\alpha) = \sum_{i=1}^4 \frac{1}{\alpha_i}$ and, for each of the three pairings $\{1,2,3,4\} = \{j, 4\} \sqcup \{k, \ell\}$ ($j \in \{1,2,3\}$),
$$
r_j(\alpha) := \frac{\alpha_k}{\alpha_\ell} + \frac{\alpha_\ell}{\alpha_k} + \frac{\alpha_j}{\alpha_4} + \frac{\alpha_4}{\alpha_j} = \frac{(\alpha_j \alpha_k + \alpha_\ell \alpha_4)(\alpha_j \alpha_\ell + \alpha_k \alpha_4)}{\alpha_1 \alpha_2 \alpha_3 \alpha_4} > 0.
$$
**Proposition 2.2 (Weight Normalization).** *For every $\alpha \in \operatorname{int}(\Delta_4)$, $S(\alpha) \ge 16 > 4$ and $\sum_{j=1}^3 r_j(\alpha) = S(\alpha) - 4$. Consequently, the explicit weights*
$$
\theta_j(\alpha) := \frac{r_j(\alpha)}{S(\alpha) - 4} \qquad (j = 1, 2, 3)
$$
*lie in $\operatorname{int}(\Delta_3)$ (i.e., $\theta_j(\alpha) > 0$ and $\theta_1(\alpha)+\theta_2(\alpha)+\theta_3(\alpha) = 1$), are $S_4$-equivariant under permutations of $\alpha$ (acting on the three pairings), and satisfy $\theta_j(1/4,1/4,1/4,1/4) = 1/3$.*

*Proof.* By Cauchy-Schwarz, $S(\alpha) = (\sum_{i=1}^4 \alpha_i)(\sum_{i=1}^4 \alpha_i^{-1}) \ge 16$. Summing $r_j(\alpha)$ over the three pairings covers every ordered pair $(a,b)$ with $1 \le a \neq b \le 4$ exactly once:
$$
\sum_{j=1}^3 r_j(\alpha) = \sum_{1 \le a \neq b \le 4} \frac{\alpha_a}{\alpha_b} = \sum_{b=1}^4 \frac{1 - \alpha_b}{\alpha_b} = \sum_{b=1}^4 \frac{1}{\alpha_b} - 4 = S(\alpha) - 4.
$$
Positivity and $S_4$-equivariance are immediate from the pairing formula. At $\alpha_i = 1/4$, $r_j = 4$ and $S - 4 = 12$, giving $\theta_j = 1/3$. $\square$

#### 2.4 Boundary Closure ($\alpha_i \to 0$)

**Proposition 2.3 (Boundary Closure).** *If $F(\alpha, y) \ge 0$ holds for all $\alpha \in \operatorname{int}(\Delta_4)$ and $y \in H_0$, then $\sup_{\alpha \in \Delta_4} \inf_{v \in \mathbb{R}^N} \mathcal{L}(v, \alpha) \le 1$.*

*Proof.* For fixed $w_1, \dots, w_4 \in \mathbb{R}^N$ with $\|w_i\|_{q_0} \le 2$, Section 2.1 shows that with the common radius $R = 4$, $g(\alpha) := \inf_{v \in \mathbb{R}^N} \mathcal{L}(v, \alpha) = \inf_{v \in B_R} \sum_{i=1}^4 \alpha_i \|v - w_i\|_{q_0}^{q_0}$ for every $\alpha \in \Delta_4$. Thus $g$ is the pointwise infimum of a family of uniformly Lipschitz affine functions of $\alpha \in \Delta_4$ (with $\ell_1$-Lipschitz constant $\le \max_i \sup_{v \in B_R} \|v - w_i\|_{q_0}^{q_0} \le (R+2)^{q_0} = 6^{q_0} < \infty$), hence continuous on the compact simplex $\Delta_4$. Since $\operatorname{int}(\Delta_4)$ is dense in $\Delta_4$ and $g(\alpha) \le 1$ on $\operatorname{int}(\Delta_4)$, $g(\alpha) \le 1$ on all of $\Delta_4$. $\square$

---

### 3. Symmetries, Coordinate Charts, Faces, and Zero-Gap Domain Partition

#### 3.1 $S_4$-Symmetry, Ratio Coordinates, and Normalization of $\Phi$

Since $F(\alpha, y)$ is invariant under simultaneous permutations of $(\alpha_1,\alpha_2,\alpha_3,\alpha_4)$ and $(y_1,y_2,y_3,y_4)$, we assume without loss of generality that
$$
0 < \alpha_1 \le \alpha_2 \le \alpha_3 \le \alpha_4, \qquad \sum_{i=1}^4 \alpha_i = 1.
$$
Define the ratio coordinates $(t_1, t_2, t_3) \in (0, 1]^3$ by
$$
t_1 = \frac{\alpha_1}{\alpha_2}, \qquad t_2 = \frac{\alpha_2}{\alpha_3}, \qquad t_3 = \frac{\alpha_3}{\alpha_4},
$$
so $\alpha_4 = 1/Z$, $\alpha_3 = t_3/Z$, $\alpha_2 = t_2 t_3/Z$, $\alpha_1 = t_1 t_2 t_3/Z$, where
$$
Z := 1 + t_3 + (1+t_1) t_2 t_3.
$$
Define the auxiliary polynomials and rational functions:
$$
P := (t_1 + t_3)(1 + t_1 t_3), \qquad B := (1 - t_3)^2 - ((1+t_1) t_2 t_3)^2 = \frac{(2\alpha_4 - 1)(1 - 2\alpha_3)}{\alpha_4^2},
$$
$$
q_{1223} := 1 + t_1 t_2^2 t_3, \qquad M := 1 + \frac{t_1 t_2 B}{Z (1+t_1) q_{1223}}, \qquad \gamma := \frac{t_1 (1+t_3) B}{Z P}.
$$
A direct algebraic substitution of $\alpha_i$ in terms of $(t_1, t_2, t_3)$ into $\theta_j(\alpha) = r_j(\alpha)/(S(\alpha)-4)$ gives:
$$
\frac{\alpha_4}{\theta_1} = \frac{1+t_1}{1+t_1 t_3} M, \qquad \frac{\alpha_3}{\theta_2} = \frac{t_3(1+t_1)}{t_1+t_3} M, \qquad \frac{\alpha_2}{\theta_3} = \frac{1-\gamma}{1+t_1}.
$$
(Note also the cancellation-free positive numerators used in `./verify_hh_bulk.c`:
$M = \frac{(1+t_3)(1+t_1)q_{1223} + (1+t_1)^2 t_2 t_3 + t_1 t_2 (1-t_3)^2}{Z (1+t_1) q_{1223}}$ and $\frac{1-\gamma}{1+t_1} = \frac{t_3((1+t_3)(1+t_1)q_{1223} + t_2 P)}{Z P}$.)

Now rescale $y \in H_0$ by setting $y_1 = t_1 t_2 x_1$, $y_2 = t_2 x_2$, $y_3 = x_3$, $y_4 = -(t_1 t_2 x_1 + t_2 x_2 + x_3)$, and multiply $F(\alpha, y)$ by $\alpha_3^r > 0$. Defining
$$
C_1 := \left(\frac{1+t_1}{1+t_1 t_3} M\right)^r, \qquad C_2 := \left(\frac{t_3(1+t_1)}{t_1+t_3} M\right)^r, \qquad C_3 := \left(\frac{1-\gamma}{1+t_1}\right)^r,
$$
we obtain the exact equivalent objective $\Phi(t_1,t_2,t_3; x_1,x_2,x_3) := \alpha_3^r F(\alpha, y) = Q_{12} + Q_{34}$, where
$$
Q_{12} = t_2\Bigl(t_1 |x_1|^{p_0} + |x_2|^{p_0} - C_3 |t_1 x_1 + x_2|^{p_0}\Bigr),
$$
$$
Q_{34} = |x_3|^{p_0} + t_3^r |t_1 t_2 x_1 + t_2 x_2 + x_3|^{p_0} - t_3^r C_1 |t_2 x_2 + x_3|^{p_0} - C_2 |t_1 t_2 x_1 + x_3|^{p_0}.
$$
Because $\Phi$ is homogeneous of degree $p_0$ and even in $(x_1, x_2, x_3)$, for every $(x_1, x_2, x_3) \neq (0,0,0)$ we may normalize onto the 3 faces of the unit $\ell_\infty$ hemisphere:
- **Face 1**: $x_3 = 1$, $(x_1, x_2) \in [-1, 1]^2$;
- **Face 2**: $x_2 = 1$, $x_1 \in [-1, 1]$, $x_3 \in [-1, 1]$;
- **Face 3**: $x_1 = 1$, $(x_2, x_3) \in [-1, 1]^2$.

#### 3.2 Equality Strata of $\Phi$

We distinguish three regions where degeneracy or equality requires special treatment.
1. **Stratum A (Boundary degeneracy)**: $t_3 \to 0$ (Vertex: $\alpha_4 \to 1$) or $t_2 \to 0$ (Edge: $\alpha_1, \alpha_2 \to 0$), and $t_1 \to 0$ ($\alpha_1 \to 0$, where $\Phi = O(t_1)$ is nonsingularly desingularized by $\Psi := \Phi / t_1$).
2. **Stratum B (Codimension-three locus over $\alpha_4 = 1/2$)**: $t_3(1 + (1+t_1)t_2) = 1$ (equivalently $2\alpha_4 = 1$, hence $B = 0$, $M = 1$, $\gamma = 0$) and $x_1 = x_2 = x_3$. Here $y_1 : y_2 : y_3 : y_4 = \alpha_1 : \alpha_2 : \alpha_3 : (-\alpha_4)$ gives $\Phi = 0$ and $\nabla_{(x_1,x_2,t_3)} \Phi = 0$.
3. **Stratum C (Isolated symmetric extremal)**: $t_1 = t_2 = t_3 = 1$ ($\alpha_i = 1/4$, $\theta_j = 1/3$, $C_1 = C_2 = C_3 = (3/4)^r$) and $x_1 = x_2 = 1, x_3 = -1$ (so $y = (1, 1, -1, -1)$ up to $S_4$ permutation and sign).

Indeed, at $t_1=t_2=t_3=1$ and $x_1 = x_2 = 1, x_3 = -1$ (so $y = (1, 1, -1, -1)$), the exact identity $(3/2)^r = 2$ gives
$$
C_3 \cdot 2^{p_0} = \left(\frac{3}{4}\right)^r 2^{r+1} = 2\left(\frac{3}{2}\right)^r = 4,
$$
so $Q_{12} = 1 + 1 - 4 = -2$ and $Q_{34} = 1 + 1 - 0 - 0 = 2$, yielding $\Phi(1,1,1; 1,1,-1) = 0$ (corresponding directly to the sharp primal extremal $x=(-1,1,1), y=(1,-1,1), z=(1,1,-1)$).

#### 3.3 Exact Zero-Gap Domain Partition

We partition $(t_1, t_2, t_3) \in (0, 1]^3$ into four overlapping-on-boundary regions with **zero gaps**, matching the exact compile-time constants `T1_MIN = 0.05`, `T2_MIN = 0.02`, `T3_MIN = 0.05`, `R_C = 0.0001` in `./verify_hh_bulk.c`:
1. **Region 1 (Stratum A Vertex)**: $t_3 \in (0, 0.05]$, $(t_1, t_2) \in (0, 1]^2$ — closed analytically with IA-certified inequalities (§4.1, `cert_vertex_or_low_t3(1.0, 0.05, ...)`).
2. **Region 2 (Stratum A Edge)**: $t_2 \in (0, 0.02]$, $t_3 \in [0.05, 1]$, $t_1 \in (0, 1]$ — covered with overlap by Low-$t_3$ Edge ($t_3 \in [0.05, 0.25]$, §4.1, `cert_vertex_or_low_t3(0.02, 0.25, ...)`) and Full Edge ($t_3 \in [0.20, 1]$, §4.2, `cert_edge_case0` + `cert_edge_x3_eq_1`).
3. **Region 3 ($t_1$-Boundary Slab)**: $t_1 \in (0, 0.05]$, $t_2 \in [0.02, 1]$, $t_3 \in [0.05, 1]$ — uncapped 5D IA branch-and-bound verification of the nonsingular quotient $\Psi := \Phi / t_1 \ge 0$ across all three projective faces (`mode = 1`, 864 initial tasks).
4. **Region 4 (5D Compact Bulk)**: $t_1 \in [0.05, 1]$, $t_2 \in [0.02, 1]$, $t_3 \in [0.05, 1]$ — uncapped 5D IA branch-and-bound verification of $\Psi = \Phi / t_1 \ge 0$ (and $\Phi \ge 0$ where non-cancelling) across all three projective faces (`mode = 0`, 5,976 initial tasks), using the certified Stratum C 5D Hessian ball + 4D valley tube (§5.1) and the zero-cancellation Stratum B Hessian / direct checker (§5.2).

Note that Regions 3 and 4 are parameterized in `a4` on $[0.24, 0.96]$ (which strictly contains the exact range of $\alpha_4 = 1 / (1 + t_3(1 + (1+t_1)t_2)) \in [1/4, 1/(1 + 0.05(1+0.02))] \subset [0.25, 0.952]$ on $t_2 \ge 0.02, t_3 \ge 0.05$, and recovers $t_3 = (1 - a_4)/(a_4(1 + (1+t_1)t_2))$). Every box whose $t_3$-enclosure lies strictly below `T3_MIN = 0.05` or strictly above `1.0` is sound-pruned as outside the domain.

---

### 4. Stratum A Analytic Regimes (Vertex and Edge)

The numerical sufficient conditions in §4.1–§4.2 are certified with directed-rounding interval arithmetic in `verify_stratumA_constants()` (`stratumA_constants_passed: true`).

#### 4.1 Unified Vertex ($t_3 \le 0.05, t_2 \le 1$) and Low-$t_3$ Edge ($t_3 \le 0.25, t_2 \le 0.02$)

**Lemma E1 (Weighted Uniform Convexity / Jensen-Gap Constant $c_J = 0.45$).** *For $p_0 = \log 3 / \log(3/2)$, all $\lambda \in [0, 1]$, and all $u, v \in \mathbb{R}$,*
$$
\lambda |u|^{p_0} + (1 - \lambda) |v|^{p_0} - |\lambda u + (1 - \lambda) v|^{p_0} \ge c_J \, \lambda(1 - \lambda) (u - v)^2 \bigl(|u|^{p_0 - 2} + |v|^{p_0 - 2}\bigr) \quad \text{with } c_J = 0.45.
$$
*(In particular, at $\lambda = 1/2$, multiplying by $2$ gives $|u|^{p_0} + |v|^{p_0} - 2^{1-p_0}|u+v|^{p_0} \ge \frac{c_J}{2}(u-v)^2(|u|^{p_0-2}+|v|^{p_0-2})$ with constant $c_J/2 = 0.225$. By homogeneity and symmetry $(u,v) \mapsto (v,u)$ and $(u,v) \mapsto (-u,-v)$, the inequality reduces to verifying $f(\lambda, t) = (\lambda + (1-\lambda)|t|^{p_0} - |\lambda + (1-\lambda)t|^{p_0}) / (\lambda(1-\lambda)(1-t)^2(1 + |t|^{p_0-2})) \ge 0.45$ over $(\lambda, t) \in [0, 1] \times [-1, 1]$, certified by directed-rounding IA in `cert_lemma_E1(0.45)`.)*

**Theorem 4.1 (Unified Asymmetric Hölder Closure for Vertex and Low-$t_3$ Edge).** *Let $(T_2^{\max}, T_3^{\max}) \in \{(1.0, 0.05),\, (0.02, 0.25)\}$. For all $(t_1, t_2, t_3) \in (0, 1] \times (0, T_2^{\max}] \times (0, T_3^{\max}]$ and all $(x_1, x_2, x_3) \in \mathbb{R}^3$, $\Phi(t_1, t_2, t_3; x_1, x_2, x_3) \ge 0$.*

*Proof.* On both regimes, with $r = p_0 - 1$, $Z = 1 + t_3 + (1+t_1)t_2 t_3$, $B = (1 - t_3)^2 - ((1+t_1)t_2 t_3)^2 > 0$, and $q_{1223} = 1 + t_1 t_2^2 t_3$, define $\Delta M = \frac{t_2 B}{Z(1+t_1)q_{1223}}$, $M = 1 + t_1 \Delta M > 1$, $d_1 = \frac{1 - t_3 + (1+t_1)\Delta M}{1 + t_1 t_3}$, and $t_{g,\min} = \frac{B}{Z(1+t_1 t_3)}$. Choosing asymmetric Hölder / splitting parameters $(\kappa_3, \beta_1, \lambda_{1,c}) = (1.30, 0.65, 0.45)$ on the Vertex and $(1.15, 0.65, 0.45)$ on the Low-$t_3$ Edge (note that `cert_vertex_or_low_t3` does not invoke Lemma E1; its fifth argument `0.45` is the Hölder split parameter $\lambda_{1,c}$, while Lemma E1 is used in Theorem 4.2 below), set $g_r(u) = ((1+u)^r - 1)/u$,
$$
U_1 = d_1 g_r(t_1 d_1) + \beta_1 g_r(-\beta_1 t_1), \qquad \Delta_2 = \frac{t_{g,\min} - (\kappa_3 - 1) + \kappa_3 t_1 t_{g,\min}}{1 + t_1},
$$
and, with $w = \frac{t_1}{t_1 + t_3} \in [0, 1]$ and $\omega_w = 1 - w(1 - t_3)$, set $D_2 = (1 - t_3) - \lambda_{1,c} \omega_w - \omega_w (1 + \lambda_{1,c} w)(t_1 + t_3)\Delta M$. Separating the $|x_1|^{p_0}$, $|x_2|^{p_0}$, and $|x_3|^{p_0}$ terms reduces $\Phi \ge 0$ to certifying the following strict inequalities uniformly over $(t_1, t_2, t_3)$:
1. $B > 0$ and $\Delta_2 > 0$;
2. the $|x_2|^{p_0}$-coefficient slack $b_2 := \Delta_2 g_r(-t_1 \Delta_2) - t_3^r U_1 (1 + t_2)^r > 0$ (where the exact identity $1 - t_1 \Delta_2 = (1 - t_1 t_{g,\min})(1 + \kappa_3 t_1)/(1+t_1) \ge 0$ guarantees $-t_1 \Delta_2 \ge -1$ so `iv_gr_ge_m1` is in-domain);
3. the $|x_1|^{p_0}$-coefficient slack $c_1 := (1 - \kappa_3^{-r}) - \bigl(\frac{t_3(1+t_1)M(1+\lambda_{1,c})}{\lambda_{1,c}}\bigr)^r t_2^r - t_3^r \beta_1^{-r} t_2^r > 0$;
4. the $|x_3|^{p_0}$-coefficient slacks $D_2 > 0$ and $a_0 := D_2 g_r(-w D_2) - t_3^r (t_1 + t_3) U_1 (1 + t_2)^r > 0$ (using an exact enclosure of $w = t_1/(t_1+t_3)$).


Here are the coefficient calculations for Theorem 4.1. Write $p=p_0$, $a=t_1$, $b=t_2$, $c=t_3$, $\lambda=\lambda_{1,c}$, $\kappa=\kappa_3$, $\beta=\beta_1$ and $h=bx_2+x_3$. Use
$$
|u+v|^p\le(1+s)^r(|u|^p+s^{-r}|v|^p),\qquad s>0.
$$
For $C_3|x_2+ax_1|^p$ take $s=\kappa a$. Since $\gamma\ge a t_{g,\min}$ by $(1+c)(1+ac)\ge P$, the two coefficients are bounded by $(1-a\Delta_2)^r$ and $a\kappa^{-r}$ (using $1-a\Delta_2\le1$). For $C_2|x_3+abx_1|^p$ take $s=\lambda w$. The identity
$$
C_2^{1/r}(1+\lambda w)=\omega_w M(1+\lambda w)=1-wD_2
$$
gives the $x_3$ coefficient. The $x_1$ coefficient is at most $ab[b c(1+a)M(1+\lambda)/\lambda]^r$ since $ab/w=b(a+c)$. Finally split $h=(h+abx_1)-abx_1$ with weights $1-\beta a,\beta a$. This gives
$$
|h+abx_1|^p-C_1|h|^p\ge -aU_1|h|^p-ab^{p}\beta^{-r}|x_1|^p
$$
because $C_1=(1+ad_1)^r$. Inserting $|h|^p\le(1+b)^r(b|x_2|^p+|x_3|^p)$ yields
$$
\Phi\ge ab c_1|x_1|^p+ab b_2|x_2|^p+w a_0|x_3|^p .
$$

All conditions are certified uniformly over the entire 3D parameter box via interval subdivision in `cert_vertex_or_low_t3(1.0, 0.05, 1.30, 0.65, 0.45)` and `cert_vertex_or_low_t3(0.02, 0.25, 1.15, 0.65, 0.45)`. $\square$

#### 4.2 Complete Stratum A Edge ($t_2 \le 0.02, t_3 \in [0.20, 1]$)

**Theorem 4.2 (Complete Edge Closure).** *For all $(t_1, t_2, t_3) \in (0, 1] \times (0, 0.02] \times [0.20, 1]$ and all $(x_1, x_2, x_3) \in \mathbb{R}^3$, $\Phi(t_1, t_2, t_3; x_1, x_2, x_3) \ge 0$.*

*Proof.* By homogeneity and sign symmetry $x \mapsto -x$, either $x_3 = 0$ or $x_3 = 1$.

1. **Edge Case 0 ($x_3 = 0$, certified in `cert_edge_case0()`).** Setting $x_3 = 0$ in $\Phi = Q_{12} + Q_{34}$ yields
   $$
   \Phi(t_1, t_2, t_3; x_1, x_2, 0) = t_2\bigl(t_1 - C_2 t_1^{p_0} t_2^r\bigr)|x_1|^{p_0} + t_2\bigl(1 - t_3^r C_1 t_2^r\bigr)|x_2|^{p_0} + t_2\bigl((t_2 t_3)^r - C_3\bigr)|t_1 x_1 + x_2|^{p_0}.
   $$
   Across $(t_1, t_2, t_3) \in [0, 1] \times [0, 0.02] \times [0.25, 1]$ (with $t_3 \in [0.20, 0.25]$ already covered by Theorem 4.1), `cert_edge_case0()` first certifies $1 - \gamma \ge (1 + t_1) t_2 t_3$, equivalently $C_3 = ((1 - \gamma)/(1 + t_1))^r \ge (t_2 t_3)^r$, so the combined coefficient $t_2((t_2 t_3)^r - C_3) \le 0$. Applying Hölder's inequality $|t_1 x_1 + x_2|^{p_0} \le (1 + t_1)^r(t_1 |x_1|^{p_0} + |x_2|^{p_0})$ then bounds $\Phi(t_1, t_2, t_3; x_1, x_2, 0) \ge t_2^{p_0} t_1 c_1 |x_1|^{p_0} + t_2^{p_0} t_1 c_2 |x_2|^{p_0}$ (where the negative contribution from $1 - (1 - \gamma)^r$ when $B < 0$ is enclosed using $2 - r = 3 - p_0 > 0$), and `cert_edge_case0()` certifies $c_1 > 0$ and $c_2 > 0$ uniformly on the entire box.

2. **Edge Case $x_3 = 1$ (certified in `cert_edge_x3_eq_1(0.45)`).** Let $\alpha := p_0 - 2 \in (0, 1)$, $\mu := \frac{t_1 t_2}{1 + t_1}$, $C_{\mathrm{sum}} := t_3^r C_1 + C_2$, and introduce the scaled mean and difference variables
   $$
   s = \frac{t_1 x_1 + x_2}{1 + t_1}, \qquad d = x_1 - x_2, \qquad s_B = \frac{1 - t_3}{(1 + t_1) t_2 t_3}, \qquad b = 1 + (1 + t_1) t_2 s,
   $$
   so that $B = (1 - t_3)^2 - ((1+t_1)t_2 t_3)^2 = ((1+t_1)t_2 t_3)^2 (s_B^2 - 1)$, $w_b := t_3 b - 1 = (1 + t_1) t_2 t_3 (s - s_B)$, and Stratum B sits at $s_B = 1, s = 1, d = 0$. The exact zero-cancellation identities $M^r - 1 = (M - 1) g_r(M - 1) = t_1 \Delta M \cdot g_r(t_1 \Delta M)$ (with $\Delta M$ as in §4.1, and $M - 1 = t_1 \Delta M$ denoted `dM` locally in `cert_edge_x3_eq_1`) and $1 - (1 - \gamma)^r = \gamma \cdot g_r(-\gamma)$ (where $g_r(u) = ((1+u)^r - 1)/u$) factor $t_1 B$ (or $t_1 t_2^3 m_B$) cleanly out of every comparison.

   **Exact $d$-absorption for $|s| \ge s_{\mathrm{lo}} > 0$.** Writing $x_1 = s + d/(1+t_1)$ and $x_2 = s - t_1 d/(1+t_1)$, Lemma E1 ($c_J = 0.45$) on $Q_{12}$ together with $|x_1|^\alpha + |x_2|^\alpha \ge |s|^\alpha$ and $|x_1|^\alpha + |x_2|^\alpha \ge (|x_1|+|x_2|)^\alpha \ge |d|^\alpha$ gives
   $$
   Q_{12} - Q_{12}(d=0) \ge 0.99 c_J \mu |s|^\alpha d^2 + 0.01 c_J \mu |d|^{p_0}.
   $$
   In $Q_{34}$, $b$ is independent of $d$. Define the globally $C^1$ signed power $\varphi_r(a) := \operatorname{sgn}(a)|a|^r$ on $\mathbb{R}$ (so $\frac{d}{da}|a|^{p_0} = p_0 \varphi_r(a)$, $\varphi_r'(a) = r|a|^\alpha$, and $\varphi_r(ca) = c^r \varphi_r(a)$ for all $c > 0$ and $a \in \mathbb{R}$). Expanding $|a + h|^{p_0} - |a|^{p_0} \le p_0 \varphi_r(a) h + \tfrac12 p_0 r |a|^\alpha h^2 + |h|^{p_0}$ (which holds for all $a, h \in \mathbb{R}$ by Taylor's integral remainder and $|a + \tau h|^\alpha \le |a|^\alpha + \tau^\alpha |h|^\alpha$, since $p_0 r \int_0^1 (1-\tau)\tau^\alpha\,d\tau = 1$) at $a = 1 + t_2 s, h = -\mu d$ and $a = 1 + t_1 t_2 s, h = \mu d$:
   - the $|d|^{p_0}$ term $C_{\mathrm{sum}} \mu^{p_0} |d|^{p_0}$ is strictly absorbed by $0.01 c_J \mu |d|^{p_0}$ via `dp0_slack` ($0.01 c_J - C_{\mathrm{sum}} \mu^r > 0$);
   - the quadratic term is bounded by $\tfrac12 p_0 r \mu^2 C_{\mathrm{sum}} (s_{\mathrm{lo}}^{-\alpha} + t_2^\alpha) |s|^\alpha d^2$ (using $|1 + t_2 s|^\alpha \le 1 + t_2^\alpha |s|^\alpha \le (s_{\mathrm{lo}}^{-\alpha} + t_2^\alpha)|s|^\alpha$ and similarly for $|1 + t_1 t_2 s|^\alpha$), leaving a net quadratic term $\ge K_d \mu |s|^\alpha d^2$ with $K_d := 0.99 c_J - \tfrac12 p_0 r \mu C_{\mathrm{sum}} (s_{\mathrm{lo}}^{-\alpha} + t_2^\alpha) > 0$;
   - the linear term is $L_d d$ with $L_d = p_0 \mu \bigl[t_3^r C_1 \varphi_r(1 + t_2 s) - C_2 \varphi_r(1 + t_1 t_2 s)\bigr] = p_0 \mu M^r \bigl(\varphi_r(\xi_1) - \varphi_r(\xi_2)\bigr)$, where $\xi_1 = \lambda_A \cdot 1 + (1-\lambda_A)(t_3 b) = \frac{t_3(1+t_1)}{1+t_1 t_3}(1+t_2 s)$ and $\xi_2 = \lambda_B \cdot 1 + (1-\lambda_B)(t_3 b) = \frac{t_3(1+t_1)}{t_1+t_3}(1+t_1 t_2 s)$ (with $\lambda_A = \frac{t_1 t_3}{1+t_1 t_3}$, $\lambda_B = \frac{t_3}{t_1+t_3}$) satisfy $\xi_1 - \xi_2 = \frac{(1-t_1) t_3 (1+t_1)}{P} w_b$. Because every point $\xi$ between $\xi_1$ and $\xi_2$ is a convex combination of $1$ and $t_3 b$ (so $|\xi| \le \max(1, |t_3 b|)$ regardless of the signs of $b, \xi_1, \xi_2$), the mean value theorem applied to $\varphi_r$ yields $|L_d| \le p_0 r \mu M^r \max(1, |t_3 b|^\alpha) \frac{|1-t_1| t_3 (1+t_1)}{P} |w_b|$.

   Meanwhile, applying Lemma E1 ($c_J = 0.45$, valid for all real $u, v \in \mathbb{R}$) to the two convex combinations $\xi_1, \xi_2$ of $1$ and $t_3 b$ in $Q_{34}(d=0)$ yields
   $$
   Q_{34}(d=0) \ge (1 - M^r)(1 + t_3^r |b|^{p_0}) + J_{34}, \qquad J_{34} := M^r c_J \frac{t_1(1+t_3)}{P} w_b^2 \bigl(1 + |t_3 b|^\alpha\bigr).
   $$
   Completing the square $K_d \mu |s|^\alpha d^2 + L_d d \ge -\frac{L_d^2}{4 K_d \mu |s|^\alpha}$ and using $\frac{\max(1, |t_3 b|^\alpha)^2}{|s|^\alpha(1 + |t_3 b|^\alpha)} \le \frac{\max(1, |t_3 b|^\alpha)}{|s|^\alpha} \le \max\bigl(s_{\mathrm{lo}}^{-\alpha}, (t_3/s_{\mathrm{lo}} + (1+t_1)t_2 t_3)^\alpha\bigr)$ (since $|t_3 b| \le t_3(1 + (1+t_1)t_2|s|)$ for all $s \in \mathbb{R}$) gives $\frac{L_d^2}{4 K_d \mu |s|^\alpha} \le \rho_L J_{34}$ with
   $$
   \rho_L := \frac{t_2 (1+t_1)(1-t_1)^2 t_3^2 (p_0 r)^2 M^r \max\bigl(s_{\mathrm{lo}}^{-\alpha}, (t_3/s_{\mathrm{lo}} + (1+t_1)t_2 t_3)^\alpha\bigr)}{4 K_d c_J P (1+t_3)} < 0.90,
   $$
   leaving the globally real-valued, $d$-free lower bound (valid for all $s \in \mathbb{R}$ with $|s| \ge s_{\mathrm{lo}}$)
   $$
   \Phi(t_1, t_2, t_3; x_1, x_2, 1) \ge Q_{12}(d=0) + (1 - M^r)(1 + t_3^r |b|^{p_0}) + (1 - \rho_L) J_{34}. \qquad (\star)
   $$
   Together with Young's inequality for $|s| \le 0.25$, this partitions the entire $(s_B, s)$ half-plane $[0, \infty) \times \mathbb{R}$ with zero gaps:
   - **Sub-stage (D1)** ($t_3 \in [0.20, 1]$, global $d$-absorption for $|s| \ge 0.25$, all $B \ge 0$ / $s_B \ge 1$ cases E-II(a-far) $|s| \ge 1.50$ and E-II(a-near) $|s| < 1.50, |s - s_B| \ge s_B/2$, plus Case E-I(a) $|s| \le 0.25, s_B \ge 0.625$ via Young's inequality, where $|s - s_B| \ge \max(0.375, s_B/2)$): every ratio is certified strictly $< 1$ on $[0,1] \times [0, 0.02] \times [0.20, 1]$. For $B \ge 0$ ($s_B \ge 1$), the only remaining points with $|s| < 1.50$ (including $[1.25, 1.50]$) satisfy $|s - s_B| < s_B/2$, which forces $s > s_B/2 \ge 0.5$ and $s_B < 2s < 3.0$, placing them strictly inside Sub-stage (E) ($s_B \in [0, 3.0], s \in [0.5, 4.5]$) with zero gap.
   - **Sub-stage (D2)** ($B < 0$, parameterized cleanly by $(t_1, t_2, s_B) \in [0,1] \times [0, 0.02] \times [0, 1]$ with $m_B / t_2^2 = ((1+t_1)t_3)^2 (1 - s_B^2) \ge 0$): certifies Case E-I(b) ($|s| \le 0.25, s_B \in [0, 0.625]$), Case E-III(a) ($|s| \in [0.25, 0.5], s_B \in [0, 1]$), Case E-III(b) ($s \le -0.5$, split at $s = -4.0$: on $[-4.0, -0.5]$ we have $b \ge 1 - 4(1+t_1)t_2 > 0$ so $|s|^\alpha/(1 + |t_3 b|^\alpha) \le 4^\alpha/(1 + (t_3(1 - 4(1+t_1)t_2))^\alpha)$; on $s \le -4.0$, writing $y = (1+t_1)t_2|s| > 0$ so $b = 1 - y$, we have $y^\alpha \le 1 \le t_3^{-\alpha}(1 + t_3^\alpha|1-y|^\alpha)$ for $y \le 1$ and $t_3^\alpha y^\alpha \le t_3^\alpha(1 + (y-1)^\alpha) \le 1 + t_3^\alpha|1-y|^\alpha$ for $y > 1$ by subadditivity of $(\cdot)^\alpha$ and $t_3 \in (0, 1]$, hence $|s|^\alpha / (1 + |t_3 b|^\alpha) \le ((1+t_1)t_2 t_3)^{-\alpha}$ for all $s < 0$, with equality only when $b = 0$ and $t_3 = 1$), and Case E-III(c) ($s \ge 10.0$).
   - **Sub-stage (E) (Stratum B Corner 3b-ii, $s_B \in [0, 3.0], s \in [0.5, 4.5]$)**: note that here $s \ge 0.5 > 0$ and $b = 1 + (1+t_1)t_2 s \ge 1 > 0$, so $|s|^{p_0} = s^{p_0}$, $|b|^{p_0} = b^{p_0}$, and $|t_3 b|^\alpha = (t_3 b)^\alpha$ are strictly positive real powers. Set $u = s - 1$, $v = s_B - 1$, $\widetilde{B} = ((1+t_1)t_3)^2(s_B + 1) > 0$, $\gamma_B = \frac{(1+t_3)\widetilde{B}}{Z P}$, $M_B = \frac{\widetilde{B}}{Z(1+t_1)q_{1223}}$, so $B = t_2^2 v \widetilde{B}$, $\gamma = t_1 t_2^2 v \gamma_B$, $M - 1 = t_1 t_2^3 v M_B$, and $w_b = (1+t_1)t_2 t_3(u - v)$. Substituting $s^{p_0} = 1 + u G_{p_0}(u)$ and $(t_3 b)^{p_0} = 1 + w_b G_{p_0}(w_b)$ (where $G_{p_0}(w) = ((1+w)^{p_0} - 1)/w$) into $(\star)$ and using the exact algebraic cancellation
     $$
     t_2(1+t_1)\gamma - \frac{1+t_3}{t_3}(M-1) = -\frac{t_1^2 t_2 (1+t_3) B^2}{Z(1+t_1) P t_3 q_{1223}}
     $$
     together with $g_r(-\gamma) - g_r(M-1) = (-\gamma - (M-1)) g_{\mathrm{diff}}$ (where $-\gamma$ and $M - 1$ always have opposite signs so $0 \in \operatorname{hull}(-\gamma, M-1)$ and $g_{\mathrm{diff}} \in \frac{r(r-1)}{2}(1 + \operatorname{hull}(-\gamma, M-1))^{r-2}$), the right-hand side of $(\star)$ factors as $t_1 t_2^2$ times an exact binary quadratic form in $(u, v)$:
     $$
     \Phi(t_1, t_2, t_3; x_1, x_2, 1) \ge t_1 t_2^2 \, Q_E(u, v), \qquad Q_E(u, v) := A_0 (u - v)^2 + t_2 C_u u v + t_2 C_v v^2 = A_0 u^2 + (t_2 C_u - 2 A_0) u v + (A_0 + t_2 C_v) v^2,
     $$
     where
     $$
     A_0 = (1 - \rho_L) M^r c_J \frac{1+t_3}{P} ((1+t_1)t_3)^2 \bigl(1 + (t_3 b)^\alpha\bigr), \qquad C_u = (1+t_1)\gamma_B g_r(-\gamma) G_{p_0}(u) - M_B g_r(M-1)(1+t_1)t_2 G_{p_0}(w_b),
     $$
     $$
     C_v = M_B g_r(M-1)(1+t_1)t_2 G_{p_0}(w_b) - (1+t_1)\gamma_B t_1 t_2^2 (\gamma_B + t_2 M_B) g_{\mathrm{diff}} - g_r(M-1)\frac{t_1 t_2^2 \widetilde{B}^2 (1+t_3)}{Z(1+t_1)P t_3 q_{1223}}.
     $$
     The discriminant of $Q_E$ is $(t_2 C_u - 2 A_0)^2 - 4 A_0(A_0 + t_2 C_v) = -t_2\bigl[4 A_0 (C_u + C_v) - t_2 C_u^2\bigr] =: -t_2 \,\mathrm{disc}_0$. Because $h(C_u) = 4 A_0 C_u - t_2 C_u^2$ is concave in $C_u$, its minimum over $[\underline{C_u}, \overline{C_u}]$ is attained at one of the endpoints $\underline{C_u}$ or $\overline{C_u}$. Certifying $A_0 > 0$ and $\mathrm{disc}_0 > 0$ uniformly over the closed parameter box $(t_1, t_2, s_B, s) \in [0,1] \times [0, 0.02] \times [0, 3.0] \times [0.5, 4.5]$ implies that on the entire positive-ratio target domain $t_1, t_2 > 0$, the discriminant $-t_2\,\mathrm{disc}_0$ is strictly negative, so $Q_E(u, v)$ is strictly positive definite and $\Phi \ge t_1 t_2^2 Q_E(u, v) \ge 0$ (vanishing for $t_1, t_2 > 0$ only on the Stratum B equality face $u = v = 0$, $d = 0$); on the boundary $t_2 = 0$, $Q_E(u, v) = A_0(u - v)^2 \ge 0$ is positive semidefinite and the prefactor $t_1 t_2^2$ vanishes.
   - **Sub-stage (F) (Bridge)**: covers $s_B \in [0, 1], s \in [4.5, 10.0]$, bridging cleanly between Sub-stage (E) ($s \le 4.5$) and Sub-stage (D2) ($s \ge 10.0$).

Combining Sub-stages (A)–(F) closes $\Phi \ge 0$ on the entire Stratum A Vertex and Edge without any gap. $\square$

---

### 5. Local Hessian Certificates for Strata C and B

#### 5.1 Stratum C: 1D Valley Curve, 5D Positive-Definite Hessian, and 4D Valley Tube

Near the isolated extremal $t_1 = t_2 = t_3 = 1$, $x_1 = x_2 = 1$, $x_3 = -1$ (i.e., $\alpha_i = 1/4$, $y = (1,1,-1,-1)$), we parameterize the weights by $(s_1, s_2, s_3)$ as
$$
\alpha_1 = \tfrac{1}{4} + s_1 + s_2 + s_3,\quad \alpha_2 = \tfrac{1}{4} + s_1 - s_2 - s_3,\quad \alpha_3 = \tfrac{1}{4} - s_1 + s_2 - s_3,\quad \alpha_4 = \tfrac{1}{4} - s_1 - s_2 + s_3,
$$
and write $z_1 = \frac{1}{4} + w_1$, $z_2 = \frac{1}{4} - w_1$, $z_3 = -\frac{1}{4} + w_2$, $z_4 = -\frac{1}{4} - w_2$. The two Stratum C evaluators use matched coordinate charts:
- In the **4D transverse valley tube** (`eval_F_stratumC_4d` and the primary table lookup in `inside_stratumC`), with $c_+ = \frac{0.25}{0.25 + s_1}$ and $c_- = \frac{0.25}{0.25 - s_1}$, the transverse coordinates $y = (s_2, s_3, u_1, u_2)$ satisfy
  $$
  w_1 = u_1 + c_+(s_2 + s_3), \qquad w_2 = u_2 - c_-(s_2 - s_3) = u_2 + c_-(s_3 - s_2),
  $$
  so that $z_1/\alpha_1 = c_+(1 + u_1/(c_+ \alpha_1))$, $z_2/\alpha_2 = c_+(1 - u_1/(c_+ \alpha_2))$, $z_3/\alpha_3 = -c_-(1 - u_2/(c_- \alpha_3))$, and $z_4/\alpha_4 = -c_-(1 + u_2/(c_- \alpha_4))$, keeping $y = 0$ exact along the entire 1D symmetry axis $s_1 \in (-1/4, 1/4)$.
- In the **5D extremal ball** around $(0,0,0,0,0)$ (`eval_F_stratumC_diag`), the unweighted shift $c_+ = c_- = 1$ is used: $y_0 = (s_2, s_3, u_{1,0}, u_{2,0})$ with $w_1 = u_{1,0} + s_2 + s_3$ and $w_2 = u_{2,0} + s_3 - s_2$. In the 5D fallback of `inside_stratumC`, $(u_1, u_2)$ is converted explicitly to $(u_{1,0}, u_{2,0}) = (w_1 - (s_2+s_3),\, w_2 + (s_2-s_3))$ before checking membership in $[-R_C, R_C]^5$.

**Theorem 5.1 (Stratum C Ball and 4D Valley Tube Certificate).** *Let $y = (s_2, s_3, u_1, u_2)$ denote the 4D valley-tube coordinates and $y_0 = (s_2, s_3, u_{1,0}, u_{2,0})$ the 5D ball coordinates above.*
1. **5D Extremal Ball (`R_C = 0.0001`).** *At $(y_0, s_1) = (0, 0)$, $F = 0$ and $\nabla F = 0$. On the entire 5D cube $[-R_C, R_C]^5$ in $(y_0, s_1)$, the interval $5 \times 5$ Hessian enclosure $[H_F]$ is strictly positive definite (`iv_is_posdef(5, H)`), so $F(y_0, s_1) \ge 0$ on $[-R_C, R_C]^5$ with equality iff $(y_0, s_1) = (0, 0)$.*
2. **1D Symmetry Axis (`verify_stratumC_curve`).** *On $y = 0$, $g(t) := F(0, t/4) = \frac{1}{2}((1+t)^{1-p_0} + (1-t)^{1-p_0}) - 2^{-p_0}((3+t^2)/(1-t^2))^{p_0-1}$ is even with $g(0) = g'(0) = 0$. Directed-rounding IA certifies $g''(t) > 0$ on $[0, 0.05]$ and $g(t) > 0$ on $[0.05, 0.96]$, hence $F(0, s_1) \ge 0$ for all $|s_1| \le 0.24$.*
3. **4D Transverse Valley Tube (`cert_stratumC_tube_slice`).** *In the $(y, s_1)$ coordinates of `eval_F_stratumC_4d`, $F(-y, s_1) = F(y, s_1)$ identically for every fixed $s_1 \in (-1/4, 1/4)$, so $\nabla_y F(0, s_1) = 0$ identically and $F(y, s_1) = F(0, s_1) + \int_0^1 (1-\tau) y^T H_y(\tau y, s_1) y\, d\tau$. Partitioning $s_1 \in [-0.16, 0.16]$ into `STRATUMC_N = 160` slices of width $0.002$, `verify_stratumC()` pre-certifies a maximal radius $R(s_1) \in \{0.012, 0.010, 0.008, 0.006, 0.004, 0.002\}$ on each slice where $[H_y(y, s_1)]$ is strictly positive definite throughout $[-R(s_1), R(s_1)]^4$ (exploiting $y \mapsto -y$ symmetry via $2^4/2$ sub-orthants). Any bulk box whose $(y, s_1)$-enclosure lies inside the union of certified slices (or whose converted $(y_0, s_1)$-enclosure lies inside $[-R_C, R_C]^5$) is immediately certified (`pruned_stratumC`: 341,361 boxes).*

*Verification.* Certified in `./verify_hh_bulk` (`stratumC_hessian_passed: true`).

#### 5.2 Stratum B: Zero-Cancellation 4-Term Hessian & 3-Stage Direct Checker

On Stratum B, $a_4 = \alpha_4 = 1/2$ (equivalently $t_3(1 + (1+t_1)t_2) = 1$) and $x_1 = x_2 = x_3 \neq 0$. Fixing $(t_1, t_2)$, we define the transverse coordinates
$$
v_1 = \frac{x_1 - x_2}{x_3}, \qquad v_2 = \frac{x_2 - x_3}{x_3} + \frac{t_1}{1 + t_1} v_1 = \frac{x_2 + t_1 x_1}{(1 + t_1) x_3} - 1, \qquad \delta = a_4 - \frac{1}{2},
$$
where the rewritten identity for $v_2$ eliminates interval dependency in $t_1$ (using exact monotonicity of $t_1/(1+t_1)$). On Stratum B ($v_1 = v_2 = \delta = 0$), $\Psi = \Phi / t_1$ satisfies $\Psi = 0$ and $\nabla_{(v_1, v_2, \delta)} \Psi = 0$.

To eliminate catastrophic $O(1)$ and $O(t_2)$ interval cancellation in the $O(t_2^3)$ smallest Hessian eigenvalue near $t_2 = 0.02$, `./verify_hh_bulk.c` decomposes $\Psi / x_3^{p_0}$ into an exact **zero-cancellation 4-term form** $T_1 + T_2 + T_3 + T_4$ in orthogonalized coordinates $(v_1, v_2, w)$ (with $w = -4\delta + (c_0 - \beta) v_2$, where $c_0 = u_{12}/(1+u_{12})$ and $u_{12} = (1+t_1)t_2$), factoring $t_2^2$ and $t_1$ analytically in `eval_Psi_stratumB_diag_b` using the exact Taylor remainder enclosures `ad2_psi_p0(u)` for $((1+u)^{p_0} - 1 - p_0 u)/u^2$, `ad2_gp0(u)` for $((1+u)^{p_0} - 1)/u$, and `ad2_gr(u)` for $((1+u)^r - 1)/u$ (`ad2_phi_p0` is used only in Stratum C).

**Theorem 5.2 (Stratum B Direct & Segmented Ray Criterion).** *In the Stratum B collar ($|x_i| > 0.02$ of uniform sign, $|\delta| \le 0.16$), `./verify_hh_bulk.c` applies two sound pruning mechanisms:*
1. **3-Stage Direct Checker (`check_stratumB_direct`)**: computes the exact 3D gradient `ad3` of $\Psi$ in $(v_1, v_2, w)$, checks direct value positivity $\underline{\Psi} \ge 0$, applies the exact chain rule to obtain sound monotonicity in $(a_4, v_3, v_4)$ (reducing the box to its boundary face whenever a partial derivative has strict sign), evaluates the Baumann-centered form in $(a_4, v_3, v_4)$ and $(v_1, v_2, \delta)$, and (when `allow_hess` is active inside the valley) runs the 3D `ad2` quadratic-form / second-order test.
2. **Segmented Ray Integral-Taylor Hessian (`check_stratumB_a4`)**: splitting at $\delta = 0$ so the ray $\tau \in [0, 1]$ never crosses non-smoothness, certifies $\int_0^1 (1-\tau) H(\tau v)\,d\tau$ via a fast $K = 1$ pass (and $K = 4, 8$ refinement when needed), pruning whenever `iv_is_posdef(3, H_avg)` or `iv_quad_form_nonneg(3, H_avg, v)` holds.

Across the full certification run, these Stratum B rules certified **5,608,070 boxes** (`pruned_stratumB`).

---

### 6. Directed-Rounding Interval Arithmetic Specification

#### 6.1 Soundness of `./ia.h` and Compilation Contract

- **Rounding mode & fail-closed thread initialization**: Every execution thread (main thread, `ia_self_test`, `verify_enclosure_self_test`, `--perturb`, and all 12 `pthread` workers) calls `ia_init_thread()`, which enforces `fesetround(FE_UPWARD) == 0 && fegetround() == FE_UPWARD` and runs an active hardware `add_up` rounding self-test (aborting fail-closed on any failure). Every interval $[a, b]$ is stored as `iv = { -a, b }` so that `-lo` is rounded upward (hence `lo` is rounded downward) and `hi` is rounded upward with zero rounding-mode switches. All upward-rounded arithmetic—including the `iv_is_posdef` midpoint-radius, congruence, and Frobenius-norm fallback—executes through volatile inline-assembly helpers (`add_up`, `mul_up`, `div_up`) rather than plain C floating-point expressions, so compiler optimization under `-O2 -ffp-contract=off` cannot reorder or fold rounding away (plain C `sqrt` is used inside `iv_is_posdef` only to construct the approximate Cholesky preconditioner $R$, whose congruence $R H R^\top$ is then rigorously enclosed via `add_up`/`mul_up`). `ia_self_test()` independently certifies $p_0 = 1 + \ln 2 / \ln(3/2) \in [\mathrm{P0\_LO}, \mathrm{P0\_HI}]$ in the true containment direction using exact 100-bit integer outward-rounded `atanh(1/3)` and `atanh(1/5)` series bounds, and verifies the midpoint-radius upward-rounding witness $[-2^{-53}, 1]$. `main()` checks all `pthread_create`/`pthread_join` return codes, verifies that every scheduled task completes (`tot.tasks_done == g_ntasks > 0`), and fails closed (`"verified": false`, exit code `1`) on unknown flags or empty task selections (such as `--slab --bulk`).
- **Compiler flags**: Compiled strictly with
  ```sh
  cc -O2 -ffp-contract=off -pthread -o ./verify_hh_bulk ./verify_hh_bulk.c -lm
  ```
  Disabling FMA contraction (`-ffp-contract=off`) preserves strict IEEE-754 double rounding semantics.
- **Elementary enclosures**: `./ia.h` does not rely on `libm` `exp`/`log` or `nextafter`. Instead, `iv_log_pt(x)` uses exact IEEE-754 `frexp(x, &e)` (re-centered so $m \in [1/\sqrt{2}, \sqrt{2}]$), sets $u = (m-1)/(m+1)$ with $|u| \le 3 - 2\sqrt{2} < 0.171573$, and evaluates the 8-term `atanh` Horner series $2u \sum_{j=0}^{7} u^{2j}/(2j+1)$ in outward-rounded IA with outward-rounded `IA_INV_N[2j+1]` and `IA_LN2_LO/HI`; its truncation tail satisfies $\sum_{j=8}^{\infty} \frac{2|u|^{2j+1}}{2j+1} \le \frac{2|u|^{17}}{17(1-u^2)} < 1.20 \times 10^{-14} < 2 \times 10^{-14}$, rigorously enclosed by adding $[-2\times 10^{-14}, 2\times 10^{-14}]$ while outward-rounded IA captures all rounding error. Likewise, `iv_exp_pt(y)` handles $y \le -760$ ($[0, 2^{-1074}]$) and $y \ge 710$ ($[\mathrm{DBL\_MAX}, \infty]$) explicitly, and otherwise reduces $r = y - k\ln 2$ with $k = \mathrm{llround}(y/\ln 2)$ ($|r| \le \tfrac12\ln 2 + 10^{-10} < 0.3466$) and evaluates the degree-12 Taylor polynomial $\sum_{n=0}^{12} r^n/n!$ in outward-rounded IA; its truncation tail satisfies $\sum_{n=13}^{\infty} \frac{|r|^n}{n!} \le \frac{|r|^{13}}{13!(1-|r|/14)} < 1.75 \times 10^{-16} \ll 10^{-14}$, rigorously enclosed by $[-10^{-14}, 10^{-14}]$, followed by exact normal `ldexp` for $-1020 \le k \le 1020$ and `FE_UPWARD` hardware multiplication by exact normal powers of $2$ outside that range (preserving outward enclosure into subnormals). `iv_pow_pos` and `iv_abspow_p0` compose `iv_log` and `iv_exp` with exact monotonicity. Cancellation near $t_1 = 0$ is eliminated analytically via `ad5_diffabspow_over_t1` and exact Taylor remainder enclosures for $g_r(u) = ((1+u)^r - 1)/u$, and all $t_1$-endpoint coefficient enclosures (`ad5_r1`, `ad5_r2`, `ad5_h1_base`, `ad5_h2_base`, `ad1_r1`, `ad1_r2`, `eval_Phi_coeffs_iv`) handle both $t_3 \le 1$ and $t_3 > 1$ (verified on boundary-crossing boxes in `verify_enclosure_self_test()`).
- **Branch-and-bound pruning rules in `solve_task`**:
  1. Direct interval enclosure (`pruned_val`): $\underline{\Psi}(X) \ge 0$ (or $\underline{\Phi}(X) \ge 0$).
  2. **Baumann centered form or Hansen sequential centered form** (`pruned_cf`): exact telescoping MVT enclosure using `ad5` gradients.
  3. **Domain-invariant monotonicity face-reduction** (`pruned_mono`): because $\Omega = \{T_{3,\min} \le t_3(t_1,t_2,a_4) \le 1\}$ is not a product box and $t_3$ is strictly decreasing in each of $t_1, t_2, a_4$, restricting coordinate $i \in \{0, 1, 2\}$ downward to $X_i^{\mathrm{lo}}$ (when $\underline{g_i}(X) > 0$, which increases $t_3$) is permitted only when $\overline{t_3}(X) \le 1$, and restricting upward to $X_i^{\mathrm{hi}}$ (when $\overline{g_i}(X) < 0$, which decreases $t_3$) is permitted only when $\underline{t_3}(X) \ge T_{3,\min}$ (while coordinates $i \in \{3, 4\}$ do not affect $t_3$ and are unrestricted). Every permitted reduction therefore maps every $x \in X \cap \Omega$ into $X_{\mathrm{red}} \cap \Omega$ with $\Phi(\pi(x)) \le \Phi(x)$, so no in-domain point can be projected outside $\Omega$ and discarded by domain clipping.
  4. **Stratum C containment** (`pruned_stratumC`): 5D extremal ball ($R_C = 10^{-4}$) and 160-slice 4D transverse valley tube ($|s_1| \le 0.16$).
  5. **Stratum B direct & ray Hessian** (`pruned_stratumB`): 3-stage `check_stratumB_direct` + valley-gated / $K=1,4,8$ `check_stratumB_a4`.

#### 6.2 Product lemma for the gradient intersection

In the bivariate mean-value calculation in `eval_Psi_ad5`, consider a box on which $\xi=x_3+t_2(Ax_2+Bt_1x_1)$ avoids zero for independent uniform $A,B$ on $[0,1]$. By simultaneous sign reversal take $\xi>0$. Put $\nu=p_0-2$, $I=E[\xi^\nu]$, $k(u)=\nu u^{\nu-1}$. Integrating the second derivative of $|u|^{p_0}$ twice gives the mixed difference quotient $p_0r t_2^2 x_1x_2 I$. The code bounds $I$ by the full range of $\xi^\nu$. For each derivative other than $t_2$, at most one of the two random increments varies, so its kernel moment belongs to half the kernel range, since $E[A]=E[B]=1/2$.

The intermediate slot `I0.g[1]` is invalid in isolation for some opposite signs of $x_1,x_2$. It uses one kernel factor for both increments. We justify its sole use in the product. After removing $p_0r t_2x_1x_2$, the derivative is $2I+E[k(\xi)(\xi-x_3)]$. The computed interval permits the choice $E[k(\xi)]E[\xi-x_3]$ for the second term. Write $m=\min \xi$, $\zeta=\xi-m$, $L=\max\zeta$ at fixed parameters. The excess
$$
D=E[k(\xi)]E[\zeta]-E[k(\xi)\zeta]
$$
is nonnegative by monotonic decrease of $k$ (compare two independent copies). If $L=0$ it vanishes. Otherwise $\zeta/L$ is a convex combination of two uniforms, reflecting them as necessary. Since $\xi/(m+L)\ge\zeta/L$, convexity and decrease of $u^{\nu-1}$ give
$$
E[k(\xi)]/k(m+L)\le E[(\zeta/L)^{\nu-1}]\le\int_0^1u^{\nu-1}\,du=1/\nu<3.
$$
Hence $D\le2E[k(\xi)\zeta]\le2(I-m^\nu)$ by concavity. The value slot can therefore take $I-D/2$ while the derivative slot uses the common factor above. Interval multiplication encloses that choice, hence the true product derivative, even when the removed factor is negative or zero. This proves the validity of the intersection with `D1mD0_mvt.g[1]`.

#### Domain-Coverage Argument

Every positive weight vector sorts into the ratio chart and every nonzero direction belongs after scaling to at least one of the three closed faces. Boundary weights follow by the continuity argument in Part 2. Part 3.3 covers the ratios, with the same stored cutoffs on adjacent regions. The initial grids share endpoints. Outside-domain tests use the recovered $t_3$ interval. Subdivision covers both children including their common face, and monotonicity preserves a feasible point of no larger value as in Part 6.1. The remaining tests bound entire boxes or invoke the local certificates. Thus closure of every root implies the scalar bound, which by summation and duality proves T1.

The census contains 864 slab and 5,976 bulk roots. Direct tests closed 72,155 leaves, centered forms 12,474,085, and the two local tests 5,608,070 and 341,361 respectively. With 18,495,671 leaves and 1,907,126 one-child reductions, the forest has $2(18{,}495{,}671)+1{,}907{,}126-6{,}840=38{,}891{,}628$ nodes. Maximum depth was 35 and no box remained open.

## 5. Limitations and Open Questions

No proof assistant verifies the argument. The calculation assumes a correct compiler, consistent grid arithmetic and IEEE binary64 directed rounding. Internal review reconstructed the omitted sufficient-condition derivation in Theorem 4.1. This version supplies that calculation and the product lemma explaining the intermediate gradient defect flagged by the static audit. Both require mathematical review. The negative control checks only the extremal deficit at $p_0+10^{-3}$ and exercises no subdivision.

The range $2<p<p_0$ relies on Lee's recent preprint reduction, which we do not reprove. The case analysis gives no conceptual explanation of the threshold, complete equality classification, stability estimate or sharp constants above the threshold.

The internal priority check, arithmetic audit and one of the two reviews used the same model, limiting their independence. Several related papers were inaccessible during screening. A subsequent reading of a 2000 RIMS note reportedly found no overlap. Lee's endpoint conjecture dates to October 2026 and a collaborative project addresses the same question. Concurrent work remains possible and we make no priority claim.

## 6. Provenance, Verification Summary, and References

The package adapts the internally reviewed proof and C implementation. An offline replay reproduced the deterministic census. Two internal reviews found no blocking objections. The static audit separately flagged the local derivative issue discussed above. The arithmetic implementation is unchanged, with comments edited for publication. Run `python3 verification/check.py` from the package directory for the full calculation. The repository verifier runs only the short auxiliary control and leaves analytic review open.

### References

1. Dan-Ștefan Marinescu and Constantin P. Niculescu, [A survey of the Hornich-Hlawka inequality](https://arxiv.org/abs/2407.03278), arXiv:2407.03278, Problem 1.
2. Seokbin Lee, [Constructions and reductions on the Hornich-Hlawka inequality and its generalizations](https://arxiv.org/abs/2610.23785v2), arXiv:2610.23785v2, Table 1, Theorem 1.1 and Conjecture 4.9.
