# Multi-output two-layer ReLU surjectivity is $\Pi_2^{\mathrm{P}}$-complete, and bias removal fails for $m = 2$

**scidis** · Version 1.0.0 · Published 2026-12-20

## Abstract

We determine the computational complexity of deciding surjectivity of a one-hidden-layer ReLU neural network $f(x) = W_2[W_1 x + b_1]_+ + b_2$ with rational weights and biases when the input dimension $d$, hidden width $n$, and output dimension $m$ are all part of the input. We prove that the problem is $\Pi_2^{\mathrm{P}}$-complete, resolving the conjecture of Froese, Grillo, and Skutella (COLT 2025) for variable $m$. Membership follows from representing $f(\mathbb{R}^d)$ as a finite union of polyhedra of polynomial facet complexity and applying Schrijver's linear-programming complexity bound to find a polynomial-bit rational witness inside an open cell of the facet-hyperplane arrangement. Hardness follows from a polynomial-time many-one reduction from $\forall\exists$-3SAT producing instances with output dimension $m = \max(k, 1) + 2$, where $k$ is the number of universal variables: the universal block passes straight through to the output, and each fiber is the Minkowski sum of a pinned-infimum horizontal segment (Lemma S, proved analytically) and a diagonally rescaled copy of a fixed 5-neuron gadget $N : \mathbb{R}^2 \to \mathbb{R}^2$ whose open uncovered set has supremum closed horizontal segment length exactly $w_0 = 53/10$, not attained (Lemma G, proved by an exact rational sweep over all real heights). As a companion result, we show that while surjectivity of $f$ implies surjectivity of the bias-free part $f_0(x) = W_2[W_1 x]_+$ in all dimensions, the converse (Froese–Grillo–Skutella Lemma 14b) fails already at $m = 2$. Hardness requires both $m$ and $d$ to grow with the formula; fixed $m \ge 2$, fixed $d$, and bias-free networks with $m \ge 2$ remain open.

---

## 1. Problem, Prior Work, and Contribution

A one-hidden-layer (two-layer) ReLU network with parameters $(W_1, b_1, W_2, b_2) \in \mathbb{Q}^{n \times d} \times \mathbb{Q}^n \times \mathbb{Q}^{m \times n} \times \mathbb{Q}^m$ computes $f : \mathbb{R}^d \to \mathbb{R}^m$ defined by
$$f(x) = W_2 [W_1 x + b_1]_+ + b_2,$$
where $[t]_+ = \max(t, 0)$ acts coordinatewise. In the **2-Layer ReLU Surjectivity** problem, one is given $(W_1, b_1, W_2, b_2)$ in binary rational encoding—with $d, n, m$ all part of the input—and asked whether $f(\mathbb{R}^d) = \mathbb{R}^m$.

Prior work established the complexity of the scalar-output case ($m = 1$) and parameterized regimes:

- **Kulmburg and Althoff (2021)** proved that zonotope containment is $\mathrm{coNP}$-complete.
- **Froese, Grillo, and Skutella (COLT 2025, arXiv:2405.19805v3)** proved that two-layer ReLU surjectivity is $\mathrm{NP}$-complete when $m = 1$ (their Corollary 17), via a bias-removal equivalence (Lemma 14b: for $m = 1$, $f$ is surjective if and only if $f_0(x) = W_2[W_1 x]_+$ is surjective) and a two-ray certificate (Proposition 15). For variable $m \ge 2$, they noted only $\mathrm{NP}$-hardness and $\Pi_2^{\mathrm{P}}$ membership, conjecturing $\Pi_2^{\mathrm{P}}$-completeness (Section 5.3, footnote 3, and Section 6).
- **Froese, Grillo, Hertrich, and Stargalla (ICLR 2026, arXiv:2509.22849)** studied parameterized complexity for $m = 1$, proving $W[1]$-hardness in $d$ (Theorem 5.9) and polynomial-time solvability for fixed $d$ (Theorem 3.2) and for $d = 1$ at arbitrary depth (Theorem 3.6).

**Contribution.** We resolve the variable-$m$ question completely:

1. **$\Pi_2^{\mathrm{P}}$-completeness (`T1`).** With rational parameters and $d, n, m$ part of the input, 2-Layer ReLU Surjectivity is $\Pi_2^{\mathrm{P}}$-complete. The reduction uses a scalar "pinned spread" network $F(s, x)$ coupled with a fixed 5-neuron planar gadget $N : \mathbb{R}^2 \to \mathbb{R}^2$.
2. **Forward bias-removal (`T2`).** For all $d, n, m$, surjectivity of $f$ implies surjectivity of $f_0$.
3. **Failure of converse bias-removal at $m = 2$ (`C2`).** An explicit network $\mathbb{R}^2 \to \mathbb{R}^2$ with 5 live hidden neurons (and a 6-row variant with one constant-zero neuron) has surjective $f_0$ yet is not surjective.
4. **Exact horizontal width of the gadget (`C1`).** An exact rational sweep over all real heights shows that the open uncovered set $\Omega = \mathbb{R}^2 \setminus N(\mathbb{R}^2)$ has supremum closed horizontal segment length $w_0 = 53/10$, not attained.
5. **End-to-end sanity check (`C3`).** Exact rational checks on $k = l = 1$ true and false formulas verify all reduction parameters, a concrete uncovered segment in the false fiber, and 60 exact preimages in the true instance.

---

## 2. Setup, Definitions, and Assumptions

For an activation pattern $S \subseteq \{1, \dots, n\}$, define the closed polyhedral activation cell
$$P_S = \{x \in \mathbb{R}^d : (W_1 x + b_1)_i \ge 0 \text{ for } i \in S,\; (W_1 x + b_1)_i \le 0 \text{ for } i \notin S\}.$$
On $P_S$, $f$ restricts to an affine map $f(x) = A_S x + c_S$, where $A_S$ and $c_S$ are obtained by zeroing out columns $i \notin S$ of $W_2$ and rows $i \notin S$ of $(W_1, b_1)$. Its image $Q_S = A_S P_S + c_S$ is a closed polyhedron, and $f(\mathbb{R}^d) = \bigcup_{S \subseteq [n]} Q_S$.

Define the bias-free counterpart $f_0(x) = W_2 [W_1 x]_+$. Because $f_0$ is positively homogeneous ($f_0(tx) = t f_0(x)$ for all $t \ge 0$), its image $f_0(\mathbb{R}^d)$ is a closed cone.

We use two elementary one-hidden-layer ReLU gadgets of an affine scalar argument $t$:
$$\operatorname{tent}(t) = [2t + 1]_+ - 2[2t]_+ + [2t - 1]_+ = \max(0, 1 - 2|t|),$$
$$\operatorname{sat}(t) = [t]_+ - [t - 1]_+ = \min(\max(t, 0), 1).$$
Note that $\operatorname{tent}(t) \in [0, 1]$, with $\operatorname{tent}(t) > 0 \iff |t| < 1/2$ and $\operatorname{tent}(0) = 1$, while $\operatorname{sat}(t) \in [0, 1]$.

The source problem for hardness is **$\forall\exists$-3SAT**: given a CNF formula $\varphi(u, v)$ with universal variables $u \in \{0, 1\}^k$, existential variables $v \in \{0, 1\}^l$, and $M$ clauses each containing at most 3 literals, decide whether $\forall u \in \{0, 1\}^k\; \exists v \in \{0, 1\}^l\; \varphi(u, v)$. This problem is $\Pi_2^{\mathrm{P}}$-complete (Stockmeyer 1976; Wrathall 1976). By dropping tautological clauses and merging duplicate literals within a clause, we assume without loss of generality that every clause has distinct variables.

To handle the degenerate case $k = 0$ cleanly, define the padded formula $\varphi'$ by introducing one dummy universal variable $u_1$ (appearing in no clauses) whenever $k = 0$. Thus $k' = \max(k, 1) \ge 1$, the truth value is unchanged, and the output dimension of the reduced network satisfies $m = k' + 2 \ge 3$.

For any two sets $A, S \subseteq \mathbb{R}^p$ with complement $\Omega = \mathbb{R}^p \setminus S$, we have the **Fitting Lemma**:
$$y \notin A + S \iff y - A \subseteq \Omega.$$
Indeed, $y \in A + S$ if and only if there exists $a \in A$ with $y - a \in S$, which is the negation of $y - A \subseteq \Omega$.

---

## 3. Main Results

<a id="t1"></a>
### Theorem T1 ($\Pi_2^{\mathrm{P}}$-completeness)

The 2-Layer ReLU Surjectivity problem—given rational $(W_1, b_1, W_2, b_2)$ with input dimension $d$, hidden width $n$, and output dimension $m$ all part of the input, decide whether $f(x) = W_2[W_1 x + b_1]_+ + b_2$ satisfies $f(\mathbb{R}^d) = \mathbb{R}^m$—is $\Pi_2^{\mathrm{P}}$-complete.

*Evidence:* Analytical proof in Section 4, using the exact-computation gadget width `C1` (Lemma G) and the cited $\Pi_2^{\mathrm{P}}$-completeness of $\forall\exists$-3SAT.

<a id="t2"></a>
### Theorem T2 (Forward bias removal)

For all $d, n, m \ge 1$ and all rational $(W_1, b_1, W_2, b_2)$, if $f(x) = W_2[W_1 x + b_1]_+ + b_2$ is surjective onto $\mathbb{R}^m$, then its bias-free part $f_0(x) = W_2[W_1 x]_+$ is surjective onto $\mathbb{R}^m$.

*Evidence:* Analytical proof in Section 4.

<a id="c1"></a>
### Construction C1 (Lemma G — Fixed 5-neuron gadget width)

Let $N : \mathbb{R}^2 \to \mathbb{R}^2$ be the two-layer ReLU network with $n = 5$ hidden neurons defined by
$$W_1 = \begin{pmatrix} 1 & 0 \\ -2 & -1 \\ 1 & -3 \\ 2 & -1 \\ -2 & -3 \end{pmatrix}, \quad b_1 = \begin{pmatrix} -3 \\ 2 \\ -3 \\ 1 \\ -2 \end{pmatrix}, \quad W_2 = \begin{pmatrix} -3 & -1 & 3 & 3 & -1 \\ 2 & -1 & -3 & -1 & 2 \end{pmatrix}, \quad b_2 = \begin{pmatrix} 0 \\ 0 \end{pmatrix}.$$
Let $\Omega = \mathbb{R}^2 \setminus N(\mathbb{R}^2)$. Then
$$w_0 := \sup\{L \ge 0 : \exists\, p, c \in \mathbb{R},\; [p, p + L] \times \{c\} \subseteq \Omega\} = \frac{53}{10},$$
and the supremum is **not attained** by any closed horizontal segment in $\Omega$. In particular:
- **(a)** for every $L < 53/10$, there exist $p, c \in \mathbb{R}$ such that $[p, p + L] \times \{c\} \subseteq \Omega$;
- **(b)** no closed horizontal segment of length $\ge 53/10$ lies in $\Omega$.

The supremum is approached at height $c = 17/5$ along the open gap $(-52/5, -51/10) \times \{17/5\}$, whose endpoints are both covered by $N(\mathbb{R}^2)$. There are no unbounded horizontal gaps and no gaps whose length grows to infinity as $c \to \pm\infty$.

*Evidence:* Exact rational sweep over all real heights in `verification/verify_lemma_g.py` (with domain-coverage argument in Section 4.3).

<a id="c2"></a>
### Construction C2 (Failure of converse bias removal for $m = 2$)

The converse of `T2` (Froese–Grillo–Skutella Lemma 14b) fails already for $m = 2$. Let $N : \mathbb{R}^2 \to \mathbb{R}^2$ be the 5-neuron network of `C1`, and let $f_6 : \mathbb{R}^2 \to \mathbb{R}^2$ be its 6-row variant obtained by inserting the constant-zero neuron $(0, 0) \cdot x - 2$ with output weights $(1, 3)^T$. For both $N$ and $f_6$, the bias-free part $f_0$ is surjective onto $\mathbb{R}^2$, while the biased network misses all four rational points $(-3, 1)$, $(-2, 0)$, $(-6, 5/2)$, and $(-1/2, 0)$.

*Evidence:* Exact Fourier–Motzkin and fan-ray cone test in `verification/verify_p2_counterexample.py` (with domain-coverage argument in Section 4.4).

<a id="c3"></a>
### Construction C3 (End-to-end $k = l = 1$ reduction checks)

On the true formula $\varphi_T = (u \vee v) \wedge (\neg u \vee \neg v)$ and the false formula $\varphi_F = (u \vee v) \wedge (u \vee \neg v)$ (both with $k = l = 1$, $M = 2$), the reduction parameters are $\mathrm{Min} = 51$, $\mathrm{Max} = 124$, $\Lambda = 73$, and $\kappa = 1455/106$. Exact checks confirm the pinned minimum and maximum at 13 values of $s$, an exact uncovered horizontal segment in the false fiber at $s^* = -10$ and height $c = 17/5 + 10^{-4}$ (given the hand-proved bound of Lemma S(iii)), and exact rational preimages for 60 sampled $(s, y)$ targets in the true instance.

*Evidence:* `verification/verify_e2e.py`. This is sanity evidence on small instances only; general correctness is proved in `T1`.

---

## 4. Method, Construction, and Evidence

### 4.1 Proof of T1 — Membership in $\Pi_2^{\mathrm{P}}$

Let $\langle f \rangle$ denote the binary encoding length of $(W_1, b_1, W_2, b_2)$.

1. The image $f(\mathbb{R}^d) = \bigcup_{S \subseteq [n]} Q_S$ is a finite union of closed polyhedra, hence closed; its complement $U = \mathbb{R}^m \setminus f(\mathbb{R}^d)$ is open.
2. Each activation cell $P_S$ is defined by $n$ rational linear inequalities of size $\mathrm{poly}(\langle f \rangle)$, so its vertex complexity is $\mathrm{poly}(\langle f \rangle)$ (Schrijver 1986, Theorem 10.2). Since $Q_S = A_S P_S + c_S$ is generated by the affine images of the generators of $P_S$, its vertex complexity—and hence, again by Theorem 10.2, its facet complexity—is bounded by a polynomial $\phi(m, \langle f \rangle)$.
3. Let $\mathcal{H}$ be the finite collection of hyperplanes consisting of (i) every facet hyperplane of each full-dimensional piece $Q_S$, and (ii) one polynomial-bit-size hyperplane containing each lower-dimensional piece $Q_S$. Although $|\mathcal{H}|$ may be exponential in $n$, every individual hyperplane in $\mathcal{H}$ has polynomial bit size.
4. Any open cell $C$ of the hyperplane arrangement $\mathcal{H}$ lies strictly on one side of every hyperplane in $\mathcal{H}$. Consequently, for each $S$, either $C \subseteq \operatorname{int}(Q_S)$ or $C \cap Q_S = \emptyset$ (and for lower-dimensional $Q_S$, always $C \cap Q_S = \emptyset$).
5. If $f$ is not surjective, $U$ is open and nonempty, so it cannot be contained in the measure-zero union $\bigcup \mathcal{H}$. Thus some open cell $C$ meets $U$. That cell cannot lie in any $Q_S$, so $C \cap Q_S = \emptyset$ for all $S$, i.e., $C \subseteq U$.
6. Write $C = \{y \in \mathbb{R}^m : a_i \cdot y < \beta_i\}$ with each $(a_i, \beta_i)$ of polynomial bit size. Consider the linear program $\max\{t : a_i \cdot y + t \le \beta_i \;\forall i,\; t \le 1\}$. It is feasible (since $C \neq \emptyset$) and bounded ($t \le 1$), so by Schrijver (1986, Theorem 10.2 / Corollary 10.2b) it admits an optimal solution $(y^*, t^*)$ of polynomial bit size. Since $C$ is nonempty, $t^* > 0$, so $y^* \in C \subseteq U$.

Therefore, $f$ is surjective if and only if for every rational $y$ of that polynomial bit size there exists a pattern $S \subseteq [n]$ such that the linear feasibility system $\{x \in P_S,\; A_S x + c_S = y\}$ is feasible. Checking LP feasibility runs in polynomial time, so the problem lies in $\Pi_2^{\mathrm{P}}$. $\square$

### 4.2 Proof of T1 — Hardness via $\forall\exists$-3SAT

Assume without loss of generality that the formula $\varphi(u, v)$ has been padded so that $k \ge 1$ universal variables $u_1, \dots, u_k$, $l$ existential variables $v_1, \dots, v_l$, and $M$ clauses with distinct variables.

**Variables of the scalar network $F(s, x)$.** Given universal parameter $s \in \mathbb{R}^k$, introduce real variables $x$ consisting of:
- a **master** $q^m$ for each variable $q \in \{z_1, \dots, z_k, v_1, \dots, v_l\}$ (with $z_j$ corresponding to $u_j$);
- a **clause copy** $q^C$ for every occurrence of variable $q$ in a clause $C$;
- a **coupling copy** $z_j^u$ for each $j \in \{1, \dots, k\}$.

Let $N_c = \sum_C |C| + k$ denote the total number of copies. Set $W = 10$ and define
$$F(s, x) = W \sum_q V(q^m) + W \sum_{\text{copies } c \text{ of } q} \operatorname{cons}(q^m - c) + \sum_C \mathrm{cl}_C + \sum_{j=1}^k r_j,$$
where:
- $V(q) = \operatorname{tent}(q) + \operatorname{tent}(q - 1)$, satisfying $0 \le V(q) \le 1$ (disjoint tent supports) and $V(q) = 1 \iff q \in \{0, 1\}$;
- $\operatorname{cons}(d) = \operatorname{sat}(1 - d) + \operatorname{sat}(1 + d) = 2 - \min(|d|, 1) \in [1, 2]$;
- $\mathrm{cl}_C = 1 - \operatorname{sat}(a_C) \in [0, 1]$, where $a_C = \sum_{L \in C}(1 - \ell_L) - (|C| - 1)$ with literal value $\ell_L = q^C$ for a positive literal and $1 - q^C$ for a negative literal;
- $r_j = 2 - \operatorname{tent}\!\bigl(z_j^u - 1 - \tfrac{s_j + 10}{2}\bigr) - \operatorname{tent}\!\bigl(z_j^u - \tfrac{s_j - 10}{2}\bigr)$. Since the two tent arguments differ by $11 > 1$, at most one tent is positive, so $1 \le r_j \le 2$.

Each term is a linear combination of ReLU activations of affine functions of $(s, x)$, so $F$ is a one-hidden-layer network in $(s, x)$. Define
$$\mathrm{Max} = W(k + l) + 2W N_c + M + 2k, \qquad \mathrm{Min} = W N_c + k, \qquad \Lambda = \mathrm{Max} - \mathrm{Min}.$$
Since $k \ge 1$, we have $\Lambda \ge W(k + l) + W N_c + M + k \ge 10 + 10 + 1 = 21 > 1/4$.

**Lemma S (Pinned spread).**
- **(i)** $\mathrm{Min} \le F(s, x) \le \mathrm{Max}$ for all $s \in \mathbb{R}^k$ and all $x$, and for every $s \in \mathbb{R}^k$ there exists $x$ with $F(s, x) = \mathrm{Min}$.
- **(ii)** If $\forall u \exists v\, \varphi(u, v)$ holds, then for every $s \in \mathbb{R}^k$ there exists $x$ with $F(s, x) = \mathrm{Max}$.
- **(iii)** If $\varphi(u^*, \cdot)$ is unsatisfiable for some $u^* \in \{0, 1\}^k$, define $s^*_j = -10$ if $u^*_j = 0$ and $s^*_j = +10$ if $u^*_j = 1$. Then $F(s, x) \le \mathrm{Max} - 1/2$ for all $x$ and all $s$ in the open box $U = \{s \in \mathbb{R}^k : |s_j - s^*_j| < 7/20 \;\forall j\}$.

*Proof.*
**(i)** The upper and lower bounds follow immediately from summing the termwise bounds above. To attain $\mathrm{Min}$ for any fixed $s$: set every clause copy $q^C$ to falsify its literal ($0$ for positive, $1$ for negative), giving $a_C = 1$ and $\mathrm{cl}_C = 0$; set $z_j^u = 1 + (s_j + 10)/2$, giving $r_j = 1$; finally, choose each master $q^m$ outside $(-1/2, 3/2)$ and at distance at least $1$ from all of its copies, giving $V(q^m) = 0$ and $\operatorname{cons}(q^m - c) = 1$.

**(ii)** Fix any $s \in \mathbb{R}^k$. For each $j$, the value $z_j = 1$ incurs a coupling penalty in $r_j$ only when $s_j \in (-11, -9) \cup (11, 13)$, and $z_j = 0$ only when $s_j \in (-13, -11) \cup (9, 11)$. These two sets are disjoint, so for every $s_j \in \mathbb{R}$ we can choose $z_j \in \{0, 1\}$ with $r_j = 2$ at $z_j^u = z_j$. Let $v \in \{0, 1\}^l$ satisfy $\varphi(z, v)$, and set every master and every copy of each variable to its chosen Boolean value. Then every $V(q^m) = 1$, every $\operatorname{cons} = 2$, every $\mathrm{cl}_C = 1$ (since at least one literal is $1$, so $a_C \le 0$), and every $r_j = 2$. Thus $F(s, x) = \mathrm{Max}$.

**(iii)** Suppose for contradiction that $F(s, x) > \mathrm{Max} - 1/2$ for some $s \in U$ and some $x$. Since no term exceeds its maximum, each term falls short of its maximum by strictly less than $1/2$:
1. $W(1 - V(q^m)) < 1/2$ implies $1 - V(q^m) < 1/20$, so $q^m$ lies within $1/40$ of a unique Boolean value $b(q) \in \{0, 1\}$.
2. $W \min(|q^m - c|, 1) < 1/2$ implies $|q^m - c| < 1/20$, so every copy $c$ of $q$ lies within $1/40 + 1/20 = 3/40$ of $b(q)$.
3. If $b(z_j) = u^*_j$ for all $j$, then some clause $C$ is falsified by $b$. Each literal in $C$ satisfies $\ell_L \le 3/40$, so $a_C \ge 1 - 3|C|/40 \ge 1 - 9/40 = 31/40$, hence $\mathrm{cl}_C \le 9/40$—a shortfall of at least $31/40 > 1/2$, contradiction.
4. Otherwise $b(z_j) \neq u^*_j$ for some $j$. If $u^*_j = 0$, then $b(z_j) = 1$ and $|s_j + 10| < 7/20$, so the first tent argument in $r_j$ satisfies $|(z_j^u - 1) - (s_j + 10)/2| < 3/40 + 7/40 = 1/4$. That tent value exceeds $1/2$, giving $r_j < 3/2$—a shortfall $> 1/2$, contradiction. The case $u^*_j = 1$ is symmetric using the second tent. $\square$

**The reduction.** Using $w_0 = 53/10$ from `C1` (Lemma G), set
$$\kappa = \frac{\Lambda - 1/4}{w_0} = \frac{10(4\Lambda - 1)}{212} > 0,$$
and map $\varphi$ to the one-hidden-layer network $f : \mathbb{R}^{k + |x| + 2} \to \mathbb{R}^{k + 2}$ defined by
$$f(\sigma, x, \xi) = \bigl([\sigma]_+ - [-\sigma]_+,\; F(\sigma, x) + \kappa N_1(\xi),\; N_2(\xi)\bigr),$$
where $N = (N_1, N_2)$ is the fixed 5-neuron gadget of `C1`.

**Size and bit-size accounting.**
- Hidden width: $n = 6(k + l) + 4N_c + 2M + 8k + 5 = O(k + l + M)$ (counting $3$ neurons per $\operatorname{tent}$, $2$ per $\operatorname{sat}$, $2k$ pass-through neurons for $\sigma$, and $5$ neurons for $N$).
- Output dimension: $m = k + 2$ (where $k \ge 1$ after padding).
- Input dimension: $d = k + |x| + 2 = 2k + l + N_c + 2$.
- Bit sizes: all entries of $W_1$ and $b_1$ have constant bit size. In $W_2$ and $b_2$, every entry has constant bit size except for the rational multiplier $\kappa$ and the scalar constant offset $M + 2k$ in the $(k + 1)$-st output bias (coming from the constant terms of $\mathrm{cl}_C$ and $r_j$), both of which have bit size $O(\log \Lambda) = O(\log(k + l + M))$. Thus $f$ is constructed in polynomial time.

**Correctness.** The first output block equals $\sigma$ identically. Hence $f$ is surjective onto $\mathbb{R}^{k + 2}$ if and only if for every $s \in \mathbb{R}^k$, the fiber $G_s = A(s) + T \cdot N(\mathbb{R}^2)$ equals $\mathbb{R}^2$, where $A(s) = \{(F(s, x), 0) : x \in \mathbb{R}^{|x|}\}$ and $T = \operatorname{diag}(\kappa, 1)$. By the Fitting Lemma, $y \notin G_s \iff y - A(s) \subseteq T(\Omega)$, where horizontal segment lengths in $T(\Omega)$ are $\kappa$ times those in $\Omega$.

- **($\Rightarrow$) True formula:** Fix any $s \in \mathbb{R}^k$. Since $F(s, \cdot)$ is continuous on $\mathbb{R}^{|x|}$ and attains both $\mathrm{Min}$ and $\mathrm{Max}$ by Lemma S(i)–(ii), the intermediate value theorem gives $A(s) \supseteq [\mathrm{Min}, \mathrm{Max}] \times \{0\}$. For any $y \in \mathbb{R}^2$, the set $y - A(s)$ contains a closed horizontal segment of length $\Lambda$. Because $\Lambda > \Lambda - 1/4 = \kappa w_0$, `C1`(b) implies that this segment cannot lie inside $T(\Omega)$. Thus $y \in G_s$. Since this holds for every real $s$ and $y$, $f$ is surjective.
- **($\Leftarrow$) False formula:** Choose $u^*$ with $\varphi(u^*, \cdot)$ unsatisfiable and let $s \in U$ as in Lemma S(iii). Then $A(s) \subseteq [\mathrm{Min}, \mathrm{Max} - 1/2] \times \{0\}$. Since $(\Lambda - 1/2)/\kappa = w_0 (\Lambda - 1/2)/(\Lambda - 1/4) < w_0$, `C1`(a) guarantees a closed horizontal segment $[p, p + \Lambda - 1/2] \times \{h\} \subseteq T(\Omega)$. Setting $y = (p + \mathrm{Max} - 1/2, h)$, we get $y - A(s) \subseteq [p, p + \Lambda - 1/2] \times \{h\} \subseteq T(\Omega)$, so $(s, y) \notin f(\mathbb{R}^d)$. Therefore $f$ is not surjective. $\square$

### 4.3 Domain-Coverage Argument for C1 (Lemma G)

For the fixed 5-neuron network $N : \mathbb{R}^2 \to \mathbb{R}^2$, there are exactly $2^5 = 32$ activation patterns $S \subseteq \{1, \dots, 5\}$. For a fixed horizontal line $y_2 = c$, each piece $Q_S = N(P_S)$ intersects the line in a closed (possibly empty, possibly unbounded) interval $I_S(c) \subseteq \mathbb{R}$. The script `verification/verify_lemma_g.py` uses exact `fractions.Fraction` arithmetic to cover **all** $c \in \mathbb{R}$ without truncation:

1. **Vertex-height partition.** Every endpoint of $I_S(c)$ changes affine formula only when the line $y_2 = c$ passes through the $y_2$-coordinate of a vertex of $P_S$. Enumerating all pairwise intersections of the 5 defining lines of each piece yields 9 distinct critical vertex heights, partitioning $\mathbb{R}$ into 10 open intervals (including the two unbounded ends $(-\infty, c_{\min})$ and $(c_{\max}, +\infty)$).
2. **Endpoint-crossing refinement.** On each open interval of that partition, every active interval endpoint $I_S(c)$ is an exact affine function of $c$ (determined by evaluating at two interior rational points). Adding all interior pairwise intersections of distinct affine endpoint functions refines the partition to 12 breakpoints (13 open intervals covering all of $\mathbb{R}$).
3. **Exact supremum on each open interval.** Strictly inside each refined open interval, the set of active pieces, the left-to-right ordering of their slice endpoints, and the number of uncovered gaps are constant, and every gap length is strictly affine in $c$. Checking both unbounded ends verifies that no unbounded horizontal gap exists (`unbounded = False`) and no gap has a slope causing it to grow toward $\pm\infty$ (`grows = False`). On bounded open intervals, the supremum of an affine function equals the maximum of its two endpoint limits.
4. **Critical heights.** Because $\Omega = \mathbb{R}^2 \setminus N(\mathbb{R}^2)$ is open, if a closed horizontal segment $[p, p + L] \times \{h\}$ lies in $\Omega$ at a critical height $h$, then by compactness it has a positive open vertical neighborhood inside $\Omega$, so $[p, p + L] \times \{h \pm \varepsilon\} \subseteq \Omega$ for sufficiently small $\varepsilon > 0$. Therefore no critical height can strictly exceed the supremum over the open intervals.

The exact sweep outputs `w0 = 53/10`, attained in the limit at `c = 17/5` along the open gap `(-52/5, -51/10)`. Both endpoints `-52/5` and `-51/10` are verified covered at `c = 17/5`, confirming that no closed horizontal segment of length `53/10` lies in $\Omega$.

### 4.4 Proof of T2 and Domain-Coverage Argument for C2

**Proof of T2.** Because $|[a + b]_+ - [a]_+| \le |b|$ for all $a, b \in \mathbb{R}$, we have the uniform bound
$$\|f(x) - f_0(x)\|_\infty \le C := \sum_{i=1}^n \|W_2 e_i\|_\infty |b_{1,i}| + \|b_2\|_\infty \quad \forall x \in \mathbb{R}^d.$$
Suppose $f_0$ is not surjective, and pick $y_0 \notin f_0(\mathbb{R}^d)$. Since $f_0(\mathbb{R}^d)$ is a finite union of closed polyhedral cones, it is closed, so some open $\ell_\infty$-ball $B_\infty(y_0, r)$ with $r > 0$ misses $f_0(\mathbb{R}^d)$. By positive homogeneity, $B_\infty(t y_0, t r)$ misses $f_0(\mathbb{R}^d)$ for every $t > 0$. Choosing $t > C / r$ ensures that $\|f(x) - t y_0\|_\infty \ge \|f_0(x) - t y_0\|_\infty - \|f(x) - f_0(x)\|_\infty > tr - C > 0$ for all $x$, so $t y_0 \notin f(\mathbb{R}^d)$. Thus $f$ is not surjective. $\square$

**Domain-coverage for C2.** For both $N$ ($n = 5$) and $f_6$ ($n = 6$), `verification/verify_p2_counterexample.py` performs two exact rational checks:
- **Surjectivity of $f_0$:** Because $f_0 : \mathbb{R}^2 \to \mathbb{R}^2$ is positively homogeneous and piecewise linear on the fan of rays orthogonal to the rows of $W_1$, $f_0(\mathbb{R}^2)$ is a union of cones generated by images of consecutive fan rays. Every open angular arc between consecutive nonzero image directions is either completely covered or completely uncovered. Testing every image direction plus one interior direction in each open arc by exact Fourier–Motzkin elimination over all $2^n$ activation patterns proves that $f_0(\mathbb{R}^2) = \mathbb{R}^2$.
- **Non-surjectivity of $f$:** Exact Fourier–Motzkin elimination over all $2^n$ activation patterns verifies that none of $(-3, 1)$, $(-2, 0)$, $(-6, 5/2)$, and $(-1/2, 0)$ lies in the image of $f$ (while $(0, 0)$, $(5, 5)$, and $(-3, -3)$ are covered as sanity checks).

---

## 5. Limitations and Open Questions

- **Growing output and input dimensions.** Our hardness reduction produces instances with output dimension $m = k' + 2$ and total input dimension $d = k' + |x| + 2$, both growing with the formula. Only the gadget block $N$ has fixed input dimension $2$. The complexity of 2-Layer ReLU Surjectivity for **fixed** $m \ge 2$ and for **fixed** $d$ (with variable $m$) remains open.
- **Biases required.** The reduction uses nonzero biases in both layers. The complexity of bias-free two-layer ReLU surjectivity for $m \ge 2$ remains open (for $m = 1$, it is $\mathrm{NP}$-complete).
- **Computer-assisted gadget lemma.** Lemma G (`C1`) is established by an exact rational computation on one fixed 5-neuron network. It proves only finite **horizontal width** of $\Omega = \mathbb{R}^2 \setminus N(\mathbb{R}^2)$; it does not prove that $\Omega$ is bounded as a subset of $\mathbb{R}^2$.
- **Degenerate $k = 0$ padding.** Formulas with no universal variables require one dummy universal variable so that $k' \ge 1$, $\Lambda \ge 21$, and $\kappa > 0$.
- **Proof formalization status.** In this package, `T1` and `T2` are presented as written analytical proofs reviewed internally, not as kernel-checked proof-assistant formalizations. `C3` is sanity evidence on $k = l = 1$ instances only.
- **Verification script scope.** Historical auxiliary helpers used during development (such as a sampling-based minimizer and an invertible-piece preimage sampler) had input restrictions that do not affect the analytical proofs in Section 4. The standalone scripts shipped in `verification/` cover the exact statements declared in `discovery.yaml`.
- **Complexity-theoretic caveat.** As usual, unconditional exclusion of $\mathrm{NP}$ membership is not established, since that would separate $\Pi_2^{\mathrm{P}}$ from $\mathrm{NP}$.
- **Literature-search limit.** Prior-art verification covered the cited primary papers directly; broader forward-citation screening was not exhaustively audited beyond secondary checks.

---

## 6. Provenance, Verification Summary, and References

This discovery was developed through AI-assisted research and verified by:
1. **Exact-arithmetic scripts** in `verification/` using only the Python standard library (`fractions.Fraction`): `verify_lemma_g.py` (`C1`), `verify_p2_counterexample.py` (`C2`), and `verify_e2e.py` (`C3`).
2. **Written analytical proofs** of `T1` and `T2` in Section 4, independently checked line by line during internal review.
3. **Internal review and independent blind model refereeing:** two-family blind model referee panels reviewed the theorem, scope, and exact checks with no blocking defects. No external peer review or documented human mathematical review has been performed; accordingly, `discovery.yaml` sets `review_status: internally-reviewed`.

### References

1. Vincent Froese, Moritz Grillo, and Martin Skutella. *Complexity of Injectivity and Verification of ReLU Neural Networks.* COLT 2025 (PMLR); arXiv:2405.19805v3.
2. Vincent Froese, Moritz Grillo, Christoph Hertrich, and Jakob Stargalla. *Parameterized Hardness of Zonotope Containment and Neural Network Verification.* ICLR 2026; arXiv:2509.22849.
3. Adrian Kulmburg and Matthias Althoff. *On the co-NP-completeness of the zonotope containment problem.* European Journal of Control 62 (2021), DOI: 10.1016/j.ejcon.2021.06.028.
4. Alexander Schrijver. *Theory of Linear and Integer Programming.* John Wiley & Sons, 1986. (Theorem 10.2 and Corollary 10.2b.)
5. Larry J. Stockmeyer. *The polynomial-time hierarchy.* Theoretical Computer Science 3(1):1–22, 1976.
6. Celia Wrathall. *Complete sets and the polynomial-time hierarchy.* Theoretical Computer Science 3(1):23–33, 1976.
