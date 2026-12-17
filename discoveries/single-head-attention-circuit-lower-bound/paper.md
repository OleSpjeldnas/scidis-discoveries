# Exact Single-Head Rectangular Softmax Attention Matches the Matrix-Multiplication Circuit Exponent

**Slug:** `single-head-attention-circuit-lower-bound` · **Category:** Research Result · **Published:** `2026-12-17` · **Version:** `1.0.0`

## Abstract

We prove that for every fixed $a \in (0, 1)$ and $\varepsilon > 0$, letting $m = \lceil N^a \rceil$, every nonuniform real straight-line circuit over $\{+, -, \times, /, \exp, \ln\}$ with arbitrary real constants that is defined on all real inputs $(X, Q, K, V) \in \mathbb{R}^{N \times m} \times (\mathbb{R}^{m \times m})^3$ and computes exact single-head softmax attention $X + \operatorname{softmax}_{\mathrm{row}}((XQ)(XK)^\top)(XV)$ uses at least $N^{\omega_{\mathbb{R}}(1, a, 1) - \varepsilon}$ gates for all sufficiently large $N$. This matches the $N^{\omega_{\mathbb{R}}(1, a, 1) + o(1)}$ fast rectangular matrix-multiplication upper bound and closes the single-head rectangular exponent gap posed by Saha, Xu, Ye, and Yu (STOC 2026, arXiv:2603.11332, Section 6), whose Baur–Strassen lower bound gave only $N^{\omega_{\mathbb{R}}(1, a, a) - o(1)}$. Our proof bypasses the output-dimension bottleneck by embedding an $\lfloor N/2 \rfloor \times \lfloor (m-1)/2 \rfloor \times \lfloor N/2 \rfloor$ matrix product with probe columns, isolating all $\lfloor N/2 \rfloor^2$ score exponentials via mixed partial derivatives and a reference-mass identity, applying a formalized Liouville/Rosenlicht-type logarithmic-derivative structure theorem over algebraically closed differential towers, and extracting a shared basis of at most $2s$ rank-1 bilinear forms from the $(1,1)$-bihomogeneous Taylor parts of the gate outputs. The main theorem, the finite-size bilinear rank reduction $R_{\mathbb{R}}(\langle \lfloor N/2 \rfloor, \lfloor (m-1)/2 \rfloor, \lfloor N/2 \rfloor \rangle) \le 2s$ for all $N \ge 4, m \ge 5$ (yielding $N^{\omega_{\mathbb{R}}(1,a,1)} \le R_{\mathbb{R}}(\langle N, m, N \rangle) \le 54s$), and the log-derivative structure theorem are machine-checked in Lean 4 with zero `sorry` and standard axioms only. The result is a reduction to $\omega_{\mathbb{R}}(1, a, 1)$ rather than an explicit superquadratic bound, treats $Q, K, V$ as circuit inputs, and leaves the multi-head direct-sum scaling open.

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

A single softmax attention head with residual connection on sequence length $N$ and embedding width $m$ maps $(X, Q, K, V) \in \mathbb{R}^{N \times m} \times (\mathbb{R}^{m \times m})^3$ to
$$F(X, Q, K, V) = X + \operatorname{softmax}_{\mathrm{row}}\!\left((XQ)(XK)^\top\right)(XV) \in \mathbb{R}^{N \times m},$$
where $\operatorname{softmax}_{\mathrm{row}}(M)_{i,j} = \exp(M_{i,j}) / \sum_{r=0}^{N-1} \exp(M_{i,r})$. We study the size $s$ (total gate count, counting every arithmetic and transcendental operation once) of nonuniform real straight-line circuits over the basis $\{+, -, \times, /, \exp, \ln\}$ with arbitrary real constants that are defined on all real inputs and compute $F$ identically, in the sublinear polynomial-width regime $m = \lceil N^a \rceil$ for fixed $a \in (0, 1)$.

Using fast rectangular matrix multiplication, $XQ$, $XK$, $(XQ)(XK)^\top$, $XV$, and the final multiplication with the softmax weight matrix can each be evaluated in $N^{\omega_{\mathbb{R}}(1, a, 1) + o(1)}$ arithmetic operations plus $O(N^2)$ scalar $\exp$, addition, and division operations for row-wise softmax, where $\omega_{\mathbb{R}}(1, a, 1) \ge 2$ is the real rectangular matrix-multiplication exponent for $N \times \lceil N^a \rceil$ by $\lceil N^a \rceil \times N$ products. The open question is whether any everywhere-defined $\{+, -, \times, /, \exp, \ln\}$ circuit can beat $N^{\omega_{\mathbb{R}}(1, a, 1) - o(1)}$ gates—in particular, whether exact attention forces computing all $\Theta(N^2)$ score interactions even though the input and output matrices have only $O(N^{1+a})$ entries.

### 1.2 Closest prior work

1. **Saha, Xu, Ye, and Yu (STOC 2026, arXiv:2603.11332).** Saha et al. established the first nontrivial algebraic circuit lower bounds for multi-layer, multi-head transformers over extended arithmetic circuits. For square embedding dimension $m = N$, they obtained an $L H N^{\omega - o(1)}$ lower bound using Baur–Strassen Jacobian extraction together with division/transcendental elimination on quadratic forms. In Section 6, for sublinear polynomial widths $m = N^a$ with $a \in (0, 1)$, their lower-bound approach yielded only $L H N^{\omega(1, a, a) - o(1)}$ against the $L H N^{\omega(1, a, 1) + o(1)}$ upper bound, and they explicitly remarked: *"We remark that even for a single attention head, there is no known reduction from $N \times m \times N$ rectangular matrix multiplication to attention computation with embedding dimension $m$."*
2. **Why output-dimension Baur–Strassen stalls (our diagnosis).** Notice that at $m = \lceil N^a \rceil$ with $a \in (0, 1)$, the total number of entries across all inputs $(X, Q, K, V)$ and outputs $F$ is $O(N^{1+a} + N^{2a}) = o(N^2)$. In our analysis (not a claim of Saha et al.), any reduction that relies on differentiating an $O(N^{1+a})$-dimensional output (or applying Baur–Strassen to compute a scalar output gradient of size $O(N^{1+a})$) cannot directly recover all $N^2$ independent product entries of an $N \times m$ by $m \times N$ matrix product when $a$ exceeds the dual matrix-multiplication exponent $\alpha$ (where $\omega_{\mathbb{R}}(1, a, 1) > 2$ if $\omega > 2$).
3. **Where prior methods stop and what is new here.** Division elimination on quadratic forms and the $(1,1)$-bihomogeneous Taylor rank bound are classical (going back to Strassen-style algebraic circuit reductions), and recursive tensor powering to relate bilinear rank to the matrix-multiplication exponent is standard. The new ingredient introduced here is the differential-algebraic extraction over $\exp$/$\ln$ towers (combined with mixed-probe specialization and the positive reference-mass identity), which forces the intermediate score matrix $AB^\top$ inside the real linear span of the circuit's gate values and operands without extracting $N^2$ distinct circuit outputs.

### 1.3 Summary of contributions

We resolve the single-head rectangular exponent gap of Saha et al. (2026, Section 6) for every $a \in (0, 1)$:

- **Asymptotic circuit lower bound (`T1`, Lean-formalized):** For all $a \in (0, 1)$ and $\varepsilon > 0$, there exists $N_0(a, \varepsilon)$ such that every everywhere-defined $\{+, -, \times, /, \exp, \ln\}$ circuit computing exact single-head attention at width $m = \lceil N^a \rceil$ has size at least $N^{\omega_{\mathbb{R}}(1, a, 1) - \varepsilon}$ for all $N \ge N_0$.
- **Finite-size bilinear rank reduction (`T2`, Lean-formalized):** For all integers $N \ge 4$ and $m \ge 5$, any such circuit of size $s$ satisfies $R_{\mathbb{R}}(\langle \lfloor N/2 \rfloor, \lfloor (m-1)/2 \rfloor, \lfloor N/2 \rfloor \rangle) \le 2s$. Combined with a $3 \times 3 \times 3$ block split and recursive tensor powering (proved in Lean inside `T1`), this gives the explicit finite-size inequality $N^{\omega_{\mathbb{R}}(1, a, 1)} \le R_{\mathbb{R}}(\langle N, m, N \rangle) \le 54s$ for all $N \ge \max(4, \lceil 5^{1/a} \rceil)$.
- **Elementary log-derivative structure theorem (`T3`, Lean-formalized):** Over an algebraically closed differential field tower generated by $\exp$ and $\ln$ gates inside the algebraic closure of real-analytic meromorphic functions, any function whose coordinate partial derivatives match a $\mathbb{C}$-linear combination of logarithmic derivatives lies in $\mathbb{C}$ plus the $\mathbb{C}$-span of the $\exp$-gate inputs and $\ln$-gate outputs.

## 2. Setup, Definitions, and Assumptions

All formal definitions reside in `SingleHeadAttentionLB/Defs.lean`:

- **Arithmetic circuits and $\omega_{\mathbb{R}}(1, a, 1)$:** An `Operand nIn k` is an input variable `inp i` ($i < n_{\mathrm{in}}$), an arbitrary real constant `const c` ($c \in \mathbb{R}$), or an earlier gate wire `wire j` ($j < k$). An `ArithCircuit nOut nIn` is a straight-line sequence of `size` gates over $\{+, -, \times\}$ (`ArithGate`), counting every gate once, with output wires specified by `outputs : Fin nOut → Operand nIn size`. It computes $N \times m$ by $m \times N$ matrix multiplication (`MatMulComputes N m C`) if for all $A \in \mathbb{R}^{N \times m}$ and $B \in \mathbb{R}^{m \times N}$, evaluating `C` on the flattened pair `packMatMul A B` produces $(AB)_{i,j}$ at every output index. Writing `mOf a N` for $\lceil N^a \rceil$, the rectangular exponent `omegaR a` ($\omega_{\mathbb{R}}(1, a, 1)$) is defined as
  $$\omega_{\mathbb{R}}(1, a, 1) := \inf\Bigl\{\beta \in \mathbb{R} \;\Big|\; \exists c > 0,\ \forall N \ge 1,\ \exists C,\ \mathrm{MatMulComputes}(N, \lceil N^a \rceil, C) \wedge \mathrm{size}(C) \le c N^\beta\Bigr\}.$$
  Using $\forall N \ge 1$ is equivalent to the asymptotic condition for large $N$, since finitely many small $N$ can be absorbed into $c$ using schoolbook matrix-multiplication circuits.
- **Extended straight-line circuits and total domain condition:** An `ExpLogCircuit nOut nIn` has `size` gates over $\{+, -, \times, /, \exp, \ln\}$ (`ExpLogGate`) with arbitrary real constants, evaluated via `Real.exp` and `Real.log`. A circuit satisfies `C.DefinedEverywhere` if for every real input $x \in \mathbb{R}^{n_{\mathrm{in}}}$ and every gate $k < \mathrm{size}(C)$ (even gates unused by outputs), division denominators are nonzero and logarithm arguments are strictly positive. This rules out artifacts from Lean's totalized $x / 0 = 0$ semantics.
- **Single-head attention:** For $(X, Q, K, V) \in \mathbb{R}^{N \times m} \times (\mathbb{R}^{m \times m})^3$, `singleHeadAttention X Q K V` is $X + \operatorname{softmax}_{\mathrm{row}}((XQ)(XK)^\top)(XV)$. A circuit `C` satisfies `AttentionComputes N m C` if `C.eval (packAttention X Q K V)` equals `singleHeadAttention X Q K V` entrywise for all real $(X, Q, K, V)$.
- **Real bilinear rank:** `HasBilinearRank N m r` holds if there exist $\alpha_l \in \mathbb{R}^{N \times m}$, $\beta_l \in \mathbb{R}^{m \times N}$, and $\gamma_{i,j,l} \in \mathbb{R}$ ($l < r$) such that for all $A \in \mathbb{R}^{N \times m}$ and $B \in \mathbb{R}^{m \times N}$,
  $$(AB)_{i,j} = \sum_{l=0}^{r-1} \gamma_{i,j,l} \left(\sum_{p,q} (\alpha_l)_{p,q} A_{p,q}\right)\left(\sum_{q,s} (\beta_l)_{q,s} B_{q,s}\right).$$

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): Single-head rectangular attention circuit lower bound (Lean-formalized)

*(Lean declaration: `SingleHeadAttentionLB.main_theorem`)*

For every fixed $a \in (0, 1)$ and every $\varepsilon > 0$, let $m = \lceil N^a \rceil$ (`mOf a N`) and let $\omega_{\mathbb{R}}(1, a, 1)$ (`omegaR a`) be the infimum of $\beta$ for which arbitrary real $N \times m$ by $m \times N$ matrix products have size $O(N^\beta)$ arithmetic circuits over $\{+, -, \times\}$ with arbitrary real constants. There exists an integer $N_0(a, \varepsilon)$ such that for all integers $N \ge N_0$, every nonuniform real straight-line circuit $C$ over $\{+, -, \times, /, \exp, \ln\}$ with arbitrary real constants, defined on all real inputs $(X, Q, K, V) \in \mathbb{R}^{N \times m} \times (\mathbb{R}^{m \times m})^3$ (`C.DefinedEverywhere`) and computing $X + \operatorname{softmax}_{\mathrm{row}}((XQ)(XK)^\top)(XV)$ exactly (`AttentionComputes N (mOf a N) C`), satisfies
$$\mathrm{size}(C) \ge N^{\omega_{\mathbb{R}}(1, a, 1) - \varepsilon}.$$
In particular, the proof inside `main_theorem` establishes the finite-size inequality $N^{\omega_{\mathbb{R}}(1, a, 1)} \le R_{\mathbb{R}}(\langle N, m, N \rangle) \le 54\,\mathrm{size}(C)$ for all $N \ge \max(4, \lceil 5^{1/a} \rceil)$, and takes $N_0(a, \varepsilon) = \max\bigl(4, \lceil 5^{1/a} \rceil, \lceil 54^{1/\varepsilon} \rceil + 1\bigr)$.

<a id="t2"></a>
### Theorem 2 (`T2`): Finite-size attention-to-bilinear-rank reduction (Lean-formalized)

*(Lean declaration: `SingleHeadAttentionLB.hasBilinearRank_of_attentionComputes`)*

For all integers $N \ge 4$ and $m \ge 5$, every nonuniform real straight-line circuit $C$ over $\{+, -, \times, /, \exp, \ln\}$ with arbitrary real constants that satisfies `C.DefinedEverywhere` and `AttentionComputes N m C` satisfies
$$\mathrm{HasBilinearRank}\bigl(\lfloor N/2 \rfloor,\, \lfloor (m-1)/2 \rfloor,\, 2 \cdot \mathrm{size}(C)\bigr).$$

<a id="t3"></a>
### Theorem 3 (`T3`): Elementary log-derivative structure theorem (Lean-formalized)

*(Lean declaration: `SingleHeadAttentionLB.elementary_log_deriv_structure`)*

Let $d, t \in \mathbb{N}$, let $M_\omega(d) = \operatorname{Frac}(C^\omega(\mathbb{R}^d, \mathbb{C}))$ be the fraction field of globally real-analytic $\mathbb{C}$-valued functions on $\mathbb{R}^d$ with algebraic closure $\overline{M_\omega(d)}$ and extended coordinate derivations $\partial_0, \dots, \partial_{d-1}$, and let
$$L_0 \le L_1 \le \dots \le L_t \le \overline{M_\omega(d)}$$
be a tower of algebraically closed subfields where $L_0 = \overline{\mathbb{C}(x_0, \dots, x_{d-1})}$ and $L_{k+1} = \overline{L_k(g_k)}$ for $k < t$. Assume each step $k < t$ satisfies one of:
1. $g_k \in L_k$ (with generator $\mathrm{gen}_k := 0$);
2. $\mathrm{gen}_k := u_k \in L_k$, $g_k \neq 0$, and $\partial_i(g_k) = \partial_i(u_k) g_k$ for all $i < d$ (exponential gate);
3. $\mathrm{gen}_k := g_k$ and there exists $w_k \in L_k \setminus \{0\}$ with $\partial_i(g_k) = \partial_i(w_k) / w_k$ for all $i < d$ (logarithmic gate).

For any $k \le t$, if $v_0, \dots, v_{q-1} \in L_k \setminus \{0\}$, $c_0, \dots, c_{q-1} \in \mathbb{C}$, and $Q \in L_k \cap M_\omega(d)$ (with $\mathrm{gen}_r \in M_\omega(d)$ for all $r < k$) satisfy
$$\sum_{j=0}^{q-1} c_j \frac{\partial_i(v_j)}{v_j} = \partial_i(Q) \qquad \forall i < d,$$
then there exist constants $\tilde{c}_0 \in \mathbb{C}$ and $\alpha_0, \dots, \alpha_{k-1} \in \mathbb{C}$ such that
$$Q = \tilde{c}_0 + \sum_{r=0}^{k-1} \alpha_r \, \mathrm{gen}_r.$$

## 4. Method, Construction, and Evidence

### 4.1 Affine block embedding and mixed-probe weight isolation

Fix $N \ge 4$ and $m \ge 5$, and set $N' = \lfloor N/2 \rfloor \ge 2$, $m' = \lfloor (m-1)/2 \rfloor \ge 2$, and $h = N - N' \ge N' \ge 2$. Since $2N' \le N$ and $2m' + 1 \le m$, we use 0-based indexing and embed $(A, B, c, v) \in \mathbb{R}^{N' \times m'} \times \mathbb{R}^{N' \times m'} \times \mathbb{R}^{N'} \times \mathbb{R}$ affinely into $(X, Q, K, V)$ (`AnalyticField.lean`, lines 519–565):
- $X \in \mathbb{R}^{N \times m}$ places $A$ in rows $[0, N')$, columns $[0, m')$; $B$ in rows $[N', 2N')$, columns $[m', 2m')$; and the probe vector $c$ in rows $[N', 2N')$, column $2m'$, with all remaining entries (including any padding row $2N'$ or column $\ge 2m'+1$) set to $0$.
- $Q \in \mathbb{R}^{m \times m}$ is the identity on $[0, m') \times [0, m')$ and $0$ elsewhere; $K \in \mathbb{R}^{m \times m}$ maps rows $[m', 2m')$ identically to columns $[0, m')$ and is $0$ elsewhere; and $V = v \cdot E_{2m', 2m'}$ places $v$ at the single entry $(2m', 2m')$.

Direct block multiplication gives $(XQ)(XK)^\top$ with block $AB^\top$ in rows $[0, N')$, columns $[N', 2N')$, and $0$ everywhere else. Furthermore, $(XV)_{N'+j, 2m'} = v c_j$ for $j < N'$ and $0$ elsewhere, while $X_{i, 2m'} = 0$ for $i < N'$. Consequently, for each $i < N'$, row $i$ of $(XQ)(XK)^\top$ has $h = N - N'$ zero entries and the $N'$ entries $(AB^\top)_{i, 0}, \dots, (AB^\top)_{i, N'-1}$, so the $(i, 2m')$ output of single-head attention equals
$$F_{i, 2m'}(A, B, c, v) = v \sum_{j=0}^{N'-1} p_{ij}(A, B)\, c_j, \qquad p_{ij}(A, B) := \frac{\exp((AB^\top)_{i,j})}{h + \sum_{r=0}^{N'-1} \exp((AB^\top)_{i,r})}.$$

Let $C'$ be the circuit obtained from $C$ under this affine map on $\mathbb{R}^{d_{\mathrm{full}}}$ ($d_{\mathrm{full}} = 2N'm' + N' + 1$). Because `C.DefinedEverywhere` holds, every gate denominator is everywhere nonzero and every logarithm argument is everywhere strictly positive, so every gate computes a globally real-analytic function in $C^\omega(\mathbb{R}^{d_{\mathrm{full}}}, \mathbb{C})$. Adjoining all gate outputs, reciprocals of division denominators, and reciprocals of $\ln$ arguments yields a subalgebra $R \subset C^\omega(\mathbb{R}^{d_{\mathrm{full}}}, \mathbb{C})$ closed under all coordinate partial derivatives (`CircuitSpecialization.lean`). Hence $p_{ij} = \left.\frac{\partial^2 F_{i, 2m'}}{\partial c_j \partial v}\right|_{c=0, v=0}$ lies in the restriction of $R$ to $(c, v) = (0, 0)$, where every adjoined reciprocal remains globally analytic. Passing to the meromorphic fraction field $M_\omega(2N'm')$, let $K_t$ be the subfield generated over $\mathbb{C}(A, B)$ by the specialized gate values $\tilde{g}_k = g_k|_{c=0, v=0}$. Because $h = N - N' \ge 2 > 0$, we have $1 - \sum_{r=0}^{N'-1} p_{ir} = h / \bigl(h + \sum_r \exp((AB^\top)_{i,r})\bigr) \neq 0$, and therefore (`exp_matMul_mem_specField`):
$$\exp\!\left((AB^\top)_{i,j}\right) = h \frac{p_{ij}}{1 - \sum_{r=0}^{N'-1} p_{ir}} \in K_t^\times \qquad \forall i, j < N'.$$

### 4.2 Differential-algebraic log-derivative structure theorem

Embed $M_\omega(d)$ ($d = 2N'm'$) into its algebraic closure $\overline{M_\omega(d)}$, to which each coordinate partial derivative $\partial_i$ extends uniquely in characteristic $0$. By analytic uniqueness on connected $\mathbb{R}^d$, the joint constant field of $\partial_0, \dots, \partial_{d-1}$ in $M_\omega(d)$ is $\mathbb{C}$; differentiating minimal polynomials shows that the joint constant field in $\overline{M_\omega(d)}$ is the algebraic closure $\overline{\mathbb{C}}^{M}$ inside $\overline{M_\omega(d)}$. A finite-dimensional $\mathbb{C}$-linear-disjointness step (`descend_CBar_to_C` in `LogDerivStructure.lean`) descends coefficients from $\overline{\mathbb{C}}^{M}$ back to $\mathbb{C}$ whenever $Q$ and all generators lie in $M_\omega(d)$.

The inductive proof of `T3` rests on a local **No-Poles Lemma** for any finite extension $F / L(T)$ where $L$ is algebraically closed of characteristic $0$ and $\partial_T$ is the unique extension of $d/dT$: if $Q \in F$, $v_0, \dots, v_{q-1} \in F^\times$, $c_0, \dots, c_{q-1} \in L$, and $\lambda \in L$ satisfy $\partial_T Q = \sum_j c_j (\partial_T v_j / v_j) + \lambda / T$, then $Q \in L$. Indeed, at every nonzero prime ideal $\mathfrak{p}$ of the integral closure $S$ of $L[T]$ in $F$ (a Dedekind domain), the localization $S_\mathfrak{p}$ is a DVR with uniformizer $\pi$ and residue field $L$. The rescaled derivation $D_\pi = (\partial_T \pi)^{-1} \partial_T$ preserves $S_\mathfrak{p}$ (verified by expanding elements in powers of $\pi$ up to the lower valuation bound of $D_\pi$ on the finite $L[T]$-module generators of $S$ and taking $\mathfrak{p}$-adic completions). Hence $v_\mathfrak{p}(D_\pi v_j / v_j) \ge -1$ and $v_\mathfrak{p}(D_\pi T / T) \ge -1$, whereas any pole $v_\mathfrak{p}(Q) = -p \le -1$ would force $v_\mathfrak{p}(D_\pi Q) = -p - 1 \le -2$ in characteristic $0$. Thus $Q \in S$, and applying the same argument over $L[T^{-1}]$ places $Q$ in the integral closure over $L[T^{-1}]$ as well; the coefficients of the minimal polynomial of $Q$ over $L(T)$ lie in $L[T] \cap L[T^{-1}] = L$, so $Q \in L$.

Induction on $k$ in `T3` proceeds as follows:
- **Base case ($k = 0$):** Fix any coordinate $x_i$ and set $L = \overline{\mathbb{C}(x_r : r \neq i)}$. Applying the No-Poles Lemma with $\lambda = 0$ and $\partial_i$ yields $\partial_i Q = 0$ for every $i$, so $Q$ is a joint constant.
- **Inductive step ($k \to k+1$):** If $g_k \in L_k$, then $L_{k+1} = L_k$. Otherwise $T = g_k$ is transcendental over $L := L_k$. Let $F / L(T)$ be a finite extension of degree $d_F = [F : L(T)]$ containing $Q$ and all $v_j$:
  - *Logarithmic case ($\partial_i T = \partial_i w_k / w_k \in L$):* The derivation $\partial_T$ commutes with every $\partial_i$, so $\partial_T Q - \sum_j c_j (\partial_T v_j / v_j)$ is a joint constant $\beta \in \overline{\mathbb{C}}^{M}$. Applying the No-Poles Lemma to $Q_0 := Q - \beta T$ gives $Q_0 \in L$. Taking $\operatorname{Tr}_{F/L(T)}$ converts each $\partial_i v_j / v_j$ into $\partial_i N_j / N_j$ where $N_j = N_{F/L(T)}(v_j) \in L(T)^\times$. Factoring $N_j$ over the algebraically closed field $L$ and cancelling simple poles $(T - \gamma)$ leaves $\sum_j \frac{c_j}{d_F} \frac{\partial_i a_j}{a_j} - \beta \frac{\partial_i w_k}{w_k} = \partial_i Q_0$ in $L$, closing the induction.
  - *Exponential case ($\partial_i T = (\partial_i u_k) T$):* Here $\theta = T \partial_T$ commutes with every $\partial_i$, so $\theta Q - \sum_j c_j (\theta v_j / v_j) = \lambda$, giving $\partial_T Q = \sum_j c_j (\partial_T v_j / v_j) + \lambda / T$. By the No-Poles Lemma, $Q \in L$. Taking $\operatorname{Tr}_{F/L(T)}$ and factoring $N_j$ over $L$ kills all poles at $\gamma \in L^\times$ and separates the leading constant-part shift $\alpha_k \partial_i u_k$, leaving $\sum_j \frac{c_j}{d_F} \frac{\partial_i a_j}{a_j} = \partial_i(Q - \alpha_k u_k)$ in $L$.

Applying `T3` to $Q = (AB^\top)_{i,j}$ and $v_0 = \exp((AB^\top)_{i,j}) \in L_{\mathrm{size}(C)}^\times$ with $c_0 = 1$, pulling back along the injective embedding $C^\omega \hookrightarrow \overline{M_\omega}$, evaluating at $(A, B)$, and taking real parts expresses $(AB^\top)_{i,j}$ in $\mathbb{R} + \operatorname{span}_{\mathbb{R}}\{\text{input coords}\} + \operatorname{span}_{\mathbb{R}}\{\tilde{u}_r, \tilde{g}_\ell\}$.

### 4.3 Second-order mixed Taylor extraction, block splitting, and tensor powering

For any $C^2$ function $h$ on $\mathbb{R}^{N' \times m'} \times \mathbb{R}^{N' \times m'}$, let $h_0 = h(0, 0)$, let $h_A(A)$ and $h_B(B)$ denote its linear directional derivatives at $(0, 0)$ in $A$ and $B$, and let $h_{AB}(A, B) := \left.\frac{\partial^2}{\partial t \partial u} h(tA, uB)\right|_{t=u=0}$ (`crossPart` in `TaylorExtraction.lean`). Gate-by-gate rules show:
- $(f \pm g)_{AB} = f_{AB} \pm g_{AB}$ ($0$ new rank-1 forms);
- $(fg)_{AB} = g_0 f_{AB} + f_0 g_{AB} + f_A g_B + g_A f_B$ ($\le 2$ new rank-1 forms);
- $(f/g)_{AB} = \frac{1}{g_0} f_{AB} - \frac{f_0}{g_0^2} g_{AB} - \frac{1}{g_0^2}\bigl((f_A - \frac{f_0}{g_0} g_A) g_B + g_A (f_B - \frac{f_0}{g_0} g_B)\bigr)$ ($\le 2$ new rank-1 forms);
- $(\exp f)_{AB} = e^{f_0}(f_{AB} + f_A f_B)$ and $(\ln f)_{AB} = \frac{1}{f_0} f_{AB} - \frac{1}{f_0^2} f_A f_B$ ($\le 1$ new rank-1 form each).

Inducting across all $s = \mathrm{size}(C)$ gates of the specialized circuit (`circuit_crossPart_span`) produces $2s$ rank-1 bilinear forms whose $\mathbb{R}$-span contains the $(1,1)$-part of every gate value and operand. Taking $(1,1)$-parts of the linear representation from Section 4.2 preserves $(AB^\top)_{i,j}$ and annihilates constants and linear input coordinates, proving `T2`: `HasBilinearRank (N / 2) ((m - 1) / 2) (2 * C.size)`.

To prove `T1` (`SingleHeadAttentionLB.lean`, lines 587–641), suppose $N \ge \max(4, \lceil 5^{1/a} \rceil, \lceil 54^{1/\varepsilon} \rceil + 1)$. Then $m = \lceil N^a \rceil \ge 5$, so $N' = \lfloor N/2 \rfloor \ge 2$, $m' = \lfloor (m-1)/2 \rfloor \ge 2$, $N \le 3N'$, and $m \le 3m'$ (attaining equality at $m = 6$). Partitioning an $N \times m$ by $m \times N$ product into $3 \times 3 \times 3 = 27$ blocks (`hasBilinearRank_block_split`) gives
$$R_{\mathbb{R}}(\langle N, m, N \rangle) \le 27\, R_{\mathbb{R}}(\langle N', m', N' \rangle) \le 54s.$$
For any finite rank $r$ realizing `HasBilinearRank N m r`, linear independence of the $N^2$ output matrix units yields $r \ge N^2$ (`hasBilinearRank_ge_sq`). Recursive block tensor powering constructs $\{+, -, \times\}$ circuits for $\langle N^k, m^k, N^k \rangle$ of size at most $(1 + 6 r N^2 k) r^k$ (`recursive_matmul_circuit`). For any $M \ge 1$, choosing the smallest $k \ge 1$ with $M \le N^k$ satisfies $N^k \le N \cdot M$ (with equality when $M = 1, k = 1$) and $m^k = \lceil N^a \rceil^k \ge (N^k)^a \ge M^a$, hence $m^k \ge \lceil M^a \rceil$. Zero-padding embeds $\langle M, \lceil M^a \rceil, M \rangle$ into $\langle N^k, m^k, N^k \rangle$ with size $O_{N,m,r,\delta}(M^{\log_N r + \delta})$ for every $\delta > 0$, while `omegaR a` is bounded below by $-1$ (`BilinearRank.lean`, lines 1214–1293) and nonempty via schoolbook circuits, so `sInf` is a genuine infimum. Hence $\omega_{\mathbb{R}}(1, a, 1) \le \log_N r$, i.e., $N^{\omega_{\mathbb{R}}(1, a, 1)} \le r \le 54s$ (`rpow_omegaR_le_of_hasBilinearRank`). Since $N \ge \lceil 54^{1/\varepsilon} \rceil + 1$ implies $N^\varepsilon \ge 54$, we conclude $s \ge N^{\omega_{\mathbb{R}}(1, a, 1) - \varepsilon}$.

### 4.4 Formalization overview

The Lean 4 formalization under `verification/lean/` (`leanprover/lean4:v4.36.0`, pinned Mathlib `fc4f59e5`) comprises seven files compiling with zero `sorry` and only the standard axioms `[propext, Classical.choice, Quot.sound]`:

- `SingleHeadAttentionLB/Defs.lean`: straight-line circuits `ArithCircuit` and `ExpLogCircuit`, `DefinedEverywhere`, `mOf`, `omegaR`, `softmaxRow`, `singleHeadAttention`, `AttentionComputes`, and `HasBilinearRank`.
- `SingleHeadAttentionLB/BilinearRank.lean`: `hasBilinearRank_ge_sq`, `hasBilinearRank_block_split`, recursive tensor powering `recursive_matmul_circuit`, and `rpow_omegaR_le_of_hasBilinearRank`.
- `SingleHeadAttentionLB/TaylorExtraction.lean`: $C^2$ regularity of `DefinedEverywhere` circuits, `(1,1)`-part extraction `circuit_crossPart_span`, and `hasBilinearRank_of_gate_span`.
- `SingleHeadAttentionLB/AnalyticField.lean`: globally real-analytic functions `Cω n`, fraction field `Mω n`, constant-field lemma `constField_Mω`, and affine embedding `singleHeadAttention_embed_eq`.
- `SingleHeadAttentionLB/CircuitSpecialization.lean`: derivative-closed algebra `R`, specialization `specCircuit` at `(c, v) = (0, 0)`, and `exp_matMul_mem_specField`.
- `SingleHeadAttentionLB/LogDerivStructure.lean`: unique algebraic extension of derivations, trace–norm log-derivative identity, No-Poles Lemma, constant-field descent `descend_CBar_to_C`, and `elementary_log_deriv_structure` (`T3`).
- `SingleHeadAttentionLB.lean`: tower assembly, `hasBilinearRank_of_attentionComputes` (`T2`), and `main_theorem` (`T1`).

## 5. Limitations and Open Questions

1. **Reduction without explicit superquadratic exponent:** `T1` reduces exact single-head rectangular attention to real rectangular matrix multiplication $\omega_{\mathbb{R}}(1, a, 1)$; it does not establish any explicit lower bound strictly above $2$ (unconditionally, only $\omega_{\mathbb{R}}(1, a, 1) \ge 2$ is known).
2. **Matrix-valued circuit inputs vs. fixed embeddings:** In `T1`, $(X, Q, K, V)$ are all circuit inputs, matching the standard bilinear matrix-multiplication interface. Transferring the lower bound to models where $Q, K, V$ are fixed learned linear or nonlinear maps of $X$ is not formalized or claimed here.
3. **Multi-head direct-sum scaling remains open:** Our proof settles a single head ($L = 1, H = 1$) at width $m = \lceil N^a \rceil$. Whether $L$ layers of $H$ parallel heads require $L H N^{\omega_{\mathbb{R}}(1, a, 1) - o(1)}$ gates—resolving the multi-head direct-sum question at rectangular widths—remains open.
4. **Circuit model restrictions:** The theorem applies strictly to *exact*, *everywhere-defined* (`DefinedEverywhere`) nonuniform real straight-line circuits over $\{+, -, \times, /, \exp, \ln\}$. Approximate softmax attention, bounded-domain circuits, or circuits with non-analytic primitives (such as $\max$, ReLU, or threshold comparisons) lie outside the theorem's hypotheses.
5. **Non-vacuity argued analytically:** Satisfiability of `C.DefinedEverywhere ∧ AttentionComputes N m C` is verified by hand: for every $N, m \ge 1$, the schoolbook $O(N^2 m)$ circuit computing $(XQ)(XK)^\top$, exponentiating each logit, dividing by the strictly positive row sum $\sum_r \exp(\cdot) > 0$, multiplying by $XV$, and adding $X$ has no zero denominators and uses no $\ln$ gates. No separate Lean witness construction is configured.
6. **Classical vs. new ingredients:** The division elimination, $(1,1)$-Taylor rank bound, and recursive tensor-powering steps are classical (Strassen-style); the new technical contribution is the differential-algebraic $\exp$/$\ln$ gate-span reduction via mixed-probe specialization. Static division-pole analyzers may flag internal helper lemmas over algebraic fields, but all divisions in the main theorems are guarded by `DefinedEverywhere` or proved nonzero in Lean.

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

The mathematical proof and Lean 4 formalization were developed through AI-assisted mathematical research and formal verification. All seven Lean modules were compiled against Lean 4 (`v4.36.0`) and pinned Mathlib (`fc4f59e5`) and audited for zero `sorry` and standard axioms only (`[propext, Classical.choice, Quot.sound]`). Two independent blinded internal referees from distinct model families reviewed the formal statement, Lean source code, and proof derivation (`review_status: internally-reviewed`), independently re-deriving the affine embedding identity, parameter inequalities, differential-algebraic descent, Taylor rank bound, and non-degeneracy of the `omegaR` infimum, with no blocking defects found. No external human mathematical review, external reproduction, or external journal peer review has been performed.

### 6.2 Verification summary

| Claim ID | Kind | Evidence method | Paper anchor |
| :--- | :--- | :--- | :--- |
| `T1` | `theorem` | `lean-formalized` | `#t1` |
| `T2` | `theorem` | `lean-formalized` | `#t2` |
| `T3` | `theorem` | `lean-formalized` | `#t3` |

### 6.3 References

1. B. Saha, Y. Xu, C. Ye, and H. Yu, *On the Computational Hardness of Transformers*, Proceedings of STOC 2026, arXiv:2603.11332, 2026.
