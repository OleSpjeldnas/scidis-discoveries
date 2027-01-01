# Near-Tight Square-Root Round Lower Bound for Parallel Sampling via Exact Counting and Conditional-Marginal Oracles

**Slug:** `parallel-sampling-sqrt-n-round-lower-bound` · **Category:** `research-result` · **Published:** `2027-01-01` · **Version:** `1.0.0`

## Abstract

We prove that the $\widetilde{O}(n^{1/2})$ adaptive round complexity of parallel sampling from arbitrary distributions on $\{0,1\}^n$ via autospeculation (Anari, Baronio, Chen, Haqi, Koehler, Li, and Vuong, STOC 2026) is tight up to polylogarithmic factors. For every constant $c > 0$ there exists a constant $a_c > 0$ such that for all sufficiently large $n$, there is a finite-support prior over rational full-support distributions $\mu$ on $\{0,1\}^n$ on which every randomized algorithm making at most $n^c$ exact counting queries (or exact conditional-marginal queries, with every conditioning event strictly positive under $\mu$) per adaptive round and halting within $\lfloor a_c \sqrt{n} / \log_2^3 n \rfloor$ rounds suffers average total-variation error $1 - o(1)$ (`T1`). This improves the unconditional lower bound from $\widetilde{\Omega}(n^{1/3})$ (Anari, Gao, and Rubinstein, STOC 2024; arXiv:2408.09442 v1 PDF, Theorem 33) to $\Omega(\sqrt{n}/\log_2^3 n)$ and excludes any $O(n^{1/2-\delta})$-round approximate sampler in the worst case. The proof introduces two sparse-cylinder norm and envelope estimates for $\rho$-smooth laws (`T2`), constructs a hidden-graph clique law under constant-rate noise with an adaptive fragment-sampling observation lemma, and simulates batched exact counts of a single Gaussian perturbation via adaptive triangular whitening and finite rational lattice discretization. The same framework yields a universal weak-bias, superpolynomial-query, independent-noise tradeoff $\Omega(z\sqrt{n}/\log_2^3(n(N+1)))$ (`T3`) and linear Hamming separation (`T4`). As of `2027-01-01`, to our knowledge based on targeted literature searches, these bounds are new; priority remains provisional. All proofs are analytical, supported by finite exact Python identity checks and no Lean 4 formalization.

---

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

How many adaptive rounds are required to sample approximately from an arbitrary distribution $\mu$ on $\{0,1\}^n$ when an algorithm may issue polynomially many oracle queries in parallel in each round? We study the two standard exact oracle models:

1. **Exact counting oracle:** on input any cylinder (partial assignment) $s = (S, \sigma_S)$ with $S \subseteq [n]$ and $\sigma_S \in \{0,1\}^S$, return $\mu(s) = \Pr_{X \sim \mu}[X_S = \sigma_S]$.
2. **Exact conditional-marginal (any-order autoregressive) oracle:** on input any $S \subseteq [n]$, $i \notin S$, and $\sigma_S \in \{0,1\}^S$ with $\Pr_{X \sim \mu}[X_S = \sigma_S] > 0$, return $(\Pr_{X \sim \mu}[X_i = x \mid X_S = \sigma_S])_{x \in \{0,1\}}$.

Note that for any **full-support** distribution $\mu$ on $\{0,1\}^n$, every conditioning event $X_S = \sigma_S$ has strictly positive probability, and each conditional-marginal query is answered in one round from two exact counting queries ($\mu(X_S = \sigma_S, X_i = 1)$ and $\mu(X_S = \sigma_S, X_i = 0)$, whose sum is strictly positive). Therefore any lower bound against exact counting queries on full-support distributions immediately implies the same lower bound against exact conditional-marginal queries on full-support distributions, with no ambiguity concerning zero-probability inputs.

A randomized algorithm $\mathrm{ALG}$ runs in adaptive rounds: in round $r$, all queries are chosen simultaneously as a (randomized) function of the answers received in rounds $1, \dots, r-1$ and the algorithm's private random coins. The algorithm has unbounded computation and arbitrary adaptation between rounds.

### 1.2 Closest prior work

Based on targeted literature searches conducted through `2027-01-01`:

- **Anari, Gao, and Rubinstein (STOC 2024, arXiv:2408.09442)** established the first sublinear parallel sampler for arbitrary distributions on $[q]^n$ in $O(n^{2/3} \min\{\log^{2/3} n \log q,\, q^{1/3}\log^{1/3} q\})$ expected rounds (Theorem 2), together with an unconditional lower bound of $\frac{1}{4}(n/((c+2)\log n))^{1/3}$ rounds (with success probability $\le 0.01$) for $q = 2$ and $n^c$ exact counting queries per round (arXiv:2408.09442 v1 PDF, Theorem 33).
- **Anari, Baronio, Chen, Haqi, Koehler, Li, and Vuong (STOC 2026, arXiv:2511.07869)** introduced speculative rejection sampling via autospeculation, achieving expected $O(\sqrt{n \log q} \log^3 n)$ rounds and $O(n \log n)$ expected conditional-marginal queries for exact sampling on $[q]^n$ (Theorem 27), and $n^{1/2 + o(1)}$ rounds with high probability (Theorem 28).
- **Kou and Wang (2026, arXiv:2610.09166)** proved $\widetilde{\Omega}(d^{1/3})$ adaptive rounds for sampling near-isotropic Gaussian mixtures in $\mathbb{R}^d$ with $L^2$-approximate score oracles (Theorem 1.1) and $\Omega(d)$ for anisotropic axis-aligned boxes (Theorem 1.2).
- **Wen, Liang, Lu, and Lin (2026, arXiv:2608.25505)**, **Chen and Wang (2026, arXiv:2609.20539)**, and **Chen, Cong, and Li (2025, arXiv:2511.04647)** analyzed restricted masked/uniform/Gaussian diffusion decoders (independent unmasking without rejection, or approximate score oracles), which do not lower-bound arbitrary adaptive algorithms with exact counting oracles.

Before the present work, the unconditional worst-case round complexity for arbitrary $\mu$ on $\{0,1\}^n$ with $\mathrm{poly}(n)$ exact counting queries per round was known only to lie in $[\widetilde{\Omega}(n^{1/3}), \widetilde{O}(n^{1/2})]$.

### 1.3 Summary of contributions

- **`T1`** closes the polynomial exponent gap completely, improving the unconditional lower bound from $\widetilde{\Omega}(n^{1/3})$ to $\Omega(\sqrt{n}/\log_2^3 n)$ on finite-support priors of rational full-support laws, even with exact counting queries, matching the STOC 2026 autospeculation upper bound up to polylogarithmic factors and ruling out any $O(n^{1/2-\delta})$-round approximate sampler in the worst case.
- **`T2`** proves two general sparse-cylinder estimates for $\rho$-smooth full-support laws $\pi$ on $\{0,1\}^n$: a low-order overwrite norm bound $\mathbb{E}_\pi[|g|] \le K \max_{|u|\le d}|\mathbb{E}_\pi[g[u]]|$ and a $\pi$-independent nonnegative cylinder envelope $P \ge |g|$ with $\mathbb{E}_\pi[P] \le K \mathbb{E}_\pi[|g|]$, both with $d = O_\rho(\log(q+2))$ and $K = (n+q+2)^{O_\rho(\log(q+2))}$.
- **`T3`** extends `T1` to a universal tradeoff $\Omega(z\sqrt{n}/\log_2^3(n(N+1)))$ allowing superpolynomial query budgets $N$ (and exact linear cylinder-sum measurements with $\le N$ total terms per round), bounding every one-site conditional bias by $z$, and requiring targets to lie in the image of an independent binary symmetric channel $K_{1/2-z}$.
- **`T4`** strengthens total-variation error $1 - o(1)$ to linear Hamming error $\Omega(n)$ (resp. $\Omega(zn)$) under every coupling between the algorithm's output and a true target draw.

---

## 2. Setup, Definitions, and Assumptions

All logarithms are base $2$ unless stated otherwise ($\ln$ denotes the natural logarithm). For a distribution $\pi$ on $\{0,1\}^n$ and a real-valued function $g : \{0,1\}^n \to \mathbb{R}$, write $\pi(g) = \mathbb{E}_{X \sim \pi}[g(X)]$ and $\|g\|_\pi = \pi(|g|)$ (or $\|g\|$ when $\pi$ is clear from context).

- **Cylinder indicators (rows):** A *cylinder* $C \subseteq \{0,1\}^n$ is specified by a subset $T \subseteq [n]$ and values $s \in \{0,1\}^T$, namely $C = \{x \in \{0,1\}^n : x_T = s\}$. Its indicator is $\mathbf{1}_C$. The empty pin $T = \emptyset$ gives the constant function $\mathbf{1}$.
- **Smoothness:** A full-support distribution $\pi$ on $\{0,1\}^n$ is **$\rho$-smooth** (for $\rho \in (0, 1/2)$) if for every $i \in [n]$ and every $x_{-i} \in \{0,1\}^{[n]\setminus\{i\}}$,
  $$\pi(X_i = 1 \mid X_{-i} = x_{-i}) \in [\rho, 1 - \rho].$$
  By averaging over unpinned coordinates, the same bound holds after conditioning on any partial assignment $X_S = \sigma_S$ ($i \notin S$).
- **Overwrites:** An *overwrite* $u = (T, z)$ with $T \subseteq [n]$ and $z \in \{0,1\}^T$ acts on $x \in \{0,1\}^n$ by setting coordinates in $T$ to $z$ and leaving $[n] \setminus T$ unchanged; write $x_{T \to z}$ and $g[u](x) = g(x_{T \to z})$. Write $|u| = |T|$ and define
  $$N_d(g) = N_{d,\pi}(g) = \max_{|u| \le d} |\pi(g[u])|.$$
  For any $\rho$-smooth $\pi$, the law of $X_{T \to z}$ ($X \sim \pi$) has density relative to $\pi$ equal to
  $$\frac{\mathbf{1}[y_T = z]}{\pi(X_T = z \mid X_{[n]\setminus T} = y_{[n]\setminus T})} \le \rho^{-|T|}$$
  by the chain rule over $T$ (conditioning on $[n]\setminus T$ and previous coordinates of $T$, each factor is at least $\rho$). Hence $\pi(|g[u]|) \le \rho^{-|u|} \pi(|g|)$.
- **Discrete derivative:** $(D_i g)(x) = g(x_{i \to 1}) - g(x_{i \to 0})$, which does not depend on $x_i$.
- **Total variation and Hamming distance:** $\mathrm{TV}(\mu, \nu) = \frac{1}{2}\sum_{x \in \{0,1\}^n} |\mu(x) - \nu(x)| = \sup_{E \subseteq \{0,1\}^n} (\mu(E) - \nu(E))$, and $d_H(x, y) = |\{i \in [n] : x_i \neq y_i\}|$.
- **Binary symmetric channel:** For $b \in [0, 1/2]$, let $K_b$ denote the product channel acting on signed measures on $\{0,1\}^n$ by flipping each bit independently with probability $b$. Note $K_{b_1} K_{b_2} = K_{b_1 + b_2 - 2b_1 b_2}$.
- **Binary entropy:** $H_2(p) = -p \log_2 p - (1-p)\log_2(1-p)$. We use $H_2(1/16) < 1/2$, verified exactly via $16^{16} < 2^8 \cdot 15^{15}$ (in `verification/identities.py`).

**Remark on zero-mass conditioning queries.** The conditional-marginal oracle is restricted to inputs with $\Pr_\mu[X_S = \sigma_S] > 0$. If an algorithm is required to submit *only* positive-mass queries almost surely on every target, even the finite family of parity hyperplanes forces $n-1$ rounds for any query budget (because on the uniform transcript each round-$j$ query can pin at most $j-1$ bits without failing on an opposing parity coset), breaking the equivalence to unrestricted counting. Because `T1`–`T4` use **full-support** distributions exclusively, they establish the $\widetilde{\Omega}(n^{1/2})$ barrier under the strictly stronger exact counting model and simultaneously satisfy the positive-mass conditional-marginal model with zero reliance on illegal-query restrictions.

---

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): Near-Tight Round Lower Bound for Exact Oracles

For every constant $c > 0$ there exist constants $a_c > 0$ and $n_0(c)$ such that for every $n \ge n_0(c)$, there is a finite-support prior over rational full-support distributions $\mu$ on $\{0,1\}^n$ such that every randomized algorithm (with unbounded computation and arbitrary adaptation between rounds) accessing $\mu$ only through at most $n^c$ exact counting queries per round—or at most $n^c$ exact conditional-marginal queries per round, every conditioning event having strictly positive probability under $\mu$—and halting within at most $\lfloor a_c \sqrt{n} / (\log_2 n)^3 \rfloor$ rounds suffers average total-variation error $1 - o(1)$ over $\mu$ (hence, for every such algorithm, some fixed $\mu$ in the prior satisfies $\mathrm{TV}(\mathrm{ALG}^\mu, \mu) > 1/10$). In particular, the lower bound holds for $n^{1/2} / (\log n)^4$ rounds (for any fixed logarithm base) and excludes any $O(n^{1/2-\delta})$-round sampler achieving total-variation error at most $1/10$ with failure probability at most $0.01$.

<a id="t2"></a>
### Theorem 2 (`T2`): Sparse-Cylinder Norm and Envelope Estimates for Smooth Laws

For every fixed $\rho \in (0, 1/2)$ there exist constants $C_1, C_2 > 0$ depending only on $\rho$ such that for every $n \ge 1$, every $\rho$-smooth full-support distribution $\pi$ on $\{0,1\}^n$, and every linear combination $g$ of $q \ge 1$ cylinder indicators on $\{0,1\}^n$, setting $d = \lceil C_1 \log_2(q+2) \rceil$ and $K = (n + q + 2)^{C_2 \log_2(q+2)}$:

1. $\pi(|g|) \le K \max_{|u| \le d} |\pi(g[u])| = K N_d(g)$, where $u = (T, z)$ ranges over overwrites fixing at most $d$ coordinates; and
2. there exists a nonnegative linear combination $P$ of at most $K$ cylinder indicators, whose cylinder list depends only on the $q$ input cylinders (not on the row coefficients or on $\pi$) and whose coefficients do not depend on $\pi$, such that $|g| \le P$ pointwise and $\pi(P) \le K \pi(|g|)$.

<a id="t3"></a>
### Theorem 3 (`T3`): Weak-Bias, Superpolynomial-Query, and Independent-Noise Tradeoff

There exists a universal constant $a > 0$ such that for any $z = z(n) \in (0, 1/2]$ and $N = N(n) \ge 1$, putting $L = \lceil \log_2(n(N+1)) \rceil$, whenever $z\sqrt{n}/L^3 \to \infty$ as $n \to \infty$, every randomized algorithm making at most $N$ exact counting queries per round (or exact conditional-marginal queries, or exact linear measurements supplied as sums of cylinder indicators with at most $N$ total constituent terms per round) and halting within at most $\lfloor a z\sqrt{n}/L^3 \rfloor$ rounds suffers average total-variation error $1 - o(1)$ on a finite-support prior over rational full-support distributions $\mu$ on $\{0,1\}^n$ satisfying:

- **(a)** $|\Pr_\mu[X_i = 1 \mid X_T = s] - 1/2| \le z$ for every pin $(T, s)$ and every $i \notin T$; and
- **(b)** $\mu = K_{1/2-z}\tau$ is the output of an independent binary symmetric channel at flip rate $1/2 - z$ applied to a full-support distribution $\tau$ on $\{0,1\}^n$ (with $\tau$ also rational whenever $z$ is rational).

<a id="t4"></a>
### Theorem 4 (`T4`): Robust Linear Hamming Separation

Under the same finite-support rational priors as `T1` (respectively, `T3`), for every randomized algorithm within the stated round and query budgets and every coupling (allowed to depend arbitrarily on $\mu$) between the algorithm's output $X_{\mathrm{ALG}}$ and a target draw $X \sim \mu$, we have
$$\Pr[d_H(X_{\mathrm{ALG}}, X) > n/1000] = 1 - o(1) \qquad \big(\text{resp.}\quad \Pr[d_H(X_{\mathrm{ALG}}, X) > zn/2000] = 1 - o(1)\big)$$
on average over $\mu$.

---

## 4. Method, Construction, and Proofs

### 4.1 Proof of `T2` (Two estimates for cylinders in a smooth law)

If $g \equiv 0$, both statements hold trivially with $P = 0$; assume $g$ is a linear combination of $q \ge 1$ rows (combining duplicate rows can only decrease $q$).

#### Part (1): Norm bound via a common-refresh coupled sweep

We first claim that for independent $X, Y \sim \pi$,
$$\mathbb{E}|g(X) - g(Y)| \le (q+2)^{O_\rho(1)} \sum_{i=1}^n \|D_i g\|. \tag{1}$$

Set $(X^{(0)}, Y^{(0)}) = (X, Y)$ and sweep $i = 1, \dots, n$. At step $i$, draw $R_i \sim \mathrm{Bernoulli}(2\rho)$ and $B_i \sim \mathrm{Bernoulli}(1/2)$ independently of all prior variables. If $R_i = 1$, set $X^{(i)}_i = Y^{(i)}_i = B_i$. If $R_i = 0$, compute $s_X = \pi(X_i = 1 \mid X_{-i} = X^{(i-1)}_{-i}) \in [\rho, 1-\rho]$ and $s_Y = \pi(X_i = 1 \mid X_{-i} = Y^{(i-1)}_{-i}) \in [\rho, 1-\rho]$, and independently draw $X^{(i)}_i \sim \mathrm{Bernoulli}((s_X - \rho)/(1-2\rho))$ and $Y^{(i)}_i \sim \mathrm{Bernoulli}((s_Y - \rho)/(1-2\rho))$. All other coordinates remain unchanged.

For each copy, $\Pr[X^{(i)}_i = 1 \mid X^{(i-1)}_{-i}] = 2\rho \cdot \frac{1}{2} + (1-2\rho)\frac{s_X - \rho}{1-2\rho} = s_X$, so by induction both $X^{(i)}$ and $Y^{(i)}$ have exact marginal law $\pi$ for all $i$. Writing $X' = X^{(n)}$, $Y' = Y^{(n)}$, and noting $|g(X^{(i)}) - g(X^{(i-1)})| \le |D_i g(X^{(i-1)})|$ (since $D_i g$ does not depend on coordinate $i$), telescoping gives
$$|g(X) - g(Y)| \le |g(X') - g(Y')| + \sum_{i=1}^n |D_i g(X^{(i-1)})| + \sum_{i=1}^n |D_i g(Y^{(i-1)})|.$$

Put $H = \lceil \log_2(2q) / (-\log_2(1-\rho)) \rceil = O_\rho(\log(q+2))$. For any row with strictly more than $H$ pins, each pinned coordinate is independently refreshed to the mismatching value with probability $\rho$, so the chance that it is never killed is at most $(1-\rho)^H \le 1/(2q)$. Let $G$ be the event that every row with more than $H$ pins has at least one pinned coordinate refreshed to its mismatching value. By a union bound, $\Pr[G] \ge 1/2$. Crucially, $G$ depends solely on $(R_i, B_i)_{i=1}^n$, which are independent of $(X, Y)$.

On $G$, let $F = \{z \in \{0,1\}^n : z_j = X'_j \text{ whenever } X'_j = Y'_j\}$ be the face between $X'$ and $Y'$, and let $\Delta = \{j : X'_j \neq Y'_j\}$. Every row with more than $H$ pins vanishes identically on $F$. Expressing $g|_F$ in the indicator variables $s_j = \mathbf{1}[z_j \neq X'_j]$ for $j \in \Delta$, every surviving row has pin set $P_r$ with $|P_r| \le H$, so expanding $g|_F$ multilinearly gives
$$g(Y') - g(X') = \sum_{T \in \mathcal{T},\; T \subseteq \Delta} \hat{g}_{X',Y'}(T),$$
where $\mathcal{T}$ is the set of all nonempty subsets of pin sets of rows with at most $H$ pins. Note $|\mathcal{T}| \le q 2^H$, and $\mathcal{T}$ is fixed before the sweeps. For each $T \in \mathcal{T}$, fix an arbitrary index $i_T \in T$. When $T \subseteq \Delta$, Möbius inversion gives
$$\hat{g}_{X',Y'}(T) = \sum_{W \subseteq T \setminus \{i_T\}} (-1)^{|T \setminus (W \cup \{i_T\})|} \big(g(X'_{W \cup \{i_T\} \to Y'_{W \cup \{i_T\}}}) - g(X'_{W \to Y'_W})\big).$$
Each paired difference has magnitude $|D_{i_T} g(X'_{W \to Y'_W})| = |(D_{i_T} g)[(W, Y'_W)](X')|$ (since $D_{i_T} g$ is independent of coordinate $i_T$). Summing over all $W \subseteq T \setminus \{i_T\}$ and all $z_W \in \{0,1\}^W$ yields at most $\sum_{W \subseteq T \setminus \{i_T\}} 2^{|W|} = 3^{|T|-1} \le 3^H$ overwrites $u$ of size $|u| \le H$ independent of $Y'$. Taking expectation multiplied by $\mathbf{1}_G$, using independence of $G$ from $(X, Y)$, dropping $\mathbf{1}_G$ on the nonnegative right-hand side, and applying $\pi(|(D_{i_T} g)[u]|) \le \rho^{-H} \|D_{i_T} g\|$, we obtain (with $T_0 = \sum_i \|D_i g\|$)
$$\frac{1}{2}\mathbb{E}|g(X) - g(Y)| \le \mathbb{E}[\mathbf{1}_G |g(X) - g(Y)|] \le 2 T_0 + q 2^H 3^H \rho^{-H} T_0 = (q+2)^{O_\rho(1)} T_0.$$
This proves (1). The exact same argument applies conditionally on any fixed face (treating only its free coordinates, since conditioning preserves $\rho$-smoothness and does not increase row count).

Now prove Part (1) by recursion on $q$. For $q = 1$, a single row has constant sign, so $\|g\| = |\pi(g)| = N_0(g)$. For $q \ge 2$, at each coordinate $i \in [n]$, choose a mode $m_i \in \{0, 1, *\}$ among the $q$ rows ($*$ means unpinned). Let $M = \{x \in \{0,1\}^n : x_i = m_i \text{ for all } i \text{ with } m_i \neq *\}$. Form children:
- for each $i$ with $m_i \neq *$, the child $g_i = g[(i, 1 - m_i)]$ (rows pinning $i$ to $m_i$ vanish);
- for each $i$ with $m_i = *$, the child $D_i g = g[(i, 1)] - g[(i, 0)]$ (rows with $*$ at $i$ cancel).

Every child retains at most $\lfloor 2q/3 \rfloor$ rows. On $M^c$, every $x$ disagrees with $m_i$ at some $i$ with $m_i \neq *$, so $\pi(\mathbf{1}_{M^c}|g|) \le \sum_{m_i \neq *} \|g_i\|$. On $M$, using $|Z| \le |\mathbb{E}Z| + |Z - \mathbb{E}Z|$, Jensen's inequality $\mathbb{E}|Z - \mathbb{E}Z| \le \mathbb{E}|Z - Z'|$, and (1) on $\pi(\cdot \mid M)$:
$$\pi(\mathbf{1}_M |g|) \le |\pi(\mathbf{1}_M g)| + \pi(M)\,\mathbb{E}[|g(X) - g(Y)| \mid X, Y \in M] \le |\pi(g)| + \pi(\mathbf{1}_{M^c}|g|) + C_q \sum_{m_i = *} \pi(\mathbf{1}_M |D_i g|),$$
where $C_q = (q+2)^{O_\rho(1)}$. Hence
$$\|g\| \le |\pi(g)| + (q+2)^{O_\rho(1)} \sum_{\text{children}} \|\text{child}\|.$$
For any overwrite $u = (T, z)$ of size $|u| \le d'$: $g_i[u] = g[(T \setminus \{i\}, z_{T\setminus\{i\}}) \cup (i, 1-m_i)]$ is one overwrite of size $\le d'+1$; and $(D_i g)[u]$ is a difference of two overwrites of size $\le d'+1$. Thus $N_{d'}(\text{child}) \le 2 N_{d'+1}(g)$. Since there are at most $n$ children and the row count shrinks by $2/3$ per level, the recursion has depth $O(\log(q+2))$ and yields $\|g\| \le K N_d(g)$ with $d = O(\log(q+2))$ and $K = (n+q+2)^{O_\rho(\log(q+2))}$.

#### Part (2): Nonnegative cylinder envelope via monomial projection

Fix $x \in \{0,1\}^n$ and write $b_i = \mathbf{1}[y_i = x_i]$. Each row $r$ partitions its pinned coordinates into matches $A_r$ and mismatches $D_r$ relative to $x$, evaluating to $\prod_{i \in A_r} b_i \prod_{i \in D_r}(1 - b_i)$. Put $h = \lceil \log_2(8(q+1)) \rceil$, $k = 20h$, and $H = \lceil 1000 h / \rho \rceil$. Call a row *near* if $|D_r| \le H$, and *far* otherwise. All far rows vanish at $x$, so $g(x) = g_{\mathrm{near}}(x)$. If there is no near row, $g(x) = 0$.

Expand $g_{\mathrm{near}}(y) = \sum_U c_U \prod_{i \in U} b_i$, where each near row $r$ contributes supports $A_r \subseteq U \subseteq A_r \cup D_r$. Sample a random subset $J \subseteq [n]$ by including each coordinate independently with probability $h/H$:
- For each near row $r$, $\mathbb{E}|D_r \cap J| \le h$, so $\Pr[|D_r \cap J| > 10h] \le (e/10)^{10h}$ by Chernoff; union bound over $\le q$ rows gives $< 1/4$.
- For each pair of near rows $r, r'$ with $|A_r \triangle A_{r'}| > 20H$, the set $(A_r \triangle A_{r'}) \setminus (D_r \cup D_{r'})$ has size $> 18H$, and any collision $U \cap J = U' \cap J$ requires $J$ to miss this entire set, which has probability $\le (1 - h/H)^{18H} \le e^{-18h}$; union bound over $\le \binom{q}{2}$ pairs gives $< 1/4$.

Hence there exists $J \subseteq [n]$ such that every near row has $|D_r \cap J| \le 10h$, and no two near rows with $|A_r \triangle A_{r'}| > 20H$ share a projected support $z = U \cap J$. Thus the set $\mathcal{Z}$ of realized projected supports has size $Q' = |\mathcal{Z}| \le q 2^{10h}$. For each $z \in \mathcal{Z}$, choose a representative near row $r_z$ producing $z$ and let $C_z$ be the cylinder pinning only $A_{r_z}$. Every $U$ with $U \cap J = z$ arises from some near row $r$ with $|A_r \triangle A_{r_z}| \le 20H$, so $|U \setminus A_{r_z}| \le |A_r \setminus A_{r_z}| + |U \setminus A_r| \le 21H$.

**Elementary interpolation on $\mathcal{Z}$.** We construct multilinear polynomials $p_z$ on $\{0,1\}^J$ with $p_z(\mathbf{1}_u) = \mathbf{1}[u = z]$ for all $u \in \mathcal{Z}$, degree at most $k$, and coefficient $\ell_1$-norm at most $(2Q'+2)^k$. For a finite subset $\mathcal{S} \subseteq \{0,1\}^J$ of size $s$: if $s = 1$, return $1$. If $s \ge 2$, let $m \in \{0,1\}^J$ be the coordinatewise strict majority ($m_i = 1$ iff strictly more than $s/2$ elements of $\mathcal{S}$ have bit $1$). For each $z \in \mathcal{S} \setminus \{m\}$, pick $i \in J$ with $z_i \neq m_i$; the subset $\mathcal{S}_z = \{u \in \mathcal{S} : u_i = z_i\}$ has size $\le s/2$. Recursively construct $p_z^{(\mathcal{S}_z)}$ and set $p_z^{(\mathcal{S})}(v) = \mathbf{1}[v_i = z_i] p_z^{(\mathcal{S}_z)}(v)$ (degree $+1$, $\ell_1$-norm $\times 2$). If $m \in \mathcal{S}$, set $p_m^{(\mathcal{S})}(v) = 1 - \sum_{w \in \mathcal{S}\setminus\{m\}} p_w^{(\mathcal{S})}(v)$ (degree $\le 1 + \text{subproblem degree}$, $\ell_1$-norm $\le 1 + 2(s-1) \cdot \text{subproblem norm}$). Reduce powers via $v_i^2 = v_i$ without increasing degree or $\ell_1$-norm. Since depth is $\le \lceil \log_2 Q' \rceil \le \lceil h + 10h \rceil = 11h \le 20h = k$, both bounds hold.

**Good points and ball estimate.** For any $y \in \{0,1\}^n$, let $Z(y) = \{i : y_i = x_i\}$. Call $y$ *good for $x$* if every far row $r$ satisfies $|D_r \cap Z(y)| > k$. Under $\pi(\cdot \mid C)$ for any cylinder $C$ containing $x$, every coordinate in $D_r \cap \mathrm{pins}(C)$ is fixed to agree with $x$, and exposing the remaining free coordinates of $D_r$ sequentially gives conditional agreement probability $\ge \rho$ at each step. Thus $|D_r \cap Z(y)|$ stochastically dominates $\mathrm{Bin}(H, \rho)$ (mean $\rho H \ge 1000h$). Since $k = 20h \le \rho H/2$, Chernoff gives $\Pr[|D_r \cap Z(y)| \le k \mid C] \le \exp(-\rho H / 8) \le \exp(-125h)$; union bound over $\le q$ far rows yields $\pi(y \text{ good for } x \mid C) \ge 1/2$. In particular, changing any number of coordinates toward $x$ and at most $k$ coordinates away from $x$ leaves every far row with at least one disagreement, so $g = g_{\mathrm{near}}$ at all such points.

For any subset $L \supseteq Z(y)$ obtained by adding at most $21H$ elements, define
$$F(L) = \sum_{U \subseteq L} c_U\, p_z(\mathbf{1}_{U \cap J}) = \sum_{S \subseteq J} \alpha_S \sum_{S \subseteq U \subseteq L} c_U,$$
where $p_z(v) = \sum_S \alpha_S \prod_{i \in S} v_i$. If $S \not\subseteq L$, the inner sum is $0$. If $S \subseteq L$, inclusion-exclusion gives
$$\sum_{S \subseteq U \subseteq L} c_U = \sum_{B \subseteq S} (-1)^{|B|} g_{\mathrm{near}}(L \setminus B) = \sum_{B \subseteq S} (-1)^{|B|} g(L \setminus B),$$
using goodness since $|B| \le |S| \le k$ (here $g(L \setminus B)$ denotes $g$ at the point whose agreement set with $x$ is $L \setminus B$). Now compute
$$\sum_{\substack{T \subseteq [n] \setminus Z(y) \\ |T| \le 21H}} \sum_{V \subseteq T} (-1)^{|T \setminus V|} F(Z(y) \cup V).$$
For each $U$, $U \subseteq Z(y) \cup V \iff U \setminus Z(y) \subseteq V$, so its coefficient is
$$c_U\, p_z(\mathbf{1}_{U \cap J}) \sum_{\substack{U \setminus Z(y) \subseteq T \subseteq [n] \setminus Z(y) \\ |T| \le 21H}} \mathbf{1}[T = U \setminus Z(y)] = c_U\, \mathbf{1}[U \cap J = z]\, \mathbf{1}[|U \setminus Z(y)| \le 21H].$$
Since $y \in C_z$ implies $A_{r_z} \subseteq Z(y)$, every $U$ with $U \cap J = z$ satisfies $|U \setminus Z(y)| \le |U \setminus A_{r_z}| \le 21H$. Thus the double sum equals $\sum_{U : U \cap J = z} c_U$ identically. Every evaluation point $(Z(y) \cup V) \setminus B$ lies within Hamming distance $|V| + |B| \le 21H + k$ of $y$, and the total coefficient $\ell_1$-norm is at most $(n+1)^{21H+1} 2^{21H} 2^k (2Q'+2)^k = (n+q+2)^{O_\rho(\log(q+2))}$.

Let $\mathcal{C}$ be the fixed list of all cylinders obtained by unpinning at most $H$ bits in one of the $q$ input rows; $|\mathcal{C}| \le q(n+1)^{H+1}$. Note every $C_z \in \mathcal{C}$ (obtained by unpinning $D_{r_z}$ from $r_z$). For each $C \in \mathcal{C}$, define the $\pi$-independent coefficient
$$a_C = \max_{x \in C} \min_{\substack{y \in C \\ y \text{ good for } x}} \max_{d_H(w, y) \le 21H+k} |g(w)|.$$
(As shown above, the set of good $y \in C$ has $\pi(\cdot \mid C)$-measure $\ge 1/2$ for every $x \in C$.) Since $g(x) = g_{\mathrm{near}}(x) = \sum_{z \in \mathcal{Z}} \sum_{U : U \cap J = z} c_U$ and $|\mathcal{Z}| \le q 2^{10h} = (q+2)^{O(1)}$, summing the projection-class bounds gives
$$|g(x)| \le M_0 \sum_{C \in \mathcal{C}} a_C \mathbf{1}_C(x) =: P(x)$$
pointwise, with $M_0 = (n+q+2)^{O_\rho(\log(q+2))}$. For each $C \in \mathcal{C}$, letting $x^* \in C$ achieve the maximum defining $a_C$, every good $y \in C$ satisfies $a_C \le \sum_{|u| \le 21H+k} |g[u](y)|$. Taking expectation over $y \sim \pi(\cdot \mid C)$ and multiplying by $2\pi(C)$ yields
$$a_C \pi(C) \le 2 \sum_{|u| \le 21H+k} \pi(|g[u]|) \le 2 (2n+1)^{21H+k+1} \rho^{-(21H+k)} \|g\|.$$
Summing over $|\mathcal{C}| \le q(n+1)^{H+1}$ cylinders gives $\pi(P) \le K \|g\|$, completing the proof of `T2`. $\square$

---

### 4.2 Hidden-graph model and observation lemma

Put $L = \lceil \log_2 n \rceil$ and $S = A L^2$ for a sufficiently large fixed integer $A$. Set
$$m = \lceil 10000 \sqrt{nS} \rceil, \quad p = \lfloor n/m \rfloor, \quad I = \{\lceil m/4 \rceil, \dots, \lfloor m/2 \rfloor\}, \quad M = |I|,$$
$$\rho = 1/100, \quad t = R = 100S, \quad D = 20S, \quad Q = 2^{12S}.$$
For sufficiently large $n$: $p \to \infty$, $M \ge m/5$, $p/M \le 5/(10^8 S)$, and $m/4 > tp + R$.

Partition the first $pm$ bits of $\{0,1\}^n$ into $p$ public blocks of $m$ bits, leaving $n - pm$ padding bits. In each block create $2^{2m}$ independent slots. Each slot is occupied by a vertex of type $d \in I$ with probability $2^{d-2m}$ (mutually exclusive across $d$), and empty otherwise. Each occupied vertex carries an independent uniformly random word in $\{0,1\}^m$. Between any two slots in distinct blocks, place an edge independently with probability $2^{-t}$ (used only if both slots are occupied); intra-block pairs have no edges.

A *hidden instance* $\mathcal{G}$ is one realization of this random graph and word assignment. The distribution $\nu = \nu_{\mathcal{G}}$ on $\{0,1\}^n$ selects a clique $C$ (including $\emptyset$; note at most one vertex per block) with probability proportional to
$$2^{t \binom{|C|}{2}} \prod_{v \in C} \frac{2^{-d_v}}{M},$$
writes each $v \in C$'s word into its block, fills all remaining blocks and padding with independent fair bits, and finally flips every bit independently with probability $\rho$. Thus $\nu$ is $\rho$-smooth. Call $x \in \{0,1\}^n$ **successful** (for $\mathcal{G}$) if in at least $p/3$ distinct blocks, $x$ lies within Hamming distance $m/16$ of the words of vertices forming a clique in $\mathcal{G}$.

**Lemma 1 (Observation Lemma).**
1. Averaging over $\mathcal{G}$, a draw $X \sim \nu_{\mathcal{G}}$ is successful with probability $1 - o(1)$.
2. Fix any deterministic universe $\mathcal{U}$ of tests $f : \{0,1\}^n \to [-1, 1]$ with $|\mathcal{U}| \le \exp(\mathrm{poly}(n))$ (containing $f \equiv 1$). There exists an adaptive auxiliary mechanism accepting batches of pins across at most $\lfloor p/(10D) \rfloor$ rounds (at most $2^{S/10}$ pins in total, including the empty pin in every round) and outputting announced graph data together with estimates of $\nu(s)$ to relative error $\varepsilon = 2^{-S/2}$ and conditional test expectations $\mathbb{E}_\nu[f \mid s]$ to additive error $\varepsilon$ for all submitted pins $s$ and all $f \in \mathcal{U}$. With probability $1 - o(1)$ all estimates are simultaneously accurate; yet any observer using only this mechanism, its announced data, and independent random coins outputs a successful string with probability $o(1)$.

#### Proof of Lemma 1

**Pins and fragments.** For a pin $s$, let $k_i$ be the number of pinned bits in block $i$. For a vertex $v$ of type $d$ with $h$ mismatches to the $k_i$ pins in its block, set
$$\ell_h = \log_2 \binom{k_i}{h}, \quad r_h = \binom{k_i}{h}\rho^h(1-\rho)^{k_i-h}, \quad \alpha(v) = d + \ell_h - k_i, \quad w_v = 2^{-\alpha(v)} \frac{r_h}{M}.$$
Put $W(C) = 2^{t\binom{|C|}{2}}\prod_{v \in C} w_v$ for cliques $C$ ($0$ otherwise), and $Z(s) = \sum_C W(C)$. Because $2^{-\alpha} r_h = 2^{k_i - d}\rho^h(1-\rho)^{k_i-h}$, conditioning on the emitted clique gives $\nu(s) = 2^{-|s|} Z(s)/Z(\emptyset)$ (padding bits contribute factor $2^{-k_{\mathrm{pad}}}$, absorbed into $2^{-|s|}$). Note that the expected number of vertices of class $(d, h)$ in block $i$ is $2^{2m} \cdot 2^{d-2m} \cdot \binom{k_i}{h}2^{-k_i} = 2^{\alpha}$.

Given any set $E$ of at most $Q^2$ known vertices, split any contributing clique $C$ into its known part $A_0 = C \cap E$ ($|A_0| = a$) and unknown part $C \setminus E$. Sort $C \setminus E$ by increasing $\alpha$ (ties broken deterministically by block) as $v_1, \dots, v_c$. Let $b = \max(\{j \ge 1 : \alpha(v_j) \le t(a+j-1) + R\} \cup \{0\})$, put $B = \{v_1, \dots, v_b\}$, and call $F = A_0 \cup B$ the **fragment** of $C$. Equivalently, a clique $F = A_0 \sqcup B$ ($A_0 \subseteq E$, $B$ outside $E$) is paired with a completion $C'$ (outside $E$, listed in increasing $(\alpha, \text{block})$ order) iff every $v \in B$ satisfies $\alpha(v) \le t(|F|-1)+R$ and every additional vertex $j \ge 1$ in $C'$ satisfies
$$\alpha_j > t(|F| + j - 1) + R. \tag{2}$$
Indeed, the first additional $\alpha_1 > t|F| + R > t(|F|-1) + R \ge \max_{v \in B} \alpha(v)$, so $B$ strictly precedes $C'$ and the split is unique. Let $U(F) = U(F; s, E)$ be the deterministic sum of $\prod_j (r_{h_j}/M)$ over all choices of distinct blocks outside $F$ and classes $(d_j, h_j)$, listed in increasing $(\alpha, \text{block})$ order, satisfying (2) (including the empty choice, contributing $1$). Define
$$Z^*(s; E) = \sum_F W(F) U(F), \qquad Z_0(s; E) = \sum_{F : b = 0} W(F) U(F) = \sum_{A_0 \subseteq E} W(A_0) U(A_0).$$
Note $Z_0 \ge W(\emptyset) U(\emptyset) \ge 1 > 0$ and is computable purely from $E$ and $s$. Given $F$ and $s$, define the fragment's conditional test expectation $\mathbb{E}[f \mid F, s]$ by fixing pinned bits to $s$, filling unpinned bits in $F$'s blocks with independent flips of rate $\rho$ of $F$'s words, and filling all other unpinned bits with independent fair bits.

**Simultaneous concentration for completions.** Fix $\tau = 2^{-4S}$; note $\tau \le 1/(10n)$, $\tau^2 2^R = 2^{92S}$ exceeds every fixed polynomial in $n$, and $Q^2 = 2^{24S} \le \tau 2^R / 2$. For any test $f \in \mathcal{U}$, pin $s$, fragment $F$, class list $\mathcal{L} = ((i_1, d_1, h_1), \dots, (i_\ell, d_\ell, h_\ell))$ of distinct blocks outside $F$ listed in increasing $(\alpha, \text{block})$ order satisfying (2), and prefix $(v_1, \dots, v_j)$ of slots matching the first $j$ entries (with words, types, and internal edges fixed), let $H_j$ be the conditional expectation of $f$ using $F$ and $v_1, \dots, v_j$ (fair elsewhere on unpinned bits), and set $N_j = 2^{\alpha_j - t(|F|+j-1)} > 2^R$. Summing $H_j$ over all slots $u$ in block $i_j$ that qualify (occupied, class $(d_j, h_j)$, linked to all of $F \cup \{v_1, \dots, v_{j-1}\}$; $0$ otherwise) yields a sum of conditionally independent terms in $[-1, 1]$ with mean $N_j H_{j-1}$ (since unpinned word bits stay uniform after $\rho$-flips) and variance sum $\le N_j$. Bernstein's inequality bounds the probability of additive error $> \tau N_j / 2$ by $2\exp(-\Omega(\tau^2 N_j))$.

There are at most $3^n$ pins, $\exp(\mathrm{poly}(n))$ tests, $(p+1)(pm^2)^p = \exp(O(n\log n))$ such class lists, and $\exp(O(pm + p^2)) = \exp(O(n))$ specifications of $F$, prefix slots, types, words, and internal edges. Since $\tau^2 N_j > 2^{92S} = n^{92A\log_2 n} \gg \mathrm{poly}(n)$, a union bound ensures that *simultaneously* for all choices, every step sum lies within $\tau N_j/2$ of $N_j H_{j-1}$. Call this event **regularity**; it holds with probability $1 - o(1)$. Removing any excluded set $E$ of size $\le Q^2 \le \tau 2^R/2 \le \tau N_j/2$ alters each step sum by at most $\tau N_j/2$, giving total additive error $\le \tau N_j$ over slots outside $E$. Applying this to $f \equiv 1$ gives prefix count $|\mathcal{Q}_j| \le (1+\tau) N_j |\mathcal{Q}_{j-1}|$, so $|\mathcal{Q}_{j-1}| / \prod_{i<j} N_i \le (1+\tau)^{j-1}$. Eliminating positions $j = \ell, \dots, 1$ backwards yields normalized error at most $\sum_{j=1}^\ell \tau (1+\tau)^{j-1} = (1+\tau)^\ell - 1 \le 2n\tau$ (as $\ell \le p \le n$ and $\tau \le 1/(10n)$). Since $N_j \cdot 2^{t(|F|+j-1)} w_{v_j} = r_{h_j}/M$, multiplying by $W(F) \prod_{j=1}^\ell (r_{h_j}/M)$ and summing over all valid $\mathcal{L}$ (including $\ell = 0$) gives
$$\left| \sum_{\text{completions } C' \text{ of } F} W(F \cup C') \mathbb{E}[f \mid F \cup C', s] - W(F) U(F) \mathbb{E}[f \mid F, s] \right| \le 2n\tau\, W(F) U(F).$$
Summing over $F$ gives $|Z(s) - Z^*(s; E)| \le 2n\tau Z^*(s; E)$ (from $f \equiv 1$), and dividing gives conditional expectation error at most $\frac{4n\tau}{1-2n\tau} \le 5n\tau$ for every $f \in \mathcal{U}$, every $s$, and every $|E| \le Q^2$.

**Success probability under $\nu$.** For the empty pin and $E = \emptyset$, every class has $\alpha = d \in I$, and $m/4 > tp + R$ ensures every choice satisfies (2). For each subset $B_{\mathrm{rep}} \subseteq [p]$, each assignment of types $d_i \in I$ to $i \in B_{\mathrm{rep}}$ yields a unique valid class list in increasing $(\alpha, \text{block}) = (d_i, i)$ order, giving deterministic mass $\sum M^{-|B_{\mathrm{rep}}|} = 1$, so under regularity the unnormalized clique weight on $B_{\mathrm{rep}}$ lies in $[1 - 2n\tau, 1 + 2n\tau]$. Thus the law of the represented block set is within TV $5n\tau = o(1)$ of $\mathrm{Unif}(2^{[p]})$, hence has size $\ge 5p/12$ (and in particular $\ge p/3$) with probability $1 - o(1)$. Since $\rho = 1/100 < 1/32 < 1/16$, Chernoff and a union bound over $\le p$ blocks give probability $\le p\exp(-\Omega(m)) = o(1)$ that any represented block suffers more than $m/32$ (or $m/16$) flips. This proves Part (1) of Lemma 1 (and the stronger $5p/12$, $m/32$ property needed for `T4`).

**Observation mechanism and posterior bounds.** Start with $E = \emptyset$. In each round (including the empty pin in every batch), for each submitted pin $s$, draw $Q = 2^{12S}$ independent fragments $F$ with probability $W(F)U(F; s, E)/Z^*(s; E)$, keeping $E$ fixed throughout the round. Announce all drawn fragments, their slot identities, words, types, and the induced subgraph with previously seen vertices; update $E$ only at round end. Since total pins $\le 2^{S/10}$ and each fragment has $\le p$ vertices, total seen vertices never exceed $2^{S/10} Q p < 2^{24S} = Q^2$. Estimate $Z^*(s; E)$ as $Z_0(s; E)/\hat{p}_0(s)$ where $\hat{p}_0(s)$ is the observed fraction of draws with $b = 0$ (arbitrary default if $0$); estimate $\nu(s)$ by $2^{-|s|} \hat{Z}^*(s)/\hat{Z}^*(\emptyset)$ and $\mathbb{E}_\nu[f \mid s]$ by the sample mean of $\mathbb{E}[f \mid F, s]$. Do not condition the mechanism on regularity or accuracy.

Fix independent observer coins, so pin batches are deterministic functions of the announced history $\mathcal{H}$. Two posterior bounds follow immediately from the likelihood structure:
1. **Fresh-tuple dominance:** At any round boundary given $\mathcal{H}$, let $f \ge 0$ be any nonnegative function summed over ordered tuples $\mathbf{v}$ of at most $p$ distinct occupied slots outside $E$ (depending on their types, words, internal edges, and edges to $E$). Its conditional expectation given $\mathcal{H}$ is at most twice its expectation under the original independent prior on slots outside $E$ (holding $E$'s data fixed). Indeed, the likelihood of $\mathcal{H}$ given $(\mathcal{G}_E, \mathcal{G}_{\mathrm{out}})$ is a function of $\mathcal{G}_E$ alone times $\prod_r Z^*(s_r; E_r)^{-1}$. Every denominator is monotonically nondecreasing when adding occupied vertices outside $E$ (existing cliques persist and new ones only add nonnegative terms). Conditioning on all data outside $E \cup \mathbf{v}$ and on edges between $\mathbf{v}$ and $[N_{\mathrm{slots}}]\setminus(E\cup\mathbf{v})$, the likelihood with $\mathbf{v}$ occupied is at most the likelihood with all slots of $\mathbf{v}$ empty. Since the prior probability that all slots of $\mathbf{v}$ are empty is at least $(1 - \sum_{d \in I} 2^{d-2m})^p \ge 1/2$, Bayes' rule gives factor $2$; integrating over the remaining data outside $E \cup \mathbf{v}$ preserves the bound.
2. **No extra edges:** Revealing fragments and their edges to earlier observed vertices sequentially within a round, whenever a vertex $v$ is first observed in a fragment $F$ and $u$ was observed earlier with $u \notin F$ (in a different block), no numerator revealed so far depends on the edge $e_{uv}$, and every denominator is nondecreasing in $\mathbf{1}[e_{uv}=1]$. Hence $\Pr[e_{uv} = 1 \mid \text{prior disclosures}] \le 2^{-t}$. By a union bound over at most $Q^4$ pairs, no such extra edge ever occurs except with probability $\le Q^4 2^{-t} = 2^{-52S} = o(1)$. On this event, ordering vertices in first-observation order (arbitrary ties within a fragment), every vertex $v$'s earlier neighbors lie inside its first fragment $F(v)$ and therefore form a clique. Hence there are at most $Q^2 + 1$ maximal seen cliques (each determined by its last vertex plus earlier neighbors, or $\emptyset$).

**Bounding the fresh part.** At a round boundary where no extra edge has occurred, fix a pin $s$ from the batch. For each seen clique $A_0 \subseteq E$ of size $a$, define
$$\beta_i(a) = 1 + \sum_{d, h : \alpha > ta + R} \frac{r_h}{M}, \qquad V(A_0) = W(A_0) \prod_{i \notin A_0} \beta_i(a),$$
where $i \notin A_0$ means block $i$ contains no member of $A_0$. Clearly $U(A_0) \le \prod_{i \notin A_0} \beta_i(a)$, since expanding $\prod_{i \notin A_0} \beta_i(a)$ chooses a subset of blocks outside $A_0$ and one class $(d, h)$ with $\alpha > ta + R$ per chosen block, and sorting each choice in increasing $(\alpha, \text{block})$ order establishes a bijection with the candidate lists for $U(A_0)$ whose entries all satisfy $\alpha > ta + R$. Conversely, under the independent per-block distribution proportional to $\beta_i(a)$, the probability that the sorted choice fails (2) is the probability that at least $j$ blocks (for some $j \ge 2$) satisfy $\alpha \in (ta + R, ta + R + t(j-1)]$. Per block this probability is at most $tj/M$ (since $\beta_i \ge 1$, $\sum_h r_h = 1$, and at most $t(j-1)$ integers $d$ fall in the interval for each $h$). Thus the failure probability is at most $\sum_{j=2}^p \binom{p}{j}(tj/M)^j \le \sum_{j=2}^p (ept/M)^j < 1/2$ (as $ept/M \le 500e/10^8 \ll 1/2$). Hence $\frac{1}{2}\prod_{i\notin A_0}\beta_i(a) \le U(A_0) \le \prod_{i\notin A_0}\beta_i(a)$, and $Z_0 \ge \frac{1}{2}\sum_{A_0} V(A_0)$. Also $1 \le \beta_i(a) \le 2$ and $|\beta_i(a) - \beta_i(a')| \le t|a-a'|/M$.

For each seen clique $A_0$, choose a containing maximal seen clique $K_{\max}$, sort $K_{\max}$ by decreasing $w_v$ (fixed ties), write $W_\ell$ for the weight of its top $\ell$, and let $j = j(A_0)$ be the number of top-$a$ members omitted by $A_0$. Notice $a + j \le |K_{\max}|$, and for each $j$ there are at most $(Q^2+1)(p+1)p^{2j}$ choices of $A_0$. Clearly $W(A_0) \le W_a$. Moreover, $\binom{a-j}{2} + \binom{a+j}{2} - 2\binom{a}{2} = j^2$ and $\prod_{v \in A_0} w_v \le (\prod_{i=1}^{a-j} w_i)(\prod_{i=a+1}^{a+j} w_i)$, so $W(A_0) W_a \le 2^{-tj^2} W_{a-j} W_{a+j}$. Passing from $W$ to $V$ changes membership status on at most $2j$ blocks (factor $2^{2j}$) and shifts $\beta_i$ on unchanged blocks by at most $\exp(O(ptj/M)) = 2^{O(j)}$. Hence $V(A_0) \le 2^{2j} V(K_a)$ and $V(A_0) V(K_a) \le 2^{-tj^2 + O(j)} (\max_A V(A))^2$. Multiplying and taking square roots yields
$$V(A_0) \le \max_A V(A) \cdot 2^{-tj^2/2 + O(j)}. \tag{3}$$
Since $t = 100S$, $Q^2 = 2^{24S}$, and $p \le n \le 2^L$ with $S = AL^2$, summing over $A_0$ gives $\sum_{A_0} V(A_0) e^{j(A_0)} \le 2 \sum_A V(A)$.

For each $A_0$, exclude fresh vertices with $\alpha < ta - H_j$ where $H_j = 40S + 10jL$. By fresh-tuple dominance, the expected number of excluded fresh vertices linked to all of $A_0$ is at most $2 \sum_{i \notin A_0} \sum_{h=0}^{k_i} \sum_{d: \alpha < ta - H_j} 2^{\alpha - ta} \le 4p(m+1)2^{-H_j}$. Union bounding over all $A_0$ gives probability at most $\sum_j (Q^2+1)(p+1)p^{2j} \cdot 4p(m+1)2^{-40S-10jL} \le 2^{-10S}$.

Now bound the expected fragment mass retaining only nonexcluded fresh vertices. For fixed $A_0$ and $b \ge 1$, every fresh $v \in B$ satisfies $ta - H_j \le \alpha(v) \le t(a+b-1)+R$, and $U(F) \le \prod_{i \notin A_0} \beta_i(a)$. By fresh-tuple dominance (all $2^t$ edge factors and $2^\alpha$ expected-count factors cancel identically):
$$\mathbb{E}[\mathrm{mass}_{\mathrm{ret}}(A_0, b) \mid \mathcal{H}] \le 2 V(A_0) \binom{p}{b} \left(\frac{R + tb + H_j + 3}{M}\right)^b.$$
Using $\binom{p}{b} \le (ep/b)^b$ and $p/M \le 5/(10^8 S)$, we have
$$\frac{ep}{M}\left(\frac{R + H_j + 3}{b} + t\right) \le \frac{5e}{10^8 S}\left(241S + \frac{10jL}{b}\right) \le 2^{-8}\left(1 + \frac{j}{b}\right),$$
so the $b$-factor is at most $2^{-8b} e^j$. Summing over $A_0$ gives $\mathbb{E}[\mathrm{mass}_{\mathrm{ret}}(b) \mid \mathcal{H}] \le 4 \cdot 2^{-8b} \sum_A V(A) \le 8 \cdot 2^{-8b} Z_0$. Summing over $b \ge 1$ gives $\mathbb{E}[Z^*_{\mathrm{ret}}/Z_0 \mid \mathcal{H}] \le 2$, and over $b \ge D = 20S$ gives $\mathbb{E}[\mathrm{mass}_{\mathrm{ret}}(b \ge D)/Z_0 \mid \mathcal{H}] \le 9 \cdot 2^{-160S}$. By Markov's inequality, except with conditional probability $O(2^{-S})$, both
$$Z^*(s; E)/Z_0(s; E) \le 2^S \qquad \text{and} \qquad \Pr[b \ge D \mid s, E] \le 2^{-20S}$$
hold for $s$. Union bounding over at most $2^{S/10}$ pins yields simultaneous validity with probability $1 - o(1)$.

On this event, each draw has probability $\le 2^{-20S}$ of $b \ge D$, so over all $\le Q 2^{S/10} = 2^{12.1S}$ draws, no draw has $b \ge D$ with probability $1 - o(1)$. Furthermore, $p_0 = Z_0/Z^* \ge 2^{-S}$, so Hoeffding on $Q = 2^{12S}$ i.i.d. draws gives $|\hat{p}_0 - p_0| \le 2^{-2S} \le 2^{-S} p_0$ except with probability $2\exp(-2 \cdot 2^{8S})$, and sample-mean error $\le 2^{-S}$ for every $f \in \mathcal{U}$ except with probability $2\exp(-\frac{1}{2} 2^{10S})$. Since $2^{8S} \gg \mathrm{poly}(n)$, union bounding over all pins and all $f \in \mathcal{U}$ succeeds with probability $1 - o(1)$. Combining with regularity ($|Z/Z^* - 1| \le 2n\cdot 2^{-4S}$, conditional test error $\le 5n\cdot 2^{-4S}$) yields relative error $\le 5 \cdot 2^{-S} < \varepsilon$ for $\nu(s)$ and additive error $\le 2 \cdot 2^{-S} < \varepsilon$ for $\mathbb{E}_\nu[f \mid s]$.

Finally, whenever no extra edge occurs and every draw has $b < D$, any seen clique $C$'s newly added vertices in a given round must all lie inside $F(v) \setminus E$ for the last-observed vertex $v$ of $C$ in that round, which has size $< D$. Thus after $\lfloor p/(10D) \rfloor$ rounds, every seen clique has size $< p/10 < p/3$. At termination, conditioned on the final history and observer coins (which fix the observer's output $x^*$), fresh-tuple dominance bounds the probability that *any* fresh occupied vertex has its word within Hamming distance $m/16$ of its block in $x^*$ by
$$2p \sum_{d \in I} 2^{d-m} \sum_{h \le m/16} \binom{m}{h} \le 2pm \cdot 2^{m(H_2(1/16) - 1/2)} = o(1),$$
since $H_2(1/16) < 1/2$ and $m = \Omega(\sqrt{nS})$. Hence $x^*$ cannot match a clique of size $p/3$ with probability $1 - o(1)$. $\square$

---

### 4.3 Proof of `T1` (Transfer to exact batched counts and finite rational priors)

Fix $c > 0$. To cover two counting queries per conditional-marginal query across at most $\lfloor p/(10D)\rfloor \le n$ rounds plus an initial empty pin, set $q = \lceil n^{c+2} \rceil$. Let $d, K$ be given by `T2` uniformly for up to $q$ rows and $\rho = 1/100$, so $d = O_c(\log n)$ and $K = 2^{O_c(\log^2 n)}$. Let $J$ be the set of all $B$ overwrites of at most $d$ bits (including the identity $u_0 = (\emptyset, \emptyset)$); note $B \le (2n+1)^d = 2^{O_c(\log^2 n)}$. Choose the fixed integer $A = A(c)$ in Section 4.2 large enough that for all sufficiently large $n$,
$$B,\; K,\; \rho^{-d},\; n^4,\; q \le 2^{S/100}.$$
Then the round cap $\lfloor p/(10D) \rfloor \ge \lfloor a_c \sqrt{n} / \log_2^3 n \rfloor$ for a constant $a_c > 0$.

#### Randomizing a single genuine distribution

Conditional on $\mathcal{G}$, define the unnormalized random linear functional
$$\lambda(g) = \nu(g) + \eta \sum_{u \in J} G_u\, \nu(g[u]), \qquad \eta = \frac{1}{n^4 B \rho^{-d}},$$
where $G_u \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, 1)$. By a union bound, $\max_{u \in J} |G_u| \le n$ fails with probability $\le 2B e^{-n^2/2} = o(1)$. On this event, for every $x \in \{0,1\}^n$,
$$|\lambda(x) - \nu(x)| \le \eta B n \rho^{-d} \nu(x) = n^{-3} \nu(x),$$
so $\lambda$ is strictly positive on every $x \in \{0,1\}^n$, $\lambda(\mathbf{1}) \in [1-n^{-3}, 1+n^{-3}]$, and the normalized distribution $\mu = \lambda/\lambda(\mathbf{1})$ satisfies $|\mu(x)/\nu(x) - 1| \le 3n^{-3}$ pointwise (hence $\mathrm{TV}(\mu, \nu) \le 3n^{-3}$). On the $o(1)$ complement set $\mu = \nu$. We pass $\lambda(\mathbf{1})$ in the first batch so normalization costs no extra round, and extend any algorithm arbitrarily on off-model answers.

#### Approximating all resolved directions in a batch

At round $r$, list all external cylinder queries issued so far (with the empty pin $\mathbf{1}$ first) and maintain an ordered linearly independent basis $f = (f_1, \dots, f_m)$ ($m \le q$), keeping the previous round's basis as a prefix. All dependent cylinder answers follow by exact linear identities.

Define $r_u(g) = \nu(g[u])$ on $\mathrm{span}(f)$ for each $u \in J$. We use one internal batch of Lemma 1 to fit linear functionals $\hat{r}_u$ on $\mathrm{span}(f)$ (with entries $|\hat{r}_u(f_j)| \le 1$) satisfying simultaneously
$$|\hat{r}_u(g) - r_u(g)| \le 2^{-S/3} N_d(g) \qquad \forall g \in \mathrm{span}(f),\; \forall u \in J \tag{4}$$
whenever the mechanism's estimates are $\varepsilon$-accurate.

Take a coefficient grid $\mathcal{G}_{\mathrm{grid}} \subset [-1, 1]^m$ of mesh $2^{-n^b}$ ($b$ a large fixed integer depending on $c$). For each $u \in J$, discard basis rows $f_j$ for which $f_j[u] \equiv 0$; the remaining cylinder list is independent of the coefficient vector $a$, and its `T2` envelope cylinder list $\mathcal{C}_u$ has size $\le K$ (independent of $a$ and $\nu$). Submit $\bigcup_{u \in J} \mathcal{C}_u$ (at most $BK \le 2^{S/50}$ pins) plus the empty pin in one internal batch. Across all $\le n$ rounds, total internal pins are at most $n(2^{S/50}+1) \ll 2^{S/10}$.

For each grid point $a \in \mathcal{G}_{\mathrm{grid}}$ ($g = a \cdot f$) and each $u \in J$, put $h = g[u]$ and let $P_h = \sum_{C \in \mathcal{C}_u} \alpha_C \mathbf{1}_C$ be its `T2` envelope. Define the test $\phi_{a,u}(y) = h(y)/P_h(y)$ ($0$ if $P_h(y) = 0$); then $|\phi_{a,u}| \le 1$ and $\phi_{a,u}$ does not depend on $\nu$. The universe $\mathcal{U}$ over all basis lists ($\le (3^n+1)^{q+1}$), grid points ($\le (2^{n^b+1}+1)^q$), and overwrites ($B$) has size $\exp(\mathrm{poly}(n))$. On the accuracy event of Lemma 1, $\hat{\nu}(h) := \sum_{C \in \mathcal{C}_u} \alpha_C \hat{\nu}(C) \hat{E}_C[\phi_{a,u} \mid C]$ satisfies
$$|\hat{\nu}(h) - \nu(h)| \le \big(\varepsilon + (1+\varepsilon)\varepsilon\big)\sum_{C \in \mathcal{C}_u} \alpha_C \nu(C) \le 3\varepsilon \nu(P_h),$$
and $\hat{\nu}(P_h) := \sum \alpha_C \hat{\nu}(C) = (1 \pm \varepsilon)\nu(P_h)$. By `T2`, $\nu(P_h) \le K \nu(|h|) \le K \rho^{-d} \nu(|g|) \le K^2 \rho^{-d} N_d(g)$.

Deterministically select $\hat{r}_u$ with entries in $[-1, 1]$ satisfying $|\hat{r}_u(a \cdot f) - \hat{\nu}((a \cdot f)[u])| \le 5\varepsilon \hat{\nu}(P_{(a\cdot f)[u]})$ for all $a \in \mathcal{G}_{\mathrm{grid}}$ (arbitrary default if infeasible). Because $r_u(f_j) \in [0, 1]$ and $3\varepsilon/(1-\varepsilon) \le 5\varepsilon$, the true $r_u$ is feasible on the accuracy event. By the triangle inequality, on $\mathcal{G}_{\mathrm{grid}}$,
$$|\hat{r}_u(g) - r_u(g)| \le (5(1+\varepsilon) + 3)\varepsilon \nu(P_h) \le 12\varepsilon K^2 \rho^{-d} N_d(g).$$
For any $a \in \mathbb{R}^m$ with $\|a\|_\infty = 1$, linear independence of $f_1, \dots, f_m$ gives an invertible $m \times m$ evaluation submatrix $M_0 \in \{0,1\}^{m \times m}$ with $|\det M_0| \ge 1$. Cramer's rule and the Leibniz expansion yield $1 = \|a\|_\infty \le m! \|g\|_\infty \le q! \|g\|_\infty$. By $\rho$-smoothness, $\nu(x) \ge \rho^n$ for all $x$, so `T2` gives $N_d(g) \ge \rho^n/(K q!)$. Rounding $a$ to a grid point $\tilde{a}$ changes $N_d$, $r_u$, and $\hat{r}_u$ by at most $q 2^{-n^b}$. Choosing $b$ so $n^b > n\log_2(1/\rho) + \log_2(K q!) + 2S$ yields $q 2^{-n^b} \le 2^{-S} N_d(g)$, and since $12\varepsilon K^2 \rho^{-d} \le 12 \cdot 2^{-0.47S} \ll 2^{-S/3}$, (4) follows for $\|a\|_\infty = 1$ and hence for all $g \in \mathrm{span}(f)$ by homogeneity.

#### Adaptive Gaussian comparison

For any fixed basis list $f$, conditional on $\mathcal{G}$, $\lambda(f)$ is multivariate Gaussian with mean $m_0$ ($m_0^\top a = r_{u_0}(g)$) and covariance $\Sigma$ ($a^\top \Sigma a = \eta^2 \sum_{u \in J} r_u(g)^2$). Note $\Sigma \succ 0$ by `T2` (if $a^\top \Sigma a = 0$ then $N_d(g) = 0 \implies \|g\|_\nu = 0 \implies g \equiv 0 \implies a = 0$). Form $(\hat{m}_0, \hat{\Sigma})$ using $\hat{r}_u$. Since $\sigma(a) := \sqrt{a^\top \Sigma a} \ge \eta N_d(g)$, (4) implies:
- $\|\Sigma^{-1/2}(\hat{m}_0 - m_0)\|_2 \le \frac{2^{-S/3}}{\eta} = 2^{-S/3} n^4 B \rho^{-d} \le 2^{-0.303 S} \le \gamma := 2^{-S/4}$;
- $|\sqrt{a^\top \hat{\Sigma} a} - \sigma(a)| \le \sqrt{B} 2^{-S/3} \sigma(a)$, so $\|\Sigma^{-1/2}\hat{\Sigma}\Sigma^{-1/2} - I\|_{\mathrm{op}} \le \gamma$ (and in particular $\hat{\Sigma} \succ 0$).

Take the lower-triangular Cholesky whitening $\Sigma = L L^\top$. It maps the old prefix $x_1$ bijectively to $y = L_{11}^{-1}(x_1 - m_{0,1})$ and the new batch $x_2$ (given $x_1$) invertibly to $z_2$. In whitened coordinates the true law is $\mathcal{N}(0, I)$, while the fitted joint law has mean $(v, w)$ ($\|(v, w)\|_2 \le \gamma$) and covariance $\begin{pmatrix} X & Y \\ Y^\top & Z \end{pmatrix}$ within $\gamma$ of $I$ in operator norm. Thus $\|X^{-1}\|_{\mathrm{op}} \le 2$, the fitted conditional mean $\mu_c = w + Y^\top X^{-1}(y - v)$ has $\|\mu_c\|_2 \le 4\gamma(1 + \|y\|_2)$, and the fitted conditional covariance $\Sigma_c = Z - Y^\top X^{-1} Y$ satisfies $\|\Sigma_c - I\|_{\mathrm{op}} \le 3\gamma$. Since $\ln(1+u) \le u$ implies $\frac{1}{1+u} - 1 + \ln(1+u) \le \frac{u^2}{1+u}$, each eigenvalue of $\Sigma_c$ contributes $O(\gamma^2)$ to $\mathrm{KL}(\mathcal{N}(0, I) \| \mathcal{N}(\mu_c, \Sigma_c))$, giving total KL $O(\gamma^2(q + (1+\|y\|_2)^2))$. By Pinsker's inequality,
$$\mathrm{TV}\big(P(x_2 \mid x_1),\; \hat{P}(x_2 \mid x_1)\big) = O\big(\gamma(\sqrt{q} + 1 + \|y\|_2)\big).$$
In the true Gaussian experiment, for every fixed basis list and prefix, $\|y\|_2^2 \sim \chi^2_{p_1}$ ($p_1 \le q$), so a $\chi^2$ tail bound and union bound over at most $(3^n+1)^{q+1}$ lists ensure $\max \|y\|_2 \le n^{c+3}$ simultaneously with probability $1 - o(1)$.

Couple the true adaptive transcript process (sampling new values from the true conditional law of $\lambda(f)$ given previous answers) with the simulated process (first running the internal observation batch of Lemma 1 given the previous history, then computing $(\hat{m}_0, \hat{\Sigma})$, then sampling new external values from $\hat{P}(x_2 \mid x_1)$) sequentially using maximal couplings at each round, conditional on $\mathcal{G}$ and shared algorithm coins. The true marginal is unaffected by the auxiliary observation history, and the simulated marginal uses only its own history and independent randomness (so Lemma 1 applies with the sampled external answers folded into the observer's coins). Prior to the first mismatch or failure of either good event, each round's mismatch probability is $O(\gamma \cdot \mathrm{poly}(n))$; summing over $\le n$ rounds yields total mismatch probability $o(1)$. Hence for any measurable algorithm, $\Pr_{\text{true}}[\text{output successful}] \le \Pr_{\text{sim}}[\text{output successful}] + o(1) = o(1)$.

#### Finite rational lattice discretization (eliminating measurability assumptions)

For fixed $n$, there are only finitely many ordered linearly independent query lists $T \in \{0,1\}^{m \times 2^n}$ ($m \le q+1$, first row $\mathbf{1}$) and finitely many graphs $\mathcal{G}$. Given each $\mathcal{G}$, add independent $\mathcal{N}(0, \sigma_0^2)$ noise to every atom of $\lambda \in \mathbb{R}^{2^n}$, obtaining a strictly positive smooth density $f_{\sigma_0}$ on $\mathbb{R}^{2^n}$. Since each $T\lambda$ is already nondegenerate Gaussian, taking $\sigma_0 = \sigma_0(n, c)$ sufficiently small changes the law of $T\lambda$ by at most $\delta_n$ in TV uniformly over all $T$ and $\mathcal{G}$.

Next, for small rational $h > 0$, sample $X_{\mathrm{lat}}$ on the lattice $h \mathbb{Z}^{2^n}$ with mass proportional to $f_{\sigma_0}(x)$. For each $T$, the image lattice $T(\mathbb{Z}^{2^n}) \subseteq \mathbb{Z}^m$ admits a lower-triangular $\mathbb{Z}$-basis $B_{\mathrm{img}} = [b_1, \dots, b_m]$ with diagonal entries $a_i > 0$ (take $b_i$ with minimal positive $i$-th coordinate among image vectors vanishing on coordinates $1, \dots, i-1$). Lifting $b_i$ to $u_i \in \mathbb{Z}^{2^n}$ ($Tu_i = b_i$) and appending a $\mathbb{Z}$-basis of the saturated kernel $\ker(T) \cap \mathbb{Z}^{2^n}$ produces a unimodular basis of $\mathbb{Z}^{2^n}$, in which $f_{\sigma_0}$ becomes $F(v, w)$ with $dv\,dw = dx$ and $dy = (\prod_{i=1}^m a_i)\,dv$. Because $B_{\mathrm{img}}$ is lower triangular, rounding each coordinate $y_i$ of a continuous draw $y = T x$ sequentially down to the nearest compatible value in $h \cdot T(\mathbb{Z}^{2^n})$ depends only on $T_{\le i}$ and $(y_1, \dots, y_i)$—never on future rows—and has rounding cell $[\tilde{y}_1, \tilde{y}_1 + h a_1) \times \dots \times [\tilde{y}_m, \tilde{y}_m + h a_m)$ of volume $h^m \prod a_i$. By Gaussian Riemann sums and compact exhaustion, both the rounded continuous draw and $T X_{\mathrm{lat}}$ assign probability asymptotic locally uniformly to $h^m \int F(\tilde{v}, w)\,dw$, so for $h = h(n, c, \sigma_0)$ sufficiently small, $\mathrm{TV}(\tilde{Y}_T^{\mathrm{round}}, T X_{\mathrm{lat}}) \le \delta_n$ uniformly over all $T$ and $\mathcal{G}$.

Finally, truncate $h \mathbb{Z}^{2^n}$ to a large box $[-R_0, R_0]^{2^n} \cap h\mathbb{Z}^{2^n}$ (tail mass $\le 1/n$), and let $G_{\mathrm{strict}} \subset \mathbb{R}^{2^n}$ be the open event that every atom $x > 0$, total mass $\sum x \in (1/2, 2)$, and pointwise density ratio $|(x/\sum x)/\nu - 1| < n^{-2}$ (plus positivity of $K_b^{-1} x$ in `T3`). On the good Gaussian event, $\lambda$ lies in $G_{\mathrm{strict}}$ with strict margin; by weak convergence as $\sigma_0 \to 0$, $h \to 0$, $R_0 \to \infty$, landing outside $G_{\mathrm{strict}}$ has probability $o(1)$. Replacing outcomes outside $G_{\mathrm{strict}}$ by $\mathrm{Unif}(\{0,1\}^n)$ produces a **finite-support** prior of **rational full-support** distributions $\mu$ on $\{0,1\}^n$.

For any (possibly non-measurable) randomized algorithm $\mathrm{ALG}$ and any fixed coin sequence $\omega$, define $\widetilde{\mathrm{ALG}}(\omega)$ to apply the prefix-compatible lower-triangular rounding to real oracle answers before feeding them to $\mathrm{ALG}(\omega)$ (and answering dependent queries by exact linearity). Because $\widetilde{\mathrm{ALG}}(\omega)$ depends only on countably many rounded values, it is automatically measurable. Choosing $\delta_n$ so $|\mathcal{T}|\delta_n \le 1/n$ and summing over all possible realized basis lists $T \in \mathcal{T}$:
$$\Pr_{\mu}[\mathrm{ALG}(\omega) \text{ succeeds}] \le \Pr_{\text{lat}}[\mathrm{ALG}(\omega) \text{ succeeds}] + o(1) \le \Pr_{\text{noisy-cont}}[\widetilde{\mathrm{ALG}}(\omega) \text{ succeeds}] + \frac{1}{n} + o(1) \le \Pr_{\lambda}[\widetilde{\mathrm{ALG}}(\omega) \text{ succeeds}] + \frac{2}{n} + o(1) = o(1),$$
uniformly in $\omega$ and $\mathrm{ALG}$. Since $\mu(\text{succ}_{\mathcal{G}}) \ge \nu(\text{succ}_{\mathcal{G}}) - n^{-2}$ on $G_{\mathrm{strict}}$ (all but $o(1)$ prior mass), we have $\mathbb{E}[\mu(\text{succ}_{\mathcal{G}})] \ge \mathbb{E}[\nu(\text{succ}_{\mathcal{G}})] - n^{-2} - o(1) = 1 - o(1)$; averaging over $\omega$ gives $\mathbb{E}_\mu[\mathrm{TV}(\mathrm{ALG}^\mu, \mu)] = 1 - o(1)$. Hence for each $\mathrm{ALG}$ some fixed $\mu$ in the prior satisfies $\mathrm{TV}(\mathrm{ALG}^\mu, \mu) > 1/10$. For Branch B, truncating any $O(n^{1/2-\delta})$-round sampler (halting with probability $\ge 0.99$) at the `T1` round cap alters its output law by at most $0.01$ on every instance for large $n$. Since the truncated sampler suffers average total-variation error $1 - o(1)$, some fixed $\mu$ in the prior gives error $> 0.11$, contradicting total-variation error $\le 0.10$ for the untruncated sampler. This completes `T1`. $\square$

---

### 4.4 Proof of `T3` (Weak-bias, superpolynomial-query, and independent-noise tradeoff)

Let $0 < z = z(n) \le 1/2$, $N = N(n) \ge 1$, and $L = \lceil \log_2(n(N+1)) \rceil$, assuming $z\sqrt{n}/L^3 \to \infty$. Put $\theta = z/2 \in (0, 1/4]$, actual flip rate $\rho = 1/2 - \theta \in [1/4, 1/2)$, and use the uniform smoothness lower bound $\rho_0 = 1/4$ throughout `T2` and Section 4.3. Set $S = A L^2$ with a universal large integer $A$, keep $t = R = 100S$, $D = 20S$, $Q = 2^{12S}$, and take
$$m = \lceil 10000 \sqrt{nS}/\theta \rceil, \qquad p = \lfloor n/m \rfloor, \qquad I = \{\lceil \theta^2 m/8 \rceil, \dots, \lfloor \theta^2 m/4 \rfloor\}.$$
Because $z\sqrt{n}/L^3 \to \infty$ and $z \le 1/2$:
- $m/n \sim \frac{20000\sqrt{A}}{(z\sqrt{n}/L^3)L^2} \to 0$, so $p \to \infty$;
- $\theta^2 m \sim 5000\sqrt{A}(z\sqrt{n}/L^3)L^4 \gg S$;
- $L^3 = o(\sqrt{n})$, so $S = A L^2 = o(n^{1/3})$, ensuring $B e^{-n^2/2} = o(1)$;
- $M \ge \theta^2 m / 10$, $p/M \le 10/(10^8 S)$, and $\theta^2 m/8 > tp + R$.
- Round cap: $\lfloor p/(10D) \rfloor \sim \frac{\theta\sqrt{n}}{2{,}000{,}000\, S^{3/2}} \ge \lfloor a z\sqrt{n}/L^3 \rfloor$ for a universal constant $a > 0$.

In Lemma 1, the union bound for $U(A_0)$ and the retained $b$-mass bound still satisfy $ept/M \le 1000e/10^8 \ll 1/2$ and $\frac{ep}{M}(241S + 10jL/b) \le 2^{-8}(1 + j/b)$. Replace the success radius $m/16$ by $(1/2 - \theta/2)m$: by Hoeffding, a represented word exceeds this radius with probability $\le \exp(-\theta^2 m/2)$ (times $p$ is $o(1)$), and a fresh uniform word lands inside this radius with probability $\le \exp(-\theta^2 m/2)$ (times $2p\sum_{d\in I} 2^d \le 4p 2^{\theta^2 m/4}$ is $o(1)$, since $\frac{\ln 2}{4} - \frac{1}{2} < -0.32$).

Set $q = 2nN + 1$ (covering $N$ conditional-marginal queries or linear cylinder-sum queries with at most $N$ total constituent terms per round, plus the empty pin). Then $\log_2(n+q) = O(L)$, so `T2` yields $d = O(L)$, $K = 2^{O(L^2)}$, $B = (2n+1)^d = 2^{O(L^2)}$, and $4^d = 2^{O(L)}$. Moreover, since $z\sqrt{n}/L^3 \to \infty$ implies $\theta \ge n^{-1/2}$ eventually, we also have $\theta^{-d} \le 2^{O(L \log n)} = 2^{O(L^2)}$. Choosing universal $A$ sufficiently large ensures $B, K, 4^d, \theta^{-d}, n^4, q \le 2^{S/100}$. Use grid mesh $2^{-(n+q)^4}$ and prefix norm cutoff $(n+q)^3$; since $\log_2(\text{test universe}) = \mathrm{poly}(n+q) = 2^{O(L)} \ll 2^{8S}$, $\log_2(\text{list count}) = O(nq) \ll (n+q)^6$, and $(n+q)^3 = 2^{O(L)} = 2^{o(S)}$, all union bounds and TV sums still tend to $0$.

**Property (a) (conditional bias):** Under $\nu$, conditional on the emitted clique $C$ and any pin $X_T = s$, every unpinned bit $i \notin T$ has conditional probability $1/2$ or $1/2 \pm \theta$. Averaging over the posterior of $C$ gives $|\Pr_\nu[X_i = 1 \mid X_T = s] - 1/2| \le \theta$. For any $\mu$ satisfying the pointwise density-ratio condition $|\mu(x)/\nu(x) - 1| \le n^{-2}$ (enforced in $G_{\mathrm{strict}}$), every conditional probability shifts by at most $\frac{2n^{-2}}{1-n^{-2}} \le 3n^{-2} \le \theta$ (since $\theta \ge n^{-1/2}$), so $|\Pr_\mu[X_i = 1 \mid X_T = s] - 1/2| \le 2\theta = z$.

**Property (b) (exact independent-noise representation):** Put $b = 1/2 - z \in [0, 1/2)$ and let $\xi$ be the law of the emitted string before $\rho$-flips. Because $b(3/4) + (1-b)(1/4) = 1/2 - z/2 = \rho$, we have $\nu = K_b \tau$ where $\tau = K_{1/4}\xi$ is $1/4$-smooth. For each overwrite $u = (T, s)$, the measure $\nu_u$ defined by $\nu_u(g) = \nu(g[u])$ equals $\delta_s^{(T)} \otimes \nu_{T^c}$. Since $K_b$ is a product operator,
$$K_b^{-1} \nu_u = \big((K_b^{(T)})^{-1} \delta_s^{(T)}\big) \otimes \tau_{T^c}.$$
Each single-bit inverse matrix $\frac{1}{1-2b}\begin{pmatrix} 1-b & -b \\ -b & 1-b \end{pmatrix}$ has entries bounded in magnitude by $\frac{1}{1-2b}$. Since $\tau$ is $1/4$-smooth, $\tau_{T^c}(x_{T^c}) \le 4^{|T|} \tau(x)$, so pointwise
$$|(K_b^{-1} \nu_u)(x)| \le \left(\frac{4}{1-2b}\right)^{|T|} \tau(x) = \theta^{-|T|} \tau(x).$$
Setting $\eta = 1/(n^4 B \theta^{-d})$ in Section 4.3 preserves $1/\eta \le 2^{3S/100}$ and ensures that on the good Gaussian event, $K_b^{-1}\lambda$ has density within $n^{-3}$ of $1$ relative to $\tau$. Since $K_b$ preserves total mass, normalizing gives a genuine full-support input law whose $K_b$-image is $\mu$ (and on the exceptional event $\tau$ works directly). In the finite rational lattice step, requiring $K_b^{-1} x > 0$ pointwise inside $G_{\mathrm{strict}}$ ensures every retained rational target $\mu$ lies in the image of $K_b$ (with rational preimage whenever $z$ is rational), while outcomes outside $G_{\mathrm{strict}}$ are replaced by $\mathrm{Unif}(\{0,1\}^n)$ (which has zero conditional bias and satisfies $\mathrm{Unif}(\{0,1\}^n) = K_b \mathrm{Unif}(\{0,1\}^n)$). This proves `T3`. $\square$

---

### 4.5 Proof of `T4` (Robust linear Hamming separation)

In the `T1` setting, as noted in the proof of Lemma 1, under $\nu$ the represented clique covers at least $5p/12$ blocks with probability $1 - o(1)$, and each block experiences at most $m/32$ flips with probability $1 - o(1)$ (as $\rho = 1/100 < 1/32$). By total-variation closeness $\mathrm{TV}(\mu, \nu) \le n^{-2}$ for all but $o(1)$ prior mass (outcomes outside $G_{\mathrm{strict}}$, replaced by $\mathrm{Unif}(\{0,1\}^n)$, contribute $o(1)$), a target draw $X \sim \mu$ satisfies this event with probability $1 - o(1)$ on average over $\mu$. Any string $x'$ with $d_H(x', X) \le n/1000$ can differ from $X$ by more than $m/32$ bits in strictly fewer than $\frac{n/1000}{m/32} = \frac{32n}{1000m} < p/12$ blocks (since $32/1000 < 1/12$ and $p \to \infty$), and therefore lies within $m/16$ bits of the clique on more than $5p/12 - p/12 = p/3$ blocks—making $x'$ **successful**. Because $\Pr[X_{\mathrm{ALG}} \text{ successful}] = o(1)$ on average over $\mu$, every coupling (even depending arbitrarily on $\mu$) satisfies $\Pr[d_H(X_{\mathrm{ALG}}, X) > n/1000] = 1 - o(1)$ on average over $\mu$.

In the `T3` setting, replace $m/32$ by $(1/2 - 3\theta/4)m$ for the target draw (Hoeffding failure $\le p\exp(-\theta^2 m/8) = o(1)$, again using $\mathrm{TV}(\mu, \nu) \le n^{-2}$ for all but $o(1)$ prior mass) and allow $\theta m/4$ changes per block to reach the success radius $(1/2 - \theta/2)m$. If $d_H(x', X) \le \theta n/1000 = zn/2000$, fewer than $\frac{\theta n/1000}{\theta m/4} = \frac{4n}{1000m} < p/12$ blocks change by more than $\theta m/4$, forcing $x'$ to be successful. Again $\Pr[d_H(X_{\mathrm{ALG}}, X) > zn/2000] = 1 - o(1)$ on average. $\square$

---

## 5. Limitations and Open Questions

1. **Exact polylogarithmic exponent.** `T1` establishes $\Omega(\sqrt{n}/\log_2^3 n)$ while Anari et al. (STOC 2026) achieve $O(\sqrt{n}\log^3 n)$ expected rounds (for $q = 2$). Closing the remaining $\mathrm{polylog}(n)$ gap is open.
2. **Exact-uniform perturbation barrier.** Our logarithmic overwrite degree $d = O(\log q)$ in `T2` is tight for uniform directional guarantees of the Gaussian perturbation method: parity on $k$ bits has zero expectation under every overwrite of $< k$ bits, and any centered Gaussian density perturbation $H$ on $\mathrm{Unif}(\{0,1\}^n)$ keeping $1 + H \ge 0$ with probability $\ge 0.99$ has point variance $O(1)$, so by Parseval $\sum_{|T|=k} \mathbb{E}[\hat{H}(T)^2] \le O(1)$ and some $k$-parity direction has standard deviation $\le O(\binom{n}{k}^{-1/2})$.
3. **No Lean 4 formalization.** The proofs of `T1`–`T4` are analytical; `verification/identities.py` checks only finite algebraic and combinatorial identities.
4. **Provisional priority.** Literature coverage is based on targeted searches through `2027-01-01`. An unpublished or unindexed concurrent proof could affect priority.

---

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

This package was developed and refined in the Scienceworks research archive from an automated analytical derivation and subsequent mathematical audit and packaging pass (exact finite-support lattice truncation, pointwise density-ratio enforcement in `T3`, and expanded exact identity checks in `verification/identities.py`). At staging time, `review_status` is `unreviewed`; independent cross-family challenge verification and automated importance gating are pending prior to public release. No external reproduction or formal peer review has been performed.

All claims `T1`–`T4` are supported by complete analytical proofs in Section 4. Claims `T1`–`T3` additionally cite exact finite checks executed by `python3 verification/identities.py` (Python 3 standard library only), confirming `394` projection classes, `92` coupled-sweep states, `2800` unique fragment splits, `81` inverse-channel cases, exact rational constant inequalities (including $16^{16} < 2^8 \cdot 15^{15}$), and a $2 \times 2$ Schur-complement identity.

### 6.2 References

1. N. Anari, R. Gao, and A. Rubinstein. *Parallel Sampling via Counting.* Proc. 56th Annual ACM Symposium on Theory of Computing (STOC 2024), pp. 537–548; `arXiv:2408.09442` (searched `2027-01-01`).
2. N. Anari, C. Baronio, CJ Chen, A. Haqi, F. Koehler, A. Li, and T.-D. Vuong. *Parallel Sampling via Autospeculation.* Proc. 58th Annual ACM Symposium on Theory of Computing (STOC 2026), pp. 1168–1179; `arXiv:2511.07869` (searched `2027-01-01`).
3. Y. Kou and Y. Wang. *Lower Bounds for Parallel Diffusion Sampling.* `arXiv:2610.09166` (2026; searched `2027-01-01`).
4. C.-L. Wen, W.-J. Liang, J. Lu, and Z.-C. Lin. *Serial Depth of Adaptive Parallel Sampling: Lower Bounds and Schedules for Masked Diffusion Models.* `arXiv:2608.25505` (2026; searched `2027-01-01`).
5. S. Chen and L. Wang. *Parallelism, critical windows, and separations among diffusion language models.* `arXiv:2609.20539` (2026; searched `2027-01-01`).
6. S. Chen, K. Cong, and J. Li. *Optimal Inference Schedules for Masked Diffusion Models.* `arXiv:2511.04647` (2025; searched `2027-01-01`).
