# Polylogarithmic-Degree Asymptotically GME Isotropic Quantum Networks via Chains of Cliques

## Abstract

We consider isotropic two-qudit network states $\sigma_d(G, p)$ in which every edge of a finite simple connected graph $G = (V, E)$ carries a copy of the isotropic state $\rho(p, d) = p|\Phi_d\rangle\langle\Phi_d| + (1-p)\mathbb{I}/d^2$. Answering the polylogarithmic-degree question raised by Lledó, Palazuelos, and de Vicente (arXiv:2411.12548), we construct an explicit chain of cliques $G(k, m)$—$k$ cliques $K_m$ with consecutive cliques joined by complete bipartite graphs $K_{m,m}$—and certify genuine multipartite entanglement (GME) via the average pair-fidelity witness and a per-pair LOCC repeater that performs hop-wise entanglement distillation before swapping. Using a self-contained, trace-preserving concatenated $[[5,1,3]]$ distillation protocol and an explicit qudit-to-qubit conversion map, we obtain a connected sequence $G_n = G(n+2, m(n+2))$ that is asymptotically genuinely multipartite entangled (AGME) in every local dimension $d \ge 2$ for all visibilities $p \ge p_0 = 3/\sqrt{10}$, with maximum degree $\delta_{\max}(G_n) = 3m(n+2) - 1 = O((\log |G_n|)^{\log_2 5})$. This self-contained theorem and its degree bound are formalized in Lean 4 (claims **T1** and **T2**) using only standard axioms. Replacing the concatenated code with the published trace-preserving LOCC distillation bound of arXiv:2411.12548 Eqs. (36)–(37) reduces the maximum degree to $O(\log |G_n|)$ (claim **T3**, analytical proof), matching the $o(\log N) \Rightarrow \mathrm{ABS}$ theorem of arXiv:2411.12548 up to constants. The main limitations are that this covers a single explicit family with very large constants (already $m(3) = 3127$), and that **T3** relies on a cited external distillation bound rather than a machine-checked derivation.

---

## 1. Problem, Prior Work, and Contribution

In the noisy quantum network model introduced by Lledó, Palazuelos, and de Vicente [1], every edge of a finite connected graph $G = (V, E)$ with $N = |V|$ vertices hosts a bipartite isotropic state $\rho(p, d)$ of local dimension $d \ge 2$ and visibility $p \in [0, 1]$, where each vertex represents one party holding one qudit per incident edge. A sequence of connected graphs $(G_n)$ with $|G_n| \to \infty$ is **asymptotically genuinely multipartite entangled (AGME)** in dimension $d$ if there exists $p_0 \in (1/(d+1), 1)$ such that $\sigma_d(G_n, p)$ is GME for all $p \in [p_0, 1]$ and all $n$. It is **asymptotically biseparable (ABS)** if there exists $p_0 \in (1/(d+1), 1)$ such that $\sigma_d(G_n, p)$ is biseparable for all $p \le p_0$ and all sufficiently large $n$.

Prior results establish the following boundary:

- **Low-degree impossibility ([1], Theorem 6.1):** If $\delta_{\max}(G_n) = o(\log |G_n|)$, then $(G_n)$ is ABS. Because AGME and ABS are mutually exclusive, every AGME sequence must satisfy $\limsup_n \delta_{\max}(G_n)/\log |G_n| > 0$.
- **Fractional-power constructions ([1], Theorem 7.2):** Regular AGME sequences exist with $\delta_{\max}(G_n) = O(|G_n|^\alpha)$ for every $\alpha \in (0, 1]$.
- **Unbounded-diameter constructions ([1], Theorem 7.4 and Lemma 7.3, Eqs. (137)–(140)):** A chain of $f(n)$ cliques $K_n$ joined by perfect matchings has $|G_n| = n f(n)$ and $\delta_{\max} = n + 1$. Its certification requires $(2^{f(n)-1} - 1) g(n) \to 0$ with $g(n) = \mathrm{BSA}(\rho(p,d)^{\otimes n})$. Since $\mathrm{BSA}(\rho(p,d)^{\otimes n}) \ge \mathrm{BSA}(\rho(p,d))^n = (((d+1)/d)(1-p))^n$ (by Eq. (10) of [1]), that union bound forces $f(n) \le n \log_2(d/((d+1)(1-p))) + O(1)$, so $|G_n| = O(n^2)$ and $\delta_{\max} = \Omega(|G_n|^{1/2})$.
- **Related work ([2]):** Balmaseda and de Vicente (arXiv:2505.15676) construct fractional-power families and analyze distillation of bipartite links prior to final teleportation.

The conclusions of [1] ask whether AGME sequences exist in the polylogarithmic regime between $o(\log N)$ and fractional powers of $N$. Our contribution resolves this affirmatively with a single explicit family:

1. A **self-contained, Lean-formalized** proof (**T1**, **T2**) that the clique chain $G_n = G(n+2, m(n+2))$ is AGME in every $d \ge 2$ for $p \ge 3/\sqrt{10}$ with $\delta_{\max}(G_n) = 3m(n+2) - 1 = O((\log |G_n|)^{\log_2 5})$.
2. An **analytical extension** (**T3**) showing that replacing the concatenated $[[5,1,3]]$ code by the published trace-preserving LOCC distillation bound of [1, Eqs. (36)–(37)] achieves $\delta_{\max}(G_n) = O(\log |G_n|)$, making $\Theta(\log N)$ the degree threshold for AGME isotropic networks up to constants.
3. A **self-contained exact-arithmetic verifier** (**C1**) checking the finite channel, stabilizer, graph-routing, and parameter-rule identities over $\mathbb{Q}(i)$ and $\mathbb{F}_2$.

The underlying primitives—the average pair-fidelity witness [3], teleportation [4], entanglement swapping, the five-qubit code [5, 6], and hashing distillation [7, 8]—are standard. The novelty lies in combining the $K_{m,m}$-linked clique chain with hop-wise distill-then-swap certification, so that hop edge sets remain pairwise disjoint and the error accumulates additively across hops rather than exponentially across cuts.

---

## 2. Setup, Definitions, and Assumptions

- **Isotropic states:** Let $|\Phi_d\rangle := d^{-1/2}\sum_{i=0}^{d-1} |ii\rangle$ and $\phi_d^+ := |\Phi_d\rangle\langle\Phi_d|$. For $p \in [0, 1]$, define $\rho(p, d) := p \phi_d^+ + (1 - p)\mathbb{I}/d^2$ on $\mathbb{C}^d \otimes \mathbb{C}^d$. It is separable if and only if $p \le 1/(d+1)$ [9].
- **Network state:** Given a finite simple graph $G = (V, E)$ with $N = |V|$, define $\sigma_d(G, p) := \bigotimes_{e \in E} \rho(p, d)_e$, where each vertex $v \in V$ holds one $d$-dimensional system per incident edge.
- **Biseparability and GME:** For $\emptyset \neq M \subsetneq V$, a state is separable across $M|M^c$ if it lies in the (closed) convex hull of product states $\omega_M \otimes \omega_{M^c}$. It is *biseparable* if it lies in the convex hull of states each separable across some nontrivial cut $M|M^c$, and *genuinely multipartite entangled (GME)* otherwise.
- **Fidelity:** For a two-qubit state $\tau$, $F(\tau) := \langle\Phi_2|\tau|\Phi_2\rangle$, which is linear in $\tau$.
- **LOCC:** Operations implementable by local operations (including ancillas) and classical communication. Every LOCC channel is separable, with Kraus operators of the form $\bigotimes_v K_v$ [10, 11].
- **Pauli and Bell basis:** We use $I, X, Y, Z$ and $|\beta_P\rangle := (\mathbb{I} \otimes P)|\Phi_2\rangle$ for $P \in \{I, X, Y, Z\}$.
- **The clique chain $G(k, m)$:** For integers $k \ge 1$ and $m \ge 3$, let $V = \{0, \dots, k-1\} \times \{0, \dots, m-1\}$. Vertex $(u, s)$ lies in *cluster* $u$ with *slot* $s$. Two distinct vertices $(u, s)$ and $(u', s')$ are adjacent if and only if $u = u'$ or $|u - u'| = 1$. Thus $|V| = km$, $G(k, m)$ is connected, and for $k \ge 3$ every vertex in an interior cluster has degree $(m - 1) + 2m = 3m - 1$, so $\delta_{\max}(G(k, m)) = 3m - 1$ (for $k = 2$, $\delta_{\max} = 2m - 1$; for $k = 1$, $\delta_{\max} = m - 1$).
- **Parameter rule:** Set $p_0 := 3/\sqrt{10}$ (so $p_0^2 = 9/10$). For each integer $k \ge 3$, let $r(k)$ be the least integer $r \ge 1$ satisfying
  $$
  (C) \qquad k^2 (5^r + 2) 3^{2^r} < 10 \cdot 4^{2^r},
  $$
  and set $m(k) := 5^{r(k)} + 2$. Define $G_n := G(n+2, m(n+2))$ for $n \ge 1$.

---

## 3. Main Results

<a id="t1"></a>
### Theorem T1 (Self-Contained AGME Family at Polylogarithmic Degree)

*Lean 4 declaration: `NoisyGmeThm1.theorem_1` (axioms: `propext`, `Classical.choice`, `Quot.sound`).*

Let $p_0 := 3/\sqrt{10}$, $r(k)$ the least integer $r \ge 1$ satisfying $(C)$, $m(k) := 5^{r(k)} + 2$, and $G_n := G(n+2, m(n+2))$. Then:

1. For every $n \ge 1$, $G_n$ is connected.
2. $|G_n| \to \infty$ as $n \to \infty$.
3. For every $n \ge 1$,
   $$\delta_{\max}(G_n) \le 15 \cdot \max\!\left(128,\; 4 \frac{\ln |G_n|}{\ln(4/3)}\right)^{\log_2 5} + 5.$$
4. For every local dimension $d \ge 2$, $1/(d+1) < p_0 < 1$.
5. For every $d \ge 2$, every $p \in [p_0, 1]$, and every $n \ge 1$, the state $\sigma_d(G_n, p)$ is a valid density matrix and is genuinely multipartite entangled (GME).

In particular, $(G_n)$ is AGME in every local dimension $d \ge 2$.

<a id="t2"></a>
### Theorem T2 (Exact Maximum Degree and Asymptotic Bound)

*Lean 4 declarations: `NoisyGmeThm1.degree_eq` and `NoisyGmeThm1.degree_bigO` (axioms: `propext`, `Classical.choice`, `Quot.sound`).*

For every $n \ge 1$, $\delta_{\max}(G_n) = 3 m(n+2) - 1$, and as $n \to \infty$,
$$\delta_{\max}(G_n) = O\!\left((\log |G_n|)^{\log_2 5}\right).$$

<a id="t3"></a>
### Theorem T3 (Logarithmic Degree via the Published Hashing Bound)

*Evidence method: analytical proof (uses the published external distillation bound of [1, Eqs. (36)–(37)], not re-derived or Lean-formalized).*

Assume the published trace-preserving LOCC distillation bound of [1, Eqs. (36)–(37)]: there exists $q^* < 1$ such that for every $q \in [q^*, 1)$ there is a constant $R = R(q) > 0$ and, for every $n \ge 1$, a trace-preserving LOCC channel $H_n$ taking $\rho(q, 2)^{\otimes n}$ to a two-qubit state of fidelity at least $1 - \eta_n$ with $\eta_n \le 2(n+1)^6 2^{-Rn}$. Set $q := \max(q^*, 9/10)$ and $p_0 := \sqrt{q}$. For each $k \ge 3$, let $m(k)$ be the least integer $m \ge 4$ satisfying
$$2(m-1)^6 k^2 m < 2^{R(m-2)}.$$
Then the chain of cliques $G_n = G(n+2, m(n+2))$ is connected, has $|G_n| \to \infty$, satisfies $\delta_{\max}(G_n) = (6/R + o(1)) \log_2 |G_n| = O(\log |G_n|)$, and yields a GME state $\sigma_d(G_n, p)$ for every $d \ge 2$, every $p \in [p_0, 1]$, and every $n \ge 1$. Combined with Theorem 6.1 of [1] ($\delta_{\max} = o(\log N) \Rightarrow \mathrm{ABS}$), this establishes $\Theta(\log N)$ as the degree threshold for AGME isotropic networks.

<a id="c1"></a>
### Construction C1 (Exact Finite Verification Suite)

*Evidence method: exact computation (`verification/check_finite.py`).*

A standalone standard-library Python script verifies over exact $\mathbb{Q}(i)$ and $\mathbb{F}_2$ arithmetic: (i) the Lemma 3.1 biseparable average-fidelity counting inequality for $2 \le N \le 60$; (ii) the depolarising Choi, composition, and Pauli-weight identities for $d = 2$; (iii) entanglement swapping $\rho(a, 2) \otimes \rho(b, 2) \mapsto \rho(ab, 2)$ (including teleportation at $a = 1$) for $a, b \in \{0, 1/3, 1/2, 9/10, 19/20, 1\}$; (iv) the 12-element finite isotropic twirl on all 16 matrix units and $v = (4F-1)/3$; (v) Bernoulli and union bounds; (vi) the qudit-to-qubit project-or-replace identity $\mathcal{R} \circ \mathcal{D}_p^{(d)} \circ \iota = \mathcal{D}_p^{(2)}$ for $d = 2, \dots, 6$; (vii) all 1,024 five-qubit Paulis, syndrome completeness, normaliser residuals, and exact level-1 failure probability at $q = 9/10$ ($37941/800000 \le 9/160 = 10\pi^2$); (viii) graph connectivity, degree, and relay edge-disjointness for every ordered pair on $G(k, m)$ with $1 \le k \le 5$, $3 \le m \le 7$; (ix) the base case and direct check of $3t^3 \le (4/3)^{t/2}$ for $t = 2^7, \dots, 2^{14}$; and (x) exact integer checks of the parameter rules for **T1** ($3 \le k \le 3000$, $k = 10^j$ for $4 \le j \le 60$, $k = 2^{200}+1$) and **T3** ($R \in \{1/10, 1/2\}$).

---

## 4. Method, Construction, and Evidence

### 4.1 Average Pair-Fidelity Witness (Lemma 3.1)

For any $N$-partite state $\rho$ ($N \ge 2$) and any family of $N$-party LOCC channels $\Lambda_{ij}$ (one per unordered pair $\{i, j\}$, each outputting a two-qubit state held by $i$ and $j$), if $\rho$ is biseparable then
$$\frac{2}{N(N-1)} \sum_{i < j} F(\Lambda_{ij}(\rho)) \le 1 - \frac{1}{N}.$$
*Proof.* Any separable two-qubit state has $F \le 1/2$ by Cauchy–Schwarz on product vectors and convexity. Because LOCC channels are separable, if $\omega$ is separable across $M|M^c$ with $|M| = s \in \{1, \dots, N-1\}$, then every split pair ($i \in M, j \notin M$) satisfies $F(\Lambda_{ij}(\omega)) \le 1/2$. The number of split pairs is $s(N-s) = (N-1) + (s-1)(N-s-1) \ge N-1$. Bounding the remaining pairs by $1$ gives $\sum_{i<j} F \le P - s(N-s)/2 \le P - (N-1)/2$ where $P = N(N-1)/2$, hence the average is at most $1 - 1/N$. Linearity and convexity extend this to the (closed) convex hull of cut-separable states. Consequently, $F(\Lambda_{ij}(\rho)) > 1 - 1/N$ for every pair implies that $\rho$ is GME. $\square$

### 4.2 Channel Toolkit

- **Depolarising channel:** $\mathcal{D}_\lambda^{(d)}(X) := \lambda X + (1-\lambda)\operatorname{Tr}(X)\mathbb{I}_d/d$. It satisfies $\rho(p, d) = (\mathrm{id} \otimes \mathcal{D}_p^{(d)})(\phi_d^+) = (\mathcal{D}_p^{(d)} \otimes \mathrm{id})(\phi_d^+)$, $\mathcal{D}_\lambda \circ \mathcal{D}_\mu = \mathcal{D}_{\lambda\mu}$, unitary covariance $\mathcal{D}_\lambda(U X U^\dagger) = U \mathcal{D}_\lambda(X) U^\dagger$, and for $d = 2$ the Pauli form $\mathcal{D}_q(w) = (1 - \pi) w + (\pi/3)(XwX + YwY + ZwZ)$ with $\pi = 3(1-q)/4$. Thus $\mathcal{D}_q^{\otimes n}$ applies i.i.d. single-qubit Paulis.
- **Teleportation and swapping:** Standard teleportation of one half of $\psi_{RC}$ through $\rho(p, d)_{AB}$ outputs $(\mathrm{id}_R \otimes \mathcal{D}_p^{(d)})(\psi_{RB})$ by unitary covariance. In particular, swapping $\rho(a, 2)$ and $\rho(b, 2)$ produces $\rho(ab, 2)$; swapping two perfect Bell pairs yields a perfect Bell pair, so by induction iterated swapping along a chain of $L$ perfect Bell pairs outputs $\phi_2^+$.
- **Qudit-to-qubit conversion (Lemma 4.4):** For any $d \ge 2$ and $p \in [0, 1]$, party $A$ prepares $\phi_2^+$, embeds one qubit into $\mathbb{C}^d$ via $\iota: |0\rangle, |1\rangle \mapsto |0\rangle, |1\rangle$, and teleports it through $\rho(p, d)$. Party $B$ applies the project-or-replace channel $\mathcal{R}(Y) := \Pi Y \Pi + \operatorname{Tr}((\mathbb{I}-\Pi)Y)\mathbb{I}_2/2$, where $\Pi$ projects onto $\operatorname{span}\{|0\rangle, |1\rangle\}$. For any qubit operator $X$,
  $$\mathcal{R}(\mathcal{D}_p^{(d)}(\iota X)) = p X + (1-p)\operatorname{Tr}(X)\!\left(\frac{\mathbb{I}_2}{d} + \frac{d-2}{d}\frac{\mathbb{I}_2}{2}\right) = \mathcal{D}_p^{(2)}(X),$$
  yielding $\Xi(\rho(p, d)) = \rho(p, 2)$ with unchanged visibility.
- **Finite isotropic twirl (used only in T3):** Let $U = (I - iX - iY - iZ)/2$ and $\mathcal{G} = \{P U^c : P \in \{I, X, Y, Z\}, c \in \{0, 1, 2\}\}$. The LOCC map $\mathcal{T}(\tau) = \frac{1}{12}\sum_{V \in \mathcal{G}} (V \otimes \overline{V})\tau(V \otimes \overline{V})^\dagger$ maps any two-qubit state $\tau$ to $\rho(v, 2)$ with $v = (4F(\tau) - 1)/3$ and preserves $F(\tau)$.

### 4.3 Trace-Preserving Concatenated `[[5,1,3]]` Distillation (Lemma 5.1)

Let $S = \langle XZZXI, IXZZX, XIXZZ, ZXIXZ \rangle$ be the five-qubit stabilizer group, with logical operators $\overline{X} = X^{\otimes 5}$ and $\overline{Z} = Z^{\otimes 5}$. The 16 Paulis of weight at most 1 have 16 distinct 4-bit syndromes, defining a unique correction $C_s$ for each syndrome $s$. For every 5-qubit Pauli $Q$, the residual $C_{s(Q)} Q$ has zero syndrome and lies in a unique coset $S \cdot \overline{L}$ with $\overline{L} \in \{I, \overline{X}, \overline{X}\overline{Z}, \overline{Z}\}$ (times phases), with $\overline{L} = I$ whenever $\mathrm{wt}(Q) \le 1$.

Let $V: \mathbb{C}^2 \to (\mathbb{C}^2)^{\otimes 5}$ be the encoding isometry extended to a unitary $W$, and define recursively $V_0 = \mathrm{id}$, $V_\rho = V_{\rho-1}^{\otimes 5} \circ V$ on $n = 5^\rho$ qubits, with matching decoder $\mathrm{Dec}_1$ (measure generators, apply $C_s$, apply $W^\dagger$, discard ancillas) and $\mathrm{Dec}_\rho = \mathrm{Dec}_1 \circ \mathrm{Dec}_{\rho-1}^{\otimes 5}$. By induction on $\rho$, for every Pauli $Q$ on $5^\rho$ qubits there is a single-qubit Pauli $P_\rho(Q)$ such that $\mathrm{Dec}_\rho(Q V_\rho \psi V_\rho^\dagger Q^\dagger) = P_\rho(Q)\psi P_\rho(Q)^\dagger$, with $P_\rho(Q) = P_1(P_{\rho-1}(Q^{(1)}) \otimes \cdots \otimes P_{\rho-1}(Q^{(5)}))$.

In protocol $\Delta_\rho$, party $a$ prepares $\phi_2^+$, encodes the second qubit with $V_\rho$, and teleports each of the $n = 5^\rho$ code qubits through a copy of $\rho(q, 2)_{ab}$; party $b$ applies $\mathrm{Dec}_\rho$. Because every measurement is complete with no post-selection, $\Delta_\rho$ is a trace-preserving one-way LOCC channel outputting a Bell-diagonal state
$$\tau = \sum_{P \in \{I,X,Y,Z\}} \lambda_P (\mathbb{I} \otimes P)\phi_2^+(\mathbb{I} \otimes P)^\dagger, \qquad \lambda_I = 1 - \varepsilon_\rho,$$
where $\varepsilon_\rho = \Pr[P_\rho(Q) \neq I]$ under i.i.d. Pauli noise with error probability $\pi = 3(1-q)/4$. Since the five sub-blocks depend on disjoint coordinates and a logical error at level $\rho$ requires at least two failing sub-blocks, a union bound over $\binom{5}{2} = 10$ pairs gives $\varepsilon_\rho \le 10 \varepsilon_{\rho-1}^2$, hence $10 \varepsilon_\rho \le (10\pi)^{2^\rho}$. At $q = 9/10$, we have $\pi = 3/40$ and $\varepsilon_\rho \le (3/4)^{2^\rho}/10$.

### 4.4 Per-Pair Repeater Protocol and Cross-Hop Disjointness (Lemmas 6.1 and 6.2)

Given $G(k, m)$ with $k \ge 2$ and $m = 5^\rho + 2$ ($\rho \ge 1$), and distinct vertices $i, j$:

- If $i, j$ share a cluster, set $L = 1$ and $(a_0, a_1) = (i, j)$.
- Otherwise orient so $a_0$ lies in the lower cluster $u$ and $a_L$ in cluster $w > u$; set $L = w - u$ and $a_r = (u + r, 0)$ for $0 < r < L$.
- For each hop $r \in \{1, \dots, L\}$, define the mids $M_r := \mathrm{cluster}(a_r) \setminus \{a_{r-1}, a_r\}$ and hop edge set $E_r := \{\{a_{r-1}, x\}, \{x, a_r\} : x \in M_r\}$.

Then $L \le k - 1$, $|M_r| \ge m - 2$, every $x \in M_r$ is adjacent to both $a_{r-1}$ and $a_r$, and the sets $E_r$ are pairwise disjoint: labelling each edge by the unordered pair of clusters of its endpoints, edges of $E_r$ carry labels $\{u+r-1, u+r\}$ or $\{u+r, u+r\}$, both of which uniquely determine $r$ as $(\max\text{cluster}) - u$.

The LOCC channel $\Lambda_{ij}$ proceeds in four steps: (0) degrade every edge to $p_0 = 3/\sqrt{10}$ via $\mathcal{D}_{p_0/p}^{(d)}$ and apply $\Xi$ (skip if $d = 2$), leaving $\bigotimes_e \rho(p_0, 2)_e$; (1) for each hop $r$ and the first $n = 5^\rho$ mids $x \in M_r$, swap at $x$ to obtain $n$ copies of $\rho(p_0^2, 2) = \rho(9/10, 2)$ between $a_{r-1}$ and $a_r$; (2) run $\Delta_\rho$ on each hop $r$ to produce $\tau_r$; (3) swap the $L$ hops together along $a_1, \dots, a_{L-1}$ and keep the endpoint qubits. Because the $E_r$ are pairwise disjoint, steps 1–2 produce $\bigotimes_r \tau_r$. Expanding the Bell-diagonal mixture, the term in which every hop is $\phi_2^+$ has weight $\prod_{r=1}^L \lambda_I^{(r)} \ge 1 - L\varepsilon_\rho$ and swaps to exact $\phi_2^+$, giving $F(\Lambda_{ij}(\sigma_d(G, p))) \ge 1 - L\varepsilon_\rho \ge 1 - (k-1)\varepsilon_\rho$.

### 4.5 Proofs of T1, T2, and T3

- **T1 and T2:** By $(C)$, for $k \ge 3$ and $\rho = r(k)$, $m = 5^\rho + 2$, $N = km$, we have
  $$1 - F_{ij} \le (k-1)\frac{(3/4)^{2^\rho}}{10} < \frac{k-1}{k^2 m} < \frac{1}{km} = \frac{1}{N},$$
  so Lemma 3.1 certifies GME for every $n \ge 1$, $d \ge 2$, and $p \in [p_0, 1]$. For the degree bound, let $t = 2^{\rho - 1}$. If $\rho \ge 2$, minimality of $\rho$ implies $(4/3)^t \le k^2(5^{\rho-1}+2)/10 < 3 k^2 t^3$ (since $5^{\rho-1} = t^{\log_2 5} \le t^3$). By induction on powers of two $t \ge 128$, we have $3 t^3 \le (4/3)^{t/2}$ (base: $3 \cdot 128^3 \cdot 3^{64} \le 4^{64}$; step: $(4/3)^{64} \ge 8$). Thus for $t \ge 128$, $(4/3)^{t/2} < k^2$, i.e. $t < 4 \ln k / \ln(4/3) \le 4 \ln N / \ln(4/3)$. In all cases $\delta_{\max}(G_n) = 3m - 1 = 15 t^{\log_2 5} + 5 \le 15 \max(128, 4\ln N / \ln(4/3))^{\log_2 5} + 5 = O((\log N)^{\log_2 5})$. All steps of **T1** and **T2** are formalized in `verification/lean/NoisyGmeThm1/`.
- **T3:** Using the same relay rule with $n = m - 2$ copies per hop, replace $\Delta_\rho$ by $H_n$ followed by the twirl $\mathcal{T}$, producing $\rho(v_r, 2)$ with $1 - v_r = (4/3)(1 - F_r) \le (4/3)\eta_n$. Iterated swapping yields $\rho(\prod_r v_r, 2)$. Since $\eta_n < 1/N \le 3/4$ ensures $v_r \in [0, 1]$, we obtain
  $$1 - F_{ij} = \frac{3}{4}\!\left(1 - \prod_{r=1}^L v_r\right) \le \frac{3}{4}\sum_{r=1}^L (1 - v_r) \le (k-1)\eta_{m-2} \le (k-1)\cdot 2(m-1)^6 2^{-R(m-2)} < \frac{k-1}{k^2 m} < \frac{1}{N},$$
  certifying GME. (Note the non-strict inequality $(k-1)\eta_{m-2} \le (k-1)\cdot 2(m-1)^6 2^{-R(m-2)}$; the next inequality is strict by definition of $m(k)$.) If $m > 4$, minimality gives $2^{R(m-3)} \le 2(m-2)^6 k^2 (m-1) \le 2 k^2 m^7$, so $m \le 3 + (2\log_2 k + 7\log_2 m + 1)/R = (2/R + o(1))\log_2 k$, and $\delta_{\max} = 3m - 1 = (6/R + o(1))\log_2 N = O(\log N)$.

  **Robustness remark:** Any trace-preserving LOCC distillation protocol with $\eta_n \le C \exp(-\gamma n^\beta)$ ($C, \gamma > 0$, $\beta \in (0, 1]$) gives $\delta_{\max} = O((\log N)^{1/\beta})$ under the same construction. The concatenated code corresponds to $\beta = \log_5 2$ ($1/\beta = \log_2 5$), and hashing corresponds to $\beta = 1$.

### 4.6 Domain-Coverage Argument for C1

The finite computation **C1** (`verification/check_finite.py`) serves two roles:

1. **Exhaustive finite sub-claims:** The five-qubit stabilizer facts (S1)–(S4) range over the finite set of $4^5 = 1024$ five-qubit Paulis and the $16$ weight-$\le 1$ errors; checking every element exhausts that domain completely. Similarly, the 12-element twirl identity is linear in the input matrix, so checking all $16$ standard matrix units $E_{ab}$ on $\mathbb{C}^4$ exhausts the full space of $4 \times 4$ matrices.
2. **Independent sanity checks of universal claims:** The remaining checks (counting for $N \le 60$, channel identities on rational parameters, qudit-to-qubit conversion for $d = 2, \dots, 6$, relay edge-disjointness for all ordered pairs with $k \le 5, 3 \le m \le 7$, and parameter rules over sampled $k$) do *not* by themselves prove the universal statements for all $N, d, k$. Those universal statements are proved analytically in Sections 4.1–4.5 and, for **T1** and **T2**, kernel-verified in Lean 4.

---

## 5. Limitations and Open Questions

- **Single family:** This result constructs one explicit family $G(k, m)$ and does not characterize which polylogarithmic-degree graph sequences are AGME or ABS.
- **Large constants:** The explicit parameters are huge—already $r(3) = 5$, $m(3) = 3127$ (and $m = 15627$ for $k = 6..251$, $m = 78127$ for $k = 252..\sim 1.1\times 10^6$). The significance is asymptotic in the exponent.
- **Visibility threshold:** We establish a fixed threshold $p_0 = 3/\sqrt{10} \approx 0.9487$ (or $\sqrt{\max(q^*, 9/10)}$ in **T3**), not the optimal threshold visibility for this family or for polylogarithmic-degree networks in general.
- **External dependence in T3:** While **T1** and **T2** are completely self-contained and formalized in Lean 4, **T3** cites the published trace-preserving LOCC distillation bound of [1, Eqs. (36)–(37)] (citing Hamada [7] and Devetak–Winter [8]) without re-deriving or machine-checking it.
- **Minor errata noted from internal review:** In the original proof manuscript, the intermediate step $(k-1)\eta_{m-2} \le (k-1)\cdot 2(m-1)^6 2^{-R(m-2)}$ was written with a strict sign `$<$` (corrected to `$\le$` in Section 4.5 above; the next step is strict), and a descriptive sentence about $k$ being exponential in $m$ applies only to the logarithmic sizing of **T3** (under **T1**, $(C)$ bounds $k$ by a stretched exponential in $m$). Neither affects the theorems.
- **Literature scope:** Balmaseda–de Vicente [2] was not read directly in full during the study; several related recent papers (arXiv:2601.07427, PRL 128, 220501) were inspected only via abstracts.
- **Standard ingredients:** All primitive building blocks are standard; the contribution is the topology and hop-wise certification scheme.

---

## 6. Provenance, Verification Summary, and References

**Verification summary.** Claims **T1** and **T2** are kernel-verified in Lean 4 (`v4.36.0`, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) via `verification/lean/NoisyGmeThm1.lean` and its 17 submodules (`NoisyGmeThm1.theorem_1`, `NoisyGmeThm1.degree_eq`, `NoisyGmeThm1.degree_bigO`, plus nonvacuity witnesses `witness_cliqueChain_3_3` and `witness_rParam_3`). Axiom audits confirm only `[propext, Classical.choice, Quot.sound]`. Claim **C1** is verified by the standalone Python script `verification/check_finite.py`. The package also incorporates documented internal cross-family model reviews (two blind internal reviews of the written proof and finite checks found no blocking defects; one scoped **T3** as relying on the published hashing bound). No external peer review or human mathematical review has been performed.

**Authorship note.** This discovery was produced by the scidis AI research system, including proof generation, Lean 4 formalization, automated verification, and internal model review.

### References

1. C. Lledó, C. Palazuelos, and J. I. de Vicente, *Noisy quantum networks and genuine multipartite entanglement*, Quantum **9** (2025), arXiv:2411.12548.
2. A. Balmaseda and J. I. de Vicente, arXiv:2505.15676 (2025).
3. P. Contreras-Tejada, C. Palazuelos, and J. I. de Vicente, *Genuine Multipartite Nonlocality Is Intrinsic to Quantum Networks*, Phys. Rev. Lett. **126**, 040501 (2021).
4. C. H. Bennett, G. Brassard, C. Crépeau, R. Jozsa, A. Peres, and W. K. Wootters, *Teleporting an unknown quantum state via dual classical and Einstein-Podolsky-Rosen channels*, Phys. Rev. Lett. **70**, 1895 (1993).
5. R. Laflamme, C. Miquel, J. P. Paz, and W. H. Zurek, *Perfect Quantum Error Correcting Code*, Phys. Rev. Lett. **77**, 198 (1996).
6. D. Gottesman, *Stabilizer Codes and Quantum Error Correction*, PhD thesis, Caltech (1997); see also M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, §10.5.
7. M. Hamada, *Reliability bounds and quantum error-correcting codes*, Phys. Rev. A **65**, 052305 (2002).
8. I. Devetak and A. Winter, *Distillation of secret key and entanglement from quantum states*, Proc. R. Soc. A **461**, 207 (2005).
9. M. Horodecki and P. Horodecki, *Reduction criterion of separability and limits for a class of distillation protocols*, Phys. Rev. A **59**, 4206 (1999).
10. C. H. Bennett, D. P. DiVincenzo, C. A. Fuchs, T. Mor, E. Rains, P. W. Shor, J. A. Smolin, and W. K. Wootters, *Quantum nonlocality without entanglement*, Phys. Rev. A **59**, 1070 (1999).
11. E. Chitambar, D. Leung, L. Mančinska, M. Ozols, and A. Winter, *Everything You Always Wanted to Know About LOCC (But Were Afraid to Ask)*, Commun. Math. Phys. **328**, 303 (2014).
