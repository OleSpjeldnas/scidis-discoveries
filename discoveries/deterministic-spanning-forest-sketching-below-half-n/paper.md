# Deterministic Spanning-Forest Sketching Below $n/2$ Bits per Vertex

**Discovery date:** 2026-12-24 · **Package date:** 2027-01-01 · **Status:** Analytical proof with exhaustive finite certificate verification

## 1. Introduction and Context

In the deterministic simultaneous-message distributed graph-sketching model, vertices are labelled $1, \dots, n$, every vertex knows $n$, its own label, and the labels of its neighbors in a simple undirected graph $G$, and each vertex sends one deterministic message to a central referee. The referee must output the edge set of a spanning forest of $G$ (a forest contained in $G$ with the same connected components as $G$) for every graph $G$ on $[n]$. Let $C_{\mathrm{sf}}(n)$ denote the minimum worst-case message length in bits over all such deterministic protocols.

The naive protocol orients $K_n$ with out-degrees at most $\lfloor n/2 \rfloor$ and has each vertex transmit its out-edges, yielding $C_{\mathrm{sf}}(n) \le \lfloor n/2 \rfloor$. Holm, King, Thorup, Zamir, and Zwick (FOCS 2019, [arXiv:1909.11147](https://arxiv.org/abs/1909.11147), §1.4) record this as the best known deterministic protocol and ask whether it is optimal. Holm and Lolck (2026, [arXiv:2611.32155](https://arxiv.org/abs/2611.32155), §1) construct an $n/3 + 3\lg n$-bit deterministic protocol for connected components and connectivity ($n \ge 13$), while explicitly noting that their result does not settle the deterministic spanning-forest question because a component partition need not identify actual forest edges. The best known deterministic lower bound is $\Omega(n^{1/3})$ bits (Robinson and Tan, 2026, [arXiv:2609.05795](https://arxiv.org/abs/2609.05795), Corollary 1).

We answer the optimality question negatively: $C_{\mathrm{sf}}(n) \le 0.489\,n < (1/2 - 1/100)\,n$ for every $n \ge 12700$ (and, in an average-length sense, the same upper bound applies immediately since average $\le$ maximum).

To our knowledge (external literature search checked 2027-01-01 against arXiv:1909.11147, arXiv:2611.32155, and arXiv:2609.05795), no deterministic spanning-forest sketching protocol using $(1/2 - \delta)n$ bits per vertex was previously published. This is a dated provisional priority statement, not a claim of being first.

## 2. Scope, Limitations, and Authorship

- **What is not established:** The true optimal constant remains open between $\Omega(n^{1/3})$ (arXiv:2609.05795) and approximately $0.4840\,n$ (see the remark in Section 5). Neither a linear lower bound nor a strict separation from the $n/3 + 3\lg n$ component-recovery protocol (arXiv:2611.32155) is established.
- **Verification boundary:** The proof uses no randomness, error, or input restriction. The Python checker exhaustively verifies the 4-vertex sketch on all 64 labelled graphs, verifies the $\mathrm{TD}(4, q)$ design axioms for $q \in \{5, 7, 11, 13, 17, 19, 23, 25\}$, sanity-checks the composed protocol on 120 pseudo-random graphs, verifies the exact rational tail bound and every exact length $L(n)$ for $n \in [12700, 60000]$, and rejects a corrupted symbol-merge negative control. There is no Lean formalization.
- **Authorship:** Discovered on 2026-12-24 (finalized 2026-12-24T23:42:36Z) during an autonomous SciDis research run; documented and packaged for public release on 2027-01-01.

## 3. Main Claims

<a id="t1"></a>
### T1 (Refutation of $n/2 - o(n)$ optimality)

In the deterministic simultaneous-message spanning-forest sketching model on $n$-vertex simple undirected graphs (labels $1, \dots, n$ known to all, each vertex sends one deterministic message determined by its local neighborhood, referee outputs a spanning forest of $G$ on every graph),

$$C_{\mathrm{sf}}(n) \le 0.489\,n < \left(\frac{1}{2} - \frac{1}{100}\right) n \qquad \text{for every } n \ge 12700,$$

refuting the lower bound $C_{\mathrm{sf}}(n) \ge n/2 - o(n)$ and showing that the naive $\lfloor n/2 \rfloor$-bit protocol (arXiv:1909.11147 §1.4; arXiv:2611.32155 §1) is not optimal.

<a id="c1"></a>
### C1 (Exhaustive $K_4$ certificate and exact length verification)

The explicit 4-vertex spanning-forest sketch stored in `verification/k4_protocol.json` has alphabet profile $(7, 2, 2, 2)$ and product $56 < 64 = 2^{\binom{4}{2}}$. Exact checking via `verification/verify.py` verifies:
1. All 64 labelled graphs on $\{0, 1, 2, 3\}$ partition into 56 message-vector fibers of maximum size 2, each satisfying the intersection-graph fiber criterion.
2. Transversal designs $\mathrm{TD}(4, q)$ cover every cross-group pair exactly once with each vertex holding role $0$ in at most $\lceil q/4 \rceil$ blocks for $q \in \{5, 7, 11, 13, 17, 19, 23, 25\}$.
3. Composed-protocol simulation succeeds on 120 pseudo-random graphs ($60$ each at $q = 5, 7$).
4. Exact integer/rational arithmetic verifies $7^{10000} < 2^{28074}$, tail constants $A = 39037/80000$ and $B = 209259/16000$ with $(0.489 - A)\cdot 12700 \ge B$, and exact $L(n) \le 0.489\,n$ for every integer $n \in [12700, 60000]$.
5. Negative control: merging two additional symbols of vertex $0$ causes the fiber criterion to fail (exit 1).

## 4. Proof

Write a protocol on vertex set $V$ as message maps $m_v : 2^{V \setminus \{v\}} \to \Sigma_v$ and a referee $R$. The *fiber* of a message vector $M = (M_v)_{v \in V}$ is $\mathcal{G}_M := \{G : m_v(N_G(v)) = M_v \;\forall v\}$.

### 4.1 Lemma 1 (Fiber Criterion)

Message maps $(m_v)$ admit a correct deterministic spanning-forest referee if and only if, for every nonempty fiber $\mathcal{G}_M$, the intersection graph $H_M := \bigcap_{G \in \mathcal{G}_M} G$ has the same connected components as every $G \in \mathcal{G}_M$.

*Proof.* ($\Rightarrow$) If $R(M) = F$ is a spanning forest of every $G \in \mathcal{G}_M$, then $F \subseteq H_M \subseteq G$ for every $G \in \mathcal{G}_M$. Therefore $\mathrm{comp}(F)$ refines $\mathrm{comp}(H_M)$, which refines $\mathrm{comp}(G) = \mathrm{comp}(F)$, so all three partitions coincide. ($\Leftarrow$) Output any fixed spanning forest $F$ of $H_M$. Then $F \subseteq H_M \subseteq G$ and $\mathrm{comp}(F) = \mathrm{comp}(H_M) = \mathrm{comp}(G)$ for every $G \in \mathcal{G}_M$. $\square$

### 4.2 Lemma 2 ($K_4$ Certificate)

On $V = \{0, 1, 2, 3\}$, define message maps:
- $m_0(N) = N$, except that $\{2, 3\}$ and $\{1, 2, 3\}$ share a single symbol ($|\Sigma_0| = 7$);
- $m_1(N) = |N| \bmod 2$ ($|\Sigma_1| = 2$);
- $m_2(N) = [1 \in N] \oplus ([0 \notin N] \wedge [3 \in N])$ ($|\Sigma_2| = 2$);
- $m_3(N) = [1 \in N]$ if $0 \in N$, and $[2 \in N]$ if $0 \notin N$ ($|\Sigma_3| = 2$).

These maps form a valid spanning-forest sketch on $K_4$ with alphabet product $7 \cdot 2 \cdot 2 \cdot 2 = 56 < 64$.

*Proof.* Write $a = [01]$, $c = [02]$, $d = [03]$, $x = [12]$, $y = [13]$, $z = [23]$, and $b_i = m_i(N(i))$. Note $b_1 = a \oplus x \oplus y$.
- **Case A ($m_0$ is not the shared symbol).** Then $a, c, d$ are recovered directly with $(c, d) \ne (1, 1)$:
  - If $(c, d) = (1, 0)$: $b_2 = x$ and $b_3 = z$, hence $y = b_1 \oplus a \oplus x$.
  - If $(c, d) = (0, 1)$: $b_3 = y$, hence $x = b_1 \oplus a \oplus y$ and $z = b_2 \oplus x$.
  - If $(c, d) = (0, 0)$: $b_3 = z$, hence $x = b_2 \oplus z$ and $y = b_1 \oplus a \oplus x$.
  In every subcase, all six edges of $G$ are recovered uniquely (fiber size 1).
- **Case B ($m_0$ is the shared symbol).** Then $c = d = 1$, $b_2 = x$, $b_3 = y$, and $a = b_1 \oplus x \oplus y$. Every edge except $z = [23]$ is known. Since both $02$ and $03$ are present, vertices $2$ and $3$ are already connected via $0$, so the presence or absence of $23$ never changes connected components.

Thus every fiber is either a singleton $\{G\}$ or a pair $\{G, G + 23\}$ with $02, 03 \in G$, whose intersection $G$ has the same connected components as $G + 23$. By Lemma 1, the sketch is valid. $\square$

### 4.3 Lemma 3 (Edge-Disjoint Composition)

Suppose $E(K_V) = E_1 \sqcup \dots \sqcup E_k$ is a partition of the edges of the complete graph, and for each piece $j$, $P_j$ is a valid deterministic spanning-forest sketch for graphs supported on $E_j$ (using only $N_G(v) \cap E_j$ at each vertex $v$ incident to $E_j$). Having each vertex send the tuple of its $P_j$-messages across all pieces containing it (encoded in mixed radix using $\lceil \sum_j \log_2 |\Sigma_{j,v}| \rceil$ bits) yields a valid deterministic spanning-forest sketch for all graphs on $V$.

*Proof.* The referee decodes a spanning forest $F_j$ of $G \cap E_j$ for each $j$, forms $U := \bigcup_j F_j$, and outputs any spanning forest of $U$. Since $F_j \subseteq G \cap E_j$, we have $U \subseteq G$. Every edge $uv \in E(G)$ belongs to a unique piece $E_j$, so $u$ and $v$ are connected in $G \cap E_j$, hence in $F_j$, hence in $U$. Thus $\mathrm{comp}(U) = \mathrm{comp}(G)$, and any spanning forest of $U$ is a spanning forest of $G$. $\square$

### 4.4 Explicit Protocol via $\mathrm{TD}(4, q)$

For any $n \ge 17$, let $q$ be the least integer $\ge \max(5, \lceil n/4 \rceil)$ with $\gcd(q, 6) = 1$. Since any 6 consecutive integers contain a value congruent to $1$ or $5 \pmod{6}$, we have $q \le \lceil n/4 \rceil + 5 \le (n + 23)/4$. Set $n' = 4q \ge n$ and identify $[n']$ with $\{0, 1, 2, 3\} \times \mathbb{Z}_q$. Treat the $n' - n$ labels beyond $n$ as isolated dummy vertices; the referee computes their messages from the empty neighborhood, leaving real vertices' neighborhoods unchanged.

- **Cross-group pieces ($\mathrm{TD}(4, q)$).** For each $(x, y) \in \mathbb{Z}_q^2$, form the 4-vertex block $B(x, y) := \{(i, x + iy \bmod q) : i \in \{0, 1, 2, 3\}\}$. Any two vertices $(i, a), (j, b)$ with $i < j$ lie in a unique block because $j - i \in \{1, 2, 3\}$ is invertible modulo $q$ (so $y = (b - a)(j - i)^{-1} \bmod q$ and $x = a - iy \bmod q$). In block $B(x, y)$, assign role $r \in \{0, 1, 2, 3\}$ of Lemma 2 to the vertex from group $(y + r) \bmod 4$. Each vertex $(i, a)$ lies in exactly $q$ blocks (one per $y \in \mathbb{Z}_q$) and receives role $0$ (7 symbols) only when $y \equiv i \pmod{4}$, hence in at most $h := \lceil q/4 \rceil$ blocks, and receives a 2-symbol role in the remaining $q - h$ blocks.
- **Within-group pieces.** Inside each group $\{i\} \times \mathbb{Z}_q$, use the naive circulant orientation $(i, a) \to (i, (a + d) \bmod q)$ for $d = 1, \dots, (q - 1)/2$; each vertex sends its $(q - 1)/2$ out-edges, recovering all within-group edges exactly.

All pieces are edge-disjoint and partition $E(K_{n'})$, so Lemma 3 applies. Every vertex sends at most

$$L(n) = (q - h) + \frac{q - 1}{2} + \lceil h \log_2 7 \rceil \text{ bits.}$$

### 4.5 Exact Tail Bound

Since $7^{10000} < 2^{28074}$ (checked exactly in `verification/verify.py`), we have $\log_2 7 < c := 28074/10000 = 2.8074$. Hence

$$L(n) \le (q - h) + \frac{q - 1}{2} + hc + 1 = \frac{3q + 1}{2} + h(c - 1).$$

Substituting $h \le (q + 3)/4$ and $q \le (n + 23)/4$ yields $L(n) \le An + B$, where

$$A = \frac{3}{8} + \frac{c - 1}{16} = \frac{39037}{80000} = 0.4879625, \qquad B = \frac{209259}{16000} = 13.0786875.$$

For every $n \ge 12700$, $(0.489 - A)n \ge (83/80000)\cdot 12700 = 10541/800 = 13.17625 > B$, so $L(n) \le 0.489\,n < (1/2 - 1/100)\,n$. This proves T1. $\square$

## 5. Remarks (Non-Headline Context)

- **Sharper asymptotic constant via Steiner systems (prose remark, not mechanized):** By Hanani's theorem, Steiner systems $S(2, 4, v)$ exist for all $v \equiv 1, 4 \pmod{12}$. Each vertex lies in $r = (v - 1)/3$ blocks, and by Hall's theorem role $0$ can be assigned to at most $\lceil r/4 \rceil$ blocks per vertex, yielding $C_{\mathrm{sf}}(n) \le ((3 + \log_2 7)/12)n + O(1) \approx 0.48395\,n + O(1)$.
- **Origin of the $K_4$ table (provenance only):** Finite exhaustive/SAT searches during the original study indicated that the minimum alphabet product is $8 = 2^3$ at $m = 3$ and $56$ at $m = 4$ (with $(7, 2, 2, 2)$ the unique maximal profile below $64$). The validity of Lemma 2 rests solely on the hand decoder and exhaustive 64-graph check, not on the SAT solver.

## 6. References

1. J. Holm, V. King, M. Thorup, O. Zamir, and U. Zwick. *Random $k$-out subgraph leaves only $O(n/k)$ inter-component edges.* IEEE FOCS 2019, [arXiv:1909.11147](https://arxiv.org/abs/1909.11147).
2. J. Holm and D. R. Lolck. *Deterministic Distributed Graph Connectivity Sketching: Beating the Naive Sketch.* [arXiv:2611.32155](https://arxiv.org/abs/2611.32155), 2026.
3. Peter Robinson and Ming Ming Tan. *Polynomial Lower Bounds for Distributed Graph Sketching with Tiny Error: Connectivity and Spanning Tree Construction.* [arXiv:2609.05795](https://arxiv.org/abs/2609.05795), 2026.
