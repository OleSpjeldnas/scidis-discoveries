# Single-Exponential Field Size Upper Bound for Square Maximally Recoverable Grid Codes with Two Global Parities

**Slug:** `mr-grid-h2-single-exponential` · **Category:** `Research Result` · **Published:** `2026-12-17` · **Version:** `1.0.0`

## Abstract

We prove that for every integer $n \ge 2$, a maximally recoverable $\mathrm{MR}(n, n, 1, 1, 2)$ grid code—having one parity check per row, one per column, and $h = 2$ global parity checks—exists over a characteristic-2 finite field $\mathbb{F}_q$ of size $q \le 2^{32n}$. This improves the $n^{O(n)}$ upper bound of Gopalan et al. (SODA 2017) to single-exponential $2^{O(n)}$, settling the exponential versus super-exponential threshold question left open by Brakensiek, Dhar, and Gopi (arXiv:2509.15013) for square grids with $h = 2$. Combining this upper bound with the known $2^{\Omega(n)}$ lower bound (via reduction to $h = 1$ of Kane, Lovett, and Rao, FOCS 2017) yields $q(n, n, 1, 1, 2) = 2^{\Theta(n)}$ up to the constant in the exponent. The construction pairs characteristic-2 Gabidulin global parities $(\gamma, \gamma^2)$ with an explicit deterministic 4-block recursive $\mathbb{F}_2$-labeling `gammaLabel` of bit-length at most $16 \cdot 2^{k+1}$ on $K_{2^{k+1}, 2^{k+1}}$ that prevents vanishing on every simple cycle and every pair of edge-disjoint simple cycles sharing at most one vertex. The upper bound, algebraic reduction, and recursive labeling are machine-checked in Lean 4 with zero `sorry` and standard axioms only; the matching $2^{\Theta(n)}$ threshold corollary and polynomial-time bit-vector complexity are established analytically. Main caveats: the constant $C = 2^{32}$ is unoptimized, $h \ge 3$ and general $(a, b) \neq (1, 1)$ remain open, and the Lean field isomorphism into `GaloisField 2 (gammaDim k)` is noncomputable.

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

In distributed storage, an $\mathrm{MR}(m, n, a, b, h)$ maximally recoverable (MR) grid code encodes an $m \times n$ array of symbols over a finite field $\mathbb{F}_q$ subject to $a$ parity-check constraints per row, $b$ parity-check constraints per column, and $h$ global parity-check constraints across all $mn$ cells. Maximal recoverability requires the code to correct every erasure pattern $E \subseteq [m] \times [n]$ that is information-theoretically correctable under the given local and global constraints. Let $q(m, n, a, b, h)$ denote the minimum prime-power field size $q$ over which an $\mathrm{MR}(m, n, a, b, h)$ code exists.

When $a = b = 1$ and $m = n$ (square grids with one parity per row and one per column, so all-ones local parity checks without loss of generality), an erasure pattern $E \subseteq [n] \times [n]$ viewed as a subgraph of the complete bipartite graph $K_{n,n}$ is information-theoretically correctable if and only if $E$ contains an acyclic subgraph $E' \subseteq E$ satisfying $|E| \le |E'| + h$ (equivalently, bipartite graphic-matroid cycle rank at most $h$). Determining the asymptotic growth of $q(n, n, 1, 1, h)$ as $n \to \infty$ has been a central question in the theory of MR grid codes.

### 1.2 Closest prior work

Gopalan, Hu, Kopparty, Saraf, Wang, and Yekhanin (2017) introduced MR codes for grid-like topologies, established the bipartite graphic-matroid recoverability characterization for $(a, b) = (1, 1)$, gave an explicit construction with field size $q(n, n, 1, 1, h) \le n^{O(n)}$ (with $n^{O(hn)}$ in general, and $n^{O(n)}$ for constant $h$), and proved an initial $n^{\Omega(\log n)}$ lower bound for $h = 1$.

For $h = 1$, Kane, Lovett, and Rao (2017, 2019) resolved the square-grid threshold completely, proving $q(n, n, 1, 1, 1) = 2^{\Theta(n)}$. Their upper bound rests on an explicit recursive edge labeling of $K_{2^{k+1}, 2^{k+1}}$ into $\mathbb{F}_2^{d}$ with $d = O(2^{k+1})$ whose sum is nonzero on every simple cycle; their lower bound connects cycle-free labelings to the independence number of the Birkhoff polytope graph via representation theory of the symmetric group.

For $h \ge 2$, the gap between the $2^{\Omega(n)}$ lower bound (inherited from $h = 1$ by puncturing/reducing global parities) and the $n^{O(n)}$ upper bound of Gopalan et al. remained wide open. Brakensiek, Dhar, and Gopi (2025) obtained polynomial field sizes when $m$ and $h$ are both fixed constants, and explicitly posed as a major open problem whether the $n^{O(n)}$ upper bound for $m = n$ and $h \ge 2$ can be improved.

### 1.3 Summary of contributions

We resolve the $m = n, h = 2$ case in the affirmative, proving a single-exponential upper bound $q(n, n, 1, 1, 2) \le 2^{32n}$:

- **Main upper bound (`T1`):** Machine-checked proof (`mr_grid_h2_exponential_threshold`) that for all $n \ge 2$, an $\mathrm{MR}(n, n, 1, 1, 2)$ grid code exists over a characteristic-2 field $\mathbb{F}_q$ with $q \le (2^{32})^n$.
- **Characteristic-2 Gabidulin reduction (`T2`):** Machine-checked proof (`MrGridH2.goodLabeling_implies_isMRGridCode`) that global parity rows $(\gamma, \gamma^2)$ form an $\mathrm{MR}(n, n, 1, 1, 2)$ code whenever $\gamma$ satisfies the `GoodLabeling` condition on $K_{n,n}$.
- **Explicit 4-block recursive labeling (`C1`):** Machine-checked construction (`MrGridH2.gammaLabel` and `MrGridH2.gammaLabel_good`) extending the Kane–Lovett–Rao (2017) cycle-labeling `klrLabel` ($\le 3 \cdot 2^{k+1}$ bits) to a 4-block quadrant labeling of bit-length `gammaDim k <= 16 * 2^{k+1}` satisfying `GoodLabeling`.
- **Tight asymptotic exponent order and complexity (`T3`):** Analytical corollary combining `T1` with the cited $2^{\Omega(n)}$ lower bound to obtain $q(n, n, 1, 1, 2) = 2^{\Theta(n)}$ up to the constant in the exponent, together with polynomial-time deterministic construction of the underlying $\mathbb{F}_2$-vector labeling.

## 2. Setup, Definitions, and Assumptions

Let $n \ge 2$ be an integer. We identify grid cells with edges of $K_{n,n}$, formalized as `BipartiteEdge n := Fin n × Fin n`, and vertices with `BipartiteVertex n := Fin n ⊕ Fin n` (`Sum.inl i` for row $i$, `Sum.inr j` for column $j$).

- **Simple cycles (`SimpleCycle n`):** A simple cycle $C$ in $K_{n,n}$ of length $2\ell$ ($\ell \ge 2$) is given by injective maps `rows : Fin len → Fin n` and `cols : Fin len → Fin n`, visiting $r_0 - c_0 - r_1 - c_1 - \dots - r_{\ell-1} - c_{\ell-1} - r_0$. Its edge set `C.edges` has $2\ell$ edges and every vertex has degree $2$ in `C.edges` if in `C.vertices` and $0$ otherwise.
- **Acyclicity (`Acyclic`) and recoverable patterns (`RecoverablePattern`):** An edge set $E \subseteq K_{n,n}$ is `Acyclic` iff no `SimpleCycle n` has `C.edges ⊆ E`. An erasure pattern $E$ satisfies `RecoverablePattern n h E` iff there exists `E' ⊆ E` with `Acyclic E'` and $|E| \le |E'| + h$.
- **Codewords and maximal recoverability (`IsCodeword`, `IsMRGridCode`):** Over a field $F$, given $h$ global parity-check rows $g : \mathrm{Fin}\ h \to \mathrm{Fin}\ n \times \mathrm{Fin}\ n \to F$, a matrix $w : \mathrm{Fin}\ n \times \mathrm{Fin}\ n \to F$ satisfies `IsCodeword n h F g w` iff every row sum vanishes ($\forall i, \sum_j w(i, j) = 0$), every column sum vanishes ($\forall j, \sum_i w(i, j) = 0$), and every global parity inner product vanishes ($\forall t, \sum_e g(t, e) w(e) = 0$). The code satisfies `IsMRGridCode n h F g` iff for every recoverable pattern $E$, the only codeword supported on $E$ is $w = 0$.
- **Good labelings (`GoodLabeling`):** For an additive commutative monoid $A$, a labeling $\gamma : \mathrm{Fin}\ n \times \mathrm{Fin}\ n \to A$ satisfies `GoodLabeling n A γ` iff:
  1. $\sum_{e \in C.\mathrm{edges}} \gamma(e) \neq 0$ for every simple cycle $C$ in $K_{n,n}$; and
  2. $\sum_{e \in C_1.\mathrm{edges}} \gamma(e) + \sum_{e \in C_2.\mathrm{edges}} \gamma(e) \neq 0$ for every pair of edge-disjoint simple cycles $C_1, C_2$ in $K_{n,n}$ sharing at most one vertex ($|V(C_1) \cap V(C_2)| \le 1$).

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): Single-Exponential Field Size Upper Bound

There exists a universal integer constant $C > 1$ (explicitly $C = 2^{32}$, proved in `MrGridH2.mr_grid_h2_explicit_bound`) such that for every integer $n \ge 2$, there exists a finite field $F$ (specifically `GaloisField 2 (gammaDim k)` with $k = \lceil \log_2 n \rceil - 1$) satisfying $|F| \le C^n$ and global parity-check rows $g : \mathrm{Fin}\ 2 \to \mathrm{Fin}\ n \times \mathrm{Fin}\ n \to F$ forming a maximally recoverable $\mathrm{MR}(n, n, 1, 1, 2)$ grid code (`MrGridH2.IsMRGridCode n 2 F g`).

*Verification:* Machine-checked in Lean 4 as `mr_grid_h2_exponential_threshold` (`MRGridH2Square`), using only standard axioms `{propext, Classical.choice, Quot.sound}` and zero `sorry`.

<a id="t2"></a>
### Theorem 2 (`T2`): Characteristic-2 Gabidulin Reduction

Over any field $F$ of characteristic $2$, if an edge labeling $\gamma : \mathrm{Fin}\ n \times \mathrm{Fin}\ n \to F$ satisfies `GoodLabeling n F γ`, then the two Gabidulin global parity-check rows $g_0(e) = \gamma(e)$ and $g_1(e) = \gamma(e)^2$ yield a maximally recoverable $\mathrm{MR}(n, n, 1, 1, 2)$ grid code (`MrGridH2.IsMRGridCode n 2 F`).

*Verification:* Machine-checked in Lean 4 as `MrGridH2.goodLabeling_implies_isMRGridCode` (`MRGridH2Square.Reduction`).

<a id="c1"></a>
### Construction 1 (`C1`): Explicit 4-Block Recursive Labeling

For every integer $k \ge 0$, the explicit deterministic 4-block recursive labeling `MrGridH2.gammaLabel k : Fin (2^(k+1)) × Fin (2^(k+1)) → GammaSpace k` satisfies `GoodLabeling (2^(k+1)) (GammaSpace k) (gammaLabel k)`, where `GammaSpace k` is an $\mathbb{F}_2$-vector space of dimension `gammaDim k <= 16 * 2^(k+1)` defined recursively using the embedded Kane–Lovett–Rao simple-cycle-free labeling `klrLabel k` (`klrDim k <= 3 * 2^(k+1)`).

*Verification:* Machine-checked in Lean 4 as `MrGridH2.gammaLabel_good` (`MRGridH2Square.Construction`).

<a id="t3"></a>
### Theorem 3 (`T3`): Asymptotic Exponent Tightness and Labeling Complexity

Combining `T1` ($q(n, n, 1, 1, 2) \le 2^{32n}$) with the published $2^{\Omega(n)}$ lower bound (obtained via reduction from $h = 2$ to the $h = 1$ lower bound of Kane, Lovett, and Rao, 2017, as noted in Brakensiek, Dhar, and Gopi, 2025) yields $q(n, n, 1, 1, 2) = 2^{\Theta(n)}$ up to the constant factor in the exponent, settling the exponential versus super-exponential threshold for square grids with $h = 2$. Moreover, the underlying $\mathbb{F}_2$-vector labeling `gammaLabel k` restricted to $[n] \times [n]$ has bit-length `gammaDim (ceil(log2 n) - 1) <= 32n` and is deterministically computable in $\mathrm{poly}(n)$ time.

*Verification:* Analytical proof combining `T1` with published lower bounds and inspecting the recursion for `gammaLabel` (not formalized as a complexity theorem or lower bound in Lean; auxiliary script `verification/check_bounds.py` checks dimension bounds for $2 \le n \le 4096$ and `GoodLabeling` exhaustively for $n = 2, 3, 4$).

## 4. Method, Construction, and Evidence

### 4.1 Characteristic-2 Gabidulin reduction (`T2`)

Let $E \subseteq K_{n,n}$ satisfy `RecoverablePattern n 2 E`, with acyclic subset $E' \subseteq E$ and $|E \setminus E'| \le 2$. Let $w$ be a codeword supported on $E$, and set $S = \{e \in E : w(e) \neq 0\}$ and $F_S = S \cap E'$. Then $F_S$ is acyclic and $|S \setminus F_S| \le 2$.

- **Cycle rank $\le 1$:** If $|S \setminus F_S| = 0$, then $S$ is acyclic and row/column parity checks force $w = 0$ (every non-empty bipartite subgraph has a degree-1 vertex, whose incident edge must vanish). If $|S \setminus F_S| = 1$ with $S = F_S \cup \{e_1\}$, either $S$ is acyclic ($w = 0$) or $S$ contains a unique simple cycle $C_1$ through $e_1$. Adding $\alpha_1 = w(e_1) \neq 0$ along $C_1$ (in characteristic $2$, indicator sums on simple cycles satisfy every row and column check) yields a codeword supported on $F_S$, hence $0$, so $w = \alpha_1 \mathbf{1}_{C_1}$. The first global check gives $\alpha_1 \sum_{e \in C_1} \gamma(e) = 0$, contradicting `GoodLabeling` part (1).
- **Cycle rank $2$:** If $|S \setminus F_S| = 2$ with $S \setminus F_S = \{e_1, e_2\}$, and neither $F_S \cup \{e_1\}$ nor $F_S \cup \{e_2\}$ is acyclic, then $F_S \cup \{e_1\}$ contains a simple cycle $C_1$ ($e_1 \in C_1, e_2 \notin C_1$) and $F_S \cup \{e_2\}$ contains a simple cycle $C_2$ ($e_2 \in C_2, e_1 \notin C_2$). Subtracting $\alpha_1 \mathbf{1}_{C_1} + \alpha_2 \mathbf{1}_{C_2}$ ($\alpha_i = w(e_i) \neq 0$) leaves a balanced vector supported on acyclic $F_S$, hence $w = \alpha_1 \mathbf{1}_{C_1} + \alpha_2 \mathbf{1}_{C_2}$ in characteristic $2$.
  Let $s_i = \sum_{e \in C_i} \gamma(e)$. By Frobenius linearity in characteristic $2$, $\sum_{e \in C_i} \gamma(e)^2 = s_i^2$. The two global parity checks yield
  $$\alpha_1 s_1 + \alpha_2 s_2 = 0, \qquad \alpha_1 s_1^2 + \alpha_2 s_2^2 = 0.$$
  Taking $s_2$ times the first equation plus the second eliminates $\alpha_2$ to give $\alpha_1 s_1 (s_1 + s_2) = 0$. Since $\alpha_1 \neq 0$ and $s_1 \neq 0$ by `GoodLabeling` part (1), we obtain $s_1 + s_2 = 0$.
  Consider $H = C_1 \triangle C_2$. In characteristic $2$, $\sum_{e \in H} \gamma(e) = s_1 + s_2 = 0$. Moreover, $H$ contains $e_1, e_2$, every vertex in $H$ has even degree, and $H \setminus \{e_1, e_2\} \subseteq F_S$ is acyclic. Extracting a simple cycle $D_1 \subseteq H$:
  - If $D_1 = H$ (which covers theta graphs where $C_1$ and $C_2$ share a path), then $\sum_{e \in D_1} \gamma(e) = 0$, contradicting `GoodLabeling` part (1).
  - Otherwise $H \setminus D_1$ is nonempty with all even degrees, hence contains a second simple cycle $D_2$ edge-disjoint from $D_1$. Neither $D_1$ nor $D_2$ can lie inside acyclic $F_S$, so one contains $e_1$ and the other contains $e_2$. The remainder $H \setminus (D_1 \cup D_2) \subseteq F_S$ has all even degrees and is acyclic, hence empty, so $H = D_1 \cup D_2$. Finally, $|V(D_1) \cap V(D_2)| \le 1$: if $D_1$ and $D_2$ shared two distinct vertices $u \neq v$, deleting $e_1$ (or $e_2$) from $D_1$ and $e_2$ (or $e_1$) from $D_2$ would leave two edge-disjoint paths between $u$ and $v$ inside $F_S$, whose union has all even degrees and is nonempty, contradicting acyclicity of $F_S$. Thus $\sum_{e \in D_1} \gamma(e) + \sum_{e \in D_2} \gamma(e) = \sum_{e \in H} \gamma(e) = 0$ with $D_1, D_2$ edge-disjoint and sharing at most one vertex, contradicting `GoodLabeling` part (2).

### 4.2 Recursive 4-block construction (`C1`)

We first formalize the Kane–Lovett–Rao (2017) simple-cycle-free labeling `klrLabel k : BipartiteEdge (2^(k+1)) → KlrSpace k` of dimension `klrDim k` satisfying `klrDim 0 = 1` and `klrDim (k+1) = 2^(k+2) + 2^(k+1) + klrDim k <= 3 * 2^(k+1)`. For $k = 0$ ($K_{2,2}$), `klrLabel 0` marks edge $(0, 0)$ with $1$ and all other edges with $0$; every simple cycle in $K_{2,2}$ equals $K_{2,2}$ itself, so its sum is $1$. At step $k + 1$ ($2m = 2^{k+2}$ with $m = 2^{k+1}$), `klrLabel (k+1)` has three blocks: (1) $e_r \in \mathbb{F}_2^{2m}$ if $c < m$, (2) $e_{c \bmod m} \in \mathbb{F}_2^{m}$ if $r < m$, and (3) `klrLabel k (r mod m, c mod m)`. By the cyclic Boolean-flip lemmas (`exists_two_row_transitions`, `exists_two_col_transitions`), any simple cycle spanning both halves of columns or rows produces nonzero transitions in block (1) or (2), forcing a zero-sum cycle into one quadrant where block (3) reduces it to scale $m$ (`klrLabel_ne_zero`).

To satisfy the stronger $h = 2$ invariant `GoodLabeling`, we define `gammaLabel k : BipartiteEdge (2^(k+1)) → GammaSpace k` with base case `gammaLabel 0 e = [e = (0,0)]` (`gammaDim 0 = 1`) and step $k + 1$ ($m = 2^{k+1}$, `gammaDim (k+1) = 2^(k+2) + 2^(k+2) + 4 * klrDim k + gammaDim k`):

1. **Row-transition block** (`Fin (2m) → ZMod 2`): $e_r$ if $c < m$, else $0$.
2. **Un-modded column-transition block** (`Fin (2m) → ZMod 2`): $e_c$ if $r < m$, else $0$. Unlike `klrLabel`, column indices are **not** reduced modulo $m$.
3. **Quadrant-indexed KLR block** (`Bool × Bool → KlrSpace k`): places `klrLabel k (r mod m, c mod m)` in slot $q = (r < m, c < m)$ and $0$ in the other three slots.
4. **Shared recursive block** (`GammaSpace k`): `gammaLabel k (r mod m, c mod m)`.

By induction on $k$, `gammaDim k <= 16 * 2^(k+1)` holds because $4 \cdot \mathrm{klrDim}(k) \le 12 \cdot 2^{k+1}$ and $2^{k+2} + 2^{k+2} = 4 \cdot 2^{k+1}$ give $\mathrm{gammaDim}(k+1) \le 16 \cdot 2^{k+1} + \mathrm{gammaDim}(k) \le 16 \cdot 2^{k+2}$. For `gammaLabel_good`:
- For $k = 0$, $K_{2,2}$ has only one simple cycle (no edge-disjoint cycle pairs exist), and edge $(0, 0)$ lies on it.
- For a single cycle $C$ at $k + 1$, blocks (1) and (2) force $C$ into one quadrant and block (4) yields a contradiction via `ih.1`.
- For two edge-disjoint simple cycles $C_1, C_2$ sharing at most one vertex ($|V(C_1) \cap V(C_2)| \le 1$), suppose their `gammaLabel (k+1)` sums add to $0$. If $C_1$ spans both column halves ($c < m$ and $c \ge m$), `exists_two_row_transitions` yields **two distinct** row vertices $r_1 \neq r_2$ in $C_1$ where block (1) sums to $1$; since $|V(C_1) \cap V(C_2)| \le 1$, at least one of $r_1, r_2$ is absent from $C_2$, so $C_2$ contributes $0$ in that coordinate and the sum cannot vanish. Symmetrically, block (2)—crucially **un-modded**, so columns in opposite halves $c$ and $c + m$ never collide—forces both $C_1$ and $C_2$ to have all rows in one half. Hence $C_1$ lies in a single quadrant $q_1$ and $C_2$ lies in a single quadrant $q_2$. If $q_1 \neq q_2$, slot $q_1$ of block (3) receives only the projected cycle of $C_1$ under `klrLabel k`, which is nonzero by `klrLabel_ne_zero`. Thus $q_1 = q_2$, so projecting both cycles modulo $m$ preserves edge-disjointness and $|V(C_{1,\mathrm{proj}}) \cap V(C_{2,\mathrm{proj}})| \le 1$, contradicting `ih.2` in block (4).

### 4.3 Formalization, assembly (`T1`), and analytical claims (`T3`)

In `MRGridH2Square/Main.lean`, for any integer $n \ge 2$, setting $k = \lceil \log_2 n \rceil - 1$ gives $n \le 2^{k+1} < 2n$. Restricting `gammaLabel k` to $K_{n,n}$ (`GoodLabeling.restrict`) and transporting `GammaSpace k` along the $\mathbb{F}_2$-linear isomorphism `gammaEquivGalois : GammaSpace k ≃ₗ[ZMod 2] GaloisField 2 (gammaDim k)` (`LinearEquiv.ofFinrankEq`) preserves `GoodLabeling` (`GoodLabeling.map_injective`). Applying `goodLabeling_implies_isMRGridCode` yields `IsMRGridCode n 2 (GaloisField 2 (gammaDim k))`, with field size
$$|\mathbb{F}| = 2^{\mathrm{gammaDim}(k)} \le 2^{16 \cdot 2^{k+1}} < 2^{32n} = (2^{32})^n.$$

For `T3`, the lower bound $q(n, n, 1, 1, 2) \ge q(n, n, 1, 1, 1) = 2^{\Omega(n)}$ follows by puncturing/reducing from $h = 2$ to $h = 1$ (since any $\mathrm{MR}(n, n, 1, 1, 2)$ code induces a labeling or recovers from any single-cycle erasure pattern with one fewer global parity, as recorded in Brakensiek, Dhar, and Gopi, 2025, from Kane, Lovett, and Rao, 2017). Combining this with `T1` gives $q(n, n, 1, 1, 2) = 2^{\Theta(n)}$. Computationally, evaluating `gammaLabel k (r, c)` requires $O(k)$ recursive levels on coordinates bounded by $2n$, producing a vector of $\le 32n$ bits in $\mathrm{poly}(n)$ time. The auxiliary script `verification/check_bounds.py` verifies `klrDim(k) <= 3 * 2^{k+1}`, `gammaDim(k) <= 16 * 2^{k+1}`, and `gammaDim(ceil(log2 n) - 1) <= 32n` for all $2 \le n \le 4096$, and exhaustively verifies `GoodLabeling` of `gammaLabel` over all simple cycles and edge-disjoint cycle pairs sharing $\le 1$ vertex on $K_{n,n}$ for $n = 2, 3, 4$.

## 5. Limitations and Open Questions

1. **Unoptimized exponent constant:** The proved base is $C = 2^{32}$, which is far from the $2^{\Omega(n)}$ lower-bound constant of Kane–Lovett–Rao (2017). Tightening the recursion or block sizes to approach the optimal exponent constant remains open.
2. **Restricted grid parameters:** The formal proof covers only square $n \times n$ grids with $a = 1$, $b = 1$, $h = 2$ in characteristic $2$. Whether $q(n, n, 1, 1, h) = 2^{O(n)}$ holds for $h \ge 3$ (or for general $a, b \ge 1$) remains open.
3. **Noncomputable field embedding and missing algorithms:** Although `gammaLabel` is explicit and deterministic over $\mathbb{F}_2^{\mathrm{gammaDim}(k)}$, `MRGridH2Square/Main.lean` embeds `GammaSpace k` into `GaloisField 2 (gammaDim k)` via the `noncomputable` equivalence `LinearEquiv.ofFinrankEq`. Constructing an explicit irreducible polynomial over $\mathbb{F}_2$ of degree `gammaDim k` and formalizing polynomial-time encoding/decoding algorithms remain outside the formalization.
4. **No separate Lean nonvacuity witness:** While `T1` is an existential theorem and `C1` gives an explicit witness (`gammaLabel`), no separate Lean evaluation witness is configured; small instances $n = 2, 3, 4$ are checked in `verification/check_bounds.py`.

## 6. Provenance, Verification Summary, and References

### 6.1 Provenance and review

This discovery was developed through AI-assisted research and formalization (`review_status: internally-reviewed`). Claims `T1`, `T2`, and `C1` are verified mechanically by Lean 4 (`v4.36.0` + Mathlib) with zero `sorry` and standard axioms `{propext, Classical.choice, Quot.sound}` only, and were reviewed through blinded internal refereeing and literature priority screening. No external human peer review or third-party independent reproduction has been performed. Claim `T3` rests on analytical proof combining `T1` with cited lower bounds and complexity inspection, supported by the auxiliary sanity check `verification/check_bounds.py`.

### 6.2 Verification summary

| Claim ID | Kind | Evidence method | Paper anchor |
| :--- | :--- | :--- | :--- |
| `T1` | `theorem` | `lean-formalized` | `#t1` |
| `T2` | `theorem` | `lean-formalized` | `#t2` |
| `C1` | `construction` | `lean-formalized` | `#c1` |
| `T3` | `theorem` | `analytical-proof` | `#t3` |

### 6.3 References

1. P. Gopalan, G. Hu, S. Kopparty, S. Saraf, C. Wang, and S. Yekhanin, *Maximally Recoverable Codes for Grid-like Topologies*, Proceedings of the Twenty-Eighth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2017), pp. 2092–2108, 2017 (arXiv:1605.05412).
2. D. Kane, S. Lovett, and S. Rao, *The Independence Number of the Birkhoff Polytope Graph, and Applications to Maximally Recoverable Codes*, IEEE 58th Annual Symposium on Foundations of Computer Science (FOCS 2017), doi:10.1109/focs.2017.31; journal version in *SIAM Journal on Computing*, 2019, doi:10.1137/18m1205856.
3. J. Brakensiek, M. Dhar, and S. Gopi, *Improved Constructions and Lower Bounds for Maximally Recoverable Grid Codes*, arXiv:2509.15013, 2025.
