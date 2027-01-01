# Convergence for weak forbidden subposets of the Boolean lattice

**Abstract.** Write $B_n = 2^{[n]}$, ordered by inclusion, and $b_n = \binom{n}{\lfloor n/2 \rfloor}$. A weak copy of a poset $P$ in a family $\mathcal{F} \subseteq B_n$ is an injection taking strict comparisons to strict inclusions, with no restriction on incomparable pairs. For a fixed nonempty finite list $\mathcal{P}$ of nonempty finite posets, let $\mathrm{La}(n, \mathcal{P})$ denote the maximum size of a family in $B_n$ containing no weak copy of any member of $\mathcal{P}$. We prove unconditionally that the limit
$$\pi(\mathcal{P}) = \lim_{n \to \infty} \frac{\mathrm{La}(n, \mathcal{P})}{b_n}$$
exists (Theorem **T1**), and in particular $\lim_{n \to \infty} \mathrm{La}(n, P)/b_n$ exists for every fixed nonempty finite partial order $P$ (Theorem **T2**), answering the limit-existence question of Griggs and Lu (2009). The proof rests on two standalone results: an extraction theorem (**L1**) converting any sequence of $\mathcal{P}$-free families at diverging rank margins with Lubell mass tending to $\lambda > 0$ into finitely many marked-height systems with expected edge drop at most $1$ and transition forbidden lists summing in expected mark count to at least $\lambda - \varepsilon$, and a slicing lemma (**L2**) transferring each system's expected mark count into any sequence of consecutive rank intervals of width $\Theta(\sqrt{m})$ via medians of randomly permuted and shifted copies plus component pruning. All four headline statements (**T1**, **T2**, **L1**, **L2**) are formally verified unconditionally in Lean 4.37.1 with Mathlib v4.37.1 (13,167 lines across 15 library modules, root file, and axiom-audit script), depending only on `[propext, Classical.choice, Quot.sound]`. This paper proves existence only; it does not compute $\pi(\mathcal{P})$, assert integrality or consecutive-layer optimality, prove convergence rates, or treat induced subposets. The separate full Lubell-mass limit (Griggs–Li Question 8.1) is not formalized or claimed here.

---

## 1. Setup and Strategy

Define the **Lubell mass** of a family $\mathcal{F} \subseteq B_n$ by
$$\ell_n(\mathcal{F}) = \sum_{X \in \mathcal{F}} \binom{n}{|X|}^{-1},$$
which is the expected number of intersections of $\mathcal{F}$ with a uniformly random maximal chain of $B_n$. The core mechanism is a **transfer inequality**: suppose $\mathcal{F}_k \subseteq B_{n_k}$ are $\mathcal{P}$-free along any sequence $n_k \to \infty$, with all set sizes in $[l_k, u_k]$ where $l_k \to \infty$ and $n_k - u_k \to \infty$, and suppose $\ell_{n_k}(\mathcal{F}_k) \to \lambda$. Then for every sequence of consecutive rank intervals $I_m = [a_m, b_m] \subseteq [0, m]$ with $c_1\sqrt{m} \le b_m - a_m + 1 \le c_2\sqrt{m}$ ($0 < c_1 \le c_2$),
$$\liminf_{m \to \infty} \max_{\substack{G \subseteq B_m\ \mathcal{P}\text{-free}\\ |X| \in I_m\ \forall X \in G}} \ell_m(G) \ge \lambda. \tag{1}$$
No relationship is required between the source dimensions $n_k$ and the target dimensions $m$.

**Why (1) implies convergence.** If $\mathcal{P}$ contains a singleton poset, $\mathrm{La}(n, \mathcal{P}) = 0$ for all $n$. Otherwise set $L = \min_{P \in \mathcal{P}} |P| - 1$. By taking a linear extension of a smallest $P \in \mathcal{P}$, any chain of $L + 1$ elements contains a weak copy of $P$, so $\ell_n(\mathcal{F}) \le L$ and $|\mathcal{F}| / b_n \le \ell_n(\mathcal{F})$ for every $\mathcal{P}$-free family $\mathcal{F}$. Along a subsequence realizing $\limsup_n \mathrm{La}(n, \mathcal{P})/b_n$, take maximizers and retain only ranks within $n^{2/3}$ of $n/2$; by a binomial tail bound, the discarded portion is $o(b_n)$ even for the full Boolean lattice. Passing to a further subsequence where the retained Lubell mass converges to some $\lambda \ge \limsup_n \mathrm{La}(n, \mathcal{P})/b_n$, apply (1) to $I_m = \{j : |j - m/2| \le c\sqrt{m}\}$ for any fixed $c > 0$. By Stirling's formula, the minimum rank size on $I_m$ is $(e^{-2c^2} + o(1)) b_m$, giving $\liminf_m \mathrm{La}(m, \mathcal{P})/b_m \ge e^{-2c^2}\lambda$. Letting $c \downarrow 0$ yields convergence.

Whole-family transfer is necessary because restricting a single near-optimal family to a bounded rank window can lose a constant fraction of its size: for example, taking all sets containing element $1$ on rank $\lfloor n/2 \rfloor - \lfloor n^{1/4} \rfloor$ and all sets missing element $1$ on rank $\lfloor n/2 \rfloor + \lfloor n^{1/4} \rfloor$ produces a $2$-level-style antichain of total size $(1 + o(1))b_n$ whose two parts each have size $(1/2 + o(1))b_n$ and diverge in rank.

---

## 2. Proof of the Extraction and Slicing Components

### 2.1 Extracting marked heights

In dimension $d$, a **marked height** with mark bound $K$ consists of a nonincreasing integer function $h : B_d \to \mathbb{Z}$ normalized by $h(\varnothing) = 0$ (representing heights up to a common additive constant) and a mark set $M(x) \subseteq [-K, K] \cap \mathbb{Z}$ at each vertex $x \in B_d$. Its marked points are $\{(x, h(x) + s) : x \in B_d,\, s \in M(x)\}$ ordered in the product $B_d \times \mathbb{Z}$, where $(x, t) \le (y, v)$ means $x \subseteq y$ and $t \le v$ (strict when $(x, t) \ne (y, v)$). A **marked-height system** specifies a probability law on these objects for each $d \ge 0$ such that every vertex has the same expected mark count $r \ge 0$, every edge drop $h(x) - h(x \cup \{i\})$ ($i \notin x$) has the same distribution $A$ with $\mathbb{E} A \le 1$, each column has at most $L$ marks, and almost surely the marked points avoid a fixed finite nonempty list $\mathcal{Q}$ of nonempty finite posets.

**Labels and insertion.** Assume source families $\mathcal{F}_k \subseteq B_{n_k}$ are $\mathcal{P}$-free on ranks $[l_k, u_k]$ with $l_k, n_k - u_k \to \infty$, and $\ell_{n_k}(\mathcal{F}_k) \to \lambda > 0$. Set $w_k = \lceil (u_k + n_k)/2 \rceil$. Introduce one label for each nonempty proper order ideal of each $P \in \mathcal{P}$ (with inherited order), one label for each chain of length $1, \ldots, L$ (counting elements), and a dummy label. A label $Q$ has **occurred** at $X$ if $\mathcal{F}_k \cap 2^X$ contains a weak copy of $Q$ or if $|X| \ge w_k$; the dummy label tests only $|X| \ge w_k$. These are monotone increasing events.

For fixed $d \ge 0$ and large $n$, sample $d$ distinct ordered horizontal coordinates uniformly from $[n]$ and an independent uniform maximal chain $(V_t)_{0 \le t \le n-d}$ on the remaining coordinates, indexed by size. For $x \in B_d$ set
$$H_Q(x) = \min\{t : Q \text{ has occurred at } x \cup V_t\}.$$
For large $n$ we have $0 < l_k - d \le H_Q(x) \le w_k < n - d$, and $H_Q$ is nonincreasing in $x$. For each chain label $Q$ and column $x$, record a flag indicating whether $x \cup V_{H_Q(x)} \in \mathcal{F}_k$. These flags capture every hit of $\mathcal{F}_k$ in column $x$ (with coincidences counted once), since a hit at time $t < w_k$ strictly extends a longest chain of $\mathcal{F}_k$ inside $x \cup V_{t-1}$.

Retain all pairwise integer differences between heights (across all labels and columns) together with the flags. Two exact finite-sample properties hold:

1. **Consistency and symmetry.** Fixing a horizontal bit to $1$ or $0$ yields the $(d-1)$-dimensional law (inserting that bit first or last in the vertical permutation shifts all times by $+1$ or $0$, leaving all differences unchanged). Permuting horizontal coordinates preserves the law.
2. **Insertion identity.** Work in $d = 1$ with columns $0, 1$. Placing the horizontal coordinate at position $s \in \{1, \ldots, n\}$ of the full permutation makes it trigger the first occurrence of $Q$ if and only if
   $$H_Q(1) + 1 \le s \le H_Q(0). \tag{2}$$
   Because each fixed $s$ yields a uniform full permutation and every full permutation has exactly one first-occurrence position for $Q$, summing over $s$ gives $\mathbb{E}[H_Q(0) - H_Q(1)] = 1$. More generally, the expected number of eligible positions $s$ whose full data satisfy any event $E$ equals the $d = 0$ probability of $E$.

**Compactification and conditioning.** Compactify $\mathbb{Z}$ to $\mathbb{Z} \cup \{-\infty, +\infty\}$ with the order topology so each fixed dimension lies in a compact metric space. Extract a diagonal subsequence along which the laws converge weakly in every dimension $d \ge 0$. Since restriction is a projection, consistency persists. For every edge and label, $\Pr(H_Q(x) - H_Q(x \cup \{i\}) > R) \le 1/R$ by Markov's inequality, a clopen event that passes to the limit; thus same-label differences across $B_d$ remain finite almost surely. Moreover, because the limiting configuration space is countable, every positive-mass limiting configuration is approached by finite configurations whose finite entries eventually match exactly and whose infinite entries diverge with the indicated sign.

Partition the labels by finite limiting time differences in a column, ordered by increasing times. This ordered partition $\tau$ is identical across columns almost surely and independent of $d$. For every label $Q$ and every positive-probability partition $\rho$,
$$\mathbb{E}[H_Q(0) - H_Q(1) \mid \tau = \rho] \le 1. \tag{3}$$
To prove (3), fix integers $B, M \ge 1$ and impose on the finite $1$-dimensional experiment the event that every label drop is at most $B$, within-part differences in column $0$ have absolute value at most $B$, and between-part gaps exceed $M + 2B + 2$ in the order of $\rho$. By monotonicity, every insertion shifts each $H_{Q'}$ into $[H_{Q'}(1), H_{Q'}(0) + 1]$, so the full times satisfy within-part bounds $3B + 2$ and between-part gaps $> M$. By Property 2, the bounded-event expected drop of $Q$ is at most the $d = 0$ probability of the latter clopen event. Passing to the limit, letting $M \to \infty$ (bounded convergence), and then $B \to \infty$ (monotone convergence) establishes (3).

**Transition forbidden lists.** The limiting expected number of distinct flagged times in dimension $0$ is $\lambda$. Choose a positive-probability partition $\rho$ whose conditional expected count is at least $\lambda$. The last group contains the dummy label and has no hits since $w_k - u_k \to \infty$; drop it and index the remaining groups $1, \ldots, s$ ($s \ge 1$ because $\lambda > 0$). Initialize $S_0(P) = \{\varnothing\}$ and form $S_j(P)$ by adjoining all ideals of $P$ whose label lies in group $j$ (never adding the full ideal $P$). Define
$$\mathcal{Q}_j = \{P[J \setminus I] : P \in \mathcal{P},\; I \subseteq J \text{ ideals of } P,\; I \in S_{j-1}(P),\; J \notin S_j(P)\}. \tag{4}$$
Each poset in $\mathcal{Q}_j$ is nonempty and $\mathcal{P} \subseteq \mathcal{Q}_j$. Whenever disjoint families $\mathcal{G}_1, \ldots, \mathcal{G}_s$ avoid $\mathcal{Q}_1, \ldots, \mathcal{Q}_s$ respectively and have no strict inclusion running backwards ($\mathcal{G}_i \ni X \subsetneq Y \in \mathcal{G}_j \implies i \le j$), their union is $\mathcal{P}$-free: the prefix ideals of any putative copy of $P$ must lie in $S_j(P)$ by induction, impossible at $j = s$ since $P \notin S_s(P)$.

For each group $j$, pick a representative label, take its relative limiting heights as $h$, and mark at each column the distinct offsets in $[-K, K]$ of flagged group-$j$ times from the representative. Any weak copy of $P[J \setminus I]$ in a positive-mass limiting configuration lifts to a weak copy in $\mathcal{F}_k$ for large $k$; if $I \ne \varnothing$, its label occurred earlier in column $\varnothing$ strictly below all selected points, combining to force $J$ to occur by the maximum selected time in column $\text{univ}$ (contradicting $\mathcal{P}$-freeness if $J = P$, or $J \notin S_j(P)$ otherwise). By monotone convergence as $K \to \infty$, choosing $K$ sufficiently large gives $\sum_{j=1}^s r_j \ge \lambda - \varepsilon$.

### 2.2 Slicing a marked system by a median

Fix one extracted system with forbidden list $\mathcal{Q}$, expected mark count $r$, column mark bound $L$, mark radius $K$, and edge-drop law $A$ satisfying $\mathbb{E} A \le 1$. Let $[a_m, b_m] \subseteq [0, m]$ be consecutive ranks with $c_1\sqrt{m} \le D_m = b_m - a_m + 1 \le c_2\sqrt{m}$ ($0 < c_1 \le c_2$), and let $T_m$ be the maximum Lubell mass of a $\mathcal{Q}$-free family on ranks $[a_m, b_m]$ in $B_m$.

**Vertical spread control.** Write $u_j$ for the average of $h$ on rank $j$ (normalized by $h(\varnothing) = 0$). Coupling uniform sets $X_a, X_b$ along a maximal chain gives $u_a \ge u_b$ and $\mathbb{E}(u_a - u_b) = (b - a)\mathbb{E} A \le b - a$. Revealing a uniform ordered $j$-element sample one coordinate at a time and coupling two alternate next choices by a transposition yields a Doob martingale whose increments $Z$ satisfy $\mathbb{E}(|Z| - R)_+ \le 2\mathbb{E}(A - R/2)_+$ by Jensen's inequality. Truncating increments to $[-R, R]$ and recentering gives a second moment at most $4mR^2$ plus an omitted $L^1$ term at most $4m\mathbb{E}(A - R/2)_+$. Dividing by $m$, sending $m \to \infty$, and then $R \to \infty$ proves
$$\sup_j \mathbb{E}|h(X_j) - u_j| = o(m). \tag{5}$$

Set $e = \mathbb{E}_X|h(X_a) - u_a| + u_a - u_b$, so $\mathbb{E}_X|h(X_j) - u_a| \le e$ for all $j \in [a, b]$ and $\mathbb{E} e = o(m)$. Pick deterministic $W$ with $\sqrt{m} + \mathbb{E} e = o(W)$ and $W = o(m)$, a sequence $\delta_m \downarrow 0$ such that data are **good** ($e \le \delta_m W$) with probability $1 - o(1)$ by Markov's inequality, and an odd integer $N$ satisfying
$$W^2 / m = o(N), \qquad N = o(W). \tag{6}$$

**Permutations, shifts, and median isolation.** Fix good data. For each $Q \in \mathcal{Q}$, greedily embed connected components of the comparability graph of $Q$ disjointly into the marked product until one fails; deleting the points of the earlier embeddings (at most $|Q|$ points) renders that component absent. Repeating sequentially over all $Q \in \mathcal{Q}$ removes at most a fixed constant number of points total and leaves pruned marks $M'(x)$ with average count $r'_j$ on rank $j$.

Sample $N$ independent uniform permutations $\sigma_i$ of $[m]$ and independent shifts $U_i \sim \mathrm{Unif}[-W, W]$, setting $H_i(x) = h(\sigma_i x) - u_a + U_i$. Let $t_x$ be the median of $\{H_i(x)\}_{i=1}^N$ and $i(x)$ its index (almost surely unique everywhere). Retain a column $x$ of rank $j \in [a, b]$ if $|t_x - \theta_j| \le \eta\sqrt{m}$ (where $\theta_j$ is the unique median of $H_i(x)$'s CDF $F_j$) and
$$|H_i(x) - t_x| > 2K + 1 \qquad (i \ne i(x)). \tag{7}$$
On retained columns place the marked points $(x, \lfloor t_x \rfloor + s)$ for $s \in M'(\sigma_{i(x)} x)$.

**Freeness.** Whenever two retained marked points in $x \subseteq y$ are comparable, $0 \le t_x - t_y < 2K + 1$. By (7) and monotonicity of each $H_i$, every index strictly below the median at $x$ stays strictly below the median at $y$; equal cardinality forces the lower index sets to coincide, and (7) at $y$ prevents $i(x)$ from moving above the median at $y$. Hence $i(x) = i(y)$. Consequently, every connected component of the comparability graph of any embedded copy lies in a single index $i$, forming a subset of a permuted, vertically integer-translated copy of the pruned product—impossible for the pruned component of each $Q \in \mathcal{Q}$. Thus every horizontal integer layer is $\mathcal{Q}$-free.

**Retention and layer count.** On good data, $F_j$ is $1/(2W)$-Lipschitz with density in $[(1 - 2\delta)/(2W), 1/(2W)]$ a.e. on $[-W/2, W/2]$, so $\theta_j \in [-W/4, W/4]$ eventually and $\theta_a - \theta_b \le (u_a - u_b)/(1 - 2\delta)$. By Chebyshev's inequality on counts below $\theta_j \pm \eta\sqrt{m}$, median concentration fails with probability $O(W^2/(N\eta^2 m)) = o(1)$. By uniform order-statistic gap bounds, (7) fails with probability $O(N(2K+1)/W) = o(1)$. Conditionally on $H_i(x) = t \in [-W/2, W/2]$, the permuted vertex $\sigma_i x$ is uniform on rank-$j$ vertices with $|h(\sigma_i x) - u_a - t| \le W$, excluding at most a $2\delta$ fraction; independence across indices gives expected retained marks at least $(r'_j - 2L\delta)(1 - o(1))$.

Weighting each retained point at vertex $x$ by $\binom{m}{|x|}^{-1}$, the expected total weight is at least $D_m(r - o(1))$ (pruning costs a constant and bad data cost $L D_m o(1)$). The used integer layers lie in $[\theta_b - \eta\sqrt{m} - K - 1, \theta_a + \eta\sqrt{m} + K]$, so their expected count is at most $(b_m - a_m)/(1 - 2\delta) + 2\eta\sqrt{m} + 2K + 2$. Dividing by $D_m = \Theta(\sqrt{m})$, letting $m \to \infty$, and then $\eta \downarrow 0$ yields $T_m \ge r - \varepsilon$ eventually.

### 2.3 Completing the proof

Given $\varepsilon > 0$, apply **L1** with error $\varepsilon / 2$ to obtain $s \ge 1$ systems and transition lists $\mathcal{Q}_j$. Partition $I_m = [a_m, b_m]$ into $s$ consecutive subintervals of lengths differing by at most $1$ (still $\Theta(\sqrt{m})$). Apply **L2** to each subinterval with error $\varepsilon / (2s)$, pick optimal $\mathcal{Q}_j$-free families on each subinterval, and take their union. Disjointness and forward rank order yield a $\mathcal{P}$-free family on $I_m$ of Lubell mass at least $\sum_{j=1}^s r_j - \varepsilon/2 \ge \lambda - \varepsilon$. This proves (1) and, via Section 1, **T1** and **T2**.

---

## 3. Formalized Claims

Every headline claim below corresponds 1-to-1 to an unconditional theorem verified in Lean 4.37.1 (`verification/lean/PosetConvergence/`), depending strictly on `[propext, Classical.choice, Quot.sound]`.

### T1 — Convergence for finite lists of forbidden posets
<a id="t1"></a>

**Statement (`PosetConvergence.weak_poset_convergence_list`).** For every fixed nonempty finite list `Ps : List FinPoset` of nonempty finite posets (`∀ P ∈ Ps, 0 < P.n`), there exists `π : ℝ` such that
$$\lim_{n \to \infty} \frac{\mathrm{LaList}(n, \mathrm{Ps})}{\mathrm{centralBinom}(n)} = \pi.$$

### T2 — Convergence for a single finite poset
<a id="t2"></a>

**Statement (`PosetConvergence.weak_poset_convergence_order`, `PosetConvergence.weak_poset_convergence`).** For every fixed nonempty finite partial order `(α, ≤)` (equivalently every `P : FinPoset` with `0 < P.n`), there exists `π : ℝ` such that
$$\lim_{n \to \infty} \frac{\mathrm{LaOrder}(n, \alpha)}{\mathrm{centralBinom}(n)} = \pi$$
(and likewise for `La n P / centralBinom n`), answering the limit-existence question of Griggs and Lu (2009) for weak forbidden subposets in the Boolean lattice.

### L1 — Marked-height extraction theorem
<a id="l1"></a>

**Statement (`PosetConvergence.extraction_theorem`).** For every fixed nonempty finite list `Ps` of nonempty finite posets, every sequence of `Ps`-free families `F k` in $B_{\mathrm{seq}(k)}$ supported on ranks `[l k, u k]` with `seq k → ∞`, `l k → ∞`, `seq k - u k → ∞`, and `lubellMass (seq k) (F k) → lam > 0`, and every `ε > 0`, there exist `s ≥ 1`, `sys : Fin s → MarkedSystem`, and an ideal chain `S` starting with `∅ ∈ S 0 P` and ending with `univ ∉ S s P` (for every `P ∈ Ps`) such that `(sys j).Qs = transitionList Ps (S j) (S (j + 1))` and `lam - ε ≤ ∑ j, (sys j).r`.

### L2 — Median slicing lemma
<a id="l2"></a>

**Statement (`PosetConvergence.slicing_lemma`).** For any `sys : MarkedSystem`, any rank-interval sequences `a, b : ℕ → ℕ` and constants `0 < c₁ ≤ c₂` such that eventually `a m ≤ b m ≤ m` and `c₁ √m ≤ b m - a m + 1 ≤ c₂ √m`, and every `ε > 0`, eventually
$$\mathrm{sys}.r - \varepsilon \le \mathrm{maxLubellInInterval}\; m\; \mathrm{sys.Qs}\; (a_m)\; (b_m).$$

---

## 4. Formalization and Exact Model Audit

The entire proof is formalized in Lean `v4.37.1` with Mathlib `v4.37.1` (`13,167` lines across 15 library modules, `PosetConvergence.lean`, and `AxiomsCheck.lean`). No `sorry`, `admit`, custom `axiom`, `unsafe`, `implemented_by`, or `@[extern]` appears anywhere in the development.

Key definitions in `PosetConvergence/Defs.lean` match the mathematical problem verbatim:

- `FinPoset` stores `(n : ℕ, lt : Fin n → Fin n → Prop, irrefl, trans)`.
- `HasWeakCopy P F` requires an injective map `f : Fin P.n → Finset (Fin n)` into `F` with `P.lt x y → f x ⊂ f y` (no condition on incomparable pairs).
- `HasWeakCopyOrder (α := α) F` states the same property for an arbitrary `[PartialOrder α]`, proved equivalent to `HasWeakCopy (finPosetOfPartialOrder α) F` (`hasWeakCopy_iff_order`), giving `LaOrder_eq_La`.
- `centralBinom n := Nat.choose n (n / 2)` and `lubellMass n F := ∑ X ∈ F, ((Nat.choose n X.card : ℝ))⁻¹`.
- `LaList`, `La`, `LaOrder`, and `maxLubellInInterval` are exact suprema over finite sets of valid families in `Finset (Finset (Fin n))`.

Minor formalization-level adjustments (none weakening any hypothesis or theorem statement):

- `occTime` in `Extraction.lean` carries the explicit hypothesis `w + d ≤ n` so column index arithmetic is well-typed for all `d`.
- The finite-sample matching radius in `ExtractionFinal.lean` uses `R := 2 * extRad ω + 1` to cover triangle-inequality bounds.
- `ExtractionLimit.lean` defines a self-contained `uniformPermPMF` to avoid `MeasurableSpace` instances required by `PMF.uniformOfFintype`.
- `toMarked` in `ExtractionFinal.lean` guards on `νc d ω ≠ 0` with a zero-height, empty-mark fallback outside the support.

The conditional reduction `transfer_of_extraction` in `Main.lean` composes cleanly with `extraction_theorem` and `slicing_lemma` inside `weak_poset_convergence_list` (and `weak_poset_convergence_list_of_extraction`). All audited declarations in `AxiomsCheck.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` (with `omitConnected` depending on no axioms).

---

## 5. Scope, Limitations, and Prior Work

**Scope and non-claims.**
- This result establishes existence of $\pi(\mathcal{P})$ without determining its value, rationality, integrality, or optimal extremal constructions.
- It gives no effective rate of convergence.
- Weak containment is used essentially both when concatenating transition families across cuts and when pruning disconnected components; no conclusion follows for induced (strong) forbidden subposets.
- The separate question of whether the *full* Lubell mass (allowing all ranks including $0$ and $n$) converges—Question 8.1 of Griggs and Li—is **not** formalized or claimed as a headline result in this package.
- Lean verifies logical correctness relative to Lean's kernel and the three standard axioms; it does not establish historical priority or novelty.

**Prior work and dated literature check (through 2027-01-01).**
- **Griggs and Lu (2009)**, *On families of subsets with a forbidden subposet*, *Combinatorics, Probability and Computing* 18, 731–748 ([arXiv:0807.3702](https://arxiv.org/abs/0807.3702), July 2008; doi:10.1017/S096354830999037X), asked whether $\lim_{n \to \infty} \mathrm{La}(n, H) / \binom{n}{\lfloor n/2 \rfloor}$ exists for all posets $H$, and if so, how it depends on $H$.
- **Griggs and Li (2012/2015)**, *Poset-free families and Lubell-boundedness*, [arXiv:1208.4241](https://arxiv.org/abs/1208.4241) (submitted August 2012; revised 3 March 2015), *J. Combin. Theory Ser. A* 134 (2015), 166–187, established convergence under Lubell-boundedness hypotheses and posed separate Lubell-limit questions.
- **Johnston and Lu (2013/2014)**, *Turán problems on non-uniform hypergraphs*, [arXiv:1301.1870](https://arxiv.org/abs/1301.1870) (9 January 2013), *Electron. J. Combin.* 21(4) (2014), proved Turán density existence for fixed finite edge-type sets (not growing Boolean-lattice rank ranges) and studied consecutive-layer densities.
- **Ellis, Ivan, and Leader (2024)**, *Turán densities for daisies and hypercubes*, [arXiv:2401.16289](https://arxiv.org/abs/2401.16289), *Bull. Lond. Math. Soc.* 56(12) (2024), doi:10.1112/blms.13171, disproved the Bukh–Griggs–Lu consecutive-level optimality conjecture.
- **Patkós and Tompkins (2026-08-18)**, *Crown-free families and forbidden subposets with $e(P) \in \{1, 2\}$*, [arXiv:2608.17580](https://arxiv.org/abs/2608.17580), separated lower limits from $e(P)$ and explicitly noted that $\pi(P)$ is "not known to exist for all posets $P$".
- **Patkós and Tompkins (2026-09-29)**, *Forbidden subposet problems in the linear lattice*, [arXiv:2609.37748](https://arxiv.org/abs/2609.37748) (abstract checked), treats the linear lattice $L_n(q)$ rather than the Boolean lattice.
- **Ai, Liu, and Song (2026-10-20)**, *Forbidden graded posets in middle levels: supersaturation, enumeration and randomness*, [arXiv:2610.28413](https://arxiv.org/abs/2610.28413) (v1), proves that for every fixed nonempty finite graded poset $P$ of height $h$ (all maximal chains having $h$ elements), the normalized extremal size $\operatorname{ex}_P(n) / \binom{n}{\lfloor n/2 \rfloor}$ converges as $n \to \infty$, together with enumeration, supersaturation, and random-family results (and an induced-copy analogue). Unlike our result, their extremal problem restricts host families to the fixed-height window $\mathcal{W}_{n,h}$ of $h$ consecutive middle levels of $B_n$ and applies only to graded posets, rather than arbitrary finite posets (or lists) in the full Boolean lattice $B_n$.
- **Patkós (2026-11-17/27)**, *Non-principality of forbidden subposet problems*, [arXiv:2611.23421](https://arxiv.org/abs/2611.23421) (abstract checked), proves non-principality for pairs of posets.

To our knowledge as of 2027-01-01, no prior published paper or preprint proves general convergence of $\mathrm{La}(n, P) / \binom{n}{\lfloor n/2 \rfloor}$ for all finite posets $P$. Recent preprints checked by abstract only, as well as any unpublished manuscripts not indexed in public search, remain residual priority uncertainty.

## Authorship and AI Assistance

The mathematical proof and Lean 4 formalization were generated through autonomous AI research and formalization workflows orchestrated under human direction, and checked end-to-end by the Lean 4.37.1 kernel.
