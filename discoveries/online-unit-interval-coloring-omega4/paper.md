# Online unit-interval coloring at clique number ω ≤ 4: seven colors are necessary and sufficient

**Slug:** `online-unit-interval-coloring-omega4` · **Category:** `Research Result` · **Published:** `2026-12-29` · **Version:** `1.0.0`

## Abstract

We prove that for every deterministic online coloring algorithm that receives exact closed unit intervals $[x, x+1]$ one by one, observes their real coordinates, and immediately assigns each interval an irrevocable color distinct from every earlier intersecting interval, **seven colors are necessary and sufficient** whenever the input has clique number $\omega \le 4$. For the lower bound, an explicit adaptive adversary presents at most 27 closed unit intervals of the form $[m/1000, (m+1000)/1000]$ with integer $0 \le m \le 13040$ and pairwise distinct endpoints on every play (so the lower bound also holds for open and half-open unit intervals), forcing a seventh color or a proper-coloring violation against every deterministic algorithm. For the upper bound, First-Fit uses at most 7 colors on every online unit-interval input with $\omega \le 4$. Offline, greedy coloring in order of increasing left endpoint uses at most 4 colors, yielding a strict competitive-ratio lower bound of $7/4$ at $\omega = 4$. The proof is **finite and computer-assisted (not formalized in a proof assistant)**, backed by both a 3,539-rule symbolic difference-constraint DAG (`verification/proof.dag`) and a directly checkable integer preorder tree (`verification/starts.txt.gz`, 1,846,628 canonical nodes and 814,505 canonical leaves). It applies only to fixed $\omega = 4$: it establishes no asymptotic improvement and makes no claim of minimal forcing horizon. As of 29 December 2026, to our knowledge based on a targeted literature search, no prior proof resolves the exact-unit case at $\omega \le 4$; priority remains provisional.

## 1. Problem, Prior Work, and Contribution

### 1.1 Problem statement

In the **online unit-interval coloring game** with clique bound $\omega$, an adversary (Builder) presents unit intervals $I_1, I_2, \dots$ on $\mathbb{R}$ one by one. Upon seeing the exact real coordinates of $I_t = [x_t, x_t + 1]$, a deterministic Algorithm immediately and irrevocably assigns a color $c(I_t)$ distinct from $c(I_s)$ for every earlier $s < t$ with $I_s \cap I_t \neq \emptyset$, subject to the global promise that the resulting graph has clique number at most $\omega$ (no $\omega + 1$ intervals share a common point). We determine the exact worst-case optimal number of colors at $\omega = 4$.

The representation model is critical. Offline, proper interval graphs (no interval contains another) and unit interval graphs (all intervals have length exactly $1$) coincide. Online, however, preserving proper containment does **not** guarantee realizability at unit length while keeping earlier coordinates fixed. For instance, two disjoint unit intervals with starts $0$ and $1.5$ admit a unit interval intersecting both, whereas starts $0$ and $3$ do not—even though both prefixes represent the exact same ordered pair of disjoint intervals. Consequently, a lower-bound strategy for proper (variable-length) representations does not automatically transfer to an algorithm that sees exact unit coordinates.

### 1.2 Closest prior work

- **Israel R. Curbelo (2026)**, *"An improved asymptotic lower bound for online unit interval coloring"*, arXiv:2612.41520v1, submitted **24 December 2026** (Theorem 1.1 and §2). Explicitly studies closed unit intervals with immediate irrevocable coloring and separately distinguishes the proper-representation model. Its lower bound $\lfloor (8\omega + 1)/5 \rfloor$ yields $\lfloor 33/5 \rfloor = 6$ at $\omega = 4$.
- **Israel R. Curbelo and Hannah R. Malko (2025)**, *"On the on-line coloring of unit interval graphs with proper interval representation"*, *Discrete Mathematics & Theoretical Computer Science* 27(2), Article 4 (2025), DOI: `10.46298/dmtcs.14088`, arXiv:2401.05648 (Theorem 1.1 and §§2–3). Proves that 7 colors are forced at $\omega \le 4$ under a **proper interval representation** where interval lengths may vary.
- **Csaba Biró and Israel R. Curbelo (2023)**, *"Improved lower bound on the on-line chain partitioning of semi-orders with representation"*, *Discrete Mathematics* 346(12), Paper No. 113656, DOI: `10.1016/j.disc.2023.113656`, arXiv:2111.04790 (Theorem 1.1). Gives $\lceil 3\omega/2 \rceil$ for $\omega \ge 2$, which evaluates to $6$ at $\omega = 4$.
- **Leah Epstein and Meital Levy (2005)**, *"Online interval coloring and variants"* (author-hosted text, Theorems 3–5). Establishes a tight $2\omega - 1$ lower bound for First-Fit and forces $3k$ colors against arbitrary online algorithms at clique number $2k$ (giving $6$ at $\omega = 4$).
- **Piotr Micek (2008)**, *"On-line chain partitioning of semi-orders"*, Ph.D. thesis, Jagiellonian University, Kraków. Establishes that $2\omega - 1$ colors (so $7$ at $\omega = 4$) are forced when *no* geometric representation is given, whereas the exact unit-interval case remained open between $6$ and $7$.
- **Hal A. Kierstead and William T. Trotter (1981)**, *"An extremal problem in recursive combinatorics"*, *Congressus Numerantium* 33, 143–153. Resolves general interval orders with the bound $3\omega - 2$ (and Chrobak and Ślusarek give the represented general-interval counterpart); these do not imply lower bounds for exact unit coordinates.

**Provisional priority statement.** As of **29 December 2026**, to our knowledge based on a targeted literature search covering online unit-interval coloring, online chain partitioning of represented semiorders, and width-four / seven-color formulations, no prior proof establishes that 7 colors are necessary for online coloring of **exact unit intervals** at $\omega \le 4$. Because of the recency of Curbelo (arXiv:2612.41520v1, 24 December 2026) and the possibility of unindexed material, priority remains provisional and unconfirmed pending broader review.

### 1.3 Summary of contributions

- `T1` (§3): Exact optimal color count (7 necessary and sufficient) for deterministic online coloring of exact unit intervals with $\omega \le 4$, via a finite computer-assisted 27-arrival adaptive forcing tree and the matching First-Fit upper bound.
- `C1` (§3): Standalone symbolic difference-constraint DAG (`verification/proof.dag`, 3,539 rules, height 27) and quantized exact-integer preorder stream (`verification/starts.txt.gz`, 1,846,628 canonical nodes, 814,505 canonical leaves).

## 2. Setup, Definitions, and Assumptions

- An interval with left endpoint $x \in \mathbb{R}$ is the closed unit interval $I(x) = [x, x+1]$. Two intervals $I(x)$ and $I(y)$ intersect iff $|x - y| \le 1$.
- On the scaled integer grid used by the witness, each integer $m$ encodes $I(m/1000) = [m/1000, (m+1000)/1000]$, with unit $U = 1000$. Two scaled intervals intersect iff $|m_1 - m_2| \le 1000$, and have a coincident endpoint iff $|m_1 - m_2| \in \{0, 1000\}$.
- A set of closed unit intervals contains a clique of size $5$ iff some five intervals share a common point, which holds iff some five consecutive sorted starts $s_i \le s_{i+1} \le s_{i+2} \le s_{i+3} \le s_{i+4}$ satisfy $s_{i+4} - s_i \le 1$ (equivalently, $\le 1000$ in scaled units). Proof: if five intervals share $p$, their smallest start is $\ge p - 1$ and largest is $\le p$, so their span is $\le 1$; conversely, if five sorted starts satisfy $s_{i+4} - s_i \le 1$, then $s_{i+4} \in \bigcap_{j=0}^{4} [s_{i+j}, s_{i+j}+1]$.
- The algorithm is **deterministic**, receives exact coordinates of each arriving interval, may retain arbitrary private state, clock, arrival count, and full coordinate/label history, and may pick arbitrary color names. An adaptive adversary observing replies defeats any randomized algorithm on every realized play as well, though this does not bound the expected color count against an oblivious adversary.
- No proof-assistant formalization is claimed. The finite verification relies on standalone Python standard-library scripts and optional C++20 verification code.

## 3. Main Results

<a id="t1"></a>
### Theorem 1 (`T1`): seven colors are necessary and sufficient for online unit-interval coloring at ω ≤ 4

Let $\mathcal{A}$ be any deterministic online coloring algorithm that receives closed unit intervals $[x, x+1]$ one by one, observes their exact real coordinates, and immediately assigns each interval an irrevocable color distinct from every earlier intersecting interval. Under the promise that the input graph has clique number $\omega \le 4$:

1. **Lower bound (necessity).** There exists an adaptive adversary that presents at most $27$ closed unit intervals, each of the form $[m/1000, (m+1000)/1000]$ with integer $0 \le m \le 13040$, maintaining $\omega \le 4$ and pairwise distinct endpoints on every play, on which $\mathcal{A}$ must either use a seventh color or assign equal colors to two intersecting intervals. Because no two endpoints coincide on any play, the same strategy establishes the lower bound for open and half-open unit intervals as well. Simulating $\mathcal{A}$ against the strategy yields a fixed bad sequence for $\mathcal{A}$.
2. **Upper bound (sufficiency).** First-Fit colors every online input of closed (or open, or half-open) unit intervals with $\omega \le 4$ using at most $7$ colors.
3. **Competitive ratio at fixed $\omega = 4$.** Offline greedy coloring in increasing order of left endpoint uses at most $\omega = 4$ colors, and every terminal configuration of the adversary achieves $\omega = 4$, establishing a strict competitive-ratio lower bound of $7/4$ at $\omega = 4$.

**Scope and caveats.** This is a **finite, computer-assisted proof** (not formalized in a proof assistant) for fixed $\omega = 4$. It establishes **no improved asymptotic bound** for general $\omega$ and makes **no claim of minimal forcing horizon** (only that at most $27$ arrivals suffice).

<a id="c1"></a>
### Certificate (`C1`): symbolic difference-constraint DAG and exact integer preorder witness

The proof of the lower bound in `T1` is witnessed by two mutually consistent, self-contained artifacts in `verification/`:

1. **Symbolic certificate (`verification/proof.dag`).** SHA-256 `48c2a36f7338a1b642913d566d58ff0ea3ecae260713d8ac86fe004be75c0e7b`. Contains $3{,}539$ strict difference-constraint rules of maximum height $27$, with $10{,}722$ conflict references and $9{,}716$ continuation references, rooted at the empty word with wall constraint $x_1 - x_0 > 14$. Every rule passes all-pairs shortest-path projection elimination in `verification/check_dag.py` (nominal tree upper bounds: $1{,}436{,}225{,}059$ nodes, $642{,}586{,}320$ leaves).
2. **Integer preorder tree (`verification/starts.txt.gz`).** SHA-256 `7fc8c3de683778061d8d27bcf3aa58832fb8ad7720e19ef0fc7d5267b480c95a`. Contains $1{,}846{,}628$ canonical nodes and $814{,}505$ canonical leaves (depths $10$ through $27$, with $10{,}200$ canonical leaves at depth $27$), all starts in $[0, 13.040]$ on the $0.001$ grid with zero coincident endpoints. Expanding and quantizing `verification/proof.dag` reproduces the decompressed stream byte for byte. Weighted canonical-branch enumeration (summing exact permutation weights across the $1{,}846{,}628$ canonical nodes and $814{,}505$ canonical leaves) gives $1{,}328{,}288{,}419$ labeled positions and $586{,}443{,}600$ labeled leaves ($= 814{,}505 \times 6!$).

## 4. Method, Construction, and Evidence

### 4.1 Upper bound and offline bound

Consider any newly arriving unit interval $I(x) = [x, x+1]$. Every earlier unit interval $I(y)$ intersecting $I(x)$ satisfies $|y - x| \le 1$, so it contains either $x$ (when $y \le x$), or $x+1$ (when $y \ge x$), or both (when $y = x$). Because the clique number is at most $\omega = 4$, at most $\omega - 1 = 3$ earlier intervals can cover $x$, and at most $\omega - 1 = 3$ earlier intervals can cover $x+1$. Hence at most $2(\omega - 1) = 6$ earlier intervals intersect $I(x)$ in total, forbidding at most $6$ colors. First-Fit therefore always finds a free color among $\{1, \dots, 7\}$.

Offline, sort the intervals by non-decreasing left endpoint and apply First-Fit. When $I(x)$ is colored, every earlier interval intersecting $I(x)$ has left endpoint $y \le x$ and therefore covers $x$. Since $\omega \le 4$, at most $3$ earlier intervals cover $x$, so at most $4$ colors are used.

Finally, at any terminal leaf of the forcing tree, all $6$ colors are forbidden at the final interval $I(x)$. Because at most $3$ earlier intervals cover $x$ and at most $3$ cover $x+1$, exactly $3$ earlier intervals must cover $x$ (all of distinct colors) and exactly $3$ must cover $x+1$ (the remaining $3$ colors). Together with $I(x)$ itself, these form a clique of size $4$, so $\omega = 4$ is achieved on every terminal play. This gives the strict competitive-ratio lower bound $7/4$ at $\omega = 4$.

### 4.2 Direct integer tree verification and canonical relabeling

The file `verification/starts.txt.gz` decompresses to a stream of $1{,}846{,}628$ integers, one per line, encoding the adversary tree in depth-first preorder. No colors, terminal flags, counts, subtree sizes, adjacencies, or clique witnesses are stored in the file. Decoding proceeds recursively from an empty history:

1. Read one integer $m$ at the current node, fixing the next interval $I(m/1000)$ before the algorithm responds. Require depth $k \le 27$ and $0 \le m \le 13040$.
2. Reject any endpoint coincidence ($|m - m'| \in \{0, 1000\}$ for an earlier start $m'$).
3. Sort all starts seen so far on the current play and reject if any five consecutive sorted starts $s_i, \dots, s_{i+4}$ satisfy $s_{i+4} - s_i \le 1000$ (no 5-clique).
4. Compute the blocked colors $B = \{c : |m - m'| \le 1000 \text{ for some earlier } (m', c)\}$. If $B = \{0, 1, 2, 3, 4, 5\}$, the node is a terminal leaf (all six colors are blocked) and has no children.
5. Otherwise, let $U$ be the set of colors already used in the history. Recursively read one child for each $c \in (U \cup \{\min(\{0,\dots,5\} \setminus U)\}) \setminus B$ in increasing order (every legal previously used color, plus one canonical representative for all unused colors if $U \subsetneq \{0,\dots,5\}$).
6. Require exact end-of-file after returning from the root.

**Why canonical first-use relabeling covers arbitrary algorithms.** Given any history produced by $\mathcal{A}$ using at most $6$ distinct literal labels (even drawn from a larger alphabet), maintain an injective map $\phi$ sending each distinct literal label actually used to $\{0, \dots, |U|-1\}$ in order of first occurrence. At a node where the adversary presents $I(m/1000)$:
- If $\mathcal{A}$ replies with an illegal color (already assigned to an earlier intersecting interval), $\mathcal{A}$ violates proper coloring immediately.
- If $\mathcal{A}$ replies with a legal previously used label $\ell$, follow the child indexed by $\phi(\ell)$.
- If $\mathcal{A}$ replies with a legal fresh label $\ell$ (never used in the history) and $|U| < 6$, extend $\phi$ by $\phi(\ell) = |U|$ and follow the fresh-color child.
- If $|U| = 6$ and all six colors are blocked, any legal reply uses a seventh distinct label.

Crucially, the next interval $I(m/1000)$ is fixed before $\mathcal{A}$'s reply and is identical across all algorithms reaching the same canonical history. Meanwhile, $\mathcal{A}$ retains its actual literal labels, exact coordinates, arrival clock, and full private history, and may behave differently along branches that differ only by a permutation of label names. By backward induction on remaining depth from the leaves, every deterministic algorithm fails within $27$ arrivals.

As an additional cross-check in C++, `verification/tree.cpp` checks clique size directly by counting overlaps at each candidate left endpoint and counts the $1{,}328{,}288{,}419$ labeled positions and $586{,}443{,}600$ leaves ($= 814{,}505 \times 720$) by **weighted canonical-branch enumeration**, summing exact permutation weights (multiplying by $6 - \text{used}$ when a new color is introduced and $1$ otherwise) across the $1{,}846{,}628$ canonical nodes and $814{,}505$ canonical leaves.

### 4.3 Symbolic difference-constraint certificate (`proof.dag`)

The adversary begins with starts $6.322$ and $9.755$ (distance $3.433 \in (3, 4)$). If the algorithm assigns the same color to both, the next start is $8.602$; if different colors, the next start is $5.125$. Both branches force a seventh color against every deterministic algorithm.

In `verification/proof.dag`, each row `[id, word, g, extra, replies]` states a finite induction rule for a contiguous window of colored starts described by canonical color pattern `word`, flanked by two excluded wall points (indices $0$ and $n+1$). Each constraint `[i, j, b]` encodes the strict inequality $x_j - x_i < b$. The rule asserts that for every real placement of the window and walls satisfying strict ordering, $\omega \le 4$, same-color separation $> 1$, and all constraints in `extra`, there exists a **single common coordinate** $y$ at insertion slot `g` (strictly more than $1$ from both walls and preserving $\omega \le 4$) such that every legal color reply either conflicts with an existing point of that color (`[-1, a]`) or lands in an earlier solved rule on a contiguous subword containing the inserted point (`[ref, offset]`).

Crucially, quantifier order is enforced: `check_dag.py` inserts an uncolored point `g`, conjoins the constraints of all conflict and continuation replies, computes the all-pairs shortest-path closure under strict inequalities (requiring all diagonal cycles strictly positive), and verifies that projecting away `g` yields no stronger constraint on the parent points than was already implied by the parent assumptions. Thus a single coordinate $y$ works simultaneously for all replies. Any dropped points outside the walls remain strictly more than $1$ away from every subsequent insertion, so they cannot affect future intersections.

### 4.4 Empirical statistics of the verified tree

From `verification/verify_tree.py` and `verification/tree.cpp`:

| Quantity | Value |
| :--- | ---: |
| Canonical nodes (including terminal presentations) | 1,846,628 |
| Canonical leaves | 814,505 |
| Expanded positions (all physical labels $0,\dots,5$) | 1,328,288,419 |
| Expanded leaves ($814{,}505 \times 6!$) | 586,443,600 |
| Earliest / latest terminal arrival | 10 / 27 |
| Canonical leaves at depth 27 | 10,200 |
| Range of starts (original units) | $[0, 13.040]$ |
| Minimum positive start separation on any play | $0.001$ |
| Minimum distance from contact threshold $1$ | $0.001$ |
| Smallest span of five consecutive starts | $1.001$ |
| Smallest / largest start span at a leaf | $3.433$ / $11.191$ |

Leaf counts by arrival depth: `(10, 7), (11, 202), (12, 1766), (13, 8600), (14, 24380), (15, 45493), (16, 61207), (17, 64260), (18, 42496), (19, 34501), (20, 41097), (21, 56784), (22, 90704), (23, 120748), (24, 107036), (25, 68800), (26, 36224), (27, 10200)`.

### 4.5 Concrete walkthrough and negative controls

Using `python3 -I verification/play.py`, one can interactively follow any branch of `starts.txt.gz`. For example, the least-legal-label player (First-Fit on this branch) opens with `[6.322, 7.322] → a`, `[9.755, 10.755] → a`, `[8.602, 9.602] → a`, and is forced to lose at arrival 12 on `[7.609, 8.609]` where six blockers carry all six colors: starts `6.610, 6.654, 7.603` (colors `e, c, f`) to the left and `7.617, 8.602, 8.604` (colors `b, a, d`) to the right. This is an illustration of a single branch; the theorem covers every legal sequence of replies up to 27 arrivals.

The script `verification/reject.py` verifies nine negative controls against the Python checkers (truncated tree after root, five overlapping intervals, touching endpoints at distance 1000, out-of-range coordinate 13041, omitted final leaf, omitted symbolic reply, impossible root wall gap, insufficient projection room, and false conflict reference); all nine are rejected. As an additional internal check (not bundled in this package), separate C++ and Z3/Python checkers confirmed all counts and rejected 11 mutated inputs (including trailing data and a legal 27-arrival prefix needing another move).

### 4.6 Rebuilding the integer witness from `proof.dag`

`verification/replay.sh` runs `verify_tree.py` and `check_dag.py`, then compiles and runs three C++20 programs: `expand.cpp` (places dyadic midpoints satisfying the DAG rules), `quantize.cpp` (projects and quantizes all plays onto integer units with `U = 1000` preserving strict orders and non-coincidence), and `tree.cpp` (counts all $1{,}328{,}288{,}419$ labeled positions and $586{,}443{,}600$ leaves by weighted canonical-branch enumeration across the $1{,}846{,}628$ canonical nodes and $814{,}505$ canonical leaves), and compares the rebuilt preorder stream byte for byte against `gzip -dc verification/starts.txt.gz`. Total runtime is approximately 16 seconds on modern hardware.

### 4.7 Limitations and remaining uncertainties

- **Not formalized in a proof assistant:** Correctness rests on concise, internally checked Python and C++ verifiers (plus an internal unbundled Z3 check of `proof.dag`), not a machine-checked Lean/Coq proof.
- **Finite fixed parameter ($\omega = 4$):** No asymptotic improvement over Curbelo (2026) is obtained or claimed.
- **Non-minimal horizon:** Only $27$ arrivals is proved sufficient; the minimum forcing horizon is not established.
- **Adversary model:** The lower bound applies to deterministic algorithms (and randomized algorithms against an adaptive adversary), not randomized algorithms against an oblivious adversary.
- **Priority status:** Provisional as of 29 December 2026, pending broader literature and peer review.

## References

1. Israel R. Curbelo, *"An improved asymptotic lower bound for online unit interval coloring"*, arXiv:2612.41520v1, 24 December 2026. <https://arxiv.org/pdf/2612.41520>
2. Israel R. Curbelo and Hannah R. Malko, *"On the on-line coloring of unit interval graphs with proper interval representation"*, *Discrete Mathematics & Theoretical Computer Science* 27(2), Article 4 (2025), DOI: `10.46298/dmtcs.14088`, arXiv:2401.05648. <https://dmtcs.episciences.org/en/articles/14088>
3. Csaba Biró and Israel R. Curbelo, *"Improved lower bound on the on-line chain partitioning of semi-orders with representation"*, *Discrete Mathematics* 346(12), Paper No. 113656 (2023), DOI: `10.1016/j.disc.2023.113656`, arXiv:2111.04790. <https://arxiv.org/pdf/2111.04790>
4. Leah Epstein and Meital Levy (2005), online unit/proper interval coloring lower bound ($3k$ at clique number $2k$, tight $2\omega - 1$ for First-Fit). <https://math.haifa.ac.il/lea/cibbsr.pdf>
5. Piotr Micek (2008), *"On-line chain partitioning of semi-orders"*, Ph.D. thesis, Jagiellonian University, Kraków.
6. Hal A. Kierstead and William T. Trotter (1981), *"An extremal problem in recursive combinatorics"*, *Congressus Numerantium* 33, 143–153. <https://trotter.math.gatech.edu/papers/29.pdf>
