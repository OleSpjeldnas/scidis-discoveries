# Square-root sample verification for unions of planar rectangles

## Abstract

For every integer k ≥ 2, every 0 < ε < 1/8, and every Borel distribution of binary-labeled points in the unit square, a one-message proper PAC verification protocol for unions of at most k disjoint closed axis-aligned rectangles uses O(√k log⁵(k/ε)/ε²) labeled verifier samples, with completeness at least 0.97 and probability of an accepted output whose error exceeds the optimum by more than ε at most 0.1. The message uses exact real numbers and the verifier carries out an exhaustive search.

## 1. Problem, Prior Work, and Contribution

Bun, Desai, and Ferreira Pinto define distribution-free PAC verification in Definition 1.8 of *Testing Distributions Against Bounded Distinguishers*. Their Theorem 1.10 gives a verifier sample bound with exponent 6/7 in the number of rectangles in any fixed dimension. Here the planar exponent is 1/2, with logarithmic factors. The proof combines sparse signed discrepancies on dyadic boxes with explicit checks on mass lost at the boundary of a quantile grid.

## 2. Setup, Definitions, and Assumptions

* `X = [0,1]^2`. `F_k` = indicators of unions of **at most** `k` pairwise-disjoint closed
  axis-aligned rectangles. The empty union is allowed, so `0 ∈ F_k`. We identify `h` with the set `{h = 1}`.
* For a Borel probability measure `D` on `X × {0,1}`: `μ1(S) = D(S×{1})`, `μ0(S) = D(S×{0})`,
  `σ_D = μ1 − μ0`, `P_D(1) = μ1(X)`. Then `err(h,D) = μ0(h) + μ1(X − h) = P_D(1) − σ_D(h)`. Hence
  `opt(D) := inf_{h∈F_k} err(h,D) = P_D(1) − Φ_k(σ_D)`, with `Φ_k(σ) := sup_{R∈F_k} σ(R)`.
  The infimum need not be attained, because limits of disjoint rectangles may touch. Every argument below
  therefore uses near-minimisers.
* `G(D,ε) := {h ∈ F_k : err(h,D) ≤ opt(D) + ε}`. For `ε > 0`, this set
  is never empty, because `opt(D)` is an infimum over `F_k`.
* `Δ(X×{0,1})` is the set of all Borel probability measures on `X×{0,1}`.

**Model (pinned; Definition 1.8 of Bun, Desai & Ferreira Pinto, arXiv:2607.15645).** We work in the
distribution-free setting `D_comp = D_sound = Δ(X×{0,1})`, with confidence parameter `δ = 1/3`, an integer
`k ≥ 2`, and `ε ∈ (0,1/8)`. A protocol consists of a verifier `V` and an honest prover `P_hon`:
* `V` draws `m_V` i.i.d. labelled samples from the unknown `D`. These samples, and `V`'s randomness, are
  private. `V` interacts with a computationally unbounded prover; communication and rounds are unbounded.
  The honest prover may receive an explicit description of `D`. At the end, `V` outputs either a **proper**
  hypothesis `h_V ∈ F_k` or `reject`.
* **Completeness.** For every Borel `D ∈ Δ(X×{0,1})`, interaction with `P_hon` gives
  `P(h_V ≠ reject and err(h_V,D) ≤ opt(F_k,D) + ε) ≥ 1 − δ = 2/3`.
* **Soundness.** Fix any Borel `D ∈ Δ(X×{0,1})` and any prover `P'`, possibly malicious and computationally
  unbounded, which may depend on `D`, `ε` and `δ`. Its messages may be randomized, but they are measurable and
  independent of `V`'s private samples. Then `P(h_V = reject or err(h_V,D) ≤ opt(F_k,D) + ε) ≥ 1 − δ = 2/3`.
* `m*(k,ε)` is the minimum of `m_V` over all protocols that satisfy completeness and soundness.
* Prover messages may contain finitely many real numbers. This convention is unavoidable, since the
  verifier's own output `h_V ∈ F_k` is in general specified by `4k` reals. The protocol of Theorem 1 is
  **one-message**: the prover sends a finite tuple of reals and bits, and the verifier sends nothing.



## 3. Main Results

<a id="t1"></a>

**T1.** For every integer k ≥ 2, every 0 < ε < 1/8, and every Borel distribution of binary-labeled points in the unit square, a one-message proper PAC verification protocol for unions of at most k disjoint closed axis-aligned rectangles uses O(√k log⁵(k/ε)/ε²) labeled verifier samples, with completeness at least 0.97 and probability of an accepted output whose error exceeds the optimum by more than ε at most 0.1.

## 4. Method, Construction, and Evidence

**Lemma 3.1 (quantile partition).** Let `ν` be a Borel probability measure on `[0,1]` and let `η ∈ (0,1]`.
Then `[0,1]` can be partitioned into at most `2⌊1/η⌋+1` nonempty intervals, listed left to right, such
that every interval that is not a singleton has `ν`-mass `≤ η`.

*Proof.* Let `F` be the CDF. Let `J = ⌊1/η⌋`, and let `t_j = inf{t ∈ [0,1]: F(t) ≥ jη}` for `j = 1..J`. The set is
nonempty because `F(1) = 1 ≥ Jη`. Then `t_1 ≤ … ≤ t_J`. By right-continuity, `F(t_j) ≥ jη`. For `t < t_{j+1}`,
`F(t) < (j+1)η`, so `F(t_{j+1}−) ≤ (j+1)η`. Take the distinct values among the `t_j` as singletons, and take
the open gaps `[0,t_1)`, `(t_j,t_{j+1})`, `(t_J,1]` (empty ones dropped). Then:
`ν([0,t_1)) = F(t_1−) ≤ η`; `ν((t_j,t_{j+1})) = F(t_{j+1}−) − F(t_j) ≤ η`; and
`ν((t_J,1]) = 1 − F(t_J) ≤ 1 − Jη < η`. When `t_j = t_{j+1}` the gap is empty. This gives at most `J` singletons and
at most `J+1` gaps. 

**Lemma 3.2 (inner rounding).** Let `C = (C_1,…,C_{n_x})` and `R = (R_1,…,R_{n_y})` be partitions of `[0,1]`
into intervals, listed left to right. A *grid rectangle* is `(∪_{a∈I} C_a) × (∪_{b∈J} R_b)` for index
intervals `I`, `J`. For a closed rectangle `Rect = [a,b]×[c,d]`, define `Rect'` as the product of the union of the
columns contained in `[a,b]` and the union of the rows contained in `[c,d]`. This union of columns is a union of
consecutive columns, so `Rect'` is a grid rectangle (possibly empty) and `Rect' ⊆ Rect`. Then
`Rect  −  Rect' ⊆ (β_x × [0,1]) ∪ ([0,1] × β_y)`. Here `β_x` is the union of at most 2 columns: those that meet
`[a,b]` without being contained in it. Every such column contains `a` or `b` and is not a singleton.
The same holds for `β_y`.

*Proof.* Let `(x,y) ∈ Rect − Rect'`. Then either the column `C ∋ x` is not contained in `[a,b]`, or the
row containing `y` is not contained in `[c,d]`. In the first case, `C` is an interval that contains
`x ∈ [a,b]` and some point outside `[a,b]`. By convexity it contains `a` or `b`. It contains at least two points,
so it is not a singleton. At most one column contains `a` and at most one contains `b`. 

**Lemma 3.3 (product-of-intervals sets are dominated by Φ_k).** Let `G_1,…,G_k ⊆ [0,1]^2` be pairwise disjoint
sets, each a product of two intervals of any type (possibly empty). Then for every finite signed Borel measure
`σ = μ1−μ0`, `σ(∪G_i) ≤ Φ_k(σ)`.

*Proof.* Each nonempty interval with endpoints `p ≤ q` is the increasing union of the closed intervals
`I_n = [p+δ_n, q−δ'_n]`, where `δ_n = 0` if `p` is included and `1/n` otherwise, and likewise for `δ'_n`. Set
`G_i^{(n)} = I_n × J_n ⊆ G_i`. These sets are closed and disjoint, and they increase to `G_i`. Their union lies in `F_k`. By
continuity from below of `μ1` and `μ0`, `σ(∪_i G_i^{(n)}) → σ(∪_i G_i)`. 

**Lemma 3.4 (dyadic decomposition).** Let `L ≥ 0`. A dyadic index interval of level `l` is
`{j2^l, …, (j+1)2^l−1} ⊆ {0,…,2^L−1}`. Every index interval `I ⊆ {0,…,2^L−1}` is the disjoint union of its
*maximal* dyadic subintervals, and at most **2** of them have any given level.

*Proof.* Any two dyadic intervals are nested or disjoint. Every singleton is dyadic. So the maximal dyadic
subintervals of `I` are disjoint and cover `I`. Suppose three of them, `I_1 < I_2 < I_3`, had the same level
`l < L`. Then `I_2`'s sibling at level `l` lies between `min I_1` and `max I_3`, so it lies in `I`. Hence `I_2`'s parent
lies in `I`, which contradicts maximality. At level `L` only one dyadic interval exists. 

**Corollary 3.5 (shapes).** A *shape* is `s = (l_x,l_y) ∈ {0..L}^2`. Its *boxes* are the products of a level-`l_x`
dyadic index interval and a level-`l_y` dyadic index interval. For each `s`, these boxes partition the
index grid. Let `R'_1,…,R'_k` be pairwise disjoint grid rectangles in `{0..2^L−1}^2`. Then the disjoint union of the
products of maximal pieces is a family `W = ∪_s W_s` of pairwise disjoint boxes with `|W_s| ≤ 4k`. For every
additive `ν`, `Σ_s Σ_{B∈W_s} ν(B) = ν(∪R'_i)`. Consequently some shape `s` has
`Σ_{B∈W_s} ν(B) ≥ ν(∪R'_i)/(L+1)^2`. 

**Lemma 3.6 (flattening).** Let `Ω` be finite, let `Q` be a distribution on `Ω`, and let `K ≥ 1` be an integer.
Set `b_ω = 1+⌊KQ(ω)⌋`, `Ω' = {(ω,j): 1 ≤ j ≤ b_ω}`, and `Q'(ω,j) = Q(ω)/b_ω`. For any distribution `P`, set
`P'(ω,j) = P(ω)/b_ω`. This is the law of `(ω,j)` when `ω ∼ P` and `j` is uniform and independent.
Let `Δ' = P'−Q'`. Then:
(a) `‖Q'‖_2^2 ≤ 1/K`.
(b) For `S ⊆ Ω`, `S' := {(ω,j): ω∈S}` satisfies `|S'| ≤ |S| + K·Q(S) ≤ |S|+K`.
(c) For signs `s_ω ∈ {±1}`, `Σ_{ω∈S} s_ω (P−Q)(ω) ≤ |S'|^{1/2} ‖Δ'‖_2`.

*Proof.* (a) `Σ_ω Q(ω)^2/b_ω ≤ Σ_ω Q(ω)/K`, because `b_ω > KQ(ω)`. (b) `b_ω ≤ 1+KQ(ω)`.
(c) The left side equals `Σ_{(ω,j)∈S'} s_ω Δ'(ω,j)`. Now apply Cauchy–Schwarz. 


### The one-sided flattened l2 test

**Lemma 4.1 (Poisson moments).** Let `X ∼ Poi(λ)`, `c ∈ ℝ`, and `Y = (X−c)^2 − X`. Then `E Y = (λ−c)^2` and
`Var Y = 2λ^2 + 4λ(λ−c)^2`.
*Proof.* Use `E X^n = Σ_i S(n,i) λ^i` (Stirling numbers of the second kind), expand, and simplify. The polynomial
identity is verified exactly in. 

**Lemma 4.2 (one-sided l2 tester).** Let `Ω` be finite and `Q` a known distribution on it. Let `P` be an
arbitrary unknown distribution on `Ω`. Let `w ≥ 1` be an integer, let `η ∈ (0,1]`, and let `A ≥ 600`.
*H1(w,η)*: there exist `S ⊆ Ω` with `|S| ≤ w` and signs `s` with `Σ_{ω∈S} s_ω(P−Q)(ω) ≥ η`.
*Tester:* flatten with `K = w` (Lemma 3.6). Take `M ∼ Poi(m)` samples with `m ≥ A√w/η^2`, and let
`X_{ω'}` be the counts. Compute `Z = Σ_{ω'} [(X_{ω'} − mQ'(ω'))^2 − X_{ω'}]`. Reject iff `Z > m^2 θ/2`,
where `θ := η^2/(2w)`. Then:
`P_{P=Q}(reject) ≤ 32/A^2` and, under H1, `P(accept) ≤ 1/10`.

*Proof.* The counts are independent, with `X_{ω'} ∼ Poi(mP'(ω'))`. By Lemma 4.1,
`EZ = m^2‖Δ'‖^2 =: m^2 D` and `Var Z = 2m^2‖P'‖^2 + 4m^3 Σ P'Δ'^2`.
*Null:* here `D = 0` and `Var = 2m^2‖Q'‖^2 ≤ 2m^2/w`. By Chebyshev,
`P(Z > m^2θ/2) ≤ 8‖Q'‖^2/(m^2θ^2) ≤ 32w/(m^2η^4) ≤ 32/A^2`.
*H1:* by Lemma 3.6(b,c), `|S'| ≤ 2w`, so `D ≥ η^2/(2w) = θ`. Acceptance requires `Z ≤ EZ/2`. By Chebyshev,
`P(accept) ≤ 4Var/(m^4D^2)`. The bounds `ΣP'Δ'^2 ≤ ‖P'‖_2‖Δ'‖_4^2 ≤ ‖P'‖ D`, `‖P'‖ ≤ ‖Q'‖+√D`, and
`‖P'‖^2 ≤ 2‖Q'‖^2+2D` give
`P(accept) ≤ 16‖Q'‖^2/(m^2D^2) + 16/(m^2D) + 16‖Q'‖/(mD) + 16/(m√D)`.
Substitute `‖Q'‖^2 ≤ 1/w`, `D ≥ η^2/(2w)`, `m ≥ A√w/η^2`, and `η ≤ 1`. The bound becomes
`≤ 64/A^2 + 32/A^2 + 32/A + 16√2/A ≤ 1/10` for `A ≥ 600`. 

The bound does not depend on `|Ω|`. This is why fine grids cost nothing: the per-shape cost is `O(√w/η²)`
whatever the number of cells.


### The verification protocol

**Parameters.** `k ≥ 2` and `ε ∈ (0,1/8)`. Set:
* `η_1 = ε/(80k)`, `n_max = ⌊160k/ε⌋+1`, `L = ⌈log2 n_max⌉`, `A = 600(L+1)`;
* `n_H = ⌈1000/ε^2⌉`, `m_poi = ⌈42600 (L+1)^5 √k / ε^2⌉` (the Poisson parameter; this is distinct from
  the sample complexity `m*(k,ε)`);
* `m_V = n_H + 2m_poi`.

**Prover message** `θ = (C, R, Q, h, e)`:
* `C` and `R` are partitions of `[0,1]` into `n_x, n_y ≤ n_max` **nonempty** intervals, listed left to right.
  Columns get 0-based indices `0..n_x−1`. Since `n_max ≤ 2^L`, the index grid is padded to `{0..2^L−1}`, and
  padded indices carry no mass.
* `Q` is a probability vector on `[n_x]×[n_y]×{0,1}`.
* `h ∈ F_k` and `e ∈ [0,1]`.

Notation: `σ_Q(cells) = Σ (Q(c,1) − Q(c,0))` and `P_Q(1) = Σ_c Q(c,1)`.

**Verifier.**
* (V1) Reject if the message is malformed. In particular, reject if `n_x > n_max` or `n_y > n_max`, if any
  interval of `C` or `R` is empty, or if `C` or `R` is not a partition of `[0,1]` listed left to right. Lemma 3.2's
  consecutive-columns property needs this. Also reject if some non-singleton column `a` has
  `Q_x(a) := Σ_{b,y}Q(a,b,y) > η_1`, or if the same holds for some row.
* (V2) Reject unless `Γ_k(Q) ≤ P_Q(1) − e + ε/10`. Here `Γ_k(Q)` is the maximum of `σ_Q` over unions of
  `≤ k` pairwise-disjoint grid rectangles. The verifier is computationally unbounded, and this is a finite search.
* (T1, T2) Use `n_H` samples to compute the empirical error `ê` of `h` and the empirical frequency `p̂` of `y=1`.
  Reject if `ê > e + ε/20` or if `p̂ < P_Q(1) − ε/20`.
* Poissonisation: draw `2m_poi` more samples and `M ∼ Poi(m_poi)`. Reject if `M > 2m_poi`; otherwise use the first `M`
  of these samples.
* (T3x) Apply Lemma 4.2 with `Ω = [n_x]×{0,1}`, each sample mapped to `(col(x), y)`, `Q` projected,
  `w = 2k`, and `η = ε/20`. (T3y) is the same with rows.
* (T4_s), for every shape `s ∈ {0..L}^2`: apply Lemma 4.2 with `Ω_s = boxes_s × {0,1}`, where the box containing
  `(col(x), row(y))` is used. Use `w = 8k` and `η_4 = ε/(5(L+1)^2)`.
* If nothing rejects, output `h`.

All `2+(L+1)^2` instances of Lemma 4.2 share the Poisson sample. This is allowed because each instance has
`m_poi ≥ A√w/η^2`: `42600(L+1)^5√k/ε^2 ≥ 600(L+1)·√(8k)·25(L+1)^4/ε^2`, and this also dominates the
T3 requirement `600(L+1)·√(2k)·400/ε^2` because `(L+1)^4 ≥ 16`.

**Honest prover** (knows `D`). It sends:
* `C` and `R` from Lemma 3.1, applied to the x- and y-marginals of `D` with `η_1`. This gives at most
  `2⌊80k/ε⌋+1 ≤ n_max` intervals.
* `Q =` the cell masses of `D`.
* Some `h` with `err(h,D) ≤ opt(D)+ε/10`.
* `e = err(h,D)`.

**Theorem 1.** For every `k ≥ 2`, every `ε ∈ (0,1/8)` and every Borel `D` on `X×{0,1}`:
(completeness) with the honest prover, `P(h_V = h ∈ G(D, ε/10)) ≥ 0.97`;
(soundness) for every prover in the sense of §0, `P(h_V ∉ G(D,ε) ∪ {reject}) ≤ 1/10`.
Since `0.97 ≥ 2/3`, `1/10 ≤ 1/3` and `G(D,ε/10) ⊆ G(D,ε)`, this is a protocol in the sense of Definition 1.8 with
`δ = 1/3`. Hence `m*(k,ε) ≤ m_V = O(√k · log^5(k/ε)/ε^2)`. With the explicit constant `C = 17` below, this
also gives the coarser explicit bound `m*(k,ε) ≤ 17 · √k · (ln(k+1))^{17} · ε^{−17}` for all `k ≥ 2` and `ε ∈ (0,1/8)`.

*Proof — completeness.*
* (V1) holds by Lemma 3.1.
* (V2): every union of disjoint grid rectangles is a union of `≤ k` disjoint products of intervals. By
  Lemma 3.3, `Γ_k(Q) ≤ Φ_k(σ_D) = P_D(1) − opt(D) ≤ P_D(1) − e + ε/10`.
* (T1, T2) are one-sided Hoeffding tests with deviation `ε/20` on `n_H ≥ 1000/ε^2` samples. Each fails with
  probability `≤ e^{−5} < 1/148`.
* Overflow has probability `P(Poi(m_poi) > 2m_poi) ≤ (e/4)^{m_poi}`, which is negligible.
* Every l2 test is at its exact null `P_s = Q_s`. There are `≤ 3(L+1)^2` tests, each with false-rejection
  probability `≤ 32/A^2`, for a total `≤ 96/360000`.
* The total failure probability is `< 0.03`.

*Proof — soundness.* Fix `D` and a prover `P'`, which may depend on `D, ε, δ`. Its message `θ`, possibly
randomized, is a measurable random element that is independent of the verifier's private samples and
randomness. Disintegrating over `Law(θ)` gives `P(bad) = ∫ P(bad | θ = t) dLaw(θ)(t)`. Given `θ = t`, the
verifier's samples are still i.i.d. from `D`, so it suffices to prove `P(bad | θ = t) ≤ 1/10` for each fixed
message `t`. Fix `θ`, and suppose `h ∉ G(D,ε)`. Then some `R = ∪_{i≤k} R_i ∈ F_k` has
`err(R,D) < err(h,D) − ε`. Let `R' = ∪R'_i` be the inner rounding of Lemma 3.2. It is a union of `≤ k`
disjoint grid rectangles. Let `B_x` be the union of the boundary columns of all `R_i` (at most `2k`
non-singleton columns), and define `B_y` likewise. We claim that at least one of the following deterministic
properties holds:
* (i) `err(h,D) > e + ε/10`;
* (ii) `P_D(1) < P_Q(1) − ε/10`;
* (iii) `σ_D(R') − σ_Q(R') ≥ ε/5`;
* (iv) `μ1,x(B_x) − Q_{1,x}(B_x) ≥ ε/20`, or the y-analogue;
* (v) V1 or V2 fails.

Suppose none holds. By Lemma 3.2, `σ_D(R) = σ_D(R') + σ_D(R − R') ≤ σ_D(R') + μ1(R − R')`. Also
`μ1(R − R') ≤ μ1,x(B_x) + μ1,y(B_y)`. By V1, `Q_{1,x}(B_x) ≤ 2kη_1 = ε/40`. Not (iv) then gives
`μ1(R − R') < 2(ε/40+ε/20) = 3ε/20`. Not (iii) and V2 give `σ_D(R') < σ_Q(R') + ε/5 ≤ P_Q(1) − e + ε/10 + ε/5`.
Combining with not (ii):
`err(R,D) = P_D(1) − σ_D(R) > P_Q(1) − ε/10 − (P_Q(1) − e + 3ε/10) − 3ε/20 = e − 11ε/20`.
With not (i), `err(h,D) − err(R,D) < ε/10 + 11ε/20 = 13ε/20 < ε`. This is a contradiction.

Each property makes a specific test reject with probability `≥ 9/10`:
* (i) makes T1 reject by Hoeffding: acceptance needs a deviation `> ε/20`, which has probability `≤ e^{−5}`.
* (ii) makes T2 reject, by the same argument.
* (iii) makes some `T4_s` reject. By Corollary 3.5, some shape `s` has `Σ_{B∈W_s} ν(B) ≥ η_4` with
  `ν = σ_D−σ_Q`. This is `Σ_{(B,y)} s_y (P_s−Q_s)(B,y)`, with `s_1 = +1` and `s_0 = −1`, over at most `8k` points.
  So H1(8k,η_4) holds, and Lemma 4.2 applies.
* (iv) makes T3 reject, because H1(2k, ε/20) holds on `[n_x]×{1}`.
* (v) makes the verifier reject deterministically.

Couple the verifier’s samples to the beginning of an infinite independent sequence. On non-overflow draws the designated test gives the same outcome as on that sequence. On overflow draws the verifier rejects, so truncation cannot increase the probability of accepting a bad hypothesis. 

**Explicit constant (natural logarithm).**
* `L+1 ≤ log2(161k/ε) + 2 ≤ 1.4427(a+b) + 9.34 ≤ 6.39ab`, where `a = ln(k+1) ≥ ln 3`, `b = ln(1/ε) ≥ ln 8`,
  and `ab ≥ 2.28`.
* `b ≤ 1/ε`, so `(L+1)^5 ≤ 6.39^5 a^5 ε^{−5}`.
* `m_V ≤ 86000 (L+1)^5 √k/ε^2 ≤ 9.2·10^8 √k a^5 ε^{−7}`.
* `≤ 17 √k a^{17} ε^{−17}`, because `17 · (ln3)^{12} · 8^{10} > 9.2·10^8`.

So **C = 17** works for all `k ≥ 2` and `ε ∈ (0,1/8)`, uniformly over all Borel `D`.




## 5. Limitations and Open Questions

The theorem covers the plane. It allows exhaustive grid search and a message of order (k/ε)² exact reals, so it does not give a computational or bit communication bound. The logarithmic factors and constants are unoptimized. Quantile partitioning, multiscale decompositions and flattened quadratic tests are established techniques. The contribution is their combination with explicit boundary tests for arbitrary Borel inputs. The literature assessment used a capped secondary citation search.

## 6. Provenance, Verification Summary, and References

The project used AI to produce and check the written argument. Two independent model reviews checked the proof of the stated theorem. Finite supporting checks corroborated selected identities and small instances. The universal theorem rests on the written proof.

### References

- Mark Bun, Rathin Desai, and Renato Ferreira Pinto Jr., *Testing Distributions Against Bounded Distinguishers*, [arXiv:2607.15645](https://arxiv.org/abs/2607.15645), Definition 1.8 and Theorem 1.10.
