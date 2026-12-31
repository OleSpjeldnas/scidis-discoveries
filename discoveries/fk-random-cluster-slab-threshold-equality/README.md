# Equality of bulk and two-dimensional slab thresholds for the random-cluster model

Above the bulk threshold, a slab of fixed thickness keeps the probability of an open connection from the origin to any site bounded away from zero as the square grows. The proof turns a deficit of sites reaching a distant boundary into
connections inside free boxes. It then resamples concentric annuli and uses
a square grid to reach sites even at the corners of the slab.

## Results

### T1

For every real q ≥ 1 and integer d ≥ 3, the nearest-neighbor random-cluster model on ℤᵈ satisfies p̂_c(q,d) = p_c(q,d), where p̂_c uses free boundary conditions φ⁰ on two-dimensional slabs S(L,N) and p_c uses the wired infinite-volume law φ¹.

### C1

For every real q ≥ 1, integer d ≥ 3 and p ∈ (p_c(q,d), 1], there is a constant c(p,q,d) > 0 such that E_p G_k ≥ c(p,q,d) k^(d−2) for all sufficiently large integers k, where G_k is the maximum number of edge-disjoint open paths from B_k to infinity under φ¹.

## Definitions

For the nearest-neighbor graph induced by a finite region $\Lambda$, let
$o(\omega)$ and $c(\omega)$ count open and closed edges. Write $k^\xi_\Lambda(\omega)$
for the number of connected components after the boundary identifications $\xi$,
including isolated vertices. The normalizing constant $Z^\xi_{\Lambda,p,q}$
makes the following weights sum to one.

$$
\phi^\xi_{\Lambda,p,q}(\omega)
= (Z^\xi_{\Lambda,p,q})^{-1} p^{o(\omega)} (1-p)^{c(\omega)}
q^{k^\xi_\Lambda(\omega)}.
$$

Free boundary conditions ($0$) identify no vertices. Wired boundary conditions
($1$) identify all boundary vertices. Write $\phi^1_{p,q}$ for the infinite
wired limit on $\mathbb Z^d$. The bulk threshold is

$$
p_c(q,d) = \inf\{p\in[0,1]:\phi^1_{p,q}(0\leftrightarrow\infty)>0\}.
$$

For integers $L\ge0$ and $N\ge1$ set
$S(L,N)=\{-L,\ldots,L\}^{d-2}\times\{-N,\ldots,N\}^2$.
The thickness is chosen once, before taking either infimum below.

$$
\widehat p_c(q,d) = \inf\left\{p\in[0,1]:
\exists L\in\mathbb Z_{\ge0},\quad
\inf_{N\ge1}\inf_{x\in S(L,N)}
\phi^0_{S(L,N),p,q}(0\leftrightarrow x)>0\right\}.
$$

Let $B_k=[-k,k]^d\cap\mathbb Z^d$. In the wired infinite-volume law,
$G_k$ is the maximum number of pairwise edge-disjoint open paths from
$B_k$ to infinity and $\mathbb E_p$ denotes expectation.

## Prior work

- Grimmett and Marstrand (1990), *The supercritical phase of percolation is well behaved*, established the Bernoulli case (q = 1).
- [Bodineau (2005)](https://arxiv.org/abs/math/0309300) and [Severo (2024)](https://arxiv.org/abs/2312.06831) establish equality for FK-Ising (q = 2). Severo also identifies the slab and free surface-tension thresholds for q ≥ 1 and d ≥ 3 (Theorem 1.3). Identifying the latter with the bulk threshold is a separate step.
- [Duminil-Copin and Tassion (2017 preprint)](https://arxiv.org/abs/1707.07626) study integer q ≥ 2 on products of ℤʳ with finite tori, with d > r ≥ 3. Here only two coordinates grow and all finite slab boundaries are free.
- [Jiang, Lang and Sun (2026), Corollary 1](https://arxiv.org/abs/2610.26419) supply the finite free-graph inequality (1). Appendix A follows their deletion coupling and credits the Bernoulli antecedents.

The known Bernoulli and FK-Ising cases correspond to q = 1 and q = 2. The argument also covers noninteger cluster weights. To our knowledge as of December 2026, no prior proof covers all real q ≥ 1 in this free two-dimensional slab geometry.

## Files and verification

- [Paper](paper.md) contains the complete argument, including [T1](paper.md#t1), [C1](paper.md#c1), Appendix A, and the [Lean 4 formalization summary](paper.md#5-formalization-and-verification).
- [LaTeX source](paper.tex) gives the typeset version of the same argument.
- [Discovery metadata](discovery.yaml) and the [explainer card](card.json) list the claims and evidence.
- [Verification notes](verification/README.md) describe the [Lean 4 + Mathlib proof](verification/lean/) and the [finite checks](verification/verify_finite_lemmas.py).

Both headline theorems (`T1` and `C1`) are formalized in Lean 4 for T1 and in finite-box wired-measure form for C1 (with the infinite-volume flow statement derived in the paper) in Lean 4 (`leanprover/lean4:v4.37.1`) with Mathlib in `verification/lean/` (**37 modules**, **50,650 lines** total):

- `FkSlab.phat_c_eq_pc` (`T1`): `∀ {d : ℕ}, 3 ≤ d → ∀ {q : ℝ}, 1 ≤ q → FkSlab.phat_c d q = FkSlab.pc d q`
- `FkSlab.flow_lower_bound_C1` (`C1`): `∀ {d : ℕ}, 3 ≤ d → ∀ {q p : ℝ}, 1 ≤ q → FkSlab.pc d q < p → p ≤ 1 → ∃ L c, 0 < c ∧ ∀ (k M : ℕ), 2 * L + 1 ≤ k → k ≤ M → c * ↑k ^ (d - 2) ≤ ...`

All 37 modules compile with zero errors, zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`. Both headline declarations depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`. During formalization, a minor algebraic tightening was recorded in `FkSlab.FinGraph.fk_sharp_threshold` (`4 * a ≤ c_fe ^ 2` rather than `2 * a ≤ √c_fe`), along with small parameter-bookkeeping adjustments noted in [verification/README.md](verification/README.md); no fatal gap was found.

Separately, exact-arithmetic finite-graph checks cover examples of the Jiang–Lang–Sun scalar inequality and Lemma 4’s fixed-exterior density ratio and variance charge.

To run the finite checks (Python 3.10+, no third-party packages):

    python3 -I verification/verify_finite_lemmas.py

To rebuild and audit the Lean 4 formalization (`lake` / `elan` required; fetches pinned Mathlib `v4.37.1`):

    cd verification/lean && lake build FkSlab
