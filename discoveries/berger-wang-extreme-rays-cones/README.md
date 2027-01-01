# Berger–Wang Extreme-Ray Dichotomy on Finite-Dimensional Cones

This discovery resolves when the nonlinear Berger–Wang formula $J(\mathcal{A}) = \sup_{m\ge 1}\sup_{g\in\mathcal{A}^m} r(g)^{1/m}$ holds for all nonempty bounded equicontinuous families $\mathcal{A}$ of continuous, positively homogeneous (degree $1$), order-preserving self-maps of a nonzero closed convex pointed cone $K$ in a finite-dimensional real normed space.

## Main Results

- **C1 (Lorentz counterexample):** On every standard closed Lorentz cone $L_d$ ($d \ge 3$), two continuous homogeneous order-preserving self-maps of norm $\le 1$ satisfy $J \ge 2^{-12}$ and $P \le 2^{-39}$, refuting the universal equality. A two-parameter family achieves $P \le 2h \to 0$ and $J \to 1$, and adjoining scalar multiples in $(0,1]$ yields infinite families with identical radii.
- **C2 (Exact extreme-ray dichotomy):** The formula holds for every such family on $K$ if and only if $K$ has at most countably many extreme rays. Whenever $K$ has uncountably many extreme rays, two maps suffice for failure, achieving $(1-\eta)e^{-3t} \le J \le 1$ and $P \le 2\eta$ for any $0 < \eta < 1/4$ and $t > 0$ (with $\|f_i\|_M \le 1$ in a mass norm induced by a strictly positive linear functional $M$).
- **C3 (Zero-radius equivalence and attainable pairs):** On every such cone $K$, $P(\mathcal{A}) = 0$ implies $J(\mathcal{A}) = 0$ (including infinite families). When $K$ has uncountably many extreme rays, the attainable pairs $(J, P)$ are precisely $(0,0)$ and all $0 < P \le J < \infty$, realized using at most two maps.

## Prior Position and Priority

Lins and Peperko (arXiv:2509.02787v1, 2025-09-02; *Linear Algebra Appl.* 753, 2027, 82–104, online Aug 2026) proved the formula on closed polyhedral cones (Theorem 2.1) and on solid closed cones under primitivity (Corollary 4.6), noted failure without equicontinuity (Example 2.7), and explicitly left the bounded equicontinuous nonpolyhedral case open in Question 2.10. Deidda, Guglielmi, and Tudisco (arXiv:2507.11314v1, 2025-07-15) established equality under an interior-eigenvector hypothesis (Corollary 5.22) and also left the equicontinuity case open. Lemmens and Nussbaum (arXiv:1107.4532v2, 2011; *Proc. Amer. Math. Soc.* 141(8), 2013, 2741–2754, Theorem 2.5) proved continuity of the cone spectral radius at maps with countable cone spectrum, and Lu and Zhang (arXiv:2612.41643v1, 2026-12-25, Theorem A) proved continuity on all finite-dimensional closed cones (statement inspected, proof not re-verified here; not Berger–Wang). Together, these already cover the continuity step in Part A of Theorem C2. To our knowledge as of 2027-01-01, no published result resolves Question 2.10 or establishes the countable-extreme-ray dichotomy; the paywalled August 2026 journal revision of Lins and Peperko (doi:10.1016/j.laa.2026.08.025) was not inspected.

## Verification

Full analytical proofs of C1–C3 appear in [paper.md](paper.md). Supplementary finite checks of algebraic identities, symbolic witnesses, chunk counts, the $hV(p)$-deletion cone-order check, and sampled order-preservation algebra (using a 3-point surrogate for $u$) for C1, plus selector inequality (1) and a 51-point sample of the countable-ray cone example for C2 (not Lemmas 1–2 or the Part B maps), are in [verification/verify_berger_wang.py](verification/verify_berger_wang.py) (see [verification/README.md](verification/README.md)). No Lean formalization is included; kernel verification remains open.

## Files

- `paper.md` — complete self-contained paper and proofs.
- `discovery.yaml` — machine-readable claims and verification metadata.
- `card.json` — explainer card metadata.
- `verification/` — supplementary Python verification script and instructions.
