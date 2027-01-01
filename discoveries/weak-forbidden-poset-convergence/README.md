# Convergence for weak forbidden subposets of the Boolean lattice

For every fixed nonempty finite poset $P$—and more generally every fixed nonempty finite list $\mathcal{P}$ of nonempty finite posets—the normalized extremal size $\mathrm{La}(n, \mathcal{P}) / \binom{n}{\lfloor n/2 \rfloor}$ converges to a finite real limit as $n \to \infty$.

This answers the limit-existence question asked by Griggs and Lu (2009) for weak forbidden subposets of the Boolean lattice. The proof establishes existence without computing the limit value, proving integrality, or giving an effective rate of convergence. It does not apply to induced forbidden subposets, and the separate full Lubell-mass limit question (Griggs and Li Question 8.1) is not formalized or claimed here.

## Headline claims (all Lean-formalized)

- **T1 (`PosetConvergence.weak_poset_convergence_list`):** For every fixed nonempty finite list `Ps : List FinPoset` of nonempty finite posets (`∀ P ∈ Ps, 0 < P.n`), there exists `π : ℝ` such that `(LaList n Ps : ℝ) / (centralBinom n : ℝ) → π` as `n → ∞`.
- **T2 (`PosetConvergence.weak_poset_convergence_order`, `PosetConvergence.weak_poset_convergence`):** For every fixed nonempty finite partial order `(α, ≤)` (and in `FinPoset` form `P`), `(LaOrder n α : ℝ) / (centralBinom n : ℝ)` (respectively `(La n P : ℝ) / (centralBinom n : ℝ)`) converges to a finite real limit `π` as `n → ∞`.
- **L1 (`PosetConvergence.extraction_theorem`):** For every fixed nonempty finite list `Ps` of nonempty finite posets, any sequence of `Ps`-free families on ranks `[l k, u k]` with `l k → ∞`, `seq k - u k → ∞`, and Lubell mass converging to `λ > 0`, and every `ε > 0`, there exist `s ≥ 1` `MarkedSystem`s with expected edge drop at most `1`, transition forbidden lists from `∅` to non-full order ideals, and expected mark counts summing to at least `λ - ε`.
- **L2 (`PosetConvergence.slicing_lemma`):** For any `MarkedSystem` (expected edge drop at most `1`, bounded marks per column, almost-sure avoidance of its finite nonempty forbidden list `Qs`), any sequence of consecutive rank intervals `[a m, b m] ⊆ [0, m]` with `c₁ √m ≤ b m - a m + 1 ≤ c₂ √m` (`0 < c₁ ≤ c₂`), and every `ε > 0`, eventually `maxLubellInInterval m sys.Qs (a m) (b m) ≥ sys.r - ε`.

## Definitions

Write $B_n = 2^{[n]}$ ordered by inclusion and $b_n = \binom{n}{\lfloor n/2 \rfloor}$. A **weak copy** of a poset $P$ in a family $\mathcal{F} \subseteq B_n$ is an injection $f : P \to \mathcal{F}$ such that $x < y$ in $P$ implies $f(x) \subsetneq f(y)$; images of incomparable elements may be comparable. For a fixed nonempty finite list $\mathcal{P}$ of nonempty finite posets, $\mathrm{La}(n, \mathcal{P})$ is the maximum size of a family in $B_n$ containing no weak copy of any $P \in \mathcal{P}$, and the **Lubell mass** is $\ell_n(\mathcal{F}) = \sum_{X \in \mathcal{F}} \binom{n}{|X|}^{-1}$.

In the Lean formalization (`verification/lean/PosetConvergence/Defs.lean`), these definitions are encoded directly with zero proxy assumptions: `HasWeakCopy`, `HasWeakCopyOrder` (proved equivalent via `hasWeakCopy_iff_order`), `AvoidsList`, `LaList`, `La`, `LaOrder` (proved equal to `La n (finPosetOfPartialOrder α)`), `centralBinom`, `lubellMass`, and `maxLubellInInterval`.

## Proof overview

1. **Extraction (L1):** Random maximal chains on $n - d$ coordinates paired with $d$ uniformly chosen ordered horizontal coordinates induce nonincreasing first-occurrence heights for every nonempty proper order ideal and chain label (plus a cutoff dummy). A first-position insertion identity gives unconditional expected edge drop $1$ and passes through a diagonal compactification limit to give conditional expected edge drop $\le 1$ given the ordered partition $\tau$ of labels by finite time differences. Splitting groups yields transition forbidden lists $P[J \setminus I]$ whose concatenation preserves $\mathcal{P}$-freeness.
2. **Median slicing (L2):** Given a marked system with expected edge drop $\le 1$, a finite-sum martingale argument gives $o(m)$ vertical spread on every rank. Taking the median of $N$ randomly permuted and shifted copies (with $W^2/m = o(N)$ and $N = o(W)$) concentrates the median into a window of width $O(\sqrt{m})$ while isolating it by $> 2K + 1$, forcing comparable kept points to share a copy index. Greedy component pruning eliminates disconnected forbidden patterns without affecting the asymptotics.
3. **Completion (T1, T2):** Splitting any target window of width $\Theta(\sqrt{m})$ into $s$ consecutive subintervals of width $\Theta(\sqrt{m})$, placing optimal $\mathcal{Q}_j$-free families on each, and taking their union yields a $\mathcal{P}$-free transfer inequality from diverging margins to $\Theta(\sqrt{m})$ windows. Binomial tail bounds and Stirling's formula near rank $m/2$ then force $\liminf \ge \limsup$ for $\mathrm{La}(n, \mathcal{P}) / b_n$.

## Prior work and originality

- **Griggs and Lu (2009)**, *On families of subsets with a forbidden subposet*, *Combinatorics, Probability and Computing* 18, 731–748 ([arXiv:0807.3702](https://arxiv.org/abs/0807.3702), doi:10.1017/S096354830999037X), asked whether $\lim_{n \to \infty} \mathrm{La}(n, H) / \binom{n}{\lfloor n/2 \rfloor}$ exists for all posets $H$, and if so, how it depends on $H$.
- **Griggs and Li (2012/2015)**, *Poset-free families and Lubell-boundedness*, [arXiv:1208.4241](https://arxiv.org/abs/1208.4241) (revised 3 March 2015), *J. Combin. Theory Ser. A* 134 (2015), 166–187, proved asymptotic results for Lubell-bounded classes and posed related Lubell-limit questions.
- **Johnston and Lu (2013/2014)**, *Turán problems on non-uniform hypergraphs*, [arXiv:1301.1870](https://arxiv.org/abs/1301.1870) (9 January 2013), *Electron. J. Combin.* 21(4) (2014), proved existence for fixed finite edge-type sets and analyzed consecutive-layer densities.
- **Ellis, Ivan, and Leader (2024)**, *Turán densities for daisies and hypercubes*, [arXiv:2401.16289](https://arxiv.org/abs/2401.16289), *Bull. Lond. Math. Soc.* 56(12) (2024), doi:10.1112/blms.13171, disproved the Bukh–Griggs–Lu consecutive-level density conjecture.
- **Patkós and Tompkins (2026-08-18)**, *Crown-free families and forbidden subposets with $e(P) \in \{1, 2\}$*, [arXiv:2608.17580](https://arxiv.org/abs/2608.17580), separated lower limits from $e(P)$ and noted that the limit is "not known to exist for all posets $P$".
- **Patkós and Tompkins (2026-09-29)**, *Forbidden subposet problems in the linear lattice*, [arXiv:2609.37748](https://arxiv.org/abs/2609.37748) (abstract checked), studies the linear-lattice analogue $L_n(q)$.
- **Ai, Liu, and Song (2026-10-20)**, *Forbidden graded posets in middle levels: supersaturation, enumeration and randomness*, [arXiv:2610.28413](https://arxiv.org/abs/2610.28413) (v1), proves existence of the normalized limit (plus enumeration, supersaturation, and random-family results, and an induced-copy analogue) for fixed nonempty finite graded posets $P$ of height $h$ within the fixed window $\mathcal{W}_{n,h}$ of $h$ consecutive middle levels of $B_n$—not for arbitrary finite posets (or lists) in the full Boolean lattice $B_n$.
- **Patkós (2026-11-17/27)**, *Non-principality of forbidden subposet problems*, [arXiv:2611.23421](https://arxiv.org/abs/2611.23421) (abstract checked), constructs pairs of posets exhibiting non-principality.

To our knowledge as of 2027-01-01, no prior published work or preprint establishes general convergence of $\mathrm{La}(n, P) / \binom{n}{\lfloor n/2 \rfloor}$ for all finite posets $P$.

## Files and verification

- [`paper.md`](paper.md) — self-contained proof, exact claim definitions (§3), Lean model audit (§4), scope and prior work (§5).
- [`discovery.yaml`](discovery.yaml) — machine-readable claims and local Lean verification configuration.
- [`card.json`](card.json) — public explainer card metadata.
- [`verification/README.md`](verification/README.md) — build instructions, module summary, and axiom-audit notes.
- [`verification/check_axioms.sh`](verification/check_axioms.sh) — reproducible build, `#print axioms`, and forbidden-construct check.
- [`verification/lean/`](verification/lean/) — self-contained Lean 4.37.1 workspace (pinned Mathlib `v4.37.1`; no build products bundled).

All 15 library modules plus `PosetConvergence.lean` and `AxiomsCheck.lean` (13,167 lines total) build with zero errors, zero `sorry`/`admit`/custom axioms/`unsafe`/`implemented_by`/`@[extern]`, and all headline declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.

To reproduce after fetching Mathlib dependencies:

```sh
cd verification/lean
lake build PosetConvergence
lake env lean PosetConvergence/AxiomsCheck.lean
```

Or run `bash verification/check_axioms.sh` from the discovery root.

## Authorship and AI assistance

The mathematical proof and Lean 4 formalization were produced with autonomous AI research and formalization workflows orchestrated under human direction, with automated Lean kernel verification enforcing full deductive rigor.
