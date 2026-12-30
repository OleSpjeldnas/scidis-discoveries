# Metric Sum-of-Pairs Multiple Sequence Alignment: ETH Hardness Near Factor 2, Unconditional Relaxation Barriers, and Structured Below-2 Approximations

Even when every small group can agree on optimal pair alignments, a global alignment can cost nearly twice the pairwise lower bound.

## T1

For every fixed h ≥ 2 and 0 < δ < 1, deterministic ETH excludes deterministic polynomial-time (2−δ)-approximation of unweighted metric SP-MSA. Randomized ETH excludes bounded-error randomized polynomial-time approximation at the same ratio. Even with a growing polynomial-size alphabet, unique letters, equal lengths L, unit gaps, distances in {0,1,2}, Dᵢⱼ = L+2M for every distinct pair (M the maximum offset), and explicit polynomial-size mutually consistent laws on simultaneously pairwise-optimal alignments of all subsets of at most h rows, distinguishing OPT = D from OPT > (2−δ)D is hard under the respective hypotheses. Here D is the sum of pair optima.

## T2

Unconditionally, for each fixed k ≥ 3 the supremum of OPT/D for k rows with D > 0 is 2−2/k, even restricted to exact pair regularity and {0,1,2} metrics. Over all k it is 2. Exact projected-path consistency through any fixed arity h ≥ 2, and even 2 ≤ h = o(log k), has integrality gap tending to 2 on polynomial-size {0,1,2}-metric instances.

## T3

Deterministic polynomial algorithms for rational metrics give the following bounds, with G the singleton cost and b, C, T positive fixed integers, 0 < ρ ≤ 1 fixed rational. (a) Squared Euclidean letter metrics (including weighted Hamming, weighted tree and finite ℓ₁ metrics, hence star indel costs) give cost ≤ 2D − M²/(kR), with M the diagonal cost in chosen optimal pair paths and R the sum of squared occurrence norms. With the gap represented at the origin one also gets 2D − D²/(kR) and ratio 2−ρ/4 for OPT ≥ ρG. Letter geometry alone gives ratio 1.96 for equal lengths, unit gaps and cross costs in [c,2c], 0 < c ≤ 1. A zero denominator means zero improvement. Each of (b) at most b symbols per row and OPT ≥ ρG, (c) the polynomial T-path event test ∑Uₐᵢ ≤ 10⁻⁶ TD including its exact-interchangeability variant, and (d) disjoint row alphabets, unit gaps, cross costs in {1,2} constant on at most b classes per row by class rectangles except for ≤ CG arbitrary entries across unordered pairs, gives ratio 2−ε for a positive constant depending only on the fixed parameters.

## Scope and replay

The hardness uses ETH or randomized ETH and a growing polynomial alphabet. Hardness near two under P ≠ NP alone or the Unique Games Conjecture (UGC) remains open here. The proofs are analytical, with finite Python sanity checks, and have not been formalized in a proof assistant. As of 30 December 2026, to our knowledge based on targeted literature searches, the combined guarantees stated here are new. Priority remains provisional.

The fixed-k statement concerns a supremum. The growing-arity size argument is a separate probabilistic existence proof added during assembly. Polynomial size refers to the instance, without enumerating every local law at growing arity. The general fixed-alphabet problem at low relative cost is left open.

From the extracted package directory run

```sh
python3 -I verification/verify_all.py
```

See [the paper](paper.md) for the proofs and [verification notes](verification/README.md) for test scope.
