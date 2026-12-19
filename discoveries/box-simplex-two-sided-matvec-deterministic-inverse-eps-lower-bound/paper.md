# A deterministic two-sided matrix-vector query lower bound for box-simplex games

## Abstract

In a box-simplex matrix game, even exact access to a matrix and its transpose through vector products can require order 1/ε deterministic queries to find a strategy within ε of optimal. The declaration uses exactly T calls and dimensions at most ε⁻². Padding a shorter transcript and extending the dimensions are outside this declaration. Randomized algorithms, smaller dimensions, stronger oracles and matching upper bounds for this exact oracle remain outside the result.

## 1. Problem, Prior Work, and Contribution

The lower bound quantifies how long exact two-sided information can remain insufficient in this particular strategy geometry. It applies to arbitrary deterministic adaptive query rules, without assuming that the rule is linear, continuous or implementable with a prescribed arithmetic budget.

## 2. Setup, Definitions, and Assumptions

The maximizer chooses a point of the coordinate box [−1,1]ᵈ and the minimizer chooses a distribution over the n rows. The maximizer’s objective is the smallest coordinate of the matrix-vector product. Each query chooses arbitrary vectors p and w and receives Aw and Aᵀp. The algorithm can adapt these vectors to the entire prior transcript.

## 3. Main Results

<a id="t1"></a>

**T1.** For every real 0 < ε < 1/3, there exist natural n, d and T with n,d ≤ ε⁻² and T ≥ 1/(3ε)−1 such that each deterministic algorithm making exactly T two-sided matrix-vector queries fails to produce an ε-suboptimal box strategy on some real n-by-d matrix whose row ℓ₁ norms are at most one.

## 4. Method, Construction, and Evidence

A resisting oracle selects hidden directions in successive coordinate blocks. The block sizes leave enough freedom to pick signs and witnesses orthogonal to the previously asked queries while ensuring that each answer is consistent with a final real matrix. A chain of row constraints couples neighboring blocks. The same box strategy can give full weight to all the required signs, whereas the algorithm’s output leaves a row with too small a value. The proof converts the resulting quantitative deficit to a bound on T and the row and column dimensions.

The full formal argument is in the [Lean target](verification/lean/BoxSimplex.lean) and its imports. Inspect NormOK and EpsSubopt, the definition of the transcript, the adversary lemma and the final dimension arithmetic.

## 5. Limitations and Open Questions

The declaration uses exactly T calls and dimensions at most ε⁻². Padding a shorter transcript and extending the dimensions are outside this declaration. Randomized algorithms, smaller dimensions, stronger oracles and matching upper bounds for this exact oracle remain outside the result.

## 6. Provenance, Verification Summary, and References

The result received documented internal review. Lean checks the declaration `BoxSimplex.main`; the publication verifier independently rebuilds the target and audits the axiom dependencies.

### References

- [Formal definitions and proof](verification/lean/BoxSimplex.lean).
