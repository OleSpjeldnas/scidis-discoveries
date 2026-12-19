# A one-out-of-six maximin share for five agents

## Abstract

Five agents can divide a finite set of indivisible goods so that each receives her one-out-of-six maximin share. Each agent may value the same items differently, and an item can go to only one agent. This is an existence theorem for exactly five agents. The proof supplies no running-time guarantee. The known failure of one-out-of-five maximin shares, used to interpret the denominator as tight, is separate from the Lean theorem. For the structural case analysis, the formal source controls the statement, indices and branch conditions.

## 1. Problem, Prior Work, and Contribution

The previously established one-out-of-seven guarantee allowed each agent a smaller benchmark. This result raises that benchmark for five agents without imposing restrictions on the number of goods or on the relative ordering of different agents’ original valuations. The proof handles the finite reduction and the matching steps in one formal development.

## 2. Setup, Definitions, and Assumptions

The one-out-of-six maximin share is the best minimum value the agent can ensure by partitioning all the goods into six bundles and receiving the least valuable bundle. With additive valuations each bundle has the sum of its item values. A complete allocation assigns each item to exactly one of the five agents.

## 3. Main Results

<a id="t1"></a>

**T1.** For every finite set of indivisible goods and five nonnegative additive valuations, there is a complete partition into five bundles in which each agent receives at least her one-out-of-six maximin share.

## 4. Method, Construction, and Evidence

The proof first reduces arbitrary profiles to ordered valuations with normalized witness partitions. Easy cases assign one agent a small bundle and preserve the four-agent one-out-of-five guarantee on the remaining goods. Otherwise a divider constructs five balanced bundles around distinguished goods. Envy-free matching identifies a set of bundles that can be removed while retaining the relevant guarantees for the remaining agents. If four agents remain, a second divider forms four balanced bundles and another matching reduces the residual problem. The final loop handles at most three unmatched agents.

The full formal argument is in the [Lean target](verification/lean/OrdinalMMS5.lean) and its imports. Inspect the normalization and four-agent reduction, the two divider constructions, the matching invariant and the final assembly theorem.

## 5. Limitations and Open Questions

This is an existence theorem for exactly five agents. The proof supplies no running-time guarantee. The known failure of one-out-of-five maximin shares, used to interpret the denominator as tight, is separate from the Lean theorem. For the structural case analysis, the formal source controls the statement, indices and branch conditions.

## 6. Provenance, Verification Summary, and References

The result received documented internal review. Lean checks the declaration `OrdinalMMS5.five_agent_one_out_of_six_mms`; the publication verifier independently rebuilds the target and audits the axiom dependencies.

### References

- Hosseini, Searns and Segal-Halevi, [Ordinal Maximin Share Approximation for Goods](https://arxiv.org/abs/2109.01925).

- [Formal definitions and proof](verification/lean/OrdinalMMS5.lean).
