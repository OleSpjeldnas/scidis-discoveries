# A one-out-of-six maximin share for five agents

Five agents can divide a finite set of indivisible goods so that each receives her one-out-of-six maximin share. Each agent may value the same items differently, and an item can go to only one agent. This is an existence theorem for exactly five agents.

## What was discovered

For every finite set of indivisible goods and five nonnegative additive valuations, there is a complete partition into five bundles in which each agent receives at least her one-out-of-six maximin share.

The one-out-of-six maximin share is the best minimum value the agent can ensure by partitioning all the goods into six bundles and receiving the least valuable bundle. With additive valuations each bundle has the sum of its item values. A complete allocation assigns each item to exactly one of the five agents.

## Why it matters

The previously established one-out-of-seven guarantee allowed each agent a smaller benchmark. This result raises that benchmark for five agents without imposing restrictions on the number of goods or on the relative ordering of different agents’ original valuations. The proof handles the finite reduction and the matching steps in one formal development.

The proof first reduces arbitrary profiles to ordered valuations with normalized witness partitions. Easy cases assign one agent a small bundle and preserve the four-agent one-out-of-five guarantee on the remaining goods. Otherwise a divider constructs five balanced bundles around distinguished goods. Envy-free matching identifies a set of bundles that can be removed while retaining the relevant guarantees for the remaining agents. If four agents remain, a second divider forms four balanced bundles and another matching reduces the residual problem. The final loop handles at most three unmatched agents.

## Evidence

| Claim | Statement | Evidence |
| --- | --- | --- |
| T1 | [Precise statement and verification scope](paper.md#t1) | Lean 4 compilation and axiom audit |

The mathematical development received documented internal review. The shipped declaration is the scope of the machine-checked claim. The verifier builds that target and checks the axiom dependencies of the named declaration.

## Scope and Limitations

This is an existence theorem for exactly five agents. The proof supplies no running-time guarantee. The known failure of one-out-of-five maximin shares, used to interpret the denominator as tight, is separate from the Lean theorem. For the structural case analysis, the formal source controls the statement, indices and branch conditions.

## Verify

From the repository root:

```sh
python3 tools/verify.py five-agent-one-out-of-six-ordinal-mms-existence
```

## Citation

```bibtex
@misc{scidis-five-agent-one-out-of-six-ordinal-mms-existence-2026,
  author = {{scidis}},
  title = {A one-out-of-six maximin share for five agents},
  year = {2026},
  url = {https://scidis.org/d/five-agent-one-out-of-six-ordinal-mms-existence/}
}
```
