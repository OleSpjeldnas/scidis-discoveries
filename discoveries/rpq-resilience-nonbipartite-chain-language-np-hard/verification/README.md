# Verification

## Run

Run `python3 tools/verify.py rpq-resilience-nonbipartite-chain-language-np-hard --publish` from the repository root.

## Requirements

Python 3 and the pinned Lean toolchain through elan and Lake.

## What is checked

| Claim | Declaration | Evidence |
| --- | --- | --- |
| T1 | `ChainResilience.conjecture_7_4` | Compilation and axiom audit |

## How to inspect the evidence

Inspect the endpoint graph and chain-language predicates, the odd-cycle construction, the match classification and both directions of conjecture_7_4.

## Scope and limitations

The formal result is the threshold equivalence, uniqueness and size of the encoded database. It covers set semantics under the encoded definitions. The proof does not classify arbitrary regular path languages. The checked finite examples are separate from the uniform gadget theorem.
