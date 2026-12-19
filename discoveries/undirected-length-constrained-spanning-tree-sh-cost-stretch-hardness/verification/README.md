# Verification

## Run

Run `python3 tools/verify.py undirected-length-constrained-spanning-tree-sh-cost-stretch-hardness --publish` from the repository root.

## Requirements

Python 3 and the repository verifier dependencies.

## What is checked

| Claim | Evidence | Verification |
| --- | --- | --- |
| T1 | [Full reduction](../paper.md#t1) | Manual review |

## How to inspect the evidence

Check the satisfiability hypothesis and cited reductions, then follow the parameter selection, the last-visit charge, the projection inequality and the conversion to bounded positive integer costs.

## Scope and limitations

The verifier checks the package structure. Establishing the theorem requires reviewing the written proof and its cited prerequisites.
