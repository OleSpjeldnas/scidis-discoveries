# Verification

## Run

From the repository root, run `python3 tools/verify.py broadcast-completion-time-coding-gap-unbounded --publish`.

## Requirements

Python 3 and the repository verifier dependencies.

## What is checked

| Claim | Evidence | Verification |
| --- | --- | --- |
| T1 | [Analytical proof](../paper.md#t1) | Manual review |

## How to inspect the evidence

Check the multiplicities and port construction, then follow the path packing for an arbitrary target. For routing, check the mean over packets and verify the potential across each type of edge in both directions.

## Scope and limitations

The publication verifier checks package structure. The theorem rests on the written argument and the cited multicast characterization.
