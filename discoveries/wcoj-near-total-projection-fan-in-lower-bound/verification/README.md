# Verification guide

## Run

From the repository root run `python3 tools/verify.py wcoj-near-total-projection-fan-in-lower-bound`.
From the discovery directory run `python3 verification/check.py` for the finite checks alone.

## Requirements

The standalone checker uses Python 3.10 or later and the standard library. It needs no network or input files.

## What is checked

The checker verifies primality by trial division, expands the entropy identity over integers, checks overlaps and five closures at three path lengths, and computes all triple and quartet ranks for the core and eight cuts at sixteen atoms. Success prints `Verified core, copy identity, three closure tests and eight cuts`. A failed condition raises an exception.

## How to inspect the evidence

Compare BLOCKS with the vector table in Section 4. Follow extend from both endpoints, then inspect census and the expected histogram in main. For example, the key `4:34` counts quartets with ranks three and four in block order. Each cut contains 560 triples and 1820 quartets. Compare check_copy_inequality with the eleven conditional information terms.

## Scope and limitations

C1 is finite. For T1 inspect the simultaneous specialization and the two operation cases in Section 4. The replay cannot certify the general proof or resolve unrestricted join complexity.
