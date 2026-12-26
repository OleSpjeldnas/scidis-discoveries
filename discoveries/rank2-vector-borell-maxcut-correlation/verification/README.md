# Verification guide

## Run

From the repository root run both commands.

```sh
python3 tools/verify.py rank2-vector-borell-maxcut-correlation
python3 discoveries/rank2-vector-borell-maxcut-correlation/verification/check.py
```

## Requirements

Use the local workspace in verification/lean with its pinned Lean 4.36.0 and Mathlib with Lake, and Python 3.8 or newer with the repository verifier dependencies. The standalone fraction calculation uses only the standard library. Keep Python assertions enabled.

## What is checked

The verifier builds RankTwoBorell and audits the axioms of RankTwoBorell.rowCertificate for A1. The module also checks supporting implications for the optimizer, tail, smoothing, decoding and gap. The independent script computes all 121 entries using monomial moments and checks the maximum weighted row and geometric tail.

## How to inspect the evidence

Compare M, entry, weights and row in lean/RankTwoBorell.lean with Part B.3 of the [paper](../paper.md). Lean index zero corresponds to Laguerre degree one. The Python output should identify row 9 in one-based numbering and tail 4110918808779/269380348805120. Compare parityReduction with Part A.4 and the hypotheses of lowInfluence and promiseThresholds with Part C.2 and C.4.

## Scope and limitations

T1 and T2 are written proofs. Check the centered ball hypothesis at positive correlation, the four output influence bounds, and the choice of the game gap before the alphabet. The script checks the numerical tail formula. Its application to infinitely many modes uses Part B.4. Hardness assumes UGC.
