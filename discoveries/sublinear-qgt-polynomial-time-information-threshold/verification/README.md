# Verification guide

## Run

From the repository root run `python3 tools/verify.py sublinear-qgt-polynomial-time-information-threshold`. For the auxiliary checks alone run `python3 verification/check.py` from the package directory.

## Requirements

The script uses Python 3 and its standard library. Leave assertions enabled. The repository command also requires the repository verifier dependencies.

## What is checked

The script tests 77 parameter pairs, samples exponential moment inequalities, checks constants in the restricted isometry argument and runs 55 local recovery trials. Its final success line is `ALL VERIFICATION CHECKS PASSED.`

## How to inspect the evidence

In [Section 4](../paper.md#t1), trace the budget in Lemma 1 and the conditioning on counts and incidences in Lemmas 2–4. Check that the private pools are disjoint after conditioning. In Lemma 5 compare the falling factorial moment to the error cap before taking a union bound. In Lemma 6 check the three-support contraction and rounding radius. Finally verify that the induction uses an exact prefix on the intersection of the good events.

## Scope and limitations

T1 requires manual review. The numerical checks cannot certify the concentration bounds, the simultaneous error guarantee or the asymptotic pool budget. Trials cover only local cleanup.
