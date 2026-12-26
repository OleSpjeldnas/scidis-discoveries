# Verification of T1

## Run

From the repository root run

```sh
python3 tools/verify.py havet-thomasse-tournament-tree-embedding-large-n
```

From the discovery directory run `python3 verification/replay.py` for the checks alone.

## Requirements

Python 3 with the standard library suffices for the replay. The repository verifier also reads YAML. No external data or Lean installation is needed.

## What is checked

The runner starts each script separately and stops on a nonzero exit. The counts and small-core scripts test tree identities, neighbourhood estimates and choices of constants. The window script samples block partitions with rational arithmetic. The two endgame scripts test component counts, cut orders and 120 configurations of constants. A successful run ends with “All five auxiliary checks completed.”

## How to inspect the evidence

The following plain-text appendices form part of the written proof. Read subscripts, superscripts and inequalities in ordinary mathematical notation.

1. [Reduction](reduction.txt) proves the needed upper bound on the number of leaf neighbours and gives the path restoration argument.
2. [Small core](regime_s.txt) proves S independently of the path cover.
3. [Large core](regime_l_plan.txt) specifies the common hypotheses and conditions D1 through D3.
4. [Dichotomy](dichotomy.txt) derives these conditions. Compare Proposition 7 with the window check.
5. [Exact embedding](endgame.txt) proves E. Check the definitions of the deleted components before comparing the two counts in Section 2.

## Scope and limitations

The checks sample finite instances and verify selected arithmetic. They cannot establish the asymptotic quantifiers, the embedding lemmas or the cited results. The expected outcome for T1 is manual review.
