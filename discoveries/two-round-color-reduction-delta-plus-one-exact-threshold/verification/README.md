# Verification

## Run

From the repository root run

```sh
python3 tools/verify.py two-round-color-reduction-delta-plus-one-exact-threshold
```

For a direct check from this verification directory use

```sh
cd lean
lake build
lake env leanchecker --fresh TwoRoundColorReduction
printf 'import TwoRoundColorReduction\n#print axioms TwoRoundColorReduction.exact_threshold\n' | lake env lean --stdin
```

## Requirements

Python 3 and PyYAML support the repository driver. The local Lake project uses Lean 4.37.1 through elan and has no package dependencies.

## What is checked

T1 combines existence at the stated threshold with exclusion of every larger palette. The permitted axioms are propext, Classical.choice and Quot.sound. The entry module also proves a concrete nonvacuity witness.

## How to inspect the evidence

Read TwoRoundColorReduction.lean and follow its imports. Model defines Ball2Iso and mStar. Algorithms implements the two protocols. TreeExtraction builds the intermediate constraints. Pi15Core normalizes them and proves alignment. Impossibility handles the three degree regimes and restriction of palettes.

## Scope and limitations

For C1 inspect the round functions in Algorithms against Section 4. Lean checks locality on induced balls, which may reveal extra edges. The broadcast interpretation requires the separate argument in the paper.
