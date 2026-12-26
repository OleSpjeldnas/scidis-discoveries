# Verification

## Run

From the public repository root run

```sh
python3 tools/verify.py nisan-ronen-two-machine-universal-vs-tie-separation
```

For an additional check from this verification directory run

```sh
python3 verify_certificate.py certificate.json
cd lean
lake build ScaleFree MenuSquare MenuPotential
```

## Requirements

Use Python 3 with assertions enabled, elan and Lake. The local workspace pins Lean 4.37.1 and Mathlib via its manifest. Initial dependency retrieval requires network access unless cached.

## What is checked

The three targets prove T1 through T4. The auxiliary script reconstructs the eight-dimensional quadratic form by polarization, subtracts the claimed constant on the simplex and an entrywise nonnegative matrix, and checks positive elimination pivots over rational numbers. The printed random minimum is diagnostic only.

## How to inspect the evidence

Read `Achieves`, `AchievesScaleFree`, `scaleFree_of_achieves`, `certificate`, and `main` in ScaleFree.lean. Compare `feasible` and `jobBound` in each Menu module. The certificate script should print `certified V= 197/125`. Here V denotes the certificate value. Adding `--negative` raises that value by 0.001 and should fail.

## Scope and limitations

Lean checks the inequalities independently of the JSON data. C1 depends on literature comparisons. Neither the arithmetic replay nor Lean checks the external optimum, upper bound or priority.
