# Verification

## Run

From the repository root run

```sh
python3 tools/verify.py hypergraph-uf-transversal-cnot-linear-effective-distance
```

For a direct build run `lake build HUFTransversalCNOT S1Equivalence` inside `verification/lean`.

## Requirements

Use Python 3 with PyYAML for the repository verifier and Lake with Lean 4.37.1 as pinned locally. The proof uses the standard library alone.

## What is checked

The verifier builds both libraries and checks the declarations for T1 through T4 against the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. C1 requires manual inspection.

## How to inspect the evidence

Start in `lean/S1Equivalence/Statements.lean`. Compare `PaperCircuitDefs.lean` with the source equations using the stated target correction. Follow `s1_main_theorem` through `Main.lean` to `lean/HUFTransversalCNOT.lean`. Inspect `C_exp` and `A_coeff` in `HUFTransversalCNOT/S1Assembly.lean` and expand `hufP0` in `HUFTransversalCNOT/TannerPeierls.lean` for C1.

## Scope and limitations

Lean reasons about the encoded binary frame and finite probability spaces. Checking the interpretation of the published equations and the physical reduction to that frame requires reading the definitions. Neither practical performance nor other logical sectors are tested.
