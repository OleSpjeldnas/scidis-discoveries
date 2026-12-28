# Formal verification

## Run

From the repository root run

```sh
python3 tools/verify.py scalar-input-three-state-linear-mpc-gas-undecidable
```

## Requirements

Use Python 3 with PyYAML, Elan, Lake and the local workspace pins for Lean 4.36.0 and Mathlib. Initial dependency retrieval requires network access unless cached.

For a fresh checkout, run this optional step from the repository root to fetch prebuilt dependencies before verification. Compiling Mathlib from source can exceed the verifier's build timeout.

```sh
(
  cd discoveries/scalar-input-three-state-linear-mpc-gas-undecidable/verification/lean || exit 1
  lake exe cache get $(awk '/^import Mathlib/ {print $2}' ScalarMpc/*.lean | sort -u)
)
```

## What is checked

The local target `ScalarMpc` imports the proof through `ScalarMpc.ScanCanonical`. Check T1 at `ScalarMpc.Register.scalar_mpc` and T2 at `ScalarMpc.Register.halting_to_bits`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## How to inspect the evidence

Start with [ScanCanonical](lean/ScalarMpc/ScanCanonical.lean) for input injectivity, optimizer existence, feedback and both conclusions. Compare the promises in [MPC](lean/ScalarMpc/MPC.lean) with the stability predicate in [Core](lean/ScalarMpc/Core.lean). Follow [ScanFinal](lean/ScalarMpc/ScanFinal.lean) for the arbitrary-start simulation and [Reduction](lean/ScalarMpc/Reduction.lean) for the rational construction. After building, inspect the printed axiom dependencies with

```sh
cd discoveries/scalar-input-three-state-linear-mpc-gas-undecidable/verification/lean
lake build ScalarMpc
lake env lean ScalarMpc/ScanCanonical.lean
```

## Scope and limitations

The formal input uses canonical paired rational data written in binary. Other serialization formats, numerical robustness, priority and a concrete constraint count lie outside these checks.
