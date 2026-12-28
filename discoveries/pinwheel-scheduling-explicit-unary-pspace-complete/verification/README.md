# Verification

## Run

On a fresh checkout, fetch the compiled Mathlib dependencies to keep the build within the verifier's time limit. From the repository root run

```sh
(
  cd discoveries/pinwheel-scheduling-explicit-unary-pspace-complete/verification/lean || exit 1
  lake exe cache get $(awk '/^import Mathlib/ {print $2}' UnaryPinwheelScheduling/*.lean | sort -u)
)
```

Then run

```sh
python3 tools/verify.py pinwheel-scheduling-explicit-unary-pspace-complete
```

## Requirements

Use Python 3 with the repository verifier dependencies, Lake, Lean 4.36.0 and the package workspace's pinned Mathlib. Allow time for the first build of the 115 supporting modules.

## What is checked

The local target `UnaryPinwheelScheduling` exports `UnaryPinwheelScheduling.explicitUnaryPinwheel`. The verifier builds the target and checks the declaration against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`.

## How to inspect the evidence

Read [the declaration](lean/UnaryPinwheelScheduling.lean) and follow it into [UExplicit](lean/UnaryPinwheelScheduling/UExplicit.lean). In the same directory compare PinwheelEncoding with Model for membership, PolyReverse and ShortClockRigidity for schedule equivalence, and Transducer with UFinish for the charge and the construction of indexed queries. Inspect the order of quantifiers and the decode and re-encode conditions.

## Scope and limitations

The kernel checks T1. For C1 independently check the two simulations at the end of Section 4, particularly the stack space bound and the unary cost of intermediate arithmetic. The verifier cannot establish literature priority.
