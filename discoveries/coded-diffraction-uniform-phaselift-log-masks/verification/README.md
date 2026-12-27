# Verification guide

## Run

From the repository root run

```sh
python3 tools/verify.py coded-diffraction-uniform-phaselift-log-masks
```

For a fresh checkout, you can fetch compiled Mathlib dependencies before running the verifier. From the repository root, run the following commands in a subshell to build the proof alone.

```sh
(
  cd discoveries/coded-diffraction-uniform-phaselift-log-masks/verification/lean || exit 1
  lake exe cache get $(awk '/^import Mathlib/{print $2}' UniformPhaseLift/*.lean | sort -u)
  lake build UniformPhaseLift
)
```

## Requirements

Use Python 3 with PyYAML, Lean 4.36.0 and Lake with the local workspace's pinned Mathlib. The initial build may need network access to fetch dependencies.

## What is checked

The UniformPhaseLift library imports Model and Witness. The verifier checks the declarations for T1 and C1 and permits only propext, Classical.choice and Quot.sound as axioms.

## How to inspect the evidence

Start in `lean/UniformPhaseLift/Model.lean`. Compare Admissible, lifted and UniformUniqueness with Section 2, then check the position of the measurable set in uniform_phaselift. Follow uniform_cos in Uniform.lean through Chain, Block, Hamming and Union. Final.lean supplies uniform_separation and LinAlg.lean proves unique_of_separating. In Witness.lean inspect quat and quat_admissible, then nonvacuity_witness.

## Scope and limitations

The formal result gives a measurable subset of successful draws. It does not require measurability of the entire success set. No numerical reconstruction, stability test, literature comparison or lower bound is checked.
