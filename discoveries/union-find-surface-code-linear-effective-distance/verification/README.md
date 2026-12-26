# Verification guide

## Run

From the repository root run

    python3 tools/verify.py union-find-surface-code-linear-effective-distance

For a separate kernel replay, enter this directory's lean subdirectory and run

    lake build UFEffectiveDistance
    lake env leanchecker --fresh UFEffectiveDistance

## Requirements

Use Python 3 with the repository verifier dependencies and Lake with Lean 4.36.0. The local workspace has no external Lean libraries.

## What is checked

T1 names UFEffectiveDistance.main_theorem. Check its conjunction for positivity, both bounds on each concrete graph and the quantified transfer. The allowed axioms are propext, Classical.choice and Quot.sound. C1 requires reading the analytical argument.

## How to inspect the evidence

Open [the module](lean/UFEffectiveDistance.lean). Compare s1ZNb and s1XNb with the intended schedule. Follow s1_single_fault_equiv and s1Phys_detZ_and_logicalZ_equiv into the graph reduction. Inspect theorem3_master_induction, corollary4_walk_cover and uf_linear_effective_distance for the charging and counting steps. Compare ufRunState_boundary_invariant with the hypotheses of s1_def2_boundary_invariant_transfer. For C1 trace the final row edges and count their endpoints modulo two.

## Scope and limitations

The kernel checks the encoded definitions. Physical interpretation, equivalence to other circuits, and the readout distribution in C1 remain outside this replay.
