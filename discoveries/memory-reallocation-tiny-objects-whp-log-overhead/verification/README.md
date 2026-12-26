# Checking the allocator proof

## Run

From the repository root run

```sh
python3 tools/verify.py memory-reallocation-tiny-objects-whp-log-overhead
```

## Requirements

Use Python 3 with the repository verifier dependencies, Lake, Lean 4.36.0 and the Mathlib revision pinned by the package manifest in `verification/lean`. The first build needs access to the dependencies.

## What is checked

The verifier builds TinyRealloc and checks the declarations for T1 against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. The explicit constant appears in `exists_allocator` and supplies the witness in `tiny_objects_whp_log`.

## How to inspect the evidence

In `lean/TinyRealloc/`, compare the legal updates, prefix placement and cost in Model.lean with Section 2. Follow the class positions in Classes.lean and the cell maps in Region.lean through Layout.lean. Step.lean bounds movement and counts exceptional offsets. Parameters.lean proves the space and scale bounds. Main.lean constructs the prefix allocator and derives the tail estimate. Its `nonvacuity_witness` inserts sizes three and one and deletes the first, with three exactly at the cutoff.

## Scope and limitations

Inspect the order of quantifiers in Main.lean. A single seed is reused, so the exceptional events can be dependent. The proof checks address changes between placements. It provides no timing or temporary storage bound.
