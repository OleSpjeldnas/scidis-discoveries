# Verifying the cyclic BWT bound

## Run

For a cold build, first fetch the compiled Mathlib dependencies to avoid the verifier's build timeout. From the repository root, run

```sh
(
  cd discoveries/bwt-runs-single-edit-polynomial-r-constant-sensitivity/verification/lean || exit 1
  lake exe cache get $(awk '/^import Mathlib/{print $2}' BWTEditBound/*.lean | sort -u)
)
```

Then run

```sh
python3 tools/verify.py bwt-runs-single-edit-polynomial-r-constant-sensitivity
```

## Requirements

Use Python 3 with the repository verifier dependencies, Lake, Lean 4.36.0 and the bundled pin of Mathlib. A cold build requires access to the dependencies.

## What is checked

The verifier builds BWTEditBound and audits the declarations for T1 and T2. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## How to inspect the evidence

Start with [Defs](lean/BWTEditBound/Defs.lean) for the rotations, linear run count, edit relation and Boolean witness. Compare [the final statements](lean/BWTEditBound.lean) with Section 3. Reduction and Shifts describe the merge and uniqueness arguments. Periodicity and ShortLinks control close lengths. Separation and LongLinks give the count per original run and scale. Analytic handles the final inequalities and limit.

To inspect the types and dependencies directly after building, run

```sh
cd discoveries/bwt-runs-single-edit-polynomial-r-constant-sensitivity/verification/lean
lake env lean --stdin <<'LEAN'
import BWTEditBound
#check BWTEditBound.bwt_edit_runs_bound
#check BWTEditBound.side_b_corollary
#check BWTEditBound.nonvacuity_witness
#print axioms BWTEditBound.bwt_edit_runs_bound
#print axioms BWTEditBound.side_b_corollary
#print axioms BWTEditBound.nonvacuity_witness
LEAN
```

## Scope and limitations

Read the final deduction in Section 4 for C1. The automated checks cover the formal statements of T1 and T2. They do not assess priority, sharpness or performance of dynamic indexes.
