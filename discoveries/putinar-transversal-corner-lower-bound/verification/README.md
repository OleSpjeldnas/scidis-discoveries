# Verification

## Run

Run the publication verifier from the repository root.

```bash
python3 tools/verify.py putinar-transversal-corner-lower-bound --publish
```

This discovery uses its own Lean workspace, because the proof needs Lean 4.35.0 and an external dependency that differ from the root workspace. These commands reproduce the check by hand.

```bash
cd discoveries/putinar-transversal-corner-lower-bound/verification/lean
lake build PutinarCornerLB
lake env lean --stdin <<'LEAN'
import PutinarCornerLB
#check @PutinarCornerLB.localBranchA_holds
#print axioms PutinarCornerLB.localBranchA_holds
LEAN
```

## Requirements

- Python 3.10 or later with PyYAML for the verifier.
- Elan, which installs the pinned Lean toolchain `leanprover/lean4:v4.35.0` from [lean-toolchain](lean/lean-toolchain).
- Network access for the first build, which fetches Mathlib and the other packages pinned in [lake-manifest.json](lean/lake-manifest.json).
- Several gigabytes of disk space for the Mathlib build.

## What is checked

| Claim | Evidence | Check |
| --- | --- | --- |
| T1 | [Main module](lean/PutinarCornerLB/QMain.lean), `PutinarCornerLB.localBranchA_holds` | The verifier builds the target in the local workspace, checks the declaration's module and proposition type, and audits its axioms. |
| T2 | [Manuscript, Section 4.5](../paper.md#45-upper-bound-and-transfer-t2) | Read the substitution argument and compare it with Theorem 2.19 of the cited upper-bound paper. |

## How to inspect the evidence

- [QStatement.lean](lean/PutinarCornerLB/QStatement.lean) defines `IsSOS`, `InTruncQM`, `IsArchimedeanQM`, `TransversalCorner` and `SosdegLowerBound`, and states `LocalBranchA` and `BranchA`. Compare these with the definitions in [Section 2 of the manuscript](../paper.md#2-setup-definitions-and-assumptions).
- [QReduction.lean](lean/PutinarCornerLB/QReduction.lean) restricts a certificate to a plane and proves the Taylor bound.
- [QUnivariate.lean](lean/PutinarCornerLB/QUnivariate.lean), [QDamping.lean](lean/PutinarCornerLB/QDamping.lean) and [QPlanar.lean](lean/PutinarCornerLB/QPlanar.lean) hold the Markov, Fejér-kernel and planar arguments.
- [QMain.lean](lean/PutinarCornerLB/QMain.lean) proves `localBranchA_holds`, then derives `branchA_holds` with the Archimedean and $n\ge2$ hypotheses. The axiom audit permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Scope and limitations

The original sources passed an offline clean-room kernel replay with `leanchecker` on Lean 4.35.0 and an axiom audit of both end-to-end theorems. The study also received two internal AI-assisted blind reviews. The Lean proof imports lemmas from the Lucas-Slot [OptimalConvergenceRates](https://github.com/Lucas-Slot/OptimalConvergenceRates) package, which is released under Apache-2.0 and pinned in the manifest. The public verifier checks T1 only, and it leaves T2's upper bound to manual comparison with the cited literature. The constants in T1 are not optimized, and the [manuscript](../paper.md) lists the remaining limitations.
