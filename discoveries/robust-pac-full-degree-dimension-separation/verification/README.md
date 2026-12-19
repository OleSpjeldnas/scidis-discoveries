# Verification

## Run

From the repository root, run `python3 tools/verify.py robust-pac-full-degree-dimension-separation --publish`.

## Requirements

Lean 4.36.0 through elan, Lake, and Python 3. The proof imports Lean's standard library.

## What is checked

| Claim | Source | Declaration |
| --- | --- | --- |
| T1 | [Lean source](lean/RobustPacSeparation.lean) | `RobustPacSeparation.main_theorem` |

## How to inspect the evidence

Read the definitions of the tag, perturbation relation, full-degree predicate and hardness predicate, followed by the witnesses and the quantified theorem. The verifier audits the theorem for standard axiom dependencies.

## Scope and limitations

The build checks the stated dimension separation under the encoded definitions. It supplies no metric-model result or formal learner bound.
