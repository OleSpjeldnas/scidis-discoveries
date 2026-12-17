# Verification

## Run

From the repository root, run the publication verifier.

```sh
python3 tools/verify.py c3-inverse-free-choi-tester --publish
```

To inspect a theorem directly through the shared Lean workspace, run the following from the same directory.

```sh
lake build C3ChoiTester
lake env lean --stdin <<'LEAN'
import C3ChoiTester
#check @C3.six_copy_circuit_completeness_soundness
#print axioms C3.six_copy_circuit_completeness_soundness
LEAN
```

## Requirements

- Python 3.10 or later with PyYAML for the verifier.
- Lean 4.36.0 and Lake using the root [toolchain](../../../lean-toolchain) and [dependency manifest](../../../lake-manifest.json), which pins Mathlib and its dependencies.

## What is checked

| Claim | Evidence | Module and declaration |
| --- | --- | --- |
| T1 | Lean | [C3AffineAlgebra](lean/C3ChoiTester/C3AffineAlgebra.lean), `C3.sublemma_4b` |
| T2 | Lean | [C3AffineAlgebra](lean/C3ChoiTester/C3AffineAlgebra.lean), `C3.sublemma_4a` |
| T3 | Lean | [C3AffineAlgebra](lean/C3ChoiTester/C3AffineAlgebra.lean), `C3.monomial_c3_diagonal_square_in_d2` |
| T4 | Lean | [C3Transpose](lean/C3ChoiTester/C3Transpose.lean), `C3.clifford_mul_transpose_pauli` |
| T5 | Lean | [C3Transpose](lean/C3ChoiTester/C3Transpose.lean), `C3.c3_mul_transpose_in_c2` |
| T6 | Lean | [C3Main](lean/C3ChoiTester/C3Main.lean), `C3.inverse_free_c3_tester_completeness_soundness` |
| T7 | Lean | [C3Main](lean/C3ChoiTester/C3Main.lean), `C3.six_copy_circuit_completeness_soundness` |
| A1 | Analytical proof | [Manuscript, Section 4](../paper.md#4-method-construction-and-evidence) |
| N1 | Analytical proof | [Manuscript, Section 4.5](../paper.md#45-n1-counterexample) |

The verifier builds [C3ChoiTester](lean/C3ChoiTester.lean) and audits all seven Lean declarations against the axiom allowlist. It reports the two analytical claims for manual review.

## How to inspect the evidence

Use `#check` and `#print axioms` on each declaration above. Compare the statements with [Section 3 of the paper](../paper.md#3-main-results) and check that the only reported axioms are `propext`, `Classical.choice`, and `Quot.sound`, or a subset. The [definitions module](lean/C3ChoiTester/C3Defs.lean) contains the affine action, Boolean degrees, hierarchy classes, distance, and fourth-moment definitions. The transpose module defines the decomposition hypothesis. The main module defines the stability and inverse hypotheses, sixth moment, and acceptance expressions.

## Scope and limitations

The original Lean sources underwent an internal automated clean-room kernel replay with an axiom audit. Internal blind AI-assisted review also examined the mathematical arguments. The public build checks the formal implications. The decomposition, stability, and inverse hypotheses remain explicit premises of the relevant declarations, and the package supplies no in-Lean joint witness. The paper gives analytical derivations of the premises from prior work. Physical circuit semantics, actual query accounting, and the one-qubit counterexample are also analytical.
