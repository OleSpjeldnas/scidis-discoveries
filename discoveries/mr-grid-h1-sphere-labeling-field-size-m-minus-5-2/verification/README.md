# Verification

Verification instructions and check inventory for `mr-grid-h1-sphere-labeling-field-size-m-minus-5-2`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py mr-grid-h1-sphere-labeling-field-size-m-minus-5-2 --publish
```

To run the underlying native checks directly without the wrapper:

```bash
lake build MRGridH1Sphere
lake env lean --stdin <<'EOF'
import MRGridH1Sphere
#check @MRGridH1Sphere.four_row_mr
#check @MRGridH1Sphere.extend_mr
#check @MRGridH1Sphere.map_mr
#check @MRGridH1Sphere.encode_mr
#print axioms MRGridH1Sphere.four_row_mr
#print axioms MRGridH1Sphere.extend_mr
#print axioms MRGridH1Sphere.map_mr
#print axioms MRGridH1Sphere.encode_mr
EOF
cd discoveries/mr-grid-h1-sphere-labeling-field-size-m-minus-5-2
python3 -I verification/check_small.py
```

## Requirements

- Python 3.10+ with `PyYAML` (for `tools/verify.py`). `check_small.py` uses the standard library only and runs in under a second.
- Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` with cached Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, configured in the repository root `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`).

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | `analytical-proof` | Sections 4.5–4.7 of [`../paper.md`](../paper.md) | `MANUAL REVIEW` |
| `T2` | `lean-formalized` | `MRGridH1Sphere` (`MRGridH1Sphere.four_row_mr`) | `PASS` (no `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only) |
| `T3` | `lean-formalized` | `MRGridH1Sphere` (`MRGridH1Sphere.extend_mr`) | `PASS` (standard axioms only) |
| `T4` | `lean-formalized` | `MRGridH1Sphere` (`MRGridH1Sphere.map_mr`) | `PASS` (standard axioms only) |
| `T5` | `lean-formalized` | `MRGridH1Sphere` (`MRGridH1Sphere.encode_mr`) | `PASS` (standard axioms only) |
| `C1` | `exact-computation` | `python3 -I verification/check_small.py` | Zero-sum counts `0` (real weights) and `64` (control), then `OK` |

## How to inspect the evidence

- **Definition audit:** read `cycleSum` and `IsMR` at the top of [`lean/MRGridH1Sphere.lean`](lean/MRGridH1Sphere.lean). A simple cycle is a number of rows `k ≥ 2` with injective row and column lists, and the sum runs over `t` with successor `finRotate k t`. This is the cycle-sum condition of Brakensiek, Dhar and Gopi, [arXiv:2509.15013](https://arxiv.org/abs/2509.15013), Proposition 7, with `h = 1`.
- **Construction audit:** compare `wt`, `lab4` and `OnSpheres` with Section 2 of the paper, and `extend` and `encode` with the extension and mixed-radix encoding there.
- **Statement audit:** compare the `#check` output with `T2`–`T5`. `ZMod p` with `p` prime is the field `F_p`.
- **Axiom audit:** confirm that `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound` for all four theorems.
- **Computation audit:** `check_small.py` recomputes the sphere classes, enumerates cycles exactly, and recomputes the control witness from the definition of the cycle sum.

## Scope and limitations

- Lean checks `T2`–`T5` only. `T1` also needs the pigeonhole count, Bertrand's postulate, the flattening map, restriction to a subset of columns, the exponent estimate and Proposition 7 of [arXiv:2509.15013](https://arxiv.org/abs/2509.15013); these are checked by hand in the paper.
- No Lean nonvacuity witness is included. Section 4.5 of the paper shows that the sphere classes used are large, and `C1` exhibits a 24-column class.
- `C1` covers one small instance and is a sanity check, not part of the proof.
- The check does not establish historical novelty, which rests on manual literature inspection.
