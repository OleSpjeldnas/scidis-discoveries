# Verification

Verification instructions and check inventory for `mr-grid-h2-single-exponential`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py mr-grid-h2-single-exponential --publish
```

To run the underlying native checks directly without the wrapper:

```bash
# Shared-workspace Lean build and axiom audit (from repository root):
lake build MRGridH2Square
lake env lean --stdin <<'EOF'
import MRGridH2Square
#check @mr_grid_h2_exponential_threshold
#check @MrGridH2.goodLabeling_implies_isMRGridCode
#check @MrGridH2.gammaLabel_good
#print axioms mr_grid_h2_exponential_threshold
#print axioms MrGridH2.goodLabeling_implies_isMRGridCode
#print axioms MrGridH2.gammaLabel_good
EOF

# Auxiliary dimension and small-grid GoodLabeling sanity check (from discoveries/mr-grid-h2-single-exponential/):
python3 verification/check_bounds.py
```

## Requirements

- Python 3.10+ with `PyYAML` (for `tools/verify.py`; `verification/check_bounds.py` uses Python stdlib only).
- Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` with cached Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, configured in the repository root `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`).

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | `lean-formalized` | `MRGridH2Square` (`mr_grid_h2_exponential_threshold`) | `PASS` (no `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only) |
| `T2` | `lean-formalized` | `MRGridH2Square` (`MrGridH2.goodLabeling_implies_isMRGridCode`) | `PASS` (no `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only) |
| `C1` | `lean-formalized` | `MRGridH2Square` (`MrGridH2.gammaLabel_good`) | `PASS` (no `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only) |
| `T3` | `analytical-proof` | `python3 verification/check_bounds.py` | `MANUAL REVIEW` (auxiliary check exits `0` matching exact stdout string) |

## How to inspect the evidence

- **Formal statement audit**: Compare the `#check` type signatures printed by `tools/verify.py` against `T1`, `T2`, and `C1` in [`../paper.md`](../paper.md) and [`../discovery.yaml`](../discovery.yaml):
  - `mr_grid_h2_exponential_threshold` in [`lean/MRGridH2Square.lean`](lean/MRGridH2Square.lean) and [`lean/MRGridH2Square/Main.lean`](lean/MRGridH2Square/Main.lean)
  - `MrGridH2.IsMRGridCode`, `MrGridH2.IsCodeword`, `MrGridH2.RecoverablePattern`, `MrGridH2.Acyclic`, and `MrGridH2.SimpleCycle` in [`lean/MRGridH2Square/Definitions.lean`](lean/MRGridH2Square/Definitions.lean)
  - `MrGridH2.GoodLabeling` and `MrGridH2.goodLabeling_implies_isMRGridCode` in [`lean/MRGridH2Square/Reduction.lean`](lean/MRGridH2Square/Reduction.lean)
  - `MrGridH2.klrLabel`, `MrGridH2.klrLabel_ne_zero`, `MrGridH2.gammaLabel`, `MrGridH2.gammaDim`, `MrGridH2.gammaDim_le`, and `MrGridH2.gammaLabel_good` in [`lean/MRGridH2Square/Construction.lean`](lean/MRGridH2Square/Construction.lean)
- **Axiom audit**: Confirm `#print axioms` lists only subsets of `[propext, Classical.choice, Quot.sound]` with zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.
- **Analytical & small-grid inspection**: Review Section 4.1–4.3 of [`../paper.md`](../paper.md) and run [`check_bounds.py`](check_bounds.py).

## Scope and limitations

- The Lean checks mechanically prove `T1`, `T2`, and `C1` with zero `sorry`, but do **not** formalize the published $2^{\Omega(n)}$ lower bound or runtime complexity bounds (`T3` remains `analytical-proof`).
- `T1` uses `MrGridH2.gammaEquivGalois` (`LinearEquiv.ofFinrankEq`), a noncomputable $\mathbb{F}_2$-linear isomorphism from `GammaSpace k` to `GaloisField 2 (gammaDim k)`, and does not construct an explicit irreducible polynomial over $\mathbb{F}_2$ or formalized encoding/decoding algorithms.
- No separate Lean nonvacuity theorem is configured, although `C1` gives an explicit inductive witness verified exhaustively for $n = 2, 3, 4$ in [`check_bounds.py`](check_bounds.py).
- Automated checks do not establish whether `MrGridH2.IsMRGridCode` matches external literature conventions or prove historical novelty; those rest on manual literature inspection and statement comparison.
