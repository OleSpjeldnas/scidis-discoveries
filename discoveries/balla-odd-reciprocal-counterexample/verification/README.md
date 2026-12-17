# Verification

Verification instructions and check inventory for `balla-odd-reciprocal-counterexample`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py balla-odd-reciprocal-counterexample --publish
```

To run the underlying native checks directly without the wrapper:

```bash
# Shared-workspace Lean build and axiom audit (from repository root):
lake build BallaOddReciprocal
lake env lean --stdin <<'EOF'
import BallaOddReciprocal
#check @balla_odd_reciprocal_counterexample_infinite
#check @Balla.SymplecticGQ.hasEquiangularLines_of_symplecticGQ
#print axioms balla_odd_reciprocal_counterexample_infinite
#print axioms Balla.SymplecticGQ.hasEquiangularLines_of_symplecticGQ
EOF

# Auxiliary exact integer and asymptotic sanity check (from discoveries/balla-odd-reciprocal-counterexample/):
python3 verification/check_instances.py
```

## Requirements

- Python 3.10+ with `PyYAML` (for `tools/verify.py`; `verification/check_instances.py` uses Python stdlib only).
- Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` with cached Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, configured in the repository root `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`).

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | `lean-formalized` | `BallaOddReciprocal` (`balla_odd_reciprocal_counterexample_infinite`) | `PASS` (no `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only) |
| `C1` | `lean-formalized` | `BallaOddReciprocal` (`Balla.SymplecticGQ.hasEquiangularLines_of_symplecticGQ`) | `PASS` (no `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only) |
| `T2` | `analytical-proof` | `python3 verification/check_instances.py` | `MANUAL REVIEW` (auxiliary check exits `0` matching `^ALL CHECKS PASSED:`) |

## How to inspect the evidence

- **Formal statement audit**: Compare the `#check` signatures printed by `tools/verify.py` against the prose statements of `T1` and `C1` in [`../paper.md`](../paper.md) and [`../discovery.yaml`](../discovery.yaml):
  - `balla_odd_reciprocal_counterexample_infinite` in [`lean/BallaOddReciprocal.lean`](lean/BallaOddReciprocal.lean)
  - `Balla.SymplecticGQ.hasEquiangularLines_of_symplecticGQ` in [`lean/BallaOddReciprocal/SymplecticGQ.lean`](lean/BallaOddReciprocal/SymplecticGQ.lean)
  - `Balla.HasEquiangularLines`, `Balla.ballaBound`, `Balla.hasEquiangularLines_of_psd_rank`, and `Balla.balla_arithmetic_bounds` in [`lean/BallaOddReciprocal/BallaDefs.lean`](lean/BallaOddReciprocal/BallaDefs.lean)
- **Axiom audit**: Confirm `#print axioms` lists only subsets of `[propext, Classical.choice, Quot.sound]` with zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.
- **Analytical derivation inspection**: Review Section 4.3 of [`../paper.md`](../paper.md) for the closed-form asymptotic ratio ($4/3$), linear additive gap, distinctness of $k = 2^{m+1}$, and embedding intervals, together with [`check_instances.py`](check_instances.py).

## Scope and limitations

- The Lean checks verify `T1` and `C1` mechanically, but do **not** verify the `4/3` asymptotic limit, the isometric embedding intervals, or the strict monotonicity/distinctness of $k = 2^{m+1}$ as explicit conjuncts (`T2` remains `analytical-proof`).
- `Balla.HasEquiangularLines d alpha n` encodes $n$ unit vectors in $\mathbb{R}^d$ with $|\langle v_i, v_j \rangle| = \alpha$ for $i \ne j$; distinctness of the resulting lines requires $\alpha < 1$, which holds for all $k \ge 1$ ($\alpha = 1/(2k+1) \le 1/3$).
- No separate nonvacuity theorem is configured in Lean, although `T1` applies concretely at $m = 2$ ($k = 8, n = 67{,}650, d = 50{,}226$).
- Automated checks do not verify whether `Balla.ballaBound` matches external published text or establish historical novelty; those rest on manual literature inspection.
