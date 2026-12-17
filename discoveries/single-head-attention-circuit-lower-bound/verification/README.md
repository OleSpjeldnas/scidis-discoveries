# Verification

Verification instructions and check inventory for `single-head-attention-circuit-lower-bound`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py single-head-attention-circuit-lower-bound --publish
```

To run the underlying native verification directly without the wrapper (from the repository root):

```bash
lake build SingleHeadAttentionLB
lake env lean --stdin <<'EOF'
import SingleHeadAttentionLB
#check @SingleHeadAttentionLB.main_theorem
#check @SingleHeadAttentionLB.hasBilinearRank_of_attentionComputes
#check @SingleHeadAttentionLB.elementary_log_deriv_structure
#print axioms SingleHeadAttentionLB.main_theorem
#print axioms SingleHeadAttentionLB.hasBilinearRank_of_attentionComputes
#print axioms SingleHeadAttentionLB.elementary_log_deriv_structure
EOF
```

## Requirements

- Python 3.10+ with `PyYAML` (for `tools/verify.py`).
- Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` with cached Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), configured in the repository root `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | `lean-formalized` | `SingleHeadAttentionLB` (`SingleHeadAttentionLB.main_theorem`) | `PASS` (no `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only) |
| `T2` | `lean-formalized` | `SingleHeadAttentionLB` (`SingleHeadAttentionLB.hasBilinearRank_of_attentionComputes`) | `PASS` (no `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only) |
| `T3` | `lean-formalized` | `SingleHeadAttentionLB` (`SingleHeadAttentionLB.elementary_log_deriv_structure`) | `PASS` (no `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only) |

## How to inspect the evidence

- **Formal statement audit**: Compare the `#check` type signatures printed by `tools/verify.py` against the prose statements of `T1`, `T2`, and `T3` in [`../paper.md`](../paper.md) and [`../discovery.yaml`](../discovery.yaml):
  - `SingleHeadAttentionLB.main_theorem` and `SingleHeadAttentionLB.hasBilinearRank_of_attentionComputes` in [`lean/SingleHeadAttentionLB.lean`](lean/SingleHeadAttentionLB.lean)
  - Circuit and exponent definitions (`ArithCircuit`, `MatMulComputes`, `mOf`, `omegaR`, `ExpLogCircuit`, `DefinedEverywhere`, `softmaxRow`, `singleHeadAttention`, `AttentionComputes`, `HasBilinearRank`) in [`lean/SingleHeadAttentionLB/Defs.lean`](lean/SingleHeadAttentionLB/Defs.lean)
  - Bilinear rank lower bound, `3 x 3 x 3` block splitting (`hasBilinearRank_block_split`), and tensor-powering exponent bound (`rpow_omegaR_le_of_hasBilinearRank`) in [`lean/SingleHeadAttentionLB/BilinearRank.lean`](lean/SingleHeadAttentionLB/BilinearRank.lean)
  - Real-analytic ring `Cω`, meromorphic fraction field `Mω`, and affine `(A, B, c, v)` embedding in [`lean/SingleHeadAttentionLB/AnalyticField.lean`](lean/SingleHeadAttentionLB/AnalyticField.lean)
  - Mixed partial derivative extraction and `exp_matMul_mem_specField` in [`lean/SingleHeadAttentionLB/CircuitSpecialization.lean`](lean/SingleHeadAttentionLB/CircuitSpecialization.lean)
  - No-poles lemma, trace–norm descent, and `SingleHeadAttentionLB.elementary_log_deriv_structure` in [`lean/SingleHeadAttentionLB/LogDerivStructure.lean`](lean/SingleHeadAttentionLB/LogDerivStructure.lean)
  - Degree-`(1,1)` Taylor extraction (`circuit_crossPart_span`, `hasBilinearRank_of_gate_span`) in [`lean/SingleHeadAttentionLB/TaylorExtraction.lean`](lean/SingleHeadAttentionLB/TaylorExtraction.lean)
- **Axiom audit**: Confirm `#print axioms` lists only subsets of `[propext, Classical.choice, Quot.sound]` with zero `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

## Scope and limitations

- The Lean checks mechanically verify the implications `DefinedEverywhere ∧ AttentionComputes → size lower bound`, but no separate Lean non-vacuity witness is configured; satisfiability of the hypotheses by the naive $O(N^2 m)$ softmax circuit is established analytically.
- Automated checks verify formal soundness relative to `Defs.lean`, not whether `omegaR` or `singleHeadAttention` matches external literature conventions or whether the bound improves prior work; those rest on manual inspection of `Defs.lean` and the cited literature.
- Static division-pole analyzers may flag helper lemmas inside algebraic field constructions; in the main theorems, all divisions are guarded by `DefinedEverywhere` or nonzero field denominators proved in Lean.
