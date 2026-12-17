# Verification

## Run

From the repository root:

```bash
python3 tools/verify.py boolean-quantum-query-lower-bound --publish
```

For direct compilation and inspection from the same directory:

```bash
lake build BooleanQuantumQueryLB
lake env lean --stdin <<'EOF'
import BooleanQuantumQueryLB
#check @BooleanQuantumQueryLB.main
#print axioms BooleanQuantumQueryLB.main
EOF
```

## Requirements

- Python 3.10 or later and PyYAML for the verifier.
- Lean 4.36.0 and Lake, as pinned in the [root toolchain file](../../../lean-toolchain).
- Mathlib and its transitive dependencies at the revisions in the [root Lake manifest](../../../lake-manifest.json).

## What is checked

| Claim | Source and declaration | Check |
| :--- | :--- | :--- |
| T1 | [BooleanQuantumQueryLB.lean](lean/BooleanQuantumQueryLB.lean), `BooleanQuantumQueryLB.main` | Compile the proof, print its type, and audit its axiom dependencies. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. |

## How to inspect the evidence

Compare the printed type against [the theorem](../paper.md#t1). The definitions `bitOracle`, `QuantumQueryAlg`, `ComputesWithQueries`, and `Q_eps` encode the oracle, the algorithm, the worst-case error condition, and the minimum query count. The theorem bounds each feasible query count and uses `exists_alg_n_queries` to show that the feasible set has a minimum. Follow `applySteps_mem_V_T`, `sos_dual_acceptProb`, `highDeg_card_lb`, `spielman_srivastava_parseval`, and `error_lb_of_highDeg_lb` for the main proof steps.

## Scope and limitations

The checks cover the formal statement for all natural numbers $n\ge 10$ at worst-case error $1/12000$. The accepting set is existential, and the theorem exports the displayed real-valued inequality. The literature comparison and correspondence between the mathematical model and the Lean definitions can be inspected in the manuscript and source.

An isolated build, kernel check, and axiom audit passed for the original formalization. Two internal model-assisted reviews re-derived the mathematical argument from the proof materials. The public declaration puts the original proof's numerical witnesses directly in the theorem type.
