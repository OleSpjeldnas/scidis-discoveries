# Verification

Verification instructions and check inventory for `wsept-fixed-machines-exact-variance-exponent`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py wsept-fixed-machines-exact-variance-exponent --publish
```

To run the underlying native checks directly without the wrapper:

```bash
lake build WseptFixedMachines
lake env lean --stdin <<'EOF'
import WseptFixedMachines
open WseptFixedMachines
#check @main_log_free
#check @upper_general_log_free
#check @lb_ratio_discrete
#check @hsb_OPT_bound
#check @blk_start_bound
#check @listPolicy_cost_lt_top
#print Instance
#print Policy
#print axioms main_log_free
EOF
```

## Requirements

- Python 3.10+ with `PyYAML` (for `tools/verify.py`).
- Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` with cached Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, configured in the repository root `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`).

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | `lean-formalized` | `WseptFixedMachines` (`WseptFixedMachines.main_log_free`) | `PASS` (no `sorryAx`; standard axioms `[propext, Classical.choice, Quot.sound]` only) |
| `T2` | `lean-formalized` | `WseptFixedMachines` (`WseptFixedMachines.upper_general_log_free`) | `PASS` (same axiom check) |
| `T3` | `lean-formalized` | `WseptFixedMachines` (`WseptFixedMachines.lb_ratio_discrete`) | `PASS` (same axiom check) |
| `T4` | `lean-formalized` | `WseptFixedMachines` (`WseptFixedMachines.hsb_OPT_bound`) | `PASS` (same axiom check) |
| `T5` | `lean-formalized` | `WseptFixedMachines` (`WseptFixedMachines.blk_start_bound`) | `PASS` (same axiom check) |
| `T6` | `lean-formalized` | `WseptFixedMachines` (`WseptFixedMachines.listPolicy_cost_lt_top`) | `PASS` (same axiom check) |

## How to inspect the evidence

- **Model audit:** read `Instance`, `SCVLe`, `Obs`, `Dec`, `State.exec`, `Policy`, `Policy.cost` and `OPT` in [`lean/WseptFixedMachines/Policy.lean`](lean/WseptFixedMachines/Policy.lean). A policy has an arbitrary probability space of seeds and a measurable decision function. It sees completion times only after completion, may idle, and is consulted again whenever a job completes before a planned start. `OPT` is the infimum of the expected weighted completion time over all such policies.
- **WSEPT audit:** `staticListPolicy hm ord` is non-idling list scheduling in the order `ord`. The theorems require `Antitone (fun k => w (ord k) / mean (ord k))`, which is the WSEPT order condition.
- **Statement audit:** compare the `#check` output for each declaration with the claims in [`../discovery.yaml`](../discovery.yaml). Costs and `OPT` take values in `[0, ∞]`. `T6` shows that list-scheduling costs, and hence `OPT`, are finite, so the `toReal` comparisons are between the true values.
- **Constants:** `cH`, `cW`, `CB`, `CUpperLF` and `cLower` are defined in the Lean sources and match Section 2 of the paper. `T1` is proved with `c_m = cLower m` and `C_m = max (cLower m) (2 * CUpperLF m)`.
- **Lower-bound instance:** `lbInstance` in [`lean/WseptFixedMachines/LowerBridge.lean`](lean/WseptFixedMachines/LowerBridge.lean) has `m` unit jobs of weight 2 and `k^(2m-2)` jobs that have length `k^(m+1)` with probability `k^(-2m)` and weight `k^(1-m)`. The exact rational cost comparison is in `GapGeneral.lean`.
- **Axiom audit:** confirm that `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

## Scope and limitations

- Lean checks all six claims, including the probabilistic model. It does not check that this model is equivalent to other formalizations of non-anticipatory policies in the literature. Section 2 of the paper argues that it contains the usual class.
- `Main.lean` also contains an earlier statement `main` with an extra logarithmic factor. It is superseded by `main_log_free` and is not a published claim.
- The check does not establish historical novelty, which rests on manual literature inspection. Two sources relevant to priority at `m = 2` could not be read (Section 5 of the paper).
