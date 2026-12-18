# Exoweight × QMBL Open Problems Pilot

**5 of 5 targets verified and claim-ready.** The archived verifier returned four new variational records and one first-state candidate. Each pair used the same state with two seeds, two samplers and two local-energy implementations. Every combined receipt has `problems: []`. These are pilot outcomes against the archived instances. Final first-state priority belongs to the leaderboard.

[Agent workbook](QMBL_WORKBOOK.md) · [Next ten targets](ROADMAP_TOP10.md) · [Machine-readable results](results.json) · [Winning code](code/)

## Verified scoreboard

Follow each target number to its combined receipt. Energies and one-sigma errors are per site in the instance's units. Margin is the previous variational energy minus the combined energy. A positive value means improvement.

| Pilot | Instance ID | Combined energy/site | σ/site | Prior variational result | Margin/site |
|---|---|---:|---:|---|---:|
| [T1](pilot_receipts/target1_hchain20/combined.json) | `Hchain/chain_20_O_R3.6_sto6g` | -0.4819791642785564 | 1.134188295909452e-07 | First candidate | — |
| [T2](pilot_receipts/target2_honeycomb98/combined.json) | `Heisenberg/honeycomb-7x7_98_P` | -0.5460126295575988 | 8.805477197157627e-07 | Fu 2024 -0.5421 | 0.003912629557598746 |
| [T3](pilot_receipts/target3_triangular64/combined.json) | `J1J2/triangular_64_P_0.125` | -0.512511856662462 | 2.3529305915605084e-05 | Iqbal 2016 -0.51195 | 0.0005618566624620014 |
| [T4](pilot_receipts/target4_tj64/combined.json) | `tJ/square_64_P_h8_J0.4` | -0.6633667426662222 | 5.6002760316643924e-05 | Sorella 2002 -0.64266 | 0.02070674266622219 |
| [T5](pilot_receipts/target5_hubbard64/ls3_v4_combined.json) | `Hubbard/square_64_P_25_8` | -0.9149610752426722 | 4.897163482944322e-05 | mVMC -0.914828125 | 0.0001329502426722362 |

T1 has no prior variational entry. Its energy is below the projected FCIQMC estimate of -0.48197799999999996 Ha/atom. T5 also falls below the projected FN-GFMC value of -0.913753125. Neither comparison establishes an exact ground-state energy.

## Evidence and custody

- [pilot_receipts/](pilot_receipts/) contains 28 files. All ten seed scores are `qualified: true` with `status: "warn"`. Both T1 seeds and [T3 seed 1](pilot_receipts/target3_triangular64/score_1.json) have tail indices below two. The verifier flags those uncertainties as unreliable. Treat significance in σ as nominal. T2 has convergence and mode warnings. T4 and T5 have tail warnings. T5 has the largest seed disagreement, still within the 2.5σ limit.
- The Colab runs used **`QMBL_CHILD_SANDBOX=0`**. The verifier ran state code in a child process without namespace isolation and used symbolic-batch `jax.export` (StableHLO). The scorer read the parameters. Keep isolation enabled where available. These receipts do not establish an independent sandboxed rerun.
- Public copies use relative path labels and redact runtime host IDs. Measurements, verifier flags, hashes and filenames are preserved. Code and instance snapshots are included. Checkpoints, full training logs and the external verifier are separate.
- [results.json](results.json) retains each combined card and both measurements, including wall seconds, versions and verifier state hashes. Paths resolve from this directory. `checkpoint_sha256` is null where no matching checksum was archived. In particular, T2's [checksum](pilot_receipts/target2_honeycomb98/sha256.txt) names `state_best.msgpack`, but [seed 1](pilot_receipts/target2_honeycomb98/score_1.json) and [seed 2](pilot_receipts/target2_honeycomb98/score_2.json) name `state_last.msgpack`. The short verifier hash is distinct from a file SHA-256.
- [code/](code/) groups the DMRG exporter and JAX evaluator under `target1_hchain/`, spin models under `spin_nqs/`, fermion models under `fermion_nqs/`, the configuration generator under `colab/` and pilot inputs under `instances/`.

## Verify locally

From the repository root, run `python3 qmbl/verify_results.py`. This standard-library check compares all three result tables and the JSON summary to the receipts, checks seed identity and qualification, and independently recomputes the weighted estimates, agreement and record thresholds. It requires no GPU.

For an independent recombination, set `VERIFIER_DIR` to an absolute path to the [QMBL verifier at v1.14](https://github.com/quantum-many-body-leaderboard/verifier/tree/c2c1d668ee3b74ff1e59b1379c51ae5e0b640daa) with its requirements installed. The pilot used JAX 0.8.3 and NetKet 3.22.4. Combined cards use `op-verify 1 (qrec_verify v1.14)` except T2 (v1.13). T1's first seed used v1.13. Recombining all five pairs under v1.14 reproduced every field except the version label on T2's combined card.

```bash
cd qmbl
r=pilot_receipts/target3_triangular64
python3 "$VERIFIER_DIR/op_verify.py" combine \
  --instance-file code/instances/J1J2/triangular_64_P_0.125.json \
  "$r/score_1.json" "$r/score_2.json"
```

## Rebuild and score the triangular winner

T3 needs just two coefficients. The following Bash recipe reconstructs the exact archived parameter file, checks its digest and validates the exported state before the expensive scoring calls. Use a fresh output directory. The [workbook](QMBL_WORKBOOK.md#reproduction-recipes) gives trainer settings and scoring budgets for all five targets.

```bash
# Run from qmbl/ in the verifier environment.
set -euo pipefail
export JAX_ENABLE_X64=1
out=$(mktemp -d)
v="$VERIFIER_DIR/op_verify.py"
inst=code/instances/J1J2/triangular_64_P_0.125.json
params="$out/state_best.msgpack"
python3 - "$params" <<'PY'
import hashlib, sys
from pathlib import Path
import flax.serialization as fs
import numpy as np
data = fs.to_bytes({"params": {"alpha": np.array([-0.15, 0.004], dtype=np.float64)}})
expected = Path("pilot_receipts/target3_triangular64/sha256.txt").read_text().split()[0]
if hashlib.sha256(data).hexdigest() != expected:
    raise SystemExit("checkpoint digest mismatch")
Path(sys.argv[1]).write_bytes(data)
PY
state="flax:$PWD/code/spin_nqs/models_dsl_lanczos_v2.py:build_two_ls"
common=(--instance-file "$inst" --state "$state" --params "$params")
python3 code/colab/make_logpsi_configs.py "${common[@]}" \
  --verifier-dir "$VERIFIER_DIR" --out "$out/configs.npz"
python3 "$v" logpsi-check "${common[@]}" --configs "$out/configs.npz" > "$out/check.json"
python3 -c 'import json,sys; sys.exit(json.load(open(sys.argv[1]))["pass"] is not True)' "$out/check.json"
python3 "$v" score "${common[@]}" --seed 1 --chunk-size 256 --min-samples 65536 --out "$out/one.json"
python3 "$v" score "${common[@]}" --seed 2 --second --chunk-size 256 --min-samples 65536 --out "$out/two.json"
python3 "$v" combine --instance-file "$inst" "$out/one.json" "$out/two.json" --out "$out/combined.json"
cat "$out/combined.json"
```

Recombination checks the archived numbers. Fresh scoring measures the state again and can vary with sampler, hardware and verifier version.
