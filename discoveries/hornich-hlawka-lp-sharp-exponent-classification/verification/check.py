"""Compile and run the full census by default, or just the witness control."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--control", action="store_true")
args = parser.parse_args()
source = Path(__file__).resolve().with_name("verify_hh_bulk.c")
with tempfile.TemporaryDirectory(dir=source.parent) as tmp:
    exe = Path(tmp).resolve() / "verify"
    subprocess.run(["cc", "-O2", "-ffp-contract=off", "-pthread", "-o",
                    exe, source, "-lm"], check=True)
    run = subprocess.run([exe, "--perturb"], stdout=subprocess.PIPE)
    control = json.loads(run.stdout)
    lo, hi = control["extremal_deficit_iv"]
    if not (run.returncode == 1 and control["negative_control"] is True
            and control["rejected_as_expected"] is True
            and control["verified"] is False and lo <= hi < 0):
        raise SystemExit("Unexpected control result")
    if args.control:
        print("Negative control passed")
    else:
        data = json.loads(subprocess.check_output([exe, "--deterministic"]))
        print(json.dumps(data, indent=2))
        for key in ("verified", "self_test_passed", "stratumA_constants_passed",
                    "stratumC_hessian_passed"):
            if data[key] is not True:
                raise SystemExit(key)
        for key, value in dict(tasks=6840, total_boxes=38891628,
                               uncertified_boxes=0, max_depth=35).items():
            if data[key] != value:
                raise SystemExit("Census mismatch in " + key)
        leaves = sum(data["pruned_" + k] for k in ("val", "cf", "stratumB", "stratumC"))
        if data["total_boxes"] != 2 * leaves + data["pruned_mono"] - data["tasks"]:
            raise SystemExit("Tree accounting mismatch")
