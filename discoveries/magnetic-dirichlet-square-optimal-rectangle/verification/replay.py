#!/usr/bin/env python3
"""Runs both certified computations of the proof from nothing.

    python3 verification/replay.py [--jobs N] --out DIR

moderate/run_moderate.py proves the inequalities of moderate_field.md, large/run_large.py those of large_field.md. Each driver ends with
status 0 only if every certificate and its coverage check succeeded. Writes to DIR
    moderate_field.json, large_field.json   the certified boxes
    replay.json                             digests of all programs and of the two outputs, and the package versions
Status 0 only if both drivers succeeded and wrote their output. No file of the three is left in DIR otherwise.
The drivers run from a fresh copy of the programs, without any PYTHON* variable, so that the programs listed are the ones executed."""
import argparse, hashlib, json, os, platform, shutil, subprocess, sys, tempfile
from importlib.metadata import version
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODERATE = ("tables.py", "gap.py", "scalar.py", "certificate.py", "run_moderate.py")
LARGE = ("geom.py", "err.py", "grids.py", "box_direct.py", "box_near.py", "tail_averages.py", "tail_near.py", "tail_direct.py", "run_large.py")
FILES = ["replay.py"] + ["moderate/" + f for f in MODERATE] + ["large/" + f for f in LARGE]
OUTPUTS = ("moderate_field.json", "large_field.json")


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    for f in OUTPUTS + ("replay.json",):
        (out / f).unlink(missing_ok=True)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    with tempfile.TemporaryDirectory() as tmp:
        src, made = Path(tmp) / "src", []
        for f in FILES:
            (src / f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(HERE / f, src / f)
        programs = {f: digest(src / f) for f in FILES}
        for driver, result in (("moderate/run_moderate.py", OUTPUTS[0]), ("large/run_large.py", OUTPUTS[1])):
            work = Path(tmp) / Path(driver).stem
            p = subprocess.run([sys.executable, str(src / driver), "--jobs", str(a.jobs), "--out", str(work)], env=env)
            if p.returncode != 0 or not (work / result).is_file():
                print(f"NOT PROVED: {driver} ended with status {p.returncode}")
                return 1
            made.append(work / result)
        if any(digest(d / f) != programs[f] for d in (src, HERE) for f in FILES):
            print("NOT PROVED: a program changed during the run")
            return 1
        record = {
            "programs": programs,
            "outputs": {f.name: digest(f) for f in made},
            "versions": {"python": platform.python_version(), "machine": platform.machine(),
                         **{m: version(m) for m in ("numpy", "scipy", "python-flint")}},
        }
        (Path(tmp) / "replay.json").write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
        try:
            for f in [*made, Path(tmp) / "replay.json"]:
                shutil.copyfile(f, out / f.name)
        except OSError as x:
            for f in OUTPUTS + ("replay.json",):
                if (out / f).is_file():
                    (out / f).unlink()
            print(f"NOT PROVED: the output could not be written ({x})")
            return 1
    print("BOTH COMPUTATIONS CERTIFIED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
