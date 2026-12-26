"""Replay the numerical checks in paper.md."""
import subprocess,sys,tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import flint
V=Path(__file__).resolve().parent
PY=['verify_bolza_spectrum.py','verify_dual.py','verify_local.py','verify_period.py','verify_tail.py']
BOX="-0.333333333333 -0.333333333333 0.333333333333 0.942809041582 0.942809041582 0.471404520791 "+"1e-5 "*6
def run(argv,inp=None):
    p=subprocess.run(argv,input=inp,capture_output=True,text=True)
    if p.stderr: print(p.stderr,file=sys.stderr)
    return p.returncode,p.stdout.splitlines()
# Evaluated, excluded, inside the ball, accepted by the invariant test.
COUNTS = [
    (548433, 77566, 3937, 235513),
    (233530, 27648, 0, 104989),
    (153981, 16601, 0, 70738),
    (198834, 24430, 0, 89250),
]

def main(part):
    if tuple(map(sum, zip(*COUNTS))) != (1134778, 146245, 3937, 500490):
        raise ValueError("Incorrect aggregate cover counts")
    if part in ("all", "scripts"):
        jobs = [[sys.executable, "-I", "-B", str(V/n)] for n in PY]
        with ThreadPoolExecutor(4) as pool:
            for name, (code, lines) in zip(PY, pool.map(run, jobs)):
                print(name, *lines, sep="\n")
                if code or not lines or lines[-1] != "PROVED":
                    return False
        if part == "scripts":
            return True
    with tempfile.TemporaryDirectory() as d:
        exe = d + "/cover"
        subprocess.run(["clang++", "-O2", "-std=c++17", "-ffp-contract=off",
                        "-pthread", str(V/"cover.cpp"), "-o", exe], check=True)
        for i in range(4) if part == "all" else [int(part)]:
            code, lines = run([exe, "0.519866", ".022", "10", "270", "10", str(i)])
            print(*lines, sep="\n")
            expected = "counts " + " ".join(map(str, COUNTS[i]))
            if code or lines != ["terms 282", expected, "PROVED"]:
                return False
        margins = []
        for threshold in ("0.51962", "0.519866"):
            code, lines = run([exe, threshold, "0", "10", "1", "1", "x"], BOX)
            if code or len(lines) != 1:
                return False
            margins.append(float(lines[0]))
        print("control margins", *margins)
        return margins[0] > 0 > margins[1]

if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "all"
    if part not in ("all", "scripts", "0", "1", "2", "3"):
        sys.exit("Invalid replay part")
    if not main(part):
        sys.exit("FAILED")
    print(part, "PROVED")
