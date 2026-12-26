#!/usr/bin/env python3
"""Compile the verifier, run the whole cover and write a certificate.

    python3 verification/replay.py [--jobs N] [--expected-sha256-hex HEX] --out FILE

The cover is split into 32 strides of the 15,984 sub-roots. Every stride must
exit with code 0, end with ALL LEAVES CERTIFIED and report the sub-root count
that its offset implies (500 for offsets 0-15, 499 for 16-31). The certificate
holds counts and source digests only, so its bytes do not depend on timing or on
the number of jobs. The SHA-256 of those bytes is printed. If an expected digest is
given and differs, the exit code is nonzero and COVER CERTIFIED is not printed.
"""
import argparse, hashlib, json, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCES = ("cell.h", "dd.h", "fe.h", "geo.h", "iv.h", "jet.h", "main.cpp", "square.h")
KINDS = ("dom", "thin", "square", "collapse", "slice", "fe6", "fe8", "fe10", "fe12")
PARTS = 32
ROOTS = 15984


def parse(text):
    ok = "ALL LEAVES CERTIFIED" in text and "square cell certified" in text
    sub = re.search(r"subroots (\d+) of (\d+)", text)
    counts = {k: int(re.search(rf"\b{k}\s+(\d+)", text).group(1)) for k in KINDS}
    nodes = int(re.search(r"nodes (\d+)", text).group(1))
    return ok and int(sub.group(2)) == ROOTS, int(sub.group(1)), counts, nodes


def summarise(procs):
    """Combine strides. dom and thin leaves of the pre-pass are in every stride."""
    texts = [p.stdout for p in procs]
    rows = [parse(t) for t in texts]
    good = [p.returncode == 0 and r[0] and r[1] == len(range(i, ROOTS, PARTS))
            for i, (p, r) in enumerate(zip(procs, rows))]
    return {
        "all_strides_certified": len(good) == PARTS and all(good),
        "strides": len(rows),
        "subroots_done": sum(r[1] for r in rows),
        "subroots_total": ROOTS,
        "leaves_by_kind_summed_over_strides": {k: sum(r[2][k] for r in rows) for k in KINDS},
        "nodes_summed_over_strides": sum(r[3] for r in rows),
        "stride_output_sha256": [hashlib.sha256(t.encode()).hexdigest() for t in texts],
        "source_sha256": {s: hashlib.sha256((HERE / s).read_bytes()).hexdigest() for s in SOURCES},
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--expected-sha256-hex")
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "verify")
        subprocess.run(["c++", "-std=c++17", "-O3", "-ffp-contract=off", str(HERE / "main.cpp"), "-o", exe], check=True)
        run = lambda i: subprocess.run([exe, "1", str(PARTS), str(i)], capture_output=True, text=True)
        with ThreadPoolExecutor(a.jobs) as ex:
            res = summarise(list(ex.map(run, range(PARTS))))
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(res, indent=1, sort_keys=True) + "\n")
    digest = hashlib.sha256(out.read_bytes()).hexdigest()
    print("CERTIFICATE_SHA256", digest)
    if a.expected_sha256_hex is not None:
        if digest != a.expected_sha256_hex:
            print("DIGEST MISMATCH, expected", a.expected_sha256_hex)
            return 1
        print("CERTIFICATE_SHA256 matches the expected digest")
    good = res["all_strides_certified"] and res["subroots_done"] == ROOTS
    print("COVER CERTIFIED" if good else "COVER INCOMPLETE")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
