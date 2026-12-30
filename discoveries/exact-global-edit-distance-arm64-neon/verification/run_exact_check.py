#!/usr/bin/env python3
"""Compile and run deterministic exactness checks against the unbanded oracle."""
from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    compiler = shutil.which("clang++") or shutil.which("g++")
    if compiler is None:
        print("Error: C++ compiler (clang++ or g++) not found.", file=sys.stderr)
        return 2

    check_exact_src = root / "verification" / "check_exact.cpp"
    check_edges_src = root / "verification" / "check_edges.cpp"
    include_root = str(root)
    include_src = str(root / "src")

    flags = ["-std=c++20", "-O3", "-mcpu=native"]

    with tempfile.TemporaryDirectory(prefix="exact-align-check-") as tmp:
        tmp_path = Path(tmp)
        exact_bin = tmp_path / "check_exact"
        edges_bin = tmp_path / "check_edges"

        for src, inc, out in (
            (check_exact_src, include_src, exact_bin),
            (check_edges_src, include_root, edges_bin),
        ):
            res = subprocess.run(
                [compiler, *flags, f"-I{inc}", str(src), "-o", str(out)],
                capture_output=True,
                text=True,
                check=False,
            )
            if res.returncode != 0:
                sys.stderr.write(res.stdout)
                sys.stderr.write(res.stderr)
                return res.returncode

        r1 = subprocess.run([str(exact_bin)], capture_output=True, text=True, check=False)
        if r1.returncode != 0:
            sys.stderr.write(r1.stdout)
            sys.stderr.write(r1.stderr)
            return r1.returncode

        r2 = subprocess.run([str(edges_bin)], capture_output=True, text=True, check=False)
        if r2.returncode != 0:
            sys.stderr.write(r2.stdout)
            sys.stderr.write(r2.stderr)
            return r2.returncode

        sys.stdout.write(r1.stdout.strip() + "\n")
        sys.stdout.write(r2.stdout.strip() + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
