#!/usr/bin/env python3
"""Compile and run the exhaustive C++17 minimum-weight-17 census in a temp dir."""
from __future__ import annotations

import json
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main() -> int:
    compiler = shutil.which("c++") or shutil.which("clang++") or shutil.which("g++")
    if not compiler:
        raise RuntimeError("No C++17 compiler (c++/clang++/g++) found in PATH.")

    with tempfile.TemporaryDirectory(prefix="flowshop-census-") as tmp:
        bin_path = Path(tmp) / "search_census"
        subprocess.run(
            [
                compiler,
                "-std=c++17",
                "-O3",
                "-Wall",
                "-Wextra",
                "-pedantic",
                "-Werror",
                str(HERE / "search_census.cpp"),
                "-o",
                str(bin_path),
            ],
            check=True,
        )
        proc = subprocess.run([str(bin_path), "sums"], check=True, capture_output=True, text=True)

    expected = (HERE / "expected_sums.txt").read_text(encoding="utf-8")
    matches = proc.stdout == expected
    below_total = below_sep = at17_total = at17_sep = 0
    for line in proc.stdout.splitlines()[1:]:
        n_s, w_s, cnt_s, sep_s = line.split()
        n_v, w_v, cnt_v, sep_v = int(n_s), int(w_s), int(cnt_s), int(sep_s)
        if 3 <= n_v <= 8 and w_v < 17:
            below_total += cnt_v
            below_sep += sep_v
        elif 3 <= n_v <= 8 and w_v == 17:
            at17_total += cnt_v
            at17_sep += sep_v

    out = {
        "census_matches_expected": matches,
        "multisets_below_17": below_total,
        "separations_below_17": below_sep,
        "multisets_at_17": at17_total,
        "separations_at_17": at17_sep,
    }
    print(json.dumps(out, sort_keys=True))
    return 0 if (matches and below_sep == 0 and at17_sep == 12) else 1


if __name__ == "__main__":
    raise SystemExit(main())
