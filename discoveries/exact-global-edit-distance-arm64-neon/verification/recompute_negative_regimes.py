#!/usr/bin/env python3
"""Recompute losing regimes and synthetic clustered-edit stress ratios from archived TSVs."""
from __future__ import annotations

import csv
import json
import statistics
from collections import defaultdict
from pathlib import Path


def read_tsv(path: Path) -> list[dict[str, str]]:
    with path.open("r", encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def median_by_key(rows: list[dict[str, str]], key_fn, val_col: str) -> dict[tuple[str, ...], float]:
    buckets: dict[tuple[str, ...], list[float]] = defaultdict(list)
    for row in rows:
        buckets[key_fn(row)].append(float(row[val_col]))
    return {k: statistics.median(v) for k, v in buckets.items()}


def read_noearly(path: Path) -> dict[tuple[str, str], float]:
    buckets: dict[tuple[str, str], list[float]] = defaultdict(list)
    with path.open("r", encoding="utf-8") as f:
        for line in f:
            parts = line.strip().split("\t")
            if len(parts) < 4:
                continue
            name, _rnd, mode, ns = parts[:4]
            buckets[(name, mode)].append(float(ns))
    return {k: statistics.median(v) for k, v in buckets.items()}


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    art = root / "artifacts"

    cohorts = {r["cohort"]: r for r in read_tsv(art / "rebuild_cohorts.tsv")}
    crossover = {r["cohort"]: r for r in read_tsv(art / "rebuild_crossover.tsv")}
    stress = median_by_key(
        read_tsv(art / "stress_batch.tsv"),
        lambda r: (r["name"], r["mode"]),
        "ns",
    )
    noearly = read_noearly(art / "noearly_batch.tsv")

    chimp_10k_ratio = float(cohorts["panTro6-10000"]["ratio"])
    short_div_ratio = float(crossover["<2k >=15%"]["ratio"])

    ends50k_twfab_over_mix = stress[("ends50000", "twfab")] / stress[("ends50000", "mix")]
    ends50k_biwfa_speedup = stress[("ends50000", "mix")] / stress[("ends50000", "twfab")]
    ends10k_twfab_over_mix = stress[("ends10000", "twfab")] / stress[("ends10000", "mix")]
    spread50k_twfab_over_mix = stress[("spread50000", "twfab")] / stress[("spread50000", "mix")]
    spread10k_twfab_over_mix = stress[("spread10000", "twfab")] / stress[("spread10000", "mix")]

    heldout_noearly_pct = (
        (noearly[("heldout", "noearly")] / noearly[("heldout", "mix")]) - 1.0
    ) * 100.0

    result = {
        "chimp_10k_api_ratio": round(chimp_10k_ratio, 6),
        "short_high_div_api_ratio": round(short_div_ratio, 6),
        "spread_10k_twfab_over_mix": round(spread10k_twfab_over_mix, 6),
        "ends_10k_twfab_over_mix": round(ends10k_twfab_over_mix, 6),
        "spread_50k_twfab_over_mix": round(spread50k_twfab_over_mix, 6),
        "ends_50k_twfab_over_mix": round(ends50k_twfab_over_mix, 6),
        "ends_50k_biwfa_speedup": round(ends50k_biwfa_speedup, 6),
        "ends_50k_mix_ms": round(stress[("ends50000", "mix")] / 1e6, 6),
        "ends_50k_twfab_ms": round(stress[("ends50000", "twfab")] / 1e6, 6),
        "heldout_noearly_mix_ms": round(noearly[("heldout", "mix")] / 1e6, 6),
        "heldout_noearly_ms": round(noearly[("heldout", "noearly")] / 1e6, 6),
        "heldout_noearly_regression_pct": round(heldout_noearly_pct, 2),
        "ends_50k_noearly_ms": round(noearly[("ends50000", "noearly")] / 1e6, 6),
    }
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
