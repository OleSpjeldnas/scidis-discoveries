#!/usr/bin/env python3
"""Recompute headline benchmark ratios from archived summary and crossover TSVs."""
from __future__ import annotations

import csv
import json
import statistics
from collections import defaultdict
from pathlib import Path


def read_tsv(path: Path) -> list[dict[str, str]]:
    with path.open("r", encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def median_by_config(rows: list[dict[str, str]], key_col: str, val_col: str) -> dict[str, float]:
    buckets: dict[str, list[float]] = defaultdict(list)
    for row in rows:
        buckets[row[key_col]].append(float(row[val_col]))
    return {k: statistics.median(v) for k, v in buckets.items()}


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    art = root / "artifacts"

    heldout = {r["mode"]: r for r in read_tsv(art / "heldout_process.tsv")}
    rebuild = {r["mode"]: r for r in read_tsv(art / "rebuild_process.tsv")}
    cohorts = {r["cohort"]: r for r in read_tsv(art / "rebuild_cohorts.tsv")}
    routes = {r["cohort"]: r for r in read_tsv(art / "rebuild_routes.tsv")}

    p4 = median_by_config(read_tsv(art / "paired4_batch.tsv"), "config", "ns")
    p5 = median_by_config(read_tsv(art / "paired5_batch.tsv"), "config", "ns")
    p6 = median_by_config(read_tsv(art / "paired6_batch.tsv"), "config", "ns")

    heldout_fixed_ratio = float(heldout["tinc"]["median_ns"]) / float(heldout["mix"]["median_ns"])
    rebuild_fixed_ratio = float(rebuild["tinc"]["median_ns"]) / float(rebuild["mix"]["median_ns"])
    rebuild_noseed_ratio = float(rebuild["noseed"]["median_ns"]) / float(rebuild["mix"]["median_ns"])
    rebuild_static_ratio = float(rebuild["fixed"]["median_ns"]) / float(rebuild["mix"]["median_ns"])

    tuned_cfg = "22,384,155,0,130,75"
    hybrid_cfg = "5,256,200,78,0,0"

    compact_tuned_ratio = p4[tuned_cfg] / p4["mix"]
    larger_tuned_ratio = p5[tuned_cfg] / p5["mix"]
    compact_hybrid_ratio = p4[hybrid_cfg] / p4["mix"]
    larger_hybrid_ratio = p5[hybrid_cfg] / p5["mix"]
    orig_rebuild_crossover_ratio = p6["tinc"] / p6["mix"]

    result = {
        "heldout_mix_ms": round(float(heldout["mix"]["median_ns"]) / 1e6, 6),
        "heldout_tinc_ms": round(float(heldout["tinc"]["median_ns"]) / 1e6, 6),
        "heldout_fixed_ratio": round(heldout_fixed_ratio, 6),
        "rebuild_mix_ms": round(float(rebuild["mix"]["median_ns"]) / 1e6, 6),
        "rebuild_tinc_ms": round(float(rebuild["tinc"]["median_ns"]) / 1e6, 6),
        "rebuild_fixed_ratio": round(rebuild_fixed_ratio, 6),
        "rebuild_api_fixed_ratio": round(float(cohorts["all"]["ratio"]), 6),
        "rebuild_api_hindsight_ratio": round(float(cohorts["all"]["oracle_ratio"]), 6),
        "suffix_guide_vs_gap_only_ratio": round(rebuild_noseed_ratio, 6),
        "suffix_guide_time_reduction_pct": round(
            (1.0 - float(rebuild["mix"]["median_ns"]) / float(rebuild["noseed"]["median_ns"])) * 100.0, 2
        ),
        "suffix_guide_vs_static_ratio": round(rebuild_static_ratio, 6),
        "compact_tuned_dispatcher_ratio": round(compact_tuned_ratio, 6),
        "larger_tuned_dispatcher_ratio": round(larger_tuned_ratio, 6),
        "compact_hybrid_ratio": round(compact_hybrid_ratio, 6),
        "larger_hybrid_ratio": round(larger_hybrid_ratio, 6),
        "original_rebuild_crossover_fixed_ratio": round(orig_rebuild_crossover_ratio, 6),
        "route_counts": {
            "trimmed": int(routes["route-0"]["pairs"]),
            "wavefront": int(routes["route-1"]["pairs"]),
            "bitvector_dp": int(routes["route-2"]["pairs"]),
        },
        "missing_original_build_receipts": 8,
    }
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
