#!/usr/bin/env python3
"""Self-contained verification of PESPlib v2 summary tables, comparators, and manifest."""
from __future__ import annotations

import csv
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SUMMARY = ROOT / "results" / "summary_22.tsv"
COMP = ROOT / "verification" / "comparators.tsv"
MANIFEST = ROOT / "results" / "certificates_manifest.tsv"
RAW_SHA = ROOT / "verification" / "raw.sha256"

# Immutable subdirectory names retained inside the pinned certificates.tar.gz archive.
# These are archive path keys only, not freshness or held-out claims.
ARCHIVE_DIRS = frozenset({"dev_2", "fresh_12", "v1_attempted_8"})


def load_tsv(path: Path) -> list[dict[str, str]]:
    with path.open("r", encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def main() -> int:
    rows = load_tsv(SUMMARY)
    comps = {r["instance"]: r for r in load_tsv(COMP)}
    manifest = load_tsv(MANIFEST)
    raw_shas = {}
    for line in RAW_SHA.read_text(encoding="utf-8").splitlines():
        if line.strip():
            h, name = line.split()
            raw_shas[name.removesuffix(".txt")] = h

    assert len(rows) == 22, f"expected 22 rows, got {len(rows)}"
    assert len(comps) == 22, f"expected 22 comparators, got {len(comps)}"
    assert len(raw_shas) == 22, f"expected 22 raw hashes, got {len(raw_shas)}"
    assert len(manifest) == 88, f"expected 88 manifest entries, got {len(manifest)}"

    seen_instances: set[str] = set()
    gains_fc: list[float] = []
    gains_pl: list[float] = []
    ub_excesses: list[float] = []
    own_gaps: list[float] = []
    gaps_at_b: list[float] = []
    ub_worse = 0
    own_le_10 = 0
    beat_fc = 0
    beat_pl = 0

    for r in rows:
        archive_dir, inst = r["split"], r["instance"]
        assert archive_dir in ARCHIVE_DIRS, f"unknown archive subdir {archive_dir!r} for {inst}"
        assert inst not in seen_instances, f"duplicate instance {inst}"
        seen_instances.add(inst)
        c = comps[inst]
        assert c["raw_sha256"] == raw_shas[inst], f"raw sha mismatch for {inst}"
        lb = int(r["v2_lb"])
        fclb = int(r["flipcut_lb"])
        assert fclb == int(c["flipcut_lb"]), f"flipcut lb mismatch for {inst}"
        pllb = int(r["prior_lit_lb"])
        assert pllb == int(c["prior_lit_lb"]), f"prior lit lb mismatch for {inst}"
        assert r["prior_lit_source"] == c["prior_lit_source"], f"prior lit source mismatch for {inst}"
        ub = int(r["v2_ub"])
        blist = int(r["listed_ub"])
        assert blist == int(c["listed_ub"]), f"listed ub mismatch for {inst}"
        assert lb <= ub, f"unsound LB > UB on {inst}"

        gain_fc = 100.0 * (lb - fclb) / fclb
        gain_pl = 100.0 * (lb - pllb) / pllb
        own = 100.0 * (ub - lb) / ub
        atb = 100.0 * (blist - lb) / blist
        ub_ex = 100.0 * (ub - blist) / blist
        assert abs(gain_fc - float(r["lb_gain_vs_flipcut_pct"])) <= 0.011, f"gain mismatch on {inst}"
        assert abs(own - float(r["own_gap_pct"])) <= 0.011, f"own gap mismatch on {inst}"
        assert abs(atb - float(r["gap_at_listed_b_pct"])) <= 0.011, f"gap@B mismatch on {inst}"
        assert abs(ub_ex - float(r["v2_ub_excess_vs_listed_pct"])) <= 0.011, f"ub excess mismatch on {inst}"

        if lb > fclb:
            beat_fc += 1
        if lb > pllb:
            beat_pl += 1
        if ub > blist:
            ub_worse += 1
        if own <= 10.0:
            own_le_10 += 1
        gains_fc.append(gain_fc)
        gains_pl.append(gain_pl)
        ub_excesses.append(ub_ex)
        own_gaps.append(own)
        gaps_at_b.append(atb)

    assert seen_instances == set(comps), "instance set mismatch vs comparators.tsv"

    man_keys = {(m["split"], m["instance"], m["file"]) for m in manifest}
    for r in rows:
        for fn in ("cert.bin", "cert.json", "sol.txt", "summary.txt"):
            assert (r["split"], r["instance"], fn) in man_keys

    summary = {
        "total_instances": len(rows),
        "all_22_beat_flipcut": beat_fc,
        "all_22_min_lb_gain_pct": round(min(gains_fc), 2),
        "all_22_max_lb_gain_pct": round(max(gains_fc), 2),
        "all_22_beat_prior_lit": beat_pl,
        "all_22_min_lb_gain_vs_prior_lit_pct": round(min(gains_pl), 2),
        "all_22_max_lb_gain_vs_prior_lit_pct": round(max(gains_pl), 2),
        "ub_worse_than_listed_b": ub_worse,
        "min_ub_excess_pct": round(min(ub_excesses), 2),
        "max_ub_excess_pct": round(max(ub_excesses), 2),
        "own_gap_le_10_pct": own_le_10,
        "min_own_gap_pct": round(min(own_gaps), 2),
        "max_own_gap_pct": round(max(own_gaps), 2),
        "min_gap_at_listed_b_pct": round(min(gaps_at_b), 2),
        "max_gap_at_listed_b_pct": round(max(gaps_at_b), 2),
        "manifest_entries": len(manifest),
        "manifest_total_bytes": sum(int(m["size_bytes"]) for m in manifest),
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
