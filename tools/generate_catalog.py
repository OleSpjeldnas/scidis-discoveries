#!/usr/bin/env python3
"""Deterministic generator for catalog.json and CONTENTS.md."""

from __future__ import annotations

import argparse
import datetime
import json
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

try:
    from verify import validate_discovery_schema
except ImportError:  # pragma: no cover
    from tools.verify import validate_discovery_schema  # type: ignore[no-redef]


EVIDENCE_METHOD_ORDER = (
    "lean-formalized",
    "analytical-proof",
    "exact-computation",
    "empirical-evaluation",
    "conjecture",
)


def _format_date(value: Any) -> str:
    if isinstance(value, datetime.datetime):
        return value.date().isoformat()
    if isinstance(value, datetime.date):
        return value.isoformat()
    return str(value).strip()


def _escape_md_cell(value: Any) -> str:
    """Escape pipe characters and collapse newlines for Markdown table cells."""
    collapsed = " ".join(str(value).splitlines()).strip()
    return collapsed.replace("|", "\\|")


def load_discoveries(repo_root: Path) -> list[dict[str, Any]]:
    """Validate and scan discoveries/*/discovery.yaml, returning entries sorted by id."""
    disc_dir = repo_root / "discoveries"
    if not disc_dir.is_dir():
        return []

    entries: list[dict[str, Any]] = []
    for subdir in sorted(disc_dir.iterdir(), key=lambda p: p.name):
        if not subdir.is_dir() or subdir.name.startswith("."):
            continue
        yaml_path = subdir / "discovery.yaml"
        if not yaml_path.is_file():
            raise FileNotFoundError(
                f"Discovery directory {subdir} is missing discovery.yaml"
            )

        raw, errors = validate_discovery_schema(subdir, subdir.name)
        if errors or raw is None:
            joined = "\n".join(f"  - {err}" for err in errors)
            raise ValueError(
                f"Schema validation failed for discoveries/{subdir.name}:\n{joined}"
            )

        disc_id = str(raw["id"])
        claims_out: list[dict[str, Any]] = []
        methods_seen: set[str] = set()
        for claim in raw.get("claims", []):
            ev_methods = [str(ev["method"]) for ev in claim.get("evidence", [])]
            methods_seen.update(ev_methods)
            claims_out.append(
                {
                    "id": str(claim["id"]),
                    "kind": str(claim["kind"]),
                    "statement": str(claim["statement"]),
                    "paper_anchor": str(claim["paper_anchor"]),
                    "methods": ev_methods,
                }
            )

        entries.append(
            {
                "id": disc_id,
                "title": str(raw["title"]),
                "version": str(raw["version"]),
                "published": _format_date(raw["published"]),
                "status": str(raw["status"]),
                "category": str(raw["category"]),
                "fields": [str(f) for f in raw.get("fields", [])],
                "review_status": str(raw["review_status"]),
                "summary": str(raw.get("summary", "")).strip(),
                "path": f"discoveries/{subdir.name}",
                "claim_count": len(claims_out),
                "evidence_methods": sorted(methods_seen),
                "claims": claims_out,
            }
        )

    entries.sort(key=lambda item: item["id"])
    return entries


def build_catalog_json(entries: list[dict[str, Any]]) -> str:
    """Serialize deterministic catalog JSON."""
    payload = {
        "schema_version": "1.0",
        "count": len(entries),
        "discoveries": entries,
    }
    return json.dumps(payload, indent=2, sort_keys=True) + "\n"


def build_contents_md(entries: list[dict[str, Any]]) -> str:
    """Render human-readable CONTENTS.md index."""
    total_claims = sum(item["claim_count"] for item in entries)
    lines: list[str] = [
        "# Contents",
        "",
        "Catalog of published Exoweight discoveries. Generated deterministically by `python3 tools/generate_catalog.py`.",
        "",
        "## Summary",
        "",
        f"- **Discoveries:** {len(entries)}",
        f"- **Total claims:** {total_claims}",
    ]

    if entries:
        by_cat: dict[str, int] = defaultdict(int)
        by_status: dict[str, int] = defaultdict(int)
        for item in entries:
            by_cat[item["category"]] += 1
            by_status[item["status"]] += 1
        cat_summary = ", ".join(f"`{k}`: {v}" for k, v in sorted(by_cat.items()))
        status_summary = ", ".join(f"`{k}`: {v}" for k, v in sorted(by_status.items()))
        lines.append(f"- **By category:** {cat_summary}")
        lines.append(f"- **By status:** {status_summary}")
    else:
        lines.extend(
            [
                "",
                "*No discoveries have been published yet. Add entries under `discoveries/<slug>/` and run `python3 tools/generate_catalog.py`.*",
            ]
        )

    lines.extend(["", "## By Field", ""])
    if not entries:
        lines.append("*No entries yet.*")
    else:
        by_field: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for item in entries:
            for field in item["fields"]:
                by_field[field].append(item)
        lines.append("| Field | Discovery | Category | Published | Status | Claims |")
        lines.append("| :--- | :--- | :--- | :--- | :--- | ---: |")
        for field in sorted(by_field):
            for item in sorted(by_field[field], key=lambda x: x["id"]):
                title_cell = _escape_md_cell(item["title"])
                link = f"[{title_cell}]({item['path']}/README.md)"
                lines.append(
                    f"| `{_escape_md_cell(field)}` | {link} | `{_escape_md_cell(item['category'])}` | "
                    f"{_escape_md_cell(item['published'])} | `{_escape_md_cell(item['status'])}` | {item['claim_count']} |"
                )

    lines.extend(["", "## By Evidence Method", ""])
    if not entries:
        lines.append("*No entries yet.*")
    else:
        by_method: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for item in entries:
            for method in item["evidence_methods"]:
                by_method[method].append(item)
        ordered_methods = [m for m in EVIDENCE_METHOD_ORDER if m in by_method]
        extra_methods = sorted(m for m in by_method if m not in EVIDENCE_METHOD_ORDER)
        lines.append("| Evidence Method | Discovery | Claims Using Method | Published |")
        lines.append("| :--- | :--- | :--- | :--- |")
        for method in ordered_methods + extra_methods:
            for item in sorted(by_method[method], key=lambda x: x["id"]):
                matching_claims = ", ".join(
                    f"`{_escape_md_cell(c['id'])}`" for c in item["claims"] if method in c["methods"]
                )
                title_cell = _escape_md_cell(item["title"])
                link = f"[{title_cell}]({item['path']}/README.md)"
                lines.append(
                    f"| `{_escape_md_cell(method)}` | {link} | {matching_claims} | {_escape_md_cell(item['published'])} |"
                )

    lines.extend(["", "## By Publication Date", ""])
    if not entries:
        lines.append("*No entries yet.*")
    else:
        lines.append("| Published | Discovery | Fields | Evidence Methods | Version |")
        lines.append("| :--- | :--- | :--- | :--- | :--- |")
        for item in sorted(
            entries, key=lambda x: (x["published"], x["id"]), reverse=True
        ):
            title_cell = _escape_md_cell(item["title"])
            link = f"[{title_cell}]({item['path']}/README.md)"
            fields_str = ", ".join(f"`{_escape_md_cell(f)}`" for f in item["fields"])
            methods_str = ", ".join(f"`{_escape_md_cell(m)}`" for m in item["evidence_methods"])
            lines.append(
                f"| {_escape_md_cell(item['published'])} | {link} | {fields_str} | {methods_str} | `{_escape_md_cell(item['version'])}` |"
            )

    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate catalog.json and CONTENTS.md from discoveries/*/discovery.yaml."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify that catalog.json and CONTENTS.md match discoveries/ without modifying files.",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory (defaults to parent of tools/).",
    )
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    try:
        entries = load_discoveries(repo_root)
    except (FileNotFoundError, ValueError) as exc:
        print(f"Error: {exc}", file=sys.stderr)
        return 1

    expected_catalog = build_catalog_json(entries)
    expected_contents = build_contents_md(entries)

    catalog_path = repo_root / "catalog.json"
    contents_path = repo_root / "CONTENTS.md"

    if args.check:
        stale: list[str] = []
        if not catalog_path.is_file() or catalog_path.read_text(encoding="utf-8") != expected_catalog:
            stale.append("catalog.json")
        if not contents_path.is_file() or contents_path.read_text(encoding="utf-8") != expected_contents:
            stale.append("CONTENTS.md")
        if stale:
            print(
                f"Stale or missing generated file(s): {', '.join(stale)}. "
                "Run `python3 tools/generate_catalog.py` to update.",
                file=sys.stderr,
            )
            return 1
        print("Catalog files (catalog.json, CONTENTS.md) are up to date.")
        return 0

    catalog_path.write_text(expected_catalog, encoding="utf-8")
    contents_path.write_text(expected_contents, encoding="utf-8")
    print(f"Generated catalog.json and CONTENTS.md ({len(entries)} discoveries).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
