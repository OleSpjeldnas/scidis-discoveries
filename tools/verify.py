#!/usr/bin/env python3
"""Uniform verification CLI for scidis public discoveries."""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import math
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

try:
    import tomllib
except ImportError:  # pragma: no cover
    tomllib = None  # type: ignore[assignment]

try:
    import yaml
except ImportError:
    print(
        "Error: PyYAML is required to run tools/verify.py. "
        "Install it with `pip install pyyaml` or run via `uv run --with pyyaml`.",
        file=sys.stderr,
    )
    sys.exit(2)


MIN_PUBLISHED_DATE = datetime.date(2026, 12, 17)
REQUIRED_FILES = (
    "README.md",
    "paper.md",
    "discovery.yaml",
    "verification/README.md",
)
SKIP_HYGIENE_DIRS = frozenset({".lake", "__pycache__", ".git"})
VALID_STATUSES = ("active", "corrected", "superseded", "retracted")
VALID_CATEGORIES = ("research-result", "technical-note")
VALID_REVIEW_STATUSES = (
    "unreviewed",
    "internally-reviewed",
    "externally-reproduced",
    "peer-reviewed",
)
VALID_CLAIM_KINDS = (
    "theorem",
    "algorithm",
    "construction",
    "measurement",
    "negative",
)
VALID_EVIDENCE_METHODS = (
    "lean-formalized",
    "analytical-proof",
    "exact-computation",
    "empirical-evaluation",
    "conjecture",
)
EXECUTABLE_METHODS = frozenset(
    {"lean-formalized", "exact-computation", "empirical-evaluation"}
)
VALID_WORKSPACES = ("root", "local")
VALID_EMPIRICAL_MODES = ("rerun", "archived-recompute")

ALLOWED_AXIOM_POOL = frozenset({"propext", "Classical.choice", "Quot.sound"})
DEFAULT_ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
FORBIDDEN_AXIOMS = frozenset({"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"})
NATIVE_DECIDE_AXIOM_RE = re.compile(r"(?:^|[._])nativeDecide")

OUTCOME_PRIORITY = {
    "FAIL": 4,
    "NOT RUN": 3,
    "MANUAL REVIEW": 2,
    "CONJECTURE": 1,
    "PASS": 0,
}

LOCAL_PATH_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("macOS user path (/Users/)", re.compile(r"(?<![A-Za-z0-9_.-])/Users/")),
    ("Linux home path (/home/)", re.compile(r"(?<![A-Za-z0-9_.-])/home/")),
    ("Windows user path (Users\\)", re.compile(r"[A-Za-z]:\\+Users\\+")),
)

LEAN_IDENT_RE = re.compile(
    r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$"
)
SHA256_RE = re.compile(r"^[0-9a-fA-F]{64}$")
EXACT_EXPECTED_KEYS = frozenset(
    {"stdout_exact", "stdout_lines", "stdout_regex", "json_assertions"}
)
EMPIRICAL_EXPECTED_KEYS = frozenset(
    {"json_assertions", "stdout_exact", "stdout_regex"}
)


def _is_non_empty_str(value: Any) -> bool:
    return isinstance(value, str) and bool(value.strip())


def _is_real_number(value: Any) -> bool:
    return (
        isinstance(value, (int, float))
        and not isinstance(value, bool)
        and math.isfinite(value)
    )


def _parse_published_date(value: Any) -> datetime.date | None:
    if isinstance(value, datetime.datetime):
        return None
    if isinstance(value, datetime.date):
        return value
    if isinstance(value, str):
        try:
            return datetime.date.fromisoformat(value.strip())
        except ValueError:
            return None
    return None


def _gfm_heading_slug(heading_text: str) -> str:
    text = re.sub(r"<[^>]+>", "", heading_text)
    text = re.sub(r"!\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"\[([^\]]+)\]\([^)]*\)", r"\1", text)
    text = text.replace("`", "")
    text = text.strip().lower()
    text = re.sub(r"[^\w\s-]", "", text)
    text = text.replace(" ", "-")
    return text


def _strip_comments_and_fences(paper_text: str) -> str:
    """Strip fenced code blocks and HTML comments from Markdown text."""
    out_lines: list[str] = []
    in_fence = False
    fence_char = ""
    fence_len = 0
    in_comment = False

    for line in paper_text.splitlines():
        if in_fence:
            stripped = line.lstrip()
            close_match = re.match(
                rf"^{re.escape(fence_char)}{{{fence_len},}}\s*$", stripped
            )
            if close_match:
                in_fence = False
                fence_char = ""
                fence_len = 0
            continue

        if not in_comment:
            fence_match = re.match(r"^\s{0,3}(`{3,}|~{3,})(.*)$", line)
            if fence_match:
                marker = fence_match.group(1)
                info = fence_match.group(2)
                if marker[0] != "`" or "`" not in info:
                    in_fence = True
                    fence_char = marker[0]
                    fence_len = len(marker)
                    continue

        # Strip HTML comments while handling multi-line comment spans.
        pos = 0
        cleaned_parts: list[str] = []
        while pos < len(line):
            if in_comment:
                end_idx = line.find("-->", pos)
                if end_idx == -1:
                    pos = len(line)
                else:
                    in_comment = False
                    pos = end_idx + 3
            else:
                start_idx = line.find("<!--", pos)
                if start_idx == -1:
                    cleaned_parts.append(line[pos:])
                    pos = len(line)
                else:
                    cleaned_parts.append(line[pos:start_idx])
                    in_comment = True
                    pos = start_idx + 4

        out_lines.append("".join(cleaned_parts))

    return "\n".join(out_lines)


def _extract_section3_body(cleaned_markdown: str) -> tuple[str, bool]:
    """Return the body of Section 3 (`## 3.` up to the next `## ` or `# ` heading)."""
    lines = cleaned_markdown.splitlines()
    sec3_start_re = re.compile(r"^\s{0,3}##(?!#)\s+3(?:\.|(?:\s|$))")
    next_major_heading_re = re.compile(r"^\s{0,3}#{1,2}(?!#)\s+")

    in_sec3 = False
    sec3_lines: list[str] = []
    for line in lines:
        if not in_sec3:
            if sec3_start_re.match(line):
                in_sec3 = True
            continue
        if next_major_heading_re.match(line):
            break
        sec3_lines.append(line)

    return "\n".join(sec3_lines), in_sec3


def extract_section3_anchors(paper_text: str) -> tuple[set[str], list[str], bool]:
    """Extract claim anchors strictly from Section 3 after stripping comments and fences."""
    cleaned = _strip_comments_and_fences(paper_text)
    sec3_text, found_sec3 = _extract_section3_body(cleaned)
    if not found_sec3:
        return set(), [], False

    occurrences: list[str] = []
    for match in re.finditer(
        r"""<(?:a|span|div|h[1-6])\b[^>]*\b(?:id|name)\s*=\s*["']([^"']+)["']""",
        sec3_text,
        re.IGNORECASE,
    ):
        anchor_id = match.group(1).strip().lstrip("#")
        if anchor_id:
            occurrences.append(anchor_id)

    for line in sec3_text.splitlines():
        heading_match = re.match(r"^\s{0,3}#{1,6}\s+(.+?)\s*#*\s*$", line)
        if heading_match:
            slug = _gfm_heading_slug(heading_match.group(1))
            if slug:
                occurrences.append(slug)

    counts = Counter(occurrences)
    duplicate_errors = [
        f"Duplicate anchor definition {anchor!r} in Section 3 of paper.md."
        for anchor, count in sorted(counts.items())
        if count > 1
    ]
    return set(counts.keys()), duplicate_errors, True


def extract_section3_explicit_anchors(paper_text: str) -> set[str]:
    """Extract only explicit HTML id/name anchors in Section 3 (excluding comments and fences)."""
    cleaned = _strip_comments_and_fences(paper_text)
    sec3_text, found_sec3 = _extract_section3_body(cleaned)
    if not found_sec3:
        return set()
    anchors: set[str] = set()
    for match in re.finditer(
        r"""<(?:a|span|div|h[1-6])\b[^>]*\b(?:id|name)\s*=\s*["']([^"']+)["']""",
        sec3_text,
        re.IGNORECASE,
    ):
        anchor_id = match.group(1).strip().lstrip("#")
        if anchor_id:
            anchors.add(anchor_id)
    return anchors


def extract_paper_anchors(paper_text: str) -> set[str]:
    """Collect Section 3 explicit HTML anchors and heading slugs."""
    anchors, _, _ = extract_section3_anchors(paper_text)
    return anchors


def scan_public_hygiene(discovery_dir: Path) -> list[str]:
    """Scan all text/source files in discovery_dir for local filesystem paths."""
    errors: list[str] = []
    for file_path in sorted(discovery_dir.rglob("*")):
        if not file_path.is_file() or file_path.is_symlink():
            continue
        rel_parts = file_path.relative_to(discovery_dir).parts
        if any(part in SKIP_HYGIENE_DIRS for part in rel_parts):
            continue
        try:
            raw_bytes = file_path.read_bytes()
        except OSError:
            continue
        if b"\x00" in raw_bytes:
            continue

        rel_str = file_path.relative_to(discovery_dir).as_posix()
        text = raw_bytes.decode("utf-8", errors="replace")
        for line_no, line in enumerate(text.splitlines(), start=1):
            for label, pattern in LOCAL_PATH_PATTERNS:
                if pattern.search(line):
                    errors.append(
                        f"Public hygiene violation in {rel_str}:{line_no}: "
                        f"local filesystem path ({label})"
                    )
    return errors


def _validate_allowed_axioms_value(
    allowed_axioms: Any, prefix: str = "allowed_axioms"
) -> tuple[list[str] | None, str | None]:
    if allowed_axioms is None:
        return list(DEFAULT_ALLOWED_AXIOMS), None
    if not isinstance(allowed_axioms, list) or not all(
        _is_non_empty_str(a) for a in allowed_axioms
    ):
        return None, f"{prefix} must be a list of non-empty strings."
    normalized = [a.strip() for a in allowed_axioms]
    disallowed = [a for a in normalized if a not in ALLOWED_AXIOM_POOL]
    if disallowed:
        return (
            None,
            f"{prefix} contains disallowed axiom(s): {', '.join(disallowed)}. "
            f"Must be a subset of {{{', '.join(DEFAULT_ALLOWED_AXIOMS)}}}.",
        )
    return normalized, None


def _is_forbidden_axiom(axiom: str) -> bool:
    return axiom in FORBIDDEN_AXIOMS or bool(NATIVE_DECIDE_AXIOM_RE.search(axiom))


def parse_lean_audit_output(
    stdout: str,
    stderr: str,
    declaration: str,
    allowed_axioms: list[str] | None = None,
    *,
    expected_target: str | None = None,
    require_audit_metadata: bool = False,
) -> tuple[bool, str | None, list[str], str | None]:
    """Parse Lean `#check`, `#print axioms`, and metadata audit output."""
    validated_allowed, policy_err = _validate_allowed_axioms_value(allowed_axioms)
    if policy_err or validated_allowed is None:
        return False, None, [], policy_err or "Invalid allowed_axioms policy."
    allowed = set(validated_allowed)

    combined = "\n".join(part for part in (stdout, stderr) if part).strip()
    if not combined:
        return False, None, [], "Empty output from `lake env lean --stdin`."

    for line in combined.splitlines():
        if re.search(r"declaration uses ['`\"]sorry['`\"]", line):
            return False, None, [], f"Lean reported sorry usage: {line.strip()}"
        if re.search(r":\s*error:|^\s*error:", line) or "unknown identifier" in line:
            return False, None, [], f"Lean audit error: {line.strip()}"

    escaped_decl = re.escape(declaration)
    decl_parts = declaration.split(".")
    decl_variants = [re.escape(".".join(decl_parts[i:])) for i in range(len(decl_parts))]
    decl_alt = "|".join(decl_variants)
    start_re = re.compile(
        rf"^(?:<stdin>:\d+:\d+:\s*info:\s*)?"
        rf"(?:@?(?:{decl_alt})(?:\.\{{[^}}]*\}})?)\s*:\s*(.*)$"
    )
    stop_re = re.compile(
        rf"^(?:<stdin>:\d+:\d+:\s*(?:info|warning|error):\s*)?"
        rf"(?:'?{escaped_decl}'?\s+(?:depends on axioms|does not depend)|SCIDIS_AUDIT_|@)"
    )

    sig_lines: list[str] = []
    stdout_lines = stdout.splitlines()
    for idx, line in enumerate(stdout_lines):
        m = start_re.match(line)
        if not m:
            continue
        first_part = m.group(1).strip()
        if first_part:
            sig_lines.append(first_part)
        for cont in stdout_lines[idx + 1 :]:
            if not cont.strip():
                break
            if not cont[0].isspace() and stop_re.match(cont):
                break
            if cont.lstrip().startswith("SCIDIS_AUDIT_"):
                break
            sig_lines.append(cont.strip())
        break

    signature = " ".join(sig_lines).strip() if sig_lines else None
    if not signature:
        return (
            False,
            None,
            [],
            f"Missing or empty `#check` type signature for '{declaration}'.",
        )

    is_prop_match = re.search(r"^SCIDIS_AUDIT_IS_PROP=(true|false)\s*$", stdout, re.MULTILINE)
    mod_match = re.search(r"^SCIDIS_AUDIT_MODULE=(.+?)\s*$", stdout, re.MULTILINE)

    if require_audit_metadata and (not is_prop_match or not mod_match):
        return (
            False,
            signature,
            [],
            f"Missing Lean statement/module audit metadata for '{declaration}'.",
        )

    if is_prop_match and is_prop_match.group(1) != "true":
        return (
            False,
            signature,
            [],
            f"Declaration '{declaration}' is not a proposition (Prop).",
        )

    if mod_match and expected_target is not None:
        mod_name = mod_match.group(1).strip()
        if mod_name == "<current>" or (
            mod_name != expected_target and not mod_name.startswith(f"{expected_target}.")
        ):
            return (
                False,
                signature,
                [],
                f"Declaration '{declaration}' is defined in module '{mod_name}', "
                f"not in target '{expected_target}' (or a submodule under '{expected_target}.*').",
            )

    no_axioms_re = re.compile(
        rf"^'?{escaped_decl}'?\s+does not depend on any axioms\s*$",
        re.MULTILINE,
    )
    if no_axioms_re.search(combined):
        return True, signature, [], None

    axioms_re = re.compile(
        rf"^'?{escaped_decl}'?\s+depends on axioms:\s*\[(.*?)\]",
        re.MULTILINE | re.DOTALL,
    )
    axioms_match = axioms_re.search(combined)
    if not axioms_match:
        return (
            False,
            signature,
            [],
            f"Could not find `#print axioms` output for '{declaration}'.",
        )

    raw_axioms = axioms_match.group(1)
    axioms = [item.strip() for item in raw_axioms.split(",") if item.strip()]

    forbidden_found = [ax for ax in axioms if _is_forbidden_axiom(ax)]
    if forbidden_found:
        return (
            False,
            signature,
            axioms,
            f"Declaration depends on forbidden axiom(s): {', '.join(forbidden_found)}.",
        )

    unexpected = [ax for ax in axioms if ax not in allowed]
    if unexpected:
        return (
            False,
            signature,
            axioms,
            f"Declaration depends on disallowed axiom(s): {', '.join(unexpected)}",
        )

    return True, signature, axioms, None


def _lakefile_has_require(lean_dir: Path) -> tuple[bool, str | None]:
    toml_path = lean_dir / "lakefile.toml"
    lean_path = lean_dir / "lakefile.lean"
    if toml_path.is_file():
        text = toml_path.read_text(encoding="utf-8", errors="replace")
        if tomllib is not None:
            try:
                parsed = tomllib.loads(text)
            except Exception as exc:
                return False, f"Invalid TOML in {toml_path.name}: {exc}"
            reqs = parsed.get("require")
            return bool(reqs), None
        return bool(re.search(r"(?m)^\s*(?:\[\[require\]\]|require\b)", text)), None
    if lean_path.is_file():
        text = lean_path.read_text(encoding="utf-8", errors="replace")
        non_comment = "\n".join(
            line for line in text.splitlines() if not line.lstrip().startswith("--")
        )
        return bool(re.search(r"(?m)^\s*require\s+", non_comment)), None
    return False, None


PINNED_TOOLCHAIN_RE = re.compile(
    r"(?:v\d+\.\d+\.\d+(?:-[A-Za-z0-9._-]+)?|@[0-9a-fA-F]{7,40})$"
)


def _validate_root_lean_ownership(
    discovery_dir: Path, target: str, ev_prefix: str
) -> list[str]:
    """Ensure a root-workspace Lean target is registered to this discovery's verification/lean dir."""
    repo_root = discovery_dir.parent.parent
    lakefile = repo_root / "lakefile.toml"
    if not lakefile.is_file() or tomllib is None:
        return []
    try:
        parsed = tomllib.loads(lakefile.read_text(encoding="utf-8", errors="replace"))
    except Exception:
        return []
    libs = parsed.get("lean_lib") or []
    if not isinstance(libs, list):
        return []
    expected_prefix = f"discoveries/{discovery_dir.name}/verification/lean"
    for lib in libs:
        if isinstance(lib, dict) and lib.get("name") == target:
            src_dir = str(lib.get("srcDir", "")).strip().rstrip("/")
            if src_dir == expected_prefix or src_dir.startswith(f"{expected_prefix}/"):
                return []
            return [
                f"{ev_prefix}: root Lean target '{target}' has srcDir '{src_dir}', "
                f"expected '{expected_prefix}' (cross-discovery target borrowing forbidden)."
            ]
    return [
        f"{ev_prefix}: root Lean target '{target}' is not registered in lakefile.toml "
        f"with srcDir '{expected_prefix}'."
    ]


def _validate_local_lean_pins(discovery_dir: Path, ev_prefix: str) -> list[str]:
    errors: list[str] = []
    lean_dir = discovery_dir / "verification" / "lean"
    if not lean_dir.is_dir():
        return [f"{ev_prefix}: local Lean workspace directory missing: verification/lean/"]

    toolchain = lean_dir / "lean-toolchain"
    tc_text = (
        toolchain.read_text(encoding="utf-8", errors="replace").strip()
        if toolchain.is_file()
        else ""
    )
    if not tc_text:
        errors.append(
            f"{ev_prefix}: workspace 'local' requires pinned verification/lean/lean-toolchain."
        )
    elif not PINNED_TOOLCHAIN_RE.search(tc_text):
        errors.append(
            f"{ev_prefix}: verification/lean/lean-toolchain ({tc_text!r}) must pin an exact "
            "version (e.g. leanprover/lean4:v4.36.0), not a floating channel like 'stable'."
        )

    has_lakefile = (lean_dir / "lakefile.toml").is_file() or (lean_dir / "lakefile.lean").is_file()
    if not has_lakefile:
        errors.append(
            f"{ev_prefix}: workspace 'local' requires verification/lean/lakefile.toml or lakefile.lean."
        )
        return errors

    has_require, parse_err = _lakefile_has_require(lean_dir)
    if parse_err:
        errors.append(f"{ev_prefix}: {parse_err}")
        return errors

    manifest = lean_dir / "lake-manifest.json"
    if has_require and not manifest.is_file():
        errors.append(
            f"{ev_prefix}: workspace 'local' lakefile declares dependencies (`require`) "
            "and requires verification/lean/lake-manifest.json."
        )
    elif manifest.is_file():
        try:
            manifest_data = json.loads(manifest.read_text(encoding="utf-8"))
            if not isinstance(manifest_data, dict):
                errors.append(f"{ev_prefix}: verification/lean/lake-manifest.json must be a JSON object.")
            elif has_require:
                pkgs = manifest_data.get("packages")
                if not isinstance(pkgs, list) or not pkgs or not all(
                    isinstance(p, dict) and _is_non_empty_str(p.get("rev")) for p in pkgs
                ):
                    errors.append(
                        f"{ev_prefix}: verification/lean/lake-manifest.json must contain a non-empty "
                        "'packages' list with pinned 'rev' entries when lakefile declares dependencies."
                    )
        except (OSError, json.JSONDecodeError) as exc:
            errors.append(f"{ev_prefix}: invalid verification/lean/lake-manifest.json: {exc}")

    return errors


def _validate_expected_block(
    expected: Any,
    ev_prefix: str,
    *,
    method: str,
    required: bool,
) -> list[str]:
    errors: list[str] = []
    if expected is None:
        if required:
            errors.append(
                f"{ev_prefix}.expected is required for `{method}` and must be a non-empty mapping."
            )
        return errors

    if not isinstance(expected, dict) or not expected:
        errors.append(f"{ev_prefix}.expected must be a non-empty mapping.")
        return errors

    allowed_keys = (
        EMPIRICAL_EXPECTED_KEYS
        if method == "empirical-evaluation"
        else EXACT_EXPECTED_KEYS
    )
    unknown = sorted(set(expected.keys()) - allowed_keys)
    if unknown:
        errors.append(
            f"{ev_prefix}.expected contains unsupported key(s) for `{method}`: {', '.join(unknown)}."
        )
    if not any(k in expected for k in allowed_keys):
        errors.append(
            f"{ev_prefix}.expected must specify at least one of: {', '.join(sorted(allowed_keys))}."
        )

    if "stdout_exact" in expected:
        if not _is_non_empty_str(expected["stdout_exact"]):
            errors.append(f"{ev_prefix}.expected.stdout_exact must be a non-empty string.")

    if "stdout_lines" in expected:
        lines = expected["stdout_lines"]
        if (
            not isinstance(lines, list)
            or not lines
            or not all(isinstance(item, str) and bool(item) for item in lines)
        ):
            errors.append(
                f"{ev_prefix}.expected.stdout_lines must be a non-empty list of non-empty strings."
            )

    if "stdout_regex" in expected:
        pattern = expected["stdout_regex"]
        if not _is_non_empty_str(pattern):
            errors.append(f"{ev_prefix}.expected.stdout_regex must be a non-empty string.")
        else:
            try:
                re.compile(pattern)
            except re.error as exc:
                errors.append(f"{ev_prefix}.expected.stdout_regex is invalid regex: {exc}")

    if "json_assertions" in expected:
        assertions = expected["json_assertions"]
        if not isinstance(assertions, list) or not assertions:
            errors.append(f"{ev_prefix}.expected.json_assertions must be a non-empty list.")
        else:
            for j_idx, item in enumerate(assertions, start=1):
                jp = f"{ev_prefix}.expected.json_assertions[{j_idx}]"
                if not isinstance(item, dict):
                    errors.append(f"{jp} must be a mapping.")
                    continue
                if not _is_non_empty_str(item.get("key")):
                    errors.append(f"{jp}.key must be a non-empty string.")
                if method == "empirical-evaluation":
                    if not _is_real_number(item.get("target")):
                        errors.append(f"{jp}.target must be a number.")
                    tol = item.get("tolerance")
                    if not _is_real_number(tol) or tol < 0:
                        errors.append(f"{jp}.tolerance must be a non-negative number.")
                else:
                    if "equals" not in item:
                        errors.append(f"{jp}.equals is required for `{method}`.")

    return errors


def _is_command_list(cmd: Any) -> bool:
    return isinstance(cmd, list) and bool(cmd) and all(_is_non_empty_str(part) for part in cmd)


def _is_valid_command(cmd: Any) -> bool:
    if isinstance(cmd, str):
        return bool(cmd.strip())
    return _is_command_list(cmd)


CARD_REQUIRED_STRINGS = (
    "title",
    "topic",
    "field",
    "lead",
    "result",
    "change",
    "evidence",
)
CARD_IMPORTANCE_KEYS = frozenset({"scientific", "tech_econ"})


def _validate_card_json(
    discovery_dir: Path, *, require_importance: bool = False
) -> list[str]:
    """Validate optional native card.json fail-closed."""
    card_path = discovery_dir / "card.json"
    if not card_path.is_file():
        return []
    try:
        card = json.loads(card_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        return [f"card.json: invalid JSON: {exc}"]
    if not isinstance(card, dict) or card.get("schema") != "scidis-card-v1":
        return ["card.json: must be a JSON object with schema 'scidis-card-v1'."]
    errors = [
        f"card.json: '{k}' must be a nonblank string."
        for k in CARD_REQUIRED_STRINGS
        if not _is_non_empty_str(card.get(k))
    ]
    metrics = card.get("metrics")
    if (
        not isinstance(metrics, list)
        or len(metrics) > 3
        or any(
            not isinstance(m, dict)
            or not _is_non_empty_str(m.get("value"))
            or not _is_non_empty_str(m.get("label"))
            for m in metrics
        )
    ):
        errors.append("card.json: 'metrics' must be a list of 0-3 {value, label} objects.")
    if "importance" in card or require_importance:
        imp = card.get("importance")
        if (
            not isinstance(imp, dict)
            or not imp
            or not set(imp.keys()) <= CARD_IMPORTANCE_KEYS
            or any(not _is_non_empty_str(v) for v in imp.values())
        ):
            errors.append(
                "card.json: 'importance' must be a non-empty object with keys in "
                "{'scientific', 'tech_econ'} and nonblank string values."
            )
    return errors


def validate_discovery_schema(
    discovery_dir: Path, slug: str, *, require_importance: bool = False
) -> tuple[dict[str, Any] | None, list[str]]:
    """Validate required files, discovery.yaml schema, hygiene, anchors, and artifacts."""
    errors: list[str] = []

    for rel_path in REQUIRED_FILES:
        if not (discovery_dir / rel_path).is_file():
            errors.append(f"Missing required file: {rel_path}")

    errors.extend(scan_public_hygiene(discovery_dir))
    errors.extend(_validate_card_json(discovery_dir, require_importance=require_importance))

    yaml_path = discovery_dir / "discovery.yaml"
    if not yaml_path.is_file():
        return None, errors

    try:
        data = yaml.safe_load(yaml_path.read_text(encoding="utf-8"))
    except yaml.YAMLError as exc:
        errors.append(f"Invalid YAML in discovery.yaml: {exc}")
        return None, errors

    if not isinstance(data, dict):
        errors.append("discovery.yaml top-level value must be a YAML mapping.")
        return None, errors

    if not _is_non_empty_str(data.get("id")):
        errors.append("Field `id` must be a non-empty string.")
    elif data["id"] != slug:
        errors.append(f"Field `id` ({data['id']!r}) must match directory slug ({slug!r}).")

    if not _is_non_empty_str(data.get("title")):
        errors.append("Field `title` must be a non-empty string.")

    version = data.get("version")
    if not _is_non_empty_str(str(version) if isinstance(version, (int, float)) else version):
        errors.append("Field `version` must be a non-empty string.")

    pub_date = _parse_published_date(data.get("published"))
    if pub_date is None:
        errors.append("Field `published` must be a valid YYYY-MM-DD date.")
    elif pub_date < MIN_PUBLISHED_DATE:
        errors.append(
            f"Field `published` ({pub_date.isoformat()}) precedes minimum public date "
            f"{MIN_PUBLISHED_DATE.isoformat()}."
        )

    if data.get("status") not in VALID_STATUSES:
        errors.append(f"Field `status` must be one of: {', '.join(VALID_STATUSES)}.")

    if data.get("category") not in VALID_CATEGORIES:
        errors.append(f"Field `category` must be one of: {', '.join(VALID_CATEGORIES)}.")

    if data.get("review_status") not in VALID_REVIEW_STATUSES:
        errors.append(
            f"Field `review_status` must be one of: {', '.join(VALID_REVIEW_STATUSES)}."
        )

    fields = data.get("fields")
    if not isinstance(fields, list) or not fields or not all(_is_non_empty_str(f) for f in fields):
        errors.append("Field `fields` must be a non-empty list of non-empty strings.")

    paper_path = discovery_dir / "paper.md"
    paper_anchors: set[str] | None = None
    explicit_sec3_anchors: set[str] = set()
    found_sec3 = False
    if paper_path.is_file():
        paper_content = paper_path.read_text(encoding="utf-8")
        sec3_anchors, dup_anchor_errors, found_sec3 = extract_section3_anchors(
            paper_content
        )
        if not found_sec3:
            errors.append(
                "paper.md is missing Section 3 (`## 3. ...`) required for claim anchors."
            )
            paper_anchors = set()
        else:
            paper_anchors = sec3_anchors
            explicit_sec3_anchors = extract_section3_explicit_anchors(paper_content)
        errors.extend(dup_anchor_errors)

    pending_input_artifacts: list[tuple[str, str]] = []
    claims = data.get("claims")
    if not isinstance(claims, list) or not claims:
        errors.append("Field `claims` must be a non-empty list.")
    else:
        seen_ids: set[str] = set()
        seen_anchors: dict[str, str] = {}
        for idx, claim in enumerate(claims, start=1):
            prefix = f"claims[{idx}]"
            if not isinstance(claim, dict):
                errors.append(f"{prefix} must be a mapping.")
                continue

            cid = claim.get("id")
            if not _is_non_empty_str(cid):
                errors.append(f"{prefix}.id must be a non-empty string.")
                claim_label = prefix
            elif cid in seen_ids:
                errors.append(f"Duplicate claim id {cid!r}.")
                claim_label = f"claim {cid}"
            else:
                seen_ids.add(cid)
                claim_label = f"claim {cid}"

            if claim.get("kind") not in VALID_CLAIM_KINDS:
                errors.append(
                    f"{claim_label}.kind must be one of: {', '.join(VALID_CLAIM_KINDS)}."
                )

            if not _is_non_empty_str(claim.get("statement")):
                errors.append(f"{claim_label}.statement must be a non-empty string.")

            anchor = claim.get("paper_anchor")
            if not _is_non_empty_str(anchor):
                errors.append(f"{claim_label}.paper_anchor must be a non-empty string.")
            else:
                normalized_anchor = anchor.strip().lstrip("#")
                if normalized_anchor in seen_anchors:
                    errors.append(
                        f"{claim_label}.paper_anchor ({anchor!r}) duplicates anchor "
                        f"used by {seen_anchors[normalized_anchor]} (1-to-1 mapping required)."
                    )
                else:
                    seen_anchors[normalized_anchor] = claim_label
                if paper_anchors is not None and found_sec3 and normalized_anchor not in paper_anchors:
                    errors.append(
                        f"{claim_label}.paper_anchor ({anchor!r}) not found in Section 3 of paper.md."
                    )

            evidence_list = claim.get("evidence")
            if not isinstance(evidence_list, list) or not evidence_list:
                errors.append(f"{claim_label}.evidence must be a non-empty list.")
                continue

            for ev_idx, ev in enumerate(evidence_list, start=1):
                ev_prefix = f"{claim_label}.evidence[{ev_idx}]"
                if not isinstance(ev, dict):
                    errors.append(f"{ev_prefix} must be a mapping.")
                    continue
                method = ev.get("method")
                if method not in VALID_EVIDENCE_METHODS:
                    errors.append(
                        f"{ev_prefix}.method must be one of: "
                        f"{', '.join(VALID_EVIDENCE_METHODS)}."
                    )
                    continue

                if method == "lean-formalized":
                    target = ev.get("target")
                    decl = ev.get("declaration")
                    workspace = ev.get("workspace", "root")
                    if not _is_non_empty_str(target) or not LEAN_IDENT_RE.match(target.strip()):
                        errors.append(
                            f"{ev_prefix}.target must be a valid Lean module/library name."
                        )
                    if not _is_non_empty_str(decl) or not LEAN_IDENT_RE.match(decl.strip()):
                        errors.append(
                            f"{ev_prefix}.declaration must be a valid Lean declaration name."
                        )
                    if workspace not in VALID_WORKSPACES:
                        errors.append(
                            f"{ev_prefix}.workspace must be 'root' or 'local'."
                        )
                    elif workspace == "local":
                        errors.extend(_validate_local_lean_pins(discovery_dir, ev_prefix))
                    elif workspace == "root" and _is_non_empty_str(target):
                        errors.extend(
                            _validate_root_lean_ownership(discovery_dir, target.strip(), ev_prefix)
                        )
                    if "allowed_axioms" in ev:
                        _, ax_err = _validate_allowed_axioms_value(
                            ev["allowed_axioms"], prefix=f"{ev_prefix}.allowed_axioms"
                        )
                        if ax_err:
                            errors.append(ax_err)

                elif method == "exact-computation":
                    if "expected_stdout" in ev:
                        errors.append(
                            f"{ev_prefix}.expected_stdout is not allowed; use structured `expected:` checks."
                        )
                    if not _is_command_list(ev.get("command")):
                        errors.append(
                            f"{ev_prefix}.command must be a non-empty list of argument strings."
                        )
                    errors.extend(
                        _validate_expected_block(
                            ev.get("expected"),
                            ev_prefix,
                            method=method,
                            required=True,
                        )
                    )

                elif method == "empirical-evaluation":
                    if "expected_stdout" in ev:
                        errors.append(
                            f"{ev_prefix}.expected_stdout is not allowed; use structured `expected:` checks."
                        )
                    mode = ev.get("mode")
                    if mode not in VALID_EMPIRICAL_MODES:
                        errors.append(
                            f"{ev_prefix}.mode is required and must be 'rerun' or 'archived-recompute'."
                        )
                    if not _is_command_list(ev.get("command")):
                        errors.append(
                            f"{ev_prefix}.command is required and must be a non-empty list of argument strings."
                        )
                    errors.extend(
                        _validate_expected_block(
                            ev.get("expected"),
                            ev_prefix,
                            method=method,
                            required=True,
                        )
                    )
                    if mode == "archived-recompute":
                        in_arts = ev.get("input_artifacts")
                        if (
                            not isinstance(in_arts, list)
                            or not in_arts
                            or not all(_is_non_empty_str(p) for p in in_arts)
                        ):
                            errors.append(
                                f"{ev_prefix}.input_artifacts is required for mode 'archived-recompute' "
                                "and must be a non-empty list of artifact paths."
                            )
                        else:
                            for art_path in in_arts:
                                pending_input_artifacts.append((ev_prefix, art_path.strip()))

                elif method in ("analytical-proof", "conjecture"):
                    if (
                        "command" in ev
                        and ev["command"] is not None
                        and not _is_valid_command(ev["command"])
                    ):
                        errors.append(
                            f"{ev_prefix}.command must be a non-empty string or list of strings."
                        )
                    if "expected" in ev and ev["expected"] is not None:
                        errors.extend(
                            _validate_expected_block(
                                ev["expected"],
                                ev_prefix,
                                method=method,
                                required=False,
                            )
                        )

    if paper_anchors is not None and found_sec3:
        extra_anchors = sorted(explicit_sec3_anchors - set(seen_anchors.keys()))
        if extra_anchors:
            errors.append(
                "Section 3 of paper.md defines undeclared claim anchor(s) not present in "
                f"discovery.yaml (1-to-1 mapping required): {', '.join(extra_anchors)}."
            )

    disc_root = discovery_dir.resolve()
    declared_resolved: set[Path] = set()
    if "artifacts" in data and data["artifacts"] is not None:
        artifacts = data["artifacts"]
        if not isinstance(artifacts, list):
            errors.append("Field `artifacts` must be a list when present.")
        else:
            for idx, art in enumerate(artifacts, start=1):
                ap = f"artifacts[{idx}]"
                if not isinstance(art, dict):
                    errors.append(f"{ap} must be a mapping.")
                    continue
                for req in ("path", "description", "origin", "license", "sha256"):
                    if not _is_non_empty_str(art.get(req)):
                        errors.append(f"{ap}.{req} must be a non-empty string.")
                rel = art.get("path")
                expected_sha = art.get("sha256")
                if _is_non_empty_str(rel):
                    resolved = (discovery_dir / rel).resolve()
                    if not resolved.is_relative_to(disc_root):
                        errors.append(f"{ap}.path ({rel!r}) escapes discovery directory.")
                    else:
                        if resolved in declared_resolved:
                            errors.append(f"{ap}.path ({rel!r}) is declared more than once.")
                        declared_resolved.add(resolved)
                        if not resolved.is_file():
                            errors.append(f"{ap}.path ({rel!r}) does not exist.")
                        elif _is_non_empty_str(expected_sha):
                            if not SHA256_RE.match(expected_sha.strip()):
                                errors.append(
                                    f"{ap}.sha256 is not a valid 64-character hex digest."
                                )
                            else:
                                actual_sha = _sha256_file(resolved)
                                if actual_sha.lower() != expected_sha.strip().lower():
                                    errors.append(
                                        f"{ap}.sha256 mismatch for {rel}: "
                                        f"expected {expected_sha.lower()}, got {actual_sha.lower()}."
                                    )

    artifacts_dir = discovery_dir / "artifacts"
    if artifacts_dir.is_dir():
        for entry in sorted(artifacts_dir.rglob("*")):
            if not (entry.is_file() or entry.is_symlink()):
                continue
            resolved_entry = entry.resolve()
            rel_entry = entry.relative_to(discovery_dir).as_posix()
            if not resolved_entry.is_relative_to(disc_root):
                errors.append(f"Artifact entry {rel_entry!r} resolves outside discovery directory.")
            elif resolved_entry not in declared_resolved:
                errors.append(
                    f"Undeclared file in artifacts/: {rel_entry!r} "
                    "(must be listed in discovery.yaml `artifacts:` with SHA-256)."
                )

    for ev_prefix, art_rel in pending_input_artifacts:
        resolved_input = (discovery_dir / art_rel).resolve()
        if not resolved_input.is_relative_to(disc_root) or resolved_input not in declared_resolved:
            errors.append(
                f"{ev_prefix}.input_artifacts path {art_rel!r} must be declared in "
                "discovery.yaml `artifacts:` with a verified SHA-256 checksum."
            )

    return data, errors


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _resolve_cwd(
    discovery_dir: Path, repo_root: Path, cwd_value: Any
) -> tuple[Path | None, str | None]:
    if cwd_value is None:
        return discovery_dir, None
    if not _is_non_empty_str(cwd_value):
        return None, "Invalid `cwd`: must be a non-empty relative path."
    candidate = (discovery_dir / cwd_value).resolve()
    if not candidate.is_relative_to(repo_root.resolve()):
        return None, f"Invalid `cwd` ({cwd_value!r}): escapes repository root."
    if not candidate.is_dir():
        return None, f"Working directory does not exist: {candidate}"
    return candidate, None


_MISSING = object()


def _resolve_json_key(payload: Any, key: str) -> Any:
    if isinstance(payload, dict) and key in payload:
        return payload[key]
    current = payload
    for part in key.split("."):
        if isinstance(current, dict) and part in current:
            current = current[part]
        elif isinstance(current, list) and part.isdigit():
            idx = int(part)
            if 0 <= idx < len(current):
                current = current[idx]
            else:
                return _MISSING
        else:
            return _MISSING
    return current


def _json_equals(actual: Any, expected: Any) -> bool:
    if isinstance(actual, bool) != isinstance(expected, bool):
        return False
    return actual == expected


def _evaluate_expected(
    stdout: str, expected: dict[str, Any], method: str
) -> tuple[bool, str]:
    if "stdout_exact" in expected:
        want = expected["stdout_exact"].strip()
        got = stdout.strip()
        if got != want:
            return False, f"stdout_exact mismatch: expected {want!r}, got {got!r}."

    if "stdout_lines" in expected:
        actual_lines = set(stdout.splitlines())
        missing = [line for line in expected["stdout_lines"] if line not in actual_lines]
        if missing:
            return False, f"stdout_lines missing exact line(s): {missing!r}."

    if "stdout_regex" in expected:
        pattern = expected["stdout_regex"]
        if not re.search(pattern, stdout):
            return False, f"stdout_regex {pattern!r} did not match command output."

    if "json_assertions" in expected:
        try:
            parsed = json.loads(stdout)
        except json.JSONDecodeError as exc:
            return False, f"Expected JSON stdout for json_assertions, but parsing failed: {exc}."

        for item in expected["json_assertions"]:
            key = item["key"]
            actual = _resolve_json_key(parsed, key)
            if actual is _MISSING:
                return False, f"JSON assertion key {key!r} not found in stdout."
            if method == "empirical-evaluation":
                if not _is_real_number(actual):
                    return False, f"JSON key {key!r} is not numeric ({actual!r})."
                target = item["target"]
                tol = item["tolerance"]
                if abs(actual - target) > tol:
                    return (
                        False,
                        f"JSON key {key!r}={actual!r} outside target={target!r} +/- {tol!r}.",
                    )
            else:
                if not _json_equals(actual, item["equals"]):
                    return (
                        False,
                        f"JSON key {key!r}={actual!r} did not equal expected {item['equals']!r}.",
                    )

    return True, "command exited 0 (expected checks passed)"


def _run_command_evidence(
    ev: dict[str, Any],
    discovery_dir: Path,
    repo_root: Path,
    *,
    method: str,
    timeout: int = 300,
) -> tuple[bool, str]:
    cwd, cwd_err = _resolve_cwd(discovery_dir, repo_root, ev.get("cwd"))
    if cwd_err or cwd is None:
        return False, cwd_err or "Invalid working directory."

    cmd = ev["command"]
    use_shell = isinstance(cmd, str)
    try:
        proc = subprocess.run(
            cmd,
            cwd=cwd,
            shell=use_shell,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return False, f"Command timed out after {timeout}s."
    except OSError as exc:
        return False, f"Failed to execute command: {exc}"

    if proc.returncode != 0:
        err_excerpt = (proc.stderr or proc.stdout).strip().splitlines()
        tail = err_excerpt[-1] if err_excerpt else f"exit code {proc.returncode}"
        return False, f"Command exited with code {proc.returncode}: {tail}"

    expected = ev.get("expected")
    if expected is not None:
        return _evaluate_expected(proc.stdout, expected, method=method)

    return True, "command exited 0"


def _lean_name_expr(declaration: str) -> str:
    parts = ", ".join(json.dumps(part) for part in declaration.split("."))
    return f"List.foldl Lean.Name.str Lean.Name.anonymous [{parts}]"


def _extract_sorry_warnings(text: str) -> list[str]:
    return [
        line.strip()
        for line in text.splitlines()
        if re.search(r"declaration uses ['`\"]sorry['`\"]", line)
    ]


def _run_lean_evidence(
    ev: dict[str, Any],
    discovery_dir: Path,
    repo_root: Path,
    strict_env: bool,
    publish: bool = False,
) -> tuple[str, str, list[str]]:
    workspace = ev.get("workspace", "root")
    work_dir = repo_root if workspace == "root" else discovery_dir / "verification" / "lean"

    lake_bin = shutil.which("lake")
    if not lake_bin:
        if strict_env or publish:
            return "FAIL", "`lake` executable not found in PATH", []
        return "NOT RUN", "`lake` executable not found in PATH", []

    if not work_dir.is_dir():
        return "FAIL", f"Lean workspace directory missing: {work_dir}", []

    target = ev["target"].strip()
    declaration = ev["declaration"].strip()
    allowed_axioms = ev.get("allowed_axioms")

    try:
        build_proc = subprocess.run(
            [lake_bin, "build", target],
            cwd=work_dir,
            capture_output=True,
            text=True,
            timeout=600,
        )
    except (subprocess.TimeoutExpired, OSError) as exc:
        return "FAIL", f"`lake build {target}` failed: {exc}", []

    build_combined = "\n".join(p for p in (build_proc.stdout, build_proc.stderr) if p)
    sorry_warnings = _extract_sorry_warnings(build_combined)

    if build_proc.returncode != 0:
        excerpt = build_combined.strip().splitlines()
        tail = excerpt[-1] if excerpt else f"exit code {build_proc.returncode}"
        return "FAIL", f"`lake build {target}` failed: {tail}", sorry_warnings

    if publish and sorry_warnings:
        return (
            "FAIL",
            f"`lake build {target}` emitted 'sorry' warning(s) forbidden in --publish mode: "
            + "; ".join(sorry_warnings),
            sorry_warnings,
        )

    decl_name_expr = _lean_name_expr(declaration)
    snippet = (
        f"import {target}\n"
        f"import Lean\n\n"
        f"#check @{declaration}\n"
        f"#print axioms {declaration}\n\n"
        f"section\n"
        f"open Lean Elab Command Meta in\n"
        f"#eval show CommandElabM Unit from do\n"
        f"  let env ← getEnv\n"
        f"  let declName : Name := {decl_name_expr}\n"
        f"  let some cinfo := env.find? declName\n"
        f"    | throwError \"Declaration '{declaration}' not found in environment\"\n"
        f"  let isProp ← liftTermElabM <| Meta.isProp cinfo.type\n"
        f"  IO.println s!\"SCIDIS_AUDIT_IS_PROP={{isProp}}\"\n"
        f"  match env.getModuleIdxFor? declName with\n"
        f"  | some idx =>\n"
        f"    let modName := env.allImportedModuleNames[idx]!\n"
        f"    IO.println s!\"SCIDIS_AUDIT_MODULE={{modName}}\"\n"
        f"  | none =>\n"
        f"    IO.println \"SCIDIS_AUDIT_MODULE=<current>\"\n"
        f"end\n"
    )
    try:
        audit_proc = subprocess.run(
            [lake_bin, "env", "lean", "--stdin"],
            cwd=work_dir,
            input=snippet,
            capture_output=True,
            text=True,
            timeout=300,
        )
    except (subprocess.TimeoutExpired, OSError) as exc:
        return "FAIL", f"`lake env lean --stdin` failed: {exc}", sorry_warnings

    if audit_proc.returncode != 0:
        excerpt = (audit_proc.stderr or audit_proc.stdout).strip().splitlines()
        tail = excerpt[-1] if excerpt else f"exit code {audit_proc.returncode}"
        return "FAIL", f"Lean axiom/statement audit failed: {tail}", sorry_warnings

    ok, signature, axioms, err = parse_lean_audit_output(
        audit_proc.stdout,
        audit_proc.stderr,
        declaration,
        allowed_axioms=allowed_axioms,
        expected_target=target,
        require_audit_metadata=True,
    )
    if not ok:
        return "FAIL", err or "Lean axiom audit failed.", sorry_warnings

    ax_str = ", ".join(axioms) if axioms else "none"
    warn_part = (
        f"; WARNING(sorry): {'; '.join(sorry_warnings)}" if sorry_warnings else ""
    )
    sig_part = f"; type: {signature}" if signature else ""
    return "PASS", f"target={target}; axioms=[{ax_str}]{warn_part}{sig_part}", sorry_warnings


def aggregate_claim_outcomes(
    claims: list[Any], results: list[dict[str, str]]
) -> list[dict[str, Any]]:
    """Compute aggregate outcome per claim (`FAIL` > `NOT RUN` > `MANUAL REVIEW` > `CONJECTURE` > `PASS`)."""
    grouped: dict[str, list[dict[str, str]]] = {}
    order: list[str] = []
    for claim in claims:
        if isinstance(claim, dict) and _is_non_empty_str(claim.get("id")):
            cid = str(claim["id"])
            if cid not in grouped:
                grouped[cid] = []
                order.append(cid)

    for row in results:
        cid = row["claim"]
        if cid not in grouped:
            grouped[cid] = []
            order.append(cid)
        grouped[cid].append(row)

    summaries: list[dict[str, Any]] = []
    for cid in order:
        rows = grouped[cid]
        if not rows:
            agg = "NOT RUN"
        else:
            agg = max(
                (r["outcome"] for r in rows),
                key=lambda o: OUTCOME_PRIORITY.get(o, 99),
            )
        summaries.append(
            {
                "claim": cid,
                "outcome": agg,
                "methods": [r["method"] for r in rows],
            }
        )
    return summaries


def verify_discovery(
    repo_root: Path,
    slug: str,
    schema_only: bool = False,
    strict_env: bool = False,
    skip_empirical: bool = False,
    publish: bool = False,
) -> dict[str, Any]:
    """Verify a single discovery directory and return a structured result dict."""
    discovery_dir = repo_root / "discoveries" / slug
    if not discovery_dir.is_dir():
        return {
            "slug": slug,
            "ok": False,
            "errors": [f"Discovery directory does not exist: discoveries/{slug}"],
            "warnings": [],
            "results": [],
            "claim_outcomes": [],
        }

    data, errors = validate_discovery_schema(
        discovery_dir, slug, require_importance=publish
    )
    results: list[dict[str, str]] = []
    warnings: list[str] = []

    if data and isinstance(data.get("claims"), list):
        for claim in data["claims"]:
            if not isinstance(claim, dict):
                continue
            cid = str(claim.get("id", "?"))
            ev_list = claim.get("evidence")
            if not isinstance(ev_list, list):
                continue
            for ev in ev_list:
                if not isinstance(ev, dict):
                    continue
                method = str(ev.get("method", "?"))
                if errors or schema_only:
                    reason = (
                        "skipped due to schema/hygiene errors"
                        if errors
                        else "skipped (--schema-only)"
                    )
                    results.append(
                        {
                            "claim": cid,
                            "method": method,
                            "outcome": "NOT RUN",
                            "details": reason,
                        }
                    )
                    continue

                if method == "lean-formalized":
                    outcome, details, lean_warnings = _run_lean_evidence(
                        ev,
                        discovery_dir,
                        repo_root,
                        strict_env=strict_env,
                        publish=publish,
                    )
                    warnings.extend(lean_warnings)
                elif method == "exact-computation":
                    ok, details = _run_command_evidence(
                        ev, discovery_dir, repo_root, method=method
                    )
                    outcome = "PASS" if ok else "FAIL"
                elif method == "empirical-evaluation":
                    mode = ev.get("mode", "rerun")
                    if skip_empirical:
                        outcome = "NOT RUN"
                        details = f"mode={mode} (skipped via --skip-empirical)"
                    else:
                        ok, cmd_details = _run_command_evidence(
                            ev, discovery_dir, repo_root, method=method
                        )
                        outcome = "PASS" if ok else "FAIL"
                        details = f"mode={mode}; {cmd_details}"
                elif method == "analytical-proof":
                    if ev.get("command") is not None:
                        ok, cmd_details = _run_command_evidence(
                            ev, discovery_dir, repo_root, method=method
                        )
                        if not ok:
                            outcome = "FAIL"
                            details = f"auxiliary check failed: {cmd_details}"
                        else:
                            outcome = "MANUAL REVIEW"
                            details = f"auxiliary check passed ({cmd_details}); manual review required"
                    else:
                        outcome = "MANUAL REVIEW"
                        details = "analytical proof; manual review required"
                elif method == "conjecture":
                    if ev.get("command") is not None:
                        ok, cmd_details = _run_command_evidence(
                            ev, discovery_dir, repo_root, method=method
                        )
                        if not ok:
                            outcome = "FAIL"
                            details = f"auxiliary check failed: {cmd_details}"
                        else:
                            outcome = "CONJECTURE"
                            details = f"unproved conjecture (auxiliary check: {cmd_details})"
                    else:
                        outcome = "CONJECTURE"
                        details = "unproved conjecture"
                else:
                    outcome = "FAIL"
                    details = f"Unknown evidence method: {method}"

                results.append(
                    {
                        "claim": cid,
                        "method": method,
                        "outcome": outcome,
                        "details": details,
                    }
                )

    claims_raw = data.get("claims", []) if isinstance(data, dict) and isinstance(data.get("claims"), list) else []
    claim_outcomes = aggregate_claim_outcomes(claims_raw, results)

    has_fail = any(r["outcome"] == "FAIL" for r in results)
    ok = (not errors) and (not has_fail)

    if publish:
        not_run = [r for r in results if r["outcome"] == "NOT RUN"]
        non_pass_exec = [
            r
            for r in results
            if r["method"] in EXECUTABLE_METHODS and r["outcome"] != "PASS"
        ]
        if not_run:
            errors.append(
                "--publish mode rejected NOT RUN outcome(s): "
                + ", ".join(f"{r['claim']} ({r['method']})" for r in not_run)
            )
            ok = False
        if non_pass_exec:
            errors.append(
                "--publish mode requires every executable evidence item to PASS: "
                + ", ".join(
                    f"{r['claim']} ({r['method']}={r['outcome']})" for r in non_pass_exec
                )
            )
            ok = False

    return {
        "slug": slug,
        "ok": ok,
        "errors": errors,
        "warnings": warnings,
        "results": results,
        "claim_outcomes": claim_outcomes,
    }


def discover_slugs(repo_root: Path) -> list[str]:
    """List sorted discovery directory slugs under discoveries/."""
    disc_dir = repo_root / "discoveries"
    if not disc_dir.is_dir():
        return []
    return sorted(
        entry.name
        for entry in disc_dir.iterdir()
        if entry.is_dir() and not entry.name.startswith(".")
    )


def format_report(report: dict[str, Any]) -> str:
    """Format a single discovery verification report as a readable Markdown/ASCII table."""
    lines = [f"=== Discovery: {report['slug']} ==="]
    if report["errors"]:
        lines.append("Errors:")
        for err in report["errors"]:
            lines.append(f"  - {err}")

    if report.get("warnings"):
        lines.append("Warnings:")
        for warn in report["warnings"]:
            lines.append(f"  - {warn}")

    claim_rows = report.get("claim_outcomes") or []
    if claim_rows:
        lines.append("")
        lines.append("| Claim | Aggregate Outcome | Evidence Methods |")
        lines.append("| :--- | :--- | :--- |")
        for c in claim_rows:
            methods = ", ".join(c["methods"]) if c["methods"] else "-"
            lines.append(f"| {c['claim']} | {c['outcome']} | {methods} |")

    rows = report["results"]
    if rows:
        lines.append("")
        lines.append("| Claim | Method | Outcome | Details |")
        lines.append("| :--- | :--- | :--- | :--- |")
        for r in rows:
            details = r["details"].replace("|", "\\|")
            lines.append(
                f"| {r['claim']} | {r['method']} | {r['outcome']} | {details} |"
            )

    status_label = "OK" if report["ok"] else "FAILED"
    lines.append(f"\nResult: {status_label}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify one or all scidis public discoveries."
    )
    parser.add_argument(
        "slug",
        nargs="?",
        help="Discovery slug under discoveries/<slug>.",
    )
    parser.add_argument(
        "--all",
        action="store_true",
        help="Verify all discoveries under discoveries/.",
    )
    parser.add_argument(
        "--schema-only",
        action="store_true",
        help="Validate files, schema, hygiene, anchors, and checksums without executing Lean/Python.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON output.",
    )
    parser.add_argument(
        "--strict-env",
        action="store_true",
        help="Fail instead of reporting NOT RUN if `lake` is unavailable.",
    )
    parser.add_argument(
        "--skip-empirical",
        action="store_true",
        help="Skip running `empirical-evaluation` commands and report NOT RUN.",
    )
    parser.add_argument(
        "--publish",
        action="store_true",
        help="Publication mode: require all executable evidence to PASS, reject NOT RUN, and fail on Lean sorry warnings.",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="Repository root directory (defaults to parent of tools/).",
    )

    args = parser.parse_args(argv)
    if args.all and args.slug:
        parser.error("Cannot specify both a <slug> and --all.")
    if not args.all and not args.slug:
        parser.error("Specify a <slug> or pass --all.")

    repo_root = args.repo_root.resolve()
    slugs = discover_slugs(repo_root) if args.all else [args.slug]

    reports = [
        verify_discovery(
            repo_root=repo_root,
            slug=slug,
            schema_only=args.schema_only,
            strict_env=args.strict_env,
            skip_empirical=args.skip_empirical,
            publish=args.publish,
        )
        for slug in slugs
    ]
    overall_ok = all(rep["ok"] for rep in reports)

    if args.json:
        payload = {"ok": overall_ok, "discoveries": reports}
        print(json.dumps(payload, indent=2, sort_keys=True))
    else:
        if not reports:
            print("No discoveries found under discoveries/.")
        else:
            print("\n\n".join(format_report(rep) for rep in reports))

    return 0 if overall_ok else 1


if __name__ == "__main__":
    sys.exit(main())
