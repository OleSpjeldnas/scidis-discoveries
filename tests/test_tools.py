"""Unit tests for tools/verify.py and tools/generate_catalog.py."""

from __future__ import annotations

import datetime
import hashlib
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from unittest import mock

TOOLS_DIR = Path(__file__).resolve().parent.parent / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import generate_catalog  # noqa: E402
import verify  # noqa: E402


def _create_fixture_discovery(
    repo_root: Path,
    slug: str = "sample-result",
    *,
    published: str | None = None,
    extra_paper_sec3: str = "",
    extra_paper_other: str = "",
    paper_override: str | None = None,
    extra_readme_text: str = "",
    claims_yaml: str | None = None,
    artifacts_yaml: str = "",
    extra_files: dict[str, bytes | str] | None = None,
) -> Path:
    if published is None:
        published = verify.MIN_PUBLISHED_DATE.isoformat()

    disc_dir = repo_root / "discoveries" / slug
    (disc_dir / "verification").mkdir(parents=True, exist_ok=True)

    if extra_files:
        for rel_path, content in extra_files.items():
            target = disc_dir / rel_path
            target.parent.mkdir(parents=True, exist_ok=True)
            if isinstance(content, bytes):
                target.write_bytes(content)
            else:
                target.write_text(content, encoding="utf-8")

    (disc_dir / "README.md").write_text(
        f"# Sample Result\n\nSummary text.\n{extra_readme_text}\n",
        encoding="utf-8",
    )
    if claims_yaml is None:
        claims_yaml = (
            "claims:\n"
            "  - id: T1\n"
            "    kind: theorem\n"
            "    statement: 'First claim.'\n"
            "    paper_anchor: '#t1'\n"
            "    evidence:\n"
            "      - method: analytical-proof\n"
        )

    if paper_override is not None:
        paper_text = paper_override
    else:
        sec3_blocks = []
        for aid, heading in (
            ("t1", "Theorem 1"),
            ("c1", "Construction One"),
            ("q1", "Conjecture One"),
            ("m1", "Measurement One"),
        ):
            if f"#{aid}" in claims_yaml or f"'{aid}'" in claims_yaml or f'"{aid}"' in claims_yaml or f": {aid}" in claims_yaml:
                sec3_blocks.append(f'<a id="{aid}"></a>\n### {heading}\n\nDetails.\n')
        if not sec3_blocks:
            sec3_blocks.append('<a id="t1"></a>\n### Theorem 1\n\nStatement.\n')
        paper_text = (
            "# Sample Result\n\n"
            "## Abstract\n\nAbstract.\n\n"
            "## 1. Introduction\n\nContext.\n\n"
            "## 2. Setup\n\nNotation.\n\n"
            "## 3. Main Results\n\n"
            + "\n".join(sec3_blocks)
            + f"{extra_paper_sec3}\n\n"
            "## 4. Method and Evidence\n\nProof details.\n"
            f"{extra_paper_other}\n"
        )
    (disc_dir / "paper.md").write_text(paper_text, encoding="utf-8")
    (disc_dir / "verification" / "README.md").write_text(
        "# Verification\n\nRun checks.\n",
        encoding="utf-8",
    )

    yaml_text = (
        f"id: {slug}\n"
        "title: 'Sample Result'\n"
        "version: '1.0.0'\n"
        f"published: {published}\n"
        "status: active\n"
        "category: research-result\n"
        "fields:\n"
        "  - combinatorics\n"
        "review_status: internally-reviewed\n"
        "summary: 'Short summary.'\n"
        f"{claims_yaml}"
        f"{artifacts_yaml}"
    )
    (disc_dir / "discovery.yaml").write_text(yaml_text, encoding="utf-8")
    return disc_dir


class TestVerifyTool(unittest.TestCase):
    def test_valid_discovery_schema_only_publish_and_aggregate_outcomes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            claims = (
                "claims:\n"
                "  - id: C1\n"
                "    kind: construction\n"
                "    statement: 'Exact check passes.'\n"
                "    paper_anchor: '#c1'\n"
                "    evidence:\n"
                "      - method: exact-computation\n"
                "        command: ['python3', 'verification/check.py']\n"
                "        expected:\n"
                "          stdout_exact: 'EXACT OK'\n"
                "  - id: T1\n"
                "    kind: theorem\n"
                "    statement: 'Analytical proof with auxiliary check.'\n"
                "    paper_anchor: '#t1'\n"
                "    evidence:\n"
                "      - method: exact-computation\n"
                "        command: ['python3', 'verification/check.py']\n"
                "        expected:\n"
                "          stdout_exact: 'EXACT OK'\n"
                "      - method: analytical-proof\n"
                "  - id: Q1\n"
                "    kind: theorem\n"
                "    statement: 'Open conjecture.'\n"
                "    paper_anchor: '#q1'\n"
                "    evidence:\n"
                "      - method: conjecture\n"
                "  - id: M1\n"
                "    kind: measurement\n"
                "    statement: 'Empirical rerun.'\n"
                "    paper_anchor: '#m1'\n"
                "    evidence:\n"
                "      - method: empirical-evaluation\n"
                "        mode: rerun\n"
                "        command: ['python3', 'verification/bench.py']\n"
                "        expected:\n"
                "          json_assertions:\n"
                "            - key: 'metrics.score'\n"
                "              target: 0.95\n"
                "              tolerance: 0.02\n"
            )
            _create_fixture_discovery(
                root,
                claims_yaml=claims,
                extra_files={
                    "verification/check.py": "print('EXACT OK')\n",
                    "verification/bench.py": "import json; print(json.dumps({'metrics': {'score': 0.96}}))\n",
                },
            )

            schema_rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertTrue(schema_rep["ok"], schema_rep["errors"])
            self.assertTrue(all(r["outcome"] == "NOT RUN" for r in schema_rep["results"]))

            # --publish rejects --schema-only (NOT RUN)
            pub_schema_rep = verify.verify_discovery(
                root, "sample-result", schema_only=True, publish=True
            )
            self.assertFalse(pub_schema_rep["ok"])
            with redirect_stdout(StringIO()):
                rc_pub_schema = verify.main(
                    ["sample-result", "--schema-only", "--publish", "--repo-root", str(root)]
                )
            self.assertEqual(rc_pub_schema, 1)

            # Full run and --publish succeed (PASS + legitimate MANUAL REVIEW / CONJECTURE)
            full_rep = verify.verify_discovery(root, "sample-result", publish=True)
            self.assertTrue(full_rep["ok"], full_rep)
            agg = {c["claim"]: c["outcome"] for c in full_rep["claim_outcomes"]}
            self.assertEqual(agg["C1"], "PASS")
            # Multi-evidence claim T1: MANUAL REVIEW > PASS
            self.assertEqual(agg["T1"], "MANUAL REVIEW")
            self.assertEqual(agg["Q1"], "CONJECTURE")
            self.assertEqual(agg["M1"], "PASS")

            # --skip-empirical produces NOT RUN for M1; normal passes, --publish fails
            skipped_emp = verify.verify_discovery(root, "sample-result", skip_empirical=True)
            self.assertTrue(skipped_emp["ok"])
            emp_row = next(r for r in skipped_emp["results"] if r["claim"] == "M1")
            self.assertEqual(emp_row["outcome"], "NOT RUN")
            pub_skipped = verify.verify_discovery(
                root, "sample-result", skip_empirical=True, publish=True
            )
            self.assertFalse(pub_skipped["ok"])

    def test_aggregate_claim_outcome_precedence(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            claims = (
                "claims:\n"
                "  - id: T1\n"
                "    kind: theorem\n"
                "    statement: 'Multi-evidence claim.'\n"
                "    paper_anchor: '#t1'\n"
                "    evidence:\n"
                "      - method: conjecture\n"
                "      - method: analytical-proof\n"
                "      - method: exact-computation\n"
                "        command: ['python3', 'verification/fail.py']\n"
                "        expected:\n"
                "          stdout_exact: 'OK'\n"
            )
            _create_fixture_discovery(
                root,
                claims_yaml=claims,
                extra_files={"verification/fail.py": "print('NOPE')\n"},
            )
            rep = verify.verify_discovery(root, "sample-result")
            self.assertFalse(rep["ok"])
            agg = {c["claim"]: c["outcome"] for c in rep["claim_outcomes"]}
            self.assertEqual(agg["T1"], "FAIL")

    def test_prelaunch_published_date_fails(self) -> None:
        pre_launch_date = (verify.MIN_PUBLISHED_DATE - datetime.timedelta(days=1)).isoformat()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(root, published=pre_launch_date)
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertFalse(rep["ok"])
            self.assertTrue(
                any(verify.MIN_PUBLISHED_DATE.isoformat() in e for e in rep["errors"]),
                rep["errors"],
            )

    def test_local_filesystem_paths_fail_hygiene_across_all_text_files(self) -> None:
        bad_paths = (
            "/Users/researcher/project",
            "/home/runner/work/repo",
            r"C:\Users\alice\docs",
        )
        for bad_path in bad_paths:
            for rel_file in ("README.md", "paper.md", "verification/helper.py", "artifacts/note.txt"):
                with self.subTest(bad_path=bad_path, rel_file=rel_file):
                    with tempfile.TemporaryDirectory() as tmp:
                        root = Path(tmp)
                        extra_files = {
                            "verification/helper.py": "print('ok')\n",
                            "artifacts/note.txt": "clean note\n",
                        }
                        if rel_file == "verification/helper.py":
                            extra_files[rel_file] = f"PATH = {bad_path!r}\n"
                        elif rel_file == "artifacts/note.txt":
                            extra_files[rel_file] = f"source: {bad_path}\n"

                        disc_dir = _create_fixture_discovery(
                            root,
                            extra_readme_text=(
                                f"Path: {bad_path}" if rel_file == "README.md" else ""
                            ),
                            extra_paper_other=(
                                f"Path: {bad_path}" if rel_file == "paper.md" else ""
                            ),
                            extra_files=extra_files,
                        )
                        note_sha = hashlib.sha256((disc_dir / "artifacts/note.txt").read_bytes()).hexdigest()
                        (disc_dir / "discovery.yaml").write_text(
                            (disc_dir / "discovery.yaml").read_text(encoding="utf-8")
                            + "artifacts:\n"
                            + "  - path: artifacts/note.txt\n"
                            + "    description: 'Note'\n"
                            + "    origin: 'Generated'\n"
                            + "    license: MIT\n"
                            + f"    sha256: '{note_sha}'\n",
                            encoding="utf-8",
                        )
                        rep = verify.verify_discovery(root, "sample-result", schema_only=True)
                        self.assertFalse(rep["ok"])
                        self.assertTrue(
                            any("Public hygiene violation" in e for e in rep["errors"]),
                            rep["errors"],
                        )

    def test_anchor_section3_comments_fences_and_uniqueness(self) -> None:
        # Anchor only in HTML comment -> fail
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                paper_override=(
                    "# Title\n\n## 3. Main Results\n\n"
                    '<!-- <a id="t1"></a> -->\n\n'
                    "## 4. Method\n\nText.\n"
                ),
            )
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("paper_anchor" in e for e in rep["errors"]), rep["errors"])

        # Anchor only in fenced code block -> fail
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                paper_override=(
                    "# Title\n\n## 3. Main Results\n\n"
                    "```markdown\n<a id=\"t1\"></a>\n```\n\n"
                    "## 4. Method\n\nText.\n"
                ),
            )
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("paper_anchor" in e for e in rep["errors"]), rep["errors"])

        # Anchor only in Section 4 (outside Section 3) -> fail
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                paper_override=(
                    "# Title\n\n## 3. Main Results\n\nNothing here.\n\n"
                    '## 4. Method\n\n<a id="t1"></a>\n'
                ),
            )
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("paper_anchor" in e for e in rep["errors"]), rep["errors"])

        # Duplicate anchor definition in Section 3 -> fail
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                extra_paper_sec3='<a id="t1"></a>\n',
            )
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("Duplicate anchor" in e for e in rep["errors"]), rep["errors"])

        # Duplicate paper_anchor across two claims in discovery.yaml -> fail
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dup_claims = (
                "claims:\n"
                "  - id: T1\n"
                "    kind: theorem\n"
                "    statement: 'First claim.'\n"
                "    paper_anchor: '#t1'\n"
                "    evidence:\n"
                "      - method: analytical-proof\n"
                "  - id: T2\n"
                "    kind: theorem\n"
                "    statement: 'Second claim reusing anchor.'\n"
                "    paper_anchor: '#t1'\n"
                "    evidence:\n"
                "      - method: analytical-proof\n"
            )
            _create_fixture_discovery(root, claims_yaml=dup_claims)
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("1-to-1" in e for e in rep["errors"]), rep["errors"])

    def test_artifact_inventory_undeclared_and_sha256_validation(self) -> None:
        payload = b"deterministic-witness-payload\n"
        good_sha = hashlib.sha256(payload).hexdigest()
        bad_sha = "0" * 64

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                extra_files={"artifacts/data.txt": payload},
                artifacts_yaml=(
                    "artifacts:\n"
                    "  - path: artifacts/data.txt\n"
                    "    description: 'Witness data'\n"
                    "    origin: 'Generated'\n"
                    "    license: MIT\n"
                    f"    sha256: '{good_sha}'\n"
                ),
            )
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertTrue(rep["ok"], rep["errors"])

        # Undeclared file inside nested artifacts/ fails even when artifacts: block is omitted
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                extra_files={"artifacts/nested/undeclared.bin": b"\x00\x01\x02"},
            )
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("Undeclared file in artifacts/" in e for e in rep["errors"]), rep["errors"])

        # SHA-256 mismatch fails
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                extra_files={"artifacts/data.txt": payload},
                artifacts_yaml=(
                    "artifacts:\n"
                    "  - path: artifacts/data.txt\n"
                    "    description: 'Witness data'\n"
                    "    origin: 'Generated'\n"
                    "    license: MIT\n"
                    f"    sha256: '{bad_sha}'\n"
                ),
            )
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("sha256 mismatch" in e for e in rep["errors"]))

    def test_exact_computation_and_empirical_strict_expectations(self) -> None:
        # Missing expected on exact-computation fails schema
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                claims_yaml=(
                    "claims:\n"
                    "  - id: C1\n"
                    "    kind: construction\n"
                    "    statement: 'Missing expected.'\n"
                    "    paper_anchor: '#c1'\n"
                    "    evidence:\n"
                    "      - method: exact-computation\n"
                    "        command: ['python3', 'verification/noop.py']\n"
                ),
                extra_files={"verification/noop.py": "pass\n"},
            )
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("expected" in e for e in rep["errors"]), rep["errors"])

        # Command-less empirical-evaluation fails schema
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                claims_yaml=(
                    "claims:\n"
                    "  - id: M1\n"
                    "    kind: measurement\n"
                    "    statement: 'Missing command.'\n"
                    "    paper_anchor: '#m1'\n"
                    "    evidence:\n"
                    "      - method: empirical-evaluation\n"
                    "        mode: rerun\n"
                    "        expected:\n"
                    "          stdout_exact: 'OK'\n"
                ),
            )
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("command" in e for e in rep["errors"]), rep["errors"])

        # Loose substring does NOT satisfy stdout_exact or stdout_lines
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                claims_yaml=(
                    "claims:\n"
                    "  - id: C1\n"
                    "    kind: construction\n"
                    "    statement: 'Exact line/full match required.'\n"
                    "    paper_anchor: '#c1'\n"
                    "    evidence:\n"
                    "      - method: exact-computation\n"
                    "        command: ['python3', 'verification/check.py']\n"
                    "        expected:\n"
                    "          stdout_exact: 'EXACT OK'\n"
                ),
                extra_files={"verification/check.py": "print('noise EXACT OK trailing')\n"},
            )
            rep = verify.verify_discovery(root, "sample-result")
            self.assertFalse(rep["ok"])
            self.assertEqual(rep["results"][0]["outcome"], "FAIL")

        # Empty script fails stdout_lines / json_assertions
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                claims_yaml=(
                    "claims:\n"
                    "  - id: C1\n"
                    "    kind: construction\n"
                    "    statement: 'Empty script must fail.'\n"
                    "    paper_anchor: '#c1'\n"
                    "    evidence:\n"
                    "      - method: exact-computation\n"
                    "        command: ['python3', 'verification/empty.py']\n"
                    "        expected:\n"
                    "          stdout_lines: ['VERIFIED']\n"
                ),
                extra_files={"verification/empty.py": "pass\n"},
            )
            rep = verify.verify_discovery(root, "sample-result")
            self.assertFalse(rep["ok"])

        # stdout_lines + stdout_regex + json_assertions (including bool vs int strictness)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                claims_yaml=(
                    "claims:\n"
                    "  - id: C1\n"
                    "    kind: construction\n"
                    "    statement: 'JSON exact assertions.'\n"
                    "    paper_anchor: '#c1'\n"
                    "    evidence:\n"
                    "      - method: exact-computation\n"
                    "        command: ['python3', 'verification/json_ok.py']\n"
                    "        expected:\n"
                    "          stdout_regex: '\"count\":\\s*12'\n"
                    "          json_assertions:\n"
                    "            - key: 'count'\n"
                    "              equals: 12\n"
                    "            - key: 'verified'\n"
                    "              equals: true\n"
                ),
                extra_files={
                    "verification/json_ok.py": "import json; print(json.dumps({'count': 12, 'verified': True}))\n"
                },
            )
            rep = verify.verify_discovery(root, "sample-result")
            self.assertTrue(rep["ok"], rep)

        # archived-recompute missing input_artifacts fails; undeclared input_artifacts fails; declared passes
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                claims_yaml=(
                    "claims:\n"
                    "  - id: M1\n"
                    "    kind: measurement\n"
                    "    statement: 'Archived recompute missing input_artifacts.'\n"
                    "    paper_anchor: '#m1'\n"
                    "    evidence:\n"
                    "      - method: empirical-evaluation\n"
                    "        mode: archived-recompute\n"
                    "        command: ['python3', 'verification/recompute.py']\n"
                    "        expected:\n"
                    "          stdout_exact: 'OK'\n"
                ),
                extra_files={"verification/recompute.py": "print('OK')\n"},
            )
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("input_artifacts" in e for e in rep["errors"]), rep["errors"])

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            table = b'{"mean": 1.25}\n'
            table_sha = hashlib.sha256(table).hexdigest()
            _create_fixture_discovery(
                root,
                claims_yaml=(
                    "claims:\n"
                    "  - id: M1\n"
                    "    kind: measurement\n"
                    "    statement: 'Archived recompute with verified artifact.'\n"
                    "    paper_anchor: '#m1'\n"
                    "    evidence:\n"
                    "      - method: empirical-evaluation\n"
                    "        mode: archived-recompute\n"
                    "        input_artifacts:\n"
                    "          - artifacts/table.json\n"
                    "        command: ['python3', 'verification/recompute.py']\n"
                    "        expected:\n"
                    "          json_assertions:\n"
                    "            - key: 'mean'\n"
                    "              target: 1.25\n"
                    "              tolerance: 0.001\n"
                ),
                artifacts_yaml=(
                    "artifacts:\n"
                    "  - path: artifacts/table.json\n"
                    "    description: 'Archived results'\n"
                    "    origin: 'Measured'\n"
                    "    license: MIT\n"
                    f"    sha256: '{table_sha}'\n"
                ),
                extra_files={
                    "artifacts/table.json": table,
                    "verification/recompute.py": "from pathlib import Path; print(Path('artifacts/table.json').read_text())\n",
                },
            )
            rep = verify.verify_discovery(root, "sample-result", publish=True)
            self.assertTrue(rep["ok"], rep)

    def test_lean_axiom_policy_multiline_sig_prop_and_module_audit(self) -> None:
        # Multiline signature with universe params + valid axioms
        multiline_stdout = (
            "@Demo.thm.{u, v} :\n"
            "  ∀ {α : Type u} (n : Nat),\n"
            "    n + 0 = n\n"
            "'Demo.thm' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "SCIDIS_AUDIT_IS_PROP=true\n"
            "SCIDIS_AUDIT_MODULE=Demo.Sub\n"
        )
        ok, sig, axioms, err = verify.parse_lean_audit_output(
            multiline_stdout,
            "",
            "Demo.thm",
            expected_target="Demo",
            require_audit_metadata=True,
        )
        self.assertTrue(ok, err)
        self.assertEqual(sig, "∀ {α : Type u} (n : Nat), n + 0 = n")
        self.assertEqual(axioms, ["propext", "Classical.choice", "Quot.sound"])

        # Missing/empty signature fails
        no_sig_stdout = (
            "'Demo.pure' does not depend on any axioms\n"
        )
        ok, _, _, err = verify.parse_lean_audit_output(no_sig_stdout, "", "Demo.pure")
        self.assertFalse(ok)
        self.assertIn("signature", (err or "").lower())

        # Non-Prop fails
        non_prop_stdout = (
            "@Demo.val : Nat\n"
            "'Demo.val' does not depend on any axioms\n"
            "SCIDIS_AUDIT_IS_PROP=false\n"
            "SCIDIS_AUDIT_MODULE=Demo\n"
        )
        ok, _, _, err = verify.parse_lean_audit_output(
            non_prop_stdout, "", "Demo.val", expected_target="Demo", require_audit_metadata=True
        )
        self.assertFalse(ok)
        self.assertIn("proposition", (err or "").lower())

        # External module theorem fails
        ext_mod_stdout = (
            "@Nat.add_comm : ∀ (n m : Nat), n + m = m + n\n"
            "'Nat.add_comm' depends on axioms: [propext]\n"
            "SCIDIS_AUDIT_IS_PROP=true\n"
            "SCIDIS_AUDIT_MODULE=Init.Data.Nat.Basic\n"
        )
        ok, _, _, err = verify.parse_lean_audit_output(
            ext_mod_stdout, "", "Nat.add_comm", expected_target="Demo", require_audit_metadata=True
        )
        self.assertFalse(ok)
        self.assertIn("not in target", (err or "").lower())

        # Forbidden axioms unconditionally rejected (sorryAx, Lean.ofReduceBool, Lean.trustCompiler, nativeDecide)
        for bad_ax in (
            "sorryAx",
            "Lean.ofReduceBool",
            "Lean.trustCompiler",
            "Demo._nativeDecide_1",
            "Demo.thm.nativeDecide_2",
        ):
            with self.subTest(bad_ax=bad_ax):
                ax_stdout = (
                    "@Demo.bad : True\n"
                    f"'Demo.bad' depends on axioms: [propext, {bad_ax}]\n"
                )
                ok, _, _, err = verify.parse_lean_audit_output(ax_stdout, "", "Demo.bad")
                self.assertFalse(ok)
                self.assertIn(bad_ax, err or "")

                # Even overriding allowed_axioms in policy is rejected
                ok_override, _, _, err_override = verify.parse_lean_audit_output(
                    ax_stdout, "", "Demo.bad", allowed_axioms=["propext", bad_ax]
                )
                self.assertFalse(ok_override)
                self.assertIn(bad_ax, err_override or "")

        # Schema rejects custom allowed_axioms override
        for bad_policy_ax in ("MyCustomAxiom", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "_nativeDecide_1"):
            with self.subTest(bad_policy_ax=bad_policy_ax):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _create_fixture_discovery(
                        root,
                        claims_yaml=(
                            "claims:\n"
                            "  - id: T1\n"
                            "    kind: theorem\n"
                            "    statement: 'Custom axiom override must fail.'\n"
                            "    paper_anchor: '#t1'\n"
                            "    evidence:\n"
                            "      - method: lean-formalized\n"
                            "        workspace: root\n"
                            "        target: Demo\n"
                            "        declaration: Demo.thm\n"
                            f"        allowed_axioms: ['propext', '{bad_policy_ax}']\n"
                        ),
                    )
                    rep = verify.verify_discovery(root, "sample-result", schema_only=True)
                    self.assertFalse(rep["ok"])
                    self.assertTrue(any("allowed_axioms" in e for e in rep["errors"]), rep["errors"])

    def test_local_lean_pins_and_sorry_warnings(self) -> None:
        lean_claims = (
            "claims:\n"
            "  - id: T1\n"
            "    kind: theorem\n"
            "    statement: 'Local Lean theorem.'\n"
            "    paper_anchor: '#t1'\n"
            "    evidence:\n"
            "      - method: lean-formalized\n"
            "        workspace: local\n"
            "        target: LocalDemo\n"
            "        declaration: LocalDemo.thm\n"
        )
        # Missing lake-manifest.json when lakefile has require -> fail
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                claims_yaml=lean_claims,
                extra_files={
                    "verification/lean/lean-toolchain": "leanprover/lean4:v4.36.0\n",
                    "verification/lean/lakefile.toml": 'name = "local-demo"\n[[require]]\nname = "mathlib"\n',
                },
            )
            rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertFalse(rep["ok"])
            self.assertTrue(any("lake-manifest.json" in e for e in rep["errors"]), rep["errors"])

        # With pinned lean-toolchain, lakefile.toml, and lake-manifest.json -> schema passes
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(
                root,
                claims_yaml=lean_claims,
                extra_files={
                    "verification/lean/lean-toolchain": "leanprover/lean4:v4.36.0\n",
                    "verification/lean/lakefile.toml": 'name = "local-demo"\n[[require]]\nname = "mathlib"\n',
                    "verification/lean/lake-manifest.json": '{"version": "1.1.0", "packages": [{"name": "mathlib", "rev": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"}]}\n',
                },
            )
            schema_rep = verify.verify_discovery(root, "sample-result", schema_only=True)
            self.assertTrue(schema_rep["ok"], schema_rep["errors"])

            # Mock lake build emitting a backtick sorry warning (Lean 4.36 style)
            build_proc = mock.Mock(
                returncode=0,
                stdout="",
                stderr="warning: LocalDemo/Helper.lean:12:0: declaration uses `sorry`\n",
            )
            audit_proc = mock.Mock(
                returncode=0,
                stdout=(
                    "@LocalDemo.thm : True\n"
                    "'LocalDemo.thm' depends on axioms: [propext]\n"
                    "SCIDIS_AUDIT_IS_PROP=true\n"
                    "SCIDIS_AUDIT_MODULE=LocalDemo.Main\n"
                ),
                stderr="",
            )
            with mock.patch("verify.shutil.which", return_value="/usr/local/bin/lake"), mock.patch(
                "verify.subprocess.run", side_effect=[build_proc, audit_proc]
            ):
                dev_rep = verify.verify_discovery(root, "sample-result", publish=False)
                self.assertTrue(dev_rep["ok"], dev_rep)
                self.assertTrue(dev_rep["warnings"])
                self.assertIn("sorry", dev_rep["results"][0]["details"])

            with mock.patch("verify.shutil.which", return_value="/usr/local/bin/lake"), mock.patch(
                "verify.subprocess.run", side_effect=[build_proc]
            ):
                pub_rep = verify.verify_discovery(root, "sample-result", publish=True)
                self.assertFalse(pub_rep["ok"])
                self.assertEqual(pub_rep["results"][0]["outcome"], "FAIL")

            # Missing lake executable: NOT RUN in default mode, FAIL in --publish mode
            with mock.patch("verify.shutil.which", return_value=None):
                no_lake_dev = verify.verify_discovery(root, "sample-result", publish=False)
                self.assertTrue(no_lake_dev["ok"], no_lake_dev)
                self.assertEqual(no_lake_dev["results"][0]["outcome"], "NOT RUN")

                no_lake_pub = verify.verify_discovery(root, "sample-result", publish=True)
                self.assertFalse(no_lake_pub["ok"])
                self.assertEqual(no_lake_pub["results"][0]["outcome"], "FAIL")

    def test_cli_json_output(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _create_fixture_discovery(root)
            buf = StringIO()
            with redirect_stdout(buf):
                rc = verify.main(["sample-result", "--schema-only", "--json", "--repo-root", str(root)])
            self.assertEqual(rc, 0)
            parsed = json.loads(buf.getvalue())
            self.assertTrue(parsed["ok"])
            self.assertEqual(parsed["discoveries"][0]["slug"], "sample-result")
            self.assertEqual(parsed["discoveries"][0]["claim_outcomes"][0]["claim"], "T1")


class TestGenerateCatalog(unittest.TestCase):
    def test_empty_and_populated_catalog_check_escaping_and_validation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "discoveries").mkdir()

            # Empty repo generates cleanly and passes --check
            self.assertEqual(generate_catalog.main(["--repo-root", str(root)]), 0)
            self.assertEqual(generate_catalog.main(["--check", "--repo-root", str(root)]), 0)
            empty_cat = json.loads((root / "catalog.json").read_text(encoding="utf-8"))
            self.assertEqual(empty_cat["count"], 0)
            self.assertEqual(empty_cat["discoveries"], [])

            # Adding a discovery makes --check fail until regenerated
            disc_dir = _create_fixture_discovery(root, slug="alpha-lemma")
            # Put pipe and newline in title to test Markdown table escaping
            yaml_path = disc_dir / "discovery.yaml"
            yaml_path.write_text(
                yaml_path.read_text(encoding="utf-8").replace(
                    "title: 'Sample Result'",
                    'title: "Alpha | Lemma\\nPart 2"',
                ),
                encoding="utf-8",
            )
            self.assertEqual(generate_catalog.main(["--check", "--repo-root", str(root)]), 1)

            self.assertEqual(generate_catalog.main(["--repo-root", str(root)]), 0)
            self.assertEqual(generate_catalog.main(["--check", "--repo-root", str(root)]), 0)
            cat = json.loads((root / "catalog.json").read_text(encoding="utf-8"))
            self.assertEqual(cat["count"], 1)
            self.assertEqual(cat["discoveries"][0]["id"], "alpha-lemma")
            contents = (root / "CONTENTS.md").read_text(encoding="utf-8")
            self.assertIn("## By Field", contents)
            self.assertIn("## By Evidence Method", contents)
            self.assertIn("## By Publication Date", contents)
            self.assertIn("alpha-lemma", contents)
            self.assertIn("Alpha \\| Lemma Part 2", contents)

            # Schema validation failure stops catalog generation
            (disc_dir / "verification" / "README.md").unlink()
            with self.assertRaises(ValueError):
                generate_catalog.load_discoveries(root)
            self.assertEqual(generate_catalog.main(["--repo-root", str(root)]), 1)

    def test_native_card_validation(self) -> None:
        valid_card = {
            "schema": "scidis-card-v1",
            "title": "Short Title",
            "topic": "Math / Proof",
            "field": "Mathematics",
            "lead": "One-sentence summary.",
            "metrics": [{"value": "2x", "label": "Speedup"}],
            "result": "What was established.",
            "change": "What changed vs. prior work.",
            "evidence": "Verified by Lean 4.",
        }
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            disc_native = _create_fixture_discovery(root, slug="native-item")
            card_path = disc_native / "card.json"

            # Valid card without importance passes schema-only, fails --publish
            card_path.write_text(json.dumps(valid_card), encoding="utf-8")
            _, errs = verify.validate_discovery_schema(disc_native, "native-item")
            self.assertEqual(errs, [])
            _, pub_errs = verify.validate_discovery_schema(
                disc_native, "native-item", require_importance=True
            )
            self.assertTrue(any("importance" in e for e in pub_errs))

            # Valid card with importance passes --publish schema validation
            card_with_imp = {
                **valid_card,
                "importance": {"scientific": "Question-level advance"},
            }
            card_path.write_text(json.dumps(card_with_imp), encoding="utf-8")
            self.assertEqual(
                verify.validate_discovery_schema(
                    disc_native, "native-item", require_importance=True
                )[1],
                [],
            )

            # Malformed cards fail closed
            bad_cases = [
                "{not json",
                json.dumps({**valid_card, "schema": "other"}),
                json.dumps({**valid_card, "lead": "   "}),
                json.dumps({**valid_card, "metrics": [{"value": "1", "label": "a"}] * 4}),
                json.dumps({**valid_card, "metrics": [{"value": "1", "label": ""}]}),
                json.dumps({**valid_card, "importance": {}}),
                json.dumps({**valid_card, "importance": {"overall": "Gold"}}),
                json.dumps({**valid_card, "importance": {"scientific": "  "}}),
            ]
            for payload in bad_cases:
                card_path.write_text(payload, encoding="utf-8")
                _, errs = verify.validate_discovery_schema(disc_native, "native-item")
                self.assertTrue(any("card.json" in e for e in errs), payload)


if __name__ == "__main__":
    unittest.main()
