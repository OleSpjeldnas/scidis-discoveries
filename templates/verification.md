# Verification

Verification instructions and check inventory for `<slug>`.

## Run

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py <slug>
```

To run the underlying native verification directly without the wrapper:

```bash
# Example for a shared-workspace Lean target (from repository root):
lake build <TargetLibrary>
lake env lean --stdin <<'EOF'
import <TargetLibrary>
#check @<DeclarationName>
#print axioms <DeclarationName>
EOF

# Example for an exact-computation or empirical script (from discoveries/<slug>/):
python3 verification/check.py
```

## Requirements

- Python 3.10+ with `PyYAML` (for `tools/verify.py`)
- Lean 4 (`leanprover/lean4:v4.36.0`) and `lake` (for `lean-formalized` claims; see root `lean-toolchain` and `lakefile.toml`)
- [List any additional Python/system packages or hardware requirements here]

## What is checked

| Claim ID | Method | Target / Command | Expected Outcome |
| :--- | :--- | :--- | :--- |
| `T1` | `lean-formalized` | `<TargetLibrary>` (`<DeclarationName>`) | `PASS` (no `sorryAx`; standard axioms only) |
| `C1` | `exact-computation` | `python3 verification/check.py` | `PASS` (exit code 0) |

## How to inspect the evidence

- **Formal statement audit**: Compare the `#check @<DeclarationName>` type signature printed by `tools/verify.py` (or `lake env lean`) against the prose statement of `T1` in `../paper.md`.
- **Axiom audit**: Confirm `#print axioms <DeclarationName>` lists only `[propext, Classical.choice, Quot.sound]` (or a subset thereof).
- **Script & artifact inspection**: Review `verification/` scripts and verify any large data files in `../artifacts/` against the SHA-256 digests in `../discovery.yaml`.

## Scope and limitations

- [Explain what the automated checks cover and what still relies on human review (e.g., statement-to-prose correspondence, coverage arguments for finite checks, or analytical lemmas).]
