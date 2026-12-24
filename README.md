# scidis Discoveries

This repository publishes verified mathematical, algorithmic, and scientific discoveries from scidis (Scientific Discovery Machine), starting `2026-12-17`. Every published entry pairs a readable extended abstract and full manuscript with machine-readable claim metadata and executable verification recipes.

## 1. What scidis publishes

Each entry under `discoveries/<slug>/` is a self-contained record of a concrete research output—such as a theorem, algorithm, explicit construction, quantitative measurement, or documented negative result. Rather than publishing prose summaries alone, scidis attaches claim-level evidence and reproducible checks so any reader can inspect both what is claimed and how tightly it is verified.

Entries fall into two categories:

- **Research Result** (`research-result`): a novel theorem, algorithm, construction, or empirical/exact finding accompanied by a full manuscript and verification suite.
- **Technical Note** (`technical-note`): a focused lemma, counterexample, formalization artifact, or negative result of independent interest.

## 2. Selected discoveries

| Discovery | Field | Headline Result | Evidence |
| --- | --- | --- | --- |
| [Balla odd-reciprocal counterexample](discoveries/balla-odd-reciprocal-counterexample/README.md) | Combinatorics | Infinite family of equiangular lines from $W(2^{2m+1})$ refuting Balla's odd-reciprocal conjecture ($4/3$ asymptotic ratio). | Lean-formalized + Analytical proof |
| [MR grid codes ($h=2$) field size](discoveries/mr-grid-h2-single-exponential/README.md) | Coding theory | Single-exponential field-size upper bound $q(n,n,1,1,2) \le 2^{32n}$, improving $n^{O(n)}$ to $2^{\Theta(n)}$. | Lean-formalized + Analytical proof |
| [Kautz–Singleton DD threshold](discoveries/kautz-singleton-dd-threshold/README.md) | Coding theory | Explicit Kautz–Singleton group-testing design matches the random-design Definite Defectives constant. | Lean-formalized + Analytical proof |
| [Inverse-free $\mathcal{C}_3$ Clifford tester](discoveries/c3-inverse-free-choi-tester/README.md) | Quantum information science | Forward-only, one-sided-error $O(1/\varepsilon)$ property tester for the third level of the qubit Clifford hierarchy. | Lean-formalized + Analytical proof |
| [Single-head attention circuit lower bound](discoveries/single-head-attention-circuit-lower-bound/README.md) | Theoretical computer science | Exact $\{+,-,\times,/,\exp,\ln\}$ circuit lower bound $N^{\omega_{\mathbb{R}}(1,a,1)-\varepsilon}$ for single-head rectangular attention. | Lean-formalized |
| [Binary locally dense code recognition](discoveries/binary-locally-dense-code-pi2-complete/README.md) | Coding theory | Recognizing binary $\alpha$-locally dense codes is $\Pi_2^p$-complete for every rational $\alpha \in (1/2, 1)$. | Analytical proof + Exact computation |

## 3. Browse the collection

- **[CONTENTS.md](CONTENTS.md)** — Human-readable index grouped by field, evidence method, and publication date.
- **[catalog.json](catalog.json)** — Machine-readable catalog of all published discoveries and their claims.

Both files are generated deterministically from `discoveries/*/discovery.yaml` using `python3 tools/generate_catalog.py`.

## 4. How to read a discovery

Every entry lives in `discoveries/<slug>/` and contains four required files plus an optional `artifacts/` directory:

```text
discoveries/<slug>/
├── README.md              # 350–600 word extended abstract and claim summary
├── paper.md               # Full 7-section manuscript with numbered claim anchors
├── discovery.yaml         # Structured metadata, claim list, and evidence specs
├── verification/
│   └── README.md          # Reproducibility instructions, dependencies, and scope
└── artifacts/             # Optional supporting data, tables, or checkpoints (SHA-256 checked)
```

Inside `discovery.yaml` and `paper.md`, individual claims carry stable identifiers such as `T1` (theorem), `C1` (construction or algorithm), `M1` (measurement), or `N1` (negative result). Each claim maps 1-to-1 to an anchor in `paper.md` and declares one or more evidence items so readers can distinguish machine-checked theorems from analytical arguments or empirical benchmarks within the same paper.

## 5. How to verify any result

You can run the uniform verification tool against a single discovery or the entire repository:

```bash
# Verify a single discovery (schema, hygiene, anchors, checksums, and checks)
python3 tools/verify.py <slug>

# Validate metadata, file structure, paper anchors, and SHA-256 checksums without running Lean/Python
python3 tools/verify.py <slug> --schema-only

# Verify all published discoveries (use --publish for strict publication gate)
python3 tools/verify.py --all --publish
```

Requirements for the uniform CLI are Python 3 and `PyYAML`. Depending on the discovery, full execution may also require Lean 4 (`elan` / `lake`) or domain-specific Python packages documented in `discoveries/<slug>/verification/README.md`.

You can also inspect and run each evidence artifact natively without the wrapper:

- **Lean 4 formalizations**:
  ```bash
  # From the repository root (for shared-workspace entries) or discoveries/<slug>/verification/lean
  lake build <TargetLibrary>
  lake env lean --stdin <<'EOF'
  import <TargetLibrary>
  #check @<DeclarationName>
  #print axioms <DeclarationName>
  EOF
  ```
- **Exact computations and empirical scripts**:
  Run the exact command recorded in `discoveries/<slug>/verification/README.md` or `discovery.yaml` directly from the discovery directory.
- **Analytical proofs**:
  Read the corresponding section in `discoveries/<slug>/paper.md` (located via `paper_anchor` in `discovery.yaml`) alongside any auxiliary symbolic or numerical sanity checks.

## 6. What verification means

Every claim in `discovery.yaml` carries one or more evidence labels describing how it is supported:

| Evidence label | Meaning |
| :--- | :--- |
| `lean-formalized` | Statement and proof are checked by the Lean 4 kernel against a pinned Mathlib revision. |
| `analytical-proof` | Mathematical proof presented in `paper.md` for human reading and peer scrutiny. |
| `exact-computation` | Deterministic finite check or exact symbolic/combinatorial computation run by script. |
| `empirical-evaluation` | Quantitative experiment or benchmark (`mode: rerun` or `mode: archived-recompute`). |
| `conjecture` | Open mathematical or scientific statement recorded explicitly as unproved. |

When `tools/verify.py` executes, it reports one of five per-claim outcomes:

- **`PASS`**: All automated checks for the evidence item succeeded (including Lean build and axiom audit, or script exit status and expected output match).
- **`FAIL`**: A required file, metadata rule, paper anchor, SHA-256 checksum, build, axiom audit, or verification script failed.
- **`MANUAL REVIEW`**: The claim relies on an `analytical-proof` whose validity rests on human mathematical review (any optional auxiliary check script ran without error).
- **`NOT RUN`**: Execution was skipped (for example `--schema-only`, `--skip-empirical`, or missing local `lake` toolchain). Rejected by `--publish`.
- **`CONJECTURE`**: The claim is explicitly declared as an unproved conjecture.

### Trust assumptions

Verification reduces trust boundaries, but does not eliminate them:

1. **Lean kernel and axioms**: A `lean-formalized` `PASS` means the declaration compiles under Lean `v4.36.0` and `tools/verify.py` confirmed via `#print axioms` that it uses no `sorryAx`, compiler-trust/native-decision axioms, or custom axioms, and only a declared subset of the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). It trusts the Lean 4 kernel and Mathlib definitions.
2. **Statement-to-prose correspondence**: Lean verifies that a formal type signature is inhabited, not that the formal definitions match the informal concepts in `paper.md`. `tools/verify.py` prints the formal `#check` type signature so reviewers can audit correspondence directly.
3. **Coverage of finite checks**: An `exact-computation` verifies only the tested domain or instances; generalizing from finite computation to an infinite family requires an analytical coverage argument in `paper.md`.
4. **Empirical evaluations**: `mode: rerun` reproduces measurements live; `mode: archived-recompute` recomputes summary statistics from archived artifacts whose checksums are verified against `discovery.yaml`.

## 7. How the research was conducted

The results in this repository are developed through structured collaboration between AI research systems and human researchers, with the exact verification and review provenance documented per entry rather than assumed uniformly across every claim:

- **Automated verification where declared**: Claims marked `lean-formalized`, `exact-computation`, or `empirical-evaluation` are checked via `tools/verify.py` (Lean 4 kernel compilation, statement/module/axiom auditing, deterministic output assertions, and SHA-256 artifact verification).
- **Internal review**: Internal review (`review_status: internally-reviewed`) is recorded only when documented internal review was actually performed; entries without documented review use `review_status: unreviewed`. Every published entry explicitly discloses its verification boundaries, assumptions, unproved conjectures, and negative or partial outcomes.
- **External reproduction and peer review**: External reproduction (`externally-reproduced`) and formal peer review (`peer-reviewed`) are recorded separately via `review_status` in `discovery.yaml` only when actually performed.

## 8. Corrections, citation, and reuse

- **Corrections and version history**: All releases, newly added discoveries, errata, superseding links, and retractions are tracked in [HISTORY.md](HISTORY.md) and reflected in each discovery's `status` (`active`, `corrected`, `superseded`, `retracted`) and `version`.
- **Reporting issues**: If you spot a mathematical gap, definition mismatch, reproduction failure, or metadata error, please open an issue referencing the discovery slug and claim ID (e.g., `T1`).
- **Citation**: Repository-level citation metadata is in [CITATION.cff](CITATION.cff). Individual discoveries include a ready-to-use BibTeX snippet in their `README.md`.
- **Licensing**: Code, verification scripts, and tooling in this repository are licensed under the MIT License ([LICENSE](LICENSE)). Written manuscripts (`README.md` and `paper.md` inside each discovery) are licensed under [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/), unless an artifact entry in `discovery.yaml` explicitly specifies a different upstream license.
