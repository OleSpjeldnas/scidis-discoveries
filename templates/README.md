# [Discovery Title]

[Field(s)] · [Research Result | Technical Note] · [2026-12-17] · [v1.0.0]

> [One-to-two sentence summary stating the exact problem addressed, the main result established, and the strongest evidence backing it.]

## Why this matters

[Briefly explain the scientific, mathematical, or engineering context in plain, precise terms. Identify the concrete bottleneck or open question in prior work, why existing approaches fall short, and who benefits from resolving it. Avoid overclaiming beyond what the main claims actually prove or measure.]

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | [Concise prose statement matching `discovery.yaml` and `paper.md`.] | `lean-formalized` | `PASS` (axiom-audited) |
| `C1` | [Optional second claim, e.g., explicit construction or algorithm.] | `exact-computation` | `PASS` |
| `M1` | [Optional quantitative or empirical claim, if applicable.] | `empirical-evaluation` | `PASS` (`rerun`) |

## How it works

[Explain the core mechanism, proof idea, or algorithmic insight in two or three concise paragraphs. Focus on intuition and the key structural step that separates this solution from straightforward baselines. Point readers to the relevant sections of `paper.md` for full derivations, boundary cases, and formal definitions.]

## Scope and limitations

[State clearly what this result does *not* establish. Spell out exact hypotheses, parameter regimes, asymptotic vs. finite-size gaps, unformalized steps, hardware or dataset assumptions, and any conditions under which the claim ceases to hold. Transparency about boundaries is essential for safe reuse.]

## Verify this result

Run the uniform verifier from the repository root:

```bash
python3 tools/verify.py <slug>
```

Or run the underlying native verification directly (see `verification/README.md` for prerequisites and environment details):

```bash
# Example for a shared-workspace Lean target:
lake build <TargetLibrary>
```

## Read further

- Full manuscript: [paper.md](paper.md)
- Claim metadata and evidence manifest: [discovery.yaml](discovery.yaml)
- Reproducibility instructions and check inventory: [verification/README.md](verification/README.md)

## Citation, provenance, and history

This discovery was developed through AI-assisted research and formalization and verified according to the declared `evidence` methods and `review_status` (`[internally-reviewed | externally-reproduced | peer-reviewed]`) in [discovery.yaml](discovery.yaml): automated formal/computational checks where declared, plus internal review, with external reproduction and peer review reported separately only when performed. It is released under [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/) for manuscript text and the repository MIT license for verification code.

```bibtex
@misc{exoweight_<slug>_2026,
  title  = {[Discovery Title]},
  author = {Exoweight},
  year   = {2026},
  month  = {12},
  note   = {Exoweight Discoveries, version 1.0.0, published 2026-12-17}
}
```

For version history, errata, or updates, see [HISTORY.md](../../HISTORY.md) and `status` in [discovery.yaml](discovery.yaml).
