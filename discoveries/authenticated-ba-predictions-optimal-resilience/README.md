# Authenticated Byzantine Agreement with predictions needs no resilience gap: O(min{f, B/n}+1) rounds at t = ⌊(n−1)/2⌋

**Main caveat:** the proof is written by hand and is **not machine-checked**. The accompanying finite census checks only arithmetic and small-parameter lemmas, plus proposal-layer sanity simulations, and does not prove the theorem. Two blind automated re-derivations found no blocking defects, but no human or peer review has taken place.

## Why this matters

In Byzantine Agreement with predictions, each process receives a possibly wrong guess of which processes are honest. Good guesses should speed up agreement, and bad ones must never slow it past the classical bound. Earlier authenticated protocols that are fast with predictions needed a small resilience gap, tolerating only t < (1/2 − ε)n faults, and the literature asked whether that gap is necessary. We show it is not: the optimal t = ⌊(n−1)/2⌋ is reachable, in O(min{f, B/n}+1) rounds, where f is the actual number of faults and B the number of wrong prediction bits.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | For every n ≥ 3, t = ⌊(n−1)/2⌋, f ≤ t and B ≤ n², a deterministic signed protocol satisfies Agreement and Strong Unanimity. Every honest process decides within 10752·(min{f, B/n}+1) rounds, using O(n⁵κ) bits | Analytical proof (hand-written) | Manual review of `paper.md` §4 |
| `C1` | Exact finite census of the finite and arithmetic lemmas on bounded domains (26,999,098 cases) and 48 proposal-layer simulations (sanity evidence only) | Exact computation | `python3 tools/verify.py authenticated-ba-predictions-optimal-resilience` |

## How it works

Safety and speed are separated. A prediction-independent shell runs phase king over a three-grade signed graded consensus, where each process may follow a different king in each phase. Any king assignment is safe, and the first phase where all honest processes follow one honest king ends the protocol one phase later. Odd phases use a round-robin king, which gives the O(f) bound. Even phases use predictions. Processes classify others by weighted votes, propose the first classified-honest id after each of several evenly spaced window starts, and keep as candidates the at most two ids that enough signed proposals support. The two candidates are tried in both id orders, so one slot has every good-view process behind the same honest king. No quorum depends on predictions, so no ε gap is needed.

## Scope and limitations

- The proof is hand-written and not machine-checked.
- Static adversary and binary inputs only. Adaptive adversaries and multi-valued inputs are not claimed.
- The bit complexity O(n⁵κ) and the constant 10752 are unoptimized. The O(n²κ) bits known at fixed slack are not matched.
- The shell is classical; the new content is the window and candidate-set selection. No literature search was done by the authors and the citing-work screen was partial, so novelty is not verified.

## Verify this result

```bash
python3 tools/verify.py authenticated-ba-predictions-optimal-resilience
```

This runs the census (`C1`, about 18 s) and reports the analytical claim (`T1`) as requiring manual review.

## Read further

- [`paper.md`](paper.md): full statement, proofs, census description and references.
- [`verification/README.md`](verification/README.md): check inventory.
- [`../../HISTORY.md`](../../HISTORY.md): release history.

## Citation, provenance, and history

```bibtex
@misc{exoweight_authenticated_ba_predictions_optimal_resilience_2026,
  title={Authenticated Byzantine Agreement with predictions needs no resilience gap: $O(\min\{f, B/n\}+1)$ rounds at $t = \lfloor (n-1)/2 \rfloor$},
  author={{Exoweight Discoveries}},
  year={2026},
  month={12},
  note={Exoweight Discoveries, version 1.0.0, published 2026-12-17}
}
```

Review status: internally reviewed (automated, blind). Not peer reviewed. Text CC-BY-4.0, verification code MIT; see [`../../HISTORY.md`](../../HISTORY.md).
