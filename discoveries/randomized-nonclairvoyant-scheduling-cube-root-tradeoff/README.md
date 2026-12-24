# Randomized Non-Clairvoyant Scheduling with Predictions: The Cube-Root Consistency–Robustness Tradeoff

Scheduling · Online Algorithms · Formal Verification · Research Result · 2026-12-24 · v1.0.0

> For preemptive single-machine scheduling with unknown job sizes, predicted sizes and total completion time, the best robustness of a randomized algorithm that is $(1+\varepsilon)$-consistent is $\Theta(\varepsilon^{-1/3})$ against an oblivious adversary. Deterministic algorithms need order $\varepsilon^{-1/2}$. Both bounds are machine-checked in Lean 4.

## Why this matters

A scheduler with size predictions should be nearly optimal when they are right (consistency) and never much worse than optimal when they are wrong (robustness). In October 2026, Benomar and Perchet determined the exact deterministic tradeoff: robustness $\varepsilon^{-1/2}+1/6+O(\sqrt\varepsilon)$ at consistency $1+\varepsilon$. Their randomized algorithm reaches $(3\varepsilon)^{-1/2}+O(1)$; the randomized frontier was open. This result settles its exponent: randomization improves $1/2$ to $1/3$, and no further. It also shows that consistency $1+o(1)$ and robustness $O(1)$ cannot be achieved together.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | For $0<\varepsilon\le1/8$, an explicit scheduler is $(1+\varepsilon)$-consistent and $1000\,\varepsilon^{-1/3}$-robust | `lean-formalized` | Lean 4 (axiom-audited) |
| `T2` | With parameter $R\ge16$, consistency $1+512/R^3$ on every seed | `lean-formalized` | Lean 4 (axiom-audited) |
| `T3` | With parameter $R\ge16$, expected robustness $100R$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `T4` | For $0<\varepsilon<1/256$, every $(1+\varepsilon)$-consistent causal randomized scheduler has robustness $\ge\frac1{10}\varepsilon^{-1/3}$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `T5` | The same lower bound for schedulers given by measurable rate functions | `lean-formalized` | Lean 4 (axiom-audited) |
| `T6` | The optimal randomized robustness lies between $\frac1{10}\varepsilon^{-1/3}$ and $1000\,\varepsilon^{-1/3}$ | `analytical-proof` | `MANUAL REVIEW` |

## How it works

The scheduler follows the predicted shortest-job-first order. At geometrically spaced checkpoints it gives a little work to two randomly chosen jobs that are not yet due. If any job finishes early or late, it switches to Round-Robin. With correct predictions the probes cost a factor of at most $1+\varepsilon$. With wrong predictions, many small jobs hidden behind a long one are likely to be detected early.

The lower bound uses an instance with harmonically spaced predictions. Detecting a tiny job early costs exactly $1/m$ on the correct instance, whatever the job's rank. So consistency caps the detection probability, and undetected seeds pay about $\varepsilon^{-1/3}$ times the optimum. Full proofs are in [paper.md](paper.md).

## Scope and limitations

- **Constants:** $1/10$ and $1000$ differ by about $10^4$. The exact frontier is open.
- **Practical range:** $1000\,\varepsilon^{-1/3}$ beats $(3\varepsilon)^{-1/2}$ only for $\varepsilon$ below about $10^{-19}$.
- **Small witness:** the lower-bound instance has about $(4\varepsilon)^{-1/3}$ jobs.
- **Formal classes:** the upper bound is formalized for finite seed spaces, the lower bound for general measurable ones. The embedding used in `T6` is argued, not formalized.
- **Model:** one machine, common release time, oblivious adversary, size predictions. Order-only predictions are open.
- **Novelty:** the lower-bound technique is classical; the instance and the probing design are new. Concurrent results are possible on this active question.

## Verify this result

```bash
python3 tools/verify.py randomized-nonclairvoyant-scheduling-cube-root-tradeoff --publish
```

See [verification/README.md](verification/README.md).

## Read further

- [paper.md](paper.md) · [discovery.yaml](discovery.yaml) · [verification/README.md](verification/README.md)

## Citation, provenance, and history

Developed via AI-assisted research and formalization (`review_status: internally-reviewed`: automated Lean checks and blinded internal refereeing; no external reproduction or peer review performed). Manuscript: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/); verification code: MIT.

```bibtex
@misc{scidis_randomized_nonclairvoyant_cube_root_2026,
  title  = {Randomized Non-Clairvoyant Scheduling with Predictions: The Cube-Root Consistency--Robustness Tradeoff},
  author = {scidis},
  year   = {2026},
  month  = {12},
  note   = {scidis Discoveries, version 1.0.0, published 2026-12-24}
}
```

See [HISTORY.md](../../HISTORY.md) and `status` in [discovery.yaml](discovery.yaml).
