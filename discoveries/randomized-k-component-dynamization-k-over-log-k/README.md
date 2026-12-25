# A randomized (1+o(1))k/ln k-competitive algorithm for k-Component Dynamization

Online Algorithms · Data Structures · Theoretical Computer Science · Research Result · 2026-12-25 · v1.0.0

> Against an oblivious adversary, an explicit randomized online algorithm for $k$-Component Dynamization keeps at most $k$ components at every step and pays in expectation at most $(1+o(1))\,k/\ln k$ times the offline optimum, for arbitrary non-negative weights. No deterministic algorithm can beat ratio $k$. The proof is written by hand and has not been machine-checked.

## Why this matters

In $k$-Component Dynamization, introduced by Mathieu, Rajaraman, Young and Yousefi (SODA 2021, arXiv:2011.02615), disjoint batches of weighted items arrive online. After each batch the algorithm must cover all items so far by at most $k$ components, and it pays the weight of every newly built component. It models compaction policies in log-structured storage. That paper shows that ratio $k$ is optimal for deterministic algorithms and asks in Section 5.1 whether a randomized algorithm can reach $o(k)$. This result answers that question for oblivious adversaries.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | For every $k\ge2$, the algorithm $\mathcal{A}_k$ holds at most $k$ components and has expected cost at most $c(k)\,\mathrm{OPT}_k$ with $c(k) = (1+o(1))\,k/\ln k$ | `analytical-proof` | `MANUAL REVIEW` |

## How it works

$\mathcal{A}_k$ keeps one root component and runs $\mathcal{A}_{k-1}$ on the batches since its last full merge. A quadrangle inequality for the offline optimum turns the child's cost into a covering problem over pairs of times. An exponential primal-dual rule computes fractional merge amounts, and a random shift, redrawn in each epoch, rounds them with no loss in expectation. Random geometric epochs keep the merge cost within a factor $\gamma$ inside each epoch, at an extra expected cost of $\mathrm{wt}(I)/\ln\gamma$ per recursion level. That term, about $k/\ln k$ in total, dominates.

## Scope and limitations

- **The gain appears only for $k$ in the hundreds.** The proven ratio $c(k)$ is about $115$ at $k=100$. It falls below $k$ only from $k=166$ on (checked numerically up to $5000$), and the closed-form bound only from $k=352$ on. The $(1+o(1))$ factor converges very slowly. For small $k$ the deterministic ratio $k$ is better.
- **Hand proof, not machine-checked.** Blinded internal review covered an earlier draft; the two passages it flagged were rewritten afterwards and not re-reviewed.
- **No matching lower bound.** No non-trivial lower bound for randomized algorithms is proved or known to us, so the true randomized ratio is open.
- **Oblivious adversary, additive weights.** Adaptive adversaries and the decreasing-weights, LSM and general variants are not covered.
- **Specialized question.** This is one of several open questions in the source paper, not a central named problem.
- **Finite checks are supporting only.** They use small instances and mostly floating point.

## Verify this result

```bash
python3 tools/verify.py randomized-k-component-dynamization-k-over-log-k --publish
```

See [verification/README.md](verification/README.md).

## Read further

- [paper.md](paper.md) · [discovery.yaml](discovery.yaml) · [verification/README.md](verification/README.md)

## Citation, provenance, and history

Developed with AI-assisted research (`review_status: internally-reviewed`). An earlier draft of the proof received blinded internal review by AI models from two model families. Passages written later, listed in Section 6.1 of [paper.md](paper.md), were not re-reviewed. Automated regression checks were run. No human or external peer review or reproduction has been performed. Manuscript: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/); verification code: MIT.

```bibtex
@misc{scidis_randomized_k_component_dynamization_2026,
  title  = {A randomized (1+o(1))k/ln k-competitive algorithm for k-Component Dynamization},
  author = {scidis},
  year   = {2026},
  month  = {12},
  note   = {scidis Discoveries, version 1.0.0, published 2026-12-25}
}
```

See [HISTORY.md](../../HISTORY.md) and `status` in [discovery.yaml](discovery.yaml).
