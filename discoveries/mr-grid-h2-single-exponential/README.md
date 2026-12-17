# Single-Exponential Field Size Upper Bound for Square MR Grid Codes ($h = 2$)

Coding Theory · Combinatorics · Formal Verification · Research Result · 2026-12-17 · v1.0.0

> For every $n \ge 2$, a maximally recoverable $\mathrm{MR}(n, n, 1, 1, 2)$ grid code exists over a characteristic-2 finite field of size at most $2^{32n}$, improving the Gopalan et al. (2017) $n^{O(n)}$ bound to $2^{O(n)}$ (machine-checked in Lean 4) and matching the published $2^{\Omega(n)}$ lower bound up to the exponent constant.

## Why this matters

An $\mathrm{MR}(n, n, 1, 1, h)$ grid code enforces one parity check per row, one per column, and $h$ global parities, correcting any erasure pattern $E \subseteq [n] \times [n]$ with bipartite cycle rank at most $h$ in $K_{n,n}$. Kane, Lovett, and Rao (2017) proved $q(n, n, 1, 1, 1) = 2^{\Theta(n)}$ for $h = 1$, while for $h \ge 2$ the best upper bound remained $n^{O(n)}$ (Gopalan et al., 2017), left open by Brakensiek, Dhar, and Gopi (2025). Resolving $h = 2$ rules out super-exponential field growth there.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | For all $n \ge 2$, an $\mathrm{MR}(n, n, 1, 1, 2)$ code exists over $\mathbb{F}_q$, $q \le 2^{32n}$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `T2` | Characteristic-2 Gabidulin reduction: `GoodLabeling` $\implies$ $\mathrm{MR}(n, n, 1, 1, 2)$ | `lean-formalized` | Lean 4 (axiom-audited) |
| `C1` | 4-block `gammaLabel` satisfies `GoodLabeling` in $\le 16 \cdot 2^{k+1}$ bits | `lean-formalized` | Lean 4 (axiom-audited) |
| `T3` | $q(n, n, 1, 1, 2) = 2^{\Theta(n)}$ via $2^{\Omega(n)}$ lower bound; $\mathrm{poly}(n)$ bit-labeling | `analytical-proof` | `MANUAL REVIEW` (+ script) |

## How it works

First, over characteristic $2$, global parities $(\gamma, \gamma^2)$ form an $\mathrm{MR}(n, n, 1, 1, 2)$ code whenever $\gamma$ has nonzero sum on every simple cycle and every pair of edge-disjoint simple cycles sharing $\le 1$ vertex (`GoodLabeling`): two fundamental cycles give Moore determinant $s_1 s_2 (s_1 + s_2)$ and symmetric difference decomposing into one cycle or two cycles sharing $\le 1$ vertex.

Second, `gammaLabel` extends Kane–Lovett–Rao `klrLabel` ($\le 3 \cdot 2^{k+1}$ bits) on $K_{2^{k+1}, 2^{k+1}}$ to $\le 16 \cdot 2^{k+1}$ bits via four blocks—row transitions, un-modded column transitions (preventing half-aliasing), a 4-quadrant `klrLabel` block, and a recursive `gammaLabel` block—then restricts from $N = 2^{\lceil \log_2 n \rceil} < 2n$ to $n$. See [paper.md](paper.md).

## Scope and limitations

- **Constant & regime:** The proved base is $C = 2^{32}$ (far from the lower-bound constant); only square grids ($a = b = 1$) with $h = 2$ in characteristic $2$ are covered ($h \ge 3$ and general $(a, b)$ remain open).
- **Noncomputable embedding:** `gammaLabel` is explicit over $\mathbb{F}_2^{\mathrm{gammaDim}(k)}$, but Lean embeds it into `GaloisField 2 (gammaDim k)` noncomputably without an irreducible polynomial or encoding/decoding algorithms.
- **No separate nonvacuity witness:** `T1` is existential; `C1` gives the explicit witness, checked for $n \le 4$ in [`verification/check_bounds.py`](verification/check_bounds.py).

## Verify this result

```bash
python3 tools/verify.py mr-grid-h2-single-exponential --publish
```

See [verification/README.md](verification/README.md) and [`verification/check_bounds.py`](verification/check_bounds.py).

## Read further

- [paper.md](paper.md) · [discovery.yaml](discovery.yaml) · [verification/README.md](verification/README.md)

## Citation, provenance, and history

Developed via AI-assisted research and formalization (`review_status: internally-reviewed`: automated Lean checks and blinded internal refereeing; no external reproduction or peer review performed). Manuscript: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/); verification code: MIT.

```bibtex
@misc{exoweight_mr_grid_h2_single_exponential_2026,
  title  = {Single-Exponential Field Size Upper Bound for Square Maximally Recoverable Grid Codes with Two Global Parities},
  author = {Exoweight},
  year   = {2026},
  month  = {12},
  note   = {Exoweight Discoveries, version 1.0.0, published 2026-12-17}
}
```

See [HISTORY.md](../../HISTORY.md) and `status` in [discovery.yaml](discovery.yaml).
