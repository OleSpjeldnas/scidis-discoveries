# Field Size n^(m−5/2+o(1)) for Maximally Recoverable Grid Codes with One Global Parity

Coding Theory · Combinatorics · Formal Verification · Research Result · 2026-12-24 · v1.0.0

> For every fixed $m \ge 4$, maximally recoverable $(m,n,1,1,1)$ grid codes exist over prime fields of size $n^{m-5/2+o(1)}$, improving the published $n^{m-1}$ and the elementary $n^{m-2+o(1)}$. The combinatorial core is machine-checked in Lean 4.

## Why this matters

An MR grid code with one parity per row, one per column and one global parity corrects every erasure pattern any code of that layout can correct; its cost is the field size. For a constant number of rows $m$, Brakensiek, Dhar and Gopi (2025) proved $n \le q(m,n,1,1,1) \le n^{m-1}$ and asked which bound is closer to the truth. Extending their three-row construction gives $n^{m-2+o(1)}$; this result saves another $1/2$ in the exponent.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | MR $(m,n,1,1,1)$ codes over $\mathbb F_p$ with $p \le n^{m-5/2+\varepsilon}$ for fixed $m \ge 4$, $\varepsilon>0$ and large $n$ | `analytical-proof` | `MANUAL REVIEW` |
| `T2` | The four-row sphere labeling has no zero-sum simple cycle | `lean-formalized` | Lean 4 (axiom-audited) |
| `T3` | Private integer coordinates for extra rows preserve the MR property | `lean-formalized` | Lean 4 (axiom-audited) |
| `T4` | Injective additive maps preserve the MR property | `lean-formalized` | Lean 4 (axiom-audited) |
| `T5` | Mixed-radix encoding modulo a large prime preserves the MR property | `lean-formalized` | Lean 4 (axiom-audited) |
| `C1` | No zero sum among all 815,304 simple cycles of a 24-column instance | `exact-computation` | Python script |

## How it works

Columns are pairs $(u,v)$ of integer vectors with $u$, $v$ and $u+v$ on three fixed spheres. Row $i$ labels a column by $(w^0_i u,\ w^1_i v,\ w^2_i(u+v))$, with weights $(0,1,2,3)$, $(0,1,3,2)$ and $(0,2,1,3)$. A zero cycle sum gives a linear relation among points on a sphere; if only one coefficient has its sign, strict convexity forces two points to coincide. For every cycle, one block or an elimination between two blocks gives such a relation, so two columns would be equal.

Pigeonhole gives about $B^{2d}$ such columns in $\{0,\dots,B-1\}^d$. Extra rows get private coordinates, and everything is packed into one integer modulo a Bertrand prime. See [paper.md](paper.md).

## Scope and limitations

- **Upper bound only:** the correct exponent for $m \ge 4$ lies between $1$ and $m-5/2$. The best lower bound we know is $n\exp(\Omega(\log^* n))$.
- **Source of the gain:** the saving comes entirely from the four-row block; each further row still costs a factor of about $n$.
- **Partly formalized:** Lean checks `T2`–`T5`. The counting, Bertrand's postulate, the exponent estimate and the link to codes (Brakensiek–Dhar–Gopi, Proposition 7) are a paper proof.
- **Fixed $m$:** constants grow quickly with $m$ and $1/\varepsilon$; beating $m-2$ needs $\varepsilon < 1/2$.

## Verify this result

```bash
python3 tools/verify.py mr-grid-h1-sphere-labeling-field-size-m-minus-5-2 --publish
```

See [verification/README.md](verification/README.md).

## Read further

- [paper.md](paper.md) · [discovery.yaml](discovery.yaml) · [verification/README.md](verification/README.md)
- Related: [mr-grid-h2-single-exponential](../mr-grid-h2-single-exponential/README.md)

## Citation, provenance, and history

Developed via AI-assisted research and formalization (`review_status: internally-reviewed`: automated Lean checks, an exact computation and blinded internal refereeing; no external reproduction or peer review performed). Manuscript: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/); verification code: MIT.

```bibtex
@misc{scidis_mr_grid_h1_sphere_labeling_2026,
  title  = {Field Size n^(m-5/2+o(1)) for Maximally Recoverable Grid Codes with One Global Parity},
  author = {scidis},
  year   = {2026},
  month  = {12},
  note   = {scidis Discoveries, version 1.0.0, published 2026-12-24}
}
```

See [HISTORY.md](../../HISTORY.md) and `status` in [discovery.yaml](discovery.yaml).
