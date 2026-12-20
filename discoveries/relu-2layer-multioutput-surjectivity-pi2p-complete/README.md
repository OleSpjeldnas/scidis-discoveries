# Multi-output two-layer ReLU surjectivity is Π₂ᵖ-complete, and bias removal fails for m = 2

Machine Learning Theory · Computational Complexity · Polyhedral Geometry · Research Result · 2026-12-20 · v1.0.0

> Deciding surjectivity of `f(x) = W₂[W₁x + b₁]_+ + b₂` with rational parameters and `d, n, m` part of the input is **Π₂ᵖ-complete**, confirming the conjecture of Froese, Grillo, and Skutella (COLT 2025) for variable `m`. Their `m = 1` bias-removal lemma (Lemma 14b) also fails already at `m = 2`.

## Why this matters

Froese, Grillo, and Skutella (arXiv:2405.19805v3, COLT 2025) proved that two-layer ReLU surjectivity is `NP`-complete for `m = 1` via a bias-removal equivalence and two-ray certificate. For variable `m`, they showed only `NP`-hardness and `Π₂ᵖ` membership, conjecturing `Π₂ᵖ`-completeness. This result resolves the variable-`m` case and shows why the `m = 1` route fails at `m = 2`.

## Main results

| Claim ID | Statement | Evidence | Verification |
| :--- | :--- | :--- | :--- |
| `T1` | Two-layer ReLU surjectivity (`d, n, m` in input) is `Π₂ᵖ`-complete (`m = max(k, 1) + 2`). | `analytical-proof` | `paper.md` §§3–4, using `C1` |
| `T2` | For all `d, n, m`, `f` surjective implies `f₀(x) = W₂[W₁x]_+` surjective. | `analytical-proof` | `paper.md` §4 |
| `C1` | Fixed 5-neuron gadget `N: ℝ² → ℝ²` has `w₀ = 53/10` horizontal width, not attained. | `exact-computation` | `PASS` (`verify_lemma_g.py`) |
| `C2` | Explicit `m = 2` network (5 live neurons, plus 6-row variant): `f₀` surjective, `f` not. | `exact-computation` | `PASS` (`verify_p2_counterexample.py`) |
| `C3` | `k = l = 1` end-to-end checks (`Min = 51`, `Max = 124`, `κ = 1455/106`, 60 preimages). | `exact-computation` | `PASS` (`verify_e2e.py`) |

## How it works

**Membership.** `f(ℝᵈ)` is a finite union of closed polyhedra with polynomial facet complexity. If `f` misses a point, some open cell of the facet-hyperplane arrangement misses every piece, and Schrijver's LP bound yields a polynomial-bit rational witness outside `f(ℝᵈ)`.

**Hardness.** Reducing from `∀∃-3SAT` (padded to `k' = max(k, 1)` universal variables), the network passes `σ ∈ ℝ^{k'}` straight through, giving fibers `A(s) + diag(κ, 1)·N(ℝ²)`. A scalar network `F(s, x)` has a pinned minimum `Min` for all `s`, attains `Max` when the formula is true, and stays `≤ Max − 1/2` on an open set of `s` when false. Setting `κ = (Max − Min − 1/4) / (53/10)` forces a hole exactly when `F(s, ·)` falls short of `Max`.

## Scope and limitations

- **Growing dimensions:** Hardness uses `m = k' + 2` and `d = k' + |x| + 2`, both growing with the formula. Fixed `m ≥ 2`, fixed `d`, and bias-free `m ≥ 2` networks remain open.
- **Computer-assisted gadget:** `C1` is verified by exact rational sweep over all real heights on one fixed 5-neuron network; it bounds horizontal width only, not full 2D boundedness.
- **Not formalized here:** `T1` and `T2` are written proofs reviewed internally, not proof-assistant artifacts in this package. `C3` is sanity evidence only.

## Verify this result

```bash
python3 tools/verify.py relu-2layer-multioutput-surjectivity-pi2p-complete --publish
```

Details: [paper.md](paper.md), [discovery.yaml](discovery.yaml), [verification/README.md](verification/README.md).

## Citation and provenance

AI-assisted research verified by exact-arithmetic Python scripts (`C1`–`C3`), written proofs (`T1`–`T2`), internal review, and independent blind model refereeing with no blocking defects; no external peer review or human mathematical review (`review_status: internally-reviewed`). Text: [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/); code: MIT.

```bibtex
@misc{scidis_relu_2layer_multioutput_surjectivity_pi2p_complete_2026,
  title  = {Multi-output two-layer ReLU surjectivity is $\Pi_2^{\mathrm{P}}$-complete, and bias removal fails for $m = 2$},
  author = {scidis},
  year   = {2026},
  month  = {12},
  note   = {scidis Discoveries, version 1.0.0, published 2026-12-20}
}
```
