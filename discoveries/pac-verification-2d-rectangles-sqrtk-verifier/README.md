# Square-root sample verification for unions of planar rectangles

## What was discovered

A verifier can check a proposed union of planar rectangles with a sample count that grows like the square root of the allowed number of rectangles, up to logarithmic factors. The verifier receives a single message and either returns the proposed classifier or rejects. The guarantee applies to every Borel law of labeled points in the unit square, including laws that put positive mass at individual points or along lines.

## Scope and Limitations

The result bounds labeled samples. The verifier may search exhaustively through all permissible unions on a finite grid, and the message may contain exact reals. The theorem is planar and treats unions of pairwise-disjoint closed axis-aligned rectangles. The logarithmic factors and numerical constants are unoptimized. The written proof was checked by internal model reviewers. Finite supporting checks are supplementary and do not establish the theorem.

## Why it matters

A prover with access to the distribution may propose a classifier, give its claimed error, and supply a distribution over the cells of a grid. The verifier has to detect a bad proposal even when the grid and its reported masses come from an untrusted prover. In particular, checking discrepancies only on full grid cells could miss mass on the slivers lost when a competing rectangle is rounded inward.

The verifier therefore checks two things separately. First it checks the marginal masses of boundary columns and rows, where inward rounding can remove points. Second it decomposes rounded rectangles into dyadic boxes and checks reported labeled masses shape by shape. A union of k rectangles contributes at most four boxes per rectangle to any one shape. This sparsity is what allows the per-shape sample budget to depend on the square root of k even when the grid itself is much larger.

The prior bound of Bun, Desai, and Ferreira Pinto applies in every fixed dimension and has exponent 6/7 in k. The improvement here concerns the plane. The analysis specifies an explicit sample budget and separates the honest-prover and adversarial-prover guarantees.

## Evidence

| Claim | Result | Evidence |
| --- | --- | --- |
| T1 | One-message proper PAC verification with square-root dependence on k up to logarithmic factors | Written analytical proof |

## Verify

Run `python3 tools/verify.py pac-verification-2d-rectangles-sqrtk-verifier` from the repository root. Read the [proof](paper.md) and [verification guide](verification/README.md) for the mathematical checks.

## Citation

```bibtex
@misc{scidis_rectangles_2026,
  author = {{scidis}},
  title = {Square-root sample verification for unions of planar rectangles},
  year = {2026},
  version = {1.0.2}
}
```
