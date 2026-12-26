# Stembridge's Monomial Characters on Products of Interval Sums

Choose a consecutive block of positions and sum all permutations that fix everything outside it. Multiply any number of these sums, allowing blocks to repeat or overlap. A permutation can occur several times in the expansion, once for each way of assembling it from the chosen blocks.

Stembridge’s question concerns the sum of a monomial character over that expansion, counting every occurrence. Individual character values can be negative. The written proof gives a nonnegative total for every partition of every positive size, with no restriction on the order of the blocks.

## Why coefficients matter

The proof first studies a matrix assembled from elementary upper triangular factors, a diagonal matrix and elementary lower triangular factors. Give each factor its own variable. In the resulting immanant, a monomial records how many strands moved at each factor and how many occupied each level at the diagonal.

This information lets us isolate a prescribed sequence of blocks. Bring the strands of one block together at a level and send them out one at a time. Every ordering occurs exactly once. Extra strands occupy separate levels and contribute a positive factorial. Thus one coefficient of a larger immanant gives exactly the desired character sum times that factorial. Knowing the sign of the immanant at positive parameter values alone would leave the sign of this coefficient undetermined.

## Claims and evidence

| Claim | Evidence in [the paper](paper.md) |
| --- | --- |
| [T1](paper.md#t1) for every interval product | Part 9 constructs the routing and compares complete symmetric function coefficients. |
| [T2](paper.md#t2) for every shape in the specified factorization | Parts 1–8 identify a theta function and extract a constant term. |

## Scope and limitations

**Both proofs require mathematical review.** No step has been formalized in a proof assistant. Internal reviews used one model family. The argument draws heavily on Qiyue Tang’s unrefereed theta function construction and depends on published cluster theory. It leaves Haiman’s stronger conjecture and the problem of finding a combinatorial formula open.

## Verification

From the repository root run

```sh
python3 tools/verify.py stembridge-monomial-character-interval-products
```

The [verification guide](verification/README.md) explains the finite checks. For example, direct expansion covers every shape at sizes two through four, while the routing test uses ten selected products. Successful execution still leaves both general claims for manual review.

## Citation

```bibtex
@misc{scidis2026intervals,
  author = {{scidis}},
  title = {Stembridge's Monomial Characters on Products of Interval Sums},
  year = {2026},
  date = {2026-12-26},
  version = {1.0.0}
}
```
