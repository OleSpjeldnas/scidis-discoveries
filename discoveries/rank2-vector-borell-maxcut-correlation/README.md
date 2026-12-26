# A Disk-Valued Borell Inequality and the Rank-Two MAX-CUT Threshold

In rank-two MAX-CUT, each vertex gets a point on the unit circle. An edge earns its full weight when its endpoints are opposite, half when they are perpendicular, and zero when they coincide. How close can an algorithm get to the best placement?

The Gaussian rounding algorithm of Briët, de Oliveira Filho and Vallentin guarantees about **93.4942%** of the optimum in expectation, up to optimization precision. Under the Unique Games Conjecture, improving this fraction by any fixed positive amount through a factor of one is NP-hard for finite loopless graphs with nonnegative rational weights.

## Why one correlation suffices

Rounding projects vectors into a random plane and normalizes them. Its worst ratio occurs when the input vectors have inner product about −0.61713. The same number serves as the correlation between two Gaussian inputs in a test for hardness.

The [paper](paper.md) shows that normalized planar projection minimizes expected output inner product throughout the correlation interval from −0.75 to zero. The result allows outputs anywhere in the closed disk. This matters because averaging several circle assignments in the test can produce an interior point.

The proof separates angular variation from the average on each circle. The latter has mean zero across radii. This lets us subtract a constant from a test polynomial without changing its pairing with that average. The resulting smaller matrix has eleven weighted row bounds below 0.983. The remaining modes cost less than 0.016 in total, keeping the combined bound below one.

## Claims and evidence

| Claim | Evidence |
| --- | --- |
| [T1](paper.md#t1) Sharp Gaussian bound and optimizing correlation | Written proof in Parts A and B |
| [T2](paper.md#t2) Conditional approximation hardness | Written reduction in Part C |
| [A1](paper.md#a1) Eleven integer inequalities and positive weights | Lean theorem plus an independent moment calculation |

## Scope and Limitations

**Hardness assumes the Unique Games Conjecture.** The Gaussian theorem is unconditional. The interval between −1 and −0.75 remains open here, and the proof gives no classification of all optimizers. Lean checks supporting calculations and finite implications. The Gaussian analysis, invariance argument and graph reduction require mathematical reading.

## Verification

From the repository root run

```sh
python3 tools/verify.py rank2-vector-borell-maxcut-correlation
```

The [verification guide](verification/README.md) explains how to inspect assumptions and reproduce the matrix calculation.

## Citation

```bibtex
@misc{scidis2026ranktwo,
  author = {{scidis}},
  title = {A Disk-Valued Borell Inequality and the Rank-Two {MAX-CUT} Threshold},
  year = {2026},
  date = {2026-12-26},
  url = {https://github.com/OleSpjeldnas/scidis-discoveries/tree/main/discoveries/rank2-vector-borell-maxcut-correlation}
}
```
