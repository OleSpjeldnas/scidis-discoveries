# Scale-Free Optimality and a 1.576 Lower Bound for Universally Truthful Two-Machine Scheduling

Suppose every processing time doubles. Should a scheduler ever change which machine gets a job? A scale-free rule always keeps the same assignment. For two unrelated machines, imposing that restriction costs nothing in the infimum of approximation ratios that can be guaranteed across all job counts.

Each machine knows its own processing times and can misreport them. A universally truthful scheduler draws a deterministic rule independently of the reports. Under every possible draw, reporting honestly maximizes each machine’s payment minus its work, whatever the other machine reports. We compare expected completion time of the busier machine with the best integral assignment at the true costs.

**Every uniform guarantee is at least 197/125, or 1.576.** This exceeds the many-job bound of 25/16 that Lu proved under scale invariance. It also separates universal truthfulness from truthfulness in expectation, where honest reporting need only maximize expected utility. The latter comparison uses Li’s external optimum of about 1.506.

## How the proof works

A single expensive job can balance a whole group of cheaper jobs. Varying the size of that group tests how decisions at two different cost scales interact. Averaging these tests over nested blocks finds a scale where adjacent averages nearly agree. This produces a distribution over threshold curves. Seven carefully chosen cost ratios suffice to certify the numerical bound.

## Claims and evidence

| Claim | Result | Evidence |
|---|---|---|
| T1 | Equal uniform infima and lower bound 1.576 | Lean, ScaleFree.main |
| T2 | Scale-free guarantees with arbitrarily small positive slack | Lean, ScaleFree.scaleFree_of_achieves |
| T3 | Fixed job count bound (95m−130)/(63(m−1)) | Lean, MenuSquare.jobBound |
| T4 | Fixed job count bound (15501m−30000)/(10000(m−1)) | Lean, MenuPotential.jobBound |
| C1 | Many-job conjecture and separation | Arithmetic and external results in the paper |

## Scope and Limitations

**Equality concerns guarantees across all job counts.** The mechanism may change with the number of jobs. The proof gives no explicit count at which 1.576 applies and leaves Lu’s two-job question open. The exact uniform ratio remains between 1.576 and 1.58606 using the cited upper bound. The uniform theorem assumes positive costs. The two finite bounds allow zero costs. The reduction gives no efficient procedure for converting an individual scheduler.

## Verification

From the repository root run

```sh
python3 tools/verify.py nisan-ronen-two-machine-universal-vs-tie-separation
```

See [verification instructions](verification/README.md) for the separate rational check and [the paper](paper.md) for the proofs and references.

## Citation

```bibtex
@misc{scidis2026scalefree,
  author = {{Scidis}},
  title = {Scale-Free Optimality and a 1.576 Lower Bound for Universally Truthful Two-Machine Scheduling},
  year = {2026},
  date = {2026-12-26},
  version = {1.0.0}
}
```
