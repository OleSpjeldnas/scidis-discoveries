# Quadratic Separating Degree for Real Symmetric Matrices

Imagine two weighted graphs whose vertices have lost their labels. Relabelling a graph permutes the rows and columns of its weight matrix together. An invariant polynomial gives the same answer for every labelling. If the graphs really are different, how high a degree might we need to tell them apart?

For every n at least three, **degree 20n² suffices**. Some pairs require at least n²/8. These bounds determine the growth exponent of the least separating degree, even when edge weights are arbitrary real numbers and vertices can carry loops. The [previous bounds](https://arxiv.org/pdf/2610.26612) left a factor growing linearly with n between the quadratic lower bound and the cubic upper bound.

## How the proof works

Start with all labellings of both graphs. Pick a matrix entry that varies and keep only the labellings that give it one chosen value. If the entry takes r values, a polynomial of degree r minus one implements this test. Multiplying successive tests isolates a single matrix. Summing over all permutations then removes the dependence on labels.

The difficulty is paying for entries with many possible values. The proof finishes one row at a time. A costly test sharply reduces the possible identities of its row vertex. By the time the row is finished, symmetry forces many column vertices to have fewer possible identities too. Counting these losses across all vertices keeps the total degree quadratic.

## Claims and evidence

| Claim | Result | Evidence |
| --- | --- | --- |
| [T1](paper.md#t1) | Quadratic bounds, hard pairs and exponent two | Lean 4 |
| [T2](paper.md#t2) | Same bounds and exponent for invariance on symmetric inputs | Lean 4 |
| [C1](paper.md#c1) | Upper triangular coordinates preserve degree bounds | Written proof |
| [C2](paper.md#c2) | Degree 40n² suffices for square point clouds | Written Gram argument |

## Scope and limitations

**The separator can depend on the pair.** The proof gives no efficiency guarantee for evaluation and no bound on the size of a separating family or the degree needed to generate the invariant ring. The optimal leading constant remains open. The square point cloud consequence concerns growing dimension. It gives no improved exponent in dimension three and no lower bound on neural representation order.

## Verification

Run the following from the repository root. The [verification guide](verification/README.md) identifies the declarations and the arguments that require reading.

```sh
python3 tools/verify.py symmetric-matrix-polynomial-separation-degree-n52
```

## Citation

```bibtex
@misc{scidisWeightedGraphDegree,
  title = {Quadratic Separating Degree for Real Symmetric Matrices},
  author = {{Scidis}},
  date = {2026-12-28},
  year = {2026},
  version = {1.0.0}
}
```
