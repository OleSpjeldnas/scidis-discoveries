# Linear effective distance for hypergraph Union-Find across transversal CNOT layers

A transversal CNOT can carry an error from one surface-code block to a distant partner. A single fault can then flip more than two detectors. How can a decoder still suppress errors when the blocks can interact in any matching and there is no spatial bound on the length of a gate?

For each fixed depth $D$ and number $r$ of syndrome rounds per layer, exact-validity hypergraph Union-Find gives

$$
\Pr[\text{failure on } Z_{L,j}]
\le (p/p_0)^{\lceil d/2175\rceil},\qquad 0\le p<p_0(D,r).
$$

**Scope and limitations.** This covers one logical Z readout at a time, starting from logical zero on every block. The guaranteed noise scale is astronomically small and falls as depth increases. The exponent first exceeds one above distance 2175. This gives no practical threshold estimate or scalable threshold guarantee. Bounding the chance that any block fails incurs a factor of up to $m$.

## Why the bound survives long-range gates

The proof counts connected sets of faults and possible corrections through their detector incidences. Each detector has bounded degree even when the blocks are far apart. Tracing one output backwards through a layer at most doubles the number of relevant blocks. These two facts let the proof control the number of ways a logical failure can occur independently of the total block count.

The decoder checks whether the syndrome inside each cluster can be explained by hyperedges contained in that cluster. It may choose any such binary solution. Each detector has its own virtual boundary vertex. The probability model permits correlated faults subject to a local stochastic bound and uses finite support.

## Claims and evidence

| Claim | Result | Evidence |
|---|---|---|
| T1 | Linear exponent for the encoded circuit | Lean base theorem |
| T2 | Agreement with the corrected S1 equations | Lean schedule comparison |
| T3 | Gate collisions under the printed target | Lean counting proof |
| T4 | Bound for every allowed indexing of the corrected circuit | Lean transfer theorem |
| C1 | Explicit constants in the proofs | Analytical extraction in [the paper](paper.md) |

In equations (S6)–(S9) the Z gate targets the ancilla of its own Z face here. The printed X-face index is unbound in those gates.

## Verification

From the repository root run

```sh
python3 tools/verify.py hypergraph-uf-transversal-cnot-linear-effective-distance
```

See [verification instructions](verification/README.md) for the pinned toolchain and proof entry points.

## Citation

```bibtex
@misc{hypergraphUF2026,
  title = {Linear effective distance for hypergraph Union-Find across transversal CNOT layers},
  year = {2026},
  date = {2026-12-26},
  note = {Discovery package, version 1.0.0}
}
```
