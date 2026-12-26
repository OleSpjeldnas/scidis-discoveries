# Linear Effective Distance for Union-Find on a Rotated Surface Code Memory Circuit

How can a decoder fail when faults are rare but the number of places they can occur grows with code distance? Counting every fault in the experiment loses the distinction between many isolated mistakes and a collection that can change a logical bit. For synchronous Union-Find, the proof finds a connected set of detector edges that crosses the memory from one boundary to the other whenever decoding fails.

At least one edge in seven in this set must be an error. A single faulty circuit location can account for at most two such edges. Since traversing the memory requires at least $d$ edges, failure implicates at least $\lceil d/14\rceil$ distinct faulty locations within the witness. Counting connected sets makes this observation useful even when the locations can fail dependently.

For the rotated surface code with odd distance $d\ge3$, prepare logical zero, run the specified circuit for $d$ rounds and measure the data in the Z basis. Write $p_L$ for the probability of reporting the wrong logical bit. Whenever the probability of simultaneous faults on any specified set of $k$ locations is at most $p^k$, the bound is

$$
p_L\le (p/p_0)^{\lceil d/14\rceil},\qquad
0\le p<p_0=2^{-224}3^{-42}.
$$

At fixed positive $p$ below this constant, the guarantee improves exponentially with distance. A distribution concentrated on a single damaging row and the clean run shows why the order of the exponent matters.

## Scope and Limitations

**The gate placement differs from the literal S1 circuit of Yoshida, Lake and Yamasaki.** The guarantee applies to the schedule defined in the included Lean file. Transferring the result to S1 or establishing a strict comparison with greedy decoding requires further work. Only Z memory is covered. The tiny sufficient constant offers no practical threshold estimate.

The proof covers separate boundary vertices and a graph merging each side into one vertex. Other representations require the compatibility tests in Section 2 of the [paper](paper.md). Equal growth counters can coexist with different cluster partitions.

## Claims and evidence

| Claim | Result | Evidence |
|---|---|---|
| [T1](paper.md#t1) | Linear exponent and fourteenth-power inequality | Lean declaration UFEffectiveDistance.main_theorem |
| [C1](paper.md#c1) | A row of readout flips limits the exponent | Analytical proof in Section 4 |

## Verification

Run from the repository root with the pinned Lean toolchain available.

    python3 tools/verify.py union-find-surface-code-linear-effective-distance

The [verification guide](verification/README.md) explains how to inspect the growth argument and check the analytical example separately.

## Citation

```bibtex
@misc{unionfindmemory2026,
  title = {Linear Effective Distance for Union-Find on a Rotated Surface Code Memory Circuit},
  year = {2026},
  date = {2026-12-26},
  version = {1.0.0}
}
```
