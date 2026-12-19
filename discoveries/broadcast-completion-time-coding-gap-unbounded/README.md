# An unbounded completion-time coding gap for undirected broadcast

An explicit family of undirected graphs makes broadcast by routing arbitrarily slower than broadcast by network coding. The separation applies to centralized, fixed-index routing in a synchronous full-duplex model. The graphs grow very rapidly with the separation parameter, so the result leaves the worst-case growth rate as a function of graph size open.

## What was discovered

For each integer h ≥ 1, an explicit connected simple undirected graph on n vertices has a broadcast instance with coding completion time at most 14h and fixed-index routing completion time at least 2h² for every packet width B ≥ ⌈log₂ n⌉. Consequently, the routing-to-coding ratio is at least h/7 on this family. Completion means that every vertex can recover all the source packets in order for every possible input.

The graph starts from a tree of histories. Each step first chooses an index and then chooses a set containing that index. Multiple histories can share the same sequence of sets. A group collects these copies and connects them through a hub on long private arms. The final graph replaces links with dedicated edges between clique ports, preserving the required capacities in a simple graph.

## Why it matters

The separation answers the constant-gap question posed by Emdin, Guerraoui and Paramonov in their completion-time model. On the coding side, each target has enough short disjoint paths to sustain the necessary flow in the time-expanded graph. The multicast coding theorem combines these per-target feasibility statements into a single delivery scheme.

On the routing side, an edge can forward at most one packet index per direction and round. Counting all uses of the choice edges across the graph identifies one packet that touches too few indices at every depth. Sets avoiding those indices determine a target. A potential on the resulting graph forces the packet to spend enough rounds reaching that target, even if copies take detours or travel backwards along tree edges.

## Evidence

| Claim | Statement | Evidence |
| --- | --- | --- |
| T1 | Coding takes at most 14h rounds while routing needs at least 2h². | Analytical proof in [the paper](paper.md#t1) |

## Scope and Limitations

The construction grows roughly as a tower in h, so the ratio demonstrated here grows roughly as an iterated logarithm of graph size. The actual worst-case growth between this separation and the known logarithmic upper bound remains open. The lower bound concerns fixed-index, value-oblivious routing. The stated constants assume full-duplex edges. The analytical proof has internal review and has no machine-checked certificate.

## Verify

Run from the repository root. The verifier checks the package and identifies the proof for manual inspection.

```sh
python3 tools/verify.py broadcast-completion-time-coding-gap-unbounded
```

## Citation

```bibtex
@misc{scidis-broadcast-gap-2026,
  author = {{scidis}},
  title = {An unbounded completion-time coding gap for undirected broadcast},
  year = {2026},
  url = {https://scidis.org/d/broadcast-completion-time-coding-gap-unbounded/}
}
```
