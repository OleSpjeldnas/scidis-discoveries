# Logarithmic Overhead with High Probability for Tiny Object Reallocation

Deleting a small object from a nearly full memory can leave an awkward hole. Closing the gap by sliding everything after it might move thousands of times the deleted volume. Even a good average cost can hide individual updates that move a large fraction of memory.

This result answers the tiny-object question in Section 6 of Ce Jin’s *Memory Reallocation with Polylogarithmic Overhead*. When memory has capacity M and a fraction ε remains free, the allocator accepts arbitrary positive integer sizes up to ε⁴M. For every real c ≥ 1, choose K = 2^(18c) + 107c. For each fixed update, the chance that overhead exceeds K log(1/ε) is at most K ε^c. The power of the logarithm stays at one as the requested probability exponent increases.

## Scope and Limitations

**The probability bound applies to one update at a time in a sequence fixed before the random draw.** All placements remain valid for every seed. The theorem gives no simultaneous cost guarantee over a whole run or protection against adaptive updates.

The allocator knows c, M and ε, with 0 < ε < 1/2. Its large constant makes the probability bound vacuous for ε ≥ 2^(-18). The charge includes the updated object and surviving objects whose addresses change, divided by the updated size. It excludes temporary copies, metadata and execution time. The Lean construction uses classical choice. Sizes above ε⁴M fall outside the guarantee.

## How the allocator works

Objects of similar size share a slot width. When an object leaves, the last member of its class can fill the hole. The difficulty is resizing the space reserved for each class.

For larger scales within the allowed range, a region can slide by changing only a few slots near its boundaries. The allocator needs only logarithmically many such scales. Smaller classes receive space in batches. One random offset determines when a batch changes. For a particular update, at most one offset can trigger the expensive change. The split between these two strategies keeps spare capacity within the available memory.

## Claims and evidence

| Claim | Evidence |
| --- | --- |
| [T1](paper.md#t1) Valid placement and logarithmic overhead with high probability per update | Lean 4 proofs in [Main.lean](verification/lean/TinyRealloc/Main.lean) |

## Verification

Run from the repository root.

```sh
python3 tools/verify.py memory-reallocation-tiny-objects-whp-log-overhead
```

The [verification guide](verification/README.md) maps the proof to the allocator definitions and gives a boundary example.

## Citation

```bibtex
@misc{tinyrealloc2026,
  author = {{scidis}},
  title = {Logarithmic Overhead with High Probability for Tiny Object Reallocation},
  year = {2026},
  date = {2026-12-26},
  url = {https://github.com/OleSpjeldnas/scidis-discoveries/tree/main/discoveries/memory-reallocation-tiny-objects-whp-log-overhead}
}
```
