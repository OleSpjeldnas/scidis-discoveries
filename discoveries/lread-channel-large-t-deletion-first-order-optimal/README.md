# First-order deletion codes for the large-deletion read channel

A window reader emits every overlapping substring of a given length. With the windows in order, a receiver can often reconstruct a missing report from its neighbors. When missing windows occur in bursts, different input words can give the same surviving reports. The question is how many check symbols are needed to make that ambiguity impossible within a code.

We prove that for a window of length ℓ and a fixed deletion count t strictly above half the window length and at most ℓ−2, there are q-ary codes whose redundancy is at most t log_q n plus a term of smaller order than log n. This matches the leading coefficient in the converse of Xie and Chen for the deletion channel. The code family may depend on the fixed known boundary words. It works against every placement of the t missing reports.

## Scope and limitations

The proof gives existence. It provides no efficient procedure for choosing the code or for encoding and decoding with it. It treats deletions of whole read windows, and it does not cover mixed edits or the endpoint t = ℓ−1. The formal statement is an eventual power inequality for one family of codes. The redundancy interpretation follows by taking logarithms, and the matching converse comes from prior work.

The construction compresses short periodic runs and records their lengths. The periodicity bound ensures that several classes of confusable pairs can be distinguished from this information. A checksum and a prime-product residue cover these pairs, while a choice of modulus and offset limits the number of remaining collisions. Removing an endpoint of each remaining collision leaves a large class with unique decoding in the channel model. This accounts for the leading redundancy coefficient without specifying a practical coding algorithm.

## Evidence

| Claim | Statement | Evidence |
| --- | --- | --- |
| T1 | A single family corrects t read deletions and satisfies the eventual power inequality for every positive integer k. | Lean formalization and internal model review |

Read the [paper](paper.md) for the definitions and construction and the [verification guide](verification/README.md) for the declaration and audit scope.

From the repository root:

```sh
python3 tools/verify.py lread-channel-large-t-deletion-first-order-optimal --publish
```

## Citation

```bibtex
@misc{scidis2026lread,
  author = {{scidis}},
  title = {First-order deletion codes for the large-deletion read channel},
  year = {2026},
  note = {Version 1.0.0}
}
```
