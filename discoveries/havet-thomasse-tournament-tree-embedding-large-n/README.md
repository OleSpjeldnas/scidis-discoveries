# The Havet–Thomassé Tree Embedding Bound for All Sufficiently Large Orders

How much extra room does a tournament need to contain an oriented tree? For a tree on $n$ vertices with $k$ leaves, the Havet–Thomassé conjecture asks for just $k-1$ extra vertices. This package gives a written argument for that bound once $n$ exceeds a single absolute threshold. The number of leaves can grow with the order of the tree.

## Scope and limitations

**The proof depends on four results in the unrefereed [Liu–Gao preprint](https://arxiv.org/abs/2612.28847v1).** The threshold is unspecified. The argument leaves the small orders open. Internal reviews and finite checks support the manuscript. The theorem has no complete Lean verification.

## Why the uniform threshold matters

Liu and Gao give a stronger bound of $n+k-2$ when $n$ is at least an absolute constant times $k$. That leaves trees for which the leaves make up a substantial fraction of all vertices. Their concentration estimate further narrows the difficulty to trees where a bounded number of vertices carry almost all the leaves.

To see why this matters, imagine many leaves pointing away from a single parent. Placing that parent requires enough unused out-neighbours at one specific vertex. A large supply of unused vertices elsewhere may do nothing to help.

The proof removes the leaves and studies the remaining tree, called the core. A small core admits a direct argument. For larger cores, failure to embed would force the tournament to have nearly regular blocks at its ends, with their sizes determined by the two leaf orientations. The proof then counts exactly how many vertices remain available for a smaller tree. In the tight case, the same count pays for every unsuitable vertex that must be discarded.

## Claims and evidence

| Claim | Evidence |
| --- | --- |
| [T1](paper.md#t1) Uniform large-order embedding at $n+k-1$ | Written proof in [the paper](paper.md) and its [proof appendices](verification/README.md), with five auxiliary Python checks |

## Verification

From the repository root run

```sh
python3 tools/verify.py havet-thomasse-tournament-tree-embedding-large-n
```

The scripts test counting identities, sampled configurations and numerical inequalities. The analytical claim requires manual review. For a focused reading, compare equations (2.1) and (2.2) in [the final argument](verification/endgame.txt), then follow the one-sided arc count in its Section 5.

## Citation

```bibtex
@misc{scidis2026havetthomasse,
  author = {{Scidis}},
  title = {The Havet–Thomassé Tree Embedding Bound for All Sufficiently Large Orders},
  year = {2026},
  date = {2026-12-26},
  version = {1.0.0}
}
```
