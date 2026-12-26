# Polynomial-Time Recovery at the Information Threshold for Sublinear Quantitative Group Testing

A quantitative group test counts how many defective items belong to a chosen subset. Suppose exactly $k=\lfloor n^\theta\rfloor$ of the $n$ items are defective, with every support of that size equally likely. How many counts suffice to find them all when every test must be fixed in advance?

For every fixed $0<\theta<1$ and $\delta>0$, the construction uses at most $(1+\delta)2(1-\theta)k/\theta$ pools for all sufficiently large populations. Both design and decoding take polynomial time. The probability of recovering every label is at least $1-O(1/n)$ over the support and algorithmic randomness.

**The population size required for this guarantee is unknown and could be extremely large.** The result concerns the leading constant in an asymptotic test budget.

## Why the constant matters

The earlier SCIENT guarantee includes an extra factor of $(1+\sqrt{\theta})/(1-\sqrt{\theta})$ above the information threshold, apart from slack. At $\theta=1/4$ that factor is three. It grows without bound as the exponent approaches one. The construction here removes that factor for every fixed exponent.

## How recovery works

Partition the items into compartments. Overlapping pools let the decoder use already recovered labels to estimate the next compartment. One wrong estimate could affect several later compartments, so the decoder corrects each estimate before moving on.

The proof bounds the chance that many items in a compartment are wrong together. This lets the design reserve a small number of local pools everywhere. One count for the entire compartment lets the decoder convert binary measurements into signed measurements by subtraction. Iterative hard thresholding then identifies the sparse vector of corrections. Across all compartments these extra pools cost $o(k)$. Only the computation proceeds sequentially.

## Claims and evidence

| Claim | Evidence |
| --- | --- |
| [T1](paper.md#t1) Exact recovery within fixed relative slack | Analytical proof in Section 4, with auxiliary numerical checks |

## Scope and Limitations

Counts must be exact. The probability guarantee averages over uniformly random supports. It gives no worst-case guarantee for a specified support or noise tolerance. Two blind internal reviews used the same model, which also assessed prior work. The proof remains unformalized and the original machine-verification criterion remains unmet.

## Verification

Run from the repository root.

```sh
python3 tools/verify.py sublinear-qgt-polynomial-time-information-threshold
```

The [verification guide](verification/README.md) separates finite checks from the mathematical arguments requiring inspection.

## BibTeX

```bibtex
@misc{sublinearQGT2026,
  title = {Polynomial-Time Recovery at the Information Threshold for Sublinear Quantitative Group Testing},
  year = {2026},
  date = {2026-12-26},
  note = {Version 1.0.0}
}
```
