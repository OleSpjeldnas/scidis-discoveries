# How much can one edit increase the number of cyclic BWT runs?

A single letter can change the order of many cyclic rotations of a word. What happens to the equal-letter runs in their last column? Let the original word have length $n$ and let $r$ count those runs. For $n\ge2$ and $r\ge2$, after one insertion, deletion or substitution the new count is at most

$$
12000\,r\,\frac{\log n}{\log r}.
$$

The denominator matters even if the run count grows very slowly. Divide the multiplicative change by $\log n$. The result is at most $12000/\log r$, which tends to zero whenever $r$ tends to infinity. This answers the multiplicative question in the conclusion of [Giuliani et al.](https://arxiv.org/pdf/2404.10426v2#page=29). Even choosing a different alphabet and a different edit for each word cannot sustain a logarithmic factor.

For a concrete threshold, suppose the initial run count is at least the square root of the length. The ratio is then at most 24000, regardless of length. The value illustrates how the dependence on length disappears. The proof makes no attempt to minimize the constant.

## How the count works

Rotate the two words to put the edit at the end. Merge their sorted rows and mark each row by its final letter. The proof counts positions where new rows enter the old order and changes of letter among rows entering together. The crucial step groups changes involving widely different suffix lengths by the original run and a length scale. This lets several insertion positions share one bound.

## Claims and evidence

| Claim | Conclusion | Evidence |
| --- | --- | --- |
| [T1](paper.md#t1) | Uniform bound for one edit | Lean theorem |
| [T2](paper.md#t2) | Sublogarithmic ratio for diverging run counts | Lean limit proof |
| [C1](paper.md#c1) | Ratio at most $12000/c$ for $r\ge n^c$, $c>0$ | Analytical deduction |

## Scope and limitations

**Whether one edit can add more than every fixed multiple of the initial run count remains open for growing subpolynomial counts.** Tightness at intermediate growth rates is unknown. The transform uses all rotations with multiplicity, no end marker and no merging of the first and last runs. The result gives no index memory guarantee. Priority remains unverified and the internal reviews overlap with argument authorship.

## Verification

Run from the repository root.

```sh
python3 tools/verify.py bwt-runs-single-edit-polynomial-r-constant-sensitivity
```

The [verification guide](verification/README.md) maps the proof to its Lean modules.

## Citation

```bibtex
@misc{cyclicBwtEdit2026,
  title = {How much can one edit increase the number of cyclic {BWT} runs?},
  year = {2026},
  date = {2026-12-26},
  note = {Discovery package version 1.0.0}
}
```
