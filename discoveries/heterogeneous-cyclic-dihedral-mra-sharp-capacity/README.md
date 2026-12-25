# Sharp leading-order capacity of heterogeneous multireference alignment with shifts and reflections

In heterogeneous multireference alignment, each observation is an unlabeled copy of one of K unknown signals of length p, moved by a random cyclic shift or a random shift and reflection. How many signals can the averaged second and third moments separate? Bandeira et al. conjectured an exact threshold for shifts (their Conjecture 4.9) and verified it by exact computation up to K = 15 and up to the corresponding critical p value. Counting suggests p/6 signals with shifts and p/12 with reflections; to our knowledge, no capacity linear in p had been proved.

## Result

Write b = 1 for shifts and b = 2 for shifts with reflections. Fix any positive weights and take generic real signals. The second and third moments then determine the weights, and the signals up to relabeling and an independent shift (and reflection) of each, whenever K ≤ p/(6b) − 64√p or p ≥ 60⌈bK/2⌉ + 240. If K > p/(6b) + 4, the first three moments cannot recover even a finite list of candidates, even with known weights. The capacity is therefore p/(6b) + O(√p). The same sufficient conditions hold over the complex numbers, and a corollary covers folded observations x_j + x_{c−j}.

## Proof and evidence

The proof shows the moment map has full rank on a base set of frequencies, then excludes distant rivals by varying the other frequencies. In the asymptotic range, a stationarity argument after Blomenhofer and Casarotti, with a support estimate from incomplete Gauss sums, upgrades a nearly full rank bound to full rank. That bound comes from a block construction resting on six 36×36 polynomial determinants, which a standalone script evaluates exactly. A second construction handles shorter lengths.

| Claim | Statement | Evidence |
| :--- | :--- | :--- |
| `T1` | Recovery when K ≤ p/(6b) − 64√p | `analytical-proof` |
| `T2` | Recovery when p ≥ 60⌈bK/2⌉ + 240 | `analytical-proof` |
| `N1` | No finite-list recovery when K > p/(6b) + 4 | `analytical-proof` |
| `T3` | Complex version of `T1` and `T2` | `analytical-proof` |
| `T4` | Folding corollary | `analytical-proof` |
| `T5` | Capacity p/(6b) + O(√p) | `analytical-proof` |
| `C1` | Six exact nonzero determinants | `exact-computation` |

The [paper](paper.md) gives the full proof and shows why the six determinants cover every case. The [verification guide](verification/README.md) explains the checks.

## Scope and Limitations

- **Only the leading constant is settled.** The exact finite threshold of Conjecture 4.9 stays open within an O(√p) window. Bandeira et al. state no reflection version, so b = 2 answers a natural analogue.
- **The sharp bound needs very large lengths.** It is nonvacuous only for p > (384b)² and beats the linear bound of `T2` only for roughly p > (480b)².
- **Hand-written, non-constructive proof.** Only the six determinants are machine-checked. The finite diagnostics cover small lengths only.
- **Population and generic statements only**, for each fixed weight vector, with no stability, sample-complexity or algorithmic guarantee.
- The stationarity method and the converse count build on prior work.

This result was developed with AI assistance. Blinded internal proof review by AI models from two different model families found no blocking defect. No human or external peer review has been performed.

## Verify

```bash
python3 tools/verify.py heterogeneous-cyclic-dihedral-mra-sharp-capacity
```

## Citation (BibTeX)

```bibtex
@misc{heterogeneous-cyclic-dihedral-mra-sharp-capacity,
  author = {scidis},
  title = {Sharp leading-order capacity of heterogeneous multireference alignment with shifts and reflections},
  year = {2026},
  howpublished = {scidis research result, version 1.0.0, published 2026-12-25}
}
```
