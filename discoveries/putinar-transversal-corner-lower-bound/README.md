# Putinar Degree Lower Bound Ω(ε^{-1/4}) for g₁g₂ + ε at Transversal Corners

Optimization · Research result · 2026-12-17 · v1.0.0

Suppose two polynomial constraints $g_1,g_2$ meet transversally at a point $z$, and every other constraint is positive at $z$. Then any Putinar certificate of $g_1g_2+\varepsilon$ must have degree at least $c\,\varepsilon^{-1/4}$ for all small $\varepsilon>0$. This is the lower half of Conjecture 2 of Baldi and Kočvara. The statement is formalized in Lean, and it needs no Archimedean hypothesis.

## Scope and limitations

The constants $c$ and $\varepsilon_0$ depend on $g$ and $z$. The proof makes them extremely small and does not optimize them, so the theorem is an asymptotic statement and says nothing about practical degrees. It bounds the degree of a certificate if one exists. When the quadratic module is not Archimedean, it does not assert that a certificate exists. The tight rate $\Theta(\varepsilon^{-1/4})$ holds only for Archimedean modules. It combines the Lean lower bound with a published upper bound through a written argument that is not machine-checked. Only the product form $g_1g_2+\varepsilon$ is treated. The Lean proof imports lemmas from an external Apache-2.0 Lean package. The conjecture is recent, and the forward-citation search was partial, so concurrent work is possible.

## Why this matters

Putinar's theorem certifies polynomial positivity with sums of squares, but the required degree can grow as the target approaches zero. Blomenhofer et al. proved an $O(\varepsilon^{-1/4})$ upper bound and a matching lower bound only for a hypercube. Baldi and Kočvara conjectured the same rate at every transversal corner, based on high-precision numerical experiments. The Lean theorem proves the lower half for all such corners. Both hypotheses are necessary: if $g_1=g_2=x$, or if another generator vanishes at $z$ as in $g_3=xy$, then certificates of bounded degree exist.

## Evidence

| Claim | Result | Evidence |
| --- | --- | --- |
| T1 | Degree $\ge c\,\varepsilon^{-1/4}$ for $\varepsilon\in(0,\varepsilon_0)$ at any transversal corner, with no Archimedean hypothesis. | Lean formalization |
| T2 | For Archimedean $Q(g)$, the minimal degree is $\Theta(\varepsilon^{-1/4})$. | Analytical proof, using a cited upper bound |

## How the proof works

Restrict to a plane through $z$ spanned by dual directions to the two gradients. There $g_1,g_2$ behave like the coordinate functions up to quadratic error, and restriction does not raise degree. At a point just outside the quarter-plane, the certificate forces the multiplier of $g_1$ to be at least of order $a$. A Fejér-kernel-damped Markov inequality bounds how fast a degree-$d$ sum of squares can grow along the diagonal and along a tilted chord. Carried back to the outside point, these bounds contradict the lower bound unless $\varepsilon d^4$ exceeds an explicit constant.

## Verify this result

Run the verifier from the repository root.

```bash
python3 tools/verify.py putinar-transversal-corner-lower-bound
```

The original sources passed an offline kernel replay and an axiom audit, and received two internal AI-assisted blind reviews. The [manuscript](paper.md) gives the full argument, and the [verification guide](verification/README.md) explains the Lean workspace and its pinned dependencies.

## Citation

```bibtex
@misc{exoweight_putinar_corner_lower_bound_2026,
  title  = {Putinar Degree Lower Bound $\Omega(\varepsilon^{-1/4})$ for $g_1 g_2 + \varepsilon$ at Transversal Corners},
  author = {Exoweight},
  year   = {2026},
  month  = dec,
  note   = {Exoweight Discoveries, version 1.0.0, published 2026-12-17}
}
```
