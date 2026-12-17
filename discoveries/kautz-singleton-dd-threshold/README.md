# Definite Defectives on Kautz–Singleton Matches the Random-Design Achievability Constant

Coding theory · Research result · 2026-12-17 · v1.0.0

Definite Defectives (DD) can recover a uniformly random defective set from an explicit Kautz–Singleton test design at the same leading sufficient test count as the published random near-constant-column design. For $N=q^k$ items, fixed $k\ge 2$, and $d/q\to\ln 2$, the error tends to zero with at most $((1-1/k)/\ln 2+\varepsilon)d\log_2 N$ tests for any fixed $\varepsilon>0$.

## Scope and limitations

This is an asymptotic achievability result for noiseless tests, uniform defective sets, and the load $d/q\to\ln 2$. The sparsity exponents covered are $1/k$ for fixed integers $k\ge 2$. A matching lower bound for this design and decoder remains open. The asymptotic guarantee can converge slowly, and the theorem gives existential size and load cutoffs for a specified error tolerance.

## Why this matters

Each Kautz–Singleton item is represented by a low-degree polynomial. Tests ask whether any defective polynomial takes a specified value at a specified evaluation point. The design can be generated from the field and evaluation points without randomly drawing the test matrix. The earlier analysis of DD for this design gave a sufficient coefficient of $1/\ln 2$. The sharper bound answers the comparison posed by Tran and Scarlett for the covered regime. At $k=2$ it halves that previously proved coefficient. It holds for every choice of distinct evaluation points. [Tran and Scarlett, Theorem 4 and Section III-E](https://arxiv.org/abs/2611.25468v2)

## Evidence

| Claim | Result | Evidence |
| --- | --- | --- |
| T1 | One block-length rule gives the stated budget and an arbitrarily small error uniformly over evaluation points once field size and load meet the theorem's cutoffs. | Lean formalization |
| T2 | The sequence limit yields vanishing error at the random-design sufficient coefficient for $\theta=1/k$. | Analytical corollary |

## How the proof works

A defective is recovered if it has a test in which it is the only possible defective. A missed item either has few tests private among the true defectives, or enough surviving nondefectives collectively mask those private tests. Two different degree-$<k$ polynomials agree at at most $k-1$ evaluation points. This limits how many tests each masker can block. The proof bounds simultaneous test coverage under sampling without replacement, then sums over the possible failures.

## Verify this result

Run the verifier from the repository root.

```bash
python3 tools/verify.py kautz-singleton-dd-threshold
```

The original formalization passed automated kernel replay and an axiom audit, and received internal AI-assisted review. The [manuscript](paper.md) derives the asymptotic comparison, and the [verification guide](verification/README.md) maps the checked theorem to the decoder and probability definitions.

## Citation

```bibtex
@misc{exoweight_kautz_singleton_dd_2026,
  title  = {Definite Defectives on {Kautz–Singleton} Matches the Random-Design Achievability Constant},
  author = {Exoweight},
  year   = {2026},
  month  = dec,
  note   = {Exoweight Discoveries, version 1.0.0, published 2026-12-17}
}
```
