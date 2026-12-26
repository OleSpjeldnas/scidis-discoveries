# The Bolza surface uniquely maximizes the spectral gap in genus two

How large can the first positive Laplace eigenvalue be on a closed hyperbolic surface of genus two? The computer-assisted proof in this package identifies a unique maximizer up to isometry. It is the Bolza surface, the smooth completion of $y^2=x^5-x$. Its first positive eigenvalue lies between 3.83888725 and 3.83888727 when curvature is fixed at $-1$.

The result includes connected orientable orbifolds whose underlying surface has genus two. Even one cone point raises the area enough for a degree-two map to the sphere to give an upper bound of 3.2. The difficult comparison is among smooth surfaces.

## Scope and limitations

**The global comparison relies on Pioline’s published theta lift and Fourier expansion.** The derivation leaves gradient estimates for a boundary integral implicit. The paper explains where that input enters and how the expansion extends beyond the cusp. The numerical replay assumes IEEE binary64 arithmetic with contraction disabled. No proof assistant checks the analytic argument. Internal automated readers shared a model family with the audit that proposed repairs.

## Why the comparison works

The earlier upper bound of Kravchuk, Mazáč and Pal was within about one hundred-thousandth of the Bolza value. A narrow numerical interval still permits a different surface to win by a tiny amount.

The proof uses the spectral gap to constrain a second quantity, the Kawazumi–Zhang invariant. Any surface matching or beating Bolza must have invariant below 0.519866. A cover in period coordinates then places the surface or its mirror within radius 0.022 of Bolza. Inside that neighborhood a comparison using three eigenfunctions gives strict inequality for every other surface.

## Claims and evidence

| Claim | Evidence |
| --- | --- |
| [T1](paper.md#t1) Sharp maximum, uniqueness and eigenvalue enclosure | Analytical proof with computational bounds |
| [C1](paper.md#c1) Numerical certificates and complete cover | Rational arithmetic, ball bounds and interval subdivision |

## Verification

From the repository root run

```sh
python3 tools/verify.py bolza-surface-maximizes-lambda1-genus-two-orbifolds
```

The [replay guide](verification/README.md) lists dependencies and explains how to inspect individual tests. The cover performs 1,134,778 bound evaluations and leaves no unresolved boxes. Two controls test the same small box around Bolza at different thresholds.

## Citation

```bibtex
@misc{scidisBolza2026,
  author = {{Scidis}},
  title = {The Bolza surface uniquely maximizes the spectral gap in genus two},
  year = {2026},
  date = {2026-12-26},
  version = {1.0.0}
}
```
