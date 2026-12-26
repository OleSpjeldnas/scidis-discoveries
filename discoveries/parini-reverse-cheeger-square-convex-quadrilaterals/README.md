# The square uniquely minimizes the reverse Cheeger ratio among convex quadrilaterals

For every convex quadrilateral $Q$,
$$
\frac{\lambda_1(Q)}{h(Q)^2}\ge\frac{2\pi^2}{(2+\sqrt{\pi})^2}=1.38701727354\ldots
$$
Equality holds exactly for squares. This answers the four-sided case of the regular polygon question discussed by Parini.

## Scope and Limitations

**This is a computer-assisted proof.** Its analytic reductions require mathematical review. The interval calculation assumes correctly rounded IEEE binary64 operations with floating-point contraction disabled. No part has been checked in a proof assistant. The study received internal review, with limitations on reviewer independence and audit order described in [Section 5](paper.md#5-limitations-and-open-questions).

The result covers arbitrarily thin convex quadrilaterals and shapes approaching a triangle. It leaves open the general planar convex problem and the corresponding questions for polygons with five or more sides. It gives no estimate of how much the ratio increases with distance from a square.

## Why the ratio is difficult

The first Dirichlet eigenvalue measures the lowest vibration mode of a membrane fixed along its boundary. The Cheeger constant is the least perimeter per unit area attainable by a region inside the shape. Rescaling the membrane leaves their ratio above unchanged. Changing its shape affects both quantities, so minimizing the eigenvalue at fixed area alone cannot decide the comparison.

The proof follows the sides as they move inward. If one disappears soon enough, removing that side’s constraint produces a larger triangle with the same Cheeger constant. The eigenvalue strictly decreases, so a separate triangle calculation settles these cases. Elsewhere the verifier bounds the eigenvalue using slices or finite elements. Near the square the gap tends to zero. Symmetry removes the linear term, allowing the program to test the remaining gap after dividing by the squared displacement.

## Claims and evidence

| Claim | Evidence |
| --- | --- |
| [T1](paper.md#t1) — sharp inequality and unique equality case | Written reductions and an interval cover of 15,984 subroots with 9,908,238 leaves |

## Verification

From the repository root run

```sh
python3 tools/verify.py parini-reverse-cheeger-square-convex-quadrilaterals
```

This checks the archived certificate and source hashes and reruns the square test and eight subroots. The theorem still requires manual review. The [verification guide](verification/README.md) gives the separate full replay command. The recorded full calculation used about six CPU hours.

## Citation

```bibtex
@misc{scidis_parini_square_2026,
  author = {{scidis}},
  title = {The square uniquely minimizes the reverse Cheeger ratio among convex quadrilaterals},
  year = {2026},
  month = {12},
  note = {scidis Discoveries, version 1.0.0, published 2026-12-26}
}
```
