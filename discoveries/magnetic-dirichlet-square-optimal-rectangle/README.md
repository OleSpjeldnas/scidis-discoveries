# The square minimizes magnetic Dirichlet ground state energy among rectangles of equal area

Stretch a square horizontally and compress it vertically to preserve its area. Can the lowest energy of a particle confined by Dirichlet walls go down when a uniform magnetic field is present? The computer-assisted proof gives a negative answer for every field strength. The square is a minimizer even when the field is arbitrarily strong.

## Why the strong field matters

For a fixed rectangle in a strong positive field, the ground energy is the field strength plus an exponentially small correction. Two shapes can agree to many decimal places in energy. There is a second difficulty close to the square. Exchanging the sides leaves the energy unchanged, so a first derivative at the square cannot distinguish the shapes.

The proof deals with both difficulties by studying the reciprocal of the correction. Near the square it bounds the curvature of the logarithm of this reciprocal. Farther away it compares upper and lower bounds directly. For moderate fields, a separate argument isolates one potentially troublesome direction in each symmetry class and controls the remaining directions by a spectral gap.

## Claims and evidence

| Claim | Evidence |
| --- | --- |
| [T1](paper.md#t1) Equal area | Oscillator comparison for long rectangles, 198 moderate-field certificates and 279 large-field tasks |
| [C1](paper.md#c1) Equal perimeter | Scaling T1 and enlarging the square by domain inclusion |

## Scope and limitations

**The proof relies on written mathematics and numerical error bounds. No part has been checked by a proof assistant.** The computations assume binary64 arithmetic, specified accuracy of numerical libraries and correct Arb ball arithmetic. Internal model reviews overlapped in personnel and model family. The theorem leaves uniqueness and quantitative stability open. It concerns the first eigenvalue on rectangles with a constant field and Dirichlet boundary conditions.

## Verification

From the repository root run

```sh
python3 tools/verify.py magnetic-dirichlet-square-optimal-rectangle
```

This quick check reconstructs both subdivision plans and checks their coverage and compatibility. It assumes the planned inequalities succeed. To evaluate them from scratch, follow the [full replay instructions](verification/README.md). The study's offline replay took about 49 minutes. The [paper](paper.md) links to the full derivations, rounding analysis and supplementary bounds required to interpret a successful run.

## Citation

```bibtex
@misc{magneticDirichletSquare2026,
  title = {The square minimizes magnetic Dirichlet ground state energy among rectangles of equal area},
  year = {2026},
  month = dec,
  day = {26},
  date = {2026-12-26},
  version = {1.0.0}
}
```
