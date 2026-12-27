# Uniform calibrated PhaseLift from logarithmically many coded diffraction masks

Can an imaging system draw its masks once and then accept any unit signal, even one chosen after inspecting those masks? For the random model below, the answer is yes. A single high-probability event covers the entire complex unit sphere. This distinction matters because a guarantee for each preselected signal can leave a different set of bad signals for every mask collection.

Each mask multiplies the signal coordinate by coordinate. The detector records the squared magnitude of each Fourier coefficient, losing its phase. PhaseLift represents the signal by the matrix $xx^*$, which is unchanged by a global phase. In these coordinates each intensity is linear in the matrix. The result rules out every other positive semidefinite matrix of trace one, including competitors of higher rank.

## Scope and limitations

**The intensities must be exact and the signal energy known.** The trace constraint supplies that energy. The proof gives no noise stability estimate, solver runtime guarantee or prediction for nonconvex algorithms. The constant in the mask bound is extremely large and unevaluated. The bound describes growth with dimension and offers no practical mask budget.

## Claims and evidence

| Claim | Result | Lean declaration in UniformPhaseLift |
|---|---|---|
| [T1](paper.md#t1) | Simultaneous uniqueness with probability at least $1-n^{-\omega}$ | `uniform_phaselift` |
| [C1](paper.md#c1) | An explicit mask law works in every dimension | `quat_admissible` |

For $n\ge2$ and $\omega\ge1$, take at least $C(M)\omega\ln n$ independent masks. All entries are independent samples from one symmetric, mean-zero law bounded in magnitude by $M\ge\sqrt{2}$. The second and fourth absolute moments are one and two. In even dimensions the complex second moment must vanish as well. For example, erase a coordinate with probability one half and otherwise choose uniformly among the four fourth roots of unity scaled by $\sqrt{2}$.

The proof weights measurements to distinguish any direction from its orthogonal complement. To control all directions together, it groups coordinates by size and changes a few mask entries in each group. Fourier orthogonality lets the proof add the squared changes across groups without paying another logarithmic factor.

## Verification

Run from the repository root with the pinned Lean toolchain and Mathlib.

```sh
python3 tools/verify.py coded-diffraction-uniform-phaselift-log-masks
```

See the [verification guide](verification/README.md) for the definitions and proof modules to inspect.

## Citation

```bibtex
@misc{scidis2026uniformphaselift,
  author = {{Scidis}},
  title = {Uniform calibrated {PhaseLift} from logarithmically many coded diffraction masks},
  date = {2026-12-27},
  year = {2026}
}
```
