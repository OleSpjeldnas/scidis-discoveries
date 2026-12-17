# A square-root quantum query lower bound above n/2 for total Boolean functions

Quantum query complexity · Research result · 2026-12-17 · v1.0.0

> For every integer $n\ge 10$, some total Boolean function on $n$ bits requires at least $n/2+\sqrt n/4$ quantum bit queries at worst-case error at most $1/12000$. The result is formalized in Lean 4 and is existential.

## Why this matters

Van Dam's oracle interrogation algorithm recovers the entire input using $n/2+O(\sqrt n)$ quantum queries at any fixed positive error. Computing a single bit could have required a smaller overhead. Deng and coauthors showed that the worst-case overhead among symmetric functions grows as $n^{1/3}$ at sufficiently small fixed error, then asked whether unrestricted total functions could require a square-root overhead. At error $1/12000$, the new lower bound and van Dam's upper bound together determine the order of the worst-case overhead for single-bit outputs. [Van Dam (1998)](https://arxiv.org/abs/quant-ph/9805006) · [Deng et al. (2026), §1.1](https://arxiv.org/html/2611.09809v1#S1.SS1)

## Main results

| Claim | Statement | Evidence |
| :--- | :--- | :--- |
| `T1` | For each $n\ge 10$, some total Boolean function has all feasible query counts, including the minimum, at least $n/2+\sqrt n/4$ at worst-case error $1/12000$. | Lean 4 proof, `BooleanQuantumQueryLB.main` |

## How it works

After $T$ queries the real and imaginary parts of the state amplitudes have Walsh degree at most $T$. The final measurement therefore expresses acceptance as a nonnegative weighted sum of squares of low-degree functions. A fourth-moment estimate shows that Walsh characters above the target cutoff still span at least one twenty-fourth of the space of real functions on the cube.

Restricted invertibility selects a set of inputs on which the high-degree projection has a uniform spectral lower bound. This limits the fraction of energy low-degree functions can place on that set. The hard Boolean function is the indicator of the selected set. A signed weight derived from the energy bound forces an error above $1/12000$ for algorithms below the claimed query threshold.

## Scope and limitations

The lower bound is stated at **worst-case error $1/12000$**. The corresponding additive bound at error $1/3$ remains open here, since ordinary amplification multiplies the query count. The hard functions are selected existentially, and efficient evaluation is open. The leading constant $1/4$ is unoptimized.

## Verify this result

From the repository root:

```bash
python3 tools/verify.py boolean-quantum-query-lower-bound
```

[Manuscript](paper.md) · [Claim metadata](discovery.yaml) · [Verification details](verification/README.md)

## Citation and provenance

The AI-assisted proof received two internal model-assisted reviews. Automated verification of the original formalization included an isolated build, kernel checking, and an axiom audit.

```bibtex
@misc{exoweight_boolean_quantum_query_lower_bound_2026,
  title  = {A square-root quantum query lower bound above n/2 for total Boolean functions},
  author = {Exoweight},
  year   = {2026},
  month  = {12},
  note   = {Exoweight Discoveries, version 1.0.0, published 2026-12-17}
}
```
