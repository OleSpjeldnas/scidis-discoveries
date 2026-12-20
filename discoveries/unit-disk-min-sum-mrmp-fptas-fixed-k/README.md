# Fixed-$k$ Unit-Disk Min-Sum Motion Planning Admits a Deterministic Unicriteria FPTAS

## What Was Discovered

We resolve in the affirmative the open question of Bandyapadhyay, Lochet, Saurabh, and Xue (`arXiv:2610.20244v2`, Sec. 8): for every fixed integer $k \ge 1$ and every $\varepsilon \in (0, 1)$, Min-Sum motion planning for $k$ labeled translating unit-disk robots in a compact planar polygonal workspace $W$ with $n$ vertices admits a deterministic unicriteria FPTAS under the **exact contact** convention (closed workspace, disjoint open disk interiors, no clearance or radius relaxation).

In the unit-cost exact Real-RAM model, the algorithm runs in $f(k)\cdot n^{c(k)}\cdot (1/\varepsilon)^{d(k)}$ time and either certifies infeasibility or outputs a collision-free piecewise-algebraic motion plan of Min-Sum cost at most $(1 + \varepsilon)\,\mathrm{opt}(I)$.

## Why It Matters

Polygonal robots yield semi-linear configuration spaces admitting polynomial-size convex covers, which enabled the fixed-$k$ FPTAS of Bandyapadhyay–Lochet–Saurabh–Xue. For unit disks with $k \ge 2$, curved quadratic contact boundaries prevent any finite convex cover, and prior disk algorithms required bicriteria radius relaxation (Agarwal–Holmgren–Steiger, SODA 2026).

Our core geometric engine (**Theorem 5**) replaces convex covers with a polynomial-size $(1+\varepsilon)$-quasiconvex closed cover of any bounded semi-algebraic set $X \subset \mathbb{R}^d$ defined by $m$ polynomials of degree $\le D \ge 2$, combining coefficient-independent grazing-direction measure bounds, a deterministic two-sided direction net, an algebraic clamped-lift lemma, Thom encodings, and derivative-closure strata covering.

## Evidence Summary

| Claim | Kind | Statement | Method |
| --- | --- | --- | --- |
| `T1` | theorem | Deterministic unicriteria FPTAS for fixed-$k$ translating unit-disk Min-Sum MRMP under exact contact in $f(k)\cdot n^{c(k)}\cdot (1/\varepsilon)^{d(k)}$ Real-RAM time. | `analytical-proof` |
| `T2` | theorem | Every bounded semi-algebraic set $X \subset \mathbb{R}^d$ ($m$ polynomials, degree $\le D \ge 2$) admits a $(1+\varepsilon)$-quasiconvex closed semi-algebraic cover of size and construction time $A(d,D)\cdot m^{B(d,D)}\cdot (1/\varepsilon)^{E(d,D)}$. | `analytical-proof` |
| `C1` | construction | Deterministic sanity script verifying approximation-ratio inequalities, recurrence exponents, grazing and clamped-lift stress tests, and two illustrative $k = 2$ instances. | `exact-computation` |

## Scope and Limitations

- **Real-RAM model only:** All runtime bounds assume $O(1)$ exact arithmetic, algebraic root operations, and comparisons of sums of square roots. No bit-complexity bound is claimed.
- **Astronomical exponents:** The recurrence yields $B(2k) \sim 6^{2k}$ and $E(2k) \sim 2^{2k}$ (e.g. $B(4) = 711$, $B(10) = 33{,}860{,}037$), establishing polynomial time for fixed $k$ but not practical performance.
- **Hand proof, not machine-checked:** `T1` and `T2` rely on written proofs and cited Basu–Pollack–Roy (2006) primitives (only finiteness/polynomiality is load-bearing). Two blind internal model-based referee checks found no blocking defect, and one recommended an independent re-derivation of Lemma 2 Step 2 and Theorem 5 Part A. No human or external peer review has been performed.
- **Limited script scope:** `C1` is supporting sanity evidence only; it does not prove `T1` or `T2` or run the Theorem 5 cover. The $k = 2$ swap test is symmetric, has no walls, and is illustrative only.
- **Novelty and literature caveats:** Distinction from classical Lipschitz/$L$-regular decompositions is argued by remark. The forward-citation screen was partial and two priors were inspected as metadata only.

## Verification

```bash
python3 tools/verify.py unit-disk-min-sum-mrmp-fptas-fixed-k --publish
```

## Citation

```bibtex
@misc{scidis2026unitdiskfptas,
  title  = {Fixed-$k$ Unit-Disk Min-Sum Motion Planning Admits a Deterministic Unicriteria FPTAS},
  author = {{scidis}},
  year   = {2026},
  month  = dec,
  note   = {Published 2026-12-20; internally reviewed analytical proof with supporting deterministic checks}
}
```
