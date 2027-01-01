# 3D Clamped-Plate Ball Minimality: Positive Regimes and Failure Just Beyond $p = 3$ Near $q = 1$

For nonempty bounded open sets $\Omega \subset \mathbb{R}^3$ (with equal-volume centered ball $\Omega^*$ of radius $R$) and exponents $1 \le p, q \le \infty$ in the compact Sobolev embedding range $1/q < 1/p + 2/3$, consider the nonlinear clamped-plate eigenvalue
$$\Gamma_{p,q}(\Omega) := \inf_{0 \neq u \in W_0^{2,q}(\Omega) \cap L^p(\Omega)} \frac{\|\Delta u\|_{L^q(\Omega)}}{\|u\|_{L^p(\Omega)}}$$
(with $W_0^{2,q}$ replaced by the clamped space $W_C^{2,\infty}(\Omega)$ when $q = \infty$; for $1 \le q < \infty$ this coincides with the infimum over $C_c^\infty(\Omega)$).

## Abstract and prior work

Bucur and Laugesen (2026, `arXiv:2610.29840v1`) proved ball minimality in $\mathbb{R}^2$ for all $1 \le p,q \le \infty$ (Thm. 1) and in $\mathbb{R}^n$ ($n \ge 3$) for $p = \infty, q > n/2$ (Thm. 2), posing Conjecture 3 for the full compact range. Previously, ball minimality was proved for linear $(2,2)$ in $\mathbb{R}^2$ and $\mathbb{R}^3$ (Ashbaugh–Benguria 1995; Dai–Sun–Zhang 2026 also posted proofs for dimensions 4–5 in `arXiv:2611.29957` and dimensions $\ge 6$ in `arXiv:2612.19965`), at $(1,1)$ in the plane ($n = 2$) (Parini–Ruf–Tarsi 2015, cited in Bucur–Laugesen [25]; Katzourakis–Parini 2017 note in their introduction that in the clamped case the ball positivity and Faber–Krahn results for $p = 1$ were shown only in dimension $n = 2$), and at $(\infty, \infty)$ among $C^{1,1}$ domains in all dimensions (Katzourakis–Parini 2017, cited in Bucur–Laugesen [17, Thm. 1.2]), while uniform-load mean deflection was proved in all dimensions (Ashbaugh–Bucur–Laugesen–Leylekian 2025, `arXiv:2501.15026`). Moreover, three recent preprints precede specific parts of our study:

- **Bounded Laplacian $(p,\infty)$ (`T3`):** On **21 October 2026**, Bucur and Laugesen (`arXiv:2610.29783v1`, Thm. 3) proved paired $L^p$ comparison in $\mathbb{R}^n$ ($n \ge 3$) for mean-zero bang-bang Dirichlet Poisson sources whenever $(3n-1)/4 \le p \le \infty$ (at $n = 3$, $p \ge 2$). By a standard extreme-point reduction (explicitly derived in `paper.md` §4.3), **`T3` is demoted to a cited corollary** and carries **no novelty claim**. (Conjecture 13 of `arXiv:2610.29783v1`, the 3D clamped $L^2$ paired comparison, remains open and is not settled by `T1`.)
- **Static compliance $(1,2)$ (`T2`):** On **31 December 2026**, H. Mortazavi (`arXiv:2612.50271v1`, Thm. 1 at $\tau = 0$) proved the sharp real compliance inequality $(\int_\Omega |v|)^2 \le K_0 \int_\Omega |\Delta v|^2$ on every open set of finite volume in every $n \ge 2$, with equality characterized. At $n = 3$, $K_0 = 4\pi R^7 / 1575 = |\Omega| R^4 / 525$. Accordingly, **`T2` is demoted to a cited alternative proof** and carries **no novelty claim**. (Mortazavi and Uyar's repository README also cite Z. He, Zenodo `doi:10.5281/zenodo.24797578` / version record `24797579`, which are removed tombstones as of 18 December 2026—HTTP 410, reason `spam`, note `User was blocked`—unread and not relied upon here.)
- **Prior refutation of Conjecture 3 and dipole mechanism:** On **19 December 2026**, Ali Uyar (`doi:10.5281/zenodo.25418350`, Lean 4.37.0) publicly refuted Conjecture 3 in $\mathbb{R}^3$ using an explicit equal-volume oblate ellipsoid for $3 - 10^{-300} \le p < 3$ and $1 \le q < 1 + \delta_p$ (including strictly interior $1 < p,q < \infty$), introducing the opposite-pole dipole test with harmonic-moment correction. We do **not** claim priority over the bare refutation of Conjecture 3 or over the dipole-with-harmonic-correction idea.

As of 1 January 2027, to our knowledge based on targeted literature searches, the following **three** headline results (`T1` for $2 < p < \infty$, `T4`, `T5`) in `paper.md` are new (priority provisional; no MathSciNet/zbMATH search was performed). `T2` and `T3` are demoted with no novelty claim:

| ID | Result | Scope | Evidence |
|---|---|---|---|
| `T1` | Ball minimality for $q = 2$, all finite $p \ge 2$ *(new for $2 < p < \infty$; $(2,2)$ is prior)* | Real & complex, no sign assumption (does not settle Conjecture 13 of `2610.29783v1`) | Pure analytic proof (§4.1) + independent second proof (Appendix A) with `C1` |
| `T2` | *(Demoted: cited alternative proof; no novelty claim.)* Static compliance $(p,q) = (1,2)$: $(\int_\Omega |u|)^2 \le \frac{|\Omega|R^4}{525}\int_\Omega |\Delta u|^2 = \frac{4\pi R^7}{1575}\int_\Omega |\Delta u|^2$ | Real case is prior work (Mortazavi, 31 Dec 2026); §4.2 also covers complex $u$ | Chord/rearrangement proof (§4.2) + real implicit-transform proof (Appendix B) |
| `T3` | *(Demoted: cited corollary; no novelty claim.)* Bounded Laplacian $q = \infty$, $2 \le p < \infty$ | Real, both $W_0^{2,r}$-intersection and $C^{1,1}$ zero-extension spaces; corollary of Bucur–Laugesen `2610.29783v1` Thm. 3 | Explicit derivation from Thm. 3 + retained alternative direct proof (§4.3) |
| `T4` | Explicit finite-$p$ region $p\delta \ge 4K(r)$ for every $3/2 < q < \infty$ *(new)* | Real, no sign assumption (includes $q=2, p\ge 18$) | Analytical proof (§4.4) |
| `T5` | Failure persists just beyond $p = 3$ near $(3,1)$ *(new; builds on Uyar's dipole mechanism)* | $0 < q-1 < \eta$, $|p-3| < \eta$, $r(p-3) \le 3-\sigma$; explicitly $r \ge 10^{60}$, $0 \le r(p-3) \le 1/10$ | Analytical proof (§5) + exact rational margins `C2` |
| `C1` | 5,792-box directed-rounding `Decimal` certificate for Appendix A | Finite rectangle $[1/32,1/2]\times[2^{-40},1/2]$ | `python3 verification/verify_q2_boxes.py` |
| `C2` | Exact `Fraction` constants, truncated $O(\epsilon^2)$ series for `T1`, exact polynomial identities in $\mathbb{Q}[t,z]$ with negative control for Appendix B, `T2` $R^4$ scaling regression ($R=1/2,1,2,10$), and `T5` explicit margins | Supporting checks only | `python3 verification/verify_checks.py` |

## Limits and open regions

- None of `T1`–`T5` is formalized in Lean or another proof assistant.
- `T5` proves existence of an improving equal-volume analytic strictly convex spherical-harmonic deformation in a neighborhood of $(3,1)$ without giving an explicit deformation amplitude.
- `T3` and `T4` cover real displacements only.
- Regions including Conjecture 13 of `arXiv:2610.29783v1` (3D clamped $L^2$ paired comparison), $1 < p < 2$ at $q = 2$, $q = 3/2$, $1 < q < 3/2$ outside `T5`, and the critical slope $r(p-3) \ge 3$ remain open here.

## Reproduction

```bash
python3 verification/verify_q2_boxes.py
python3 verification/verify_checks.py
```

See [paper.md](paper.md) for full self-contained proofs and [verification/README.md](verification/README.md) for the verification map.
