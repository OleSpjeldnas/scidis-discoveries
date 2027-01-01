# Verification Guide

The three new headline results (`T1` for $2 < p < \infty$, `T4`, `T5`), the demoted cited alternative proofs for corrected `T2` (prior real work: Mortazavi, 31 December 2026, `arXiv:2612.50271v1`, Thm. 1 at $\tau = 0, n = 3$), and the demoted cited corollary `T3` (corollary of Bucur–Laugesen, 21 October 2026, `arXiv:2610.29783v1`, Thm. 3) in `paper.md` are established by self-contained analytical proofs (not formalized in a proof assistant). Two standard-library Python 3 scripts provide supporting exact arithmetic verification.

## Claim-to-evidence map

| Claim | Method | Script / location | What is verified |
|---|---|---|---|
| `T1` ($q=2$, $2 \le p < \infty$; new for $2 < p < \infty$) | `analytical-proof` | `paper.md` §4.1 (and independent second proof in Appendix A) | Full proof for real and complex functions on arbitrary nonempty bounded open $\Omega \subset \mathbb{R}^3$. Does not settle Conjecture 13 of `arXiv:2610.29783v1`. |
| `T2` ($(p,q)=(1,2)$, **demoted cited alternative proof; no novelty claim**) | `analytical-proof` | `paper.md` §4.2 (and real alternative proof in Appendix B) | Sharp corrected bound $(\int_\Omega |u|)^2 \le \frac{|\Omega|R^4}{525}\int_\Omega |\Delta u|^2 = \frac{4\pi R^7}{1575}\int_\Omega |\Delta u|^2$ (prior real result: Mortazavi 2026); chord/rearrangement proof in §4.2 also covers complex functions. |
| `T3` ($q=\infty$, $2 \le p < \infty$, **demoted cited corollary; no novelty claim**) | `analytical-proof` | `paper.md` §4.3 | Explicit extreme-point derivation from Theorem 3 of Bucur–Laugesen (`arXiv:2610.29783v1`) plus retained alternative direct proof for real functions under both $W_0^{2,r}$-intersection and globally $C^{1,1}$ zero-extension clamped spaces. |
| `T4` ($p\delta \ge 4K(r)$, $3/2 < q < \infty$; new) | `analytical-proof` | `paper.md` §4.4 | Full proof for real functions via a one-sided norm differential identity and explicit center bounds. |
| `T5` (failure just beyond $p=3$ near $q=1$; new, builds on Uyar's dipole mechanism) | `analytical-proof` | `paper.md` §5 | Asymptotic and explicit ($r \ge 10^{60}, 0 \le r(p-3) \le 1/10$) refutation extending strictly beyond Uyar (2026)'s $p < 3$ range near $(3,1)$. |
| `C1` (interval certificate for Appendix A) | `exact-computation` | `verification/verify_q2_boxes.py` | 5,792 exact directed-rounding `Decimal` boxes certifying the scalar inequality on $[1/32,1/2]\times[2^{-40},1/2]$. |
| `C2` (exact rational, polynomial, and truncated-series checks, $R^4$ scaling regression, and `T5` explicit margins) | `exact-computation` | `verification/verify_checks.py` | Exact `Fraction` constants in `T1`–`T3`, exact truncated $O(\epsilon^2)$ binomial-series coefficients ($26/9, -65/36$) for `T1`, exact bivariate polynomial checks over $\mathbb{Q}[t,z]$ of both Appendix B transform identities (with a negative control rejecting the cubic mutation $(t-1/10)(t-7/10)(t-6/5)$), nonunit-radius $R^4$ regression for `T2` ($R = 1/2, 1, 2, 10$), and the numerical inequalities in `T5`'s explicit range ($r \ge 10^{60}$, $0 \le r(p-3) \le 1/10$). |

## Reproducing the computational checks

Both scripts use the Python 3 standard library only and must be run with assertions enabled (do not pass `-O`):

```bash
python3 verification/verify_q2_boxes.py
python3 verification/verify_checks.py
```

`C1` and `C2` are supporting exact-arithmetic checks; they do **not** by themselves formalize or prove the analytical theorems `T1`–`T5`.
