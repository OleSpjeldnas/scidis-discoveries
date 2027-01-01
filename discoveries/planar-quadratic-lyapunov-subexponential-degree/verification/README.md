# Verification

Claims C1 and C2 are established by a self-contained analytic proof in [paper.md](../paper.md). There is **no** Lean 4 formalization.

## Auxiliary computational checks

Run from the package root with Python 3.10+ (standard library only, deterministic, no external data or network access):

```bash
python3 verification/check_witnesses.py
```

The script emits a single JSON object with `"status": "PASS"` and `"all_checks_passed": true`. It checks algebraic identities, regression identities for repaired steps, and concrete witness computations referenced in the proof:

1. **Quadratic second-derivative polarization identity** $D^2 f[v,w] = \frac{1}{2}(Df(v) - Df(-v))w$ on representative degree-$\le 2$ fields.
2. **Binary cubic derivative identity** $DC(p)w = \det(Ap, DF(p)w)$ at equilibria $Ap + Q(p) = 0$ for $C(u) = \det(Au, Q(u))$.
3. **Origin-jet correction identity** $E_*(z) = R(z) - (1-\|z\|^2)^2 (R(0) + \nabla R(0)\cdot z)$: vanishing value and gradient at $0$, preserved gradient on $S^1$.
4. **1D Bernstein falling-factorial derivative identity** for representative polynomials and orders $k \in \{1, 2, 3\}$.
5. **Elementary inequalities** $d^d / d! \le e^d$ ($d = 1,\dots,40$) and $\log(1+\rho) \ge \rho/2$ ($\rho \in (0, 1/2]$).
6. **Concrete witnesses and regressions**:
   - The failed-shortcut family $f_\delta(x,y) = (-x(a-x), -y)$, $a = 1+\delta$: exact flow, multiplier bound, and exponential growth of $\partial_x \int_0^{T} \|\phi_t(1,0)\|^2\,dt$ as $\delta \downarrow 0$.
   - The Zhao–Zhao–Gan (2026) Theorem 1 family $f(z) = y(aI+J)z - \varepsilon z$: finite-difference Jacobian verification that the normal eigenvalue on $y=0$ is $x - \varepsilon$ (limit $x$, not $ax - \varepsilon$), plus numerical nullcline/orthogonal-locus drift-sign regression on both sides of the fold $x = 0$ verifying $\operatorname{sgn}(\det(B, f_\varepsilon)) = -\operatorname{sgn}(w_\varepsilon)\operatorname{sgn}(\tau)$.
   - A concrete sign-changing chord family $F = \ell B$ with $0 \notin L$, verifying the $\det(B, f_j)$ sign-comparison identity on both sides of the fold $\tau = 0$.
   - Proposition 5.4 sign identity $\mathcal{L}_f(-U) = \mathcal{L}_{-f} U$ verified by central finite differences (and confirming $-\mathcal{L}_{-f} U$ has the opposite sign).
   - Section 7 drift-corrected coordinate $\dot{\sigma} = (1 - \gamma_j' h + \gamma_j a_j') v_j + O(h^2)$ regression confirming $O(h)$ cancellation and that the weak condition $v_j < 0$ (even as $v_j \to 0^-$) keeps $\dot{H} \le -(c_1/2)(h^2 + v_j^2)$ on $J_{\mathrm{step}}$.
   - Section 6.3 exterior extension cutoff $\theta(x)\Pi(H)$ regression (fixed and shrinking-ball regimes) checking $H \ge 2\ell$ across all three non-exterior edges including $x \in [-x_1, 0]$, cutoff vanishing on $x \le -x_1/2$ and equality to $1$ on $x \ge 0$, $d_j^{-16m}$ $C^6$-norm scaling exponent, and the Section 9 step 4 bound $e < \min(|\tau(0)|/2, 2Ks_*) \implies r/2 < r < s_*/2 < s_e < s_*$.

## What this script does NOT prove

Finite symbolic and numerical checks **never** establish the infinite, uniform, asymptotic claims C1 and C2. A human or independent referee must verify the analytic proof in `paper.md`, with particular attention to:

- The right-inverse contraction and boundary-interpolating Bernstein approximation (Section 4), including collision of complex roots and Hermite–Genocchi bounds.
- The lifted empirical measure argument, planar recurrence Jordan-curve sector check, and reverse terminal trigonometric interpolation (Section 5).
- The $C^8$ local center/saddle invariant graph construction, finite contact order $2 \le m \le 6$, and shrinking-ball cover with packing and edge-buffer scales (Section 6).
- The tube construction, parameter ordering ($w, b, J, d$, target half-width), and interior step strip (Section 7).
- Completeness of the phase-portrait classification and the $\det(B, f_j)$ drift-sign argument (Section 8).
- Absence of circularity in the parameter/diagonal ordering $(c, b, e, M_j, N_j)$ and the annulus/transition bounds (Section 9).
- The global positivity and radial unboundedness extension (Section 10).
