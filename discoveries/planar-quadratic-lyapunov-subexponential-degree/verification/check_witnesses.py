#!/usr/bin/env python3
"""Auxiliary algebraic and witness checks for planar-quadratic-lyapunov-subexponential-degree.

These finite checks verify algebraic identities and concrete witnesses cited in
paper.md. They do NOT constitute a proof of Claims C1 or C2.
Standard library only; deterministic; emits JSON on stdout.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction


def check_quadratic_polarization() -> dict:
    # f(x,y) = A z + Q(z) with arbitrary test coefficients
    a11, a12, a21, a22 = Fraction(3, 2), Fraction(-1, 5), Fraction(7, 3), Fraction(4)
    # Q1 = p x^2 + q x y + r y^2, Q2 = s x^2 + t x y + u y^2
    p, q, r = Fraction(2), Fraction(-3, 4), Fraction(5, 7)
    s, t, u = Fraction(-1, 3), Fraction(6, 5), Fraction(-2)

    def Df(x: Fraction, y: Fraction):
        return (
            (a11 + 2 * p * x + q * y, a12 + q * x + 2 * r * y),
            (a21 + 2 * s * x + t * y, a22 + t * x + 2 * u * y),
        )

    def D2f(vx: Fraction, vy: Fraction, wx: Fraction, wy: Fraction):
        return (
            2 * p * vx * wx + q * (vx * wy + vy * wx) + 2 * r * vy * wy,
            2 * s * vx * wx + t * (vx * wy + vy * wx) + 2 * u * vy * wy,
        )

    max_err = Fraction(0)
    samples = [
        ((Fraction(1, 2), Fraction(-1, 3)), (Fraction(2, 5), Fraction(3, 7))),
        ((Fraction(-1), Fraction(0)), (Fraction(0), Fraction(1))),
        ((Fraction(3, 5), Fraction(4, 5)), (Fraction(-4, 5), Fraction(3, 5))),
    ]
    for (vx, vy), (wx, wy) in samples:
        j_pos = Df(vx, vy)
        j_neg = Df(-vx, -vy)
        pol = (
            ((j_pos[0][0] - j_neg[0][0]) * wx + (j_pos[0][1] - j_neg[0][1]) * wy) / 2,
            ((j_pos[1][0] - j_neg[1][0]) * wx + (j_pos[1][1] - j_neg[1][1]) * wy) / 2,
        )
        exact = D2f(vx, vy, wx, wy)
        err = max(abs(pol[0] - exact[0]), abs(pol[1] - exact[1]))
        if err > max_err:
            max_err = err
    return {"passed": max_err == 0, "max_abs_err": float(max_err)}


def check_binary_cubic_derivative() -> dict:
    # F(z) = A z + Q(z) with an equilibrium at p = (1, 0) so A p + Q(p) = 0
    # Choose A = [[1, 2], [-1, 3]] -> A p = (1, -1), so set Q(p) = (-1, 1)
    # Q1 = -x^2 + q1 x y + r1 y^2, Q2 = x^2 + t1 x y + u1 y^2
    a11, a12, a21, a22 = Fraction(1), Fraction(2), Fraction(-1), Fraction(3)
    p1, q1, r1 = Fraction(-1), Fraction(5, 2), Fraction(-3)
    p2, q2, r2 = Fraction(1), Fraction(-2), Fraction(7, 3)

    def A(x, y):
        return (a11 * x + a12 * y, a21 * x + a22 * y)

    def Q(x, y):
        return (p1 * x * x + q1 * x * y + r1 * y * y, p2 * x * x + q2 * x * y + r2 * y * y)

    def DQ(x, y, wx, wy):
        return (
            (2 * p1 * x + q1 * y) * wx + (q1 * x + 2 * r1 * y) * wy,
            (2 * p2 * x + q2 * y) * wx + (q2 * x + 2 * r2 * y) * wy,
        )

    def det(v, w):
        return v[0] * w[1] - v[1] * w[0]

    px, py = Fraction(1), Fraction(0)
    Ap = A(px, py)
    Qp = Q(px, py)
    assert Ap[0] + Qp[0] == 0 and Ap[1] + Qp[1] == 0

    max_err = Fraction(0)
    for wx, wy in [(Fraction(0), Fraction(1)), (Fraction(3), Fraction(-2)), (Fraction(1), Fraction(0))]:
        Aw = A(wx, wy)
        DQpw = DQ(px, py, wx, wy)
        DFpw = (Aw[0] + DQpw[0], Aw[1] + DQpw[1])
        # DC(p)w = det(Aw, Qp) + det(Ap, DQpw)
        lhs = det(Aw, Qp) + det(Ap, DQpw)
        rhs = det(Ap, DFpw)
        err = abs(lhs - rhs)
        if err > max_err:
            max_err = err
    return {"passed": max_err == 0, "max_abs_err": float(max_err)}


def check_origin_jet_correction() -> dict:
    # R(x,y) = c0 + c1 x + c2 y + x^2 y - y^3 + 2 x y
    def R_and_grad(x: Fraction, y: Fraction):
        val = Fraction(3, 5) + Fraction(7, 2) * x - Fraction(4, 3) * y + x * x * y - y**3 + 2 * x * y
        gx = Fraction(7, 2) + 2 * x * y + 2 * y
        gy = Fraction(-4, 3) + x * x - 3 * y * y + 2 * x
        return val, (gx, gy)

    r0, (g0x, g0y) = R_and_grad(Fraction(0), Fraction(0))

    def Estar_and_grad(x: Fraction, y: Fraction):
        val, (gx, gy) = R_and_grad(x, y)
        s = 1 - x * x - y * y
        L = r0 + g0x * x + g0y * y
        ev = val - s * s * L
        # d/dx [s^2 L] = -4 x s L + s^2 g0x
        egx = gx - (-4 * x * s * L + s * s * g0x)
        egy = gy - (-4 * y * s * L + s * s * g0y)
        return ev, (egx, egy), (gx, gy)

    ev0, eg0, _ = Estar_and_grad(Fraction(0), Fraction(0))
    origin_ok = ev0 == 0 and eg0 == (Fraction(0), Fraction(0))

    # Pythagorean rational points on S^1
    circle_pts = [
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(-5, 13), Fraction(12, 13)),
        (Fraction(-8, 17), Fraction(-15, 17)),
    ]
    circle_ok = True
    for x, y in circle_pts:
        _, eg, rg = Estar_and_grad(x, y)
        if eg != rg:
            circle_ok = False
    return {"passed": origin_ok and circle_ok, "origin_ok": origin_ok, "circle_ok": circle_ok}


def check_bernstein_derivative_identity() -> dict:
    # g(x) = x^4 - 2 x^3 + 5 x - 1 on [0,1]
    def g(x: Fraction) -> Fraction:
        return x**4 - 2 * x**3 + 5 * x - 1

    def gk(k: int, x: Fraction) -> Fraction:
        if k == 0:
            return g(x)
        if k == 1:
            return 4 * x**3 - 6 * x**2 + 5
        if k == 2:
            return 12 * x**2 - 12 * x
        if k == 3:
            return 24 * x - 12
        raise ValueError(k)

    def bern_basis(i: int, n: int, x: Fraction) -> Fraction:
        return math.comb(n, i) * (x**i) * ((1 - x) ** (n - i))

    def fwd_diff(k: int, i: int, n: int) -> Fraction:
        total = Fraction(0)
        for r in range(k + 1):
            sign = -1 if (k - r) % 2 else 1
            total += sign * math.comb(k, r) * g(Fraction(i + r, n))
        return total

    # Compare exact d^k/dx^k B_n(g) via finite difference step? Use exact polynomial coefficient
    # differentiation via binomial expansion of B_n(g) in powers of x.
    def poly_add(p, q):
        m = max(len(p), len(q))
        return [(p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0)) for i in range(m)]

    def poly_mul(p, q):
        res = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                res[i + j] += a * b
        return res

    def poly_pow(p, e):
        res = [Fraction(1)]
        for _ in range(e):
            res = poly_mul(res, p)
        return res

    def poly_deriv(p, k):
        res = list(p)
        for _ in range(k):
            res = [res[i] * i for i in range(1, len(res))]
        return res

    def poly_eval(p, x: Fraction) -> Fraction:
        val = Fraction(0)
        for c in reversed(p):
            val = val * x + c
        return val

    n = 6
    bn_poly = [Fraction(0)]
    for i in range(n + 1):
        term = poly_mul(poly_pow([Fraction(0), Fraction(1)], i), poly_pow([Fraction(1), Fraction(-1)], n - i))
        coeff = g(Fraction(i, n)) * math.comb(n, i)
        bn_poly = poly_add(bn_poly, [c * coeff for c in term])

    max_err = Fraction(0)
    for k in (1, 2, 3):
        dp = poly_deriv(bn_poly, k)
        fall = math.factorial(n) // math.factorial(n - k)
        for x in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(4, 5), Fraction(1)):
            lhs = poly_eval(dp, x)
            rhs = fall * sum(fwd_diff(k, i, n) * bern_basis(i, n - k, x) for i in range(n - k + 1))
            err = abs(lhs - rhs)
            if err > max_err:
                max_err = err
    return {"passed": max_err == 0, "max_abs_err": float(max_err)}


def check_elementary_inequalities() -> dict:
    fact_ok = all((d**d) / math.factorial(d) <= math.exp(d) for d in range(1, 41))
    log_ok = all(math.log1p(rho) >= rho / 2.0 for rho in [0.001, 0.01, 0.1, 0.25, 0.5])
    return {"passed": fact_ok and log_ok, "fact_ok": fact_ok, "log_ok": log_ok}


def check_failed_shortcut_witness() -> dict:
    # f_delta(x,y) = (-x(a-x), -y), a = 1 + delta, K = 3
    K = 3.0
    ratios = []
    for delta in (1e-1, 1e-2, 1e-3, 1e-4):
        a = 1.0 + delta
        t0 = math.log(a / delta) / a
        lam = math.log(K) / t0
        L = a + 2.0
        X = L / lam
        # At u=1, on [t0, t0+1], x(t) and dx/du(t)
        ts = [t0 + 0.1 * k for k in range(11)]
        min_x = 1e9
        min_dx_times_delta = 1e9
        for t in ts:
            e = math.exp(-a * t)
            den = 1.0 - (1.0 - e) / a
            xt = e / den
            dxt = e / (den * den)
            min_x = min(min_x, xt)
            min_dx_times_delta = min(min_dx_times_delta, dxt * delta)
        # Integral of 2 x(t) dx/du(t) over [t0, t0+1] by Simpson
        vals = []
        for t in ts:
            e = math.exp(-a * t)
            den = 1.0 - (1.0 - e) / a
            vals.append(2.0 * (e / den) * (e / (den * den)))
        dt = 0.1
        integ = (dt / 3.0) * (vals[0] + vals[-1] + 4.0 * sum(vals[1:-1:2]) + 2.0 * sum(vals[2:-2:2]))
        ratios.append({
            "delta": delta,
            "X": round(X, 4),
            "min_x_on_window": round(min_x, 6),
            "min_dx_du_times_delta": round(min_dx_times_delta, 6),
            "integ_times_delta": round(integ * delta, 6),
            "log_integ_over_X": round(math.log(integ) / X, 6),
        })
    passed = all(r["min_x_on_window"] > 0.2 and r["integ_times_delta"] > 0.1 for r in ratios)
    return {"passed": passed, "samples": ratios}


def _bisect_root(fn, lo: float, hi: float, iters: int = 80) -> float:
    flo, fhi = fn(lo), fn(hi)
    if flo == 0.0:
        return lo
    if fhi == 0.0:
        return hi
    if flo * fhi > 0.0:
        raise ValueError(f"Root not bracketed on [{lo}, {hi}]: f(lo)={flo}, f(hi)={fhi}")
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        fmid = fn(mid)
        if fmid == 0.0:
            return mid
        if flo * fmid <= 0.0:
            hi, fhi = mid, fmid
        else:
            lo, flo = mid, fmid
    return 0.5 * (lo + hi)


def check_chord_sign_and_zzg_witness() -> dict:
    # 1. ZZG (2026) Theorem 1: f(z) = y(aI+J)z - eps z, J(x,y) = (-y, x)
    # Real regression: evaluate f directly, compute Df(x, 0) by central finite
    # differences, assert normal eigenvalue is x - eps (limit x, NOT a*x - eps),
    # and numerically solve B.f = 0 and f_y = 0 on both sides of the fold x = 0.
    a = math.log(2.0) / math.pi  # ~0.2206356, clearly != 1
    eps = 1e-3
    step = 1e-6

    def B_zzg(x: float, y: float) -> tuple[float, float]:
        return (a * x - y, a * y + x)

    def f_zzg(x: float, y: float) -> tuple[float, float]:
        bx, by = B_zzg(x, y)
        return (y * bx - eps * x, y * by - eps * y)

    max_jac_err = 0.0
    max_norm_eig_err = 0.0
    min_wrong_ax_gap = float("inf")
    zzg_signs = []
    for x in (-0.8, -0.3, 0.3, 0.8):
        fxp = f_zzg(x + step, 0.0)
        fxm = f_zzg(x - step, 0.0)
        fyp = f_zzg(x, step)
        fym = f_zzg(x, -step)
        j00 = (fxp[0] - fxm[0]) / (2.0 * step)
        j10 = (fxp[1] - fxm[1]) / (2.0 * step)
        j01 = (fyp[0] - fym[0]) / (2.0 * step)
        j11 = (fyp[1] - fym[1]) / (2.0 * step)
        exact = ((-eps, a * x), (0.0, x - eps))
        jac_err = max(
            abs(j00 - exact[0][0]),
            abs(j01 - exact[0][1]),
            abs(j10 - exact[1][0]),
            abs(j11 - exact[1][1]),
        )
        max_jac_err = max(max_jac_err, jac_err)
        max_norm_eig_err = max(max_norm_eig_err, abs(j11 - (x - eps)))
        min_wrong_ax_gap = min(min_wrong_ax_gap, abs(j11 - (a * x - eps)))

        # Solve B . f_zzg(x, y) = 0 numerically for y_gamma(x)
        def g_orth(y: float) -> float:
            bx, by = B_zzg(x, y)
            fx, fy = f_zzg(x, y)
            return bx * fx + by * fy

        y_gamma = _bisect_root(g_orth, -0.05, 0.05)
        bxg, byg = B_zzg(x, y_gamma)
        fxg, fyg = f_zzg(x, y_gamma)
        det_on_gamma = bxg * fyg - byg * fxg
        assert abs(bxg * fxg + byg * fyg) < 1e-12

        # Solve normal nullcline f_zzg_y(x, y) = 0 numerically for y_a(x) near y=0
        y_a = _bisect_root(lambda y: f_zzg(x, y)[1], -0.05, 0.05)
        w, fy_a = f_zzg(x, y_a)
        assert abs(fy_a) < 1e-12

        # tau(x) = e_y . B(x, 0) = x (strictly increasing across x = 0)
        tau = B_zzg(x, 0.0)[1]
        sgn_det = 1 if det_on_gamma > 0.0 else -1
        sgn_w = 1 if w > 0.0 else -1
        sgn_tau = 1 if tau > 0.0 else -1
        zzg_signs.append((x, sgn_det, -sgn_w * sgn_tau))

    zzg_ok = (
        max_jac_err < 1e-8
        and max_norm_eig_err < 1e-8
        and min_wrong_ax_gap > 0.2
        and all(s1 == s2 for _, s1, s2 in zzg_signs)
        and len({s1 for _, s1, _ in zzg_signs}) == 1
    )

    # 2. Concrete 0 not in L sign-changing chord family:
    # z = (u, t + 0.2), so 0 = (0, -0.2) is not on L = {t = 0}.
    # B(u,t) = J z = (-(t+0.2), u), so tau(u) = e_t . B(u,0) = u.
    # f_eps(u,t) = t * B(u,t) - eps * z.
    def f_eps(u, t, ep):
        bx, by = -(t + 0.2), u
        return t * bx - ep * u, t * by - ep * (t + 0.2)

    ep = 1e-4
    prods = []
    for u in (-0.4, -0.2, 0.2, 0.4):
        t_nc = _bisect_root(lambda t: f_eps(u, t, ep)[1], -0.05, 0.05)
        w, fy = f_eps(u, t_nc, ep)
        assert abs(fy) < 1e-13
        tau = u
        t_gam = _bisect_root(
            lambda t: (-(t + 0.2)) * f_eps(u, t, ep)[0] + u * f_eps(u, t, ep)[1],
            -0.05,
            0.05,
        )
        bx0, by0 = -(t_gam + 0.2), u
        fx0, fy0 = f_eps(u, t_gam, ep)
        det_on_gamma = bx0 * fy0 - by0 * fx0
        sgn_det = 1 if det_on_gamma > 0 else -1
        sgn_w = 1 if w > 0 else -1
        sgn_tau = 1 if tau > 0 else -1
        prods.append((u, sgn_det, -sgn_w * sgn_tau))
    chord_ok = all(s1 == s2 for _, s1, s2 in prods) and len({s1 for _, s1, _ in prods}) == 1
    return {
        "passed": zzg_ok and chord_ok,
        "zzg_ok": zzg_ok,
        "max_jac_err": max_jac_err,
        "max_norm_eig_err": max_norm_eig_err,
        "min_wrong_ax_gap": round(min_wrong_ax_gap, 6),
        "zzg_signs": zzg_signs,
        "chord_ok": chord_ok,
        "chord_signs": prods,
    }


def check_prop54_lie_derivative_sign() -> dict:
    # Regression for Prop 5.4: L_f(-U)(z) = L_{-f}(U)(z), NOT -L_{-f}(U)(z).
    def f(x: float, y: float) -> tuple[float, float]:
        return (-x + 0.3 * y - 0.2 * x * y, -1.5 * y - 0.4 * x * x)

    def U(x: float, y: float) -> float:
        return 1.2 + 0.7 * x - 0.5 * y + 0.4 * x * x + 0.6 * x * y + 0.9 * y * y

    def lie_fd(field, func, x: float, y: float, dt: float = 1e-6) -> float:
        vx, vy = field(x, y)
        return (func(x + dt * vx, y + dt * vy) - func(x - dt * vx, y - dt * vy)) / (2.0 * dt)

    max_err = 0.0
    min_wrong_gap = float("inf")
    for x, y in ((0.4, -0.3), (-0.7, 0.5), (0.8, 0.2)):
        lhs = lie_fd(f, lambda a, b: -U(a, b), x, y)
        rhs = lie_fd(lambda a, b: (-f(a, b)[0], -f(a, b)[1]), U, x, y)
        max_err = max(max_err, abs(lhs - rhs))
        min_wrong_gap = min(min_wrong_gap, abs(lhs - (-rhs)))
    passed = max_err < 1e-8 and min_wrong_gap > 0.5
    return {"passed": passed, "max_err": max_err, "min_wrong_sign_gap": round(min_wrong_gap, 6)}


def check_section7_step_closure_regression() -> dict:
    # Regression for Section 7: dot{sigma} = (1 - gamma_j' h + gamma_j a_j') v_j + O(h^2),
    # and the weak sign condition v_j < 0 (even as v_j -> 0^-) suffices for
    # dot{H} <= -(c_1/2)(h^2 + v_j^2) on J_step (no uniform v_j <= -c_st < 0 needed).
    def A_fn(s: float, h: float) -> float:
        return -1.5 - 0.2 * s + 0.3 * h

    def B_fn(s: float, h: float) -> float:
        return 0.8 + 0.4 * s + 0.5 * h

    max_linear_resid_over_h2 = 0.0
    max_dotH_ratio = -float("inf")
    b1 = 0.2
    step_j_prime = 2.0
    d_tube = 0.01

    for eps_j in (1e-2, 1e-4, 1e-6, 1e-9):
        v_const = -eps_j
        a_slope = 0.1 * eps_j  # a_j' -> 0

        def a_fn(s: float) -> float:
            return a_slope * s

        def gamma_fn(s: float) -> float:
            return B_fn(s, 0.0) / (A_fn(s, 0.0) - a_slope * B_fn(s, 0.0))

        def sigma_fn(s: float, t: float) -> float:
            h = t - a_fn(s)
            return s - gamma_fn(s) * h

        def s_dot_fn(s: float, t: float) -> float:
            h = t - a_fn(s)
            return v_const + B_fn(s, h) * h

        def t_dot_fn(s: float, t: float) -> float:
            h = t - a_fn(s)
            return A_fn(s, h) * h

        ds = 1e-7
        dt = 1e-7
        for s in (0.1, 0.4, 0.7):
            g_prime = (gamma_fn(s + ds) - gamma_fn(s - ds)) / (2.0 * ds)
            for h in (-0.05, -0.01, -0.001, 0.001, 0.01, 0.05):
                t = a_fn(s) + h
                sd = s_dot_fn(s, t)
                td = t_dot_fn(s, t)
                dsig_ds = (sigma_fn(s + ds, t) - sigma_fn(s - ds, t)) / (2.0 * ds)
                dsig_dt = (sigma_fn(s, t + dt) - sigma_fn(s, t - dt)) / (2.0 * dt)
                sigma_dot = dsig_ds * sd + dsig_dt * td
                expected_v_coeff = 1.0 - g_prime * h + gamma_fn(s) * a_slope
                assert expected_v_coeff >= 0.5
                resid = sigma_dot - expected_v_coeff * v_const
                max_linear_resid_over_h2 = max(max_linear_resid_over_h2, abs(resid) / (h * h))

                # Check dot{H} = dot{H_0} + d_tube * J_st'(sigma) * sigma_dot
                h_dot = td - a_slope * sd
                H0_dot = 2.0 * h * h_dot - b1 * v_const * sd
                H_dot = H0_dot + d_tube * step_j_prime * sigma_dot
                max_dotH_ratio = max(max_dotH_ratio, H_dot / (h * h + v_const * v_const))

    passed = max_linear_resid_over_h2 < 2.0 and max_dotH_ratio < -0.05
    return {
        "passed": passed,
        "max_linear_resid_over_h2": round(max_linear_resid_over_h2, 6),
        "max_dotH_over_h2_plus_v2": round(max_dotH_ratio, 6),
    }


def check_section63_exterior_cutoff_and_se_bound() -> dict:
    # Regression for Section 6.3 exterior cutoff theta(x)*Pi(H) on extended rectangles
    # (fixed and shrinking-ball regimes) and Section 9 step 4 condition s_e > r/2.
    def smoothstep(u: float) -> float:
        if u <= 0.0:
            return 0.0
        if u >= 1.0:
            return 1.0
        return u * u * u * (10.0 + u * (-15.0 + 6.0 * u))

    def theta_0(u: float) -> float:
        # 0 for u <= -0.5, 1 for u >= 0
        return smoothstep(2.0 * (u + 0.5))

    def eta_fn(s: float, ell: float) -> float:
        # 1 for s <= ell/2, 0 for s >= ell
        return 1.0 - smoothstep((s - 0.5 * ell) / (0.5 * ell))

    # Shrinking-ball parameter inequalities with model delta_j(y) = y^2 + d_j^{m+1} (m=2, c3=2)
    m = 2
    c3 = 2.0
    c6 = c3 / ((4.0 * m) ** m)
    c7 = min(0.5 * c6, 1.0)
    shrink_ok = True
    max_edge_leak = 0.0
    for d_j in (0.1, 0.03, 0.01):
        x1 = c7 * (d_j**m)
        y_star = 0.0
        # delta_j(y) = y^2 + d_j^(m+1), v_j(y) = y + d_j^(m+1)
        y_L, y_R = -0.75 * d_j, 0.75 * d_j
        assert y_L**2 + d_j ** (m + 1) >= c6 * (d_j**m)
        assert y_R**2 + d_j ** (m + 1) >= c6 * (d_j**m)
        Cv = 2.0  # |v_j(w)| <= d_j^(m+1) + d_j <= 2 d_j on [y_L, y_R]
        c8 = 0.5 * (c7**2) / Cv
        b0 = c8 * (d_j ** (2 * m))
        ell = 0.25 * (c7**2) * (d_j ** (2 * m))

        def H_val(x: float, y: float) -> float:
            h = x + y * y + d_j ** (m + 1)
            integ = 0.5 * (y * y - y_star * y_star) + (d_j ** (m + 1)) * (y - y_star)
            return h * h + b0 * integ

        # Check H >= 2*ell on all three edges (x=d_j and y=y_L, y_R across x in [-x1, d_j])
        min_edge_H = float("inf")
        for k in range(21):
            frac = k / 20.0
            xk = -x1 + frac * (d_j + x1)
            yk = y_L + frac * (y_R - y_L)
            for bx, by in ((xk, y_L), (xk, y_R), (d_j, yk)):
                hv = H_val(bx, by)
                min_edge_H = min(min_edge_H, hv)
                max_edge_leak = max(max_edge_leak, eta_fn(hv, ell))
        # Check theta = 0 on x <= -x1/2 and theta = 1 on x >= 0
        theta_ok = theta_0(-0.5) == 0.0 and theta_0(-1.0) == 0.0 and theta_0(0.0) == 1.0 and theta_0(0.2) == 1.0
        # Check C^6 scaling exponent budget: x1^{-6} * ell^{-5} <= C * d_j^{-16 m}
        bound_ratio = ((x1**-6) * (ell**-5)) * (d_j ** (16 * m))
        fixed_ratio = (c7**-6) * ((0.25 * c7 * c7) ** -5)
        if not (min_edge_H >= 2.0 * ell and theta_ok and abs(bound_ratio - fixed_ratio) / fixed_ratio < 1e-12):
            shrink_ok = False

    # Fixed exterior patch check: delta(y) = y^2, y0 = 0.2, x0 = 0.2, x1 < delta_min / 4
    y0, x0 = 0.2, 0.2
    delta_min = y0 * y0
    x1_fix = 0.2 * delta_min
    min_h_y = -x1_fix + 0.75 * delta_min
    min_h_x = 0.5 * x0
    fixed_ok = x1_fix < 0.5 * (0.75 * delta_min) and min_h_y >= 0.5 * delta_min and min_h_x >= 0.5 * x0

    # Section 9 step 4 check: e < min(|tau0|/2, 2*K*s_star) => r/2 < r < s_star/2 < s_e < s_star
    se_ok = True
    for K, tau0, s_star in ((1.5, -0.4, 0.3), (3.0, -0.8, 1.0), (10.0, -0.1, 0.05)):
        e = 0.9 * min(0.5 * abs(tau0), 2.0 * K * s_star)
        r = e / (4.0 * K)
        s_e = s_star * (1.0 - e / abs(tau0))
        if not (0.5 * r < r < 0.5 * s_star < s_e < s_star):
            se_ok = False

    passed = shrink_ok and fixed_ok and se_ok and max_edge_leak == 0.0
    return {
        "passed": passed,
        "shrink_ok": shrink_ok,
        "fixed_ok": fixed_ok,
        "se_ok": se_ok,
        "max_edge_leak": max_edge_leak,
    }


def main() -> int:
    results = {
        "quadratic_polarization": check_quadratic_polarization(),
        "binary_cubic_derivative": check_binary_cubic_derivative(),
        "origin_jet_correction": check_origin_jet_correction(),
        "bernstein_derivative_identity": check_bernstein_derivative_identity(),
        "elementary_inequalities": check_elementary_inequalities(),
        "failed_shortcut_witness": check_failed_shortcut_witness(),
        "chord_sign_and_zzg_witness": check_chord_sign_and_zzg_witness(),
        "prop54_lie_derivative_sign": check_prop54_lie_derivative_sign(),
        "section7_step_closure_regression": check_section7_step_closure_regression(),
        "section63_exterior_cutoff_and_se_bound": check_section63_exterior_cutoff_and_se_bound(),
    }
    all_passed = all(v["passed"] for v in results.values())
    out = {
        "status": "PASS" if all_passed else "FAIL",
        "all_checks_passed": all_passed,
        "scope": "Auxiliary algebraic identities and concrete witnesses only; does not prove C1 or C2.",
        "checks": results,
    }
    print(json.dumps(out, indent=2))
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
