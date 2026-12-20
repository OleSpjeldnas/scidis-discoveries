#!/usr/bin/env python3
"""Deterministic exact-arithmetic checker for the pure epsilon-unlearning condition-number lower bound.

Stdlib only. Every pass/fail decision uses fractions.Fraction or Python ints
(no floats). Irrational quantities (square roots, e^{-eps} with
eps = (d+1) ln K', K'^{p/q}) are eliminated by squaring / raising both sides to
integer powers.

Usage:  python3 verification/verify.py [--out PATH]
"""
import argparse
import itertools
import json
import math
import os
from fractions import Fraction as Fr

ETA = Fr(1, 10)
C1 = Fr(11, 20) / 2048
C2 = C1 / 32768
C0 = C2 / 1000

LMU_GRID = [(Fr(1), Fr(1)), (Fr(3), Fr(1, 7)), (Fr(7, 2), Fr(5))]
KAPPA_GRID = [Fr(21), Fr(22), Fr(201, 2), Fr(1000), Fr(10) ** 6, Fr(10) ** 12]
D_GRID = list(range(1, 7))
D_GRID_WIDE = list(range(1, 41))


class Recorder:
    def __init__(self):
        self.checks = {}

    def check(self, name, cond):
        ent = self.checks.setdefault(name, {"n": 0, "failures": 0})
        ent["n"] += 1
        if not cond:
            ent["failures"] += 1
        return cond

    def all_pass(self):
        return all(v["failures"] == 0 for v in self.checks.values())


def params(L, mu, kappa):
    beta = kappa * mu
    a = L / (4 * (beta - mu))
    etap = ETA * (beta - mu)
    Kp = etap / mu
    A0 = ETA ** 2 * L ** 2 / mu
    rs = ETA * L / (32 * mu)
    R = L / (2 * mu)
    return dict(beta=beta, a=a, etap=etap, Kp=Kp, A0=A0, rs=rs, R=R)


def huber(t, a):
    return t * t / (2 * a) if t <= a else t - a / 2


def clip(x, lo, hi):
    return lo if x < lo else hi if x > hi else x


# ---------------------------------------------------------------- section A
def sec_constants(rec):
    rec.check("A.markov_11_20", Fr(3, 4) - ETA / Fr(1, 2) == Fr(11, 20))
    rec.check("A.c1_value", C1 == Fr(11, 40960))
    rec.check("A.c2_value", C2 == Fr(11, 1342177280))
    rec.check("A.c0_value", C0 == Fr(11, 1342177280000))
    rec.check("A.c1_lt_1", C1 < 1)
    for (L, mu), kappa in itertools.product(LMU_GRID, KAPPA_GRID):
        p = params(L, mu, kappa)
        a, etap, Kp, A0, rs, R, beta = (p[k] for k in ("a", "etap", "Kp", "A0", "rs", "R", "beta"))
        rec.check("A.etap_a_eq_etaL_over_4", etap * a == ETA * L / 4)
        rec.check("A.smoothness_mu_plus_L_over_4a_eq_beta", mu + L / (4 * a) == beta)
        rec.check("A.Kp_eq_eta_kappa_minus_1", Kp == ETA * (kappa - 1))
        rec.check("A.Kp_ge_kappa_over_20", Kp >= kappa / 20)
        rec.check("A.Kp_ge_2", Kp >= 2)
        rec.check("A.lipschitz_muR_plus_L4_le_L", mu * R + L / 4 <= L)
        rec.check("A.lipschitz_tight_3L4", mu * R + L / 4 == 3 * L / 4)
        rec.check("A.lipschitz_tight_needs_2R_ge_a", 2 * R >= a)
        rec.check("A.diameter_eq_L_over_mu", 2 * R == L / mu)
        rec.check("A.unconstrained_min_norm_lt_R", L / (4 * mu) < R)
        rec.check("A.loss_bound_on_W", mu * R ** 2 / 2 + (L / 4) * 2 * R == 3 * L ** 2 / (8 * mu))
        wmax = ETA * L / (8 * mu)
        rec.check("A.placement_dist_le_a_over_2", mu * wmax / etap <= a / 2)
        rec.check("A.c_u_in_W", wmax * (1 + mu / etap) <= ETA * L / (4 * mu))
        rec.check("A.c_u_bound_lt_R", ETA * L / (4 * mu) < R)
        rec.check("A.wu_interior", wmax < R)
        rec.check("A.a_over_2_eq", a / 2 == ETA * L / (8 * etap))
        rec.check("A.cost_mu_rs2_over_2_eq_A0_2048", mu * rs ** 2 / 2 == A0 / 2048)
        x0 = 3 * ETA * L / (32 * mu)
        rec.check("A.ball_inner_radius", x0 - rs == ETA * L / (16 * mu))
        rec.check("A.ball_outer_radius", x0 + rs == wmax)
        rec.check("A.inner_minus_rs_eq_rs", ETA * L / (16 * mu) - rs == rs)
        rec.check("A.L2_over_mu_eq_100_A0", L ** 2 / mu == 100 * A0)
        rec.check("A.quad_lb_half_a", etap * (a / 2) ** 2 / 2 == etap * a * a / 8)
        rec.check("A.linear_slope_eta_L_16", (2 / a) * etap * a * a / 8 == ETA * L / 16)
        # case-1 thresholds
        rec.check("A.case1_q_threshold", etap * rs ** 2 / 8 == Kp * A0 / 8192)
        rec.check("A.case1_l_threshold", rs * ETA * L / 64 == A0 / 2048)
        rec.check("A.case1_min_ge_c2_over_Kp", min(Kp * A0 / 8192, A0 / 2048) >= C2 * A0 / Kp)
        for k in range(0, 40, 3):
            alpha = A0 / Fr(2) ** k
            rl = 64 * alpha / (ETA * L)
            rq2 = 8 * alpha / etap
            rec.check("A.ratio_rs_2rl", rs / (2 * rl) == A0 / (4096 * alpha))
            rec.check("A.ratio_rs_2rq_sq", rs ** 2 / (4 * rq2) == A0 * Kp / (32768 * alpha))
    for d in D_GRID_WIDE:
        # (c1 4096^{-d})^{1/(d+1)} >= c1/4096  <=>  c1 4096^{-d} >= (c1/4096)^{d+1}
        rec.check("A.root_case2", C1 / Fr(4096) ** d >= (C1 / 4096) ** (d + 1))
        # c1^{2/(d+2)} 32768^{-d/(d+2)} >= c1/32768  <=>  c1^2 32768^{-d} >= (c1/32768)^{d+2}
        rec.check("A.root_case3", C1 ** 2 / Fr(32768) ** d >= (C1 / 32768) ** (d + 2))
        rec.check("A.case2_le_case3_floor", C1 / 4096 >= C2)


# ---------------------------------------------------------------- section H
def sec_exponents(rec):
    """Exponent bookkeeping used in Sec. 7 Case 3 and Sec. 8, for d = 1..40."""
    for d in D_GRID_WIDE:
        g = Fr(d, d + 2)
        rec.check("H.case3_exponent", Fr(-(d + 1)) + Fr(d, 2) == -Fr(d + 2, 2))
        rec.check("H.B_exponent_le_2", Fr(2 * (d + 1), d + 2) <= 2)
        rec.check("H.ratio_exponent_eq_gamma_d", Fr(-1) + Fr(2 * (d + 1), d + 2) == g)
        rec.check("H.gamma_d_in_0_1", 0 < g < 1)
        rec.check("H.thm1_vs_ours_exponent", Fr(1) - Fr(2 * (d + 1), d + 2) == -g)
    rec.check("H.gamma_1_eq_1_3", Fr(1, 3) == Fr(1, 1 + 2))
    rec.check("H.gamma_2_eq_1_2", Fr(2, 4) == Fr(1, 2))
    rec.check("H.gamma_6_eq_3_4", Fr(6, 8) == Fr(3, 4))


# ---------------------------------------------------------------- section B
def necessary(alpha, d, p):
    """Return (case, ok): ok iff alpha is compatible with the inequalities
    derived in the proof (Case 1 automatically; Cases 2/3:
    alpha >= c1 e^{-eps} A0 X^d with |M| >= X^d)."""
    etap, Kp, A0, rs = p["etap"], p["Kp"], p["A0"], p["rs"]
    rl = 64 * alpha / (ETA * p["L"])
    rq2 = 8 * alpha / etap
    if rq2 > rs ** 2 or rl > rs:
        return "case1", True
    pref = C1 * A0 / Kp ** (d + 1)  # c1 e^{-eps} A0, e^{-eps} = K'^{-(d+1)}
    if rl ** 2 >= rq2:
        X = A0 / (4096 * alpha)
        return "case2", alpha >= pref * X ** d
    X2 = A0 * Kp / (32768 * alpha)
    return "case3", alpha ** 2 >= pref ** 2 * X2 ** d


def sec_cases(rec, stats):
    excluded_below = 0
    admissible = 0
    for (L, mu), kappa, d in itertools.product(LMU_GRID, KAPPA_GRID, D_GRID):
        p = params(L, mu, kappa)
        p["L"] = L
        A0, Kp = p["A0"], p["Kp"]
        target = C2 * A0 / Kp
        alphas = [target * (1 - Fr(1, 1000)), target]
        k = 0
        while True:
            for base in (A0 / Fr(2) ** k, 3 * A0 / Fr(2) ** (k + 2)):
                alphas.append(base)
            if A0 / Fr(2) ** k < target / 16:
                break
            k += 1
        tested_below = False
        for alpha in alphas:
            case, ok = necessary(alpha, d, p)
            if case == "case1":
                rec.check("B.case1_implies_A0_8192", alpha >= A0 / 8192)
            elif ok and case == "case2":
                rec.check("B.case2_implies_c1_A0_4096Kp", alpha >= C1 * A0 / (4096 * Kp))
            elif ok and case == "case3":
                rec.check("B.case3_implies_c1_A0_32768Kp", alpha >= C1 * A0 / (32768 * Kp))
            if ok:
                admissible += 1
                rec.check("B.necessary_implies_c2_A0_over_Kp", alpha >= target)
            if alpha < target:
                tested_below = True
                rec.check("B.below_target_excluded", not ok)
                excluded_below += 1
        rec.check("B.grid_reaches_below_target", tested_below)
    stats["case_grid_parameter_sets"] = len(LMU_GRID) * len(KAPPA_GRID) * len(D_GRID)
    stats["case_grid_admissible_alpha"] = admissible
    stats["case_grid_points_below_target_excluded"] = excluded_below


# ---------------------------------------------------------------- section C
ONE_D = [(Fr(1), Fr(1), Fr(21)), (Fr(3), Fr(1, 7), Fr(100))]


def sec_loss_1d(rec):
    for L, mu, kappa in ONE_D:
        p = params(L, mu, kappa)
        a, beta, R = p["a"], p["beta"], p["R"]
        rec.check("C.huber_C0_at_a", a * a / (2 * a) == a - a / 2)
        rec.check("C.huber_C1_at_a", a / a == 1)
        cs = [R * j / 4 for j in range(-4, 5)]
        for c in cs:
            ws = {R * j / 20 for j in range(-20, 21)}
            for s in (a, a / 2, -a, -a / 2):
                if abs(c + s) <= R:
                    ws.add(c + s)
            ws = sorted(ws)

            def f(w):
                return mu * w * w / 2 + (L / 4) * huber(abs(w - c), a)

            def g(w):
                return mu * w + (L / (4 * a)) * clip(w - c, -a, a)

            for w in ws:
                rec.check("C.grad_norm_le_3L4", abs(g(w)) <= 3 * L / 4)
                rec.check("C.loss_nonneg_and_bounded", 0 <= f(w) <= 3 * L ** 2 / (8 * mu))
                t = w - c
                if abs(t) < a:
                    h = min(a - abs(t), R) / 7
                    if h > 0:
                        fd = (f(w + h) - f(w - h)) / (2 * h)
                        rec.check("C.central_difference_matches_grad", fd == g(w))
            for x, y in itertools.combinations(ws, 2):
                dx = y - x
                gd = g(y) - g(x)
                rec.check("C.strong_monotone_mu", gd * dx >= mu * dx * dx)
                rec.check("C.grad_lipschitz_beta", abs(gd) <= beta * abs(dx))
                gap = f(y) - f(x) - g(x) * dx
                rec.check("C.sandwich_lower_mu", gap >= mu * dx * dx / 2)
                rec.check("C.sandwich_upper_beta", gap <= beta * dx * dx / 2)
                gap2 = f(x) - f(y) + g(y) * dx
                rec.check("C.sandwich_lower_mu_rev", gap2 >= mu * dx * dx / 2)
                rec.check("C.sandwich_upper_beta_rev", gap2 <= beta * dx * dx / 2)
                rec.check("C.lipschitz_L", abs(f(y) - f(x)) <= L * abs(dx))
        # tightness of beta and mu
        c = Fr(0)
        x, y = -a / 3, a / 3
        gy = mu * y + (L / (4 * a)) * clip(y - c, -a, a)
        gx = mu * x + (L / (4 * a)) * clip(x - c, -a, a)
        rec.check("C.beta_attained", gy - gx == beta * (y - x))
        rec.check("C.beta_attained_inside_W", abs(x) < R and abs(y) < R)
        rec.check("C.mu_attained_z0", mu * y - mu * x == mu * (y - x))
        rec.check("C.kappa_exact", beta / mu == kappa)
        # Lipschitz tightness: w = R, c = -R gives |grad| = 3L/4
        rec.check("C.lipschitz_3L4_attained",
                  mu * R + (L / (4 * a)) * clip(R - (-R), -a, a) == 3 * L / 4)

        # Assumption 1 item 5 for finite mixtures (d = 1): F_P'(-R) < 0 < F_P'(R)
        atoms = [None] + [R * j / 4 for j in range(-4, 5)]
        weights = [Fr(0), Fr(1, 3), Fr(1, 2), Fr(1)]
        for c_a, c_b in itertools.combinations(atoms, 2):
            for wa, wb in itertools.product(weights, weights):
                if wa + wb > 1:
                    continue

                def gp(w):
                    v = Fr(0)
                    for cc, ww in ((c_a, wa), (c_b, wb)):
                        if cc is not None:
                            v += ww * (L / (4 * a)) * clip(w - cc, -a, a)
                    return mu * w + v, v

                gR, vR = gp(R)
                gmR, vmR = gp(-R)
                gq, _ = gp(L / (4 * mu))
                gmq, _ = gp(-L / (4 * mu))
                rec.check("C.item5_grad_pos_at_R", gR > 0)
                rec.check("C.item5_grad_neg_at_minusR", gmR < 0)
                rec.check("C.item5_root_in_closed_L_4mu", gq >= 0 and gmq <= 0)
                rec.check("C.item5_v_bound", abs(vR) <= L / 4 and abs(vmR) <= L / 4)


def sec_huber_norm_2d(rec):
    """d = 2 checks of h(x) = H_a(|x|) at points with rational norm."""
    base = [(3, 4), (5, 12), (8, 15), (7, 24), (1, 0), (0, 1), (20, 21)]
    pts = []
    for (u, v), s in itertools.product(base, (Fr(1, 10), Fr(1, 3), Fr(1, 2), Fr(1), Fr(2))):
        nrm = Fr(math.isqrt(u * u + v * v))
        for sx, sy in ((1, 1), (-1, 1), (1, -1), (-1, -1)):
            pts.append((sx * u * s, sy * v * s, nrm * s))
    pts.append((Fr(0), Fr(0), Fr(0)))
    for a in (Fr(1, 2), Fr(1), Fr(3)):
        def grad(px, py, n):
            m = max(n, a)
            return px / m, py / m

        for P, Q in itertools.combinations(pts, 2):
            g1, g2 = grad(*P), grad(*Q)
            dx, dy = Q[0] - P[0], Q[1] - P[1]
            dg = (g2[0] - g1[0], g2[1] - g1[1])
            rec.check("C2.grad_lipschitz_1_over_a", (dg[0] ** 2 + dg[1] ** 2) * a * a <= dx * dx + dy * dy)
            rec.check("C2.grad_monotone", dg[0] * dx + dg[1] * dy >= 0)
            gap = huber(Q[2], a) - huber(P[2], a) - (g1[0] * dx + g1[1] * dy)
            rec.check("C2.sandwich_lower_0", gap >= 0)
            rec.check("C2.sandwich_upper_1_over_2a", gap <= (dx * dx + dy * dy) / (2 * a))
            rec.check("C2.grad_norm_le_1", g1[0] ** 2 + g1[1] ** 2 <= 1)
            # grad h = Pi_a(x)/a: projection onto the a-ball
            n1 = P[2]
            proj = (P[0], P[1]) if n1 <= a else (P[0] * a / n1, P[1] * a / n1)
            rec.check("C2.grad_eq_projection_over_a", (proj[0] / a, proj[1] / a) == g1)


def sublevel_scan(rec, rl_const, name_prefix, record=True):
    """Return number of violations of: F-F* <= 4 alpha => |w-u| <= max(rho_q, rho_l)."""
    viol = 0
    for L, mu, kappa in ONE_D + [(Fr(1), Fr(1), Fr(10) ** 4)]:
        p = params(L, mu, kappa)
        a, etap, A0, R = p["a"], p["etap"], p["A0"], p["R"]
        us = [s * ETA * L / mu * q for s in (1, -1) for q in (Fr(1, 16), Fr(3, 32), Fr(1, 8))]
        for u in us:
            cu = u * (mu + etap) / etap

            def F(w):
                return mu * w * w / 2 + ETA * (L / 4) * huber(abs(w - cu), a)

            def Fp(w):
                return mu * w + ETA * (L / (4 * a)) * clip(w - cu, -a, a)

            Fs = F(u)
            if record:
                rec.check(name_prefix + "placement_grad_zero", Fp(u) == 0)
                rec.check(name_prefix + "placement_in_quadratic_zone", abs(u - cu) <= a / 2)
                rec.check(name_prefix + "placement_cu_in_W", abs(cu) <= R)
            ws = {R * j / 20 for j in range(-20, 21)}
            ws |= {u + (a / 2) * Fr(j, 8) for j in range(-80, 81)}
            ws = sorted(w for w in ws if abs(w) <= R)
            for w in ws:
                t = abs(w - u)
                gap = F(w) - Fs
                if record:
                    rec.check(name_prefix + "placement_global_min", gap >= 0)
                    if t <= a / 2:
                        rec.check(name_prefix + "sublevel_quadratic_lb", gap >= etap * t * t / 2)
                    else:
                        rec.check(name_prefix + "sublevel_linear_lb", gap >= ETA * L * t / 16)
                for k in range(0, 34, 3):
                    alpha = A0 / Fr(2) ** k
                    if gap <= 4 * alpha:
                        rl = rl_const * alpha / (ETA * L)
                        ok = t <= rl or t * t <= 8 * alpha / etap
                        if record:
                            rec.check(name_prefix + "sublevel_containment", ok)
                        if not ok:
                            viol += 1
    return viol


# ---------------------------------------------------------------- section D
def sec_markov(rec):
    for n in range(2, 62, 2):
        m = n // 2
        tail = sum(math.comb(n, k) * ETA ** k * (1 - ETA) ** (n - k) for k in range(m + 1, n + 1))
        rec.check("D.binomial_tail_le_1_5", tail <= Fr(1, 5))
        rec.check("D.markov_bound_le_1_5", ETA * n / (m + 1) <= Fr(1, 5))
        rec.check("D.transfer_mass_ge_11_20", Fr(3, 4) - ETA * n / (m + 1) >= Fr(11, 20))
    for n in (10 ** 3, 10 ** 6, 10 ** 30):
        m = n // 2
        rec.check("D.markov_bound_le_1_5", ETA * n / (m + 1) <= Fr(1, 5))


# ---------------------------------------------------------------- section G
def request_rule(z, m):
    """Lemma 7 request rule on a 0/1 tuple (1 = z_{c_u}, 0 = z0); returns sorted index list."""
    ones = [i for i, x in enumerate(z) if x == 1]
    zeros = [i for i, x in enumerate(z) if x == 0]
    K = len(ones)
    if K <= m:
        return sorted(ones + zeros[: m - K])
    return list(range(m))


def sec_request_rule(rec, stats):
    """Exhaustive check of the Lemma 7 rule for n = 2..12 (all 2^n configurations):
    |U| = m, |Z\\U| = n - m, and Z\\U = 0_{n-m} whenever K <= m; plus the exact
    law of the transfer split Pr[K > m] < 1/5 recomputed by enumeration."""
    configs = 0
    for n in range(2, 14, 2):
        m = n // 2
        bad_mass = Fr(0)
        for z in itertools.product((0, 1), repeat=n):
            configs += 1
            U = request_rule(z, m)
            keep = [z[i] for i in range(n) if i not in set(U)]
            K = sum(z)
            rec.check("G.request_size_eq_m", len(U) == m and len(set(U)) == m)
            rec.check("G.request_indices_valid", all(0 <= i < n for i in U))
            rec.check("G.retained_size_n_minus_m", len(keep) == n - m)
            if K <= m:
                rec.check("G.retained_is_all_z0", keep == [0] * (n - m))
                rec.check("G.deletes_every_contaminated_entry", all(z[i] == 0 for i in range(n) if i not in set(U)))
            else:
                bad_mass += ETA ** K * (1 - ETA) ** (n - K)
        rec.check("G.enumerated_tail_lt_1_5", bad_mass < Fr(1, 5))
    stats["request_rule_configurations_enumerated"] = configs


# ---------------------------------------------------------------- section E
def choose_n(Kp):
    n = math.ceil(4 * Kp ** 2)
    if n % 2:
        n += 1
    return n


def b_comparison(rec, kappa, d, c0, gamma, eps_zero=False, n_override=None, prefix="E."):
    """Check alpha_lb = c2 A0/K' >= c0 kappa^gamma (L^2/mu) B. Returns bool.
    With e^{-eps} = K'^{-(d+1)}: (m/n)^2 e^{-2eps/(d+2)} = T/4, T = K'^{-2(d+1)/(d+2)}.
    Step 1: 1/n <= T/4  <=> (n/4)^{d+2} >= K'^{2(d+1)}.
    Step 2: c2 A0/K' >= c0 kappa^gamma (100 A0) (T/2)
            <=> (c2/(50 c0))^q >= kappa^{gamma q} K'^{-q d/(d+2)},  q = den(gamma)(d+2)."""
    Kp = ETA * (kappa - 1)
    ok = True
    ok &= rec.check(prefix + "Kp_gt_1_eps_pos", Kp > 1)
    if not Kp > 0:
        return False
    n = n_override if n_override is not None else choose_n(Kp)
    m = n // 2
    ok &= rec.check(prefix + "m_range", 1 <= m and 2 * m <= n)
    if eps_zero:
        # eps = 0: B = 1/n + 1/4; need c2 A0/K' >= c0 kappa^gamma 100 A0 (1/n + 1/4)
        lhs = (C2 / Kp / (100 * c0 * (Fr(1, n) + Fr(1, 4))))
        q = gamma.denominator
        ok &= rec.check(prefix + "eps0_ratio", lhs ** q >= kappa ** gamma.numerator)
        return ok
    ok &= rec.check(prefix + "one_over_n_dominated", Fr(n, 4) ** (d + 2) >= Kp ** (2 * (d + 1)))
    g = gamma
    q = g.denominator * (d + 2)
    lhs = (C2 / (50 * c0)) ** q
    rhs = kappa ** (g.numerator * (d + 2)) / Kp ** (d * g.denominator)
    ok &= rec.check(prefix + "final_constant", lhs >= rhs)
    return ok


def sec_bcomp(rec):
    for kappa, d in itertools.product(KAPPA_GRID + [Fr(10) ** 30], D_GRID):
        b_comparison(rec, kappa, d, C0, Fr(d, d + 2))
        Kp = ETA * (kappa - 1)
        # lower bound below trivial upper bound sup_P (F_P(0)-F_P^*) <= (L/4)^2/(2mu) = 100 A0/32
        rec.check("E.lb_below_trivial_output0", C2 / Kp <= Fr(100, 32))
    rec.check("E.c2_over_50c0_eq_20", C2 / (50 * C0) == 20)
    # explicit headline instance: kappa = 21, d = 1
    Kp = ETA * 20
    rec.check("E.headline_instance_Kp", Kp == 2)
    rec.check("E.headline_instance_n", choose_n(Kp) == 16)


# ---------------------------------------------------------------- section I
def sec_headline(rec):
    """Corollary: for each kappa_0 >= 1 pick kappa = max(kappa_0, 21), d = 1, gamma = 1/3,
    n = least even >= 4K'^2, m = n/2; check every side condition and the final inequality."""
    k0s = [Fr(1), Fr(3, 2), Fr(5), Fr(20), Fr(41, 2), Fr(21), Fr(22), Fr(10) ** 3,
           Fr(12345, 7), Fr(10) ** 9, Fr(10) ** 40]
    for k0 in k0s:
        kappa = max(k0, Fr(21))
        rec.check("I.kappa_ge_kappa0", kappa >= k0)
        rec.check("I.kappa_ge_21", kappa >= 21)
        Kp = ETA * (kappa - 1)
        n = choose_n(Kp)
        rec.check("I.n_even_ge_4Kp2", n % 2 == 0 and n >= 4 * Kp ** 2 and n - 2 < 4 * Kp ** 2)
        rec.check("I.all", b_comparison(rec, kappa, 1, C0, Fr(1, 3), prefix="I."))


# ---------------------------------------------------------------- section F
def sec_packing_1d(rec):
    for L, mu, kappa in ONE_D:
        rs = params(L, mu, kappa)["rs"]
        for k in range(1, 13):
            rho = rs / Fr(2) ** k * Fr(3, 2)
            if rho > rs:
                continue
            s = 2 * rho * (1 + Fr(1, 1000))
            count = int((2 * rs) // s) + 1
            pts = [-rs + j * s for j in range(count)]
            rec.check("F.points_in_ball", all(abs(x) <= rs for x in pts))
            rec.check("F.separated", all(y - x > 2 * rho for x, y in zip(pts, pts[1:])))
            rec.check("F.count_ge_rs_over_2rho", count >= rs / (2 * rho))
            rec.check("F.count_le_volume_bound", count <= (rs + rho) / rho)


# ---------------------------------------------------------------- negatives
def negative_controls():
    out = {}

    def run(name, fn):
        r = Recorder()
        res = fn(r)
        accepted = r.all_pass() and (res is not False)
        out[name] = {"accepted": accepted, "correctly_rejected": not accepted}

    # N1: constant 100x too large (c0 = c2/10)
    run("N1_wrong_constant_c2_over_10",
        lambda r: all(b_comparison(r, k, d, C2 / 10, Fr(d, d + 2), prefix="N1.")
                      for k in KAPPA_GRID for d in D_GRID))
    # N2: kappa = 1 (no curvature gap): K' = 0, eps undefined
    run("N2_kappa_1", lambda r: b_comparison(r, Fr(1), 1, C0, Fr(1, 3), prefix="N2."))
    # N2b: kappa = 11 gives K' = 1, eps = 0
    run("N2b_kappa_11_eps_0", lambda r: b_comparison(r, Fr(11), 1, C0, Fr(1, 3), prefix="N2b."))
    # N3: eps chosen as 0 with large kappa
    run("N3_eps_zero",
        lambda r: all(b_comparison(r, k, 1, C0, Fr(1, 3), eps_zero=True, prefix="N3.")
                      for k in KAPPA_GRID))
    # N4: overclaim gamma = 1/2 for d = 1
    run("N4_gamma_half_d1",
        lambda r: all(b_comparison(r, k, 1, C0, Fr(1, 2), prefix="N4.")
                      for k in KAPPA_GRID))
    # N5: Markov step with eta = 2/5: transfer mass 3/4 - 2 eta < 0
    run("N5_eta_2_5_markov",
        lambda r: r.check("N5.mass_pos", Fr(3, 4) - Fr(2, 5) / Fr(1, 2) > 0))
    # N6: too-small sublevel radius rho_l = 16 alpha/(eta L)
    run("N6_rho_l_16", lambda r: sublevel_scan(r, 16, "N6.", record=True) == 0)
    # N7: radius R = L/mu breaks Lipschitz bound
    run("N7_R_L_over_mu",
        lambda r: all(r.check("N7.lip", mu * (L / mu) + L / 4 <= L) for L, mu in LMU_GRID))
    # N8: a = L/(4 beta) breaks smoothness identity
    run("N8_wrong_a",
        lambda r: all(r.check("N8.smooth", mu + L / (4 * (L / (4 * k * mu))) == k * mu)
                      for (L, mu) in LMU_GRID for k in KAPPA_GRID))
    # N9: n too small (n = 2) breaks 1/n domination
    run("N9_n_2",
        lambda r: all(b_comparison(r, k, 1, C0, Fr(1, 3), n_override=2, prefix="N9.")
                      for k in KAPPA_GRID))

    # N10: an alpha strictly below c2 A0/K' must NOT satisfy the necessary condition
    def n10(r):
        p = params(Fr(1), Fr(1), Fr(21))
        p["L"] = Fr(1)
        _, ok = necessary(C2 * p["A0"] / p["Kp"] / Fr(2) ** 40, 1, p)
        return r.check("N10.tiny_alpha_admissible", ok)
    run("N10_tiny_alpha_admissible", n10)

    # N11: reference taken at N = n instead of the dry run at N = n - m.
    # Transfer then costs e^{2 eps}; keeping alpha >= c2 A0/K' forces e^{-2eps} = K'^{-(d+1)},
    # so (L^2/mu)B >= 25 A0 K'^{-(d+1)/(d+2)} and the claim needs 40 >= kappa^gamma K'^{1/(d+2)},
    # i.e. 40^{d+2} >= kappa^d K' -- false for large kappa.
    def n11(r):
        ok = True
        for k in KAPPA_GRID:
            Kp = ETA * (k - 1)
            for d in D_GRID:
                ok &= r.check("N11.double_eps_transfer", Fr(40) ** (d + 2) >= k ** d * Kp)
        return ok
    run("N11_reference_at_N_eq_n_double_eps", n11)

    # N12: request rule that keeps one contaminated entry (deletes only m-1 of the
    # required entries) must be caught by the G-section invariants.
    def n12(r):
        ok = True
        for n in range(2, 10, 2):
            m = n // 2
            for z in itertools.product((0, 1), repeat=n):
                U = request_rule(z, m)[1:]
                keep = [z[i] for i in range(n) if i not in set(U)]
                ok &= r.check("N12.size", len(U) == m)
                if sum(z) <= m:
                    ok &= r.check("N12.all_z0", keep == [0] * (n - m))
        return ok
    run("N12_request_rule_off_by_one", n12)

    # N13: checker sensitivity -- inflating c0 by 10^6 must make the final inequality fail.
    run("N13_c0_times_1e6",
        lambda r: all(b_comparison(r, k, d, C0 * 10 ** 6, Fr(d, d + 2), prefix="N13.")
                      for k in KAPPA_GRID for d in D_GRID))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    rec = Recorder()
    stats = {}
    sec_constants(rec)
    sec_exponents(rec)
    sec_cases(rec, stats)
    sec_loss_1d(rec)
    sec_huber_norm_2d(rec)
    sublevel_scan(rec, 64, "C.", record=True)
    sec_markov(rec)
    sec_request_rule(rec, stats)
    sec_bcomp(rec)
    sec_headline(rec)
    sec_packing_1d(rec)
    neg = negative_controls()
    neg_ok = all(v["correctly_rejected"] for v in neg.values())
    pos_ok = rec.all_pass()
    endpoint = pos_ok and neg_ok
    cert = {
        "schema": "pure-unlearning-kappa-lower-bound-certificate-v1",
        "theorem": "alpha >= c0 kappa^{d/(d+2)} (L^2/mu) B(n,m,d,eps); eta=1/10, K'=eta(kappa-1), "
                   "eps=(d+1)ln K', n even >= 4K'^2, m=n/2, kappa>=21; headline d=1, gamma=1/3",
        "constants": {"eta": str(ETA), "c1": str(C1), "c2": str(C2), "c0": str(C0),
                      "gamma_d1": "1/3", "gamma_d": "d/(d+2)"},
        "grids": {"L_mu": [[str(L), str(mu)] for L, mu in LMU_GRID],
                  "kappa": [str(k) for k in KAPPA_GRID], "d": D_GRID,
                  "d_wide": [D_GRID_WIDE[0], D_GRID_WIDE[-1]]},
        "checks": rec.checks,
        "stats": stats,
        "total_checks": sum(v["n"] for v in rec.checks.values()),
        "total_failures": sum(v["failures"] for v in rec.checks.values()),
        "negative_controls": neg,
        "positive_checks_pass": pos_ok,
        "negative_controls_all_rejected": neg_ok,
        "endpoint_holds": endpoint,
    }
    if args.out:
        d = os.path.dirname(args.out)
        if d:
            os.makedirs(d, exist_ok=True)
        with open(args.out, "w") as fh:
            json.dump(cert, fh, sort_keys=True, indent=1)
            fh.write("\n")
    for name, v in sorted(rec.checks.items()):
        if v["failures"]:
            print("FAIL", name, v)
    for name, v in sorted(neg.items()):
        print("negative control", name, "correctly_rejected" if v["correctly_rejected"] else "WRONGLY_ACCEPTED")
    print("stats", json.dumps(stats, sort_keys=True))
    print("total_checks", cert["total_checks"], "failures", cert["total_failures"])
    print("endpoint_holds:", str(endpoint).lower())
    raise SystemExit(0 if endpoint else 1)


if __name__ == "__main__":
    main()
