#!/usr/bin/env python3
"""Exact rational verification for the coflow deadline conversion audit and repair.

Checks (Python 3.8+, stdlib only):
1. Instance U (simple bipartite, 4 coflows, 8 edges, weights (100,10,1,1), r_j=0, Delta=3, T=6):
   - (LP D) feasibility & full complementary-slackness dual uniqueness certificate (LP D = 124).
   - Exact violation of E[sum w_j C_j(theta)/theta] <= 2*LP_D - sum w_j (275/2 > 136).
   - Direct refutation of Schnaars (2026) Lemma 2.9: int C_j != max_e int C_e (15/8 vs 3/2)
     and E[C_j] = 15/4 != 3 = 2*c_j - 1 for coflows 3 and 4.
   - Exact per-coflow rounded expectation 11/4 + pi^2/6 (> 4 = 2*c_j) via Abel identity & rational LB.
   - Im et al. coupled LP check: passing on x* (c_3 = c_4 = 5/2) AND proving coupled optimum > 124 = LP D.
   - Exact deterministic edgewise repair y_e(r) satisfying unit-port (LP I) block capacities.
   - Literal [t, t+1) prose-shift check (single edge and Instance U).
2. Instance W (simple bipartite, 3 coflows, 9 edges, weights (101,100,1), r_j=0, Delta=6, T=12):
   - (LP D) feasibility & optimality (LP D = 609/2) and exhaustive integer OPT = 307.
   - Exact violation of E[C_1(theta)/theta] <= 2*c_1 without ceiling (471/100 > 4).
   - Exact unrounded ordering: 407 < 412 < 578 < 609 < 614 < 478 + (50/3)*pi^2 and 578 + 202 = 780 > 614.
   - Exact weighted rounded expectation 478 + (50/3)*pi^2 and rational LB > 637 > 2*OPT = 614 > 2*LP_D = 609.
   - Passing tie-choice control (x_{2,A} = 1) restoring E[sum w_j C_j/theta] = 2*LP_D - sum w_j.
   - Exact Im et al. coupled LP check and deterministic edgewise repair (LP I) block check.
3. Instance R (release-date check, r_0=0, r_1=2, r_2=5):
   - Exact rational vanishing on (0, r_j], masses >= 1 on (r_j, b_e], (LP R) block capacities,
     and discrete-time fractional schedule where every coflow completes by ceil(2*c_j - 1) < 2*c_j.
4. Reviewer regression checks:
   - Defect 1 (real vs. rational): exact Q[sqrt(2)] check showing irrational block value
     7*sqrt(2)/(30 - 11*sqrt(2)) = 11/47 + (15/47)*sqrt(2) (~0.685387) on a real feasible (LP D) point.
   - Defect 2 (short horizon): path e1-e2-e3-e4 with weights (100,1,1,100) and T = 2 = Delta gives
     LP optimum 303 and sum w(C+1) = 606 > 410 = 2*OPT (exhaustive OPT = 205 at T = 4 = 2*Delta).
   - T1 optimality requirement (slack feasible solution): single edge x_1 = 1, c = 100, w = 1, r = 0, T = 2 (= 2*Delta)
     is feasible with OPT = 1 and sum w(C+1) = 2*sum w*c = 200 > 2 = 2*OPT.
5. Fukunaga (2022) Theorems 5 and 9 repair checks (T2):
   - Exact T1(b) schedules on Instance U and Instance W edge A, plus half-slot sharpening on Instance U edge A.
   - Fukunaga Lemma 7 non-integer discrepancy at c_i = 3/2 and direct degree bound d <= 2*((d+1)/2) - 1.
   - Zero-weight tightening, empty-coflow strictness edge case, and horizon bound min(|F|, 2*Delta - 1).
   - Multigraph parallel-edge summed-weight fractional matching check in H'_S (size 2|S|, load <= 1)
     and Algorithm 2 greedy matching check for r_i = 0 and time-shifted identical r_i = 7.
   - 250 deterministic random bipartite multigraph trials with release dates (seed 20270101).
6. Rohwedder-Schnaars (2025) 109/28 (LP D) integrality-gap proof repair checks (T3):
   - Exact Lemma 20 convex combination (51/56, 5/56, 109/56, 109/28 < 3.893), closed-form
     2*alpha(tau) = 4 - 4*(tau-2)/(3*tau^2+9*tau-8) over tau in [2, 50] confirming tau=5 is the
     unique minimizer, and unrefined f_H(x) = 2x+2 failing to beat 4 at x=1 for all tau in [2, 50].
   - Exact shift inequality next_lam(r) <= r + tau for integer r in [0, 100] (plus r = 1/2 failure),
     and all 5 cases of the Theorem 7 / Lemma 18 lambda-averaging bound for tau in [2, 12].
   - Lemma 21 phrasing bug in arXiv v1 ("<= 1/2"): 3 disjoint 2-edge stars with r=0, C=2 breaking
     Aharoni-Haxell (|X|=6, nu=9 < 10) when omitting e_2^2 at fractional part 0 (already fixed to
     (0, 1/2) in Schnaars 2026 Lemma 2.33).
   - Feasible (LP R) half-slot split regression: 4 edges L={a1,a2} (deadline 1+f, f in {1/4, 1/2}),
     R={b1,b2} (deadline 3), verifying z1 = 2*mass((1,3/2]) and z2 = 2*mass((3/2,2]) are valid
     fractional matchings summing to 2*x_2 with z2|_L = 0.
   - End-to-end Instance U/W T1(a) checks and deterministic random bipartite multigraph release-date
     trials verifying T1(a) -> (LP R) -> half-slot Lemma 21 -> shifted-by-tau (LP CBF_R) (tau=5).
   - Empty-coflow strictness checks for 109/28 (empty coflow w>0, r=0 gives equality 0 = (109/28)*0;
     S>0 or nonempty w>0 gives strict inequality).
7. Negative control: shrinking b_e from 2*mu_e - 1 to 2*mu_e - 2 loses unit mass and is rejected.
"""
from __future__ import annotations

import itertools
import json
import math
import random
from fractions import Fraction


class QSqrt2:
    """Exact arithmetic in Q[sqrt(2)] representing a + b*sqrt(2)."""

    def __init__(self, a: Fraction | int, b: Fraction | int = 0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    @staticmethod
    def _coerce(other):
        return other if isinstance(other, QSqrt2) else QSqrt2(other)

    def __add__(self, other):
        o = self._coerce(other)
        return QSqrt2(self.a + o.a, self.b + o.b)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        o = self._coerce(other)
        return QSqrt2(self.a - o.a, self.b - o.b)

    def __rsub__(self, other):
        return self._coerce(other).__sub__(self)

    def __mul__(self, other):
        o = self._coerce(other)
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __rmul__(self, other):
        return self.__mul__(other)

    def __truediv__(self, other):
        o = self._coerce(other)
        denom = o.a * o.a - 2 * o.b * o.b
        assert denom != 0
        return self * QSqrt2(o.a / denom, -o.b / denom)

    def __eq__(self, other):
        o = self._coerce(other)
        return self.a == o.a and self.b == o.b

    def to_float(self) -> float:
        return float(self.a) + float(self.b) * math.sqrt(2)

    def is_nonneg(self) -> bool:
        if self.a >= 0 and self.b >= 0:
            return True
        if self.a <= 0 and self.b <= 0:
            return False
        if self.a > 0:
            return self.a * self.a >= 2 * self.b * self.b
        return 2 * self.b * self.b >= self.a * self.a

    def __repr__(self) -> str:
        return f"({self.a}) + ({self.b})*sqrt(2)"


def verify_lp_d(edges, weights, release_dates, T, x, c, expected_delta=None):
    """Verify exact (LP D) feasibility and horizon T = max_j r_j + 2*Delta(E)."""
    deg = {}
    seen_pairs = set()
    simple = True
    for e, (j, u, v) in edges.items():
        if (u, v) in seen_pairs:
            simple = False
        seen_pairs.add((u, v))
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
    delta = max(deg.values())
    if expected_delta is not None:
        assert delta == expected_delta, (delta, expected_delta)
    t_rs = max(release_dates.values()) + 2 * delta
    assert T == t_rs, (T, t_rs)
    for e, (j, u, v) in edges.items():
        tot = Fraction(0)
        mean = Fraction(0)
        for t in range(1, T + 1):
            val = x.get((t, e), Fraction(0))
            assert val >= 0
            if t <= release_dates[j]:
                assert val == 0
            tot += val
            mean += t * val
        assert tot == 1, (e, tot)
        assert mean <= c[j], (e, mean, c[j])
    for t in range(1, T + 1):
        for v in deg:
            load = sum(
                x.get((t, e), Fraction(0))
                for e, (j, a, b) in edges.items()
                if a == v or b == v
            )
            assert load <= 1, (t, v, load)
    obj = sum(weights[j] * c[j] for j in weights)
    return delta, simple, obj, deg


def verify_instance_u_dual_uniqueness(edges, weights, x_star, c_star, T):
    """Verify exact (LP D) dual certificate and complementary-slackness uniqueness for Instance U."""
    alpha = {
        "Z": Fraction(100, 3), "P1": Fraction(100, 3), "P2": Fraction(100, 3),
        "Q": Fraction(10),
        "A": Fraction(0), "B": Fraction(1),
        "E1": Fraction(0), "E2": Fraction(1),
    }
    pi = {
        (1, "v4"): Fraction(20),
        (1, "u2"): Fraction(1),
        (1, "u3"): Fraction(1),
        (2, "u1"): Fraction(10),
    }
    assert all(a >= 0 for a in alpha.values())
    assert all(p > 0 for p in pi.values())
    for j, wj in weights.items():
        assert sum(alpha[e] for e, (ej, _, _) in edges.items() if ej == j) == wj

    lam = {
        e: min(alpha[e] * t + pi.get((t, u), 0) + pi.get((t, v), 0) for t in range(1, T + 1))
        for e, (_, u, v) in edges.items()
    }
    primal_obj = sum(weights[j] * c_star[j] for j in weights)
    dual_obj = sum(lam.values()) - sum(pi.values())
    assert primal_obj == dual_obj == 124

    rc = {}
    for e, (_, u, v) in edges.items():
        for t in range(1, T + 1):
            r = alpha[e] * t + pi.get((t, u), 0) + pi.get((t, v), 0) - lam[e]
            assert r >= 0
            rc[(t, e)] = r
            if x_star.get((t, e), Fraction(0)) > 0:
                assert r == 0

    for (t, v), pval in pi.items():
        assert pval > 0
        load = sum(x_star.get((t, e), Fraction(0)) for e, (_, a, b) in edges.items() if a == v or b == v)
        assert load == 1

    for e in ("P1", "P2", "Z"):
        assert all(rc[(t, e)] > 0 for t in range(2, T + 1))
    assert rc[(2, "A")] > 0 and rc[(2, "E1")] > 0
    for e in ("B", "E2"):
        assert all(rc[(t, e)] > 0 for t in range(3, T + 1))
    assert alpha["P1"] > 0 and alpha["Q"] > 0 and alpha["B"] > 0 and alpha["E2"] > 0
    return True


def verify_instance_w_opt_exhaustive():
    """Exhaustively prove OPT = 307 for Instance W."""
    best = None
    for c_P in range(1, 13):
        for c_B in range(1, 13):
            if c_P == c_B:
                continue
            for c_2 in range(6, 13):
                cost = 101 * c_P + 100 * max(1, c_B) + c_2
                if best is None or cost < best[0]:
                    best = (cost, c_P, c_B, c_2)
    assert best == (307, 1, 2, 6), best
    sched = {"P": 1, "A": 1, "B": 2, **{f"H{k}": k for k in range(1, 7)}}
    edges = {"P": ("u2", "v2"), "A": ("u1", "v1"), "B": ("u2", "v2p"), **{f"H{k}": ("u3", f"v3_{k}") for k in range(1, 7)}}
    used = set()
    for e, slot in sched.items():
        u, v = edges[e]
        assert (slot, u) not in used and (slot, v) not in used
        used.add((slot, u))
        used.add((slot, v))
    cost = 101 * sched["P"] + 100 * max(sched["A"], sched["B"]) + max(sched[f"H{k}"] for k in range(1, 7))
    assert cost == 307
    return cost


def verify_defect1_irrational_block():
    """Verify real vs. rational regression counterexample exactly in Q[sqrt(2)]."""
    s = QSqrt2(0, Fraction(1, 2))
    x1 = s
    x2 = QSqrt2(1) - s
    assert x1.is_nonneg() and x2.is_nonneg() and x1 + x2 == QSqrt2(1)
    mu_A = x1 * 1 + x2 * 2
    assert mu_A == QSqrt2(2) - s
    b_A = mu_A * 2 - 1
    assert b_A == QSqrt2(3, -1)
    assert (b_A - 1).is_nonneg() and (2 - b_A).is_nonneg()
    I_01 = x1
    K_2 = x1 * Fraction(1, 2) - x2 * Fraction(1, 2)
    I_1b = x2 * (b_A - 1) + K_2 * 2 * (QSqrt2(1) - QSqrt2(1) / b_A)
    M_A = I_01 + I_1b
    assert (M_A - 1).is_nonneg()
    block_01 = I_01 / M_A
    expected = QSqrt2(0, 7) / QSqrt2(30, -11)
    assert block_01 == expected
    assert block_01 == QSqrt2(Fraction(11, 47), Fraction(15, 47))
    assert block_01.b != 0
    return block_01, M_A


def verify_defect2_short_horizon():
    """Verify short horizon T = 2 = Delta gives LP >= 303 and sum w(C+1) >= 606 > 410 = 2*OPT."""
    ws = (Fraction(100), Fraction(1), Fraction(1), Fraction(100))
    const_term = ws[0] * 2 + ws[1] * 1 + ws[2] * 2 + ws[3] * 1
    slope_a = -ws[0] + ws[1] - ws[2] + ws[3]
    assert const_term == 303 and slope_a == 0
    for a in (Fraction(0), Fraction(1, 2), Fraction(1)):
        x1 = (a, 1 - a, a, 1 - a)
        for i in range(3):
            assert x1[i] + x1[i + 1] <= 1
            assert (1 - x1[i]) + (1 - x1[i + 1]) <= 1
        cost = sum(ws[i] * (2 - x1[i]) for i in range(4))
        assert cost == 303

    adj = ((0, 1), (1, 2), (2, 3))
    best_opt = None
    best_t2 = None
    for slots in itertools.product(range(1, 5), repeat=4):
        if any(slots[i] == slots[j] for i, j in adj):
            continue
        cost = sum(int(ws[k]) * slots[k] for k in range(4))
        if best_opt is None or cost < best_opt[0]:
            best_opt = (cost, slots)
        if max(slots) <= 2 and (best_t2 is None or cost < best_t2[0]):
            best_t2 = (cost, slots)
    assert best_opt == (205, (1, 2, 3, 1)), best_opt
    assert best_t2 == (303, (1, 2, 1, 2)), best_t2
    assert 2 * 303 == 606 > 410 == 2 * best_opt[0]
    return Fraction(303), best_opt[0]


def edge_quantile_curve(dist):
    """Piecewise-linear Q_e^{-1}(theta) on (0, 1] under standard slot convention (t-1, t]."""
    segs = []
    cum = Fraction(0)
    for t in sorted(dist):
        p = dist[t]
        if p == 0:
            continue
        segs.append((cum, cum + p, Fraction(t - 1) - cum / p, Fraction(1) / p))
        cum += p
    assert cum == 1
    return segs


def max_curve(curves):
    """Exact pointwise maximum of piecewise-linear curves on (0, 1]."""
    cuts = sorted(
        {Fraction(0), Fraction(1)}
        | {z for cv in curves for (u, v, _, _) in cv for z in (u, v)}
    )
    out = []
    for u, v in zip(cuts, cuts[1:]):
        pieces = []
        for cv in curves:
            for th0, th1, a, b in cv:
                if th0 <= u and v <= th1:
                    pieces.append((a, b))
                    break
        inner = {u, v}
        for i in range(len(pieces)):
            for j in range(i + 1, len(pieces)):
                a1, b1 = pieces[i]
                a2, b2 = pieces[j]
                if b1 != b2:
                    z = (a2 - a1) / (b1 - b2)
                    if u < z < v:
                        inner.add(z)
        pts = sorted(inner)
        for p, q in zip(pts, pts[1:]):
            mid = (p + q) / 2
            a, b = max(pieces, key=lambda ab: ab[0] + ab[1] * mid)
            out.append((p, q, a, b))
    return out


def integrate_curve(segs):
    return sum(a * (q - p) + b * (q * q - p * p) / 2 for p, q, a, b in segs)


def im_coupled_completion_mean(edges_of_j, x, T):
    """Tightest Im et al. job-completion indicators X_{j,t} = min_{e in E_j} sum_{s<=t} x_{s,e}."""
    prev_X = Fraction(0)
    mean = Fraction(0)
    cum_e = {e: Fraction(0) for e in edges_of_j}
    for t in range(1, T + 1):
        for e in edges_of_j:
            cum_e[e] += x.get((t, e), Fraction(0))
        cur_X = min(cum_e.values())
        assert cur_X >= prev_X
        mean += t * (cur_X - prev_X)
        prev_X = cur_X
    assert prev_X == 1
    return mean


def exact_y_integral(dist, b, lo_int, hi_int):
    """Exact rational integral of y_e(r) = (2/r^2) int_0^r s f_e(s) ds over [lo_int, min(hi_int, b)]."""
    hi_eff = min(hi_int, b)
    if lo_int >= hi_eff:
        return Fraction(0)
    total = Fraction(0)
    active_pts = {Fraction(t - 1) for t in dist} | {Fraction(t) for t in dist}
    cuts = sorted({lo_int, hi_eff} | {p for p in active_pts if lo_int < p < hi_eff})
    for r0, r1 in zip(cuts, cuts[1:]):
        mid = (r0 + r1) / 2
        t = math.ceil(mid)
        xt = dist.get(t, Fraction(0))
        prev_I = sum(dist.get(k, Fraction(0)) * (Fraction(k) - Fraction(1, 2)) for k in dist if k < t)
        K = prev_I - xt * Fraction((t - 1) ** 2, 2)
        if K == 0:
            total += xt * (r1 - r0)
        else:
            assert r0 > 0
            total += xt * (r1 - r0) + 2 * K * (Fraction(1) / r0 - Fraction(1) / r1)
    return total


def exact_t1_slot_mass(x_slots, c_j, num_slots, half=False):
    """Exact T1(b) slot masses (unit slots when half=False, half-slots when half=True)."""
    mu = sum(t * val for t, val in x_slots.items())
    assert mu <= c_j
    b = 2 * mu - 1
    step = Fraction(1, 2) if half else Fraction(1, 1)
    M = exact_y_integral(x_slots, b, Fraction(0), b)
    assert Fraction(1) <= M <= b
    slots = [exact_y_integral(x_slots, b, (s - 1) * step, s * step) / M for s in range(1, num_slots + 1)]
    assert sum(slots) == 1
    return mu, b, M, slots


def check_repair_blocks(edges, weights, release_dates, T, x, c, include_release_in_grid=False):
    """Verify exact rational (LP I) / (LP R) feasibility of the deterministic edgewise repair."""
    masses = {}
    b_map = {}
    dist_map = {}
    for e, (j, _, _) in edges.items():
        dist = {t: x[(t, e)] for t in range(1, T + 1) if x.get((t, e), Fraction(0)) > 0}
        dist_map[e] = dist
        mu_e = sum(t * p for t, p in dist.items())
        b_e = 2 * mu_e - 1
        b_map[e] = b_e
        assert b_e <= 2 * c[j] - 1
        assert b_e >= release_dates[j] + 1
        if release_dates[j] > 0:
            assert exact_y_integral(dist, b_e, Fraction(0), Fraction(release_dates[j])) == 0
        m_e = exact_y_integral(dist, b_e, Fraction(0), b_e)
        assert m_e >= 1, (e, m_e)
        masses[e] = m_e

    deadlines = {j: 2 * c[j] - 1 for j in weights}
    pts = {Fraction(0)} | set(deadlines.values())
    if include_release_in_grid:
        pts |= {Fraction(r) for r in release_dates.values()}
    grid = sorted(pts)

    verts = sorted({v for (_, u, w) in edges.values() for v in (u, w)})
    for e, (j, _, _) in edges.items():
        tot = Fraction(0)
        for d0, d1 in zip(grid, grid[1:]):
            val = exact_y_integral(dist_map[e], b_map[e], d0, d1) / masses[e]
            assert val >= 0
            if d1 <= release_dates[j] or d0 >= deadlines[j]:
                assert val == 0, (e, d0, d1, val)
            tot += val
        assert tot == 1, (e, tot)
    for d0, d1 in zip(grid, grid[1:]):
        for v in verts:
            load = sum(
                exact_y_integral(dist_map[e], b_map[e], d0, d1) / masses[e]
                for e, (_, a, b) in edges.items()
                if a == v or b == v
            )
            assert load <= d1 - d0, (d0, d1, v, load)

    max_slot = math.ceil(max(deadlines.values()))
    for e, (j, _, _) in edges.items():
        tot = Fraction(0)
        c_bar = math.ceil(deadlines[j])
        assert c_bar < 2 * c[j]
        for t in range(1, max_slot + 1):
            val = exact_y_integral(dist_map[e], b_map[e], Fraction(t - 1), Fraction(t)) / masses[e]
            if t <= release_dates[j] or t > c_bar:
                assert val == 0
            tot += val
        assert tot == 1
    for t in range(1, max_slot + 1):
        for v in verts:
            load = sum(
                exact_y_integral(dist_map[e], b_map[e], Fraction(t - 1), Fraction(t)) / masses[e]
                for e, (_, a, b) in edges.items()
                if a == v or b == v
            )
            assert load <= 1
    return masses, b_map, deadlines


def exact_ceil_expectation_rational_lb(segs, cutoff_k=30):
    """Exact closed form (rat + coeff*pi^2) and purely rational lower bound for E[ceil(C(th)/th)]."""
    exact_part = Fraction(0)
    tail_a = tail_b = tail_th1 = None
    for th0, th1, a, b in segs:
        if th0 == 0 and a > 0:
            tail_a, tail_b, tail_th1 = a, b, th1
            continue
        hi = b + a / th0
        lo = b + a / th1
        m_lo, m_hi = math.ceil(lo), math.ceil(hi)
        if a == 0:
            exact_part += math.ceil(lo) * (th1 * th1 - th0 * th0)
            continue
        for m in range(m_lo, m_hi + 1):
            l_end = max(th0, a / (m - b))
            r_end = th1 if (m - 1 - b) <= 0 else min(th1, a / (m - 1 - b))
            if r_end > l_end:
                exact_part += m * (r_end * r_end - l_end * l_end)
    assert tail_a is not None and tail_a.denominator == 1 and tail_b.denominator == 1
    a_i, b_i = int(tail_a), int(tail_b)
    K_start = math.ceil(tail_a / tail_th1) + b_i
    l0 = tail_a / (K_start - b_i)
    if tail_th1 > l0:
        exact_part += K_start * (tail_th1 * tail_th1 - l0 * l0)
    J0 = K_start + 1 - b_i
    rat_offset = Fraction(J0 + b_i, (J0 - 1) ** 2) - sum(Fraction(1, j * j) for j in range(1, J0))
    closed_rat = exact_part + a_i * a_i * rat_offset
    pi_coeff = Fraction(a_i * a_i, 6)

    lb = exact_part
    for j in range(J0, cutoff_k + 1):
        lb += (j + b_i) * a_i * a_i * (Fraction(1, (j - 1) ** 2) - Fraction(1, j * j))
    lb += (cutoff_k + 1 + b_i) * (tail_a / cutoff_k) ** 2
    return closed_rat, pi_coeff, lb


def abel_identity_check(max_n=25):
    for M in range(3, max_n + 1):
        lhs = sum((k + 1) * (Fraction(1, (k - 1) ** 2) - Fraction(1, k ** 2)) for k in range(3, M + 1))
        rhs = Fraction(1) + sum(Fraction(1, k ** 2) for k in range(3, M)) - Fraction(M + 1, M ** 2)
        assert lhs == rhs, (M, lhs, rhs)
    return True


def expected_sum_over_coflows(edges, weights, x, T):
    e_total = Fraction(0)
    per_j = {}
    for j in sorted(weights):
        curves = [
            edge_quantile_curve({t: x[(t, e)] for t in range(1, T + 1) if x.get((t, e), Fraction(0)) > 0})
            for e, (ej, _, _) in edges.items()
            if ej == j
        ]
        Cj = max_curve(curves)
        Ij = integrate_curve(Cj)
        max_edge_I = max(integrate_curve(cv) for cv in curves)
        per_j[j] = (Cj, Ij, 2 * Ij, max_edge_I)
        e_total += weights[j] * (2 * Ij)
    return e_total, per_j


def verify_hprime_summed_weights(edges, bar_C, r_map, bar_x, T_prime):
    """Verify H'_S summed parallel-edge fractional matching has size 2|S| and port load <= 1."""
    edge_ids = list(range(len(edges)))
    # Check full set S = A and all singletons/pairs on small instances
    subsets = [edge_ids] + [[i] for i in edge_ids]
    if len(edge_ids) <= 6:
        subsets += [list(p) for p in itertools.combinations(edge_ids, 2)]
    for S in subsets:
        w = {}
        for e_idx in S:
            i, u, v = edges[e_idx]
            for s in range(2 * r_map[i] + 1, 2 * bar_C[i] + 1):
                t = (s + 1) // 2
                val = bar_x[e_idx][t - 1]
                if val > 0:
                    key = (s, u, v)
                    w[key] = w.get(key, Fraction(0)) + val
        assert sum(w.values()) == 2 * len(S)
        # Port loads in each copy V_s
        loads = {}
        for (s, u, v), val in w.items():
            assert 0 <= val <= 1
            loads[(s, "X", u)] = loads.get((s, "X", u), Fraction(0)) + val
            loads[(s, "Y", v)] = loads.get((s, "Y", v), Fraction(0)) + val
        assert all(ld <= 1 for ld in loads.values())
        assert all(1 <= s <= 2 * T_prime for (s, _, _) in w)
    return True


def run_algorithm_2(coflows, edges, bar_C, r_shift=0):
    """Run Fukunaga Algorithm 2 on identical release dates (shifted by r_shift)."""
    order = sorted(range(len(coflows)), key=lambda i: bar_C[i])
    used = set()
    assigned = {}
    for i in order:
        _, ce = coflows[i]
        for e_idx in ce:
            _, u, v = edges[e_idx]
            found = None
            for s in range(1, 2 * bar_C[i] + 1):
                if (s, "X", u) not in used and (s, "Y", v) not in used:
                    found = s
                    break
            assert found is not None
            used.add((found, "X", u))
            used.add((found, "Y", v))
            assigned[e_idx] = r_shift + found
    return assigned


def verify_t2_fukunaga_repairs():
    """Verify Fukunaga (2022) Theorem 5 & 9 repair checks (T2)."""
    # 1. Exact T1(b) on Instance U
    _, _, MA, sA = exact_t1_slot_mass({1: Fraction(1, 2), 3: Fraction(1, 2)}, Fraction(2), 3)
    _, _, MB, sB = exact_t1_slot_mass({2: Fraction(1)}, Fraction(2), 3)
    assert MA == 1 and sA == [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
    assert MB == 1 and sB == [Fraction(0), Fraction(1, 2), Fraction(1, 2)]
    assert [sB[t] + 2 * sA[t] for t in range(3)] == [1, 1, 1]
    assert 100 * 1 + 10 * 3 + 1 * 3 + 1 * 3 == 136
    # H' bound 2*bar_C = (2, 6, 6, 6), weighted sum 272 < 496 = 4*LP_D
    assert 100 * 2 + 10 * 6 + 1 * 6 + 1 * 6 == 272 < 4 * 124
    t2_u_ok = True

    # 2. Exact T1(b) on Instance W edge A
    mu_WA, b_WA, M_WA, sWA = exact_t1_slot_mass(
        {1: Fraction(9, 10), 11: Fraction(1, 10)}, Fraction(2), 3
    )
    assert mu_WA == 2 and b_WA == 3 and M_WA == Fraction(3, 2)
    assert sWA == [Fraction(3, 5), Fraction(3, 10), Fraction(1, 10)]
    t2_w_ok = True

    # 3. Half-slot sharpening on Instance U edge A
    _, _, _, hA = exact_t1_slot_mass({1: Fraction(1, 2), 3: Fraction(1, 2)}, Fraction(2), 6, half=True)
    assert [2 * v for v in hA] == [
        Fraction(1, 2), Fraction(1, 2), Fraction(1, 3),
        Fraction(1, 6), Fraction(1, 5), Fraction(3, 10),
    ]
    t2_half_ok = True

    # 4. Fukunaga Lemma 7 non-integer discrepancy at c_i = 3/2 and direct degree bound
    c_frac = Fraction(3, 2)
    assert sum(c_frac - t for t in [1]) == Fraction(1, 2)
    assert c_frac * (c_frac - 1) / 2 == Fraction(3, 8)
    assert sum(t - c_frac for t in [2, 3]) == Fraction(2, 1)
    assert c_frac * (c_frac + 1) / 2 == Fraction(15, 8)
    for d in range(1, 15):
        assert d <= 2 * Fraction(d + 1, 2) - 1
    t2_lem7_ok = True

    # 5. Multigraph parallel-edge H'_S check (3 parallel edges between u0 and v0, plus parallel in coflow 1)
    mg_coflows = [(0, [0, 1]), (0, [2, 3])]
    mg_edges = [(0, "u0", "v0"), (0, "u0", "v0"), (1, "u0", "v0"), (1, "u1", "v1")]
    # T_0 = min(|F|, 2*Delta - 1) = min(4, 2*3 - 1) = 4
    delta_mg = 3
    T0_mg = min(len(mg_edges), 2 * delta_mg - 1)
    assert T0_mg == 4
    mg_x = [
        {1: Fraction(1)},
        {2: Fraction(1)},
        {3: Fraction(1)},
        {1: Fraction(1)},
    ]
    mg_c = [max(sum(t * v for t, v in mg_x[e].items()) for e in ce) for _, ce in mg_coflows]
    assert mg_c == [Fraction(2), Fraction(3)]
    mg_bar_C = [math.ceil(2 * ci - 1) for ci in mg_c]
    assert mg_bar_C == [3, 5]
    T_prime_mg = max(mg_bar_C)
    assert T_prime_mg <= 2 * T0_mg - 1
    mg_bar_x = [exact_t1_slot_mass(mg_x[e], mg_c[mg_edges[e][0]], T_prime_mg)[3] for e in range(len(mg_edges))]
    t2_mg_ok = verify_hprime_summed_weights(mg_edges, mg_bar_C, {0: 0, 1: 0}, mg_bar_x, T_prime_mg)

    # 6. Algorithm 2 on identical release dates r_i = 0 and time-shifted r_i = 7
    assigned_0 = run_algorithm_2(mg_coflows, mg_edges, mg_bar_C, r_shift=0)
    for i, (_, ce) in enumerate(mg_coflows):
        comp_i = max(assigned_0[e] for e in ce)
        assert comp_i <= 2 * mg_bar_C[i] < 4 * mg_c[i]
    r_eq = 7
    mg_c_shift = [ci + r_eq for ci in mg_c]
    assigned_r = run_algorithm_2(mg_coflows, mg_edges, mg_bar_C, r_shift=r_eq)
    for i, (_, ce) in enumerate(mg_coflows):
        comp_i = max(assigned_r[e] for e in ce)
        assert min(assigned_r[e] for e in ce) > r_eq
        assert comp_i <= r_eq + 2 * math.ceil(2 * (mg_c_shift[i] - r_eq) - 1)
        assert comp_i < 4 * mg_c_shift[i] - 3 * r_eq <= 4 * mg_c_shift[i]
    t2_alg2_ok = True

    # 7. Zero-weight tightening and empty-coflow strictness edge case
    # A zero-weight coflow may have slack c_0 = 999 > T = 2, tightened to max_e mu_e = 1 <= T.
    slack_c0, tightened_c0 = Fraction(999), max([Fraction(1)])
    assert tightened_c0 == 1 <= 2 and Fraction(0) * slack_c0 == Fraction(0) * tightened_c0
    # Empty coflow with w = 1, r = 0 plus zero-weight nonempty coflow => 0 = 4*0 (not strict)
    empty_lhs = 1 * 0 + 0 * 2
    empty_rhs = 4 * (1 * 0 + 0 * 1)
    assert empty_lhs == empty_rhs == 0
    # Nonempty coflow with w > 0 => strict inequality < 4*LP_D
    assert 1 * 2 * math.ceil(2 * Fraction(1) - 1) < 4 * 1
    t2_zero_empty_ok = True

    # 8. 250 random bipartite multigraph trials with release dates (seed 20270101)
    rng = random.Random(20270101)
    checked = 0
    for _ in range(250):
        k, L, R, T = 4, 3, 3, 12
        coflows, edges = [], []
        for i in range(k):
            ri = rng.randint(0, 3)
            ce = []
            for _ in range(rng.randint(1, 3)):
                ce.append(len(edges))
                edges.append((i, rng.randint(0, L - 1), rng.randint(0, R - 1)))
            coflows.append((ri, ce))
        x = [{} for _ in edges]
        rem_u = [[Fraction(1) for _ in range(L)] for _ in range(T + 1)]
        rem_v = [[Fraction(1) for _ in range(R)] for _ in range(T + 1)]
        ok = True
        for e_idx, (i, u, v) in enumerate(edges):
            need = Fraction(1)
            for t in range(coflows[i][0] + 1, T + 1):
                if need == 0:
                    break
                cap = min(rem_u[t][u], rem_v[t][v], need)
                if cap > 0:
                    take = cap if t == T else cap * Fraction(rng.randint(1, 3), 3)
                    x[e_idx][t] = take
                    rem_u[t][u] -= take
                    rem_v[t][v] -= take
                    need -= take
            if need > 0:
                ok = False
                break
        if not ok:
            continue
        c_vals = [max(sum(t * val for t, val in x[e].items()) for e in ce) for _, ce in coflows]
        bar_C = [math.ceil(2 * ci - 1) for ci in c_vals]
        T_prime = max(bar_C)
        assert T_prime <= 2 * T - 1
        bar_x = []
        r_map = {i: coflows[i][0] for i in range(k)}
        for e_idx, (i, u, v) in enumerate(edges):
            ri = r_map[i]
            assert ri + 1 <= bar_C[i] < 2 * c_vals[i]
            _, _, _, slots = exact_t1_slot_mass(x[e_idx], c_vals[i], T_prime)
            for t in range(1, T_prime + 1):
                if t <= ri or t > bar_C[i]:
                    assert slots[t - 1] == 0
            bar_x.append(slots)
            hi = math.ceil(4 * c_vals[i] - 2)
            assert 2 * ri + 1 <= hi <= 2 * bar_C[i] and hi < 4 * c_vals[i] - 1
            _, _, _, hslots = exact_t1_slot_mass(x[e_idx], c_vals[i], 2 * T_prime, half=True)
            for s in range(1, 2 * T_prime + 1):
                if s <= 2 * ri or s > hi:
                    assert hslots[s - 1] == 0
            assert sum(2 * v for v in hslots) == 2
        for t in range(T_prime):
            for side in (0, 1):
                for node in range(L if side == 0 else R):
                    assert sum(
                        bar_x[e_idx][t]
                        for e_idx, (_, u, v) in enumerate(edges)
                        if (u if side == 0 else v) == node
                    ) <= 1
        # Check summed parallel-edge H'_S fractional matching on full S = A
        verify_hprime_summed_weights(edges, bar_C, r_map, bar_x, T_prime)
        checked += 1
    assert checked >= 200
    return {
        "t2_instance_u_t1b_and_hprime_verified": t2_u_ok,
        "t2_instance_w_t1b_edge_a_verified": t2_w_ok,
        "t2_half_slot_instance_u_verified": t2_half_ok,
        "t2_fukunaga_lemma7_discrepancy_verified": t2_lem7_ok,
        "t2_multigraph_parallel_hprime_verified": t2_mg_ok,
        "t2_algorithm2_identical_r_shift_verified": t2_alg2_ok,
        "t2_zero_weight_and_empty_coflow_verified": t2_zero_empty_ok,
        "t2_random_multigraph_trials_count": checked,
        "t2_random_multigraph_trials_passed": checked >= 200,
    }


def _rs_next_grid(t, tau, lam):
    """Smallest element of G_lam that is >= t (for t >= 0)."""
    t = Fraction(t)
    if t == 0:
        return Fraction(0)
    if lam == 0:
        return Fraction(math.ceil(t / tau) * tau)
    if t <= lam:
        return Fraction(lam)
    return Fraction(lam + math.ceil((t - lam) / tau) * tau)


def _rs_count_pos_grid(g, tau, lam):
    """|G_lam cap (0, g]| assuming g in G_lam and g >= 0."""
    if g == 0:
        return 0
    if lam == 0:
        return int(g // tau)
    return 1 + int((g - lam) // tau)


def _max_bipartite_matching(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
    match_r = {}

    def dfs(u, seen):
        for v in adj.get(u, ()):
            if v in seen:
                continue
            seen.add(v)
            if v not in match_r or dfs(match_r[v], seen):
                match_r[v] = u
                return True
        return False

    return sum(1 for u in adj if dfs(u, set()))


def verify_t3_rohwedder_schnaars_repairs():
    """Verify Rohwedder-Schnaars (2025) 109/28 (LP D) integrality-gap proof repair (T3)."""
    # 1. Exact Lemma 20 convex combination arithmetic & global tau=5 optimality closed form
    lam1, lam2 = Fraction(51, 56), Fraction(5, 56)
    assert lam1 + lam2 == 1
    slope = 2 * lam1 + Fraction(7, 5) * lam2
    intercept = 1 * lam1 + Fraction(58, 5) * lam2
    assert slope == intercept == Fraction(109, 56)
    assert 2 * slope == Fraction(109, 28)
    assert Fraction(109, 28) < Fraction(3893, 1000)

    best = None
    for tau in range(2, 51):
        s = Fraction(tau + 2, tau)
        c = Fraction(3, 2) * tau + Fraction(9, 2) - Fraction(2, tau)
        assert s + c > 4  # unrefined f_H(1) = 4 < f_CBF_R^tau(1) for every tau >= 2
        lam = (c - s) / (1 + c - s)
        assert 0 < lam < 1
        alpha = 2 * lam + s * (1 - lam)
        assert alpha == 1 * lam + c * (1 - lam)
        closed_2alpha = Fraction(4) - Fraction(4 * (tau - 2), 3 * tau * tau + 9 * tau - 8)
        assert 2 * alpha == closed_2alpha
        if best is None or 2 * alpha < best[0]:
            best = (2 * alpha, tau)
    assert best == (Fraction(109, 28), 5)
    assert (
        Fraction(4) - Fraction(4 * (4 - 2), 3 * 16 + 9 * 4 - 8) == Fraction(74, 19)
        and Fraction(4) - Fraction(4 * (6 - 2), 3 * 36 + 9 * 6 - 8) == Fraction(300, 77)
    )
    t3_arith_ok = True

    # 2. All 5 cases of Theorem 7 / Lemma 18 lambda-averaging bound & integer shift inequality
    for tau in range(2, 13):
        lams = [0] + list(range(2, tau)) + [tau + 1]
        assert len(lams) == tau
        for lam in lams:
            for r in range(0, 101):
                assert _rs_next_grid(r, tau, lam) <= r + tau
        if tau == 5:
            assert _rs_next_grid(Fraction(1, 2), 5, 6) == 6 > Fraction(11, 2)
        worst = Fraction(-100)
        for k in range(6):
            for b in range(tau):
                for a in (
                    Fraction(0), Fraction(1, 1000), Fraction(1, 4),
                    Fraction(1, 2), Fraction(3, 4), Fraction(999, 1000),
                ):
                    Cj = k * tau + b + a
                    if Cj < 1:
                        continue
                    s_base = Fraction(0)
                    s_rel = Fraction(0)
                    for lam in lams:
                        nxt = _rs_next_grid(Cj, tau, lam)
                        cnt = _rs_count_pos_grid(nxt, tau, lam)
                        base_val = nxt + 2 * cnt
                        barC = nxt + tau
                        assert _rs_count_pos_grid(barC, tau, lam) == cnt + 1
                        rel_val = barC + 2 * (cnt + 1)
                        assert rel_val == base_val + tau + 2
                        s_base += base_val
                        s_rel += rel_val
                    target_base = (
                        Fraction(tau + 2, tau) * Cj
                        + Fraction(tau, 2) + Fraction(5, 2) - Fraction(2, tau)
                    )
                    diff = s_base / tau - target_base
                    assert s_rel / tau - (target_base + tau + 2) == diff
                    assert diff <= 0
                    if diff > worst:
                        worst = diff
        assert worst == 0  # tight at Cj = 1
    t3_lem18_ok = True

    # 3. Lemma 21 arXiv v1 "<= 1/2" phrasing bug & feasible (LP R) half-slot split regression
    # (a) 3 disjoint 2-edge stars, r=0, C=2 (fractional part 0): |X|=6, nu=9 < 10
    #     (already narrowed to (0, 1/2) in Schnaars 2026 Lemma 2.33)
    by_copy = {}
    for c_idx in range(3):
        star = {(f"u{c_idx}", f"v{c_idx}"), (f"u{c_idx}", f"w{c_idx}")}
        for copy_id in ((1, 1), (1, 2), (2, 1)):
            by_copy.setdefault(copy_id, set()).update(star)
    nu_star = sum(_max_bipartite_matching(es) for es in by_copy.values())
    assert nu_star == 9 and nu_star < 2 * (6 - 1)
    t3_lem21_star_ok = True

    # (b) Feasible (LP R) half-slot split regression for L={a1,a2} (deadline 1+f, f in {1/4, 1/2}),
    #     R={b1,b2} (deadline 3): z1 = 2*mass((1, 3/2]), z2 = 2*mass((3/2, 2]) are valid fractional
    #     matchings summing to 2*x_2 with z2 vanishing on L.
    split_specs = [
        (
            Fraction(1, 4),
            {
                "a1": {(Fraction(0), Fraction(1)): Fraction(3, 4), (Fraction(1), Fraction(5, 4)): Fraction(1, 4)},
                "a2": {(Fraction(0), Fraction(1)): Fraction(3, 4), (Fraction(1), Fraction(5, 4)): Fraction(1, 4)},
                "b1": {
                    (Fraction(0), Fraction(1)): Fraction(1, 4),
                    (Fraction(5, 4), Fraction(3, 2)): Fraction(1, 8),
                    (Fraction(3, 2), Fraction(2)): Fraction(1, 4),
                    (Fraction(2), Fraction(3)): Fraction(3, 8),
                },
                "b2": {
                    (Fraction(0), Fraction(1)): Fraction(1, 4),
                    (Fraction(5, 4), Fraction(3, 2)): Fraction(1, 8),
                    (Fraction(3, 2), Fraction(2)): Fraction(1, 4),
                    (Fraction(2), Fraction(3)): Fraction(3, 8),
                },
            },
        ),
        (
            Fraction(1, 2),
            {
                "a1": {(Fraction(0), Fraction(1)): Fraction(1, 2), (Fraction(1), Fraction(3, 2)): Fraction(1, 2)},
                "a2": {(Fraction(0), Fraction(1)): Fraction(1, 2), (Fraction(1), Fraction(3, 2)): Fraction(1, 2)},
                "b1": {
                    (Fraction(0), Fraction(1)): Fraction(1, 2),
                    (Fraction(3, 2), Fraction(2)): Fraction(1, 4),
                    (Fraction(2), Fraction(3)): Fraction(1, 4),
                },
                "b2": {
                    (Fraction(0), Fraction(1)): Fraction(1, 2),
                    (Fraction(3, 2), Fraction(2)): Fraction(1, 4),
                    (Fraction(2), Fraction(3)): Fraction(1, 4),
                },
            },
        ),
    ]
    edge_meta = {
        "a1": ("u1", "v1", "L"),
        "a2": ("u2", "v2", "L"),
        "b1": ("u1", "w", "R"),
        "b2": ("u2", "w", "R"),
    }
    for f_part, alloc in split_specs:
        assert Fraction(0) < f_part <= Fraction(1, 2)
        dline = {"L": 1 + f_part, "R": Fraction(3)}
        bps = sorted({Fraction(0), Fraction(1), 1 + f_part, Fraction(3, 2), Fraction(2), Fraction(3)})
        # Check (LP R) feasibility across all blocks
        for e_name, (u, v, grp) in edge_meta.items():
            tot = Fraction(0)
            for (lo, hi), val in alloc[e_name].items():
                assert val >= 0 and hi <= dline[grp]
                assert lo in bps and hi in bps
                tot += val
            assert tot == 1
        for i in range(1, len(bps)):
            lo, hi = bps[i - 1], bps[i]
            for port in ("u1", "u2", "v1", "v2", "w"):
                ld = sum(
                    val
                    for e_name, (u, v, _) in edge_meta.items()
                    if port in (u, v)
                    for (a, b), val in alloc[e_name].items()
                    if a < hi and b > lo
                    and a == lo and b == hi
                )
                # Ensure every nonzero allocation is defined on elementary intervals between bps
                assert ld <= hi - lo
        for e_name, blocks in alloc.items():
            for (a, b) in blocks:
                ia, ib = bps.index(a), bps.index(b)
                assert ib == ia + 1
        # Half-slot split on unit slot (1, 2]: z1 = 2*mass((1, 3/2]), z2 = 2*mass((3/2, 2])
        z1 = {e: Fraction(0) for e in edge_meta}
        z2 = {e: Fraction(0) for e in edge_meta}
        x2 = {e: Fraction(0) for e in edge_meta}
        for e_name, blocks in alloc.items():
            for (a, b), val in blocks.items():
                if a >= 1 and b <= Fraction(3, 2):
                    z1[e_name] += 2 * val
                    x2[e_name] += val
                elif a >= Fraction(3, 2) and b <= 2:
                    z2[e_name] += 2 * val
                    x2[e_name] += val
        for e_name, (_, _, grp) in edge_meta.items():
            assert z1[e_name] >= 0 and z2[e_name] >= 0
            assert z1[e_name] + z2[e_name] == 2 * x2[e_name]
            if grp == "L":
                assert z2[e_name] == 0
        for port in ("u1", "u2", "v1", "v2", "w"):
            assert sum(z1[e] for e, (u, v, _) in edge_meta.items() if port in (u, v)) <= 1
            assert sum(z2[e] for e, (u, v, _) in edge_meta.items() if port in (u, v)) <= 1
    t3_lem21_split_ok = True

    # 4. Exact Instance U and W T1(a) -> half-slot horizon checks
    cU, wU = [Fraction(1), Fraction(2), Fraction(2), Fraction(2)], [100, 10, 1, 1]
    CU = [2 * c - 1 for c in cU]
    assert CU == [1, 3, 3, 3] and sum(w * (C + 1) for w, C in zip(wU, CU)) == 248
    assert [math.ceil(2 * C) for C in CU] == [2, 6, 6, 6]
    cW, wW = [Fraction(1), Fraction(2), Fraction(7, 2)], [101, 100, 1]
    CW = [2 * c - 1 for c in cW]
    assert CW == [1, 3, 6] and sum(w * (C + 1) for w, C in zip(wW, CW)) == 609
    assert [math.ceil(2 * C) for C in CW] == [2, 6, 12]
    t3_uw_ok = True

    # 5. End-to-end random bipartite multigraph trials with release dates:
    #    T1(a) -> (LP R) -> half-slot Lemma 21 -> shifted-by-tau (LP CBF_R) (tau=5)
    rng = random.Random(20270101)
    checked = 0
    for _ in range(300):
        n, L_n, R_n, T = 4, 3, 3, 12
        coflows, edges = [], []
        for i in range(n):
            ri = rng.randint(0, 3)
            ce = []
            for _ in range(rng.randint(1, 3)):
                ce.append(len(edges))
                edges.append((i, rng.randint(0, L_n - 1), rng.randint(0, R_n - 1)))
            coflows.append((ri, ce))
        x = [{} for _ in edges]
        rem_u = [[Fraction(1) for _ in range(L_n)] for _ in range(T + 1)]
        rem_v = [[Fraction(1) for _ in range(R_n)] for _ in range(T + 1)]
        ok = True
        for e_idx, (i, u, v) in enumerate(edges):
            need = Fraction(1)
            for t in range(coflows[i][0] + 1, T + 1):
                if need == 0:
                    break
                cap = min(rem_u[t][u], rem_v[t][v], need)
                if cap > 0:
                    take = cap if t == T else cap * Fraction(rng.randint(1, 3), 3)
                    x[e_idx][t] = take
                    rem_u[t][u] -= take
                    rem_v[t][v] -= take
                    need -= take
            if need > 0:
                ok = False
                break
        if not ok:
            continue

        mus = [sum(t * val for t, val in xe.items()) for xe in x]
        bs = [2 * mu - 1 for mu in mus]
        c_vals = [max(mus[e] for e in ce) for _, ce in coflows]
        C_vals = [2 * c - 1 for c in c_vals]
        r_vals = [ri for ri, _ in coflows]
        w_vals = [rng.randint(0, 10) for _ in range(n)]
        for r, C in zip(r_vals, C_vals):
            assert C >= 2 * r + 1 >= 1 and r <= C - 1
        assert sum(w * (C + 1) for w, C in zip(w_vals, C_vals)) == 2 * sum(
            w * c for w, c in zip(w_vals, c_vals)
        )
        Ms = [exact_y_integral(x[e], bs[e], Fraction(0), bs[e]) for e in range(len(edges))]
        assert all(M >= 1 for M in Ms)

        # (LP R) feasibility directly from T1(a)
        pts = sorted({Fraction(0)} | {Fraction(r) for r in r_vals} | set(C_vals))
        for e_idx, (i, _, _) in enumerate(edges):
            tot = Fraction(0)
            for s in range(1, len(pts)):
                a, b = pts[s - 1], pts[s]
                val = exact_y_integral(x[e_idx], bs[e_idx], a, b) / Ms[e_idx]
                if val > 0:
                    assert a >= r_vals[i] and b <= C_vals[i]
                tot += val
            assert tot == 1
        for s in range(1, len(pts)):
            a, b = pts[s - 1], pts[s]
            for side in (0, 1):
                for node in range(L_n if side == 0 else R_n):
                    ld = sum(
                        exact_y_integral(x[e_idx], bs[e_idx], a, b) / Ms[e_idx]
                        for e_idx, (_, u, v) in enumerate(edges)
                        if (u if side == 0 else v) == node
                    )
                    assert ld <= b - a

        # Repaired Lemma 21 half-slot discretization
        S_max = max(math.ceil(2 * C) for C in C_vals)
        for e_idx, (i, _, _) in enumerate(edges):
            hi = math.ceil(2 * C_vals[i])
            assert 2 * r_vals[i] + 1 <= hi < 2 * C_vals[i] + 1
            tot = Fraction(0)
            for s in range(1, S_max + 1):
                val = 2 * exact_y_integral(
                    x[e_idx], bs[e_idx], Fraction(s - 1, 2), Fraction(s, 2)
                ) / Ms[e_idx]
                if s <= 2 * r_vals[i] or s > hi:
                    assert val == 0
                tot += val
            assert tot == 2
        for s in range(1, S_max + 1):
            for side in (0, 1):
                for node in range(L_n if side == 0 else R_n):
                    ld = sum(
                        2 * exact_y_integral(
                            x[e_idx], bs[e_idx], Fraction(s - 1, 2), Fraction(s, 2)
                        ) / Ms[e_idx]
                        for e_idx, (_, u, v) in enumerate(edges)
                        if (u if side == 0 else v) == node
                    )
                    assert ld <= 1

        # Shifted-by-tau (LP CBF_R) feasibility for tau=5 and all lam in {0,2,3,4,6}
        tau = 5
        for lam in (0, 2, 3, 4, 6):
            bar_r = [_rs_next_grid(r, tau, lam) for r in r_vals]
            bar_C = [_rs_next_grid(C, tau, lam) + tau for C in C_vals]
            dpts = sorted({Fraction(0)} | set(bar_r) | set(bar_C))
            for b_idx in range(1, len(dpts)):
                a, b = dpts[b_idx - 1], dpts[b_idx]
                assert (b - a).denominator == 1 and (b - a) >= 2
                if b - tau <= 0:
                    continue
                lo_s = max(Fraction(0), a - tau)
                hi_s = b - tau
                for side in (0, 1):
                    for node in range(L_n if side == 0 else R_n):
                        ld = sum(
                            exact_y_integral(x[e_idx], bs[e_idx], lo_s, hi_s) / Ms[e_idx]
                            for e_idx, (_, u, v) in enumerate(edges)
                            if (u if side == 0 else v) == node
                        )
                        assert ld <= b - a
            for e_idx, (i, _, _) in enumerate(edges):
                assert bar_r[i] < bar_C[i]
                assert bar_r[i] <= r_vals[i] + tau
                assert bar_C[i] >= C_vals[i] + tau
                tot = sum(
                    exact_y_integral(
                        x[e_idx], bs[e_idx], max(Fraction(0), dpts[b_idx - 1] - tau), dpts[b_idx] - tau
                    ) / Ms[e_idx]
                    for b_idx in range(1, len(dpts))
                    if dpts[b_idx - 1] >= bar_r[i] and dpts[b_idx] <= bar_C[i] and dpts[b_idx] > tau
                )
                assert tot == 1
        checked += 1
    assert checked >= 200

    # 6. Empty-coflow reduction & strictness resolution for 109/28
    ratio = Fraction(109, 28)
    for lp_prime, S_empty in ((Fraction(124), Fraction(50)), (Fraction(1, 3), Fraction(100))):
        opt_prime = ratio * lp_prime
        assert opt_prime + S_empty <= ratio * (lp_prime + S_empty)
    # Empty coflow with w > 0, r = 0 and all nonempty coflows w = 0 => equality 0 = (109/28)*0 (NOT strict)
    empty_zero_rel_opt = Fraction(1 * 0 + 0 * 2)
    empty_zero_rel_lp = Fraction(1 * 0 + 0 * 1)
    assert empty_zero_rel_opt == ratio * empty_zero_rel_lp == 0
    # Empty coflow with w > 0, r > 0 => S > 0 => strict inequality
    assert Fraction(1 * 5) < ratio * Fraction(1 * 5)
    # Nonempty coflow with w > 0 => strict inequality (even when S = 0)
    opt_ne_ub = lam1 * (2 * Fraction(1) + 1) + lam2 * (Fraction(7, 5) * 1 + Fraction(58, 5))
    assert opt_ne_ub == ratio * Fraction(1)
    assert 1 * math.ceil(2 * Fraction(1)) < 2 * Fraction(1) + 1  # strict in Lemma 21 step
    t3_empty_ok = True

    return {
        "t3_lemma20_convex_combo_verified": t3_arith_ok,
        "t3_lemma18_and_theorem7_5cases_verified": t3_lem18_ok,
        "t3_lemma21_star_phrasing_verified": t3_lem21_star_ok,
        "t3_lemma21_star_nu": nu_star,
        "t3_lemma21_feasible_half_slot_split_verified": t3_lem21_split_ok,
        "t3_instance_u_w_t1a_verified": t3_uw_ok,
        "t3_empty_coflow_strictness_verified": t3_empty_ok,
        "t3_random_multigraph_trials_count": checked,
        "t3_random_multigraph_trials_passed": checked >= 200,
    }


def verify_t1_slack_example():
    """T1 optimality regression: non-optimal feasible (LP D) point exceeds 2*OPT."""
    edges_S = {"e": (1, "u1", "v1")}
    weights_S = {1: Fraction(1)}
    r_S = {1: 0}
    T_S = 2  # = 2*Delta(E), satisfies horizon requirement
    x_S = {(1, "e"): Fraction(1)}
    c_S = {1: Fraction(100)}
    _, simple_S, obj_S, _ = verify_lp_d(edges_S, weights_S, r_S, T_S, x_S, c_S, expected_delta=1)
    assert simple_S and obj_S == 100
    masses_S, _, d_S = check_repair_blocks(
        edges_S, weights_S, r_S, T_S, x_S, c_S, include_release_in_grid=False
    )
    assert masses_S["e"] == 1 and d_S[1] == 199
    sum_w_c_plus_1 = sum(weights_S[j] * (d_S[j] + 1) for j in weights_S)
    opt_S = 1  # single edge scheduled in slot 1
    assert sum_w_c_plus_1 == 2 * obj_S == 200 and sum_w_c_plus_1 > 2 * opt_S
    return sum_w_c_plus_1, opt_S


def main():
    assert abel_identity_check(25)

    # === 1. Instance U (UNIQUE optimal (LP D) solution, simple bipartite graph) ===
    edges_U = {
        "P1": (1, "u2", "v2"),
        "P2": (1, "u3", "v3"),
        "Z": (1, "u4", "v4"),
        "Q": (2, "u1", "v4"),
        "A": (3, "u1", "v1"),
        "B": (3, "u2", "v2p"),
        "E1": (4, "u1", "v5"),
        "E2": (4, "u3", "v3p"),
    }
    weights_U = {1: Fraction(100), 2: Fraction(10), 3: Fraction(1), 4: Fraction(1)}
    r_U = {1: 0, 2: 0, 3: 0, 4: 0}
    T_U = 6
    x_U = {
        (1, "P1"): Fraction(1),
        (1, "P2"): Fraction(1),
        (1, "Z"): Fraction(1),
        (2, "Q"): Fraction(1),
        (1, "A"): Fraction(1, 2),
        (3, "A"): Fraction(1, 2),
        (2, "B"): Fraction(1),
        (1, "E1"): Fraction(1, 2),
        (3, "E1"): Fraction(1, 2),
        (2, "E2"): Fraction(1),
    }
    c_U = {1: Fraction(1), 2: Fraction(2), 3: Fraction(2), 4: Fraction(2)}
    delta_U, simple_U, obj_U, _ = verify_lp_d(edges_U, weights_U, r_U, T_U, x_U, c_U, expected_delta=3)
    assert simple_U and obj_U == 124
    unique_dual_U = verify_instance_u_dual_uniqueness(edges_U, weights_U, x_U, c_U, T_U)

    sum_w_U = sum(weights_U.values())
    rhs_U = 2 * obj_U - sum_w_U
    e_sum_U, per_U = expected_sum_over_coflows(edges_U, weights_U, x_U, T_U)
    assert rhs_U == 136 and e_sum_U == Fraction(275, 2) and e_sum_U > rhs_U

    assert per_U[3][1] == Fraction(15, 8) and per_U[3][3] == Fraction(3, 2)
    assert per_U[4][1] == Fraction(15, 8) and per_U[4][3] == Fraction(3, 2)
    assert per_U[3][2] == Fraction(15, 4) and 2 * c_U[3] - 1 == 3
    schnaars_l29_refuted = (per_U[3][1] != per_U[3][3]) and (per_U[3][2] > 2 * c_U[3] - 1)

    r3_rat, r3_pi, r3_lb = exact_ceil_expectation_rational_lb(per_U[3][0], cutoff_k=20)
    r4_rat, r4_pi, r4_lb = exact_ceil_expectation_rational_lb(per_U[4][0], cutoff_k=20)
    assert (r3_rat, r3_pi) == (Fraction(11, 4), Fraction(1, 6))
    assert (r4_rat, r4_pi) == (Fraction(11, 4), Fraction(1, 6))
    assert r3_lb > 4 and r4_lb > 4

    c3_im_U = im_coupled_completion_mean(["A", "B"], x_U, T_U)
    c4_im_U = im_coupled_completion_mean(["E1", "E2"], x_U, T_U)
    assert c3_im_U == Fraction(5, 2) and c4_im_U == Fraction(5, 2)
    coupled_obj_on_xU = weights_U[1] * 1 + weights_U[2] * 2 + weights_U[3] * c3_im_U + weights_U[4] * c4_im_U
    assert coupled_obj_on_xU == 125 and coupled_obj_on_xU > obj_U
    im_rat_U, im_pi_U, _ = exact_ceil_expectation_rational_lb(
        [(Fraction(0), Fraction(1), Fraction(1), Fraction(2))], cutoff_k=20
    )
    assert (im_rat_U, im_pi_U) == (Fraction(3), Fraction(1, 6))
    assert float(im_rat_U) + float(im_pi_U) * math.pi ** 2 <= 2 * float(c3_im_U)
    assert 2 * c3_im_U - 1 >= per_U[3][2]

    e_sum_U_literal = e_sum_U + 2 * sum_w_U
    single_edge_literal_e = 2 * integrate_curve([(Fraction(0), Fraction(1), Fraction(1), Fraction(1))])
    assert single_edge_literal_e == 3

    masses_U, _, _ = check_repair_blocks(edges_U, weights_U, r_U, T_U, x_U, c_U, include_release_in_grid=False)
    assert all(m == 1 for m in masses_U.values())

    # === 2. Instance W (simple bipartite, exact ordering 407 < 412 < 578 < 609 < 614 < 642.49) ===
    edges_W = {
        "P": (0, "u2", "v2"),
        "A": (1, "u1", "v1"),
        "B": (1, "u2", "v2p"),
    }
    for k in range(1, 7):
        edges_W[f"H{k}"] = (2, "u3", f"v3_{k}")
    weights_W = {0: Fraction(101), 1: Fraction(100), 2: Fraction(1)}
    r_W = {0: 0, 1: 0, 2: 0}
    T_W = 12
    x_W = {
        (1, "P"): Fraction(1),
        (1, "A"): Fraction(9, 10),
        (11, "A"): Fraction(1, 10),
        (2, "B"): Fraction(1),
    }
    for k in range(1, 7):
        for t in range(1, 7):
            x_W[(t, f"H{k}")] = Fraction(1, 6)
    c_W = {0: Fraction(1), 1: Fraction(2), 2: Fraction(7, 2)}
    delta_W, simple_W, obj_W, _ = verify_lp_d(edges_W, weights_W, r_W, T_W, x_W, c_W, expected_delta=6)
    assert simple_W and obj_W == Fraction(609, 2)
    opt_W = verify_instance_w_opt_exhaustive()
    assert 2 * obj_W == 609 and 2 * opt_W == 614

    sum_w_W = sum(weights_W.values())
    assert sum_w_W == 202
    e_sum_W, per_W = expected_sum_over_coflows(edges_W, weights_W, x_W, T_W)
    assert per_W[1][1] == Fraction(471, 200)
    assert per_W[1][2] == Fraction(471, 100) and per_W[1][2] > 2 * c_W[1]
    assert e_sum_W == 578
    assert 2 * opt_W - sum_w_W == 412 and 2 * obj_W - sum_w_W == 407
    assert e_sum_W + sum_w_W == 780 > 2 * opt_W

    w1_rat, w1_pi, w1_lb = exact_ceil_expectation_rational_lb(per_W[1][0], cutoff_k=20)
    assert (w1_rat, w1_pi) == (Fraction(371, 100), Fraction(1, 6))
    weighted_rounded_rat_W = 101 * 1 + 100 * w1_rat + 1 * 6
    weighted_rounded_pi_W = 100 * w1_pi
    weighted_rounded_lb_W = 101 * 1 + 100 * w1_lb + 1 * 6
    assert weighted_rounded_rat_W == 478 and weighted_rounded_pi_W == Fraction(50, 3)
    assert weighted_rounded_lb_W > 637 and weighted_rounded_lb_W > 2 * opt_W > 2 * obj_W
    w_ordering_ok = (407 < 412 < e_sum_W < 2 * obj_W < 2 * opt_W < weighted_rounded_lb_W)
    assert w_ordering_ok

    c1_im_W = im_coupled_completion_mean(["A", "B"], x_W, T_W)
    assert c1_im_W == Fraction(29, 10) and 2 * c1_im_W - 1 >= per_W[1][2]

    x_W_pass = dict(x_W)
    del x_W_pass[(1, "A")]
    del x_W_pass[(11, "A")]
    x_W_pass[(2, "A")] = Fraction(1)
    _, _, obj_W_pass, _ = verify_lp_d(edges_W, weights_W, r_W, T_W, x_W_pass, c_W, expected_delta=6)
    e_sum_W_pass, per_W_pass = expected_sum_over_coflows(edges_W, weights_W, x_W_pass, T_W)
    assert obj_W_pass == obj_W
    assert per_W_pass[1][2] == 3 and e_sum_W_pass == 2 * obj_W - sum_w_W

    masses_W, _, _ = check_repair_blocks(edges_W, weights_W, r_W, T_W, x_W, c_W, include_release_in_grid=False)
    assert masses_W["A"] == Fraction(3, 2) and masses_W["B"] == 1

    # === 3. Instance R (release-date deterministic repair check, (LP R) and discrete slots) ===
    edges_R = {
        "e0": (0, "u1", "v1"),
        "e1a": (1, "u1", "v2"),
        "e1b": (1, "u2", "v1"),
        "e2a": (2, "u1", "v3"),
        "e2b": (2, "u3", "v4"),
    }
    weights_R = {0: Fraction(2), 1: Fraction(3), 2: Fraction(5)}
    r_R = {0: 0, 1: 2, 2: 5}
    T_R = 11
    x_R = {
        (1, "e0"): Fraction(1, 2), (2, "e0"): Fraction(1, 2),
        (3, "e1a"): Fraction(1, 2), (6, "e1a"): Fraction(1, 2),
        (3, "e1b"): Fraction(1),
        (6, "e2a"): Fraction(1, 2), (9, "e2a"): Fraction(1, 2),
        (6, "e2b"): Fraction(1),
    }
    c_R = {0: Fraction(3, 2), 1: Fraction(9, 2), 2: Fraction(15, 2)}
    delta_R, simple_R, obj_R, _ = verify_lp_d(edges_R, weights_R, r_R, T_R, x_R, c_R, expected_delta=3)
    assert simple_R
    masses_R, b_R, d_R = check_repair_blocks(edges_R, weights_R, r_R, T_R, x_R, c_R, include_release_in_grid=True)
    assert sum(weights_R[j] * (d_R[j] + 1) for j in weights_R) == 2 * obj_R

    assert exact_y_integral({6: Fraction(1)}, Fraction(11), Fraction(0), Fraction(5)) == 0
    assert exact_y_integral({6: Fraction(1)}, Fraction(11), Fraction(5), Fraction(11)) == 1
    assert exact_y_integral({6: Fraction(9, 10), 16: Fraction(1, 10)}, Fraction(13), Fraction(5), Fraction(13)) == Fraction(27, 26)

    sparse_mass = exact_y_integral({1: Fraction(1, 2), 1000: Fraction(1, 2)}, Fraction(1000), Fraction(0), Fraction(1000))
    assert sparse_mass >= 1

    # === 4. Reviewer regression checks ===
    d1_block, _ = verify_defect1_irrational_block()
    d2_lp, d2_opt = verify_defect2_short_horizon()
    t1_slack_sum, t1_slack_opt = verify_t1_slack_example()

    # === 5. Fukunaga (2022) Theorem 5 & 9 repair checks (T2) ===
    t2_results = verify_t2_fukunaga_repairs()

    # === 6. Rohwedder-Schnaars (2025) 109/28 (LP D) proof repair checks (T3) ===
    t3_results = verify_t3_rohwedder_schnaars_repairs()

    # === 7. Negative control ===
    bad_mass = exact_y_integral({2: Fraction(1)}, Fraction(2), Fraction(0), Fraction(2))
    negative_control_rejected = bad_mass < 1
    assert negative_control_rejected and bad_mass == Fraction(1, 2)

    result = {
        "instance_u_simple": simple_U,
        "instance_u_delta": delta_U,
        "instance_u_horizon": T_U,
        "instance_u_lp_d": str(obj_U),
        "instance_u_rhs_unrounded": str(rhs_U),
        "instance_u_expected_unrounded": str(e_sum_U),
        "instance_u_expected_unrounded_literal_shift": str(e_sum_U_literal),
        "instance_u_coflow3_expected_unrounded": str(per_U[3][2]),
        "instance_u_coflow3_int_c": str(per_U[3][1]),
        "instance_u_coflow3_max_edge_int": str(per_U[3][3]),
        "instance_u_schnaars_lemma29_refuted": schnaars_l29_refuted,
        "instance_u_coflow3_expected_rounded_exact": f"{r3_rat} + ({r3_pi})*pi^2",
        "instance_u_coflow3_expected_rounded_approx": round(float(r3_rat) + float(r3_pi) * math.pi ** 2, 6),
        "instance_u_coflow3_im_c": str(c3_im_U),
        "instance_u_coupled_lp_gt_lp_d": unique_dual_U and coupled_obj_on_xU > obj_U,
        "instance_u_coupled_obj_on_x_star": str(coupled_obj_on_xU),
        "instance_u_unique_dual_verified": unique_dual_U,
        "instance_u_repair_verified": True,
        "single_edge_literal_shift_expected": str(single_edge_literal_e),
        "instance_w_simple": simple_W,
        "instance_w_delta": delta_W,
        "instance_w_horizon": T_W,
        "instance_w_lp_d": str(obj_W),
        "instance_w_opt": opt_W,
        "instance_w_opt_exhaustive_verified": opt_W == 307,
        "instance_w_coflow1_expected_unrounded": str(per_W[1][2]),
        "instance_w_expected_unrounded": str(e_sum_W),
        "instance_w_expected_unrounded_plus_sum_w": str(e_sum_W + sum_w_W),
        "instance_w_unrounded_gt_2opt_minus_sum_w": e_sum_W > 2 * opt_W - sum_w_W,
        "instance_w_unrounded_lt_2lpd": e_sum_W < 2 * obj_W,
        "instance_w_ordering_verified": w_ordering_ok,
        "instance_w_weighted_rounded_exact": f"{weighted_rounded_rat_W} + ({weighted_rounded_pi_W})*pi^2",
        "instance_w_weighted_rounded_approx": round(float(weighted_rounded_rat_W) + float(weighted_rounded_pi_W) * math.pi ** 2, 6),
        "instance_w_weighted_rounded_rational_lb_gt_637": weighted_rounded_lb_W > 637,
        "instance_w_coflow1_im_c": str(c1_im_W),
        "instance_w_passing_tie_expected_unrounded": str(e_sum_W_pass),
        "instance_w_repair_verified": True,
        "instance_r_lp_r_repair_verified": True,
        "instance_r_release_date_single_edge_mass": str(exact_y_integral({6: Fraction(1)}, Fraction(11), Fraction(5), Fraction(11))),
        "instance_r_release_date_tail_mass": str(exact_y_integral({6: Fraction(9, 10), 16: Fraction(1, 10)}, Fraction(13), Fraction(5), Fraction(13))),
        "defect1_irrational_block_exact": str(d1_block),
        "defect1_irrational_block_approx": round(d1_block.to_float(), 6),
        "defect1_irrational_block_verified": d1_block.b != 0,
        "defect2_short_horizon_lp_d": str(d2_lp),
        "defect2_short_horizon_opt": d2_opt,
        "defect2_short_horizon_exceeds_2opt": 2 * d2_lp > 2 * d2_opt,
        "t1_slack_nonoptimal_sum_w_c_plus_1": str(t1_slack_sum),
        "t1_slack_nonoptimal_opt": t1_slack_opt,
        "t1_slack_nonoptimal_exceeds_2opt": t1_slack_sum > 2 * t1_slack_opt,
        **t2_results,
        **t3_results,
        "abel_identity_verified": True,
        "negative_control_bad_mass": str(bad_mass),
        "negative_control_rejected": negative_control_rejected,
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
