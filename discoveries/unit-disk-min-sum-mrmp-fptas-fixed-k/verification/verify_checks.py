#!/usr/bin/env python3
"""Deterministic supporting checks for unit-disk-min-sum-mrmp-fptas-fixed-k.

Scope: supporting sanity evidence only (does not prove Theorems T1 or T2 and
does not execute the full semi-algebraic cover construction of Theorem 5).
Self-contained standard-library script with no external dependencies.
"""
from __future__ import annotations

from fractions import Fraction
import heapq
import math


def check_exact_inequalities() -> dict:
    """Verify Lemma 4, Lemma 6, Theorem 1 inequality chains, and Theorem 5 exponents."""
    # Exact rational check of Theorem 1 approximation ratio:
    # (1 + eps/4)(1 + 2*eps/5) = 1 + 13/20 eps + 1/10 eps^2 < 1 + eps for all eps in (0, 1).
    for num in (1, 2, 5, 10, 50, 99, 999):
        eps = Fraction(num, 1000)
        ratio = (1 + eps / 4) * (1 + Fraction(2, 5) * eps)
        margin = (1 + eps) - ratio
        assert margin > 0, f"Theorem 1 ratio failed at eps={eps}"

    # Lemma 4 clamped-lift bound: overhead / eps < 0.31 < 1
    l4_max_ratio = 0.0
    for L in (1, 2, 10, 100, 1000):
        for eps in (0.99, 0.5, 0.1, 0.01, 1e-4):
            theta = eps / 10.0
            eps_p = min(eps / 20.0, (eps * eps) / (400.0 * (1.0 + 2.0 * L) ** 2))
            overhead = (
                (2.0 + 6.0 * L) * eps_p
                + (1.0 + 2.0 * L) * math.sqrt(2.0 * eps_p * (1.0 + eps_p))
                + 2.0 * theta * (1.0 + eps_p) ** 2
            )
            ratio = overhead / eps
            assert ratio < 0.31, f"Lemma 4 ratio {ratio} >= 0.31 at L={L}, eps={eps}"
            if ratio > l4_max_ratio:
                l4_max_ratio = ratio

    # Lemma 6 Euclidean-to-Min-Sum bound: overhead / eps < 0.25
    l6_max_ratio = 0.0
    for k in range(1, 11):
        for eps in (0.99, 0.5, 0.1, 0.01, 1e-4):
            eta1 = (eps * eps) / (64.0 * k)
            overhead = 2.0 * eta1 + math.sqrt(2.0 * k * eta1 * (1.0 + eta1))
            ratio = overhead / eps
            assert ratio < 0.25, f"Lemma 6 ratio {ratio} >= 0.25 at k={k}, eps={eps}"
            if ratio > l6_max_ratio:
                l6_max_ratio = ratio

    # Theorem 5 recurrence exponent table for d = 2k (k = 1..5):
    # B(1) = 2, E(1) = 0; B(d) = (3d - 1) + 6*B(d-1) + 2*E(d-1), E(d) = (2d - 2) + 2*E(d-1).
    B = {1: 2}
    E = {1: 0}
    for d in range(2, 11):
        E[d] = (2 * d - 2) + 2 * E[d - 1]
        B[d] = (3 * d - 1) + 6 * B[d - 1] + 2 * E[d - 1]

    return {
        "thm1_samples": 7,
        "l4_max_ratio": round(l4_max_ratio, 6),
        "l6_max_ratio": round(l6_max_ratio, 6),
        "k1_B": B[2],
        "k1_E": E[2],
        "k2_B": B[4],
        "k2_E": E[4],
        "k5_B": B[10],
        "k5_E": E[10],
    }


def _grazing_fraction_ellipse(cx: float, rx: float, ry: float, eta: float, n_angles: int = 20000) -> float:
    """Measure fraction of S^1 directions from (0,0) with |v . n(z)| < eta on (x-cx)^2/rx^2 + y^2/ry^2 = 1."""
    hits = 0
    for idx in range(n_angles):
        th = (2.0 * math.pi * idx) / n_angles
        vx, vy = math.cos(th), math.sin(th)
        a = (vx * vx) / (rx * rx) + (vy * vy) / (ry * ry)
        b = -2.0 * cx * vx / (rx * rx)
        c = (cx * cx) / (rx * rx) - 1.0
        disc = b * b - 4.0 * a * c
        if disc < 0.0:
            continue
        sq = math.sqrt(disc)
        grazed = False
        for r in ((-b - sq) / (2.0 * a), (-b + sq) / (2.0 * a)):
            if r <= 0.0:
                continue
            x, y = r * vx, r * vy
            gx = 2.0 * (x - cx) / (rx * rx)
            gy = 2.0 * y / (ry * ry)
            gnorm = math.hypot(gx, gy)
            if gnorm == 0.0 or abs(vx * gx + vy * gy) < eta * gnorm:
                grazed = True
                break
        if grazed:
            hits += 1
    return hits / n_angles


def _grazing_fraction_cusp(eta: float, n_angles: int = 20000) -> float:
    """Measure grazing fraction on cuspidal cubic y^2 - (x - 1)^3 = 0 from (0, 0)."""
    hits = 0
    for idx in range(n_angles):
        th = (2.0 * math.pi * idx) / n_angles
        vx, vy = math.cos(th), math.sin(th)
        if vx <= 1e-12:
            continue
        r_lo = 1.0 / vx
        r_hi = r_lo + 1.0
        while (r_hi * vx - 1.0) ** 3 - (r_hi * vy) ** 2 < 0.0:
            r_hi *= 2.0
            if r_hi > 1e12:
                break
        if (r_hi * vx - 1.0) ** 3 - (r_hi * vy) ** 2 < 0.0:
            continue
        for _ in range(60):
            r_mid = 0.5 * (r_lo + r_hi)
            if (r_mid * vx - 1.0) ** 3 - (r_mid * vy) ** 2 < 0.0:
                r_lo = r_mid
            else:
                r_hi = r_mid
        r = 0.5 * (r_lo + r_hi)
        x, y = r * vx, r * vy
        gx = 3.0 * (x - 1.0) ** 2
        gy = -2.0 * y
        gnorm = math.hypot(gx, gy)
        if gnorm == 0.0 or abs(vx * gx + vy * gy) < eta * gnorm:
            hits += 1
    return hits / n_angles


def check_grazing_stress() -> dict:
    """Stress-test Lemma 2 on ultra-thin ellipses, near-tangent disks, and cuspidal cubics."""
    ratios = []
    for delta in (1e-2, 1e-4, 1e-6):
        for eta in (0.1, 0.05, 0.01):
            ratio = _grazing_fraction_ellipse(2.0, 1.0, delta, eta) / eta
            assert ratio < 5.0
            ratios.append(ratio)

    for eta in (0.1, 0.05, 0.01):
        ratio = _grazing_fraction_ellipse(2.001, 2.0, 2.0, eta) / eta
        assert ratio < 5.0
        ratios.append(ratio)

    for eta in (0.1, 0.05, 0.01):
        ratio = _grazing_fraction_cusp(eta) / eta
        assert ratio < 5.0
        ratios.append(ratio)

    return {"num_tests": len(ratios), "max_frac_over_eta": round(max(ratios), 4)}


def check_clamped_lift() -> dict:
    """Stress-test Lemma 4 algebraic clamped lift on curved bands and open-band shrinking."""
    def phi_minus(x: float) -> float:
        return 0.05 * x * x

    def phi_plus(x: float) -> float:
        return 0.25 + 0.05 * x * x + 0.02 * x

    L = 1.0
    theta = 0.1
    cases = [
        ("moderate_on_ceiling", -0.8, phi_plus(-0.8), 0.8, phi_plus(0.8), 0.05),
        ("moderate_diagonal", -0.8, phi_minus(-0.8), 0.8, phi_plus(0.8), 0.05),
        ("steep_slope_gt_2L", 0.0, phi_minus(0.0), 0.05, phi_plus(0.05), 0.005),
    ]
    n_steps = 4000
    for name, px, py, qx, qy, amp in cases:
        dx, dy = qx - px, qy - py
        m0 = dy / dx
        dist_pq = math.hypot(dx, dy)
        pts = []
        base_len = 0.0
        for i in range(n_steps + 1):
            t = i / n_steps
            x_t = px + t * dx
            w_t = amp * math.sin(2.0 * math.pi * t)
            y_bar = py + m0 * (x_t - px)
            y_clamped = min(phi_plus(x_t), max(phi_minus(x_t), y_bar))
            assert phi_minus(x_t) - 1e-12 <= y_clamped <= phi_plus(x_t) + 1e-12
            pts.append((x_t, w_t, y_clamped))
            if i > 0:
                base_len += math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1])
        eps_p = max(0.0, base_len / abs(dx) - 1.0)
        lift_len = sum(
            math.sqrt(
                (pts[i][0] - pts[i - 1][0]) ** 2
                + (pts[i][1] - pts[i - 1][1]) ** 2
                + (pts[i][2] - pts[i - 1][2]) ** 2
            )
            for i in range(1, len(pts))
        )
        bound = (
            1.0
            + (2.0 + 6.0 * L) * eps_p
            + (1.0 + 2.0 * L) * math.sqrt(2.0 * eps_p * (1.0 + eps_p))
            + 2.0 * theta * (1.0 + eps_p) ** 2
        )
        assert lift_len / dist_pq <= bound + 1e-6, f"Exceeded Lemma 4 bound on {name}"

    # Open-band lambda-shrunken clamp check
    px, qx = -0.8, 0.8
    py = phi_plus(px) - 0.02
    qy = phi_plus(qx) - 0.02
    lam = 0.05
    dx, dy = qx - px, qy - py
    m0 = dy / dx
    dist_pq = math.hypot(dx, dy)
    pts = []
    base_len = 0.0
    min_open_margin = float("inf")
    for i in range(n_steps + 1):
        t = i / n_steps
        x_t = px + t * dx
        w_t = 0.05 * math.sin(2.0 * math.pi * t)
        pm, pp = phi_minus(x_t), phi_plus(x_t)
        pm_lam = (1.0 - lam) * pm + lam * pp
        pp_lam = (1.0 - lam) * pp + lam * pm
        y_clamped = min(pp_lam, max(pm_lam, py + m0 * (x_t - px)))
        min_open_margin = min(min_open_margin, y_clamped - pm, pp - y_clamped)
        assert min_open_margin > 0.0
        pts.append((x_t, w_t, y_clamped))
        if i > 0:
            base_len += math.hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1])
    eps_p = max(0.0, base_len / abs(dx) - 1.0)
    lift_len = sum(
        math.sqrt(
            (pts[i][0] - pts[i - 1][0]) ** 2
            + (pts[i][1] - pts[i - 1][1]) ** 2
            + (pts[i][2] - pts[i - 1][2]) ** 2
        )
        for i in range(1, len(pts))
    )
    bound = (
        1.0
        + (2.0 + 6.0 * L) * eps_p
        + (1.0 + 2.0 * L) * math.sqrt(2.0 * eps_p * (1.0 + eps_p))
        + 2.0 * theta * (1.0 + eps_p) ** 2
    )
    assert lift_len / dist_pq <= bound + 1e-6

    return {"cases": 4, "min_open_margin": round(min_open_margin, 6)}


def check_k2_instances() -> dict:
    """Illustrative k=2 zero-clearance unit-disk instances (corridor and symmetric swap)."""
    # Instance A: Exact zero-clearance width-2 corridor W = [0, 10] x [0, 2]
    s_a = ((1.0, 1.0), (3.0, 1.0))
    t_a = ((5.0, 1.0), (7.0, 1.0))
    cost_a = 0.0
    prev = s_a
    min_wall_a = float("inf")
    min_pair_a = float("inf")
    for i in range(1, 101):
        lam = i / 100.0
        cur = (
            (s_a[0][0] + lam * (t_a[0][0] - s_a[0][0]), 1.0),
            (s_a[1][0] + lam * (t_a[1][0] - s_a[1][0]), 1.0),
        )
        for p in cur:
            min_wall_a = min(min_wall_a, min(p[0], 10.0 - p[0], p[1], 2.0 - p[1]))
        min_pair_a = min(min_pair_a, math.hypot(cur[0][0] - cur[1][0], cur[0][1] - cur[1][1]))
        cost_a += math.hypot(cur[0][0] - prev[0][0], cur[0][1] - prev[0][1]) + math.hypot(
            cur[1][0] - prev[1][0], cur[1][1] - prev[1][1]
        )
        prev = cur
    assert abs(min_wall_a - 1.0) < 1e-12
    assert min_pair_a >= 2.0 - 1e-12
    assert abs(cost_a - 8.0) < 1e-12

    # Instance B: Illustrative symmetric two-disk swap in chamber W = [0, 6] x [0, 4.5]
    # (No algorithm execution; checks discrete Dijkstra over symmetric waypoints.)
    opt_b = 4.0 * math.sqrt(3.0) + (2.0 * math.pi) / 3.0
    xs = [1.0 + 0.5 * i for i in range(9)]
    ys = [1.0 + 0.25 * j for j in range(11)]
    pts2d = [(x, y) for x in xs for y in ys]

    def valid_cfg(p1: tuple[float, float], p2: tuple[float, float]) -> bool:
        return (p1[0] - p2[0]) ** 2 + (p1[1] - p2[1]) ** 2 >= 4.0 - 1e-12

    def seg_valid(
        a: tuple[tuple[float, float], tuple[float, float]],
        b: tuple[tuple[float, float], tuple[float, float]],
    ) -> bool:
        dx0, dy0 = a[0][0] - a[1][0], a[0][1] - a[1][1]
        dvx = (b[0][0] - a[0][0]) - (b[1][0] - a[1][0])
        dvy = (b[0][1] - a[0][1]) - (b[1][1] - a[1][1])
        denom = dvx * dvx + dvy * dvy
        t_star = 0.0 if denom == 0.0 else max(0.0, min(1.0, -(dx0 * dvx + dy0 * dvy) / denom))
        rx, ry = dx0 + t_star * dvx, dy0 + t_star * dvy
        return rx * rx + ry * ry >= 4.0 - 1e-12

    s_b = ((1.0, 2.25), (5.0, 2.25))
    t_b = ((5.0, 2.25), (1.0, 2.25))
    nodes = [((x, y), (6.0 - x, 4.5 - y)) for (x, y) in pts2d if valid_cfg((x, y), (6.0 - x, 4.5 - y))]
    s_idx, t_idx = nodes.index(s_b), nodes.index(t_b)
    dist = [float("inf")] * len(nodes)
    dist[s_idx] = 0.0
    pq = [(0.0, s_idx)]
    while pq:
        d, u = heapq.heappop(pq)
        if d > dist[u] + 1e-12:
            continue
        if u == t_idx:
            break
        pu = nodes[u]
        for v, pv in enumerate(nodes):
            if v == u:
                continue
            w = math.hypot(pv[0][0] - pu[0][0], pv[0][1] - pu[0][1]) + math.hypot(
                pv[1][0] - pu[1][0], pv[1][1] - pu[1][1]
            )
            if d + w < dist[v] - 1e-12 and seg_valid(pu, pv):
                dist[v] = d + w
                heapq.heappush(pq, (dist[v], v))

    cost_b = dist[t_idx]
    assert opt_b - 1e-9 <= cost_b <= 1.05 * opt_b
    return {"corridor_cost": round(cost_a, 6), "swap_cost": round(cost_b, 6), "swap_opt": round(opt_b, 6)}


def main() -> int:
    ineq = check_exact_inequalities()
    grazing = check_grazing_stress()
    lift = check_clamped_lift()
    k2 = check_k2_instances()
    print(
        f"INEQ: PASS thm1_samples={ineq['thm1_samples']} "
        f"l4_max={ineq['l4_max_ratio']} l6_max={ineq['l6_max_ratio']} "
        f"k1=({ineq['k1_B']},{ineq['k1_E']}) k2=({ineq['k2_B']},{ineq['k2_E']}) "
        f"k5=({ineq['k5_B']},{ineq['k5_E']})"
    )
    print(f"GRAZING: PASS tests={grazing['num_tests']} max_frac_over_eta={grazing['max_frac_over_eta']}")
    print(f"CLAMPED_LIFT: PASS cases={lift['cases']} min_open_margin={lift['min_open_margin']}")
    print(
        f"K2_INSTANCES: PASS corridor_cost={k2['corridor_cost']} "
        f"swap_cost={k2['swap_cost']} swap_opt={k2['swap_opt']}"
    )
    print("ALL SUPPORTING CHECKS PASSED (does not prove T1/T2)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
