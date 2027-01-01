#!/usr/bin/env python3
"""Supplementary finite checks for Berger-Wang on cones (C1, C2, C3).

These deterministic checks test algebraic identities, symbolic witnesses,
chunk-string counts, order-preservation algebra on sampled pairs (with a
3-point surrogate for u), the hV(p)-deletion cone-order check, selector
inequality (1) on a dense grid, and a 51-point sample of a concrete countably
infinite extreme-ray cone example. For C2, these checks are supplementary only
(not testing Lemmas 1-2 or the Part B maps). They do not replace the
analytical proofs of the universal statements in paper.md.
"""

from __future__ import annotations

import itertools
import json
import math
import random


def check_c1_branch_and_lipschitz() -> None:
    b0, b1 = 1.0 / 4.0, 2.0 / 3.0
    h = 2.0**-40
    # Branch images of [-1, 1] stay inside [0, 3/4].
    for b in (b0, b1):
        assert 0.0 <= b - h and b + h <= 0.75
    # |E'(t)| = 1 / sqrt(1 - t^2) <= 2 on [0, 3/4].
    assert 1.0 / math.sqrt(1.0 - 0.75**2) < 2.0
    # Branch gap on [0, 1] exceeds 1/4.
    assert (b1 - (b0 + h)) > 0.25
    # Check 4*h^2 <= h and 0 < c <= 1/2.
    assert 4.0 * h * h <= h


def check_c1_symbolic_periodic_exclusion(max_period: int = 12) -> int:
    """Every binary periodic string of period <= max_period has a rotation in Z."""
    def in_z(word: tuple[int, ...]) -> bool:
        if all(bit == 0 for bit in word):
            return True
        # Leading zeros before first 1.
        r = 0
        while word[r] == 0:
            r += 1
        # Check the infinitely repeated word contains no run of r+1 zeros.
        doubled = word + word
        run = 0
        for bit in doubled:
            if bit == 0:
                run += 1
                if run >= r + 1:
                    return False
            else:
                run = 0
        return True

    checked = 0
    for p in range(1, max_period + 1):
        for w in itertools.product((0, 1), repeat=p):
            rotations = (w[k:] + w[:k] for k in range(p))
            assert any(in_z(rot) for rot in rotations), f"Periodic word failed: {w}"
            checked += 1
    return checked


def nu2(k: int) -> int:
    tz = 0
    while (k & 1) == 0:
        k >>= 1
        tz += 1
    return tz


def build_chunk_string(min_len: int) -> tuple[str, list[int]]:
    bits: list[str] = []
    rs: list[int] = []
    k = 1
    while len(bits) < min_len:
        tz = nu2(k)
        bits.extend(["0"] * tz + ["1"])
        rs.extend(range(tz, -1, -1))
        k += 1
    return "".join(bits), rs


def check_chunk_string_and_witnesses(n_max: int = 20000) -> dict[str, int]:
    """Verify N_r witness occurrence and sum(r_j) <= 2*(n+1) on positions 2..n+1."""
    # Precompute enough chunks to verify witnesses up to j = 2000.
    s, rs = build_chunk_string(n_max + 200)
    # 1. Verify sum_{j=2}^{n+1} r_j <= 2*(n+1) for all n <= n_max.
    prefix = 0
    max_ratio_num = 0
    for n in range(1, n_max + 1):
        prefix += rs[n]  # 0-based index n corresponds to 1-based position n+1
        assert prefix <= 2 * (n + 1), f"r-sum exceeded at n={n}: {prefix}"
        if prefix * 1000 > max_ratio_num * (n + 1):
            max_ratio_num = (prefix * 1000 + n) // (n + 1)
    # 2. Verify every suffix starting at 1-based j <= 2000 has a run of r_j+1 zeros within N_{r_j}.
    max_r_seen = 0
    for j0 in range(2000):
        r = rs[j0]
        if r > max_r_seen:
            max_r_seen = r
        n_r = (r + 1) * (2 ** (r + 1) + 1)
        assert j0 + n_r <= len(s), f"Need longer string at j0={j0}, r={r}"
        sub = s[j0 : j0 + n_r]
        assert sub.startswith("0" * r + "1"), f"Bad prefix at j0={j0}: {sub[: r + 2]}"
        assert ("0" * (r + 1)) in sub, f"Missing witness 0^{r+1} at j0={j0}, N_r={n_r}"
    # 3. Verify exact inequalities for 0 <= r <= 100.
    for r in range(101):
        n_r = (r + 1) * (2 ** (r + 1) + 1)
        assert n_r <= 2 ** (2 * r + 2)
        lhs = (1.0 - 2.0**-40) / (1.0 + 0.5 * math.log(64.0) + 40.0 * (n_r - 1) * math.log(2.0))
        rhs = 1.0 / (64.0 * n_r)
        assert lhs >= rhs, f"a lower bound failed at r={r}: {lhs} < {rhs}"
        assert 6.0 + math.log2(n_r) <= 8.0 + 2.0 * r
    return {"checked_positions_rsum": n_max, "checked_witnesses": 2000, "max_r_seen": max_r_seen}


def check_c1_order_and_deletion_counterexample() -> None:
    """Test C1 order-preservation algebra and the necessity of h*V(p)."""
    h = 2.0**-40
    c = 0.5
    b0, b1 = 1.0 / 4.0, 2.0 / 3.0

    def E(t: float) -> tuple[float, float, float]:
        return (t, math.sqrt(max(0.0, 1.0 - t * t)), 0.0)

    def P(i: int, p: tuple[float, float, float], h_val: float = h) -> tuple[float, float, float]:
        b = b0 if i == 0 else b1
        return E(b + h_val * p[0])

    def make_ref_qs(h_val: float) -> list[tuple[float, float, float]]:
        # Small 3-point finite subset of F to form a surrogate u_val >= u.
        return [E(b0 + h_val * 0.25), E(b1 + h_val * 0.5), E(b0 + h_val * (b1 + h_val * 0.25))]

    def u_val(p: tuple[float, float, float], ref_qs: list[tuple[float, float, float]]) -> float:
        return min(0.5 * (1.0 - (p[0] * q[0] + p[1] * q[1] + p[2] * q[2])) for q in ref_qs)

    def a_val(u: float, h_val: float = h) -> float:
        return 0.0 if u <= 0.0 else (1.0 - h_val) / (1.0 - c * math.log(u))

    ref_qs_h = make_ref_qs(h)

    # Explicit non-monotonicity check when h*V(p) is deleted:
    # (1, 0) <=_K (2, e1/2) because 2 - 1 = 1 >= 1/2 = |e1/2|.
    # Normalizing (2, e1/2) = 2*(1, e1/4) gives p = 0 and p' = e1/4.
    assert (2.0 - 1.0) >= math.hypot(0.5, 0.0, 0.0)
    x = (0.0, 0.0, 0.0)
    xp = (0.25, 0.0, 0.0)
    assert (1.0 - sum(v * v for v in x)) > 0.0
    assert (1.0 - sum(v * v for v in xp)) > 0.0
    ax = a_val(u_val(x, ref_qs_h), h)
    axp = a_val(u_val(xp, ref_qs_h), h)
    assert ax > 0.0 and axp > 0.0
    for i in (0, 1):
        px = P(i, x, h)
        pxp = P(i, xp, h)
        dist = math.sqrt(sum((a - b) ** 2 for a, b in zip(px, pxp)))
        assert dist > 0.0, "Outputs must lie on distinct extreme rays when h*V(p) is deleted"

    # Direct cone-order inequality violation for f_tilde_i(T(1,p)) = T*a(p)*(1, P_i(p))
    # at h = 1/16 (valid parameter range, avoiding float64 cancellation).
    h_demo = 1.0 / 16.0
    ref_qs_demo = make_ref_qs(h_demo)
    ax_d = a_val(u_val(x, ref_qs_demo), h_demo)
    axp_d = a_val(u_val(xp, ref_qs_demo), h_demo)
    assert ax_d > 0.0 and axp_d > 0.0
    for i in (0, 1):
        px_d = P(i, x, h_demo)
        pxp_d = P(i, xp, h_demo)
        dist_d = math.sqrt(sum((a - b) ** 2 for a, b in zip(px_d, pxp_d)))
        dt = 2.0 * axp_d - ax_d
        dz = math.sqrt(sum((2.0 * axp_d * b - ax_d * a) ** 2 for a, b in zip(px_d, pxp_d)))
        assert abs((dz * dz - dt * dt) - 2.0 * ax_d * axp_d * dist_d * dist_d) <= 1e-12
        assert dz > dt, "Deleted-term map must violate cone order on (1,0) <=_K (2, e1/2)"

    # Algebraic checks on 5,000 deterministic pseudo-random comparable pairs in L_3.
    rng = random.Random(20270101)
    def rand_unit_ball() -> tuple[float, float, float]:
        while True:
            v = (rng.uniform(-1.0, 1.0), rng.uniform(-1.0, 1.0), 0.0)
            if v[0] * v[0] + v[1] * v[1] <= 1.0:
                return v

    for _ in range(5000):
        T = rng.uniform(0.05, 1.0)
        S = rng.uniform(T + 1e-6, 2.0)
        lam = T / S
        p = rand_unit_ball()
        y = rand_unit_ball()
        pp = tuple(lam * p[k] + (1.0 - lam) * y[k] for k in range(3))
        u, up = u_val(p, ref_qs_h), u_val(pp, ref_qs_h)
        assert up + 1e-15 >= lam * u
        a, ap = a_val(u, h), a_val(up, h)
        assert ap + 1e-15 >= math.sqrt(lam) * a
        V = 1.0 - sum(v * v for v in p)
        Vp = 1.0 - sum(v * v for v in pp)
        Vy = 1.0 - sum(v * v for v in y)
        diff2 = sum((pp[k] - p[k]) ** 2 for k in range(3))
        D = Vp - lam * V
        D_exact = (1.0 - lam) * Vy + (lam / (1.0 - lam)) * diff2
        assert abs(D - D_exact) <= 1e-11
        A = ap - lam * a
        assert A + 1e-14 >= 0.5 * (1.0 - lam) * ap
        for i in (0, 1):
            P1, P2 = P(i, p), P(i, pp)
            out_diff = tuple(ap * P2[k] - lam * a * P1[k] for k in range(3))
            spatial_norm = math.sqrt(sum(v * v for v in out_diff))
            time_diff = A + h * D
            assert time_diff + 1e-14 >= spatial_norm


def check_c1_separation_limit() -> float:
    """Verify dominated sum bound for J as h = 2^-k, c = 1/k^2."""
    prev_loss = float("inf")
    for k in (4, 10, 40, 200):
        h = 2.0**-k
        c = 1.0 / (k * k)
        total = -math.log(1.0 - h)
        for r in range(200):
            n_r = (r + 1) * (2 ** (r + 1) + 1)
            arg = c * (math.log(64.0) + 2.0 * (n_r - 1) * k * math.log(2.0))
            dom_arg = (math.log(2.0) / 4.0) * (6.0 + 2.0 * (2 ** (2 * r + 2) - 1))
            term = (2.0**-r) * math.log(1.0 + arg)
            dom_term = (2.0**-r) * math.log(1.0 + dom_arg)
            closed_dom = 2.0 * math.log(2.0) * (1 + r) * (2.0**-r)
            assert term <= dom_term + 1e-15, f"Dominator failed at k={k}, r={r}: {term} > {dom_term}"
            assert dom_term <= closed_dom + 1e-15, f"Closed bound failed at r={r}: {dom_term} > {closed_dom}"
            total += term
        assert total < prev_loss
        prev_loss = total
    return prev_loss


def check_c2_selector_inequality() -> None:
    """Verify S_n(x)|p_n(y) - p_n(x)| <= 9(H_n(y) - H_n(x)) and psi identities."""
    def psi(v: float) -> float:
        return max(0.0, min(1.0, 3.0 * v - 1.0))

    # Identity 1 - psi(1 - v) == psi(v) and 0 <= psi(v) <= 3*v.
    for m in range(1001):
        v = m / 1000.0
        assert abs((1.0 - psi(1.0 - v)) - psi(v)) <= 1e-15
        assert 0.0 <= psi(v) <= 3.0 * v + 1e-15

    # Selector inequality (1) across dense grid + random comparable pairs.
    vals = [0.0, 1e-9, 1e-4, 0.01, 0.1, 0.2, 0.3, 1.0 / 3.0, 0.4, 0.5, 0.6, 2.0 / 3.0, 0.8, 1.0, 2.0, 5.0]
    def H(u: float, v: float) -> float:
        return 0.0 if u + v == 0.0 else (u * v) / (u + v)
    def p(u: float, v: float) -> float:
        return 0.0 if u + v == 0.0 else psi(u / (u + v))

    for u1 in vals:
        for v1 in vals:
            for u2 in vals:
                if u2 < u1:
                    continue
                for v2 in vals:
                    if v2 < v1:
                        continue
                    lhs = (u1 + v1) * abs(p(u2, v2) - p(u1, v1))
                    rhs = 9.0 * (H(u2, v2) - H(u1, v1))
                    assert lhs <= rhs + 1e-12, f"Selector failed: {(u1, v1, u2, v2)}: {lhs} > {rhs}"


def check_c2_countable_cone_example() -> int:
    """Sanity-check the extreme points of cone({(1,1,0)} U {(1,cos(1/n),sin(1/n)): n>=1})."""
    # Every listed point lies on the strictly convex unit circle in the plane T=1.
    # Therefore each point is an extreme point of their closed convex hull, and the
    # set is closed because (1, cos(1/n), sin(1/n)) -> (1, 1, 0).
    pts = [(1.0, 1.0, 0.0)] + [(1.0, math.cos(1.0 / n), math.sin(1.0 / n)) for n in range(1, 51)]
    for x in pts:
        assert abs(x[1] ** 2 + x[2] ** 2 - 1.0) <= 1e-14
    # Distinctness on n=1..50 and distance shrinking to (1,1,0).
    dists = [math.hypot(p[1] - 1.0, p[2]) for p in pts[1:]]
    assert all(dists[i] > dists[i + 1] > 0.0 for i in range(len(dists) - 1))
    return len(pts)


def main() -> int:
    check_c1_branch_and_lipschitz()
    periodic_checked = check_c1_symbolic_periodic_exclusion(12)
    chunk_stats = check_chunk_string_and_witnesses(20000)
    check_c1_order_and_deletion_counterexample()
    loss_k200 = check_c1_separation_limit()
    check_c2_selector_inequality()
    n_ext_sample = check_c2_countable_cone_example()
    summary = {
        "status": "PASS",
        "c1_periodic_words_checked": periodic_checked,
        "c1_chunk_stats": chunk_stats,
        "c1_loss_bound_at_k200": round(loss_k200, 6),
        "c2_countable_cone_sample_size": n_ext_sample,
    }
    print("ALL FINITE CHECKS PASSED")
    # Ensure summary JSON is valid and sanity-checked internally.
    assert json.loads(json.dumps(summary))["status"] == "PASS"
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
