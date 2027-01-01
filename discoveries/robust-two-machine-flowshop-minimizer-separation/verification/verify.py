#!/usr/bin/env python3
"""Independent pure-Python stdlib verifier for robust two-machine flow-shop results."""
from __future__ import annotations

import itertools
import json
import random
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
WITNESS_DIR = HERE / "witnesses"

SEPARATIONS = (
    "instance.txt",
    "simple.txt",
    "one-sided.txt",
    "positive.txt",
    "continuous.txt",
    "distinct.txt",
    "grid.txt",
    "grid-distinct.txt",
    "ratio.txt",
    "ratio-distinct.txt",
)
OVERLAPS = ("toy4.txt", "binary.txt", "shifted.txt", "ties.txt")
FAMILY_MS = (*range(3, 31), 10000)


def read_instance(path: Path) -> list[tuple[int, int, int, int]]:
    vals = [int(tok) for tok in path.read_text(encoding="utf-8").split()]
    n, g1, g2 = vals[:3]
    assert g1 == 1 and g2 == 1
    body = vals[3:]
    assert len(body) == 4 * n
    return [tuple(body[4 * i : 4 * i + 4]) for i in range(n)]  # type: ignore[misc]


def makespan(jobs, order, a_fn, b_fn):
    t1 = 0
    t2 = 0
    for idx in order:
        t1 += a_fn(jobs[idx])
        t2 = max(t1, t2) + b_fn(jobs[idx])
    return t2


def all_johnson_orders(jobs, u: int, v: int) -> list[tuple[int, ...]]:
    """Return every Johnson permutation (all tie orderings within each set)."""
    adj = [(j[0] + max(0, j[2] - u), j[1] + max(0, j[3] - v), i) for i, j in enumerate(jobs)]
    s1 = [x for x in adj if x[0] < x[1]]
    s2 = [x for x in adj if x[0] >= x[1]]
    g1_keys = sorted({x[0] for x in s1})
    g2_keys = sorted({-x[1] for x in s2})
    parts = [list(itertools.permutations([x[2] for x in s1 if x[0] == k])) for k in g1_keys]
    parts += [list(itertools.permutations([x[2] for x in s2 if -x[1] == k])) for k in g2_keys]
    return [tuple(i for grp in combo for i in grp) for combo in itertools.product(*parts)]


def robust_scores(jobs, g1: int = 1, g2: int = 1) -> dict[tuple[int, ...], int]:
    n = len(jobs)
    perms = list(itertools.permutations(range(n)))
    scores: dict[tuple[int, ...], int] = {}
    for p in perms:
        if g1 == 1 and g2 == 1:
            best = 0
            for d1 in range(-1, n):
                for d2 in range(-1, n):
                    t1 = 0
                    t2 = 0
                    for idx in p:
                        a = jobs[idx][0] + (jobs[idx][2] if idx == d1 else 0)
                        b = jobs[idx][1] + (jobs[idx][3] if idx == d2 else 0)
                        t1 += a
                        t2 = max(t1, t2) + b
                    if t2 > best:
                        best = t2
            scores[p] = best
        else:
            best = 0
            for k in range(n):
                pref = p[: k + 1]
                suff = p[k:]
                d1 = sum(sorted((jobs[i][2] for i in pref), reverse=True)[:g1])
                d2 = sum(sorted((jobs[i][3] for i in suff), reverse=True)[:g2])
                val = sum(jobs[i][0] for i in pref) + d1 + sum(jobs[i][1] for i in suff) + d2
                if val > best:
                    best = val
            scores[p] = best
    return scores


def analyze(jobs):
    n = len(jobs)
    perms = list(itertools.permutations(range(n)))
    rob_scores = robust_scores(jobs)
    r_star = min(rob_scores.values())
    w_set = {p for p, v in rob_scores.items() if v == r_star}
    us = sorted({0} | {j[2] for j in jobs})
    vs = sorted({0} | {j[3] for j in jobs})
    gaps = []
    for u in us:
        for v in vs:
            af = lambda j, uu=u: j[0] + max(0, j[2] - uu)
            bf = lambda j, vv=v: j[1] + max(0, j[3] - vv)
            nom = {p: makespan(jobs, p, af, bf) for p in perms}
            m_val = min(nom.values())
            for j_ord in all_johnson_orders(jobs, u, v):
                assert nom[j_ord] == m_val, f"Johnson mismatch at ({u},{v})"
            h_val = min(nom[p] for p in w_set)
            gaps.append(h_val - m_val)
    return {
        "r_star": r_star,
        "w_count": len(w_set),
        "w_first": [i + 1 for i in sorted(w_set)[0]],
        "gaps": gaps,
        "is_separation": all(g > 0 for g in gaps),
    }


def analyze_fraction(jobs: list[tuple[Fraction, Fraction, Fraction, Fraction]]):
    n = len(jobs)
    perms = list(itertools.permutations(range(n)))
    rob = {}
    for p in perms:
        best = Fraction(0)
        for k in range(n):
            pref = p[: k + 1]
            suff = p[k:]
            val = (
                sum((jobs[i][0] for i in pref), Fraction(0))
                + max((jobs[i][2] for i in pref), default=Fraction(0))
                + sum((jobs[i][1] for i in suff), Fraction(0))
                + max((jobs[i][3] for i in suff), default=Fraction(0))
            )
            if val > best:
                best = val
        rob[p] = best
    r_star = min(rob.values())
    w_set = {p for p, v in rob.items() if v == r_star}
    us = sorted({Fraction(0)} | {j[2] for j in jobs})
    vs = sorted({Fraction(0)} | {j[3] for j in jobs})
    gaps = []
    for u in us:
        for v in vs:
            nom = {
                p: max(
                    sum((jobs[i][0] + max(Fraction(0), jobs[i][2] - u) for i in p[: k + 1]), Fraction(0))
                    + sum((jobs[i][1] + max(Fraction(0), jobs[i][3] - v) for i in p[k:]), Fraction(0))
                    for k in range(n)
                )
                for p in perms
            }
            m_val = min(nom.values())
            h_val = min(nom[p] for p in w_set)
            gaps.append(h_val - m_val)
    return r_star, w_set, gaps


def continuous_real_min_gap(path: Path) -> tuple[Fraction, int]:
    """Exact piecewise-affine certificate over all (u, v) in R>=0^2 when y_j == 0 for all j."""
    jobs = read_instance(path)
    assert all(j[3] == 0 for j in jobs), "One-axis exact check requires y_j == 0 for all jobs."
    n = len(jobs)
    perms = list(itertools.permutations(range(n)))
    rob = robust_scores(jobs)
    r_star = min(rob.values())
    w_set = {p for p, v in rob.items() if v == r_star}

    def eval_line(line: tuple[Fraction, Fraction], u: Fraction) -> Fraction:
        return line[0] * u + line[1]

    def f_at(p: tuple[int, ...], u: Fraction) -> Fraction:
        t1 = Fraction(0)
        t2 = Fraction(0)
        for idx in p:
            t1 += jobs[idx][0] + max(Fraction(0), jobs[idx][2] - u)
            t2 = max(t1, t2) + jobs[idx][1]
        return t2

    # On each elementary interval [lo, hi] between consecutive delay breakpoints,
    # every path (p, k) is genuinely a single exact affine function of u.
    knots = sorted({Fraction(0)} | {Fraction(j[2]) for j in jobs})
    min_gap: Fraction | None = None
    subintervals = 0

    for lo, hi in zip(knots, knots[1:]):
        path_lines: dict[tuple[int, ...], list[tuple[Fraction, Fraction]]] = {}
        all_lines: set[tuple[Fraction, Fraction]] = set()
        for p in perms:
            lines_p: list[tuple[Fraction, Fraction]] = []
            for k in range(n):
                pref = p[: k + 1]
                suff = p[k:]
                base = sum(jobs[i][0] for i in pref) + sum(jobs[i][1] for i in suff)
                slope = Fraction(0)
                intercept = Fraction(base)
                for i in pref:
                    x = Fraction(jobs[i][2])
                    if x >= hi:
                        slope -= 1
                        intercept += x
                    else:
                        assert x <= lo
                line = (slope, intercept)
                lines_p.append(line)
                all_lines.add(line)
            path_lines[p] = lines_p

        # Collect all exact pairwise intersections of distinct path lines in [lo, hi].
        events = {lo, hi}
        line_list = sorted(all_lines)
        for (m1, c1), (m2, c2) in itertools.combinations(line_list, 2):
            if m1 != m2:
                x = (c2 - c1) / (m1 - m2)
                if lo <= x <= hi:
                    events.add(x)

        pts = sorted(events)
        for a, b in zip(pts, pts[1:]):
            mid = (a + b) / 2
            # Certify that on [a, b], each permutation's makespan equals a single affine
            # path line that dominates all its other path lines at both endpoints.
            perm_lines: dict[tuple[int, ...], tuple[Fraction, Fraction]] = {}
            for p in perms:
                best_line = max(path_lines[p], key=lambda ln: eval_line(ln, mid))
                for ln in path_lines[p]:
                    assert eval_line(best_line, a) >= eval_line(ln, a)
                    assert eval_line(best_line, b) >= eval_line(ln, b)
                assert eval_line(best_line, a) == f_at(p, a)
                assert eval_line(best_line, b) == f_at(p, b)
                perm_lines[p] = best_line

            # Certify that H(u) and M(u) each equal a single permutation's affine line on [a, b].
            w_best = min(w_set, key=lambda p: eval_line(perm_lines[p], mid))
            for p in w_set:
                assert eval_line(perm_lines[w_best], a) <= eval_line(perm_lines[p], a)
                assert eval_line(perm_lines[w_best], b) <= eval_line(perm_lines[p], b)

            all_best = min(perms, key=lambda p: eval_line(perm_lines[p], mid))
            for p in perms:
                assert eval_line(perm_lines[all_best], a) <= eval_line(perm_lines[p], a)
                assert eval_line(perm_lines[all_best], b) <= eval_line(perm_lines[p], b)

            # Because H(u) - M(u) is affine on [a, b], its minimum is at an endpoint.
            ga = eval_line(perm_lines[w_best], a) - eval_line(perm_lines[all_best], a)
            gb = eval_line(perm_lines[w_best], b) - eval_line(perm_lines[all_best], b)
            seg_min = min(ga, gb)
            min_gap = seg_min if min_gap is None else min(min_gap, seg_min)
            subintervals += 1

    # For u >= max(x_j), every (x_j - u)_+ = 0, so F_{(u,v)}(p) is constant.
    u_max = knots[-1]
    tail_gap = min(f_at(p, u_max) for p in w_set) - min(f_at(p, u_max) for p in perms)
    min_gap = tail_gap if min_gap is None else min(min_gap, tail_gap)
    assert min_gap == Fraction(1, 2)
    return min_gap, subintervals


def verify_weight17_real_overlaps() -> tuple[int, int]:
    """Verify all 12 weight-17 Q'-separations (n=3, positive integer base) overlap at (1,0) or (0,1)."""
    perms = list(itertools.permutations(range(3)))
    types: list[tuple[int, int, int, int]] = []
    for c in range(2, 14):
        for a in range(1, c):
            for b in range(1, c - a + 1):
                for x in range(0, c - a - b + 1):
                    types.append((a, b, x, c - a - b - x))

    hits = 0
    overlapped = 0
    cur: list[tuple[int, int, int, int]] = []

    def rec(i: int, first: int, left: int) -> None:
        nonlocal hits, overlapped
        if i == 3:
            if left != 0:
                return
            rob = robust_scores(cur)
            r_star = min(rob.values())
            w_set = {p for p, v in rob.items() if v == r_star}
            us = sorted({0} | {j[2] for j in cur})
            vs = sorted({0} | {j[3] for j in cur})
            for u in us:
                for v in vs:
                    nom = {
                        p: makespan(
                            cur,
                            p,
                            lambda j, uu=u: j[0] + max(0, j[2] - uu),
                            lambda j, vv=v: j[1] + max(0, j[3] - vv),
                        )
                        for p in perms
                    }
                    mv = min(nom.values())
                    if any(nom[p] == mv for p in w_set):
                        return
            hits += 1
            for u, v in ((1, 0), (0, 1)):
                nom = {
                    p: makespan(
                        cur,
                        p,
                        lambda j, uu=u: j[0] + max(0, j[2] - uu),
                        lambda j, vv=v: j[1] + max(0, j[3] - vv),
                    )
                    for p in perms
                }
                mv = min(nom.values())
                if any(nom[p] == mv for p in w_set):
                    overlapped += 1
                    break
            return
        for k in range(first, len(types)):
            j = types[k]
            c = j[0] + j[1] + j[2] + j[3]
            if c * (3 - i) > left:
                break
            cur.append(j)
            rec(i + 1, k, left - c)
            cur.pop()

    rec(0, 0, 17)
    assert hits == 12 and overlapped == 12
    return hits, overlapped


def family_exact_check(jobs):
    n = len(jobs)
    perms = list(itertools.permutations(range(n)))
    rob = robust_scores(jobs)
    r_star = min(rob.values())
    us = sorted({0} | {j[2] for j in jobs})
    vs = sorted({0} | {j[3] for j in jobs})
    best_grid = None
    adv_grid = None
    best_dtj = None
    max_j_ties = 0
    for u in us:
        for v in vs:
            nom = {
                p: makespan(
                    jobs,
                    p,
                    lambda j, uu=u: j[0] + max(0, j[2] - uu),
                    lambda j, vv=v: j[1] + max(0, j[3] - vv),
                )
                for p in perms
            }
            mv = min(nom.values())
            winners = [p for p, val in nom.items() if val == mv]
            b = min(rob[p] for p in winners)
            a = max(rob[p] for p in winners)
            best_grid = b if best_grid is None else min(best_grid, b)
            adv_grid = a if adv_grid is None else min(adv_grid, a)

            j_ords = all_johnson_orders(jobs, u, v)
            max_j_ties = max(max_j_ties, len(j_ords))
            for jo in j_ords:
                assert nom[jo] == mv
                best_dtj = rob[jo] if best_dtj is None else min(best_dtj, rob[jo])
    return r_star, best_grid, adv_grid, best_dtj, max_j_ties


def check_families():
    for m in FAMILY_MS:
        grid_jobs = [(1, m, m, 0), (m, m + 1, m, 0), (2, m + 1, 0, 0)]
        r, b, a, dtj, ties = family_exact_check(grid_jobs)
        assert (r, b, a, dtj, ties) == (3 * m + 4, 4 * m + 3, 4 * m + 3, 4 * m + 3, 1)

        grid_dist = [(41, 41 * m, 41 * m + 1, 1), (41 * m, 41 * m + 41, 41 * m + 2, 2), (82, 41 * m + 41, 3, 3)]
        r, b, a, dtj, ties = family_exact_check(grid_dist)
        assert (r, b, a, dtj, ties) == (123 * m + 170, 164 * m + 127, 164 * m + 127, 164 * m + 127, 1)

        ratio_jobs = [(2, m + 2, 0, 0), (1, m + 1, m, 0), (1, m, 2 * m + 1, 0), (m, m + 1, 2 * m, 0)]
        r, b, a, _, _ = family_exact_check(ratio_jobs)
        assert (r, b, a) == (4 * m + 6, 5 * m + 4, 5 * m + 5)

        tie_jobs = [(1, 1, 0, m), (1, 1, 0, m), (1, 1, m, 0), (1, 1, m, 0)]
        r, b, a, _, _ = family_exact_check(tie_jobs)
        assert (r, b, a) == (5 + m, 5 + m, 5 + 2 * m)

    return {
        "family_m_count": len(FAMILY_MS),
        "family_m_max": FAMILY_MS[-1],
        "grid_ratio_10000": "40003/30004",
        "grid_distinct_ratio_10000": "1640127/1230170",
        "dtj_grid_max_johnson_ties": 1,
        "real_ratio_10000": "50004/40006",
        "adverse_ratio_10000": "20005/10005",
    }


def check_v5_remark19() -> dict[str, object]:
    """Check arXiv:2602.22110v5 Remark 19 (n=7, Gamma=(4,2)) for overlap, favorable DTJ, and index-tie DTJ."""
    p1 = (9, 21, 19, 3, 12, 10, 0)
    p2 = (0, 24, 4, 0, 22, 28, 0)
    d1 = (14, 39, 29, 14, 11, 13, 21)
    d2 = (36, 7, 0, 33, 40, 39, 39)
    jobs = list(zip(p1, p2, d1, d2))
    rob = robust_scores(jobs, g1=4, g2=2)
    r_star = min(rob.values())
    w_set = {p for p, v in rob.items() if v == r_star}
    us = sorted({0} | set(d1))
    vs = sorted({0} | set(d2))
    perms = list(itertools.permutations(range(7)))
    best_dtj = None
    index_dtj = None
    overlapping_pairs = 0
    for u in us:
        for v in vs:
            af = lambda j, uu=u: j[0] + max(0, j[2] - uu)
            bf = lambda j, vv=v: j[1] + max(0, j[3] - vv)
            nom = {p: makespan(jobs, p, af, bf) for p in perms}
            mv = min(nom.values())
            if any(nom[p] == mv for p in w_set):
                overlapping_pairs += 1
            adj = [(af(jobs[i]), bf(jobs[i]), i) for i in range(7)]
            s1 = sorted([x for x in adj if x[0] < x[1]], key=lambda x: (x[0], x[2]))
            s2 = sorted([x for x in adj if x[0] >= x[1]], key=lambda x: (-x[1], x[2]))
            idx_ord = tuple(x[2] for x in s1 + s2)
            assert nom[idx_ord] == mv
            index_dtj = rob[idx_ord] if index_dtj is None else min(index_dtj, rob[idx_ord])
            for jo in all_johnson_orders(jobs, u, v):
                assert nom[jo] == mv
                best_dtj = rob[jo] if best_dtj is None else min(best_dtj, rob[jo])
    assert r_star == 181 and best_dtj == 218 and index_dtj == 241 and overlapping_pairs == 2
    return {
        "v5_remark19_opt": r_star,
        "v5_remark19_favorable_dtj": best_dtj,
        "v5_remark19_index_dtj": index_dtj,
        "v5_remark19_overlapping_pairs": overlapping_pairs,
        "v5_remark19_total_pairs": len(us) * len(vs),
    }


def robust_makespan_one(jobs: list[tuple[int, int, int, int]], order: tuple[int, ...] | list[int]) -> int:
    """Exact O(n) robust makespan for Gamma=(1,1) and nonnegative times/delays."""
    n = len(order)
    suff_b = [0] * n
    suff_y = [0] * n
    sb = 0
    sy = 0
    for k in range(n - 1, -1, -1):
        j = jobs[order[k]]
        sb += j[1]
        if j[3] > sy:
            sy = j[3]
        suff_b[k] = sb
        suff_y[k] = sy
    pa = 0
    px = 0
    best = 0
    for k in range(n):
        j = jobs[order[k]]
        pa += j[0]
        if j[2] > px:
            px = j[2]
        val = pa + px + suff_b[k] + suff_y[k]
        if val > best:
            best = val
    return best


def build_dtj_tight(k: int, m: int) -> list[tuple[int, int, int, int]]:
    """Explicit (k+2)-job tie-free family F_{k,m} proving DTJ/OPT -> (3k+1)/(2k+1) -> 3/2."""
    a_ms = [m + r for r in range(1, k + 1)]
    b_ms = [k + 1 - r for r in range(1, k + 1)]
    b_r = k + 1
    step = k + 2
    y_ms = [k * m + step * (k - r) for r in range(1, k + 1)]
    a_l = m + k + 1
    b_l = m + k + 2
    y_l = (2 * k - 1) * m
    a_r = k * m
    return [(a_l, b_l, 0, y_l)] + [(a_ms[i], b_ms[i], 0, y_ms[i]) for i in range(k)] + [(a_r, b_r, 0, 0)]


def build_dtj_tight_distinct(k: int, m: int) -> list[tuple[int, int, int, int]]:
    """Scaled variant with strictly positive, pairwise-distinct delays on both machines."""
    base = build_dtj_tight(k, m)
    scale = 2 * k + 10
    return [(scale * a, scale * b, i + 1, scale * y + (i + 1)) for i, (a, b, _, y) in enumerate(base)]


def strictly_tie_free_dtj(jobs: list[tuple[int, int, int, int]]) -> tuple[int, int]:
    """Assert zero Johnson/boundary ties at every (u,v) in Q' and return (min_dtj, pairs_checked)."""
    us = sorted({0} | {j[2] for j in jobs})
    vs = sorted({0} | {j[3] for j in jobs})
    min_dtj: int | None = None
    pairs = 0
    for u in us:
        for v in vs:
            adj = [(j[0] + max(0, j[2] - u), j[1] + max(0, j[3] - v), i) for i, j in enumerate(jobs)]
            assert all(a != b for a, b, _ in adj), f"Boundary tie at ({u},{v}): {adj}"
            s1 = sorted([x for x in adj if x[0] < x[1]], key=lambda x: x[0])
            s2 = sorted([x for x in adj if x[0] > x[1]], key=lambda x: -x[1])
            assert len({x[0] for x in s1}) == len(s1), f"J1 tie at ({u},{v}): {s1}"
            assert len({x[1] for x in s2}) == len(s2), f"J2 tie at ({u},{v}): {s2}"
            order = tuple(x[2] for x in s1 + s2)
            assert all_johnson_orders(jobs, u, v) == [order]
            val = robust_makespan_one(jobs, order)
            min_dtj = val if min_dtj is None else min(min_dtj, val)
            pairs += 1
    assert min_dtj is not None
    return min_dtj, pairs


def check_dtj_tight_and_upper_bound() -> dict[str, object]:
    """Verify tight DTJ 3/2 family F_{k,m}, distinct variant, review lead, and 3/2 upper bound."""
    # 1. Witness file: F_{4,10000} (n=6, exact brute-force OPT over all 6!=720 permutations).
    w_k4 = read_instance(WITNESS_DIR / "dtj-tight-k4.txt")
    assert w_k4 == build_dtj_tight(4, 10000)
    assert all(j[0] >= 1 and j[1] >= 1 and j[2] >= 0 and j[3] >= 0 for j in w_k4)
    rob_k4 = robust_scores(w_k4)
    opt_k4 = min(rob_k4.values())
    dtj_k4, pairs_k4 = strictly_tie_free_dtj(w_k4)
    assert opt_k4 == 90026 and dtj_k4 == 130016 and pairs_k4 == 6
    assert Fraction(dtj_k4, opt_k4) > Fraction(2130, 1480)

    # 2. Witness file: F_dist_{4,1000} (strictly positive pairwise-distinct delays on both machines).
    w_dk4 = read_instance(WITNESS_DIR / "dtj-tight-distinct-k4.txt")
    assert w_dk4 == build_dtj_tight_distinct(4, 1000)
    assert all(j[0] >= 1 and j[1] >= 1 and j[2] >= 1 and j[3] >= 1 for j in w_dk4)
    assert len({j[2] for j in w_dk4}) == len(w_dk4) and len({j[3] for j in w_dk4}) == len(w_dk4)
    rob_dk4 = robust_scores(w_dk4)
    opt_dk4 = min(rob_dk4.values())
    dtj_dk4, _ = strictly_tie_free_dtj(w_dk4)
    assert opt_dk4 == 162470 and dtj_dk4 == 234299
    assert Fraction(dtj_dk4, opt_dk4) > Fraction(2130, 1480)

    # 3. Prior 6-job review lead (verified under BEST Johnson tie-breaking across all tie orders).
    lead = read_instance(WITNESS_DIR / "review-lead-6job.txt")
    rob_lead = robust_scores(lead)
    opt_lead = min(rob_lead.values())
    lead_us = sorted({0} | {j[2] for j in lead})
    lead_vs = sorted({0} | {j[3] for j in lead})
    best_lead_dtj = None
    for u in lead_us:
        for v in lead_vs:
            for jo in all_johnson_orders(lead, u, v):
                val = rob_lead[jo]
                best_lead_dtj = val if best_lead_dtj is None else min(best_lead_dtj, val)
    assert opt_lead == 1480 and best_lead_dtj == 2130

    # 4. Exact formula & strict tie-freeness for all k in 2..30 at minimal threshold m=(k+1)^2.
    for k in range(2, 31):
        m = (k + 1) ** 2
        jobs = build_dtj_tight(k, m)
        assert all(j[0] >= 1 and j[1] >= 1 and j[2] >= 0 and j[3] >= 0 for j in jobs)
        bm = k * (k + 1) // 2
        opt_ub = robust_makespan_one(jobs, range(len(jobs)))
        assert opt_ub == (2 * k + 1) * m + bm + 3 * k + 4
        if k <= 4:
            assert min(robust_scores(jobs).values()) == opt_ub
        dtj_val, _ = strictly_tie_free_dtj(jobs)
        assert dtj_val == (3 * k + 1) * m + bm + k + 2

    # 5. High-k checks verifying convergence to 3/2 (> 1.494 and > 1.497).
    j50 = build_dtj_tight(50, 10000)
    opt50_ub = robust_makespan_one(j50, range(len(j50)))
    dtj50, _ = strictly_tie_free_dtj(j50)
    assert opt50_ub == 1011429 and dtj50 == 1511327
    assert Fraction(dtj50, opt50_ub) > Fraction(1494, 1000)

    j100 = build_dtj_tight(100, 20000)
    opt100_ub = robust_makespan_one(j100, range(len(j100)))
    dtj100, _ = strictly_tie_free_dtj(j100)
    assert opt100_ub == 4025354 and dtj100 == 6025152
    assert Fraction(dtj100, opt100_ub) > Fraction(1496, 1000)

    # 6. Distinct-delay family checks for k in (2, 3, 4, 5, 10, 20).
    for k in (2, 3, 4, 5, 10, 20):
        jobs = build_dtj_tight_distinct(k, (k + 1) ** 2)
        assert all(j[2] >= 1 and j[3] >= 1 for j in jobs)
        assert len({j[2] for j in jobs}) == len(jobs) and len({j[3] for j in jobs}) == len(jobs)
        dtj_val, _ = strictly_tie_free_dtj(jobs)
        opt_ub = robust_makespan_one(jobs, range(len(jobs)))
        scale = 2 * k + 10
        bm = k * (k + 1) // 2
        m = (k + 1) ** 2
        assert dtj_val >= scale * ((3 * k + 1) * m + bm + k + 2)
        assert opt_ub <= scale * ((2 * k + 1) * m + bm + 3 * k + 4) + 2 * (k + 2)

    jd20 = build_dtj_tight_distinct(20, 4000)
    opt_jd20_ub = robust_makespan_one(jd20, range(len(jd20)))
    dtj_jd20, _ = strictly_tie_free_dtj(jd20)
    assert opt_jd20_ub == 8213702 and dtj_jd20 == 12211643
    assert Fraction(dtj_jd20, opt_jd20_ub) > Fraction(1486, 1000)

    # 7. Deterministic stress test of the exact 3/2 upper bound for DTJ at Gamma=(1,1).
    # Checks the proof's split threshold (u, v) under both J1/J2 boundary assignments
    # and both forward/reverse tie orderings, including zero base times.
    rng = random.Random(20270101)
    violations = 0
    for trial in range(5000):
        n = rng.randint(1, 10)
        lo = 0 if trial % 2 == 0 else 1
        hi = (5, 50, 1000, 100000)[trial % 4]
        jobs = [
            (
                rng.randint(lo, hi),
                rng.randint(lo, hi),
                0 if rng.random() < 0.35 else rng.randint(0, hi),
                0 if rng.random() < 0.35 else rng.randint(0, hi),
            )
            for _ in range(n)
        ]
        # Treat identity permutation as reference sequence pi* (upper bound on OPT).
        ref_r = robust_makespan_one(jobs, range(n))
        if ref_r == 0:
            continue
        # Longest prefix L with U(L) <= ref_r / 2.
        p = 0
        pa = 0
        px = 0
        for i in range(n):
            npa = pa + jobs[i][0]
            npx = max(px, jobs[i][2])
            if 2 * (npa + npx) <= ref_r:
                pa = npa
                px = npx
                p = i + 1
            else:
                break
        u = max((jobs[i][2] for i in range(p)), default=0)
        v = max((jobs[i][3] for i in range(p, n)), default=0)
        assert u in ({0} | {j[2] for j in jobs}) and v in ({0} | {j[3] for j in jobs})
        for assign_eq_to_j1 in (False, True):
            for rev in (False, True):
                adj = [(j[0] + max(0, j[2] - u), j[1] + max(0, j[3] - v), i) for i, j in enumerate(jobs)]
                if assign_eq_to_j1:
                    s1 = sorted([x for x in adj if x[0] <= x[1]], key=lambda x: (x[0], -x[2] if rev else x[2]))
                    s2 = sorted([x for x in adj if x[0] > x[1]], key=lambda x: (-x[1], -x[2] if rev else x[2]))
                else:
                    s1 = sorted([x for x in adj if x[0] < x[1]], key=lambda x: (x[0], -x[2] if rev else x[2]))
                    s2 = sorted([x for x in adj if x[0] >= x[1]], key=lambda x: (-x[1], -x[2] if rev else x[2]))
                val = robust_makespan_one(jobs, [x[2] for x in s1 + s2])
                if 2 * val > 3 * ref_r:
                    violations += 1
    assert violations == 0

    return {
        "dtj_tight_k4_ratio": f"{dtj_k4}/{opt_k4}",
        "dtj_tight_distinct_k4_ratio": f"{dtj_dk4}/{opt_dk4}",
        "dtj_tight_k_range_max": 30,
        "dtj_tight_k50_ratio": f"{dtj50}/{opt50_ub}",
        "dtj_tight_k100_ratio": f"{dtj100}/{opt100_ub}",
        "dtj_tight_distinct_k20_ratio": f"{dtj_jd20}/{opt_jd20_ub}",
        "dtj_tight_tie_free": True,
        "review_lead_6job_ratio": f"{best_lead_dtj}/{opt_lead}",
        "dtj_3_2_upper_bound_stress_trials": 5000,
        "dtj_3_2_upper_bound_violations": violations,
    }


def main() -> int:
    primary = None
    continuous_weight = None
    for name in SEPARATIONS:
        jobs = read_instance(WITNESS_DIR / name)
        assert all(j[0] >= 1 and j[1] >= 1 and j[2] >= 0 and j[3] >= 0 for j in jobs)
        res = analyze(jobs)
        assert res["is_separation"], f"Expected separation on {name}"
        if name == "instance.txt":
            primary = res
            assert sum(sum(j) for j in jobs) == 17
            assert res["r_star"] == 10 and res["w_count"] == 1 and res["w_first"] == [3, 1, 2]
            assert res["gaps"] == [1, 2, 1, 1, 1, 1]
        elif name == "simple.txt":
            assert res["r_star"] == 10 and res["gaps"] == [1, 1]
        elif name == "continuous.txt":
            continuous_weight = sum(sum(j) for j in jobs)
            assert continuous_weight == 31

    for name in OVERLAPS:
        jobs = read_instance(WITNESS_DIR / name)
        assert all(j[0] >= 1 and j[1] >= 1 and j[2] >= 0 and j[3] >= 0 for j in jobs)
        res = analyze(jobs)
        assert not res["is_separation"], f"Expected overlap on {name}"

    # Model-boundary checks:
    # 1. One binary machine with unrestricted delays on the other machine separates.
    one_bin = read_instance(WITNESS_DIR / "one-binary-unrestricted.txt")
    assert all(j[2] in (0, 1) for j in one_bin)
    one_bin_res = analyze(one_bin)
    assert one_bin_res["is_separation"] and one_bin_res["r_star"] == 19 and one_bin_res["gaps"] == [1, 2, 1, 2]

    # 2. Allowing zero base times yields separation on Q' at weight 11.
    zb = read_instance(WITNESS_DIR / "zero-base-w11.txt")
    assert sum(sum(j) for j in zb) == 11
    assert any(j[0] == 0 or j[1] == 0 for j in zb)
    zb_res = analyze(zb)
    assert zb_res["is_separation"] and zb_res["r_star"] == 6 and zb_res["gaps"] == [1, 2, 1, 1, 1, 1]

    # 3. Half-integer base times with binary delays separate on Q'.
    simple = read_instance(WITNESS_DIR / "simple.txt")
    halved = [tuple(Fraction(x, 2) for x in j) for j in simple]
    assert all(j[2] in (0, 1) and j[3] == 0 for j in halved)
    _, _, h_gaps = analyze_fraction(halved)
    assert all(g > 0 for g in h_gaps) and h_gaps == [Fraction(1, 2), Fraction(1, 2)]

    # Direct check that primary weight-17 witness overlaps at real pair (1, 0).
    inst = read_instance(WITNESS_DIR / "instance.txt")
    perms3 = list(itertools.permutations(range(3)))
    nom10 = {
        p: makespan(inst, p, lambda j: j[0] + max(0, j[2] - 1), lambda j: j[1] + max(0, j[3]))
        for p in perms3
    }
    assert nom10[(2, 0, 1)] == min(nom10.values()) == 10

    w17_hits, w17_overlapped = verify_weight17_real_overlaps()
    min_real, cont_subintervals = continuous_real_min_gap(WITNESS_DIR / "continuous.txt")
    fams = check_families()
    dtj_res = check_dtj_tight_and_upper_bound()
    r19 = check_v5_remark19()

    # Negative control: toy4.txt must NOT pass as a separation.
    neg_rejected = not analyze(read_instance(WITNESS_DIR / "toy4.txt"))["is_separation"]
    assert neg_rejected

    out = {
        "witness_checks_passed": True,
        "separation_cases_verified": len(SEPARATIONS),
        "overlap_controls_verified": len(OVERLAPS),
        "model_boundary_checks_passed": True,
        "primary_R_star": primary["r_star"],
        "primary_gaps": primary["gaps"],
        "primary_overlaps_at_1_0": True,
        "weight17_real_overlaps": f"{w17_overlapped}/{w17_hits}",
        "continuous_weight": continuous_weight,
        "continuous_min_real_gap": str(min_real),
        "continuous_subintervals_certified": cont_subintervals,
        "family_checks_passed": True,
        **fams,
        **dtj_res,
        **r19,
        "negative_control_rejected": neg_rejected,
    }
    print(json.dumps(out, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
