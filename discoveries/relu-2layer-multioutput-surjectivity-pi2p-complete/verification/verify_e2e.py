"""Self-contained end-to-end exact-arithmetic checks of the reduction at k = l = 1.

Tests the true formula  phi_T = (u or v) and (not u or not v)
and the false formula   phi_F = (u or v) and (u or not v):
  1. Verifies Min = 51, Max = 124, Lambda = 73, kappa = 1455/106.
  2. Verifies Min is attained for both formulas, and Max is attained for phi_T,
     across 13 parameter values s spanning penalty zones, boundaries, and +/-1000.
  3. Verifies an explicit closed horizontal segment lies inside the uncovered set
     of gadget N near c = 17/5 using exact per-pattern Fourier-Motzkin over (xi1, xi2, t),
     and places a concrete uncovered point y in the fiber s* = -10 of phi_F
     (assuming the hand-proved bound sup_x F(s*, x) <= Max - 1/2 from Lemma S(iii)).
  4. Constructs exact rational preimages (x, xi) with f(s, x, xi) = (s, y) for
     60 sampled (s, y) points (5 classes of s x 12 heights) in the phi_T instance.
"""
from fractions import Fraction as F
import itertools
import random

W = 10
GW1 = [[1, 0], [-2, -1], [1, -3], [2, -1], [-2, -3]]
Gb1 = [-3, 2, -3, 1, -2]
GW2 = [[-3, -1, 3, 3, -1], [2, -1, -3, -1, 2]]
Gb2 = [0, 0]


def fm_feasible(ineqs, nvar):
    rows = [([F(c) for c in a], F(r)) for a, r in ineqs]
    for j in range(nvar):
        pos, neg, zero = [], [], []
        for a, r in rows:
            (pos if a[j] > 0 else neg if a[j] < 0 else zero).append((a, r))
        new = list(zero)
        for ap, rp in pos:
            for an, rn in neg:
                lp, ln = ap[j], -an[j]
                new.append(([ap[k] * ln + an[k] * lp for k in range(nvar)], rp * ln + rn * lp))
        seen, rows = set(), []
        for a, r in new:
            key = (tuple(a), r)
            if key not in seen:
                seen.add(key)
                rows.append((a, r))
    return all(r >= 0 for _, r in rows)


def eval_gadget(xi):
    h = [max(F(0), sum(F(GW1[i][j]) * F(xi[j]) for j in range(2)) + F(Gb1[i])) for i in range(5)]
    return [sum(F(GW2[k][i]) * h[i] for i in range(5)) + F(Gb2[k]) for k in range(2)]


def seg_uncovered(lo, hi, c):
    """Exact check: closed horizontal segment [lo, hi] x {c} misses N(R^2)."""
    n = len(GW1)
    for pat in itertools.product((0, 1), repeat=n):
        rows = []
        for i in range(n):
            if pat[i]:
                rows.append(([-F(GW1[i][0]), -F(GW1[i][1]), F(0)], F(Gb1[i])))
            else:
                rows.append(([F(GW1[i][0]), F(GW1[i][1]), F(0)], -F(Gb1[i])))
        a0 = [sum((F(GW2[0][i]) * F(GW1[i][j]) for i in range(n) if pat[i]), F(0)) for j in range(2)]
        c0 = sum((F(GW2[0][i]) * F(Gb1[i]) for i in range(n) if pat[i]), F(0))
        a1 = [sum((F(GW2[1][i]) * F(GW1[i][j]) for i in range(n) if pat[i]), F(0)) for j in range(2)]
        c1 = sum((F(GW2[1][i]) * F(Gb1[i]) for i in range(n) if pat[i]), F(0))
        rows += [
            (a0 + [F(-1)], -c0),
            ([-v for v in a0] + [F(1)], c0),
            (a1 + [F(0)], F(c) - c1),
            ([-v for v in a1] + [F(0)], c1 - F(c)),
            ([F(0), F(0), F(-1)], -F(lo)),
            ([F(0), F(0), F(1)], F(hi)),
        ]
        if fm_feasible(rows, 3):
            return False
    return True


def gadget_intervals_at(c):
    n = len(GW1)
    ivs = []
    for pat in itertools.product((0, 1), repeat=n):
        A = [[sum(GW2[r][i] * pat[i] * GW1[i][col] for i in range(n)) for col in range(2)] for r in range(2)]
        a = [sum(GW2[r][i] * pat[i] * Gb1[i] for i in range(n)) for r in range(2)]
        cons = [
            ([(1 if pat[i] else -1) * GW1[i][0], (1 if pat[i] else -1) * GW1[i][1]], (1 if pat[i] else -1) * Gb1[i])
            for i in range(n)
        ]
        p, q = A[1]
        rhs = F(c) - a[1]
        if p == 0 and q == 0:
            continue
        x0 = (rhs / p, F(0)) if p != 0 else (F(0), rhs / q)
        dvec = (F(-q), F(p))
        lo, hi = None, None
        feasible = True
        for g, h in cons:
            coef = g[0] * dvec[0] + g[1] * dvec[1]
            val = g[0] * x0[0] + g[1] * x0[1] + h
            if coef == 0:
                if val < 0:
                    feasible = False
                    break
            elif coef > 0:
                t = -val / coef
                lo = t if lo is None or t > lo else lo
            else:
                t = -val / coef
                hi = t if hi is None or t < hi else hi
        if not feasible or (lo is not None and hi is not None and lo > hi):
            continue
        o0 = A[0][0] * x0[0] + A[0][1] * x0[1] + a[0]
        od = A[0][0] * dvec[0] + A[0][1] * dvec[1]
        if od == 0:
            ivs.append((o0, o0))
        else:
            vlo = None if lo is None else o0 + od * lo
            vhi = None if hi is None else o0 + od * hi
            ivs.append((vlo, vhi) if od > 0 else (vhi, vlo))
    return ivs


def gaps_at(c):
    ivs = sorted(gadget_intervals_at(c), key=lambda iv: (iv[0] is not None, iv[0] if iv[0] is not None else 0))
    gaps = []
    reach = ivs[0][1]
    for lo, hi in ivs[1:]:
        if reach is None:
            break
        if lo is not None and lo > reach:
            gaps.append((reach, lo))
        if hi is None or hi > reach:
            reach = hi
    return gaps


def gadget_preimage(u, c):
    n = len(GW1)
    for pat in itertools.product((0, 1), repeat=n):
        A = [[sum((F(GW2[k][i]) * F(GW1[i][j]) for i in range(n) if pat[i]), F(0)) for j in range(2)] for k in range(2)]
        cc = [sum((F(GW2[k][i]) * F(Gb1[i]) for i in range(n) if pat[i]), F(0)) for k in range(2)]
        det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
        if det == 0:
            continue
        r = [u - cc[0], c - cc[1]]
        xi = [(A[1][1] * r[0] - A[0][1] * r[1]) / det, (-A[1][0] * r[0] + A[0][0] * r[1]) / det]
        ok = True
        for i in range(n):
            v = sum(F(GW1[i][j]) * xi[j] for j in range(2)) + F(Gb1[i])
            if v != 0 and (v > 0) != bool(pat[i]):
                ok = False
                break
        if ok:
            return xi
    return None


def tent(t):
    return max(F(0), 1 - 2 * abs(t))


def sat(t):
    return min(max(t, F(0)), F(1))


def build_f(k, l, clauses):
    terms, const = [], F(0)
    names = [("z", j) for j in range(k)] + [("v", i) for i in range(l)]
    for q in names:
        terms.append((W, "tent", {(q, "m"): F(1)}, {}, F(0)))
        terms.append((W, "tent", {(q, "m"): F(1)}, {}, F(-1)))
    copies = [(names[var], ci) for ci, C in enumerate(clauses) for var, _ in C]
    copies += [(("z", j), "u") for j in range(k)]
    for q, tag in copies:
        terms.append((W, "sat", {(q, "m"): F(-1), (q, tag): F(1)}, {}, F(1)))
        terms.append((W, "sat", {(q, "m"): F(1), (q, tag): F(-1)}, {}, F(1)))
    for ci, C in enumerate(clauses):
        co, c0 = {}, F(-(len(C) - 1))
        for var, pos in C:
            key = (names[var], ci)
            if pos:
                co[key] = co.get(key, F(0)) - 1
                c0 += 1
            else:
                co[key] = co.get(key, F(0)) + 1
        const += 1
        terms.append((-1, "sat", co, {}, c0))
    for j in range(k):
        key = (("z", j), "u")
        const += 2
        terms.append((-1, "tent", {key: F(1)}, {j: F(-1, 2)}, F(-6)))
        terms.append((-1, "tent", {key: F(1)}, {j: F(-1, 2)}, F(5)))
    N0, Nc, M = k + l, len(copies), len(clauses)
    Max = F(W * N0 + 2 * W * Nc + M + 2 * k)
    Min = F(W * Nc + k)
    return {"terms": terms, "const": const, "names": names, "copies": copies, "Max": Max, "Min": Min}


def term_arg(term, x, s):
    _, _, co, sc, c0 = term
    return sum((c * x[v] for v, c in co.items()), F(0)) + sum((c * s[j] for j, c in sc.items()), F(0)) + c0


def eval_f(net, x, s):
    tot = net["const"]
    for t in net["terms"]:
        a = term_arg(t, x, s)
        tot += t[0] * (tent(a) if t[1] == "tent" else sat(a))
    return tot


def all_vars(net):
    return [(q, "m") for q in net["names"]] + [(q, tag) for q, tag in net["copies"]]


def min_config(net, s, clauses):
    x = {(q, "m"): F(10 ** 6) for q in net["names"]}
    for ci, C in enumerate(clauses):
        for var, pos in C:
            x[(net["names"][var], ci)] = F(0) if pos else F(1)
    for j in range(sum(1 for q in net["names"] if q[0] == "z")):
        x[(("z", j), "u")] = 1 + (s[j] + 10) / 2
    return x


def good_z(sj):
    for z in (1, 0):
        if tent(F(z) - 1 - (sj + 10) / 2) == 0 and tent(F(z) - (sj - 10) / 2) == 0:
            return z
    raise AssertionError("no penalty-free z")


def solve_on_segment(net, s, xa, xb, target):
    vs = list(xa.keys())
    pts = {F(0), F(1)}
    for t in net["terms"]:
        a0, a1 = term_arg(t, xa, s), term_arg(t, xb, s)
        bps = [F(-1, 2), F(0), F(1, 2)] if t[1] == "tent" else [F(0), F(1)]
        if a1 != a0:
            for b in bps:
                lam = (b - a0) / (a1 - a0)
                if 0 < lam < 1:
                    pts.add(lam)
    pts = sorted(pts)
    pt = lambda lam: {v: xa[v] + lam * (xb[v] - xa[v]) for v in vs}
    vals = [eval_f(net, pt(l), s) for l in pts]
    for (l0, v0), (l1, v1) in zip(zip(pts, vals), zip(pts[1:], vals[1:])):
        if (v0 - target) * (v1 - target) <= 0:
            lam = l0 if v1 == v0 else l0 + (target - v0) * (l1 - l0) / (v1 - v0)
            x = pt(lam)
            assert eval_f(net, x, s) == target
            return x
    raise AssertionError("target not bracketed")


def main():
    phi_T = [[(0, 1), (1, 1)], [(0, 0), (1, 0)]]
    phi_F = [[(0, 1), (1, 1)], [(0, 1), (1, 0)]]
    net_T = build_f(1, 1, phi_T)
    net_F = build_f(1, 1, phi_F)

    assert net_T["Min"] == 51 and net_T["Max"] == 124
    assert net_F["Min"] == 51 and net_F["Max"] == 124
    Lam = net_T["Max"] - net_T["Min"]
    w0 = F(53, 10)
    kap = (Lam - F(1, 4)) / w0
    assert Lam == 73 and kap == F(1455, 106)

    s_vals = [F(-1000), F(-13), F(-12), F(-11), F(-21, 2), F(-10), F(-9), F(0), F(9), F(10), F(11), F(25, 2), F(1000)]
    for s0 in s_vals:
        s = [s0]
        assert eval_f(net_T, min_config(net_T, s, phi_T), s) == net_T["Min"]
        assert eval_f(net_F, min_config(net_F, s, phi_F), s) == net_F["Min"]
        z = good_z(s0)
        assign = {("z", 0): z, ("v", 0): 0 if z == 1 else 1}
        xmax = {v: F(assign[v[0]]) for v in all_vars(net_T)}
        assert eval_f(net_T, xmax, s) == net_T["Max"]

    # False-instance fiber witness at c = 17/5 + 1/10000, s* = -10.
    ch = F(17, 5) + F(1, 10000)
    P, Q = max(((q - p, p, q) for p, q in gaps_at(ch)))[1:]
    y1 = kap * (P + Q) / 2 + (net_F["Min"] + net_F["Max"] - F(1, 2)) / 2
    lo_u = (y1 - (net_F["Max"] - F(1, 2))) / kap
    hi_u = (y1 - net_F["Min"]) / kap
    assert P < lo_u and hi_u < Q
    assert seg_uncovered(lo_u, hi_u, ch)

    # True-instance exact preimages on 60 sampled (s, y) points.
    rt = random.Random(11)
    heights = [ch, F(17, 5), F(0), F(-7, 3)] + [F(rt.randint(-300, 300), 13) for _ in range(8)]
    s_grid = [F(-10), F(-1, 2), F(0), F(10), F(23, 2)]
    n_preimages = 0
    for c in heights:
        for s0 in s_grid:
            s = [s0]
            y1t = F(rt.randint(-2000, 2000), 7)
            a_lo = (y1t - net_T["Max"]) / kap
            a_hi = (y1t - net_T["Min"]) / kap
            gaps = gaps_at(c)
            u = a_lo
            for p, q in gaps:
                if p < a_lo < q:
                    u = q
            nxt = min([p for p, _ in gaps if p > u] + [a_hi])
            u = (u + min(nxt, a_hi)) / 2 if u < a_hi else u
            xi = gadget_preimage(u, c)
            a = y1t - kap * u
            assert xi is not None and net_T["Min"] <= a <= net_T["Max"]
            z = good_z(s0)
            xmin = min_config(net_T, s, phi_T)
            assign = {("z", 0): z, ("v", 0): 0 if z == 1 else 1}
            xmax = {v: F(assign[v[0]]) for v in all_vars(net_T)}
            x = solve_on_segment(net_T, s, xmin, xmax, a)
            out = eval_gadget(xi)
            assert eval_f(net_T, x, s) + kap * out[0] == y1t and out[1] == c
            n_preimages += 1

    print(f"Min={net_T['Min']}")
    print(f"Max={net_T['Max']}")
    print(f"Lambda={Lam}")
    print(f"kappa={kap}")
    print(f"s_samples_pinned={len(s_vals)}")
    print("false_fiber_segment_uncovered=True")
    print(f"true_exact_preimages={n_preimages}")
    print("E2E_CHECKS_PASSED")


if __name__ == "__main__":
    main()
