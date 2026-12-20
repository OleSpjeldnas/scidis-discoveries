"""Exact-arithmetic sweep establishing Lemma G (horizontal hole width of gadget N).

For the fixed 5-neuron 2-layer ReLU network N: R^2 -> R^2 given by
  W1 = [[1, 0], [-2, -1], [1, -3], [2, -1], [-2, -3]]
  b1 = [-3, 2, -3, 1, -2]
  W2 = [[-3, -1, 3, 3, -1], [2, -1, -3, -1, 2]]
  b2 = [0, 0]

this script computes, in exact rational arithmetic (fractions.Fraction):
  1. For each of the 2^5 = 32 activation patterns S, the affine map on P_S and the
     interval slice {y1 : exists xi in P_S, N_S(xi) = (y1, c)}.
  2. All critical heights where any vertex of any piece sits, dividing R into
     finitely many open intervals (including (-inf, c_min) and (c_max, +inf)).
  3. On each such open interval, all interior intersections of distinct affine
     slice-endpoint functions, yielding a refined partition of R into open
     intervals on which the left-to-right order of slices and every gap length
     are strictly affine in c.
  4. The exact supremum of bounded gap lengths over all real heights (plus checks
     for unbounded horizontal rays or gaps growing toward +/-inf).

Because Omega = R^2 \\ N(R^2) is open, no critical height can contain a strictly
longer closed horizontal segment than nearby non-critical heights.
"""
from fractions import Fraction as F
import itertools

W1 = [[1, 0], [-2, -1], [1, -3], [2, -1], [-2, -3]]
b1 = [-3, 2, -3, 1, -2]
W2 = [[-3, -1, 3, 3, -1], [2, -1, -3, -1, 2]]
N_NEURONS = 5


def piece(pattern):
    A = [
        [sum(W2[r][i] * pattern[i] * W1[i][c] for i in range(N_NEURONS)) for c in range(2)]
        for r in range(2)
    ]
    a = [sum(W2[r][i] * pattern[i] * b1[i] for i in range(N_NEURONS)) for r in range(2)]
    cons = [
        (
            [(1 if pattern[i] else -1) * W1[i][0], (1 if pattern[i] else -1) * W1[i][1]],
            (1 if pattern[i] else -1) * b1[i],
        )
        for i in range(N_NEURONS)
    ]
    return A, a, cons


def lp2d(obj, cons, off):
    pts = []
    for (g1, h1), (g2, h2) in itertools.combinations(cons, 2):
        det = g1[0] * g2[1] - g1[1] * g2[0]
        if det == 0:
            continue
        x = F(-h1 * g2[1] + h2 * g1[1], det)
        y = F(-g1[0] * h2 + g2[0] * h1, det)
        if all(g[0] * x + g[1] * y + h >= 0 for g, h in cons):
            pts.append((x, y))
    if not pts:
        return None
    vals = [obj[0] * x + obj[1] * y + off for x, y in pts]
    lo, hi = min(vals), max(vals)
    for g, _ in cons:
        for d in ((g[1], -g[0]), (-g[1], g[0])):
            if all(gg[0] * d[0] + gg[1] * d[1] >= 0 for gg, _ in cons):
                s = obj[0] * d[0] + obj[1] * d[1]
                if s > 0:
                    hi = None
                if s < 0:
                    lo = None
    return (lo, hi)


def interval_on_line(A, a, cons, c):
    p, q = A[1]
    rhs = F(c) - a[1]
    if p == 0 and q == 0:
        if rhs != 0:
            return None
        return lp2d(A[0], cons, a[0])
    x0 = (rhs / p, F(0)) if p != 0 else (F(0), rhs / q)
    dvec = (F(-q), F(p))
    lo, hi = None, None
    for g, h in cons:
        coef = g[0] * dvec[0] + g[1] * dvec[1]
        val = g[0] * x0[0] + g[1] * x0[1] + h
        if coef == 0:
            if val < 0:
                return None
        elif coef > 0:
            t = -val / coef
            lo = t if lo is None or t > lo else lo
        else:
            t = -val / coef
            hi = t if hi is None or t < hi else hi
    if lo is not None and hi is not None and lo > hi:
        return None
    o0 = A[0][0] * x0[0] + A[0][1] * x0[1] + a[0]
    od = A[0][0] * dvec[0] + A[0][1] * dvec[1]
    if od == 0:
        return (o0, o0)
    vlo = None if lo is None else o0 + od * lo
    vhi = None if hi is None else o0 + od * hi
    return (vlo, vhi) if od > 0 else (vhi, vlo)


PIECES = [piece(s) for s in itertools.product((0, 1), repeat=N_NEURONS)]


def gaps(c):
    ivs = [iv for p in PIECES for iv in [interval_on_line(*p, c)] if iv is not None]
    ivs.sort(key=lambda iv: (iv[0] is not None, iv[0] if iv[0] is not None else 0))
    out = []
    reach = None
    started = False
    for lo, hi in ivs:
        if not started:
            if lo is not None:
                out.append((None, lo))
            reach = hi
            started = True
            continue
        if reach is None:
            break
        if lo is not None and lo > reach:
            out.append((reach, lo))
        if hi is None:
            reach = None
        elif hi > reach:
            reach = hi
    if started and reach is not None:
        out.append((reach, None))
    if not started:
        out.append((None, None))
    return out


def endpoints(c):
    out = []
    for k, p in enumerate(PIECES):
        iv = interval_on_line(*p, c)
        if iv is None:
            continue
        out.append((k, 0, iv[0]))
        out.append((k, 1, iv[1]))
    return out


def interior_pts(lo_c, hi_c):
    if lo_c is None:
        return hi_c - 2, hi_c - 1
    if hi_c is None:
        return lo_c + 1, lo_c + 2
    return lo_c + (hi_c - lo_c) / 3, lo_c + 2 * (hi_c - lo_c) / 3


def inside(c, lo_c, hi_c):
    return (lo_c is None or c > lo_c) and (hi_c is None or c < hi_c)


def main():
    crit = set()
    for A, a, cons in PIECES:
        for (g1, h1), (g2, h2) in itertools.combinations(cons, 2):
            det = g1[0] * g2[1] - g1[1] * g2[0]
            if det == 0:
                continue
            x = F(-h1 * g2[1] + h2 * g1[1], det)
            y = F(-g1[0] * h2 + g2[0] * h1, det)
            if all(g[0] * x + g[1] * y + h >= 0 for g, h in cons):
                crit.add(A[1][0] * x + A[1][1] * y + a[1])
    crit = sorted(crit)

    breaks = set(crit)
    ints = [(None, crit[0])] + list(zip(crit, crit[1:])) + [(crit[-1], None)]
    for lo_c, hi_c in ints:
        c1, c2 = interior_pts(lo_c, hi_c)
        e1 = {(k, s): v for k, s, v in endpoints(c1)}
        e2 = {(k, s): v for k, s, v in endpoints(c2)}
        assert e1.keys() == e2.keys()
        aff = []
        for key in e1:
            v1, v2 = e1[key], e2[key]
            if v1 is None or v2 is None:
                assert v1 is None and v2 is None
                continue
            sl = (v2 - v1) / (c2 - c1)
            aff.append((sl, v1 - sl * c1))
        for (s1, i1), (s2, i2) in itertools.combinations(set(aff), 2):
            if s1 != s2:
                c = (i2 - i1) / (s1 - s2)
                if inside(c, lo_c, hi_c):
                    breaks.add(c)

    B = sorted(breaks)
    rints = [(None, B[0])] + list(zip(B, B[1:])) + [(B[-1], None)]
    sup = F(0)
    where = None
    unbounded = False
    grows = False
    for lo_c, hi_c in rints:
        c1, c2 = interior_pts(lo_c, hi_c)
        g1, g2 = gaps(c1), gaps(c2)
        assert len(g1) == len(g2)
        for (a1, b1_), (a2, b2_) in zip(g1, g2):
            if None in (a1, b1_, a2, b2_):
                unbounded = True
                grows = True
                continue
            len1, len2 = b1_ - a1, b2_ - a2
            sl = (len2 - len1) / (c2 - c1)
            if (lo_c is None and sl < 0) or (hi_c is None and sl > 0):
                grows = True
            for c in (lo_c, hi_c):
                if c is None:
                    continue
                gap_len = len1 + sl * (c - c1)
                if gap_len > sup:
                    sup, where = gap_len, c

    # Verify the open gap at c = 17/5 has length 53/10, so no *closed* segment
    # of length 53/10 lies in the open uncovered set Omega = R^2 \ N(R^2):
    # both endpoints of the maximal gap are covered by pieces of N(R^2).
    gaps_ext = [(a, b) for a, b in gaps(F(17, 5)) if a is not None and b is not None]
    ext_lo, ext_hi = max(gaps_ext, key=lambda ab: ab[1] - ab[0])
    at_ext = ext_hi - ext_lo
    def is_covered_at(y1, c):
        for p in PIECES:
            iv = interval_on_line(*p, c)
            if iv is None:
                continue
            lo, hi = iv
            if (lo is None or lo <= y1) and (hi is None or y1 <= hi):
                return True
        return False
    endpoints_covered = is_covered_at(ext_lo, F(17, 5)) and is_covered_at(ext_hi, F(17, 5))
    assert sup == F(53, 10)
    assert where == F(17, 5)
    assert at_ext == F(53, 10)
    assert endpoints_covered
    assert not unbounded
    assert not grows

    print(f"critical_vertex_heights={len(crit)}")
    print(f"refined_breakpoints={len(B)}")
    print(f"w0={sup}")
    print(f"at_c={where}")
    print(f"open_gap_at_17_5=({ext_lo}, {ext_hi})")
    print(f"open_gap_endpoints_covered={endpoints_covered}")
    print(f"unbounded={unbounded}")
    print(f"grows={grows}")
    print("LEMMA_G_HOLDS")


if __name__ == "__main__":
    main()
