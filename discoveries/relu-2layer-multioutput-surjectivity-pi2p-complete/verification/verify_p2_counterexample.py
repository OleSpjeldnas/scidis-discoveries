"""Exact-arithmetic verification of the m = 2 counterexample to FGS Lemma 14(b).

Checks both:
  1. The 6-row network f_6: R^2 -> R^2 (which includes one constant-zero neuron [0, 0], b1 = -2).
  2. The 5-live-neuron network N: R^2 -> R^2 obtained by removing the constant-zero row.

For each network:
  - Bias-free part f0(x) = W2 [W1 x]_+ is surjective onto R^2, verified by exact
    Fourier-Motzkin over all 2^n activation patterns on every fan-image ray direction
    plus one interior direction in each open angular arc between consecutive directions.
  - Biased network f(x) = W2 [W1 x + b1]_+ misses all four rational points
    (-3, 1), (-2, 0), (-6, 5/2), and (-1/2, 0), verified by exact Fourier-Motzkin
    over all 2^n activation patterns.
"""
from fractions import Fraction as F
import functools
import itertools


def fm_feasible(ineqs, nvar):
    """Exact Fourier-Motzkin feasibility for sum_j a_j x_j <= r."""
    rows = [([F(c) for c in a], F(r)) for a, r in ineqs]
    for j in range(nvar):
        pos, neg, zero = [], [], []
        for a, r in rows:
            (pos if a[j] > 0 else neg if a[j] < 0 else zero).append((a, r))
        new = list(zero)
        for ap, rp in pos:
            for an, rn in neg:
                lp, ln = ap[j], -an[j]
                a = [ap[k] * ln + an[k] * lp for k in range(nvar)]
                new.append((a, rp * ln + rn * lp))
        seen, rows = set(), []
        for a, r in new:
            key = (tuple(a), r)
            if key not in seen:
                seen.add(key)
                rows.append((a, r))
    return all(r >= 0 for _, r in rows)


def pattern_system(W1, b1, W2, b2, pattern, y):
    n, d, m = len(W1), len(W1[0]), len(W2)
    ineqs = []
    for i in range(n):
        if pattern[i]:
            ineqs.append(([-F(c) for c in W1[i]], F(b1[i])))
        else:
            ineqs.append(([F(c) for c in W1[i]], -F(b1[i])))
    for k in range(m):
        a = [sum((F(W2[k][i]) * F(W1[i][j]) for i in range(n) if pattern[i]), F(0)) for j in range(d)]
        c = sum((F(W2[k][i]) * F(b1[i]) for i in range(n) if pattern[i]), F(0)) + F(b2[k])
        r = F(y[k]) - c
        ineqs.append((a, r))
        ineqs.append(([-v for v in a], -r))
    return ineqs


def covered(W1, b1, W2, b2, y):
    d = len(W1[0])
    n = len(W1)
    for pattern in itertools.product((0, 1), repeat=n):
        if fm_feasible(pattern_system(W1, b1, W2, b2, pattern, y), d):
            return True
    return False


def evalf(W1, b1, W2, b2, x):
    h = [max(F(0), sum(F(W1[i][j]) * F(x[j]) for j in range(len(x))) + F(b1[i])) for i in range(len(W1))]
    return [sum(F(W2[k][i]) * h[i] for i in range(len(h))) + F(b2[k]) for k in range(len(W2))]


def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]


def half(u):
    return 0 if (u[1] > 0 or (u[1] == 0 and u[0] > 0)) else 1


def sort_dirs(us):
    def cmp(a, b):
        ha, hb = half(a), half(b)
        if ha != hb:
            return ha - hb
        c = cross(a, b)
        return -1 if c > 0 else (1 if c < 0 else 0)

    us = sorted(us, key=functools.cmp_to_key(cmp))
    out = []
    for u in us:
        if not out or not (cross(out[-1], u) == 0 and out[-1][0] * u[0] + out[-1][1] * u[1] > 0):
            out.append(u)
    if len(out) > 1 and cross(out[-1], out[0]) == 0 and out[-1][0] * out[0][0] + out[-1][1] * out[0][1] > 0:
        out.pop()
    return out


def f0_surjective_d2(W1, W2):
    n = len(W1)
    zb1, zb2 = [0] * n, [0, 0]
    rays = []
    for w in W1:
        if w[0] != 0 or w[1] != 0:
            rays.append((F(-w[1]), F(w[0])))
            rays.append((F(w[1]), F(-w[0])))
    if not rays:
        rays = [(F(1), F(0)), (F(-1), F(0))]
    us = [tuple(evalf(W1, zb1, W2, zb2, r)) for r in rays]
    us = [u for u in us if u != (0, 0)]
    dirs = sort_dirs(us)
    if len(dirs) < 2:
        return False
    tests = list(dirs)
    for i in range(len(dirs)):
        u, v = dirs[i], dirs[(i + 1) % len(dirs)]
        c = cross(u, v)
        if c > 0:
            z = (u[0] + v[0], u[1] + v[1])
        elif c == 0:
            z = (-u[1], u[0])
        else:
            z = (-(u[0] + v[0]), -(u[1] + v[1]))
        tests.append(z)
    return all(covered(W1, zb1, W2, zb2, z) for z in tests)


def check_network(label, W1, b1, W2, b2):
    surj0 = f0_surjective_d2(W1, W2)
    missed = [(F(-3), F(1)), (F(-2), F(0)), (F(-6), F(5, 2)), (F(-1, 2), F(0))]
    hit = [(F(0), F(0)), (F(5), F(5)), (F(-3), F(-3))]
    all_missed = all(not covered(W1, b1, W2, b2, y) for y in missed)
    all_hit = all(covered(W1, b1, W2, b2, y) for y in hit)
    assert surj0 and all_missed and all_hit
    print(f"{label}: f0_surjective={surj0} missed_checked={len(missed)} covered_sanity={len(hit)}")


def main():
    W1_6 = [[1, 0], [-2, -1], [1, -3], [0, 0], [2, -1], [-2, -3]]
    b1_6 = [-3, 2, -3, -2, 1, -2]
    W2_6 = [[-3, -1, 3, 1, 3, -1], [2, -1, -3, 3, -1, 2]]
    b2 = [0, 0]

    W1_5 = [[1, 0], [-2, -1], [1, -3], [2, -1], [-2, -3]]
    b1_5 = [-3, 2, -3, 1, -2]
    W2_5 = [[-3, -1, 3, 3, -1], [2, -1, -3, -1, 2]]

    check_network("n6", W1_6, b1_6, W2_6, b2)
    check_network("n5", W1_5, b1_5, W2_5, b2)
    print("P2_COUNTEREXAMPLE_VERIFIED")


if __name__ == "__main__":
    main()
