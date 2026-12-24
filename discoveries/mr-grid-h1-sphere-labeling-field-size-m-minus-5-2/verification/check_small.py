#!/usr/bin/env python3
"""Exhaustive small-case check of the four-row sphere labeling (standard library only).

Columns are pairs (u, v) in {0..B-1}^d x {0..B-1}^d, grouped by the sphere key
  (|2u - (B-1)1|^2, |2v - (B-1)1|^2, |2(u+v) - 2(B-1)1|^2).
The largest class is used, with d = 2 and B = 8 (24 columns).
Row i labels column (u, v) by (w0[i] u, w1[i] v, w2[i] (u + v)) in Z^{3d}. The labels are
integers, so no reduction modulo a prime takes place here.

Every simple cycle of K_{4,24} is checked: k = 2, 3, 4 rows, each cyclic row order taken once
up to rotation and reflection, and every injective assignment of columns. The cycle sum is
  sum_t (lab(r_t, c_t) - lab(r_{t+1}, c_t)) = sum_t coef_t * col_t   (blockwise).
Cycles with k <= 3 are enumerated directly. Cycles with k = 4 are enumerated exactly by
meet-in-the-middle over ordered column pairs. For k = 2 both column orders are visited, so each
four-edge cycle is checked twice: 816,960 checks cover 815,304 distinct simple cycles.

The run is repeated as a negative control with all three weight vectors equal to (0,1,2,3);
the checker must then find zero-sum cycles, and one witness is recomputed from the definition.
Exit status 0 means: no zero-sum cycle for the real weights, and at least one for the control.
"""
import itertools
import sys
from collections import defaultdict

D, B = 2, 8
W_REAL = [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3)]
W_CONTROL = [(0, 1, 2, 3)] * 3


def sphere_class():
    groups = defaultdict(list)
    rng = range(B)
    for u in itertools.product(rng, repeat=D):
        for v in itertools.product(rng, repeat=D):
            ka = sum((2 * a - (B - 1)) ** 2 for a in u)
            kb = sum((2 * b - (B - 1)) ** 2 for b in v)
            kc = sum((2 * (a + b) - 2 * (B - 1)) ** 2 for a, b in zip(u, v))
            groups[(ka, kb, kc)].append((u, v))
    key = max(groups, key=lambda k: (len(groups[k]), k))
    return key, groups[key], len(groups)


def row_orders(k):
    """Cyclic row sequences on k distinct rows of {0,1,2,3}, one per cycle up to rotation/reflection."""
    out = []
    for rows in itertools.combinations(range(4), k):
        first = rows[0]
        for rest in itertools.permutations(rows[1:]):
            if k >= 3 and rest[0] > rest[-1]:
                continue  # reflection
            out.append((first,) + rest)
    return out


def coeffs(W, order):
    k = len(order)
    return [[W[e][order[t]] - W[e][order[(t + 1) % k]] for t in range(k)] for e in range(3)]


def col_vec(col):
    u, v = col
    return u + v + tuple(a + b for a, b in zip(u, v))  # blocks: u | v | u+v


def term(cf, t, x):
    """Contribution coef_t * col_t, blockwise, as a tuple in Z^{3d}."""
    return tuple(cf[e][t] * x[e * D + l] for e in range(3) for l in range(D))


def add(a, b):
    return tuple(p + q for p, q in zip(a, b))


def neg(a):
    return tuple(-p for p in a)


def lab(W, i, col):
    u, v = col
    return (tuple(W[0][i] * a for a in u) + tuple(W[1][i] * b for b in v)
            + tuple(W[2][i] * (a + b) for a, b in zip(u, v)))


def direct_sum(W, order, cs):
    """Cycle sum straight from the definition sum_t (x(r_t, c_t) - x(r_{t+1}, c_t))."""
    k = len(order)
    s = (0,) * (3 * D)
    for t in range(k):
        s = add(s, add(lab(W, order[t], cs[t]), neg(lab(W, order[(t + 1) % k], cs[t]))))
    return s


def run(W, cols):
    n = len(cols)
    X = [col_vec(c) for c in cols]
    zero = (0,) * (3 * D)
    checks = 0
    zeros = []
    for k in (2, 3, 4):
        for order in row_orders(k):
            cf = coeffs(W, order)
            T = [[term(cf, t, X[j]) for j in range(n)] for t in range(k)]
            if k <= 3:
                for cs in itertools.permutations(range(n), k):
                    checks += 1
                    s = T[0][cs[0]]
                    for t in range(1, k):
                        s = add(s, T[t][cs[t]])
                    if s == zero:
                        zeros.append((order, cs))
            else:
                left = defaultdict(list)
                for a, b in itertools.permutations(range(n), 2):
                    left[add(T[0][a], T[1][b])].append((a, b))
                for c, d in itertools.permutations(range(n), 2):
                    for a, b in left.get(neg(add(T[2][c], T[3][d])), ()):
                        if len({a, b, c, d}) == 4:
                            zeros.append((order, (a, b, c, d)))
                checks += n * (n - 1) * (n - 2) * (n - 3)
    return checks, zeros


def main():
    key, cols, nkeys = sphere_class()
    print(f"d={D} B={B} sphere classes={nkeys} largest key={key} columns={len(cols)}")
    checks, zeros = run(W_REAL, cols)
    print(f"weights {W_REAL}: cycle checks={checks} zero-sum cycles={len(zeros)}")
    c_checks, c_zeros = run(W_CONTROL, cols)
    print(f"control {W_CONTROL}: cycle checks={c_checks} zero-sum cycles={len(c_zeros)}")
    ok = not zeros and bool(c_zeros)
    if c_zeros:
        order, cs = c_zeros[0]
        wcols = [cols[j] for j in cs]
        if direct_sum(W_CONTROL, order, wcols) != (0,) * (3 * D):
            ok = False
        print(f"control witness: rows {order} columns {wcols}")
    print("OK" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
