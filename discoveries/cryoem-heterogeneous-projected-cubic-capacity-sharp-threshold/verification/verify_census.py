"""Exact finite cross-checks for the heterogeneous projected cubic capacity theorem.

Standard library only. Two modes:

  python3 verification/verify_census.py combinatorics   # claim C1
  python3 verification/verify_census.py jacobian        # claim C2

Every check is an assertion; a failed assertion aborts with a nonzero exit code.
Each mode ends with a PASS line only after all of its assertions have run.
"""
import sys
from fractions import Fraction
from itertools import combinations_with_replacement as multisets, product
from math import comb, isqrt, prod
from random import Random


# ---------------------------------------------------------------------------
# C1: degree triples, mode classes, subset inequality, shell collisions
# ---------------------------------------------------------------------------

def degree_census(a, L):
    """Checks for one model (a = lowest degree) and one cutoff L.

    Returns (number of degree subsets checked, number of shell-orbit counts checked).
    """
    # Start from ordered equatorial mode triples summing to zero, not from the
    # degree list, and compute the least degree each mode can come from.
    modes, degrees = set(), set()
    for x, y in product(range(-L, L + 1), repeat=2):
        z = -x - y
        if abs(z) > L:
            continue
        triple = (x, y, z)
        modes.add(min(triple, tuple(-v for v in triple)))
        degrees.add(tuple(2 if a and v == 0 else abs(v) for v in triple))
    J = range(a, L + 1)
    # The least-degree triples are exactly the blocks of display (2):
    # stretched triples {p, q, p+q}, plus {2, r, r} when a = 1.
    predicted = {(p, q, r) for p, q, r in product(J, repeat=3)
                 if p + q + r == 2 * max(p, q, r)
                 or (a and min(p, q, r) == 2 and sorted([p, q, r])[1] == max(p, q, r))}
    assert degrees == predicted
    m = 3 * L * (L + 1) // 2 + 1 - 6 * a
    # Mode classes per labelled shell triple, and the labelled block count m_L.
    assert len(modes) == m + 6 * a and len(degrees) == m
    n = sum(2 * j + 1 for j in J)
    # Subset inequality int(B) * n <= m * n(B) for every degree subset B,
    # including subsets with gaps.
    count = 0
    for mask in range(1 << len(J)):
        B = {j for i, j in enumerate(J) if mask >> i & 1}
        mass = sum(2 * j + 1 for j in B)
        internal = sum(p in B and q in B and r in B for p, q, r in degrees)
        assert internal * n <= m * mass
        count += 1
    # Shell collisions: mode classes on R labelled shells modulo simultaneous
    # permutation and overall negation, against the monomial count D_3(R).
    orbit_checks = 0
    for R in range(1, 5):
        classes = set()
        for shells in multisets(range(R), 3):
            for t in modes:
                classes.add(min(tuple(sorted(zip(shells, t))),
                                tuple(sorted(zip(shells, (-v for v in t))))))
        d3 = 0
        for t in {tuple(sorted(d)) for d in degrees}:
            d3 += prod(comb(R + t.count(j) - 1, t.count(j)) for j in set(t))
        assert len(classes) - d3 == a * (R ** 3 + R ** 2)
        orbit_checks += 1
    return count, orbit_checks


def incidence_checks():
    """Codimension bound (d-t)(S-t)+tS >= S min(S, d/2) on a finite range."""
    checks = 0
    for S in range(1, 85):
        for d in range(1, 3 * S + 2):
            cost = min((S - t) * (d - t) + t * S for t in range(min(S, d) + 1))
            assert 2 * cost >= S * min(2 * S, d)
            checks += 1
    return checks


def split_checks():
    """h_j = floor((j-1)/2): 9 h_j >= 2j+1 and h_j/(2j+1) >= (j-2)/(4j+2)."""
    checks = 0
    for j in range(3, 2001):
        h = (j - 1) // 2
        assert 9 * h >= 2 * j + 1
        assert Fraction(h, 2 * j + 1) >= Fraction(j - 2, 4 * j + 2)
        checks += 1
    return checks


def required_shells(K):
    # 20 * ceil(sqrt(K)) + 3, computed exactly.
    return 20 * (1 + isqrt(K - 1)) + 3


def rounding_checks():
    """20 ceil(sqrt K) + 3 <= 43 sqrt K on both sides of each square d^2."""
    # The rounding trap at K = 2: 33 >= 23 sqrt 2, but 20 ceil(sqrt 2) + 3 = 43.
    assert 23 ** 2 * 2 <= 33 ** 2 < required_shells(2) ** 2
    checks = 0
    for d in range(1, 1001):
        for K in {max(1, d * d - 1), d * d, d * d + 1}:
            assert required_shells(K) ** 2 <= 43 ** 2 * K
            checks += 1
    return checks


def run_combinatorics():
    tested = [degree_census(a, L) for a in (0, 1) for L in range(2, 13)]
    subsets = sum(c for c, _ in tested)
    shells = sum(o for _, o in tested)
    print("degree triples and mode classes: cutoffs 2..12, both models")
    print(f"subset inequality checks={subsets}")
    print(f"shell orbit counts={shells} (R=1..4)")
    print(f"incidence dimension checks={incidence_checks()}")
    print(f"split ratio checks={split_checks()} (j=3..2000)")
    print(f"rounding checks={rounding_checks()} (d=1..1000)")
    print("C1 PASS")


# ---------------------------------------------------------------------------
# C2: Jacobian ranks of the a = 1, L = 2 projected cubic modulo a prime
# ---------------------------------------------------------------------------

def rank_mod(rows, p):
    """Rank of an integer matrix over the field with p elements."""
    pivots = {}
    for row in rows:
        v = [x % p for x in row]
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in pivots:
                inv = pow(x, -1, p)
                pivots[i] = [y * inv % p for y in v]
                break
            v = [(y - x * z) % p for y, z in zip(v, pivots[i])]
    return len(pivots)


def apply(A, x):
    return [sum(t * u for t, u in zip(row, x)) for row in A]


def dot(x, y):
    return sum(t * u for t, u in zip(x, y))


def unpack(v):
    """Column of length 8: a dipole in H_1 and a traceless symmetric matrix in H_2."""
    a, b, c, d, e = v[3:]
    return v[:3], ((a, c, d), (c, b, e), (d, e, -a - b))


def cubic(v, w, u, mode):
    """mode 0: the 112 form x^T Y z; mode 1: the 222 form tr(Y1 Y2 Y3)."""
    x, A = unpack(v)
    y, B = unpack(w)
    _, C = unpack(u)
    if mode == 0:
        return dot(x, apply(C, y))
    return sum(dot(row, apply(B, col)) for row, col in zip(A, C))


def low_band(S, K, p=1000003, seed=7291):
    """Jacobian of the pooled no-scalar L = 2 cubic on S shells and K components.

    Rows: one per independent cubic coordinate (x_i^T Y_r x_l with i <= l, and
    tr(Y_i Y_l Y_r) with i <= l <= r), repeated slots included.
    Columns: 8 coordinates per shell and component.
    """
    rng = Random(seed)
    X = [[[rng.randrange(p) for _ in range(8)] for _ in range(S)] for _ in range(K)]
    I = [[int(u == v) for v in range(8)] for u in range(8)]
    jac = []
    for mode in range(2):
        for i, j in multisets(range(S), 2):
            for r in range(j if mode else 0, S):
                row = [0] * (8 * S * K)
                for k in range(K):
                    args = [X[k][s] for s in (i, j, r)]
                    for t, s in enumerate((i, j, r)):
                        for h in range(8):
                            vals = args.copy()
                            vals[t] = I[h]
                            row[(k * S + s) * 8 + h] += cubic(*vals, mode)
                jac.append(row)
    return len(jac), rank_mod(jac, p), K * (8 * S - 3)


def run_jacobian():
    assert rank_mod([[2, 4], [3, 6], [0, 0]], 101) == 1
    assert rank_mod([[1, 2], [2, 3], [1, 2]], 101) == 2
    length, rank, target = low_band(4, 2)
    assert length == comb(5, 2) * 4 + comb(6, 3)
    # One extra traceless symmetric infinitesimal change per component.
    assert rank == target - 2
    print(f"L=2 a=1 S=4 K=2 cubic only rank={rank} orbit bound={target} defect=2")
    for S, K in [(5, 1), (5, 2), (6, 3)]:
        length, rank, target = low_band(S, K)
        assert length == comb(S + 1, 2) * S + comb(S + 2, 3)
        assert rank == target
        print(f"L=2 a=1 S={S} K={K} rows={length} rank mod 1000003={rank} expected={target}")
    print("C2 PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required; do not run with python -O.")
    modes = {"combinatorics": run_combinatorics, "jacobian": run_jacobian}
    if len(sys.argv) != 2 or sys.argv[1] not in modes:
        raise SystemExit("usage: verify_census.py combinatorics|jacobian")
    modes[sys.argv[1]]()
