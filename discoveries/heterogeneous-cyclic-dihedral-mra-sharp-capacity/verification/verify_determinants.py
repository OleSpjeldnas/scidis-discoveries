"""Exact check of the six 36x36 block-convolution determinants (claim C1).

For each reduced residue r0 in {0, ..., 5} the script builds the matrix (7) of
the paper with the away vectors (6), evaluates it at X = 2, Y = 3 and computes
its determinant exactly in two independent ways:

  * fraction-free (Bareiss) elimination over the integers with row pivoting,
    asserting that every division is exact;
  * Gaussian elimination over the rationals (fractions.Fraction).

Both values must equal the integer printed in the paper. A nonzero value at
one integer point shows that det M_{r0}(X, Y), a polynomial in Z[X, Y], is not
the zero polynomial, so M_{r0} is invertible over Q(X, Y). As a control the
script also checks that every determinant vanishes at X = Y = 1, which shows
that the carry shifts X^h and Y^h are essential.

Standard library only. Run from the discovery directory:
    python3 verification/verify_determinants.py
"""
from fractions import Fraction

# Away vectors (6), indexed by offset 0..5, in role order ij, ik, ji, jk, ki, kj.
AWAY = {
    "ij": (2, 2, 1, 2, 1, 2),
    "ik": (1, 2, 2, 1, 1, 1),
    "ji": (1, 1, 1, 1, 2, 1),
    "jk": (1, 2, 2, 2, 1, 1),
    "ki": (1, 2, 1, 2, 2, 1),
    "kj": (1, 1, 2, 1, 1, 1),
}

EXPECTED = {
    0: 387522257002640179200,
    1: 2105730963483918336,
    2: -41350754929213440,
    3: -772252222095360,
    4: -58092567920640,
    5: 4247011721216,
}


def matrix(r0, X, Y):
    """Rows (x, y) ordered by x then y; six column groups of six offsets.

    Column groups, in order:  A e_y | A Y^h e_z | B e_x | B X^h e_z |
    C Y^h e_x | C X^h e_y, with z = (r0 - x - y) mod 6 and
    h = (x + y + z - r0) / 6, A = ij[y] ik[z], B = ji[x] jk[z],
    C = ki[x] kj[y].
    """
    rows = []
    for x in range(6):
        for y in range(6):
            z = (r0 - x - y) % 6
            h, rem = divmod(x + y + z - r0, 6)
            assert rem == 0 and 0 <= h <= 2
            a = AWAY["ij"][y] * AWAY["ik"][z]
            b = AWAY["ji"][x] * AWAY["jk"][z]
            c = AWAY["ki"][x] * AWAY["kj"][y]
            row = [0] * 36
            row[0 + y] += a
            row[6 + z] += a * Y**h
            row[12 + x] += b
            row[18 + z] += b * X**h
            row[24 + x] += c * Y**h
            row[30 + y] += c * X**h
            rows.append(row)
    return rows


def det_bareiss(m):
    """Fraction-free elimination with row pivoting; every division is exact."""
    a = [row[:] for row in m]
    n = len(a)
    previous, sign = 1, 1
    for j in range(n - 1):
        pivot_row = next((k for k in range(j, n) if a[k][j] != 0), None)
        if pivot_row is None:
            return 0
        if pivot_row != j:
            a[j], a[pivot_row] = a[pivot_row], a[j]
            sign = -sign
        pivot = a[j][j]
        for u in range(j + 1, n):
            for v in range(j + 1, n):
                value, rem = divmod(pivot * a[u][v] - a[u][j] * a[j][v], previous)
                assert rem == 0, "Bareiss division was not exact"
                a[u][v] = value
        previous = pivot
    return sign * a[-1][-1]


def det_fraction(m):
    """Plain Gaussian elimination over Q."""
    a = [[Fraction(v) for v in row] for row in m]
    n = len(a)
    det = Fraction(1)
    for j in range(n):
        pivot_row = next((k for k in range(j, n) if a[k][j] != 0), None)
        if pivot_row is None:
            return Fraction(0)
        if pivot_row != j:
            a[j], a[pivot_row] = a[pivot_row], a[j]
            det = -det
        pivot = a[j][j]
        det *= pivot
        for u in range(j + 1, n):
            factor = a[u][j] / pivot
            if factor:
                for v in range(j, n):
                    a[u][v] -= factor * a[j][v]
    return det


def check_reduction():
    """Every system (r, nu) reduces to M_{r0} with r0 = (r - nu) mod 6.

    In the paper a system is fixed by w and the sign pattern; it enters only
    through r = wp - 6 floor(wp/6) in {0..5} and the number nu in {0..3} of
    nonnegative blocks. Its carry is h = (x + y + z + nu - r)/6 with
    z = (r - nu - x - y) mod 6. We check that z agrees with the reduced system,
    that 0 <= h <= 3, and that h - h0 is the same constant for all 36 rows,
    so the actual matrix is M_{r0} times a diagonal matrix of monomials.
    """
    count = 0
    for r in range(6):
        for nu in range(4):
            r0 = (r - nu) % 6
            shifts = set()
            for x in range(6):
                for y in range(6):
                    z = (r - nu - x - y) % 6
                    assert z == (r0 - x - y) % 6
                    h, rem = divmod(x + y + z + nu - r, 6)
                    assert rem == 0 and 0 <= h <= 3
                    h0 = (x + y + z - r0) // 6
                    shifts.add(h - h0)
            assert len(shifts) == 1
            count += 1
    return count


def main():
    systems = check_reduction()
    print(f"{systems} sign/residue systems reduce to the six matrices M_r0")
    for r0 in range(6):
        m = matrix(r0, 2, 3)
        d1 = det_bareiss(m)
        d2 = det_fraction(m)
        assert d2.denominator == 1 and d2.numerator == d1, (r0, d1, d2)
        assert d1 == EXPECTED[r0], (r0, d1, EXPECTED[r0])
        assert d1 != 0
        control = det_bareiss(matrix(r0, 1, 1))
        assert control == 0, (r0, control)
        print(f"r0={r0} det(X=2,Y=3)={d1} det(X=1,Y=1)=0")
    print("All six 36x36 determinants match the stated nonzero values exactly.")


if __name__ == "__main__":
    main()
