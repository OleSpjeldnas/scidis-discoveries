"""Exhaustive interval certificate for the scalar inequality in the second proof
of Theorem T1 (q = 2, 2 <= p < infinity).

Python 3 standard library only (decimal). Run with assertions enabled:
    python3 verification/verify_q2_boxes.py

Note: This script verifies the finite closed rectangle 1/32 <= z <= 1/2,
2^{-40} <= b <= 1/2 using 5,792 directed-rounding dyadic boxes. The tiny tail
0 < b <= 2^{-40} and the region 0 < z <= 1/18 are proved analytically in paper.md.
"""
from decimal import Decimal as D, getcontext
from functools import lru_cache

getcontext().prec = 58
# All coordinates used as endpoints are exact dyadics with <= 50 fractional
# binary places. Logs and exponentials are correctly rounded before stepping
# outwards by one decimal ulp. Multiplications and divisions below have
# positive operands except where signs are specified.


def lo(x):
    return x.next_minus()


def hi(x):
    return x.next_plus()


one = D(1)
half = one / 2


@lru_cache(None)
def parameters(z):
    # v lower, k lower. k = 1/4 + 9 z^2 / ((2 + 2z)(2 + 3z)).
    k = lo(half / 2 + lo(lo(lo(9 * z) * z) / hi((2 + 2 * z) * hi(2 + hi(3 * z)))))
    return lo(lo(one / 3) + 2 * z), k


@lru_cache(120000)
def defect(z, x):
    # Lower bound for 1 - [(1 - x)(1 + k*x/(1 - k))^((1 - k)/k)]^v
    # via log, using a lower k since the bracket decreases with k.
    v, k = parameters(z)
    u = hi(1 - k)
    y = hi((1 - x).ln())
    w = hi(hi(1 + hi(hi(k * x) / lo(1 - k))).ln())
    h = hi(y + hi(hi(u / k) * w))
    assert h < 0
    return lo(1 - hi(hi(v * h).exp()))


@lru_cache(None)
def surplus(z):
    if z == half:
        return D(0)
    return lo(lo(lo((1 - z) * lo(D(4).ln())).exp()) - 2)


@lru_cache(120000)
def rhs(z, b):
    # ab <= b*(1 - b) with b the upper endpoint, exponent taken lower.
    base = hi(b * (1 - b))
    e = lo(lo(D(2) / 3) + z)
    return hi(hi(e * hi(base.ln())).exp())


def weighted(z, X, Y):
    # Lower weighted geometric mean (X/z)^z (Y/(1 - z))^(1 - z).
    a = lo(lo(X / z).ln())
    b = lo(lo(Y / (1 - z)).ln())
    return lo(lo(lo(a * z) + lo(b * (1 - z))).exp())


def certify(z, w, b, c):
    # Box [z, w] x [b, c].
    A = defect(z, b)
    B = defect(z, 1 - c)
    d = min(D("0.65"), D("1.7") * (1 - z - w))
    first = lo(lo(lo(lo(1 - d) * A) * B).sqrt())
    C = surplus(w)
    if C > 0:
        X = lo(A * d)
        second = lo(min(weighted(z, X, C), weighted(w, X, C)) / 2)
    else:
        second = D(0)
    return lo(first + second) > hi(hi(D(793) / 525) * rhs(z, c))


def verify():
    total = 0
    for j in range(2, 41):
        b0 = one / (2 ** j)
        boxes = [(one / 32, half, b0, 2 * b0, 5, j)]
        while boxes:
            z, w, b, c, i, k = boxes.pop()
            if certify(z, w, b, c):
                total += 1
                continue
            assert max(i, k) < 50, (z, w, b, c)
            if 3 * (w - z) > (c - b) / c:
                m = (z + w) / 2
                boxes.extend([(z, m, b, c, i + 1, k), (m, w, b, c, i + 1, k)])
            else:
                m = (b + c) / 2
                boxes.extend([(z, w, b, m, i, k + 1), (z, w, m, c, i, k + 1)])
    assert total == 5792, f"unexpected box count: {total}"
    print(f"Verified boxes {total}")


if __name__ == "__main__":
    verify()
