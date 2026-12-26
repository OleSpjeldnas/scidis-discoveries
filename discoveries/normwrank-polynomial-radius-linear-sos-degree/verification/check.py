"""Exact supporting checks. See paper.md for the general proof."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import comb, factorial, prod, isqrt

C = F(94, 100)


def constants():
    delta = F(1, 10**16)
    assert 1 + F(204**2 * 2, 10**9) < F(101, 100)
    assert 1 - C*F(101, 100) >= F(1, 20)
    assert 4*C*F(101, 100) < 4
    assert 3*(36+F(101, 100))*20 < 10000 and 3*36*4 < 10000
    assert 3*F(1, 100)**2 < F(1, 100)
    assert 12*64*delta / (1-64*delta) < F(1, 16)
    assert 2*C*(1-5*delta) - (F(3, 2)+delta+F(1, 8)) > F(1, 5)
    assert F(1, 20)/5 - 2*F(1, 20)**2 == F(1, 200)
    assert delta*(1+16*3+8) < F(1, 200)
    assert 6*10000 <= 10**6 and F(1, 100)+10**6*(10**9*delta)**2 < F(1, 4)


def jacobi():
    # Monic recurrence in y, evaluated at 0 and i after dividing out i^j.
    L = 10**11
    for t in (0, 1):
        prev, cur, norm, total = 0, 1, F(1), F(1)
        for j in range(128):
            m = j//2
            b2 = (0, F(1, 10000), L)[j] if j < 3 else L**2*m*(m if j % 2 else m-1)
            prev, cur = cur, t*cur + b2*prev
            if j:
                norm *= b2
                if j % 2 == 0:
                    total += prev**2/norm
                    assert total <= F(101, 100)


K = 10**9


def kernel(d, s, balanced=True):
    # Squared monic values divided by squared norms, at i and zero.
    ell = [K * (1 + isqrt(d*m-1)) / s for m in range(1, d+2)]
    b = [0, s*s/10000, ell[0]/s if balanced else ell[0]]
    for left, right in zip(ell, ell[1:]):
        b.extend([left**2, left*right])
    b.append(ell[-1]**2)
    ratio = term = zero = total = origin = F(1)
    for j in range(1, 2*d+1):
        ratio = 1 + b[j-1]/ratio
        term *= ratio**2/b[j]
        if j % 2 == 0:
            zero *= b[j-1]/b[j]
            origin += zero
            total += term
    assert origin <= total
    for j in range(d+1):
        assert max(b[1:2*j+4]) <= 4*K*K*d*(j+1)/s**2
    return total


def convolution(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def advance(prev, cur):
    out = [0] + [2*x for x in cur]
    for i, x in enumerate(prev):
        out[i] -= x
    return cur, out


def trace_checks():
    # Compare coefficients in x at R=1. Scaling x by R gives general R.
    a, t, b, u = [1], [0, 1], [0], [1]
    for k in range(1, 102):
        odd = k % 2
        assert not any(t[1-odd::2]+u[odd::2])
        p = [0]*odd + t[odd::2]
        g = u[1-odd::2]
        lhs = convolution(p, p)
        rhs = convolution([0, 1, -1], convolution(g, g))
        lhs[odd] -= 1
        assert lhs == [-v for v in rhs]
        for D in (F(1, 10), 4, 9, 100, 625, 2500):
            value = sum(c*(-F(4)/D)**j for j, c in enumerate(t[odd::2]))
            if odd:
                assert abs(value) >= k
            else:
                assert abs(value) >= 1+2*F(k*k)/D
        a, t = advance(a, t)
        b, u = advance(b, u)
    for n in (4, 17, 100, 10**6):
        for D in (F(1, 10), F(isqrt(n)), F(n, 2), F(n)):
            k = 1+2*isqrt(int(D**2/n))
            assert (n-n//2)*k*k > D**2/16


def uniform_checks():
    assert 101/(1-F(4, K)) < 102
    assert 1+F(2*102**2, K) < F(101, 100)
    assert F(1, 100)+40000*F(K, 10**16)**2 < F(1, 4)
    for d, s in product((1, 2, 7, 32, 127), (F(1), F(2, 3), F(1, 1000), F(1, K))):
        assert kernel(d, s) <= F(101, 100)
    assert kernel(32, F(1, K), False) > F(101, 100)
    trace_checks()


def falling(m, b):
    return prod(m-j for j in range(b))


def assignments(parts):
    # -1 = empty, 2i and 2i+1 are U_i and V_i.
    for labels in product(range(-1, 4), repeat=len(parts)):
        used = [a for a in labels if a >= 0]
        if len(set(used)) == len(used) and all(
                a >= 0 or size % 2 == 0 for a, size in zip(labels, parts)):
            yield labels


def square(parts, labels, x):
    # Entry model with arbitrary row-dependent coefficients and both
    # constant and positive powers of squared lengths at even blocks.
    f, w = 1 + 3*x[0] - 2*x[1], 1
    for pos, (b, a) in enumerate(zip(parts, labels)):
        if a < 0:
            continue
        q = x[a//2] + 1-a%2
        if b % 2:
            w *= q
            f *= a+2
        f += (pos+1)*(a+3)*sum(q**j for j in range(1, b//2+1))
    return f*f*w


def census(parts, perturb):
    # Point mass at x=(2,3). Test the identity of forms, not positivity
    # for this auxiliary measure. Three entries: plain, x_0, x_1.
    x = (2, 3)
    plain, grouped = [0]*3, [F(0)]*3
    count = 0
    for labels in assignments(parts):
        count += 1
        h = labels.count(-1)
        v = falling(-3, h)*square(parts, labels, x)
        for j, weight in enumerate((1, *x)):
            plain[j] += v*weight
        choices = []
        for i in range(2):
            blocks = [(b, a) for b, a in zip(parts, labels) if a >= 0 and a//2 == i]
            options = [(x[i], 0, F(1))]
            if not blocks:
                options.extend([(-1, 1, C), (0, 1, C)])
            elif len(blocks) == 1 and blocks[0][0] % 2 == 0:
                options.append((blocks[0][1] % 2 - 1, 0, -C))
            choices.append(options)
        for (y, l, u), (z, m, v) in product(*choices):
            b = h-l-m
            if b < 0:
                continue
            injections = 1 if perturb else factorial(h)//factorial(b)
            val = injections*falling(-3, b)*u*v*square(parts, labels, (y, z))
            for j, weight in enumerate((1, y, z)):
                grouped[j] += val*weight
    return count, plain == grouped


def main():
    if not __debug__:
        raise RuntimeError("checks require assertions")
    constants()
    jacobi()
    uniform_checks()
    total = cases = detected = 0
    for k in range(7):
        for parts in combinations_with_replacement(range(1, 7), k):
            if sum(parts) > 6:
                continue
            n, ok = census(parts, False)
            assert ok, parts
            cases += 1
            total += n
            detected += not census(parts, True)[1]
    assert detected and total
    report = dict(uniform_kernels=20, chebyshev_identities=101,
                  block_profiles=cases, assignments=total, missing_injections_detected=detected,
                  jacobi_points=2, max_even_index=126, constants="passed")
    assert report == {"assignments": 651, "block_profiles": 30, "chebyshev_identities": 101, "constants": "passed", "jacobi_points": 2, "max_even_index": 126, "missing_injections_detected": 5, "uniform_kernels": 20}
    print("CHECKS PASSED")


if __name__ == "__main__":
    main()
