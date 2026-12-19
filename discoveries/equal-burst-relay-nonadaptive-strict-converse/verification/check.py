"""Support the analytic proof with exact algebra, entropy and time-index checks."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
import json


def require(predicate):
    if not predicate:
        raise ArithmeticError("certificate failed")


def entropy_weight(values):
    # For four equiprobable atoms this is 2^(4H). No floating point logs.
    return Fraction(4**4, prod(c**c for c in Counter(values).values()))


def local_census():
    # All binary prefix, erased block and suffix functions on four atoms.
    # A may be ANY Boolean function of (prefix,suffix), including nonlinear.
    functions = list(product(range(2), repeat=4))
    cases = strict = 0
    for prefix, erased, suffix in product(functions, repeat=3):
        full = list(zip(prefix, erased))
        upper = 2**4 * entropy_weight(full) / entropy_weight(zip(full, suffix))
        for f in functions:
            target = [f[2*x+y] for x, y in zip(prefix, suffix)]
            drop = (entropy_weight(zip(prefix, target)) * entropy_weight(full)
                    / entropy_weight(prefix) / entropy_weight(zip(full, target)))
            require(1 <= drop <= upper)
            cases += 1
            strict += drop < upper
    # Without functional recovery the inequality can fail: target=erased
    # and suffix independent of the erased bit, prefix constant.
    e, z = [0, 0, 1, 1], [0, 1, 0, 1]
    require(entropy_weight(e) > 16 * entropy_weight(e) / entropy_weight(zip(e, z)))
    return dict(cases=cases, strict=strict)


def indices(b, p, q, t):
    T = (p+1)*b + q
    L = T - 2*b
    u = t + p*b
    deadline = (u-L-1) + T
    require(t <= u-L and deadline == u+2*b-1)
    # Explicit received positions, excluding the b initial constant Z slots.
    drops = Counter()
    capacity = 0
    for i in range(p):
        a = t + i*b
        before, after = set(range(a)), set(range(a+b, u+b))
        for offset in (0, b):
            physical = set(range(offset, u+b+offset))
            physical.difference_update(range(a+offset, a+b+offset))
            require({j-offset for j in physical} == before | after)
        capacity += 2*len(after)
        drops[a] += 1
        drops[a+b] -= 1
    require(dict((j, v) for j, v in drops.items() if v) == {t: 1, u: -1})
    require(capacity == b*p*(p+1))
    require(2*u-2*t-L == (p+1)*b-q)
    return capacity


def boundary(p, N):
    # Coefficients of D_(jb) from the unaveraged inequalities.
    coeff = Counter()
    for t in range(N):
        coeff[t+p] += 1
        coeff[t] -= 1
        for j in range(1, p+1):
            coeff[t+p+1] += 1
            coeff[t+j] -= 1
    require(sum(coeff.values()) == 0)
    require(sum(max(0, x) for x in coeff.values()) <= p+p*(p+1)//2)


def gap_numerator(b, p, q):
    return (p*b+q)*(b*(p+1)**2-q) - (p+1)*b*p*((p+1)*b+q) - q*(b-q)


def main():
    # The gap identity has degrees <= (2,3,2) separately in (b,p,q).
    # Tensor interpolation certifies the cleared identity universally.
    for args in product(range(3), range(4), range(3)):
        require(gap_numerator(*args) == 0)
    checks = gaps = 0
    examples = {}
    for p in range(1, 13):
        for N in range(1, 3*p+4):
            boundary(p, N)
        for b in range(2, 17):
            for q in range(b):
                T = (p+1)*b + q
                for t in (0, 1, b, (p+1)*b):
                    cap = indices(b, p, q, t)
                    checks += 1
                bound = Fraction(cap, cap + (p+1)*b - q)
                gap = Fraction(T-b, T) - bound
                require(gap == Fraction(q*(b-q), T*(b*(p+1)**2-q)))
                require((gap > 0) == (q > 0))
                gaps += int(gap > 0)
                if (b,T) in {(2,5), (2,7), (4,17), (4,21), (6,20), (2,6)}:
                    examples[f"{b},{T}"] = dict(bound=str(bound), gap=str(gap))
    out = dict(binary_census=local_census(), degree_grid=[3,4,3],
               index_checks=checks, positive_gaps=gaps, examples=examples)
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
