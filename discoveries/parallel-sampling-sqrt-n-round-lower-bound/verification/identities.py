"""Finite exact checks of the algebraic identities used in the proofs.

Small cutoffs are intentional so that both killed and surviving rows occur.
These checks verify finite algebraic and combinatorial identities only; they
do not prove the asymptotic tail bounds or the main theorems.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random


def subsets(s):
    s = sorted(s)
    for k in range(len(s) + 1):
        yield from map(frozenset, combinations(s, k))


def check_projection():
    # A polynomial is represented by its monomial support sets and coefficients.
    def delta(zs, z):
        if len(zs) == 1:
            return {frozenset(): 1}
        mode = frozenset(i for i in J if 2 * sum(i in u for u in zs) > len(zs))
        p = defaultdict(int)
        if z == mode:
            p[frozenset()] = 1
            for v in zs - {z}:
                for t, w in delta(zs, v).items():
                    p[t] -= w
        else:
            i = min(z ^ mode)
            group = {u for u in zs if (i in u) == (i in z)}
            assert 2 * len(group) <= len(zs)
            for t, w in delta(group, z).items():
                if i in z:
                    p[t | {i}] += w
                else:
                    p[t] += w
                    p[t | {i}] -= w
        return {t: w for t, w in p.items() if w}

    rand = Random(8164)
    I = frozenset(range(9))
    J = frozenset(range(3))
    cases = 0
    for _ in range(80):
        near = []
        far = []
        for j in range(8):
            D = frozenset(rand.sample(range(9), rand.randint(0, 2) if j < 6 else 5))
            A = frozenset(i for i in I - D if rand.randrange(3) == 0)
            (near if j < 6 else far).append((A, D, rand.randint(-7, 7)))

        def g(Y):
            return sum(w for A, D, w in near + far if A <= Y and D.isdisjoint(Y))

        coeff = defaultdict(int)
        rep = {}
        for A, D, w in near:
            for T in subsets(D):
                coeff[A | T] += w * (-1) ** len(T)
                rep[(A | T) & J] = A
        total = 0
        for z, A in rep.items():
            p = delta(set(rep), z)
            k = max(map(len, p))
            for u in rep:
                assert sum(w for S, w in p.items() if S <= u) == int(z == u)
            Z = set(I)
            for i in rand.sample(range(9), 9):
                if i not in A and all(len((Z - {i}) & D) > k for _, D, _ in far):
                    Z.remove(i)
            Z = frozenset(Z)
            radius = max(len(U - A) for U in coeff if U & J == z)

            def projected(L):
                return sum(
                    w * (-1) ** len(B) * g(L - B)
                    for S, w in p.items()
                    if S <= L
                    for B in subsets(S)
                )

            value = sum(
                (-1) ** len(T - V) * projected(Z | V)
                for T in subsets(I - Z)
                if len(T) <= radius
                for V in subsets(T)
            )
            assert value == sum(w for U, w in coeff.items() if U & J == z)
            total += value
            cases += 1
        assert total == g(I)
    return cases


def check_sweep():
    cube = tuple(map(frozenset, subsets({0, 1, 2})))
    weights = {x: 8 if len(x) in (0, 3) else 1 for x in cube}
    pi = {x: F(v, sum(weights.values())) for x, v in weights.items()}
    rho = F(1, 10)

    # A long term requires bits 0 and 1 equal to one. Short terms are singletons.
    def g(x):
        return 4 * int({0, 1} <= x) + 3 * int(1 in x) - 2 * int(2 in x)

    law = {(x, y, False): pi[x] * pi[y] for x, y in product(cube, repeat=2)}
    for i in range(3):
        nxt = defaultdict(F)
        for (x, y, killed), mass in law.items():
            x0, x1, y0, y1 = x - {i}, x | {i}, y - {i}, y | {i}
            px = (pi[x1] / (pi[x0] + pi[x1]) - rho) / (1 - 2 * rho)
            py = (pi[y1] / (pi[y0] + pi[y1]) - rho) / (1 - 2 * rho)
            assert min(px, 1 - px, py, 1 - py) >= 0
            nxt[x0, y0, killed or i in (0, 1)] += mass * rho
            nxt[x1, y1, killed] += mass * rho
            for xx, a in ((x0, 1 - px), (x1, px)):
                for yy, b in ((y0, 1 - py), (y1, py)):
                    nxt[xx, yy, killed] += mass * (1 - 2 * rho) * a * b
        law = nxt
        for j in (0, 1):
            for x in cube:
                assert sum(m for state, m in law.items() if state[j] == x) == pi[x]
    assert sum(m for (x, y, k), m in law.items() if k) == 1 - (1 - rho) ** 2
    for (x, y, killed), m in law.items():
        if killed and m:
            assert g(y) - g(x) == sum(g(x ^ {i}) - g(x) for i in (x ^ y) & {1, 2})
    return len(law)


def check_graph():
    count = 0
    t, R = 2, 1
    for a in range(4):
        for seq in product((-1, 1, 2, 3, 5, 7, 10), repeat=4 - a):
            ordered = sorted(seq)
            b = max([j for j, w in enumerate(ordered, 1) if w <= t * (a + j - 1) + R] + [0])
            valid = []
            for B in subsets(range(len(seq))):
                if any(seq[i] > t * (a + len(B) - 1) + R for i in B):
                    continue
                rest = sorted(v for i, v in enumerate(seq) if i not in B)
                if all(v > t * (a + len(B) + j - 1) + R for j, v in enumerate(rest, 1)):
                    valid.append(B)
            assert len(valid) == 1 and len(valid[0]) == b
            count += 1
    # N_j times the extra clique factor equals r_h / M, taking M=1.
    rho = F(1, 10)
    for d, k, a in product(range(5), range(6), range(5)):
        for h in range(k + 1):
            r = comb(k, h) * rho**h * (1 - rho) ** (k - h)
            expected = F(2) ** (d - k - t * a) * comb(k, h)
            adjusted = F(2) ** (k - d) * rho**h * (1 - rho) ** (k - h)
            assert expected * adjusted * 2 ** (t * a) == r

    # Missed-top-weight inequality before beta factors.
    def W(w):
        val = 2 ** (t * comb(len(w), 2))
        for x in w:
            val *= x
        return val

    for weights in product((1, 3, 5), repeat=5):
        w = sorted(weights, reverse=True)
        for A in subsets(range(len(w))):
            a = len(A)
            j = a - len(A & set(range(a)))
            lhs = W([w[i] for i in A]) * W(w[:a]) * 2 ** (t * j * j)
            assert lhs <= W(w[: a - j]) * W(w[: a + j])
    return count


def check_inverse():
    I = frozenset(range(3))
    cube = list(subsets(I))

    def channel(b, vec):
        return {
            y: sum(p * b ** len(x ^ y) * (1 - b) ** (3 - len(x ^ y)) for x, p in vec.items())
            for y in cube
        }

    # Inverse is the same polynomial matrix at signed rate -b/(1-2b).
    xi = {frozenset(): F(1, 3), frozenset({1, 2}): F(2, 3)}
    tau = channel(F(1, 4), xi)
    count = 0
    for z in [F(1, 2), F(1, 3), F(1, 100)]:
        theta = z / 2
        b = F(1, 2) - z
        nu = channel(F(1, 2) - theta, xi)
        assert nu == channel(b, tau)
        for T in cube:
            for S in subsets(T):
                edited = defaultdict(F)
                for x, mass in nu.items():
                    edited[(x - T) | S] += mass
                preimage = channel(-b / (1 - 2 * b), edited)
                assert all(abs(preimage[x]) <= tau[x] / theta ** len(T) for x in cube)
                assert channel(b, preimage) == {x: edited[x] for x in cube}
                count += 1
    return count


def check_entropy_and_constants():
    # Exact rational certificate that H_2(1/16) < 1/2:
    # 2^{16 H_2(1/16)} = 16^1 * (16/15)^15 < 2^8 iff 16^16 < 2^8 * 15^15.
    assert 16**16 < (2**8) * (15**15)
    # Also check the exact block-union parameter inequalities used in the graph bound:
    # e * p * t / M <= 500 * e / 10^8 < 1/2, using e < 3.
    assert F(500 * 3, 10**8) < F(1, 2)
    # And (e * p / M) * (R + H_0 + 3 + t) <= (5 * 3 / 10^8) * 244 < 2^{-8}.
    assert F(5 * 3 * 244, 10**8) < F(1, 256)
    # Weak-bias variant: factor 10 instead of 5.
    assert F(10 * 3 * 244, 10**8) < F(1, 256)
    # Hamming separation margin checks: 32/1000 < 1/12 and 4/1000 < 1/12.
    assert F(32, 1000) < F(1, 12)
    assert F(4, 1000) < F(1, 12)
    # Flip rates lie strictly below target radii: 1/100 < 1/32 < 1/16.
    assert F(1, 100) < F(1, 32) < F(1, 16)
    return 1


def check_schur_complement():
    # Exact 2x2 Gaussian conditional identity under lower-triangular whitening.
    # Joint mean (v, w) and symmetric covariance [[X, Y], [Y, Z]]:
    v, w = F(1, 100), F(-1, 200)
    X, Y, Z = F(101, 100), F(1, 50), F(99, 100)
    y = F(7, 3)
    mu_c = w + Y * (1 / X) * (y - v)
    sig_c = Z - Y * (1 / X) * Y
    # Check joint quadratic form splits into marginal(y) + conditional(z2 | y).
    for z2 in (F(-2, 5), F(0), F(3, 7)):
        dy, dz = y - v, z2 - w
        det = X * Z - Y * Y
        quad_joint = (Z * dy * dy - 2 * Y * dy * dz + X * dz * dz) / det
        quad_split = dy * dy / X + (z2 - mu_c) ** 2 / sig_c
        assert quad_joint == quad_split
    return 1


if __name__ == "__main__":
    p_cnt = check_projection()
    s_cnt = check_sweep()
    g_cnt = check_graph()
    i_cnt = check_inverse()
    e_cnt = check_entropy_and_constants()
    c_cnt = check_schur_complement()
    assert (p_cnt, s_cnt, g_cnt, i_cnt, e_cnt, c_cnt) == (394, 92, 2800, 81, 1, 1)
    print("PASS: projection=394 sweep=92 graph=2800 inverse=81 constants=1 schur=1")
