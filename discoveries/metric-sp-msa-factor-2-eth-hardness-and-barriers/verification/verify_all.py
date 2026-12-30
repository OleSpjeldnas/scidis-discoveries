"""Finite checks for the three theorems. Run with assertions enabled."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from random import Random

if not __debug__:
    raise RuntimeError("Assertions required")


def edges(k):
    return list(combinations(range(k), 2))


def verify_metric(d):
    for i, j, k in product(range(len(d)), repeat=3):
        assert d[i][j] > 0 if i != j else d[i][j] == 0
        assert d[i][j] == d[j][i] <= d[i][k] + d[k][j]


def dp(S, d):
    k = len(S)
    E = edges(k)

    @cache
    def val(x):
        if not any(x):
            return 0
        ans = float("inf")
        for b in product(*[range(1 + (t > 0)) for t in x]):
            if not any(b):
                continue
            p = tuple(t - a for t, a in zip(x, b))
            c = [s[t] if a else -1 for s, t, a in zip(S, p, b)]
            ans = min(ans, val(p) + sum(d[c[i]][c[j]] for i, j in E))
        return ans

    return val(tuple(map(len, S)))


def four_cycles():
    rng = Random(517)

    def actual(m):
        b = 4 * m**4 + 1
        return [sum(b**j * x ** (j + 1) for j in range(4)) for x in range(1, m + 1)]

    def unique_sums(P):
        sums = Counter(sum(t) for t in combinations_with_replacement(P, 4))
        return max(sums.values()) == 1

    for m in (4, 8, 12, 20, 30):
        assert unique_sums(actual(m))
    assert not unique_sums(range(8))

    def graph(k, P, R):
        return {
            (i, j): {P[j * 2 + b] - P[i * 2 + a]: (a, b) for a, b in R[i, j]}
            for i, j in edges(k)
        }

    def cycles(k, P):
        R = {e: list(product(range(2), repeat=2)) for e in edges(k)}
        G = graph(k, P, R)
        c = bad = 0
        for i, j, l, h in __import__("itertools").permutations(range(k), 4):
            V = [i, j, l, h, i]
            W = [
                [
                    (P[y * 2 + b] - P[x * 2 + a], a, b)
                    for a, b in R[min(x, y), max(x, y)]
                ]
                for x, y in zip(V, V[1:])
            ]
            for w in product(*W):
                if sum(t[0] for t in w):
                    continue
                c += 1
                if any(w[t - 1][2] != w[t][1] for t in range(4)):
                    bad += 1
        return c, bad

    assert cycles(6, actual(12)) == (360 * 16, 0)
    assert cycles(4, range(8))[1] > 0

    def best(k, R):
        return max(
            sum((x[i], x[j]) in R[i, j] for i, j in edges(k))
            for x in product(range(2), repeat=k)
        )

    def column(k, R, P, t):
        U = [i for i in range(k) if t[i] != None]
        r = len(U)
        G = graph(k, P, R)
        A = {i: {} for i in U}
        for i, j in combinations(U, 2):
            if (w := G[i, j].get(t[j] - t[i])) is not None:
                A[i][j], A[j][i] = w
        e = sum(map(len, A.values())) // 2
        # Count ordered closed walks via common neighbours, then count exact assignment successes on edges.
        trace = sum(
            len(A[i].keys() & A[j].keys()) ** 2 for i, j in product(U, repeat=2)
        )
        C = trace - 2 * sum(len(A[i]) ** 2 for i in U) + 2 * e
        good = 2 * sum(
            (a, b) in R[i, j]
            for i, j in combinations(U, 2)
            if j in A[i]
            for a in A[i].values()
            for b in A[j].values()
        )
        assert (2 * e) ** 4 <= trace * r**4 and trace <= C + 2 * r**3
        assert C <= good <= 2 * best(k, R) * r**2
        return e, C

    tested = nonempty = 0
    for k in range(4, 9):
        P = actual(2 * k)
        for trial in range(120):
            R = {
                e: [x for x in product(range(2), repeat=2) if rng.random() < 0.7]
                for e in edges(k)
            }
            t = [P[2 * i + rng.randrange(2)] for i in range(k)]
            for i in range(k):
                if rng.random() < 0.15:
                    t[i] = None
                elif i and rng.random() < 0.25 and t[i - 1] != None:
                    t[i] = t[i - 1] + P[2 * i] - P[2 * i - 1]
            if not any(t):
                continue
            e, c = column(k, R, P, t)
            tested += 1
            nonempty += c > 0
    assert nonempty > 0


def field_laws():
    for p in (5, 7):
        rows = range(p)
        labels = list(product(rows, repeat=2))

        def weight(i, S):
            return pow(prod(i - j for j in S if i != j), -1, p)

        def pair(i, j):
            return [
                (a, ((i * i * j * j - a[0] - a[1] * j - b * i) % p, b))
                for a in labels
                for b in rows
            ]

        for S in combinations(rows, 3):
            assert [sum(weight(i, S) * i**d for i in S) % p for d in range(3)] == [
                0,
                0,
                1,
            ]
            for T in combinations(set(rows) - set(S), 3):
                assert (
                    sum(
                        weight(i, S) * weight(j, T) * i * i * j * j
                        for i in S
                        for j in T
                    )
                    % p
                    == 1
                )
            i, j, k = S
            triples = []
            for a, b in pair(i, j):
                u = (i * i * k * k - a[0] - a[1] * k) % p
                z = (j * j * k * k - b[0] - b[1] * k) % p
                slope = (z - u) * pow(j - i, -1, p) % p
                triples.append((a, b, ((u - i * slope) % p, slope)))
            assert len(triples) == p**3
            for x, y in combinations(range(3), 2):
                marginal = Counter((f[x], f[y]) for f in triples)
                assert marginal == Counter(pair(S[x], S[y]))
                for index in (x, y):
                    assert Counter(f[index] for f in triples) == Counter(
                        {a: p for a in labels}
                    )


def clipping():
    def place(shifts, L):
        return [
            tuple(z + x if 1 <= z + x <= L else None for x in shifts)
            for z in range(1 - max(shifts), L - min(shifts) + 1)
        ]

    def project(A, I):
        return [tuple(c[i] for i in I) for c in A if any(c[i] != None for i in I)]

    def matrix(P, R, L, clip=True):
        k = len(P)
        M = max(map(max, P))
        S = [list(range(i * L, (i + 1) * L)) for i in range(k)]
        d = [
            [0 if i == j else 1 if max(i, j) == k * L else 2 for i in range(k * L + 1)]
            for j in range(k * L + 1)
        ]
        for i, j in edges(k):
            for a, b in R[i, j]:
                for t in range(M if clip else 0, L - M if clip else L):
                    u = t + P[j][b] - P[i][a]
                    if 0 <= u < L:
                        d[S[i][t]][S[j][u]] = d[S[j][u]][S[i][t]] = 1
        return S, d

    P = [[0, 5], [4, 1], [2, 3]]
    M = 5
    L = 14
    k = 3
    total = 0
    for mask in [(1, 1, 1), (1, 8, 1), (6, 6, 6), (15, 15, 15)]:
        R = {
            e: [
                (a, b) for a, b in product(range(2), repeat=2) if n & (1 << (2 * a + b))
            ]
            for e, n in zip(edges(k), mask)
        }
        S, d = matrix(P, R, L)
        for x in product(range(2), repeat=3):
            s = [P[i][a] for i, a in enumerate(x)]
            A = place(s, L)
            for i, j in edges(k):
                if (x[i], x[j]) not in R[i, j]:
                    continue
                B = project(A, [i, j])
                assert B == place([s[i], s[j]], L)
                assert (
                    sum(
                        d[S[i][t - 1] if t else -1][S[j][u - 1] if u else -1]
                        for t, u in B
                    )
                    == L + 2 * M
                )
                total += 1
        if mask in [(1, 1, 1), (1, 8, 1), (15, 15, 15), (6, 6, 6)]:
            verify_metric(d)
            D = [dp([S[i], S[j]], d) for i, j in edges(k)]
            O = dp(S, d)
            assert D == [L + 2 * M] * 3 and O >= sum(D)
            assert (
                O
                == {(1, 1, 1): 72, (1, 8, 1): 76, (6, 6, 6): 74, (15, 15, 15): 72}[mask]
            )
    S, d = matrix(P, R, L, False)
    assert min(dp([S[i], S[j]], d) for i, j in edges(k)) < L + 2 * M


def forests():
    for k in range(3, 7):
        shifts = {e: 2**i for i, e in enumerate(edges(k))}
        for length in range(3, k + 1):
            for cycle in permutations(range(k), length):
                assert (
                    sum(
                        (1 if i < j else -1) * shifts[min(i, j), max(i, j)]
                        for i, j in zip(cycle, cycle[1:] + cycle[:1])
                    )
                    != 0
                )
        L = 3 * max(shifts.values())
        lower = (k - 1) ** 2 * L
        D = sum(L + s for s in shifts.values())
        assert lower * k <= 2 * (k - 1) * D
        if k == 5:
            assert (L, lower, D) == (1536, 24576, 16383)
            assert F(lower, D) > F(3, 2)


def vectors():
    r = Random(234)

    def norm(x):
        return sum(t * t for t in x)

    def diff(x, y):
        return tuple(u - v for u, v in zip(x, y))

    def d(x, y):
        return norm(diff(x, y))

    def dot(x, y):
        return sum(u * v for u, v in zip(x, y))

    def check(P):
        S = 0
        B = 0
        R = 0
        for x, ys in P:
            V = tuple(sum(t) for t in zip(*(diff(x, y) for y in ys)))
            S += norm(V)
            B += dot(x, V)
            R += norm(x)
            assert norm(V) == len(ys) * sum(d(x, y) for y in ys) - sum(
                d(y, z) for y, z in combinations(ys, 2)
            )
        assert B * B <= R * S
        return S, B

    for _ in range(300):
        k = r.randrange(3, 12)
        dim = r.randrange(2, 10)
        X = [tuple(r.randrange(2) for _ in range(dim)) for i in range(k)]
        zero = (0,) * dim
        # directed matchings same optimum reversed, otherwise gap
        M = {(i, j) for i, j in combinations(range(k), 2) if r.random() < 0.8}
        P = [
            (
                x,
                [
                    y if (min(i, j), max(i, j)) in M else zero
                    for j, y in enumerate(X)
                    if j != i
                ],
            )
            for i, x in enumerate(X)
        ]
        S, B = check(P)
        assert B == sum(d(X[i], X[j]) for i, j in M) + sum(
            norm(x)
            for i, x in enumerate(X)
            for j in range(k)
            if i != j and (min(i, j), max(i, j)) not in M
        )
        # omit gaps from the vector sum, count their saves separately
        P = [
            (x, [y for j, y in enumerate(X) if (min(i, j), max(i, j)) in M] + [x])
            for i, x in enumerate(X)
        ]
        S, B = check(P)
        assert B == sum(d(X[i], X[j]) for i, j in M)

    for k in range(2, 101):
        assert F(81 * (k - 1), 800 * k) > F(4, 100) * F(11, 10)
        assert F(20, 11) < F(196, 100)


def wedges():
    count = 0
    for w in product(range(7), repeat=3):
        edges = list(combinations(range(3), 2))
        for ds in product(
            *(range(abs(w[i] - w[j]), w[i] + w[j] + 1) for i, j in edges)
        ):
            P = sum(ds)
            if not P or 2 * max(ds) > P:
                continue
            d = {(i, j): v for (i, j), v in zip(edges, ds)}
            d.update({(j, i): v for (i, j), v in list(d.items())})
            cut = lambda i, j: d[i, j] == w[i] + w[j]
            S = 0
            R = 0
            W = 0
            for a, i, j in permutations(range(3)):
                if cut(a, i) and cut(a, j) and 4 * d[i, j] <= w[i]:
                    R += w[i]
                if i > j:
                    continue
                if cut(a, i) and cut(a, j):
                    W += d[a, i] + d[a, j]
                x, y = cut(a, i), cut(a, j)
                s = (
                    (w[a] if x else d[a, i])
                    + (w[a] if y else d[a, j])
                    - (0 if x and y else w[j] if x else w[i] if y else d[i, j])
                )
                assert s >= 0
                S += s
            assert W <= 10 * S + 2 * R, (w, ds, S, R)
            count += 1
    assert count == 43554


def coverage():
    def d(x, y):
        return abs(x - y)

    def sp(z):
        return sum(d(x, y) for x, y in combinations(z, 2))

    def exact(rows):
        @cache
        def go(t):
            if not any(t):
                return 0
            return min(
                sp([s[u - 1] if bit else 0 for s, u, bit in zip(rows, t, b)])
                + go(tuple(u - v for u, v in zip(t, b)))
                for b in product(*[range(2 if x else 1) for x in t])
                if any(b)
            )

        return go(tuple(map(len, rows)))

    def paths(a, b):
        def gen(i, j):
            if i == len(a) and j == len(b):
                yield ()
            for x, y in [(1, 0), (0, 1), (1, 1)]:
                if i + x > len(a) or j + y > len(b):
                    continue
                if x * y and d(a[i], b[j]) == a[i] + b[j]:
                    continue
                for p in gen(i + x, j + y):
                    yield ((i + x, j + y, x, y),) + p

        for p in gen(0, 0):
            cost = 0
            E = {}
            main = [0] * len(a)
            buckets = [[] for _ in range(len(a) + 1)]
            for i, j, x, y in p:
                w = d(a[i - 1] if x else 0, b[j - 1] if y else 0)
                cost += w
                if x or any(4 * d(b[j - 1], z) <= max(b[j - 1], z) for z in a):
                    E[i, j if y else 0, x] = w
                if x:
                    main[i - 1] = b[j - 1] if y else 0
                else:
                    buckets[i].append(b[j - 1])
            yield cost, E, main, buckets

    def greedy(a, b, T=3):
        ps = list(paths(a, b))
        D = min(p[0] for p in ps)
        assert D == exact((a, b))
        seen = set()
        out = []
        for _ in range(T):
            p = max(
                ps,
                key=lambda p: (
                    sum(w for e, w in p[1].items() if e not in seen)
                    - (2 * 10**11 * T**4) * (p[0] - D)
                ),
            )
            seen.update(p[1])
            out.append(p)
            assert (p[0] - D) * 10**11 * T**4 <= D
        for p in ps:
            assert T * (
                sum(w for e, w in p[1].items() if e not in seen)
                - (2 * 10**11 * T**4) * (p[0] - D)
            ) <= sum(max(q[1].get(e, 0) for q in ps) for e in seen)
        return out

    words = [w for n in range(3) for w in product((1, 4, 5), repeat=n)]
    for a, b in product(words, repeat=2):
        for T in (1, 3, 5):
            greedy(a, b, T)


if __name__ == "__main__":
    four_cycles()
    field_laws()
    clipping()
    forests()
    vectors()
    wedges()
    coverage()
    print(
        "PASS: shifts, four-cycles, field projections, clipped DP, forests, vectors, wedges, greedy coverage"
    )
