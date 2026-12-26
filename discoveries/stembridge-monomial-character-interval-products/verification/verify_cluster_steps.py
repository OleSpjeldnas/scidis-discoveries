"""Exact checks of the finite cluster identities used in paper.md (stdlib only).

These are sanity checks for small n. The proof for all n is in paper.md.
"""
from fractions import Fraction as Q
from itertools import combinations, product
import random


def require(ok, message="check failed"):
    """An assert that python -O does not strip."""
    if not ok:
        raise AssertionError(message)

HALF = Q(1, 2)


# ---------- cyclic words with labelled intervals ----------
def source_word(n):
    r = n - 1
    w = [i for b in range(1, r + 1) for i in range(r, b - 1, -1)]
    return [r + 1 - i for i in w] + [-i for i in w]


def tile_matrix(word, size, r):
    """word = list of (signed letter, label of the following interval of its root)."""
    B = [[Q(0)] * size for _ in range(size)]

    def last(p, j):
        k = (p - 1) % len(word)
        while abs(word[k][0]) != j:
            k = (k - 1) % len(word)
        return word[k][1]

    def add(a, b, c):
        B[a][b] += c
        B[b][a] -= c

    for p, (a, lab) in enumerate(word):
        i, s = abs(a), (1 if a > 0 else -1)
        L, R = last(p, i), lab
        add(L, R, Q(-s))
        for j in (i - 1, i + 1):
            if 1 <= j <= r:
                J = last(p, j)
                add(L, J, s * HALF)
                add(R, J, -s * HALF)
    return B


def matmul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def evaluate(word, x, n):
    g = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
    for a, lab in word:
        i = abs(a)
        E = [[Q(int(p == q)) for q in range(n)] for p in range(n)]
        if a > 0:
            E[i - 1][i] = Q(1)
        else:
            E[i][i - 1] = Q(1)
        g = matmul(g, E)
        g = [[g[p][q] * (x[lab] if q < i else 1) for q in range(n)] for p in range(n)]
    return g


def charcoeffs(g):
    n = len(g)
    M = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
    e = [Q(1)]
    for k in range(1, n + 1):
        AM = matmul(g, M)
        c = sum(AM[i][i] for i in range(n)) / k
        e.append(c)
        M = [[(c if i == j else 0) - AM[i][j] for j in range(n)] for i in range(n)]
    return e


def same_class(e, f):
    s = e[1] / f[1]
    return all(e[k] == s ** k * f[k] for k in range(len(e)))


def mutate(B, x, k):
    m = len(B)
    y = list(x)
    y[k] = 1 / x[k]
    for v in range(m):
        b = B[v][k]
        if v != k and b:
            sg = 1 if b > 0 else -1
            y[v] = x[v] * (1 + x[k] ** (-sg)) ** (-int(b))
    pos = lambda t: t if t > 0 else Q(0)
    C = [[(-B[u][v] if k in (u, v) else B[u][v] + pos(B[u][k]) * pos(B[k][v]) - pos(-B[u][k]) * pos(-B[k][v]))
          for v in range(m)] for u in range(m)]
    return C, y


class Seed:
    def __init__(self, n, rng, corrupt=False):
        self.n, self.r = n, n - 1
        self.word = [(a, k) for k, a in enumerate(source_word(n))]
        self.size = len(self.word)
        self.B = tile_matrix(self.word, self.size, self.r)
        require(all(c.denominator == 1 for row in self.B for c in row))
        self.x = [Q(rng.randint(1, 9), rng.randint(1, 9)) for _ in self.word]
        self.e = charcoeffs(evaluate(self.word, self.x, n))
        self.moves = 0
        self.corrupt = corrupt

    def check(self):
        T = tile_matrix(self.word, self.size, self.r)
        act = [l for _, l in self.word]
        require(len(set(act)) == len(act))
        require(all(T[u][v] == self.B[u][v] for u in act for v in act), "active submatrix")
        require(same_class(self.e, charcoeffs(evaluate(self.word, self.x, self.n))), "holonomy")

    def rotate(self, k):
        self.word = self.word[k:] + self.word[:k]

    def mut(self, k):
        self.B, self.x = mutate(self.B, self.x, k)
        if self.corrupt:
            self.x[k] = 1 / self.x[k] + 1
        self.moves += 1

    def commute(self, p):
        (a, u), (b, v) = self.word[p], self.word[p + 1]
        require(abs(a) != abs(b) and (a * b < 0 or abs(abs(a) - abs(b)) > 1))
        self.word[p:p + 2] = [(b, v), (a, u)]

    def swap(self, p):  # commute or mixed swap
        (a, u), (b, v) = self.word[p], self.word[p + 1]
        if a == -b:
            self.word[p:p + 2] = [(b, u), (a, v)]
            self.mut(u)
            self.check()
        else:
            self.commute(p)

    def braid(self, p):
        (a, u), (b, v), (c, w) = self.word[p:p + 3]
        require(a == c and a * b > 0 and abs(abs(a) - abs(b)) == 1)
        self.word[p:p + 3] = [(b, u), (a, w), (b, v)]
        self.mut(u)
        self.check()

    def merge(self, p):
        (a, u), (b, v) = self.word[p], self.word[p + 1]
        require(a == b)
        self.word[p:p + 2] = [(a, v)]
        self.mut(u)
        self.check()


def reduce_block(S, start, sg, refl):
    """Reduce the block S_1...S_r (reflected if refl) of sign sg starting at `start`, to one Coxeter word.

    The other-sign letters fill the rest of the cyclic word. Letters are named in the unreflected alphabet."""
    r = S.r
    nm = (lambda i: sg * (r + 1 - i)) if refl else (lambda i: sg * i)
    blen = len(S.word) - r * (r + 1) // 2  # number of letters of the other sign
    S.rotate(start)
    # positive block first, then b; rotate so that b is first
    plen = r * (r + 1) // 2
    S.rotate(plen)

    def T(j, k):
        t = list(range(1, j + 1)) + list(range(r - k, j, -1))
        for b in range(j + 2, r + 1):
            t += list(range(r, b - 1, -1))
        return t

    def absorb(p, a):
        """word[p:] = S_a S_{a+1} a  ->  S_a S_{a+1}"""
        la, lb = r - a + 1, r - a
        end = p + la + lb  # position of the extra letter a
        require(S.word[end][0] == nm(a))
        if a == r:
            S.merge(p)
            return
        # S_a S_{a+1} = S_{a+1} a S_{a+2} (a+1): S_a = S_{a+1} a, S_{a+1} = S_{a+2} (a+1)
        qa = p + la - 1  # position of a
        for t in range(qa, qa + lb - 1):  # move a right past S_{a+2}
            S.commute(t)
        pa = qa + lb - 1
        S.braid(pa)  # a (a+1) a -> (a+1) a (a+1)
        # now S_{a+1} S_{a+2} (a+1) a (a+1): absorb the first extra (a+1)
        absorb(p, a + 1)
        # word: S_{a+1} S_{a+2} a (a+1)
        cur = p + lb + (lb - 1)
        require(S.word[cur][0] == nm(a))
        for t in range(cur - 1, p + lb - 1, -1):
            S.commute(t)

    for j in range(0, r - 1):
        for k in range(0, r - j - 1):
            require([w for w, _ in S.word[blen:]] == [nm(i) for i in T(j, k)])
            a = r - k
            other = [w for w, _ in S.word[:blen]]
            p = blen + j
            while p > 0:
                S.swap(p - 1)
                p -= 1
            S.rotate(1)
            require([w for w, _ in S.word[:blen]] == other)
            # a is last; move left through S_{a+2}..S_r
            tail = sum(r - b + 1 for b in range(a + 2, r + 1))
            q = len(S.word) - 1
            for _ in range(tail):
                S.commute(q - 1)
                q -= 1
            la, lb = r - a + 1, r - a
            absorb(q - la - lb, a)
    require([w for w, _ in S.word[blen:]] == [nm(i) for i in range(1, r + 1)])


def path_weights(S):
    n, r = S.n, S.r
    xs = {a: S.x[l] for a, l in S.word}
    d = [None] * (n + 1)
    b = [None] * (n + 1)
    d[n] = Q(1)
    for i in range(r, 0, -1):
        d[i] = xs[i] * xs[-i] * d[i + 1]
        b[i] = xs[-i] * d[i + 1]
    out = []
    for i in range(1, n):
        out += [d[i], b[i]]
    return out + [d[n]]


def indep_polys(weights, adj, n):
    E = [Q(1)] + [Q(0)] * n
    m = len(weights)
    for k in range(1, n + 1):
        for s in combinations(range(m), k):
            if all(not adj(a, b) for a, b in combinations(s, 2)):
                t = Q(1)
                for a in s:
                    t *= weights[a]
                E[k] += t
    return E


def det(M):
    M = [row[:] for row in M]
    n, d = len(M), Q(1)
    for i in range(n):
        p = next((k for k in range(i, n) if M[k][i]), None)
        if p is None:
            return Q(0)
        if p != i:
            M[i], M[p] = M[p], M[i]
            d = -d
        d *= M[i][i]
        for k in range(i + 1, n):
            f = M[k][i] / M[i][i]
            M[k] = [x - f * y for x, y in zip(M[k], M[i])]
    return d


def check_reduction(n, rng, corrupt=False):
    S = Seed(n, rng, corrupt)
    S.check()
    r = S.r
    plen = r * (r + 1) // 2
    reduce_block(S, 0, 1, True)          # positive block rho(W_r) -> (r,...,1)
    # word = (-W_r)(r..1); the negative block starts at 0
    reduce_block(S, 0, -1, False)        # -W_r -> (-1,...,-r)
    w = [a for a, _ in S.word]
    k = w.index(r)
    S.rotate(k)
    require([a for a, _ in S.word] == list(range(r, 0, -1)) + list(range(-1, -r - 1, -1)))
    lab = dict(S.word)
    order = [lab[s * i] for i in range(1, r + 1) for s in (1, -1)]
    A = [[S.B[u][v] for v in order] for u in order]
    for i in range(2 * r):
        for j in range(i + 1, 2 * r):
            require(A[i][j] == (2 if j == i + 1 else -1 if j == i + 2 else 0))
    require(det(A) == n * n)
    W = path_weights(S)
    E = indep_polys(W, lambda a, b: abs(a - b) == 1, n)
    require(same_class(S.e, E))
    return S.moves


# ---------- quiver of the triangulated annulus ----------
def check_quiver(n):
    r = n - 1
    word = [(a, k) for k, a in enumerate(source_word(n))]
    size = len(word)
    B = tile_matrix(word, size, r)
    lab = {}
    for i in range(1, n):
        occ = [k for a, k in word if a == i]
        neg = [k for a, k in word if a == -i]
        require(len(occ) == n - i and len(neg) == i)
        seam = neg[-1]
        lab["P", i] = [seam] + occ             # n-i+1 intervals, left to right
        lab["N", i] = [occ[-1]] + neg          # i+1 intervals
    F = [[Q(0)] * size for _ in range(size)]

    def vertex(tri, a, b, c):
        if tri == "P":     # corners A (left, height 0), B (right, height 0), C (height n)
            h, m = c, b
        else:              # corners B (height 0), D (right, height n), C (left, height n)
            h, m = n - a, b
        return lab[tri, h][m] if 1 <= h <= r else None

    for tri in "PN":
        for a, b in product(range(n), repeat=2):
            c = n - 1 - a - b
            if c < 0:
                continue
            tr = [((a + 1, b, c), (a, b + 1, c), 2), ((a, b + 1, c), (a, b, c + 1), 0), ((a, b, c + 1), (a + 1, b, c), 1)]
            for u, v, z in tr:
                wt = HALF if (a, b, c)[z] == 0 else Q(1)   # edge of the big triangle: half weight
                U, V = vertex(tri, *u), vertex(tri, *v)
                if U is not None and V is not None:
                    F[U][V] += wt
                    F[V][U] -= wt
    neg = [[-x for x in row] for row in F]
    require(B in (F, neg), "annulus quiver")


# ---------- rotations of the vertex seed ----------
def check_rotations(n, rng, periods):
    names = [("D", i) for i in range(1, n + 1)] + [("B", i) for i in range(1, n)]
    idx = {v: k for k, v in enumerate(names)}
    m = len(names)
    phase = [Q(i, n) for i in range(1, n)]
    vec = {v: [int(k == idx[v]) for k in range(m)] for v in names}
    time = lambda v: Q(v[1]) + (phase[v[1] - 1] if v[0] == "B" else 0)

    def form_from_phases():
        O = {}
        for a in names:
            for b in names:
                O[a, b] = 0
        for i in range(1, n):
            for d, c in ((i, 1), (i + 1, -1)):
                O[("B", i), ("D", d)], O[("D", d), ("B", i)] = c, -c
            if i < n - 1:
                c = int(phase[i - 1] > phase[i])
                O[("B", i + 1), ("B", i)], O[("B", i), ("B", i + 1)] = c, -c
        return O

    O0 = form_from_phases()
    om = lambda u, v: sum(u[idx[a]] * v[idx[b]] * O0[a, b] for a in names for b in names if O0[a, b])
    X = [Q(rng.randint(1, 5), rng.randint(1, 5)) for _ in names]

    def mono(v):
        t = Q(1)
        for x, a in zip(X, v):
            t *= x ** a
        return t

    def poly(f):
        W = [f(vec[v]) for v in names]
        return indep_polys(W, lambda a, b: abs(time(names[a]) - time(names[b])) < 1, n)

    for step in range(periods * (n - 1)):
        i = step % (n - 1) + 1
        require(phase[i - 1] == min(phase))
        p = [x - y for x, y in zip(vec["B", i], vec["D", i])]
        old = poly(mono)
        dl = [x - y for x, y in zip(vec["D", i + 1], vec["D", i])]
        vec["B", i] = [x + y for x, y in zip(vec["B", i], dl)]
        phase[i - 1] = max(phase) + 1
        srt = sorted(phase)
        phase = [Q(srt.index(t) + 1, n) for t in phase]
        O = form_from_phases()
        require(all(O[a, b] == om(vec[a], vec[b]) for a in names for b in names))
        require(poly(lambda v: mono(v) * (1 + mono(p)) ** om(p, v)) == old)


def check_wall_exclusion(n):
    """Inequalities (7.18)-(7.20): r in C^+ (0<=a_j<=n) and in the final cone gives kappa <= 0, hence Q(r) < 0."""
    ell, g = n + 1, 2 * (n - 1)
    th = [Q(i, n) for i in range(1, n)]
    count = 0
    for a in product(range(n + 1), repeat=g):
        if not any(a):
            continue
        kap = [a[2 * i] - a[2 * i + 1] for i in range(n - 1)]
        # coordinates in the final gaps p_i+ell*delta_i, q_i-ell*delta_i, via vertex prefixes
        fin_q = [a[2 * i + 1] - ell * kap[i] for i in range(n - 1)]
        fin_p = [kap[i] + fin_q[i] for i in range(n - 1)]
        if min(fin_q + fin_p) >= 0:
            count += 1
            require(max(kap) <= 0)
            require(sum((ell - th[i]) * kap[i] - a[2 * i + 1] for i in range(n - 1)) < 0)
    return count


# ---------- Laurent polynomials in the source chart ----------
def pmul(f, g):
    h = {}
    for a, c in f.items():
        for b, d in g.items():
            k = tuple(x + y for x, y in zip(a, b))
            h[k] = h.get(k, 0) + c * d
    return {k: c for k, c in h.items() if c}


def padd(f, g, s=1):
    h = dict(f)
    for k, c in g.items():
        h[k] = h.get(k, 0) + s * c
    return {k: c for k, c in h.items() if c}


def source_e(n):
    word = source_word(n)
    d = len(word)
    one, zero = {(0,) * d: 1}, {}
    g = [[one if i == j else zero for j in range(n)] for i in range(n)]
    for k, a in enumerate(word):
        i = abs(a)
        src, dst = (i - 1, i) if a > 0 else (i, i - 1)
        for row in g:
            row[dst] = padd(row[dst], row[src])
        for row in g:
            for q in range(i):
                row[q] = {tuple(x + (t == k) for t, x in enumerate(m)): c for m, c in row[q].items()}
    e = [one]
    M = [[one if i == j else zero for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        AM = [[{} for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                for l in range(n):
                    AM[i][j] = padd(AM[i][j], pmul(g[i][l], M[l][j]))
        tr = {}
        for i in range(n):
            tr = padd(tr, AM[i][i])
        require(all(c % k == 0 for c in tr.values()))
        e.append({m: c // k for m, c in tr.items()})
        M = [[padd(e[k] if i == j else {}, AM[i][j], -1) for j in range(n)] for i in range(n)]
    require(len(e[n]) == 1)
    return word, e


def partitions(n, m=None):
    m = m or n
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n - k, k):
            yield (k,) + p


def e_to_m(n):
    """Integer matrix of e_mu in monomials z^lambda (dominant exponents), and its inverse."""
    P = list(partitions(n))
    pad = lambda l: tuple(l) + (0,) * (n - len(l))
    E = [{tuple(int(i in s) for i in range(n)): 1 for s in combinations(range(n), k)} for k in range(n + 1)]
    rows = []
    for mu in P:
        f = {(0,) * n: 1}
        for k in mu:
            f = pmul(f, E[k])
        rows.append([Q(f.get(pad(l), 0)) for l in P])
    m = len(P)
    A = [row + [Q(int(i == j)) for j in range(m)] for i, row in enumerate(rows)]
    for i in range(m):
        p = next(k for k in range(i, m) if A[k][i])
        A[i], A[p] = A[p], A[i]
        A[i] = [x / A[i][i] for x in A[i]]
        for k in range(m):
            if k != i and A[k][i]:
                A[k] = [x - A[k][i] * y for x, y in zip(A[k], A[i])]
    return P, [[int(x) for x in row[m:]] for row in A]


def spectral_functions(n):
    word, e = source_e(n)
    P, inv = e_to_m(n)
    prods = []
    for mu in P:
        f = {(0,) * len(word): 1}
        for k in mu:
            f = pmul(f, e[k])
        prods.append(f)
    den = next(iter(e[n]))
    F = {}
    for i, lam in enumerate(P):
        f = {}
        for j in range(len(P)):
            if inv[i][j]:
                f = padd(f, prods[j], inv[i][j])
        F[lam] = {tuple(a - b for a, b in zip(k, den)): c for k, c in f.items()}
    return word, F


def laurent_after_mutation(f, B, k):
    """Substitute X_v = X'_v (1+X'_k^{-sgn b'})^{-b'}, b' = B'_{vk} = -B_{vk}; None if not Laurent."""
    groups = {}
    for m, c in f.items():
        ex, p = list(m), 0
        ek = -m[k]
        for v, a in enumerate(m):
            b = -int(B[v][k])
            if v != k and b and a:
                p -= b * a
                if b > 0:
                    ek += b * a
        ex[k] = ek
        t = tuple(ex)
        groups.setdefault(p, {})
        groups[p][t] = groups[p].get(t, 0) + c
    lo = min(min(groups), 0)
    tot = {}
    for p, g in groups.items():
        for _ in range(p - lo):
            g = padd(g, {t[:k] + (t[k] + 1,) + t[k + 1:]: c for t, c in g.items()})
        tot = padd(tot, g)
    for _ in range(-lo):
        lines = {}
        for t, c in tot.items():
            lines.setdefault(t[:k] + t[k + 1:], {})[t[k]] = c
        out = {}
        for rest, l in lines.items():
            carry = 0
            for j in range(min(l), max(l) + 1):
                carry = l.get(j, 0) - carry
                if carry:
                    out[rest[:k] + (j,) + rest[k:]] = carry
            if carry:
                return None
        tot = out
    return tot


def check_source_chart(n):
    word, F = spectral_functions(n)
    B = tile_matrix([(a, k) for k, a in enumerate(word)], len(word), n - 1)
    for lam, f in F.items():
        require(min(f.values()) >= 1, lam)
        for k in range(len(word)):
            h = laurent_after_mutation(f, B, k)
            require(h is not None and min(h.values()) >= 1, (lam, k))
    return sum(len(f) for f in F.values())


def run(corrupt=False):
    rng = random.Random(20261225)
    out = []
    for n in range(2, 7):
        out.append(f"reduction n={n}: moves={check_reduction(n, rng, corrupt)} ok")
    for n in range(2, 8):
        check_quiver(n)
    out.append("annulus quiver n=2..7: ok")
    for n in range(2, 6):
        check_rotations(n, rng, n + 1)
    out.append("rotations n=2..5, n+1 periods: ok")
    for n in range(2, 5):
        out.append(f"wall exclusion n={n}: {check_wall_exclusion(n)} vectors ok")
    for n in range(2, 5):
        out.append(f"source chart n={n}: positive and Laurent after every single mutation, {check_source_chart(n)} terms ok")
    return out


if __name__ == "__main__":
    print("\n".join(run()))
