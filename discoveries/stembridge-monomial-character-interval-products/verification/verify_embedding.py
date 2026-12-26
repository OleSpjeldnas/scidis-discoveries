"""Exact checks of the embedding of paper.md, Section 9 (stdlib only)."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import factorial


def require(ok, message="check failed"):
    """An assert that python -O does not strip."""
    if not ok:
        raise AssertionError(message)


def build(n, Js):
    """Sizes N, M and the letters of the chosen factors: U letters ascend i -> i+1, L letters descend i+1 -> i."""
    M = n + sum(q - p for p, q in Js) + 1
    runs = [(k, M) for k in range(M - 1, n, -1)]
    a = [None] + list(range(1, n + 1))
    for p, q in Js:
        d = q - p
        for k in range(n, q, -1):
            runs.append((a[k], a[k] + d))
            a[k] += d
        for k in range(q - 1, p - 1, -1):
            runs.append((a[k], a[q]))
        base = a[q]
        for e in range(d, 0, -1):
            runs.append((base, base + e))
        for k in range(p, q + 1):
            a[k] = base + (k - p)
        require(all(x < y for x, y in zip(a[1:], a[2:])))
    require(a[n] <= M - 1)
    N = M + len(runs)
    U = []
    for b, (x, y) in enumerate(runs, 1):
        require(x >= 1 and y - 1 <= N - b)      # run b uses letters x..y-1 of block b = (1,...,N-b)
        U += range(x, y)
    L = []
    for k in range(1, n + 1):
        L += range(a[k] - 1, k - 1, -1)       # letters of block k = (N-1,...,k)
    for k in range(n + 1, M):
        L += range(M - 1, k - 1, -1)
    return N, M, U, L


def routings(N, U, L):
    """Sum over strand choices: letter i moves exactly one of the strands now at the source level."""
    st = Counter({tuple(range(1, N + 1)): 1})
    for up, w in ((True, U), (False, L)):
        for i in w:
            src, dst = (i, i + 1) if up else (i + 1, i)
            new = Counter()
            for s, c in st.items():
                for j, l in enumerate(s):
                    if l == src:
                        new[s[:j] + (dst,) + s[j + 1:]] += c
            st = new
    return st


def mult(A, B):
    R = Counter()
    for a, c in A.items():
        for b, d in B.items():
            R[tuple(b[x - 1] for x in a)] += c * d
    return R


def X(N, p, q):
    return Counter({tuple(range(1, p)) + t + tuple(range(q + 1, N + 1)): 1 for t in permutations(range(p, q + 1))})


def ident(N):
    return Counter({tuple(range(1, N + 1)): 1})


def cycle_type(w):
    seen, t = set(), []
    for i in range(1, len(w) + 1):
        if i not in seen:
            l = 0
            while i not in seen:
                seen.add(i)
                i = w[i - 1]
                l += 1
            t.append(l)
    return tuple(sorted(t, reverse=True))


def p_in_h(k, cache={}):
    """p_k as a combination of h_mu: k h_k = sum_{i=1}^k p_i h_{k-i}."""
    if k not in cache:
        f = {(k,): k}
        for i in range(1, k):
            for mu, c in p_in_h(i).items():
                nu = tuple(sorted(mu + (k - i,), reverse=True))
                f[nu] = f.get(nu, 0) - c
        cache[k] = {m: c for m, c in f.items() if c}
    return cache[k]


def Phi(Z):
    """sum_w Z_w p_{c(w)} in the h basis; its h_lambda coefficient is phi_lambda(Z)."""
    by = Counter()
    for w, c in Z.items():
        by[cycle_type(w)] += c
    tot = Counter()
    for t, c in by.items():
        f = {(): c}
        for k in t:
            g = Counter()
            for a, x in f.items():
                for b, y in p_in_h(k).items():
                    g[tuple(sorted(a + b, reverse=True))] += x * y
            f = g
        for a, x in f.items():
            tot[a] += x
    return {a: x for a, x in tot.items() if x}


CASES = [(2, [(1, 2)]), (2, [(1, 2)] * 2), (2, [(1, 2)] * 3), (3, [(1, 2), (2, 3)]), (3, [(1, 3)]),
         (3, [(1, 2), (2, 3), (1, 2)]), (3, [(1, 3), (1, 2)]), (4, [(2, 3), (1, 2), (3, 4), (2, 3)]),
         (4, [(1, 3), (2, 4)]), (4, [(1, 4)])]


def run(corrupt=False):
    out = []
    for n, Js in CASES:
        N, M, U, L = build(n, Js)
        if corrupt:
            U = U[:-1]
            L = [i for k, i in enumerate(L) if k != 0]
        Y = routings(N, U, L)
        pi = ident(n)
        for p, q in Js:
            pi = mult(pi, X(n, p, q))
        lift = Counter({w + tuple(range(n + 1, N + 1)): c for w, c in pi.items()})
        require(Y == mult(lift, X(N, n + 1, M)), (n, Js))
        fpi = Phi(pi)
        require(min(fpi.values()) >= 0)
        want = {tuple(sorted(l + (M - n,) + (1,) * (N - M), reverse=True)): factorial(M - n) * c
                for l, c in fpi.items()}
        require(Phi(Y) == want, (n, Js))
        out.append(f"embedding n={n} J={Js}: N={N} M={M} routings={sum(Y.values())} ok")
    return out


if __name__ == "__main__":
    print("\n".join(run()))
