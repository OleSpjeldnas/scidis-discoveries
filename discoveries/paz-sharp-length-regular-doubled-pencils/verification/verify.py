"""Finite exact regression checks for T1. Standard library, Python >= 3.8."""
from itertools import combinations, product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def width_checks():
    # The homogeneous pencil has diagonal j*x and superdiagonal y.
    # Subtract i*x times the identity. At x=0 the superdiagonal
    # has full row rank after deleting the last row. Else the diagonal
    # has just one zero and the corresponding principal cofactor is nonzero.
    # Entries are integer polynomials in x with y=1, indexed by exponent.
    def add(p, q):
        out = p.copy()
        for k, v in q.items():
            out[k] = out.get(k, 0) + v
        return {k: v for k, v in out.items() if v}

    def mul(p, q):
        out = {}
        for i, v in p.items():
            for j, w in q.items():
                out[i+j] = out.get(i+j, 0) + v*w
        return {k: v for k, v in out.items() if v}

    def det(a):
        if not a:
            return {0: 1}
        out = {}
        for j, v in enumerate(a[0]):
            if v:
                sub = [row[:j] + row[j+1:] for row in a[1:]]
                out = add(out, mul(v, mul({0: (-1)**j}, det(sub))))
        return out

    def degree(vec):
        # Here a nonzero constant component certifies no affine common root.
        assert any(set(v) == {0} for v in vec)
        return max(k for v in vec for k in v)

    count = 0
    for d in range(2, 9):
        for i in range(d):
            a = [[({1: j-i} if j != i else {}) if j == k else
                  ({0: 1} if k == j+1 else {}) for k in range(d)]
                 for j in range(d)]
            assert not det(a)
            adj = [[mul({0: (-1)**(j+k)},
                        det([row[:j]+row[j+1:] for row in a[:k]+a[k+1:]]))
                    for k in range(d)] for j in range(d)]
            # The last column and first row share the constant corner entry.
            right, left = [row[-1] for row in adj], adj[0]
            assert set(adj[0][-1]) == {0}
            for j, k in product(range(d), repeat=2):
                assert mul(adj[j][k], adj[0][-1]) == mul(right[j], left[k])
            c, b = degree(right), degree(left)
            assert (c, b) == (i, d-1-i)
            # Doubling by direct sum doubles each exterior degree and rank.
            assert 2*c + 2*b == 1 * (2*d-2)
            count += 1
    print("Primitive minor factorizations and doubled widths:", count)


def budget_checks():
    checks=steps=0
    for d in range(1,45):
        for t in range(1,d+1):
            for a in range(1,t+1):
                u=t-a;r=d-a;b=d-t+1
                assert b==r-u+1 and d-1+b<=d+r+1
                for c in range(a):
                    # maximal representative, W, q, all needed powers
                    if c+u:assert t-c-1+b+d-t+c+u-1==d+r-1
                    assert c+u<t
                    checks+=1
                if u:assert b+u-1==r
                for w in range(d-t+1):
                    assert w+1<=b
                    if t<d:assert t+w+d-t-1<=d+r-1
                    steps+=1
    print('orders through 88, processed-prefix costs',checks,'growth bounds',steps)
    # Prime-degree units model repeated powers; slots = current heights.
    count=0
    for e in product(range(1,5),repeat=3):
        for g in product(*(range(x+1) for x in e)):
            if not sum(g):continue
            for pp in product(*([x] if y else range(x+1) for x,y in zip(e,g))):
                d=sum(e);a=sum(g);t=sum(pp);u=t-a
                for k in range(3):
                    if not g[k]:continue
                    c=sum(g[:k])
                    left=sum(x for i,x in enumerate(pp) if i<k or not g[i])
                    assert left<=c+u
                    count+=1
    print('ordered primary height tests',count)


def hub_checks():
    p = 1000003
    assert all(p % i for i in range(2, isqrt(p)+1))

    def determinant(a):
        return (a[0]*a[3] - a[1]*a[2]) % p

    def multiply(a, b):
        return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2)) % p
                     for i, j in product(range(2), repeat=2))

    def rank(rows):
        rows = [list(r) for r in rows]
        r = 0
        for j in range(len(rows[0])):
            pivot = next((i for i in range(r, len(rows)) if rows[i][j] % p), None)
            if pivot is None:
                continue
            rows[pivot], rows[r] = rows[r], rows[pivot]
            inv = pow(rows[r][j], -1, p)
            rows[r] = [v*inv % p for v in rows[r]]
            for i in range(r+1, len(rows)):
                rows[i] = [(v-rows[i][j]*w) % p for v, w in zip(rows[i], rows[r])]
            r += 1
        return r

    identity = (1, 0, 0, 1)
    for d in range(17, 23):
        n = 2*d
        h = {2: (0, 0, 1, 0), **{k: (k, 1, 0, k) for k in range(3, d)}}
        assert rank([[pow(i, j, p) for j in range(d)] for i in range(d)]) == d
        assert all(determinant(tuple(x-y for x, y in zip(a, b)))
                   for a, b in combinations(h.values(), 2))
        assert [k for k, a in h.items() if a[2] % p] == [2]
        assert rank([identity, h[2], h[3], multiply(h[2], h[3])]) == 4
        gap = 2*(2*n-1)**2 - 9*(n-3)**2
        assert gap == (329, 281, 225, 161, 89, 9)[d-17]
        print("n =", n, "site interpolation, hub differences, corner rank 4, gap", gap)


if __name__ == "__main__":
    width_checks()
    budget_checks()
    hub_checks()
    print("All finite regressions passed.")
