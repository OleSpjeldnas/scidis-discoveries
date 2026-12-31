"""Exact finite examples supporting Appendix A and the variance step of Lemma 4.

Vertices and edges are numbered from zero. A mask represents a subset.
The graph after contracting the physical exterior is our input. Additional
wiring changes the sampling weights only. No infinite-volume claim is tested.
"""
from fractions import Fraction as Q
from itertools import product

Q_VALUES = (Q(1), Q(3, 2), Q(5, 2), Q(17, 4))


def check(condition, *details):
    if not condition:
        raise AssertionError(details)


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def components(n, edges, mask, blocks=()):
    """Return the component mask of each vertex. Loops are retained as edges."""
    comp = [1 << v for v in range(n)]
    for block in blocks:
        for v in members(block):
            comp[v] = block
    for e in members(mask):
        a, b = edges[e]
        merged = comp[a] | comp[b]
        for v in members(merged):
            comp[v] = merged
    return tuple(comp)


def law(n, edges, probs, q, blocks=()):
    """Clear the common denominator q.denominator**n times all edge denominators."""
    check(len(edges) == len(probs) and q >= 1)
    seen = 0
    for block in blocks:
        check(0 < block < 1 << n and not block & seen)
        seen |= block
    rows, weights = [], []
    for mask in range(1 << len(edges)):
        row = components(n, edges, mask, blocks)
        k = len(set(row))
        weight = q.numerator**k * q.denominator**(n-k)
        for e, p in enumerate(probs):
            weight *= p.numerator if mask >> e & 1 else p.denominator - p.numerator
        check(weight > 0)
        rows.append(row)
        weights.append(weight)
    return rows, weights


def scalar(edges, probs, q):
    n = 4
    rows, weights = law(n, edges, probs, q)
    total = sum(weights)
    subsets = range(1 << n)
    hit = [[sum(w for row, w in zip(rows, weights) if row[x] & target)
            for target in subsets] for x in range(n)]
    # All sources and nonempty A,Y, including intersecting sets.
    max_fails = 0
    for x, a, y in product(range(n), range(1, 1 << n), range(1, 1 << n)):
        values = [hit[v][y] for v in members(a)]
        lhs = total * hit[x][y]
        check(lhs >= hit[x][a] * min(values), "connection", q, x, a, y)
        max_fails += lhs < hit[x][a] * max(values)
    check(max_fails > 0, "mutant replacing min by max went undetected")

    # Full list v_j=j, x=3. Aggregate by cluster before solving backwards.
    masses = [[0] * (1 << n) for _ in range(n)]
    for row, w in zip(rows, weights):
        for j, cluster in enumerate(row):
            if not cluster & ((1 << j) - 1):  # D_j
                masses[j][cluster] += w
    coeff = [Q(0)] * (n - 1) + [Q(1)]

    def signed(cluster):
        return sum(coeff[v] for v in members(cluster))

    for j in reversed(range(n - 1)):
        coeff[j] = -sum(w * signed(c) for c, w in enumerate(masses[j])) / sum(masses[j])
        check(coeff[j] <= 0, "sign", j)
    check(-sum(coeff[:-1]) * total == hit[-1][(1 << (n - 1)) - 1], "total")
    for j in range(n):
        mass = [w * signed(c) for c, w in enumerate(masses[j])]
        if j < n - 1:
            check(sum(mass) == 0, "triangular system", j)
        for y in subsets:
            check(sum(mass[c] for c in subsets if c & y) >= 0, "hits", j, y)
            check(sum(mass[c] for c in subsets if c & y == y) >= 0, "contains", j, y)
        check(sum(mass[c] for c in subsets if c.bit_count() > 1) >= 0, "size", j)

    # Deletion comparison in the scalar induction for F(S)=1{S meets Y}.
    # Restrict to states with all edges incident to the deletion set closed.
    laws = []
    for deleted in subsets:
        forbidden = sum(1 << i for i, (a, b) in enumerate(edges)
                        if deleted & ((1 << a) | (1 << b)))
        laws.append([(row, w) for mask, (row, w) in enumerate(zip(rows, weights))
                     if not mask & forbidden])
    for b, y in product(range(n - 1), range(1, 1 << n)):
        g = [Q(sum(w for row, w in data if row[b] & y), sum(w for _, w in data))
             for data in laws]
        psi = []
        for data in laws:
            numerator = Q(0)
            for row, w in data:
                explored = 0
                for u in range(b):
                    explored |= row[u]
                if not explored >> b & 1:
                    numerator += w * (g[explored] - bool(row[b] & y))
            psi.append(numerator / sum(w for _, w in data))
        check(psi[0] == 0 and all(psi[k] <= psi[k | (1 << v)]
                                  for k in subsets for v in range(n)), "Psi", b, y)


def charge(q, p, wiring, sizes, d):
    # d is the manuscript's class cutoff D. Vertex 4 is isolated (a label except in the last case),
    # 5 and 6 are interior, 7 is an unmarked contracted exterior component.
    edges = [(0, 5), (1, 5), (5, 6), (6, 2), (6, 3), (5, 7), (7, 6), (0, 1)]
    n, labels = 8, (1 << len(sizes)) - 1
    probs = [p] * len(edges)
    physical = [components(n, edges, m) for m in range(1 << len(edges))]
    sampled, mu = law(n, edges, probs, q, wiring)
    total = sum(mu)
    f = [-len({row[v] for v in members(labels)}) for row in physical]
    tests = []
    coverage = set()

    def mass(event):
        return sum(w for w, yes in zip(mu, event) if yes)

    for x in members(labels):
        if sizes[x] > d:
            continue
        clusters = [row[x] & labels for row in physical]
        large = [sum(sizes[v] for v in members(c)) > d for c in clusters]
        if 8 * mass(large) >= total:
            coverage.add("large")
            tests.append(large)
            continue
        s = sum(1 << v for v in members(labels)
                if 4 * mass([c >> v & 1 for c in clusters]) >= total)
        check(s >> x & 1 and s.bit_count() <= 8*d)
        check(all(sizes[v] <= d for v in members(s)))
        y = labels ^ s
        g = [bool(c & y) for c in clusters]
        tests.append(g)
        check((total - mass(g)) * 4 * 2**(8*d) >= 3 * total, "avoidance")
        for v in members(s ^ (1 << x)):
            tests.append([yes or bool(c >> v & 1) for c, yes in zip(clusters, g)])
        # Detach S, retain exactly the restrictions of the original blocks to Y.
        blocks = [s] + [block & y for block in wiring if block & y]
        quotient, nu = law(n, edges, probs, q, blocks)
        z = sum(nu)
        factor = q**(4*s.bit_count())
        connection = 0
        for m, (row, wired, new) in enumerate(zip(physical, sampled, quotient)):
            delta = abs(len(set(wired)) - len(set(new)))
            check(delta <= 2*s.bit_count(), "component count")
            a, b = mu[m]*z, nu[m]*total
            check(max(a, b) <= factor * min(a, b), "density ratio")
            if a != b:
                coverage.add("changed density")
            linked = bool(new[x] & y)
            check(linked == any(row[v] & y for v in members(s)), "first hit")
            for v in range(n):
                check(bool(new[v] & labels) == bool(row[v] & labels), "marked union")
                if not linked:
                    check(bool(new[v] & s) == bool(row[v] & s), "source")
                    check(bool(new[v] & y) == bool(row[v] & y), "target")
            if linked:
                connection += nu[m]
        check(connection * total <= factor * 4**(s.bit_count()-1) * mass(g) * z, "FKG")
        if connection:
            coverage.add("positive link")
        if s.bit_count() > 1:
            coverage.add("merged source")
        if not y:
            coverage.add("empty target")

    # Check each increasing test, the pointwise merger bound and the integrated
    # variance charge. All variances and covariances are scaled by total**2.
    k = 8*d*d
    bound = 2*k*(8*d)
    count = [sum(column) for column in zip(*tests)]
    check(len(tests) <= 8*d*len(sizes))
    for m in range(len(mu)):
        for e in range(len(edges)):
            opened = m | (1 << e)
            check(all(test[m] <= test[opened] for test in tests), "monotonicity")
            check(0 <= count[opened]-count[m] <= bound*(f[opened]-f[m]), "merger")
    open_counts = [m.bit_count() for m in range(len(mu))]
    mean_open = sum(w*t for w, t in zip(mu, open_counts))

    def covariance(values):
        return sum(w*v*(total*t-mean_open) for w, v, t in zip(mu, values, open_counts))

    variance_sum = 0
    for test in tests:
        value = mass(test)
        variance = value*(total-value)
        check(variance <= covariance(test), "individual variance")
        variance_sum += variance
    check(variance_sum <= covariance(count) <= bound*covariance(f), "total charge")
    if variance_sum:
        coverage.add("positive variance")
    return coverage


def main():
    graphs = [
        ([(0, 1), (0, 1), (1, 2), (2, 3), (3, 0), (2, 2)],
         [Q(1, 5), Q(2, 3), Q(3, 4), Q(3, 7), Q(1, 2), Q(1, 3)]),
        ([(0, 2), (1, 2), (2, 2), (1, 3), (1, 3)],
         [Q(4, 5), Q(1, 9), Q(1, 2), Q(3, 8), Q(2, 5)]),
    ]
    for q in Q_VALUES:
        for edges, probs in graphs:
            scalar(edges, probs, q)
        covered = set()
        for wiring, p, sizes, cutoff in [
            ([], Q(1, 8), [1, 1, 2, 1, 1], 2),
            ([0b10101, 0b01010], Q(1, 2), [1, 1, 1, 1, 1], 4),
            ([0b01111], Q(3, 4), [2, 1, 1, 2, 1], 2),
            ([0b11001], Q(2, 5), [1, 1, 1, 1, 1], 3),
            ([0b0110], Q(19, 20), [1, 1, 1, 1], 4),
        ]:
            covered.update(charge(q, p, wiring, sizes, cutoff))
        required = {"empty target", "large", "positive link", "merged source", "positive variance"}
        if q > 1:
            required.add("changed density")
        check(required <= covered, "missing coverage", q, required - covered)
    print("ALL FINITE LEMMA CHECKS PASSED")


if __name__ == "__main__":
    main()
