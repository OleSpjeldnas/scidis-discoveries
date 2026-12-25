"""Finite diagnostics for the analytical claims T1, T2 and N1.

These checks are NOT part of any proof. They replay, at small or moderate
lengths, combinatorial facts that the paper proves for all lengths:

  * counts of unordered zero-sum triples and of their negation orbits
    (Section 2.3, used by N1), for p = 3..90;
  * the reference-triple and role bookkeeping of the block construction
    (Section 4.5, used by T1), at 72 lengths;
  * the spare-frequency pair counts and consecutive-step coverage of the
    first construction (Section 4.8, used by T1), for p = 60..360;
  * the location facts, exterior balancing slots, consecutive-step coverage
    and connected winding graphs of the short-length construction
    (Sections 4.7 and 4.8, used by T2), for h = 1..15 at the minimal
    lengths and the next five lengths;
  * a control showing that the short-length graph argument can fail at the
    unadjusted length 60h + 240 when the Nyquist frequency is deleted
    (h = 5, p = 540). This says nothing about identifiability itself.

Standard library only. Run from the discovery directory:
    python3 verification/finite_diagnostics.py
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd


def check_blocks(p):
    """Reference triples, roles and reflected references for the block construction."""
    q = (p - 1) // 12
    blocks = range(-q, q)
    totals = Counter()
    references = {}
    for u, v in product(blocks, repeat=2):
        options = [(w, w * p // 6 - u - v) for w in (-1, 0, 1) if w * p // 6 - u - v in blocks]
        assert len(options) <= 1
        if not options:
            continue
        w, k = options[0]
        idx = tuple(sorted((u, v, k)))
        if min(idx[1] - idx[0], idx[2] - idx[1]) > 0:
            references[u, v] = w, idx, (idx.index(u), idx.index(v))

    def safe(cell, margin):
        i, j, k = cell
        return (all(margin <= abs(t + (t < 0)) <= q - 1 - margin for t in cell)
                and min(j - i, k - j) >= margin + 1)

    reflected_keys = set()
    for (u, v), (w, cell, role) in references.items():
        if safe(cell, 9):
            totals["strong"] += 1
            a, b = (u, v) if cell[1] >= 0 else (~u, ~v)
            _, ref, _ = references[a, b]
            assert safe(ref, 6) and ref[1] >= 0
            reflected_keys.add((a, b))
        if not safe(cell, 6) or role != (0, 1):
            continue
        a = sum(i >= 0 for i in cell)
        residue = w * p % 6
        hs = {(x + y + (residue - x - y - a) % 6 + a - residue) // 6
              for x, y in product(range(6), repeat=2)}
        for h in hs:
            assert 0 <= h <= 3
            for c in range(3):
                row = list(cell)
                row[c] -= h
                assert 0 <= w * p - 6 * sum(row) - a <= 15
                assert sum(i >= 0 for i in row) == a
                for i, j, k in permutations(range(3)):
                    ref = row[:]
                    ref[k] += h
                    assert references[row[i], row[j]] == (w, tuple(ref), (i, j))
                    opp = references.get((~row[i], ~row[j]))
                    if opp:
                        assert opp[0] == -w
                        assert (opp[1][1] >= 0) != (cell[1] >= 0)
                    totals["roles"] += 1
    n = 2 * q
    assert 2 * len(reflected_keys) >= totals["strong"] >= n * n - 170 * n
    return totals


def spare_checks(p, exclude):
    """Consecutive-step coverage and spare pair counts of the first construction."""
    G = set(range(p)) - ({p // 2} if exclude else set())
    assert exclude == 0 or p % 2 == 0
    admissible = [set(), set()]
    for i in (1, 2):
        for y in G:
            if (y + 1) % p in G and (i - y) % p in G:
                admissible[i - 1].add(y)
    assert admissible[0] & admissible[1]
    assert set.union(*admissible) == {y for y in G if (y + 1) % p in G}
    if exclude:
        assert 2 + 2 * (p // 2 - 1) == p
    B = G - {0, p // 2 if p % 2 == 0 else 0, 1, 2, 3, p - 1, p - 2, p - 3}
    for f in G - B:
        pairs = {tuple(sorted((x, (-f - x) % p))) for x in B if (-f - x) % p in B}
        assert len(pairs) >= p // 6
        if f != (-f) % p:
            assert all(tuple(sorted(((-x) % p, (-y) % p))) not in pairs for x, y in pairs)


def partition(p, h, pattern):
    m = h + 2
    g = 6 * m + 12
    d = {x % p for x in [*range(-6 * m, 6 * m + 1, 6), g, g + 1, -g, -g - 1]}
    a = p // 3 + 10
    plus = [[a + 6 * i + j for j in pattern] for i in range(h)]
    minus = [[p - x for x in triple] for triple in plus]
    holes = d.union(*plus, *minus)
    assert len(holes) == 8 * h + 9
    return plus, minus, holes


def check_graph(p, h, dropped=False, pattern=(0, 1, 3)):
    """Location facts, exterior balancing slots and winding of the short construction."""
    plus, minus, holes = partition(p, h, pattern)
    if dropped:
        assert p % 2 == 0 and p // 2 not in holes
        holes.add(p // 2)
    c = set(range(p)).difference(holes)
    assert all(not all((f - j) % p in holes for j in pattern) or
               all((f - j) % p in triple for j in pattern) for f in holes
               for triple in [set(next((t for t in minus if f in t), ()))])
    g = 6 * (h + 2) + 12
    live = set(range(p)) - ({p // 2} if dropped else set())
    links = [{y for y in live if (y + 1) % p in live and (u - y) % p in live}
             for u in (g, -g - 1)]
    assert links[0] & links[1]
    assert links[0] | links[1] == {y for y in live if (y + 1) % p in live}
    for f in (g, g + 1):
        assert (f + 6) % p in c and (-f - 6) % p in c
    for first, second in combinations(plus + minus, 2):
        opposite = (first[0] < p // 2) != (second[0] < p // 2)
        for i, x in enumerate(first):
            for j, y in enumerate(second):
                assert (((-x - y) % p) in holes) == (opposite and i == j)
    # The negative special triples are handled by reflection.
    disconnected, no_winding = 0, 0
    for triple in plus:
        start = next(iter(c))
        lifts, todo, wind = {start: 0}, [start], 0
        while todo:
            x = todo.pop()
            for t in triple:
                if (-x - t) % p in holes:
                    continue
                for u in triple:
                    jump = t - u
                    y = (x + jump) % p
                    if y in holes:
                        continue
                    value = lifts[x] + jump
                    if y in lifts:
                        wind = gcd(wind, lifts[y] - value)
                    else:
                        lifts[y] = value
                        todo.append(y)
        assert wind % p == 0
        disconnected += len(lifts) != len(c)
        no_winding += not wind
    return disconnected, no_winding


def unordered_counts(p):
    """Unordered zero-sum triples U and negation orbits (U + D)/2."""
    triples, folded = set(), {}
    for x, y in product(range(p), repeat=2):
        row = tuple(sorted((x, y, (-x - y) % p)))
        opposite = tuple(sorted((-a) % p for a in row))
        triples.add(row)
        key = tuple(sorted(min(a, (-a) % p) for a in row))
        assert folded.setdefault(key, min(row, opposite)) == min(row, opposite)
    assert 6 * len(triples) == p * p + 3 * p + 2 * gcd(p, 3)
    assert 2 * len(folded) == len(triples) + p // 2 + 1
    return len(triples), len(folded)


def main():
    sizes = [unordered_counts(p) for p in range(3, 91)]
    u, f = map(sum, zip(*sizes))
    print(f"p=3..90 triples={u} reversal orbits={f}")
    counts = Counter()
    for q in (20, 23, 27, 38, 52, 90):
        for r in range(1, 13):
            counts.update(check_blocks(12 * q + r))
    print(f"72 lengths, strong ordered pairs={counts['strong']}, role checks={counts['roles']}")
    for p in range(60, 361):
        spare_checks(p, 0)
        if p % 2 == 0:
            spare_checks(p, 1)
    print("p=60..360 spare and deleted-frequency checks")
    assert check_graph(540, 5, True) == (1, 1)
    print("control: Nyquist deleted at unadjusted length, h=5 p=540, one disconnected graph")
    tested = [0, 0]
    for h in range(1, 16):
        for r in range(6):
            for dropped in range(1 + (r % 2 == 0)):
                p = (72 * h + 288 if dropped else 60 * h + 240) + r
                assert check_graph(p, h, dropped) == (0, 0)
                tested[dropped] += h
    print(f"connected winding graphs, full={tested[0]} with Nyquist dropped={tested[1]}")


if __name__ == "__main__":
    main()
