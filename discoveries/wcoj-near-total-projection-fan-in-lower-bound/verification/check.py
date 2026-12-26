"""Exact projection census for the core and all eight one-cut systems at m=16."""
from collections import Counter
from itertools import combinations
from math import isqrt

P = 1000003
CORE = "AaBbCXxYy"
EDGES = "AaXx AaYy BbXx BbYy XxYy AaBC abCx AbCy".split()
BASE = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 1, 1, 0))
BLOCKS = (
    BASE + ((1, 3, 4, 8), (1, 3, 1, 2), (5, 1, 8, 16), (5, 1, 1, 2)),
    BASE + ((4, 8, 1, 3), (1, 2, 1, 3), (7, 14, 2, 10), (1, 2, 2, 10)),
)


def require(ok, witness=None):
    if not ok:
        raise ValueError(witness)


def rank(rows):
    basis = {}
    for row in rows:
        for i in range(4):
            if row[i] == 0:
                continue
            if i not in basis:
                inv = pow(row[i], -1, P)
                basis[i] = tuple(x * inv % P for x in row)
                break
            row = tuple((x - row[i] * y) % P for x, y in zip(row, basis[i]))
    return len(basis)


def census(blocks, edges):
    zeros = {frozenset(e) for e in edges}
    require(len(zeros) == len(edges) and all(len(e) == 4 for e in zeros))
    require(all(len(e & f) <= 2 for e, f in combinations(zeros, 2)))
    counts = Counter()
    for size in (3, 4):
        for u in combinations(blocks[0], size):
            ranks = [rank([b[col] for col in u]) for b in blocks]
            require(min(ranks) >= 3 and max(ranks) == (3 if frozenset(u) in zeros else size), (u, ranks))
            counts[str(size) + ":" + "".join(map(str, ranks))] += 1
    require(counts["4:33"] == len(edges))
    return counts


def path(length):
    nodes = ["A"] + [str(i) for i in range(1, length)] + ["b"]
    return [tuple(nodes[i:i+2]) + tuple("XY" if i % 2 else "xy") for i in range(length)]


def check_structure(length):
    edges = list(map(set, EDGES + path(length)))
    require(all(len(e) == 4 for e in edges))
    require(all(len(e & f) <= 2 for e, f in combinations(edges, 2)))
    for key in ("AaBb", "AaXxYy", "BbXxYy", "ABXx", "ABYy"):
        known = set(key)
        for _ in range(len(edges)):
            for e in edges:
                if len(e - known) <= 1:
                    known.update(e)
        require(known == set.union(*edges), key)


def extend(core, chain, cut, tag):
    b = core.copy()
    for i in [*range(cut), *range(len(chain)-1, cut, -1)]:
        left, right, u, v = chain[i]
        # z_i = a z_(i-1) + s u + t v, fixed independently of the cut.
        a, s, t = (pow(i + 3 + 11 * tag, j, P) for j in (2, 5, 9))
        require(a * s * t != 0)
        if i < cut:
            b[right] = tuple((a*x + s*y + t*z) % P for x, y, z in zip(b[left], b[u], b[v]))
        else:
            inv = pow(a, -1, P)
            b[left] = tuple((inv*(x - s*y - t*z)) % P for x, y, z in zip(b[right], b[u], b[v]))
        require(all((a*x + s*y + t*z - w) % P == 0 for x, y, z, w in zip(b[left], b[u], b[v], b[right])))
    return b


# Expand the copy identity.
def check_copy_inequality():
    # Subtract the proposed right-minus-left entropy form from its copy proof.
    residual = Counter()

    def h(s, weight):
        if s:
            residual[frozenset(s)] += weight

    def information(i, j, s, weight):
        h(i + s, weight)
        h(j + s, weight)
        h(i + j + s, -weight)
        h(s, -weight)

    for term in "ABR ARX ARY ARBXY BRX BRY BRAXY XYAR XYBR XRABY YRAB".split():
        information(term[0], term[1], term[2:], 1)
    for s, weight in zip(("", "X", "Y", "XY"), (1, -2, -2, 3)):
        h("R" + s, weight)
        h("A" + s, -weight)
    information("R", "AB", "XY", -3)
    left = {"X": 2, "Y": 2, "A": 1, "AB": 1, "AXY": 4, "BXY": 1}
    right = {"XY": 3, "AX": 3, "AY": 3, "BX": 1, "BY": 1}
    for s, weight in left.items():
        h(s, weight)
    for s, weight in right.items():
        h(s, -weight)
    require(not any(residual.values()))
    require(sum(left.values()) == 11 and 3 * sum(right.values()) + 2 * sum(
        weight for s, weight in left.items() if len(s) == 1) == 43 < 4 * 11)


def main():
    require(P > 1 and all(P % k for k in range(2, isqrt(P)+1)))
    check_copy_inequality()
    for length in (4, 5, 8):
        check_structure(length)
    core = [dict(zip(CORE, b, strict=True)) for b in BLOCKS]
    summary = {"core": census(core, EDGES)}
    require(sum(summary["core"].values()) == 210)
    chain = path(8)
    for cut in range(8):
        blocks = [extend(b, chain, cut, tag) for tag, b in enumerate(core)]
        counts = census(blocks, EDGES + chain[:cut] + chain[cut+1:])
        require(sum(counts.values()) == 2380)
        summary[f"omit_{cut+1}"] = counts
    expected = {
        'core': {'3:33': 84, '4:33': 8, '4:34': 12, '4:43': 12, '4:44': 94},
        'omit_1': {'3:33': 560, '4:33': 15, '4:34': 12, '4:43': 705, '4:44': 1088},
        'omit_2': {'3:33': 560, '4:33': 15, '4:34': 31, '4:43': 486, '4:44': 1288},
        'omit_3': {'3:33': 560, '4:33': 15, '4:34': 65, '4:43': 322, '4:44': 1418},
        'omit_4': {'3:33': 560, '4:33': 15, '4:34': 120, '4:43': 203, '4:44': 1482},
        'omit_5': {'3:33': 560, '4:33': 15, '4:34': 203, '4:43': 120, '4:44': 1482},
        'omit_6': {'3:33': 560, '4:33': 15, '4:34': 322, '4:43': 65, '4:44': 1418},
        'omit_7': {'3:33': 560, '4:33': 15, '4:34': 486, '4:43': 31, '4:44': 1288},
        'omit_8': {'3:33': 560, '4:33': 15, '4:34': 705, '4:43': 12, '4:44': 1088},
    }
    require(summary == expected, summary)
    print("Verified core, copy identity, three closure tests and eight cuts")


if __name__ == "__main__":
    main()
