#!/usr/bin/env python3
"""Deterministic verifier for deterministic spanning-forest sketching below n/2 bits."""
from __future__ import annotations

import itertools
import json
import os
import random
import sys
from fractions import Fraction


def load_table(merge: tuple[int, int] | None = None):
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "k4_protocol.json"), encoding="utf-8") as fh:
        spec = json.load(fh)
    table = {}
    for key, val in spec["table"].items():
        v, nb = key.split(":")
        nbs = tuple(int(t) for t in nb.split(",")) if nb else ()
        table[(int(v), nbs)] = val
    alphabet = list(spec["alphabet"])
    if merge is not None:
        a, b = merge
        for k in list(table):
            if k[0] == 0 and table[k] == a:
                table[k] = b
        alphabet[0] = len({table[k] for k in table if k[0] == 0})
    return table, alphabet


def comps(n: int, edges):
    par = list(range(n))

    def find(x: int) -> int:
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    for a, b in edges:
        ra, rb = find(a), find(b)
        if ra != rb:
            par[ra] = rb
    roots = [find(x) for x in range(n)]
    canon: dict[int, int] = {}
    return tuple(canon.setdefault(r, len(canon)) for r in roots)


def spanning_forest(n: int, edges):
    par = list(range(n))

    def find(x: int) -> int:
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    out = []
    for a, b in sorted(edges):
        ra, rb = find(a), find(b)
        if ra != rb:
            par[ra] = rb
            out.append((a, b))
    return out


def check_k4(table):
    pairs = list(itertools.combinations(range(4), 2))
    fibers: dict[tuple[int, ...], list[frozenset[tuple[int, int]]]] = {}
    for mask in range(64):
        g = frozenset(p for i, p in enumerate(pairs) if mask >> i & 1)
        msg = tuple(
            table[(v, tuple(sorted(u for e in g for u in e if v in e and u != v)))]
            for v in range(4)
        )
        fibers.setdefault(msg, []).append(g)
    referee = {}
    for msg, gs in fibers.items():
        inter = frozenset.intersection(*gs)
        f = spanning_forest(4, inter)
        for g in gs:
            if not set(f) <= g or comps(4, f) != comps(4, g):
                return False, None, {}
        referee[msg] = f
    stats = {
        "k4_graphs_enumerated": sum(len(gs) for gs in fibers.values()),
        "k4_message_vectors": len(fibers),
        "k4_max_fiber_size": max(len(gs) for gs in fibers.values()),
    }
    return True, referee, stats


def check_formula_agrees_with_table(table) -> bool:
    for nbs in itertools.chain.from_iterable(itertools.combinations([1, 2, 3], r) for r in range(4)):
        if nbs == (2, 3):
            assert table[(0, nbs)] == table[(0, (1, 2, 3))]
        elif nbs != (1, 2, 3):
            assert table[(0, nbs)] != table[(0, (1, 2, 3))]
    for v, allowed in ((1, [0, 2, 3]), (2, [0, 1, 3]), (3, [0, 1, 2])):
        for r in range(4):
            for nbs in itertools.combinations(allowed, r):
                s = set(nbs)
                if v == 1:
                    expected = len(s) % 2
                elif v == 2:
                    expected = int(1 in s) ^ int((0 not in s) and (3 in s))
                else:
                    expected = int(1 in s) if 0 in s else int(2 in s)
                if table[(v, nbs)] != expected:
                    return False
    return True


def td_blocks(q: int):
    return [(x, y, [(i, (x + i * y) % q) for i in range(4)]) for x in range(q) for y in range(q)]


def check_td(q: int) -> bool:
    seen: dict[tuple[tuple[int, int], tuple[int, int]], int] = {}
    role0: dict[tuple[int, int], int] = {}
    for _, y, blk in td_blocks(q):
        for u, w in itertools.combinations(blk, 2):
            key = (min(u, w), max(u, w))
            seen[key] = seen.get(key, 0) + 1
        head = blk[y % 4]
        role0[head] = role0.get(head, 0) + 1
    cross = [
        (u, w)
        for u in itertools.product(range(4), range(q))
        for w in itertools.product(range(4), range(q))
        if u < w and u[0] != w[0]
    ]
    if any(seen.get(p, 0) != 1 for p in cross) or len(seen) != len(cross):
        return False
    return max(role0.values()) <= -(-q // 4)


def composed_protocol_ok(q: int, table, referee, seed: int) -> bool:
    n = 4 * q
    idx = lambda v: v[0] * q + v[1]
    rng = random.Random(seed)
    for trial in range(60):
        dens = [0.03, 0.08, 0.15, 0.3, 0.5, 0.8][trial % 6]
        edges = {(a, b) for a in range(n) for b in range(a + 1, n) if rng.random() < dens}
        nbr: dict[int, set[int]] = {a: set() for a in range(n)}
        for a, b in edges:
            nbr[a].add(b)
            nbr[b].add(a)
        union = set()
        for _, y, blk in td_blocks(q):
            roles = [blk[(y + r) % 4] for r in range(4)]
            ids = [idx(v) for v in roles]
            msg = [
                table[(r, tuple(sorted(s for s in range(4) if s != r and ids[s] in nbr[ids[r]])))]
                for r in range(4)
            ]
            for a, b in referee[tuple(msg)]:
                union.add((min(ids[a], ids[b]), max(ids[a], ids[b])))
        for g in range(4):
            for a in range(q):
                for d in range(1, (q - 1) // 2 + 1):
                    u, w = idx((g, a)), idx((g, (a + d) % q))
                    if w in nbr[u]:
                        union.add((min(u, w), max(u, w)))
        out = spanning_forest(n, union)
        if not set(out) <= edges or comps(n, out) != comps(n, list(edges)) or len(out) != n - len(set(comps(n, out))):
            return False
    return True


def ceil_h_log2_7(h: int, cache: dict[int, int] = {}) -> int:
    if h not in cache:
        cache[h] = (7 ** h - 1).bit_length() if h > 0 else 0
    return cache[h]


def q_of(n: int) -> int:
    q = max(5, -(-n // 4))
    while q % 2 == 0 or q % 3 == 0:
        q += 1
    return q


def length(n: int) -> int:
    q = q_of(n)
    h = -(-q // 4)
    return (q - h) + (q - 1) // 2 + ceil_h_log2_7(h)


def main() -> int:
    table, alphabet = load_table()
    prod = 1
    for a in alphabet:
        prod *= a
    k4_ok, referee, stats = check_k4(table)
    formula_ok = check_formula_agrees_with_table(table)
    td_ok = all(check_td(q) for q in (5, 7, 11, 13, 17, 19, 23, 25))
    sim_ok = bool(k4_ok) and all(
        composed_protocol_ok(q, table, referee, s) for q, s in ((5, 12345), (7, 777))
    )
    c = Fraction(28074, 10000)
    log_ok = 7 ** 10000 < 2 ** 28074
    coef_q = Fraction(3, 2) + (c - 1) / 4
    const_q = Fraction(1, 2) + Fraction(3, 4) * (c - 1)
    A = coef_q / 4
    B = coef_q * Fraction(23, 4) + const_q
    tail_ok = log_ok and A < Fraction(489, 1000) and (Fraction(489, 1000) - A) * 12700 >= B
    exact_ok = all(length(n) <= Fraction(489, 1000) * n for n in range(12700, 60001))
    lower_side = all(length(n) <= (Fraction(1, 2) - Fraction(1, 100)) * n - 1 for n in range(12700, 60001, 97))

    bad_table, _ = load_table(merge=(0, 1))
    bad_ok, _, _ = check_k4(bad_table)
    neg_rejected = not bad_ok

    out = {
        **stats,
        "k4_fiber_check": k4_ok,
        "formula_agrees_with_table": formula_ok,
        "alphabet_product": prod,
        "alphabet_product_below_64": prod < 64,
        "td_structure": td_ok,
        "composed_simulation": sim_ok,
        "log2_7_bound": log_ok,
        "analytic_tail": tail_ok,
        "exact_lengths_12700_60000": exact_ok,
        "strictly_below_half_minus_eps": lower_side,
        "negative_control_rejected": neg_rejected,
        "A": str(A),
        "B": str(B),
        "L_12700": length(12700),
        "L_100000": length(100000),
    }
    print(json.dumps(out, sort_keys=True))
    ok = (
        stats.get("k4_graphs_enumerated") == 64
        and all(
            out[k]
            for k in (
                "k4_fiber_check",
                "formula_agrees_with_table",
                "alphabet_product_below_64",
                "td_structure",
                "composed_simulation",
                "log2_7_bound",
                "analytic_tail",
                "exact_lengths_12700_60000",
                "strictly_below_half_minus_eps",
                "negative_control_rejected",
            )
        )
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
