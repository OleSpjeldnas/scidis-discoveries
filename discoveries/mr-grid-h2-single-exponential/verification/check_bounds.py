#!/usr/bin/env python3
"""Auxiliary check for mr-grid-h2-single-exponential.

1. Verifies the recursive bit-length bounds klrDim(k) <= 3 * 2^{k+1},
   gammaDim(k) <= 16 * 2^{k+1}, and gammaDim(ceil(log2 n) - 1) <= 32 * n
   for all integers 2 <= n <= 4096.
2. Evaluates the explicit 4-block labeling gammaLabel on K_{n,n} for n = 2, 3, 4
   and exhaustively verifies GoodLabeling across all simple cycles and all
   pairs of edge-disjoint simple cycles sharing at most one vertex.
"""

from __future__ import annotations

import math
from itertools import combinations, permutations


def klr_dim(k: int) -> int:
    if k == 0:
        return 1
    k_prev = k - 1
    return (1 << (k_prev + 2)) + (1 << (k_prev + 1)) + klr_dim(k_prev)


def gamma_dim(k: int) -> int:
    if k == 0:
        return 1
    k_prev = k - 1
    return (1 << (k_prev + 2)) + (1 << (k_prev + 2)) + 4 * klr_dim(k_prev) + gamma_dim(k_prev)


def klr_label(k: int, r: int, c: int) -> int:
    """Bit-packed F_2-vector label of length klr_dim(k)."""
    if k == 0:
        return 1 if (r == 0 and c == 0) else 0
    k_prev = k - 1
    m = 1 << (k_prev + 1)
    dim_b1 = 1 << (k_prev + 2)
    dim_b2 = m
    b1 = (1 << r) if c < m else 0
    b2 = (1 << (c % m)) if r < m else 0
    b3 = klr_label(k_prev, r % m, c % m)
    return b1 | (b2 << dim_b1) | (b3 << (dim_b1 + dim_b2))


def gamma_label(k: int, r: int, c: int) -> int:
    """Bit-packed F_2-vector label of length gamma_dim(k)."""
    if k == 0:
        return 1 if (r == 0 and c == 0) else 0
    k_prev = k - 1
    m = 1 << (k_prev + 1)
    dim_b1 = 1 << (k_prev + 2)
    dim_b2 = 1 << (k_prev + 2)
    kd = klr_dim(k_prev)
    b1 = (1 << r) if c < m else 0
    b2 = (1 << c) if r < m else 0
    q_idx = (2 if r < m else 0) + (1 if c < m else 0)
    klr_val = klr_label(k_prev, r % m, c % m)
    b3 = klr_val << (q_idx * kd)
    b4 = gamma_label(k_prev, r % m, c % m)
    return b1 | (b2 << dim_b1) | (b3 << (dim_b1 + dim_b2)) | (b4 << (dim_b1 + dim_b2 + 4 * kd))


def enumerate_simple_cycles(n: int) -> list[tuple[frozenset[tuple[int, int]], frozenset[tuple[str, int]]]]:
    """Enumerate all simple cycles in K_{n,n} (canonicalized by edge set)."""
    seen_edges: set[frozenset[tuple[int, int]]] = set()
    cycles: list[tuple[frozenset[tuple[int, int]], frozenset[tuple[str, int]]]] = []
    for length in range(2, n + 1):
        for rows in combinations(range(n), length):
            r0 = rows[0]
            for r_rest in permutations(rows[1:]):
                r_seq = (r0,) + r_rest
                for cols in combinations(range(n), length):
                    for c_seq in permutations(cols):
                        edges = []
                        for i in range(length):
                            edges.append((r_seq[i], c_seq[i]))
                            edges.append((r_seq[(i + 1) % length], c_seq[i]))
                        eset = frozenset(edges)
                        if eset in seen_edges:
                            continue
                        seen_edges.add(eset)
                        vset = frozenset(
                            [("r", r) for r in r_seq] + [("c", c) for c in c_seq]
                        )
                        cycles.append((eset, vset))
    return cycles


def main() -> int:
    # 1. Dimension bounds for 2 <= n <= 4096
    for k in range(13):
        assert klr_dim(k) <= 3 * (1 << (k + 1)), f"klr_dim({k}) exceeded bound"
        assert gamma_dim(k) <= 16 * (1 << (k + 1)), f"gamma_dim({k}) exceeded bound"

    for n in range(2, 4097):
        m = math.ceil(math.log2(n))
        k = m - 1
        assert n <= (1 << (k + 1)) < 2 * n
        assert gamma_dim(k) <= 32 * n, f"gamma_dim({k}) > 32 * {n}"

    # 2. Exhaustive GoodLabeling check for n = 2, 3, 4
    for n in (2, 3, 4):
        k = math.ceil(math.log2(n)) - 1
        labels = {(r, c): gamma_label(k, r, c) for r in range(n) for c in range(n)}
        cycles = enumerate_simple_cycles(n)
        sums: list[int] = []
        for eset, _ in cycles:
            s = 0
            for e in eset:
                s ^= labels[e]
            assert s != 0, f"Zero cycle sum for n={n}: {eset}"
            sums.append(s)

        for i in range(len(cycles)):
            e1, v1 = cycles[i]
            s1 = sums[i]
            for j in range(i + 1, len(cycles)):
                e2, v2 = cycles[j]
                if e1.isdisjoint(e2) and len(v1 & v2) <= 1:
                    assert (s1 ^ sums[j]) != 0, f"Zero cycle-pair sum for n={n}"

    print("ALL CHECKS PASSED: dim_bounds_n_2_to_4096=OK good_labeling_n_2_to_4=OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
