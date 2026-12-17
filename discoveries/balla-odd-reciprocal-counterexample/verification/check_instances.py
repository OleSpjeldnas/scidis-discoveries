#!/usr/bin/env python3
"""Exact integer and asymptotic sanity checks for the W(q) equiangular-lines family.

Verifies:
1. Boundary cases m = 0, 1 and counterexample instances m = 2..5.
2. Isometric embedding dimension interval for m = 2 (k = 8): 50,226 <= d' <= 60,134.
3. Asymptotic convergence of n / max(binom, linear) -> 4/3 and linear additive gap growth.
"""

from __future__ import annotations

import math


def compute_params(m: int) -> dict[str, int]:
    q = 2 ** (2 * m + 1)
    k = 2 ** (m + 1)
    n = 2 * (q + 1) * (q**2 + 1)
    assert (q * (q + 1) ** 2) % 2 == 0
    f = (q * (q + 1) ** 2) // 2
    d = n - f
    binom_term = math.comb(4 * k**2 + 4 * k, 2)
    linear_term = ((k + 1) * (d - 1)) // k
    bound = max(binom_term, linear_term)
    # Largest d' >= d with floor((k + 1) * (d' - 1) / k) < n
    d_embed_max = 1 + (k * n - 1) // (k + 1)
    return {
        "m": m,
        "q": q,
        "k": k,
        "alpha_inv": 2 * k + 1,
        "n": n,
        "f": f,
        "d": d,
        "binom_term": binom_term,
        "linear_term": linear_term,
        "bound": bound,
        "margin": n - bound,
        "d_embed_max": d_embed_max,
    }


def main() -> None:
    # 1. Boundary cases m = 0 and m = 1
    p0 = compute_params(0)
    assert (p0["k"], p0["n"], p0["d"]) == (2, 30, 21)
    assert p0["linear_term"] == 30 and p0["binom_term"] == 276
    assert p0["n"] < p0["bound"]

    p1 = compute_params(1)
    assert (p1["k"], p1["n"], p1["d"]) == (4, 1170, 846)
    assert p1["linear_term"] == 1056 and p1["binom_term"] == 3160
    assert p1["n"] > p1["linear_term"] and p1["n"] < p1["binom_term"]

    # 2. Smallest counterexample m = 2 and its embedding interval
    p2 = compute_params(2)
    assert (p2["q"], p2["k"], p2["alpha_inv"]) == (32, 8, 17)
    assert (p2["n"], p2["f"], p2["d"]) == (67650, 17424, 50226)
    assert (p2["binom_term"], p2["linear_term"]) == (41328, 56503)
    assert p2["margin"] == 11147
    assert p2["d_embed_max"] == 60134
    for dp in (50226, 50227, 60134):
        assert max(p2["binom_term"], ((8 + 1) * (dp - 1)) // 8) < p2["n"]
    assert ((8 + 1) * (60135 - 1)) // 8 == p2["n"]

    # 3. Exact higher instances m = 3, 4, 5
    p3 = compute_params(3)
    assert (p3["k"], p3["n"], p3["d"]) == (16, 4227330, 3162306)
    assert (p3["binom_term"], p3["linear_term"], p3["margin"]) == (591328, 3359949, 867381)

    p4 = compute_params(4)
    assert (p4["k"], p4["n"], p4["d"]) == (32, 268960770, 201589506)
    assert (p4["binom_term"], p4["linear_term"], p4["margin"]) == (
        8918976,
        207889177,
        61071593,
    )

    p5 = compute_params(5)
    assert p5["margin"] > 0

    # 4. Asymptotic check: ratio -> 4/3 and additive gap / d -> 1/3
    p40 = compute_params(40)
    ratio = p40["n"] / p40["bound"]
    gap_frac = p40["margin"] / p40["d"]
    assert abs(ratio - 4.0 / 3.0) < 1e-12
    assert abs(gap_frac - 1.0 / 3.0) < 1e-12

    print("ALL CHECKS PASSED: m=0..5 exact bounds, m=2 interval [50226, 60134], ratio->4/3")


if __name__ == "__main__":
    main()
