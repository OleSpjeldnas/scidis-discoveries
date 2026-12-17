#!/usr/bin/env python3
"""Exact rational verifier for the De Bruijn LMI necessity proof (Conjecture 1).

Checks, in exact rational arithmetic (fractions.Fraction):
  1. Lemma 1(a) interior FTG(T) LMI positivity on 60 seeded random systems
     with random zero patterns in B_h and discontinuous piecewise-linear feedback
     (no stability assumed).
  2. Full pipeline (H_T) -> FTG(T) -> De Bruijn(T) LMIs (13) on three concrete
     instances:
       - I1_mixed_B1_zero: M=2, B_1=0, B_2!=0, T=3 (30 FTG, 16 De Bruijn LMIs)
       - I2_mode_dependent_embedding: M=2, block-input embedding of MDFS, T=1 (6 FTG, 4 De Bruijn LMIs)
       - I3_M3_mixed: M=3, B_2=0, T=4 (363 FTG, 243 De Bruijn LMIs)
  3. Fixed-order l=0 converse counterexample:
       A_1 = (3/4)[[1,0],[1,0]], A_2 = (3/4)[[0,-1],[0,1]], B_1 = B_2 = 0,
       verifying ||A_1||_inf = ||A_2||_inf = 3/4 < 1, 90-degree rotation symmetry
       R A_1 R^T = A_2 and R A_2 R^T = A_1, and failure of I_2 - A_1 A_1^T > 0
       (squared operator norm 9/8 > 1).

Words use most-recent-mode-first convention: w = (sigma(r-1), ..., sigma(0)).
Exits 0 iff all checks pass; exits 1 otherwise.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import random
import sys
from fractions import Fraction as Fr


def zeros(r: int, c: int) -> list[list[Fr]]:
    return [[Fr(0)] * c for _ in range(r)]


def eye(n: int) -> list[list[Fr]]:
    return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]


def mat(rows: list[list[int | Fr]]) -> list[list[Fr]]:
    return [[Fr(v) for v in row] for row in rows]


def transpose(a: list[list[Fr]]) -> list[list[Fr]]:
    return [list(col) for col in zip(*a)]


def mul(a: list[list[Fr]], b: list[list[Fr]]) -> list[list[Fr]]:
    bt = transpose(b)
    return [[sum((x * y for x, y in zip(row, col)), Fr(0)) for col in bt] for row in a]


def add(a: list[list[Fr]], b: list[list[Fr]]) -> list[list[Fr]]:
    return [[x + y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def sub(a: list[list[Fr]], b: list[list[Fr]]) -> list[list[Fr]]:
    return [[x - y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def scale(s: Fr, a: list[list[Fr]]) -> list[list[Fr]]:
    return [[s * x for x in row] for row in a]


def block(
    a: list[list[Fr]], b: list[list[Fr]], c: list[list[Fr]], d: list[list[Fr]]
) -> list[list[Fr]]:
    return [ra + rb for ra, rb in zip(a, b)] + [rc + rd for rc, rd in zip(c, d)]


def frob2(a: list[list[Fr]]) -> Fr:
    return sum((x * x for row in a for x in row), Fr(0))


def inf_norm(a: list[list[Fr]]) -> Fr:
    return max(sum((abs(x) for x in row), Fr(0)) for row in a)


def pd_min_pivot(s: list[list[Fr]]) -> Fr:
    """Exact unpivoted symmetric Gaussian elimination; positive iff strictly PD."""
    n = len(s)
    a = [row[:] for row in s]
    for i in range(n):
        for j in range(n):
            if a[i][j] != a[j][i]:
                raise ValueError("Matrix is not symmetric")
    mp: Fr | None = None
    for k in range(n):
        p = a[k][k]
        mp = p if mp is None or p < mp else mp
        if p <= 0:
            return p
        for i in range(k + 1, n):
            f = a[i][k] / p
            if f:
                for j in range(k, n):
                    a[i][j] -= f * a[k][j]
    assert mp is not None
    return mp


def col_vec(v: list[Fr]) -> list[list[Fr]]:
    return [[x] for x in v]


def hstack(cols: list[list[list[Fr]]]) -> list[list[Fr]]:
    return [[c[i][0] for c in cols] for i in range(len(cols[0]))]


def trajectories(A, B, phi, n: int, depth: int):
    """Compute X[w], U[w] for words |w| <= depth (U for |w| < depth)."""
    M = len(A)
    X: dict[tuple[int, ...], list[list[Fr]]] = {(): eye(n)}
    U: dict[tuple[int, ...], list[list[Fr]]] = {}
    for r in range(depth):
        for w in itertools.product(range(M), repeat=r):
            Xw = X[w]
            us = [phi([Xw[k][i] for k in range(n)]) for i in range(n)]
            U[w] = hstack([col_vec(u) for u in us])
            for h in range(M):
                X[(h,) + w] = add(mul(A[h], Xw), mul(B[h], U[w]))
    return X, U


def lmi_block(Pdst, A, Psrc, B, Ksrc):
    off = add(mul(A, Psrc), mul(B, Ksrc))
    return block(Pdst, off, transpose(off), Psrc)


def ftg_solution(X, U, n: int, T: int, eps: Fr, c: int):
    P = {}
    K = {}
    for w, Xw in X.items():
        if len(w) <= T:
            P[w] = add(mul(Xw, transpose(Xw)), scale(eps * Fr(c) ** len(w), eye(n)))
            K[w] = mul(U[w], transpose(Xw))
    return P, K


def check_ftg(A, B, P, K, T: int, M: int, leaf: bool = True):
    cnt = 0
    mn: Fr | None = None
    for w in P:
        if len(w) == T and not leaf:
            continue
        for h in range(M):
            dst = P[(h,) + w] if len(w) < T else P[()]
            p = pd_min_pivot(lmi_block(dst, A[h], P[w], B[h], K[w]))
            cnt += 1
            mn = p if mn is None or p < mn else mn
    return cnt, mn


def debruijn_from_ftg(P, K, T: int, M: int):
    Pd, Kd = {}, {}
    for ih in itertools.product(range(M), repeat=T):
        Pd[ih] = P[ih[:0]]
        Kd[ih] = K[ih[:0]]
        for r in range(1, T + 1):
            Pd[ih] = add(Pd[ih], P[ih[:r]])
            Kd[ih] = add(Kd[ih], K[ih[:r]])
    return Pd, Kd


def check_debruijn(A, B, Pd, Kd, l: int, M: int):
    cnt = 0
    mn: Fr | None = None
    for ih in Pd:
        for h in range(M):
            dst = Pd[((h,) + ih[:-1]) if l > 0 else ()]
            p = pd_min_pivot(lmi_block(dst, A[h], Pd[ih], B[h], Kd[ih]))
            cnt += 1
            mn = p if mn is None or p < mn else mn
    return cnt, mn


def digest(obj) -> str:
    s = json.dumps(obj, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def ser(a: list[list[Fr]]) -> list[list[str]]:
    return [[str(x) for x in row] for row in a]


def run_instance(name: str, A, B, phi, n: int, Tmax: int, note: str):
    M = len(A)
    T: int | None = None
    X = U = None
    worst = Fr(0)
    for t in range(Tmax + 1):
        X, U = trajectories(A, B, phi, n, t + 1)
        worst = max(frob2(X[w]) for w in X if len(w) == t + 1)
        if worst <= Fr(1, 2):
            T = t
            break
    if T is None or X is None or U is None:
        raise RuntimeError(f"{name}: no basis contraction up to Tmax={Tmax}")
    c = 1 + max(int(frob2(a)) + 1 for a in A)
    eps = Fr(1, 4 * c ** (T + 1))
    P, K = ftg_solution(X, U, n, T, eps, c)
    n_ftg, mp_ftg = check_ftg(A, B, P, K, T, M)
    Pd, Kd = debruijn_from_ftg(P, K, T, M)
    n_db, mp_db = check_debruijn(A, B, Pd, Kd, T, M)
    ok = (mp_ftg is not None and mp_ftg > 0) and (mp_db is not None and mp_db > 0)
    return {
        "name": name,
        "note": note,
        "M": M,
        "n": n,
        "m": len(B[0][0]),
        "A": [ser(a) for a in A],
        "B": [ser(b) for b in B],
        "T_basis_contraction": T,
        "worst_leaf_frobenius_sq": str(worst),
        "c": c,
        "eps": str(eps),
        "ftg_lmis_checked": n_ftg,
        "ftg_min_pivot_positive": bool(mp_ftg is not None and mp_ftg > 0),
        "debruijn_order_l": T,
        "debruijn_lmis_checked": n_db,
        "debruijn_min_pivot_positive": bool(mp_db is not None and mp_db > 0),
        "debruijn_solution_sha256": digest(
            {
                "P": {str(k): ser(v) for k, v in Pd.items()},
                "K": {str(k): ser(v) for k, v in Kd.items()},
            }
        ),
        "pass": ok,
    }


def absf(x: Fr) -> Fr:
    return x if x >= 0 else -x


def instances():
    out = []
    # I1: mixed B (B_1 = 0, B_2 != 0)
    A = [
        mat([[Fr(1, 2), Fr(-1, 2)], [Fr(1, 2), Fr(1, 2)]]),
        mat([[Fr(1, 2), 1], [0, Fr(3, 2)]]),
    ]
    B = [mat([[0], [0]]), mat([[0], [1]])]
    phi = lambda x: [-Fr(1, 4) * x[0] - Fr(3, 2) * x[1] + Fr(1, 8) * absf(x[0])]
    out.append(
        (
            "I1_mixed_B1_zero",
            A,
            B,
            phi,
            2,
            8,
            "M=2, B_1=0, B_2!=0; nonlinear (|x_1|) mode-independent controller",
        )
    )
    # I2: mode-dependent system embedded with block inputs Btilde_h = b_h e_h^T
    A = [
        mat([[2, 1], [Fr(1, 2), Fr(1, 2)]]),
        mat([[Fr(1, 2), Fr(1, 2)], [1, 2]]),
    ]
    B = [mat([[1, 0], [0, 0]]), mat([[0, 0], [0, 1]])]
    phi = lambda x: [
        -2 * x[0] - x[1] + Fr(1, 8) * absf(x[1]),
        -x[0] - 2 * x[1] + Fr(1, 8) * absf(x[0]),
    ]
    out.append(
        (
            "I2_mode_dependent_embedding",
            A,
            B,
            phi,
            2,
            8,
            "mode-dependent system embedded via block inputs Btilde_1=[b_1,0], Btilde_2=[0,b_2]",
        )
    )
    # I3: M = 3, mixed actuation, nonlinear controller
    A = [
        mat([[1, 1], [0, 1]]),
        mat([[Fr(1, 2), 0], [Fr(1, 4), Fr(1, 2)]]),
        mat([[Fr(1, 2), 0], [0, Fr(5, 4)]]),
    ]
    B = [mat([[0], [1]]), mat([[0], [0]]), mat([[0], [1]])]
    phi = lambda x: [-x[0] - 2 * x[1] + Fr(1, 8) * absf(x[1])]
    out.append(
        ("I3_M3_mixed", A, B, phi, 2, 6, "M=3, B_2=0; nonlinear controller")
    )
    return out


def random_stress(seed: int, trials: int):
    """Check interior FTG(T) LMIs on seeded random systems and discontinuous phi."""
    rng = random.Random(seed)
    total = 0
    okc = 0
    for _ in range(trials):
        M = rng.randint(1, 3)
        n = rng.randint(1, 3)
        m = rng.randint(1, 2)
        rq = lambda: Fr(rng.randint(-6, 6), rng.randint(1, 4))
        A = [[[rq() for _ in range(n)] for _ in range(n)] for _ in range(M)]
        B = [
            [[rq() if rng.random() < 0.7 else Fr(0) for _ in range(m)] for _ in range(n)]
            for _ in range(M)
        ]
        G1 = [[rq() for _ in range(n)] for _ in range(m)]
        G2 = [[rq() for _ in range(n)] for _ in range(m)]
        j = rng.randrange(n)

        def phi(x, G1=G1, G2=G2, j=j):
            G = G1 if x[j] >= 0 else G2
            return [sum((g * xi for g, xi in zip(row, x)), Fr(0)) for row in G]

        T = rng.randint(1, 2)
        X, U = trajectories(A, B, phi, n, T + 1)
        c = 1 + max(int(frob2(a)) + 1 for a in A)
        P, K = ftg_solution(X, U, n, T, Fr(1, 7), c)
        cnt, mp = check_ftg(A, B, P, K, T, M, leaf=False)
        total += cnt
        okc += 1 if (cnt == 0 or (mp is not None and mp > 0)) else 0
    return {
        "seed": seed,
        "trials": trials,
        "nonleaf_lmis_checked": total,
        "trials_all_pd": okc,
        "pass": okc == trials,
    }


def check_l0_counterexample():
    """Verify the fixed-order l=0 converse counterexample in exact rationals."""
    A1 = scale(Fr(3, 4), mat([[1, 0], [1, 0]]))
    A2 = scale(Fr(3, 4), mat([[0, -1], [0, 1]]))
    R = mat([[0, -1], [1, 0]])
    Rt = transpose(R)

    inf1 = inf_norm(A1)
    inf2 = inf_norm(A2)
    rot_swap_1 = mul(mul(R, A1), Rt) == A2
    rot_swap_2 = mul(mul(R, A2), Rt) == A1

    # Since A1 A1^T is rank-1 with nonzero entry trace(A1 A1^T) = 9/8,
    # ||A1||_2^2 = 9/8 > 1 and I_2 - A1 A1^T is not positive definite.
    gram1 = mul(A1, transpose(A1))
    sq_norm_1 = gram1[0][0] + gram1[1][1]
    min_piv_diff = pd_min_pivot(sub(eye(2), gram1))

    ok = (
        inf1 == Fr(3, 4)
        and inf2 == Fr(3, 4)
        and inf1 < 1
        and inf2 < 1
        and rot_swap_1
        and rot_swap_2
        and sq_norm_1 == Fr(9, 8)
        and sq_norm_1 > 1
        and min_piv_diff <= 0
    )
    return {
        "inf_norm_A1": str(inf1),
        "inf_norm_A2": str(inf2),
        "rotation_swaps_modes": rot_swap_1 and rot_swap_2,
        "sq_spectral_bound_A1": str(sq_norm_1),
        "identity_minus_A1A1T_not_pd": min_piv_diff <= 0,
        "pass": ok,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Exact rational verifier for De Bruijn LMI necessity certificates."
    )
    ap.add_argument("--out", help="Optional path to write JSON output.")
    args = ap.parse_args(argv)

    res = [run_instance(*inst) for inst in instances()]
    stress = random_stress(20261209, 60)
    l0 = check_l0_counterexample()
    all_pass = all(r["pass"] for r in res) and stress["pass"] and l0["pass"]

    cert = {
        "claim": (
            "RFS => FTG(T) feasible (trajectory-covariance) => "
            "De Bruijn(T) LMIs (13) feasible (phase averaging); Conjecture 1"
        ),
        "word_convention": "most recent mode first; De Bruijn successor of ih under h is (h, ih^-)",
        "instances": res,
        "lemma_L1_random_stress": stress,
        "l0_counterexample": l0,
        "all_pass": all_pass,
    }

    if args.out:
        with open(args.out, "w", encoding="utf-8") as fh:
            json.dump(cert, fh, sort_keys=True, indent=2)
            fh.write("\n")

    print(json.dumps(cert, sort_keys=True, indent=2))
    return 0 if all_pass else 1


if __name__ == "__main__":
    sys.exit(main())
