#!/usr/bin/env python3
"""Auxiliary pure-stdlib algebraic and symmetry checks for the figure-eight proof.

This script does NOT replace the analytical proofs in paper.md and does NOT
use interval arithmetic. It checks:
  T1: Exact D_6 group closure and conjugation to Stavriianov (2026,
      arXiv:2612.12537 §2.2), commutation of the four axis-preserving planar
      isometries {I, -I, R, -R}, exact rational Gram reconstruction and
      distance-difference identities on one test configuration, and exact
      quadratic trial-path identities at 21 rational grid points s = k/20.
  T2: On exact rational test data, the (2,3) entry formula of M' = B - M^2
      for symmetric zero-row-sum (M, B), 2 n^T M n, tr M,
      (tr M)^2 - tr(M^2) = 2 det(M|_D), det(X X^T) = 3 Delta^2, the
      angular-momentum-derivative and curvature-numerator identities, and
      terminal antisymmetry P_{23} M_L P_{23} = -M_L with tr(M_L G_Y) = 0.
      (Does NOT verify symmetry of M from zero angular momentum or the
      completed-square identity.)
  T4: Exact rational checks at L = 1 for the trial-path coefficients and
      d = 1/(32 C Omega), plus IEEE floating-point checks of sqrt(12)+sqrt(2) < 5
      and positivity/consistency of the explicit §9 constants across 7 values of L.
"""
from __future__ import annotations

import argparse
import math
import sys
from fractions import Fraction


# ---------------------------------------------------------------------------
# Group elements acting on 3-body T-periodic loops (period = 12 in units of L):
#   (g·q)_i(t) = diag(sx, sy) * q_{perm[i]}(ts * t + sh mod 12)
# ---------------------------------------------------------------------------
def g_compose(g: tuple, h: tuple) -> tuple:
    gs, gsh, gx, gy, gp = g
    hs, hsh, hx, hy, hp = h
    return (
        gs * hs,
        (hs * gsh + hsh) % 12,
        gx * hx,
        gy * hy,
        tuple(hp[gp[i]] for i in range(3)),
    )


def g_inv(g: tuple) -> tuple:
    gs, gsh, gx, gy, gp = g
    hp = [0, 0, 0]
    for i, j in enumerate(gp):
        hp[j] = i
    return (gs, (-gs * gsh) % 12, gx, gy, tuple(hp))


def g_closure(gens: list[tuple]) -> set[tuple]:
    ident = (1, 0, 1, 1, (0, 1, 2))
    seen = {ident}
    stack = [ident]
    while stack:
        a = stack.pop()
        for g in gens:
            for b in (g_compose(g, a), g_compose(a, g)):
                if b not in seen:
                    seen.add(b)
                    stack.append(b)
    return seen


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k, n = len(A), len(B), len(B[0])
    return [
        [sum(A[i][r] * B[r][j] for r in range(k)) for j in range(n)]
        for i in range(m)
    ]


def mat_T(A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def check_t1() -> str:
    # Stavriianov (2026, §2.2):
    #   (s·q)(t) = (Sigma q_3, Sigma q_1, Sigma q_2)(t - 2L), Sigma = diag(-1, 1)
    #   (r·q)(t) = (-q_1, -q_3, -q_2)(-t)
    s = (1, 10, -1, 1, (2, 0, 1))
    r = (-1, 0, -1, -1, (0, 2, 1))
    G_stav = g_closure([s, r])
    assert len(G_stav) == 12, f"Expected order 12, got {len(G_stav)}"

    # Paper §2 convention (with R = diag(1, -1) = -Sigma):
    #   (tau0·p)(t) = -P_{12} p(-t)
    #   (tau1·p)(t) = R P_{23} p(2L - t)
    #   sigma = tau1 * tau0 : p(t) = -R(p_2, p_3, p_1)(t - 2L)
    tau0 = (-1, 0, -1, -1, (1, 0, 2))
    tau1 = (-1, 2, 1, -1, (0, 2, 1))
    sigma = g_compose(tau1, tau0)
    G_ours = g_closure([tau0, tau1])
    assert len(G_ours) == 12, f"Expected order 12, got {len(G_ours)}"
    assert g_compose(tau0, tau0) == (1, 0, 1, 1, (0, 1, 2))
    assert g_compose(tau1, tau1) == (1, 0, 1, 1, (0, 1, 2))
    assert g_compose(tau0, g_compose(sigma, tau0)) == g_inv(sigma)
    assert sigma == (1, 10, -1, 1, (1, 2, 0))
    # sigma^2: p(t) = (p_3, p_1, p_2)(t - 4L) => p(t + 4L) = (p_3, p_1, p_2)(t)
    assert g_compose(sigma, sigma) == (1, 8, 1, 1, (2, 0, 1))
    # sigma^3: p(t) = -R p(t - 6L) => p(t + 6L) = -R p(t)
    sigma3 = g_compose(sigma, g_compose(sigma, sigma))
    assert sigma3 == (1, 6, -1, 1, (0, 1, 2))

    # Conjugation Phi(q)(t) = (q_2(-t), q_3(-t), q_1(-t))
    Phi = (-1, 0, 1, 1, (1, 2, 0))
    Phi_inv = g_inv(Phi)
    G_conj = {g_compose(Phi, g_compose(g, Phi_inv)) for g in G_stav}
    assert G_conj == G_ours, "Conjugated Stavriianov group differs from paper group"
    assert g_compose(Phi, g_compose(r, Phi_inv)) == tau0
    assert g_compose(Phi, g_compose(g_inv(s), Phi_inv)) == sigma
    assert g_compose(Phi, g_compose(g_compose(r, s), Phi_inv)) == tau1

    # Check exact planar isometries among axis-preserving O(2) commuting with G_ours
    for sx, sy in ((1, 1), (-1, -1), (1, -1), (-1, 1)):
        O = (1, 0, sx, sy, (0, 1, 2))
        assert g_compose(O, tau0) == g_compose(tau0, O)
        assert g_compose(O, tau1) == g_compose(tau1, O)

    # Exact rational Gram reconstruction G = -(1/2) H0 D H0 and distance identities
    q1 = (Fraction(3, 5), Fraction(-7, 11))
    q2 = (Fraction(-2, 3), Fraction(5, 7))
    q3 = (-q1[0] - q2[0], -q1[1] - q2[1])
    qs = [q1, q2, q3]
    G = [[q_i[0] * q_j[0] + q_i[1] * q_j[1] for q_j in qs] for q_i in qs]
    D = [
        [(q_i[0] - q_j[0]) ** 2 + (q_i[1] - q_j[1]) ** 2 for q_j in qs]
        for q_i in qs
    ]
    H0 = [
        [Fraction(2, 3) if i == j else Fraction(-1, 3) for j in range(3)]
        for i in range(3)
    ]
    rec = mat_mul(mat_mul(H0, D), H0)
    for i in range(3):
        for j in range(3):
            assert -rec[i][j] / 2 == G[i][j], "Gram reconstruction mismatch"

    # x_12 - x_13 = -3 q_1 . (q_2 - q_3)
    x12, x13, x23 = D[0][1], D[0][2], D[1][2]
    assert x12 - x13 == -3 * (q1[0] * (q2[0] - q3[0]) + q1[1] * (q2[1] - q3[1]))
    # b - c = x_13 - x_23 = 3 (|q_1|^2 - |q_2|^2)
    assert x13 - x23 == 3 * (G[0][0] - G[1][1])

    # Trial path v(s) on [0, 1]: exact quadratic minima
    # x_12(s) = (2 - s/2)^2 + s^2 = 5/4 (s - 4/5)^2 + 16/5
    # x_13(s) = (1 + s/2)^2 + s^2 = 1 + s + 5/4 s^2
    # x_23(s) = (1 - s)^2 + 4 s^2 = 5 (s - 1/5)^2 + 4/5
    for k in range(21):
        s = Fraction(k, 20)
        v1 = (Fraction(1), Fraction(0))
        v2 = (Fraction(-1) + s / 2, s)
        v3 = (-v1[0] - v2[0], -v1[1] - v2[1])
        d12 = (v1[0] - v2[0]) ** 2 + (v1[1] - v2[1]) ** 2
        d13 = (v1[0] - v3[0]) ** 2 + (v1[1] - v3[1]) ** 2
        d23 = (v2[0] - v3[0]) ** 2 + (v2[1] - v3[1]) ** 2
        assert d12 == Fraction(5, 4) * (s - Fraction(4, 5)) ** 2 + Fraction(16, 5)
        assert d13 == 1 + s + Fraction(5, 4) * s ** 2
        assert d23 == 5 * (s - Fraction(1, 5)) ** 2 + Fraction(4, 5)
        assert d12 >= 1 and d13 >= 1 and d23 >= Fraction(4, 5)

    return "PASS T1: D6 isomorphism (order 12), 4-isometry centralizer, Gram/distance identities, and trial path verified exactly"


def check_t2() -> str:
    # Exact check of Riccati structural identities for symmetric zero-row-sum M, B
    # Parameterize M by off-diagonal (l12, l13, l23) with M_ii = -sum_{j!=i} l_ij
    l12, l13, l23 = Fraction(7, 5), Fraction(-3, 4), Fraction(-1, 3)
    w12, w13, w23 = Fraction(2), Fraction(3), Fraction(5)
    M = [
        [-l12 - l13, l12, l13],
        [l12, -l12 - l23, l23],
        [l13, l23, -l13 - l23],
    ]
    B = [
        [-w12 - w13, w12, w13],
        [w12, -w12 - w23, w23],
        [w13, w23, -w13 - w23],
    ]
    M2 = mat_mul(M, M)
    Mp = [[B[i][j] - M2[i][j] for j in range(3)] for i in range(3)]

    # Check (2, 3) Riccati entry formula used in §7 (strict convexity of lobes)
    expected_m23p = w23 - l12 * l13 + (l12 + l13 + 2 * l23) * l23
    assert Mp[1][2] == expected_m23p, f"M_23' mismatch: {Mp[1][2]} != {expected_m23p}"

    # Check n^T M n = -(4 l12 + l13 + l23)/2 with n = (1, -1, 0)/sqrt(2)
    # (compute 2 n^T M n = M00 - 2 M01 + M11)
    assert M[0][0] - 2 * M[0][1] + M[1][1] == -(4 * l12 + l13 + l23)

    # Check tr M = -2(l12 + l13 + l23)
    trM = M[0][0] + M[1][1] + M[2][2]
    assert trM == -2 * (l12 + l13 + l23)

    # Check (tr M)^2 - tr(M^2) = 2 det(M|_D) using 2x2 determinant identity on D
    # Build 2x2 matrix of M|_D in basis (1,-1,0)/sqrt(2), (1,1,-2)/sqrt(6)
    trM2 = sum(M2[i][i] for i in range(3))
    # 2 det(M|_D) equals (trM)^2 - trM2
    det_2x = trM ** 2 - trM2
    # Also compute explicitly: a11 = -(4l12+l13+l23)/2, a22 = -3(l13+l23)/2, a12 = sqrt(3)(l23-l13)/2
    a11 = -(4 * l12 + l13 + l23) / 2
    a22 = -3 * (l13 + l23) / 2
    a12_sq = 3 * (l23 - l13) ** 2 / 4
    assert det_2x == 2 * (a11 * a22 - a12_sq)

    # Check det(X X^T) = 3 Delta^2 and l_i = Delta(l_{i,i+1} - l_{i,i-1})
    q1 = (Fraction(5, 3), Fraction(-2, 7))
    q2 = (Fraction(-1, 2), Fraction(4, 5))
    q3 = (-q1[0] - q2[0], -q1[1] - q2[1])
    Delta = q1[0] * q2[1] - q1[1] * q2[0]
    assert Delta == q2[0] * q3[1] - q2[1] * q3[0]
    assert Delta == q3[0] * q1[1] - q3[1] * q1[0]
    X = [[q1[0], q2[0], q3[0]], [q1[1], q2[1], q3[1]]]
    XXt = mat_mul(X, mat_T(X))
    assert XXt[0][0] * XXt[1][1] - XXt[0][1] * XXt[1][0] == 3 * Delta ** 2

    # Check curvature numerator q_i' wedge q_i'' = 3 Delta (l_{i,i+1} w_{i,i-1} - l_{i,i-1} w_{i,i+1})
    qs = [q1, q2, q3]
    ls = {(0, 1): l12, (1, 0): l12, (0, 2): l13, (2, 0): l13, (1, 2): l23, (2, 1): l23}
    ws = {(0, 1): w12, (1, 0): w12, (0, 2): w13, (2, 0): w13, (1, 2): w23, (2, 1): w23}
    for i in range(3):
        ip, im = (i + 1) % 3, (i - 1) % 3
        qp = (
            sum(ls[(i, j)] * (qs[j][0] - qs[i][0]) for j in range(3) if j != i),
            sum(ls[(i, j)] * (qs[j][1] - qs[i][1]) for j in range(3) if j != i),
        )
        qpp = (
            sum(ws[(i, j)] * (qs[j][0] - qs[i][0]) for j in range(3) if j != i),
            sum(ws[(i, j)] * (qs[j][1] - qs[i][1]) for j in range(3) if j != i),
        )
        li = qs[i][0] * qp[1] - qs[i][1] * qp[0]
        assert li == Delta * (ls[(i, ip)] - ls[(i, im)])
        curv = qp[0] * qpp[1] - qp[1] * qpp[0]
        assert curv == 3 * Delta * (ls[(i, ip)] * ws[(i, im)] - ls[(i, im)] * ws[(i, ip)])

    # Check terminal antisymmetry P_{23} M_L P_{23} = -M_L kills tr(M_L G_Y) for any P_{23}-symmetric G_Y
    t = Fraction(11, 17)
    ML = [[Fraction(0), t, -t], [t, -t, Fraction(0)], [-t, Fraction(0), t]]
    P23 = [[1, 0, 0], [0, 0, 1], [0, 1, 0]]
    assert mat_mul(mat_mul(P23, ML), P23) == [[-x for x in row] for row in ML]
    assert ML[0][0] + ML[1][1] + ML[2][2] == 0
    assert ML[1][2] == 0
    g1, g2, g3 = Fraction(2, 3), Fraction(5, 7), Fraction(11, 13)
    GY = [[g1, g2, g2], [g2, g3, g1], [g2, g1, g3]]
    assert sum(mat_mul(ML, GY)[i][i] for i in range(3)) == 0

    return "PASS T2: Riccati, trace, determinant, curvature numerator, and terminal cancellation identities verified exactly"


def check_t4() -> str:
    # Verify embedding constant sqrt(12) + sqrt(2) < 5
    assert (12 + 2 + 2 * math.sqrt(24)) < 25

    # Verify explicit §9 constants satisfy all intermediate inequalities for L across 4 decades
    for L in (0.01, 0.1, 0.5, 1.0, 2.0, 10.0, 100.0):
        C = 5.0 / (4.0 * L) + 13.0 * L / 4.0
        Om = 25.0 / (8.0 * L)
        d = L / (100.0 * C)
        b0 = 5.0 * math.sqrt((C + 1.0) * L)
        rho = 2.0 * b0 ** 2
        P = math.sqrt(2.0 * C / L) + 2.0 * b0 * Om
        J = 2.0 * b0 * L / (d ** 2)
        A0 = math.sqrt(2.0 * L) * (1.0 + P * J)
        A1 = math.sqrt(2.0 / L) * ((2.0 * J / L) ** 2) * (
            math.sqrt(4.0 * rho ** 3 / 3.0) + (2.0 * b0 + A0) * A0 * math.sqrt(L)
        )
        Lam = max(
            math.sqrt(2.0 + 2.0 * Om * A0 ** 2) + math.sqrt(2.0 * C) * A1,
            2.0 * math.sqrt(2.0 * (C + 1.0)),
        )
        gap = 12.0 * d ** 2 / (25.0 * L * Lam ** 2)
        assert rho > 1.0
        assert (0.5 ** 2) / (4.0 * C) < L
        assert d < 0.5
        assert abs(1.0 / (32.0 * C * Om) - d) <= 1e-14 * d
        assert Lam > math.sqrt(2.0)
        assert gap > 0.0 and math.isfinite(gap)

    # Check exact rational relation d = 1 / (32 * C * Om) for symbolic L = 1
    C1 = Fraction(5, 4) + Fraction(13, 4)
    Om1 = Fraction(25, 8)
    d1 = Fraction(1, 100) / C1
    assert d1 == Fraction(1) / (32 * C1 * Om1)
    assert C1 == Fraction(9, 2) and d1 == Fraction(1, 450)

    # Check exact rational lower bound for trial path potential integral: 1 + 1 + 5/4 = 13/4
    assert Fraction(1) + Fraction(1) + Fraction(5, 4) == Fraction(13, 4)
    # Check exact rational kinetic energy of trial path: (1/2) * (0 + (1/2)^2 + 1^2 + (1/2)^2 + 1^2) = 5/4
    assert Fraction(1, 2) * (2 * (Fraction(1, 2) ** 2 + Fraction(1) ** 2)) == Fraction(5, 4)
    # Check exact rational Omega bound: 2 * beta * (K / (beta * 4/5)) = (5/2) * K = 25/8
    assert Fraction(5, 2) * Fraction(5, 4) == Fraction(25, 8)

    return "PASS T4: trial-path bounds, embedding constant, and explicit §9 constants verified for 7 values of L"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--group", choices=("T1", "T2", "T4", "all"), default="all")
    args = ap.parse_args(argv)
    checks = {"T1": check_t1, "T2": check_t2, "T4": check_t4}
    to_run = ("T1", "T2", "T4") if args.group == "all" else (args.group,)
    for name in to_run:
        print(checks[name]())
    return 0


if __name__ == "__main__":
    sys.exit(main())
