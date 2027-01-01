"""Exact rational arithmetic checks supporting Theorems T1, T4/T5 (margins for T5),
the demoted cited compliance bound (T2, alternative proof), and the demoted cited
bounded-Laplacian corollary (T3, alternative proof).

Python 3 standard library only (fractions, math). Run with assertions enabled:
    python3 verification/verify_checks.py

These checks verify closed-form algebraic identities, exact truncated O(eps^2)
binomial-series coefficients derived from the analytic formula in T1 Section 4.1,
exact bivariate polynomial identities in Q[t, z] for the Appendix B transform
(with an explicit negative control rejecting a cubic mutation), nonunit-radius
R^4 scaling regressions for T2 (R = 1/2, 1, 2, 10), and the explicit numerical
margins used in T5's range r >= 10^60, 0 <= r(p - 3) <= 1/10. They are
supporting arithmetic checks and do not replace the analytical proofs.
"""
from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def radial_poly_int(k: int) -> F:
    """Exact value of int_0^1 (1 - x^{2/3})^k dx = 3 int_0^1 r^2 (1 - r^2)^k dr."""
    return sum((-1) ** j * comb(k, j) * F(3, 3 + 2 * j) for j in range(k + 1))


def check_t1_identities() -> None:
    # phi = (1 - r^2)/6, K1 = (1 - r^2)^2/120
    ratio = (radial_poly_int(3) / (6 * 120)) / (
        (radial_poly_int(2) / 36) * (radial_poly_int(1) / 6)
    )
    assert ratio == F(1, 2), ratio

    # Cross-term constant H = ||Delta v||_2^2 ||S||_2^2 / (81 ||v||_2^2) = 793/525
    # for v(r) = (1 - r^2)^2 (1 - r^2/3), S(s) = 3(1 - s^{2/3})/2.
    # v(r) = 1 - (7/3)r^2 + (5/3)r^4 - (1/3)r^6
    # Delta v(r) = -14 + (100/3)r^2 - 14 r^4  (using Delta(r^{2j}) = 2j(2j+1) r^{2j-2})
    def int_r2_poly_prod(p, q):
        total = F(0)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                total += a * b * F(3, 3 + 2 * (i + j))
        return total

    v = [F(1), F(-7, 3), F(5, 3), F(-1, 3)]
    dv = [F(-14), F(100, 3), F(-14)]
    S = [F(3, 2), F(-3, 2)]
    H = (int_r2_poly_prod(dv, dv) * int_r2_poly_prod(S, S)) / (
        81 * int_r2_poly_prod(v, v)
    )
    assert H == F(793, 525), H

    # Exact truncated series in Q[e]/(e^3) for the balanced variation formula in
    # Section 4.1 with a = (1+e)/2, b = (1-e)/2, t_a = 1+e/2, t_b = 1-e/2.
    # For any rational exponent alpha, (1+e)^alpha = 1 + alpha*e + alpha*(alpha-1)/2*e^2 + O(e^3).
    def trunc_mul(p, q):
        # Multiply truncated power series (c0, c1, c2) mod e^3.
        return (
            p[0] * q[0],
            p[0] * q[1] + p[1] * q[0],
            p[0] * q[2] + p[1] * q[1] + p[2] * q[0],
        )

    def trunc_div(p, q):
        # Divide truncated power series (c0, c1, c2) mod e^3 (q[0] != 0).
        r0 = p[0] / q[0]
        r1 = (p[1] - r0 * q[1]) / q[0]
        r2 = (p[2] - r0 * q[2] - r1 * q[1]) / q[0]
        return (r0, r1, r2)

    def one_plus_e_pow(alpha: F):
        return (F(1), alpha, alpha * (alpha - 1) / 2)

    def one_minus_e_pow(alpha: F):
        return (F(1), -alpha, alpha * (alpha - 1) / 2)

    def avg(p, q):
        return tuple((pi + qi) / 2 for pi, qi in zip(p, q))

    ta = (F(1), F(1, 2), F(0))
    tb = (F(1), F(-1, 2), F(0))
    # Factor out 2^{-4/3}: a^{7/3} t_a^2 + b^{7/3} t_b^2 = 2^{-4/3} * avg((1+e)^{7/3} t_a^2, (1-e)^{7/3} t_b^2)
    num_Q = avg(
        trunc_mul(one_plus_e_pow(F(7, 3)), trunc_mul(ta, ta)),
        trunc_mul(one_minus_e_pow(F(7, 3)), trunc_mul(tb, tb)),
    )
    # Factor out 2^{-4/3}: ab (a^{2/3} t_a + b^{2/3} t_b)^2 = 2^{-4/3} (1 - e^2) * avg((1+e)^{2/3} t_a, (1-e)^{2/3} t_b)^2
    half_sum_m = avg(
        trunc_mul(one_plus_e_pow(F(2, 3)), ta),
        trunc_mul(one_minus_e_pow(F(2, 3)), tb),
    )
    num_m = trunc_mul((F(1), F(0), F(-1)), trunc_mul(half_sum_m, half_sum_m))
    # Denominator: a t_a^2 + b t_b^2 = avg((1+e) t_a^2, (1-e) t_b^2) = 1 + (5/4) e^2 (exact)
    den = avg(
        trunc_mul(one_plus_e_pow(F(1)), trunc_mul(ta, ta)),
        trunc_mul(one_minus_e_pow(F(1)), trunc_mul(tb, tb)),
    )
    assert den == (F(1), F(0), F(5, 4)), den
    q_coeff = trunc_div(num_Q, den)
    m_coeff = trunc_div(num_m, den)
    assert q_coeff == (F(1), F(0), F(26, 9)), q_coeff
    assert m_coeff == (F(1), F(0), F(-65, 36)), m_coeff

    # Strict positivity using pi > 3.1415: (pi^2/6 - 1) > 5/8
    pi_lo = F(31415, 10000)
    assert pi_lo * pi_lo / 6 - 1 > F(5, 8)
    assert F(26, 9) * F(5, 8) - F(65, 36) == 0


def check_t2_identities() -> None:
    # Unit-ball (R = 1) static compliance constant:
    #   (int |u|)^2 / int (Delta u)^2 = |B_1|/525 = (4*pi/3)/525 = 4*pi/1575
    # for u = (1 - r^2)^2 / 8 (with |B_1| = 4*pi/3 factored out).
    assert (radial_poly_int(2) / 8) ** 2 / (
        F(3, 4) * (F(25, 7) - F(30, 5) + F(9, 3))
    ) == F(1, 525)
    # Equivalent chord-proof constant at R = 1: (1/120) * int_{B_1} (1-r^2)^2 dx = |B_1|/525
    assert F(1, 120) * radial_poly_int(2) == F(1, 525)

    # Nonunit-radius R^4 scaling regression on B_R(0) with u_R(x) = (R^2 - |x|^2)^2.
    # Common factor pi cancels in ratios; keep exact factors of pi explicit:
    #   |B_R| / pi = (4/3) R^3
    #   int_{B_R} |u_R| dx / pi = 4 int_0^R r^2 (R^2 - r^2)^2 dr = (4/3) R^7 * radial_poly_int(2)
    #   Delta u_R(r) = -12 R^2 + 20 r^2
    #   int_{B_R} (Delta u_R)^2 dx / pi = 4 R^7 int_0^1 t^2 (20 t^2 - 12)^2 dt = (256/7) R^7
    int_du_unit_over_pi = 4 * (F(400, 7) - F(480, 5) + F(144, 3))
    assert int_du_unit_over_pi == F(256, 7), int_du_unit_over_pi
    for R in (F(1, 2), F(1), F(2), F(10)):
        vol_over_pi = F(4, 3) * R ** 3
        int_u_over_pi = vol_over_pi * R ** 4 * radial_poly_int(2)
        int_du2_over_pi = int_du_unit_over_pi * R ** 7
        lhs_over_pi2 = int_u_over_pi ** 2
        # Corrected constant: |Omega| R^4 / 525 = 4*pi*R^7 / 1575 = (1/120) int_{B_R} (R^2-|x|^2)^2 dx
        c_corrected_over_pi = vol_over_pi * R ** 4 / 525
        c_mortazavi_over_pi = F(4, 1575) * R ** 7
        c_chord_over_pi = F(1, 120) * int_u_over_pi
        assert c_corrected_over_pi == c_mortazavi_over_pi == c_chord_over_pi
        assert lhs_over_pi2 == c_corrected_over_pi * int_du2_over_pi
        # Regression against the erroneous unscaled constant |Omega|/525: ratio equals R^4
        c_unscaled_over_pi = vol_over_pi / 525
        ratio_vs_unscaled = lhs_over_pi2 / (c_unscaled_over_pi * int_du2_over_pi)
        assert ratio_vs_unscaled == R ** 4, (R, ratio_vs_unscaled)
    # Explicit R = 2 check: exact ratio 16 against |Omega|/525
    assert F(2) ** 4 == 16

    # Two-ball relaxation failure at (1,2): 6th power ratio = 16*(3/10)^3 = 54/125 < 1
    assert 16 * F(3, 10) ** 3 == F(54, 125) < 1
    # Exact bivariate polynomial identities in Q[t, z] for Appendix B's implicit
    # first-order transform (with d = 1 + 3t + z and d^2*A = d^2 - (4 + 6t)*z):
    #   (1) d^2*A = (1 - z)^2 + 6t + 9t^2
    #   (2) (d^2*A)*(4t^2 + (3/2)tz) - t^2*(2d - z)^2 = (3/2)tz*(1 - t - z)^2
    def p_clean(p):
        return {k: v for k, v in p.items() if v != 0}

    def p_const(c):
        return p_clean({(0, 0): F(c)})

    def p_add(a, b):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, F(0)) + v
        return p_clean(out)

    def p_sub(a, b):
        out = dict(a)
        for k, v in b.items():
            out[k] = out.get(k, F(0)) - v
        return p_clean(out)

    def p_mul(a, b):
        out = {}
        for (it, iz), va in a.items():
            for (jt, jz), vb in b.items():
                k = (it + jt, iz + jz)
                out[k] = out.get(k, F(0)) + va * vb
        return p_clean(out)

    def p_sq(a):
        return p_mul(a, a)

    pt = {(1, 0): F(1)}
    pz = {(0, 1): F(1)}
    p1 = p_const(1)
    pd = p_add(p_add(p1, p_mul(p_const(3), pt)), pz)
    pd2A = p_sub(p_sq(pd), p_mul(p_add(p_const(4), p_mul(p_const(6), pt)), pz))

    rhs1 = p_add(
        p_sq(p_sub(p1, pz)),
        p_add(p_mul(p_const(6), pt), p_mul(p_const(9), p_sq(pt))),
    )
    assert pd2A == rhs1, (pd2A, rhs1)

    lhs2 = p_sub(
        p_mul(pd2A, p_add(p_mul(p_const(4), p_sq(pt)), p_mul(p_const(F(3, 2)), p_mul(pt, pz)))),
        p_mul(p_sq(pt), p_sq(p_sub(p_mul(p_const(2), pd), pz))),
    )
    rhs2 = p_mul(
        p_mul(p_const(F(3, 2)), p_mul(pt, pz)),
        p_sq(p_sub(p_sub(p1, pt), pz)),
    )
    assert lhs2 == rhs2, (lhs2, rhs2)

    # Negative control: adding (t - 1/10)(t - 7/10)(t - 6/5) (which vanishes at the
    # former sample points t = 1/10, 7/10, 6/5) must strictly break exact equality.
    mutation = p_mul(
        p_mul(p_sub(pt, p_const(F(1, 10))), p_sub(pt, p_const(F(7, 10)))),
        p_sub(pt, p_const(F(6, 5))),
    )
    assert lhs2 != p_add(rhs2, mutation), "negative control failed to detect mutation"


def check_t3_identities() -> None:
    # 5 x^{5/3} - 4x + 1 minimum on [0, 1] is 1 - (8/5)(12/25)^{3/2} > 0
    # Equivalent rational check: (8/5)^2 * (12/25)^3 < 1
    assert F(8, 5) ** 2 * F(12, 25) ** 3 < 1


def check_t5_margins() -> None:
    # Taylor series bounds for Euler's number e
    elo = sum(F(1, factorial(j)) for j in range(10))
    ehi = elo + F(11, 10 * factorial(10))
    assert F("2.71") < elo < ehi < F("2.719")
    assert elo ** 3 > 10  # hence log 10 < 3

    pi_lo = F("3.14")
    pi_hi = F(22, 7)

    K = 10 ** 20
    R = 10 ** 60

    # Exponent range: for r >= R and 0 <= beta_r <= 1/10, 3 <= p <= 3 + 1/(10*R) < 3.001
    assert F(1, 10 * R) < F("0.001")

    # Cutoff chi(x) = 10 z^3 - 15 z^4 + 6 z^5 (z = 4|x| - 2 in [0,1]) derivative bounds:
    #   chi'(z) = 30 z^2(1-z)^2 in [0, 15/8] => |grad chi| = 4|chi'(z)| <= 15/2 < 10^3
    #   |chi''(z)| = |60 z(1-z)(1-2z)| <= 60*(1/4)*1 = 15
    #   => |Delta chi| <= 16*15 + (2/0.5)*4*(15/8) = 270 < 10^5
    assert 4 * F(15, 8) < 10 ** 3
    assert 16 * 15 + 4 * 4 * F(15, 8) < 10 ** 5

    # Dipole Taylor bounds (at epsilon = 0, |x| in [1/2, 3/4], pole distances > 0.49)
    assert 3 * 10 ** 5 / F(".49") ** 5 < 10 ** 10
    assert 6 * (10 ** 5 + 2 * 10 ** 3) * 10 ** 10 < K

    # Mollifier supremum bound: (4*pi*0.9^3/3)^(-1) < 1 < K
    assert (4 * pi_lo * F("0.9") ** 3) / 3 > 1 and 1 < K

    # S_r^p >= R / (4*pi)^3 > R / 13^3 > (10^18)^3.001
    assert (4 * pi_hi) < 13
    assert (F(R, 13 ** 3)) ** 1000 > (10 ** 18) ** 3001

    # Rescaling factor from B_{1+2*rho} to B_1:
    #   exponent -3/r + beta_r/(p*r) is in [-3/r, 0], and rho = e^{-r/9} < 1/2,
    #   so (1 + 2*rho)^{-3/r} > 2^{-3/r} >= 1 - 3/R > 0.999 (using Bernoulli).
    assert 1 - F(3, R) > F(".999")

    # Lower dipole bound C > 0.216 S_r:
    #   Annular p-th integral / S_r^p >= 2 (1 - 3/R)^p (1/9 - 2 log R / R)
    #   with (1 - 3/R)^p >= (1 - 3/R)^4 >= 1 - 12/R and log R = 60 log 10 < 180.
    assert 2 * (1 - 4 * F(3, R)) * (F(1, 9) - F(360, R)) > F(".222")
    #   Source norm^p <= (2 + 3/(2r) + K/r^3)^p * (10^20)^{p/r} * e^{p/3}.
    #   Since p <= 3 + 1/(10*R) < 4:
    #     (2 + 3/(2R) + K/R^3)^p <= (2 + 3/(2R) + K/R^3)^3 * (1 + 1/R)  (since 3^(1/(10R)) < 1 + 1/R)
    #     (10^20)^{p/r} <= e^{80*log(10)/R} < e^{240/R} < 1 + 480/R
    #     e^{p/3} <= e * e^{1/(30*R)} < e * (1 + 1/R)
    assert (2 + F(3, 2 * R) + F(K, R ** 3)) < 3
    assert F(1, R) * 480 < F(1, 2)  # validates e^x < 1 + 2x on [0, 240/R]
    assert (
        (2 + F(3, 2 * R) + F(K, R ** 3)) ** 3
        * (1 + F(1, R))
        * (1 + F(480, R))
        * (1 + F(1, R))
        * ehi
        < F("2.794") ** 3
    )
    assert F(".222") * F(".999") ** 3 > (F(".216") * F("2.794")) ** 3

    # Upper moment bound ||w||_{3r/2} / S_r < 0.401:
    #   Exponent decay: 2 - beta_r/p >= 2 - 1/30 > 1.96 = 1.95 + 0.01
    assert 2 - F(1, 30) > F("1.96")
    #   (1/(1.95 * 3 * e))^{1/p} < (1/(1.95 * 3 * elo))^{1/3.001} < 0.3989 (since base < 1 and p < 3.001)
    assert (1 / (F("1.95") * 3 * elo)) < 1
    assert (1 / (F("1.95") * 3 * elo)) ** 1000 < F(".3989") ** 3001
    #   e^{1.95/R} <= 1 + 4/R, so e^{1.95/r} * 0.3989 < 0.399
    assert F(".3989") * (1 + F(4, R)) < F(".399")
    #   Add near-pole term 1/(2*S_r) < 10^{-18}: total coefficient <= 0.4
    assert F(".399") + F(1, 10 ** 18) < F(".4")
    #   Tail integral bound: ||w||_{3r/2}/S_r <= 0.4 * (|B| + 200)^{1/(3r/2)} < 0.401
    #   using |B| = 4*pi/3 < 5 and r >= 10^60 >= 10000 (monotonic in r).
    assert 4 * pi_hi / 3 < 5
    assert 205 ** 2 < (F(".401") / F(".4")) ** 30000

    # Boundary-trace constant bounds: 0.999 < H_*/C < 1, where (H_*/C)^r = (3 - beta_r/p)/(4*pi)
    assert F(3) / (4 * pi_lo) < 1  # hence H_*/C < 1
    assert F("2.9") <= 3 - F(1, 30)
    assert F("2.9") / (4 * pi_hi) > F("0.2")
    #   For r >= 10^60 >= 10000: 0.999^r <= 0.999^10000 < 0.1 < 0.2
    assert F("0.999") ** 10000 < F(1, 10) < F("0.2")

    # ||F||_{tr} <= ||w||_{tr} + H_* |B|^{1/(tr)} < 4 C:
    #   ||w||_{tr}/C < 0.401/0.216 < 2, H_*/C < 1, and |B|^{2/(3r)} < 5^{2/(3*10000)} < 2
    assert F(".401") / F(".216") < 2
    assert 5 ** 2 < 2 ** 30000  # hence |B|^{2/(3r)} < 2 for all r >= 10000

    # Bound A_r <= 2 [(t-1)^{t-1}/t^t]^r at t = 3/2:
    #   ratio = (1/2) * (1 - 1/r)^{r-1} * (1 + 2/r)^{r/2 + 1} < (1 + 2/r)^{r/2 + 1}/2
    #   <= e * (1 + 2/R) / 2 < 2
    assert ehi * (1 + F(2, R)) / 2 < 2
    #   and (t-1)^{t-1}/t^t = (4/27)^{1/2} < 0.385
    assert (F(1, 2) / F("1.5") ** 3) == F(4, 27)
    assert F(4, 27) < F(".385") ** 2

    # Final contradiction: 1/64 <= 4 * [0.385 * (0.401/0.216)^{3/2} * 0.999^{-1/2 - 1/r}]^r < 4 * 0.98^r
    #   (using 1/r < 1/2 so -1/2 - 1/r > -1, hence 0.999^{-1/2 - 1/r} < 0.999^{-1})
    assert F(".385") ** 2 * (F(".401") / F(".216")) ** 3 / F(".999") ** 2 < F(".98") ** 2
    assert 4 * F(".98") ** 10000 < F(1, 64)

    # K_beta(3/2)^3 / K_beta(1)^3 at beta = 3 equals 27/16 exactly:
    assert F(3, 2) * F(1, 2) / (F(2, 3) ** 2) == F(27, 16)


def main() -> None:
    check_t1_identities()
    check_t2_identities()
    check_t3_identities()
    check_t5_margins()
    print("T1_IDENTITIES: PASS ratio=1/2 H=793/525 cQ=26/9 cm=-65/36 trunc_series=PASS")
    print("T2_IDENTITIES: PASS compliance=1/525 R4_scaling=PASS(R=1/2,1,2,10) two_ball_6th=54/125 poly_Q_tz=PASS neg_ctrl=PASS")
    print("T3_IDENTITIES: PASS min_pos_check=PASS")
    print("T5_MARGINS: PASS r_min=1e60 beta_max=1/10 all_explicit_margins=PASS ratio_at_3=27/16")
    print("ALL SUPPORTING CHECKS PASSED (does not replace analytical proofs)")


if __name__ == "__main__":
    main()
