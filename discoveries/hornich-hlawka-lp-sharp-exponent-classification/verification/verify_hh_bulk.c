#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include "./ia.h"

/* ============================================================================
 * Certified 5D Interval-Arithmetic Verifier for the Sharp Hornich-Hlawka
 * Inequality in l_{p_0}(R^N), p_0 = log(3) / (log(3) - log(2)).
 *
 * Compile with:
 *   cc -O2 -ffp-contract=off -pthread -o ./verify_hh_bulk ./verify_hh_bulk.c -lm
 * ============================================================================ */

/* Domain boundaries (matching paper.md with zero gaps):
 *   Region 1 (Stratum A Vertex): t3 in (0, T3_MIN], (t1, t2) in (0, 1]^2       [Analytic]
 *   Region 2 (Stratum A Edge):   t2 in (0, T2_MIN], t3 in [T3_MIN, 1], t1>0    [Analytic]
 *   Region 3 (t1-Boundary Slab): t1 in (0, T1_MIN], t2 in [T2_MIN, 1], t3 in [T3_MIN, 1] [IA Psi=Phi/t1]
 *   Region 4 (5D Compact Bulk):  t1 in [T1_MIN, 1], t2 in [T2_MIN, 1], t3 in [T3_MIN, 1] [IA Phi + B/C Hessians]
 */
static const double T1_MIN = 0.05;
static const double T2_MIN = 0.02;
static const double T3_MIN = 0.05;
static const double R_C    = 0.0001; /* Stratum C certified 1-box radius in diagonalized coords */

/* ---------- Helper: interval evaluation of g_r(u) = ((1+u)^r - 1)/u ---------- */
static inline iv iv_gr_pt(double u) {
    iv r_iv   = iv_make(P0M1_LO, P0M1_HI);
    iv rm1_iv = iv_make(P0M2_LO, P0M2_HI);
    if (fabs(u) >= 1e-4) {
        iv opu = iv_add(iv_pt(1.0), iv_pt(u));
        iv num = iv_sub(iv_pow_pos(opu, P0M1_LO, P0M1_HI), iv_pt(1.0));
        if (u > 0.0) return iv_div_pos_den(num, iv_pt(u));
        return iv_neg(iv_div_pos_den(num, iv_pt(-u)));
    }
    /* Exact Taylor: g_r(u) = r + r(r-1)/2 * u + r(r-1)(r-2)/6 * (1 + [0,1]*u)^(r-3) * u^2 */
    iv u_iv = iv_pt(u);
    iv rm2_iv = iv_sub(rm1_iv, iv_pt(1.0));
    iv hull_u = iv_hull(iv_pt(1.0), iv_add(iv_pt(1.0), u_iv));
    /* (1+xi)^(r-3) = (1+xi)^(r-2) / (1+xi) = 1 / ((1+xi)^(3-r)) */
    iv three_m_r = iv_sub(iv_pt(3.0), r_iv);
    iv denom = iv_pow_pos(hull_u, iv_lo(three_m_r), iv_hi(three_m_r));
    iv rem_pow = iv_div_pos_den(iv_pt(1.0), denom);
    iv t1 = iv_mul(iv_mul(r_iv, rm1_iv), iv_div_pos_den(u_iv, iv_pt(2.0)));
    iv t2 = iv_mul(iv_div_pos_den(iv_mul(iv_mul(r_iv, rm1_iv), rm2_iv), iv_pt(6.0)),
                   iv_mul(rem_pow, iv_sqr(u_iv)));
    return iv_add(r_iv, iv_add(t1, t2));
}

/* Since g_r(u) is strictly increasing on (-1, inf), g_r([lo, hi]) = [g_r(lo), g_r(hi)] */
static inline iv iv_gr(iv u) {
    if (!(iv_lo(u) > -1.0)) {
        fprintf(stderr, "FATAL: iv_gr with u <= -1\n");
        abort();
    }
    iv vlo = iv_gr_pt(iv_lo(u));
    iv vhi = iv_gr_pt(iv_hi(u));
    return iv_make(iv_lo(vlo), iv_hi(vhi));
}

/* Signed power phi(x) = sgn(x) * |x|^{p0-1} */
static inline iv iv_phi(iv x) {
    double lo = iv_lo(x), hi = iv_hi(x);
    double rlo = (lo >= 0.0) ? iv_lo(iv_pow_pos(iv_pt(lo), P0M1_LO, P0M1_HI))
                             : -iv_hi(iv_pow_pos(iv_pt(-lo), P0M1_LO, P0M1_HI));
    double rhi = (hi >= 0.0) ? iv_hi(iv_pow_pos(iv_pt(hi), P0M1_LO, P0M1_HI))
                             : -iv_lo(iv_pow_pos(iv_pt(-hi), P0M1_LO, P0M1_HI));
    return iv_make(rlo, rhi);
}

/* ============================================================================
 * Complete Directed-Rounding IA Certification of Stratum A
 *   (A) Lemma E1: c_J = 0.45 via 40x40x16 zero-singularity integral enclosure
 *   (B) Unified Vertex (t3 <= 0.05, t2 <= 1) & Low-t3 Edge (t3 <= 0.25, t2 <= 0.02)
 *   (C) Edge Case 0 (x3 = 0, t2 <= 0.02, t3 in [0.25, 1])
 *   (D) Edge x3 = 1: Global d-absorption + all 9 s-free uniform inequalities
 *   (E) Edge x3 = 1: Stratum B corner 3b-ii (sB in [0, 3.0], s in [0.5, 4.5])
 *   (F) Edge x3 = 1: Bridge (sB in [0, 1], s in [4.5, 10.0])
 * ============================================================================ */

static inline iv iv_pow_nonneg(iv x, double p_lo, double p_hi) {
    double lo = iv_lo(x), hi = iv_hi(x);
    if (hi <= 0.0) return iv_pt(0.0);
    if (lo <= 0.0) {
        iv vhi = iv_pow_pos(iv_pt(hi), p_lo, p_hi);
        return iv_make(0.0, iv_hi(vhi));
    }
    return iv_pow_pos(x, p_lo, p_hi);
}

static inline iv iv_abspow_alpha(iv x) {
    return iv_pow_nonneg(iv_abs(x), P0M2_LO, P0M2_HI);
}

static inline iv iv_gr_ge_m1(iv u) {
    double lo_u = iv_lo(u), hi_u = iv_hi(u);
    double rlo = (lo_u <= -1.0) ? 1.0 : fmax(1.0, iv_lo(iv_gr_pt(lo_u)));
    double rhi = (hi_u <= -1.0) ? 1.0 : iv_hi(iv_gr_pt(hi_u));
    return iv_make(rlo, rhi);
}

static inline iv iv_Gp0_pt(double u) {
    iv p0_iv  = iv_make(P0_LO, P0_HI);
    iv r_iv   = iv_make(P0M1_LO, P0M1_HI);
    iv a_iv   = iv_make(P0M2_LO, P0M2_HI);
    if (fabs(u) >= 1e-4) {
        iv opu = iv_add(iv_pt(1.0), iv_pt(u));
        iv num = iv_sub(iv_pow_pos(opu, P0_LO, P0_HI), iv_pt(1.0));
        if (u > 0.0) return iv_div_pos_den(num, iv_pt(u));
        return iv_neg(iv_div_pos_den(num, iv_pt(-u)));
    }
    /* Exact Taylor: G_{p0}(u) = p0 + p0*r/2 * u + p0*r*alpha/6 * (1 + [0,1]*u)^(alpha-1) * u^2 */
    iv u_iv = iv_pt(u);
    iv hull_u = iv_hull(iv_pt(1.0), iv_add(iv_pt(1.0), u_iv));
    iv oma = iv_sub(iv_pt(1.0), a_iv);
    iv denom = iv_pow_pos(hull_u, iv_lo(oma), iv_hi(oma));
    iv rem_pow = iv_div_pos_den(iv_pt(1.0), denom);
    iv t1 = iv_mul(iv_mul(p0_iv, r_iv), iv_div_pos_den(u_iv, iv_pt(2.0)));
    iv t2 = iv_mul(iv_div_pos_den(iv_mul(iv_mul(p0_iv, r_iv), a_iv), iv_pt(6.0)),
                   iv_mul(rem_pow, iv_sqr(u_iv)));
    return iv_add(p0_iv, iv_add(t1, t2));
}

static inline iv iv_Gp0(iv u) {
    if (!(iv_lo(u) > -1.0)) {
        fprintf(stderr, "FATAL: iv_Gp0 with u <= -1\n");
        abort();
    }
    iv vlo = iv_Gp0_pt(iv_lo(u));
    iv vhi = iv_Gp0_pt(iv_hi(u));
    return iv_make(iv_lo(vlo), iv_hi(vhi));
}

/* Sub-stage (A): Lemma E1 (c_J = 0.45) */
static int cert_lemma_E1(double cJ_target) {
    iv p0 = iv_make(P0_LO, P0_HI);
    iv r  = iv_make(P0M1_LO, P0M1_HI);
    iv p0r = iv_mul(p0, r);
    const int NL = 64, NB = 64, MT = 128; double min_ratio = 1e9;
    double dtau = 1.0 / (double)MT;
    iv dtau_iv = iv_pt(dtau);
    for (int il = 0; il < NL; il++) {
        iv lam = iv_make((double)il / NL, (double)(il + 1) / NL);
        iv oml = iv_sub(iv_pt(1.0), lam);
        for (int ib = 0; ib < NB; ib++) {
            iv b = iv_make(-1.0 + 2.0 * (double)ib / NB, -1.0 + 2.0 * (double)(ib + 1) / NB);
            iv m = iv_add(lam, iv_mul(oml, b));
            iv sum_lo = iv_pt(0.0);
            for (int k = 0; k < MT; k++) {
                iv tau = iv_make((double)k * dtau, (double)(k + 1) * dtau);
                iv omt = iv_sub(iv_pt(1.0), tau);
                /* Exact convex combinations: zero interval dependency */
                iv x1 = iv_add(tau, iv_mul(omt, m));
                iv x2 = iv_add(iv_mul(omt, m), iv_mul(tau, b));
                iv term = iv_add(iv_mul(oml, iv_abspow_alpha(x1)),
                                 iv_mul(lam, iv_abspow_alpha(x2)));
                iv integrand = iv_mul(omt, term);
                /* Nonnegative integrand: lower bound on [k/M, (k+1)/M] is >= 0 */
                double lo_k = iv_lo(integrand);
                if (lo_k > 0.0) sum_lo = iv_add(sum_lo, iv_mul(dtau_iv, iv_pt(lo_k)));
            }
            iv denom = iv_add(iv_pt(1.0), iv_abspow_alpha(b));
            iv ratio = iv_div_pos_den(iv_mul(p0r, sum_lo), denom);
            if (iv_lo(ratio) < min_ratio) min_ratio = iv_lo(ratio);
            if (!(iv_lo(ratio) >= cJ_target)) { fprintf(stderr, "E1 fail il=%d ib=%d lo=%.6f\n", il, ib, iv_lo(ratio)); return 0; }
        }
    }
    return 1;
}

/* Sub-stage (B): Unified Vertex (t3 <= 0.05, t2 <= 1) & Low-t3 Edge (t3 <= 0.25, t2 <= 0.02) */
static int cert_vertex_or_low_t3(double t2_max, double t3_max, double kappa3_d, double beta1_d, double lam1_c_d) {
    iv kappa3 = iv_pt(kappa3_d);
    iv beta1  = iv_pt(beta1_d);
    iv lam1_c = iv_pt(lam1_c_d);
    iv c1_q12_lb = iv_sub(iv_pt(1.0), iv_div_pos_den(iv_pt(1.0), iv_pow_pos(kappa3, P0M1_LO, P0M1_HI)));
    iv inv_beta1_r = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(beta1, P0M1_LO, P0M1_HI));
    const int N1 = 8, N2 = 4, N3 = 8, NW = 8;
    for (int i1 = 0; i1 < N1; i1++) {
        iv t1 = iv_make((double)i1 / N1, (double)(i1 + 1) / N1);
        iv opt1 = iv_add(iv_pt(1.0), t1);
        for (int i2 = 0; i2 < N2; i2++) {
            iv t2 = iv_make(t2_max * (double)i2 / N2, t2_max * (double)(i2 + 1) / N2);
            iv opt2_r = iv_pow_pos(iv_add(iv_pt(1.0), t2), P0M1_LO, P0M1_HI);
            iv t2_r = iv_pow_nonneg(t2, P0M1_LO, P0M1_HI);
            for (int i3 = 0; i3 < N3; i3++) {
                iv t3 = iv_make(t3_max * (double)i3 / N3, t3_max * (double)(i3 + 1) / N3);
                iv omt3 = iv_sub(iv_pt(1.0), t3);
                iv t3_r = iv_pow_nonneg(t3, P0M1_LO, P0M1_HI);
                iv t1pt3 = iv_add(t1, t3);
                iv op_t1t3 = iv_add(iv_pt(1.0), iv_mul(t1, t3));
                iv Z = iv_add(iv_add(iv_pt(1.0), t3), iv_mul(opt1, iv_mul(t2, t3)));
                iv B = iv_sub(iv_sqr(omt3), iv_sqr(iv_mul(opt1, iv_mul(t2, t3))));
                if (!(iv_lo(B) > 0.0)) return 0;
                iv q1223 = iv_add(iv_pt(1.0), iv_mul(t1, iv_mul(iv_sqr(t2), t3)));
                iv dM = iv_div_pos_den(iv_mul(t2, B), iv_mul(Z, iv_mul(opt1, q1223)));
                iv M = iv_add(iv_pt(1.0), iv_mul(t1, dM));
                iv d1 = iv_div_pos_den(iv_add(omt3, iv_mul(opt1, dM)), op_t1t3);
                iv U1 = iv_add(iv_mul(d1, iv_gr(iv_mul(t1, d1))),
                               iv_mul(beta1, iv_gr(iv_neg(iv_mul(beta1, t1)))));
                iv tg_min = iv_div_pos_den(B, iv_mul(Z, op_t1t3));
                iv Delta2 = iv_div_pos_den(
                    iv_add(iv_sub(tg_min, iv_sub(kappa3, iv_pt(1.0))),
                           iv_mul(kappa3, iv_mul(t1, tg_min))),
                    opt1);
                if (!(iv_lo(Delta2) > 0.0)) return 0;
                /* Exact identity: 1 - t1*Delta2 = (1 - t1*tg_min)*(1 + kappa3*t1)/(1+t1) >= 0, so -t1*Delta2 >= -1 */
                iv raw_m = iv_neg(iv_mul(t1, Delta2));
                iv m_t1D2 = iv_make(fmax(-1.0, iv_lo(raw_m)), iv_hi(raw_m));
                iv b2 = iv_sub(iv_mul(Delta2, iv_gr_ge_m1(m_t1D2)),
                               iv_mul(t3_r, iv_mul(U1, opt2_r)));
                if (!(iv_lo(b2) > 0.0)) return 0;
                /* c1 slack */
                iv c1_base = iv_div_pos_den(iv_mul(t3, iv_mul(opt1, iv_mul(M, iv_add(iv_pt(1.0), lam1_c)))), lam1_c);
                iv c1_neg1 = iv_mul(iv_pow_nonneg(c1_base, P0M1_LO, P0M1_HI), t2_r);
                iv c1_neg2 = iv_mul(t3_r, iv_mul(inv_beta1_r, t2_r));
                iv c1 = iv_sub(c1_q12_lb, iv_add(c1_neg1, c1_neg2));
                if (!(iv_lo(c1) > 0.0)) return 0;
                /* a0 slack using exact enclosure of w = t1/(t1+t3) */
                int n_w = (i1 == 0 && i3 == 0) ? NW : 1;
                for (int iw = 0; iw < n_w; iw++) {
                    iv w;
                    if (i1 == 0 && i3 == 0) {
                        w = iv_make((double)iw / NW, (double)(iw + 1) / NW);
                    } else {
                        double t1_lo = iv_lo(t1), t1_hi = iv_hi(t1);
                        double t3_lo = iv_lo(t3), t3_hi = iv_hi(t3);
                        double w_lo = (i1 == 0) ? 0.0 : iv_lo(iv_div_pos_den(iv_pt(t1_lo), iv_add(iv_pt(t1_lo), iv_pt(t3_hi))));
                        double w_hi = (i3 == 0) ? 1.0 : iv_hi(iv_div_pos_den(iv_pt(t1_hi), iv_add(iv_pt(t1_hi), iv_pt(t3_lo))));
                        w = iv_make(w_lo, w_hi);
                    }
                    iv omw = iv_sub(iv_pt(1.0), iv_mul(w, omt3));
                    iv D2 = iv_sub(iv_sub(omt3, iv_mul(lam1_c, omw)),
                                   iv_mul(omw, iv_mul(iv_add(iv_pt(1.0), iv_mul(lam1_c, w)),
                                                      iv_mul(t1pt3, dM))));
                    if (!(iv_lo(D2) > 0.0)) { fprintf(stderr, "V fail D2 i1=%d i2=%d i3=%d iw=%d lo=%.6f\n", i1, i2, i3, iw, iv_lo(D2)); return 0; }
                    iv a0 = iv_sub(iv_mul(D2, iv_gr_ge_m1(iv_neg(iv_mul(w, D2)))),
                                   iv_mul(t3_r, iv_mul(t1pt3, iv_mul(U1, opt2_r))));
                    if (!(iv_lo(a0) > 0.0)) { fprintf(stderr, "V fail a0 i1=%d i2=%d i3=%d iw=%d lo=%.6f\n", i1, i2, i3, iw, iv_lo(a0)); return 0; }
                }
            }
        }
    }
    return 1;
}

/* Sub-stage (C): Edge Case 0 (x3 = 0, t2 <= 0.02, t3 in [0.25, 1]) */
static int cert_edge_case0(void) {
    iv two_m_r = iv_sub(iv_pt(2.0), iv_make(P0M1_LO, P0M1_HI)); /* 2 - r = 3 - p0 > 0 */
    const int N1 = 16, N2 = 4, N3 = 32;
    for (int i1 = 0; i1 < N1; i1++) {
        iv t1 = iv_make((double)i1 / N1, (double)(i1 + 1) / N1);
        iv opt1 = iv_add(iv_pt(1.0), t1);
        iv opt1_r = iv_pow_pos(opt1, P0M1_LO, P0M1_HI);
        for (int i2 = 0; i2 < N2; i2++) {
            iv t2 = iv_make(T2_MIN * (double)i2 / N2, T2_MIN * (double)(i2 + 1) / N2);
            iv t2_2mr = iv_pow_nonneg(t2, iv_lo(two_m_r), iv_hi(two_m_r));
            for (int i3 = 0; i3 < N3; i3++) {
                iv t3 = iv_make(0.25 + 0.75 * (double)i3 / N3, 0.25 + 0.75 * (double)(i3 + 1) / N3);
                iv opt3 = iv_add(iv_pt(1.0), t3);
                iv omt3 = iv_sub(iv_pt(1.0), t3);
                iv t3_r = iv_pow_pos(t3, P0M1_LO, P0M1_HI);
                iv Z = iv_add(opt3, iv_mul(opt1, iv_mul(t2, t3)));
                iv P = iv_mul(iv_add(t1, t3), iv_add(iv_pt(1.0), iv_mul(t1, t3)));
                iv B = iv_sub(iv_sqr(omt3), iv_sqr(iv_mul(opt1, iv_mul(t2, t3))));
                iv q1223 = iv_add(iv_pt(1.0), iv_mul(t1, iv_mul(iv_sqr(t2), t3)));
                iv dM = iv_div_pos_den(iv_mul(t2, B), iv_mul(Z, iv_mul(opt1, q1223)));
                iv M = iv_add(iv_pt(1.0), iv_mul(t1, dM));
                /* Certify C3 = ((1-gam)/(1+t1))^r >= (t2*t3)^r so combined |t1*x1+x2|^{p0} coeff <= 0 */
                iv gam = iv_div_pos_den(iv_mul(t1, iv_mul(opt3, B)), iv_mul(Z, P));
                iv c3_slack = iv_sub(iv_sub(iv_pt(1.0), gam), iv_mul(opt1, iv_mul(t2, t3)));
                if (!(iv_lo(c3_slack) >= 0.0)) return 0;
                /* Lower bound on [1 - (1-gam)^r] / (t1 * t2^r): 0 if B >= 0, else negative bound */
                iv q12_lb = iv_pt(0.0);
                if (iv_lo(B) < 0.0) {
                    iv gneg = iv_div_pos_den(
                        iv_mul(t1, iv_mul(opt3, iv_sqr(iv_mul(opt1, iv_mul(t2, t3))))),
                        iv_mul(Z, P));
                    iv mag = iv_mul(iv_div_pos_den(
                        iv_mul(opt3, iv_mul(iv_sqr(opt1), iv_mul(iv_sqr(t3), t2_2mr))),
                        iv_mul(Z, P)), iv_gr(gneg));
                    q12_lb = iv_neg(mag);
                }
                /* c2 / (t1 * t2^r) */
                iv u2 = iv_div_pos_den(iv_sub(t3, dM), iv_add(iv_pt(1.0), iv_mul(t1, t3)));
                if (!(iv_lo(u2) > 0.0)) return 0;
                iv c2 = iv_add(q12_lb, iv_mul(t3_r, iv_mul(opt1_r, iv_mul(u2, iv_gr(iv_neg(iv_mul(t1, u2)))))));
                if (!(iv_lo(c2) > 0.0)) return 0;
                /* c1 / t2^r */
                iv ratio1 = iv_div_pos_den(iv_mul(t1, M), iv_add(t1, t3));
                iv c1 = iv_add(q12_lb, iv_mul(t3_r, iv_mul(opt1_r, iv_sub(iv_pt(1.0), iv_pow_nonneg(ratio1, P0M1_LO, P0M1_HI)))));
                if (!(iv_lo(c1) > 0.0)) return 0;
            }
        }
    }
    return 1;
}

/* Sub-stages (D), (E), (F): Edge x3 = 1 (t2 <= 0.02, t3 in [0.20, 1], t1 in (0, 1]) */
static int cert_edge_x3_eq_1(double cJ_d) {
    iv p0    = iv_make(P0_LO, P0_HI);
    iv r     = iv_make(P0M1_LO, P0M1_HI);
    iv alpha = iv_make(P0M2_LO, P0M2_HI);
    iv q0    = iv_div_pos_den(p0, r);
    iv inv_r = iv_div_pos_den(iv_pt(1.0), r);
    iv p0r   = iv_mul(p0, r);
    iv cJ    = iv_pt(cJ_d);
    iv two_r = iv_pow_pos(iv_pt(2.0), P0M1_LO, P0M1_HI);
    iv two_a = iv_pow_pos(iv_pt(2.0), P0M2_LO, P0M2_HI);
    iv qtr_ma = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(iv_pt(0.25), P0M2_LO, P0M2_HI)); /* 0.25^(-alpha) */
    iv half_p0 = iv_pow_pos(iv_pt(0.5), P0_LO, P0_HI);
    iv qtr_p0  = iv_pow_pos(iv_pt(0.25), P0_LO, P0_HI);
    iv f150_p0 = iv_pow_pos(iv_pt(1.50), P0_LO, P0_HI);
    /* Young constants for |s| <= 0.25:
     * (1) (1/2) K_{p0} |d|^{p0} - K_2 d^2 >= -C_Y2 * K_2^{p0/alpha} * ((1/2) K_{p0})^{-2/alpha}
     *     where C_Y2 = (alpha/p0) * (2/p0)^(2/alpha).
     * (2) (1/2) K_{p0} |d|^{p0} - |L_d| |d| >= -C_Y1 * |L_d|^{q0} * ((1/2) K_{p0})^{-1/r}
     *     where C_Y1 = r * p0^(-q0). */
    iv p0_over_a = iv_div_pos_den(p0, alpha);
    iv two_over_a = iv_div_pos_den(iv_pt(2.0), alpha);
    iv CY2 = iv_mul(iv_div_pos_den(alpha, p0),
                    iv_pow_pos_var(iv_div_pos_den(iv_pt(2.0), p0), two_over_a));
    iv CY1 = iv_mul(r, iv_div_pos_den(iv_pt(1.0), iv_pow_pos_var(p0, q0)));
    iv oma = iv_sub(iv_pt(1.0), alpha); /* 1 - alpha = 3 - p0 */
    iv q0m1 = iv_sub(q0, iv_pt(1.0));   /* 1/r */
    iv two_m_q0 = iv_sub(iv_pt(2.0), q0);

    /* (D1) Global d-absorption (|s| >= 0.25) and B >= 0 / small-|s| (sB >= 0.625) checks on [0,1]x[0,0.02]x[0.20,1] */
    double rho_L_max_hi = 0.0;
    const int N1 = 16, N2 = 4, N3 = 16;
    for (int i1 = 0; i1 < N1; i1++) {
        iv t1 = iv_make((double)i1 / N1, (double)(i1 + 1) / N1);
        iv opt1 = iv_add(iv_pt(1.0), t1);
        iv omt1 = iv_sub(iv_pt(1.0), t1);
        for (int i2 = 0; i2 < N2; i2++) {
            iv t2 = iv_make(T2_MIN * (double)i2 / N2, T2_MIN * (double)(i2 + 1) / N2);
            iv t2_a = iv_pow_nonneg(t2, P0M2_LO, P0M2_HI);
            for (int i3 = 0; i3 < N3; i3++) {
                iv t3 = iv_make(0.20 + 0.80 * (double)i3 / N3, 0.20 + 0.80 * (double)(i3 + 1) / N3);
                iv opt3 = iv_add(iv_pt(1.0), t3);
                iv omt3 = iv_sub(iv_pt(1.0), t3);
                iv t3_r = iv_pow_pos(t3, P0M1_LO, P0M1_HI);
                iv Z = iv_add(opt3, iv_mul(opt1, iv_mul(t2, t3)));
                iv P = iv_mul(iv_add(t1, t3), iv_add(iv_pt(1.0), iv_mul(t1, t3)));
                iv B = iv_sub(iv_sqr(omt3), iv_sqr(iv_mul(opt1, iv_mul(t2, t3))));
                iv q1223 = iv_add(iv_pt(1.0), iv_mul(t1, iv_mul(iv_sqr(t2), t3)));
                iv dM = iv_div_pos_den(iv_mul(t1, iv_mul(t2, B)), iv_mul(Z, iv_mul(opt1, q1223)));
                iv M = iv_add(iv_pt(1.0), dM);
                iv M_r = iv_pow_pos(M, P0M1_LO, P0M1_HI);
                iv gam = iv_div_pos_den(iv_mul(t1, iv_mul(opt3, B)), iv_mul(Z, P));
                iv C1 = iv_mul(M_r, iv_pow_pos(iv_div_pos_den(opt1, iv_add(iv_pt(1.0), iv_mul(t1, t3))), P0M1_LO, P0M1_HI));
                iv C2 = iv_mul(M_r, iv_pow_pos(iv_div_pos_den(iv_mul(t3, opt1), iv_add(t1, t3)), P0M1_LO, P0M1_HI));
                iv Csum = iv_add(iv_mul(t3_r, C1), C2);
                iv mu_over_t1t2 = iv_div_pos_den(iv_pt(1.0), opt1);
                iv mu = iv_mul(iv_mul(t1, t2), mu_over_t1t2);
                iv mu_r = iv_pow_nonneg(mu, P0M1_LO, P0M1_HI);

                /* 1. |d|^{p0} absorption: 0.01 * cJ > Csum * mu^r */
                iv dp0_slack = iv_sub(iv_mul(iv_pt(0.01), cJ), iv_mul(Csum, mu_r));
                if (!(iv_lo(dp0_slack) > 0.0)) { fprintf(stderr, "FAIL D1 dp0\n"); return 0; }

                /* 2. K_d(s) lower bound for |s| >= 0.25 */
                iv Kd_min = iv_sub(iv_mul(iv_pt(0.99), cJ),
                                   iv_mul(iv_pt(0.5), iv_mul(p0r, iv_mul(mu, iv_mul(Csum, iv_add(qtr_ma, t2_a))))));
                if (!(iv_lo(Kd_min) > 0.0)) { fprintf(stderr, "FAIL D1 Kd\n"); return 0; }

                /* 3. rho_L for |s| >= 0.25 */
                iv arg_m = iv_add(iv_mul(iv_pt(4.0), t3), iv_mul(opt1, iv_mul(t2, t3)));
                iv mfac_hi_iv = iv_pow_pos(arg_m, P0M2_LO, P0M2_HI);
                double mfac_ub = fmax(iv_hi(qtr_ma), iv_hi(mfac_hi_iv));
                iv rho_L = iv_div_pos_den(
                    iv_mul(t2, iv_mul(opt1, iv_mul(iv_sqr(iv_mul(omt1, t3)),
                           iv_mul(iv_sqr(p0r), iv_mul(M_r, iv_pt(mfac_ub)))))),
                    iv_mul(iv_pt(4.0), iv_mul(Kd_min, iv_mul(cJ, iv_mul(P, opt3)))));
                if (!(iv_hi(rho_L) < 0.90)) { fprintf(stderr, "FAIL D1 rho_L=%.6f\n", iv_hi(rho_L)); return 0; }
                if (iv_hi(rho_L) > rho_L_max_hi) rho_L_max_hi = iv_hi(rho_L);

                /* 4. B >= 0 inequalities (Case E-II): check whenever B can be >= 0 (i.e. iv_hi(B) >= 0) */
                if (iv_hi(B) >= 0.0) {
                    /* Ensure gam_pos / (t1*B) and (M^r-1)/(t1*t2*B):
                     * M^r - 1 = dM * g_r(dM), 1 - (1-gam)^r = gam * g_r(-gam).
                     * Ratio of s-part of (M^r-1)*t3^r*2^r*((1+t1)*t2)^{p0} to eps*t2*(1+t1)*(1-(1-gam)^r) with eps = 0.01:
                     * Factor out t1*B (exact, zero cancellation!). */
                    iv gr_dM = iv_gr(dM);
                    iv gr_mg = iv_gr(iv_neg(gam));
                    iv num_M = iv_div_pos_den(gr_dM, iv_mul(Z, iv_mul(opt1, q1223))); /* (M^r-1)/(t1*t2*B) */
                    /* Exact Z-canceled ratio: ((M^r-1)/(t1*t2*B)) / ((1-(1-gam)^r)/(t1*B)) = (gr_dM * P) / ((1+t1)*q1223*(1+t3)*gr_mg) */
                    /* Exact bound: P/((1+t1)*(1+t3)) = 1 - (1 + t1*t3*(1-t1-t3))/((1+t1)*(1+t3)) <= 1 */
                    iv P_over_prod_raw = iv_div_pos_den(P, iv_mul(opt1, opt3));
                    iv P_over_prod = iv_make(iv_lo(P_over_prod_raw), fmin(1.0, iv_hi(P_over_prod_raw)));
                    iv ratio_Mg = iv_div_pos_den(iv_mul(gr_dM, P_over_prod), iv_mul(q1223, gr_mg));
                    iv opt1_t2_p0 = iv_pow_nonneg(iv_mul(opt1, t2), P0_LO, P0_HI);
                    iv r_s_part = iv_div_pos_den(
                        iv_mul(ratio_Mg, iv_mul(t3_r, iv_mul(two_r, opt1_t2_p0))),
                        iv_mul(iv_pt(0.01), opt1));
                    if (!(iv_hi(r_s_part) < 1.0)) { fprintf(stderr, "FAIL D1 r_s_part=%.6f\n", iv_hi(r_s_part)); return 0; }

                    /* Case E-II(a-far): |s| >= 1.50 => (1-0.01)*t2*(1+t1)*(1-(1-gam)^r)*1.50^{p0} > (M^r-1)*(1 + 2^r*t3^r) */
                    iv r_far = iv_div_pos_den(
                        iv_mul(ratio_Mg, iv_add(iv_pt(1.0), iv_mul(two_r, t3_r))),
                        iv_mul(iv_pt(0.99), iv_mul(opt1, f150_p0)));
                    if (!(iv_hi(r_far) < 1.0)) { fprintf(stderr, "FAIL D1 r_far=%.6f\n", iv_hi(r_far)); return 0; }

                    /* Case E-II(a-near): |s - sB| >= sB/2 => ((1+t1)*t2*t3*(s-sB))^2 >= (1-t3)^2/4 >= B/4.
                     * Compare (M^r-1)*(1 + 2^r*t3^r) against (1-rho_L)*M^r*cJ*(t1*(1+t3)/P)*(B/4).
                     * Factor out t1*B! */
                    iv one_m_rho = iv_sub(iv_pt(1.0), rho_L);
                    /* Since |s| < 1.50 (else r_far applies), |b| in [1 - 1.5*(1+t1)*t2, 1 + 1.5*(1+t1)*t2] subset [0.94, 1.06]. */
                    iv b_near_ub = iv_add(iv_pt(1.0), iv_mul(iv_pt(1.5), iv_mul(opt1, t2)));
                    iv b_near_lb = iv_sub(iv_pt(1.0), iv_mul(iv_pt(1.5), iv_mul(opt1, t2)));
                    iv b_near_p0 = iv_pow_pos(b_near_ub, P0_LO, P0_HI);
                    iv one_p_t3bn_a = iv_add(iv_pt(1.0), iv_pow_pos(iv_mul(t3, b_near_lb), P0M2_LO, P0M2_HI));
                    iv r_near = iv_div_pos_den(
                        iv_mul(t2, iv_mul(num_M, iv_add(iv_pt(1.0), iv_mul(b_near_p0, t3_r)))),
                        iv_mul(one_m_rho, iv_mul(M_r, iv_mul(cJ, iv_mul(one_p_t3bn_a,
                               iv_div_pos_den(opt3, iv_mul(iv_pt(4.0), P)))))));
                    if (!(iv_hi(r_near) < 1.0)) { fprintf(stderr, "FAIL D1 r_near=%.6f\n", iv_hi(r_near)); return 0; }
                }

                /* 5. Case E-I(a): |s| <= 0.25 and sB >= 0.5 (note: t3*b <= t3*(1 + 2*0.02*0.25) = 1.01*t3 <= 1.01).
                 * Here |s - sB| >= max(0.25, sB/2) and |t3*b - 1| = (1+t1)*t2*t3*|s-sB| >= (1/2)*max(0.5*(1+t1)*t2*t3, 1-t3).
                 * Check all negative contributions divided by Q0_pos_lb:
                 *   Q0_pos_lb = M^r * cJ * t1*(1+t3)/P * ((1+t1)*t2*t3)^2 * (s-sB)^2.
                 *   (i)  K2 Young loss: CY2 * K2^{p0/alpha} * (0.5*Kp0)^{-2/alpha}
                 *        Note K2 <= 0.5*p0r*mu^2*Csum*(1 + 0.25*t2)^alpha, Kp0 >= t1*t2/(1+t1)*(cJ - Csum*mu^r).
                 *        Factor t1*t2^2 out: loss / (t1*t2^2) <= CY2 * (...) * t2^{2*p0/alpha - 2/alpha - 2} = O(t2^{3.8})!
                 *   (ii) |L_d| Young loss: CY1 * |L_d|^{q0} * (0.5*Kp0)^{-1/r}
                 *        |L_d| <= t1*t2^2 * [p0r*M^r*(1.01^alpha)*(1-t1)*(1+t1)*t3^2/P] * |s-sB|
                 *        Ratio to Q0_pos_lb <= CY1 * L_c^{q0} * (0.5*Kp0_c)^{-1/r} * t2^{q0-1} * 0.25^{-(2-q0)} / Q0_c!
                 *   (iii) If B >= 0: (M^r-1)*(1 + t3^r*1.01^{p0}) / Q0_pos_lb (same as r_near with 1.01^{p0} <= 2^r, already < 0.05!)
                 *   (iv)  If B < 0 (sB in [0.5, 1]): t2*(1+t1)*((1-gam)^r - 1)*0.25^{p0} / Q0_pos_lb,
                 *         using -B <= ((1+t1)*t2*t3)^2 and (s-sB)^2 >= 0.25^2! */
                iv Kp0_c = iv_div_pos_den(iv_sub(cJ, iv_mul(Csum, mu_r)), opt1);
                iv b_small_ub = iv_add(iv_pt(1.0), iv_mul(iv_pt(0.25), iv_mul(opt1, t2)));
                iv b_small_lb = iv_sub(iv_pt(1.0), iv_mul(iv_pt(0.25), iv_mul(opt1, t2)));
                iv b_small_a = iv_pow_pos(b_small_ub, P0M2_LO, P0M2_HI);
                iv one_p_t3b_a = iv_add(iv_pt(1.0), iv_pow_pos(iv_mul(t3, b_small_lb), P0M2_LO, P0M2_HI));
                iv K2_c = iv_mul(iv_pt(0.5), iv_mul(p0r, iv_mul(iv_div_pos_den(iv_pt(1.0), iv_sqr(opt1)), iv_mul(Csum, b_small_a))));
                iv exp_K2_t1 = iv_sub(iv_div_pos_den(iv_mul(iv_pt(2.0), r), alpha), iv_pt(1.0));
                iv exp_K2_t2 = iv_sub(iv_div_pos_den(iv_mul(iv_pt(2.0), r), alpha), iv_pt(2.0));
                iv Q0_c = iv_mul(M_r, iv_mul(cJ, iv_mul(iv_div_pos_den(opt3, P), iv_mul(iv_sqr(iv_mul(opt1, t3)), one_p_t3b_a))));
                double t2_hi_val = iv_hi(t2);
                iv sB_half_lb = iv_div_pos_den(omt3, iv_mul(iv_pt(2.0), iv_mul(opt1, iv_mul(iv_pt(t2_hi_val), t3))));
                iv sm_sB_lb = iv_pt(fmax(0.375, iv_lo(sB_half_lb)));
                iv L_c = iv_mul(p0r, iv_mul(M_r, iv_mul(b_small_a,
                                iv_div_pos_den(iv_mul(omt1, iv_mul(opt1, iv_sqr(t3))), P))));
                iv extra_ratio = iv_pt(0.0);
                if (iv_hi(B) >= 0.0) {
                    iv gr_dM = iv_gr(dM);
                    iv num_M = iv_div_pos_den(gr_dM, iv_mul(Z, iv_mul(opt1, q1223)));
                    iv b_small_p0 = iv_pow_pos(b_small_ub, P0_LO, P0_HI);
                    iv r_M = iv_div_pos_den(
                        iv_mul(t2, iv_mul(num_M, iv_add(iv_pt(1.0), iv_mul(b_small_p0, t3_r)))),
                        iv_mul(M_r, iv_mul(cJ, iv_mul(iv_div_pos_den(opt3, P),
                               iv_mul(one_p_t3b_a, iv_pt(9.0 / 16.0))))));
                    extra_ratio = iv_add(extra_ratio, r_M);
                }
                if (iv_lo(B) < 0.0) {
                    iv gneg = iv_div_pos_den(
                        iv_mul(t1, iv_mul(opt3, iv_sqr(iv_mul(opt1, iv_mul(t2, t3))))),
                        iv_mul(Z, P));
                    iv r_g = iv_div_pos_den(
                        iv_mul(t2, iv_mul(opt1, iv_mul(iv_div_pos_den(opt3, iv_mul(Z, P)),
                               iv_mul(iv_gr(gneg), iv_mul(iv_sqr(iv_mul(opt1, t3)), qtr_p0))))),
                        iv_mul(Q0_c, iv_sqr(sm_sB_lb)));
                    extra_ratio = iv_add(extra_ratio, r_g);
                }
                static const double etas_ia[7] = {0.02, 0.05, 0.12, 0.25, 0.45, 0.65, 0.85};
                int ok_ia = 0;
                double best_tot = 1e9;
                for (int ie = 0; ie < 7; ie++) {
                    iv k2_Kp0_c = iv_mul(iv_pt(etas_ia[ie]), Kp0_c);
                    iv L_Kp0_c  = iv_mul(iv_sub(iv_pt(1.0), iv_pt(etas_ia[ie])), Kp0_c);
                    iv K2_loss_norm = iv_mul(CY2, iv_mul(iv_pow_pos_var(K2_c, p0_over_a),
                                      iv_mul(iv_div_pos_den(iv_pt(1.0), iv_pow_pos_var(k2_Kp0_c, two_over_a)),
                                             iv_mul(iv_pow_nonneg(t1, iv_lo(exp_K2_t1), iv_hi(exp_K2_t1)),
                                                    iv_pow_nonneg(t2, iv_lo(exp_K2_t2), iv_hi(exp_K2_t2))))));
                    iv K2_ratio = iv_div_pos_den(K2_loss_norm, iv_mul(Q0_c, iv_sqr(sm_sB_lb)));
                    iv L_loss_ratio = iv_div_pos_den(
                        iv_mul(CY1, iv_mul(iv_pow_nonneg(L_c, iv_lo(q0), iv_hi(q0)),
                               iv_mul(iv_div_pos_den(iv_pt(1.0), iv_pow_pos_var(L_Kp0_c, inv_r)),
                                      iv_mul(iv_pow_nonneg(t2, iv_lo(q0m1), iv_hi(q0m1)),
                                             iv_div_pos_den(iv_pt(1.0), iv_pow_pos_var(sm_sB_lb, two_m_q0)))))),
                        Q0_c);
                    double tot = iv_hi(iv_add(K2_ratio, iv_add(L_loss_ratio, extra_ratio)));
                    if (tot < best_tot) best_tot = tot;
                    if (tot < 1.0) { ok_ia = 1; break; }
                }
                if (!ok_ia) { fprintf(stderr, "FAIL D1 E-Ia best=%.4f i1=%d i2=%d i3=%d\n", best_tot, i1, i2, i3); return 0; }
            }
        }
    }

    /* (D2) B < 0 cases (sB in [0, 1]) parameterized cleanly by (t1, t2, sB):
     *   - Case E-I(b):   |s| <= 0.25, sB in [0, 0.5]
     *   - Case E-III(a): |s| in [0.25, 0.5], sB in [0, 1]
     *   - Case E-III(b): s <= -0.5, sB in [0, 1]
     *   - Case E-III(c): s >= 8.0, sB in [0, 1] */
    iv one_m_rho_min = iv_sub(iv_pt(1.0), iv_pt(rho_L_max_hi));
    const int NB1 = 16, NB2 = 4, NBS = 16;
    for (int i1 = 0; i1 < NB1; i1++) {
        iv t1 = iv_make((double)i1 / NB1, (double)(i1 + 1) / NB1);
        iv opt1 = iv_add(iv_pt(1.0), t1);
        iv omt1 = iv_sub(iv_pt(1.0), t1);
        for (int i2 = 0; i2 < NB2; i2++) {
            iv t2 = iv_make(T2_MIN * (double)i2 / NB2, T2_MIN * (double)(i2 + 1) / NB2);
            iv t2_oma = iv_pow_nonneg(t2, iv_lo(oma), iv_hi(oma));
            for (int isb = 0; isb < NBS; isb++) {
                iv sB = iv_make((double)isb / NBS, (double)(isb + 1) / NBS);
                iv t3 = iv_div_pos_den(iv_pt(1.0), iv_add(iv_pt(1.0), iv_mul(opt1, iv_mul(t2, sB))));
                iv opt3 = iv_add(iv_pt(1.0), t3);
                iv t3_r = iv_pow_pos(t3, P0M1_LO, P0M1_HI);
                iv Z = iv_add(opt3, iv_mul(opt1, iv_mul(t2, t3)));
                iv P = iv_mul(iv_add(t1, t3), iv_add(iv_pt(1.0), iv_mul(t1, t3)));
                iv q1223 = iv_add(iv_pt(1.0), iv_mul(t1, iv_mul(iv_sqr(t2), t3)));
                iv mB_over_t2sq = iv_mul(iv_sqr(iv_mul(opt1, t3)), iv_sub(iv_pt(1.0), iv_sqr(sB))); /* >= 0 */
                iv dM = iv_neg(iv_div_pos_den(iv_mul(t1, iv_mul(t2, iv_mul(iv_sqr(t2), mB_over_t2sq))),
                                              iv_mul(Z, iv_mul(opt1, q1223))));
                iv M = iv_add(iv_pt(1.0), dM);
                iv M_r = iv_pow_pos(M, P0M1_LO, P0M1_HI);
                iv gam = iv_neg(iv_div_pos_den(iv_mul(t1, iv_mul(opt3, iv_mul(iv_sqr(t2), mB_over_t2sq))),
                                               iv_mul(Z, P)));
                iv gr_dM = iv_gr(dM);
                iv gr_mg = iv_gr(iv_neg(gam));
                iv C1 = iv_mul(M_r, iv_pow_pos(iv_div_pos_den(opt1, iv_add(iv_pt(1.0), iv_mul(t1, t3))), P0M1_LO, P0M1_HI));
                iv C2 = iv_mul(M_r, iv_pow_pos(iv_div_pos_den(iv_mul(t3, opt1), iv_add(t1, t3)), P0M1_LO, P0M1_HI));
                iv Csum = iv_add(iv_mul(t3_r, C1), C2);

                /* Case E-III(a): |s| <= 0.5 => t2*(1+t1)*((1-gam)^r-1)*0.5^{p0} < (1 - M^r) * 1.
                 * Factor out t1 * t2^3 * mB_over_t2sq! */
                iv lhs_IIIa = iv_mul(opt1, iv_mul(iv_div_pos_den(opt3, iv_mul(Z, P)), iv_mul(gr_mg, half_p0)));
                iv rhs_IIIa = iv_div_pos_den(gr_dM, iv_mul(Z, iv_mul(opt1, q1223)));
                if (!(iv_hi(iv_div_pos_den(lhs_IIIa, rhs_IIIa)) < 1.0)) { fprintf(stderr, "FAIL D2 IIIa\n"); return 0; }

                /* Local rho_L_half valid for all |s| >= 0.5 (both E-III(b) and E-III(c)) */
                iv mu_d2 = iv_div_pos_den(iv_mul(t1, t2), opt1);
                iv t2_a_d2 = iv_pow_nonneg(t2, P0M2_LO, P0M2_HI);
                iv half_ma = iv_pow_pos(iv_pt(2.0), P0M2_LO, P0M2_HI);
                iv Kd_half = iv_sub(iv_mul(iv_pt(0.99), cJ),
                                    iv_mul(iv_pt(0.5), iv_mul(p0r, iv_mul(mu_d2, iv_mul(Csum, iv_add(half_ma, t2_a_d2))))));
                if (!(iv_lo(Kd_half) > 0.0)) { fprintf(stderr, "FAIL D2 Kd_half\n"); return 0; }
                iv arg_m_half = iv_add(iv_mul(iv_pt(2.0), t3), iv_mul(opt1, iv_mul(t2, t3)));
                iv mfac_half_iv = iv_pow_pos(arg_m_half, P0M2_LO, P0M2_HI);
                double mfac_half_ub = fmax(iv_hi(half_ma), iv_hi(mfac_half_iv));
                iv rho_L_half = iv_div_pos_den(
                    iv_mul(t2, iv_mul(opt1, iv_mul(iv_sqr(iv_mul(omt1, t3)),
                           iv_mul(iv_sqr(p0r), iv_mul(M_r, iv_pt(mfac_half_ub)))))),
                    iv_mul(iv_pt(4.0), iv_mul(Kd_half, iv_mul(cJ, iv_mul(P, opt3)))));
                if (!(iv_hi(rho_L_half) < 0.90)) { fprintf(stderr, "FAIL D2 rho_L_half=%.6f\n", iv_hi(rho_L_half)); return 0; }
                iv one_m_rho_half = iv_sub(iv_pt(1.0), rho_L_half);

                /* Case E-III(b): split s <= -0.5 into [-4.0, -0.5] and (-inf, -4.0]:
                 *   (b1) s in [-4.0, -0.5]: |s|^alpha / (1 + (t3*b)^alpha) <= 4^alpha / (1 + t3^alpha)
                 *        (using b >= 1), with local rho_L_half.
                 *   (b2) s <= -4.0: |s|^alpha / (1 + (t3*b)^alpha) <= ((1+t1)*t2*t3)^{-alpha} (equality when b = 0),
                 *        with local rho_L_4 (valid for |s| >= 4.0). */
                iv t3_a = iv_pow_pos(t3, P0M2_LO, P0M2_HI);
                iv t3_ma = iv_div_pos_den(iv_pt(1.0), t3_a);
                iv opt1_oma = iv_pow_pos(opt1, iv_lo(oma), iv_hi(oma));
                iv four_a = iv_pow_pos(iv_pt(4.0), P0M2_LO, P0M2_HI);
                iv b_b1_lb = iv_sub(iv_pt(1.0), iv_mul(iv_pt(4.0), iv_mul(opt1, t2)));
                iv t3_b1_a = iv_pow_pos(iv_mul(t3, b_b1_lb), P0M2_LO, P0M2_HI);
                iv r_IIIb1 = iv_div_pos_den(
                    iv_mul(opt1, iv_mul(t2, iv_mul(gr_mg, iv_div_pos_den(four_a, iv_add(iv_pt(1.0), t3_b1_a))))),
                    iv_mul(Z, iv_mul(one_m_rho_half, iv_mul(M_r, cJ))));
                if (!(iv_hi(r_IIIb1) < 1.0)) { fprintf(stderr, "FAIL D2 IIIb1=%.6f\n", iv_hi(r_IIIb1)); return 0; }

                iv four_ma = iv_div_pos_den(iv_pt(1.0), four_a);
                iv Kd_4 = iv_sub(iv_mul(iv_pt(0.99), cJ),
                                 iv_mul(iv_pt(0.5), iv_mul(p0r, iv_mul(mu_d2, iv_mul(Csum, iv_add(four_ma, t2_a_d2))))));
                if (!(iv_lo(Kd_4) > 0.0)) { fprintf(stderr, "FAIL D2 Kd_4\n"); return 0; }
                iv arg_m_4 = iv_add(iv_mul(iv_pt(0.25), t3), iv_mul(opt1, iv_mul(t2, t3)));
                iv mfac_4_iv = iv_pow_pos(arg_m_4, P0M2_LO, P0M2_HI);
                double mfac_4_ub = fmax(iv_hi(four_ma), iv_hi(mfac_4_iv));
                iv rho_L_4 = iv_div_pos_den(
                    iv_mul(t2, iv_mul(opt1, iv_mul(iv_sqr(iv_mul(omt1, t3)),
                           iv_mul(iv_sqr(p0r), iv_mul(M_r, iv_pt(mfac_4_ub)))))),
                    iv_mul(iv_pt(4.0), iv_mul(Kd_4, iv_mul(cJ, iv_mul(P, opt3)))));
                if (!(iv_hi(rho_L_4) < 0.90)) { fprintf(stderr, "FAIL D2 rho_L_4=%.6f\n", iv_hi(rho_L_4)); return 0; }
                iv one_m_rho_4 = iv_sub(iv_pt(1.0), rho_L_4);
                iv r_IIIb2 = iv_div_pos_den(
                    iv_mul(opt1_oma, iv_mul(t2_oma, iv_mul(gr_mg, t3_ma))),
                    iv_mul(Z, iv_mul(one_m_rho_4, iv_mul(M_r, cJ))));
                if (!(iv_hi(r_IIIb2) < 1.0)) { fprintf(stderr, "FAIL D2 IIIb2=%.6f\n", iv_hi(r_IIIb2)); return 0; }

                /* Case E-III(c): s >= 8.0 => s - sB >= (7/8)*s, b = 1 - (1+t1)*t2*s:
                 * wait: for s >= 8.0, |1 - (1+t1)*t2*s| can cross 0 at (1+t1)*t2*s = 1, where s >= 25!
                 * Wait: at b = 0, (1 + |t3*b|^alpha) = 1, while (t3*(1+t1)*t2*s)^alpha = t3^alpha <= 1!
                 * Let u = (1+t1)*t2*s > 0. For all u > 0:
                 *   u^alpha / (1 + t3^alpha * |1 - u|^alpha) <= max(1, (2/t3)^alpha):
                 *   - if u <= 2: u^alpha / 1 <= 2^alpha <= (2/t3)^alpha
                 *   - if u >= 2: |1 - u| = u - 1 >= u/2 => u^alpha / (t3*u/2)^alpha = (2/t3)^alpha!
                 * Use exact bound (2/t3)^alpha! */
                /* Local rho_L_10 valid for all s >= 10.0 */
                iv ten_ma = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(iv_pt(10.0), P0M2_LO, P0M2_HI));
                iv Kd_10 = iv_sub(iv_mul(iv_pt(0.99), cJ),
                                  iv_mul(iv_pt(0.5), iv_mul(p0r, iv_mul(mu_d2, iv_mul(Csum, iv_add(ten_ma, t2_a_d2))))));
                if (!(iv_lo(Kd_10) > 0.0)) { fprintf(stderr, "FAIL D2 Kd_10\n"); return 0; }
                iv arg_m_10 = iv_add(iv_mul(iv_pt(0.1), t3), iv_mul(opt1, iv_mul(t2, t3)));
                iv mfac_10_iv = iv_pow_pos(arg_m_10, P0M2_LO, P0M2_HI);
                double mfac_10_ub = fmax(iv_hi(ten_ma), iv_hi(mfac_10_iv));
                iv rho_L_10 = iv_div_pos_den(
                    iv_mul(t2, iv_mul(opt1, iv_mul(iv_sqr(iv_mul(omt1, t3)),
                           iv_mul(iv_sqr(p0r), iv_mul(M_r, iv_pt(mfac_10_ub)))))),
                    iv_mul(iv_pt(4.0), iv_mul(Kd_10, iv_mul(cJ, iv_mul(P, opt3)))));
                if (!(iv_hi(rho_L_10) < 0.90)) { fprintf(stderr, "FAIL D2 rho_L_10=%.6f\n", iv_hi(rho_L_10)); return 0; }
                iv one_m_rho_10 = iv_sub(iv_pt(1.0), rho_L_10);

                /* For s >= 10.0, s - sB >= (9/10)*s and b = 1 + (1+t1)*t2*s > (1+t1)*t2*s,
                 * so s^alpha / (1 + (t3*b)^alpha) < ((1+t1)*t2*t3)^{-alpha}. */
                iv r_IIIc = iv_div_pos_den(
                    iv_mul(opt1_oma, iv_mul(t2_oma, iv_mul(gr_mg, t3_ma))),
                    iv_mul(Z, iv_mul(one_m_rho_10, iv_mul(M_r, iv_mul(cJ, iv_div_pos_den(iv_pt(81.0), iv_pt(100.0)))))));
                if (!(iv_hi(r_IIIc) < 1.0)) { fprintf(stderr, "FAIL D2 IIIc=%.6f\n", iv_hi(r_IIIc)); return 0; }

                /* Case E-I(b): |s| <= 0.25 and sB in [0, 0.5] (so 1 - sB^2 >= 3/4).
                 * Positive budget: (1 - M^r) * 1 + M^r * Q0_pos >= t1*t2^3*C_M + t1*t2^2*Q0_c*(s-sB)^2.
                 * Negative terms:
                 *   (1) t2*(1+t1)*((1-gam)^r - 1)*0.25^{p0} <= t1*t2^3 * C_g025 (absorbed into 0.20*C_M)
                 *   (2) K2 Young loss <= t1*t2^3 * K2_loss_3 (absorbed into 0.05*C_M)
                 *   (3) |L_d| Young loss <= t1*t2^{1+q0} * L_Y * |s-sB|^{q0}:
                 *       By Young with (2/q0, 2/(2-q0)):
                 *       t2^{1+q0} * L_Y * |s-sB|^{q0} <= t2^2*Q0_c*(s-sB)^2 + (1 - q0/2)*(q0/2)^{q0/(2-q0)} * L_Y^{2/(2-q0)} * Q0_c^{-q0/(2-q0)} * t2^{2/(2-q0)}!
                 *       Compare the second term against 0.75 * t2^3 * C_M! */
                if (isb < 10) { /* sB in [0, 0.625], matching E-I(a) sB >= 0.625 */
                    iv C_M = iv_mul(rhs_IIIa, mB_over_t2sq); /* (1-M^r)/(t1*t2^3) >= C_M */
                    iv C_g025 = iv_mul(opt1, iv_mul(iv_div_pos_den(opt3, iv_mul(Z, P)), iv_mul(mB_over_t2sq, iv_mul(gr_mg, qtr_p0))));
                    iv r_g025 = iv_div_pos_den(C_g025, C_M);

                    iv mu = iv_div_pos_den(iv_mul(t1, t2), opt1);
                    iv mu_r = iv_pow_nonneg(mu, P0M1_LO, P0M1_HI);
                    iv Kp0_c = iv_div_pos_den(iv_sub(cJ, iv_mul(Csum, mu_r)), opt1);
                    iv b_small_ub = iv_add(iv_pt(1.0), iv_mul(iv_pt(0.25), iv_mul(opt1, t2)));
                    iv b_small_lb = iv_sub(iv_pt(1.0), iv_mul(iv_pt(0.25), iv_mul(opt1, t2)));
                    iv b_small_a = iv_pow_pos(b_small_ub, P0M2_LO, P0M2_HI);
                    iv one_p_t3b_a = iv_add(iv_pt(1.0), iv_pow_pos(iv_mul(t3, b_small_lb), P0M2_LO, P0M2_HI));
                    iv K2_c = iv_mul(iv_pt(0.5), iv_mul(p0r, iv_mul(iv_div_pos_den(iv_pt(1.0), iv_sqr(opt1)), iv_mul(Csum, b_small_a))));
                    iv exp_K2_t1_Ib = iv_sub(iv_div_pos_den(iv_mul(iv_pt(2.0), r), alpha), iv_pt(1.0));
                    iv exp_K2_t2_3 = iv_sub(iv_div_pos_den(iv_mul(iv_pt(2.0), r), alpha), iv_pt(3.0));
                    iv Q0_c = iv_mul(M_r, iv_mul(cJ, iv_mul(iv_div_pos_den(opt3, P), iv_mul(iv_sqr(iv_mul(opt1, t3)), one_p_t3b_a))));
                    iv L_c = iv_mul(p0r, iv_mul(M_r, iv_mul(b_small_a,
                                    iv_div_pos_den(iv_mul(omt1, iv_mul(opt1, iv_sqr(t3))), P))));
                    iv two_over_2mq0 = iv_div_pos_den(iv_pt(2.0), two_m_q0);
                    iv q0_over_2mq0  = iv_div_pos_den(q0, two_m_q0);
                    iv half_q0 = iv_mul(iv_pt(0.5), q0);
                    iv young_c = iv_mul(iv_sub(iv_pt(1.0), half_q0), iv_pow_pos_var(half_q0, q0_over_2mq0));
                    iv exp_t2_Ib = iv_sub(two_over_2mq0, iv_pt(3.0));

                    static const double etas_ib[7] = {0.02, 0.05, 0.12, 0.25, 0.45, 0.65, 0.85};
                    int ok_ib = 0;
                    double best_ib = 1e9;
                    for (int ie = 0; ie < 7; ie++) {
                        iv k2_Kp0_c = iv_mul(iv_pt(etas_ib[ie]), Kp0_c);
                        iv L_Kp0_c  = iv_mul(iv_sub(iv_pt(1.0), iv_pt(etas_ib[ie])), Kp0_c);
                        iv r_K2_Ib = iv_div_pos_den(
                            iv_mul(CY2, iv_mul(iv_pow_pos_var(K2_c, p0_over_a),
                                   iv_mul(iv_div_pos_den(iv_pt(1.0), iv_pow_pos_var(k2_Kp0_c, two_over_a)),
                                          iv_mul(iv_pow_nonneg(t1, iv_lo(exp_K2_t1_Ib), iv_hi(exp_K2_t1_Ib)),
                                                 iv_pow_nonneg(t2, iv_lo(exp_K2_t2_3), iv_hi(exp_K2_t2_3)))))),
                            C_M);
                        iv L_Y = iv_mul(CY1, iv_mul(iv_pow_nonneg(L_c, iv_lo(q0), iv_hi(q0)),
                                        iv_div_pos_den(iv_pt(1.0), iv_pow_pos_var(L_Kp0_c, inv_r))));
                        iv r_L_Ib = iv_div_pos_den(
                            iv_mul(young_c, iv_mul(iv_pow_nonneg(L_Y, iv_lo(two_over_2mq0), iv_hi(two_over_2mq0)),
                                   iv_mul(iv_div_pos_den(iv_pt(1.0), iv_pow_pos_var(Q0_c, q0_over_2mq0)),
                                          iv_pow_nonneg(t2, iv_lo(exp_t2_Ib), iv_hi(exp_t2_Ib))))),
                            C_M);
                        double tot = iv_hi(iv_add(r_g025, iv_add(r_K2_Ib, r_L_Ib)));
                        if (tot < best_ib) best_ib = tot;
                        if (tot < 1.0) { ok_ib = 1; break; }
                    }
                    if (!ok_ib) { fprintf(stderr, "FAIL D2 Ib best=%.4f\n", best_ib); return 0; }
                }
            }
        }
    }

    /* (E) Stratum B Corner 3b-ii: sB in [0, 3.0], s in [0.5, 4.5], (t1, t2) in [0, 1] x [0, 0.02]
     * Exact zero-singularity 2x2 quadratic form in (u, v) = (s - 1, sB - 1):
     *   A0 > 0 and disc0 = 4*A0*(Cu + Cv) - t2*Cu^2 > 0! */
    const int E1 = 8, E2 = 4, ESB = 8, ES = 8;
    iv half_r_rm1 = iv_mul(iv_pt(0.5), iv_mul(r, alpha)); /* r(r-1)/2 */
    iv two_m_r = iv_sub(iv_pt(2.0), r);                   /* 2 - r > 0 */
    for (int i1 = 0; i1 < E1; i1++) {
        iv t1 = iv_make((double)i1 / E1, (double)(i1 + 1) / E1);
        iv opt1 = iv_add(iv_pt(1.0), t1);
        for (int i2 = 0; i2 < E2; i2++) {
            iv t2 = iv_make(T2_MIN * (double)i2 / E2, T2_MIN * (double)(i2 + 1) / E2);
            for (int isb = 0; isb < ESB; isb++) {
                iv sB = iv_make(3.0 * (double)isb / ESB, 3.0 * (double)(isb + 1) / ESB);
                iv v = iv_sub(sB, iv_pt(1.0));
                iv t3 = iv_div_pos_den(iv_pt(1.0), iv_add(iv_pt(1.0), iv_mul(opt1, iv_mul(t2, sB))));
                iv opt3 = iv_add(iv_pt(1.0), t3);
                iv Z = iv_add(opt3, iv_mul(opt1, iv_mul(t2, t3)));
                iv P = iv_mul(iv_add(t1, t3), iv_add(iv_pt(1.0), iv_mul(t1, t3)));
                iv q1223 = iv_add(iv_pt(1.0), iv_mul(t1, iv_mul(iv_sqr(t2), t3)));
                iv Btil = iv_mul(iv_sqr(iv_mul(opt1, t3)), iv_add(sB, iv_pt(1.0)));
                iv gam_B = iv_div_pos_den(iv_mul(opt3, Btil), iv_mul(Z, P));
                iv M_B   = iv_div_pos_den(Btil, iv_mul(Z, iv_mul(opt1, q1223)));
                iv gam   = iv_mul(t1, iv_mul(iv_sqr(t2), iv_mul(v, gam_B)));
                iv dM    = iv_mul(t1, iv_mul(iv_sqr(t2), iv_mul(t2, iv_mul(v, M_B))));
                iv M     = iv_add(iv_pt(1.0), dM);
                iv M_r   = iv_pow_pos(M, P0M1_LO, P0M1_HI);
                iv gr_mg = iv_gr(iv_neg(gam));
                iv gr_dM = iv_gr(dM);
                /* g_diff = (g_r(-gam) - g_r(dM)) / (-gam - dM) lies in
                 *   r(r-1)/2 * [(1 + max(-gam, dM))^{r-2}, (1 + min(-gam, dM))^{r-2}] */
                iv hull_x = iv_hull(iv_neg(gam), dM);
                iv op_x = iv_add(iv_pt(1.0), hull_x);
                iv g_diff = iv_div_pos_den(half_r_rm1, iv_pow_pos(op_x, iv_lo(two_m_r), iv_hi(two_m_r)));
                iv omt1_e = iv_sub(iv_pt(1.0), t1);
                iv t3_r_e = iv_pow_pos(t3, P0M1_LO, P0M1_HI);
                iv C1_e = iv_mul(M_r, iv_pow_pos(iv_div_pos_den(opt1, iv_add(iv_pt(1.0), iv_mul(t1, t3))), P0M1_LO, P0M1_HI));
                iv C2_e = iv_mul(M_r, iv_pow_pos(iv_div_pos_den(iv_mul(t3, opt1), iv_add(t1, t3)), P0M1_LO, P0M1_HI));
                iv Csum_e = iv_add(iv_mul(t3_r_e, C1_e), C2_e);
                iv mu_e = iv_div_pos_den(iv_mul(t1, t2), opt1);
                iv t2_a_e = iv_pow_nonneg(t2, P0M2_LO, P0M2_HI);
                for (int isv = 0; isv < ES; isv++) {
                    iv s = iv_make(0.5 + 4.0 * (double)isv / ES, 0.5 + 4.0 * (double)(isv + 1) / ES);
                    iv s_lo_iv = iv_pt(iv_lo(s));
                    iv s_lo_ma = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(s_lo_iv, P0M2_LO, P0M2_HI));
                    iv Kd_e = iv_sub(iv_mul(iv_pt(0.99), cJ),
                                     iv_mul(iv_pt(0.5), iv_mul(p0r, iv_mul(mu_e, iv_mul(Csum_e, iv_add(s_lo_ma, t2_a_e))))));
                    if (!(iv_lo(Kd_e) > 0.0)) { fprintf(stderr, "FAIL E Kd_e\n"); return 0; }
                    iv arg_m_e = iv_add(iv_div_pos_den(t3, s_lo_iv), iv_mul(opt1, iv_mul(t2, t3)));
                    iv mfac_e_iv = iv_pow_pos(arg_m_e, P0M2_LO, P0M2_HI);
                    double mfac_e_ub = fmax(iv_hi(s_lo_ma), iv_hi(mfac_e_iv));
                    iv rho_L_e = iv_div_pos_den(
                        iv_mul(t2, iv_mul(opt1, iv_mul(iv_sqr(iv_mul(omt1_e, t3)),
                               iv_mul(iv_sqr(p0r), iv_mul(M_r, iv_pt(mfac_e_ub)))))),
                        iv_mul(iv_pt(4.0), iv_mul(Kd_e, iv_mul(cJ, iv_mul(P, opt3)))));
                    if (!(iv_hi(rho_L_e) < 0.90)) { fprintf(stderr, "FAIL E rho_L_e=%.6f\n", iv_hi(rho_L_e)); return 0; }
                    iv one_m_rho_e = iv_sub(iv_pt(1.0), rho_L_e);

                    iv u = iv_sub(s, iv_pt(1.0));
                    iv b = iv_add(iv_pt(1.0), iv_mul(opt1, iv_mul(t2, s)));
                    iv t3b = iv_mul(t3, b);
                    iv wb = iv_mul(opt1, iv_mul(t2, iv_mul(t3, iv_sub(u, v))));
                    iv Gp0_u  = iv_Gp0(u);
                    iv Gp0_wb = iv_Gp0(wb);
                    iv A0 = iv_mul(one_m_rho_e, iv_mul(M_r, iv_mul(cJ,
                            iv_mul(iv_div_pos_den(opt3, P),
                                   iv_mul(iv_sqr(iv_mul(opt1, t3)),
                                          iv_add(iv_pt(1.0), iv_pow_pos(t3b, P0M2_LO, P0M2_HI)))))));
                    if (!(iv_lo(A0) > 0.0)) { fprintf(stderr, "FAIL E A0=%.6f\n", iv_lo(A0)); return 0; }
                    iv Cu = iv_sub(
                        iv_mul(opt1, iv_mul(gam_B, iv_mul(gr_mg, Gp0_u))),
                        iv_mul(M_B, iv_mul(gr_dM, iv_mul(opt1, iv_mul(t2, Gp0_wb)))));
                    iv Cv = iv_sub(
                        iv_sub(iv_mul(M_B, iv_mul(gr_dM, iv_mul(opt1, iv_mul(t2, Gp0_wb)))),
                               iv_mul(opt1, iv_mul(gam_B, iv_mul(t1, iv_mul(iv_sqr(t2),
                                      iv_mul(iv_add(gam_B, iv_mul(t2, M_B)), g_diff)))))),
                        iv_mul(gr_dM, iv_div_pos_den(
                               iv_mul(t1, iv_mul(iv_sqr(t2), iv_mul(iv_sqr(Btil), opt3))),
                               iv_mul(Z, iv_mul(opt1, iv_mul(P, iv_mul(t3, q1223)))))));
                    iv Cu_lo_iv = iv_pt(iv_lo(Cu));
                    iv Cu_hi_iv = iv_pt(iv_hi(Cu));
                    iv h_lo = iv_sub(iv_mul(iv_pt(4.0), iv_mul(A0, Cu_lo_iv)), iv_mul(t2, iv_sqr(Cu_lo_iv)));
                    iv h_hi = iv_sub(iv_mul(iv_pt(4.0), iv_mul(A0, Cu_hi_iv)), iv_mul(t2, iv_sqr(Cu_hi_iv)));
                    iv h_min = iv_pt(fmin(iv_lo(h_lo), iv_lo(h_hi)));
                    iv disc0 = iv_add(h_min, iv_mul(iv_pt(4.0), iv_mul(A0, Cv)));
                    if (!(iv_lo(disc0) > 0.0)) { fprintf(stderr, "FAIL E disc0=%.6f i1=%d i2=%d isb=%d isv=%d\n", iv_lo(disc0), i1, i2, isb, isv); return 0; }
                }
            }
        }
    }

    /* (F) Bridge: sB in [0, 1] (B <= 0), s in [4.5, 10.0], (t1, t2) in [0, 1] x [0, 0.02] */
    const int F1 = 8, F2 = 4, FSB = 4, FS = 8;
    for (int i1 = 0; i1 < F1; i1++) {
        iv t1 = iv_make((double)i1 / F1, (double)(i1 + 1) / F1);
        iv opt1 = iv_add(iv_pt(1.0), t1);
        for (int i2 = 0; i2 < F2; i2++) {
            iv t2 = iv_make(T2_MIN * (double)i2 / F2, T2_MIN * (double)(i2 + 1) / F2);
            for (int isb = 0; isb < FSB; isb++) {
                iv sB = iv_make((double)isb / FSB, (double)(isb + 1) / FSB);
                iv t3 = iv_div_pos_den(iv_pt(1.0), iv_add(iv_pt(1.0), iv_mul(opt1, iv_mul(t2, sB))));
                iv opt3 = iv_add(iv_pt(1.0), t3);
                iv Z = iv_add(opt3, iv_mul(opt1, iv_mul(t2, t3)));
                iv P = iv_mul(iv_add(t1, t3), iv_add(iv_pt(1.0), iv_mul(t1, t3)));
                iv q1223 = iv_add(iv_pt(1.0), iv_mul(t1, iv_mul(iv_sqr(t2), t3)));
                iv mB_over_t2sq = iv_mul(iv_sqr(iv_mul(opt1, t3)), iv_sub(iv_pt(1.0), iv_sqr(sB)));
                iv dM = iv_neg(iv_div_pos_den(iv_mul(t1, iv_mul(t2, iv_mul(iv_sqr(t2), mB_over_t2sq))),
                                              iv_mul(Z, iv_mul(opt1, q1223))));
                iv M = iv_add(iv_pt(1.0), dM);
                iv M_r = iv_pow_pos(M, P0M1_LO, P0M1_HI);
                iv gam = iv_neg(iv_div_pos_den(iv_mul(t1, iv_mul(opt3, iv_mul(iv_sqr(t2), mB_over_t2sq))),
                                               iv_mul(Z, P)));
                iv gr_mg = iv_gr(iv_neg(gam));
                iv omt1_f = iv_sub(iv_pt(1.0), t1);
                iv t3_r_f = iv_pow_pos(t3, P0M1_LO, P0M1_HI);
                iv C1_f = iv_mul(M_r, iv_pow_pos(iv_div_pos_den(opt1, iv_add(iv_pt(1.0), iv_mul(t1, t3))), P0M1_LO, P0M1_HI));
                iv C2_f = iv_mul(M_r, iv_pow_pos(iv_div_pos_den(iv_mul(t3, opt1), iv_add(t1, t3)), P0M1_LO, P0M1_HI));
                iv Csum_f = iv_add(iv_mul(t3_r_f, C1_f), C2_f);
                iv mu_f = iv_div_pos_den(iv_mul(t1, t2), opt1);
                iv t2_a_f = iv_pow_nonneg(t2, P0M2_LO, P0M2_HI);
                for (int isv = 0; isv < FS; isv++) {
                    iv s = iv_make(4.5 + 5.5 * (double)isv / FS, 4.5 + 5.5 * (double)(isv + 1) / FS);
                    iv s_lo_iv = iv_pt(iv_lo(s));
                    iv s_lo_ma = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(s_lo_iv, P0M2_LO, P0M2_HI));
                    iv Kd_f = iv_sub(iv_mul(iv_pt(0.99), cJ),
                                     iv_mul(iv_pt(0.5), iv_mul(p0r, iv_mul(mu_f, iv_mul(Csum_f, iv_add(s_lo_ma, t2_a_f))))));
                    if (!(iv_lo(Kd_f) > 0.0)) { fprintf(stderr, "FAIL F Kd_f\n"); return 0; }
                    iv arg_m_f = iv_add(iv_div_pos_den(t3, s_lo_iv), iv_mul(opt1, iv_mul(t2, t3)));
                    iv mfac_f_iv = iv_pow_pos(arg_m_f, P0M2_LO, P0M2_HI);
                    double mfac_f_ub = fmax(iv_hi(s_lo_ma), iv_hi(mfac_f_iv));
                    iv rho_L_f = iv_div_pos_den(
                        iv_mul(t2, iv_mul(opt1, iv_mul(iv_sqr(iv_mul(omt1_f, t3)),
                               iv_mul(iv_sqr(p0r), iv_mul(M_r, iv_pt(mfac_f_ub)))))),
                        iv_mul(iv_pt(4.0), iv_mul(Kd_f, iv_mul(cJ, iv_mul(P, opt3)))));
                    if (!(iv_hi(rho_L_f) < 0.90)) { fprintf(stderr, "FAIL F rho_L_f=%.6f\n", iv_hi(rho_L_f)); return 0; }
                    iv one_m_rho_f = iv_sub(iv_pt(1.0), rho_L_f);
                    iv b = iv_add(iv_pt(1.0), iv_mul(opt1, iv_mul(t2, s)));
                    iv t3b = iv_mul(t3, b);
                    iv Q0_lb = iv_mul(one_m_rho_f, iv_mul(M_r, iv_mul(cJ,
                               iv_mul(iv_div_pos_den(opt3, P),
                                      iv_mul(iv_sqr(iv_mul(opt1, iv_mul(t3, iv_sub(s, sB)))),
                                             iv_add(iv_pt(1.0), iv_pow_pos(t3b, P0M2_LO, P0M2_HI)))))));
                    iv neg_s = iv_mul(opt1, iv_mul(t2, iv_mul(iv_div_pos_den(opt3, iv_mul(Z, P)),
                               iv_mul(mB_over_t2sq, iv_mul(gr_mg, iv_pow_pos(s, P0_LO, P0_HI))))));
                    if (!(iv_lo(iv_sub(Q0_lb, neg_s)) > 0.0)) { fprintf(stderr, "FAIL F bridge\n"); return 0; }
                }
            }
        }
    }
    return 1;
}

static int verify_stratumA_constants(void) {
    if (!cert_lemma_E1(0.45)) {
        fprintf(stderr, "FAIL: cert_lemma_E1\n");
        return 0;
    }
    if (!cert_vertex_or_low_t3(1.0, T3_MIN, 1.30, 0.65, 0.45)) {
        fprintf(stderr, "FAIL: cert_vertex\n");
        return 0;
    }
    if (!cert_vertex_or_low_t3(T2_MIN, 0.25, 1.15, 0.65, 0.45)) {
        fprintf(stderr, "FAIL: cert_low_t3_edge\n");
        return 0;
    }
    if (!cert_edge_case0()) {
        fprintf(stderr, "FAIL: cert_edge_case0\n");
        return 0;
    }
    if (!cert_edge_x3_eq_1(0.45)) {
        fprintf(stderr, "FAIL: cert_edge_x3_eq_1\n");
        return 0;
    }
    return 1;
}

/* ============================================================================
 * Stratum C 1-box 5D Hessian certificate in diagonalized coordinates
 * ============================================================================ */
static ad2 ad2_u2_over_p2mu2(ad2 u, ad2 p) {
    ad2 t = ad2_div_pos(u, p);
    iv tv = t.v;
    iv t2 = iv_sqr(tv);
    iv om = iv_sub(iv_pt(1.0), t2);
    iv om2 = iv_sqr(om);
    iv om3 = iv_mul(om2, om);
    iv fv = iv_div_pos_den(t2, om);
    iv f1 = iv_div_pos_den(iv_mul(iv_pt(2.0), tv), om2);
    iv f2 = iv_div_pos_den(iv_add(iv_pt(2.0), iv_mul(iv_pt(6.0), t2)), om3);
    return ad2_compose(t, fv, f1, f2);
}

static ad2 eval_F_stratumC_diag(iv s2_iv, iv s3_iv, iv u1_iv, iv u2_iv, iv s1_iv) {
    ad2 s2 = ad2_var(5, s2_iv, 0);
    ad2 s3 = ad2_var(5, s3_iv, 1);
    ad2 u1 = ad2_var(5, u1_iv, 2);
    ad2 u2 = ad2_var(5, u2_iv, 3);
    ad2 s1 = ad2_var(5, s1_iv, 4);

    ad2 d1 = ad2_add(ad2_add(s1, s2), s3);
    ad2 d2 = ad2_sub(ad2_sub(s1, s2), s3);
    ad2 d3 = ad2_sub(ad2_sub(s2, s1), s3);
    ad2 d4 = ad2_sub(ad2_sub(s3, s1), s2);

    ad2 c25 = ad2_const(5, iv_pt(0.25));
    ad2 a1 = ad2_add(c25, d1);
    ad2 a2 = ad2_add(c25, d2);
    ad2 a3 = ad2_add(c25, d3);
    ad2 a4 = ad2_add(c25, d4);

    ad2 c4 = ad2_const(5, iv_pt(4.0));
    ad2 p1p = ad2_add(c25, s1), p1m = ad2_sub(c25, s1);
    ad2 q3p = ad2_u2_over_p2mu2(ad2_add(s2, s3), p1p);
    ad2 q3m = ad2_u2_over_p2mu2(ad2_sub(s2, s3), p1m);
    ad2 Sm4 = ad2_add(
        ad2_add(ad2_const(5, iv_pt(12.0)),
                ad2_mul(ad2_const(5, iv_pt(16.0)), ad2_u2_over_p2mu2(s1, c25))),
        ad2_mul(ad2_const(5, iv_pt(2.0)),
                ad2_add(ad2_div_pos(q3p, p1p), ad2_div_pos(q3m, p1m))));

    ad2 r1 = ad2_add(c4, ad2_mul(c4, ad2_add(
        ad2_u2_over_p2mu2(ad2_add(s1, s2), ad2_add(c25, s3)),
        ad2_u2_over_p2mu2(ad2_sub(s1, s2), ad2_sub(c25, s3)))));
    ad2 r2 = ad2_add(c4, ad2_mul(c4, ad2_add(
        ad2_u2_over_p2mu2(ad2_add(s1, s3), ad2_add(c25, s2)),
        ad2_u2_over_p2mu2(ad2_sub(s1, s3), ad2_sub(c25, s2)))));
    ad2 r3 = ad2_add(c4, ad2_mul(c4, ad2_add(q3p, q3m)));

    ad2 w1 = ad2_add(u1, ad2_add(s2, s3));
    ad2 w2 = ad2_add(u2, ad2_sub(s3, s2));

    ad2 z1 = ad2_add(c25, w1);
    ad2 z2 = ad2_sub(c25, w1);
    ad2 z3 = ad2_add(ad2_const(5, iv_pt(-0.25)), w2);
    ad2 z4 = ad2_sub(ad2_const(5, iv_pt(-0.25)), w2);

    ad2 lhs = ad2_add(
        ad2_add(ad2_mul(ad2_abspow_p0(z1), ad2_pospow_neg_pm1(a1)),
                ad2_mul(ad2_abspow_p0(z2), ad2_pospow_neg_pm1(a2))),
        ad2_add(ad2_mul(ad2_abspow_p0(z3), ad2_pospow_neg_pm1(a3)),
                ad2_mul(ad2_abspow_p0(z4), ad2_pospow_neg_pm1(a4))));

    ad2 th1 = ad2_div_pos(r1, Sm4);
    ad2 th2 = ad2_div_pos(r2, Sm4);
    ad2 inv_th3 = ad2_div_pos(Sm4, r3);
    iv half_p0 = iv_pow_pos(iv_pt(0.5), P0_LO, P0_HI);

    ad2 rhs = ad2_add(
        ad2_add(ad2_mul(ad2_abspow_p0(ad2_sub(w2, w1)), ad2_pospow_neg_pm1(th1)),
                ad2_mul(ad2_abspow_p0(ad2_add(w1, w2)), ad2_pospow_neg_pm1(th2))),
        ad2_mul(ad2_const(5, half_p0), ad2_pospow_pm1(inv_th3)));

    return ad2_sub(lhs, rhs);
}

static ad2 ad2_phi_p0(ad2 t) {
    iv one = iv_pt(1.0);
    iv op = iv_add(one, t.v);
    iv p0 = iv_make(P0_LO, P0_HI);
    iv pm1 = iv_make(P0M1_LO, P0M1_HI);
    iv fv = iv_sub(iv_sub(iv_pow_pos(op, P0_LO, P0_HI), one), iv_mul(p0, t.v));
    iv f1 = iv_mul(p0, iv_sub(iv_pow_pos(op, P0M1_LO, P0M1_HI), one));
    iv f2 = iv_mul(iv_mul(p0, pm1), iv_pow_pos(op, P0M2_LO, P0M2_HI));
    return ad2_compose(t, fv, f1, f2);
}

/* 4D Hessian of F(s1, y) with respect to y = (s2, s3, u1, u2) at fixed s1.
 * Because F(s1, -y) == F(s1, y) identically for every s1 in (-0.25, 0.25),
 * grad_y F(s1, 0) == 0, so F(s1, y) = F(s1, 0) + int_0^1 (1-tau) y^T H_y(s1, tau*y) y dtau.
 * The s1-only constant term of LHS has zero y-derivatives and is omitted here. */
static ad2 eval_F_stratumC_4d(iv s2_iv, iv s3_iv, iv u1_iv, iv u2_iv, iv s1_iv) {
    ad2 s2 = ad2_var(4, s2_iv, 0);
    ad2 s3 = ad2_var(4, s3_iv, 1);
    ad2 u1 = ad2_var(4, u1_iv, 2);
    ad2 u2 = ad2_var(4, u2_iv, 3);
    ad2 s1 = ad2_const(4, s1_iv);
    ad2 z0 = ad2_const(4, iv_pt(0.0));

    ad2 d1 = ad2_add(ad2_add(s1, s2), s3);
    ad2 d2 = ad2_sub(ad2_sub(s1, s2), s3);
    ad2 d3 = ad2_sub(ad2_sub(s2, s1), s3);
    ad2 d4 = ad2_sub(ad2_sub(s3, s1), s2);

    ad2 c25 = ad2_const(4, iv_pt(0.25));
    ad2 a1 = ad2_add(c25, d1);
    ad2 a2 = ad2_add(c25, d2);
    ad2 a3 = ad2_add(c25, d3);
    ad2 a4 = ad2_add(c25, d4);

    iv p1p_iv = iv_add(iv_pt(0.25), s1_iv);
    iv p1m_iv = iv_sub(iv_pt(0.25), s1_iv);
    iv cp_iv = iv_div_pos_den(iv_pt(0.25), p1p_iv);
    iv cm_iv = iv_div_pos_den(iv_pt(0.25), p1m_iv);
    iv cp_p0 = iv_pow_pos(cp_iv, P0_LO, P0_HI);
    iv cm_p0 = iv_pow_pos(cm_iv, P0_LO, P0_HI);

    ad2 cp = ad2_const(4, cp_iv);
    ad2 cm = ad2_const(4, cm_iv);
    ad2 nu1 = ad2_sub(z0, u1);
    ad2 nu2 = ad2_sub(z0, u2);

    ad2 lhs = ad2_add(
        ad2_mul(ad2_const(4, cp_p0), ad2_add(
            ad2_mul(a1, ad2_phi_p0(ad2_div_pos(u1, ad2_mul(cp, a1)))),
            ad2_mul(a2, ad2_phi_p0(ad2_div_pos(nu1, ad2_mul(cp, a2)))))),
        ad2_mul(ad2_const(4, cm_p0), ad2_add(
            ad2_mul(a3, ad2_phi_p0(ad2_div_pos(nu2, ad2_mul(cm, a3)))),
            ad2_mul(a4, ad2_phi_p0(ad2_div_pos(u2, ad2_mul(cm, a4)))))));

    ad2 c4 = ad2_const(4, iv_pt(4.0));
    ad2 p1p = ad2_const(4, p1p_iv), p1m = ad2_const(4, p1m_iv);
    ad2 s2ps3 = ad2_add(s2, s3), s2ms3 = ad2_sub(s2, s3);
    ad2 q3p = ad2_u2_over_p2mu2(s2ps3, p1p);
    ad2 q3m = ad2_u2_over_p2mu2(s2ms3, p1m);
    iv q1_iv = iv_div_pos_den(iv_sqr(s1_iv), iv_sub(iv_pt(0.0625), iv_sqr(s1_iv)));
    iv base3 = iv_add(iv_pt(3.0), iv_mul(iv_pt(4.0), q1_iv));
    iv kp_iv = iv_sub(iv_div_pos_den(iv_pt(0.5), p1p_iv), base3);
    iv km_iv = iv_sub(iv_div_pos_den(iv_pt(0.5), p1m_iv), base3);
    ad2 qsum = ad2_add(q3p, q3m);
    ad2 inv_th3 = ad2_add(ad2_const(4, base3),
        ad2_div_pos(ad2_add(ad2_mul(ad2_const(4, kp_iv), q3p), ad2_mul(ad2_const(4, km_iv), q3m)),
                    ad2_add(ad2_const(4, iv_pt(1.0)), qsum)));

    ad2 Sm4 = ad2_add(
        ad2_const(4, iv_mul(iv_pt(4.0), base3)),
        ad2_mul(ad2_const(4, iv_pt(2.0)),
                ad2_add(ad2_div_pos(q3p, p1p), ad2_div_pos(q3m, p1m))));

    ad2 r1 = ad2_add(c4, ad2_mul(c4, ad2_add(
        ad2_u2_over_p2mu2(ad2_add(s1, s2), ad2_add(c25, s3)),
        ad2_u2_over_p2mu2(ad2_sub(s1, s2), ad2_sub(c25, s3)))));
    ad2 r2 = ad2_add(c4, ad2_mul(c4, ad2_add(
        ad2_u2_over_p2mu2(ad2_add(s1, s3), ad2_add(c25, s2)),
        ad2_u2_over_p2mu2(ad2_sub(s1, s3), ad2_sub(c25, s2)))));

    ad2 w1 = ad2_add(u1, ad2_mul(cp, s2ps3));
    ad2 w2 = ad2_sub(u2, ad2_mul(cm, s2ms3));

    ad2 th1 = ad2_div_pos(r1, Sm4);
    ad2 th2 = ad2_div_pos(r2, Sm4);
    iv half_p0 = iv_pow_pos(iv_pt(0.5), P0_LO, P0_HI);

    ad2 rhs = ad2_add(
        ad2_add(ad2_mul(ad2_abspow_p0(ad2_sub(w2, w1)), ad2_pospow_neg_pm1(th1)),
                ad2_mul(ad2_abspow_p0(ad2_add(w1, w2)), ad2_pospow_neg_pm1(th2))),
        ad2_mul(ad2_const(4, half_p0), ad2_pospow_pm1(inv_th3)));

    return ad2_sub(lhs, rhs);
}

/* Certify 1D Stratum-C curve: g(t) = F(t/4, 0, 0, 0, 0) >= 0 for all |t| <= 0.96 (|s1| <= 0.24).
 * g(t) = 0.5*((1+t)^(1-p0) + (1-t)^(1-p0)) - 2^(-p0)*((3+t^2)/(1-t^2))^(p0-1).
 * Exact g(0) = 0, dg/dt(0) = 0 (even). Certify d2g/dt2 > 0 on [0, 0.05] and g(t) > 0 on [0.05, 0.96]. */
static int verify_stratumC_curve(void) {
    iv half = iv_pt(0.5), one = iv_pt(1.0);
    iv half_p0 = iv_pow_pos(half, P0_LO, P0_HI);
    for (int k = 0; k < 10; ++k) {
        iv t_iv = iv_make(0.005 * k, 0.005 * (k + 1));
        ad2 t = ad2_var(1, t_iv, 0);
        ad2 c1 = ad2_const(1, one), c3 = ad2_const(1, iv_pt(3.0));
        ad2 lhs = ad2_mul(ad2_const(1, half),
                          ad2_add(ad2_pospow_neg_pm1(ad2_add(c1, t)),
                                  ad2_pospow_neg_pm1(ad2_sub(c1, t))));
        ad2 t2 = ad2_mul(t, t);
        ad2 inv_th3 = ad2_div_pos(ad2_add(c3, t2), ad2_sub(c1, t2));
        ad2 rhs = ad2_mul(ad2_const(1, half_p0), ad2_pospow_pm1(inv_th3));
        ad2 g = ad2_sub(lhs, rhs);
        if (!(iv_lo(g.h[0][0]) > 0.0)) return 0;
    }
    const int N = 500000;
    double prev_b = 0.05;
    for (int k = 0; k < N; ++k) {
        double a = prev_b;
        double b = (k + 1 == N) ? 0.96 : (0.05 + (0.91 * (k + 1)) / N);
        prev_b = b;
        iv t = iv_make(a, b);
        iv t2 = iv_sqr(t);
        iv lhs = iv_mul(half, iv_add(iv_div_pos_den(one, iv_pow_pos(iv_add(one, t), P0M1_LO, P0M1_HI)),
                                     iv_div_pos_den(one, iv_pow_pos(iv_sub(one, t), P0M1_LO, P0M1_HI))));
        iv inv_th3 = iv_div_pos_den(iv_add(iv_pt(3.0), t2), iv_sub(one, t2));
        iv rhs = iv_mul(half_p0, iv_pow_pos(inv_th3, P0M1_LO, P0M1_HI));
        if (!(iv_lo(iv_sub(lhs, rhs)) > 0.0)) return 0;
    }
    return 1;
}

#define STRATUMC_N 160
#define STRATUMC_S1_MAX 0.16
#define STRATUMC_STEP 0.002
static double g_stratumC_lo[STRATUMC_N];
static double g_stratumC_hi[STRATUMC_N];
static double g_stratumC_R[STRATUMC_N];
static int g_stratumC_ready = 0;

/* Certify H_y(s1, y) > 0 on [-R, R]^4 using y -> -y symmetry:
 * H_y(s1, -y) = H_y(s1, y), so it suffices to cover [0, R] x [-R, R]^3
 * with nsub subdivisions per half-axis. */
static int cert_stratumC_tube_slice(iv s1, double R, int nsub) {
    double h = R / nsub;
    for (int i0 = 0; i0 < nsub; ++i0) {
        iv s2 = iv_make(i0 * h, (i0 + 1) * h);
        for (int i1 = -nsub; i1 < nsub; ++i1) {
            iv s3 = iv_make(i1 * h, (i1 + 1) * h);
            for (int i2 = -nsub; i2 < nsub; ++i2) {
                iv u1 = iv_make(i2 * h, (i2 + 1) * h);
                for (int i3 = -nsub; i3 < nsub; ++i3) {
                    iv u2 = iv_make(i3 * h, (i3 + 1) * h);
                    ad2 rc = eval_F_stratumC_4d(s2, s3, u1, u2, s1);
                    if (!iv_is_posdef(4, rc.h)) return 0;
                }
            }
        }
    }
    return 1;
}

static int verify_stratumC(void) {
    if (!verify_stratumC_curve()) return 0;
    iv b = iv_make(-R_C, R_C);
    ad2 res = eval_F_stratumC_diag(b, b, b, b, b);
    if (!iv_is_posdef(5, res.h)) return 0;

    static const double r_cands[] = { 0.012, 0.010, 0.008, 0.006, 0.004, 0.002 };
    const int ncands = (int)(sizeof(r_cands) / sizeof(r_cands[0]));
    for (int k = 0; k < STRATUMC_N; ++k) {
        double lo = (k == 0) ? -STRATUMC_S1_MAX : g_stratumC_hi[k - 1];
        double hi = (k + 1 == STRATUMC_N) ? STRATUMC_S1_MAX : (-STRATUMC_S1_MAX + (k + 1) * STRATUMC_STEP);
        g_stratumC_lo[k] = lo;
        g_stratumC_hi[k] = hi;
        iv s1 = iv_make(lo, hi);
        double best_r = 0.0;
        for (int c = 0; c < ncands; ++c) {
            if (cert_stratumC_tube_slice(s1, r_cands[c], 2)) {
                best_r = r_cands[c];
                break;
            }
        }
        g_stratumC_R[k] = best_r;
    }
    g_stratumC_ready = 1;
    return 1;
}

/* Check if a box in (t1, t2, a4, t3, x1, x2, x3) lies inside the certified Stratum C
 * neighborhood (either the 5D ball around s1=0 or the pre-certified 4D valley tube). */
static int inside_stratumC(iv t1, iv t2, iv a4, iv t3, iv x1, iv x2, iv x3) {
    if (iv_lo(t1) < 0.70 || iv_lo(t3) < 0.70) return 0;
    iv one = iv_pt(1.0);
    iv D3 = iv_add(one, iv_mul(t2, iv_add(one, t1)));
    iv a[4];
    a[3] = a4;
    a[2] = iv_div_pos_den(iv_sub(one, a4), D3);
    a[1] = iv_mul(t2, a[2]);
    a[0] = iv_mul(t1, a[1]);

    iv x[3] = { x1, x2, x3 };
    iv z[4];
    z[0] = iv_mul(a[0], x1);
    z[1] = iv_mul(a[1], x2);
    z[2] = iv_mul(a[2], x3);
    z[3] = iv_neg(iv_add(z[0], iv_add(z[1], z[2])));

    static const int perms[3][4] = { {0,1,2,3}, {0,2,1,3}, {0,3,1,2} };
    iv c25 = iv_pt(0.25), half = iv_pt(0.5);
    int nperm = (iv_lo(t2) >= 0.70) ? 3 : 1;
    for (int p = 0; p < nperm; ++p) {
        int i0 = perms[p][0], i1 = perms[p][1], i2 = perms[p][2], i3 = perms[p][3];
        iv s_pos = (p == 2) ? iv_neg(iv_add(z[1], z[2])) : iv_add(z[i0], z[i1]);
        double sgn = 0.0;
        if (iv_lo(s_pos) > 0.05) sgn = 1.0;
        else if (iv_hi(s_pos) < -0.05) sgn = -1.0;
        else continue;

        iv s_pos_abs = (sgn > 0.0) ? s_pos : iv_neg(s_pos);
        iv s1, s2, s3;
        if (p == 0) {
            /* Exact cancellation-free formulas for p=0: (0,1; 2,3) */
            iv a01 = iv_mul(iv_sub(one, a4), iv_div_pos_den(iv_mul(t2, iv_add(one, t1)), D3));
            s1 = iv_sub(iv_mul(half, a01), c25);
            iv dp = iv_mul(half, iv_mul(a[1], iv_sub(t1, one)));
            iv dm = iv_mul(half, iv_sub(a[2], a[3]));
            s2 = iv_mul(half, iv_add(dp, dm));
            s3 = iv_mul(half, iv_sub(dp, dm));
        } else {
            iv d0 = iv_sub(a[i0], c25), d1 = iv_sub(a[i1], c25);
            iv d2 = iv_sub(a[i2], c25), d3 = iv_sub(a[i3], c25);
            s1 = iv_mul(half, iv_add(d0, d1));
            s2 = iv_mul(half, iv_add(d0, d2));
            s3 = iv_mul(half, iv_add(d0, d3));
        }
        double ms1 = iv_mag(s1);
        if (ms1 > STRATUMC_S1_MAX) continue;
        double my_s = iv_mag(s2);
        if (iv_mag(s3) > my_s) my_s = iv_mag(s3);
        if (my_s > 0.015) continue;

        iv u1, u2;
        if (p == 0) {
            /* Exact cancellation-free formulas for p=0: (0,1; 2,3) */
            iv tx = iv_add(iv_mul(t1, x1), x2);
            iv tx_abs = (sgn > 0.0) ? tx : iv_neg(tx);
            if (iv_lo(tx_abs) <= 0.05) continue;
            iv den1 = iv_mul(iv_pt(2.0), iv_mul(tx_abs, iv_add(t1, one)));
            iv num1 = iv_mul(t1, iv_sub(x1, x2));
            u1 = iv_div_pos_den((sgn > 0.0) ? num1 : iv_neg(num1), den1);
            iv ratio2 = iv_div_pos_den((sgn > 0.0) ? x3 : iv_neg(x3), iv_mul(t2, tx_abs));
            iv a2_frac = iv_div_pos_den(a[2], iv_add(a[2], a[3]));
            u2 = iv_mul(half, iv_add(ratio2, a2_frac));
        } else if (p == 1) {
            /* Exact cancellation-free formulas for p=1: (0,2; 1,3) */
            iv num1 = iv_mul(iv_mul(a[0], a[2]), iv_sub(x[0], x[2]));
            iv den1 = iv_mul(iv_pt(2.0), iv_mul(s_pos_abs, iv_add(a[0], a[2])));
            u1 = iv_div_pos_den((sgn > 0.0) ? num1 : iv_neg(num1), den1);
            iv ratio2 = iv_div_pos_den((sgn > 0.0) ? z[1] : iv_neg(z[1]), s_pos_abs);
            iv a1_frac = iv_div_pos_den(a[1], iv_add(a[1], a[3]));
            u2 = iv_mul(half, iv_add(ratio2, a1_frac));
        } else {
            /* Exact cancellation-free formulas for p=2: (0,3; 1,2) */
            iv ratio1 = iv_div_pos_den((sgn > 0.0) ? z[0] : iv_neg(z[0]), s_pos_abs);
            iv a0_frac = iv_div_pos_den(a[0], iv_add(a[0], a[3]));
            u1 = iv_mul(half, iv_sub(ratio1, a0_frac));
            iv num2 = iv_mul(iv_mul(a[1], a[2]), iv_sub(x[1], x[2]));
            iv den2 = iv_mul(iv_pt(2.0), iv_mul(s_pos_abs, iv_add(a[1], a[2])));
            u2 = iv_div_pos_den((sgn > 0.0) ? num2 : iv_neg(num2), den2);
        }
        double my_u = iv_mag(u1);
        if (iv_mag(u2) > my_u) my_u = iv_mag(u2);
        if (my_u > 0.015) continue;

        /* O(1) lookup in startup-certified Stratum C 4D valley tube table */
        if (g_stratumC_ready && iv_lo(s1) >= -STRATUMC_S1_MAX && iv_hi(s1) <= STRATUMC_S1_MAX) {
            int klo = (int)floor((iv_lo(s1) + STRATUMC_S1_MAX) / STRATUMC_STEP);
            int khi = (int)floor((iv_hi(s1) + STRATUMC_S1_MAX) / STRATUMC_STEP);
            if (klo < 0) klo = 0;
            if (khi >= STRATUMC_N) khi = STRATUMC_N - 1;
            /* Exact gap-free tile cover guard under FE_UPWARD */
            while (klo > 0 && g_stratumC_lo[klo] > iv_lo(s1)) klo--;
            while (khi + 1 < STRATUMC_N && g_stratumC_hi[khi] < iv_hi(s1)) khi++;
            double r_min = 1.0;
            for (int k = klo; k <= khi; ++k) {
                if (g_stratumC_R[k] < r_min) r_min = g_stratumC_R[k];
            }
            if (r_min > 0.0 && my_s <= r_min && my_u <= r_min) return 1;
        }

        /* Fallback: 5D Stratum C ball around s1 = 0 */
        if (ms1 <= R_C && my_s <= R_C && my_u <= R_C) {
            iv p1p = iv_add(c25, s1), p1m = iv_sub(c25, s1);
            iv cp = iv_div_pos_den(c25, p1p);
            iv cm = iv_div_pos_den(c25, p1m);
            iv w1 = iv_add(u1, iv_mul(cp, iv_add(s2, s3)));
            iv w2 = iv_sub(u2, iv_mul(cm, iv_sub(s2, s3)));
            iv u1_0 = iv_sub(w1, iv_add(s2, s3));
            iv u2_0 = iv_add(w2, iv_sub(s2, s3));
            if (iv_mag(u1_0) <= R_C && iv_mag(u2_0) <= R_C) return 1;
        }
    }
    return 0;
}

/* ============================================================================
 * On-the-fly Stratum B 3x3 Hessian (nonsingular in t1, t2 for bulk)
 * ============================================================================ */
static inline ad2 ad2_neg3(ad2 a) { return ad2_sub(ad2_const(3, iv_pt(0.0)), a); }

/* Diagonalized 3x3 Stratum B Hessian of Phi on bulk t1 in [T1_MIN, 1] */
static ad2 eval_Phi_stratumB_diag(iv t1_iv, iv t2_iv, iv del_iv, iv v1_iv, iv v2_iv) {
    ad2 v1  = ad2_var(3, v1_iv, 0);
    ad2 v2  = ad2_var(3, v2_iv, 1);
    ad2 del = ad2_var(3, del_iv, 2);
    ad2 c1  = ad2_const(3, iv_pt(1.0));
    ad2 t1  = ad2_const(3, t1_iv);
    ad2 t2  = ad2_const(3, t2_iv);
    ad2 opt1 = ad2_add(c1, t1);
    ad2 D3   = ad2_add(c1, ad2_mul(opt1, t2));
    ad2 a4   = ad2_add(ad2_const(3, iv_pt(0.5)), del);
    ad2 oma4 = ad2_sub(ad2_const(3, iv_pt(0.5)), del);
    ad2 t3   = ad2_div_pos(oma4, ad2_mul(a4, D3));

    ad2 opt3 = ad2_add(c1, t3);
    ad2 t2t3 = ad2_mul(t2, t3);
    ad2 Z    = ad2_div_pos(c1, a4);
    ad2 P    = ad2_mul(ad2_add(t1, t3), ad2_add(c1, ad2_mul(t1, t3)));
    ad2 B    = ad2_mul(ad2_div_pos(ad2_mul(ad2_const(3, iv_pt(2.0)), del), a4),
                       ad2_add(ad2_sub(c1, t3), ad2_mul(opt1, t2t3)));

    ad2 q1223 = ad2_add(c1, ad2_mul(t1, ad2_mul(t2, t2t3)));
    ad2 M     = ad2_add(c1, ad2_div_pos(ad2_mul(t1, ad2_mul(t2, B)),
                                        ad2_mul(Z, ad2_mul(opt1, q1223))));
    ad2 gam   = ad2_div_pos(ad2_mul(t1, ad2_mul(opt3, B)), ad2_mul(Z, P));

    ad2 r1  = ad2_div_pos(opt1, ad2_add(c1, ad2_mul(t1, t3)));
    ad2 r2  = ad2_div_pos(ad2_mul(t3, opt1), ad2_add(t1, t3));
    ad2 C1  = ad2_pospow_pm1(ad2_mul(r1, M));
    ad2 C2  = ad2_pospow_pm1(ad2_mul(r2, M));
    ad2 t3r = ad2_pospow_pm1(t3);

    ad2 y   = ad2_add(c1, v2);
    ad2 w   = ad2_div_pos(v1, opt1);
    ad2 u   = ad2_div_pos(w, y);
    ad2 yp0 = ad2_abspow_p0(y);
    ad2 q12 = ad2_mul(t2, ad2_mul(yp0, ad2_sub(
        ad2_add(ad2_mul(t1, ad2_abspow_p0(ad2_add(c1, u))),
                ad2_abspow_p0(ad2_sub(c1, ad2_mul(t1, u)))),
        ad2_mul(opt1, ad2_pospow_pm1(ad2_sub(c1, gam)))
    )));

    ad2 s123 = ad2_add(c1, ad2_mul(opt1, ad2_mul(t2, y)));
    ad2 s23  = ad2_add(c1, ad2_mul(t2, ad2_sub(y, ad2_mul(t1, w))));
    ad2 s13  = ad2_add(c1, ad2_mul(t1, ad2_mul(t2, ad2_add(y, w))));
    ad2 q34  = ad2_sub(
        ad2_add(ad2_mul(t3r, ad2_abspow_p0(s123)), c1),
        ad2_add(ad2_mul(ad2_mul(C1, t3r), ad2_abspow_p0(s23)),
                ad2_mul(C2, ad2_abspow_p0(s13)))
    );
    return ad2_add(q12, q34);
}

static inline int iv_quad_form_nonneg(iv H[5][5], iv u0, iv u1, iv u2) {
    iv u[3] = { u0, u1, u2 };
    iv q = iv_pt(0.0);
    for (int i = 0; i < 3; ++i) {
        q = iv_add(q, iv_mul(H[i][i], iv_sqr(u[i])));
        for (int j = i + 1; j < 3; ++j) {
            q = iv_add(q, iv_mul(iv_pt(2.0), iv_mul(H[i][j], iv_mul(u[i], u[j]))));
        }
    }
    return (iv_lo(q) >= 0.0);
}

static int check_stratumB_bulk_del(iv t1, iv t2, iv del, iv v1, iv v2) {
    iv hv1  = iv_hull(iv_pt(0.0), v1);
    iv hv2  = iv_hull(iv_pt(0.0), v2);
    iv hdel = iv_hull(iv_pt(0.0), del);
    ad2 res = eval_Phi_stratumB_diag(t1, t2, hdel, hv1, hv2);
    if (iv_is_posdef(3, res.h) || iv_quad_form_nonneg(res.h, v1, v2, del)) return 1;
    double mdel = iv_mag(del), mv1 = iv_mag(v1), mv2 = iv_mag(v2);
    static const int Ks[2] = { 4, 8 };
    for (int ki = 0; ki < 2; ++ki) {
        int K = Ks[ki];
        if (K == 4 && (mdel > 0.06 || mv1 > 0.16 || mv2 > 0.16)) continue;
        if (K == 8 && (mdel > 0.025 || mv1 > 0.07 || mv2 > 0.07)) continue;
        double invK = 1.0 / (double)K;
        double inv2K2 = 1.0 / (double)(2 * K * K);
        iv H_avg[5][5];
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                H_avg[i][j] = iv_pt(0.0);
        for (int k = 0; k < K; ++k) {
            iv sk = iv_make(k * invK, (k + 1) * invK);
            iv wk = iv_pt((double)(2 * K - 2 * k - 1) * inv2K2);
            ad2 rk = eval_Phi_stratumB_diag(t1, t2, iv_mul(sk, del), iv_mul(sk, v1), iv_mul(sk, v2));
            for (int i = 0; i < 3; ++i)
                for (int j = i; j < 3; ++j) {
                    H_avg[i][j] = iv_add(H_avg[i][j], iv_mul(wk, rk.h[i][j]));
                    H_avg[j][i] = H_avg[i][j];
                }
        }
        if (iv_is_posdef(3, H_avg) || iv_quad_form_nonneg(H_avg, v1, v2, del)) return 1;
    }
    return 0;
}

static int check_stratumB_bulk(iv t1, iv t2, iv t3, iv x1, iv x2, iv x3) {
    int pos = (iv_lo(x1) > 0.5 && iv_lo(x2) > 0.5 && iv_lo(x3) > 0.5);
    int neg = (iv_hi(x1) < -0.5 && iv_hi(x2) < -0.5 && iv_hi(x3) < -0.5);
    if (!pos && !neg) return 0;
    if (neg) { x1 = iv_neg(x1); x2 = iv_neg(x2); x3 = iv_neg(x3); }

    iv one = iv_pt(1.0);
    iv opt1 = iv_add(one, t1);
    iv D3 = iv_add(one, iv_mul(opt1, t2));
    iv a4 = iv_div_pos_den(one, iv_add(one, iv_mul(t3, D3)));
    iv del = iv_sub(a4, iv_pt(0.5));
    if (iv_mag(del) > 0.08) return 0;

    iv v1 = iv_div_pos_den(iv_sub(x1, x2), x3);
    /* Exact x2-dependency-free identity: (x2 + t1*x1)/((1+t1)*x3) - 1 = (1 - r_t1)*(x2-x3)/x3 + r_t1*(x1-x3)/x3 */
    iv r_t1_lo = iv_div_pos_den(iv_pt(iv_lo(t1)), iv_add(one, iv_pt(iv_lo(t1))));
    iv r_t1_hi = iv_div_pos_den(iv_pt(iv_hi(t1)), iv_add(one, iv_pt(iv_hi(t1))));
    iv r_t1 = iv_make(iv_lo(r_t1_lo), iv_hi(r_t1_hi));
    iv v2 = iv_add(iv_mul(iv_sub(one, r_t1), iv_div_pos_den(iv_sub(x2, x3), x3)),
                   iv_mul(r_t1, iv_div_pos_den(iv_sub(x1, x3), x3)));
    if (iv_mag(v1) > 0.22 || iv_mag(v2) > 0.22) return 0;

    if (iv_lo(del) < 0.0 && iv_hi(del) > 0.0) {
        return check_stratumB_bulk_del(t1, t2, iv_make(iv_lo(del), 0.0), v1, v2)
            && check_stratumB_bulk_del(t1, t2, iv_make(0.0, iv_hi(del)), v1, v2);
    }
    return check_stratumB_bulk_del(t1, t2, del, v1, v2);
}

/* ============================================================================
 * Nonsingular Psi = Phi / t1 for t1 in [0, T1_MIN]
 * ============================================================================ */

/* ad2 version of g_r(u) = ((1+u)^r - 1)/u for small |u| <= 0.3 (near Stratum B,
 * u = O(t1) <= 0.01!). Uses exact Taylor with remainder for value, d1, d2!
 * Actually even cleaner: for |u| <= 0.1, compute g_r(u), g_r'(u), g_r''(u) via
 * 5-term Taylor series with exact Lagrange remainder! */
static inline ad2 ad2_gr(ad2 u) {
    iv uv = u.v;
    if (iv_lo(uv) > 0.20) {
        ad2 c1 = ad2_const(u.n, iv_pt(1.0));
        return ad2_div_pos(ad2_sub(ad2_pospow_pm1(ad2_add(c1, u)), c1), u);
    }
    if (iv_hi(uv) < -0.20 && iv_lo(uv) > -0.99) {
        ad2 c1 = ad2_const(u.n, iv_pt(1.0));
        return ad2_div_pos(ad2_sub(c1, ad2_pospow_pm1(ad2_add(c1, u))), ad2_neg3(u));
    }
    iv r0 = iv_make(P0M1_LO, P0M1_HI);
    iv r1 = iv_make(P0M2_LO, P0M2_HI);
    iv r2 = iv_sub(r1, iv_pt(1.0));
    iv r3 = iv_sub(r2, iv_pt(1.0));
    iv r4 = iv_sub(r3, iv_pt(1.0));
    iv r5 = iv_sub(r4, iv_pt(1.0));
    iv r6 = iv_sub(r5, iv_pt(1.0));

    /* Coefficients c_k = r(r-1)...(r-k) / (k+1)! for g_r(u) = sum_{k=0}^inf c_k u^k */
    iv c0 = r0;
    iv c1 = iv_div_pos_den(iv_mul(c0, r1), iv_pt(2.0));
    iv c2 = iv_div_pos_den(iv_mul(c1, r2), iv_pt(3.0));
    iv c3 = iv_div_pos_den(iv_mul(c2, r3), iv_pt(4.0));
    iv c4 = iv_div_pos_den(iv_mul(c3, r4), iv_pt(5.0));

    iv hu = iv_add(iv_pt(1.0), iv_hull(iv_pt(0.0), uv)); /* 1 + [0,1]*u */
    /* Remainder for g_r: c5 * (1+xi)^(r-6) * u^5 */
    iv c5 = iv_div_pos_den(iv_mul(c4, r5), iv_pt(6.0));
    iv m6 = iv_sub(iv_pt(6.0), r0);
    iv rem0 = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(hu, iv_lo(m6), iv_hi(m6)));

    iv u2 = iv_sqr(uv);
    iv u3 = iv_mul(u2, uv);
    iv u4 = iv_sqr(u2);
    iv u5 = iv_mul(u4, uv);

    iv fv = iv_add(c0, iv_add(iv_mul(c1, uv), iv_add(iv_mul(c2, u2),
            iv_add(iv_mul(c3, u3), iv_add(iv_mul(c4, u4), iv_mul(iv_mul(c5, rem0), u5))))));

    /* g_r'(u) = c1 + 2*c2*u + 3*c3*u^2 + 4*c4*u^3 + 5*c5*(1+xi)^(r-6)*u^4 ... wait:
     * g_r'(u) = int_0^1 r(r-1)*theta*(1+theta*u)^(r-2) dtheta, Taylor coeff of u^k is (k+1)*c_{k+1}.
     * Remainder after u^3 is 5*c5 * (1+xi)^(r-6) * u^4 (actually bound |(1+xi)^(r-6)| on hu). */
    iv f1 = iv_add(c1, iv_add(iv_mul(iv_mul(iv_pt(2.0), c2), uv),
            iv_add(iv_mul(iv_mul(iv_pt(3.0), c3), u2),
            iv_add(iv_mul(iv_mul(iv_pt(4.0), c4), u3),
                   iv_mul(iv_mul(iv_pt(5.0), c5), iv_mul(rem0, u4))))));

    /* g_r''(u) = 2*c2 + 6*c3*u + 12*c4*u^2 + 20*c5*u^3 + 30*c6*(1+xi)^(r-7)*u^4 */
    iv c6 = iv_div_pos_den(iv_mul(c5, r6), iv_pt(7.0));
    iv m7 = iv_sub(iv_pt(7.0), r0);
    iv rem2 = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(hu, iv_lo(m7), iv_hi(m7)));
    iv f2 = iv_add(iv_mul(iv_pt(2.0), c2),
            iv_add(iv_mul(iv_mul(iv_pt(6.0), c3), uv),
            iv_add(iv_mul(iv_mul(iv_pt(12.0), c4), u2),
            iv_add(iv_mul(iv_mul(iv_pt(20.0), c5), u3),
                   iv_mul(iv_mul(iv_pt(30.0), c6), iv_mul(rem2, u4))))));

    return ad2_compose(u, fv, f1, f2);
}

/* Exact ad2 for ((a + t1*b)^p - a^p) / t1 when a > 0 and a + [0, t1]*b > 0:
 * = p * b * a^{p-1} + p(p-1)/2 * t1 * b^2 * a^{p-2} + p(p-1)(p-2)/6 * t1^2 * b^3 * (a + [0,t1]*b)^{p-3}
 * Note: here t1 is a parameter interval (not a differentiation variable of ad2!). */
static ad2 ad2_diffpow_over_t1(ad2 a, ad2 b, iv t1_iv) {
    if (iv_lo(t1_iv) >= 0.05) {
        ad2 t1c = ad2_const(3, t1_iv);
        return ad2_div_pos(ad2_sub(ad2_abspow_p0(ad2_add(a, ad2_mul(t1c, b))), ad2_abspow_p0(a)), t1c);
    }
    iv p0  = iv_make(P0_LO, P0_HI);
    iv r0  = iv_make(P0M1_LO, P0M1_HI);
    iv r1  = iv_make(P0M2_LO, P0M2_HI);
    iv r2  = iv_sub(r1, iv_pt(1.0)); /* p0 - 3 < 0 */
    iv r3  = iv_sub(r2, iv_pt(1.0)); /* p0 - 4 < 0 */

    /* Term 1: p * b * a^{p-1} */
    ad2 apm1 = ad2_pospow_pm1(a);
    ad2 term1 = ad2_mul(ad2_const(3, p0), ad2_mul(b, apm1));

    /* Term 2: p(p-1)/2 * t1 * b^2 * a^{p-2} */
    iv apm2_v = iv_pow_pos(a.v, P0M2_LO, P0M2_HI);
    iv apm3_v = iv_div_pos_den(apm2_v, a.v);
    iv apm4_v = iv_div_pos_den(apm3_v, a.v);
    ad2 apm2 = ad2_compose(a, apm2_v, iv_mul(r1, apm3_v), iv_mul(iv_mul(r1, r2), apm4_v));
    iv c2 = iv_mul(iv_div_pos_den(iv_mul(p0, r0), iv_pt(2.0)), t1_iv);
    ad2 b2 = ad2_mul(b, b);
    ad2 term2 = ad2_mul(ad2_const(3, c2), ad2_mul(b2, apm2));

    /* Term 3: p(p-1)(p-2)/6 * t1^2 * b^3 * (a + [0,t1]*b)^{p-3}
     * Compute via integral int_0^1 (1-theta)^2 * 3/2 ... wait:
     * For F(x) = ((a(x) + t1*b(x))^p - a(x)^p)/t1, we have exact integral representation:
     *   F(x) = p * b(x) * a(x)^{p-1} + p(p-1)/2 * t1 * b(x)^2 * a(x)^{p-2}
     *        + p(p-1)(p-2)/2 * t1^2 * b(x)^3 * int_0^1 (1-s)^2 (a(x) + s*t1*b(x))^{p-3} ds.
     * Since s*t1 in [0, t1_hi], letting c = a + [0, t1]*b (as an ad2 with c.v = a.v + [0,t1]*b.v,
     * c.g = a.g + [0,t1]*b.g, c.h = a.h + [0,t1]*b.h), every derivative of the integrand wrt x
     * is enclosed by composing c with phi(w) = w^{p-3} and multiplying by int_0^1 (1-s)^2 ds = 1/3!
     */
    iv zt1 = iv_hull(iv_pt(0.0), t1_iv);
    ad2 c;
    c.n = 3;
    c.v = iv_add(a.v, iv_mul(zt1, b.v));
    for (int i = 0; i < 3; ++i) {
        c.g[i] = iv_add(a.g[i], iv_mul(zt1, b.g[i]));
        for (int j = i; j < 3; ++j)
            c.h[i][j] = c.h[j][i] = iv_add(a.h[i][j], iv_mul(zt1, b.h[i][j]));
    }
    iv c_pm2 = iv_pow_pos(c.v, P0M2_LO, P0M2_HI);
    iv c_pm3 = iv_div_pos_den(c_pm2, c.v);
    iv c_pm4 = iv_div_pos_den(c_pm3, c.v);
    iv c_pm5 = iv_div_pos_den(c_pm4, c.v);
    ad2 c_pow = ad2_compose(c, c_pm3, iv_mul(r2, c_pm4), iv_mul(iv_mul(r2, r3), c_pm5));
    iv c3 = iv_mul(iv_div_pos_den(iv_mul(iv_mul(p0, r0), r1), iv_pt(6.0)), iv_sqr(t1_iv));
    ad2 b3 = ad2_mul(b2, b);
    ad2 term3 = ad2_mul(ad2_const(3, c3), ad2_mul(b3, c_pow));

    return ad2_add(term1, ad2_add(term2, term3));
}

/* Diagonalized nonsingular 3x3 Stratum B Hessian of Psi = Phi / t1 on t1 in [0, T1_MIN] */
/* Exact ad2 for x^{p0 - 2} with x > 0 */
static inline ad2 ad2_pospow_pm2(ad2 x) {
    iv a0 = iv_make(P0M2_LO, P0M2_HI);
    iv a1 = iv_sub(a0, iv_pt(1.0));
    iv v0 = iv_pow_pos(x.v, P0M2_LO, P0M2_HI);
    iv vm1 = iv_div_pos_den(v0, x.v);
    iv vm2 = iv_div_pos_den(vm1, x.v);
    return ad2_compose(x, v0, iv_mul(a0, vm1), iv_mul(iv_mul(a0, a1), vm2));
}

/* Exact ad2 for g_{p0}(u) = ((1 + u)^{p0} - 1) / u via Taylor series with
 * rigorous integral Lagrange remainder on 1 + [0,1]*u > 0. */
static inline ad2 ad2_gp0(ad2 u) {
    iv uv = u.v;
    if (iv_lo(uv) > 0.20) {
        ad2 c1 = ad2_const(u.n, iv_pt(1.0));
        return ad2_div_pos(ad2_sub(ad2_abspow_p0(ad2_add(c1, u)), c1), u);
    }
    if (iv_hi(uv) < -0.20 && iv_lo(uv) > -0.99) {
        ad2 c1 = ad2_const(u.n, iv_pt(1.0));
        return ad2_div_pos(ad2_sub(c1, ad2_abspow_p0(ad2_add(c1, u))), ad2_neg3(u));
    }
    iv q0 = iv_make(P0_LO, P0_HI);
    iv q1 = iv_make(P0M1_LO, P0M1_HI);
    iv q2 = iv_make(P0M2_LO, P0M2_HI);
    iv q3 = iv_sub(q2, iv_pt(1.0));
    iv q4 = iv_sub(q3, iv_pt(1.0));
    iv q5 = iv_sub(q4, iv_pt(1.0));
    iv q6 = iv_sub(q5, iv_pt(1.0));

    iv c0 = q0;
    iv c1 = iv_div_pos_den(iv_mul(c0, q1), iv_pt(2.0));
    iv c2 = iv_div_pos_den(iv_mul(c1, q2), iv_pt(3.0));
    iv c3 = iv_div_pos_den(iv_mul(c2, q3), iv_pt(4.0));
    iv c4 = iv_div_pos_den(iv_mul(c3, q4), iv_pt(5.0));
    iv c5 = iv_div_pos_den(iv_mul(c4, q5), iv_pt(6.0));
    iv c6 = iv_div_pos_den(iv_mul(c5, q6), iv_pt(7.0));

    iv hu = iv_add(iv_pt(1.0), iv_hull(iv_pt(0.0), uv));
    iv m6 = iv_sub(iv_pt(6.0), q0);
    iv m7 = iv_sub(iv_pt(7.0), q0);
    iv rem0 = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(hu, iv_lo(m6), iv_hi(m6)));
    iv rem2 = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(hu, iv_lo(m7), iv_hi(m7)));

    iv u2 = iv_sqr(uv);
    iv u3 = iv_mul(u2, uv);
    iv u4 = iv_sqr(u2);
    iv u5 = iv_mul(u4, uv);

    iv fv = iv_add(c0, iv_add(iv_mul(c1, uv), iv_add(iv_mul(c2, u2),
            iv_add(iv_mul(c3, u3), iv_add(iv_mul(c4, u4), iv_mul(iv_mul(c5, rem0), u5))))));

    iv f1 = iv_add(c1, iv_add(iv_mul(iv_mul(iv_pt(2.0), c2), uv),
            iv_add(iv_mul(iv_mul(iv_pt(3.0), c3), u2),
            iv_add(iv_mul(iv_mul(iv_pt(4.0), c4), u3),
                   iv_mul(iv_mul(iv_pt(5.0), c5), iv_mul(rem0, u4))))));

    iv f2 = iv_add(iv_mul(iv_pt(2.0), c2),
            iv_add(iv_mul(iv_mul(iv_pt(6.0), c3), uv),
            iv_add(iv_mul(iv_mul(iv_pt(12.0), c4), u2),
            iv_add(iv_mul(iv_mul(iv_pt(20.0), c5), u3),
                   iv_mul(iv_mul(iv_pt(30.0), c6), iv_mul(rem2, u4))))));

    return ad2_compose(u, fv, f1, f2);
}

/* Exact ad2 for psi_{p0}(z) = ((1 + z)^{p0} - 1 - p0*z) / z^2 via Taylor series
 * with rigorous integral Lagrange remainder on 1 + [0,1]*z > 0. */
static inline ad2 ad2_psi_p0(ad2 z) {
    iv zv = z.v;
    if ((iv_lo(zv) > 0.20 || iv_hi(zv) < -0.20) && iv_lo(zv) > -0.99) {
        ad2 c1 = ad2_const(z.n, iv_pt(1.0));
        ad2 cp0 = ad2_const(z.n, iv_make(P0_LO, P0_HI));
        ad2 z2 = ad2_mul(z, z);
        return ad2_div_pos(ad2_sub(ad2_sub(ad2_abspow_p0(ad2_add(c1, z)), c1), ad2_mul(cp0, z)), z2);
    }
    iv q0 = iv_make(P0_LO, P0_HI);
    iv q1 = iv_make(P0M1_LO, P0M1_HI);
    iv q2 = iv_make(P0M2_LO, P0M2_HI);
    iv q3 = iv_sub(q2, iv_pt(1.0));
    iv q4 = iv_sub(q3, iv_pt(1.0));
    iv q5 = iv_sub(q4, iv_pt(1.0));
    iv q6 = iv_sub(q5, iv_pt(1.0));
    iv q7 = iv_sub(q6, iv_pt(1.0));

    iv d0 = iv_div_pos_den(iv_mul(q0, q1), iv_pt(2.0));
    iv d1 = iv_div_pos_den(iv_mul(d0, q2), iv_pt(3.0));
    iv d2 = iv_div_pos_den(iv_mul(d1, q3), iv_pt(4.0));
    iv d3 = iv_div_pos_den(iv_mul(d2, q4), iv_pt(5.0));
    iv d4 = iv_div_pos_den(iv_mul(d3, q5), iv_pt(6.0));
    iv d5 = iv_div_pos_den(iv_mul(d4, q6), iv_pt(7.0));
    iv d6 = iv_div_pos_den(iv_mul(d5, q7), iv_pt(8.0));

    iv hz = iv_add(iv_pt(1.0), iv_hull(iv_pt(0.0), zv));
    iv m7 = iv_sub(iv_pt(7.0), q0);
    iv m8 = iv_sub(iv_pt(8.0), q0);
    iv rem0 = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(hz, iv_lo(m7), iv_hi(m7)));
    iv rem2 = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(hz, iv_lo(m8), iv_hi(m8)));

    iv z2 = iv_sqr(zv);
    iv z3 = iv_mul(z2, zv);
    iv z4 = iv_sqr(z2);
    iv z5 = iv_mul(z4, zv);

    iv fv = iv_add(d0, iv_add(iv_mul(d1, zv), iv_add(iv_mul(d2, z2),
            iv_add(iv_mul(d3, z3), iv_add(iv_mul(d4, z4), iv_mul(iv_mul(d5, rem0), z5))))));

    iv f1 = iv_add(d1, iv_add(iv_mul(iv_mul(iv_pt(2.0), d2), zv),
            iv_add(iv_mul(iv_mul(iv_pt(3.0), d3), z2),
            iv_add(iv_mul(iv_mul(iv_pt(4.0), d4), z3),
                   iv_mul(iv_mul(iv_pt(5.0), d5), iv_mul(rem0, z4))))));

    iv f2 = iv_add(iv_mul(iv_pt(2.0), d2),
            iv_add(iv_mul(iv_mul(iv_pt(6.0), d3), zv),
            iv_add(iv_mul(iv_mul(iv_pt(12.0), d4), z2),
            iv_add(iv_mul(iv_mul(iv_pt(20.0), d5), z3),
                   iv_mul(iv_mul(iv_pt(30.0), d6), iv_mul(rem2, z4))))));

    return ad2_compose(z, fv, f1, f2);
}

/* Exact zero-cancellation 4-term representation of Psi = Phi / t1 in Stratum B
 * diagonalized coordinates (v1, v2, del), valid for ALL t1 in (0, 1], t2 in (0, 1]:
 *   Psi = T1 + T2 + T3 + T4,
 * where every O(1), O(t2), and O(t2^2) cancellation vanishes algebraically. */
static ad2 eval_Psi_stratumB_diag_b(iv t1_iv, iv t2_iv, iv del_iv, iv v1_iv, iv v2_iv, iv c0_iv, double beta) {
    /* Exact (t1, t2)-parametric orthogonalized coordinates (v1, v2, w) with
     * w = c0(t1, t2)*v2 - 4*del, where c0(t1, t2) = (1+t1)*t2 / (1 + (1+t1)*t2).
     * For every fixed (t1, t2), c0 is constant wrt (v1, v2, del), so
     * del = (c0/4)*v2 - (1/4)*w is exact affine and dy/dv2 = 0 identically at del = 0! */
    ad2 v1  = ad2_var(3, v1_iv, 0);
    ad2 v2  = ad2_var(3, v2_iv, 1);
    iv w_iv = iv_sub(iv_mul(c0_iv, v2_iv), iv_mul(iv_pt(4.0), del_iv));
    ad2 w   = ad2_var(3, w_iv, 2);
    w.g[1]   = iv_pt(beta);
    ad2 del = ad2_const(3, del_iv);
    del.g[1] = iv_mul(iv_pt(0.25), iv_sub(c0_iv, iv_pt(beta)));
    del.g[2] = iv_pt(-0.25);

    ad2 t1  = ad2_const(3, t1_iv);
    ad2 t2  = ad2_const(3, t2_iv);
    ad2 c1  = ad2_const(3, iv_pt(1.0));
    ad2 c2  = ad2_const(3, iv_pt(2.0));
    ad2 cp0 = ad2_const(3, iv_make(P0_LO, P0_HI));

    ad2 opt1 = ad2_add(c1, t1);
    ad2 D3   = ad2_add(c1, ad2_mul(opt1, t2));
    ad2 a4   = ad2_add(ad2_const(3, iv_pt(0.5)), del);
    ad2 t3   = ad2_div_pos(ad2_sub(ad2_const(3, iv_pt(0.5)), del), ad2_mul(a4, D3));
    ad2 Z    = ad2_inv_pos(a4);
    ad2 t1pt3   = ad2_add(t1, t3);
    ad2 opt1t3  = ad2_add(c1, ad2_mul(t1, t3));
    ad2 P       = ad2_mul(t1pt3, opt1t3);
    ad2 opt3    = ad2_add(c1, t3);
    ad2 opt1t2t3 = ad2_mul(ad2_mul(opt1, t2), t3);

    ad2 B_tilde = ad2_mul(ad2_mul(c2, Z), ad2_add(ad2_sub(c1, t3), opt1t2t3));
    ad2 q1223   = ad2_add(c1, ad2_mul(ad2_mul(t1, ad2_mul(t2, t2)), t3));
    ad2 M_tilde = ad2_div_pos(ad2_mul(t2, B_tilde), ad2_mul(ad2_mul(Z, opt1), q1223));
    ad2 g_tilde = ad2_div_pos(ad2_mul(opt3, B_tilde), ad2_mul(Z, P));

    ad2 t1del = ad2_mul(t1, del);
    ad2 dM    = ad2_mul(t1del, M_tilde);
    ad2 gam   = ad2_mul(t1del, g_tilde);
    ad2 M     = ad2_add(c1, dM);
    ad2 Mr    = ad2_pospow_pm1(M);

    ad2 s     = ad2_add(c1, v2);
    /* Exact identity: y = -2*del/a4 + t3*(1+t1)*t2*v2 = w + (2*del/a4)*(2*del - c0*v2) */
    ad2 c0_ad = ad2_const(3, c0_iv);
    ad2 y     = ad2_add(w, ad2_mul(ad2_mul(ad2_mul(c2, del), Z),
                                   ad2_sub(ad2_mul(c2, del), ad2_mul(c0_ad, v2))));

    /* T1 = t2 * s^{p0} * u1^2 * (psi(u1) + t1 * psi(-t1*u1)),  u1 = v1 / ((1+t1)*s) */
    ad2 u1  = ad2_div_pos(v1, ad2_mul(opt1, s));
    ad2 T1  = ad2_mul(ad2_mul(t2, ad2_abspow_p0(s)),
                      ad2_mul(ad2_mul(u1, u1),
                              ad2_add(ad2_psi_p0(u1),
                                      ad2_mul(t1, ad2_psi_p0(ad2_neg3(ad2_mul(t1, u1)))))));

    /* T2: Jensen gap of Q34^{(0)} */
    ad2 mu1   = ad2_inv_pos(opt1t3);
    ad2 ommu1 = ad2_div_pos(ad2_mul(t1, t3), opt1t3);
    ad2 mu2   = ad2_div_pos(t1, t1pt3);
    ad2 ommu2 = ad2_div_pos(t3, t1pt3);

    ad2 m1 = ad2_add(c1, ad2_mul(mu1, y));
    ad2 m2 = ad2_add(c1, ad2_mul(mu2, y));
    ad2 m1_pm2 = ad2_pospow_pm2(m1);
    ad2 m2_pm2 = ad2_pospow_pm2(m2);

    ad2 j1 = ad2_add(ad2_mul(mu1,   ad2_psi_p0(ad2_neg3(ad2_div_pos(ad2_mul(mu1, y), m1)))),
                     ad2_mul(ommu1, ad2_psi_p0(ad2_div_pos(ad2_mul(ommu1, y), m1))));
    ad2 j2 = ad2_add(ad2_mul(mu2,   ad2_psi_p0(ad2_neg3(ad2_div_pos(ad2_mul(mu2, y), m2)))),
                     ad2_mul(ommu2, ad2_psi_p0(ad2_div_pos(ad2_mul(ommu2, y), m2))));

    ad2 T2 = ad2_mul(ad2_mul(Mr, ad2_mul(y, y)),
                     ad2_add(ad2_div_pos(ad2_mul(m1_pm2, j1), ad2_mul(opt1, opt1t3)),
                             ad2_div_pos(ad2_mul(m2_pm2, j2), ad2_mul(opt1, t1pt3))));

    /* T3: Exact Delta-variation delta Q34 / t1 */
    ad2 dm    = ad2_div_pos(ad2_mul(ad2_mul(t3, ad2_sub(c1, ad2_mul(t1, t1))), y), P);
    ad2 t1t2v1 = ad2_mul(ad2_mul(t1, t2), v1);
    ad2 D1t   = ad2_div_pos(ad2_mul(t3, t1t2v1), opt1t3);
    ad2 D2t   = ad2_div_pos(ad2_mul(t3, t1t2v1), t1pt3);

    ad2 t3_lin = ad2_mul(ad2_mul(cp0, ad2_div_pos(ad2_mul(t2, v1), opt1)),
                         ad2_mul(ad2_mul(dm, m2_pm2), ad2_gr(ad2_div_pos(dm, m2))));
    ad2 t3_q   = ad2_mul(ad2_div_pos(ad2_mul(ad2_mul(ad2_mul(t1, ad2_mul(t2, t2)), t3), ad2_mul(v1, v1)), opt1),
                         ad2_add(ad2_div_pos(ad2_mul(m1_pm2, ad2_psi_p0(ad2_neg3(ad2_div_pos(D1t, m1)))), opt1t3),
                                 ad2_div_pos(ad2_mul(m2_pm2, ad2_psi_p0(ad2_div_pos(D2t, m2))), t1pt3)));
    ad2 T3 = ad2_mul(Mr, ad2_sub(t3_lin, t3_q));

    /* T4: Exact diagonal remainder with O(del) cancellation factored out */
    ad2 gr_ngam = ad2_gr(ad2_neg3(gam));
    ad2 gr_dM   = ad2_gr(dM);
    ad2 diff_coef = ad2_neg3(ad2_div_pos(
        ad2_mul(ad2_mul(ad2_mul(t1, t2), ad2_mul(opt3, ad2_mul(B_tilde, B_tilde))), del),
        ad2_mul(ad2_mul(Z, P), ad2_mul(ad2_mul(opt1, t3), q1223))));
    ad2 inv_t3 = ad2_inv_pos(t3);
    ad2 t4_a = ad2_mul(diff_coef, gr_ngam);
    ad2 t4_b = ad2_mul(ad2_mul(M_tilde, ad2_add(c1, inv_t3)), ad2_sub(gr_ngam, gr_dM));
    ad2 t4_c = ad2_mul(ad2_mul(ad2_mul(ad2_mul(t2, opt1), g_tilde), gr_ngam),
                       ad2_mul(v2, ad2_gp0(v2)));
    ad2 t4_d = ad2_mul(ad2_mul(ad2_mul(M_tilde, gr_dM), inv_t3),
                       ad2_mul(y, ad2_gp0(y)));
    ad2 T4 = ad2_mul(del, ad2_sub(ad2_add(ad2_add(t4_a, t4_b), t4_c), t4_d));

    return ad2_add(ad2_add(T1, T2), ad2_add(T3, T4));
}


/* ============================================================================
 * Fast value-only (iv) and 1st-order (ad3) evaluators for Stratum B diag_b
 * (identical algebra to eval_Psi_stratumB_diag_b, skipping unused Hessian ops)
 * ============================================================================ */

static inline iv iv_gp0(iv uv) {
    if (iv_lo(uv) > 0.20) {
        return iv_div_pos_den(iv_sub(iv_abspow_p0(iv_add(iv_pt(1.0), uv)), iv_pt(1.0)), uv);
    }
    if (iv_hi(uv) < -0.20 && iv_lo(uv) > -0.99) {
        return iv_div_pos_den(iv_sub(iv_pt(1.0), iv_abspow_p0(iv_add(iv_pt(1.0), uv))), iv_neg(uv));
    }
    iv q0 = iv_make(P0_LO, P0_HI), q1 = iv_make(P0M1_LO, P0M1_HI), q2 = iv_make(P0M2_LO, P0M2_HI);
    iv q3 = iv_sub(q2, iv_pt(1.0)), q4 = iv_sub(q3, iv_pt(1.0)), q5 = iv_sub(q4, iv_pt(1.0));
    iv c0 = q0;
    iv c1 = iv_div_pos_den(iv_mul(c0, q1), iv_pt(2.0));
    iv c2 = iv_div_pos_den(iv_mul(c1, q2), iv_pt(3.0));
    iv c3 = iv_div_pos_den(iv_mul(c2, q3), iv_pt(4.0));
    iv c4 = iv_div_pos_den(iv_mul(c3, q4), iv_pt(5.0));
    iv c5 = iv_div_pos_den(iv_mul(c4, q5), iv_pt(6.0));
    iv hu = iv_add(iv_pt(1.0), iv_hull(iv_pt(0.0), uv));
    iv m6 = iv_sub(iv_pt(6.0), q0);
    iv rem0 = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(hu, iv_lo(m6), iv_hi(m6)));
    iv u2 = iv_sqr(uv), u3 = iv_mul(u2, uv), u4 = iv_sqr(u2), u5 = iv_mul(u4, uv);
    return iv_add(c0, iv_add(iv_mul(c1, uv), iv_add(iv_mul(c2, u2),
           iv_add(iv_mul(c3, u3), iv_add(iv_mul(c4, u4), iv_mul(iv_mul(c5, rem0), u5))))));
}

static inline iv iv_psi_p0(iv zv) {
    if ((iv_lo(zv) > 0.20 || iv_hi(zv) < -0.20) && iv_lo(zv) > -0.99) {
        iv c1 = iv_pt(1.0), cp0 = iv_make(P0_LO, P0_HI);
        return iv_div_pos_den(iv_sub(iv_sub(iv_abspow_p0(iv_add(c1, zv)), c1), iv_mul(cp0, zv)), iv_sqr(zv));
    }
    iv q0 = iv_make(P0_LO, P0_HI), q1 = iv_make(P0M1_LO, P0M1_HI), q2 = iv_make(P0M2_LO, P0M2_HI);
    iv q3 = iv_sub(q2, iv_pt(1.0)), q4 = iv_sub(q3, iv_pt(1.0)), q5 = iv_sub(q4, iv_pt(1.0)), q6 = iv_sub(q5, iv_pt(1.0));
    iv d0 = iv_div_pos_den(iv_mul(q0, q1), iv_pt(2.0));
    iv d1 = iv_div_pos_den(iv_mul(d0, q2), iv_pt(3.0));
    iv d2 = iv_div_pos_den(iv_mul(d1, q3), iv_pt(4.0));
    iv d3 = iv_div_pos_den(iv_mul(d2, q4), iv_pt(5.0));
    iv d4 = iv_div_pos_den(iv_mul(d3, q5), iv_pt(6.0));
    iv d5 = iv_div_pos_den(iv_mul(d4, q6), iv_pt(7.0));
    iv hz = iv_add(iv_pt(1.0), iv_hull(iv_pt(0.0), zv));
    iv m7 = iv_sub(iv_pt(7.0), q0);
    iv rem0 = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(hz, iv_lo(m7), iv_hi(m7)));
    iv z2 = iv_sqr(zv), z3 = iv_mul(z2, zv), z4 = iv_sqr(z2), z5 = iv_mul(z4, zv);
    return iv_add(d0, iv_add(iv_mul(d1, zv), iv_add(iv_mul(d2, z2),
           iv_add(iv_mul(d3, z3), iv_add(iv_mul(d4, z4), iv_mul(iv_mul(d5, rem0), z5))))));
}

static iv eval_Psi_stratumB_diag_val(iv t1, iv t2, iv del, iv v1, iv v2, iv c0_iv) {
    iv w = iv_sub(iv_mul(c0_iv, v2), iv_mul(iv_pt(4.0), del));
    iv c1 = iv_pt(1.0), c2 = iv_pt(2.0), cp0 = iv_make(P0_LO, P0_HI);
    iv opt1 = iv_add(c1, t1);
    iv D3   = iv_add(c1, iv_mul(opt1, t2));
    iv a4   = iv_add(iv_pt(0.5), del);
    iv t3   = iv_div_pos_den(iv_sub(iv_pt(0.5), del), iv_mul(a4, D3));
    iv Z    = iv_div_pos_den(c1, a4);
    iv t1pt3 = iv_add(t1, t3);
    iv opt1t3 = iv_add(c1, iv_mul(t1, t3));
    iv P    = iv_mul(t1pt3, opt1t3);
    iv opt3 = iv_add(c1, t3);
    iv opt1t2t3 = iv_mul(iv_mul(opt1, t2), t3);

    iv B_tilde = iv_mul(iv_mul(c2, Z), iv_add(iv_sub(c1, t3), opt1t2t3));
    iv q1223   = iv_add(c1, iv_mul(iv_mul(t1, iv_sqr(t2)), t3));
    iv M_tilde = iv_div_pos_den(iv_mul(t2, B_tilde), iv_mul(iv_mul(Z, opt1), q1223));
    iv g_tilde = iv_div_pos_den(iv_mul(opt3, B_tilde), iv_mul(Z, P));

    iv t1del = iv_mul(t1, del);
    iv dM    = iv_mul(t1del, M_tilde);
    iv gam   = iv_mul(t1del, g_tilde);
    iv M     = iv_add(c1, dM);
    iv Mr    = iv_pow_pos(M, P0M1_LO, P0M1_HI);

    iv s = iv_add(c1, v2);
    iv y = iv_add(w, iv_mul(iv_mul(iv_mul(c2, del), Z), iv_sub(iv_mul(c2, del), iv_mul(c0_iv, v2))));

    iv u1 = iv_div_pos_den(v1, iv_mul(opt1, s));
    iv T1 = iv_mul(iv_mul(t2, iv_abspow_p0(s)),
                   iv_mul(iv_sqr(u1), iv_add(iv_psi_p0(u1), iv_mul(t1, iv_psi_p0(iv_neg(iv_mul(t1, u1)))))));

    iv mu1 = iv_div_pos_den(c1, opt1t3), ommu1 = iv_div_pos_den(iv_mul(t1, t3), opt1t3);
    iv mu2 = iv_div_pos_den(t1, t1pt3),  ommu2 = iv_div_pos_den(t3, t1pt3);
    iv m1 = iv_add(c1, iv_mul(mu1, y)), m2 = iv_add(c1, iv_mul(mu2, y));
    iv m1_pm2 = iv_pow_pos(m1, P0M2_LO, P0M2_HI);
    iv m2_pm2 = iv_pow_pos(m2, P0M2_LO, P0M2_HI);
    iv j1 = iv_add(iv_mul(mu1, iv_psi_p0(iv_neg(iv_div_pos_den(iv_mul(mu1, y), m1)))),
                   iv_mul(ommu1, iv_psi_p0(iv_div_pos_den(iv_mul(ommu1, y), m1))));
    iv j2 = iv_add(iv_mul(mu2, iv_psi_p0(iv_neg(iv_div_pos_den(iv_mul(mu2, y), m2)))),
                   iv_mul(ommu2, iv_psi_p0(iv_div_pos_den(iv_mul(ommu2, y), m2))));
    iv T2 = iv_mul(iv_mul(Mr, iv_sqr(y)),
                   iv_add(iv_div_pos_den(iv_mul(m1_pm2, j1), iv_mul(opt1, opt1t3)),
                          iv_div_pos_den(iv_mul(m2_pm2, j2), iv_mul(opt1, t1pt3))));

    iv dm = iv_div_pos_den(iv_mul(iv_mul(t3, iv_sub(c1, iv_sqr(t1))), y), P);
    iv t1t2v1 = iv_mul(iv_mul(t1, t2), v1);
    iv D1t = iv_div_pos_den(iv_mul(t3, t1t2v1), opt1t3);
    iv D2t = iv_div_pos_den(iv_mul(t3, t1t2v1), t1pt3);
    iv t3_lin = iv_mul(iv_mul(cp0, iv_div_pos_den(iv_mul(t2, v1), opt1)),
                       iv_mul(iv_mul(dm, m2_pm2), iv_gr(iv_div_pos_den(dm, m2))));
    iv t3_q   = iv_mul(iv_div_pos_den(iv_mul(iv_mul(iv_mul(t1, iv_sqr(t2)), t3), iv_sqr(v1)), opt1),
                       iv_add(iv_div_pos_den(iv_mul(m1_pm2, iv_psi_p0(iv_neg(iv_div_pos_den(D1t, m1)))), opt1t3),
                              iv_div_pos_den(iv_mul(m2_pm2, iv_psi_p0(iv_div_pos_den(D2t, m2))), t1pt3)));
    iv T3 = iv_mul(Mr, iv_sub(t3_lin, t3_q));

    iv gr_ngam = iv_gr(iv_neg(gam));
    iv gr_dM   = iv_gr(dM);
    iv diff_coef = iv_neg(iv_div_pos_den(
        iv_mul(iv_mul(iv_mul(t1, t2), iv_mul(opt3, iv_sqr(B_tilde))), del),
        iv_mul(iv_mul(Z, P), iv_mul(iv_mul(opt1, t3), q1223))));
    iv inv_t3 = iv_div_pos_den(c1, t3);
    iv t4_a = iv_mul(diff_coef, gr_ngam);
    iv t4_b = iv_mul(iv_mul(M_tilde, iv_add(c1, inv_t3)), iv_sub(gr_ngam, gr_dM));
    iv t4_c = iv_mul(iv_mul(iv_mul(iv_mul(t2, opt1), g_tilde), gr_ngam), iv_mul(v2, iv_gp0(v2)));
    iv t4_d = iv_mul(iv_mul(iv_mul(M_tilde, gr_dM), inv_t3), iv_mul(y, iv_gp0(y)));
    iv T4 = iv_mul(del, iv_sub(iv_add(iv_add(t4_a, t4_b), t4_c), t4_d));

    return iv_add(iv_add(T1, T2), iv_add(T3, T4));
}

typedef struct { iv v; iv g[3]; } ad3;

static inline ad3 ad3_const(iv c) {
    ad3 r; r.v = c; r.g[0] = r.g[1] = r.g[2] = iv_pt(0.0); return r;
}
static inline ad3 ad3_var(iv c, int idx) {
    ad3 r = ad3_const(c); r.g[idx] = iv_pt(1.0); return r;
}
static inline ad3 ad3_add(ad3 a, ad3 b) {
    ad3 r; r.v = iv_add(a.v, b.v);
    for (int i = 0; i < 3; ++i) r.g[i] = iv_add(a.g[i], b.g[i]);
    return r;
}
static inline ad3 ad3_sub(ad3 a, ad3 b) {
    ad3 r; r.v = iv_sub(a.v, b.v);
    for (int i = 0; i < 3; ++i) r.g[i] = iv_sub(a.g[i], b.g[i]);
    return r;
}
static inline ad3 ad3_neg(ad3 a) {
    ad3 r; r.v = iv_neg(a.v);
    for (int i = 0; i < 3; ++i) r.g[i] = iv_neg(a.g[i]);
    return r;
}
static inline ad3 ad3_mul(ad3 a, ad3 b) {
    ad3 r; r.v = iv_mul(a.v, b.v);
    for (int i = 0; i < 3; ++i) {
        int za = iv_is_zero(a.g[i]), zb = iv_is_zero(b.g[i]);
        if (za && zb) r.g[i] = iv_pt(0.0);
        else if (za)  r.g[i] = iv_mul(a.v, b.g[i]);
        else if (zb)  r.g[i] = iv_mul(a.g[i], b.v);
        else          r.g[i] = iv_add(iv_mul(a.g[i], b.v), iv_mul(a.v, b.g[i]));
    }
    return r;
}
static inline ad3 ad3_div_pos(ad3 a, ad3 b) {
    ad3 r; r.v = iv_div_pos_den(a.v, b.v);
    iv inv_b = iv_div_pos_den(iv_pt(1.0), b.v);
    for (int i = 0; i < 3; ++i) {
        int za = iv_is_zero(a.g[i]), zb = iv_is_zero(b.g[i]);
        if (za && zb) r.g[i] = iv_pt(0.0);
        else if (zb)  r.g[i] = iv_mul(a.g[i], inv_b);
        else if (za)  r.g[i] = iv_neg(iv_mul(iv_mul(r.v, b.g[i]), inv_b));
        else          r.g[i] = iv_mul(iv_sub(a.g[i], iv_mul(r.v, b.g[i])), inv_b);
    }
    return r;
}
static inline ad3 ad3_inv_pos(ad3 b) {
    ad3 r; r.v = iv_div_pos_den(iv_pt(1.0), b.v);
    iv nm = iv_neg(iv_sqr(r.v));
    for (int i = 0; i < 3; ++i)
        r.g[i] = iv_is_zero(b.g[i]) ? iv_pt(0.0) : iv_mul(nm, b.g[i]);
    return r;
}
static inline ad3 ad3_compose(ad3 x, iv fv, iv f1) {
    ad3 r; r.v = fv;
    for (int i = 0; i < 3; ++i)
        r.g[i] = iv_is_zero(x.g[i]) ? iv_pt(0.0) : iv_mul(f1, x.g[i]);
    return r;
}
static inline ad3 ad3_abspow_p0(ad3 x) {
    iv v = iv_abspow_p0(x.v);
    iv d1 = iv_d_abspow_p0(x.v);
    return ad3_compose(x, v, d1);
}
static inline ad3 ad3_pospow_pm1(ad3 x) {
    iv a0 = iv_make(P0M1_LO, P0M1_HI);
    iv v0 = iv_pow_pos(x.v, P0M1_LO, P0M1_HI);
    iv vm1 = iv_div_pos_den(v0, x.v);
    return ad3_compose(x, v0, iv_mul(a0, vm1));
}
static inline ad3 ad3_pospow_pm2(ad3 x) {
    iv a0 = iv_make(P0M2_LO, P0M2_HI);
    iv v0 = iv_pow_pos(x.v, P0M2_LO, P0M2_HI);
    iv vm1 = iv_div_pos_den(v0, x.v);
    return ad3_compose(x, v0, iv_mul(a0, vm1));
}
static inline ad3 ad3_gr(ad3 u) {
    iv uv = u.v;
    if (iv_lo(uv) > 0.20) {
        ad3 c1 = ad3_const(iv_pt(1.0));
        return ad3_div_pos(ad3_sub(ad3_pospow_pm1(ad3_add(c1, u)), c1), u);
    }
    if (iv_hi(uv) < -0.20 && iv_lo(uv) > -0.99) {
        ad3 c1 = ad3_const(iv_pt(1.0));
        return ad3_div_pos(ad3_sub(c1, ad3_pospow_pm1(ad3_add(c1, u))), ad3_neg(u));
    }
    iv r0 = iv_make(P0M1_LO, P0M1_HI), r1 = iv_make(P0M2_LO, P0M2_HI);
    iv r2 = iv_sub(r1, iv_pt(1.0)), r3 = iv_sub(r2, iv_pt(1.0)), r4 = iv_sub(r3, iv_pt(1.0)), r5 = iv_sub(r4, iv_pt(1.0));
    iv c0 = r0;
    iv c1 = iv_div_pos_den(iv_mul(c0, r1), iv_pt(2.0));
    iv c2 = iv_div_pos_den(iv_mul(c1, r2), iv_pt(3.0));
    iv c3 = iv_div_pos_den(iv_mul(c2, r3), iv_pt(4.0));
    iv c4 = iv_div_pos_den(iv_mul(c3, r4), iv_pt(5.0));
    iv c5 = iv_div_pos_den(iv_mul(c4, r5), iv_pt(6.0));
    iv hu = iv_add(iv_pt(1.0), iv_hull(iv_pt(0.0), uv));
    iv m6 = iv_sub(iv_pt(6.0), r0);
    iv rem0 = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(hu, iv_lo(m6), iv_hi(m6)));
    iv u2 = iv_sqr(uv), u3 = iv_mul(u2, uv), u4 = iv_sqr(u2), u5 = iv_mul(u4, uv);
    iv fv = iv_add(c0, iv_add(iv_mul(c1, uv), iv_add(iv_mul(c2, u2),
            iv_add(iv_mul(c3, u3), iv_add(iv_mul(c4, u4), iv_mul(iv_mul(c5, rem0), u5))))));
    iv f1 = iv_add(c1, iv_add(iv_mul(iv_mul(iv_pt(2.0), c2), uv),
            iv_add(iv_mul(iv_mul(iv_pt(3.0), c3), u2),
            iv_add(iv_mul(iv_mul(iv_pt(4.0), c4), u3),
                   iv_mul(iv_mul(iv_pt(5.0), c5), iv_mul(rem0, u4))))));
    return ad3_compose(u, fv, f1);
}
static inline ad3 ad3_gp0(ad3 u) {
    iv uv = u.v;
    if (iv_lo(uv) > 0.20) {
        ad3 c1 = ad3_const(iv_pt(1.0));
        return ad3_div_pos(ad3_sub(ad3_abspow_p0(ad3_add(c1, u)), c1), u);
    }
    if (iv_hi(uv) < -0.20 && iv_lo(uv) > -0.99) {
        ad3 c1 = ad3_const(iv_pt(1.0));
        return ad3_div_pos(ad3_sub(c1, ad3_abspow_p0(ad3_add(c1, u))), ad3_neg(u));
    }
    iv q0 = iv_make(P0_LO, P0_HI), q1 = iv_make(P0M1_LO, P0M1_HI), q2 = iv_make(P0M2_LO, P0M2_HI);
    iv q3 = iv_sub(q2, iv_pt(1.0)), q4 = iv_sub(q3, iv_pt(1.0)), q5 = iv_sub(q4, iv_pt(1.0));
    iv c0 = q0;
    iv c1 = iv_div_pos_den(iv_mul(c0, q1), iv_pt(2.0));
    iv c2 = iv_div_pos_den(iv_mul(c1, q2), iv_pt(3.0));
    iv c3 = iv_div_pos_den(iv_mul(c2, q3), iv_pt(4.0));
    iv c4 = iv_div_pos_den(iv_mul(c3, q4), iv_pt(5.0));
    iv c5 = iv_div_pos_den(iv_mul(c4, q5), iv_pt(6.0));
    iv hu = iv_add(iv_pt(1.0), iv_hull(iv_pt(0.0), uv));
    iv m6 = iv_sub(iv_pt(6.0), q0);
    iv rem0 = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(hu, iv_lo(m6), iv_hi(m6)));
    iv u2 = iv_sqr(uv), u3 = iv_mul(u2, uv), u4 = iv_sqr(u2), u5 = iv_mul(u4, uv);
    iv fv = iv_add(c0, iv_add(iv_mul(c1, uv), iv_add(iv_mul(c2, u2),
            iv_add(iv_mul(c3, u3), iv_add(iv_mul(c4, u4), iv_mul(iv_mul(c5, rem0), u5))))));
    iv f1 = iv_add(c1, iv_add(iv_mul(iv_mul(iv_pt(2.0), c2), uv),
            iv_add(iv_mul(iv_mul(iv_pt(3.0), c3), u2),
            iv_add(iv_mul(iv_mul(iv_pt(4.0), c4), u3),
                   iv_mul(iv_mul(iv_pt(5.0), c5), iv_mul(rem0, u4))))));
    return ad3_compose(u, fv, f1);
}
static inline ad3 ad3_psi_p0(ad3 z) {
    iv zv = z.v;
    if ((iv_lo(zv) > 0.20 || iv_hi(zv) < -0.20) && iv_lo(zv) > -0.99) {
        ad3 c1 = ad3_const(iv_pt(1.0)), cp0 = ad3_const(iv_make(P0_LO, P0_HI));
        return ad3_div_pos(ad3_sub(ad3_sub(ad3_abspow_p0(ad3_add(c1, z)), c1), ad3_mul(cp0, z)), ad3_mul(z, z));
    }
    iv q0 = iv_make(P0_LO, P0_HI), q1 = iv_make(P0M1_LO, P0M1_HI), q2 = iv_make(P0M2_LO, P0M2_HI);
    iv q3 = iv_sub(q2, iv_pt(1.0)), q4 = iv_sub(q3, iv_pt(1.0)), q5 = iv_sub(q4, iv_pt(1.0)), q6 = iv_sub(q5, iv_pt(1.0));
    iv d0 = iv_div_pos_den(iv_mul(q0, q1), iv_pt(2.0));
    iv d1 = iv_div_pos_den(iv_mul(d0, q2), iv_pt(3.0));
    iv d2 = iv_div_pos_den(iv_mul(d1, q3), iv_pt(4.0));
    iv d3 = iv_div_pos_den(iv_mul(d2, q4), iv_pt(5.0));
    iv d4 = iv_div_pos_den(iv_mul(d3, q5), iv_pt(6.0));
    iv d5 = iv_div_pos_den(iv_mul(d4, q6), iv_pt(7.0));
    iv hz = iv_add(iv_pt(1.0), iv_hull(iv_pt(0.0), zv));
    iv m7 = iv_sub(iv_pt(7.0), q0);
    iv rem0 = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(hz, iv_lo(m7), iv_hi(m7)));
    iv z2 = iv_sqr(zv), z3 = iv_mul(z2, zv), z4 = iv_sqr(z2), z5 = iv_mul(z4, zv);
    iv fv = iv_add(d0, iv_add(iv_mul(d1, zv), iv_add(iv_mul(d2, z2),
            iv_add(iv_mul(d3, z3), iv_add(iv_mul(d4, z4), iv_mul(iv_mul(d5, rem0), z5))))));
    iv f1 = iv_add(d1, iv_add(iv_mul(iv_mul(iv_pt(2.0), d2), zv),
            iv_add(iv_mul(iv_mul(iv_pt(3.0), d3), z2),
            iv_add(iv_mul(iv_mul(iv_pt(4.0), d4), z3),
                   iv_mul(iv_mul(iv_pt(5.0), d5), iv_mul(rem0, z4))))));
    return ad3_compose(z, fv, f1);
}

static ad3 eval_Psi_stratumB_diag_g(iv t1_iv, iv t2_iv, iv del_iv, iv v1_iv, iv v2_iv, iv c0_iv, double beta) {
    ad3 v1  = ad3_var(v1_iv, 0);
    ad3 v2  = ad3_var(v2_iv, 1);
    iv w_iv = iv_sub(iv_mul(c0_iv, v2_iv), iv_mul(iv_pt(4.0), del_iv));
    ad3 w   = ad3_var(w_iv, 2);
    w.g[1]  = iv_pt(beta);
    ad3 del = ad3_const(del_iv);
    del.g[1] = iv_mul(iv_pt(0.25), iv_sub(c0_iv, iv_pt(beta)));
    del.g[2] = iv_pt(-0.25);

    ad3 t1  = ad3_const(t1_iv), t2 = ad3_const(t2_iv);
    ad3 c1  = ad3_const(iv_pt(1.0)), c2 = ad3_const(iv_pt(2.0)), cp0 = ad3_const(iv_make(P0_LO, P0_HI));
    ad3 opt1 = ad3_add(c1, t1);
    ad3 D3   = ad3_add(c1, ad3_mul(opt1, t2));
    ad3 a4   = ad3_add(ad3_const(iv_pt(0.5)), del);
    ad3 t3   = ad3_div_pos(ad3_sub(ad3_const(iv_pt(0.5)), del), ad3_mul(a4, D3));
    ad3 Z    = ad3_inv_pos(a4);
    ad3 t1pt3 = ad3_add(t1, t3);
    ad3 opt1t3 = ad3_add(c1, ad3_mul(t1, t3));
    ad3 P    = ad3_mul(t1pt3, opt1t3);
    ad3 opt3 = ad3_add(c1, t3);
    ad3 opt1t2t3 = ad3_mul(ad3_mul(opt1, t2), t3);

    ad3 B_tilde = ad3_mul(ad3_mul(c2, Z), ad3_add(ad3_sub(c1, t3), opt1t2t3));
    ad3 q1223   = ad3_add(c1, ad3_mul(ad3_mul(t1, ad3_mul(t2, t2)), t3));
    ad3 M_tilde = ad3_div_pos(ad3_mul(t2, B_tilde), ad3_mul(ad3_mul(Z, opt1), q1223));
    ad3 g_tilde = ad3_div_pos(ad3_mul(opt3, B_tilde), ad3_mul(Z, P));

    ad3 t1del = ad3_mul(t1, del);
    ad3 dM    = ad3_mul(t1del, M_tilde);
    ad3 gam   = ad3_mul(t1del, g_tilde);
    ad3 M     = ad3_add(c1, dM);
    ad3 Mr    = ad3_pospow_pm1(M);

    ad3 s = ad3_add(c1, v2);
    ad3 c0_ad = ad3_const(c0_iv);
    ad3 y = ad3_add(w, ad3_mul(ad3_mul(ad3_mul(c2, del), Z), ad3_sub(ad3_mul(c2, del), ad3_mul(c0_ad, v2))));

    ad3 u1 = ad3_div_pos(v1, ad3_mul(opt1, s));
    ad3 T1 = ad3_mul(ad3_mul(t2, ad3_abspow_p0(s)),
                     ad3_mul(ad3_mul(u1, u1), ad3_add(ad3_psi_p0(u1), ad3_mul(t1, ad3_psi_p0(ad3_neg(ad3_mul(t1, u1)))))));

    ad3 mu1 = ad3_inv_pos(opt1t3), ommu1 = ad3_div_pos(ad3_mul(t1, t3), opt1t3);
    ad3 mu2 = ad3_div_pos(t1, t1pt3), ommu2 = ad3_div_pos(t3, t1pt3);
    ad3 m1 = ad3_add(c1, ad3_mul(mu1, y)), m2 = ad3_add(c1, ad3_mul(mu2, y));
    ad3 m1_pm2 = ad3_pospow_pm2(m1), m2_pm2 = ad3_pospow_pm2(m2);
    ad3 j1 = ad3_add(ad3_mul(mu1, ad3_psi_p0(ad3_neg(ad3_div_pos(ad3_mul(mu1, y), m1)))),
                     ad3_mul(ommu1, ad3_psi_p0(ad3_div_pos(ad3_mul(ommu1, y), m1))));
    ad3 j2 = ad3_add(ad3_mul(mu2, ad3_psi_p0(ad3_neg(ad3_div_pos(ad3_mul(mu2, y), m2)))),
                     ad3_mul(ommu2, ad3_psi_p0(ad3_div_pos(ad3_mul(ommu2, y), m2))));
    ad3 T2 = ad3_mul(ad3_mul(Mr, ad3_mul(y, y)),
                     ad3_add(ad3_div_pos(ad3_mul(m1_pm2, j1), ad3_mul(opt1, opt1t3)),
                             ad3_div_pos(ad3_mul(m2_pm2, j2), ad3_mul(opt1, t1pt3))));

    ad3 dm = ad3_div_pos(ad3_mul(ad3_mul(t3, ad3_sub(c1, ad3_mul(t1, t1))), y), P);
    ad3 t1t2v1 = ad3_mul(ad3_mul(t1, t2), v1);
    ad3 D1t = ad3_div_pos(ad3_mul(t3, t1t2v1), opt1t3);
    ad3 D2t = ad3_div_pos(ad3_mul(t3, t1t2v1), t1pt3);
    ad3 t3_lin = ad3_mul(ad3_mul(cp0, ad3_div_pos(ad3_mul(t2, v1), opt1)),
                         ad3_mul(ad3_mul(dm, m2_pm2), ad3_gr(ad3_div_pos(dm, m2))));
    ad3 t3_q   = ad3_mul(ad3_div_pos(ad3_mul(ad3_mul(ad3_mul(t1, ad3_mul(t2, t2)), t3), ad3_mul(v1, v1)), opt1),
                         ad3_add(ad3_div_pos(ad3_mul(m1_pm2, ad3_psi_p0(ad3_neg(ad3_div_pos(D1t, m1)))), opt1t3),
                                 ad3_div_pos(ad3_mul(m2_pm2, ad3_psi_p0(ad3_div_pos(D2t, m2))), t1pt3)));
    ad3 T3 = ad3_mul(Mr, ad3_sub(t3_lin, t3_q));

    ad3 gr_ngam = ad3_gr(ad3_neg(gam));
    ad3 gr_dM   = ad3_gr(dM);
    ad3 diff_coef = ad3_neg(ad3_div_pos(
        ad3_mul(ad3_mul(ad3_mul(t1, t2), ad3_mul(opt3, ad3_mul(B_tilde, B_tilde))), del),
        ad3_mul(ad3_mul(Z, P), ad3_mul(ad3_mul(opt1, t3), q1223))));
    ad3 inv_t3 = ad3_inv_pos(t3);
    ad3 t4_a = ad3_mul(diff_coef, gr_ngam);
    ad3 t4_b = ad3_mul(ad3_mul(M_tilde, ad3_add(c1, inv_t3)), ad3_sub(gr_ngam, gr_dM));
    ad3 t4_c = ad3_mul(ad3_mul(ad3_mul(ad3_mul(t2, opt1), g_tilde), gr_ngam), ad3_mul(v2, ad3_gp0(v2)));
    ad3 t4_d = ad3_mul(ad3_mul(ad3_mul(M_tilde, gr_dM), inv_t3), ad3_mul(y, ad3_gp0(y)));
    ad3 T4 = ad3_mul(del, ad3_sub(ad3_add(ad3_add(t4_a, t4_b), t4_c), t4_d));

    return ad3_add(ad3_add(T1, T2), ad3_add(T3, T4));
}

static inline ad2 eval_Psi_stratumB_diag(iv t1_iv, iv t2_iv, iv del_iv, iv v1_iv, iv v2_iv, iv c0_iv) {
    return eval_Psi_stratumB_diag_b(t1_iv, t2_iv, del_iv, v1_iv, v2_iv, c0_iv, 0.0);
}

static int check_stratumB_slab_del(iv t1, iv t2, iv del, iv v1, iv v2, int depth, int allow_quad) {
    /* Exact c0(t1, t2) = (1+t1)*t2 / (1 + (1+t1)*t2) = 1 / (1 + 1/((1+t1)*t2)) (monotone!) */
    iv u12   = iv_mul(iv_add(iv_pt(1.0), t1), t2);
    iv c0_iv = iv_div_pos_den(iv_pt(1.0), iv_add(iv_pt(1.0), iv_div_pos_den(iv_pt(1.0), u12)));
    iv w_iv = iv_sub(iv_mul(c0_iv, v2), iv_mul(iv_pt(4.0), del));
    double mdel = iv_mag(del), mv1 = iv_mag(v1), mv2 = iv_mag(v2), mw = iv_mag(w_iv);
    /* Sound linear shear w = wt + beta*v2 (det=1) to zero out H[1][2] for t1 > 0.05 */
    double t1m = 0.5 * (iv_lo(t1) + iv_hi(t1));
    double c0m = 0.5 * (iv_lo(c0_iv) + iv_hi(c0_iv));
    double beta = (iv_hi(t1) > 0.05 && iv_lo(t2) > 0.08) ? (0.85 * c0m * t1m / (0.12 + t1m)) : 0.0;
    iv wt_iv = (beta == 0.0) ? w_iv : iv_sub(w_iv, iv_mul(iv_pt(beta), v2));
    if (mv2 > 0.22) {
        if (!allow_quad || depth < 14 || mw > 0.04 || mv1 > 0.12 || mdel > 0.04) return 0;
    } else {
        iv hv1  = iv_hull(iv_pt(0.0), v1);
        iv hv2  = iv_hull(iv_pt(0.0), v2);
        iv hdel = iv_hull(iv_pt(0.0), del);
        ad2 res = eval_Psi_stratumB_diag_b(t1, t2, hdel, hv1, hv2, c0_iv, beta);
        if (iv_is_posdef(3, res.h) || iv_quad_form_nonneg(res.h, v1, v2, wt_iv)) return 1;
        if (iv_hi(t1) > 0.05 && iv_lo(t2) > 0.08) {
            double h12m = 0.5 * (iv_lo(res.h[1][2]) + iv_hi(res.h[1][2]));
            double h22m = 0.5 * (iv_lo(res.h[2][2]) + iv_hi(res.h[2][2]));
            if (h22m > 0.1 && fabs(h12m) > 0.05 * h22m) {
                double db = -h12m / h22m;
                if (db > -1.5 && db < 1.5) {
                    beta += db;
                    wt_iv = iv_sub(w_iv, iv_mul(iv_pt(beta), v2));
                    res = eval_Psi_stratumB_diag_b(t1, t2, hdel, hv1, hv2, c0_iv, beta);
                    if (iv_is_posdef(3, res.h) || iv_quad_form_nonneg(res.h, v1, v2, wt_iv)) return 1;
                }
            }
        }
    }
    if (!allow_quad) return 0;
    static const int Ks[2] = { 4, 8 };
    for (int ki = 0; ki < 2; ++ki) {
        int K = Ks[ki];
        if (K == 4 && ((depth & 1) != 0 || mdel > 0.06 || mv1 > 0.16 || (mv2 > 0.22 && mw > 0.04))) continue;
        if (K == 8 && ((depth % 3) != 0 || mdel > 0.025 || mv1 > 0.07 || (mv2 > 0.22 && (depth < 18 || mw > 0.03)))) continue;
        double invK = 1.0 / (double)K;
        double inv2K2 = 1.0 / (double)(2 * K * K);
        iv H_avg[5][5];
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                H_avg[i][j] = iv_pt(0.0);
        for (int k = 0; k < K; ++k) {
            iv sk = iv_make(k * invK, (k + 1) * invK);
            iv wk = iv_pt((double)(2 * K - 2 * k - 1) * inv2K2);
            ad2 rk = eval_Psi_stratumB_diag_b(t1, t2, iv_mul(sk, del), iv_mul(sk, v1), iv_mul(sk, v2), c0_iv, beta);
            for (int i = 0; i < 3; ++i)
                for (int j = i; j < 3; ++j) {
                    H_avg[i][j] = iv_add(H_avg[i][j], iv_mul(wk, rk.h[i][j]));
                    H_avg[j][i] = H_avg[i][j];
                }
        }
        if (iv_is_posdef(3, H_avg) || iv_quad_form_nonneg(H_avg, v1, v2, wt_iv)) return 1;
    }
    return 0;
}

static int check_stratumB_slab(iv t1, iv t2, iv t3, iv x1, iv x2, iv x3) {
    int pos = (iv_lo(x1) > 0.5 && iv_lo(x2) > 0.5 && iv_lo(x3) > 0.5);
    int neg = (iv_hi(x1) < -0.5 && iv_hi(x2) < -0.5 && iv_hi(x3) < -0.5);
    if (!pos && !neg) return 0;
    if (neg) { x1 = iv_neg(x1); x2 = iv_neg(x2); x3 = iv_neg(x3); }

    iv one = iv_pt(1.0);
    iv opt1 = iv_add(one, t1);
    iv D3 = iv_add(one, iv_mul(opt1, t2));
    iv a4 = iv_div_pos_den(one, iv_add(one, iv_mul(t3, D3)));
    iv del = iv_sub(a4, iv_pt(0.5));
    if (iv_mag(del) > 0.08) return 0;

    iv v1 = iv_div_pos_den(iv_sub(x1, x2), x3);
    /* Exact dependency-free identity: (x2 + t1*x1)/((1+t1)*x3) - 1 = (x2 - x3)/x3 + (t1/(1+t1))*v1 */
    iv r_t1_lo = iv_div_pos_den(iv_pt(iv_lo(t1)), iv_add(one, iv_pt(iv_lo(t1))));
    iv r_t1_hi = iv_div_pos_den(iv_pt(iv_hi(t1)), iv_add(one, iv_pt(iv_hi(t1))));
    iv r_t1 = iv_make(iv_lo(r_t1_lo), iv_hi(r_t1_hi));
    iv v2 = iv_add(iv_div_pos_den(iv_sub(x2, x3), x3), iv_mul(r_t1, v1));
    if (iv_mag(v1) > 0.22 || iv_mag(v2) > 0.22) return 0;

    if (iv_lo(del) < 0.0 && iv_hi(del) > 0.0) {
        return check_stratumB_slab_del(t1, t2, iv_make(iv_lo(del), 0.0), v1, v2, 0, 1)
            && check_stratumB_slab_del(t1, t2, iv_make(0.0, iv_hi(del)), v1, v2, 0, 1);
    }
    return check_stratumB_slab_del(t1, t2, del, v1, v2, 0, 1);
}

/* Interval evaluation of ((|a + t1*b|^p - |a|^p) / t1) valid down to t1 = 0 */
static inline iv iv_diffabspow_over_t1(iv a, iv b, iv t1) {
    if (iv_lo(t1) >= 1e-3) {
        iv ap = iv_abspow_p0(iv_add(a, iv_mul(t1, b)));
        iv a0 = iv_abspow_p0(a);
        return iv_div_pos_den(iv_sub(ap, a0), t1);
    }
    /* Exact C^2 Taylor: p*b*phi(a) + p(p-1)/2 * t1 * b^2 * |a + [0,t1]*b|^{p-2} */
    iv p0 = iv_make(P0_LO, P0_HI);
    iv r0 = iv_make(P0M1_LO, P0M1_HI);
    iv lin = iv_mul(p0, iv_mul(b, iv_phi(a)));
    iv zt1 = iv_hull(iv_pt(0.0), t1);
    iv mid = iv_add(a, iv_mul(zt1, b));
    iv quad = iv_mul(iv_div_pos_den(iv_mul(p0, r0), iv_pt(2.0)),
                     iv_mul(t1, iv_mul(iv_sqr(b), iv_pow_pos(iv_abs(mid), P0M2_LO, P0M2_HI))));
    return iv_add(lin, quad);
}

static inline iv iv_inter(iv a, iv b) {
    double lo = (iv_lo(a) > iv_lo(b)) ? iv_lo(a) : iv_lo(b);
    double hi = (iv_hi(a) < iv_hi(b)) ? iv_hi(a) : iv_hi(b);
    if (lo > hi) {
        fprintf(stderr, "FATAL: empty interval intersection [%.17g, %.17g] cap [%.17g, %.17g]\n", iv_lo(a), iv_hi(a), iv_lo(b), iv_hi(b));
        exit(2);
    }
    return iv_make(lo, hi);
}

/* Direct interval evaluation of Phi on t1 in [T1_MIN, 1] */
static iv eval_Phi_iv(iv t1, iv t2, iv t3, iv x1, iv x2, iv x3) {
    iv one = iv_pt(1.0);
    iv opt1 = iv_add(one, t1);
    iv opt3 = iv_add(one, t3);
    iv t2t3 = iv_mul(t2, t3);
    iv Z = iv_add(opt3, iv_mul(opt1, t2t3));
    iv P = iv_mul(iv_add(t1, t3), iv_add(one, iv_mul(t1, t3)));
    iv omt3 = iv_sub(one, t3);

    iv B_sub = iv_mul(opt1, t2t3);
    iv B = iv_mul(iv_sub(omt3, B_sub), iv_add(omt3, B_sub));
    iv q1223 = iv_add(one, iv_mul(t1, iv_mul(t2, t2t3)));
    iv M_den = iv_mul(Z, iv_mul(opt1, q1223));
    iv M = iv_add(one, iv_div_pos_den(iv_mul(iv_mul(t1, t2), B), M_den));
    iv M_num = iv_add(iv_mul(opt3, iv_mul(opt1, q1223)),
               iv_add(iv_mul(iv_sqr(opt1), t2t3),
                      iv_mul(iv_mul(t1, t2), iv_sqr(omt3))));
    M = iv_inter(M, iv_div_pos_den(M_num, M_den));

    iv gam = iv_div_pos_den(iv_mul(iv_mul(t1, opt3), B), iv_mul(Z, P));
    iv C3_base = iv_div_pos_den(iv_sub(one, gam), opt1);
    iv C3_num = iv_mul(t3, iv_add(iv_mul(opt3, iv_mul(opt1, q1223)), iv_mul(t2, P)));
    C3_base = iv_inter(C3_base, iv_div_pos_den(C3_num, iv_mul(Z, P)));

    iv C1 = iv_pow_pos(iv_mul(iv_div_pos_den(opt1, iv_add(one, iv_mul(t1, t3))), M), P0M1_LO, P0M1_HI);
    iv C2 = iv_pow_pos(iv_mul(iv_div_pos_den(iv_mul(t3, opt1), iv_add(t1, t3)), M), P0M1_LO, P0M1_HI);
    iv C3 = iv_pow_pos(C3_base, P0M1_LO, P0M1_HI);
    iv t3r = iv_pow_pos(t3, P0M1_LO, P0M1_HI);

    iv t1x1 = iv_mul(t1, x1);
    iv t2x2 = iv_mul(t2, x2);
    iv t1t2x1 = iv_mul(t2, t1x1);

    iv Q12 = iv_mul(t2, iv_sub(
        iv_add(iv_mul(t1, iv_abspow_p0(x1)), iv_abspow_p0(x2)),
        iv_mul(C3, iv_abspow_p0(iv_add(t1x1, x2)))));

    iv Q34 = iv_sub(
        iv_add(iv_abspow_p0(x3), iv_mul(t3r, iv_abspow_p0(iv_add(iv_add(t1t2x1, t2x2), x3)))),
        iv_add(iv_mul(iv_mul(t3r, C1), iv_abspow_p0(iv_add(t2x2, x3))),
               iv_mul(C2, iv_abspow_p0(iv_add(t1t2x1, x3)))));

    return iv_add(Q12, Q34);
}

/* Direct interval evaluation of Psi = Phi / t1 on t1 in [0, T1_MIN] */
static iv eval_Psi_iv(iv t1, iv t2, iv t3, iv x1, iv x2, iv x3) {
    iv one = iv_pt(1.0);
    iv opt1 = iv_add(one, t1);
    iv Z = iv_add(one, iv_add(t3, iv_mul(opt1, iv_mul(t2, t3))));
    iv P = iv_mul(iv_add(t1, t3), iv_add(one, iv_mul(t1, t3)));
    iv omt3 = iv_sub(one, t3);
    iv B_sub = iv_mul(opt1, iv_mul(t2, t3));
    iv B = iv_mul(iv_sub(omt3, B_sub), iv_add(omt3, B_sub));

    iv M_den = iv_mul(Z, iv_mul(opt1, iv_add(one, iv_mul(t1, iv_mul(iv_sqr(t2), t3)))));
    iv M_hat = iv_div_pos_den(iv_mul(t2, B), M_den);

    iv gam_hat = iv_div_pos_den(iv_mul(iv_add(one, t3), B), iv_mul(Z, P));
    iv h3 = iv_div_pos_den(iv_add(one, gam_hat), opt1);
    iv u_c3 = iv_neg(iv_mul(t1, h3));
    iv one_m_C3_over_t1 = iv_mul(h3, iv_gr(u_c3));
    iv C3 = iv_pow_pos(iv_add(one, u_c3), P0M1_LO, P0M1_HI);

    iv h1_base = iv_div_pos_den(omt3, iv_add(one, iv_mul(t1, t3)));
    iv h1 = iv_add(h1_base, iv_mul(iv_add(one, iv_mul(t1, h1_base)), M_hat));
    iv C1_m_1_over_t1 = iv_mul(h1, iv_gr(iv_mul(t1, h1)));

    iv h2_base = iv_div_pos_den(iv_sub(t3, one), iv_add(t1, t3));
    iv h2 = iv_add(h2_base, iv_mul(iv_add(one, iv_mul(t1, h2_base)), M_hat));
    iv C2_m_1_over_t1 = iv_mul(h2, iv_gr(iv_mul(t1, h2)));
    iv C2 = iv_pow_pos(iv_add(one, iv_mul(t1, h2)), P0M1_LO, P0M1_HI);

    iv t3r = iv_pow_pos(t3, P0M1_LO, P0M1_HI);
    iv t2x2px3 = iv_add(iv_mul(t2, x2), x3);
    iv t2x1 = iv_mul(t2, x1);

    iv q12 = iv_mul(t2, iv_sub(
        iv_add(iv_abspow_p0(x1), iv_mul(one_m_C3_over_t1, iv_abspow_p0(x2))),
        iv_mul(C3, iv_diffabspow_over_t1(x2, x1, t1))));

    iv q34 = iv_sub(
        iv_mul(t3r, iv_sub(iv_diffabspow_over_t1(t2x2px3, t2x1, t1),
                           iv_mul(C1_m_1_over_t1, iv_abspow_p0(t2x2px3)))),
        iv_add(iv_mul(C2_m_1_over_t1, iv_abspow_p0(x3)),
               iv_mul(C2, iv_diffabspow_over_t1(x3, t2x1, t1))));

    return iv_add(q12, q34);
}

/* ============================================================================
 * ad5 evaluation of Psi = Phi / t1 for slab t1 in [0, T1_MIN]
 * ============================================================================ */
static inline ad5 ad5_gr(ad5 u, iv one_plus_u) {
    /* g_r(u) = ((1+u)^r - 1)/u, with one_plus_u guaranteed > 0 */
    iv r0 = iv_make(P0M1_LO, P0M1_HI);
    iv rm1 = iv_make(P0M2_LO, P0M2_HI);
    iv three_m_p0 = iv_sub(iv_pt(3.0), iv_make(P0_LO, P0_HI)); /* 2 - r = 3 - p0 > 0 */
    iv seg = iv_hull(iv_pt(1.0), one_plus_u);
    iv seg_rm2 = iv_div_pos_den(iv_pt(1.0), iv_pow_pos(seg, iv_lo(three_m_p0), iv_hi(three_m_p0)));
    iv coeff = iv_div_pos_den(iv_mul(r0, rm1), iv_pt(2.0));
    iv dg = iv_mul(coeff, seg_rm2);
    iv val = iv_add(r0, iv_mul(u.v, dg));
    ad5 out;
    out.v = val;
    for (int i = 0; i < 5; ++i) out.g[i] = iv_mul(dg, u.g[i]);
    return out;
}

/* Exact monotone enclosure for t3 = (1 - a4) / (a4 * (1 + (1+t1)*t2)), decreasing in t1, t2, a4 */
static inline iv iv_t3_from_a4(iv t1, iv t2, iv a4) {
    iv one = iv_pt(1.0);
    iv d3_hi = iv_add(one, iv_mul(iv_add(one, iv_pt(iv_hi(t1))), iv_pt(iv_hi(t2))));
    iv d3_lo = iv_add(one, iv_mul(iv_add(one, iv_pt(iv_lo(t1))), iv_pt(iv_lo(t2))));
    iv a4l = iv_pt(iv_lo(a4)), a4h = iv_pt(iv_hi(a4));
    iv vlo = iv_div_pos_den(iv_sub(one, a4h), iv_mul(a4h, d3_hi));
    iv vhi = iv_div_pos_den(iv_sub(one, a4l), iv_mul(a4l, d3_lo));
    return iv_make(iv_lo(vlo), iv_hi(vhi));
}

/* Exact monotone enclosures + chain-rule partials for r1, r2, h1_base, h2_base with t3 = t3(t1, t2, a4) */
static inline ad5 ad5_r1(iv t1, ad5 t3) {
    iv one = iv_pt(1.0);
    iv t3v = t3.v;
    iv t1l = iv_pt(iv_lo(t1)), t1h = iv_pt(iv_hi(t1));
    iv t3l = iv_pt(iv_lo(t3v)), t3h = iv_pt(iv_hi(t3v));
    /* r1 = (1+t1)/(1+t1*t3): decreasing in t3; in t1, increasing iff t3 <= 1, decreasing iff t3 >= 1 */
    iv t1_min = (iv_hi(t3v) <= 1.0) ? t1l : t1h;
    iv t1_max = (iv_lo(t3v) <= 1.0) ? t1h : t1l;
    iv vlo = iv_div_pos_den(iv_add(one, t1_min), iv_add(one, iv_mul(t1_min, t3h)));
    iv vhi = iv_div_pos_den(iv_add(one, t1_max), iv_add(one, iv_mul(t1_max, t3l)));
    iv den2 = iv_sqr(iv_add(one, iv_mul(t1, t3v)));
    iv ft1 = iv_div_pos_den(iv_sub(one, t3v), den2);
    iv ft3 = iv_neg(iv_div_pos_den(iv_mul(t1, iv_add(one, t1)), den2));
    ad5 res;
    res.v = iv_make(iv_lo(vlo), iv_hi(vhi));
    res.g[0] = iv_add(ft1, iv_mul(ft3, t3.g[0]));
    res.g[1] = iv_mul(ft3, t3.g[1]);
    res.g[2] = iv_mul(ft3, t3.g[2]);
    res.g[3] = iv_pt(0.0);
    res.g[4] = iv_pt(0.0);
    return res;
}

static inline ad5 ad5_r2(iv t1, ad5 t3) {
    iv one = iv_pt(1.0);
    iv t3v = t3.v;
    iv t1l = iv_pt(iv_lo(t1)), t1h = iv_pt(iv_hi(t1));
    iv t3l = iv_pt(iv_lo(t3v)), t3h = iv_pt(iv_hi(t3v));
    /* r2 = t3*(1+t1)/(t1+t3): increasing in t3; in t1, decreasing iff t3 <= 1, increasing iff t3 >= 1 */
    iv t1_min = (iv_lo(t3v) <= 1.0) ? t1h : t1l;
    iv t1_max = (iv_hi(t3v) <= 1.0) ? t1l : t1h;
    iv vlo = iv_div_pos_den(iv_mul(t3l, iv_add(one, t1_min)), iv_add(t1_min, t3l));
    iv vhi = iv_div_pos_den(iv_mul(t3h, iv_add(one, t1_max)), iv_add(t1_max, t3h));
    iv den2 = iv_sqr(iv_add(t1, t3v));
    iv ft1 = iv_neg(iv_div_pos_den(iv_mul(t3v, iv_sub(one, t3v)), den2));
    iv ft3 = iv_div_pos_den(iv_mul(t1, iv_add(one, t1)), den2);
    ad5 res;
    res.v = iv_make(iv_lo(vlo), iv_hi(vhi));
    res.g[0] = iv_add(ft1, iv_mul(ft3, t3.g[0]));
    res.g[1] = iv_mul(ft3, t3.g[1]);
    res.g[2] = iv_mul(ft3, t3.g[2]);
    res.g[3] = iv_pt(0.0);
    res.g[4] = iv_pt(0.0);
    return res;
}

static inline ad5 ad5_h1_base(iv t1, ad5 t3) {
    iv one = iv_pt(1.0);
    iv t3v = t3.v;
    iv t1l = iv_pt(iv_lo(t1)), t1h = iv_pt(iv_hi(t1));
    iv t3l = iv_pt(iv_lo(t3v)), t3h = iv_pt(iv_hi(t3v));
    /* h1_base = (1-t3)/(1+t1*t3): decreasing in t3; in t1, decreasing iff t3 <= 1, increasing iff t3 >= 1 */
    iv t1_min = (iv_hi(t3v) <= 1.0) ? t1h : t1l;
    iv t1_max = (iv_lo(t3v) <= 1.0) ? t1l : t1h;
    iv vlo = iv_div_pos_den(iv_sub(one, t3h), iv_add(one, iv_mul(t1_min, t3h)));
    iv vhi = iv_div_pos_den(iv_sub(one, t3l), iv_add(one, iv_mul(t1_max, t3l)));
    iv den2 = iv_sqr(iv_add(one, iv_mul(t1, t3v)));
    iv ft1 = iv_neg(iv_div_pos_den(iv_mul(t3v, iv_sub(one, t3v)), den2));
    iv ft3 = iv_neg(iv_div_pos_den(iv_add(one, t1), den2));
    ad5 res;
    res.v = iv_make(iv_lo(vlo), iv_hi(vhi));
    res.g[0] = iv_add(ft1, iv_mul(ft3, t3.g[0]));
    res.g[1] = iv_mul(ft3, t3.g[1]);
    res.g[2] = iv_mul(ft3, t3.g[2]);
    res.g[3] = iv_pt(0.0);
    res.g[4] = iv_pt(0.0);
    return res;
}

static inline ad5 ad5_h2_base(iv t1, ad5 t3) {
    iv one = iv_pt(1.0);
    iv t3v = t3.v;
    iv t1l = iv_pt(iv_lo(t1)), t1h = iv_pt(iv_hi(t1));
    iv t3l = iv_pt(iv_lo(t3v)), t3h = iv_pt(iv_hi(t3v));
    /* h2_base = (t3-1)/(t1+t3): increasing in t3; in t1, increasing iff t3 <= 1, decreasing iff t3 >= 1 */
    iv t1_min = (iv_lo(t3v) <= 1.0) ? t1l : t1h;
    iv t1_max = (iv_hi(t3v) <= 1.0) ? t1h : t1l;
    iv vlo = iv_div_pos_den(iv_sub(t3l, one), iv_add(t1_min, t3l));
    iv vhi = iv_div_pos_den(iv_sub(t3h, one), iv_add(t1_max, t3h));
    iv den2 = iv_sqr(iv_add(t1, t3v));
    iv ft1 = iv_div_pos_den(iv_sub(one, t3v), den2);
    iv ft3 = iv_div_pos_den(iv_add(one, t1), den2);
    ad5 res;
    res.v = iv_make(iv_lo(vlo), iv_hi(vhi));
    res.g[0] = iv_add(ft1, iv_mul(ft3, t3.g[0]));
    res.g[1] = iv_mul(ft3, t3.g[1]);
    res.g[2] = iv_mul(ft3, t3.g[2]);
    res.g[3] = iv_pt(0.0);
    res.g[4] = iv_pt(0.0);
    return res;
}

/* Cancellation-free ad5 for g(a, h) = |a + h|^{p0} - |a|^{p0} */
static inline ad5 ad5_diffabspow(ad5 a, ad5 h) {
    iv p0 = iv_make(P0_LO, P0_HI);
    iv r0 = iv_make(P0M1_LO, P0M1_HI);
    iv z1 = iv_make(0.0, 1.0);
    iv aph = iv_add(a.v, h.v);
    iv mid = iv_add(a.v, iv_mul(z1, h.v));
    iv v_naive = iv_sub(iv_abspow_p0(aph), iv_abspow_p0(a.v));
    iv v_mvt   = iv_mul(p0, iv_mul(h.v, iv_phi(mid)));
    iv dg_da_naive = iv_mul(p0, iv_sub(iv_phi(aph), iv_phi(a.v)));
    iv dg_da_mvt   = iv_mul(iv_mul(p0, r0), iv_mul(h.v, iv_pow_pos(iv_abs(mid), P0M2_LO, P0M2_HI)));
    iv dg_da = iv_inter(dg_da_naive, dg_da_mvt);
    iv dg_dh = iv_mul(p0, iv_phi(aph));
    ad5 res;
    res.v = iv_inter(v_naive, v_mvt);
    for (int i = 0; i < 5; ++i)
        res.g[i] = iv_add(iv_mul(dg_da, a.g[i]), iv_mul(dg_dh, h.g[i]));
    return res;
}

/* Cancellation-free ad5 for g(a, b, t1) = (|a + t1*b|^{p0} - |a|^{p0}) / t1, valid down to t1 = 0 */
static inline ad5 ad5_diffabspow_over_t1(ad5 a, ad5 b, ad5 t1) {
    iv p0 = iv_make(P0_LO, P0_HI);
    iv r0 = iv_make(P0M1_LO, P0M1_HI);
    iv zt1 = iv_hull(iv_pt(0.0), t1.v);
    iv mid = iv_add(a.v, iv_mul(zt1, b.v));
    iv aph = iv_add(a.v, iv_mul(t1.v, b.v));
    iv mid_pm2 = iv_pow_pos(iv_abs(mid), P0M2_LO, P0M2_HI);

    iv v_mvt = iv_mul(p0, iv_mul(b.v, iv_phi(mid)));
    iv dg_da = iv_mul(iv_mul(p0, r0), iv_mul(b.v, mid_pm2));
    iv dg_db = iv_mul(p0, iv_phi(aph));
    iv dg_dt = iv_mul(iv_div_pos_den(iv_mul(p0, r0), iv_pt(2.0)),
                      iv_mul(iv_sqr(b.v), mid_pm2));

    ad5 res;
    res.v = v_mvt;
    for (int i = 0; i < 5; ++i)
        res.g[i] = iv_add(iv_mul(dg_da, a.g[i]),
                   iv_add(iv_mul(dg_db, b.g[i]), iv_mul(dg_dt, t1.g[i])));
    if (iv_lo(t1.v) >= 1e-3) {
        ad5 direct = ad5_div_pos(ad5_sub(ad5_abspow_p0(ad5_add(a, ad5_mul(t1, b))), ad5_abspow_p0(a)), t1);
        res.v = iv_inter(res.v, direct.v);
        for (int i = 0; i < 5; ++i) res.g[i] = iv_inter(res.g[i], direct.g[i]);
    }
    return res;
}

static inline ad5 ad5_pospow_pm2(ad5 x) {
    /* x^{p0 - 2} for x > 0; deriv = (p0 - 2) / x^{3 - p0} */
    iv pm2 = iv_make(P0M2_LO, P0M2_HI);
    iv threemp0 = iv_sub(iv_pt(3.0), iv_make(P0_LO, P0_HI));
    ad5 out;
    out.v = iv_pow_pos(x.v, P0M2_LO, P0M2_HI);
    iv d = iv_div_pos_den(pm2, iv_pow_pos_var(x.v, threemp0));
    for (int i = 0; i < 5; ++i) out.g[i] = iv_mul(d, x.g[i]);
    return out;
}

static inline iv iv_gr_deriv_bound_base(iv one_p_u_hull) {
    /* g_r'(u) = r*(r-1)*int_0^1 s*(1+s*u)^{r-2} ds, where r-2 = -(3-p0) < 0.
     * For s in [0,1], 1+s*u in hull(1, 1+u). */
    iv r_iv = iv_make(P0M1_LO, P0M1_HI);
    iv rm1_iv = iv_make(P0M2_LO, P0M2_HI);
    iv threemp0 = iv_sub(iv_pt(3.0), iv_make(P0_LO, P0_HI));
    iv base = iv_hull(iv_pt(1.0), one_p_u_hull);
    iv coef = iv_mul(iv_pt(0.5), iv_mul(r_iv, rm1_iv));
    return iv_div_pos_den(coef, iv_pow_pos_var(base, threemp0));
}

static inline ad5 ad5_jensen_gap_over_t1(ad5 t1, ad5 x1, ad5 x2) {
    /* J(t1; x1, x2) = |x1|^p + ((1 - (1+t1)^{-r})/t1)*|x2|^p - (1+t1)^{-r}*(|x2+t1*x1|^p - |x2|^p)/t1
     * Exact MVT form (zero cancellation at x1 = x2, valid down to t1 = 0):
     *   xbar = (x2 + t1*x1)/(1+t1),  dx = x1 - x2
     *   xi1 = hull(xbar, x1),  xi2 = hull(xbar, x2)
     *   J = (p0*(p0-1)/2) * (dx/(1+t1))^2 * (|xi1|^{p0-2} + t1*|xi2|^{p0-2}) >= 0
     *   dJ/dt1 = -(p0*(p0-1)/2) * (dx/(1+t1))^2 * |xi2|^{p0-2}
     *   dJ/dx1 = +p0*(p0-1) * (dx/(1+t1)) * |xi1|^{p0-2}
     *   dJ/dx2 = -p0*(p0-1) * (dx/(1+t1)) * |xi2|^{p0-2}
     */
    iv one = iv_pt(1.0);
    iv opt1 = iv_add(one, t1.v);
    iv xbar = iv_div_pos_den(iv_add(x2.v, iv_mul(t1.v, x1.v)), opt1);
    iv dx = iv_sub(x1.v, x2.v);
    iv dx_over = iv_div_pos_den(dx, opt1);
    iv dx_over2 = iv_sqr(dx_over);
    iv xi1 = iv_hull(xbar, x1.v);
    iv xi2 = iv_hull(xbar, x2.v);
    iv f1 = iv_pow_pos(iv_abs(xi1), P0M2_LO, P0M2_HI);
    iv f2 = iv_pow_pos(iv_abs(xi2), P0M2_LO, P0M2_HI);
    iv p0_pm1 = iv_mul(iv_make(P0_LO, P0_HI), iv_make(P0M1_LO, P0M1_HI));
    iv half_pp = iv_mul(iv_pt(0.5), p0_pm1);

    ad5 out;
    out.v = iv_mul(half_pp, iv_mul(dx_over2, iv_add(f1, iv_mul(t1.v, f2))));
    iv d_t1 = iv_neg(iv_mul(half_pp, iv_mul(dx_over2, f2)));
    iv d_x1 = iv_mul(p0_pm1, iv_mul(dx_over, f1));
    iv d_x2 = iv_neg(iv_mul(p0_pm1, iv_mul(dx_over, f2)));
    iv p0_iv = iv_make(P0_LO, P0_HI);
    iv opt1_mr = iv_div_pos_den(one, iv_pow_pos(opt1, P0M1_LO, P0M1_HI));
    iv x2pt1x1 = iv_add(x2.v, iv_mul(t1.v, x1.v));
    iv d_x1_ex = iv_mul(p0_iv, iv_sub(iv_phi(x1.v), iv_mul(opt1_mr, iv_phi(x2pt1x1))));
    d_x1 = iv_inter(d_x1, d_x1_ex);
    iv gr_opt1 = iv_gr(t1.v);
    iv om_opt1mr_ot1 = iv_mul(opt1_mr, gr_opt1);
    iv h_x2 = iv_hull(x2.v, x2pt1x1);
    iv dphi_ot1 = iv_mul(iv_make(P0M1_LO, P0M1_HI), iv_mul(x1.v, iv_pow_pos(iv_abs(h_x2), P0M2_LO, P0M2_HI)));
    iv d_x2_ex = iv_mul(p0_iv, iv_sub(iv_mul(om_opt1mr_ot1, iv_phi(x2.v)), iv_mul(opt1_mr, dphi_ot1)));
    d_x2 = iv_inter(d_x2, d_x2_ex);
    for (int i = 0; i < 5; ++i) {
        out.g[i] = iv_add(iv_mul(d_t1, t1.g[i]),
                   iv_add(iv_mul(d_x1, x1.g[i]), iv_mul(d_x2, x2.g[i])));
    }
    if (iv_lo(t1.v) >= 1e-3) {
        ad5 c1 = ad5_const(one);
        ad5 opt1_a = ad5_add(c1, t1);
        ad5 opt1_mr_a = ad5_div_pos(c1, ad5_pospow_r(opt1_a));
        ad5 x2pt1x1_a = ad5_add(x2, ad5_mul(t1, x1));
        ad5 direct = ad5_add(ad5_abspow_p0(x1),
            ad5_div_pos(ad5_sub(ad5_abspow_p0(x2), ad5_mul(opt1_mr_a, ad5_abspow_p0(x2pt1x1_a))), t1));
        out.v = iv_inter(out.v, direct.v);
        for (int i = 0; i < 5; ++i) out.g[i] = iv_inter(out.g[i], direct.g[i]);
    }
    return out;
}

static ad5 eval_Psi_ad5(int face, iv v0, iv v1, iv v2, iv v3, iv v4) {
    /* v0 = t1, v1 = t2, v2 = a4; t3 = (1 - a4) / (a4 * (1 + (1+t1)*t2)) */
    ad5 t1 = ad5_var(v0, 0);
    ad5 t2 = ad5_var(v1, 1);
    ad5 a4 = ad5_var(v2, 2);
    ad5 x1, x2, x3;
    ad5 c1 = ad5_const(iv_pt(1.0));
    if (face == 0)      { x1 = c1; x2 = ad5_var(v3, 3); x3 = ad5_var(v4, 4); }
    else if (face == 1) { x1 = ad5_var(v3, 3); x2 = c1; x3 = ad5_var(v4, 4); }
    else                { x1 = ad5_var(v3, 3); x2 = ad5_var(v4, 4); x3 = c1; }

    ad5 opt1 = ad5_add(c1, t1);
    ad5 D3 = ad5_add(c1, ad5_mul(opt1, t2));
    ad5 t3 = ad5_div_pos(ad5_sub(c1, a4), ad5_mul(a4, D3));
    t3.v = iv_inter(t3.v, iv_t3_from_a4(v0, v1, v2));
    ad5 opt3 = ad5_add(c1, t3);
    ad5 t2t3 = ad5_mul(t2, t3);
    iv Z_v = iv_div_pos_den(iv_pt(1.0), v2); /* Z = 1/a4 identically */
    ad5 P = ad5_mul(ad5_add(t1, t3), ad5_add(c1, ad5_mul(t1, t3)));
    ad5 omt3 = ad5_sub(c1, t3);
    ad5 B_sub = ad5_mul(opt1, t2t3);
    /* Cancellation-free B/Z = (2*a4 - 1) * (1 - t3 + (1+t1)*t2*t3) */
    ad5 two_a4_m1 = ad5_sub(ad5_mul(ad5_const(iv_pt(2.0)), a4), c1);
    ad5 B_over_Z = ad5_mul(two_a4_m1, ad5_add(omt3, B_sub));

    ad5 q1223 = ad5_add(c1, ad5_mul(t1, ad5_mul(t2, t2t3)));
    ad5 opt1_q = ad5_mul(opt1, q1223);
    ad5 M_hat = ad5_div_pos(ad5_mul(t2, B_over_Z), opt1_q);
    ad5 M = ad5_add(c1, ad5_mul(t1, M_hat));
    iv M_num_v = iv_add(iv_mul(opt3.v, opt1_q.v),
                 iv_add(iv_mul(iv_sqr(opt1.v), t2t3.v),
                        iv_mul(iv_mul(t1.v, t2.v), iv_sqr(omt3.v))));
    M.v = iv_inter(M.v, iv_div_pos_den(M_num_v, iv_mul(Z_v, opt1_q.v)));

    ad5 r1 = ad5_r1(v0, t3);
    ad5 r2 = ad5_r2(v0, t3);
    ad5 C1_base = ad5_mul(r1, M);
    ad5 C2_base = ad5_mul(r2, M);
    ad5 gam_hat = ad5_div_pos(ad5_mul(opt3, B_over_Z), P);
    ad5 C3_base = ad5_div_pos(ad5_sub(c1, ad5_mul(t1, gam_hat)), opt1);
    iv C3_num_v = iv_mul(t3.v, iv_add(iv_mul(opt3.v, opt1_q.v), iv_mul(t2.v, P.v)));
    C3_base.v = iv_inter(C3_base.v, iv_div_pos_den(C3_num_v, iv_mul(Z_v, P.v)));


    ad5 h1_base = ad5_h1_base(v0, t3);
    ad5 h1 = ad5_add(h1_base, ad5_mul(r1, M_hat));
    ad5 u1 = ad5_mul(t1, h1);
    ad5 gr1 = ad5_gr(u1, C1_base.v);
    ad5 C1_m_1_over_t1 = ad5_mul(h1, gr1);

    ad5 h2_base = ad5_h2_base(v0, t3);
    ad5 h2 = ad5_add(h2_base, ad5_mul(r2, M_hat));
    ad5 u2 = ad5_mul(t1, h2);
    ad5 gr2 = ad5_gr(u2, C2_base.v);
    ad5 C2 = ad5_pospow_r(C2_base);

    ad5 t3r = ad5_pospow_r(t3);
    ad5 t3p = ad5_mul(t3, t3r);
    ad5 t3pm2 = ad5_pospow_pm2(t3);

    /* Cancellation-free S_C = t3^r*(C1-1)/t1 + (C2-1)/t1 */
    ad5 t3r_h1_p_h2_base = ad5_neg(ad5_div_pos(
        ad5_mul(omt3, ad5_add(ad5_sub(c1, t3p),
                              ad5_mul(ad5_mul(t1, t3), ad5_sub(c1, t3pm2)))),
        P));
    ad5 t3r_h1_p_h2 = ad5_add(t3r_h1_p_h2_base, ad5_mul(ad5_add(ad5_mul(t3r, r1), r2), M_hat));
    ad5 dgr = ad5_sub(gr1, gr2);
    iv one_p_u_hull = iv_hull(C1_base.v, C2_base.v);
    if (iv_lo(one_p_u_hull) > 0.0) {
        dgr.v = iv_inter(dgr.v, iv_mul(iv_sub(u1.v, u2.v), iv_gr_deriv_bound_base(one_p_u_hull)));
    }
    ad5 S_C = ad5_add(ad5_mul(t3r_h1_p_h2, gr2), ad5_mul(ad5_mul(t3r, h1), dgr));

    ad5 t2x2 = ad5_mul(t2, x2);
    ad5 t2x2px3 = ad5_add(t2x2, x3);
    ad5 t2x1 = ad5_mul(t2, x1);
    ad5 t1t2x1 = ad5_mul(t1, t2x1);

    ad5 J12 = ad5_jensen_gap_over_t1(t1, x1, x2);
    ad5 opt1_r = ad5_pospow_r(opt1);
    ad5 m_t1_gam = ad5_neg(ad5_mul(t1, gam_hat));
    iv one_m_gam_v = iv_mul(opt1.v, C3_base.v);
    ad5 one_m_omgamr_over_t1 = ad5_mul(gam_hat, ad5_gr(m_t1_gam, one_m_gam_v));
    ad5 q12 = ad5_mul(t2, ad5_add(J12,
        ad5_mul(ad5_div_pos(one_m_omgamr_over_t1, opt1_r),
                ad5_abspow_p0(ad5_add(x2, ad5_mul(t1, x1))))));

    ad5 D1 = ad5_diffabspow_over_t1(t2x2px3, t2x1, t1);
    ad5 D0 = ad5_diffabspow_over_t1(x3, t2x1, t1);
    ad5 D1mD0 = ad5_sub(D1, D0);
    /* Bivariate MVT (value and product gradient. I0.g[1] alone can be invalid; see product lemma in paper.md) */
    iv unit = iv_make(0.0, 1.0);
    iv xi = iv_add(x3.v, iv_add(iv_mul(unit, t2x2.v), iv_mul(unit, t1t2x1.v)));
    iv p0_pm1 = iv_mul(iv_make(P0_LO, P0_HI), iv_make(P0M1_LO, P0M1_HI));
    iv xi_pm2 = iv_pow_pos(iv_abs(xi), P0M2_LO, P0M2_HI);
    iv mvt_d12 = iv_mul(p0_pm1, iv_mul(iv_mul(iv_sqr(t2.v), iv_mul(x1.v, x2.v)), xi_pm2));
    D1mD0.v = iv_inter(D1mD0.v, mvt_d12);
    if (iv_lo(xi) > 0.0 || iv_hi(xi) < 0.0) {
        iv axi = iv_abs(xi);
        iv dI = iv_mul(iv_make(P0M2_LO, P0M2_HI), iv_div_pos_den(xi_pm2, axi));
        if (iv_hi(xi) < 0.0) dI = iv_neg(dI);
        iv hdI = iv_mul(iv_pt(0.5), dI);
        ad5 I0;
        I0.v = xi_pm2;
        for (int i = 0; i < 5; ++i)
            I0.g[i] = iv_add(iv_mul(dI, x3.g[i]), iv_mul(hdI, iv_add(t2x2.g[i], t1t2x1.g[i])));
        ad5 D1mD0_mvt = ad5_mul(ad5_const(p0_pm1), ad5_mul(ad5_mul(t2x2, t2x1), I0));
        D1mD0.v = iv_inter(D1mD0.v, D1mD0_mvt.v);
        for (int i = 0; i < 5; ++i) D1mD0.g[i] = iv_inter(D1mD0.g[i], D1mD0_mvt.g[i]);
    }

    ad5 q34 = ad5_sub(
        ad5_add(ad5_mul(ad5_sub(t3r, C2), D1), ad5_mul(C2, D1mD0)),
        ad5_add(ad5_mul(S_C, ad5_abspow_p0(x3)),
                ad5_mul(ad5_mul(t3r, C1_m_1_over_t1), ad5_diffabspow(x3, t2x2))));

    return ad5_add(q12, q34);
}

/* ============================================================================
 * ad5 evaluation of Phi(t1, t2, t3; x1, x2, x3) for bulk
 * ============================================================================ */
static ad5 eval_Phi_ad5(int face, iv v0, iv v1, iv v2, iv v3, iv v4) {
    /* v0=t1, v1=t2, v2=a4; (v3, v4) are the 2 free x-coords on the face max|x|=1 */
    ad5 t1 = ad5_var(v0, 0);
    ad5 t2 = ad5_var(v1, 1);
    ad5 a4 = ad5_var(v2, 2);
    ad5 x1, x2, x3;
    ad5 c1 = ad5_const(iv_pt(1.0));
    if (face == 0)      { x1 = c1; x2 = ad5_var(v3, 3); x3 = ad5_var(v4, 4); }
    else if (face == 1) { x1 = ad5_var(v3, 3); x2 = c1; x3 = ad5_var(v4, 4); }
    else                { x1 = ad5_var(v3, 3); x2 = ad5_var(v4, 4); x3 = c1; }

    ad5 opt1 = ad5_add(c1, t1);
    ad5 D3 = ad5_add(c1, ad5_mul(opt1, t2));
    ad5 t3 = ad5_div_pos(ad5_sub(c1, a4), ad5_mul(a4, D3));
    t3.v = iv_inter(t3.v, iv_t3_from_a4(v0, v1, v2));
    ad5 opt3 = ad5_add(c1, t3);
    ad5 t2t3 = ad5_mul(t2, t3);
    iv Z_v = iv_div_pos_den(iv_pt(1.0), v2);
    ad5 P = ad5_mul(ad5_add(t1, t3), ad5_add(c1, ad5_mul(t1, t3)));
    ad5 omt3 = ad5_sub(c1, t3);

    ad5 B_sub = ad5_mul(opt1, t2t3);
    ad5 two_a4_m1 = ad5_sub(ad5_mul(ad5_const(iv_pt(2.0)), a4), c1);
    ad5 B_over_Z = ad5_mul(two_a4_m1, ad5_add(omt3, B_sub));
    ad5 q1223 = ad5_add(c1, ad5_mul(t1, ad5_mul(t2, t2t3)));
    ad5 opt1_q = ad5_mul(opt1, q1223);
    ad5 M = ad5_add(c1, ad5_div_pos(ad5_mul(ad5_mul(t1, t2), B_over_Z), opt1_q));
    iv M_num_v = iv_add(iv_mul(opt3.v, opt1_q.v),
                 iv_add(iv_mul(iv_sqr(opt1.v), t2t3.v),
                        iv_mul(iv_mul(t1.v, t2.v), iv_sqr(omt3.v))));
    M.v = iv_inter(M.v, iv_div_pos_den(M_num_v, iv_mul(Z_v, opt1_q.v)));

    ad5 gam = ad5_div_pos(ad5_mul(ad5_mul(t1, opt3), B_over_Z), P);
    ad5 C3_base = ad5_div_pos(ad5_sub(c1, gam), opt1);
    iv C3_num_v = iv_mul(t3.v, iv_add(iv_mul(opt3.v, opt1_q.v), iv_mul(t2.v, P.v)));
    C3_base.v = iv_inter(C3_base.v, iv_div_pos_den(C3_num_v, iv_mul(Z_v, P.v)));

    ad5 r1 = ad5_r1(v0, t3);
    ad5 r2 = ad5_r2(v0, t3);
    ad5 C1 = ad5_pospow_r(ad5_mul(r1, M));
    ad5 C2 = ad5_pospow_r(ad5_mul(r2, M));
    ad5 C3 = ad5_pospow_r(C3_base);
    ad5 t3r = ad5_pospow_r(t3);

    ad5 t1x1 = ad5_mul(t1, x1);
    ad5 t2x2 = ad5_mul(t2, x2);
    ad5 t1t2x1 = ad5_mul(t2, t1x1);
    ad5 x3pu = ad5_add(x3, t2x2);

    ad5 u12 = ad5_add(x2, t1x1);
    ad5 Q12 = ad5_mul(t2, ad5_sub(
        ad5_add(ad5_mul(t1, ad5_abspow_p0(x1)), ad5_abspow_p0(x2)),
        ad5_mul(C3, ad5_abspow_p0(u12))));
    ad5 Q34 = ad5_sub(
        ad5_add(ad5_mul(t3r, ad5_abspow_p0(ad5_add(x3pu, t1t2x1))),
                ad5_abspow_p0(x3)),
        ad5_add(ad5_mul(ad5_mul(t3r, C1), ad5_abspow_p0(x3pu)),
                ad5_mul(C2, ad5_abspow_p0(ad5_add(x3, t1t2x1)))));
    return ad5_add(Q12, Q34);
}

/* Fast directional partial derivatives of Phi for Hansen sequential centered form */
static inline void eval_Phi_coeffs_iv(iv v0, iv v1, iv v2, iv *t3r_out, iv *C1_out, iv *C2_out, iv *C3_out) {
    iv c1 = iv_pt(1.0);
    iv opt1 = iv_add(c1, v0);
    iv t3 = iv_t3_from_a4(v0, v1, v2);
    iv opt3 = iv_add(c1, t3);
    iv t2t3 = iv_mul(v1, t3);
    iv Z_v = iv_div_pos_den(c1, v2);
    iv P = iv_mul(iv_add(v0, t3), iv_add(c1, iv_mul(v0, t3)));
    iv omt3 = iv_sub(c1, t3);
    iv B_sub = iv_mul(opt1, t2t3);
    iv two_a4_m1 = iv_sub(iv_mul(iv_pt(2.0), v2), c1);
    iv B_over_Z = iv_mul(two_a4_m1, iv_add(omt3, B_sub));
    iv q1223 = iv_add(c1, iv_mul(v0, iv_mul(v1, t2t3)));
    iv opt1_q = iv_mul(opt1, q1223);
    iv M = iv_add(c1, iv_div_pos_den(iv_mul(iv_mul(v0, v1), B_over_Z), opt1_q));
    iv M_num_v = iv_add(iv_mul(opt3, opt1_q),
                 iv_add(iv_mul(iv_sqr(opt1), t2t3),
                        iv_mul(iv_mul(v0, v1), iv_sqr(omt3))));
    M = iv_inter(M, iv_div_pos_den(M_num_v, iv_mul(Z_v, opt1_q)));

    iv gam = iv_div_pos_den(iv_mul(iv_mul(v0, opt3), B_over_Z), P);
    iv C3_base = iv_div_pos_den(iv_sub(c1, gam), opt1);
    iv C3_num_v = iv_mul(t3, iv_add(iv_mul(opt3, opt1_q), iv_mul(v1, P)));
    C3_base = iv_inter(C3_base, iv_div_pos_den(C3_num_v, iv_mul(Z_v, P)));

    iv t1l = iv_pt(iv_lo(v0)), t1h = iv_pt(iv_hi(v0));
    iv t3l = iv_pt(iv_lo(t3)), t3h = iv_pt(iv_hi(t3));
    iv r1_t1min = (iv_hi(t3) <= 1.0) ? t1l : t1h;
    iv r1_t1max = (iv_lo(t3) <= 1.0) ? t1h : t1l;
    iv r1_lo = iv_div_pos_den(iv_add(c1, r1_t1min), iv_add(c1, iv_mul(r1_t1min, t3h)));
    iv r1_hi = iv_div_pos_den(iv_add(c1, r1_t1max), iv_add(c1, iv_mul(r1_t1max, t3l)));
    iv r1 = iv_make(iv_lo(r1_lo), iv_hi(r1_hi));
    iv r2_t1min = (iv_lo(t3) <= 1.0) ? t1h : t1l;
    iv r2_t1max = (iv_hi(t3) <= 1.0) ? t1l : t1h;
    iv r2_lo = iv_div_pos_den(iv_mul(t3l, iv_add(c1, r2_t1min)), iv_add(r2_t1min, t3l));
    iv r2_hi = iv_div_pos_den(iv_mul(t3h, iv_add(c1, r2_t1max)), iv_add(r2_t1max, t3h));
    iv r2 = iv_make(iv_lo(r2_lo), iv_hi(r2_hi));

    *C1_out = iv_pow_pos(iv_mul(r1, M), P0M1_LO, P0M1_HI);
    *C2_out = iv_pow_pos(iv_mul(r2, M), P0M1_LO, P0M1_HI);
    *C3_out = iv_pow_pos(C3_base, P0M1_LO, P0M1_HI);
    *t3r_out = iv_pow_pos(t3, P0M1_LO, P0M1_HI);
}

static void get_x_ivs(int face, iv v3, iv v4, iv *x1, iv *x2, iv *x3);
static inline iv eval_Phi_dx(int face, int d, iv t1, iv t2, iv t3r, iv C1, iv C2, iv C3, iv v3, iv v4) {
    iv x1, x2, x3;
    get_x_ivs(face, v3, v4, &x1, &x2, &x3);
    int xk; /* 1=x1, 2=x2, 3=x3 */
    if (face == 0)      xk = (d == 3) ? 2 : 3;
    else if (face == 1) xk = (d == 3) ? 1 : 3;
    else                xk = (d == 3) ? 1 : 2;
    iv t1x1 = iv_mul(t1, x1);
    iv t2x2 = iv_mul(t2, x2);
    iv t1t2x1 = iv_mul(t2, t1x1);
    iv x3pu = iv_add(x3, t2x2);
    iv u123 = iv_add(x3pu, t1t2x1);
    if (xk == 1) {
        iv u12 = iv_add(x2, t1x1);
        iv u13 = iv_add(x3, t1t2x1);
        iv s = iv_add(iv_sub(iv_d_abspow_p0(x1), iv_mul(C3, iv_d_abspow_p0(u12))),
                      iv_sub(iv_mul(t3r, iv_d_abspow_p0(u123)), iv_mul(C2, iv_d_abspow_p0(u13))));
        return iv_mul(iv_mul(t1, t2), s);
    } else if (xk == 2) {
        iv u12 = iv_add(x2, t1x1);
        iv s = iv_add(iv_sub(iv_d_abspow_p0(x2), iv_mul(C3, iv_d_abspow_p0(u12))),
                      iv_mul(t3r, iv_sub(iv_d_abspow_p0(u123), iv_mul(C1, iv_d_abspow_p0(x3pu)))));
        return iv_mul(t2, s);
    } else {
        iv u13 = iv_add(x3, t1t2x1);
        return iv_add(iv_sub(iv_d_abspow_p0(x3), iv_mul(C2, iv_d_abspow_p0(u13))),
                      iv_mul(t3r, iv_sub(iv_d_abspow_p0(u123), iv_mul(C1, iv_d_abspow_p0(x3pu)))));
    }
}

static inline ad1 ad1_r1(int d, iv t1, ad1 t3) {
    iv one = iv_pt(1.0);
    iv t3v = t3.v;
    iv t1l = iv_pt(iv_lo(t1)), t1h = iv_pt(iv_hi(t1));
    iv t3l = iv_pt(iv_lo(t3v)), t3h = iv_pt(iv_hi(t3v));
    iv t1_min = (iv_hi(t3v) <= 1.0) ? t1l : t1h;
    iv t1_max = (iv_lo(t3v) <= 1.0) ? t1h : t1l;
    iv vlo = iv_div_pos_den(iv_add(one, t1_min), iv_add(one, iv_mul(t1_min, t3h)));
    iv vhi = iv_div_pos_den(iv_add(one, t1_max), iv_add(one, iv_mul(t1_max, t3l)));
    iv den2 = iv_sqr(iv_add(one, iv_mul(t1, t3v)));
    iv ft3 = iv_neg(iv_div_pos_den(iv_mul(t1, iv_add(one, t1)), den2));
    ad1 res;
    res.v = iv_make(iv_lo(vlo), iv_hi(vhi));
    if (d == 0) {
        iv ft1 = iv_div_pos_den(iv_sub(one, t3v), den2);
        res.g = iv_add(ft1, iv_mul(ft3, t3.g));
    } else {
        res.g = iv_mul(ft3, t3.g);
    }
    return res;
}

static inline ad1 ad1_r2(int d, iv t1, ad1 t3) {
    iv one = iv_pt(1.0);
    iv t3v = t3.v;
    iv t1l = iv_pt(iv_lo(t1)), t1h = iv_pt(iv_hi(t1));
    iv t3l = iv_pt(iv_lo(t3v)), t3h = iv_pt(iv_hi(t3v));
    iv t1_min = (iv_lo(t3v) <= 1.0) ? t1h : t1l;
    iv t1_max = (iv_hi(t3v) <= 1.0) ? t1l : t1h;
    iv vlo = iv_div_pos_den(iv_mul(t3l, iv_add(one, t1_min)), iv_add(t1_min, t3l));
    iv vhi = iv_div_pos_den(iv_mul(t3h, iv_add(one, t1_max)), iv_add(t1_max, t3h));
    iv den2 = iv_sqr(iv_add(t1, t3v));
    iv ft3 = iv_div_pos_den(iv_mul(t1, iv_add(one, t1)), den2);
    ad1 res;
    res.v = iv_make(iv_lo(vlo), iv_hi(vhi));
    if (d == 0) {
        iv ft1 = iv_neg(iv_div_pos_den(iv_mul(t3v, iv_sub(one, t3v)), den2));
        res.g = iv_add(ft1, iv_mul(ft3, t3.g));
    } else {
        res.g = iv_mul(ft3, t3.g);
    }
    return res;
}

static iv eval_Phi_ad1(int face, int d, iv v0, iv v1, iv v2, iv v3, iv v4) {
    ad1 t1 = (d == 0) ? ad1_var(v0) : ad1_const(v0);
    ad1 t2 = (d == 1) ? ad1_var(v1) : ad1_const(v1);
    ad1 a4 = (d == 2) ? ad1_var(v2) : ad1_const(v2);
    iv x1v, x2v, x3v;
    get_x_ivs(face, v3, v4, &x1v, &x2v, &x3v);
    ad1 x1 = ad1_const(x1v), x2 = ad1_const(x2v), x3 = ad1_const(x3v);
    ad1 c1 = ad1_const(iv_pt(1.0));

    ad1 opt1 = ad1_add(c1, t1);
    ad1 D3 = ad1_add(c1, ad1_mul(opt1, t2));
    ad1 t3 = ad1_div_pos(ad1_sub(c1, a4), ad1_mul(a4, D3));
    t3.v = iv_inter(t3.v, iv_t3_from_a4(v0, v1, v2));
    ad1 opt3 = ad1_add(c1, t3);
    ad1 t2t3 = ad1_mul(t2, t3);
    iv Z_v = iv_div_pos_den(iv_pt(1.0), v2);
    ad1 P = ad1_mul(ad1_add(t1, t3), ad1_add(c1, ad1_mul(t1, t3)));
    ad1 omt3 = ad1_sub(c1, t3);

    ad1 B_sub = ad1_mul(opt1, t2t3);
    ad1 two_a4_m1 = ad1_sub(ad1_mul(ad1_const(iv_pt(2.0)), a4), c1);
    ad1 B_over_Z = ad1_mul(two_a4_m1, ad1_add(omt3, B_sub));
    ad1 q1223 = ad1_add(c1, ad1_mul(t1, ad1_mul(t2, t2t3)));
    ad1 opt1_q = ad1_mul(opt1, q1223);
    ad1 M = ad1_add(c1, ad1_div_pos(ad1_mul(ad1_mul(t1, t2), B_over_Z), opt1_q));
    iv M_num_v = iv_add(iv_mul(opt3.v, opt1_q.v),
                 iv_add(iv_mul(iv_sqr(opt1.v), t2t3.v),
                        iv_mul(iv_mul(t1.v, t2.v), iv_sqr(omt3.v))));
    M.v = iv_inter(M.v, iv_div_pos_den(M_num_v, iv_mul(Z_v, opt1_q.v)));

    ad1 gam = ad1_div_pos(ad1_mul(ad1_mul(t1, opt3), B_over_Z), P);
    ad1 C3_base = ad1_div_pos(ad1_sub(c1, gam), opt1);
    iv C3_num_v = iv_mul(t3.v, iv_add(iv_mul(opt3.v, opt1_q.v), iv_mul(t2.v, P.v)));
    C3_base.v = iv_inter(C3_base.v, iv_div_pos_den(C3_num_v, iv_mul(Z_v, P.v)));

    ad1 r1 = ad1_r1(d, v0, t3);
    ad1 r2 = ad1_r2(d, v0, t3);
    ad1 C1 = ad1_pospow_r(ad1_mul(r1, M));
    ad1 C2 = ad1_pospow_r(ad1_mul(r2, M));
    ad1 C3 = ad1_pospow_r(C3_base);
    ad1 t3r = ad1_pospow_r(t3);

    ad1 t1x1 = ad1_mul(t1, x1);
    ad1 t2x2 = ad1_mul(t2, x2);
    ad1 t1t2x1 = ad1_mul(t2, t1x1);
    ad1 x3pu = ad1_add(x3, t2x2);

    ad1 u12 = ad1_add(x2, t1x1);
    ad1 ax1p = ad1_const(iv_abspow_p0(x1v));
    ad1 ax2p = ad1_const(iv_abspow_p0(x2v));
    ad1 ax3p = ad1_const(iv_abspow_p0(x3v));
    ad1 Q12 = ad1_mul(t2, ad1_sub(
        ad1_add(ad1_mul(t1, ax1p), ax2p),
        ad1_mul(C3, ad1_abspow_p0(u12))));
    ad1 Q34 = ad1_sub(
        ad1_add(ad1_mul(t3r, ad1_abspow_p0(ad1_add(x3pu, t1t2x1))), ax3p),
        ad1_add(ad1_mul(ad1_mul(t3r, C1), ad1_abspow_p0(x3pu)),
                ad1_mul(C2, ad1_abspow_p0(ad1_add(x3, t1t2x1)))));
    return ad1_add(Q12, Q34).g;
}

/* ============================================================================
 * Multi-threaded Branch-and-Bound Engine
 * ============================================================================ */
typedef struct {
    int mode; /* 0 = bulk (Phi), 1 = slab (Psi = Phi/t1) */
    int face; /* 0: x1=1, 1: x2=1, 2: x3=1 */
    double lo[5], hi[5];
} Task;

static Task *g_tasks = NULL;
static int g_ntasks = 0;
static uint64_t g_diag_cap = 0;
static int g_next_task = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

typedef struct {
    uint64_t boxes;
    uint64_t pruned_val;
    uint64_t pruned_cf;
    uint64_t pruned_mono;
    uint64_t pruned_B;
    uint64_t pruned_C;
    uint64_t failed;
    uint64_t tasks_done;
    int max_depth;
} Stats;

typedef struct {
    double lo[5], hi[5];
    int depth;
} Box;

static void get_x_ivs(int face, iv v3, iv v4, iv *x1, iv *x2, iv *x3) {
    if (face == 0)      { *x1 = iv_pt(1.0); *x2 = v3; *x3 = v4; }
    else if (face == 1) { *x1 = v3; *x2 = iv_pt(1.0); *x3 = v4; }
    else                { *x1 = v3; *x2 = v4; *x3 = iv_pt(1.0); }
}

static int stratumB_diag_domain_ok(iv t1, iv t2, iv del, iv v1, iv v2, iv c0_iv) {
    iv one = iv_pt(1.0);
    iv opt1 = iv_add(one, t1);
    iv D3 = iv_add(one, iv_mul(opt1, t2));
    iv a4 = iv_add(iv_pt(0.5), del);
    if (iv_lo(a4) <= 0.10 || iv_hi(a4) >= 0.90) return 0;
    iv t3 = iv_div_pos_den(iv_sub(iv_pt(0.5), del), iv_mul(a4, D3));
    if (iv_lo(t3) <= 0.02) return 0;
    iv s = iv_add(one, v2);
    if (iv_lo(s) <= 0.05) return 0;
    iv u1 = iv_div_pos_den(v1, iv_mul(opt1, s));
    if (iv_lo(u1) <= -0.95 || iv_hi(iv_mul(t1, u1)) >= 0.95) return 0;
    iv w_iv = iv_sub(iv_mul(c0_iv, v2), iv_mul(iv_pt(4.0), del));
    iv Z = iv_div_pos_den(one, a4);
    iv y = iv_add(w_iv, iv_mul(iv_mul(iv_mul(iv_pt(2.0), del), Z),
                               iv_sub(iv_mul(iv_pt(2.0), del), iv_mul(c0_iv, v2))));
    if (iv_lo(y) <= -0.92) return 0;
    iv t1pt3 = iv_add(t1, t3);
    iv opt1t3 = iv_add(one, iv_mul(t1, t3));
    iv P = iv_mul(t1pt3, opt1t3);
    iv mu1 = iv_div_pos_den(one, opt1t3);
    iv ommu1 = iv_div_pos_den(iv_mul(t1, t3), opt1t3);
    iv mu2 = iv_div_pos_den(t1, t1pt3);
    iv ommu2 = iv_div_pos_den(t3, t1pt3);
    iv m1 = iv_add(one, iv_mul(mu1, y));
    iv m2 = iv_add(one, iv_mul(mu2, y));
    if (iv_lo(m1) <= 0.05 || iv_lo(m2) <= 0.05) return 0;
    if (iv_lo(iv_sub(one, iv_div_pos_den(iv_mul(mu1, y), m1))) <= 0.05) return 0;
    if (iv_lo(iv_add(one, iv_div_pos_den(iv_mul(ommu1, y), m1))) <= 0.05) return 0;
    if (iv_lo(iv_sub(one, iv_div_pos_den(iv_mul(mu2, y), m2))) <= 0.05) return 0;
    if (iv_lo(iv_add(one, iv_div_pos_den(iv_mul(ommu2, y), m2))) <= 0.05) return 0;
    iv dm = iv_div_pos_den(iv_mul(iv_mul(t3, iv_sub(one, iv_sqr(t1))), y), P);
    if (iv_lo(iv_add(one, iv_div_pos_den(dm, m2))) <= 0.05) return 0;
    iv t1t2v1 = iv_mul(iv_mul(t1, t2), v1);
    iv D1t = iv_div_pos_den(iv_mul(t3, t1t2v1), opt1t3);
    iv D2t = iv_div_pos_den(iv_mul(t3, t1t2v1), t1pt3);
    if (iv_lo(iv_sub(one, iv_div_pos_den(D1t, m1))) <= 0.05) return 0;
    if (iv_lo(iv_add(one, iv_div_pos_den(D2t, m2))) <= 0.05) return 0;
    iv opt3 = iv_add(one, t3);
    iv opt1t2t3 = iv_mul(iv_mul(opt1, t2), t3);
    iv B_tilde = iv_mul(iv_mul(iv_pt(2.0), Z), iv_add(iv_sub(one, t3), opt1t2t3));
    iv q1223 = iv_add(one, iv_mul(iv_mul(t1, iv_sqr(t2)), t3));
    iv M_tilde = iv_div_pos_den(iv_mul(t2, B_tilde), iv_mul(iv_mul(Z, opt1), q1223));
    iv g_tilde = iv_div_pos_den(iv_mul(opt3, B_tilde), iv_mul(Z, P));
    iv t1del = iv_mul(t1, del);
    iv dM = iv_mul(t1del, M_tilde);
    iv gam = iv_mul(t1del, g_tilde);
    if (iv_lo(iv_add(one, dM)) <= 0.05 || iv_lo(iv_sub(one, gam)) <= 0.05) return 0;
    return 1;
}

static inline double baumann_pt_iv(iv x, iv g) {
    double lo = iv_lo(x), hi = iv_hi(x), gl = iv_lo(g), gh = iv_hi(g);
    double c;
    if (gl >= 0.0) c = lo;
    else if (gh <= 0.0) c = hi;
    else c = (gh * lo - gl * hi) / (gh - gl);
    if (!(c >= lo)) c = lo;
    if (!(c <= hi)) c = hi;
    return c;
}

/* Direct zero-cancellation value + 3D Baumann centered form + a4 monotonicity + 3D convexity/Taylor
 * in (v1, v2, del) with ZERO (t1, t2) gradient. Sound whenever stratumB_diag_domain_ok holds. */
static int check_stratumB_val_only(iv t1, iv t2, iv a4, iv x1, iv x2, iv x3) {
    int pos = (iv_lo(x1) > 0.02 && iv_lo(x2) > 0.02 && iv_lo(x3) > 0.02);
    int neg = (iv_hi(x1) < -0.02 && iv_hi(x2) < -0.02 && iv_hi(x3) < -0.02);
    if (!pos && !neg) return 0;
    if (neg) { x1 = iv_neg(x1); x2 = iv_neg(x2); x3 = iv_neg(x3); }
    iv del = iv_sub(a4, iv_pt(0.5));
    if (iv_mag(del) > 0.16) return 0;
    iv one = iv_pt(1.0);
    iv opt1 = iv_add(one, t1);
    iv v1 = iv_div_pos_den(iv_sub(x1, x2), x3);
    iv r_t1_lo = iv_div_pos_den(iv_pt(iv_lo(t1)), iv_add(one, iv_pt(iv_lo(t1))));
    iv r_t1_hi = iv_div_pos_den(iv_pt(iv_hi(t1)), iv_add(one, iv_pt(iv_hi(t1))));
    iv r_t1 = iv_make(iv_lo(r_t1_lo), iv_hi(r_t1_hi));
    iv v2 = iv_add(iv_div_pos_den(iv_sub(x2, x3), x3), iv_mul(r_t1, v1));
    iv u12 = iv_mul(opt1, t2);
    iv c0_iv = iv_div_pos_den(one, iv_add(one, iv_div_pos_den(one, u12)));
    if (!stratumB_diag_domain_ok(t1, t2, del, v1, v2, c0_iv)) return 0;
    iv rv = eval_Psi_stratumB_diag_val(t1, t2, del, v1, v2, c0_iv);
    return (iv_lo(rv) >= 0.0);
}

/* Sound lower bound on min_{x in [x.lo, x.hi]} (0.5*a*x^2 + b*x) for any a >= a_lo > 0. */
static inline iv quad_min_1d(double a_lo, iv b, iv x) {
    if (!(a_lo > 0.0)) return iv_pt(-1e30);
    double xl = iv_lo(x), xh = iv_hi(x), bl = iv_lo(b), bh = iv_hi(b);
    iv two_a = iv_mul(iv_pt(2.0), iv_pt(a_lo));
    if (xl >= 0.0) {
        if (bl >= 0.0) return iv_pt(0.0);
        return iv_neg(iv_div_pos_den(iv_sqr(iv_pt(bl)), two_a));
    }
    if (xh <= 0.0) {
        if (bh <= 0.0) return iv_pt(0.0);
        return iv_neg(iv_div_pos_den(iv_sqr(iv_pt(bh)), two_a));
    }
    return iv_neg(iv_div_pos_den(iv_sqr(b), two_a));
}

static int check_stratumB_direct(int face, iv t1, iv t2, iv a4, iv v3, iv v4,
                                 iv x1, iv x2, iv x3,
                                 int allow_hess, int mono_out[3], int *in_collar_out,
                                 double gmag_out[3], double *rpv_lo_out) {
    mono_out[0] = mono_out[1] = mono_out[2] = 0;
    *in_collar_out = 0;
    gmag_out[0] = gmag_out[1] = gmag_out[2] = 0.0;
    *rpv_lo_out = 1e9;
    int pos = (iv_lo(x1) > 0.02 && iv_lo(x2) > 0.02 && iv_lo(x3) > 0.02);
    int neg = (iv_hi(x1) < -0.02 && iv_hi(x2) < -0.02 && iv_hi(x3) < -0.02);
    if (!pos && !neg) return 0;
    if (neg) { x1 = iv_neg(x1); x2 = iv_neg(x2); x3 = iv_neg(x3); }
    iv del = iv_sub(a4, iv_pt(0.5));
    if (iv_mag(del) > 0.16) return 0;
    iv one = iv_pt(1.0);
    iv opt1 = iv_add(one, t1);
    iv v1 = iv_div_pos_den(iv_sub(x1, x2), x3);
    /* Exact dependency-free identity: (x2 + t1*x1)/((1+t1)*x3) - 1 = (x2 - x3)/x3 + (t1/(1+t1))*v1 */
    iv r_t1_lo = iv_div_pos_den(iv_pt(iv_lo(t1)), iv_add(one, iv_pt(iv_lo(t1))));
    iv r_t1_hi = iv_div_pos_den(iv_pt(iv_hi(t1)), iv_add(one, iv_pt(iv_hi(t1))));
    iv r_t1 = iv_make(iv_lo(r_t1_lo), iv_hi(r_t1_hi));
    iv v2 = iv_add(iv_div_pos_den(iv_sub(x2, x3), x3), iv_mul(r_t1, v1));
    iv u12 = iv_mul(opt1, t2);
    iv c0_iv = iv_div_pos_den(one, iv_add(one, iv_div_pos_den(one, u12)));
    if (!stratumB_diag_domain_ok(t1, t2, del, v1, v2, c0_iv)) return 0;
    if (iv_mag(v1) <= 0.20 && iv_lo(v2) >= -0.35 && iv_hi(v2) <= 0.22 && iv_mag(del) <= 0.04) *in_collar_out = 1;

    double t1m = 0.5 * (iv_lo(t1) + iv_hi(t1));
    double c0m = 0.5 * (iv_lo(c0_iv) + iv_hi(c0_iv));
    double beta = (iv_hi(t1) > 0.05 && iv_lo(t2) > 0.08) ? (0.85 * c0m * t1m / (0.12 + t1m)) : 0.0;

    /*  combined: ad3 gradient (~19.8 us, vs 14.8 us val-only) + exact chain-rule (v3,v4,a4) */
    iv c0mb = iv_sub(c0_iv, iv_pt(beta));
    ad3 rbg = eval_Psi_stratumB_diag_g(t1, t2, del, v1, v2, c0_iv, beta);
    if (iv_lo(rbg.v) >= 0.0) return 1;

    iv g0 = rbg.g[0];
    iv g1 = iv_add(rbg.g[1], iv_mul(c0mb, rbg.g[2]));
    iv g2 = iv_mul(iv_pt(-4.0), rbg.g[2]);

    /* Sound a4-monotonicity: del = a4 - 0.5, so dPsi/da4 = dPsi/ddel = g2 */
    if (iv_hi(a4) > iv_lo(a4)) {
        if (iv_lo(g2) > 0.0) mono_out[0] = 1;
        else if (iv_hi(g2) < 0.0) mono_out[0] = -1;
    }

    iv rpv;
    iv cf_b;
    double p1 = baumann_pt_iv(v1, g0);
    double p2 = baumann_pt_iv(v2, g1);
    double p3 = baumann_pt_iv(del, g2);
    iv v1p = iv_pt(p1), v2p = iv_pt(p2), delp = iv_pt(p3);
    iv dv1 = iv_sub(v1, v1p);
    iv dv2 = iv_sub(v2, v2p);
    iv ddel = iv_sub(del, delp);

    if (pos) {
        /* Exact chain rule with (t1, t2) fixed:
         * v1 = (x1 - x2)/x3, v2 = (r_t1*x1 + (1 - r_t1)*x2)/x3 - 1
         * dv1/dx1 = 1/x3, dv1/dx2 = -1/x3, dv1/dx3 = -v1/x3
         * dv2/dx1 = r_t1/x3, dv2/dx2 = (1-r_t1)/x3, dv2/dx3 = -(1+v2)/x3 */
        iv one_m_r = iv_sub(one, r_t1);
        iv gx1 = iv_div_pos_den(iv_add(g0, iv_mul(r_t1, g1)), x3);
        iv gx2 = iv_div_pos_den(iv_sub(iv_mul(one_m_r, g1), g0), x3);
        iv gx3 = iv_div_pos_den(iv_neg(iv_add(iv_mul(v1, g0), iv_mul(iv_add(one, v2), g1))), x3);
        iv gv3, gv4;
        if (face == 0)      { gv3 = gx2; gv4 = gx3; }
        else if (face == 1) { gv3 = gx1; gv4 = gx3; }
        else                { gv3 = gx1; gv4 = gx2; }

        gmag_out[0] = iv_mag(g2);
        gmag_out[1] = iv_mag(gv3);
        gmag_out[2] = iv_mag(gv4);

        if (iv_hi(v3) > iv_lo(v3)) {
            if (iv_lo(gv3) > 0.0) mono_out[1] = 1;
            else if (iv_hi(gv3) < 0.0) mono_out[1] = -1;
        }
        if (iv_hi(v4) > iv_lo(v4)) {
            if (iv_lo(gv4) > 0.0) mono_out[2] = 1;
            else if (iv_hi(gv4) < 0.0) mono_out[2] = -1;
        }
        if (mono_out[0] || mono_out[1] || mono_out[2]) return 0;

        double pv3 = baumann_pt_iv(v3, gv3);
        double pv4 = baumann_pt_iv(v4, gv4);
        iv x1p, x2p, x3p;
        get_x_ivs(face, iv_pt(pv3), iv_pt(pv4), &x1p, &x2p, &x3p);
        iv v1xp = iv_div_pos_den(iv_sub(x1p, x2p), x3p);
        iv v2xp = iv_add(iv_div_pos_den(iv_sub(x2p, x3p), x3p), iv_mul(r_t1, v1xp));
        rpv = eval_Psi_stratumB_diag_val(t1, t2, delp, v1xp, v2xp, c0_iv);
        *rpv_lo_out = iv_lo(rpv);
        cf_b = iv_add(rpv, iv_add(iv_mul(gv3, iv_sub(v3, iv_pt(pv3))),
                           iv_add(iv_mul(gv4, iv_sub(v4, iv_pt(pv4))),
                                  iv_mul(g2, ddel))));
        if (iv_lo(cf_b) >= 0.0) return 1;
    } else {
        if (mono_out[0]) return 0;
        rpv = eval_Psi_stratumB_diag_val(t1, t2, delp, v1p, v2p, c0_iv);
        *rpv_lo_out = iv_lo(rpv);
        cf_b = iv_add(rpv, iv_add(iv_mul(g0, dv1), iv_add(iv_mul(g1, dv2), iv_mul(g2, ddel))));
        if (iv_lo(cf_b) >= 0.0) return 1;
    }

    if (!allow_hess) return 0;
    if (allow_hess == 2 && !(iv_lo(rpv) < 0.002 || (iv_hi(rpv) > 0.0 && iv_lo(cf_b) > -0.15 * iv_hi(rpv)))) return 0;

    /* 2nd-order 3D Hessian convexity / Newton supporting hyperplane */
    ad2 rb = eval_Psi_stratumB_diag_b(t1, t2, del, v1, v2, c0_iv, beta);
    ad3 rpg = eval_Psi_stratumB_diag_g(t1, t2, delp, v1p, v2p, c0_iv, beta);
    iv gp0 = rpg.g[0];
    iv gp1 = iv_add(rpg.g[1], iv_mul(c0mb, rpg.g[2]));
    iv gp2 = iv_mul(iv_pt(-4.0), rpg.g[2]);
    iv cf3_lin = iv_add(rpg.v, iv_add(iv_mul(gp0, dv1), iv_add(iv_mul(gp1, dv2), iv_mul(gp2, ddel))));
    if (iv_is_posdef(3, rb.h)) {
        if (iv_lo(cf3_lin) >= 0.0) return 1;
        /* One constrained Newton step from (p1, p2, p3) using rb.h midpoint */
        double A[3][4];
        for (int i = 0; i < 3; ++i) {
            for (int j = 0; j < 3; ++j) A[i][j] = 0.5 * (iv_lo(rb.h[i][j]) + iv_hi(rb.h[i][j]));
            A[i][3] = -0.5 * (iv_lo(rpg.g[i]) + iv_hi(rpg.g[i]));
        }
        int ok_sol = 1;
        for (int k = 0; k < 3; ++k) {
            double piv = A[k][k];
            if (!(fabs(piv) > 1e-12)) { ok_sol = 0; break; }
            for (int j = k; j < 4; ++j) A[k][j] /= piv;
            for (int i = 0; i < 3; ++i) if (i != k) {
                double f = A[i][k];
                for (int j = k; j < 4; ++j) A[i][j] -= f * A[k][j];
            }
        }
        if (ok_sol) {
            double q1 = p1 + A[0][3];
            double q2 = p2 + A[1][3];
            double q3 = p3 + 0.25 * ((c0m - beta) * A[1][3] - A[2][3]);
            if (!(q1 >= iv_lo(v1))) q1 = iv_lo(v1); if (!(q1 <= iv_hi(v1))) q1 = iv_hi(v1);
            if (!(q2 >= iv_lo(v2))) q2 = iv_lo(v2); if (!(q2 <= iv_hi(v2))) q2 = iv_hi(v2);
            if (!(q3 >= iv_lo(del))) q3 = iv_lo(del); if (!(q3 <= iv_hi(del))) q3 = iv_hi(del);
            ad3 rqg = eval_Psi_stratumB_diag_g(t1, t2, iv_pt(q3), iv_pt(q1), iv_pt(q2), c0_iv, beta);
            iv gq0 = rqg.g[0];
            iv gq1 = iv_add(rqg.g[1], iv_mul(c0mb, rqg.g[2]));
            iv gq2 = iv_mul(iv_pt(-4.0), rqg.g[2]);
            iv cf_opt = iv_add(rqg.v, iv_add(iv_mul(gq0, iv_sub(v1, iv_pt(q1))),
                                      iv_add(iv_mul(gq1, iv_sub(v2, iv_pt(q2))),
                                             iv_mul(gq2, iv_sub(del, iv_pt(q3))))));
            if (iv_lo(cf_opt) >= 0.0) return 1;
        }
    } else {
        iv dw = iv_sub(iv_mul(c0mb, dv2), iv_mul(iv_pt(4.0), ddel));
        iv lin_w = iv_add(rpg.v, iv_add(iv_mul(rpg.g[0], dv1), iv_add(iv_mul(rpg.g[1], dv2), iv_mul(rpg.g[2], dw))));
        iv q = iv_add(iv_add(iv_mul(rb.h[0][0], iv_sqr(dv1)), iv_mul(rb.h[1][1], iv_sqr(dv2))),
               iv_add(iv_mul(rb.h[2][2], iv_sqr(dw)),
               iv_mul(iv_pt(2.0), iv_add(iv_mul(rb.h[0][1], iv_mul(dv1, dv2)),
                                  iv_add(iv_mul(rb.h[0][2], iv_mul(dv1, dw)),
                                         iv_mul(rb.h[1][2], iv_mul(dv2, dw)))))));
        if (iv_lo(iv_add(lin_w, iv_mul(iv_pt(0.5), q))) >= 0.0) return 1;
        /* Sound double square-completion in (dv1, dwt) whenever H00 > 0 and H22 > 0:
         * handles small-t2 valley where H11 = O(t2^2) straddles 0 due to IA width */
        double h00_lo = iv_lo(rb.h[0][0]), h22_lo = iv_lo(rb.h[2][2]);
        if (h00_lo > 0.0 && h22_lo > 0.0) {
            iv b0 = iv_add(rpg.g[0], iv_mul(rb.h[0][1], dv2));
            iv bw = iv_add(rpg.g[2], iv_add(iv_mul(rb.h[0][2], dv1), iv_mul(rb.h[1][2], dv2)));
            iv m0 = quad_min_1d(h00_lo, b0, dv1);
            iv mw = quad_min_1d(h22_lo, bw, dw);
            iv v2t = iv_add(iv_mul(rpg.g[1], dv2), iv_mul(iv_pt(0.5), iv_mul(rb.h[1][1], iv_sqr(dv2))));
            if (iv_lo(iv_add(rpg.v, iv_add(v2t, iv_add(m0, mw)))) >= 0.0) return 1;
            /* Refine expansion point onto the w-valley (q1 near 0, q2 Baumann, q3 1-step Newton in w) */
            double q1 = 0.0;
            if (q1 < iv_lo(v1)) q1 = iv_lo(v1); if (q1 > iv_hi(v1)) q1 = iv_hi(v1);
            double q2 = baumann_pt_iv(v2, iv_add(rpg.g[1], iv_mul(c0mb, rpg.g[2])));
            double q3 = 0.25 * (c0m - beta) * q2;
            if (q3 < iv_lo(del)) q3 = iv_lo(del); if (q3 > iv_hi(del)) q3 = iv_hi(del);
            ad3 rqg = eval_Psi_stratumB_diag_g(t1, t2, iv_pt(q3), iv_pt(q1), iv_pt(q2), c0_iv, beta);
            double h22m = 0.5 * (iv_lo(rb.h[2][2]) + iv_hi(rb.h[2][2]));
            double gw_m = 0.5 * (iv_lo(rqg.g[2]) + iv_hi(rqg.g[2]));
            double q3n = q3 + 0.25 * gw_m / h22m;
            if (q3n < iv_lo(del)) q3n = iv_lo(del); if (q3n > iv_hi(del)) q3n = iv_hi(del);
            if (fabs(q3n - q3) > 1e-12) {
                q3 = q3n;
                rqg = eval_Psi_stratumB_diag_g(t1, t2, iv_pt(q3), iv_pt(q1), iv_pt(q2), c0_iv, beta);
            }
            iv qdv1 = iv_sub(v1, iv_pt(q1));
            iv qdv2 = iv_sub(v2, iv_pt(q2));
            iv qddel = iv_sub(del, iv_pt(q3));
            iv qdw = iv_sub(iv_mul(c0mb, qdv2), iv_mul(iv_pt(4.0), qddel));
            iv qb0 = iv_add(rqg.g[0], iv_mul(rb.h[0][1], qdv2));
            iv qbw = iv_add(rqg.g[2], iv_add(iv_mul(rb.h[0][2], qdv1), iv_mul(rb.h[1][2], qdv2)));
            iv qm0 = quad_min_1d(h00_lo, qb0, qdv1);
            iv qmw = quad_min_1d(h22_lo, qbw, qdw);
            iv qv2t = iv_add(iv_mul(rqg.g[1], qdv2), iv_mul(iv_pt(0.5), iv_mul(rb.h[1][1], iv_sqr(qdv2))));
            if (iv_lo(iv_add(rqg.v, iv_add(qv2t, iv_add(qm0, qmw)))) >= 0.0) return 1;
        }
    }
    return 0;
}

static int check_stratumB_a4(int use_phi, iv t1, iv t2, iv a4, iv x1, iv x2, iv x3, int depth, int allow_quad) {
    int pos = (iv_lo(x1) > 0.35 && iv_lo(x2) > 0.35 && iv_lo(x3) > 0.35);
    int neg = (iv_hi(x1) < -0.35 && iv_hi(x2) < -0.35 && iv_hi(x3) < -0.35);
    if (!pos && !neg) return 0;
    if (neg) { x1 = iv_neg(x1); x2 = iv_neg(x2); x3 = iv_neg(x3); }
    iv del = iv_sub(a4, iv_pt(0.5));
    if (iv_mag(del) > (allow_quad ? 0.08 : 0.02)) return 0;
    iv one = iv_pt(1.0);
    iv opt1 = iv_add(one, t1);
    iv v1 = iv_div_pos_den(iv_sub(x1, x2), x3);
    /* Exact dependency-free identity: (x2 + t1*x1)/((1+t1)*x3) - 1 = (x2 - x3)/x3 + (t1/(1+t1))*v1 */
    iv r_t1_lo = iv_div_pos_den(iv_pt(iv_lo(t1)), iv_add(one, iv_pt(iv_lo(t1))));
    iv r_t1_hi = iv_div_pos_den(iv_pt(iv_hi(t1)), iv_add(one, iv_pt(iv_hi(t1))));
    iv r_t1 = iv_make(iv_lo(r_t1_lo), iv_hi(r_t1_hi));
    iv v2 = iv_add(iv_div_pos_den(iv_sub(x2, x3), x3), iv_mul(r_t1, v1));
    if (!allow_quad) {
        if (iv_mag(v1) > 0.15 || iv_mag(v2) > 0.15) return 0;
    } else {
        if (iv_mag(v1) > 0.22 || iv_lo(v2) < -0.22 || iv_hi(v2) > 1.50) return 0;
    }
    (void)use_phi; /* Phi = t1 * Psi with t1 > 0, so Psi >= 0 implies Phi >= 0 */
    if (iv_lo(del) < 0.0 && iv_hi(del) > 0.0) {
        iv dl = iv_make(iv_lo(del), 0.0), dh = iv_make(0.0, iv_hi(del));
        return check_stratumB_slab_del(t1, t2, dl, v1, v2, depth, allow_quad) && check_stratumB_slab_del(t1, t2, dh, v1, v2, depth, allow_quad);
    }
    return check_stratumB_slab_del(t1, t2, del, v1, v2, depth, allow_quad);
}

static void solve_task(const Task *tsk, Stats *st) {
    static const int MAX_STACK = 2048;
    Box *stack = (Box *)malloc(sizeof(Box) * MAX_STACK);
    if (!stack) abort();
    int sp = 0;
    for (int i = 0; i < 5; ++i) { stack[0].lo[i] = tsk->lo[i]; stack[0].hi[i] = tsk->hi[i]; }
    stack[0].depth = 0;
    sp = 1;

    uint64_t tboxes = 0;
    while (sp > 0) {
        if (g_diag_cap > 0 && ++tboxes > g_diag_cap) {
            Box tb = stack[sp - 1];
            fprintf(stderr, "HOT mode=%d f=%d task=[%.2f,%.2f][%.2f,%.2f][%.2f,%.2f][%.1f,%.1f][%.1f,%.1f] box_d=%d t1=[%.4f,%.4f] t2=[%.4f,%.4f] a4=[%.5f,%.5f] v3=[%.4f,%.4f] v4=[%.4f,%.4f]\n",
                tsk->mode, tsk->face,
                tsk->lo[0], tsk->hi[0], tsk->lo[1], tsk->hi[1], tsk->lo[2], tsk->hi[2],
                tsk->lo[3], tsk->hi[3], tsk->lo[4], tsk->hi[4],
                tb.depth, tb.lo[0], tb.hi[0], tb.lo[1], tb.hi[1], tb.lo[2], tb.hi[2],
                tb.lo[3], tb.hi[3], tb.lo[4], tb.hi[4]);
            st->failed++;
            break;
        }
        Box b = stack[--sp];
        st->boxes++;
        if (b.depth > st->max_depth) st->max_depth = b.depth;

        iv v[5];
        for (int i = 0; i < 5; ++i) v[i] = iv_make(b.lo[i], b.hi[i]);
        /* Sound domain clipping: t3 in [T3_MIN, 1.0] => a4 in [a4_min(t1,t2), a4_max(t1,t2)] */
        {
            iv d3_iv = iv_add(iv_pt(1.0), iv_mul(iv_add(iv_pt(1.0), v[0]), v[1]));
            double a4_min = iv_lo(iv_div_pos_den(iv_pt(1.0), iv_add(iv_pt(1.0), iv_pt(iv_hi(d3_iv)))));
            double a4_max = iv_hi(iv_div_pos_den(iv_pt(1.0), iv_add(iv_pt(1.0), iv_mul(iv_pt(T3_MIN), iv_pt(iv_lo(d3_iv))))));
            if (b.lo[2] < a4_min) b.lo[2] = a4_min;
            if (b.hi[2] > a4_max) b.hi[2] = a4_max;
            if (b.lo[2] > b.hi[2]) {
                st->pruned_val++;
                continue;
            }
            v[2] = iv_make(b.lo[2], b.hi[2]);
        }
        iv t3_iv = iv_t3_from_a4(v[0], v[1], v[2]);
        if (iv_hi(t3_iv) < T3_MIN || iv_lo(t3_iv) > 1.0) {
            st->pruned_val++;
            continue;
        }
        iv x1, x2, x3;
        get_x_ivs(tsk->face, v[3], v[4], &x1, &x2, &x3);

        if (tsk->mode == 0 && inside_stratumC(v[0], v[1], v[2], t3_iv, x1, x2, x3)) {
            st->pruned_C++;
            continue;
        }

        int b_mono[3] = {0, 0, 0}, in_B_collar = 0, did_Bdir_nohess = 0;
        double b_gmag[3] = {0.0, 0.0, 0.0}, rpv_lo = 1e9;
        int same_sign_B = ((iv_lo(x1) > 0.02 && iv_lo(x2) > 0.02 && iv_lo(x3) > 0.02) ||
                           (iv_hi(x1) < -0.02 && iv_hi(x2) < -0.02 && iv_hi(x3) < -0.02));
        if (tsk->mode == 0 && b.lo[2] < 0.62 && b.hi[2] > 0.38 && same_sign_B &&
            (b.hi[0] - b.lo[0]) <= 0.25 && (b.hi[1] - b.lo[1]) <= 0.25) {
            did_Bdir_nohess = 1;
            if (check_stratumB_direct(tsk->face, v[0], v[1], v[2], v[3], v[4], x1, x2, x3, 2, b_mono, &in_B_collar, b_gmag, &rpv_lo)) {
                st->pruned_B++;
                continue;
            }
            /* Domain-invariant monotonicity reduction: t3 is strictly decreasing in (t1,t2,a4),
             * so pushing a4 down (hi=lo) preserves t3 in [T3_MIN,1] iff iv_hi(t3_iv) <= 1.0,
             * and pushing a4 up (lo=hi) preserves t3 in [T3_MIN,1] iff iv_lo(t3_iv) >= T3_MIN. */
            int red_b = 0;
            if (b_mono[0] > 0 && b.hi[2] > b.lo[2] && iv_hi(t3_iv) <= 1.0)    { b.hi[2] = b.lo[2]; red_b = 1; }
            else if (b_mono[0] < 0 && b.hi[2] > b.lo[2] && iv_lo(t3_iv) >= T3_MIN) { b.lo[2] = b.hi[2]; red_b = 1; }
            if (b_mono[1] != 0 && b.hi[3] > b.lo[3]) { if (b_mono[1] > 0) b.hi[3] = b.lo[3]; else b.lo[3] = b.hi[3]; red_b = 1; }
            if (b_mono[2] != 0 && b.hi[4] > b.lo[4]) { if (b_mono[2] > 0) b.hi[4] = b.lo[4]; else b.lo[4] = b.hi[4]; red_b = 1; }
            if (red_b) {
                st->pruned_mono++;
                if (sp >= MAX_STACK) abort();
                stack[sp++] = b;
                continue;
            }
            /* Fast bypass: inside Stratum B collar, skip expensive 5D eval_Psi_ad5 + Hansen and split directly */
            if (in_B_collar && rpv_lo > 0.0 && (b_gmag[0] > 0.0 || b_gmag[1] > 0.0 || b_gmag[2] > 0.0)) {
                if (rpv_lo < 1.5e-3 && b.lo[2] <= 0.501 && b.hi[2] >= 0.499 && check_stratumB_a4(0, v[0], v[1], v[2], x1, x2, x3, b.depth, 1)) {
                    st->pruned_B++;
                    continue;
                }
                if (b.depth >= 60) { st->failed++; continue; }
                int best_i = -1;
                double best_s = -1.0;
                double sc_b[5];
                double gscale = b_gmag[0];
                if (b_gmag[1] > gscale) gscale = b_gmag[1];
                if (b_gmag[2] > gscale) gscale = b_gmag[2];
                sc_b[0] = ((b.hi[0] - b.lo[0]) > 0.05 * (1.0 + b.lo[0])) ? (b.hi[0] - b.lo[0]) * 0.5 : (b.hi[0] - b.lo[0]) * 0.02 * gscale;
                sc_b[1] = ((b.hi[1] - b.lo[1]) > 0.04 * (1.0 + b.lo[1])) ? (b.hi[1] - b.lo[1]) * 0.5 : (b.hi[1] - b.lo[1]) * 0.08 * gscale;
                sc_b[2] = (b.hi[2] - b.lo[2]) * b_gmag[0];
                sc_b[3] = (b.hi[3] - b.lo[3]) * b_gmag[1];
                sc_b[4] = (b.hi[4] - b.lo[4]) * b_gmag[2];
                for (int i = 0; i < 5; ++i) {
                    if (b.hi[i] <= b.lo[i]) continue;
                    if (sc_b[i] > best_s) { best_s = sc_b[i]; best_i = i; }
                }
                if (best_i < 0) { st->failed++; continue; }
                double m = 0.5 * (b.lo[best_i] + b.hi[best_i]);
                if (m <= b.lo[best_i] || m >= b.hi[best_i]) { st->failed++; continue; }
                if (sp + 2 > MAX_STACK) abort();
                Box b1 = b, b2 = b;
                b1.hi[best_i] = m; b1.depth = b.depth + 1;
                b2.lo[best_i] = m; b2.depth = b.depth + 1;
                stack[sp++] = b2;
                stack[sp++] = b1;
                continue;
            }
        }

        int use_phi = (tsk->mode == 0 && b.lo[0] >= 0.35 && b.lo[1] >= 0.06); /* Phi = t1*Psi: 3.7x faster & tighter when t1>=0.35, t2>=0.06 */
        ad5 res = use_phi ? eval_Phi_ad5(tsk->face, v[0], v[1], v[2], v[3], v[4])
                          : eval_Psi_ad5(tsk->face, v[0], v[1], v[2], v[3], v[4]);
        if (iv_lo(res.v) >= 0.0) {
            st->pruned_val++;
            continue;
        }
        /* Baumann optimal centered form */
        iv miv[5];
        for (int i = 0; i < 5; ++i) {
            double gl = iv_lo(res.g[i]), gh = iv_hi(res.g[i]);
            double c;
            if (gl >= 0.0) c = b.lo[i];
            else if (gh <= 0.0) c = b.hi[i];
            else c = (gh * b.lo[i] - gl * b.hi[i]) / (gh - gl);
            if (!(c >= b.lo[i])) c = b.lo[i];
            if (!(c <= b.hi[i])) c = b.hi[i];
            miv[i] = iv_pt(c);
        }
        iv mt3 = iv_t3_from_a4(miv[0], miv[1], miv[2]);
        iv mx1, mx2, mx3;
        get_x_ivs(tsk->face, miv[3], miv[4], &mx1, &mx2, &mx3);
        iv mv = use_phi ? eval_Phi_iv(miv[0], miv[1], mt3, mx1, mx2, mx3)
                        : eval_Psi_iv(miv[0], miv[1], mt3, mx1, mx2, mx3);
        iv cf = mv;
        for (int i = 0; i < 5; ++i) {
            iv dx = iv_sub(v[i], miv[i]);
            cf = iv_add(cf, iv_mul(res.g[i], dx));
        }
        if (iv_lo(cf) >= 0.0) {
            st->pruned_cf++;
            continue;
        }
        /* Domain-invariant monotonicity reduction:
         * Since t3(t1,t2,a4) is strictly decreasing in each of (t1,t2,a4),
         * pushing any subset of i in {0,1,2} down (hi=lo) preserves Omega = {T3_MIN <= t3 <= 1}
         * iff iv_hi(t3_iv) <= 1.0, and pushing up (lo=hi) preserves Omega iff iv_lo(t3_iv) >= T3_MIN.
         * (If both hold, the entire box lies in Omega; coordinates i in {3,4} do not affect t3.) */
        int allow_down = (iv_hi(t3_iv) <= 1.0);
        int allow_up   = (iv_lo(t3_iv) >= T3_MIN);
        int reduced = 0;
        for (int i = 0; i < 5; ++i) {
            if (b.hi[i] > b.lo[i]) {
                if (iv_lo(res.g[i]) > 0.0 && (i >= 3 || allow_down)) { b.hi[i] = b.lo[i]; reduced = 1; }
                else if (iv_hi(res.g[i]) < 0.0 && (i >= 3 || allow_up)) { b.lo[i] = b.hi[i]; reduced = 1; }
            }
        }
        if (reduced) {
            st->pruned_mono++;
            if (sp >= MAX_STACK) abort();
            stack[sp++] = b;
            continue;
        }
        /* Stratum B direct zero-cancellation value + 3D Baumann + a4-monotonicity + 3D convexity/Taylor */
        int near_B_bulk = (tsk->mode == 0 && b.lo[2] < 0.66 && b.hi[2] > 0.34 && iv_lo(mv) < 0.15 && same_sign_B);
        int called_Bdir = ((tsk->mode == 1 && b.lo[2] < 0.66 && b.hi[2] > 0.34 && iv_lo(mv) < 0.05) || near_B_bulk || (tsk->mode == 0 && b.lo[2] < 0.54 && b.hi[2] > 0.46 && iv_lo(mv) < 0.003));
        int allow_hess = (tsk->mode == 1 || (iv_lo(mv) < 0.015 && (b.hi[0] - b.lo[0]) <= 0.12 && (b.hi[1] - b.lo[1]) <= 0.12));
        if (called_Bdir && !did_Bdir_nohess) {
            if (check_stratumB_direct(tsk->face, v[0], v[1], v[2], v[3], v[4], x1, x2, x3, allow_hess, b_mono, &in_B_collar, b_gmag, &rpv_lo)) {
                st->pruned_B++;
                continue;
            }
            int red_b = 0;
            if (b_mono[0] > 0 && b.hi[2] > b.lo[2] && allow_down)    { b.hi[2] = b.lo[2]; red_b = 1; }
            else if (b_mono[0] < 0 && b.hi[2] > b.lo[2] && allow_up) { b.lo[2] = b.hi[2]; red_b = 1; }
            if (b_mono[1] != 0 && b.hi[3] > b.lo[3]) { if (b_mono[1] > 0) b.hi[3] = b.lo[3]; else b.lo[3] = b.hi[3]; red_b = 1; }
            if (b_mono[2] != 0 && b.hi[4] > b.lo[4]) { if (b_mono[2] > 0) b.hi[4] = b.lo[4]; else b.lo[4] = b.hi[4]; red_b = 1; }
            if (red_b) {
                st->pruned_mono++;
                if (sp >= MAX_STACK) abort();
                stack[sp++] = b;
                continue;
            }
        }
        int try_Ba4 = (iv_lo(mv) < 5e-3) || (!called_Bdir && iv_lo(mv) < 5e-2) || (b.lo[2] < 0.5 && b.hi[2] > 0.5 && iv_lo(mv) < 5e-2);
        if (try_Ba4 && check_stratumB_a4(use_phi, v[0], v[1], v[2], x1, x2, x3, b.depth, iv_lo(mv) < 5e-3)) {
            st->pruned_B++;
            continue;
        }
        /* Hansen sequential centered form when close to pruning */
        if (iv_lo(mv) > 0.0 && iv_lo(cf) > -0.35 * iv_hi(mv)) {
            int perm[5], na = 0;
            double sc[5];
            for (int i = 0; i < 5; ++i) {
                if (b.hi[i] > b.lo[i]) {
                    perm[na] = i;
                    sc[i] = (b.hi[i] - b.lo[i]) * iv_mag(res.g[i]);
                    na++;
                }
            }
            for (int a = 0; a < na; ++a)
                for (int c_idx = a + 1; c_idx < na; ++c_idx)
                    if (sc[perm[c_idx]] < sc[perm[a]]) {
                        int tmp = perm[a]; perm[a] = perm[c_idx]; perm[c_idx] = tmp;
                    }
            iv cur[5];
            for (int i = 0; i < 5; ++i) cur[i] = v[i];
            iv hcf = mv;
            int coeffs_valid = 0;
            iv c_t3r = iv_pt(0.0), c_C1 = iv_pt(0.0), c_C2 = iv_pt(0.0), c_C3 = iv_pt(0.0);
            for (int k = 0; k < na; ++k) {
                int d = perm[k];
                iv gd;
                if (k == 0) gd = res.g[d];
                else if (use_phi) {
                    if (d >= 3) {
                        if (!coeffs_valid) {
                            eval_Phi_coeffs_iv(cur[0], cur[1], cur[2], &c_t3r, &c_C1, &c_C2, &c_C3);
                            coeffs_valid = 1;
                        }
                        gd = eval_Phi_dx(tsk->face, d, cur[0], cur[1], c_t3r, c_C1, c_C2, c_C3, cur[3], cur[4]);
                    } else {
                        gd = eval_Phi_ad1(tsk->face, d, cur[0], cur[1], cur[2], cur[3], cur[4]);
                    }
                } else {
                    ad5 hr = eval_Psi_ad5(tsk->face, cur[0], cur[1], cur[2], cur[3], cur[4]);
                    gd = hr.g[d];
                }
                hcf = iv_add(hcf, iv_mul(gd, iv_sub(v[d], miv[d])));
                if (iv_lo(hcf) < 0.0) break;
                cur[d] = miv[d];
                if (d < 3) coeffs_valid = 0;
            }
            if (iv_lo(hcf) >= 0.0) {
                st->pruned_cf++;
                continue;
            }
        }
        if (b.depth >= 60) {
            st->failed++;
            continue;
        }
        int best_i = -1;
        double best_s = -1.0;
        for (int i = 0; i < 5; ++i) {
            double w = b.hi[i] - b.lo[i];
            if (w <= 0.0) continue;
            double s = w * iv_mag(res.g[i]);
            if (in_B_collar) {
                if (i == 1 && w <= 0.04 * (1.0 + b.lo[1])) s *= 0.05;
                if (i == 0 && w <= 0.04 * (1.0 + b.lo[0])) s *= 0.05;
            }
            if (s > best_s) { best_s = s; best_i = i; }
        }
        if (best_i < 0) { st->failed++; continue; }
        double m = 0.5 * (b.lo[best_i] + b.hi[best_i]);
        if (m <= b.lo[best_i] || m >= b.hi[best_i]) { st->failed++; continue; }
        if (sp + 2 > MAX_STACK) abort();
        Box b1 = b, b2 = b;
        b1.hi[best_i] = m; b1.depth = b.depth + 1;
        b2.lo[best_i] = m; b2.depth = b.depth + 1;
        stack[sp++] = b2;
        stack[sp++] = b1;
    }
    free(stack);
}

static void *worker_fn(void *arg) {
    Stats *st = (Stats *)arg;
    memset(st, 0, sizeof(*st));
    ia_init_thread();
    for (;;) {
        pthread_mutex_lock(&g_mtx);
        int idx = g_next_task++;
        pthread_mutex_unlock(&g_mtx);
        if (idx >= g_ntasks) break;
        solve_task(&g_tasks[idx], st);
        st->tasks_done++;
    }
    return NULL;
}

static void add_grid_tasks_a4(int mode, int face,
                              const double *t1_g, int n1,
                              const double *t2_g, int n2,
                              const double *a4_g, int na4,
                              int nx) {
    double dx = 2.0 / nx;
    for (int i1 = 0; i1 < n1; ++i1)
    for (int i2 = 0; i2 < n2; ++i2) {
        iv t1_iv = iv_make(t1_g[i1], t1_g[i1+1]);
        iv t2_iv = iv_make(t2_g[i2], t2_g[i2+1]);
        iv d3_iv = iv_add(iv_pt(1.0), iv_mul(iv_add(iv_pt(1.0), t1_iv), t2_iv));
        iv a4_min_iv = iv_div_pos_den(iv_pt(1.0), iv_add(iv_pt(1.0), iv_pt(iv_hi(d3_iv))));
        iv a4_max_iv = iv_div_pos_den(iv_pt(1.0), iv_add(iv_pt(1.0), iv_mul(iv_pt(T3_MIN), iv_pt(iv_lo(d3_iv)))));
        double a4_min = iv_lo(a4_min_iv);
        double a4_max = iv_hi(a4_max_iv);
        for (int ia = 0; ia < na4; ++ia) {
            double lo = a4_g[ia] < a4_min ? a4_min : a4_g[ia];
            double hi = a4_g[ia+1] > a4_max ? a4_max : a4_g[ia+1];
            if (lo >= hi) continue;
            for (int ix = 0; ix < nx; ++ix)
            for (int iy = 0; iy < nx; ++iy) {
                double xlo = -1.0 + ix * dx, xhi = -1.0 + (ix + 1) * dx;
                double ylo = -1.0 + iy * dx, yhi = -1.0 + (iy + 1) * dx;
                /* Subdivide positive quadrant [0,1]^2 for Stratum-B-adjacent a4 to keep all 12 threads saturated */
                if (mode == 0 && lo < 0.56 && hi > 0.44 && xlo >= 0.0 && ylo >= 0.0) {
                    const double qg[4] = { 0.0, 0.5, 0.75, 1.0 };
                    for (int qx = 0; qx < 3; ++qx)
                    for (int qy = 0; qy < 3; ++qy) {
                        double sx0 = qg[qx], sx1 = qg[qx+1];
                        double sy0 = qg[qy], sy1 = qg[qy+1];
                        if (sx1 <= xlo || sx0 >= xhi || sy1 <= ylo || sy0 >= yhi) continue;
                        if (sx0 < xlo) sx0 = xlo;
                        if (sx1 > xhi) sx1 = xhi;
                        if (sy0 < ylo) sy0 = ylo;
                        if (sy1 > yhi) sy1 = yhi;
                        g_tasks = (Task *)realloc(g_tasks, sizeof(Task) * (g_ntasks + 1));
                        if (!g_tasks) abort();
                        Task t;
                        t.mode = mode; t.face = face;
                        t.lo[0] = t1_g[i1]; t.hi[0] = t1_g[i1+1];
                        t.lo[1] = t2_g[i2]; t.hi[1] = t2_g[i2+1];
                        t.lo[2] = lo;       t.hi[2] = hi;
                        t.lo[3] = sx0;      t.hi[3] = sx1;
                        t.lo[4] = sy0;      t.hi[4] = sy1;
                        g_tasks[g_ntasks++] = t;
                    }
                } else {
                    g_tasks = (Task *)realloc(g_tasks, sizeof(Task) * (g_ntasks + 1));
                    if (!g_tasks) abort();
                    Task t;
                    t.mode = mode; t.face = face;
                    t.lo[0] = t1_g[i1]; t.hi[0] = t1_g[i1+1];
                    t.lo[1] = t2_g[i2]; t.hi[1] = t2_g[i2+1];
                    t.lo[2] = lo;       t.hi[2] = hi;
                    t.lo[3] = xlo;      t.hi[3] = xhi;
                    t.lo[4] = ylo;      t.hi[4] = yhi;
                    g_tasks[g_ntasks++] = t;
                }
            }
        }
    }
}

static double wall_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

/* Self-test verifying exact outward enclosure on boxes crossing t3 > 1 (Defect 2 witness box) */
static int iv_encloses_pt_iv(iv box, iv pt) {
    /* pt is a tight (<1e-12) outward enclosure of an exact corner value; box must overlap pt */
    return (iv_hi(pt) - iv_lo(pt) < 1e-12) && (iv_lo(box) <= iv_hi(pt)) && (iv_lo(pt) <= iv_hi(box));
}

static int verify_enclosure_self_test(void) {
    ia_init_thread();
    iv t1 = iv_make(0.82, 1.0);
    iv t2 = iv_make(0.02, 0.06);
    iv a4 = iv_make(0.4717, 0.50);
    ad5 t3a; memset(&t3a, 0, sizeof(t3a)); t3a.v = iv_t3_from_a4(t1, t2, a4);
    if (!(iv_hi(t3a.v) > 1.08)) return 0; /* confirm witness box crosses t3 > 1 */
    ad5 r1_5 = ad5_r1(t1, t3a);
    ad5 r2_5 = ad5_r2(t1, t3a);
    ad5 h1_5 = ad5_h1_base(t1, t3a);
    ad5 h2_5 = ad5_h2_base(t1, t3a);
    ad1 t3_1 = { t3a.v, t3a.g[0] };
    ad1 r1_1 = ad1_r1(0, t1, t3_1);
    ad1 r2_1 = ad1_r2(0, t1, t3_1);
    iv C1_b, C2_b, C3_b, t3r_b;
    eval_Phi_coeffs_iv(t1, t2, a4, &t3r_b, &C1_b, &C2_b, &C3_b);

    /* Explicit audit witness checks: true h1_base(0.82, 0.02, 0.4717) ~= -0.0428, r1(1, 0.02, 0.4717) ~= 0.9630 */
    if (!(iv_lo(h1_5.v) <= -0.04275)) return 0;
    if (!(iv_lo(r1_5.v) <= 0.9630)) return 0;
    if (!(iv_lo(r1_1.v) <= 0.9630)) return 0;

    const double t1c[2] = {0.82, 1.0};
    const double t2c[2] = {0.02, 0.06};
    const double a4c[2] = {0.4717, 0.50};
    for (int i = 0; i < 2; ++i)
    for (int j = 0; j < 2; ++j)
    for (int k = 0; k < 2; ++k) {
        iv p1 = iv_pt(t1c[i]), p2 = iv_pt(t2c[j]), pa = iv_pt(a4c[k]);
        iv pt3 = iv_t3_from_a4(p1, p2, pa);
        iv one = iv_pt(1.0);
        iv er1 = iv_div_pos_den(iv_add(one, p1), iv_add(one, iv_mul(p1, pt3)));
        iv er2 = iv_div_pos_den(iv_mul(pt3, iv_add(one, p1)), iv_add(p1, pt3));
        iv eh1 = iv_div_pos_den(iv_sub(one, pt3), iv_add(one, iv_mul(p1, pt3)));
        iv eh2 = iv_div_pos_den(iv_sub(pt3, one), iv_add(p1, pt3));
        if (!iv_encloses_pt_iv(r1_5.v, er1)) return 0;
        if (!iv_encloses_pt_iv(r2_5.v, er2)) return 0;
        if (!iv_encloses_pt_iv(h1_5.v, eh1)) return 0;
        if (!iv_encloses_pt_iv(h2_5.v, eh2)) return 0;
        if (!iv_encloses_pt_iv(r1_1.v, er1)) return 0;
        if (!iv_encloses_pt_iv(r2_1.v, er2)) return 0;
        iv C1_p, C2_p, C3_p, t3r_p;
        eval_Phi_coeffs_iv(p1, p2, pa, &t3r_p, &C1_p, &C2_p, &C3_p);
        if (!iv_encloses_pt_iv(C1_b, C1_p)) return 0;
        if (!iv_encloses_pt_iv(C2_b, C2_p)) return 0;
        if (!iv_encloses_pt_iv(C3_b, C3_p)) return 0;
        if (!iv_encloses_pt_iv(t3r_b, t3r_p)) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    int run_slab = 1, run_bulk = 1, run_perturb = 0, no_timing = 0;
    for (int a = 1; a < argc; ++a) {
        if (strcmp(argv[a], "--slab") == 0) run_bulk = 0;
        else if (strcmp(argv[a], "--bulk") == 0) run_slab = 0;
        else if (strcmp(argv[a], "--perturb") == 0) run_perturb = 1;
        else if (strcmp(argv[a], "--no-timing") == 0 || strcmp(argv[a], "--deterministic") == 0) no_timing = 1;
        else if (strcmp(argv[a], "--diag") == 0) g_diag_cap = 3000;
        else if (strcmp(argv[a], "--cap") == 0 && a + 1 < argc) g_diag_cap = (uint64_t)atoll(argv[++a]);
        else {
            printf("{\"verified\": false, \"error\": \"unknown_argument\"}\n");
            return 1;
        }
    }
    if (!run_perturb && !run_slab && !run_bulk) {
        printf("{\"verified\": false, \"error\": \"no_tasks_selected\"}\n");
        return 1;
    }
    double t_start = wall_now();

    /* Negative control: perturb p0 -> p0 + 1e-3 and check extremal triple x=(-1,1,1), y=(1,-1,1), z=(1,1,-1) */
    if (run_perturb) {
        ia_init_thread();
        iv p_pert = iv_add(iv_make(P0_LO, P0_HI), iv_pt(1e-3));
        iv inv_p = iv_div_pos_den(iv_pt(1.0), p_pert);
        iv three_pow = iv_pow_pos(iv_pt(3.0), iv_lo(inv_p), iv_hi(inv_p));
        double p_lo = iv_lo(p_pert);
        /* LHS - RHS = 4 * 3^(1/p) - 6 at the extremal triple (-1,1,1), (1,-1,1), (1,1,-1) */
        iv deficit = iv_sub(iv_mul(iv_pt(4.0), three_pow), iv_pt(6.0));
        int rejected = (iv_hi(deficit) < 0.0);
        fesetround(FE_TONEAREST);
        printf("{\n  \"negative_control\": true,\n  \"p_perturbed\": %.12f,\n  \"extremal_deficit_iv\": [%.12e, %.12e],\n  \"verified\": %s,\n  \"rejected_as_expected\": %s\n}\n",
               p_lo, iv_lo(deficit), iv_hi(deficit), rejected ? "false" : "true", rejected ? "true" : "false");
        return rejected ? 1 : 0;
    }

    /*  */
    int ok_self = ia_self_test() && verify_enclosure_self_test();
    if (!ok_self) {
        fesetround(FE_TONEAREST);
        printf("{\"verified\": false, \"stage\": \"ia_self_test\"}\n");
        return 1;
    }

    /*  */
    int ok_A = verify_stratumA_constants();
    if (!ok_A) {
        fesetround(FE_TONEAREST);
        printf("{\"verified\": false, \"stage\": \"stratumA_constants\"}\n");
        return 1;
    }

    /*  */
    int ok_C = verify_stratumC();
    if (!ok_C) {
        fesetround(FE_TONEAREST);
        printf("{\"verified\": false, \"stage\": \"stratumC_hessian\"}\n");
        return 1;
    }

    /* Build tasks in (t1, t2, a4) coordinates with a4 = 0.5 as an exact grid boundary */
    const double t1_slab[] = { 0.0, 0.01, 0.05 };
    const double t1_bulk[] = { 0.05, 0.15, 0.35, 0.50, 0.65, 0.82, 1.0 };
    const double t2_grid[] = { 0.02, 0.06, 0.16, 0.4, 0.6, 0.8, 1.0 };
    const double a4_grid[] = { 0.24, 0.36, 0.45, 0.50, 0.55, 0.65, 0.80, 0.96 };

    for (int f = 0; f < 3; ++f) {
        if (run_slab) add_grid_tasks_a4(1, f, t1_slab, 2, t2_grid, 6, a4_grid, 7, 2);
        if (run_bulk) add_grid_tasks_a4(0, f, t1_bulk, 6, t2_grid, 6, a4_grid, 7, 2);
    }
    /* Schedule hardest Stratum-B Q11 ([0.5,1]^2) tasks first, then other near-B tasks, to avoid tail stragglers */
    {
        int front = 0;
        for (int pass = 0; pass < 2; ++pass) {
            for (int i = front; i < g_ntasks; ++i) {
                Task t = g_tasks[i];
                int match = (pass == 0)
                    ? (t.lo[2] < 0.56 && t.hi[2] > 0.44 && t.lo[3] >= 0.5 && t.lo[4] >= 0.5)
                    : (t.lo[2] < 0.56 && t.hi[2] > 0.44 && t.lo[3] >= 0.0 && t.lo[4] >= 0.0);
                if (match) {
                    g_tasks[i] = g_tasks[front];
                    g_tasks[front] = t;
                    front++;
                }
            }
        }
    }

    #define NTHREADS 12
    pthread_t th[NTHREADS];
    Stats st[NTHREADS];
    memset(st, 0, sizeof(st));
    int created = 0, thread_ok = 1;
    for (int i = 0; i < NTHREADS; ++i) {
        if (pthread_create(&th[i], NULL, worker_fn, &st[i]) != 0) {
            thread_ok = 0;
            break;
        }
        created++;
    }
    for (int i = 0; i < created; ++i) {
        if (pthread_join(th[i], NULL) != 0) thread_ok = 0;
    }

    Stats tot;
    memset(&tot, 0, sizeof(tot));
    for (int i = 0; i < created; ++i) {
        tot.boxes       += st[i].boxes;
        tot.pruned_val  += st[i].pruned_val;
        tot.pruned_cf   += st[i].pruned_cf;
        tot.pruned_mono += st[i].pruned_mono;
        tot.pruned_B    += st[i].pruned_B;
        tot.pruned_C    += st[i].pruned_C;
        tot.failed      += st[i].failed;
        tot.tasks_done  += st[i].tasks_done;
        if (st[i].max_depth > tot.max_depth) tot.max_depth = st[i].max_depth;
    }

    double elapsed = wall_now() - t_start;
    int verified = (ok_self && ok_A && ok_C && thread_ok && created > 0 &&
                    g_ntasks > 0 && tot.tasks_done == (uint64_t)g_ntasks && tot.failed == 0);

    fesetround(FE_TONEAREST);
    printf("{\n");
    printf("  \"verified\": %s,\n", verified ? "true" : "false");
    printf("  \"self_test_passed\": %s,\n", ok_self ? "true" : "false");
    printf("  \"stratumA_constants_passed\": %s,\n", ok_A ? "true" : "false");
    printf("  \"stratumC_hessian_passed\": %s,\n", ok_C ? "true" : "false");
    printf("  \"boundaries\": {\"t1_min\": %.6f, \"t2_min\": %.6f, \"t3_min\": %.6f, \"r_C\": %.6f},\n",
           T1_MIN, T2_MIN, T3_MIN, R_C);
    printf("  \"threads\": %d,\n", NTHREADS);
    printf("  \"tasks\": %d,\n", g_ntasks);
    printf("  \"total_boxes\": %llu,\n", (unsigned long long)tot.boxes);
    printf("  \"pruned_val\": %llu,\n", (unsigned long long)tot.pruned_val);
    printf("  \"pruned_cf\": %llu,\n", (unsigned long long)tot.pruned_cf);
    printf("  \"pruned_mono\": %llu,\n", (unsigned long long)tot.pruned_mono);
    printf("  \"pruned_stratumB\": %llu,\n", (unsigned long long)tot.pruned_B);
    printf("  \"pruned_stratumC\": %llu,\n", (unsigned long long)tot.pruned_C);
    printf("  \"uncertified_boxes\": %llu,\n", (unsigned long long)tot.failed);
    if (no_timing) {
        printf("  \"max_depth\": %d\n", tot.max_depth);
    } else {
        printf("  \"max_depth\": %d,\n", tot.max_depth);
        printf("  \"elapsed_sec\": %.3f\n", elapsed);
    }
    printf("}\n");

    free(g_tasks);
    return verified ? 0 : 1;
}
