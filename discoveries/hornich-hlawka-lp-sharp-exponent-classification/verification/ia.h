#ifndef IA_H
#define IA_H

#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <fenv.h>
#include <stdint.h>
#include <float.h>

typedef struct { double l; double h; } iv;

static inline iv iv_make(double lo, double hi) { iv r = { -lo, hi }; return r; }
static inline iv iv_pt(double x) { iv r = { -x, x }; return r; }
static inline double iv_lo(iv a) { return -a.l; }
static inline double iv_hi(iv a) { return a.h; }

static inline double add_up(double a, double b) {
    double r;
#if defined(__aarch64__)
    __asm__ volatile("fadd %d0, %d1, %d2" : "=w"(r) : "w"(a), "w"(b));
#else
    __asm__ volatile("addsd %2, %0" : "=x"(r) : "0"(a), "x"(b));
#endif
    return r;
}

static inline double mul_up(double a, double b) {
    double r;
#if defined(__aarch64__)
    __asm__ volatile("fmul %d0, %d1, %d2" : "=w"(r) : "w"(a), "w"(b));
#else
    __asm__ volatile("mulsd %2, %0" : "=x"(r) : "0"(a), "x"(b));
#endif
    return r;
}

static inline double div_up(double a, double b) {
    double r;
#if defined(__aarch64__)
    __asm__ volatile("fdiv %d0, %d1, %d2" : "=w"(r) : "w"(a), "w"(b));
#else
    __asm__ volatile("divsd %2, %0" : "=x"(r) : "0"(a), "x"(b));
#endif
    return r;
}

static inline void ia_init_thread(void) {
    if (fesetround(FE_UPWARD) != 0 || fegetround() != FE_UPWARD) {
        fprintf(stderr, "FATAL: fesetround(FE_UPWARD) failed\n");
        abort();
    }
    double u1 = add_up(1.0, 1e-20);
    double u2 = add_up(-1.0, -1e-20);
    if (!(u1 > 1.0 && u2 == -1.0)) {
        fprintf(stderr, "FATAL: FE_UPWARD self-test failed (u1=%.17g, u2=%.17g)\n", u1, u2);
        abort();
    }
}

static inline iv iv_add(iv a, iv b) { iv r = { add_up(a.l, b.l), add_up(a.h, b.h) }; return r; }
static inline iv iv_sub(iv a, iv b) { iv r = { add_up(a.l, b.h), add_up(a.h, b.l) }; return r; }
static inline iv iv_neg(iv a) { iv r = { a.h, a.l }; return r; }

static inline iv iv_mul(iv a, iv b) {
    double alo = -a.l, ahi = a.h, blo = -b.l, bhi = b.h;
    if (alo >= 0.0) {
        if (blo >= 0.0) { iv r = { mul_up(a.l, blo), mul_up(ahi, bhi) }; return r; }
        if (bhi <= 0.0) { iv r = { mul_up(ahi, b.l), mul_up(alo, bhi) }; return r; }
        iv r = { mul_up(ahi, b.l), mul_up(ahi, bhi) }; return r;
    }
    if (ahi <= 0.0) {
        if (blo >= 0.0) { iv r = { mul_up(a.l, bhi), mul_up(ahi, blo) }; return r; }
        if (bhi <= 0.0) { iv r = { mul_up(-ahi, bhi), mul_up(alo, blo) }; return r; }
        iv r = { mul_up(a.l, bhi), mul_up(alo, blo) }; return r;
    }
    if (blo >= 0.0) { iv r = { mul_up(a.l, bhi), mul_up(ahi, bhi) }; return r; }
    if (bhi <= 0.0) { iv r = { mul_up(ahi, b.l), mul_up(alo, blo) }; return r; }
    double p1 = mul_up(alo, blo), p2 = mul_up(ahi, bhi);
    double hi = (p1 > p2) ? p1 : p2;
    double n1 = mul_up(a.l, bhi), n2 = mul_up(ahi, b.l);
    double l = (n1 > n2) ? n1 : n2;
    iv r = { l, hi };
    return r;
}

/* Sound fast-path interval multiplication when both operands are >= 0 */
static inline iv iv_mul_nn(iv a, iv b) {
    iv r = { mul_up(a.l, -b.l), mul_up(a.h, b.h) };
    return r;
}

/* Sound fast-path interval multiplication when b >= 0 (any sign of a) */
static inline iv iv_mul_pos(iv a, iv b) {
    double blo = -b.l;
    double l  = (a.l > 0.0) ? mul_up(a.l, b.h) : mul_up(a.l, blo);
    double hi = (a.h >= 0.0) ? mul_up(a.h, b.h) : mul_up(a.h, blo);
    iv r = { l, hi };
    return r;
}

static inline iv iv_sqr(iv a) {
    double alo = -a.l, ahi = a.h;
    if (alo >= 0.0) {
        iv r = { mul_up(a.l, alo), mul_up(ahi, ahi) };
        return r;
    }
    if (ahi <= 0.0) {
        iv r = { mul_up(-ahi, ahi), mul_up(alo, alo) };
        return r;
    }
    double mx = (-alo > ahi) ? -alo : ahi;
    iv r = { 0.0, mul_up(mx, mx) };
    return r;
}

static inline iv iv_div_pos_den(iv a, iv b) {
    double blo = -b.l;
    if (!(blo > 0.0)) {
        fprintf(stderr, "FATAL: iv_div_pos_den with non-positive denominator [%.17g, %.17g]\n", blo, b.h);
        abort();
    }
    double hi = (a.h >= 0.0) ? div_up(a.h, blo) : div_up(a.h, b.h);
    double l  = (a.l >= 0.0) ? div_up(a.l, blo) : div_up(a.l, b.h);
    iv r = { l, hi };
    return r;
}

static inline iv iv_abs(iv a) {
    double alo = -a.l;
    if (alo >= 0.0) return a;
    if (a.h <= 0.0) return iv_neg(a);
    double mx = (-alo > a.h) ? -alo : a.h;
    iv r = { 0.0, mx };
    return r;
}

static inline double iv_mag(iv a) {
    double alo = -a.l;
    double a1 = (alo < 0.0) ? -alo : alo;
    double a2 = (a.h < 0.0) ? -a.h : a.h;
    return (a1 > a2) ? a1 : a2;
}

static const double LN2_LO  = 0x1.62e42fefa39eep-1;
static const double LN2_HI  = 0x1.62e42fefa39f1p-1;
static const double P0_LO   = 0x1.5ad144183fa50p+1;
static const double P0_HI   = 0x1.5ad144183fa53p+1;
static const double P0M1_LO = 0x1.b5a288307f4a0p+0;
static const double P0M1_HI = 0x1.b5a288307f4a6p+0;
static const double P0M2_LO = 0x1.6b451060fe940p-1;
static const double P0M2_HI = 0x1.6b451060fe94cp-1;

/* Rigorous enclosures of 1/n for n = 0..15 (verified in ia_self_test) */
static const iv IA_INV_N[16] = {
    {0.0, 0.0},
    {-1.00000000000000000e+00, 1.00000000000000000e+00}, /* 1/1 */
    {-5.00000000000000000e-01, 5.00000000000000000e-01}, /* 1/2 */
    {-3.33333333333333259e-01, 3.33333333333333370e-01}, /* 1/3 */
    {-2.50000000000000000e-01, 2.50000000000000000e-01}, /* 1/4 */
    {-1.99999999999999983e-01, 2.00000000000000039e-01}, /* 1/5 */
    {-1.66666666666666630e-01, 1.66666666666666685e-01}, /* 1/6 */
    {-1.42857142857142821e-01, 1.42857142857142877e-01}, /* 1/7 */
    {-1.25000000000000000e-01, 1.25000000000000000e-01}, /* 1/8 */
    {-1.11111111111111091e-01, 1.11111111111111119e-01}, /* 1/9 */
    {-9.99999999999999917e-02, 1.00000000000000019e-01}, /* 1/10 */
    {-9.09090909090908977e-02, 9.09090909090909255e-02}, /* 1/11 */
    {-8.33333333333333148e-02, 8.33333333333333426e-02}, /* 1/12 */
    {-7.69230769230769135e-02, 7.69230769230769412e-02}, /* 1/13 */
    {-7.14285714285714107e-02, 7.14285714285714385e-02}, /* 1/14 */
    {-6.66666666666666519e-02, 6.66666666666666796e-02}, /* 1/15 */
};

static inline iv iv_log_pt(double x) {
    if (x == 1.0) return iv_pt(0.0);
    int k = 0;
    double m = frexp(x, &k);
    if (m < 0.7071067811865476) { m *= 2.0; k -= 1; }
    iv mv = iv_pt(m);
    iv u = iv_div_pos_den(iv_sub(mv, iv_pt(1.0)), iv_add(mv, iv_pt(1.0)));
    iv u2 = iv_sqr(u);
    iv s = IA_INV_N[15];
    s = iv_add(IA_INV_N[13], iv_mul_nn(u2, s));
    s = iv_add(IA_INV_N[11], iv_mul_nn(u2, s));
    s = iv_add(IA_INV_N[9],  iv_mul_nn(u2, s));
    s = iv_add(IA_INV_N[7],  iv_mul_nn(u2, s));
    s = iv_add(IA_INV_N[5],  iv_mul_nn(u2, s));
    s = iv_add(IA_INV_N[3],  iv_mul_nn(u2, s));
    s = iv_add(iv_pt(1.0),   iv_mul_nn(u2, s));
    iv res = iv_add(iv_mul_pos(iv_mul_pos(u, iv_pt(2.0)), s), iv_make(-2e-14, 2e-14));
    return iv_add(res, iv_mul(iv_pt((double)k), iv_make(LN2_LO, LN2_HI)));
}

static inline iv iv_exp_pt(double y) {
    if (y == 0.0) return iv_pt(1.0);
    /* Deep underflow: exp(-760) < 2^-1096 < 2^-1074 = DBL_TRUE_MIN */
    if (y <= -760.0) { iv r = { 0.0, 0x1p-1074 }; return r; }
    /* Overflow: exp(710) > DBL_MAX */
    if (y >= 710.0) { iv r = { -DBL_MAX, HUGE_VAL }; return r; }
    int k = (int)llround(y / 0.6931471805599453);
    iv r = iv_sub(iv_pt(y), iv_mul(iv_pt((double)k), iv_make(LN2_LO, LN2_HI)));
    iv s = iv_pt(1.0);
    for (int n = 12; n >= 1; --n)
        s = iv_add(iv_pt(1.0), iv_mul_pos(iv_mul(r, s), IA_INV_N[n]));
    s = iv_add(s, iv_make(-1e-14, 1e-14));
    if (-s.l < 0.0) s.l = 0.0;
    /* In normal range (-1020 <= k <= 1020), s in [0.70, 1.42] stays strictly normal,
     * so ldexp(s.l, k) and ldexp(s.h, k) are exact exponent shifts.
     * Outside that range (subnormal/underflow or near overflow), scale via hardware
     * mul_up with exact normal powers of 2 so FE_UPWARD guarantees outward enclosure
     * (s.l <= 0 rounds upward toward 0 => -l <= true_lo; s.h >= 0 rounds upward => h >= true_hi). */
    if (k < -1020) {
        double l = s.l, h = s.h;
        int rem = k;
        while (rem < -512) {
            l = mul_up(l, 0x1p-512);
            h = mul_up(h, 0x1p-512);
            rem += 512;
        }
        double fac = ldexp(1.0, rem);
        iv out = { mul_up(l, fac), mul_up(h, fac) };
        return out;
    }
    if (k > 1020) {
        double l = s.l, h = s.h;
        int rem = k;
        while (rem > 512) {
            l = mul_up(l, 0x1p512);
            h = mul_up(h, 0x1p512);
            rem -= 512;
        }
        double fac = ldexp(1.0, rem);
        l = mul_up(l, fac);
        h = mul_up(h, fac);
        if (isinf(l)) l = -DBL_MAX;
        iv out = { l, h };
        return out;
    }
    iv out = { ldexp(s.l, k), ldexp(s.h, k) };
    return out;
}

static inline iv iv_pow_pos(iv x, double p_lo, double p_hi) {
    if (!(p_lo > 0.0 && p_lo <= p_hi)) { fprintf(stderr, "FATAL: iv_pow_pos requires 0 < p_lo <= p_hi\n"); abort(); }
    double xlo = -x.l, xhi = x.h;
    if (xlo < 0.0) xlo = 0.0;
    if (xhi <= 0.0) return iv_pt(0.0);
    if (xlo == 1.0 && xhi == 1.0) return iv_pt(1.0);
    iv pv = iv_make(p_lo, p_hi);
    if (xlo == xhi) {
        iv prod = iv_mul(pv, iv_log_pt(xlo));
        return iv_make(-iv_exp_pt(-prod.l).l, iv_exp_pt(prod.h).h);
    }
    double rlo = 0.0;
    if (xlo > 0.0) {
        iv prod = iv_mul(pv, iv_log_pt(xlo));
        rlo = -iv_exp_pt(-prod.l).l;
    }
    iv prod2 = iv_mul(pv, iv_log_pt(xhi));
    double rhi = iv_exp_pt(prod2.h).h;
    return iv_make(rlo, rhi);
}

static inline iv iv_abspow_p0(iv x) {
    iv ax = iv_abs(x);
    iv pm = iv_pow_pos(ax, P0M1_LO, P0M1_HI);
    return iv_mul(ax, pm);
}

typedef struct { iv v; iv g[5]; } ad5;

static inline ad5 ad5_const(iv c) {
    ad5 r; r.v = c;
    for (int i = 0; i < 5; ++i) r.g[i] = iv_pt(0.0);
    return r;
}
static inline ad5 ad5_var(iv c, int idx) {
    ad5 r = ad5_const(c); r.g[idx] = iv_pt(1.0); return r;
}
static inline ad5 ad5_add(ad5 a, ad5 b) {
    ad5 r; r.v = iv_add(a.v, b.v);
    for (int i = 0; i < 5; ++i) r.g[i] = iv_add(a.g[i], b.g[i]);
    return r;
}
static inline ad5 ad5_sub(ad5 a, ad5 b) {
    ad5 r; r.v = iv_sub(a.v, b.v);
    for (int i = 0; i < 5; ++i) r.g[i] = iv_sub(a.g[i], b.g[i]);
    return r;
}
static inline int iv_is_zero(iv x) { return x.l == 0.0 && x.h == 0.0; }

static inline iv iv_d_abspow_p0(iv x) {
    iv ax = iv_abs(x);
    iv pm = iv_pow_pos(ax, P0M1_LO, P0M1_HI);
    iv sgn;
    if (iv_lo(x) >= 0.0) sgn = iv_pt(1.0);
    else if (iv_hi(x) <= 0.0) sgn = iv_pt(-1.0);
    else sgn = iv_make(-1.0, 1.0);
    return iv_mul(iv_make(P0_LO, P0_HI), iv_mul(sgn, pm));
}

static inline ad5 ad5_mul(ad5 a, ad5 b) {
    ad5 r; r.v = iv_mul(a.v, b.v);
    for (int i = 0; i < 5; ++i) {
        int az = iv_is_zero(a.g[i]), bz = iv_is_zero(b.g[i]);
        if (az && bz) r.g[i] = iv_pt(0.0);
        else if (az) r.g[i] = iv_mul(a.v, b.g[i]);
        else if (bz) r.g[i] = iv_mul(a.g[i], b.v);
        else r.g[i] = iv_add(iv_mul(a.g[i], b.v), iv_mul(a.v, b.g[i]));
    }
    return r;
}
static inline ad5 ad5_div_pos(ad5 a, ad5 b) {
    ad5 r; r.v = iv_div_pos_den(a.v, b.v);
    iv b2 = iv_sqr(b.v);
    for (int i = 0; i < 5; ++i) {
        int az = iv_is_zero(a.g[i]), bz = iv_is_zero(b.g[i]);
        if (az && bz) r.g[i] = iv_pt(0.0);
        else if (az) r.g[i] = iv_div_pos_den(iv_neg(iv_mul(a.v, b.g[i])), b2);
        else if (bz) r.g[i] = iv_div_pos_den(a.g[i], b.v);
        else r.g[i] = iv_div_pos_den(iv_sub(iv_mul(a.g[i], b.v), iv_mul(a.v, b.g[i])), b2);
    }
    return r;
}
static inline ad5 ad5_abspow_p0(ad5 x) {
    ad5 r;
    iv ax = iv_abs(x.v);
    iv pm = iv_pow_pos(ax, P0M1_LO, P0M1_HI);
    r.v = iv_mul(ax, pm);
    iv sgn;
    if (iv_lo(x.v) >= 0.0) sgn = iv_pt(1.0);
    else if (iv_hi(x.v) <= 0.0) sgn = iv_pt(-1.0);
    else sgn = iv_make(-1.0, 1.0);
    iv d = iv_mul(iv_make(P0_LO, P0_HI), iv_mul(sgn, pm));
    for (int i = 0; i < 5; ++i)
        r.g[i] = iv_is_zero(x.g[i]) ? iv_pt(0.0) : iv_mul(d, x.g[i]);
    return r;
}
static inline ad5 ad5_pospow_pm1(ad5 x) {
    ad5 r;
    iv pm2 = iv_pow_pos(x.v, P0M2_LO, P0M2_HI);
    r.v = iv_mul(x.v, pm2);
    iv d = iv_mul(iv_make(P0M1_LO, P0M1_HI), pm2);
    for (int i = 0; i < 5; ++i)
        r.g[i] = iv_is_zero(x.g[i]) ? iv_pt(0.0) : iv_mul(d, x.g[i]);
    return r;
}

typedef struct { iv v; iv g; } ad1;

static inline ad1 ad1_const(iv c) { ad1 r; r.v = c; r.g = iv_pt(0.0); return r; }
static inline ad1 ad1_var(iv c) { ad1 r; r.v = c; r.g = iv_pt(1.0); return r; }
static inline ad1 ad1_add(ad1 a, ad1 b) { ad1 r; r.v = iv_add(a.v, b.v); r.g = iv_add(a.g, b.g); return r; }
static inline ad1 ad1_sub(ad1 a, ad1 b) { ad1 r; r.v = iv_sub(a.v, b.v); r.g = iv_sub(a.g, b.g); return r; }
static inline ad1 ad1_neg(ad1 a) { ad1 r; r.v = iv_neg(a.v); r.g = iv_neg(a.g); return r; }
static inline ad1 ad1_mul(ad1 a, ad1 b) {
    ad1 r; r.v = iv_mul(a.v, b.v);
    int az = iv_is_zero(a.g), bz = iv_is_zero(b.g);
    if (az && bz) r.g = iv_pt(0.0);
    else if (az) r.g = iv_mul(a.v, b.g);
    else if (bz) r.g = iv_mul(a.g, b.v);
    else r.g = iv_add(iv_mul(a.g, b.v), iv_mul(a.v, b.g));
    return r;
}
static inline ad1 ad1_div_pos(ad1 a, ad1 b) {
    ad1 r; r.v = iv_div_pos_den(a.v, b.v);
    int az = iv_is_zero(a.g), bz = iv_is_zero(b.g);
    if (az && bz) r.g = iv_pt(0.0);
    else if (az) r.g = iv_div_pos_den(iv_neg(iv_mul(a.v, b.g)), iv_sqr(b.v));
    else if (bz) r.g = iv_div_pos_den(a.g, b.v);
    else r.g = iv_div_pos_den(iv_sub(iv_mul(a.g, b.v), iv_mul(a.v, b.g)), iv_sqr(b.v));
    return r;
}
static inline ad1 ad1_abspow_p0(ad1 x) {
    ad1 r;
    iv ax = iv_abs(x.v);
    iv pm = iv_pow_pos(ax, P0M1_LO, P0M1_HI);
    r.v = iv_mul(ax, pm);
    if (iv_is_zero(x.g)) { r.g = iv_pt(0.0); return r; }
    iv sgn;
    if (iv_lo(x.v) >= 0.0) sgn = iv_pt(1.0);
    else if (iv_hi(x.v) <= 0.0) sgn = iv_pt(-1.0);
    else sgn = iv_make(-1.0, 1.0);
    iv d = iv_mul(iv_make(P0_LO, P0_HI), iv_mul(sgn, pm));
    r.g = iv_mul(d, x.g);
    return r;
}
static inline ad1 ad1_pospow_r(ad1 x) {
    if (!(iv_lo(x.v) > 0.0)) {
        fprintf(stderr, "FATAL: ad1_pospow_r with non-positive x [%.17g, %.17g]\n", iv_lo(x.v), iv_hi(x.v));
        abort();
    }
    ad1 r;
    iv pm2 = iv_pow_pos(x.v, P0M2_LO, P0M2_HI);
    r.v = iv_mul(x.v, pm2);
    if (iv_is_zero(x.g)) { r.g = iv_pt(0.0); return r; }
    iv d = iv_mul(iv_make(P0M1_LO, P0M1_HI), pm2);
    r.g = iv_mul(d, x.g);
    return r;
}

typedef struct {
    int n;
    iv v;
    iv g[5];
    iv h[5][5];
} ad2;

static inline ad2 ad2_const(int n, iv c) {
    ad2 r; r.n = n; r.v = c;
    for (int i = 0; i < n; ++i) {
        r.g[i] = iv_pt(0.0);
        for (int j = 0; j < n; ++j) r.h[i][j] = iv_pt(0.0);
    }
    return r;
}
static inline ad2 ad2_var(int n, iv c, int idx) {
    ad2 r = ad2_const(n, c); r.g[idx] = iv_pt(1.0); return r;
}
static inline ad2 ad2_add(ad2 a, ad2 b) {
    ad2 r; r.n = a.n; r.v = iv_add(a.v, b.v);
    for (int i = 0; i < r.n; ++i) {
        r.g[i] = iv_add(a.g[i], b.g[i]);
        for (int j = i; j < r.n; ++j)
            r.h[i][j] = r.h[j][i] = iv_add(a.h[i][j], b.h[i][j]);
    }
    return r;
}
static inline ad2 ad2_sub(ad2 a, ad2 b) {
    ad2 r; r.n = a.n; r.v = iv_sub(a.v, b.v);
    for (int i = 0; i < r.n; ++i) {
        r.g[i] = iv_sub(a.g[i], b.g[i]);
        for (int j = i; j < r.n; ++j)
            r.h[i][j] = r.h[j][i] = iv_sub(a.h[i][j], b.h[i][j]);
    }
    return r;
}
static inline ad2 ad2_mul(ad2 a, ad2 b) {
    ad2 r; r.n = a.n; r.v = iv_mul(a.v, b.v);
    for (int i = 0; i < r.n; ++i)
        r.g[i] = iv_add(iv_mul(a.g[i], b.v), iv_mul(a.v, b.g[i]));
    for (int i = 0; i < r.n; ++i) {
        for (int j = i; j < r.n; ++j) {
            iv t1 = iv_mul(a.h[i][j], b.v);
            iv t2 = iv_mul(a.g[i], b.g[j]);
            iv t3 = iv_mul(a.g[j], b.g[i]);
            iv t4 = iv_mul(a.v, b.h[i][j]);
            r.h[i][j] = r.h[j][i] = iv_add(iv_add(t1, t2), iv_add(t3, t4));
        }
    }
    return r;
}
static inline ad2 ad2_compose(ad2 x, iv phi_v, iv phi_1, iv phi_2) {
    ad2 r; r.n = x.n; r.v = phi_v;
    for (int i = 0; i < r.n; ++i) r.g[i] = iv_mul(phi_1, x.g[i]);
    for (int i = 0; i < r.n; ++i) {
        for (int j = i; j < r.n; ++j) {
            iv t1 = iv_mul(phi_2, iv_mul(x.g[i], x.g[j]));
            iv t2 = iv_mul(phi_1, x.h[i][j]);
            r.h[i][j] = r.h[j][i] = iv_add(t1, t2);
        }
    }
    return r;
}
static inline ad2 ad2_inv_pos(ad2 x) {
    iv inv = iv_div_pos_den(iv_pt(1.0), x.v);
    iv inv2 = iv_sqr(inv);
    iv inv3 = iv_mul(inv2, inv);
    return ad2_compose(x, inv, iv_neg(inv2), iv_mul(iv_pt(2.0), inv3));
}
static inline ad2 ad2_div_pos(ad2 a, ad2 b) {
    return ad2_mul(a, ad2_inv_pos(b));
}
static inline ad2 ad2_abspow_p0(ad2 x) {
    iv ax = iv_abs(x.v);
    iv pm2 = iv_pow_pos(ax, P0M2_LO, P0M2_HI);
    iv pm1 = iv_mul(ax, pm2);
    iv pv  = iv_mul(ax, pm1);
    iv sgn;
    if (iv_lo(x.v) >= 0.0) sgn = iv_pt(1.0);
    else if (iv_hi(x.v) <= 0.0) sgn = iv_pt(-1.0);
    else sgn = iv_make(-1.0, 1.0);
    iv p0_iv  = iv_make(P0_LO, P0_HI);
    iv pm1_iv = iv_make(P0M1_LO, P0M1_HI);
    iv d1 = iv_mul(p0_iv, iv_mul(sgn, pm1));
    iv d2 = iv_mul(iv_mul(p0_iv, pm1_iv), pm2);
    return ad2_compose(x, pv, d1, d2);
}
static inline ad2 ad2_pospow_pm1(ad2 x) {
    if (!(iv_lo(x.v) > 0.0)) {
        fprintf(stderr, "FATAL: ad2_pospow_pm1 with non-positive x [%.17g, %.17g]\n", iv_lo(x.v), iv_hi(x.v));
        abort();
    }
    iv pm2 = iv_pow_pos(x.v, P0M2_LO, P0M2_HI);
    iv pm1 = iv_mul(x.v, pm2);
    iv pm3 = iv_div_pos_den(pm2, x.v);
    iv pm1_iv = iv_make(P0M1_LO, P0M1_HI);
    iv pm2_iv = iv_make(P0M2_LO, P0M2_HI);
    iv d1 = iv_mul(pm1_iv, pm2);
    iv d2 = iv_mul(iv_mul(pm1_iv, pm2_iv), pm3);
    return ad2_compose(x, pm1, d1, d2);
}
static inline ad2 ad2_pospow_neg_pm1(ad2 x) {
    if (!(iv_lo(x.v) > 0.0)) {
        fprintf(stderr, "FATAL: ad2_pospow_neg_pm1 with non-positive x\n");
        abort();
    }
    iv inv = iv_div_pos_den(iv_pt(1.0), x.v);
    iv inv_pm1 = iv_pow_pos(inv, P0M1_LO, P0M1_HI);
    iv inv_p0  = iv_mul(inv_pm1, inv);
    iv inv_p1  = iv_mul(inv_p0, inv);
    iv pm1_iv = iv_make(P0M1_LO, P0M1_HI);
    iv p0_iv  = iv_make(P0_LO, P0_HI);
    iv d1 = iv_neg(iv_mul(pm1_iv, inv_p0));
    iv d2 = iv_mul(iv_mul(pm1_iv, p0_iv), inv_p1);
    return ad2_compose(x, inv_pm1, d1, d2);
}

static inline int iv_is_posdef(int n, iv H[5][5]) {
    /* Fast path: interval LDL^T */
    iv D[5];
    iv L[5][5];
    int ldlt_ok = 1;
    for (int k = 0; k < n; ++k) {
        iv s = H[k][k];
        for (int j = 0; j < k; ++j)
            s = iv_sub(s, iv_mul(iv_sqr(L[k][j]), D[j]));
        if (!(iv_lo(s) > 0.0)) { ldlt_ok = 0; break; }
        D[k] = s;
        L[k][k] = iv_pt(1.0);
        for (int i = k + 1; i < n; ++i) {
            iv t = H[i][k];
            for (int j = 0; j < k; ++j)
                t = iv_sub(t, iv_mul(iv_mul(L[i][j], L[k][j]), D[j]));
            L[i][k] = iv_div_pos_den(t, D[k]);
        }
    }
    if (ldlt_ok) return 1;

    /* Preconditioned congruence test: for any finite real matrix R,
     * if A = R * H * R^T is strictly diagonally dominant with positive diagonal
     * for all H in [H], then A is SPD, hence R is nonsingular and H is SPD. */
    double M[5][5], C[5][5], R[5][5];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            M[i][j] = 0.5 * (iv_lo(H[i][j]) + iv_hi(H[i][j]));
            C[i][j] = 0.0;
            R[i][j] = 0.0;
        }
    }
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            double sum = M[i][j];
            for (int k = 0; k < j; ++k) sum -= C[i][k] * C[j][k];
            if (i == j) {
                if (!(sum > 1e-18) || !isfinite(sum)) return 0;
                C[i][j] = sqrt(sum);
            } else {
                C[i][j] = sum / C[j][j];
            }
            if (!isfinite(C[i][j])) return 0;
        }
    }
    /* Compute R = C^{-1} (lower triangular) */
    for (int i = 0; i < n; ++i) {
        R[i][i] = 1.0 / C[i][i];
        if (!isfinite(R[i][i])) return 0;
        for (int j = 0; j < i; ++j) {
            double sum = 0.0;
            for (int k = j; k < i; ++k) sum += C[i][k] * R[k][j];
            R[i][j] = -sum / C[i][i];
            if (!isfinite(R[i][j])) return 0;
        }
    }
    /* Centered congruence (Rump): H = M + Delta with |Delta_ij| <= E_ij.
     * Then R*H*R^T = R*M*R^T + R*Delta*R^T, where R*M*R^T is enclosed on point
     * matrices (no wrapping!) and |(R*Delta*R^T)_ij| <= (|R|*E*|R|^T)_ij.
     * All outward-rounded bounds use volatile-asm add_up/mul_up (no plain C FP ops). */
    double E[5][5];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            double e1 = add_up(H[i][j].h, -M[i][j]); /* hi - M rounded upward */
            double e2 = add_up(M[i][j], H[i][j].l);  /* M - lo rounded upward */
            E[i][j] = (e1 > e2) ? e1 : e2;
            if (E[i][j] < 0.0) E[i][j] = 0.0;
            if (!isfinite(E[i][j])) return 0;
        }
    }
    iv TM[5][5], BM[5][5];
    double TE[5][5], Rho[5][5];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            iv acc = iv_pt(0.0);
            double eacc = 0.0;
            for (int k = 0; k <= i; ++k) {
                acc = iv_add(acc, iv_mul(iv_pt(R[i][k]), iv_pt(M[k][j])));
                eacc = add_up(eacc, mul_up(fabs(R[i][k]), E[k][j])); /* nonneg terms */
            }
            TM[i][j] = acc;
            TE[i][j] = eacc;
        }
    }
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            iv acc = iv_pt(0.0);
            double eacc = 0.0;
            for (int k = 0; k <= j; ++k) {
                acc = iv_add(acc, iv_mul(TM[i][k], iv_pt(R[j][k])));
                eacc = add_up(eacc, mul_up(TE[i][k], fabs(R[j][k]))); /* nonneg terms */
            }
            BM[i][j] = acc;
            Rho[i][j] = eacc;
        }
    }
    /* Check 1: Strict diagonal dominance: lo(BM_ii) > Rho_ii + sum_{j!=i} (mag(BM_ij) + Rho_ij) */
    int sdd_ok = 1;
    for (int i = 0; i < n; ++i) {
        double off = Rho[i][i];
        for (int j = 0; j < n; ++j) {
            if (j != i) off = add_up(off, add_up(iv_mag(BM[i][j]), Rho[i][j]));
        }
        if (!(iv_lo(BM[i][i]) > off)) { sdd_ok = 0; break; }
    }
    if (sdd_ok) return 1;
    /* Check 2: Frobenius norm ||R*H*R^T - I||_F^2 < 1 => lambda_min(R*H*R^T) >= 1 - ||.||_F > 0 */
    double frob2 = 0.0;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            iv diff = (i == j) ? iv_sub(BM[i][j], iv_pt(1.0)) : BM[i][j];
            double u = add_up(iv_mag(diff), Rho[i][j]);
            frob2 = add_up(frob2, mul_up(u, u));
        }
    }
    return (frob2 < 1.0) ? 1 : 0;
}


static inline iv iv_hull(iv a, iv b) {
    double l = (a.l > b.l) ? a.l : b.l;
    double h = (a.h > b.h) ? a.h : b.h;
    iv r = { l, h };
    return r;
}

static inline iv iv_pow_pos_var(iv x, iv p) {
    return iv_pow_pos(x, iv_lo(p), iv_hi(p));
}

static inline ad5 ad5_pospow_r(ad5 x) {
    if (!(iv_lo(x.v) > 0.0)) {
        fprintf(stderr, "FATAL: ad5_pospow_r with non-positive x [%.17g, %.17g]\n", iv_lo(x.v), iv_hi(x.v));
        abort();
    }
    ad5 r;
    iv pm2 = iv_pow_pos(x.v, P0M2_LO, P0M2_HI);
    r.v = iv_mul(x.v, pm2);
    iv d = iv_mul(iv_make(P0M1_LO, P0M1_HI), pm2);
    for (int i = 0; i < 5; ++i) r.g[i] = iv_is_zero(x.g[i]) ? iv_pt(0.0) : iv_mul(d, x.g[i]);
    return r;
}

static inline ad5 ad5_neg(ad5 a) {
    ad5 r; r.v = iv_neg(a.v);
    for (int i = 0; i < 5; ++i) r.g[i] = iv_neg(a.g[i]);
    return r;
}

static inline int ia_self_test(void) {
    ia_init_thread();
    /* 1. Directed rounding FE_UPWARD check */
    double u1 = add_up(1.0, 1e-30);
    double u2 = add_up(-1.0, -1e-30);
    if (!(u1 > 1.0 && (-u2) == 1.0)) {
        fprintf(stderr, "FATAL: FE_UPWARD 1e-30 test failed\n");
        return 0;
    }
    /* 1b. Verify IA_INV_N[n] encloses 1/n for n = 1..15 */
    for (int n = 1; n <= 15; ++n) {
        iv prod = iv_mul(iv_pt((double)n), IA_INV_N[n]);
        if (!(iv_lo(prod) <= 1.0 && 1.0 <= iv_hi(prod))) return 0;
    }
    /* 2. LN2 enclosure: exp(LN2) must contain 2.0 */
    iv e_ln2_lo = iv_exp_pt(LN2_LO);
    iv e_ln2_hi = iv_exp_pt(LN2_HI);
    if (!(iv_lo(e_ln2_lo) < 2.0 && iv_hi(e_ln2_hi) > 2.0)) {
        fprintf(stderr, "FATAL: LN2 enclosure failed\n");
        return 0;
    }
    /* 3. exp(log(3)) must contain 3.0 and exp(log(2)) must contain 2.0 */
    iv l3 = iv_log_pt(3.0);
    iv l2 = iv_log_pt(2.0);
    iv e3 = iv_make(iv_lo(iv_exp_pt(iv_lo(l3))), iv_hi(iv_exp_pt(iv_hi(l3))));
    iv e2 = iv_make(iv_lo(iv_exp_pt(iv_lo(l2))), iv_hi(iv_exp_pt(iv_hi(l2))));
    if (!(iv_lo(e3) <= 3.0 && iv_hi(e3) >= 3.0 && iv_lo(e2) <= 2.0 && iv_hi(e2) >= 2.0)) {
        fprintf(stderr, "FATAL: exp(log(x)) enclosure failed\n");
        return 0;
    }
    /* 4. Exact p0 = log(3)/log(3/2) = 1 + ln(2)/ln(3/2) enclosure proof in 100-bit integer arithmetic:
     * Using ln(2) = 2*atanh(1/3) and ln(3/2) = 2*atanh(1/5), compute rigorous fixed-point intervals
     * scaled by 2^100 so every integer division [q, q+1] is outward-rounded, proving p0 in [P0_LO, P0_HI]
     * in the true direction (P0_LO <= p0_exact_lo <= p0_exact_hi <= P0_HI). */
    {
        typedef unsigned __int128 u128;
        const u128 ONE100 = ((u128)1) << 100;
        /* ln(2) = 2 * sum_{k=0}^{34} 1 / ((2k+1) * 3^(2k+1)); tail < 2/(71*3^71) * 9/8 < 2^-110 */
        u128 l2_lo = 0, l2_hi = 0;
        u128 p3_lo = (ONE100 * 2) / 3, p3_hi = p3_lo + 1; /* 2*2^100 / 3 */
        for (int k = 0; k <= 34; ++k) {
            u128 d = (u128)(2 * k + 1);
            l2_lo += p3_lo / d;
            l2_hi += (p3_hi + d - 1) / d;
            p3_lo = p3_lo / 9;
            p3_hi = (p3_hi + 8) / 9;
        }
        l2_hi += 2; /* rigorous tail bound */
        /* ln(3/2) = 2 * sum_{k=0}^{24} 1 / ((2k+1) * 5^(2k+1)); tail < 2/(51*5^51) * 25/24 < 2^-120 */
        u128 l32_lo = 0, l32_hi = 0;
        u128 p5_lo = (ONE100 * 2) / 5, p5_hi = p5_lo + 1; /* 2*2^100 / 5 */
        for (int k = 0; k <= 24; ++k) {
            u128 d = (u128)(2 * k + 1);
            l32_lo += p5_lo / d;
            l32_hi += (p5_hi + d - 1) / d;
            p5_lo = p5_lo / 25;
            p5_hi = (p5_hi + 24) / 25;
        }
        l32_hi += 2; /* rigorous tail bound */
        /* Verify P0_LO <= 1 + l2_lo/l32_hi and 1 + l2_hi/l32_lo <= P0_HI via exact dyadic integer comparison.
         * P0_LO and P0_HI lie in (2, 3), so ldexp(x, 51) is an exact integer in [2^52, 3*2^51]. */
        u128 p0_lo_i = (u128)(uint64_t)ldexp(P0_LO, 51);
        u128 p0_hi_i = (u128)(uint64_t)ldexp(P0_HI, 51);
        if (!((double)p0_lo_i == ldexp(P0_LO, 51) && (double)p0_hi_i == ldexp(P0_HI, 51))) {
            fprintf(stderr, "FATAL: P0_LO/HI dyadic scaling check failed\n");
            return 0;
        }
        /* Check p0_lo_i * l32_hi <= 2^51 * (l32_hi + l2_lo) and 2^51 * (l32_lo + l2_hi) <= p0_hi_i * l32_lo.
         * Shift l2/l32 right by 32 bits (keeping 68 fractional bits, ~20 decimal digits) to avoid 128-bit overflow:
         * 53 + 68 = 121 < 128 bits. */
        u128 s_l2_lo  = l2_lo >> 32;
        u128 s_l2_hi  = (l2_hi >> 32) + 1;
        u128 s_l32_lo = l32_lo >> 32;
        u128 s_l32_hi = (l32_hi >> 32) + 1;
        u128 TWO51 = ((u128)1) << 51;
        if (!(p0_lo_i * s_l32_hi <= TWO51 * (s_l32_hi + s_l2_lo) &&
              TWO51 * (s_l32_lo + s_l2_hi) <= p0_hi_i * s_l32_lo)) {
            fprintf(stderr, "FATAL: exact 100-bit proof of p0 in [P0_LO, P0_HI] failed\n");
            return 0;
        }
    }
    /* Also verify add_up midpoint-radius witness [-2^-53, 1], M = 1/2 - 2^-54 under FE_UPWARD */
    {
        double m_w = 0.5 - ldexp(1.0, -54);
        double e1_w = add_up(1.0, -m_w);
        double e2_w = add_up(m_w, ldexp(1.0, -53));
        double expected_up = 0.5 + ldexp(1.0, -53);
        if (!(e1_w == expected_up && e2_w == expected_up)) {
            fprintf(stderr, "FATAL: add_up midpoint-radius witness failed\n");
            return 0;
        }
    }
    /* Check P0M1 = P0 - 1 and P0M2 = P0 - 2 */
    iv p0_iv = iv_make(P0_LO, P0_HI);
    iv pm1_check = iv_sub(p0_iv, iv_pt(1.0));
    iv pm2_check = iv_sub(p0_iv, iv_pt(2.0));
    if (!(P0M1_LO <= iv_lo(pm1_check) && P0M1_HI >= iv_hi(pm1_check))) {
        fprintf(stderr, "FATAL: P0M1 does not enclose P0 - 1\n");
        return 0;
    }
    if (!(P0M2_LO <= iv_lo(pm2_check) && P0M2_HI >= iv_hi(pm2_check))) {
        fprintf(stderr, "FATAL: P0M2 does not enclose P0 - 2\n");
        return 0;
    }
    /* 5. Identity 2^q0 = 3 and 3^(p0-1) = 2^p0 */
    iv q0_iv = iv_div_pos_den(l3, l2);
    iv two_q0 = iv_pow_pos(iv_pt(2.0), iv_lo(q0_iv), iv_hi(q0_iv));
    if (!(iv_lo(two_q0) <= 3.0 && iv_hi(two_q0) >= 3.0)) {
        fprintf(stderr, "FATAL: 2^q0 does not enclose 3\n");
        return 0;
    }
    iv three_r = iv_pow_pos(iv_pt(3.0), P0M1_LO, P0M1_HI);
    iv two_p0  = iv_pow_pos(iv_pt(2.0), P0_LO, P0_HI);
    if (!(iv_lo(three_r) <= iv_hi(two_p0) && iv_lo(two_p0) <= iv_hi(three_r))) {
        fprintf(stderr, "FATAL: 3^(p0-1) and 2^p0 do not overlap\n");
        return 0;
    }
    /* 6. Subnormal & deep-underflow outward-rounding test for iv_exp_pt:
     * Exact exp(-720) = 2.03223080242429315...e-313 lies strictly between
     * 0x0.0000993b4dc95p-1022 and 0x0.0000993b4dc96p-1022 (both subnormal < DBL_MIN). */
    iv e_sub = iv_exp_pt(-720.0);
    if (!(iv_lo(e_sub) > 0.0 && iv_lo(e_sub) < DBL_MIN && iv_hi(e_sub) < DBL_MIN &&
          iv_lo(e_sub) <= 0x0.0000993b4dc95p-1022 && 0x0.0000993b4dc96p-1022 <= iv_hi(e_sub))) {
        fprintf(stderr, "FATAL: iv_exp_pt(-720.0) subnormal enclosure failed ([%.17e, %.17e])\n",
                iv_lo(e_sub), iv_hi(e_sub));
        return 0;
    }
    if (!(iv_lo(iv_log_pt(iv_lo(e_sub))) <= -720.0 && -720.0 <= iv_hi(iv_log_pt(iv_hi(e_sub))))) {
        fprintf(stderr, "FATAL: iv_log_pt(iv_exp_pt(-720.0)) round-trip failed\n");
        return 0;
    }
    iv e_under = iv_exp_pt(-1000.0);
    if (!(iv_lo(e_under) == 0.0 && iv_hi(e_under) > 0.0)) {
        fprintf(stderr, "FATAL: iv_exp_pt(-1000.0) deep-underflow enclosure failed\n");
        return 0;
    }
    return 1;
}

#endif
