# Certificate for Theorem 6.1 (LOSS < GAIN for all B>=350, t in [t0,t1] within [0,0.054]). Pure ball arithmetic.
# All constants are evaluated at B0 = 350; Section 6.5 shows that LOSS(B)/B does not increase. Item numbers refer to large_field.md.
from geom import *
import numpy as np
from flint import arb_mat
from tail_averages import B0, C, LAM, RHOSUP, RSUP
ONE = arb(1); PI2 = PI * PI; RA, RB, RC = arb("0.32"), arb("0.37"), arb("0.39"); BB = arb(B0); TB = 2 * BB
NQ = 10                                              # number of radial steps of [0,RA]
RQ = [arb(q) / 100 for q in (34, 35, 36)]; RP = [(arb("0.36"), arb("0.40")), (arb("0.39"), arb("0.43")), (arb("0.42"), arb("0.45"))]


def U(x): return arb(finite(arb(x)).upper())         # upper end-point, finite
def mx(*q):
    q = [U(x) for x in q]; m = q[0]
    for x in q[1:]: m = x if x > m else m
    return m
def req(cond, what):
    if not cond: raise EnclosureError("tail_near: " + what)


def circle_data(t, K=80, N=401, parts=8):
    """A.3: m-balls and bounds S(j,r,p,q) of sum (2k)^p(2k-1)^q |H_{2k}^{(j)}| r^{2k-p-q}; sector constants of Phi and of d/dt Phi near 0; max of +-h on circles"""
    T0, T1 = arb(t.lower()), arb(t.upper()); data = []; h01 = []; h01t = []; m = None
    for i in range(parts):
        mi, H = centre(iv(T0 + (T1 - T0) * i / parts, T0 + (T1 - T0) * (i + 1) / parts), K, N); mi = coef(mi); mi = (mi[0], mi[1], 2 * mi[2])
        m = mi if m is None else tuple(p.union(q) for p, q in zip(m, mi))
        H = [coef(h) for h in H[1:]]; h01.append((H[0][0], H[1][0])); h01t.append((H[0][1], H[1][1]))
        data.append([(abs(h[0]), abs(h[1]), 2 * abs(h[2])) for h in H])
    y = arb("0.46")
    def S(j, r, p=0, q=0):
        r = arb(r); x = (r / y)**2; vals = []
        for H in data:
            v = arb(0); pw = r**(2 - p - q)
            for k in range(1, K + 1): v += (2 * k)**p * (2 * k - 1)**q * H[k - 1][j] * pw; pw = pw * r * r
            vals.append(v)
        return U(mx(*vals) + arb(TAILC) * TAILT[j] * (2 * K + 4)**(p + q) * x**(K + 1) / (1 - x)**3 / r**(p + q))
    def rest(j, r):                                  # sum_{k>=3} |H_{2k}^{(j)}| r^{2k}
        r = arb(r); x = (r / y)**2
        return U(mx(*[sum((H[k][j] * r**(2 * k + 2) for k in range(2, K)), arb(0)) for H in data]) + arb(TAILC) * TAILT[j] * x**(K + 1) / (1 - x))
    def sectors(r, ns=16):                           # Phi <= m - c_l |z|^2 for |z|<=r in the l-th of 16 sectors of a quadrant
        r = arb(r); out = []
        for l in range(ns):
            th = iv(arb(l) / ns, arb(l + 1) / ns) * PI / 2; c2, c4 = (2 * th).cos(), (4 * th).cos()
            out.append(lo(ONE / 4 - mx(*[h1 * c2 + mx(arb(0), h2 * c4) * r**2 for h1, h2 in h01]) - rest(0, r) / r**2))
        return out
    def sectors_t(r, ns=16):                         # |d/dt(Phi-m)| <= w_l |z|^2
        r = arb(r); out = []; s2 = iv(0, 1) * r**2
        for l in range(ns):
            th = iv(arb(l) / ns, arb(l + 1) / ns) * PI / 2; c2, c4 = (2 * th).cos(), (4 * th).cos()
            out.append(U(mx(*[abs(h1 * c2 + h2 * c4 * s2) for h1, h2 in h01t]) + rest(1, r) / r**2))
        return out
    def ext(r, sgn, ns=64):                          # max over |z|=r of sgn*(Phi-m+|z|^2/4)
        r = arb(r)
        return U(mx(*[sgn * (h1 * r**2 * (2 * th).cos() + h2 * r**4 * (4 * th).cos()) for l in range(ns) for th in [iv(arb(l) / ns, arb(l + 1) / ns) * PI / 2] for h1, h2 in h01]) + rest(0, r))
    return m, S, sectors, sectors_t, ext


def integrals(B, t0, t1, rb, ra, fields):
    """(6.6): upper bounds, for all t in [t0,t1], of the integrals over |z|>=rb of e^{-2B Phi} times the listed weights; coefficients of the g_n"""
    TB = 2 * B; t = iv(t0, t1); tm = (t0 + t1) / 2; hw = mx(arb(t1) - arb(tm), arb(tm) - arb(t0)); a = t.exp(); b = (-t).exp(); xi = [0.]; d = 2e-4
    while xi[-1] + d < .012: xi.append(xi[-1] + d); d *= 1.3
    xi += [.012 + (.5 - .012) * i / 52 for i in range(53)]; xi[-1] = .5; n = len(xi); X = [ONE / 2 - arb(x) for x in xi]; am = arb(tm).exp()
    R = (-2 * arb(tm)).exp(); N = 160
    def table(A, r):                                 # lower bounds of Phi_{tm}: cos in the row coordinate, cosh in the column coordinate
        CM = arb_mat(n, N, [(4 * (-1)**j / ((2 * j + 1) * PI)**3) * ((2 * j + 1) * PI * x).cos() for x in X for j in range(N)])
        D = arb_mat(N, n, [(((2 * j + 1) * PI * r * (x - ONE / 2)).exp() + (-(2 * j + 1) * PI * r * (x + ONE / 2)).exp()) / (1 + (-(2 * j + 1) * PI * r).exp()) for j in range(N) for x in X])
        P = CM * D; tl = 1 / PI**3 / arb(2 * N - 1)**2
        return [[A * A * ((ONE / 4 - X[i] * X[i]) / 2 - P[i, j] - tl) for j in range(n)] for i in range(n)]
    # moved to the t-cell by F2
    P1, P2 = table(am, R), table(1 / am, 1 / R); f = (-2 * hw).exp()
    F = [[pos0((P1[i][j] if xi[j] >= xi[i] else P2[j][i]) * f) for j in range(n)] for i in range(n)]
    def E(p, q):                                     # mean of exp(-TB*(p+(q-p)u)), u in [0,1]
        if q < p: p, q = q, p
        d = TB * (q - p); return U((-TB * p).exp()) if d < arb("1e-6") else U((-TB * p).exp() * (1 - (-d).exp()) / d)
    zz, ww = [], []                                  # least squares for g_0, g_2, g_4 in floating point (any coefficients are admissible)
    for i in range(n - 1):
        for j in range(n - 1):
            z = (.5 - (xi[i] + xi[i + 1]) / 2) * math.exp(tm) + 1j * (.5 - (xi[j] + xi[j + 1]) / 2) * math.exp(-tm)
            if abs(z) >= float(rb): zz.append(z); ww.append((xi[i + 1] - xi[i]) * (xi[j + 1] - xi[j]) * float(E(F[i][j], F[i + 1][j])) + 1e-9)
    zz = np.array(zz); s = np.sqrt(np.array(ww)); g = {}; BM = np.array([zz, zz**3, zz**5, zz**7]).T * s[:, None]
    for k in (0, 2, 4):
        r = s * zz**(-k - 1); g[k] = [arb(float(q)) for q in np.linalg.lstsq(np.r_[BM.real, BM.imag], np.r_[r.real, r.imag], rcond=None)[0]]
    xs = [arb(ra) * (q + 1) / NQ for q in range(NQ)]
    keys = ['1', 'm4', 'm6', 'm10', 'm14', 'K1', 'K2', 'p0', 'p2', 'p4'] + [(c, q) for c, m in (('Q', NQ), ('R', 3), ('P', 3)) for q in range(m)]
    J = {k: arb(0) for k in keys}; rb2 = arb(rb)**2
    for i in range(n - 1):
        for j in range(n - 1):
            Xc, Yc = ONE / 2 - iv(xi[i], xi[i + 1]), ONE / 2 - iv(xi[j], xi[j + 1]); z = acb(Xc * a, Yc * b); r2 = z.real**2 + z.imag**2
            if r2 < rb2: continue
            e1, e2 = E(F[i][j], F[i + 1][j]), E(F[i][j], F[i][j + 1])
            mass = 4 * (e1 if e1 < e2 else e2) * (arb(xi[i + 1]) - arb(xi[i])) * (arb(xi[j + 1]) - arb(xi[j])); q = lo(r2); q = q if q > rb2 else rb2
            J['1'] += mass
            for k, e in (('m4', 2), ('m6', 3), ('m10', 5), ('m14', 7)): J[k] += mass / q**e
            z2 = z * z; zi = 1 / z
            for k, nm in ((0, 'p0'), (2, 'p2'), (4, 'p4')):
                c = g[k]; J[nm] += mass * U(abs(zi**(k + 1) - z * (c[0] + z2 * (c[1] + z2 * (c[2] + z2 * c[3])))))**2
            if not fields: continue
            for l in range(3):
                if q > RQ[l]**2: J[('R', l)] += mass / (q * (q - RQ[l]**2)**2)
                s1, R1 = RP[l]
                if not up(r2) < R1**2: J[('P', l)] += mass / ((q.sqrt() if q > R1**2 else R1) - s1)**2
            for l in range(NQ): J[('Q', l)] += mass / (q * (q - xs[l]**2)**2)
            V, V1, V2, Vt, Vt1 = [abs(o) for o in field(t, Xc, Yc)]; r = q.sqrt()
            J['K1'] += mass * (V1 / r**3 + 3 * V / r**4)**2
            J['K2'] += mass * ((V1**2 + V * V2 + Vt1) / r**3 + 3 * (3 * V * V1 + Vt) / r**4 + 12 * V**2 / r**5)**2
    return {k: U(v) for k, v in J.items()}, g


def pos0(x): x = lo(x); return x if x > 0 else arb(0)


def field_sup(t):
    """suprema of |V|, |V'|, |V''|, |dV/dt|, |dV'/dt| over |z|>=RA; supremum of |V'+1/(pi z^2)| over the boundary (= over R_t)"""
    a = t.exp(); b = (-t).exp(); s = [arb(0)] * 5; n = 80; r2 = RA**2; c1 = arb(0)
    for i in range(n // 4):
        for j in range(n // 4):
            for p in range(4):
                for q in range(4):
                    X, Y = iv(arb(4 * i + p) / (2 * n), arb(4 * i + p + 1) / (2 * n)), iv(arb(4 * j + q) / (2 * n), arb(4 * j + q + 1) / (2 * n))
                    if (U(X) * a)**2 + (U(Y) * b)**2 < r2: continue
                    s = [mx(v, abs(w)) for v, w in zip(s, field(t, X, Y))]
    for i in range(48):
        u = iv(arb(i) / 96, arb(i + 1) / 96)
        for X, Y in ((ONE / 2, u), (u, ONE / 2)): c1 = mx(c1, abs(field(t, X, Y)[1] + 1 / (PI * acb(X * a, Y * b)**2)))
    return s, c1


def run_cell(t0, t1):
    """raises unless LOSS < GAIN (and all side conditions) hold on the t-cell at B0; returns LOSS/GAIN"""
    t = iv(t0, t1); a = t.exp(); b = (-t).exp(); req(0 <= t0 < t1 <= .0540001, "t-range"); J, g = integrals(BB, t0, t1, RB, RA, True)
    m, S, sectors, sectors_t, ext = circle_data(t); rho = 2 / BB; two = 2 * PI
    # ---- 6.1 units and elementary bounds
    cs = sectors(RA); c = cs[0]
    for q in cs: c = q if q < c else c
    # Pb, Pc <= min of Phi on |z|=RB, RC
    ws = sectors_t(RA); al1, al2t = U(S(1, RA) / RA**2), U(S(2, RA) / RA**2)
    Pb, Pc = lo(m[0] - RB**2 / 4 - ext(RB, -1)), lo(m[0] - RC**2 / 4 - ext(RC, -1)); M = TB * m[0]
    # 1/Z <= BZ e^{-M}
    BZ = U(BB / two / (1 - (-BB * b * b / 8).exp())); EZ = TB * arb("1.000000001"); s2 = U(EZ.sqrt()); eM = U((EZ * BZ).sqrt())
    sE = U(eM * (-M / 2).exp()); kap = U(s2 / two); gam = U(arb("0.3713") * a)
    # e^{2B(max_{|z|>=r} Phi - m)}
    eb, ec = U((-TB * Pb).exp()), U((-TB * Pc).exp()); near = U(rho * (gam * BB * rho).exp())
    ue = lambda r: U((TB * (-arb(r)**2 / 4 + ext(r, 1))).exp())
    # ---- 6.2 rings of |zeta|>=RA: weights of e^X/Z; QP bounds int_{|z-zeta|>rho} e^{-X}|z-zeta|^{-2} dz on the rings
    J1 = J['1'] + PI * RB**2 * eb; lgr = two * (1 / rho).log()
    QP = [U(J[('P', l)] + (-TB * pos0(m[0] - R1**2 / 4 - ext(R1, -1))).exp() * lgr) for l, (s1, R1) in enumerate(RP)] + [U(J1 / rho**2)]
    rings = [(RA, RQ[0], 0), (RQ[0], RQ[1], 0), (RQ[1], RQ[2], 0), (RQ[2], RP[1][0], 1), (RP[1][0], RP[2][0], 2), (RP[2][0], None, 3)]
    wr = [U(BZ * ue(p) * (PI * (q**2 - p**2) if q is not None else 1)) for p, q, l in rings]
    s = U(sum(wr, arb(0)).sqrt()); TQ = sum((w * QP[l] for w, (p, q, l) in zip(wr, rings)), arb(0)); ta = U(BZ * ue(RA))
    # ---- radial integrals int_0^RA e^{-lam s^2} s^{2p+1} wt ds averaged over the 16 sectors, wt a nondecreasing step function (Lemma 6.4)
    lams = [TB * q for q in cs]; SH = [RA * k / NQ for k in range(NQ + 1)]; y0 = lo(TB * c * RA**2)
    def I(p, wt=lambda k: ONE, sw=None):
        fac = math.factorial(p)
        req(y0 > p + 1 and wt(NQ - 1) * y0**(p + 1) * (-y0).exp() < arb("0.2") * p * fac * wt(0), "boundary term of a radial integral")
        def G(x, la): y = la * x * x; return fac * sum((y**l / math.factorial(l) for l in range(p + 1)), arb(0)) * (-y).exp() / (2 * la**(p + 1))
        return U(sum(((G(SH[k], la) - G(SH[k + 1], la)) * wt(k) * (sw[l] if sw else 1) for l, la in enumerate(lams) for k in range(NQ)), arb(0)) / len(lams))
    rad = U(BZ * two); Qk = lambda k: J[('Q', k)]; ga = lambda k, e: (1 - SH[k + 1]**2 / RB**2)**(-e)
    # ---- 6.3 a priori constants with (d_v, n_0) <= (0.2, 0.2), justified by Lemma 6.5
    DV0 = N0 = arb("0.2"); lam = BB * U(a)**2 / 2; d1 = arb("0.02"); b2, a2_ = (1 - d1) * b / 2, (1 - d1) * a / 2
    req(b2 - RC > .02, "homothetic rectangles")
    per = lambda j: (PI, PI / 2, 3 * PI / 8)[j] * (((b2 - RC)**(-2 * j - 1) + b2**(-2 * j - 1)) / (b / 2) + ((a2_ - RC)**(-2 * j - 1) + a2_**(-2 * j - 1)) / (a / 2))
    H0, H1, H2 = [U((1, 1, 2)[j] / two * (1 + N0) * (per(j) * lam / (1 - (-lam * d1).exp())).sqrt()) for j in range(3)]
    # ||C sigma||, ||omega||_{|z|<RC}, ||e^{B Phi} v_i||
    rq = arb("0.03"); CS = U(rq * eM + kap * (two * (arb("1.5") / rq).log()).sqrt()); S0c = U(CS + H0 * PI.sqrt() * RC)
    d2 = U(2 * RC * ec * S0c * eM)
    d1v = U(kap * (rad * I(2, Qk)).sqrt())
    uT = U((1 + DV0) * sum(wr[:3], arb(0)).sqrt() + kap * sum((wr[l] * RQ[l]**4 * J[('R', l)] for l in range(3)), arb(0)).sqrt() + d2 + kap * sum((w * QP[l] for w, (p, q, l) in zip(wr[3:], rings[3:])), arb(0)).sqrt() + near * sE)
    dv = U((d1v + d2 + uT + s) / (1 - s)); req(dv < DV0, "d_v")
    gin = lambda k: U(sum((abs(q) * RC**(2 * l + 1) for l, q in enumerate(g[k])), arb(0)) * PI.sqrt() * RC * ec * S0c / two)
    # |c_0|/sqrt E, |c_2/c_0|, |c_4/c_0|
    w0 = U(J['p0'].sqrt() / two + gin(0)); a2, a4 = [U(s2 * (J[nm].sqrt() / two + gin(k)) / (1 - dv)) for k, nm in ((2, 'p2'), (4, 'p4'))]
    mu2 = U(((1 + dv) * (rad * I(1)).sqrt() + kap * (rad * I(3, Qk)).sqrt() + RA * d2)**2)
    Mv = U((1 + dv) * rad * I(1, lambda k: ga(k, 3)) + kap * rad * I(2, lambda k: ga(k, 3) * Qk(k).sqrt()) + d2 * (rad * I(2) * ga(NQ - 1, 6)).sqrt())
    # ---- field and cut-off
    (v0, v1, v2, vt, vt1), c1 = field_sup(t); w = RB - RA; e1 = arb("1.875") / w; e2 = arb("5.7736") / w**2 + e1 / RA; L = U(v1 + e1 * v0)
    D2V = U(v2 + 2 * e1 * v1 + e2 * v0); SecondBound = U(vt1 + e1 * vt + L * L + v0 * D2V); A1 = U(vt1 + v1**2 + v0 * v2); acc = U(vt + v0 * v1)
    gr = RB / 2 + S(0, RB, 1); F1 = mx(RSUP * m[0], abs(m[1]) + S(1, RB) + v0 * gr)
    F2 = mx(RHOSUP * m[0], abs(m[2]) + S(2, RB) + 2 * v0 * S(1, RB, 1) + (vt + L * v0) * gr + (ONE / 2 + S(0, RB, 1, 1)) * v0**2)
    l1 = U(TB * F1 + 2 * v1 + e1 * v0); l2 = U(TB * F2 + 2 * vt1 + e1 * vt + 2 * v0 * D2V)
    # ---- n_j (6.9); the constants kj for sources |zeta|>=RA need |zeta|/|z| <= 2
    req((a * a + b * b).sqrt() / 2 <= 2 * RB, "ratio |zeta|/|z|"); z1 = arb("2.24") * v0 / RB
    kj = [arb(2), U(2 * v1 + L + z1), U(2 * A1 + 2 * v1 * (L + z1) + SecondBound + arb("2.24") * acc / RB + 2 * L * L + arb("4.48") * v0**2 / RB**2)]
    tl = U(sE * near * uT + (EZ * TQ).sqrt() * uT / two); n = [U(kap * Mv * J[q].sqrt() + kj[i] * tl) for i, q in enumerate(('m6', 'K1', 'K2'))]
    req(n[0] < N0, "n_0")
    # ---- h_1, h_3, r_1, r_2, xi_2
    def Iper(k): return U(sum(((2 * b / 100) / (a / 2) / ((a / 2)**2 + (b * y)**2)**(k + 1) + (2 * a / 100) / (b / 2) / ((b / 2)**2 + (a * y)**2)**(k + 1) for i in range(100) for y in [iv(arb(i) / 200, arb(i + 1) / 200)]), arb(0)))
    dl0 = lo(1 - RB / (b / 2))
    hn = lambda k: U(w0 / (1 - dv) / (1 - dv * dv).sqrt() * (1 + n[0]) * (lam * Iper(k) / (1 - (2 * k + 1) / lam - (-lam * dl0).exp())).sqrt())
    h1, h3 = hn(1), hn(3); al4 = 8 / PI2; al2 = U(4 * abs(V1_coeff(t)) / PI); r1, r2 = U(2 / PI * h1), U(al4 * h3 + al2 * h1)
    xi2 = U(al4 * a4 + (al2 + al4 * h1) * a2)
    # ---- averages over |w|^2: Lemma 6.3 and Proposition 6.2
    eps = U(arb("4.5") * EZ * BZ * (mu2 + arb("0.51") * uT**2) / BB**2 + (M**3 + 3 * M * M + 6 * M) * gam * arb("0.51") * sE / BB + eb * S0c**2)
    av = [U(C[j] + LAM[j] * eps) for j in range(5)]; main, nR, cr, nk, nkk = av[0], U(av[1].sqrt()), U(av[2].sqrt()), U(av[3].sqrt()), U(av[4].sqrt())
    k1, k2 = 2 / PI / RB**2, al4 / RB**4 + al2 / RB**2; D1 = U(r1 * n[0] + kap * Mv * 2 / PI * J['m10'].sqrt() + 2 * k1 * tl + n[1])
    D2 = U(r2 * n[0] + kap * Mv * (al4 * J['m14'].sqrt() + al2 * J['m10'].sqrt()) + 2 * k2 * tl + 2 * r1 * n[1] + n[2])
    # ---- inner zone |z|<RB
    g0, g1, g2 = kap / RC + H0, kap / RC**2 + H1, 2 * kap / RC**3 + H2; kb, kk = 2 / PI / RC**2, al4 / RC**4 + al2 / RC**2; ar = PI.sqrt() * RB
    HH1 = U(v1 * g0 + v0 * g1 + kb * g0 + kap * r1 / RC)
    HH2 = U((v1**2 + v0 * v2 + vt1) * g0 + (3 * v0 * v1 + vt) * g1 + v0**2 * g2 + 2 * (v1 * kb * g0 + v0 * (2 * kb / RC * g0 + kb * g1)) + kk * g0 + kap * r2 / RC)
    T0, T1, T2 = U(CS + H0 * ar), U(CS * (L + r1) + ar * (HH1 + v0 * H1)), U(CS * (2 * L * L + SecondBound + 2 * r1 * L + r2) + ar * (HH2 + 2 * v0 * HH1 / (RC - RB) + (vt + L * v0) * H1 + v0**2 * H2))
    In2 = U(eb * ((l2 + l1**2) * T0**2 + 4 * l1 * T0 * T1 + 2 * T1**2 + 2 * T0 * T2))
    # ---- contour term, averages over |u|^2, second level
    gh = kap / RB + H0; ek2 = U(nkk * n[0] + k2 * ((-BB * Pc).exp() * gh * PI.sqrt() * RC + 2 * RC * ec * S0c * gh * PI.sqrt() * RC / (RC - RB)))
    mu4 = U(((1 + dv) * (rad * I(2, sw=[q * q for q in ws])).sqrt() + al1 * (kap * (rad * I(4, Qk)).sqrt() + RA**2 * d2))**2)
    x2 = U(TB**2 * mu4 + (l1 + TB * abs(m[1]))**2 * uT**2); x = U(x2.sqrt()); tt = U(TB * al2t * mu2 + (l2 + TB * abs(m[2])) * uT**2)
    lg = (arb("1.5") / rho).log()
    fr = (J['m4'] * rad * I(1, lambda k: ga(k, 2) * (1 + SH[k + 1]**2 / RB**2)) + ta * J1 * (4 * PI * lg + 2 / RB**2) + eb * PI * RB**2 * BZ * two * lg) / (4 * PI2)
    theta = U(EZ * (fr.sqrt() + near * BZ.sqrt() * (-M / 2).exp())**2); req(theta < 1, "theta")
    # ---- cross term
    wV = arb(0)                                      # |V-1/(pi z)| <= wV|z| for |z|<=RB (Schwarz)
    for i in range(120):
        an = iv(arb(i) / 120, arb(i + 1) / 120) * PI / 2
        wV = mx(wV, abs(field(t, RB * an.cos() / a, RB * an.sin() / b)[0] - 1 / (PI * acb(RB * an.cos(), RB * an.sin()))) / RB)
    fz2 = (kap * 4 * (1 / PI + wV * RA**2) * (rad * I(2, lambda k: Qk(k) / (RC**2 - SH[k + 1]**2)**2)).sqrt() + 2 * a2 * (1 + dv) * wV * (rad * I(2)).sqrt())**2
    for p, q, Qs in [(RA, RQ[0], J[('R', 0)]), (RQ[0], RQ[1], J[('R', 1)]), (RQ[1], RQ[2], J[('R', 2)]), (RQ[2], RB, J1 / (RC**2 * (RC**2 - RB**2)**2))]:
        fz2 += ((1 / (PI * p) + wV * q) * (2 * a2 * (1 + dv) * q + kap * 4 * q**3 * Qs.sqrt() / (RC**2 - q**2)))**2 * BZ * ue(p) * PI * (q**2 - p**2)
    r16 = arb("0.16"); P32, P24 = lo(m[0] - RA**2 / 4 - S(0, RA)), lo(m[0] - arb("0.24")**2 / 4 - S(0, arb("0.24"))); V16 = 1 / (PI * r16) + wV * RB
    W16 = 1 / (PI * r16**2) + c1; req(P24 > P32 > Pc, "ordering of the minima")
    small = U((1 / PI + wV) * eM * S0c * (1000 * ec + 125000 * (-TB * P32).exp()) + V16 * eM * ec * S0c)
    xv = U(2 * a2 / PI * (dv + (1 + dv) * s) + fz2.sqrt() + small)
    pcut = m[0] - c * r16**2; e16 = arb("1.875") / arb("0.06"); cut = e16 * V16 * S0c * (BB * (pcut - 2 * P24)).exp()
    inm = U((-BB * Pb).exp() * ((l1 + 2 * BB * gam * V16 + W16) * T0 + T1 + V16 * (eM + ar * H1)) + cut)
    mm = U(((cr + D1)**2 + inm**2).sqrt()); cross = U(2 / (1 - theta) * (theta.sqrt() * mm + x + xv)**2 - x2)
    # ---- side conditions for the scaling argument 6.5: each exponent exceeds the power of B it multiplies
    exps = dict(eb=TB * Pb - 8, ec=TB * Pc - 8, eB=BB * Pb - 6, eC=BB * Pc - 5, cut=BB * (2 * P24 - pcut) - 4, e32=TB * P32 - 6, ra=-(ue(RA).log()) - 6, q=-(ue(RP[2][0]).log()) - 8, M=M / 2 - 8)
    for k, v in exps.items(): req(v > 0, "exponent " + k)
    loss = U(main + 2 * r1**2 + 2 * (1 + dv) * xi2 + 2 * dv * r2 + 2 * ek2 + 4 * (nR + nk) * D1 + 2 * D1**2 + 2 * D2 + cross + tt + In2)
    gain = lo(-TB * m[2]); req(loss < gain, f"LOSS {loss} GAIN {gain}")
    run_cell.info = dict(main=main, r1sq=2 * r1**2, xi2=2 * (1 + dv) * xi2, D=4 * (nR + nk) * D1 + 2 * D1**2 + 2 * D2, cross=cross, rest=tt + In2 + 2 * dv * r2 + 2 * ek2, loss=loss, gain=gain, theta=theta, dv=dv, n0=n[0], small=small, inm=inm, **{"x_" + k: v for k, v in exps.items()})
    return uu(loss / gain)
