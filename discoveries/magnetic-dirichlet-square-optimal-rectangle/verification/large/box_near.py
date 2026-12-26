# Certificate for Theorem 5.1 (LOSS < GAIN on boxes [B1,B2]x[t0,t1]); all item numbers refer to large_field.md.
# Every quantity is an upper bound unless its name ends in _lo. Arithmetic: double precision with a running error bound (err.py, Appendix B).
from geom import *
from grids import *
RA, RB, RC, R5, R1, R2, RO = [X(x) for x in (.2945, .38, .3955, .3676, .12, .2085, .213)]; need(R1 < R2 and R2 < RO and RO < RA and RA < R5 and R5 < RB and RB < RC, "radii")
NB = 84; NU = NB - 2                        # radial bins of [0,RC]; the remainders of Lemma 5.2 are computed on the first NU bins
MR, NTH = 3, 40                             # polar grid: MR sub-bins per bin, NTH angles per quadrant
step = lambda x: 10 * x**3 - 15 * x**4 + 6 * x**5
hi = lambda *x: X(max(uu(abs(q)) for q in x))                        # exact bound of the moduli of balls


def fld(t, z):
    """V, V', dV/dt at exact points z (series of A.1 as in geom.field; 1.5e-11 bounds the modulus of the remainder of each series)"""
    a = exp(X(t)); R = exp(-2 * X(t)); w = pi * z / a; u = exp(2j * w); d = 1 - u; cot = -1j * (1 + u) / d; cs2 = -4 * u / (d * d)
    qt = 4 * pi * R; S0 = S1 = T0 = 0.
    for n in range(1, 15):
        x = -2 * pi * n * R; om = 1 / (1 - exp(x)); Ep, Em = exp(x + 2j * n * w), exp(x - 2j * n * w); sn, cn = (Ep - Em) * (-.5j), (Ep + Em) / 2
        S0 = S0 + om * sn; S1 = S1 + n * om * cn; T0 = T0 + n * qt * om * om * sn
    S0, S1, T0 = [widen(q, 1.5e-11) for q in (S0, S1, T0)]
    return z + (cot + 4 * S0) / a, 1 + (8 * pi * S1 - pi * cs2) / a**2, (w * cs2 - cot - 4 * S0 + 4 * T0 - 8 * w * S1) / a


def corner(t, eps):
    """(r, rho): |Phi~'| <= r Phi and |Phi~''| <= rho Phi in the corner square of scaled size eps (5.4, maximum principle)"""
    r = p = 0.; c = arb(1) / 2 - arb(eps) * (1 + arb(1e-9)); e = arb(eps) * (1 + arb(1e-9))
    for flip in (0, 1):
        for i in range(40):
            u = iv(arb(1) / 2 - e * (i + 1) / 40, arb(1) / 2 - e * i / 40); G, Gx, Gy, F = jets(t, *((u, c) if flip else (c, u)))
            g = Gx if flip else Gy
            r = max(r, uu(abs(g[1] / g[0]))); p = max(p, uu(abs(g[2] / g[0])))
    for i in range(6):
        for j in range(6):
            V, V1, V2, Vt, Vt1 = field(t, iv(arb(1) / 2 - e * (i + 1) / 6, arb(1) / 2 - e * i / 6), iv(arb(1) / 2 - e * (j + 1) / 6, arb(1) / 2 - e * j / 6))
            r = max(r, uu(abs(2 * V1.real))); p = max(p, uu(abs(2 * (V1 * V1.conjugate()).real + 2 * (Vt1 + V1 * V1 + V * V2).real)))
    return r, p


class NearCell:
    """data of one t-cell that do not depend on B"""

    def __init__(s, t0, t1, n, nc, no):
        s.t0, s.t1 = t0, t1; s.a = exp(X(t1)); s.b = exp(-X(t1)); s.a_lo = exp(X(t0))
        need(less(.02, .98 * s.b / 2 - RC), "homothetic rectangles")
        s.G = Grid(t0, t1, n); s.g = Grid(t0, t1, nc, d0=1.5e-3, q=1.6); s.g2 = Grid(t0, t1, no, d0=1e-3, q=1.4); s.group = None
        s.taylor(); s.fields(); s.radial(); s.cells(); s.cauchy(); s.outer(); s.inner_points()

    # ---- Taylor data: bounds on radial bins and the polar grid
    def taylor(s):
        K = 80; m, Hc, He = taylor(s.t0, s.t1, K, 401, parts=4); s.Hc, s.He = Hc, He; s.m_lo, s.m_up = X(dn(m[0])), X(uu(m[0]))
        s.m1 = hi(m[1]); s.m2 = X(uu(m[2])); s.m2abs = X(-dn(m[2])); need(s.m2 < 0, "m2")
        s.P = Polar(Hc, He, RC, NB * MR, NTH); s.bin = np.repeat(np.arange(NB), MR); s.R = s.P.r[::MR]; r = s.R[1:]; A = abs(Hc) + He
        def S(j, p=0, q=0):         # sum_k (2k)^p (2k-1)^q |H_{2k}^{(j)}| r^{2k-p-q}
            x = (r / .4599)**2; tl = TAILC * TAILT[j] * (2 * K + 4)**(p + q) * x**(K + 1) / (1 - x)**3 / r**(p + q)
            return sum((A[k - 1, j] * ((2 * k)**p * (2 * k - 1)**q) * r**(2 * k - p - q) for k in range(1, K + 1)), tl)
        # |grad Phi|, |Phi_t-m'|, |Phi_tt-m''|, |grad Phi_t|, |D^2 Phi|
        s.gr = r / 2 + S(0, 1); s.S1, s.S2 = S(1), S(2); s.gr1 = S(1, 1); s.hs = .5 + S(0, 1, 1)

    def fields(s):
        """c0..: maxima over dR_t of the regular parts V-1/(pi z), V'+1/(pi z^2), V''-2/(pi z^3), dV/dt, dV'/dt (maximum principle, (4.2))"""
        t = iv(s.t0, s.t1); a = t.exp(); b = (-t).exp(); W = [[] for _ in range(5)]; n = 48
        for i in range(n):
            u = iv(arb(i) / (2 * n), arb(i + 1) / (2 * n))
            for x, y in ((arb(1) / 2, u), (u, arb(1) / 2)):
                V, V1, V2, Vt, Vt1 = field(t, x, y); q = 1 / acb(x * a, y * b)
                for l, w in zip(W, (V - q / PI, V1 + q * q / PI, V2 - 2 * q * q * q / PI, Vt, Vt1)): l.append(w)
        s.c0, s.c1, s.c2, s.ct, s.ct1 = [hi(*l) for l in W]; s.V1c = hi(V1_coeff(t))

    def radial(s):
        """(5.3): bounds on the radial bins for V, V', V'', dV/dt, the cut-off nu=1-eta and the field nu V"""
        r0, r1 = s.R[:-1], s.R[1:]; r0s = maximum(r0, 1e-9); w = RB - RA; x0 = clip((r0 - RA) / w, 0, 1); x1 = clip((r1 - RA) / w, 0, 1)
        on = r1 > RA; act = on & (r0 < RB); one = X(np.ones(NB))
        s.nu = where(on, step(x1), 0.); s.eta = where(r0 < RB, 1 - step(x0), 0.); xm = minimum(maximum(.5, x0), x1)
        s.et1 = where(act, 30 * (xm * (1 - xm))**2 / w, 0.); s.et2 = where(act, minimum(5.7736, 60 * x1) / w**2, 0.)
        s.VV = 1 / (pi * r0s) + s.c0 * r1 / (s.b / 2); s.W1 = 1 / (pi * r0s**2) + s.c1; s.W2 = 2 / (pi * r0s**3) + s.c2
        s.Wt = s.ct * r1 / (s.b / 2)
        f = lambda q: where(on, s.nu * where(on, q, 0.), 0.); e = s.et1
        # |d nuV|, |dbar nuV|, |nu V|, |D(nu V)|
        s.dV = f(s.W1) + e * s.VV / 2; s.dbV = e * s.VV / 2; s.vt = f(s.VV); s.L_loc = s.dV + s.dbV
        # acceleration of the cut-off flow
        s.acc = f(s.Wt) + s.vt * s.L_loc
        # |Phi~''-m''|
        s.F2 = s.S2 + 2 * s.vt * s.gr1 + s.vt**2 * s.hs + s.acc * s.gr
        # |D^2(nu V)|, |(ln det)''|
        s.D2 = 2 * f(s.W2) + 3 * e * s.W1 + (s.et2 + e / r0s) * s.VV; s.dd = 2 * f(s.ct1 * one) + e * s.Wt + s.vt * s.D2
        # Lipschitz constant of nu V on R_t
        s.hi = 1 / (pi * RB**2) + s.c1; s.L = maximum(s.L_loc[on].max(), s.hi)
        # ... of its acceleration
        l2 = f(s.ct1 * one) + e * s.Wt + s.L_loc**2 + s.vt * s.D2
        s.A1 = s.ct1 + s.hi**2 + (1 / (pi * RB) + s.c0) * (2 / (pi * RB**3) + s.c2); s.SecondBound = maximum(l2[on].max(), s.A1)

    def binof(s, r, side):
        """number of the radial bin that contains r (exact comparisons; the smaller number at a common end-point if side is 'left')"""
        return np.clip(np.searchsorted(s.R.v, r.v, side) - 1, 0, NB - 1)

    def rad(s, arr, G):
        """cell-wise maximum of a function given on radial bins (cells beyond RC take the last bin)"""
        i0, i1 = s.binof(G.rlo, "right"), s.binof(G.rhi, "left"); v = maximum(arr[i0], arr[i1])
        for q in range(1, int((i1 - i0).max())): v = maximum(v, arr[np.minimum(i0 + q, i1)])
        return v

    def cells(s):
        """data on the coarse grid g of the pair sums"""
        g = s.g; s.z = g.z.ravel(); s.hh = h = g.h.ravel(); s.Pup = g.Nup[1:, 1:]; s.rl, s.rh = g.rlo.ravel(), g.rhi.ravel()
        V, W, Vt = fld(g.tm, s.z); r = maximum(s.rl, 1e-3); hw = g.hw * 1.01
        s.V, s.W = V, W; s.eV = h * (1 / (pi * r**2) + s.c1) + hw * s.ct; s.eW = h * (2 / (pi * r**3) + s.c2) + hw * s.ct1
        rz = g.r.ravel(); s.Vc = where(ub(rz) > RA, step(clip((rz - RA) / (RB - RA), 0, 1)) * V, 0.); LV = s.rad(s.L_loc, g).ravel()
        LV = where(s.rh > RB, maximum(LV, 1 / (pi * maximum(r, RB)**2) + s.c1), LV)
        s.eVc = LV * h + hw * s.ct * (s.rh > RA); s.absV = abs(V) + s.eV
        ac = where(s.rh > RB, s.ct + minimum(s.absV, 1 / (pi * r) + s.c0) * minimum(abs(W) + s.eW, 1 / (pi * r**2) + s.c1), 0.)
        s.accc = where(s.rl < RB, maximum(ac, s.rad(s.acc, g).ravel()), ac); s.colbin = s.binof(s.rh, "left")

    # ---- Lemma 5.3: constants h_j(r), h^_n of Cauchy's formula on homothetic rectangles
    def cauchy(s):
        s.d1 = X(.02); b2, a2 = (1 - s.d1) * s.b / 2, (1 - s.d1) * s.a_lo / 2; hb, ha = s.b / 2, s.a_lo / 2; cj = (pi, pi / 2, 3 * pi / 8)
        s.per = [cj[j] * (((b2 - RB)**(-2 * j - 1) + b2**(-2 * j - 1)) / hb + ((a2 - RB)**(-2 * j - 1) + a2**(-2 * j - 1)) / ha) for j in range(3)]
        N = 400; y = X(np.arange(N) * 1.) / (2 * N)      # left end-points of a decreasing integrand
        s.Ip = [(2 * s.a / N / (hb**2 + (s.a_lo * y)**2)**(n + 1) / hb).sum() + (2 * exp(-X(s.t0)) / N / (ha**2 + (s.b * y)**2)**(n + 1) / ha).sum() for n in (1, 3)]
        # h_0(r)/h_0(RB)
        s.hrat = lambda G: sqrt((lambda r: pi * ((1 / (b2 - r) + 1 / b2) / hb + (1 / (a2 - r) + 1 / a2) / ha))(clip(G.rhi, RB, RC)) / s.per[0])

    def outer(s):
        """5.4: on the cells of g2 meeting |z|>=RB: Phi~' and Phi~'' = c + (linear, at most l) + (rest, at most a), all t of the cell; exact numbers"""
        g = s.g2; n = len(g.mid); xi = g.xi; dx = np.diff(xi) / 2; eps = float(xi[xi <= .05].max()); t = iv(s.t0, s.t1)
        rr, pp = corner(t, eps); O = np.zeros((6, n, n)); ea, eb = t.exp(), (-t).exp(); T0, T1 = arb(s.t0), arb(s.t1)
        ns = max(1, int(math.ceil((s.t1 - s.t0) / 2.6e-4))); tt = [iv(T0 + (T1 - T0) * i / ns, T0 + (T1 - T0) * (i + 1) / ns) for i in range(ns)]
        h2 = arb(1) / 2
        for i in range(n):
            for j in range(n):
                if g.rhi[i, j] < RB: continue
                if xi[i + 1] <= eps and xi[j + 1] <= eps:
                    ph = g.Nup[i + 1, j + 1]; O[1, i, j] = ub(X(rr) * ph).v; O[4, i, j] = ub(X(pp) * ph).v; continue
                Gc, Gx, Gy, _ = jets(t, h2 - iv(xi[i], xi[i + 1]), h2 - iv(xi[j], xi[j + 1]))
                Q = [jets(q, h2 - arb(g.mid[i]), h2 - arb(g.mid[j]))[0] for q in tt]; hx, hy = arb(dx[i]) * ea, arb(dx[j]) * eb
                for k in (1, 2):
                    l = min(dn(m[k]) for m in Q); u = max(uu(m[k]) for m in Q); q = 3 * (k - 1); O[q, i, j] = c = (l + u) / 2
                    O[q + 1, i, j] = ub(maximum(X(u) - c, X(c) - l) + X(uu(arb(Gx[k].rad()) * hx + arb(Gy[k].rad()) * hy))).v
                    O[q + 2, i, j] = uu(abs(arb(Gx[k].mid())) * hx + abs(arb(Gy[k].mid())) * hy)
        s.o = [X(x).ravel() for x in O]

    def point(s, z, h, bins):
        """psi = Phi~'-m' and div(nu V) on cells with exact points z, |z|<RC, and radii h: (value, error, value, error)"""
        K = s.Hc.shape[0]; z2 = z * z; d0 = d1 = 0.; pw = z2
        for q in range(K): d1 = d1 + s.Hc[q, 1] * pw; d0 = d0 + 2 * (q + 1) * s.Hc[q, 0] * pw / z; pw = pw * z2
        gradc = -z / 2 + d0.conj(); V, W, _ = fld(s.G.tm, z); r = abs(z); w = RB - RA; x = clip((r - RA) / w, 0, 1); m = ub(r) > RA
        nu = where(m, step(x), 0.); e = where(m, 30 * (x * (1 - x))**2 / w, 0.)
        psi = d1.real + nu * (V * gradc.conj()).real; dv = 2 * nu * W.real + e * (V * z.conj()).real / r; rb_ = s.R[1:]
        on = rb_ > RA; hw = s.G.hw * 1.01
        # gradient of psi; Taylor tail (value; divided by r: gradient)
        Lp = s.gr1 + s.L_loc * s.gr + s.vt * s.hs; tl = TAILC * 50 * (2 * K + 4) * (rb_ / .4599)**(2 * K + 2) / (1 - (rb_ / .4599)**2)**2
        e1 = sum((s.He[k - 1, 1] * rb_**(2 * k) for k in range(1, K + 1)), tl); e0 = sum((s.He[k - 1, 0] * 2 * k * rb_**(2 * k - 1) for k in range(1, K + 1)), tl / rb_)
        et = e1 + s.vt * e0 + hw * (s.S2 + s.vt * s.gr1 + s.ct * s.gr * on); ed = hw * (2 * s.ct1 * on + s.et1 * s.ct)
        return psi, h * bins(Lp) + bins(et), dv, h * bins(s.D2) + bins(ed)

    def inner_points(s):
        # cells of g meeting |z|<RB; the values on the other cells are not used
        a = np.abs(s.z.v); far = a >= .999 * RC.v; need(np.all(s.rl.v[far] >= RB.v), "inner cells")
        s.pt = s.point(X(np.where(far, .39 * s.z.v / a, s.z.v)), s.hh, lambda q: s.rad(q, s.g).ravel()); P = s.P
        z = P.rm[:, None] * exp(1j * P.tm)[None, :]
        s.pp = s.point(X(z.v), (P.dr + P.r[1:] * P.dt)[:, None] + X(z.e), lambda q: q[s.bin][:, None])

    # ---- (5.5)-(5.8): kernels on pairs of cells, averaged over +-zeta and over zeta, conj(zeta); rows z, columns zeta; exact upper bounds
    NAMES = ('M0', 'MO', 'MK', 'MG', 'MB', 'MC', 'K1', 'K2', 'N1', 'N2'); WITH_ABS = ('MK', 'MC', 'K1', 'K2', 'N1', 'N2')

    def kernels(s, rho):
        n = s.z.shape[0]
        if s.group is None: s.K, s.aK = [{k: np.empty((n, n)) for k in names} for names in (s.NAMES, s.WITH_ABS)]
        for i in range(0, n, 125):
            I = slice(i, min(i + 125, n)); sq, ab = s.block(rho, I)
            for k in s.NAMES: s.K[k][I] = ub(sq[k]).v
            for k in s.WITH_ABS: s.aK[k][I] = ub(ab[k]).v

    def block(s, rho, I):
        col = lambda x: x[I][:, None]; z = col(s.z); hz = col(s.hh); H = hz + s.hh[None, :]; rl = maximum(col(s.rl), 1e-6)
        rob = maximum(rl, RB * .9); Gz = poly(s.c[0], z); dG = col(dpoly(s.c[0], s.rh)) * hz
        V, eV, aW, aV, acr, Vc, eVc = col(s.V), col(s.eV), col(abs(s.W) + s.eW), col(s.absV), col(s.accc), col(s.Vc), col(s.eVc)
        L, SecondBound, A1 = s.L, s.SecondBound, s.A1; out = col(s.rh) >= RB; inn = col(s.rl) < RB
        sq = {k: 0. for k in s.NAMES}; ab = {k: 0. for k in s.WITH_ABS}
        def add(name, k):
            sq[name] = sq[name] + k**2 / 2
            if name in ab: ab[name] = ab[name] + k / 2
        for cj in (0, 1):
            w = (s.z.conj() if cj else s.z)[None, :]; Vz = (s.Vc.conj() if cj else s.Vc)[None, :]; eVz = s.eVc[None, :]
            dm, dp = z - w, z + w; ad, ap = abs(dm), abs(dp); near = (lb(ad - H) <= rho) | (lb(ap - H) <= rho)
            lm, lp = maximum(ad - H, rho), maximum(ap - H, rho); a, b = 1 / where(near, 1., dm), 1 / where(near, 1., dp)
            im, ip = [1 / lm], [1 / lp]
            for _ in (1, 2): im.append(im[-1] * im[0]); ip.append(ip[-1] * ip[0])
            err = lambda k: k * H / 2 * (im[k] + ip[k]); cap = lambda k: .5 * (im[k - 1] + ip[k - 1])
            c1, c2, e1, e2 = cap(1), cap(2), err(1), err(2); pick = lambda f, g: where(near, f, g)
            # even, odd Cauchy kernel
            k0 = pick(c1, abs(a + b) / 2 + e1); add('M0', k0); add('MO', pick(c1, abs(a - b) / 2 + e1))
            add('MK', pick(c1 + 1 / rob, abs((a + b) / 2 - 1 / z) + e1 + hz / rob**2) * out)
            add('MG', pick(c1 + abs(Gz) + dG, abs((a + b) / 2 - Gz) + e1 + dG))
            # Beurling kernels on odd, even functions
            a2, b2 = a * a, b * b; add('MB', pick(c2, minimum(c2, abs(a2 - b2) / 2 + e2))); add('MC', pick(c2, minimum(c2, abs(a2 + b2) / 2 + e2)))
            # difference of the accelerations
            dA = lambda d: minimum(acr + s.accc[None, :], SecondBound * d); Lm, Lp = L * (ad + H), L * (ap + H); KA = .5 * (dA(ad + H) * im[1] + dA(ap + H) * ip[1])
            def quotient(Vr, eVr): return minimum(abs(Vr - Vz) + eVr + eVz, Lm), minimum(abs(Vr + Vz) + eVr + eVz, Lp)
            # |z|>=RB: (5.7)
            Dm, Dp = quotient(V, eV); Km = Dm * im[1] / 2 + Dp * ip[1] / 2; Kq = KA + Dm**2 * im[2] + Dp**2 * ip[2]
            add('K1', (aW * k0 + Km + aV / rob**2 + aW / rob) * out)
            add('K2', (A1 * k0 + 2 * aW * Km + Kq + A1 / rob + acr / rob**2 + 2 * aW * aV / rob**2 + 2 * aV**2 / rob**3) * out)
            # |z|<RB: (5.8)
            Dm, Dp = quotient(Vc, eVc); add('N1', (Dm * im[1] / 2 + Dp * ip[1] / 2) * inn); add('N2', (KA + Dm**2 * im[2] + Dp**2 * ip[2]) * inn)
        return sq, ab

    def EZ_bound(s, B1, B2, E, El, BZ, eMm):
        """Lemma 2.3 at t: h = 1+k2 z^2+k4 z^4 (coefficients from a small linear system, any values are admissible)"""
        G = s.G; z = G.z; r = G.rhi; h = G.h; Y = (B1 + B2) * (G.Flo[1:, 1:] + G.Flo[:-1, :-1]) / 2; w1 = (B1 + B2) * (G.A - El)
        w2 = 4 * G.A * (Y - 1 + exp(-Y)); q = [z**2, z**4]; dq = [2 * z, 4 * z**3]
        M = np.array([[(w1 * (q[i].conj() * q[j]).real + w2 * (dq[i].conj() * dq[j]).real).sum().v for j in (0, 1)] for i in (0, 1)])
        k = [X(x) for x in np.linalg.solve(M, -np.array([(w1 * q[i].real).sum().v for i in (0, 1)]))]
        hv = abs(1 + k[0] * q[0] + k[1] * q[1]); d1 = 2 * abs(k[0]) * r + 4 * abs(k[1]) * r**3; d2 = 2 * abs(k[0]) + 12 * abs(k[1]) * r**2
        f = hv**2; lin = 2 * hv * d1 * h; rest = ((hv + d1 * h) * d2 + d1**2) * h**2 + 2 * (hv + d1 * h) * d1 * G.sh * 1.01
        Xu = 2 * B2 * G.Nup[1:, 1:]
        A = 2 * B2 * ((G.A - El) * f + minimum(E, G.A) * lin + G.A * rest).sum() + 4 * (G.A * d1**2 * maximum(Xu - 1 + exp(-Xu), 0)).sum()
        nh = (G.A * (f + lin + rest)).sum()
        g = s.g; ew = exp(minimum(2 * B1 * (s.Pup - s.m_lo), 0)) * g.A
        mu = lambda k: (s.P.moment(B1, B2, k) + (ew * g.rhi**(2 * k))[g.rhi > RC].sum()) * BZ
        den_lo = 1 - 2 * abs(k[0]) * mu(1) - 2 * abs(k[1]) * mu(2) - 2 * nh * BZ * eMm
        need(less(.5, den_lo), "denominator of Lemma 2.3"); return A / den_lo

    def run(s, b1, b2):
        """returns upper bound LOSS and lower bound GAIN on the box [b1,b2] (exact doubles); raises if a side condition fails"""
        B1, B2 = X(b1), X(b2); G, g, g2, R, P = s.G, s.g, s.g2, s.R, s.P; r = R[1:]; E, El = G.Eup(B1), G.Elo(B2); Ec = minimum(G.Ecl(B2), El)
        # G, g_n and rho fixed on groups of boxes
        if s.group is None or b1 < s.group / 1.12:
            s.c = {k: fit(G, E, RB, k) for k in (0, 2, 4, 6)}; s.rho = X(2 / b1); need(less(s.rho, RB - RA), "rho"); s.kernels(s.rho); s.group = b1
        c, K, aK, rho = s.c, s.K, s.aK, s.rho
        # ---- (5.1) units
        BZ = B2 / (2 * pi) / (1 - exp(-B1 * s.b**2 / 8)); eMm = exp(-2 * B1 * s.m_lo)
        EZ = s.EZ_bound(B1, B2, E, El, BZ, eMm); p = sqrt(EZ) / (2 * pi); sE = sqrt(EZ * BZ * eMm)
        # norms of the parts |z-zeta|<rho: Cauchy kernel, Beurling kernels
        nr = rho * exp(GAMMA * s.a * B2 * rho); nB = 1 + GAMMA * s.a * B2 * nr
        # ---- integrals over |z|>=RB on the fine grid, (3.2)
        q = maximum(G.rlo, RB); o = G.rhi >= RB; full = G.rlo >= RB; cut = o & ~full; Io = lambda f: (E * f)[o].sum(); low = G.rlo < RB
        ann = (G.rhi > RB) & (G.rlo < RC)
        def outer_product(k, l, signed):
            f, var, rest, Fa, Pa = product_parts(G, c, k, l, RB)
            m = abs(((E + El) / 2 * f)[full].sum()) + ((E - El) / 2 * abs(f))[full].sum() if signed else (E * f)[full].sum()
            return m + ((E - Ec) * var + Ec * rest)[full].sum() + (E * Fa * Pa)[cut].sum()
        Pn = {n: outer_product(n, n, False) for n in (0, 2, 4, 6)}; In = {n: outer_product(0, n, True) for n in (2, 4, 6)}; P0 = Pn[0]
        # |g_n| on cells
        gsup = lambda n: abs(poly(c[n], G.z)) + dpoly(c[n], G.rhi) * G.h
        tn = {n: sqrt((E * gsup(n)**2)[low].sum() + (E * q**(-2 * n - 2))[ann].sum()) for n in (0, 2, 4, 6)}
        # ---- averages (1/Z) int e^X f over |z|<=R5 on the polar grid
        wt = P.weights(B1) * BZ; wr = wt.sum(1); r0p, r1p = P.r[:-1], P.r[1:]
        av = lambda f, rmax=R5, rmin=0.: (wr * f)[(r0p < rmax) & (r1p > rmin)].sum(); bn = lambda f: f[s.bin]; one = X(np.ones(NB * MR))
        mu2, mu4, mu6 = [P.moment(B1, B2, k, RA) * BZ for k in (1, 2, 3)]
        # ---- pair sums (5.2); ez, ew are exact
        ez = ub(g.Eup(B1)).ravel(); ew = ub(exp(minimum(2 * B1 * (s.Pup - s.m_lo), 0)) * g.A).ravel(); rl, rh = s.rl, s.rh
        all_ = np.ones(len(s.colbin), bool); within = lambda x: rl < x; beyond = lambda x: rh > x
        PS = lambda k, row, col: (ez * row * dot(K[k], ub(ew * col))).sum()
        HS = lambda k, row, col=all_: p * sqrt(PS(k, row, col) * BZ)
        uT = lambda x: minimum(1., HS('MG', all_, beyond(x)) + sE * nr); sr = lambda x: sqrt((ew * beyond(x)).sum() * BZ)
        LinearBound = lambda k, row, val, col: p * sqrt((ez * row * dot(aK[k], ub(ew * val * col))**2).sum()) * BZ
        ths = [X(x) for x in sorted((R5.v, R5.v + .01, R5.v + .02, RB.v, RB.v + .02, RC.v, .44, .48, .55))]; uTs = [uT(x) for x in ths]; s5 = sr(R5); uta = uT(RA); ut1 = uT(R1)
        qc = HS('M0', within(RC)) + sE * nr; need(less(s5, .9), "s5")
        rcut = R[-6]; mid = beyond(RA) & (rh <= rcut); far = beyond(rcut); uTc = uT(rcut); low5 = rh <= rcut
        # sources in 'col' by |v|<=val plus v_i, beyond rcut by uT
        split = lambda k, row, val, d2, col: LinearBound(k, row, val, col) + d2 * HS(k, row, col) + uTc * HS(k, row, far)
        # ---- Lemma 5.2: remainders of v_o beyond c_6 on the first NU radial bins; the entries of the other bins are not used:
        need(R[NU] > RB and R5 < RB and np.all(s.colbin[low5] < NU), "bins")
        ru = r[:NU]; qo = maximum(G.rlo, RC); oc = G.rhi >= RC; Q = lambda k, l: stack([(E * qo**(-k) * (qo**2 - x * x)**(-l))[oc].sum() for x in (ru[i] for i in range(NU))])
        def pad(x): return Fl(np.r_[x.v, np.zeros(NB - NU)], np.r_[x.e, np.zeros(NB - NU)])
        Rv, Rd = pad(p * ru**8 * sqrt(Q(14, 2))), pad(p * 8 * ru**6 * sqrt(Q(10, 4)))
        # ---- Lemma 5.3: h_j, h^_n
        lam_up, lam_lo = B2 * s.a**2 / 2, B1 * s.a_lo**2 / 2
        hj = [(1, 1, 2)[j] / (2 * pi) * sqrt(s.per[j] * lam_up / (1 - exp(-lam_lo * s.d1))) for j in range(3)]
        dl0 = 1 - RB / (s.b / 2)
        hhat = [sqrt(lam_up * s.Ip[i] / (1 - (2 * n + 1) / lam_lo - exp(-lam_lo * dl0))) / (2 * pi) for i, n in enumerate((1, 3))]
        hrG = s.hrat(G); hrg2 = s.hrat(g2).ravel(); ein = sqrt(E[low].sum() + (E * hrG**2)[ann].sum())
        Gin = sqrt((E * gsup(0)**2)[G.rlo < RC].sum())
        # ---- weights k, k2 and Lemma 5.4 on the outer cells
        al4 = 8 / pi**2; al2 = 4 * s.V1c / pi; V, W, _ = fld(G.tm, X(np.where(full, G.z.v, RB.v)))
        hw = G.hw * 1.01; q3 = maximum(q, RB * .98); aV, aW = 1 / (pi * q) + s.c0, 1 / (pi * q**2) + s.c1
        aV = where(full, minimum(abs(V) + G.h * (1 / (pi * q3**2) + s.c1) + hw * s.ct, aV), aV)
        aW = where(full, minimum(abs(W) + G.h * (2 / (pi * q3**3) + s.c2) + hw * s.ct1, aW), aW); aW2 = 2 / (pi * q**3) + s.c2
        aA = s.ct + aV * aW; aA1 = s.ct1 + aW**2 + aV * aW2
        phi = [q**-3, (aW + 3 * aV / q) / q**3, (aA1 + 6 * aV * aW / q + 3 * aA / q + 12 * aV**2 / q**2) / q**3]
        psi_ = [q**-5, (aW + 5 * aV / q) / q**5, (aA1 + 10 * aV * aW / q + 5 * aA / q + 30 * aV**2 / q**2) / q**5]
        kw = (2 / pi / q**2, al4 / q**4 + al2 / q**2); Jn = lambda f: sqrt(Io(f**2))
        Jp, Jb = [Jn(x) for x in phi], [Jn(x) for x in psi_]; Jpk, Jbk = [Jn(x * phi[0]) for x in kw], [Jn(x * psi_[0]) for x in kw]
        qz = maximum(rl, RB); kz = (2 / pi / qz**2, al4 / qz**4 + al2 / qz**2); oz = beyond(RB)
        nearK = [1., s.hi + s.L, s.A1 + 2 * s.hi * s.L + 2 * s.L**2 + s.SecondBound]
        # ---- Lemma 5.1: second even level, odd sector
        tau = minimum((r1p / RB)**2, .999); inb = within(RB); HS2 = lambda k, row, col=all_: PS(k, row, col) * BZ
        rth = p * sqrt(av(r1p**4 / (1 - tau)**2, RA) * Io(q**-6) + HS2('MK', oz, beyond(RA)) + HS2('M0', inb)) + sE * nr
        tho = (p * sqrt(av(r1p**2 / (1 - tau)**2, RA) * Io(q**-4) + HS2('MO', oz, beyond(RA)) + HS2('MO', inb)) + sE * nr)**2
        th = rth**2; need(less(th, 1.) and less(tho, 1.), "spectral gap")
        # ---- 5.3 localisation: start from trivially valid bounds, 12 passes, each maps valid bounds to valid bounds
        dl = 1 + p * sqrt(P0); Sc = 1.; dv = None; n0 = HS('MK', oz) + sE * nr
        W2 = lambda f, rmax=R5, rmin=0.: sqrt(av(bn(f)**2, rmax, rmin)); sann = sqrt(av(one, R5, RA))
        for _ in range(12):
            Sc = minimum(1., qc + p * Gin + (dl + n0) * hj[0] * ein)
            A = {n: p * p * In[n] + p * (dl * sqrt(Pn[n]) + Sc * tn[n]) for n in (2, 4, 6)}; d2 = qc * Sc
            va = pad(A[2] * ru**2 + A[4] * ru**4 + A[6] * ru**6 + Rv[:NU]); core = W2(va, RA) + d2
            ring = W2(va, R5, RA) + d2
            dv = (hypot(core, ring + uTs[0]) + s5) / (1 - s5) if dv is None else minimum(dv, hypot(core, ring + uTs[0] + (1 + dv) * s5))
            e1 = A[2] * mu2 + A[4] * mu4 + A[6] * mu6 + av(bn(Rv), RA) + d2 + av(bn(va), R5, RA) + sann * d2 + s5 * (uTs[0] + (1 + dv) * s5)
            ga = 1 + minimum(dv, e1)
            dl = minimum(dl, sqrt(dv * dv + maximum(p * p * P0 - 1, 0) + 2 * e1 + 2 * p * Sc * tn[0]))
            m2 = ga * mu2 + sqrt(av(r1p**4, RA)) * core
            m4 = [ga * av(r1p**4 / (1 - tau)**(1 + j), RA) + sqrt(av(r1p**8 / (1 - tau)**(2 + 2 * j), RA)) * core for j in range(3)]
            vz = va[s.colbin]
            # Lemma 5.4
            nn = [p * (m2 * Jp[j] + m4[j] * Jb[j]) + split(('MK', 'K1', 'K2')[j], oz, ga + vz, d2, mid) + nearK[j] * sE * nr * uta for j in range(3)]
            n0 = minimum(n0, nn[0])
        need(less(dv, .99), "localisation"); al_lo = sqrt(1 - dv * dv); ga_lo = al_lo - e1; need(less(.1, ga_lo), "localisation")
        # ||k e||, ||k2 e||
        nk = [p * (m2 * Jpk[j] + m4[0] * Jbk[j]) + split('MK', oz * kz[j]**2, ga + vz, d2, mid) + kz[j].max() * sE * nr * uta for j in (0, 1)]
        # 1/p <= pinv; |h_n|
        pinv = (sqrt(P0) + Sc * tn[0]) / ga_lo; h1, h3 = [abs(c[0][i]) + (dl + n0) * hhat[i] * pinv / al_lo for i in (0, 1)]
        # |r_1|, |r_2|, |xi_2|, |eps_0|
        rr1, rr2 = 2 / pi * h1, al4 * h3 + al2 * h1; a2, a4 = A[2] / ga_lo, A[4] / ga_lo
        xi2 = al4 * a4 + (al4 * h1 + al2) * a2; ep0 = dv * dv + e1
        # ---- 5.6 inner zone |z|<RB
        TB = 2 * B2
        Hr = lambda j, x: p * sum(abs(q_) * math.prod(range(2 * i + 2 - j, 2 * i + 2)) * x**(2 * i + 1 - j) for i, q_ in enumerate(c[0]) if 2 * i + 1 >= j) + (dl + n0) * hj[j]
        H0, H1, H2 = Hr(0, r), Hr(1, r), Hr(2, r)
        fine = lambda f, rmax=RB: sqrt((E * s.rad(f, G)**2)[G.rlo < rmax].sum())
        # ||m omega e^{-B Phi}||, m on radial bins
        def S_omega(m, rmax=RB):
            v = s.rad(m, g).ravel() * within(rmax); return HS('M0', v * v) + v.max() * sE * nr + fine(m * H0, rmax)
        # the same, m on cells
        def S_cell(m):
            v = m * inb; return HS('M0', v * v) + v.max() * sE * nr + sqrt((ez * (v * s.rad(H0, g).ravel())**2).sum())
        # ||m d(conj omega) e^{-B Phi}||
        def S_beurling(m):
            v = s.rad(m, g).ravel() * inb
            return minimum(HS('MC', v * v), split('MC', v * v, ga + vz, d2, low5)) + v.max() * sE * nB + fine(m * H1)
        S0 = S_omega(X(np.ones(NB))); x = RB; g0, g1, g2_ = [p * (1, 1, 2)[j] / x**(j + 1) + Hr(j, x) for j in range(3)]
        v0, v1, v2, vt = 1 / (pi * x) + s.c0 * x / (s.b / 2), 1 / (pi * x**2) + s.c1, 2 / (pi * x**3) + s.c2, s.ct * x / (s.b / 2)
        kb, kk = 2 / pi / x**2, al4 / x**4 + al2 / x**2
        # |H'_s|, |H''_s| on |z|=RB (5.12)
        Hd = v1 * g0 + v0 * g1 + kb * g0 + p * rr1 / x
        Hdd = (v1**2 + v0 * v2 + s.ct1) * g0 + (3 * v0 * v1 + vt) * g1 + v0**2 * g2_ + 2 * (v1 * kb * g0 + v0 * (2 * kb / x * g0 + kb * g1)) + kk * g0 + p * rr2 / x
        Hd1 = 2 * kb / x * g0 + kb * g1 + v2 * g0 + 2 * v1 * g1 + v0 * g2_ + p * rr1 / x**2
        N1, N2 = [split(k, inb, ga + vz, d2, low5) + f * sE * nr for k, f in (('N1', s.L), ('N2', 2 * s.L**2 + s.SecondBound))]
        S1 = rr1 * S0 + N1 + fine(Hd + s.vt * H1)
        S2 = rr2 * S0 + 2 * rr1 * N1 + N2 + fine(Hdd + 2 * s.vt * Hd1 + s.vt**2 * H2 + s.acc * H1)
        # (5.11)
        ps, eps_, dvg, edv = s.pt; w1 = TB * (s.m1 + abs(ps) + eps_) + abs(dvg) + edv
        w2 = TB * s.m2abs + s.rad(TB * s.F2 + s.dd, g).ravel()
        In2 = S_cell(sqrt(w2 + w1**2))**2 + 4 * S_cell(w1) * S1 + 2 * S1**2 + 2 * S0 * S2
        # ---- 5.7 the part |z|<RB of (W_s-D zeta_s)'
        ringo = R[1:] > R1; m_a = TB * (s.m1 + abs(ps) + eps_) + s.rad(where(ringo, TB * s.eta * s.VV * s.gr + s.W1, 0.), g).ravel()
        V1s = 1 / (pi * R1) + s.c0; So = S_omega(X(1. * (R[:-1] < RO)), RO)
        # unnormalised: ||e^{B Phi} (1/2)C(e^{-X} w ...)|| for sources in 'row'
        HSr = lambda k, row, col: sqrt(PS(k, row, col) * exp(2 * B2 * s.m_up)) / (2 * pi)
        To = HSr('MB', within(RO), beyond(R1) & within(R2)) + nB; glue = 2 * V1s * 1.875 / (R2 - R1) / 2 * (To + .5) * So
        inm = S_cell(m_a) + S1 + S_beurling(where(ringo, s.VV * s.eta, 0.)) + V1s * .5 * sE * ut1 + glue
        # ---- 5.5 contour term of <k2>
        hG = (dl + n0) * hj[0] * hrG; Gs = p * sum(abs(q_) * G.rhi**(2 * i + 1) for i, q_ in enumerate(c[0]))
        Sg = sqrt((E * (p / maximum(G.rlo, RB) + Gs + hG)**2)[ann].sum()); am = beyond(RB) & within(RC)
        Sa = minimum(Sc, HS('M0', am) + sE * nr + sqrt((E * (Gs + hG)**2)[ann].sum()))
        dva = Sc * (HSr('M0', within(RC), am) + nr); ek2 = nk[1] + (al4 / RB**4 + al2 / RB**2) * (Sa * Sg + dva * Sg / (RC - RB))
        # ---- 5.8 averages over |u|^2: x2 bounds <(Y'-2Bm')^2>_u, tt bounds <|Y''-2Bm''|>_u
        sel = r0p < R5; vb = bn(va); a1, e1_, b_1, eb1 = s.pp; fx = maximum(abs(2 * B1 * a1 + b_1), abs(TB * a1 + b_1)) + TB * e1_ + eb1
        xb = stack([fx[s.bin == i].max() for i in range(NB)])
        ft = TB * maximum(abs(P.enc[2][0]), abs(P.enc[2][1])) + bn(TB * (s.F2 - s.S2) + s.dd)[:, None]
        def over_u(f2, sup, layers):
            v = (ga * sqrt((wt * f2)[sel].sum()) + sqrt(((wt * f2)[sel].sum(1) * vb[sel]**2).sum()) + sup * d2)**2 + layers[0] * uTs[0]**2; top = layers[0]
            for l in range(1, len(ths)): v = v + maximum(layers[l] - top, 0) * uTs[l]**2; top = maximum(top, layers[l])
            return v
        def layer(fin, fout):                       # suprema of a function over R5<=|z|: on the shells between consecutive thresholds
            v = []
            for l, x in enumerate(ths):
                y = ths[l + 1] if l + 1 < len(ths) else X(1.); w = fin[(R[1:] >= x) & (R[:-1] <= minimum(y, RB))].max() if x < RB else X(0.)
                v.append(maximum(w, fout(maximum(x, RB))) if y > RB else w)
            return v
        c1, r1_, l1, c2, r2_, l2 = s.o; rh2 = g2.rhi.ravel(); hi2 = lambda x: 1 / (pi * x * x) + s.c1
        osup = lambda f, x: TB * f[rh2 >= x].max(initial=0)
        fxo = lambda x: osup(abs(c1) + r1_ + l1, x) + 2 * hi2(x) + TB * s.m1
        fto = lambda x: osup(abs(c2) + r2_ + l2, x) + 2 * (s.ct1 + hi2(x)**2 + (1 / (pi * x) + s.c0) * (2 / (pi * x**3) + s.c2)) + TB * s.m2abs
        x2 = over_u(fx**2, fx[sel].max(), [q_**2 for q_ in layer(xb, fxo)]); tt = over_u(ft, sqrt(ft[sel].max()), layer(TB * s.F2 + s.dd, fto))
        xx = sqrt(x2)
        # ---- 5.4 averages over |w|^2, |z|>=RB
        rl2, z2, h2 = g2.rlo.ravel(), g2.z.ravel(), g2.h.ravel(); vF, eF = Fk(g2, c[0], 0, RB); aF = abs(vF).ravel(); eF = eF.ravel() * h2
        hiF, loF = (aF + eF)**2, maximum(aF - eF, 0)**2; ou = rh2 >= RB; fo = rl2 >= RB
        need(np.all(rl2[ou] > ub(.9 * RB)), "grid")
        E2, E2lo = g2.Eup(B1).ravel(), g2.Elo(B2).ravel(); E2c = minimum(g2.Ecl(B2).ravel(), E2lo); wU, wL = E2 * hiF, E2lo * loF
        wV = where(fo, maximum(wU - E2c * loF, 0), wU)
        # k = mid + linear (dk) + rest (sk)
        kc = -2 / pi / z2**2; zd = maximum(rl2, .9 * RB); dk = 4 / pi / zd**3 * h2
        sk = 6 / pi / zd**4 * h2**2 + 4 / pi / zd**3 * g2.sh.ravel() * 1.01; ka = abs(kc)
        def psi(B):
            R0, a, l = 2 * B * c1, 2 * B * r1_, 2 * B * l1; e = a + l
            return (R0**2 - 2 * B * c2 - 4 * R0 * kc.real + 2 * ka**2, 2 * abs(R0) * a + e**2 + 2 * B * r2_ + 4 * (a * ka + e * (dk + sk) + abs(R0) * sk) + 2 * (2 * ka * sk + (dk + sk)**2), 2 * abs(R0) * l + 2 * B * l2 + 4 * (l * ka + abs(R0) * dk) + 4 * ka * dk)
        def Rsq(B): R0, a, l = 2 * B * c1, 2 * B * r1_, 2 * B * l1; return R0**2, 2 * abs(R0) * a + (a + l)**2, 2 * abs(R0) * l
        def kRsq(B):
            R0, a, l = 2 * B * c1, 2 * B * r1_, 2 * B * l1; d = abs(kc - R0)
            return d**2, 2 * d * (a + sk) + (a + l + dk + sk)**2, 2 * d * (l + dk)
        ap_lo = (al_lo / pinv)**2
        def both(F): return *F(B1), *F(B2)
        def mean(F):
            m, e, l, m_, e_, l_ = both(F); u = maximum(m + e, m_ + e_)
            return p * p * (wU * maximum(u, 0) + wV * maximum(l, l_))[ou].sum() + ap_lo * (wL * minimum(u, 0))[fo].sum()
        def upper(F): m, e, l, m_, e_, l_ = both(F); return maximum(m + e + l, m_ + e_ + l_)
        def absup(F):
            m, e, l, m_, e_, l_ = both(F); return maximum(abs(m) + e + l, abs(m_) + e_ + l_) + (B2 - B1)**2 * (abs(c1) + r1_ + l1)**2
        Fsq = lambda f: sqrt(p * p * (wU * f**2)[ou].sum())
        def rem(f):                                 # (5.10): best radius r_s
            best = None; f = where(ou, f, 0.); hr = (dl + n0) * hj[0] * hrg2
            for rs in (RB, X(RB.v + .01)):
                near_ = ou & (rl2 < rs) & (rh2 <= RC)
                v = (sqrt(f[near_].max(initial=0)) * n0 + sqrt((E2 * f * hr**2)[near_].sum()))**2 + dl * dl * f[ou & ~near_].max(initial=0)
                best = v if best is None else minimum(best, v)
            return best
        main = mean(psi) + 2 * dl * Fsq(absup(psi)) + rem(maximum(upper(psi), 0))
        nR = sqrt(mean(Rsq)) + sqrt(rem(absup(Rsq))); cr = sqrt(mean(kRsq)) + sqrt(rem(maximum(upper(kRsq), 0)))
        ak = 2 / pi / maximum(rl2, RB)**2; nK = Fsq(ak) + sqrt(rem(ak**2))
        # ---- 5.7 x_v and the cross term
        wV_ = s.c0 / (s.b / 2)
        qf = 2 * A[2] * wV_ * r**2 + (1 / pi + wV_ * r**2) * (4 * A[4] * r**2 + 6 * A[6] * r**4 + Rd)
        qv = where(r <= RA, qf, s.eta * qf + s.nu * 2 * A[2] / pi); qv = where(R[:-1] < RB, qv, 0.)
        V2c = minimum(s.absV, 1 / (pi * maximum(rl, 1e-3)) + s.c0)**2
        e_in = av(bn((1 / pi + wV_ * r**2)**2 * 4 / maximum(1 - (r / RO)**2, 1e-3)**4), R1) * (E * maximum(G.rlo, RO)**-6)[(G.rhi > RO) & (G.rlo < RC)].sum()
        ext = p * sqrt(PS('MB', within(RC), V2c * inb * beyond(R1)) * BZ + e_in) * Sc + V1s * sE * (nB + .5) * Sc
        xv = 2 * a2 / pi * dv + W2(qv, RB) + 2 * A[2] / pi * sr(RB) + ext; D1 = rr1 * n0 + nk[0] + nn[1]
        D2 = rr2 * n0 + nk[1] + 2 * rr1 * nn[1] + nn[2]; mm = hypot(cr + D1, inm)
        cross = 2 / (1 - th) * (rth * mm + xx + xv)**2 - x2
        s.terms = dict(main=main, r1=2 * rr1**2, xi2=2 * (1 + ep0) * xi2, D=4 * (nR + nK) * D1 + 2 * D1**2 + 2 * D2, eps=2 * ep0 * rr2 + 2 * ek2, cross=cross, tt=tt, In2=In2)
        return sum(s.terms.values()), -2 * B1 * s.m2


def run_cell(t0, t1, edges, n, nc, no):
    """edges: decreasing list of B; every box must pass. Returns [(B1, B2, LOSS/GAIN)]"""
    S = NearCell(t0, t1, n, nc, no); out = []
    for B2, B1 in zip(edges, edges[1:]):
        loss, gain = S.run(B1, B2)
        if not less(loss, gain): raise EnclosureError(f"near box fails: t [{t0},{t1}] B [{B1},{B2}] LOSS={ub(loss).v} GAIN={lb(gain).v}")
        out.append((B1, B2, float(ub(loss).v / lb(gain).v)))
    return out
