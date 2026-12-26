# Certificate for Proposition 6.2: for all t in [t0,t1], z in R_t with |z|>=0.37, B = beta*350, beta>=1, X = 2B Phi, G = |grad Phi|^2:
#   Psi_j + beta*LAM_j*|z|^2 G (6-X^3) <= beta*C_j,   Psi = (R^2-2B Phi~''-4R Re k+2|k|^2, R^2, |k-R|^2, |k|^2, |k_2|^2).
# Pure ball arithmetic: a comparison is accepted only if it holds for all points of the balls.
from geom import *
B0 = 350; RB = arb("0.37"); LAM = [arb(q) for q in ("52", "125", "50", "2.4", "150")]; C = [arb(q) for q in ("38", "36", "21", "10.5", "312")]
RSUP, RHOSUP = arb("3.6"), arb(36)                   # |Phi~'| <= RSUP Phi, |Phi~''| <= RHOSUP Phi for |z|>=0.37
EPS = arb("0.03"); CAP = 60000                       # scaled size of the corner square; limit for the number of cells


def amax(xs):
    """maximum of upper end-points, finite"""
    xs = [up(x) for x in xs]; m = xs[0]
    for x in xs[1:]: m = x if x > m else m
    return m


def pos(x): x = lo(x); return x if x > 0 else arb(0)


def quad(r, rho, z, al4, al2):
    """coefficients (Q2,Q1,Q0) of Psi_j/beta <= Q2 X0 u + Q1 X0 + Q0, u = beta X0 (6.4)"""
    k = -(2 / PI) / (z * z); kr = k.real; k2 = 2 * (k * k.conjugate()).real; kk = al4 / z**4 + al2 / z**2; kks = (kk * kk.conjugate()).real
    r2 = up(r * r); O = arb(0)
    return [(r2, -rho - 4 * r * kr, k2), (r2, O, O), (r2, -2 * r * kr, k2 / 2), (O, O, k2 / 2), (O, O, kks)]


def values(q, Xl, Xh, dlo, gh):
    """sup over u>=Xl of Q2 X0 u - LAM dlo u^3, plus the other terms; X0 in [Xl,Xh], dlo <= |z|^2 G <= gh"""
    out = []
    for (Q2, Q1, Q0), L in zip(q, LAM):
        lin = amax([up(Q1) * Xh, up(Q1) * Xl]); A = up(Q2 * Xh); D = lo(L * dlo)
        if A <= 3 * D * Xl * Xl: qd = up(A * Xl - D * Xl**3)
        elif D > 0: qd = up(arb(2) / 3 * A * (A / (3 * D)).sqrt())
        elif A <= 0: qd = arb(0)
        else: qd = arb(10)**9
        out.append(up(qd + lin + up(Q0) + 6 * L * gh))
    return out


def run_cell(t0, t1):
    """raises unless the proposition is certified on the whole t-cell; returns the largest value/C and the bounds of |r|, |rho|"""
    if not t0 < t1: raise EnclosureError("averages: t-cell")
    t = iv(t0, t1); a = t.exp(); b = (-t).exp(); mlo = lo(m_ball(t)[0]); TB = arb(2 * B0); half = arb(1) / 2; al4 = 8 / PI**2
    al2 = 4 * V1_coeff(t) / PI; e0 = half - EPS
    # ---- corner square: r and rho by the maximum principle, |z|^2 G >= 4 Phi (sqrt m - sqrt Phi)^2 (F5), |z|^2 G <= gh
    E1 = EPS * (1 + arb("1e-9")); rs = []; ps = []
    for flip in (0, 1):
        for i in range(60):
            u = iv(half - E1 * (i + 1) / 60, half - E1 * i / 60); G, Gx, Gy, F = jets(t, *((u, half - E1) if flip else (half - E1, u)))
            g = Gx if flip else Gy; rs.append(g[1] / g[0]); ps.append(g[2] / g[0])
    for i in range(6):
        for j in range(6):
            V, V1, V2, Vt, Vt1 = field(t, iv(half - E1 * (i + 1) / 6, half - E1 * i / 6), iv(half - E1 * (j + 1) / 6, half - E1 * j / 6))
            rs.append(2 * V1.real); ps.append(2 * (V1 * V1.conjugate()).real + 2 * (Vt1 + V1 * V1 + V * V2).real)
    r, rho = finite(rs[0]), finite(ps[0])
    for x in rs[1:]: r = r.union(finite(x))
    for x in ps[1:]: rho = rho.union(finite(x))
    supr, supp = up(abs(r)), up(abs(rho)); st = arb(0); N = 1500
    for j in range(N): n = 2 * j + 1; st += (n * PI * E1).sin() / n**2
    st = 4 / PI**2 * (st + up(arb(1) / (2 * (2 * N - 1))) * iv(-1, 1)); gh = up((a * a + b * b) * st * st * (a * a + b * b) / 4); xs = iv(half - E1, half)
    z = acb(xs * a, xs * b); Pm = up(jets(t, half - E1, half - E1)[0][0]); worst = [arb(0)] * 5
    if not up(Pm) < mlo: raise EnclosureError("averages: Phi < m")          # hypothesis of the F5 bound
    for i in range(40):
        p0, p1 = Pm * i / 40, up(Pm * (i + 1) / 40); X0, X1 = lo(TB * p0), up(TB * p1); w = lo((mlo.sqrt() - p1.sqrt())**2); vals = []
        for (Q2, Q1, Q0), L in zip(quad(r, rho, z, al4, al2), LAM):          # here D = 4 L w X0/TB, so A sqrt(A/D) <= Q2 X1 sqrt(Q2 TB/(4 L w))
            vals.append(up(arb(2) / 3 * Q2 * X1 * (Q2 * TB / (12 * L * w)).sqrt() + amax([up(Q1) * X1, up(Q1) * X0]) + up(Q0) + 6 * L * gh))
        worst = [amax([p, q]) for p, q in zip(worst, vals)]
    if not all(q <= c for q, c in zip(worst, C)): raise EnclosureError("averages: corner")
    # ---- strips normal to a side: Phi, Phi~', Phi~'' are minus the integrals of their normal derivatives
    nod = [500]                                                               # thousandths of the scaled coordinate, from the side inwards
    while nod[-1] > 200: nod.append(nod[-1] - (1 if nod[-1] > 440 else 2 if nod[-1] > 400 else 6))
    nod = [arb(q) / 1000 for q in nod]; cnt = 0
    def strip(side, W0, W1):
        nonlocal cnt, supr, supp
        w = iv(W0, W1); S = [arb(0)] * 3; ln = b if side else a; loc = [arb(0)] * 5
        for i in range(len(nod) - 1):
            x1, x0 = nod[i], nod[i + 1]
            if x1 < W0: break                                                 # beyond the diagonal: covered from the other side
            u = iv(x0, x1); x, y = (w * a, u * b) if side else (u * a, w * b); z2 = x * x + y * y
            if up(z2) < RB**2: break
            cnt += 1; G, Gx, Gy, F = jets(t, w, u) if side else jets(t, u, w); g = Gy if side else Gx; h = x1 - x0
            if not g[0] < 0: return None
            T = [p + h * q for p, q in zip(S, g)]; r = T[1] / T[0]; rho = T[2] / T[0]
            if i > 0: r = r.union(S[1] / S[0]); rho = rho.union(S[2] / S[0])
            finite(r); finite(rho); ph = up(-T[0] * ln); pl = pos(-S[0] * ln); S = T; yy = Gx[0]**2 + Gy[0]**2; z2l = pos(z2)
            z2l = z2l if z2l > RB**2 else lo(RB**2)
            if not ph < mlo: raise EnclosureError("averages: Phi < m")
            dlo = pos(yy) * z2l; f5 = 4 * pl * (mlo.sqrt() - ph.sqrt())**2; dlo = lo(f5) if lo(f5) > lo(dlo) else lo(dlo)
            v = values(quad(r, rho, acb(x, y), al4, al2), lo(TB * pl), up(TB * ph), dlo, up(yy * z2)); loc = [amax([p, q]) for p, q in zip(loc, v)]
            if not all(q <= c for q, c in zip(v, C)): return None
            supr, supp = amax([supr, abs(r)]), amax([supp, abs(rho)])
        return loc
    n0 = 94
    for side in (0, 1):
        stack = [(e0 * i / n0, e0 * (i + 1) / n0, 0) for i in range(n0)]
        while stack:
            W0, W1, dep = stack.pop()
            try: v = strip(side, W0, W1)
            except (EnclosureError, ZeroDivisionError): v = None
            if v is None:
                if dep >= 6 or cnt > CAP: raise EnclosureError(f"averages: strip fails, t [{t0},{t1}] side {side}")
                M = (W0 + W1) / 2; stack += [(W0, M, dep + 1), (M, W1, dep + 1)]
            else: worst = [amax([p, q]) for p, q in zip(worst, v)]
    if not (supr <= RSUP and supp <= RHOSUP): raise EnclosureError("averages: r, rho")
    return max(uu(q / c) for q, c in zip(worst, C)), uu(supr), uu(supp), cnt
