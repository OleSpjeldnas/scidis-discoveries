# Ball-arithmetic geometry of the rectangles R_t (Appendix A of large_field.md):
# the torsion function Phi_t, the pole field V_t, second-order jets of Phi_{t+s} along the flow, Taylor data of Phi_t at 0.
# Every function returns python-flint balls that contain the exact values, or raises EnclosureError.
import math
from flint import arb, acb, arb_series, ctx
ctx.prec = 80; ctx.cap = 3
PI = arb.pi()


class EnclosureError(ValueError):
    """a hypothesis of an enclosure is not satisfied, or an enclosure is not finite"""


def finite(x):
    if not arb(x).is_finite(): raise EnclosureError("non-finite ball")
    return x


def dn(x):
    """largest convenient double below the ball x (float() rounds to nearest; two steps outwards)"""
    return math.nextafter(math.nextafter(float(finite(arb(x)).lower()), -math.inf), -math.inf)


def uu(x):
    """double above the ball x"""
    return math.nextafter(math.nextafter(float(finite(arb(x)).upper()), math.inf), math.inf)


def iv(lo_, hi_): return arb(lo_).union(arb(hi_))
def up(x): return arb(finite(arb(x)).upper())
def lo(x): return arb(finite(arb(x)).lower())
def ball(r): return arb(0, float(r) * 1.0000001 + 1e-300)              # r: a double >= 0, computed by at most ten operations from exact inputs


# ---- A.1  V = z + (1/a)cot(pi z/a) + (4/a) sum q^n/(1-q^n) sin(2 pi n z/a), its z-derivatives V', V'' and d/dt V, d/dt V'
def field(t, X, Y):
    """enclosures at z = a X + i b Y, 0<=X,Y<=1/2; the tail bound 1e-11 needs 0<=t<=0.055"""
    if not (t.upper() <= arb("0.0551") and t.lower() > -1e-9): raise EnclosureError("field: t out of range")
    a = t.exp(); R = (-2 * t).exp(); w = acb(PI * X, PI * R * Y); u = (acb(0, 2) * w).exp()
    d = 1 - u; cot = -acb(0, 1) * (1 + u) / d; cs2 = -4 * u / (d * d); qt = 4 * PI * R
    S0 = S1 = S2 = T0 = T1 = acb(0)
    for n in range(1, 15):
        om = 1 / (1 - (-2 * PI * n * R).exp())
        Ep = acb(-2 * PI * n * R * (1 + Y), 2 * PI * n * X).exp(); Em = acb(-2 * PI * n * R * (1 - Y), -2 * PI * n * X).exp()
        sn = (Ep - Em) * acb(0, -0.5); cn = (Ep + Em) / 2                      # q^n sin(2nw), q^n cos(2nw)
        S0 += om * sn; S1 += n * om * cn; S2 += n * n * om * sn; T0 += n * qt * om * om * sn; T1 += n * n * qt * om * om * cn
    e = arb(0, 1e-11); E = acb(e, e); S0 += E; S1 += E; S2 += E; T0 += E; T1 += E
    return (a * acb(X, R * Y) + (cot + 4 * S0) / a, 1 + (8 * PI * S1 - PI * cs2) / a**2, (2 * PI**2 * cs2 * cot - 16 * PI**2 * S2) / a**3,
            (w * cs2 - cot - 4 * S0 + 4 * T0 - 8 * w * S1) / a, (PI / a**2) * (2 * cs2 - 2 * w * cs2 * cot - 16 * S1 + 8 * T1 + 16 * w * S2))


def V1_coeff(t):
    """V_1 in V = 1/(pi z) + V_1 z + ..."""
    a = t.exp(); q = (-2 * PI * (-2 * t).exp()).exp(); s = arb(0)
    for n in range(1, 15): s += n * q**n / (1 - q**n)
    return 1 - PI / (3 * a * a) + 8 * PI * s / (a * a) + ball(1e-11)


# ---- A.2  jets of Phi_{t+s} and its gradient at the point z + s x1 + s^2 x2
def ser(*c): return arb_series([arb(q) for q in c], 3)
def coef(s): c = s.coeffs(); return [c[i] if i < len(c) else arb(0) for i in range(3)]


def _phi(t, sgn, X, Y, xj, yj, d):
    """series with cos in the first and cosh in the second coordinate; d = lower bound (exact ball) of the scaled distance (1/2-Y)e^{-2t} to the side"""
    if not d >= arb("0.01"): raise EnclosureError("jets: too close to a corner")
    N = min(max(int(26 / (1.66 * float(d))) | 1, 9), 401)
    a = t.exp(); b = (-t).exp(); R = (-2 * t).exp(); Ei = ser(1, -sgn, arb(1) / 2); Ei2 = ser(1, -2 * sgn, 2); A = a * ser(1, sgn, arb(1) / 2)
    ux = ser(X, xj[0] / a, xj[1] / a) * Ei; vy = ser(Y, yj[0] / b, yj[1] / b) * Ei
    u = PI * ux; w1 = PI * R * (vy - Ei2 / 2); w2 = -PI * R * (vy + Ei2 / 2); h2 = -PI * R * Ei2
    P = (arb(1) / 4 - ux * ux) / 2; Px = -1 * ux; Py = ser(0); n = 1; sg = 1
    while n <= N:
        c = (n * u).cos(); sn = (n * u).sin(); e1 = (n * w1).exp(); e2 = (n * w2).exp(); den = 1 / (1 + (n * h2).exp())
        ch = (e1 + e2) * den; sh = (e1 - e2) * den; k = PI * n; f = 4 * sg / k**3
        P -= f * c * ch; Px += f * k * sn * ch; Py -= f * k * c * sh; n += 2; sg = -sg
    P = P * A * A; Px = Px * A; Py = Py * A
    # tail of the s^k-coefficient by Cauchy's estimate on |s| = s0 = d/8 (A.2); its hypothesis is tested here
    s0 = d / 8; e1 = s0 * s0.exp(); e2 = 2 * s0 * (2 * s0).exp()
    P1 = up(abs(xj[0] / a) * s0 + abs(xj[1] / a) * s0**2); P2 = up(abs(yj[0] / b) * s0 + abs(yj[1] / b) * s0**2)
    if not R * (e2 / 2 + Y * e1 + P2 * (1 + e1)) + X * e1 + P1 * (1 + e1) <= arb(".47") * d: raise EnclosureError("jets: tail hypothesis")
    base = arb("27.72") * (arb("-.53") * n * PI * d).exp() / (1 - (arb("-1.06") * PI * d).exp()); tp = base / (n * PI)**3
    tx = base * arb("1.6") / (n * PI)**2
    T = lambda q: arb_series([ball(uu(q / s0**k)) for k in range(3)], 3)
    return P + T(tp), Px + T(tx), Py + T(tx)


def jets(t, X, Y):
    """at z = aX+ibY: (Phi, Phi~', Phi~'') for Phi~_s = Phi_{t+s} o chi_s, the x- and y-derivatives of these three functions, and the field data"""
    V, V1, V2, Vt, Vt1 = field(t, X, Y); A = Vt + V * V1; A1 = Vt1 + V1 * V1 + V * V2
    xj, yj = (V.real, A.real / 2), (V.imag, A.imag / 2)
    dy = lo((arb(1) / 2 - Y) * (-2 * t).exp()); dx = lo((arb(1) / 2 - X) * (2 * t).exp())
    if dy >= dx: P, Px, Py = _phi(t, 1, X, Y, xj, yj, dy)
    else: P, Py, Px = _phi(-t, -1, Y, X, yj, xj, dx)
    cr = ser(1, V1.real, A1.real / 2); ci = ser(0, V1.imag, A1.imag / 2)
    f = lambda s: (lambda c: (finite(c[0]), finite(c[1]), finite(2 * c[2])))(coef(s))
    return f(P), f(Px * cr + Py * ci), f(Py * cr - Px * ci), (V, V1, V2, Vt, Vt1)


# ---- A.3  Phi = m - |z|^2/4 + sum_k H_{2k} Re z^{2k}
TAILC = 0.5                    # |H_{2k}| <= TAILC*0.46^{-2k} for k>=40, |t'-t|<=0.02 complex, t in [0,0.35] (Lemma A.3)
TAILT = (1, 50, 5000)          # Cauchy factors j!/0.02^j for the j-th t-derivative


def centre(t, K, N):
    """jets in t (Taylor coefficients, not derivatives) of m and of H_2,...,H_{2K}; terms n>N are bounded as in Lemma A.3 (needs 4K <= 1.4(N+2))"""
    if not (4 * K <= 1.4 * (N + 2) and N >= 41 and N % 2 == 1 and t.lower() > -1e-9 and t.upper() <= arb("0.35")): raise EnclosureError("centre: parameters")
    ts = ser(t, 1); a = ts.exp(); b = (-ts).exp(); m = b * b / 8; H = [ser(0) for _ in range(K + 1)]; H[1] = ser(arb(1) / 4); sg = 1; fact = [arb(1)]
    for i in range(1, 2 * K + 1): fact.append(fact[-1] * i)
    for n in range(1, N + 1, 2):
        c = sg * 4 * b * b / (PI * n)**3 * 2 * (-(n * PI * a / b / 2)).exp() / (1 + (-(n * PI * a / b)).exp()); al = n * PI / b; m -= c; p = ser(1)
        for k in range(1, K + 1): p = p * al * al; H[k] -= c * p / fact[2 * k]
        sg = -sg
    x = PI * (N + 2); ib = (arb(t.upper()) + arb(".02")).exp(); q = arb(".499") * (2 * arb(t.lower()) - arb(".04")).exp()
    r = up(arb("10.7") * arb(".04").exp() / x**3 * (-x * q).exp())
    T = lambda v: arb_series([ball(uu(v * 50**j)) for j in range(3)], 3); m = m + T(r); p = arb(1)
    for k in range(1, K + 1): p = p * (x * ib)**2; H[k] = H[k] + T(r * p / fact[2 * k])
    return m, H


def m_ball(t): return coef(centre(t, 2, 41)[0])                 # Taylor coefficients of m at t: (m, m', m''/2)
