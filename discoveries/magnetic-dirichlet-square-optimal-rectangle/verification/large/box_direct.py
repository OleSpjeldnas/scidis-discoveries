# Certificate for Theorem 3.2 (direct comparison on boxes): N(B,t) < N(B,0) for all B in [B1,B2], t in [t0,t1].
# Arithmetic: double precision with a running error bound (err.py, Appendix B of large_field.md).
from geom import *
from grids import *


def abs2_parts(h_abs, d1, d2, h):
    """|h|^2 on a cell of radius h around the mid-point, |h'|<=d1, |h''|<=d2 there: (value, bound of the linear part, bound of the rest)"""
    return h_abs**2, 2 * h_abs * d1 * h, ((h_abs + d1 * h) * d2 + d1**2) * h**2


class LowerN0:
    """lower bound of 2B^2 e^{-M_0} N(0), Lemma 2.3 with h = 1+c z^4"""

    def __init__(s): s.G = Grid(0., 0., 260); s.m0 = X(dn(m_ball(arb(0))[0])); s.memo = {}

    def __call__(s, b1, b2):
        if (b1, b2) in s.memo: return s.memo[(b1, b2)]
        B1, B2 = X(b1), X(b2); G = s.G; E = minimum(G.Eup(B1), G.A); El = G.Elo(B2); z = G.z; r = G.rhi; h = G.h; z4 = z**4
        Y = (B1 + B2) * G.Mup; w1 = (B1 + B2) * (G.A - El); w2 = 4 * G.A * maximum(Y - 1 + exp(-Y), 0)
        # near-optimal c; any real c is admissible
        c = X(-((w1 * z4.real).sum() / (w1 * abs(z4)**2 + w2 * abs(4 * z**3)**2).sum()).v)
        d1 = 4 * abs(c) * r**3; f, lin, rest = abs2_parts(abs(1 + c * z4), d1, 12 * abs(c) * r**2, h); Xu = 2 * B2 * G.Nup[1:, 1:]
        A = 2 * B2 * ((G.A - El) * f + E * lin + G.A * rest).sum() + 4 * (G.A * d1**2 * maximum(Xu - 1 + exp(-Xu), 0)).sum()             # A(h)
        nh = (G.A * (f + lin + rest)).sum()                                                                             # int |h|^2
        v = (2 * pi * (1 - exp(-B1 / 8)) - 2 * B2 * nh * exp(-2 * B1 * s.m0)) * 2 * B1 / A
        need(less(0., v), "N(0)"); s.memo[(b1, b2)] = v; return v


class DirectCell:
    def __init__(s, t0, t1, r0, r1, n, npair=36):
        # m' < 0 on the t-cell, so m_t <= m_{t0}
        need(t0 > 0 and up(m_ball(iv(t0, t1))[1]) < 0, "m decreasing"); r0, r1 = X(r0), X(r1)
        s.t1, s.r0, s.r1 = t1, r0, r1; s.G = Grid(t0, t1, n); m, Hc, He = taylor(t0, t1, 40, 121); s.m_lo = X(dn(m[0]))
        s.C = Polar(Hc[:, :1], He[:, :1], r1, 300, 80)
        s.drop = m_ball(arb(0))[0] - arb(m_ball(arb(t0))[0].upper()); s.group = None                                    # m_0-m_{t0}
        # coarse grid for the pair sums; Phi on a cell is at most its value at the inner corner
        g = s.g = Grid(t0, t1, npair, d0=1.5e-3, q=1.6); s.Pup = g.Nup[1:, 1:]; z = g.z.ravel(); h = g.h.ravel(); s.H = h[:, None] + h[None, :]
        Z = z[:, None]
        # zeta and conj(zeta); -zeta by parity
        s.img = [(W, minimum(abs(Z - W), abs(Z + W))) for W in (z[None, :], z.conj()[None, :])]
        s.zin, s.zout, s.notcore = (g.rlo < r0).ravel(), (g.rhi >= r0).ravel(), (g.rhi > r1).ravel()

    def pair_kernels(s):
        """cell-wise bounds of |z/(z^2-zeta^2)-G(z)|^2 and |zeta/(z^2-zeta^2)|^2 without |z-+zeta|<rho, averaged over zeta, conj(zeta)"""
        g = s.g; z = g.z.ravel()[:, None]; P = poly(s.c, z); Gz = abs(P); dG = (dpoly(s.c, g.rhi.ravel()) * g.h.ravel())[:, None]
        Ke = Ko = 0
        for W, d in s.img:
            dm = maximum(d - s.H, s.rho); far = lb(d - s.H) > s.rho; a = 1 / where(far, z - W, 1.); b = 1 / where(far, z + W, 1.)
            err = s.H / dm / maximum(d, s.rho)
            Ke = Ke + where(far, abs((a + b) / 2 - P) + err + dG, 1 / dm + Gz + dG)**2 / 2
            Ko = Ko + where(far, abs(a - b) / 2 + err, 1 / dm)**2 / 2
        s.Ke, s.Ko = ub(Ke).v, ub(Ko).v

    def run(s, b1, b2, LN0):
        """returns the certified pair (l, gap) of (3.5): the claim holds on the box if l < gap"""
        B1, B2 = X(b1), X(b2); G, C, r0 = s.G, s.C, s.r0; a = exp(X(s.t1)); E, El = G.Eup(B1), G.Elo(B2); Ec = minimum(G.Ecl(B2), El)
        # G and rho fixed on groups of boxes
        if s.group is None or b1 < s.group / 1.12:
            s.group = b1; s.c = fit(G, E, r0, 0); s.rho = X(2 / b1); need(less(s.rho, r0 - s.r1), "r0-r1"); s.pair_kernels()
        o = G.rhi >= r0; full = G.rlo >= r0; cut = o & ~full; q = maximum(G.rlo, r0)
        def outer_product(f, var, rest, Fa, Pa):          # |int_{|z|>=r0} e^{-X} f| by (3.2); cut cells by absolute values
            return abs(((E + El) / 2 * f)[full].sum()) + ((E - El) / 2 * abs(f) + (E - Ec) * var + Ec * rest)[full].sum() + (E * Fa * Pa)[cut].sum()
        P = outer_product(*product_parts(G, {0: s.c}, 0, 0, r0)); J = lambda p: (E * q**(-p))[o].sum()
        I = lambda k: outer_product(*product_parts(G, {0: s.c}, 0, k - 1, r0, gl=[]))
        # radial moments over |zeta|<r1
        W = C.weights(B1).sum(1); r = C.r[1:]; Q = lambda k, j: (W * r**k / (1 - (r / r0)**2)**j).sum()
        M2, M4 = C.moment(B1, B2, 1), C.moment(B1, B2, 2); J14 = J(14)
        even = P * Q(0, 0) + 2 * M2 * I(3) + 2 * M4 * I(5) + 2 * Q(6, 1) * sqrt(P * J14) + (sqrt(Q(4, 0) * J(6)) + sqrt(Q(8, 0) * J(10)) + sqrt(Q(12, 2) * J14))**2
        odd = Q(2, 2) * J(4)
        # all other pairs of cells
        ez = ub(s.g.Eup(B1)).ravel(); ew = ub(exp(minimum(2 * B1 * (s.Pup - s.m_lo), 0)) * s.g.A).ravel()
        S = lambda K: (ez * s.zin * dot(K, ew)).sum() + (ez * s.zout * dot(K, ew * s.notcore)).sum()
        near = s.rho * exp(GAMMA * a * B2 * s.rho) * 2 * pi * exp(-B1 * s.m_lo)                                         # 2 pi n e^{-M/2}
        top = maximum(sqrt(even + S(s.Ke)) + near, sqrt(odd + S(s.Ko)) + near)**2
        return log(top * 2 * B2**2 / (4 * pi**2) / LN0(b1, b2)), X(dn(2 * arb(b1) * s.drop))


def run_cell(t0, t1, edges, r0, r1, n):
    """edges: decreasing list of B; every box must pass. Returns [(B1, B2, l/gap)]"""
    S = DirectCell(t0, t1, r0, r1, n); LN0 = LowerN0(); out = []
    for B2, B1 in zip(edges, edges[1:]):
        l, gap = S.run(B1, B2, LN0)
        if not less(l, gap): raise EnclosureError(f"direct box fails: t [{t0},{t1}] B [{B1},{B2}] l={ub(l).v} gap={gap.v}")
        out.append((B1, B2, float(ub(l).v / gap.v)))
    return out
