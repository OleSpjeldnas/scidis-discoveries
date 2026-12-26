# Grids, cell weights and polar enclosures used by the box certificates (Sections 3, 5 and Appendix B of large_field.md).
# Phi at nodes and mid-points and the Taylor data are computed in ball arithmetic and rounded outwards. Everything else is double precision with a running
# error bound (err.py). "exact" below: a double without error; ub and lb turn a bound into an exact double on the safe side, so that all masks are exact.
from err import *
from geom import PI, TAILC, TAILT, EnclosureError, ball, centre, coef, dn, iv, uu
import math
from flint import arb, arb_mat
GAMMA = 0.3713                 # |grad Phi_t| <= GAMMA e^{|t|}  (F3)


def need(cond, what):
    """a side condition of the proof"""
    if not cond: raise EnclosureError("side condition fails: " + what)


def poly(c, z):                # odd polynomial sum c_j z^{2j+1}
    if not c: return 0 * z
    z2 = z * z; s = c[-1]
    for q in c[-2::-1]: s = s * z2 + q
    return s * z


def dpoly(c, r): return sum(((2 * j + 1) * abs(q) * r**(2 * j) for j, q in enumerate(c)), 0 * r)                         # bound of |g'|
def ddpoly(c, r): return sum(((2 * j + 1) * (2 * j) * abs(q) * r**(2 * j - 1) for j, q in enumerate(c) if j), 0 * r)     # bound of |g''|


class Grid:
    """graded grid of the quarter rectangle in scaled coordinates xi, eta = scaled distances to the sides, in [0,1/2];
    values at the mid-time tm, moved to the whole t-cell by F2"""

    def __init__(s, t0, t1, n, N=170, d0=2e-4, q=1.25):
        need(t0 <= t1, "t-cell"); s.tm = tm = (t0 + t1) / 2; T = X(tm); s.hw = hw = ub(maximum(X(t1) - T, T - X(t0))); xi = [0.]; d = d0; h = .5 / n
        while d < h: xi.append(xi[-1] + d); d *= q
        k = int(math.ceil((.5 - xi[-1]) / h)); st = xi[-1]; xi += [st + (.5 - st) * i / k for i in range(1, k + 1)]
        # nodes are multiples of 2^-40: mid-points and differences of nodes are exact
        xi = np.round(np.array(xi) * 2**40) / 2**40; xi[-1] = .5; need(np.all(np.diff(xi) > 0), "nodes"); mid = (xi[1:] + xi[:-1]) / 2; s.xi, s.mid = xi, mid
        f = lb(exp(-2 * hw)); P = s.table(tm, xi, N)
        # Flo <= Phi <= Nup at nodes, Phi <= Mup at mid-points, all t; exact
        s.Flo = lb(maximum(P[0], 0.) * f); s.Nup = ub(P[1] / f); s.Mup = ub(s.table(tm, mid, N)[1] / f)
        # area of the 4 images
        a, b = exp(T), exp(-T); dx = X(np.diff(xi)); s.A = 4 * outer(dx, dx)
        # z: exact point close to the mid-point (difference e of the computed one, covered by 1e-10 in sh and h)
        x, y = a * (.5 - mid), b * (.5 - mid); need(max(x.e.max(), y.e.max()) < 1e-12, "mid-points"); s.z = X(np.add.outer(x.v, 1j * y.v)); s.r = abs(s.z)
        # sh: shift of the mid-point inside the t-cell; |z(t)-z| <= h for every point z(t) of the cell and every t of the t-cell; exact
        s.sh = ub(s.r * hw * 1.01 + 1e-10); gx, gy = a * dx / 2, b * dx / 2
        s.h = ub(sqrt((gx * gx)[:, None] + (gy * gy)[None, :]) * (1 + 1.01 * hw) + s.sh); s.rlo, s.rhi = lb(maximum(s.r - s.h, 0.)), ub(s.r + s.h)

    @staticmethod
    def table(tm, xs, N):
        """(lower, upper) exact bounds of Phi_{tm} on the product grid 1/2-xs; better of the two series directions; tail 4A^2/pi^3 sum (2j+1)^{-3}"""
        n = len(xs); Y = [arb(1) / 2 - arb(float(x)) for x in xs]; am = arb(tm).exp(); R = (-2 * arb(tm)).exp(); out = []
        for A, r in ((am, R), (1 / am, 1 / R)):
            C = arb_mat(n, N, [(4 * (-1)**j / ((2 * j + 1) * PI)**3) * ((2 * j + 1) * PI * x).cos() for x in Y for j in range(N)])
            D = arb_mat(N, n, [(((2 * j + 1) * PI * r * (x - arb(1) / 2)).exp() + (-(2 * j + 1) * PI * r * (x + arb(1) / 2)).exp()) / (1 + (-(2 * j + 1) * PI * r).exp()) for j in range(N) for x in Y])
            P = C * D; A2 = A * A; tl = ball(uu(A2 / PI**3 / arb(2 * N - 1)**2)); q = [A2 * (arb(1) / 4 - x * x) / 2 for x in Y]
            l_ = np.empty((n, n)); u_ = np.empty((n, n))
            for i in range(n):
                for j in range(n): v = q[i] - A2 * P[i, j] + tl; l_[i, j] = dn(v); u_[i, j] = uu(v)
            out.append((l_, u_))
        (l1, u1), (l2, u2) = out; return X(np.maximum(l1, l2.T)), X(np.maximum(np.minimum(u1, u2.T), 0.))

    # (3.1): cell integrals of e^{-X}, X = 2B Phi
    def Eup(s, B1):
        """upper bound for B>=B1: exact mean of e^{-p-d u}, u in [0,1]; the mean decreases in d, and d is replaced by max(d,1e-7)"""
        F = lb(2 * B1 * s.Flo)
        def E(p, q): d = maximum(maximum(p, q) - minimum(p, q), 1e-7); return exp(-minimum(p, q)) * (-expm1(-d)) / d
        return minimum(E(F[:-1, :-1], F[1:, :-1]), E(F[:-1, :-1], F[:-1, 1:])) * 1.0000003 * s.A

    # lower bound, B<=B2 (Jensen)
    def Elo(s, B2): return exp(-2 * B2 * s.Mup) * s.A
    # area * minimum of e^{-X} on the cell
    def Ecl(s, B2): return exp(-2 * B2 * s.Nup[1:, 1:]) * s.A


def fit(G, E, rb, k, ng=6):
    """odd polynomial g with small weighted norm of z^{-k-1}-g on |z|>=rb (least squares; any coefficients are admissible)"""
    o = G.rlo.v >= rb.v * .98; z = G.z.v[o]; w = np.sqrt(E.v[o] + 1e-12); A = np.array([z**(2 * j + 1) for j in range(ng)]).T * w[:, None]
    r = w * z**(-k - 1.)
    return [X(q) for q in np.linalg.lstsq(np.r_[A.real, A.imag], np.r_[r.real, r.imag], rcond=None)[0]]


def Fk(G, c, k, rb):
    """z^{-k-1}-g(z) at mid-points, and a bound of its derivative on each cell meeting |z|>=rb"""
    r = maximum(G.rlo, rb * .9); return G.z**(-k - 1) - poly(c, G.z), (k + 1) * r**(-k - 2) + dpoly(c, G.rhi)


def product_parts(G, c, k, l, rb, gl=None):
    """f = Re F conj(P), F = z^{-k-1}-g_k, P = z^{-l-1}-g_l: mid value, bound of the variation, bound of the non-linear part of the variation (3.2)"""
    gl = c[l] if gl is None else gl; (v, LinearBound), (u, SecondBound) = Fk(G, c[k], k, rb), Fk(G, gl, l, rb); h = G.h; e, d = LinearBound * h, SecondBound * h
    r = maximum(G.rlo, rb * .9)
    S1 = (k + 1) * (k + 2) * r**(-k - 3) + ddpoly(c[k], G.rhi); S2 = (l + 1) * (l + 2) * r**(-l - 3) + ddpoly(gl, G.rhi)
    av, au = abs(v), abs(u)
    var = av * d + au * e + e * d
    rest = (av * S2 + au * S1 + 2 * LinearBound * SecondBound + (S1 * d + S2 * e) + S1 * S2 * h**2 / 2) * h**2 / 2 + (av * SecondBound + au * LinearBound) * G.sh * 1.01
    return (v.conj() * u).real, var, rest, av + e, au + d


class Polar:
    """|zeta|<R: exact enclosures [lo_j,up_j] of h=Phi-m+|z|^2/4 (j=0) and of d^j/dt^j(Phi-m) (j=1,2) on polar cells, for all t of the t-cell; and the
    moments of e^X. The radii r are exact; the angles are the exact multiples of pi/(2 nth)"""

    def __init__(s, Hc, He, R, nr, nth):
        """Hc, He: mid-points and radii of the coefficients, exact arrays [k-1, j]"""
        K = Hc.shape[0]; s.nth = nth; s.r = X(np.linspace(0, R.v, nr + 1)); r0, r1 = s.r[:-1], s.r[1:]; need(np.all(r0 < r1), "radii")
        s.rm = rm = X((r0.v + r1.v) / 2); s.dr = dr = ub(maximum(r1 - rm, rm - r0)); s.tm = tm = pi * (np.arange(nth) + .5) / (2 * nth); s.dt = dt = pi / (4 * nth)
        s.enc = []; x = (r1 / .4599)**2
        for j in range(Hc.shape[1]):
            c = Fl(np.zeros((nr, nth))); e = TAILC * TAILT[j] * x**(K + 1) / (1 - x)
            for k in range(1, K + 1):
                q = Hc[k - 1, j]; c = c + q * outer(rm**(2 * k), cos(2 * k * tm))
                e = e + abs(q) * 2 * k * r1**(2 * k - 1) * (dr + r1 * dt) + He[k - 1, j] * r1**(2 * k)
            s.enc.append((lb(c - e[:, None]), ub(c + e[:, None])))

    def ring(s, B1):
        """int_{r0}^{r1} e^{-B1 r^2/2} r dr"""
        r0, r1 = s.r[:-1], s.r[1:]; return -exp(-B1 * r0**2 / 2) * expm1(-B1 * (r1 - r0) * (r1 + r0) / 2) / B1

    def weights(s, B1):
        """upper bounds of the integrals of e^{X-M} over the polar cells (4 images), B>=B1; Phi<=m is used as h<=r^2/4"""
        return exp(2 * B1 * minimum(s.enc[0][1], s.r[1:][:, None]**2 / 4)) * (s.ring(B1) * 2 * pi / s.nth)[:, None]

    def moment(s, B1, B2, k, rmax=None):
        """upper bound of |int_{|z|<rmax} e^{X-M} z^{2k}|, B in [B1,B2]: signed angular sums (3.3)"""
        lo_, up_ = s.enc[0]; eu = exp(maximum(2 * B1 * up_, 2 * B2 * up_)); el = exp(minimum(2 * B1 * lo_, 2 * B2 * lo_))
        w = sin(pi * (np.arange(s.nth + 1) * k) / s.nth); S = (w[1:] - w[:-1]) / (2 * k)
        ang = 4 * (abs(((eu + el) / 2 * S).sum(1)) + ((eu - el) / 2).sum(1) * pi / 2 / s.nth); v = ang * s.ring(B1) * s.r[1:]**(2 * k)
        return (v if rmax is None else v[s.r[:-1] < rmax]).sum()


def taylor(t0, t1, K, N, parts=1):
    """(m-balls [m,m',m''], mid-points and radii of H_{2k}^{(j)}, j=0,1,2, exact) for all t in [t0,t1]"""
    L = [[None] * 3 for _ in range(K + 1)]; T0, T1 = arb(t0), arb(t1)
    for i in range(parts):
        mi, H = centre(iv(T0 + (T1 - T0) * i / parts, T0 + (T1 - T0) * (i + 1) / parts), K, N); H[0] = mi
        for k in range(K + 1):
            for j, v in enumerate(coef(H[k])): v = v * (1, 1, 2)[j]; L[k][j] = v if L[k][j] is None else L[k][j].union(v)
    l, u = [X(np.array([[f(v) for v in L[k]] for k in range(1, K + 1)])) for f in (dn, uu)]; Hc = X((l.v + u.v) / 2)
    return L[0], Hc, ub(maximum(u - Hc, Hc - l))
