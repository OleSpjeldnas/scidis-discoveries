# Scalar certificate (moderate_field.md, section 6).  Everything that enters an inequality is ball arithmetic
# (python-flint, 200 bits).  Double precision is used only to find the coefficients of trial polynomials (class Trial);
# these doubles are then exact rational numbers.
import numpy as np
import scipy.linalg as sl
from flint import arb, arb_mat, fmpq, ctx
from math import comb
ctx.prec = 200
ZERO = arb(0)
CELLS = 8                     # number of cells in k, item 6.6


def ex(x):
    """the exact value of a double (or of a rational number) as a ball"""
    n, d = x.as_integer_ratio()
    return arb(fmpq(n, d))


def rat(a, b=1):
    return arb(fmpq(a, b))


# ------------------------------------------------------------------ trial polynomials (item 6.1); not part of the proof
class Trial:
    """approximate Taylor coefficients of the lowest eigenfunction of S + gW near (B0, gc), in the basis psi_i(x) psi_j(y)
    with factor 1 (i even) or i (i odd), i + j = par mod 2"""

    def __init__(s, M, par):
        s.M, s.par = M, par
        L = M + 4
        n = np.arange(L)
        j = np.arange(M)
        T = np.zeros((L, M))
        c = .5 / np.sqrt(2 * j + 3.)
        T[j + 2, j] = c / np.sqrt(2 * j + 5.)
        T[j, j] = -c / np.sqrt(2 * j + 1.)
        up = (n[None, :] > n[:, None]) & ((n[None, :] - n[:, None]) % 2 == 1)
        D = np.where(up, 2 * np.sqrt((2 * n[:, None] + 1.) * (2 * n[None, :] + 1.)), 0.)
        X = np.zeros((L, L))
        k = n[:-1]
        X[k + 1, k] = X[k, k + 1] = .5 * (k + 1) / np.sqrt((2 * k + 1.) * (2 * k + 3.))
        m1, k1, x1, d1, q1 = T.T @ T, (D @ T).T @ (D @ T), T.T @ X @ T, T.T @ D @ T, T.T @ X @ X @ T
        a, b = np.meshgrid(j, j, indexing='ij')
        sel = (a + b) % 2 == par
        s.i, s.j = a, b = a[sel], b[sel]

        def kron(F, H):
            return F[a][:, a] * H[b][:, b]
        sg = np.where(a % 2 == 0, 1., -1.)[:, None]
        J1, J2 = sg * kron(d1, x1), -sg * kron(x1, d1)
        P1 = [kron(k1, m1), (J1 + J1.T) / 2, kron(m1, q1) / 4]          # P_1^2 = P1[0] + B P1[1] + B^2 P1[2]
        P2 = [kron(m1, k1), (J2 + J2.T) / 2, kron(q1, m1) / 4]
        s.S = [p + q for p, q in zip(P1, P2)]
        s.W = [q - p for p, q in zip(P1, P2)]
        s.G = kron(m1, m1)
        pos = {(p, q): r for r, (p, q) in enumerate(zip(a, b))}
        s.swap = np.array([pos[q, p] for p, q in zip(a, b)])
        s.ep = np.where(a % 2 == 0, 1., -1.)

    def taylor(s, B0, gc, I, J):
        """matrices C[i,j], i <= I, j <= J: coefficient of h^i k^j.  For gc = 0 (par = 0) every C[i,j] is projected exactly
        onto the class A (j even) or B (j odd) of item 6.1"""
        def exp(Y):
            return [Y[0] + B0 * Y[1] + B0 * B0 * Y[2], Y[1] + 2 * B0 * Y[2], Y[2]]
        S, W, G = exp(s.S), exp(s.W), s.G
        S = [p + gc * q for p, q in zip(S, W)]
        w, V = sl.eigh(S[0], G, subset_by_index=[0, 0])
        l0, v = w[0], V[:, 0]
        Gv = G @ v
        fac = sl.cho_factor(S[0] - l0 * G + 50 * np.outer(Gv, Gv))

        def cls(y, odd):
            if gc != 0. or s.par == 1:
                return y
            return (y + (-1. if odd else 1.) * s.ep * y[s.swap]) / 2
        x = {(0, 0): cls(v, 0)}
        ev = {}
        for tot in range(1, I + J + 1):
            for j in range(min(J, tot) + 1):
                i = tot - j
                if i > I:
                    continue
                r = np.zeros(len(v))
                for l in range(min(i, 2) + 1):
                    if l:
                        r -= S[l] @ x[i - l, j]
                    if j:
                        r -= W[l] @ x[i - l, j - 1]
                for (k, l), e in ev.items():
                    if k <= i and l <= j:
                        r += e * (G @ x[i - k, j - l])
                ev[i, j] = e = -(v @ r)
                r += e * Gv
                y = sl.cho_solve(fac, r)
                y += sl.cho_solve(fac, r - (S[0] @ y - l0 * (G @ y)))
                x[i, j] = cls(y - v * (Gv @ y), j % 2)
        out = {}
        for key, y in x.items():
            C = np.zeros((s.M, s.M))
            C[s.i, s.j] = y
            out[key] = C
        return out


# ------------------------------------------------------------------ exact operators on Legendre coefficients (item 6.2)
class Ops:
    def __init__(s, M):
        L = s.L = M + 4
        T, s.D, s.X, s.sg = arb_mat(L, M), arb_mat(L, L), arb_mat(L, L), arb_mat(L, L)
        for j in range(M):
            c = 1 / (2 * rat(2 * j + 3).sqrt())
            T[j + 2, j] = c / rat(2 * j + 5).sqrt()
            T[j, j] = -c / rat(2 * j + 1).sqrt()
        for k in range(L):
            s.sg[k, k] = rat(1 if k % 2 == 0 else -1)
            for n in range(k + 1, L, 2):
                s.D[k, n] = 2 * rat((2 * k + 1) * (2 * n + 1)).sqrt()
            if k + 1 < L:
                s.X[k, k + 1] = s.X[k + 1, k] = rat(k + 1, 2) / rat((2 * k + 1) * (2 * k + 3)).sqrt()
        s.T, s.Tt, s.Dt = T, T.transpose(), s.D.transpose()

    def legendre(s, C):
        return s.T * arb_mat([[ex(v) for v in r] for r in C.tolist()]) * s.Tt

    def apply(s, A, b):
        """S(b+h)A and W(b+h)A as lists of the three coefficients of h^0, h^1, h^2"""
        DA, AD, XA, AX = s.D * A, A * s.Dt, s.X * A, A * s.X
        p1 = [(s.D * DA) * rat(-1), s.sg * (DA * s.X), (AX * s.X) * rat(1, 4)]
        p2 = [(AD * s.Dt) * rat(-1), (s.sg * (XA * s.Dt)) * rat(-1), (s.X * XA) * rat(1, 4)]
        out = []
        for y in ([u + v for u, v in zip(p1, p2)], [v - u for u, v in zip(p1, p2)]):
            out.append([y[0] + y[1] * b + y[2] * (b * b), y[1] + y[2] * (2 * b), y[2]])
        return out


def dot(A, C):
    return sum((u * v for u, v in zip(A.entries(), C.entries())), ZERO)


def polyabs(c, h):
    return sum((abs(v) * h**i for i, v in enumerate(c)), ZERO)


# ------------------------------------------------------------------ upper bound of lambda_0 (item 6.3)
class Lam:
    """polynomial Lam(h) = sum c[i] h^i >= lambda_0(B0+h) for |h| <= eta; ok: Lam(h) <= B0 + h + Eup is proved"""

    def __init__(s, O, P, B0, eta, I, Eup):
        h, b = ex(eta), ex(B0)
        X = [O.legendre(C) for _, C in sorted(P.taylor(B0, 0., I, 0).items())]
        SX = [O.apply(A, b)[0] for A in X]
        num, den = [ZERO] * (2 * I + 3), [ZERO] * (2 * I + 1)
        for a in range(I + 1):
            for c in range(I + 1):
                den[a + c] += dot(X[a], X[c])
                for l in range(3):
                    num[a + c + l] += dot(X[a], SX[c][l])
        c = []
        for i in range(2 * I + 2):                                   # power series num/den, rounded to exact numbers
            t = num[i]
            for k in range(1, min(i, 2 * I) + 1):
                t -= den[k] * c[i - k]
            c.append((t / den[0]).mid())
        rem = num + [ZERO] * (2 * I - 1)
        for i, v in enumerate(c):
            for k, w in enumerate(den):
                rem[i + k] -= v * w
        dmin = den[0] - polyabs([ZERO] + den[1:], h)
        s.delta = (polyabs(rem, h) / dmin).upper() if dmin > 0 else arb('nan')
        c[0] = (c[0] + s.delta).upper()
        s.c, s.b, s.h = c, b, h
        s.sup = polyabs(c, h)
        s.ok = bool(dmin > 0 and c[0] - b - ex(Eup) + polyabs([ZERO, c[1] - 1] + c[2:], h) <= 0
                    and c[0] - polyabs([ZERO] + c[1:], h) > 0)


# ------------------------------------------------------------------ majorant of sigma (item 6.4)
def sigma_taylor(gc, delta, p):
    """coefficients s[0..p] with s(k) >= sqrt(1-(gc+k)^2) for |k| <= delta, and rho with s(k) - sqrt(...) <= 2 rho"""
    g, d = ex(gc), ex(delta)
    s = [(1 - g * g).sqrt()]
    f = [1 - g * g, -2 * g, rat(-1)] + [ZERO] * p
    for j in range(1, p + 1):                                        # s*s = 1-(gc+k)^2
        s.append((f[j] - sum((s[i] * s[j - i] for i in range(1, j)), ZERO)) / (2 * s[0]))
    q = d / (1 - g)
    if not q < 1:
        return None
    rho = 2 * (1 - g).sqrt() * q**(p + 1) / (1 - q)
    s[0] += rho
    return s, rho


def centred_sigma(G):
    """item 6.4 at gc = 0"""
    G = ex(G)
    return [rat(1), ZERO, rat(-1, 2), ZERO, rat(-1, 8), ZERO, rat(-1, 16), ZERO, rat(-5, 128)], rat(7, 256) * G**10 / (1 - G * G) / 2


# ------------------------------------------------------------------ the polynomials q(h,k) and z(h,k) (item 6.5)
class Series:
    def __init__(s, O, P, B0, gc, I, J, lam, sb):
        b, c = ex(B0), ex(gc)
        x, Sx, Wx = {}, {}, {}
        for key, C in P.taylor(B0, gc, I, J).items():
            if gc == 0. and P.par == 0:                              # exact class membership (item 6.1), needed in Lemma 6.7
                m = np.arange(P.M) % 2 == 0
                sy = np.where(m[:, None], 1., -1.) * (1. if key[1] % 2 == 0 else -1.)
                if not np.array_equal(C, sy * C.T):
                    raise ArithmeticError('class')
            x[key] = A = O.legendre(C)
            Sx[key], Wx[key] = O.apply(A, b)
            Sx[key] = [u + v * c for u, v in zip(Sx[key], Wx[key])]
        La = lam.c
        z = {}
        for i in range(I + max(len(La) - 1, 2) + 1):
            for j in range(J + max(len(sb) - 1, 1) + 1):
                m = arb_mat(O.L, O.L)
                for l in range(3):
                    if (i - l, j) in x:
                        m += Sx[i - l, j][l]
                    if (i - l, j - 1) in x:
                        m += Wx[i - l, j - 1][l]
                for n, u in enumerate(sb):
                    if j - n < 0 or j - n > J:
                        continue
                    for a, v in enumerate(La):
                        if (i - a, j - n) in x:
                            m -= x[i - a, j - n] * (v * u)
                z[i, j] = m
        kz, kx = list(z), list(x)
        gram = arb_mat([z[k].entries() for k in kz]) * arb_mat([x[k].entries() for k in kx]).transpose()
        s.q = {}
        for a, (i, j) in enumerate(kz):
            for c_, (k, l) in enumerate(kx):
                s.q[i + k, j + l] = s.q.get((i + k, j + l), ZERO) + gram[a, c_]
        s.nz = {k: dot(m, m).upper().sqrt().upper() for k, m in z.items()}
        s.nx = {k: dot(m, m).upper().sqrt().upper() for k, m in x.items()}
        s.x00 = dot(x[0, 0], x[0, 0]).lower().sqrt().lower()

    def common(s, h, d):
        """upper bound of q and lower bound of |x| on |h| <= h, |k| <= d"""
        qu = sum((abs(v) * h**i * d**j for (i, j), v in s.q.items()), ZERO)
        xl = s.x00 - sum((v * h**i * d**j for (i, j), v in s.nx.items() if (i, j) != (0, 0)), ZERO)
        return qu, xl


def transition(r0, dg, gmax):
    """item 5.1: the interpolated shift p satisfies p(g_0) >= 1 at g_0 = 2 sqrt(r_0), and g_0 <= dg"""
    g0, d = 2 * ex(r0).sqrt(), ex(dg)
    eps = d * d / (8 * (1 - ex(gmax)**2)**rat(3, 2))
    return bool(g0 < d and eps * d >= g0 * (1 - (1 - d * d).sqrt()))


def number(x):
    return float(x.mid())


def box_away(O, P, B0, eta, gc, delta, I, J, p, lam, kap):
    """Lemma 6.6: S + gW - sigma lambda_0 >= 0 for |B-B0| <= eta, |g-gc| <= delta in the sector of P.  returns (ok, ratio, q-ratio)"""
    h, d = ex(eta), ex(delta)
    sb, rho = sigma_taylor(gc, delta, p)
    s = Series(O, P, B0, gc, I, J, lam, sb)
    k1 = ex(kap) - 2 * rho * lam.sup
    xl = s.common(h, d)[1]
    ok, r1, r2 = bool(k1 > 0 and xl > 0), 0., 0.
    ni, nj = max(i for i, _ in s.q) + 1, max(j for _, j in s.q) + 1
    dc = d / CELLS
    for m in range(CELLS):                                           # cell |k - kc| <= dc
        kc = dc * (2 * m + 1 - CELLS)
        top = abs(kc) + dc
        qu, ql = ZERO, ZERO
        for i in range(ni):
            for l in range(nj):                                      # coefficient of h^i (k-kc)^l
                v = sum((s.q.get((i, j), ZERO) * comb(j, l) * kc**(j - l) for j in range(l, nj)), ZERO)
                qu += abs(v) * h**i * dc**l
                ql += v if i == l == 0 else -abs(v) * h**i * dc**l
        zn = sum((v * h**i * top**j for (i, j), v in s.nz.items()), ZERO)
        ok = ok and bool(ql > 0 and qu < k1 * xl * xl and zn * zn <= k1 * ql)
        r1, r2 = max(r1, number(zn * zn / (k1 * ql))), max(r2, number(qu / (k1 * xl * xl)))
    return ok, r1, r2


def box_zero(O, P, B0, eta, G, rlo, I, J, lam, kap):
    """Lemma 6.7: the even sector for |B-B0| <= eta, 0 < g <= G"""
    h, G_, r0 = ex(eta), ex(G), ex(rlo)
    sb, rho = centred_sigma(G)
    s = Series(O, P, B0, 0., I, J, lam, sb)
    k1 = ex(kap) - 2 * rho * lam.sup
    qu, xl = s.common(h, G_)

    def low(g):                                                      # q(h,g) >= g^2 low for glo <= g <= G when called with (glo, G)
        lo, hi = g
        return s.q[0, 2] - sum((abs(v) * h**i * (hi**(j - 2) if j >= 2 else lo**(j - 2)) for (i, j), v in s.q.items() if (i, j) != (0, 2)), ZERO)
    glo = 2 * r0.sqrt() * (1 - r0)
    q2 = low((glo, G_))
    zn = sum((v * h**i * (G_**(j - 1) if j >= 1 else 1 / glo) for (i, j), v in s.nz.items()), ZERO)
    okE = bool(k1 > 0 and xl > 0 and q2 > 0 and qu < k1 * xl * xl and zn * zn <= k1 * q2)
    g0 = 2 * r0.sqrt()
    sb0 = sum((v * g0**j for j, v in enumerate(sb)), ZERO)
    eA, eB = abs((1 - 2 * r0) - sb0), abs(1 - sb0)
    nA = sum((v * h**i * g0**j for (i, j), v in s.nx.items() if j % 2 == 0), ZERO)
    nB = sum((v * h**i * g0**j for (i, j), v in s.nx.items() if j % 2 == 1), ZERO)
    q0 = g0 * g0 * low((g0, g0)) - lam.sup * (eA * nA * nA + eB * nB * nB)
    z0 = sum((v * h**i * g0**j for (i, j), v in s.nz.items()), ZERO) + lam.sup * (eA * nA + eB * nB)
    okF = bool(q0 > 0 and z0 * z0 <= k1 * q0)
    return okE and okF, max(number(zn * zn / (k1 * q2)), number(z0 * z0 / (k1 * q0))), number(qu / (k1 * xl * xl))
