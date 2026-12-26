# Gap certificate (moderate_field.md, section 5): IEEE double precision with the a posteriori rounding bound of section 7.
import numpy as np
import scipy.linalg as sl
U = 2.0**-53
OMEGA = 2.0**-36              # relative allowance for every assembled entry (table of section 7)
CW = 64.0                     # constant C_W of Lemma 5.1
CHUNK = 512                # rows of the ring treated at once
W1, W2, W3 = 1.125, 18.0, 18.0          # 1/W1 + 1/W2 + 1/W3 = 1 (item 5.5)


def sector_modes(rects, par, N2):
    """finite set F (union of rectangles, m + n = par mod 2) and the ring: all other modes with max(m,n) <= N2 (item 5.3)"""
    inF = np.zeros((N2 + 1, N2 + 1), bool)
    for a, b in rects:
        if max(a, b) > N2:
            raise ValueError('rectangle')
        inF[1:a + 1, 1:b + 1] = True
    m, n = np.meshgrid(np.arange(N2 + 1), np.arange(N2 + 1), indexing='ij')
    ok = (m > 0) & (n > 0) & ((m + n) % 2 == par)
    return (m[ok & inF], n[ok & inF]), (m[ok & ~inF], n[ok & ~inF])


def table_1d(rows, cols):
    """D, X, Q of item 5.2 for 1 <= m <= rows, 1 <= n <= cols"""
    m, n = np.arange(1, rows + 1.)[:, None], np.arange(1, cols + 1.)[None, :]
    odd = (m + n) % 2 == 1
    d = np.where(m != n, (m - n) * (m + n), 1.)
    D = np.where(odd, 4 * m * n / d, 0.)
    X = np.where(odd, -8 * m * n / (np.pi**2 * d * d), 0.)
    Q = np.where(odd, 0., 8 * m * n / (np.pi**2 * d * d))
    k = np.arange(min(rows, cols))
    Q[k, k] = 1 / 12 - 1 / (2 * np.pi**2 * (k + 1.)**2)
    return D, X, Q


class Gap:
    def __init__(s, rects, N2, par, e, B0):
        """B0: any field in the middle of the piece, used for the scaling only"""
        s.par, s.e, s.N2 = par, e, N2
        (s.m, s.n), (s.M, s.N) = sector_modes(rects, par, N2)
        o = np.argsort(s.M % 2, kind='stable')                       # ring rows sorted by the parity of m
        s.M, s.N = s.M[o], s.N[o]
        o = np.argsort(s.m % 2, kind='stable')                       # columns also
        s.m, s.n = s.m[o], s.n[o]
        nx = s.nx = int(max(s.m.max(), s.n.max()))
        s.dim = len(s.m)
        s.fD, s.fX, s.fQ = table_1d(N2, nx)
        D, X, Q = s.fD[:nx], s.fX[:nx], s.fQ[:nx]
        a, b = s.m - 1, s.n - 1

        def kron(F, H):
            return F[a][:, a] * H[b][:, b]
        diag = np.pi**2 * (s.m**2 + s.n**2.) + B0**2 / 4 * (Q[a, a] + Q[b, b]) - B0
        s.d = d = 2.0**np.round(-np.log2(np.maximum(diag, 2.)) / 2)  # powers of two: the scaling is exact
        dd = d[:, None] * d[None, :]
        one = np.eye(nx)
        sg = np.where(s.m % 2 == 1, 1., -1.)[:, None]
        s.J1, s.J2 = sg * kron(D, X) * dd, -sg * kron(X, D) * dd     # item 5.2
        s.R1, s.R2 = kron(one, Q) / 4 * dd, kron(Q, one) / 4 * dd
        TD, TX, TQ = s.far_tables()
        K = np.diag(np.pi**2 * np.arange(1, nx + 1.)**2)
        # far tail, item 5.5: rows m > N2 (first list), rows n > N2 (second list)
        s.Y = [[W1 * kron(TD, Q) * dd, W2 * kron(TX, K) * dd, W3 / 16 * kron(TQ, one) * dd],
               [W1 * kron(Q, TD) * dd, W2 * kron(K, TX) * dd, W3 / 16 * kron(one, TQ) * dd]]
        s.absJ = [abs(s.J1).sum(1), abs(s.J2).sum(1)]
        s.absR = [abs(s.R1).sum(1), abs(s.R2).sum(1)]
        s.absY = [[abs(y).sum(1) for y in p] for p in s.Y]
        s.B0 = B0

    def far_tables(s):
        """T_D, T_X, T_Q of item 5.5"""
        nx, N2 = s.nx, s.N2
        N3 = 60 * N2
        m, p = np.arange(N2 + 1, N3 + 1.)[:, None], np.arange(1, nx + 1.)[None, :]
        d = m * m - p * p
        odd = (m + p) % 2 == 1
        rD = np.where(odd, 4 * p / (np.pi * d), 0.)
        rX = np.where(odd, 8 * p / (np.pi**3 * d * d), 0.)
        rQ = np.where(odd, 0., 8 * p / (np.pi**3 * d * d))
        S = nx * (nx + 1) / 2
        t = 1 / (1 - (nx / N3)**2)
        cD = 16 / np.pi**2 * S * t**2 / (3 * N3**3.)
        cX = 64 / np.pi**6 * S * t**4 / (7 * N3**7.)
        P = np.diag(p[0])
        return rD.T @ rD + 1.001 * cD * P, rX.T @ rX + 1.001 * cX * P, rQ.T @ rQ + 1.001 * cX * P

    def trial_vector(s, g):
        """approximate lowest eigenvector of the finite block at field B0 (in unscaled coordinates); not part of the proof"""
        H = (1 - g) * (s.B0 * s.J1 + s.B0**2 * s.R1) + (1 + g) * (s.B0 * s.J2 + s.B0**2 * s.R2)
        q = 1 / s.d
        H = q[:, None] * H * q[None, :]
        i = np.arange(s.dim)
        H[i, i] += np.pi**2 * ((1 - g) * s.m**2 + (1 + g) * s.n**2)
        return sl.eigh((H + H.T) / 2, subset_by_index=[0, 0])[1][:, 0]

    def node(s, g, bmax, eta, shmax):
        """matrices A[0..5] with coefficients 1, b, c, b^2, b c, c^2 (c = b^2 - eta^2): finite block minus ring loss minus far
        tail, scaled by d; and the row sums of the absolute values of all terms (item 5.6)"""
        e, u1, u2, d = s.e, 1 - g, 1 + g, s.d
        sig = ((1 / e - 1) * bmax * bmax / 8 + eta * eta / 8 + shmax) * (1 + 2.0**-40)       # item 5.4
        kf = np.pi**2 * (s.N2 + 1.)**2
        q1, q2 = ((1 - e) * u1 - sig / kf) * (1 - 2.0**-30), ((1 - e) * u2 - sig / kf) * (1 - 2.0**-30)
        if not (0 <= g < 1 and q1 > .05 and q2 > .05):
            raise ArithmeticError('far tail')
        n = s.dim
        i = np.arange(n)
        K = np.zeros((n, n))
        K[i, i] = np.pi**2 * (u1 * s.m**2 + u2 * s.n**2) * d * d
        A = [K, u1 * s.J1 + u2 * s.J2, u1 * s.R1 + u2 * s.R2]
        V = [K[i, i].copy(), u1 * s.absJ[0] + u2 * s.absJ[1], u1 * s.absR[0] + u2 * s.absR[1]]
        G = [np.zeros((n, n)) for _ in range(3)]
        v = [np.zeros(n) for _ in range(3)]
        a, b = s.m - 1, s.n - 1
        for st in range(0, len(s.M), CHUNK):
            M, N = s.M[st:st + CHUNK], s.N[st:st + CHUNK]
            c = (1 - e) * np.pi**2 * (u1 * M**2 + u2 * N**2.) - sig
            if not (c > .01 * (c + sig)).all():
                raise ArithmeticError('ring')
            w = d[None, :] / np.sqrt(c)[:, None]
            DM, XM, QM = s.fD[M - 1][:, a], s.fX[M - 1][:, a], s.fQ[M - 1][:, a]
            DN, XN, QN = s.fD[N - 1][:, b], s.fX[N - 1][:, b], s.fQ[N - 1][:, b]
            sg = np.where(M % 2 == 1, 1., -1.)[:, None]
            t1, t2 = u1 * DM * XN * w, u2 * XM * DN * w
            VJ, aJ = sg * (t1 - t2), abs(t1) + abs(t2)
            VR = (u1 * (M[:, None] == s.m) * QN + u2 * QM * (N[:, None] == s.n)) / 4 * w
            aR = abs(VR)
            G[0] += VJ.T @ VJ
            X = VJ.T @ VR
            G[1] += X + X.T
            G[2] += VR.T @ VR
            rJ, rR = aJ.sum(1), aR.sum(1)
            v[0] += aJ.T @ rJ
            v[1] += aJ.T @ rR + aR.T @ rJ
            v[2] += aR.T @ rR
        y, ay = s.Y, s.absY
        c2 = (u1 * u1 / q1, u2 * u2 / q1, u2 * u2 / q2, u1 * u1 / q2)
        G[0] += c2[0] * y[0][0] + c2[1] * y[0][1] + c2[2] * y[1][0] + c2[3] * y[1][1]
        G[2] += c2[1] * y[0][2] + c2[3] * y[1][2]
        v[0] += c2[0] * ay[0][0] + c2[1] * ay[0][1] + c2[2] * ay[1][0] + c2[3] * ay[1][1]
        v[2] += c2[1] * ay[0][2] + c2[3] * ay[1][2]
        return A + [-x for x in G], V + v

    def matrix(s, A, V, b, eta, shift, w):
        """the matrix of item 5.6 at the field node b, and the bound eps of the norm of its rounding error"""
        c = b * b - eta * eta
        f = [1., b, c, b * b, b * c, c * c]
        H = A[0].copy()
        for x, y in zip(f[1:], A[1:]):
            H += x * y
        ws = s.d * w
        H += CW * np.outer(ws, ws)
        i = np.arange(s.dim)
        H[i, i] -= shift * s.d**2
        row = sum(abs(x) * y for x, y in zip(f, V)) + shift * s.d**2 + CW * abs(ws) * abs(ws).sum()
        return (H + H.T) / 2, OMEGA * float(row.max())

    def positive(s, H, eps):
        """True only if every symmetric matrix within eps (2-norm) of H is positive definite (item 7.4)"""
        n = s.dim
        delta = eps + 8 * (n + 50) * U
        H[np.arange(n), np.arange(n)] -= 3 * delta
        L, info = sl.lapack.dpotrf(H, lower=1, clean=1)
        if info != 0:
            return False
        E = L @ L.T
        E -= H
        a = abs(L)
        res = 1.01 * float(np.sqrt((E * E).sum())) + 1.01 * (n + 3) * U * float((a @ a.sum(0)).max()) + 4 * U * float(abs(H).sum(1).max())
        return bool(np.isfinite(res) and eps + res < 3 * delta)


def shift_nodes(g, dg, gmax):
    """p(g_k) of item 5.1: sqrt(1-g^2) + dg^2/(8 (1-gmax^2)^(3/2)), rounded up"""
    return (np.sqrt(1 - g * g) + dg * dg / (8 * (1 - gmax * gmax)**1.5)) * (1 + 2.0**-45)
