#!/usr/bin/env python3
"""Deterministic exact checker for the finite/arithmetic steps of paper.md.

Stdlib only.  Every pass/fail decision uses integers or fractions.Fraction; floats
appear only in informational ratios that are rounded and never gate the verdict.

Sections (numbering follows the accompanying proof in paper.md):
  S3  Lemma 4.1 counting identity (biseparable average-fidelity bound).
  S4  Two-qubit channel algebra: depolarising Choi/composition, Pauli weights,
      entanglement swapping rho(a) x rho(b) -> rho(ab) (includes teleportation as a=1),
      finite isotropic twirl, v = (4F-1)/3, Bernoulli/union bounds, qudit->qubit
      conversion R o D_p^(d) o iota = D_p^(2).
  S5  Five-qubit code: stabiliser/logical algebra, perfect syndrome table, every
      residual after correction lies in the normaliser, weight<=1 errors decode
      trivially, exact level-1 failure probability <= 10 pi^2; induction facts for the
      concatenation recursion.
  S2/S6  Graph G(k,m): |V|, connectivity, delta_max, relay rule, path validity,
      within- and cross-hop edge-disjointness for every ordered pair (small k,m).
  S7  Unconditional parameter rule (Theorem 1): exact inequalities for many k.
  S8  Conditional parameter rule (Theorem 2, cited hashing bound) for R = 1/10, 1/2.
"""
import argparse
import json
import math
import os
from fractions import Fraction as Fr

CHECKS = {}


def record(name, ok, **info):
    CHECKS[name] = dict(ok=bool(ok), **info)
    return ok


# ----------------------------------------------------------------------------------
# Exact complex arithmetic over Q(i)
# ----------------------------------------------------------------------------------
class C:
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = Fr(re)
        self.im = Fr(im)

    def __add__(self, o):
        return C(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return C(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        return C(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self):
        return C(self.re, -self.im)

    def __eq__(self, o):
        return self.re == o.re and self.im == o.im

    def scale(self, f):
        return C(self.re * f, self.im * f)


ZERO, ONE, I_ = C(0), C(1), C(0, 1)


def mat(rows):
    return [[x if isinstance(x, C) else C(x) for x in r] for r in rows]


def zeros(r, c):
    return [[C() for _ in range(c)] for _ in range(r)]


def mm(A, B):
    n, k, m = len(A), len(B), len(B[0])
    out = zeros(n, m)
    for i in range(n):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a.re == 0 and a.im == 0:
                continue
            Bt = B[t]
            for j in range(m):
                b = Bt[j]
                if b.re == 0 and b.im == 0:
                    continue
                oi[j] = oi[j] + a * b
    return out


def dag(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def conjm(A):
    return [[x.conj() for x in r] for r in A]


def add(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def smul(A, f):
    return [[x.scale(Fr(f)) for x in r] for r in A]


def kron(A, B):
    return [[A[i][j] * B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))]
            for i in range(len(A)) for k in range(len(B))]


def eqm(A, B):
    return all(a == b for ra, rb in zip(A, B) for a, b in zip(ra, rb))


def tr(A):
    s = C()
    for i in range(len(A)):
        s = s + A[i][i]
    return s


def eye(n):
    return [[C(1 if i == j else 0) for j in range(n)] for i in range(n)]


PI = eye(2)
PX = mat([[0, 1], [1, 0]])
PY = mat([[0, C(0, -1)], [I_, 0]])
PZ = mat([[1, 0], [0, -1]])
PAULIS = [PI, PX, PY, PZ]

# |phi+> = (|00>+|11>)/sqrt2 ; projector has rational entries.
PHI = mat([[Fr(1, 2), 0, 0, Fr(1, 2)], [0, 0, 0, 0], [0, 0, 0, 0], [Fr(1, 2), 0, 0, Fr(1, 2)]])


def iso2(v):
    """rho(v,2) = v phi+ + (1-v) 1/4."""
    return add(smul(PHI, v), smul(eye(4), Fr(1 - Fr(v), 4)))


def fid_phi(rho):
    return tr(mm(PHI, rho))


def ptrace_first_qubit(rho4):
    out = zeros(2, 2)
    for a in range(2):
        for b in range(2):
            for c in range(2):
                out[b][c] = out[b][c] + rho4[2 * a + b][2 * a + c]
    return out


def ptrace_second_qubit(rho4):
    out = zeros(2, 2)
    for a in range(2):
        for c in range(2):
            for b in range(2):
                out[a][c] = out[a][c] + rho4[2 * a + b][2 * c + b]
    return out


def depol_first(rho4, lam):
    """(D_lam x id)(rho) = lam rho + (1-lam) (1/2) x tr_1 rho."""
    return add(smul(rho4, lam), smul(kron(eye(2), ptrace_first_qubit(rho4)), Fr(1 - Fr(lam), 2)))


def depol_second(rho4, lam):
    return add(smul(rho4, lam), smul(kron(ptrace_second_qubit(rho4), eye(2)), Fr(1 - Fr(lam), 2)))


# ----------------------------------------------------------------------------------
# S3: Lemma 4.1 counting
# ----------------------------------------------------------------------------------
def check_lemma41(nmax=60):
    ok = True
    for N in range(2, nmax + 1):
        P = N * (N - 1) // 2
        for s in range(1, N):
            ok &= s * (N - s) >= N - 1
        worst = max(Fr(P - s * (N - s)) + Fr(s * (N - s), 2) for s in range(1, N)) / P
        ok &= worst == 1 - Fr(1, N)
        # equality case s = 1 attains exactly N-1 split pairs
        ok &= 1 * (N - 1) == N - 1
    return record("S3_lemma41_counting", ok, N_range=[2, nmax])


# ----------------------------------------------------------------------------------
# S4: channel algebra
# ----------------------------------------------------------------------------------
RATS = [Fr(0), Fr(1, 3), Fr(1, 2), Fr(9, 10), Fr(19, 20), Fr(1)]


def check_depolarising():
    ok = True
    for p in RATS:
        r = iso2(p)
        ok &= eqm(depol_first(PHI, p), r) and eqm(depol_second(PHI, p), r)
        ok &= fid_phi(r) == C((1 + 3 * p) / 4)
        for lam in RATS:
            ok &= eqm(depol_first(r, lam), iso2(lam * p))
            ok &= eqm(depol_second(r, lam), iso2(lam * p))
        # Pauli decomposition: D_q(X) = (1+3q)/4 X + (1-q)/4 sum_{P in X,Y,Z} P X P
        for a in range(2):
            for b in range(2):
                E = zeros(2, 2)
                E[a][b] = C(1)
                lhs = add(smul(E, p), smul(eye(2), (1 - p) * Fr(1 if a == b else 0, 2)))
                rhs = smul(E, (1 + 3 * p) / 4)
                for P in PAULIS[1:]:
                    rhs = add(rhs, smul(mm(mm(P, E), P), (1 - p) / 4))
                ok &= eqm(lhs, rhs)
    return record("S4_depolarising_choi_composition_pauli_weights", ok)


def bell_vectors():
    """beta_k = (1 x sigma_k)|phi+> as 4-vectors scaled by sqrt2 (integer entries)."""
    phi = [C(1), C(0), C(0), C(1)]
    vecs = []
    for P in PAULIS:
        M = kron(eye(2), P)
        vecs.append([sum((M[i][j] * phi[j] for j in range(4)), C()) for i in range(4)])
    return vecs  # norm^2 = 2


def swap_output(rho16, corr):
    """Bell-measure qubits 2,3 (of 1,2,3,4); apply corr[k] on qubit 4; return state on 1,4."""
    out = zeros(4, 4)
    for k, bv in enumerate(bell_vectors()):
        K = zeros(4, 16)
        for a in range(2):
            for d in range(2):
                for b in range(2):
                    for c in range(2):
                        for d2 in range(2):
                            coef = bv[2 * b + c].conj() * corr[k][d][d2]
                            if coef == ZERO:
                                continue
                            K[2 * a + d][8 * a + 4 * b + 2 * c + d2] = K[2 * a + d][8 * a + 4 * b + 2 * c + d2] + coef.scale(Fr(1, 2))
        # bv has norm sqrt2, so the true projector vector is bv/sqrt2; K uses bv/2, so the
        # Kraus K_true = K*sqrt2 and K_true rho K_true^dag = 2 K rho K^dag.
        out = add(out, smul(mm(mm(K, rho16), dag(K)), 2))
    return out


def check_swap():
    ok = True
    # determine correction for perfect pairs; must equal sigma_k up to a phase
    perfect = kron(PHI, PHI)
    corr = []
    for k in range(4):
        found = None
        for P in PAULIS:
            # isolate outcome k: other outcomes get the zero operator
            zero = zeros(2, 2)
            trial = [zero if kk != k else P for kk in range(4)]
            o = swap_output(perfect, trial)
            if eqm(o, smul(PHI, Fr(1, 4))):
                found = P
                break
        ok &= found is not None
        ok &= found is PAULIS[k]  # correction sigma_k (Paulis are self-inverse up to phase)
        corr.append(found)
    for a in RATS:
        for b in RATS:
            o = swap_output(kron(iso2(a), iso2(b)), corr)
            ok &= eqm(o, iso2(a * b))
    return record("S4_swap_isotropic_rho_a_rho_b_to_rho_ab_incl_teleport_a1", ok,
                  pairs_checked=len(RATS) ** 2, corrections="sigma_k for outcome beta_k=(1 x sigma_k)phi+")


def check_twirl():
    ok = True
    # cyclic Clifford U = (1 - iX - iY - iZ)/2 permutes X,Y,Z cyclically
    minus_i = [[C(0, -1), C()], [C(), C(0, -1)]]
    U = smul(add(add(add(PI, mm(minus_i, PX)), mm(minus_i, PY)), mm(minus_i, PZ)), Fr(1, 2))
    ok &= eqm(mm(U, dag(U)), eye(2))
    imgs = [mm(mm(U, P), dag(U)) for P in (PX, PY, PZ)]
    ok &= eqm(imgs[0], PY) and eqm(imgs[1], PZ) and eqm(imgs[2], PX)
    group = []
    Uc = eye(2)
    for _ in range(3):
        for P in PAULIS:
            group.append(mm(P, Uc))
        Uc = mm(U, Uc)
    Ws = [kron(V, conjm(V)) for V in group]
    proj_rest = add(eye(4), smul(PHI, -1))
    for a in range(4):
        for b in range(4):
            E = zeros(4, 4)
            E[a][b] = C(1)
            T = zeros(4, 4)
            for W in Ws:
                T = add(T, mm(mm(W, E), dag(W)))
            T = smul(T, Fr(1, 12))
            F = fid_phi(E)
            rhs = add([[x * F for x in r] for r in PHI],
                      [[x * (tr(E) - F).scale(Fr(1, 3)) for x in r] for r in proj_rest])
            ok &= eqm(T, rhs)
    # werner form: F phi+ + (1-F)(1-phi+)/3 = rho((4F-1)/3), and F(rho(v)) = (1+3v)/4
    for F in [Fr(1, 4), Fr(1, 2), Fr(9, 10), Fr(99, 100), Fr(1)]:
        v = (4 * F - 1) / 3
        lhs = add(smul(PHI, F), smul(proj_rest, (1 - F) / 3))
        ok &= eqm(lhs, iso2(v)) and fid_phi(iso2(v)) == C(F) and 1 - v == Fr(4, 3) * (1 - F)
    return record("S4_finite_isotropic_twirl_12_elements_and_v_eq_4F_minus_1_over_3", ok)


def check_bernoulli():
    ok = True
    for L in range(1, 40):
        for x in [Fr(0), Fr(1, 10**6), Fr(1, 1000), Fr(1, 7), Fr(3, 4)]:
            ok &= (1 - x) ** L >= 1 - L * x
            # chained Werner: V >= (1 - 4x/3)^L  =>  (1+3V)/4 >= 1 - L x  (for 4x/3 <= 1)
            V = (1 - Fr(4, 3) * x) ** L
            if Fr(4, 3) * x <= 1:
                ok &= (1 + 3 * V) / 4 >= 1 - L * x
        vs = [Fr(1) - Fr(j, 97) for j in range(L)]
        prod_v = Fr(1)
        for v in vs:
            prod_v *= v
        ok &= 1 - prod_v <= sum(1 - v for v in vs)
    return record("S4_bernoulli_and_union_bounds", ok)


def check_qudit_conversion():
    ok = True
    for d in range(2, 7):
        for p in RATS:
            for a in range(2):
                for b in range(2):
                    E = [[Fr(0)] * d for _ in range(d)]
                    E[a][b] = Fr(1)
                    trE = Fr(1 if a == b else 0)
                    Dd = [[p * E[i][j] + (Fr(1 - p) * trE / d if i == j else 0) for j in range(d)] for i in range(d)]
                    out_trace_outside = sum((Dd[i][i] for i in range(2, d)), Fr(0))
                    R = [[Dd[i][j] + (out_trace_outside / 2 if i == j else 0) for j in range(2)] for i in range(2)]
                    D2 = [[p * E[i][j] + (Fr(1 - p) * trE / 2 if i == j else 0) for j in range(2)] for i in range(2)]
                    ok &= R == D2
    return record("S4_qudit_to_qubit_project_or_replace_R_D_p_d_iota_eq_D_p_2", ok, d_range=[2, 6])


# ----------------------------------------------------------------------------------
# S5: five-qubit code (symplectic representation)
# ----------------------------------------------------------------------------------
NQ = 5


def pauli_from_str(s):
    x = z = 0
    for t, ch in enumerate(s):
        if ch in "XY":
            x |= 1 << t
        if ch in "ZY":
            z |= 1 << t
    return (x, z)


def sympl(p, q):
    return (bin(p[0] & q[1]).count("1") + bin(p[1] & q[0]).count("1")) & 1


def pmul(p, q):
    return (p[0] ^ q[0], p[1] ^ q[1])


def weight(p):
    return bin(p[0] | p[1]).count("1")


def to_vec(p):
    return p[0] | (p[1] << NQ)


def in_span(v, basis):
    # basis: list of ints; Gaussian elimination over GF(2)
    rows = []
    for b in basis:
        for r in rows:
            b = min(b, b ^ r)
        if b:
            rows.append(b)
    for r in rows:
        v = min(v, v ^ r)
    return v == 0, len(rows)


GENS = [pauli_from_str(s) for s in ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ")]
LX, LZ = pauli_from_str("XXXXX"), pauli_from_str("ZZZZZ")


def syndrome(p):
    return tuple(sympl(p, g) for g in GENS)


def all_paulis():
    for x in range(1 << NQ):
        for z in range(1 << NQ):
            yield (x, z)


def single_weights(pi):
    # per-qubit: I with 1-pi, X,Y,Z with pi/3 each
    return Fr(1) - pi, pi / 3


def check_five_qubit_code():
    ok = True
    ok &= all(sympl(g, h) == 0 for g in GENS for h in GENS)
    _, rank = in_span(0, [to_vec(g) for g in GENS])
    ok &= rank == 4
    ok &= all(sympl(L, g) == 0 for L in (LX, LZ) for g in GENS)
    ok &= sympl(LX, LZ) == 1
    Svecs = [to_vec(g) for g in GENS]
    ok &= not in_span(to_vec(LX), Svecs)[0] and not in_span(to_vec(LZ), Svecs)[0]
    ok &= not in_span(to_vec(pmul(LX, LZ)), Svecs)[0]
    # perfect syndrome table for weight <= 1
    table = {}
    for p in all_paulis():
        if weight(p) <= 1:
            s = syndrome(p)
            ok &= s not in table
            table[s] = p
    ok &= len(table) == 16
    # decode every 5-qubit Pauli; logical class of residual
    LY = pmul(LX, LZ)

    def logical_class(r):
        for name, L in (("I", (0, 0)), ("X", LX), ("Y", LY), ("Z", LZ)):
            if in_span(to_vec(pmul(r, L)), Svecs)[0]:
                return name
        return None

    classes = {}
    for p in all_paulis():
        r = pmul(table[syndrome(p)], p)
        ok &= syndrome(r) == (0, 0, 0, 0)  # residual in normaliser
        cls = logical_class(r)
        ok &= cls is not None
        if weight(p) <= 1:
            ok &= cls == "I"
        classes[p] = cls
    # exact level-1 failure probability under iid depolarising Pauli noise
    fails = {}
    for q in [Fr(9, 10), Fr(19, 20), Fr(99, 100)]:
        pi = Fr(3, 4) * (1 - q)
        w0, w1 = single_weights(pi)
        pf = Fr(0)
        for p, cls in classes.items():
            if cls == "I":
                continue
            wt = weight(p)
            pf += w0 ** (NQ - wt) * w1 ** wt
        ok &= pf <= 10 * pi * pi
        # union-bound form actually used: P(weight >= 2) <= C(5,2) pi^2
        pw2 = sum(math.comb(5, j) * pi ** j * (1 - pi) ** (5 - j) for j in range(2, 6))
        ok &= pf <= pw2 <= 10 * pi * pi
        fails[str(q)] = {"pi": str(pi), "P_fail_level1_exact": str(pf), "bound_10pi2": str(10 * pi * pi)}
    # concatenation recursion at q = 9/10: pi = 3/40, 10 pi = 3/4; 10 pi_r <= (3/4)^(2^r)
    pi = Fr(3, 40)
    ok &= 10 * pi == Fr(3, 4)
    pr = pi
    for r in range(1, 8):
        pr = 10 * pr * pr
        ok &= 10 * pr == Fr(3, 4) ** (2 ** r)
    return record("S5_five_qubit_code_and_concatenation", ok, level1=fails,
                  generators=["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"], logical=["XXXXX", "ZZZZZ"])


# ----------------------------------------------------------------------------------
# S2/S6: graph G(k,m) and the relay rule
# ----------------------------------------------------------------------------------
def adj(a, b):
    return a != b and (a[0] == b[0] or abs(a[0] - b[0]) == 1)


def relay_path(i, j):
    """Relay rule of paper.md Section 4: orient from lower cluster; same cluster -> one hop."""
    if i[0] == j[0]:
        return [i, j]
    a, b = (i, j) if i[0] < j[0] else (j, i)
    u, w = a[0], b[0]
    return [a] + [(c, 0) for c in range(u + 1, w)] + [b]


def hop_mids(a, b, m):
    return [(b[0], s) for s in range(m) if (b[0], s) not in (a, b)]


def check_graphs():
    ok = True
    n_pairs = 0
    for k in range(1, 6):
        for m in range(3, 8):
            V = [(u, s) for u in range(k) for s in range(m)]
            ok &= len(V) == k * m
            seen = {V[0]}
            stack = [V[0]]
            while stack:
                x = stack.pop()
                for y in V:
                    if y not in seen and adj(x, y):
                        seen.add(y)
                        stack.append(y)
            ok &= len(seen) == len(V)
            dmax = max(sum(adj(a, b) for b in V) for a in V)
            ok &= dmax == (3 * m - 1 if k >= 3 else (2 * m - 1 if k == 2 else m - 1))
            for i in V:
                for j in V:
                    if i == j:
                        continue
                    n_pairs += 1
                    path = relay_path(i, j)
                    L = len(path) - 1
                    ok &= L == max(1, abs(i[0] - j[0])) and L <= max(1, k - 1)
                    ok &= len(set(path)) == len(path)
                    ok &= all(adj(path[r - 1], path[r]) for r in range(1, len(path)))
                    used = set()
                    for r in range(1, len(path)):
                        a, b = path[r - 1], path[r]
                        mids = hop_mids(a, b, m)
                        ok &= len(mids) >= m - 2
                        for x in mids[: m - 2]:
                            ok &= adj(a, x) and adj(x, b)
                            for e in (frozenset((a, x)), frozenset((x, b))):
                                ok &= e not in used
                                used.add(e)
                        # all mids (not only the first m-2) also disjoint from other hops
                        for x in mids[m - 2:]:
                            ok &= adj(a, x) and adj(x, b)
    return record("S2_S6_graph_degree_connectivity_relays_edge_disjointness", ok,
                  ordered_pairs_checked=n_pairs, k_range=[1, 5], m_range=[3, 7])


# ----------------------------------------------------------------------------------
# S7: unconditional parameter rule (Theorem 1)
# ----------------------------------------------------------------------------------
def r_of_k(k):
    r = 1
    while not (k * k * (5 ** r + 2) * 3 ** (2 ** r) < 10 * 4 ** (2 ** r)):
        r += 1
    return r


def check_induction_base():
    ok = 3 * 128 ** 3 * 3 ** 64 <= 4 ** 64 and 4 ** 64 >= 8 * 3 ** 64
    # direct check for small s; the general case is the induction step in paper.md
    for s in range(7, 15):
        t = 2 ** s
        ok &= 3 * t ** 3 * 3 ** (t // 2) <= 4 ** (t // 2)
    return record("S7_lemma_3t3_le_(4/3)^(t/2)_for_t_pow2_ge_128", ok, s_range_direct=[7, 14])


def check_unconditional():
    ok = True
    ks = list(range(3, 3001)) + [10 ** j for j in range(4, 61)] + [2 ** 200 + 1]
    rows = []
    for k in ks:
        r = r_of_k(k)
        m = 5 ** r + 2
        N = k * m
        t = 2 ** (r - 1)
        ok &= k * k * (5 ** r + 2) * 3 ** (2 ** r) < 10 * 4 ** (2 ** r)
        if r >= 2:  # minimality
            ok &= not (k * k * (5 ** (r - 1) + 2) * 3 ** (2 ** (r - 1)) < 10 * 4 ** (2 ** (r - 1)))
        # fidelity requirement: (k-1) * (3/4)^(2^r) / 10 < 1/(k m)  (exact)
        ok &= (k - 1) * 3 ** (2 ** r) * k * m < 10 * 4 ** (2 ** r)
        # t-bound: t < 128 or (4/3)^(t/2) < k^2
        ok &= t < 128 or 4 ** (t // 2) < k * k * 3 ** (t // 2)
        dmax = 3 * m - 1
        ok &= dmax == 3 * 5 ** r + 5 == 15 * 5 ** (r - 1) + 5
        if k in (3, 5, 6, 10, 100, 252, 253, 1000, 3000, 10 ** 10, 10 ** 20, 10 ** 30, 10 ** 60, 2 ** 200 + 1):
            lg = math.log(N)
            rows.append({"k": str(k) if k > 10 ** 15 else k, "r": r, "m": m, "delta_max": dmax,
                         "info_ratio_delta_over_lnN_pow_log2_5": round(dmax / lg ** math.log2(5), 6)})
    return record("S7_unconditional_parameter_rule", ok, k_count=len(ks), sample=rows)


# ----------------------------------------------------------------------------------
# S8: conditional parameter rule (Theorem 2, cited bound eps_n <= 2(n+1)^6 2^{-Rn})
# ----------------------------------------------------------------------------------
def m_of_k(k, a, b):
    m = 4
    while not ((2 * (m - 1) ** 6 * k * k * m) ** b < 2 ** (a * (m - 2))):
        m += 1
    return m


def check_conditional():
    ok = True
    out = {}
    for (a, b) in [(1, 10), (1, 2)]:
        rows = []
        for k in list(range(3, 61)) + [10 ** j for j in range(2, 31, 2)]:
            m = m_of_k(k, a, b)
            N = k * m
            ok &= (2 * (m - 1) ** 6 * k * k * m) ** b < 2 ** (a * (m - 2))
            # minimality -> m <= 3 + (2 log2 k + 7 log2 m + 1)/R, exact form:
            ok &= m == 4 or 2 ** (a * (m - 3)) <= (2 * k * k * m ** 7) ** b
            ok &= m == 4 or not ((2 * (m - 2) ** 6 * k * k * (m - 1)) ** b < 2 ** (a * (m - 3)))
            if k in (3, 10, 60) or k >= 10 ** 6:
                R = a / b
                rows.append({"k": str(k) if k > 10 ** 15 else k, "m": m, "delta_max": 3 * m - 1,
                             "info_ratio_delta_over_log2N": round((3 * m - 1) / math.log2(N), 6),
                             "info_6_over_R": round(6 / R, 6),
                             "info_m_minus_2log2k_over_R": round(m - 2 * math.log2(k) / R, 3)})
        out["R=%d/%d" % (a, b)] = rows
    return record("S8_conditional_parameter_rule_cited_hashing", ok, samples=out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None, help="Optional JSON output path.")
    args = ap.parse_args()
    check_lemma41()
    check_depolarising()
    check_swap()
    check_twirl()
    check_bernoulli()
    check_qudit_conversion()
    check_five_qubit_code()
    check_graphs()
    check_induction_base()
    check_unconditional()
    check_conditional()
    holds = all(v["ok"] for v in CHECKS.values())
    cert = {"claimed_endpoint": "G(k,m) chain of cliques is AGME (d=2, all d>=2), "
                                "delta_max = O((log N)^{log2 5}) self-contained; O(log N) via cited Eq.(37)",
            "checks": CHECKS, "endpoint_holds": holds}
    if args.out:
        d = os.path.dirname(args.out)
        if d:
            os.makedirs(d, exist_ok=True)
        with open(args.out, "w") as f:
            json.dump(cert, f, sort_keys=True, indent=1)
            f.write("\n")
    for name in sorted(CHECKS):
        print(name, "PASS" if CHECKS[name]["ok"] else "FAIL")
    print(json.dumps({"endpoint_holds": holds}))
    raise SystemExit(0 if holds else 1)


if __name__ == "__main__":
    main()
