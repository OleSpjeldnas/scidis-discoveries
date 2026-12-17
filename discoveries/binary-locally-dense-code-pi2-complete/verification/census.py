#!/usr/bin/env python3
"""Finite sanity checks for the alpha-LDCP Pi_2^p-hardness proof (see paper.md).

Standard library only.  Run as:  python3 verification/census.py
Prints a deterministic report and exits 0 iff every check passes.

Sections
  (1) exact Fraction checks of the Lemma B constants and of the choice t(alpha);
  (2) exhaustive census of the idealised gadget (rows = all of F_2^K);
  (3) AGHP instances: exact bias, exhaustive distance vs. the general Lemma B bound,
      coset floor, read-out (when unit rows are appended);
  (4) end-to-end: every small CRP instance -> reduction output -> brute-force alpha-LDCP
      decision, compared with the brute-force covering-radius answer.
These are sanity evidence only; the theorem rests on the written proof.
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations

try:
    (0).bit_count()

    def popcount(x):
        return x.bit_count()
except AttributeError:  # pragma: no cover
    def popcount(x):
        return bin(x).count("1")


def parity(x):
    return popcount(x) & 1


OUT = []
FAILS = []


def log(line):
    OUT.append(line)


def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    log(f"[{status}] {name}" + (f" :: {detail}" if detail else ""))
    if not cond:
        FAILS.append(name)


def ffmt(x):
    return f"{float(x):.6f}"


# ----------------------------------------------------------------------------------------
# Lemma B constants
# ----------------------------------------------------------------------------------------
EPS0 = Fr(1, 64)


def P_e(e, eps):
    p = Fr(1)
    for m in range(1, e + 1):
        p *= 1 - Fr(1, 2 ** m) - eps
    return p


def B_term(e, t, eps):
    """Lower bound on E|F_i| (normalised weight) when the order of f is e."""
    if e == 1:
        return 2 * (1 - ((1 + eps) / 2) ** t)
    return 2 ** e * (1 - (1 - P_e(e, eps)) ** (t // e))


def lemmaB_bound(t, eps):
    return min(B_term(e, t, eps) for e in range(1, t + 1))


def choose_t(a, b):
    """t(alpha) = max(4, least t with theta^t < (2a-b)/(2a)), theta = (1+eps0)/2 = 65/128."""
    theta = (1 + EPS0) / 2
    target = Fr(2 * a - b, 2 * a)
    t = 1
    while not (theta ** t < target):
        t += 1
    return max(4, t), t


def section1():
    log("== (1) Lemma B constants (eps = 1/64) and choice of t(alpha) ==")
    bad = []
    for t in range(4, 41):
        b1 = B_term(1, t, EPS0)
        if not b1 < 2:
            bad.append((t, 1))
        mins = None
        for e in range(2, t + 1):
            be = B_term(e, t, EPS0)
            if not be >= 2:
                bad.append((t, e))
            mins = be if mins is None else min(mins, be)
        if t in (4, 5, 6, 8, 12, 20, 40):
            log(f"  t={t}: B_1={ffmt(b1)}  min_(2<=e<=t) B_e={ffmt(mins)}")
    check("for 4<=t<=40: every e>=2 term >= 2 and e=1 term < 2", not bad, f"violations={bad}")
    # the two closed-form facts used in the written proof
    v2 = 4 * (1 - (1 - P_e(2, EPS0)) ** 2)
    v3 = 8 * P_e(3, EPS0)
    check("closed form: 4(1-(1-P_2)^2) >= 2", v2 >= 2, f"{v2} = {ffmt(v2)}")
    check("closed form: 8 P_3 >= 2", v3 >= 2, f"{v3} = {ffmt(v3)}")
    ratios_ok = all(2 * (1 - Fr(1, 2 ** (e + 1)) - EPS0) > 1 for e in range(3, 200))
    check("2^e P_e increasing for e>=3 (ratio 2(1-2^-(e+1)-eps) > 1)", ratios_ok)
    # informative: why t >= 4 is needed (one e=2 block only for t = 2, 3)
    for t in (2, 3):
        log(f"  info t={t}: B_1={ffmt(B_term(1, t, EPS0))}  B_2={ffmt(B_term(2, t, EPS0))}"
            f"  (B_2 < B_1: {B_term(2, t, EPS0) < B_term(1, t, EPS0)})")

    grid = set()
    for b in range(2, 13):
        for a in range(1, b):
            if 2 * a > b and Fr(a, b).denominator == b:
                grid.add(Fr(a, b))
    grid.update({Fr(51, 100), Fr(501, 1000)})
    allok = True
    for al in sorted(grid):
        a, b = al.numerator, al.denominator
        t, tmin = choose_t(a, b)
        B = B_term(1, t, EPS0)
        beta = 1 / B
        gamma = al * B - 1
        ok = beta < al and gamma > 0 and t >= 4
        # minimality of the unclamped t: t-1 fails the strict inequality
        theta = (1 + EPS0) / 2
        ok = ok and (tmin == 1 or not (theta ** (tmin - 1) < Fr(2 * a - b, 2 * a)))
        allok &= ok
        log(f"  alpha={a}/{b}: t={t} beta={ffmt(beta)} gamma={ffmt(gamma)} ok={ok}")
    check("every grid alpha: chosen t gives beta < alpha (gamma > 0)", allok, f"{len(grid)} alphas")


# ----------------------------------------------------------------------------------------
# Gadget
# ----------------------------------------------------------------------------------------
def build_gadget(rows, K, t):
    """v_x for all x in F_2^K as bit-packed ints.

    Coordinate of ((j_1,a_1),...,(j_t,a_t)) is sum_s (2 j_s + a_s) (2R)^(s-1); a block
    (position) is the set of 2^t coordinates with fixed (j_1..j_t)."""
    R = len(rows)
    base = 2 * R
    vs = []
    for x in range(2 ** K):
        u = 0
        for j, r in enumerate(rows):
            u |= 1 << (2 * j + parity(r & x))
        ubits = [p for p in range(base) if (u >> p) & 1]
        cur, cur_len = u, base
        for _ in range(t - 1):
            new = 0
            for p in ubits:
                new |= cur << (p * cur_len)
            cur, cur_len = new, cur_len * base
        vs.append(cur)
    return vs, base ** t


def readout_coords(rows, K, t):
    R = len(rows)
    base = 2 * R
    idx = []
    for k in range(K):
        j = rows.index(1 << k)
        idx.append(sum((2 * j + 1) * base ** s for s in range(t)))
    return idx


def T_L(vec, idx):
    out = 0
    for k, c in enumerate(idx):
        out |= ((vec >> c) & 1) << k
    return out


def order_e(f, K):
    """min |S| with <f, x^S> = 1; returns None if all moments vanish (f = 0)."""
    supp = [x for x in range(2 ** K) if (f >> x) & 1]
    best = None
    for S in range(2 ** K):
        if sum(1 for x in supp if x & S == S) & 1:
            w = popcount(S)
            best = w if best is None else min(best, w)
    return best


def all_M(vs, K):
    """Yield (f, M(f)) for every f : F_2^K -> F_2 (Gray-code order)."""
    nf = 2 ** K
    cur, f = 0, 0
    yield 0, 0
    for g in range(1, 2 ** nf):
        bit = (g & -g).bit_length() - 1
        f ^= 1 << bit
        cur ^= vs[bit]
        yield f, cur


def span(vecs):
    s = {0}
    for v in vecs:
        s |= {w ^ v for w in s}
    return s


def census(rows, K, t, eps, label, expect_exact=None, check_readout=True):
    vs, N = build_gadget(rows, K, t)
    R = len(rows)
    Rt = R ** t
    mind, cosetmin = None, None
    zero_ok, pere_ok = True, True
    even_set = set()
    for f, M in all_M(vs, K):
        w = popcount(M)
        e = order_e(f, K)
        if (M == 0) != (e is None or e > t):
            zero_ok = False
        if parity(f) == 0:
            even_set.add(M)
            if M != 0:
                mind = w if mind is None else min(mind, w)
                if eps is not None and not (w >= Rt * B_term(e, t, eps)):
                    pere_ok = False
        else:
            cosetmin = w if cosetmin is None else min(cosetmin, w)
    gens = [vs[x] ^ vs[0] for x in range(1, 2 ** K) if popcount(x) <= t]
    small_span = span(gens)
    log(f"  {label}: R={R} N={N} R^t={Rt} min_dist={mind} coset_min={cosetmin} "
        f"#C={len(even_set)} #gens={len(gens)}")
    check(f"{label}: coset minimum weight == R^t", cosetmin == Rt, f"{cosetmin} vs {Rt}")
    check(f"{label}: every v_x has weight R^t", all(popcount(v) == Rt for v in vs))
    check(f"{label}: M(f)=0 iff all moments of order <= t vanish", zero_ok)
    check(f"{label}: span{{v_x+v_0 : 1<=wt(x)<=t}} == C", small_span == even_set)
    if expect_exact is not None:
        check(f"{label}: min distance == {expect_exact} (= 2(1-2^-t)R^t)", mind == expect_exact,
              f"{mind}")
    if eps is not None:
        lb = Rt * lemmaB_bound(t, eps)
        check(f"{label}: min distance >= R^t*min_e B_e(eps={eps}) = {ffmt(lb)}",
              mind is not None and mind >= lb, f"{mind}")
        check(f"{label}: per-codeword bound wt(M(f)) >= R^t B_(e(f))", pere_ok)
    if check_readout:
        idx = readout_coords(rows, K, t)
        check(f"{label}: read-out T_L v_x == x for all x",
              all(T_L(vs[x], idx) == x for x in range(2 ** K)))


def section2():
    log("== (2) idealised gadget census (rows = all of F_2^K, eps = 0) ==")
    for (K, t) in [(2, 2), (3, 2), (3, 3), (2, 4), (3, 4)]:
        rows = list(range(2 ** K))
        exact = 2 * (1 - Fr(1, 2 ** t)) * len(rows) ** t
        assert exact.denominator == 1
        census(rows, K, t, Fr(0), f"ideal K={K} t={t}", expect_exact=int(exact))


# ----------------------------------------------------------------------------------------
# AGHP
# ----------------------------------------------------------------------------------------
def pmod(a, m):
    dm = m.bit_length() - 1
    while a and a.bit_length() - 1 >= dm:
        a ^= m << (a.bit_length() - 1 - dm)
    return a


def find_irreducible(mu):
    """Least degree-mu irreducible over F_2, by trial division (deterministic, poly(2^mu))."""
    for p in range(1 << mu, 1 << (mu + 1)):
        if all(pmod(p, d) != 0 for d in range(2, 1 << (mu // 2 + 1))):
            return p
    raise RuntimeError("no irreducible")


def gf_mul(a, b, mod):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
    return pmod(r, mod)


def aghp_rows(K, mu):
    mod = find_irreducible(mu)
    Q = 1 << mu
    rows = []
    for x in range(Q):
        pw, powers = 1, []
        for _ in range(K):
            pw = gf_mul(pw, x, mod)
            powers.append(pw)
        for y in range(Q):
            rows.append(sum(parity(powers[i] & y) << i for i in range(K)))
    return rows, mod


def bias(rows, K):
    R = len(rows)
    return max(Fr(abs(sum(1 - 2 * parity(w & r) for r in rows)), R) for w in range(1, 2 ** K))


def section3():
    log("== (3) AGHP instances ==")
    for (K, mu, t, units) in [(2, 3, 3, False), (3, 3, 2, False), (2, 4, 2, False),
                              (3, 3, 2, True)]:
        rows, mod = aghp_rows(K, mu)
        Q = 1 << mu
        b0 = bias(rows, K)
        check(f"AGHP K={K} Q={Q}: irreducible {bin(mod)} found; bias {b0} <= K/Q", b0 <= Fr(K, Q))
        if units:
            rows = rows + [1 << k for k in range(K)]
            b1 = bias(rows, K)
            check(f"AGHP+units K={K} Q={Q}: bias {b1} <= 2K/Q", b1 <= Fr(2 * K, Q))
            eps = b1
        else:
            eps = b0
        census(rows, K, t, eps, f"AGHP{'+units' if units else ''} K={K} Q={Q} t={t}",
               check_readout=units)


# ----------------------------------------------------------------------------------------
# End-to-end
# ----------------------------------------------------------------------------------------
def row_reduce(Hrows):
    basis = []
    for h in Hrows:
        for bv in basis:
            if h ^ bv < h:
                h ^= bv
        if h:
            basis.append(h)
            basis.sort(reverse=True)
    return basis


def crp_truth(Hrows, K, rho):
    ker = [c for c in range(2 ** K) if all(parity(h & c) == 0 for h in Hrows)]
    cr = max(min(popcount(y ^ c) for c in ker) for y in range(2 ** K))
    return cr <= rho


def crp_syndrome_truth(Hrows, K, rho):
    k = len(Hrows)
    best = {}
    for e in range(2 ** K):
        u = sum(parity(h & e) << r for r, h in enumerate(Hrows))
        best[u] = min(best.get(u, K + 1), popcount(e))
    return all(best.get(u, K + 1) <= rho for u in range(2 ** k))


GADGET_CACHE = {}


def reduce_instance(Hrows, K, rho, a, b, t):
    """CRP instance (H, rho) -> alpha-LDCP instance (gens, s, ell, Trows), idealised rows."""
    Hn = row_reduce(Hrows)
    if K == 0 or not Hn:
        Hn, K, rho = [1], 1, 1          # fixed YES instance of CRP*
    elif rho < 0:
        Hn, K, rho = [1], 1, 0          # fixed NO instance of CRP*
    rho = min(rho, K)
    alpha = Fr(a, b)
    B = lemmaB_bound(t, Fr(0))          # general Lemma B with eps = 0 (rows uniform on F_2^K)
    gamma = alpha * B - 1
    assert gamma > 0
    lam = 1
    while gamma * (lam * 2 ** K) ** t < rho + 1:
        lam += 1
    key = (K, lam, t)
    if key not in GADGET_CACHE:
        rows = list(range(2 ** K)) * lam
        vs, N = build_gadget(rows, K, t)
        idx = readout_coords(rows, K, t)
        gens = []
        for x in range(1, 2 ** K):
            if popcount(x) <= t:
                g = vs[x] ^ vs[0]
                gens.append(g | (T_L(g, idx) << N))
        assert T_L(vs[0], idx) == 0
        GADGET_CACHE[key] = (gens, vs[0], N, len(rows))
    gens, v0, N, R = GADGET_CACHE[key]
    W = R ** t + rho
    ell = -(-b * (W + 1) // a) - 1
    assert ell >= 1 and ell <= B * R ** t and a * ell < b * (W + 1) and b * W <= a * ell
    Trows = [h << N for h in Hn]
    return gens, v0, ell, Trows


def decide_ldcp(gens, s, ell, Trows, a, b):
    """Generic brute force on an alpha-LDCP instance (G given by its columns)."""
    k = len(Trows)
    cond1 = True
    best = {}
    c = 0
    for g in range(2 ** len(gens)):
        if g:
            c ^= gens[(g & -g).bit_length() - 1]
            if c != 0 and popcount(c) < ell:
                cond1 = False
        v = s ^ c
        u = sum(parity(T & v) << r for r, T in enumerate(Trows))
        w = popcount(v)
        if u not in best or w < best[u]:
            best[u] = w
    cond2 = all(u in best and b * best[u] <= a * ell for u in range(2 ** k))
    return cond1 and cond2, cond1


def section4():
    log("== (4) end-to-end CRP -> alpha-LDCP (idealised rows, replicated lambda times) ==")
    for (a, b, t) in [(3, 4, 2), (3, 5, 4)]:
        B = lemmaB_bound(t, Fr(0))
        log(f"  alpha={a}/{b}, t={t}, eps=0: Lemma B constant {B}, beta={1 / B}")
        total = agree = yes = c1 = fr_mismatch = 0
        for K in range(1, 4):
            for k in range(0, 3):
                for Hrows in _matrices(k, K):
                    for rho in range(0, K + 2):
                        truth = crp_truth(Hrows, K, rho)
                        if Hrows and len(row_reduce(Hrows)) == len(Hrows):
                            if crp_syndrome_truth(Hrows, K, rho) != truth:
                                fr_mismatch += 1
                        inst = reduce_instance(Hrows, K, rho, a, b, t)
                        ans, cond1 = decide_ldcp(*inst, a, b)
                        total += 1
                        agree += (ans == truth)
                        yes += truth
                        c1 += cond1
        log(f"  alpha={a}/{b}: instances={total} CRP-YES={yes} agree={agree} cond1_held={c1}")
        check(f"alpha={a}/{b}: alpha-LDCP answer == CRP answer on all instances",
              agree == total, f"{agree}/{total}")
        check(f"alpha={a}/{b}: condition (1) holds on every output", c1 == total)
        check(f"alpha={a}/{b}: full-rank H: syndrome form == covering radius form",
              fr_mismatch == 0)


def _matrices(k, K):
    rows_choices = range(2 ** K)
    out = [[]]
    for _ in range(k):
        out = [m + [r] for m in out for r in rows_choices]
    return out


def main():
    section1()
    section2()
    section3()
    section4()
    log(f"== SUMMARY: {'ALL PASS' if not FAILS else 'FAILURES: ' + '; '.join(FAILS)} ==")
    print("\n".join(OUT))
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
