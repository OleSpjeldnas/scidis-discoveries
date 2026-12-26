import math
from collections import defaultdict
from fractions import Fraction
if not __debug__:
    raise RuntimeError("Enable assertions")
def verify_cubic_pencil_theorem():
    print("\n=== [3] Verifying Theorem 13 (Cubic pencil identities) ===")
    # 3a. Exact symbolic verification over Z[t1,t2,al,be,ga,d0,d1,d2,d3]<X,Y>
    def c_add(a, b, s=1):
        res = defaultdict(int, a)
        for m, v in b.items():
            res[m] += s * v
        return {m: v for m, v in res.items() if v != 0}

    def c_mul(a, b):
        res = defaultdict(int)
        for m1, v1 in a.items():
            for m2, v2 in b.items():
                m = tuple(m1[i] + m2[i] for i in range(9))
                res[m] += v1 * v2
        return {m: v for m, v in res.items() if v != 0}

    def var(idx):
        m = [0] * 9
        m[idx] = 1
        return {tuple(m): 1}

    ONE = {(0,) * 9: 1}
    t1, t2, al, be, ga, d0, d1, d2, d3 = [var(i) for i in range(9)]

    def nc_add(P, Q, s=1):
        res = defaultdict(dict)
        for w, c in P.items():
            res[w] = dict(c)
        for w, c in Q.items():
            res[w] = c_add(res.get(w, {}), c, s)
        return {w: c for w, c in res.items() if c}

    def nc_mul(P, Q):
        res = defaultdict(dict)
        for w1, c1 in P.items():
            for w2, c2 in Q.items():
                res[w1 + w2] = c_add(res.get(w1 + w2, {}), c_mul(c1, c2))
        return {w: c for w, c in res.items() if c}

    def nc_scale(c, P):
        return {w: c_mul(c, v) for w, v in P.items() if c_mul(c, v)}

    def comm(P, Q):
        return nc_add(nc_mul(P, Q), nc_mul(Q, P), -1)

    X, Y, I = {("X",): ONE}, {("Y",): ONE}, {(): ONE}
    XX, XY, YX, YY = nc_mul(X, X), nc_mul(X, Y), nc_mul(Y, X), nc_mul(Y, Y)
    R1 = nc_add(nc_add(nc_add(nc_mul(XX, X), nc_scale(t1, XX), -1), nc_scale(al, X)), nc_scale(d0, I), -1)
    R2 = nc_add(nc_add(nc_mul(XX, Y), nc_mul(XY, X)), nc_mul(YX, X))
    R2 = nc_add(nc_add(nc_add(nc_add(nc_add(R2, nc_scale(t1, nc_add(XY, YX)), -1),
                                     nc_scale(t2, XX), -1), nc_scale(al, Y)), nc_scale(be, X)), nc_scale(d1, I), -1)
    R3 = nc_add(nc_add(nc_mul(XY, Y), nc_mul(YX, Y)), nc_mul(YY, X))
    R3 = nc_add(nc_add(nc_add(nc_add(nc_add(R3, nc_scale(t2, nc_add(XY, YX)), -1),
                                     nc_scale(t1, YY), -1), nc_scale(be, Y)), nc_scale(ga, X)), nc_scale(d2, I), -1)

    Z = nc_add(nc_mul(YY, XX), nc_mul(XY, XY), -1)
    Z = nc_add(Z, nc_scale(t2, nc_add(nc_mul(XX, Y), nc_mul(XY, X))))
    Z = nc_add(Z, nc_scale(t1, nc_add(nc_mul(XY, Y), nc_mul(YX, Y))))
    Z = nc_add(Z, nc_scale(c_add(ga, c_mul(t2, t2), -1), XX))
    Z = nc_add(Z, nc_scale(c_add(be, c_mul(t1, t2)), XY), -1)
    Z = nc_add(Z, nc_scale(c_mul(t1, t2), YX), -1)
    Z = nc_add(Z, nc_scale(c_add(al, c_mul(t1, t1), -1), YY))
    Z = nc_add(Z, nc_scale(c_mul(t2, be), X))
    Z = nc_add(Z, nc_scale(c_mul(t1, be), Y))

    # Identity 1: [Z, X] = Y[Y, R1] + t1[Y, R2] + [R2, XY]
    id1 = nc_add(nc_add(nc_mul(Y, comm(Y, R1)), nc_scale(t1, comm(Y, R2))), comm(R2, XY))
    assert nc_add(comm(Z, X), id1, -1) == {}

    # Identity 2: [Z, Y] = t2[R2, Y] + [R3, XY] + [R3, Y]X
    id2 = nc_add(nc_add(nc_scale(t2, comm(R2, Y)), comm(R3, XY)), nc_mul(comm(R3, Y), X))
    assert nc_add(comm(Z, Y), id2, -1) == {}
    print("  [PASS] Exact Z[t1,t2,al,be,ga,d0,d1,d2,d3]<X,Y> identities verified:")
    print("         [Z, X] = Y[Y, R1] + t1[Y, R2] + [R2, XY]")
    print("         [Z, Y] = t2[R2, Y] + [R3, XY] + [R3, Y]X")

    # 3b. Verify the key deg-5 identity xyxxy - yxyxx in J over Z:
    def p_w(s):
        return {tuple(s): ONE}
    r1 = p_w("XXX")
    r2 = nc_add(nc_add(p_w("XXY"), p_w("XYX")), p_w("YXX"))
    r3 = nc_add(nc_add(p_w("XYY"), p_w("YXY")), p_w("YYX"))
    rz = nc_add(p_w("YYXX"), p_w("XYXY"), -1)
    lhs5 = nc_add(p_w("XYXXY"), p_w("YXYXX"), -1)
    rhs5 = nc_add(nc_add(nc_mul(p_w("XY"), r2), nc_mul(rz, X)), nc_mul(r3, XX), -1)
    assert nc_add(lhs5, rhs5, -1) == {}
    print("  [PASS] Exact deg-5 rewriting identity verified over Z: xyxxy - yxyxx = xy*r2 + rz*x - r3*x^2.")

    # 3c. Exact unimodular Z-HNF verification that A_2 / <y^2x^2 - xyxy> has Z-rank 18 and vanishes in deg 7 (ALL fields F!)
    rels3 = [
        [(0b000, 1)],
        [(0b111, 1)],
        [(0b001, 1), (0b010, 1), (0b100, 1)],
        [(0b011, 1), (0b101, 1), (0b110, 1)],
    ]
    rel_z = [(0b1100, 1), (0b0101, -1)]
    total_rank = 1 + 2 + 4
    expected_dims = {3: 4, 4: 4, 5: 2, 6: 1, 7: 0}
    for d in range(3, 8):
        ncols = 1 << d
        rows = []
        for a in range(d - 2):
            b = d - 3 - a
            for pref in range(1 << a):
                for suff in range(1 << b):
                    for rel in rels3:
                        row = [0] * ncols
                        for mid, coeff in rel:
                            idx = (pref << (3 + b)) | (mid << b) | suff
                            row[idx] += coeff
                        rows.append(row)
        if d >= 4:
            for a in range(d - 3):
                b = d - 4 - a
                for pref in range(1 << a):
                    for suff in range(1 << b):
                        row = [0] * ncols
                        for mid, coeff in rel_z:
                            idx = (pref << (4 + b)) | (mid << b) | suff
                            row[idx] += coeff
                        rows.append(row)
        pivs = {}
        for row in rows:
            r = row[:]
            for col in range(ncols):
                while r[col] != 0:
                    if col not in pivs:
                        if r[col] < 0:
                            r = [-v for v in r]
                        pivs[col] = r
                        r = [0] * ncols
                        break
                    pr = pivs[col]
                    if abs(r[col]) < pr[col]:
                        if r[col] < 0:
                            r = [-v for v in r]
                        pivs[col], r = r, pr
                        pr = pivs[col]
                    q = r[col] // pr[col]
                    r = [r[j] - q * pr[j] for j in range(ncols)]
        piv_vals = sorted(set(pivs[c][c] for c in pivs))
        qdim = ncols - len(pivs)
        assert piv_vals == [1], f"Non-unit Z-pivot {piv_vals} at deg {d}"
        assert qdim == expected_dims[d], f"Unexpected dim {qdim} at deg {d}"
        total_rank += qdim
    assert total_rank == 18
    print("  [PASS] Exact unimodular Z-HNF verification: A_2/<y^2x^2 - xyxy> has dims [1,2,4,4,4,2,1,0], all Z-pivots = 1, total rank = 18 over EVERY field F!")

def witness():
    identity = sum(1 << (8*i) for i in range(7))
    last = sum(1 << (7*i+6) for i in range(7))
    def products(m):
        yield (m & ~last) << 1
        yield (m & last) >> 6
    basis_piv = {}
    def insert_vec(b):
        for piv, vec in basis_piv.items():
            if (b >> piv) & 1:
                b ^= vec
        if b == 0:
            return False
        piv = b.bit_length() - 1
        for k in list(basis_piv.keys()):
            if (basis_piv[k] >> piv) & 1:
                basis_piv[k] ^= b
        basis_piv[piv] = b
        return True
    frontier = [identity]
    insert_vec(identity)
    dims_gf2 = [1]
    for step in range(1, 20):
        new_front = []
        for m in frontier:
            for nm in products(m):
                if insert_vec(nm):
                    new_front.append(nm)
        dims_gf2.append(len(basis_piv))
        frontier = new_front
        if len(basis_piv) == 49:
            break
    assert dims_gf2[-1] == 49 and len(dims_gf2) - 1 == 12, f"Unexpected GF(2) length: {dims_gf2}"
    print("Binary dimensions", dims_gf2)

def verify_theorem_6pp():
    print("\n=== [3] Verifying Theorem 6'': ell(Mat_n(F)) <= n log2 n - 2 n log2 log2 n + (41/8) n ===")
    C = 41.0 / 8.0      # 5.125
    TS = 25.0 / 8.0     # 3.125 = C - 2
    n0 = 10
    Lmin = math.log2(n0)

    def b_pap(n):
        return n * math.sqrt(2.0 * n * n / (n - 1) + 0.25) + 0.5 * n - 2.0
    def B3(x):
        return x * (math.log2(x) - 2.0 * math.log2(math.log2(x)) + C)
    def B3p(x):
        return math.log2(x) - 2.0 * math.log2(math.log2(x)) + C + (1.0 - 2.0 / math.log(x)) / math.log(2)
    def B2(x):
        return x * (math.log2(x) - 2.0 * math.log2(math.log2(x)) + 5.5)
    def T(L):
        return L - 2.0 * math.log2(L) + TS
    def h1(L):
        return (2.0 * math.log2(L) - TS) / L

    # 1. Base cases n = 2..9 & crossover at n = 10
    for n in range(2, n0):
        assert math.floor(b_pap(n)) <= B3(n), f"Base case failed at n={n}"
    assert math.floor(B3(10)) == 49 < 50 == math.floor(b_pap(10))
    for n in range(2, 1000):
        assert B3(n) < B2(n)
    print("  [PASS] Base cases n=2..9 (Pappacena <= B3); crossover beats Pappacena at n=10 (49 < 50) & beats T2 at ALL n >= 2!")

    # 2. Lemma 6''.1 (Block Reduction Superadditivity for all n >= 10)
    B_eff = lambda n: 0 if n == 1 else min(math.floor(b_pap(n)), B3(n))
    for p in range(1, n0):
        for q in range(p, n0):
            if p + q >= n0:
                assert B_eff(p) + B_eff(q) + 1 <= B3(p + q)
    max_pap_ratio = max((math.floor(b_pap(p)) + 1) / p for p in range(2, n0))
    b3_10_ratio = (B3(10) + 1) / 10.0
    b3p_10 = B3p(10)
    assert b3p_10 > b3_10_ratio > max_pap_ratio
    for n in range(n0, 501):
        for p in range(1, n // 2 + 1):
            assert B_eff(p) + B_eff(n - p) + 1 <= B3(n)
    print(f"  [PASS] Lemma 6''.1 (Block Reduction): B3'(10)={b3p_10:.5f} > (B3(10)+1)/10={b3_10_ratio:.5f} "
          f"> max_pap_ratio={max_pap_ratio:.5f}; verified for all n=10..500.")

    # 3. Numerical check of Case 2 (Key Inequality (dagger'')):
    #    E(L, m) <= 41/8 for all L >= log2(10), m >= 3.
    peak = (2.0 ** (TS / 2.0)) * math.e  # unique maximizer of h1(L)
    t_min = 1.0 - h1(peak)
    assert T(Lmin) > 2.98 and 1.0 - 2.0 / (Lmin * math.log(2)) > 0.13
    assert 2.0 ** (TS / 2.0) < Lmin  # T(L) < L for all L >= log2(10)

    # (3a) Closed-form concave bound for m = 3, 4, 5:
    for m in [3, 4, 5]:
        Lstar = (m + 1.0) / math.log(2)
        fm_max = -Lstar / m + (1.0 + 1.0 / m) * math.log2(Lstar)
        ub = fm_max + (1.0 - 1.0 / m) * math.log2(1.0 / t_min) - (1.0 - 1.0 / m) * math.log2(m) + 5.0 - 3.0 / m
        assert ub < C, f"m={m} closed-form bound {ub} >= {C}"
        print(f"    m = {m}: closed-form universal bound = {ub:.6f} < {C}")

    # (3b) Numerical monotonicity check for m >= 6:
    #      E(L, m) <= 5 - c6 - log2(P3(L)), where P3(L) = (T(L)/L) * (1 + (3 - log2 T(L))/L).
    #      Key monotonicity: on [a, b]:
    #        - If T(b) <= 8: 3 - log2 T(L) >= 3 - log2 T(b) >= 0, so (3 - log2 T(L))/L >= (3 - log2 T(b))/b!
    #        - If T(a) >= 8: log2 T(L) - 3 >= 0 is increasing, so (log2 T(L) - 3)/L <= (log2 T(b) - 3)/a!
    #        - If T(a) < 8 < T(b): (3 - log2 T(L))/L >= -(log2 T(b) - 3)/a!
    knots = [Lmin, 4.5, 5.8, 7.0, 8.0, 9.0, 9.8, 10.6, 11.3, 12.05, 12.8, 13.6, 14.5, 15.5, 16.7, 18.2, 22.0]
    assert T(12.05) < 8.0 < T(12.8)
    min_P3 = 1e9
    for i in range(len(knots) - 1):
        a, b = knots[i], knots[i + 1]
        if b <= peak:
            t_lb = 1.0 - h1(b)
        elif a >= peak:
            t_lb = 1.0 - h1(a)
        else:
            t_lb = 1.0 - h1(peak)
        if T(b) <= 8.0:
            u_lb = 1.0 + (3.0 - math.log2(T(b))) / b
        else:
            u_lb = 1.0 - (math.log2(T(b)) - 3.0) / a
        p_lb = t_lb * u_lb
        min_P3 = min(min_P3, p_lb)
        print(f"    Region [{a:6.3f}, {b:6.3f}]: T/L >= {t_lb:.5f}, U3/L >= {u_lb:.5f}, P3 >= {p_lb:.5f}")
    # Tail [22.0, inf): 22 > 8*e = 21.746 => both h1(L) and (log2 L - 3)/L are strictly decreasing!
    assert 22.0 > 8.0 * math.e
    t_tail = 1.0 - h1(22.0)
    u_tail = 1.0 - (math.log2(22.0) - 3.0) / 22.0
    p_tail = t_tail * u_tail
    min_P3 = min(min_P3, p_tail)
    print(f"    Tail   [22.000,   inf ): T/L >= {t_tail:.5f}, U3/L >= {u_tail:.5f}, P3 >= {p_tail:.5f}")

    c6 = 1.0 / math.log(2) + math.log2(math.log(2)) - math.log2(6.0) / 6.0
    bound_m6 = 5.0 - c6 - math.log2(min_P3)
    assert min_P3 > 0.65745 and bound_m6 < C, f"m>=6 bound {bound_m6} >= {C}"
    print(f"  [PASS] Numerical 17-region check for m >= 6: min P3_lb = {min_P3:.9f} > 0.657 => bound = {bound_m6:.5f} < 5.125 = 41/8!")

    # 4. Case 0 & Case 1 checks
    d3_min = 2.0 / math.log(2) - 2.0 * math.log2(2.0 / math.log(2)) + C
    assert d3_min > 4.95 > 3.0 + 2.0 / 3.0
    assert T(Lmin) > 4.0 / 3.0
    L_c1 = 4.0 / math.log(2)
    c1_x2 = 2.0 * math.log2(L_c1) - L_c1 / 2.0 - ((2.0 / 3.0) * math.log2(3.0) - 2.0 / 3.0) / 2.0
    assert c1_x2 < C - 3.0
    print(f"  [PASS] Case 0 & Case 1 analytic checks: min d3(L)={d3_min:.4f} > 3.6667; x=2 val={c1_x2:.4f} < {C-3:.4f}; T(log2 10)={T(Lmin):.4f} > 4/3.")
    print("Numerical checks complete")
if __name__ == "__main__":
    verify_cubic_pencil_theorem()
    witness()
    verify_theorem_6pp()
