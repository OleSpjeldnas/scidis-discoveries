#!/usr/bin/env python3
"""census.py -- deterministic, stdlib-only exact-integer checker for the finite and arithmetic lemmas in paper.md.

Checks every finite/arithmetic claim used by the proof over the stated finite domains:
  [GC]   Lemma 2 (3-round authenticated graded consensus): exhaustive adversary enumeration in an
         abstract message model, n in {3,4}, all f <= t, binary inputs.
  [GC3]  Lemma 3 (composition of two GCs into a 3-grade GC): exhaustive over all output profiles
         allowed by the GC interface, 3 honest processes, binary values.
  [WIN]  Lemma 6 (window counting): exhaustive over all labelings of Z_n into {A,Z,Q}, n <= 9, all m <= n.
  [ADM]  Lemma 7 (admissibility of every guess 1 <= k <= n/32 - 1): all n in [64, 5000].
  [FALL] Lemma 9 fallback inequality t+1 <= 32(k_max+1) and the block-sum bound: all n in [3, 5000].
  [END]  Round bound of Theorem 1  rounds <= C*(min(f, B/n)+1), C = 10752:
         all n in [3,80], all f <= t, all 0 <= B <= n^2 (exhaustive), and all n in [81, 3000],
         all f <= t at every breakpoint of the piecewise-constant bound (exhaustive over pieces).
  [SIM]  Sanity simulation of the king-selection layer (Lemmas 4-8) on structured f = t adversaries,
         including a two-camp / inverted-process stress test (n in {65, 129}).
Prints the SIM lines, one CHECKS line and one summary JSON line; exit 0 iff all checks hold.
"""
import itertools
import json
import sys

C_ROUNDS = 10752


def t_of(n):
    return (n - 1) // 2


# ----------------------------------------------------------------------------- [GC]
def gc_check(n, f):
    """Exhaustive check of Lemma 2 in the abstract message model described in paper.md, Section 4."""
    t = t_of(n)
    tau = n - t
    h = n - f
    vals = (0, 1)
    cases = 0
    b1opts = list(itertools.product(range(f + 1), repeat=2))
    for inputs in itertools.product(vals, repeat=h):
        cnt_in = [sum(1 for x in inputs if x == w) for w in vals]
        byz_valid = [w for w in vals if f + cnt_in[w] >= tau]
        b2opts = list(itertools.product(*[range(f + 1) if w in byz_valid else range(1) for w in vals]))
        for b1 in itertools.product(b1opts, repeat=h):
            sends = [frozenset(w for w in vals if cnt_in[w] + b1[p][w] >= tau) for p in range(h)]
            hon2 = [sum(1 for p in range(h) if w in sends[p]) for w in vals]
            known = sorted(set(byz_valid) | {w for w in vals if hon2[w] > 0})
            b3opts = [frozenset(s) for r in range(len(known) + 1) for s in itertools.combinations(known, r)]
            for b2 in itertools.product(b2opts, repeat=h):
                dcnt = [[hon2[w] + b2[p][w] for w in vals] for p in range(h)]
                WD = [frozenset(w for w in vals if dcnt[p][w] >= 1) for p in range(h)]
                unionWD = frozenset().union(*WD)
                outsets = []
                for p in range(h):
                    vp = next(iter(WD[p])) if len(WD[p]) == 1 else inputs[p]
                    outs = set()
                    for b3 in b3opts:
                        WE = unionWD | b3
                        g = 1 if any(dcnt[p][u] >= tau and WE == frozenset([u]) for u in vals) else 0
                        outs.add((vp, g))
                        cases += 1
                    outsets.append(outs)
                if len(set(inputs)) == 1:
                    v = inputs[0]
                    if any(outsets[p] != {(v, 1)} for p in range(h)):
                        return False, cases
                for p in range(h):
                    for (u, g) in outsets[p]:
                        if g == 1:
                            for q in range(h):
                                if any(val != u for (val, _) in outsets[q]):
                                    return False, cases
    return True, cases


# ----------------------------------------------------------------------------- [GC3]
def gc3_check(h=3):
    vals = (0, 1)
    cases = 0

    def profiles(inputs):
        out = []
        for prof in itertools.product(itertools.product(vals, (0, 1)), repeat=h):
            if len(set(inputs)) == 1 and any(o != (inputs[0], 1) for o in prof):
                continue
            ok = True
            for (u, g) in prof:
                if g == 1 and any(v != u for (v, _) in prof):
                    ok = False
            if ok:
                out.append(prof)
        return out

    for inputs in itertools.product(vals, repeat=h):
        for pa in profiles(inputs):
            va = tuple(v for (v, _) in pa)
            for pb in profiles(va):
                cases += 1
                comb = []
                for i in range(h):
                    ga, gb = pa[i][1], pb[i][1]
                    grade = 2 if (ga == 1 and gb == 1) else (1 if gb == 1 else 0)
                    comb.append((pb[i][0], grade))
                if len(set(inputs)) == 1 and any(c != (inputs[0], 2) for c in comb):
                    return False, cases
                for (u, g) in comb:
                    if g == 2 and any(v != u or gg < 1 for (v, gg) in comb):
                        return False, cases
                    if g >= 1 and any(v != u for (v, _) in comb):
                        return False, cases
    return True, cases


# ----------------------------------------------------------------------------- [WIN]
def window_check(nmax=9):
    cases = 0
    for n in range(1, nmax + 1):
        for lab in itertools.product((0, 1, 2), repeat=n):  # 0 = A, 1 = Z, 2 = Q
            nA = lab.count(0)
            if nA == 0:
                continue
            nQ = lab.count(2)
            for m in range(1, n + 1):
                g = n // m
                bad = 0
                for j in range(m):
                    s = (j * n) // m
                    x = s
                    isbad = False
                    while lab[x] != 0:
                        if lab[x] == 2:
                            isbad = True
                        x = (x + 1) % n
                    bad += isbad
                cases += 1
                if bad * g > (n - nA) + nQ * g:
                    return False, cases
    return True, cases


# ----------------------------------------------------------------------------- [ADM]
def admissible(n, k):
    t = t_of(n)
    m = 8 * (k + 1)
    if m > n:
        return False
    g = n // m
    if not (t + k < (m - k) * g):  # (t+k)/g + k < m
        return False
    if not (3 * (n - t - k) > n):  # sigma_k > n/3
        return False
    return True


def adm_check(nmax=5000):
    cases = 0
    for n in range(64, nmax + 1):
        for k in range(1, n // 32):  # 32(k+1) <= n  <=>  k <= n/32 - 1
            if 32 * (k + 1) > n:
                break
            cases += 1
            if not admissible(n, k):
                return False, cases
    return True, cases


def kmax_of(n):
    k = 0
    p = 1
    while 32 * (p + 1) <= n:
        k = p
        p *= 2
    return k  # 0 means no guess blocks


def block_end(K):
    """slot index (1-based) of the last slot of block K (K a power of two)."""
    s = 0
    k = 1
    while k <= K:
        s += 16 * (k + 1)
        k *= 2
    return s


def fall_check(nmax=5000):
    cases = 0
    for n in range(3, nmax + 1):
        t = t_of(n)
        km = kmax_of(n)
        cases += 1
        if n >= 64:
            if km < 1 or not (t + 1 <= 32 * (km + 1)):
                return False, cases
        else:
            if not (t + 1 <= 32):
                return False, cases
    K = 1
    while K <= 1 << 20:
        cases += 1
        if block_end(K) > 48 * K:
            return False, cases
        K *= 2
    return True, cases


# ----------------------------------------------------------------------------- [END]
def round_bound(n, f, B, km):
    """Upper bound on the decision round from Theorem 1's proof (exact schedule)."""
    H = n - f
    P = None
    if km >= 1 and 4 * B <= km * H:
        K = 1
        while 4 * B > K * H:
            K *= 2
        P = block_end(K)
    ell = 2 * (f + 1) if P is None else 2 * min(f + 1, P)
    return 3 + 7 * (ell + 1)


def end_ok(n, f, B, km):
    R = round_bound(n, f, B, km)
    # R <= C*(min(f, B/n) + 1)   <=>   R*n <= C*(min(f*n, B) + n)
    return R * n <= C_ROUNDS * (min(f * n, B) + n)


def end_check():
    cases = 0
    for n in range(3, 81):
        km = kmax_of(n)
        for f in range(0, t_of(n) + 1):
            for B in range(0, n * n + 1):
                cases += 1
                if not end_ok(n, f, B, km):
                    return False, cases
    for n in range(81, 3001):
        km = kmax_of(n)
        for f in range(0, t_of(n) + 1):
            H = n - f
            bps = {0, n * n}
            K = 1
            while K <= km:
                bps.add(min(n * n, (K * H) // 8 + 1))  # smallest B with beta > K/2
                K *= 2
            bps.add(min(n * n, (km * H) // 4 + 1))  # smallest B with beta > k_max
            for B in bps:
                cases += 1
                if not end_ok(n, f, B, km):
                    return False, cases
    return True, cases


# ----------------------------------------------------------------------------- [SIM]
def classify(n, Hset, a, rep):
    """c[p][x] for honest p: majority of reports from T_p (missing => 0)."""
    c = {}
    for p in Hset:
        Tp = [y for y in range(n) if a[p][y] == 1]
        cp = [0] * n
        for x in range(n):
            yes = 0
            for y in Tp:
                yes += rep(y, p)[x]
            no = len(Tp) - yes
            cp[x] = 1 if yes > no else 0
        c[p] = cp
    return c


def sim_scenario(n, F, a, rep, byz_prop):
    Hset = [p for p in range(n) if p not in F]
    Fset = set(F)
    t = t_of(n)
    H = len(Hset)
    B = sum(1 for p in Hset for x in range(n) if a[p][x] != (0 if x in Fset else 1))
    km = kmax_of(n)
    c = classify(n, Hset, a, rep)
    slot = 0
    first = None
    u_ok = True
    K = 1
    while K <= km:
        m = 8 * (K + 1)
        sigma = n - t - K
        for j in range(m):
            s = (j * n) // m
            prop = {}
            for p in Hset:
                x = None
                for d in range(n):
                    if c[p][(s + d) % n] == 1:
                        x = (s + d) % n
                        break
                prop[p] = x
            # Byzantine direct proposals: dict b -> dict honest p -> x
            bp = byz_prop(K, j, prop, Hset, F)
            S = {}
            union = set()
            for p in Hset:
                sup = {}
                for y in Hset:
                    if prop[y] is not None:
                        sup[prop[y]] = sup.get(prop[y], 0) + 1
                for b in F:
                    sent = bp.get(b, {})
                    if p in sent and len(set(sent.values())) == 1:  # equivocators exposed by relay
                        x = sent[p]
                        sup[x] = sup.get(x, 0) + 1
                S[p] = sorted(x for x, v in sup.items() if v >= sigma)
                union |= set(S[p])
            if len(union) > 2:
                u_ok = False
            for which in (0, 1):
                slot += 1
                kings = set()
                for p in Hset:
                    kings.add(None if not S[p] else (S[p][0] if which == 0 else S[p][-1]))
                if first is None and len(kings) == 1:
                    kk = next(iter(kings))
                    if kk is not None and kk not in Fset:
                        first = slot
        K *= 2
    beta_num, beta_den = 4 * B, H  # beta = 4B/|H|
    guaranteed = None
    if km >= 1 and beta_num <= km * beta_den:
        KK = 1
        while beta_num > KK * beta_den:
            KK *= 2
        guaranteed = block_end(KK)
    ok = u_ok and (guaranteed is None or (first is not None and first <= guaranteed))
    return ok, {"n": n, "f": len(F), "B": B, "first_common_honest_king_slot": first,
                "guaranteed_by_slot": guaranteed, "union_le_2": u_ok}


def sim_check():
    results = []
    allok = True
    cases = 0
    for n in (65, 129):
        t = t_of(n)
        F = list(range(t))  # Byzantine take the smallest ids (worst case for windows)
        Hs = [p for p in range(n) if p not in F]
        Fs = set(F)
        truth = [0 if x in Fs else 1 for x in range(n)]
        q0 = Hs[0]

        def strategies():
            def silent(K, j, prop, Hset, F):
                return {}

            def mimic_q0(K, j, prop, Hset, F):
                return {b: {p: prop[q0] for p in Hset} for b in F if prop[q0] is not None}

            def min_byz(K, j, prop, Hset, F):
                return {b: {p: F[0] for p in Hset} for b in F}

            def other_honest(K, j, prop, Hset, F):
                return {b: {p: Hset[-1] for p in Hset} for b in F}

            def split(K, j, prop, Hset, F):
                half = len(F) // 2
                d = {}
                for i, b in enumerate(F):
                    d[b] = {p: (F[0] if i < half else Hset[-1]) for p in Hset}
                return d

            def equivocate(K, j, prop, Hset, F):
                return {b: {p: (F[0] if p % 2 else Hset[-1]) for p in Hset} for b in F}
            return [silent, mimic_q0, min_byz, other_honest, split, equivocate]

        # S1: two symmetric camps, q0 fully inverted (B ~ n)
        a1 = {p: list(truth) for p in Hs}
        a1[q0] = [1 if (x in Fs or x == q0) else 0 for x in range(n)]
        camp = [1 if (x in Fs or x == q0) else 0 for x in range(n)]

        def rep1(y, p, a1=a1, camp=camp, Fs=Fs):
            return camp if y in Fs else a1[y]
        # S2: Q* in front: Byzantine F[-1] trusted by ceil(|H|/4) honest, honest Hs[1] distrusted by
        #     ceil(|H|/4) honest, q0 inverted.
        a2 = {p: list(truth) for p in Hs}
        qq = -(-len(Hs) // 4)
        for p in Hs[2:2 + qq]:
            a2[p][F[-1]] = 1
        for p in Hs[2 + qq:2 + 2 * qq]:
            a2[p][Hs[1]] = 0
        a2[q0] = [1 if (x in Fs or x == q0) else 0 for x in range(n)]

        def rep2(y, p, a2=a2, camp=camp, Fs=Fs):
            return camp if y in Fs else a2[y]
        # S3: spread small errors: honest i distrusts the next honest and trusts one Byzantine.
        a3 = {p: list(truth) for p in Hs}
        for i, p in enumerate(Hs):
            a3[p][Hs[(i + 1) % len(Hs)]] = 0
            a3[p][F[i % len(F)]] = 1

        def rep3(y, p, a3=a3, Fs=Fs, truth=truth):
            return [1 - v for v in truth] if y in Fs else a3[y]
        # S4 (guarantee regime, beta <= k_max): Byzantine F[-1], adjacent to the first honest id, is
        #     trusted by floor(|H|/2) honest processes, so it lies in Q*.
        a4 = {p: list(truth) for p in Hs}
        for p in Hs[:len(Hs) // 2]:
            a4[p][F[-1]] = 1

        def rep4(y, p, a4=a4, camp=camp, Fs=Fs):
            return camp if y in Fs else a4[y]
        # S5 (guarantee regime): q0 trusts floor(|H|/4) - 1 Byzantine processes (q0 stays in G).
        a5 = {p: list(truth) for p in Hs}
        for b in F[:len(Hs) // 4 - 1]:
            a5[q0][b] = 1

        def rep5(y, p, a5=a5, camp=camp, Fs=Fs):
            return camp if y in Fs else a5[y]
        profiles = [("two_camps_inverted_q0", a1, rep1), ("qstar_front_plus_inverted", a2, rep2),
                    ("spread_small_errors", a3, rep3)]
        if n >= 129:
            profiles += [("qstar_adjacent_guarantee_regime", a4, rep4), ("partial_q0_guarantee_regime", a5, rep5)]
        for name, a, rep in profiles:
            for strat in strategies():
                cases += 1
                ok, info = sim_scenario(n, F, a, rep, strat)
                info["scenario"] = name
                info["byz_strategy"] = strat.__name__
                results.append(info)
                allok = allok and ok
    return allok, cases, results


def main():
    checks = {}
    total = 0
    allok = True
    for (n, f) in ((3, 0), (3, 1), (4, 0), (4, 1)):
        ok, c = gc_check(n, f)
        checks["GC_n%d_f%d" % (n, f)] = ok
        total += c
        allok &= ok
    for name, fn in (("GC3", gc3_check), ("WIN", window_check), ("ADM", adm_check),
                     ("FALL", fall_check), ("END", end_check)):
        ok, c = fn()
        checks[name] = ok
        total += c
        allok &= ok
    ok, c, sims = sim_check()
    checks["SIM"] = ok
    total += c
    allok &= ok
    for s in sims:
        print("SIM", json.dumps(s, sort_keys=True))
    print("CHECKS", json.dumps(checks, sort_keys=True))
    res = {
        "claimed_endpoint": "Theorem 1: deterministic authenticated BA at t=floor((n-1)/2) deciding within "
                            "10752*(min(f,B/n)+1) rounds, poly(n,kappa) bits; finite/arithmetic lemmas 2,3,6,7,9 "
                            "and the explicit round bound",
        "domain": "GC: n in {3,4}, all f<=t, binary, abstract model; GC3: 3 honest, binary; WIN: all labelings, n<=9, m<=n; "
                  "ADM: n in [64,5000], 1<=k<=n/32-1; FALL: n in [3,5000]; END: n in [3,80] all f<=t, all B<=n^2, "
                  "and n in [81,3000] all f<=t at all breakpoints; SIM: n in {65,129}, f=t, 3 profiles x 6 strategies (n=65) and 5 profiles x 6 strategies (n=129; "
                  "two profiles in the guaranteed regime beta <= k_max)",
        "cases_checked": total,
        "endpoint_holds": bool(allok),
    }
    line = json.dumps(res, sort_keys=True)
    print(line)
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
