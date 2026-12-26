"""Sanity checks (not part of the proof): the exact leaf/source counts in regime_s.txt on random trees,
the constant inequalities, and Lemma 4's union bound on random tournaments. Python 3 stdlib."""
def require(ok, *msg):
    if not ok:
        raise SystemExit(f"check failed: {msg}")


import random
from fractions import Fraction as Fr

random.seed(1)

def rand_tree(n, mode):
    arcs = []
    for v in range(1, n):
        p = random.randrange(v) if mode else random.randrange(max(0, v - 3), v)
        arcs.append((p, v) if random.random() < .5 else (v, p))
    return arcs

def branch(adj, start, blocked):
    seen, st = {start}, [start]
    while st:
        q = st.pop()
        for w in adj[q]:
            if w not in seen and w not in blocked:
                seen.add(w); st.append(w)
    return seen

cnt = trap = 0
for it in range(20000):
    n = random.randrange(3, 16)
    arcs = rand_tree(n, it % 2)
    out = [set() for _ in range(n)]; inn = [set() for _ in range(n)]
    for u, v in arcs: out[u].add(v); inn[v].add(u)
    adj = [out[v] | inn[v] for v in range(n)]
    leaf = {v for v in range(n) if len(adj[v]) == 1}
    K = set(range(n)) - leaf
    k, m = len(leaf), len(K)
    if not K: continue
    for x in K:
        a = len(out[x] & leaf); l = k - a; c = len(out[x] & K)
        A = {x}; st = [x]
        while st:
            q = st.pop()
            for w in inn[q]:
                if w not in A: A.add(w); st.append(w)
        s = sum(1 for v in A if not inn[v]) if len(A) > 1 else 0
        require(l >= c)
        require(len(A) + s <= m + 2 * (l - c), (arcs, x))
        cnt += 1
        # directed ancestors y of x inside K: (5.1)
        for y in A & K:
            b = len(inn[y] & leaf)
            require(k - a - b >= c + len(inn[y] & K)); trap += 1
print("tree counts ok", cnt, trap)

for c0 in (Fr(1), Fr(1, 10), Fr(1, 10**6)):
    eta = Fr(1, 10**5); l1 = min(eta, c0) / 16; ze = l1 / 10; tau = ze / 1000
    vt = c0 * tau / 100; th = vt / 4; nu = th / 10; rho = (nu / 20) ** 2; lam = rho / 1200; be = lam / 100
    checks = {
        "S2 roots": (1-eta) - Fr(8,10) - Fr(1041)*eta > Fr(1,10),
        "S2 nbrs": Fr(95,100) - (1 + eta - Fr(1,5)) > Fr(13,100),
        "L6 single": 1 - eta + be < 1 - l1, "L6 nox1": 1 - c0/2 + be < 1 - l1,
        "L6 union": 1 - lam + 8*lam > 1 + be, "L6 |W|": 200*lam >= 200*be,
        "L' room": 200*lam > 3*be, "3.3": ze + 2*rho <= Fr(3,2)*ze and 2 - 2*ze - rho > Fr(10,7) and 200*l1 < 1,
        "i a": th > nu + be, "i b": ze/25 > nu + be, "i |X|": 2*ze - nu > 200*be, "iii": 2*th < c0/2,
        "iv deg": 3*th <= c0*ze, "iv ord": Fr(5,4)*(ze + 2*th) < 2*ze - nu, "iv y": ze > 2*nu,
        "vi1": ze - 3*nu > 3*th, "vi1 u": 1 - 4*nu > 3*th, "t": th + nu <= vt and 2*th + nu <= vt and 2*th + be <= vt,
        "8 1a": ze/2 - vt > vt and tau > vt and ze/2 - 3*vt > vt,
        "8 FX": tau/5 > be and Fr(2,10)*ze/2 - 2*vt > 2*tau,
        "8 FY": ze/2 - 2*tau > ze/4 and 5*tau - Fr(3,2)*vt > 4*tau and tau*ze/8 > be and ze - 2*vt - tau > 2*tau,
        "8 bad": 10*tau + 2*vt < 11*tau, "8 hang": 2*tau - 5*vt > 4*be and tau - 5*vt > 4*be,
        "8 y": ze/2 - 5*vt > vt, "middle": ze/2 - 2*tau > vt and 1 - ze/100 > 0 and ze - 2*tau > ze/4,
        "bads": 11*tau < ze/2, "count": (ze - vt)/2 > 2*tau and tau > vt,
    }
    bad = [q for q, v in checks.items() if not v]
    print("c0 =", c0, "failed:", bad)
    require(not bad)

for _ in range(300):
    N = random.randrange(20, 60); p = [random.random() for _ in range(N)]
    o = [set() for _ in range(N)]
    for i in range(N):
        for j in range(i):
            (o[i].add(j) if random.random() < (.5 + p[i] - p[j]) else o[j].add(i))
    V = set(range(N)); nb = {1: o, -1: [V - o[v] - {v} for v in V]}
    W = set(random.sample(range(N), N // 2)); v = random.choice(sorted(W))
    for e in (1, -1):
        F = nb[e][v] & W
        for z in F:
            t = min(len(o[z] & F), len(nb[-1][z] & F))
            for s1 in (1, -1):
                for s2 in (1, -1):
                    require(len(nb[s1][v] | nb[s2][z]) >= min(len(nb[s1][v]), len(nb[s2][z])) + t)
print("union bound ok")
