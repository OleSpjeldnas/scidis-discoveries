"""Sanity checks for endgame.txt (not part of the proof). Python 3 stdlib.
1. T0 order + leaves - 2 against |Q| - g on random trees (2.1),(2.2), (1.1).  2. Lemma 2: node count and forward cuts."""
def require(ok, *msg):
    if not ok:
        raise SystemExit(f"check failed: {msg}")


import random, sys
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 2
trials = int(sys.argv[2]) if len(sys.argv) > 2 else 30000
random.seed(seed)

def comp(adj, s, blocked):
    seen, st = {s}, [s]
    while st:
        for w in adj[st.pop()]:
            if w not in seen and w not in blocked: seen.add(w); st.append(w)
    return seen

def reach(nb, s, ok):
    seen, st = {s}, [s]
    while st:
        for w in nb[st.pop()]:
            if w not in seen and w in ok: seen.add(w); st.append(w)
    return seen

two = one = cuts = 0
for it in range(trials):
    n = random.randrange(4, 24); out = [set() for _ in range(n)]; inn = [set() for _ in range(n)]
    q = random.choice((.5, .85))
    for v in range(1, n):
        w = random.randrange(max(0, v - random.choice((1, 2, 4, 30))), v)
        a, b = (v, w) if random.random() < q else (w, v)
        out[a].add(b); inn[b].add(a)
    adj = [out[v] | inn[v] for v in range(n)]; V = set(range(n))
    leaf = {v for v in V if len(adj[v]) == 1}; K = V - leaf; k, m = len(leaf), len(K)
    p = len({w for v in leaf for w in adj[v]})
    for x in K:
        a = len(out[x] & leaf); cp = len(out[x] & K)
        rem = set(out[x] & leaf)
        for w in out[x] & K: rem |= comp(adj, w, {x})
        def check(rem, ell, c, room):
            T0 = V - rem
            if len(T0) < 2: return False
            lv = sum(1 for v in T0 if len(adj[v] & T0) == 1)
            require(ell >= c and len(T0) + lv - 2 < room)
            return True
        one += check(rem, k - a, cp, m + 2 * (k - a - cp))
        anc = reach(inn, x, K) - {x}
        for y in anc:
            b = len(inn[y] & leaf); cm = len(inn[y] & K); r2 = rem | (inn[y] & leaf)
            for w in inn[y] & K: r2 |= comp(adj, w, {y})
            two += check(r2, k - a - b, cp + cm, m + 1 + 2 * (k - a - b - cp - cm))
        # Lemma 2 in T1 (one-sided version)
        T1 = V - rem
        Us = {x}
        for v in inn[x]: Us |= reach(out, v, T1)
        I = anc - inn[x]
        require(not (Us & I))
        src = [v for v in I if not (inn[v] & K)]
        require(len(src) <= p)
        nodes, cov = [], set()
        for s in src:
            P, v = [], s
            while v is not None and v not in cov:
                P.append(v); cov.add(v); nx = out[v] & I; require(len(nx) <= 1); v = next(iter(nx), None)
            nodes.append(P)
        require(cov == I)
        nodes += [[v] for v in T1 - I]
        idx = {v: j for j, P in enumerate(nodes) for v in P}
        indeg = [0] * len(nodes)
        for v in T1:
            for w in out[v] & T1:
                if idx[v] != idx[w]: indeg[idx[w]] += 1
        order, avail = [], {j for j, d in enumerate(indeg) if d == 0}
        while avail:
            j = min(avail, key=lambda j: (nodes[j][0] in Us, j)); avail.remove(j); order.append(j)
            for v in nodes[j]:
                for w in out[v] & T1:
                    if idx[w] != j:
                        indeg[idx[w]] -= 1
                        if indeg[idx[w]] == 0: avail.add(idx[w])
        L = [v for j in order for v in nodes[j]]; pos = {v: t for t, v in enumerate(L)}
        require(len(L) == len(T1) and set(L[len(L) - len(Us):]) == Us)
        require(all(pos[v] < pos[w] for v in T1 for w in out[v] & T1))
        cuts += 1
print("ok: one-sided", one, "two-sided", two, "cut orders", cuts)
