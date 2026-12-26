"""Exact-arithmetic sanity check of the window argument in dichotomy.txt, Prop. 7 (not part of the proof).
Blocks are given by sizes; each block C has a 'max useful' out-/in-degree t+ , t- (hypotheses (E1),(S1)) with t+, t- >= |C|/2 (worst case =).
Checks: whenever start and end are OK the capacity is >= m, Lemma 6 count is positive; otherwise structure with error 6 gamma."""
def require(ok, *msg):
    if not ok:
        raise SystemExit(f"check failed: {msg}")


import random
from fractions import Fraction as F
import sys
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
trials = int(sys.argv[2]) if len(sys.argv) > 2 else 60000
D = 10**6
stat = {}
def run(sizes, slackp, slackm, m, A, B, g):
    r = g / 8; xi = r * r / 10**5; N = m + 2 * A + 2 * B
    pos = [F(0)]
    for z in sizes: pos.append(pos[-1] + z)
    require(pos[-1] == N)
    q = len(sizes)
    def block(t):                      # block with f1 < t <= f2
        return next(i for i in range(q) if pos[i] < t <= pos[i + 1])
    def S1(i): return pos[i] < B + r and pos[i] + sizes[i] / 2 + slackm[i] >= B + r
    def E1(j): return pos[j + 1] > N - A - r and N - pos[j + 1] + sizes[j] / 2 + slackp[j] >= A + r
    def end(j):
        if pos[j + 1] <= N - A - r: return ("E0", pos[j + 1], F(0))
        if E1(j): return ("E1", pos[j], min(pos[j + 1], N - A) - pos[j] - xi)
    i = block(B + g)
    st = ("S0", pos[i], F(0)) if pos[i] >= B + r else ("S1", pos[i + 1], min(sizes[i], pos[i + 1] - B) - xi) if S1(i) else None
    if st:
        j = block(m + B + 2 * g); en = end(j)
        if en:
            if i == j and st[0] == "S1" and en[0] == "E1":
                L, R, C = pos[i], N - pos[i + 1], sizes[i]
                a2, b2 = max(F(0), A - R + xi), max(F(0), B - L + xi)
                require(C - a2 - b2 - 3 * xi >= m + (A + B) / 2 or C - a2 - b2 - 3 * xi >= m + F(1, 4))
                if a2 > 0 and b2 > 0: require(C / 2 - r - xi >= a2 + b2)
                return "lemma6"
            require(st[1] <= en[1], (st, en))
            require(max(st[2], 0) + max(en[1] - st[1] - xi, 0) + max(en[2], 0) >= m)
            return "lemma5a"
    else:
        require(B >= 100 * g)
    if B >= 100 * g:
        require(not st, "case (ii): start OK must imply end OK")
        f = pos[i + 1]; j = block(f + m + g); require(j > i)
        en = end(j)
        if en:
            require(max(en[1] - f - xi, 0) + max(en[2], 0) >= m)
            return "lemma5b"
        require(abs(sizes[i] - 2 * B) <= 6 * g and pos[i] <= 3 * g)
    require(abs(sizes[j] - 2 * A) <= 6 * g and N - pos[j + 1] <= 3 * g and abs(pos[j] - m - 2 * B) <= 6 * g)
    return "structure"
for _ in range(trials):
    g = F(1, random.choice((1000, 5000)));
    B = random.choice((F(0), g / 8, F(random.randint(1, 100), 100) * g / 8, 100 * g, 100 * g + F(random.randint(0, D), D) * (F(1, 2) - 100 * g)))
    A = 1 - B; m = 100 * g + F(random.randint(0, D), D) * random.choice((F(1, 10), F(1), F(5)))
    N = m + 2
    cuts = set()
    for c in (2 * B, 2 * B + m, B, B + m, N - A, N - 2 * A):
        if random.random() < .5: cuts.add(c + random.choice((0, 0, 1, -1, 2, -2, 3, 5)) * g * random.choice((F(1, 8), F(1), F(1, 2))))
    for _ in range(random.choice((0, 0, 1, 2, 5, 40))): cuts.add(F(random.randint(1, D - 1), D) * N)
    cs = [F(0)] + sorted(c for c in cuts if 0 < c < N) + [N]
    sz = [b - a for a, b in zip(cs, cs[1:])]
    sp = [random.choice((F(0), F(0), z * F(random.randint(0, 40), 100))) for z in sz]
    sm = [random.choice((F(0), F(0), z * F(random.randint(0, 40), 100))) for z in sz]
    x = run(sz, sp, sm, m, A, B, g); stat[x] = stat.get(x, 0) + 1
print("window argument ok", stat)
