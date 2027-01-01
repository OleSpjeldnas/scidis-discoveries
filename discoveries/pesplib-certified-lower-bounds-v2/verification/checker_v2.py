#!/usr/bin/env python3
"""Standalone exact integer checker for PESPlib v2 certificates and timetables.

Usage:
  checker_v2.py lb INSTANCE.txt CERT.json CERT.bin [sha256]
  checker_v2.py ub INSTANCE.txt SOLUTION.txt [sha256]

Exact integer arithmetic only (Python int / range-guarded numpy int64).
No solver code shared. Fails closed on any malformed, out-of-range, or tampered input.

Certificate soundness (for every integer timetable pi):
  x_uv = (pi_v - pi_u) mod 60.
  1. Before reduction, verify D * sum(W * min(59, U - L)) < 2^48 in exact Python int.
     This guarantees no finite cost ever saturates INF (2^50) before or after scaling by D.
  2. Exact reduction (ops: 'E' degree <= 2 elimination, 'C' single-residue contraction)
     reduces raw arcs to core edges with exact costs c_e: Z_60 -> Z u {inf} and constant `const`.
     Finite support fin[e] is derived BEFORE multiplying finite costs by D.
  3. Virtual fill chord edges (u, v) with u < v and u, v in reduced core carry
     identically zero base cost c_e(r) = 0 for all r in Z_60 (never overwriting physical edges).
  4. Each non-empty width <= 3 cluster C with integer tables theta_{C,e}(r) (scaled by D) satisfies
     sum_{e in C} theta_{C,e}(x_e) >= min_{pi on C, finite support} sum_{e in C} theta_{C,e}(x_e).
  5. Combining (1)-(4), with res_e = D*c_e - sum_C theta_{C,e}:
       D * obj(pi) >= D * const + sum_e min_{r: fin_e(r)} res_e(r) + sum_C cluster_min(C).
     Since obj(pi) is an integer, LB = const + ceil(rhs_remainder / D).
"""
import sys, json, hashlib, os
import numpy as np

T = 60
INF = 1 << 50
INF_GUARD = 1 << 49
RES_LIMIT = 1 << 48
MAX_DEN = 1024
MAX_CLUSTER_EDGES = 1 << 12
R = np.arange(T, dtype=np.int64)
CONV = (R[:, None] - R[None, :]) % T


def is_strict_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def fail(msg):
    raise SystemExit(f'REJECT {msg}')


def no_dup_pairs(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            fail(f'duplicate json key: {k}')
        d[k] = v
    return d


def load_instance(path, sha=None):
    raw = open(path, 'rb').read()
    h = hashlib.sha256(raw).hexdigest()
    if sha and h != sha:
        fail('sha256 mismatch')
    try:
        text = raw.decode('ascii')
    except UnicodeDecodeError:
        fail('non-ascii instance')
    arcs, ids = [], set()
    for ln in text.splitlines():
        ln = ln.strip()
        if not ln or ln.startswith('#'):
            continue
        parts = ln.split(';')
        if len(parts) != 6:
            fail('bad line')
        try:
            f = [int(x) for x in parts]
        except ValueError:
            fail('non-integer arc field')
        i, u, v, L, U, W = f
        if i in ids or L > U or W < 0 or u == v:
            fail('bad arc')
        if W * (T - 1) >= (1 << 40):
            fail('weight range')
        ids.add(i)
        arcs.append((i, u, v, L, U, W))
    if not arcs:
        fail('empty instance')
    return arcs, h


def arc_cost(L, U, W):
    c = [INF] * T
    for D in range(L, min(U, L + T - 1) + 1):
        c[D % T] = W * (D - L)
    return np.array(c, dtype=np.int64)


def flip(f):
    return f[(-R) % T]


def plus(f, g):
    if np.any((f < INF) & (g < INF) & (f + g >= RES_LIMIT)):
        fail('finite cost saturation in plus')
    return np.where((f >= INF) | (g >= INF), INF, f + g)


def minplus(f, g):
    s = f[None, :] + g[CONV]
    fin_both = (f[None, :] < INF) & (g[CONV] < INF)
    if np.any(fin_both & (s >= RES_LIMIT)):
        fail('finite cost saturation in minplus')
    return np.where(fin_both, s, INF).min(axis=1)


class Core:
    def __init__(self):
        self.a = {}

    def add(self, u, v, f):
        if u == v:
            return
        if v in self.a.setdefault(u, {}):
            f = plus(self.a[u][v], f)
        self.a[u][v] = f
        self.a.setdefault(v, {})[u] = flip(f)

    def drop(self, n):
        nb = self.a.pop(n)
        for m in nb:
            del self.a[m][n]
        return nb


def reduce_core(arcs, ops):
    if not isinstance(ops, list):
        fail('ops not list')
    g = Core()
    for _, u, v, L, U, W in arcs:
        g.add(u, v, arc_cost(L, U, W))
    const = 0
    for op in ops:
        if not isinstance(op, list) or len(op) < 2:
            fail('bad op')
        kind = op[0]
        n = op[1]
        if not is_strict_int(n) or n not in g.a:
            fail('op on missing event')
        if kind == 'E':
            if len(op) != 2:
                fail('bad E op')
            if len(g.a[n]) > 2:
                fail('elimination of degree>2')
            nb = list(g.drop(n).items())
            if len(nb) == 1:
                mv = int(nb[0][1].min())
                if mv >= INF_GUARD:
                    fail('instance infeasible')
                const += mv
            elif len(nb) == 2:
                (a, fa), (b, fb) = nb
                g.add(a, b, minplus(flip(fa), fb))
        elif kind == 'C':
            if len(op) != 3 or not is_strict_int(op[2]):
                fail('bad C op')
            a = op[2]
            if a == n:
                fail('self contraction')
            f = g.a[n].get(a)
            if f is None:
                fail('contraction of non-edge')
            fin = np.nonzero(f < INF)[0]
            if len(fin) != 1:
                fail('contraction of non-fixed edge')
            s = int(fin[0])
            const += int(f[s])
            nb = g.drop(n)
            for b, h in nb.items():
                if b != a:
                    g.add(a, b, h[(R + s) % T])
        else:
            fail('unknown op')
    if const >= INF_GUARD:
        fail('instance infeasible')
    return g, const


def cluster_min(pairs, tabs, order):
    """Exact min over pi of sum tabs[k](pi_v - pi_u), width <= 3."""
    if not isinstance(order, list):
        fail('order not list')
    seen_ord = set()
    for x in order:
        if not is_strict_int(x) or x in seen_ord:
            fail('order')
        seen_ord.add(x)
    cluster_nodes = {u for u, _ in pairs} | {v for _, v in pairs}
    if seen_ord != cluster_nodes:
        fail('order vertex mismatch')
    fac = [((u, v), t) for (u, v), t in zip(pairs, tabs)]
    total = 0
    for n in order:
        mine = [f for f in fac if n in f[0]]
        fac = [f for f in fac if n not in f[0]]
        S = sorted({m for f in mine for m in f[0]} - {n})
        if len(S) > 3:
            fail('width>3')
        if not S:
            for _, t in mine:
                total += int(t)
            continue
        k = len(S)
        y = {n: 0}
        for i, m in enumerate(S):
            y[m] = R.reshape([T if j == i else 1 for j in range(k)])
        A = np.zeros((T,) * k, dtype=np.int64)
        for sc, t in mine:
            A = A + t[tuple((y[m] - y[sc[0]]) % T for m in sc[1:])]
        A = np.where(A >= INF_GUARD, INF, A)
        if k == 1:
            mv = int(A.min())
            if mv >= INF_GUARD:
                fail('infinite cluster')
            total += mv
            continue
        d = [R.reshape([T if j == i else 1 for j in range(k)]) for i in range(1, k)]
        r0 = R.reshape([T] + [1] * (k - 1))
        idx = (r0,) + tuple((r0 + x) % T for x in d)
        mn = A[idx].min(axis=0)
        M = np.where(mn >= INF_GUARD, INF, mn)
        fac.append((tuple(S), M))
    if fac:
        fail('incomplete order')
    return total


def ensure_edge(res, fin, core_nodes, u, v):
    if not (is_strict_int(u) and is_strict_int(v)):
        fail('non-integer chord endpoint')
    if u not in core_nodes or v not in core_nodes or u >= v:
        fail('chord endpoints')
    e = (u, v)
    if e not in res:
        res[e] = np.zeros(T, dtype=np.int64)
        fin[e] = np.ones(T, dtype=bool)
    return e


def check_lb(inst, js, bn, sha=None, quiet=False):
    arcs, h = load_instance(inst, sha)
    try:
        with open(js, 'r', encoding='ascii') as f:
            J = json.load(f, object_pairs_hook=no_dup_pairs)
    except (UnicodeDecodeError, json.JSONDecodeError) as e:
        fail(f'bad json: {e}')
    if not isinstance(J, dict):
        fail('cert root not dict')
    allowed_top = {'den', 'ops', 'clusters'}
    if set(J.keys()) != allowed_top:
        fail('unexpected or missing cert key')
    D = J['den']
    if not is_strict_int(D) or not (1 <= D <= MAX_DEN):
        fail('den')
    if not isinstance(J['clusters'], list):
        fail('clusters not list')

    # Exact Python-int range guard BEFORE reduction so no finite cost can ever saturate INF
    # before or after scaling by D.
    total_max_cost = sum(W * min(T - 1, U - L) for _, _, _, L, U, W in arcs)
    if D * total_max_cost >= RES_LIMIT:
        fail('scaled total cost range')

    g, const = reduce_core(arcs, J['ops'])
    core_nodes = set(g.a.keys())
    # Derive finite support BEFORE denominator scaling.
    raw_edges = {(u, v): f for u in g.a for v, f in g.a[u].items() if u < v}
    fin = {e: f < INF for e, f in raw_edges.items()}
    res = {}
    for e, f in raw_edges.items():
        if not fin[e].any():
            fail('empty edge support')
        scaled = np.where(fin[e], f * D, INF)
        if int(np.abs(scaled[fin[e]]).max()) >= RES_LIMIT:
            fail('range')
        res[e] = scaled

    # Validate clusters structure and binary table size strictly.
    total_copies = 0
    for c in J['clusters']:
        if not isinstance(c, dict) or set(c.keys()) != {'edges', 'order'}:
            fail('bad cluster object')
        if not isinstance(c['edges'], list) or len(c['edges']) == 0:
            fail('empty cluster')
        if len(c['edges']) > MAX_CLUSTER_EDGES:
            fail('cluster too large')
        ps = []
        for ep in c['edges']:
            if not isinstance(ep, list) or len(ep) != 2:
                fail('bad cluster edge')
            ps.append(ensure_edge(res, fin, core_nodes, ep[0], ep[1]))
        if len(set(ps)) != len(ps):
            fail('duplicate edge in cluster')
        total_copies += len(ps)

    expected_bytes = 4 * T * total_copies
    actual_bytes = os.path.getsize(bn)
    if actual_bytes != expected_bytes:
        fail('bin size')
    th = np.fromfile(bn, dtype='<i4').astype(np.int64)
    if th.size != T * total_copies:
        fail('bin size')
    th = th.reshape(-1, T)

    k = 0
    tot = 0
    for c in J['clusters']:
        ps = [(ep[0], ep[1]) for ep in c['edges']]
        tb = []
        for e in ps:
            t = th[k]
            k += 1
            res[e] = np.where(fin[e], res[e] - t, INF)
            if fin[e].any() and int(np.abs(res[e][fin[e]]).max()) >= RES_LIMIT:
                fail('range after cluster')
            tb.append(np.where(fin[e], t, INF))
        tot += cluster_min(ps, tb, c['order'])

    for e, f in res.items():
        if not fin[e].any():
            fail('empty edge support')
        tot += int(f[fin[e]].min())

    # Exact integer ceiling: lb = const + ceil(tot / D) = const - ((-tot) // D)
    lb = const - ((-tot) // D)
    n_phys = len(raw_edges)
    n_virt = len(res) - n_phys
    if not quiet:
        print(f'LB_CERTIFIED {lb} sha256 {h} clusters {len(J["clusters"])} copies {k} virt_pairs {n_virt}')
    return lb


def check_ub(inst, sol, sha=None, quiet=False):
    arcs, h = load_instance(inst, sha)
    d = {}
    for ln in open(sol, 'r', encoding='ascii'):
        ln = ln.strip()
        if not ln or ln.startswith('#'):
            continue
        parts = ln.split(';')
        if len(parts) != 2:
            fail('bad solution line')
        try:
            i, x = int(parts[0]), int(parts[1])
        except ValueError:
            fail('non-integer solution field')
        if i in d:
            fail('duplicate activity')
        d[i] = x
    if set(d) != {a[0] for a in arcs}:
        fail('activity set')
    nb = {}
    ub = 0
    for i, u, v, L, U, W in arcs:
        if not (L <= d[i] <= U):
            fail(f'bounds at {i}')
        ub += W * (d[i] - L)
        nb.setdefault(u, []).append((v, d[i]))
        nb.setdefault(v, []).append((u, -d[i]))
    pi = {}
    for s in nb:
        if s in pi:
            continue
        pi[s] = 0
        st = [s]
        while st:
            u = st.pop()
            for v, x in nb[u]:
                if v not in pi:
                    pi[v] = (pi[u] + x) % T
                    st.append(v)
    for i, u, v, *_ in arcs:
        if (pi[v] - pi[u] - d[i]) % T:
            fail(f'periodicity at {i}')
    if not quiet:
        print(f'UB_VERIFIED {ub} sha256 {h}')
    return ub


if __name__ == '__main__':
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    if sys.argv[1] == 'lb' and len(sys.argv) in (5, 6):
        check_lb(*sys.argv[2:])
    elif sys.argv[1] == 'ub' and len(sys.argv) in (4, 5):
        check_ub(*sys.argv[2:])
    else:
        raise SystemExit(__doc__)
