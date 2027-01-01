#!/usr/bin/env python3
"""Exact stdlib verifier for T4 (LP D-relative 58/21 and 1821/575 bounds):
Composing T1(a) with Cherniavskii et al. (arXiv:2610.16068v1) to establish
constructive LP D-relative bounds 58/21 (no release dates) and 1821/575
(nonnegative integer release dates).

Python 3.8+, stdlib only, exact rational arithmetic throughout.
Pass `--json` for structured machine-readable verification output.
Note: `iterated_rounding` uses exact RREF kernel sliding for small-instance
verification; the polynomial-time proof maintains a basic feasible solution
(BFS) of the residual 0-1 system so bit-length stays polynomially bounded.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
import json
import random

F = Fraction


# ---------------------------------------------------------------------------
# 1. Exact analytical checks of arXiv:2610.16068v1 Claims 4.1 and 5.3
# ---------------------------------------------------------------------------

def ceil_frac(x: F) -> int:
    return -((-x.numerator) // x.denominator)


def floor_frac(x: F) -> int:
    return x.numerator // x.denominator


def P_func(lam: int, tau: int, x: F) -> int:
    val = ceil_frac((x - lam) / tau)
    return lam + (tau + 1) * max(0, val)


def ira_bound(lam: int, tau: int, C: F) -> int:
    return P_func(lam, tau, C)


def kira_bound(lam: int, tau: int, C: F) -> int:
    if C < 2:
        return 1
    return 1 + P_func(lam, tau, C)


def check_claim_4_1() -> dict:
    """Verify 21 * D_j <= 29 * (C_j + 1) for all C_j >= 1."""
    weights = [3, 2, 5, 5, 1, 5]
    assert sum(weights) == 21
    assert F(2 * 29, 21) == F(58, 21)
    assert F(58, 21) < F(277, 100)

    for t in (2, 3):
        for num in range(-30, 121):
            z = F(num, 6)
            assert sum(ceil_frac((z - h) / t) for h in range(t)) == ceil_frac(z)

    test_cs = sorted(
        set(
            [F(1), F(199, 100), F(2), F(201, 100), F(5, 2), F(3)]
            + [F(num, 12) for num in range(12, 601)]
        )
    )
    tight_hits = []
    for C in test_cs:
        vals = [
            ira_bound(3, 2, C),
            ira_bound(4, 2, C),
            ira_bound(4, 3, C),
            ira_bound(3, 3, C),
            kira_bound(4, 2, C),
            kira_bound(5, 3, C),
        ]
        lhs = sum(w * v for w, v in zip(weights, vals))
        rhs = 29 * (C + 1)
        assert lhs <= rhs, f"Claim 4.1 failed at C={C}: {lhs} > {rhs}"
        if lhs == rhs:
            tight_hits.append(C)
        if 1 <= C < 2:
            assert vals == [3, 4, 4, 3, 1, 1] and lhs == 58
        elif C == 2:
            assert vals == [3, 4, 4, 3, 5, 6] and lhs == 87
        else:
            m = ceil_frac(C)
            assert P_func(3, 2, C) + P_func(4, 2, C) == 3 * m - 2
            assert P_func(3, 3, C) + P_func(4, 3, C) + P_func(5, 3, C) == 4 * m
            assert lhs == 29 * m
            for lam, tau in [(3, 2), (4, 2), (3, 3), (4, 3), (5, 3)]:
                assert ceil_frac((C - lam) / tau) >= 0

    assert F(2) in tight_hits
    assert F(58, 21) < F(140, 41) < F(109, 28) < F(4)
    return {
        "claim_4_1_verified": True,
        "claim_4_1_count": len(test_cs),
        "claim_4_1_tight_at": [str(c) for c in tight_hits],
        "no_release_ratio": "58/21",
        "no_release_coeff_lt_2_77": F(58, 21) < F(277, 100),
    }


def simulate_block_params(seq, p: int, q: int, max_b: int):
    T = [0]
    d = [0]
    S = [q]
    for b in range(1, max_b + 1):
        lb = seq[min(b - 1, len(seq) - 1)]
        Tb = T[-1] + lb
        db = lb + 1 - (1 if b == p else 0)
        Sb = max(S[-1], Tb - 1) + db
        T.append(Tb)
        d.append(db)
        S.append(Sb)
    return T, d, S


def check_claim_5_3() -> dict:
    """Verify Claim 5.3: 575 * D_j <= 900*(C_j + 1) + 21*(r_j + 1) and Appendix B tables."""
    weights = [16, 2, 3, 258, 74, 42, 180]
    assert sum(weights) == 575
    assert sum(weights[:3]) == 21
    assert sum(weights[3:]) == 554
    assert F(2 * 900 + 21, 575) == F(1821, 575)
    assert F(1821, 575) < F(317, 100)

    max_m = 500
    max_b = max_m + 5
    specs = {
        4: ((1, 2), 2, 0),
        5: ((1, 3, 2), 2, 0),
        6: ((1, 2, 2, 1), 2, 0),
        7: ((2,), 1, 1),
    }
    params = {i: simulate_block_params(*specs[i], max_b) for i in (4, 5, 6, 7)}

    T4, d4, S4 = params[4]
    T5, d5, S5 = params[5]
    T6, d6, S6 = params[6]
    T7, d7, S7 = params[7]
    for b in range(1, max_b + 1):
        assert S4[b] == (2 if b == 1 else 3 * b - 2)
        assert S5[b] == (2 if b == 1 else 3 * b)
        assert S6[b] == (2 if b == 1 else 4 if b == 2 else 2 * b + 1)
        assert S7[b] == 3 * b

    def h_k(k: int, m: int) -> int:
        return k if m <= k else 2 * m - 1

    def U_table(i: int, m: int) -> int:
        if i == 4:
            if m in (1, 2):
                return 4
            if m == 3:
                return 7
            return 1 + 3 * ((m + 1) // 2)
        if i == 5:
            if m in (1, 2, 3):
                return 5
            return 3 + 3 * (m // 2)
        if i == 6:
            if m in (1, 2):
                return 4
            if m == 3:
                return 7
            return 2 * m - 1
        if i == 7:
            if m == 1:
                return 1
            if m in (2, 3):
                return 6
            return 3 + 3 * (m // 2)
        raise AssertionError(i)

    tight_ms = []
    for m in range(1, max_m + 1):
        for i in (4, 5, 6, 7):
            T, d, S = params[i]
            if i == 7 and m == 1:
                continue
            k = next(idx for idx in range(1, len(T)) if T[idx] > m)
            assert T[k - 1] <= m < T[k]
            assert S[k - 1] >= m - 1
            if i == 4:
                assert k == ((m + 1) // 2) + 1
            elif i == 5 and m >= 4:
                assert k == (m // 2) + 1
            elif i == 6 and m >= 5:
                assert k == m - 1
            elif i == 7 and m >= 2:
                assert k == (m // 2) + 1
            assert S[k - 1] + d[k] == U_table(i, m)
            assert S[k - 1] <= U_table(i, m)

        Q = (
            16 * h_k(3, m)
            + 2 * h_k(4, m)
            + 3 * h_k(5, m)
            + 258 * U_table(4, m)
            + 74 * U_table(5, m)
            + 42 * U_table(6, m)
            + 180 * U_table(7, m)
        )
        if m <= 5:
            assert Q == 900 * m + 921
            assert Q == {1: 1821, 2: 2721, 3: 3621, 4: 4521, 5: 5421}[m]
        else:
            eps = m % 2
            assert Q == 894 * m + 957 + 6 * eps
            assert 900 * m + 921 - Q == 6 * (m - 6 - eps)
        assert Q <= 900 * m + 921
        if Q == 900 * m + 921:
            tight_ms.append(m)

    assert tight_ms == [1, 2, 3, 4, 5, 6, 7]
    assert F(1821, 575) < F(109, 28) < F(4)
    assert F(1821, 575) < F(436, 100)
    return {
        "claim_5_3_verified": True,
        "claim_5_3_max_m": max_m,
        "claim_5_3_tight_ms": tight_ms,
        "release_ratio": "1821/575",
        "release_coeff_lt_3_17": F(1821, 575) < F(317, 100),
    }


# ---------------------------------------------------------------------------
# 2. Exact T1(a) edgewise conversion (rational, supports release dates)
# ---------------------------------------------------------------------------

def t1a_continuous_intervals(x_by_edge, c_by_coflow, coflow_of_edge):
    """Exact T1(a) conversion returning (C, mu, b, M, integrate_y_edge)."""
    C = {j: 2 * c_by_coflow[j] - 1 for j in c_by_coflow}
    mu = {}
    b = {}
    for e, slots in x_by_edge.items():
        assert sum(slots.values()) == 1
        mu[e] = sum(F(t) * val for t, val in slots.items())
        assert mu[e] <= c_by_coflow[coflow_of_edge[e]]
        b[e] = 2 * mu[e] - 1

    def integrate_y_edge(e, lo: F, hi: F) -> F:
        hi_eff = min(hi, b[e])
        if hi_eff <= lo:
            return F(0)
        slots = x_by_edge[e]
        active = sorted(slots.keys())
        cuts = {lo, hi_eff}
        for t in active:
            if lo < t - 1 < hi_eff:
                cuts.add(F(t - 1))
            if lo < t < hi_eff:
                cuts.add(F(t))
        pts = sorted(cuts)
        total = F(0)
        for r0, r1 in zip(pts, pts[1:]):
            t_idx = int(floor_frac(r0)) + 1
            f_val = slots.get(t_idx, F(0))
            K = sum(slots[k] * (F(k) - F(1, 2)) for k in active if k < t_idx)
            K -= f_val * F((t_idx - 1) ** 2, 2)
            term = f_val * (r1 - r0)
            if K != 0:
                assert r0 > 0
                term += 2 * K * (F(1, r0) - F(1, r1))
            total += term
        return total

    M = {}
    for e in x_by_edge:
        M[e] = integrate_y_edge(e, F(0), b[e])
        assert F(1) <= M[e] <= b[e]

    return C, mu, b, M, integrate_y_edge


# ---------------------------------------------------------------------------
# 3. End-to-end exact implementations of Theorem 4 (IR), König, Gale-Shapley,
#    IRA/KIRA, and SARA/LARA/KLARA
# ---------------------------------------------------------------------------

def rref_kernel_vector(rows, n_cols):
    mat = [[F(v) for v in row] for row in rows]
    m = len(mat)
    pivots = []
    r = 0
    for c in range(n_cols):
        piv = None
        for i in range(r, m):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pv = mat[r][c]
        mat[r] = [v / pv for v in mat[r]]
        for i in range(m):
            if i != r and mat[i][c] != 0:
                factor = mat[i][c]
                mat[i] = [mat[i][j] - factor * mat[r][j] for j in range(n_cols)]
        pivots.append((r, c))
        r += 1
    pivot_cols = {c for _, c in pivots}
    free_cols = [c for c in range(n_cols) if c not in pivot_cols]
    if not free_cols:
        return None
    fc = free_cols[0]
    vec = [F(0)] * n_cols
    vec[fc] = F(1)
    for rr, pc in pivots:
        vec[pc] = -mat[rr][fc]
    assert any(v != 0 for v in vec)
    return vec


def iterated_rounding(edges_endpoints, B_of_edge, caps, z_init, protected_p):
    """Exact small-instance implementation of Cherniavskii et al. Theorem 4."""
    assigned = {}
    x = {k: v for k, v in z_init.items()}
    active_E = set(edges_endpoints.keys())
    active_B = {e: set(B_of_edge[e]) for e in active_E}
    active_C = dict(caps)

    while True:
        rounded = [
            (b, e)
            for e in list(active_E)
            for b in list(active_B[e])
            if x[(b, e)] in (0, 1)
        ]
        if rounded:
            for b, e in rounded:
                if e not in active_E or b not in active_B[e]:
                    continue
                val = x[(b, e)]
                active_B[e].remove(b)
                del x[(b, e)]
                if val == 1:
                    assigned[e] = b
                    u, v = edges_endpoints[e]
                    for w in (u, v):
                        if (w, b) in active_C:
                            active_C[(w, b)] -= 1
                    for b2 in list(active_B[e]):
                        assert x[(b2, e)] == 0
                        del x[(b2, e)]
                    active_B[e].clear()
                    active_E.remove(e)
            continue

        vars_list = sorted([(b, e) for e in active_E for b in active_B[e]])
        if not vars_list:
            break

        dropped = False
        for (v, b), cap in list(active_C.items()):
            f_vb = [(b, e) for e in active_E if b in active_B[e] and v in edges_endpoints[e]]
            limit = cap if b == protected_p else cap + 1
            if len(f_vb) <= limit:
                del active_C[(v, b)]
                dropped = True
                break
        if dropped:
            continue

        var_idx = {var: i for i, var in enumerate(vars_list)}
        n_vars = len(vars_list)
        tight_rows = []
        non_tight = []
        for e in sorted(active_E):
            row = [0] * n_vars
            for b in active_B[e]:
                row[var_idx[(b, e)]] = 1
            tight_rows.append(row)
        for (v, b), cap in sorted(active_C.items()):
            f_vb = [(b, e) for e in active_E if b in active_B[e] and v in edges_endpoints[e]]
            s_val = sum(x[var] for var in f_vb)
            row = [0] * n_vars
            for var in f_vb:
                row[var_idx[var]] = 1
            if s_val == cap:
                tight_rows.append(row)
            else:
                assert s_val < cap
                non_tight.append((row, cap - s_val))

        y = rref_kernel_vector(tight_rows, n_vars)
        assert y is not None

        t_max = None
        for i, var in enumerate(vars_list):
            if y[i] > 0:
                cand = (1 - x[var]) / y[i]
            elif y[i] < 0:
                cand = (-x[var]) / y[i]
            else:
                continue
            assert cand > 0
            if t_max is None or cand < t_max:
                t_max = cand
        for row, slack in non_tight:
            dy = sum(row[i] * y[i] for i in range(n_vars))
            if dy > 0:
                cand = slack / dy
                assert cand > 0
                if t_max is None or cand < t_max:
                    t_max = cand
        assert t_max is not None and t_max > 0
        for i, var in enumerate(vars_list):
            x[var] += t_max * y[i]

    assert set(assigned.keys()) == set(edges_endpoints.keys())
    for e, b in assigned.items():
        assert b in B_of_edge[e]
    for (v, b), cap in caps.items():
        deg = sum(1 for e, bb in assigned.items() if bb == b and v in edges_endpoints[e])
        limit = cap if b == protected_p else cap + 1
        assert deg <= limit
    return assigned


def _max_matching_bipartite(U, edges):
    adj = defaultdict(list)
    for eid, u, v in edges:
        adj[u].append((eid, v))
    match_u = {}
    match_v = {}

    def dfs(u, seen):
        for eid, v in adj[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in match_v or dfs(match_v[v][1], seen):
                match_u[u] = (eid, v)
                match_v[v] = (eid, u)
                return True
        return False

    for u in U:
        if u not in match_u:
            dfs(u, set())
    return {eid for eid, _ in match_u.values()}


def konig_edge_coloring(edges_endpoints):
    if not edges_endpoints:
        return []
    deg = defaultdict(int)
    for _, (u, v) in edges_endpoints.items():
        deg[u] += 1
        deg[v] += 1
    Delta = max(deg.values())
    rem = dict(edges_endpoints)
    colors = []
    for _ in range(Delta):
        cur_deg = defaultdict(int)
        for _, (u, v) in rem.items():
            cur_deg[u] += 1
            cur_deg[v] += 1
        cur_D = max(cur_deg.values())
        U = sorted({u for u, _ in rem.values()})
        V = sorted({v for _, v in rem.values()})
        pad_idx = 0
        while len(U) < len(V):
            U.append(("__pad_u__", pad_idx))
            pad_idx += 1
        while len(V) < len(U):
            V.append(("__pad_v__", pad_idx))
            pad_idx += 1
        defic_U = [u for u in U for _ in range(cur_D - cur_deg[u])]
        defic_V = [v for v in V for _ in range(cur_D - cur_deg[v])]
        assert len(defic_U) == len(defic_V)
        aug_edges = [(e, u, v) for e, (u, v) in rem.items()]
        for dummy_id, (u, v) in enumerate(zip(defic_U, defic_V)):
            aug_edges.append((("dummy", dummy_id), u, v))
        M_ids = _max_matching_bipartite(U, aug_edges)
        assert len(M_ids) == len(U)
        real_M = {eid for eid in M_ids if eid in rem}
        assert real_M
        colors.append(real_M)
        for eid in real_M:
            del rem[eid]
    assert not rem and len(colors) == Delta
    return colors


def gale_shapley_stable_matching(edges_endpoints, rank_u, rank_v):
    if not edges_endpoints:
        return set()
    by_u = defaultdict(list)
    for e, (u, _) in edges_endpoints.items():
        by_u[u].append(e)
    for u in by_u:
        by_u[u].sort(key=lambda e: rank_u[u][e])
    next_idx = {u: 0 for u in by_u}
    free_u = list(by_u.keys())
    held_v = {}
    while free_u:
        u = free_u.pop(0)
        if next_idx[u] >= len(by_u[u]):
            continue
        e = by_u[u][next_idx[u]]
        next_idx[u] += 1
        _, v = edges_endpoints[e]
        if v not in held_v:
            held_v[v] = e
        else:
            e_cur = held_v[v]
            if rank_v[v][e] < rank_v[v][e_cur]:
                held_v[v] = e
                u_old, _ = edges_endpoints[e_cur]
                free_u.append(u_old)
            else:
                free_u.append(u)
    M = set(held_v.values())
    matched_u = {edges_endpoints[e][0]: e for e in M}
    matched_v = {edges_endpoints[e][1]: e for e in M}
    for e, (u, v) in edges_endpoints.items():
        if e in M:
            continue
        blocked_u = u in matched_u and rank_u[u][matched_u[u]] < rank_u[u][e]
        blocked_v = v in matched_v and rank_v[v][matched_v[v]] < rank_v[v][e]
        assert blocked_u or blocked_v
    assert M
    return M


def galvin_list_color(edges_endpoints, lists, rank_u, rank_v):
    rem_edges = dict(edges_endpoints)
    rem_lists = {e: set(lists[e]) for e in rem_edges}
    color = {}
    while rem_edges:
        c = None
        for e in sorted(rem_edges):
            if rem_lists[e]:
                c = min(rem_lists[e])
                break
        assert c is not None
        sub = {e: ep for e, ep in rem_edges.items() if c in rem_lists[e]}
        M = gale_shapley_stable_matching(sub, rank_u, rank_v)
        for e in M:
            color[e] = c
            del rem_edges[e]
            del rem_lists[e]
        for e in rem_edges:
            rem_lists[e].discard(c)
    used = defaultdict(set)
    for e, (u, v) in edges_endpoints.items():
        c = color[e]
        assert c in lists[e] and c not in used[u] and c not in used[v]
        used[u].add(c)
        used[v].add(c)
    return color


def galvin_bounded_degree(edges_endpoints, lists):
    if not edges_endpoints:
        return {}
    matchings = konig_edge_coloring(edges_endpoints)
    p_of = {e: idx for idx, M in enumerate(matchings, start=1) for e in M}
    Delta = len(matchings)
    rank_u = defaultdict(dict)
    rank_v = defaultdict(dict)
    inc_u = defaultdict(list)
    inc_v = defaultdict(list)
    for e, (u, v) in edges_endpoints.items():
        inc_u[u].append(e)
        inc_v[v].append(e)
    for u, es in inc_u.items():
        es.sort(key=lambda e: (p_of[e], str(e)))
        for i, e in enumerate(es, start=1):
            rank_u[u][e] = i
    for v, es in inc_v.items():
        es.sort(key=lambda e: (-p_of[e], str(e)))
        for i, e in enumerate(es, start=1):
            rank_v[v][e] = i
    for e, (u, v) in edges_endpoints.items():
        assert len(lists[e]) >= Delta >= rank_u[u][e] + rank_v[v][e] - 1
    return galvin_list_color(edges_endpoints, lists, rank_u, rank_v)


def run_ira(edges_endpoints, coflow_of_edge, C, integrate_y_edge, M, lam, tau):
    if not edges_endpoints:
        return {}
    rounded = {
        j: lam + tau * max(0, ceil_frac((C[j] - lam) / tau))
        for j in set(coflow_of_edge.values())
    }
    Ts = sorted(set(rounded.values()))
    B = len(Ts)
    T_bounds = [0] + Ts
    B_of_edge = {}
    z_init = {}
    for e in edges_endpoints:
        j = coflow_of_edge[e]
        B_of_edge[e] = {b for b in range(1, B + 1) if T_bounds[b] <= rounded[j]}
        for b in B_of_edge[e]:
            z_init[(b, e)] = integrate_y_edge(e, F(T_bounds[b - 1]), F(T_bounds[b])) / M[e]
        assert sum(z_init[(b, e)] for b in B_of_edge[e]) == 1
    verts = {w for ep in edges_endpoints.values() for w in ep}
    caps = {(v, b): T_bounds[b] - T_bounds[b - 1] for v in verts for b in range(1, B + 1)}
    assigned = iterated_rounding(edges_endpoints, B_of_edge, caps, z_init, protected_p=1)
    slot = {}
    cur = 0
    for b in range(1, B + 1):
        Fb = {e: edges_endpoints[e] for e, bb in assigned.items() if bb == b}
        if not Fb:
            continue
        for mset in konig_edge_coloring(Fb):
            cur += 1
            for e in mset:
                slot[e] = cur
    return slot


def run_kira(edges_endpoints, coflow_of_edge, C, integrate_y_edge, M, lam, tau):
    slot = {}
    rem_edges = {}
    for e, ep in edges_endpoints.items():
        if C[coflow_of_edge[e]] < 2:
            slot[e] = 1
        else:
            rem_edges[e] = ep
    used = set()
    for e in slot:
        for w in edges_endpoints[e]:
            assert w not in used
            used.add(w)
    if rem_edges:
        sub_slot = run_ira(rem_edges, coflow_of_edge, C, integrate_y_edge, M, lam, tau)
        for e, t in sub_slot.items():
            slot[e] = t + 1
    return slot


def run_sara(edges_endpoints, coflow_of_edge, r_of_coflow, C, H):
    E_early = {e: ep for e, ep in edges_endpoints.items() if C[coflow_of_edge[e]] < H + 1}
    matchings = konig_edge_coloring(E_early)
    assert len(matchings) <= H
    p_of = {e: idx for idx, mset in enumerate(matchings, start=1) for e in mset}
    rank_u = defaultdict(dict)
    rank_v = defaultdict(dict)
    inc_u = defaultdict(list)
    inc_v = defaultdict(list)
    for e, (u, v) in edges_endpoints.items():
        inc_u[u].append(e)
        inc_v[v].append(e)
    for u, es in inc_u.items():
        es.sort(
            key=lambda e: (
                0 if e in E_early else 1,
                p_of.get(e, 0) if e in E_early else 0,
                C[coflow_of_edge[e]],
                str(e),
            )
        )
        for i, e in enumerate(es, start=1):
            rank_u[u][e] = i
    for v, es in inc_v.items():
        es.sort(
            key=lambda e: (
                0 if e in E_early else 1,
                -p_of.get(e, 0) if e in E_early else 0,
                C[coflow_of_edge[e]],
                str(e),
            )
        )
        for i, e in enumerate(es, start=1):
            rank_v[v][e] = i
    lists = {}
    for e, (u, v) in edges_endpoints.items():
        rj = r_of_coflow[coflow_of_edge[e]]
        sz = rank_u[u][e] + rank_v[v][e] - 1
        lists[e] = set(range(rj + 1, rj + sz + 1))
    return galvin_list_color(edges_endpoints, lists, rank_u, rank_v)


def run_lara_core(edges_endpoints, coflow_of_edge, r_of_coflow, C, integrate_y_edge, M, seq, p, S0):
    if not edges_endpoints:
        return {}
    C_max = max(C[coflow_of_edge[e]] for e in edges_endpoints)
    T = [0]
    ell = [0]
    while len(T) - 1 < max(p, len(seq)) or T[-1] <= C_max:
        b = len(T)
        lb = seq[min(b - 1, len(seq) - 1)]
        ell.append(lb)
        T.append(T[-1] + lb)
    B = len(T) - 1
    B_of_edge = {}
    z_init = {}
    for e in edges_endpoints:
        j = coflow_of_edge[e]
        rj, Cj = r_of_coflow[j], C[j]
        B_of_edge[e] = {b for b in range(1, B + 1) if rj < T[b] and T[b - 1] < Cj}
        for b in B_of_edge[e]:
            z_init[(b, e)] = integrate_y_edge(e, F(T[b - 1]), F(T[b])) / M[e]
        assert sum(z_init[(b, e)] for b in B_of_edge[e]) == 1
    verts = {w for ep in edges_endpoints.values() for w in ep}
    caps = {(v, b): ell[b] for v in verts for b in range(1, B + 1)}
    assigned = iterated_rounding(edges_endpoints, B_of_edge, caps, z_init, protected_p=p)
    slot = {}
    S_prev = S0
    for b in range(1, B + 1):
        Fb = {e: edges_endpoints[e] for e, bb in assigned.items() if bb == b}
        db = ell[b] + 1 - (1 if b == p else 0)
        if Fb:
            lists = {}
            for e in Fb:
                rj = r_of_coflow[coflow_of_edge[e]]
                lo = max(S_prev, rj) + 1
                lists[e] = set(range(lo, lo + db))
            slot.update(galvin_bounded_degree(Fb, lists))
        S_prev = max(S_prev, T[b] - 1) + db
    return slot


def run_klara(edges_endpoints, coflow_of_edge, r_of_coflow, C, integrate_y_edge, M, seq, p):
    slot = {}
    rem_edges = {}
    for e, ep in edges_endpoints.items():
        j = coflow_of_edge[e]
        if C[j] < 2:
            assert r_of_coflow[j] == 0
            slot[e] = 1
        else:
            rem_edges[e] = ep
    used = set()
    for e in slot:
        for w in edges_endpoints[e]:
            assert w not in used
            used.add(w)
    if rem_edges:
        slot.update(
            run_lara_core(rem_edges, coflow_of_edge, r_of_coflow, C, integrate_y_edge, M, seq, p, S0=1)
        )
    return slot


def verify_schedule(slot, edges_endpoints, coflow_of_edge, r_of_coflow, w_of_coflow):
    """Verify schedule feasibility, supporting empty coflows (E_j = empty -> C_j = r_j)."""
    assert set(slot.keys()) == set(edges_endpoints.keys())
    used = defaultdict(set)
    comp = {j: r_of_coflow[j] for j in w_of_coflow}
    for e, (u, v) in edges_endpoints.items():
        t = slot[e]
        j = coflow_of_edge[e]
        assert isinstance(t, int) and t >= r_of_coflow[j] + 1
        assert t not in used[u] and t not in used[v]
        used[u].add(t)
        used[v].add(t)
        comp[j] = max(comp[j], t)
    cost = sum(w_of_coflow[j] * comp[j] for j in w_of_coflow)
    return comp, cost


def run_end_to_end_tests() -> dict:
    w_no_rel = [3, 2, 5, 5, 1, 5]
    w_rel = [16, 2, 3, 258, 74, 42, 180]

    # Instance U (r = 0, LP D = 124)
    U_edges = {
        "P1": ("u2", "v2"), "P2": ("u3", "v3"), "Z": ("u4", "v4"),
        "Q": ("u1", "v4"),
        "A": ("u1", "v1"), "B": ("u2", "v2p"),
        "E1": ("u1", "v5"), "E2": ("u3", "v3p"),
    }
    U_cof = {"P1": 1, "P2": 1, "Z": 1, "Q": 2, "A": 3, "B": 3, "E1": 4, "E2": 4}
    U_w = {1: F(100), 2: F(10), 3: F(1), 4: F(1)}
    U_r = {1: 0, 2: 0, 3: 0, 4: 0}
    U_x = {
        "P1": {1: F(1)}, "P2": {1: F(1)}, "Z": {1: F(1)},
        "Q": {2: F(1)}, "B": {2: F(1)}, "E2": {2: F(1)},
        "A": {1: F(1, 2), 3: F(1, 2)}, "E1": {1: F(1, 2), 3: F(1, 2)},
    }
    U_c = {1: F(1), 2: F(2), 3: F(2), 4: F(2)}
    U_lp_d = sum(U_w[j] * U_c[j] for j in U_w)
    assert U_lp_d == 124
    C_U, _, _, M_U, int_U = t1a_continuous_intervals(U_x, U_c, U_cof)
    assert C_U == {1: F(1), 2: F(3), 3: F(3), 4: F(3)}
    no_rel_scheds = [
        run_ira(U_edges, U_cof, C_U, int_U, M_U, 3, 2),
        run_ira(U_edges, U_cof, C_U, int_U, M_U, 4, 2),
        run_ira(U_edges, U_cof, C_U, int_U, M_U, 4, 3),
        run_ira(U_edges, U_cof, C_U, int_U, M_U, 3, 3),
        run_kira(U_edges, U_cof, C_U, int_U, M_U, 4, 2),
        run_kira(U_edges, U_cof, C_U, int_U, M_U, 5, 3),
    ]
    costs_U = [verify_schedule(s, U_edges, U_cof, U_r, U_w)[1] for s in no_rel_scheds]
    best_U = min(costs_U)
    avg_U = sum(F(w, 21) * c for w, c in zip(w_no_rel, costs_U))
    assert best_U <= avg_U <= F(58, 21) * U_lp_d
    U_rel_scheds = [
        run_sara(U_edges, U_cof, U_r, C_U, 3),
        run_sara(U_edges, U_cof, U_r, C_U, 4),
        run_sara(U_edges, U_cof, U_r, C_U, 5),
        run_lara_core(U_edges, U_cof, U_r, C_U, int_U, M_U, (1, 2), 2, S0=0),
        run_lara_core(U_edges, U_cof, U_r, C_U, int_U, M_U, (1, 3, 2), 2, S0=0),
        run_lara_core(U_edges, U_cof, U_r, C_U, int_U, M_U, (1, 2, 2, 1), 2, S0=0),
        run_klara(U_edges, U_cof, U_r, C_U, int_U, M_U, (2,), 1),
    ]
    U_rel_costs = [verify_schedule(s, U_edges, U_cof, U_r, U_w)[1] for s in U_rel_scheds]
    U_rel_avg = sum(F(w, 575) * c for w, c in zip(w_rel, U_rel_costs))
    assert min(U_rel_costs) <= U_rel_avg <= F(1821, 575) * U_lp_d

    # Instance W (r = 0, LP D = 609/2, OPT = 307)
    W_edges = {
        "P": ("u2", "v2"), "A": ("u1", "v1"), "B": ("u2", "v2p"),
        **{f"H{k}": ("u3", f"v3_{k}") for k in range(1, 7)},
    }
    W_cof = {"P": 0, "A": 1, "B": 1, **{f"H{k}": 2 for k in range(1, 7)}}
    W_w = {0: F(101), 1: F(100), 2: F(1)}
    W_r = {0: 0, 1: 0, 2: 0}
    W_x = {
        "P": {1: F(1)}, "B": {2: F(1)}, "A": {1: F(9, 10), 11: F(1, 10)},
        **{f"H{k}": {t: F(1, 6) for t in range(1, 7)} for k in range(1, 7)},
    }
    W_c = {0: F(1), 1: F(2), 2: F(7, 2)}
    W_lp_d = sum(W_w[j] * W_c[j] for j in W_w)
    assert W_lp_d == F(609, 2)
    C_W, _, _, M_W, int_W = t1a_continuous_intervals(W_x, W_c, W_cof)
    W_scheds = [
        run_ira(W_edges, W_cof, C_W, int_W, M_W, 3, 2),
        run_ira(W_edges, W_cof, C_W, int_W, M_W, 4, 2),
        run_ira(W_edges, W_cof, C_W, int_W, M_W, 4, 3),
        run_ira(W_edges, W_cof, C_W, int_W, M_W, 3, 3),
        run_kira(W_edges, W_cof, C_W, int_W, M_W, 4, 2),
        run_kira(W_edges, W_cof, C_W, int_W, M_W, 5, 3),
    ]
    costs_W = [verify_schedule(s, W_edges, W_cof, W_r, W_w)[1] for s in W_scheds]
    avg_W = sum(F(w, 21) * c for w, c in zip(w_no_rel, costs_W))
    assert min(costs_W) <= avg_W <= F(58, 21) * W_lp_d

    # 40 deterministic random bipartite multigraph trials (incl. parallel edges)
    rng = random.Random(20270101)
    for trial in range(40):
        n_u = rng.randint(2, 4)
        n_v = rng.randint(2, 4)
        n_cof = rng.randint(2, 5)
        edges = {}
        cof_of = {}
        r_of = {}
        w_of = {}
        slot_load = defaultdict(lambda: F(0))
        x_by_edge = {}
        eid = 0
        for j in range(1, n_cof + 1):
            rj = 0 if trial < 10 else rng.randint(0, 8)
            r_of[j] = rj
            w_of[j] = F(rng.randint(1, 10))
            for _ in range(rng.randint(1, 3)):
                u = f"u{rng.randint(0, n_u - 1)}"
                v = f"v{rng.randint(0, n_v - 1)}"
                e = f"e{eid}"
                eid += 1
                edges[e] = (u, v)
                cof_of[e] = j
                rem = F(1)
                alloc = {}
                t = rj + 1
                while rem > 0:
                    avail = min(1 - slot_load[(t, u)], 1 - slot_load[(t, v)])
                    if avail > 0:
                        take = min(rem, avail, F(rng.randint(1, 2), 2))
                        if take > 0:
                            alloc[t] = take
                            slot_load[(t, u)] += take
                            slot_load[(t, v)] += take
                            rem -= take
                    t += 1
                x_by_edge[e] = alloc
        c_of = {
            j: max(sum(F(t) * val for t, val in x_by_edge[e].items()) for e in edges if cof_of[e] == j)
            for j in range(1, n_cof + 1)
        }
        lp_d = sum(w_of[j] * c_of[j] for j in w_of)
        C, _, _, M, int_y = t1a_continuous_intervals(x_by_edge, c_of, cof_of)

        for j in r_of:
            assert C[j] >= r_of[j] + 1
        ts = [F(0)] + sorted({F(v) for v in list(r_of.values()) + list(C.values()) if v > 0})
        verts = {w for ep in edges.values() for w in ep}
        for s in range(1, len(ts)):
            t_lo, t_hi = ts[s - 1], ts[s]
            block_load = defaultdict(lambda: F(0))
            for e, (u, v) in edges.items():
                j = cof_of[e]
                val = int_y(e, t_lo, t_hi) / M[e]
                assert val >= 0
                if t_lo < r_of[j] or t_hi > C[j]:
                    assert val == 0
                block_load[u] += val
                block_load[v] += val
            for w in verts:
                assert block_load[w] <= t_hi - t_lo
        for e in edges:
            assert sum(int_y(e, ts[s - 1], ts[s]) / M[e] for s in range(1, len(ts))) == 1

        rel_scheds = [
            run_sara(edges, cof_of, r_of, C, 3),
            run_sara(edges, cof_of, r_of, C, 4),
            run_sara(edges, cof_of, r_of, C, 5),
            run_lara_core(edges, cof_of, r_of, C, int_y, M, (1, 2), 2, S0=0),
            run_lara_core(edges, cof_of, r_of, C, int_y, M, (1, 3, 2), 2, S0=0),
            run_lara_core(edges, cof_of, r_of, C, int_y, M, (1, 2, 2, 1), 2, S0=0),
            run_klara(edges, cof_of, r_of, C, int_y, M, (2,), 1),
        ]
        comps_and_costs = [verify_schedule(s, edges, cof_of, r_of, w_of) for s in rel_scheds]
        for j in w_of:
            Dj = sum(F(w, 575) * comps_and_costs[i][0][j] for i, w in enumerate(w_rel))
            assert 575 * Dj <= 900 * (C[j] + 1) + 21 * (r_of[j] + 1)
        costs = [cc[1] for cc in comps_and_costs]
        avg_cost = sum(F(w, 575) * c for w, c in zip(w_rel, costs))
        assert min(costs) <= avg_cost <= F(1821, 575) * lp_d

        if trial < 10:
            nr_scheds = [
                run_ira(edges, cof_of, C, int_y, M, 3, 2),
                run_ira(edges, cof_of, C, int_y, M, 4, 2),
                run_ira(edges, cof_of, C, int_y, M, 4, 3),
                run_ira(edges, cof_of, C, int_y, M, 3, 3),
                run_kira(edges, cof_of, C, int_y, M, 4, 2),
                run_kira(edges, cof_of, C, int_y, M, 5, 3),
            ]
            nr_cc = [verify_schedule(s, edges, cof_of, r_of, w_of) for s in nr_scheds]
            for j in w_of:
                Dj = sum(F(w, 21) * nr_cc[i][0][j] for i, w in enumerate(w_no_rel))
                assert 21 * Dj <= 29 * (C[j] + 1)
            assert min(cc[1] for cc in nr_cc) <= F(58, 21) * lp_d

    return {
        "instance_u_no_rel_best": int(best_U),
        "instance_u_rel_best": int(min(U_rel_costs)),
        "instance_w_no_rel_best": int(min(costs_W)),
        "end_to_end_random_trials": 40,
        "end_to_end_verified": True,
    }


# ---------------------------------------------------------------------------
# 4. Exact cluster decomposition and local (r_max + w) compression
# ---------------------------------------------------------------------------

def cluster_window_len(edges_endpoints, edge_ids) -> int:
    """Return min(|F|, 2*Delta(F) - 1) for nonempty F, or 0 for empty F."""
    if not edge_ids:
        return 0
    deg = defaultdict(int)
    for e in edge_ids:
        u, v = edges_endpoints[e]
        deg[u] += 1
        deg[v] += 1
    return min(len(edge_ids), 2 * max(deg.values()) - 1)


def partition_clusters_local(edges_endpoints, coflow_of_edge, r_of_coflow, coflow_ids):
    """Partition nonempty coflows into clusters using the local gap rule:
    start a new cluster when r_j - r_{prev} >= min(|E_curr|, 2*Delta(E_curr) - 1).
    """
    nonempty = []
    edges_of = defaultdict(list)
    for e, j in coflow_of_edge.items():
        if j in coflow_ids:
            edges_of[j].append(e)
    for j in sorted(coflow_ids, key=lambda jj: (r_of_coflow[jj], str(jj))):
        if edges_of[j]:
            nonempty.append(j)
    if not nonempty:
        return []
    clusters = []
    cur = [nonempty[0]]
    cur_edges = list(edges_of[nonempty[0]])
    for j in nonempty[1:]:
        w_cur = cluster_window_len(edges_endpoints, cur_edges)
        if r_of_coflow[j] - r_of_coflow[cur[-1]] >= w_cur:
            clusters.append(cur)
            cur = [j]
            cur_edges = list(edges_of[j])
        else:
            cur.append(j)
            cur_edges.extend(edges_of[j])
    clusters.append(cur)
    return clusters


def compress_lp_d_cluster(edges_endpoints, coflow_of_edge, r_of_coflow, x_by_edge, E1_coflows, r_split=None):
    """Compress ALL fractional mass of E1 in slots > r_max_1 + w_1 into
    W_1 = {r_max_1 + 1, ..., r_max_1 + w_1}, where w_1 = min(|E1|, 2*Delta(E1)-1).
    Handles E1_edges == empty as a no-op. If r_split is given, requires r_max_1 + w_1 <= r_split.
    """
    x = {e: dict(slots) for e, slots in x_by_edge.items()}
    E1_edges = {e for e, j in coflow_of_edge.items() if j in E1_coflows}
    if not E1_edges:
        return x, None
    r_max_1 = max(r_of_coflow[j] for j in E1_coflows if any(coflow_of_edge[e] == j for e in E1_edges))
    w_len = cluster_window_len(edges_endpoints, E1_edges)
    local_end = r_max_1 + w_len
    if r_split is not None:
        assert local_end <= r_split
    W = list(range(r_max_1 + 1, local_end + 1))

    for e in sorted(E1_edges):
        u, v = edges_endpoints[e]
        late_slots = sorted([t for t in x[e] if t > local_end and x[e][t] > 0])
        N_e = {ep for ep in E1_edges if u in edges_endpoints[ep] or v in edges_endpoints[ep]}
        for t in late_slots:
            mass = x[e][t]
            x[e][t] = F(0)
            for s in W:
                if mass == 0:
                    break
                load_Ne = sum(x[ep].get(s, F(0)) for ep in N_e)
                eps = max(F(0), 1 - load_Ne)
                take = min(mass, eps)
                if take > 0:
                    x[e][s] = x[e].get(s, F(0)) + take
                    mass -= take
            assert mass == 0, f"Failed to compress fractional mass for {e} from slot {t}"
            if x[e][t] == 0:
                del x[e][t]

    for e in x:
        assert sum(x[e].values()) == 1
        mu_old = sum(F(t) * val for t, val in x_by_edge[e].items())
        mu_new = sum(F(t) * val for t, val in x[e].items())
        assert mu_new <= mu_old
        for t, val in x[e].items():
            assert val >= 0 and t >= r_of_coflow[coflow_of_edge[e]] + 1
            if e in E1_edges:
                assert t <= local_end
    loads = defaultdict(lambda: F(0))
    for e, slots in x.items():
        u, v = edges_endpoints[e]
        for t, val in slots.items():
            loads[(t, u)] += val
            loads[(t, v)] += val
    assert all(val <= 1 for val in loads.values())
    return x, local_end


def compress_int_cluster(edges_endpoints, coflow_of_edge, r_of_coflow, slot, E1_coflows, r_split=None):
    """Compress ALL edges of E1 scheduled later than r_max_1 + w_1 into an
    endpoints-free slot in W_1 = {r_max_1 + 1, ..., r_max_1 + w_1} (need NOT be globally empty).
    Handles E1_edges == empty as a no-op.
    """
    out = dict(slot)
    E1_edges = {e for e, j in coflow_of_edge.items() if j in E1_coflows}
    if not E1_edges:
        return out, None
    r_max_1 = max(r_of_coflow[j] for j in E1_coflows if any(coflow_of_edge[e] == j for e in E1_edges))
    w_len = cluster_window_len(edges_endpoints, E1_edges)
    local_end = r_max_1 + w_len
    if r_split is not None:
        assert local_end <= r_split
    W = list(range(r_max_1 + 1, local_end + 1))

    used = defaultdict(set)
    for e, t in out.items():
        u, v = edges_endpoints[e]
        used[t].add(u)
        used[t].add(v)

    for e in sorted(E1_edges):
        t = out[e]
        if t <= local_end:
            continue
        u, v = edges_endpoints[e]
        target = None
        for s in W:
            if u not in used[s] and v not in used[s]:
                target = s
                break
        assert target is not None, f"No endpoints-free slot in W={W} for {e}"
        used[t].remove(u)
        used[t].remove(v)
        used[target].add(u)
        used[target].add(v)
        out[e] = target

    for e in E1_edges:
        assert r_of_coflow[coflow_of_edge[e]] + 1 <= out[e] <= local_end
        assert out[e] <= slot[e]
    return out, local_end


def check_time_compression() -> dict:
    # 1. Astronomical gap (10^30) + mid-gap mass strictly in (r_max + w, r_split]
    big_r = 10**30
    edges = {"a1": ("u0", "v0"), "a2": ("u0", "v1"), "a3": ("u1", "v0"), "b1": ("u0", "v0")}
    cof = {"a1": 1, "a2": 1, "a3": 2, "b1": 3}
    r = {1: 0, 2: 1, 3: big_r}
    # a1 has mass at 10 (strictly between local_end=4 and big_r!), a2 past big_r, a3 past big_r
    x = {
        "a1": {1: F(1, 2), 10: F(1, 2)},
        "a2": {2: F(1, 2), big_r + 5: F(1, 2)},
        "a3": {2: F(1, 3), big_r + 2: F(2, 3)},
        "b1": {big_r + 1: F(1)},
    }
    x_new, local_end = compress_lp_d_cluster(edges, cof, r, x, {1, 2}, big_r)
    assert local_end == 4  # r_max_1 = 1, w_1 = min(3, 2*2-1) = 3
    for e in ("a1", "a2", "a3"):
        assert max(x_new[e].keys()) <= local_end
    assert x_new["b1"] == {big_r + 1: F(1)}

    # 2. Exact tight gap r_max_1 + w_1 == r_split (4 == 4)
    tight_r = 4
    x_tight = {
        "a1": {1: F(1, 2), tight_r + 1: F(1, 2)},
        "a2": {2: F(1, 2), tight_r + 5: F(1, 2)},
        "a3": {2: F(1, 3), tight_r + 2: F(2, 3)},
        "b1": {tight_r + 1: F(1)},
    }
    r_tight = {1: 0, 2: 1, 3: tight_r}
    x_tight_new, tight_end = compress_lp_d_cluster(edges, cof, r_tight, x_tight, {1, 2}, tight_r)
    assert tight_end == 4
    for e in ("a1", "a2", "a3"):
        assert max(x_tight_new[e].keys()) <= tight_end

    # 3. Endpoints-free (NO globally empty slot) + mid-gap integer compression test
    # Every slot in W={1, 2, 3} is occupied; e4 sits past r_split=10, e5 sits in (3, 10]
    ep_edges = {
        "e1": ("u0", "v1"),
        "e2": ("u2", "v0"),
        "e3": ("u2", "v2"),
        "e4": ("u0", "v0"),
        "e5": ("u3", "v3"),
    }
    ep_cof = {k: 1 for k in ep_edges}
    ep_r = {1: 0}
    ep_slot = {"e1": 1, "e2": 2, "e3": 3, "e4": 12, "e5": 6}
    assert set(ep_slot.values()) >= {1, 2, 3}  # NO globally empty slot in W={1,2,3}
    assert cluster_window_len(ep_edges, set(ep_edges)) == 3  # min(5, 2*2-1) = 3
    ep_new, ep_end = compress_int_cluster(ep_edges, ep_cof, ep_r, ep_slot, {1}, r_split=10)
    assert ep_end == 3
    assert ep_new["e4"] == 3 and ep_new["e5"] in (1, 2, 3)
    used_check = defaultdict(set)
    for e, t in ep_new.items():
        u, v = ep_edges[e]
        assert 1 <= t <= 3 and u not in used_check[t] and v not in used_check[t]
        used_check[t].add(u)
        used_check[t].add(v)

    # 4. Three-cluster local gap rule & empty E1 no-op guard
    tri_edges = {
        "c1a": ("u0", "v0"), "c1b": ("u0", "v1"),
        "c2a": ("u0", "v0"),
        "c3a": ("u0", "v0"), "c3b": ("u1", "v1"),
    }
    tri_cof = {"c1a": 1, "c1b": 1, "c2a": 2, "c3a": 3, "c3b": 3}
    tri_r = {1: 0, 2: 2, 3: 3}  # w(I1)=min(2,3)=2 -> split at 2; w(I2)=min(1,1)=1 -> split at 3
    clusters = partition_clusters_local(tri_edges, tri_cof, tri_r, {1, 2, 3})
    assert clusters == [[1], [2], [3]]
    tri_x = {
        "c1a": {1: F(1, 2), 9: F(1, 2)},
        "c1b": {2: F(1)},
        "c2a": {3: F(1, 2), 10: F(1, 2)},
        "c3a": {4: F(1)},
        "c3b": {4: F(1)},
    }
    tri_x1, e1_end = compress_lp_d_cluster(tri_edges, tri_cof, tri_r, tri_x, {1}, r_split=2)
    tri_x2, e2_end = compress_lp_d_cluster(tri_edges, tri_cof, tri_r, tri_x1, {2}, r_split=3)
    assert e1_end == 2 and e2_end == 3
    assert max(tri_x2["c1a"].keys()) <= 2 and max(tri_x2["c2a"].keys()) <= 3
    # Empty E1 no-op guard
    noop_x, noop_end = compress_lp_d_cluster(tri_edges, tri_cof, tri_r, tri_x, set())
    noop_s, noop_send = compress_int_cluster(ep_edges, ep_cof, ep_r, ep_slot, set())
    assert noop_end is None and noop_send is None and noop_x == tri_x and noop_s == ep_slot

    return {
        "compression_big_gap_and_mid_gap_verified": True,
        "compression_tight_gap_verified": True,
        "compression_endpoints_free_no_global_empty_verified": True,
        "compression_three_cluster_local_gap_verified": True,
        "compression_empty_noop_verified": True,
    }


def check_empty_coflow_and_edge_cases() -> dict:
    # 1. All-empty coflows (E = empty), S > 0 and S = 0
    for r_vals, w_vals in (
        ({1: 0, 2: 5}, {1: F(3), 2: F(20)}),  # S = 100 > 0
        ({1: 0, 2: 0}, {1: F(3), 2: F(20)}),  # S = 0 (LP D = 0 -> equality, not strict)
    ):
        S = sum(w_vals[j] * r_vals[j] for j in w_vals)
        assert cluster_window_len({}, set()) == 0
        assert partition_clusters_local({}, {}, r_vals, set(w_vals)) == []
        _, cost = verify_schedule({}, {}, {}, r_vals, w_vals)
        assert cost == S
        assert cost <= F(58, 21) * S
        assert cost <= F(1821, 575) * S
        if S == 0:
            assert cost == F(58, 21) * S == F(1821, 575) * S == 0

    # 2. Mixed empty (r_j=0, w_j>0) + zero-weight nonempty coflow => LP D = 0, equality 0 = 0
    mix_edges = {"e": ("u0", "v0")}
    mix_cof = {"e": 2}
    mix_r = {1: 0, 2: 0}
    mix_w = {1: F(5), 2: F(0)}
    _, mix_cost = verify_schedule({"e": 1}, mix_edges, mix_cof, mix_r, mix_w)
    mix_lp_d = F(0)
    assert mix_cost == mix_lp_d == 0
    assert mix_cost <= F(58, 21) * mix_lp_d and mix_cost <= F(1821, 575) * mix_lp_d

    # 3. Single-edge cluster |E_A| = 1 => w = 1
    assert cluster_window_len({"e": ("u", "v")}, {"e"}) == 1

    # 4. Lemma 5.3 quantifier check
    deadlines = [F(1), F(3, 2), F(2), F(7, 3), F(5), F(5)]
    H = 2
    eps = F(1, 1000)
    for target in (F(1), F(3, 2), F(2), F(7, 3), F(5)):
        assert not any(target < d < target + eps for d in deadlines)
        assert floor_frac(target + eps) == floor_frac(target)
    assert floor_frac(F(H + 1) - eps) == H
    assert not any(F(H + 1) - eps <= d < F(H + 1) for d in deadlines)

    # 5. Ratio ordering
    assert F(58, 21) < F(140, 41) < F(109, 28) < F(4)
    assert F(1821, 575) < F(109, 28) < F(4)
    assert F(1821, 575) < F(436, 100)

    return {
        "empty_and_zero_lp_d_verified": True,
        "lemma_5_3_quantifier_verified": True,
        "ratio_ordering_verified": True,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify T4 (58/21 and 1821/575) checks.")
    parser.add_argument("--json", action="store_true", help="Emit JSON summary.")
    args = parser.parse_args()

    res = {}
    res.update(check_claim_4_1())
    res.update(check_claim_5_3())
    res.update(run_end_to_end_tests())
    res.update(check_time_compression())
    res.update(check_empty_coflow_and_edge_cases())
    res["all_modern_checks_passed"] = True

    if args.json:
        print(json.dumps(res, indent=2))
    else:
        print(f"[OK] Claim 4.1 verified on {res['claim_4_1_count']} C values; tight at {res['claim_4_1_tight_at']}; 58/21 < 2.77")
        print(f"[OK] Claim 5.3 verified for m=1..{res['claim_5_3_max_m']}; tight at {res['claim_5_3_tight_ms']}; 1821/575 < 3.17")
        print(f"[OK] End-to-end U/W + {res['end_to_end_random_trials']} random multigraph trials passed")
        print("[OK] Local r_max+w compression (big/mid/tight gap, endpoints-free, 3-cluster, empty guard) passed")
        print("[OK] Empty/zero-LP-D edge cases, Lemma 5.3 quantifier, and ratio ordering passed")
        print("ALL MODERN VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
