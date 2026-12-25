#!/usr/bin/env python3
"""Supporting regression checks for the randomized k-Component Dynamization theorem (T1).

These checks are NOT a proof. The theorem rests on the written argument in paper.md.
The script exercises individual identities of that argument on small, seeded instances
and evaluates the explicit parameter recurrence:

  1. Exact rational (Fraction) arithmetic: the newest-first dynamic program agrees with a
     brute-force search over a family of covers that contains every partition into at most
     k sets, but not every cover (20 random weight vectors, n = 4, k = 1..3), and the
     quadrangle inequality P_j(a1,t2) + P_j(a2,t1) >= P_j(a1,t1) + P_j(a2,t2) holds for every
     index quadruple on 60 random weight vectors (n = 9, j = 1..4).
  2. Floating point: the random-shift phase identity (Lemma 4) by integrating over all
     breakpoints of the shift theta in [0, 1), on 75 random instances with arbitrary z.
  3. Floating point: the closed-form ODE step, the primal <= c_j * dual inequality and the
     dual packing bound (load <= W_ep) on 160 random single epochs with ad hoc parameters.
  4. Floating point: an end-to-end simulation of the algorithm A_k for k in {2, 3, 4}
     (validity of every cover and an empirical mean below c(k) * OPT_k). For these k the
     bound c(k) exceeds k, so this block says nothing about sublinearity.
  5. Floating point: the recurrence value c_k + a_k is at most the closed form U(k) and
     beta_j <= 1/(4k^2 - 1) <= 1/(2k) for 2 <= k <= 500; closed-form checkpoints to 10^9.
  6. Floating point: the smallest k from which c_k + a_k < k, and from which U(k) < k,
     scanning 2 <= k <= 5000.

Standard library only. Deterministic (fixed seeds). Prints a summary and exits non-zero on
any failed check.
"""
from fractions import Fraction
import math
import random
import sys


def check(condition, message):
    """Explicit check that is not disabled by `python -O`."""
    if not condition:
        print(f"CHECK FAILED: {message}")
        sys.exit(1)


def opt_k_dp_exact(weights, k_max):
    """Exact OPT_j(a, b) for j = 1..k_max (newest-first dynamic program, Fraction arithmetic)."""
    n = len(weights)
    pref = [Fraction(0)] * (n + 1)
    for i, w in enumerate(weights):
        pref[i + 1] = pref[i] + w
    P = [None] * (k_max + 1)
    P[0] = [[None] * n for _ in range(n)]
    for j in range(1, k_max + 1):
        P_cur = [[Fraction(0)] * n for _ in range(n)]
        for l in range(n):
            for r in range(l, n):
                best = None
                for m in range(l, r + 1):
                    if j == 1 and m < r:
                        continue
                    left = P_cur[l][m - 1] if m > l else Fraction(0)
                    right = P[j - 1][m + 1][r] if m < r else Fraction(0)
                    val = left + (pref[m + 1] - pref[l]) + right
                    if best is None or val < best:
                        best = val
                P_cur[l][r] = best
        P[j] = P_cur
    return P, pref


def brute_force_opt_k_exact(weights, k):
    """Exact brute-force optimum over covers built by adding, in increasing mask order, sets that
    each cover a new item. The family contains every partition into at most k sets (hence every
    newest-first solution) but not every cover; equality with the optimum over all covers rests on
    the cited newest-first optimality theorem."""
    n = len(weights)

    def mask_wt(mask):
        s = Fraction(0)
        for i in range(n):
            if (mask >> i) & 1:
                s += weights[i]
        return s

    states = {frozenset(): Fraction(0)}
    for t in range(n):
        new_states = {}
        full = (1 << (t + 1)) - 1
        all_masks = list(range(1, full + 1))
        for prev_cover, prev_cost in states.items():
            def gen(idx, chosen, covered, add_cost):
                if covered == full:
                    key = frozenset(chosen)
                    tot = prev_cost + add_cost
                    if key not in new_states or tot < new_states[key]:
                        new_states[key] = tot
                    return
                if len(chosen) == k or idx == len(all_masks):
                    return
                m = all_masks[idx]
                gen(idx + 1, chosen, covered, add_cost)
                if (m & ~covered) != 0:
                    c = Fraction(0) if m in prev_cover else mask_wt(m)
                    gen(idx + 1, chosen + (m,), covered | m, add_cost + c)
            gen(0, (), 0, Fraction(0))
        states = new_states
    return min(states.values())


def opt_k_dp_float(weights, k_max):
    n = len(weights)
    pref = [0.0] * (n + 1)
    for i, w in enumerate(weights):
        pref[i + 1] = pref[i] + w
    INF = float("inf")
    P = [None] * (k_max + 1)
    P[0] = [[INF] * n for _ in range(n)]
    for j in range(1, k_max + 1):
        P_cur = [[0.0] * n for _ in range(n)]
        for l in range(n):
            for r in range(l, n):
                best = INF
                for m in range(l, r + 1):
                    if j == 1 and m < r:
                        continue
                    left = P_cur[l][m - 1] if m > l else 0.0
                    right = P[j - 1][m + 1][r] if m < r else 0.0
                    val = left + (pref[m + 1] - pref[l]) + right
                    if val < best:
                        best = val
                P_cur[l][r] = best
        P[j] = P_cur
    return P, pref


def exact_ode_step(Z_prev, g, e, t, W_ep, c_prev, gamma, beta):
    """Closed-form piecewise solution of ODE (1) on lambda in [0, 1] (binary64 with tolerances)."""
    scale = c_prev / (gamma * W_ep)
    z = 0.0
    lam = 0.0
    alpha_col = {a: 0.0 for a in range(e, t + 1)}
    a_min = e
    while a_min <= t and Z_prev[a_min] >= 1.0 - 1e-15:
        a_min += 1

    while lam < 1.0 - 1e-15 and z < 1.0 - 1e-15 and a_min <= t:
        z_target = min(1.0, 1.0 - Z_prev[a_min])
        P_coef = scale * sum(g[a] for a in range(a_min, t + 1))
        Q_coef = scale * sum(g[a] * (Z_prev[a] + beta) for a in range(a_min, t + 1))
        rem_lam = 1.0 - lam
        if P_coef <= 1e-30:
            for a in range(a_min, t + 1):
                alpha_col[a] += g[a] * rem_lam
            lam = 1.0
            break
        ratio = (z_target + Q_coef / P_coef) / (z + Q_coef / P_coef)
        dlam_hit = math.log(ratio) / P_coef if ratio > 1.0 else 0.0
        if dlam_hit <= rem_lam:
            for a in range(a_min, t + 1):
                alpha_col[a] += g[a] * dlam_hit
            lam += dlam_hit
            z = z_target
            while a_min <= t and Z_prev[a_min] + z >= 1.0 - 1e-14:
                a_min += 1
        else:
            for a in range(a_min, t + 1):
                alpha_col[a] += g[a] * rem_lam
            z = (z + Q_coef / P_coef) * math.exp(P_coef * rem_lam) - Q_coef / P_coef
            lam = 1.0
            break
    return min(1.0, z), alpha_col


def params_for_k(k):
    gamma = math.e + k / (math.log(k + 1.0) ** 3)
    C0 = 2.0 * gamma * math.log(2.0 * k)
    c = [0.0] * (k + 1)
    a = [0.0] * (k + 1)
    beta = [0.0] * (k + 1)
    c[1] = C0
    a[1] = 0.0
    for j in range(2, k + 1):
        beta[j] = 1.0 / (math.exp(c[j - 1] / gamma) - 1.0)
        c[j] = c[j - 1] * (1.0 + beta[j])
        a[j] = a[j - 1] + 1.0 / math.log(gamma)
    return gamma, C0, c, a, beta


def recurrence_value(k):
    """c_k + a_k from the parameter recurrence (without storing arrays)."""
    gamma = math.e + k / (math.log(k + 1.0) ** 3)
    c = 2.0 * gamma * math.log(2.0 * k)
    for _ in range(2, k + 1):
        c = c * (1.0 + 1.0 / (math.exp(c / gamma) - 1.0))
    return c + (k - 1.0) / math.log(gamma)


def closed_form_U(k):
    g = math.e + k / (math.log(k + 1.0) ** 3)
    return (4.0 * math.e * math.log(2.0 * k)
            + 4.0 * k * math.log(2.0 * k) / (math.log(k + 1.0) ** 3)
            + (k - 1.0) / math.log(g))


def block1_exact_fraction_lemmas():
    rng = random.Random(202601)
    bf_checks = 0
    for _ in range(20):
        ws = [Fraction(rng.choice([0, 1, 2, 5, 13]), rng.choice([1, 2, 3])) for _ in range(4)]
        P, _ = opt_k_dp_exact(ws, 3)
        for k in (1, 2, 3):
            bf = brute_force_opt_k_exact(ws, k)
            check(P[k][0][3] == bf, f"DP != brute force for {ws}, k={k}: {P[k][0][3]} vs {bf}")
            bf_checks += 1

    qi_checks = 0
    for trial in range(60):
        n = 9
        if trial % 3 == 0:
            ws = [Fraction(rng.choice([0, 0, 1, 3, 10, 100]), 1) for _ in range(n)]
        elif trial % 3 == 1:
            ws = [Fraction(rng.randint(0, 50), rng.randint(1, 7)) for _ in range(n)]
        else:
            ws = [Fraction(10 ** rng.randint(0, 4), 1) if rng.random() > 0.35 else Fraction(0) for _ in range(n)]
        P, _ = opt_k_dp_exact(ws, 4)
        for j in range(1, 5):
            Pj = P[j]
            for a1 in range(n):
                for a2 in range(a1, n):
                    for t1 in range(n):
                        for t2 in range(t1, n):
                            v12 = Pj[a1][t2] if a1 <= t2 else Fraction(0)
                            v21 = Pj[a2][t1] if a2 <= t1 else Fraction(0)
                            v11 = Pj[a1][t1] if a1 <= t1 else Fraction(0)
                            v22 = Pj[a2][t2] if a2 <= t2 else Fraction(0)
                            check(v12 + v21 >= v11 + v22,
                                  f"quadrangle violation j={j}, ({a1},{a2},{t1},{t2})")
                            qi_checks += 1
    return bf_checks, qi_checks


def block2_phase_decomposition_identity():
    """Lemma 4 identity, integrating over the breakpoints of theta in [0, 1) (floating point)."""
    rng = random.Random(202602)
    max_err = 0.0
    checks = 0
    for j in (2, 3, 4):
        for _ in range(25):
            n = 11
            ws = [0.0 if rng.random() < 0.3 else 10.0 ** rng.uniform(-1, 3) for _ in range(n)]
            ws[0] = 500.0
            P, pref = opt_k_dp_float(ws, j)
            Pprev = P[j - 1]
            c_prev = 1.7 * j
            z = [1.0] + [rng.uniform(0.0, 1.0) for _ in range(n - 1)]
            M = [0.0] * (n + 1)
            for t in range(1, n):
                M[t] = M[t - 1] + z[t]

            bps = {0.0, 1.0}
            for t in range(1, n):
                f = M[t] - math.floor(M[t])
                if 1e-13 < f < 1.0 - 1e-13:
                    bps.add(f)
            bps = sorted(bps)
            clean = [bps[0]]
            for x in bps[1:]:
                if x - clean[-1] > 1e-13:
                    clean.append(x)
            if clean[-1] < 1.0:
                clean.append(1.0)

            exp_exact = 0.0
            for idx in range(len(clean) - 1):
                a_bp, b_bp = clean[idx], clean[idx + 1]
                theta = 0.5 * (a_bp + b_bp)
                prob = b_bp - a_bp
                merges = [t for t in range(1, n) if math.floor(M[t] - theta) > math.floor(M[t - 1] - theta)]
                mset = set(merges)
                cost_theta = sum(pref[t + 1] for t in merges)
                t = 1
                while t < n:
                    if t in mset:
                        t += 1
                        continue
                    p_start = t
                    while t < n and t not in mset:
                        t += 1
                    p_end = t - 1
                    cost_theta += c_prev * Pprev[p_start][p_end]
                exp_exact += prob * cost_theta

            rhs = 0.0
            for t in range(1, n):
                rhs += pref[t + 1] * z[t]
                Delta = [0.0] * (t + 2)
                for a in range(1, t + 1):
                    Delta[a] = Pprev[a][t] - (Pprev[a][t - 1] if a <= t - 1 else 0.0)
                for a in range(1, t + 1):
                    g_at = Delta[a] - Delta[a + 1]
                    Z_at = M[t] - M[a - 1]
                    rhs += c_prev * max(0.0, 1.0 - Z_at) * g_at
            err = abs(exp_exact - rhs) / max(1.0, rhs)
            max_err = max(max_err, err)
            check(err < 1e-11, f"Lemma 4 mismatch: integrated={exp_exact}, closed form={rhs}")
            checks += 1
    return checks, max_err


def block3_ode_and_dual_feasibility():
    """Lemmas 3 and 5 on 160 random single epochs (floating point, ad hoc parameters)."""
    rng = random.Random(202603)
    checks = 0
    max_load = 0.0
    max_pd_ratio = 0.0
    for k, c_prev, gamma in [(2, 1.0, 2.0), (3, 3.0, 2.0), (4, 6.0, 2.5), (5, 10.0, 3.0)]:
        beta = 1.0 / (math.exp(c_prev / gamma) - 1.0)
        c_tilde = c_prev * (1.0 + beta)
        for _ in range(40):
            n = 13 if k <= 3 else 10
            W0 = 1000.0
            raw = [0.0 if rng.random() < 0.45 else 10.0 ** rng.uniform(-2, 3) for _ in range(n - 1)]
            s_raw = sum(raw)
            if s_raw > 0.0:
                scale = rng.uniform(0.01, 0.99) * (gamma - 1.0) * W0 / s_raw
                raw = [x * scale for x in raw]
            ws = [W0] + raw
            P, pref = opt_k_dp_float(ws, k)
            Pprev = P[k - 1]
            Z_prev = {0: 1.0}
            alpha = {}
            primal = 0.0
            dual = 0.0
            for t in range(1, n):
                Z_prev[t] = 0.0
                Delta = [0.0] * (t + 2)
                for a in range(1, t + 1):
                    Delta[a] = Pprev[a][t] - (Pprev[a][t - 1] if a <= t - 1 else 0.0)
                g = {a: max(0.0, Delta[a] - Delta[a + 1]) for a in range(1, t + 1)}
                zt, acol = exact_ode_step(Z_prev, g, 1, t, W0, c_prev, gamma, beta)
                for a in range(1, t + 1):
                    Z_prev[a] = min(1.0, Z_prev[a] + zt)
                    alpha[(a, t)] = acol[a]
                    dual += acol[a]
                Wt = pref[t + 1]
                primal += Wt * zt + c_prev * sum(g[a] * max(0.0, 1.0 - Z_prev[a]) for a in range(1, t + 1))

            check(primal <= c_tilde * dual + 1e-9, "primal > c_j * dual")
            if dual > 1e-12:
                max_pd_ratio = max(max_pd_ratio, (primal / dual) / c_tilde)
            for s in range(1, n):
                lhs = sum(alpha[(a, t)] for a in range(1, s + 1) for t in range(s, n))
                load = lhs / W0
                max_load = max(max_load, load)
                check(load <= 1.0 + 1e-11, f"dual packing violated: load {load} at s={s}")
            opt_ep = P[k][0][n - 1] - ws[0]
            check(dual <= opt_ep + 1e-9, f"dual {dual} exceeds standalone epoch optimum {opt_ep}")
            checks += 1
    return checks, max_load, max_pd_ratio


class RecursiveAlgorithmAj:
    """Floating-point simulation of A_j producing covers O_t as sets of index intervals."""
    def __init__(self, j, gamma, c_arr, beta_arr, rng):
        self.j = j
        self.gamma = gamma
        self.c_arr = c_arr
        self.beta_arr = beta_arr
        self.rng = rng
        self.weights = []
        self.t = 0
        self.started = False
        self.phi = rng.random() if j >= 2 else 0.0
        self.W_prev = 0.0
        self.W_ep = 0.0
        self.e = 0
        self.theta = 0.0
        self.M = 0.0
        self.Z_prev = {}
        self.last_merge = -1
        self.sub = None
        self.ep_weights = []

    def step(self, w):
        idx = self.t
        self.weights.append(w)
        self.t += 1
        W_cur = self.W_prev + w

        if self.j == 1:
            self.W_prev = W_cur
            return frozenset({(0, idx)})

        if not self.started:
            self.W_prev = W_cur
            if W_cur <= 0.0:
                return frozenset({(0, idx)})
            self.started = True
            self.W_ep = W_cur
            self.e = idx + 1
            self.theta = self.rng.random()
            self.M = 0.0
            self.Z_prev = {}
            self.last_merge = idx
            self.sub = None
            self.ep_weights = []
            return frozenset({(0, idx)})

        crossed = (
            math.floor(math.log(W_cur) / math.log(self.gamma) - self.phi)
            > math.floor(math.log(self.W_prev) / math.log(self.gamma) - self.phi)
        )
        self.W_prev = W_cur
        if crossed:
            self.W_ep = W_cur
            self.e = idx + 1
            self.theta = self.rng.random()
            self.M = 0.0
            self.Z_prev = {}
            self.last_merge = idx
            self.sub = None
            self.ep_weights = []
            return frozenset({(0, idx)})

        self.ep_weights.append(w)
        m_len = len(self.ep_weights)
        P_sub, _ = opt_k_dp_float(self.ep_weights, self.j - 1)
        Pprev = P_sub[self.j - 1]
        loc_t = m_len - 1
        Delta = [0.0] * (m_len + 1)
        for loc_a in range(m_len):
            p_at = Pprev[loc_a][loc_t]
            p_at1 = Pprev[loc_a][loc_t - 1] if loc_a <= loc_t - 1 else 0.0
            Delta[loc_a] = p_at - p_at1
        g = {self.e + loc_a: max(0.0, Delta[loc_a] - Delta[loc_a + 1]) for loc_a in range(m_len)}
        self.Z_prev[idx] = 0.0

        zt, _ = exact_ode_step(
            self.Z_prev, g, self.e, idx, self.W_ep,
            self.c_arr[self.j - 1], self.gamma, self.beta_arr[self.j],
        )
        M_new = self.M + zt
        full_merge = math.floor(M_new - self.theta) > math.floor(self.M - self.theta)
        self.M = M_new
        for a in range(self.e, idx + 1):
            self.Z_prev[a] = min(1.0, self.Z_prev[a] + zt)

        if full_merge:
            self.last_merge = idx
            self.sub = None
            return frozenset({(0, idx)})

        if self.sub is None:
            self.sub = RecursiveAlgorithmAj(self.j - 1, self.gamma, self.c_arr, self.beta_arr, self.rng)
        sub_cover = self.sub.step(w)
        offset = self.last_merge + 1
        shifted = {(offset + l, offset + r) for (l, r) in sub_cover}
        shifted.add((0, self.last_merge))
        return frozenset(shifted)


def block4_end_to_end_simulation():
    rng = random.Random(202604)
    instances = {
        "leading_zeros": [0.0, 0.0, 5.0, 0.0, 1.0, 0.0, 0.0, 20.0, 0.0, 3.0],
        "equal_12": [1.0] * 12,
        "sep_growth": [1000.0, 100.0, 10.0, 0.0, 0.0, 10.0, 0.0, 0.0, 100.0, 10.0, 0.0, 0.0],
        "rapid_grow": [1.0, 0.5, 5.0, 0.0, 50.0, 0.0, 500.0, 20.0, 0.0, 5000.0],
        "mixed_rand": [0.0, 3.2, 0.0, 18.7, 0.4, 95.1, 0.0, 0.0, 12.3, 440.0, 1.1, 0.0],
    }
    total_steps_checked = 0
    max_emp_ratio = 0.0
    for k in (2, 3, 4):
        gamma, _, c_arr, a_arr, beta_arr = params_for_k(k)
        ck_bound = c_arr[k] + a_arr[k]
        for name, ws in instances.items():
            P, pref = opt_k_dp_float(ws, k)
            opt_k = P[k][0][len(ws) - 1]
            tot_cost = 0.0
            n_trials = 25
            for _ in range(n_trials):
                alg = RecursiveAlgorithmAj(k, gamma, c_arr, beta_arr, rng)
                prev_cover = frozenset()
                cost = 0.0
                for t, w in enumerate(ws):
                    cover = alg.step(w)
                    check(len(cover) <= k, f"more than k={k} components on {name}")
                    covered = set()
                    for (l, r) in cover:
                        check(0 <= l <= r <= t, f"invalid interval on {name}")
                        for i in range(l, r + 1):
                            covered.add(i)
                    check(covered == set(range(t + 1)), f"incomplete cover at t={t} on {name}")
                    for (l, r) in cover - prev_cover:
                        cost += pref[r + 1] - pref[l]
                    prev_cover = cover
                    total_steps_checked += 1
                tot_cost += cost
            emp_mean = tot_cost / n_trials
            max_emp_ratio = max(max_emp_ratio, emp_mean / opt_k)
            check(emp_mean <= ck_bound * opt_k + 1e-9, f"empirical mean above c(k)*OPT on k={k}, {name}")
    return total_steps_checked, max_emp_ratio


def block5_parameter_bounds():
    for k in range(2, 501):
        gamma, C0, c_arr, a_arr, beta_arr = params_for_k(k)
        check(gamma > math.e, f"gamma <= e at k={k}")
        check(C0 > 1.0, f"C0 <= 1 at k={k}")
        for j in range(2, k + 1):
            check(beta_arr[j] <= 1.0 / (4.0 * k * k - 1.0) + 1e-15, f"beta bound 1 at k={k}, j={j}")
            check(beta_arr[j] <= 1.0 / (2.0 * k) + 1e-15, f"beta bound 2 at k={k}, j={j}")
        check(c_arr[k] + a_arr[k] <= closed_form_U(k) + 1e-9, f"recurrence above closed form at k={k}")
    checkpoints = []
    for k in (2, 10, 100, 1000, 10000, 100000, 1000000, 1000000000):
        U_k = closed_form_U(k)
        checkpoints.append((k, U_k, U_k / k, U_k / (k / math.log(k))))
    check(checkpoints[-2][2] < 0.25, "U(10^6)/10^6 >= 0.25")
    check(checkpoints[-1][2] < 0.10, "U(10^9)/10^9 >= 0.10")
    return checkpoints


def block6_crossover(k_max=5000):
    rec_below = [k for k in range(2, k_max + 1) if recurrence_value(k) < k]
    closed_below = [k for k in range(2, k_max + 1) if closed_form_U(k) < k]
    rec_from = rec_below[0]
    closed_from = closed_below[0]
    check(rec_below == list(range(rec_from, k_max + 1)), "recurrence crossover not monotone")
    check(closed_below == list(range(closed_from, k_max + 1)), "closed-form crossover not monotone")
    rec_points = [(k, recurrence_value(k)) for k in (2, 10, 100, 1000, 10000, 100000, 1000000)]
    return rec_from, closed_from, k_max, rec_points


def main():
    bf_checks, qi_checks = block1_exact_fraction_lemmas()
    l4_checks, l4_err = block2_phase_decomposition_identity()
    ode_checks, max_load, max_pd = block3_ode_and_dual_feasibility()
    sim_steps, max_emp = block4_end_to_end_simulation()
    checkpoints = block5_parameter_bounds()
    rec_from, closed_from, k_max, rec_points = block6_crossover()

    lines = [
        "SUPPORTING REGRESSION CHECKS: randomized k-Component Dynamization (not a proof)",
        f"block1_exact_fraction_dp_vs_bruteforce_checks={bf_checks}",
        f"block1_exact_fraction_quadrangle_inequality_checks={qi_checks}",
        f"block2_random_shift_phase_decomp_checks={l4_checks}",
        f"block2_max_rel_error={l4_err:.3e}",
        f"block3_ode_dual_feasibility_checks={ode_checks}",
        f"block3_max_dual_load_over_W_ep={max_load:.9f}",
        f"block3_max_primal_over_cj_dual={max_pd:.9f}",
        f"block4_end_to_end_Ak_steps_verified={sim_steps}",
        f"block4_max_empirical_ratio={max_emp:.6f}",
        "block5_closed_form_checkpoints:",
    ]
    for k, uk, rk, norm in checkpoints:
        lines.append(f"  k={k}: U(k)={uk:.4f}, U(k)/k={rk:.6f}, U(k)/(k/ln k)={norm:.4f}")
    lines.append("block6_recurrence_values:")
    for k, v in rec_points:
        lines.append(f"  k={k}: c_k+a_k={v:.4f}, (c_k+a_k)/k={v / k:.6f}, (c_k+a_k)/(k/ln k)={v / (k / math.log(k)):.4f}")
    lines.append(f"block6_recurrence_below_k_for_all_k_from={rec_from}_to_{k_max}")
    lines.append(f"block6_closed_form_below_k_for_all_k_from={closed_from}_to_{k_max}")
    lines.append("ALL_CHECKS_PASSED=true")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
