#!/usr/bin/env python3
"""Deterministic numerical and symbolic verification for the compartmentwise
Spatially Coupled QGT proof (Exact IT Threshold in Polynomial Time).

Checks:
1. All parameter, threshold, and scaling-exponent inequalities across a dense grid of
   (theta, delta) in (0, 1) x (0, 1], including extreme corners.
2. Elementary MGF and RIP constant inequalities (Bernoulli MGF, Rademacher quadratic
   tail, epsilon-net union bound, IHT contraction factor).
3. Finite-n end-to-end simulation of the local binary-to-Rademacher transformation
   and Iterative Hard Thresholding (IHT) + nearest-integer rounding on sparse
   {-1, 0, +1} residual vectors.
"""

import math
import random


def verify_parameter_grid():
    thetas = [0.001, 0.01, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.95, 0.99, 0.999]
    deltas = [0.001, 0.01, 0.05, 0.1, 0.25, 0.5, 1.0]

    checks = 0
    for theta in thetas:
        for delta in deltas:
            gamma = delta / 4.0
            eps3 = delta / (4.0 + 2.0 * delta)
            eps2 = eps3 / 2.0
            eps1 = 0.75 * theta * eps3
            beta0 = 0.25 * theta * eps3
            eps0 = eps1 - theta * (eps3 - eps2)
            eta = (gamma ** 2) / (4.0 * (1.0 + gamma)) * (1.0 - theta)
            r = math.ceil(6.0 / eta)
            alpha = (2.0 + gamma) / (2.0 * (1.0 + gamma))
            zeta = 0.05 * (gamma ** 2) / (16.0 * ((1.0 + gamma) ** 2))

            # 1. Exact algebraic identities
            lhs_couple = (1.0 + delta / 2.0) * (1.0 - eps3)
            assert abs(lhs_couple - (1.0 + gamma)) < 1e-14, (theta, delta, lhs_couple, 1 + gamma)
            assert abs(eps0 - beta0) < 1e-15
            assert abs((theta * eps3 - eps1) - beta0) < 1e-15
            assert beta0 > 0.0
            assert 0.5 < alpha < 1.0

            # 2. Tail exponents for FP and FN
            fp_exp = (alpha ** 2) * (1.0 + gamma) * (1.0 - theta)
            fn_exp = ((1.0 - alpha) ** 2) * (1.0 + gamma) * (1.0 - theta)
            assert abs(fp_exp - ((1.0 - theta) + eta)) < 1e-14
            assert abs(fn_exp - eta) < 1e-14

            # 3. Shifted tail exponents with slack 2*zeta
            assert alpha - 2.0 * zeta > 0.0
            assert (1.0 - alpha) - 2.0 * zeta > 0.0
            fp_shifted = ((alpha - 2.0 * zeta) ** 2) * (1.0 + gamma) * (1.0 - theta)
            fn_shifted = (((1.0 - alpha) - 2.0 * zeta) ** 2) * (1.0 + gamma) * (1.0 - theta)
            assert fp_shifted >= (1.0 - theta) + 0.95 * eta - 1e-15, (theta, delta, fp_shifted, (1 - theta) + 0.95 * eta)
            assert fn_shifted >= 0.95 * eta - 1e-15, (theta, delta, fn_shifted, 0.95 * eta)

            # 4. Moment order r and RIP lower bound r*(1-theta)
            assert 0.5 * eta * r >= 3.0 - 1e-15
            assert r * (1.0 - theta) >= 384.0 - 1e-12, (theta, delta, r * (1.0 - theta))

            # 5. Scaling exponents (powers of n)
            exp_ell = theta * (1.0 - eps2)
            exp_s = theta * (1.0 - eps3)
            exp_n_over_ell = 1.0 - exp_ell
            exp_k_over_ell = theta - exp_ell  # = theta * eps2 = 2 * beta0
            exp_d0 = 1.0 - eps1 - exp_s       # = (1 - theta) + beta0
            exp_p0 = exp_d0 - exp_n_over_ell  # = -eps0 = -beta0
            exp_mu_priv = theta + exp_d0 - 1.0  # = beta0
            exp_mu_sh = exp_mu_priv + exp_p0    # = 0
            exp_block2 = exp_ell
            exp_block3_branch1 = exp_ell
            exp_block3_branch2 = theta - 0.4 * eta

            assert 0.0 < exp_s < exp_ell < theta
            assert exp_k_over_ell > 0.0
            assert exp_d0 > 0.0
            assert exp_p0 < 0.0
            assert abs(exp_p0 + beta0) < 1e-15
            assert abs(exp_mu_priv - beta0) < 1e-15
            assert abs(exp_mu_sh) < 1e-15
            assert exp_block2 < theta
            assert exp_block3_branch1 < theta
            assert exp_block3_branch2 < theta

            checks += 1

    print(f"[PASS] Parameter & exponent grid verification: {checks} (theta, delta) pairs checked.")


def verify_mgf_and_rip_inequalities():
    # 1. Bernoulli MGF bound: ln(1 + p*(exp(lam) - 1)) - lam*p <= 0.5 * lam^2 * p * (1 + |lam|)
    #    for all p in [0, 1] and lam in [-1, 1]
    max_violation = -1.0
    for i in range(101):
        p = i / 100.0
        for j in range(-200, 201):
            lam = j / 200.0
            if p == 1.0 and lam < 0:
                lhs = 0.0
            else:
                lhs = math.log(1.0 + p * (math.exp(lam) - 1.0)) - lam * p
            rhs = 0.5 * (lam ** 2) * p * (1.0 + abs(lam))
            viol = lhs - rhs
            if viol > max_violation:
                max_violation = viol
            assert viol <= 1e-15, (p, lam, lhs, rhs)

    # 2. Upper-tail Rademacher quadratic bound: eps - ln(1+eps) >= eps^2 / 3 for eps in (0, 0.5]
    for j in range(1, 501):
        eps = j / 1000.0
        lhs = eps - math.log(1.0 + eps)
        rhs = (eps ** 2) / 3.0
        assert lhs >= rhs - 1e-15, (eps, lhs, rhs)

    # 3. Lower-tail inequality: exp(-u) <= 1 - u + 0.5*u^2 for u >= 0
    for j in range(0, 1001):
        u = j / 100.0
        assert math.exp(-u) <= 1.0 - u + 0.5 * (u ** 2) + 1e-15

    # 4. RIP constant algebra: tau = 1/4, delta_RIP = 1/4, eps = delta_RIP/2 = 1/8
    tau = 0.25
    delta_rip = 0.25
    eps = delta_rip / 2.0
    assert abs(1.0 - 2.0 * tau - 0.5) < 1e-15
    assert abs(eps / (1.0 - 2.0 * tau) - delta_rip) < 1e-15
    assert abs(2.0 * delta_rip - 0.5) < 1e-15  # IHT contraction factor <= 1/2
    net_factor = 1.0 + 2.0 / tau  # = 9
    assert abs(net_factor - 9.0) < 1e-15
    assert math.log(net_factor) < 3.0  # ln(9) = 2.1972 < 3
    denom = 6.0 / (eps ** 2)  # = 384
    assert abs(denom - 384.0) < 1e-15
    c_rip = 5 * int(round(denom))  # = 1920
    assert c_rip == 1920
    assert c_rip / denom - (1.0 + math.log(net_factor)) >= 1.0

    print(f"[PASS] Elementary MGF & RIP constant inequalities verified (max MGF slack={max_violation:.2e}, C_RIP={c_rip}).")


def hard_threshold(u, s):
    """Keep the s entries of largest magnitude (ties broken by smallest index)."""
    n = len(u)
    if s >= n:
        return list(u)
    idx = sorted(range(n), key=lambda j: (-abs(u[j]), j))[:s]
    out = [0.0] * n
    for j in idx:
        out[j] = u[j]
    return out


def matvec(M, x):
    return [sum(row[j] * x[j] for j in range(len(x))) for row in M]


def matTvec(M, y):
    m = len(M)
    n = len(M[0])
    out = [0.0] * n
    for a in range(m):
        ya = y[a]
        row = M[a]
        for j in range(n):
            out[j] += row[j] * ya
    return out


def simulate_local_cleanup():
    """End-to-end simulation of local (binary pools + compartment count -> Rademacher
    linear system -> IHT + nearest-integer rounding) on sparse {-1, 0, +1} residuals."""
    rng = random.Random(20261226)
    configs = [
        # (n_i, k_i, s_err_true, e_max, m_clean, trials)
        (120, 15, 3, 4, 160, 20),
        (200, 25, 5, 6, 260, 20),
        (300, 30, 6, 8, 360, 15),
    ]

    total_trials = 0
    for n_i, k_i, s_err, e_max, m_clean, trials in configs:
        T = math.ceil(math.log2(4.0 * math.sqrt(n_i)))
        for trial in range(trials):
            sigma_i = [0] * n_i
            for idx in rng.sample(range(n_i), k_i):
                sigma_i[idx] = 1

            sigma0_i = list(sigma_i)
            for idx in rng.sample(range(n_i), s_err):
                sigma0_i[idx] = 1 - sigma0_i[idx]
            r_true = [sigma_i[j] - sigma0_i[j] for j in range(n_i)]

            cnt_i = sum(sigma_i)
            B_i = [[rng.randint(0, 1) for _ in range(n_i)] for _ in range(m_clean)]
            y_clean = matvec(B_i, sigma_i)

            R_i = [[2 * B_i[a][j] - 1 for j in range(n_i)] for a in range(m_clean)]
            B_sigma0 = matvec(B_i, sigma0_i)
            cnt_diff = cnt_i - sum(sigma0_i)
            z_i = [2 * (y_clean[a] - B_sigma0[a]) - cnt_diff for a in range(m_clean)]

            R_rtrue = matvec(R_i, r_true)
            assert z_i == R_rtrue, "Algebraic identity z_i = R_i r_i failed!"

            x = [0.0] * n_i
            inv_m = 1.0 / m_clean
            for _ in range(T):
                Rx = matvec(R_i, x)
                resid = [z_i[a] - Rx[a] for a in range(m_clean)]
                grad = matTvec(R_i, resid)
                u = [x[j] + inv_m * grad[j] for j in range(n_i)]
                x = hard_threshold(u, e_max)

            r_hat = [int(round(val)) for val in x]
            sigma_hat = [sigma0_i[j] + r_hat[j] for j in range(n_i)]
            assert r_hat == r_true, f"IHT failed on config {(n_i, e_max, m_clean)} trial {trial}"
            assert sigma_hat == sigma_i
            total_trials += 1

    print(f"[PASS] local binary-to-Rademacher IHT simulation: {total_trials}/{total_trials} exact recoveries.")


if __name__ == "__main__":
    verify_parameter_grid()
    verify_mgf_and_rip_inequalities()
    simulate_local_cleanup()
    print("ALL VERIFICATION CHECKS PASSED.")
