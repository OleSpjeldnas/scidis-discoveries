from fractions import Fraction
def verify_exact_algebraic_identities() -> dict:
    F = Fraction
    results: dict[str, object] = {}

    # 1A. Lemma 2.1(1)-(3), Sub-region 1c-i identity, and Regime-2 exact energy identity:
    ec_cases = [
        (F(1, 2), F(1), F(3, 5), F(7)),
        (F(1), F(2), F(-5, 3), F(11)),
        (F(3), F(-3), F(7, 2), F(-5)),
        (F(2, 5), F(5), F(0), F(13)),
    ]
    for s_a, k, xi, l in ec_cases:
        a = s_a * s_a
        f = k * k + xi * xi
        p = f + l * l
        z = 2 * k * k * p + a * f * f

        # (1) Shift cancellation:
        xi_lhs = (s_a * f / p + 2 * k * k * l * l / (s_a * p * f)) * (s_a / l) - 2 * k * k * l / (p * f)
        assert xi_lhs == a * f / (p * l), "Shift cancellation failed"

        # (2) Exact T_EC, T_EC^{-1}, det(T_EC) = a^{3/2}/(kf), M_C, tr(M_C) = -p'/p, F_Xi:
        T = [
            [2 * xi * s_a / f, -(xi * xi - k * k) * a / (k * f)],
            [-s_a / f, xi * a / (k * f)],
        ]
        dT = [
            [
                2 * s_a * (f - 2 * xi * xi) / (f * f),
                -(a / k) * (2 * xi * f - (xi * xi - k * k) * 2 * xi) / (f * f),
            ],
            [
                2 * xi * s_a / (f * f),
                (a / k) * (f - 2 * xi * xi) / (f * f),
            ],
        ]
        Tinv = [
            [xi / s_a, (xi * xi - k * k) / s_a],
            [k / a, 2 * k * xi / a],
        ]
        for i in range(2):
            for j in range(2):
                assert sum(T[i][r] * Tinv[r][j] for r in range(2)) == (F(1) if i == j else F(0))
        assert T[0][0] * T[1][1] - T[0][1] * T[1][0] == a * s_a / (k * f)

        L_hom = [
            [F(0), -s_a],
            [s_a * f / p + 2 * k * k * l * l / (s_a * p * f), -2 * k * xi * l * l / (p * f)],
        ]
        A_tmp = [[(-k) * dT[i][j] + sum(T[i][r] * L_hom[r][j] for r in range(2)) for j in range(2)] for i in range(2)]
        M_C = [[sum(A_tmp[i][r] * Tinv[r][j] for r in range(2)) for j in range(2)] for i in range(2)]
        M_C_expected = [
            [a * xi * (k * k - xi * xi) / (k * p), (k * k - xi * xi) * (2 * k * k - a * (k * k - xi * xi)) / (k * p)],
            [a * xi * xi / (k * p), xi * (2 * k * k - a * (k * k - xi * xi)) / (k * p)],
        ]
        for i in range(2):
            for j in range(2):
                assert M_C[i][j] == M_C_expected[i][j]
        assert M_C[0][0] + M_C[1][1] == 2 * k * xi / p

        assert T[0][1] * (a * f / (p * l)) == a * a * (k * k - xi * xi) / (k * l * p)
        assert T[1][1] * (a * f / (p * l)) == a * a * xi / (k * l * p)

        # (3) Exact 1/f-cancellation in velocity recovery (2.5):
        Psi_t, U3, Xi_im = F(7, 3), F(-11, 5), F(13, 7)
        Psi = Psi_t - s_a / l * Xi_im
        U1_biot = -k * l / f * U3 - xi * l / (s_a * f) * Psi - xi / f * Xi_im
        U2_biot = -xi * l / f * U3 + k * l / (s_a * f) * Psi + k / f * Xi_im
        C1 = T[0][0] * Psi_t + T[0][1] * U3
        C2 = T[1][0] * Psi_t + T[1][1] * U3
        assert U1_biot == -(l / a) * (C1 + xi * C2)
        assert U2_biot == -(k * l / a) * C2

        # (4) Sub-region 1c-i exact algebraic identity and s_raw positive numerator identity:
        # 3/f - 1/p - (2k^2 + 2af)/z == 1/f - 1/p + 2k^2(f + 2l^2)/(fz)
        lhs_1c = F(3) / f - F(1) / p - (2 * k * k + 2 * a * f) / z
        rhs_1c = F(1) / f - F(1) / p + 2 * k * k * (f + 2 * l * l) / (f * z)
        assert lhs_1c == rhs_1c
        # s_raw numerator identity: (3/f - 1/p - (2k^2 + 2af)/z)*f*p*z == 2k^2 p(f + 3l^2) + a l^2 f^2
        assert lhs_1c * f * p * z == 2 * k * k * p * (f + 3 * l * l) + a * l * l * f * f

        # (5) Regime-2 exact s_{1/2} = 2(a_{1/2}'/a_{1/2})/omega algebraic identity & |s_{1/2}| <= sqrt(2):
        # 2z - f(2k^2 + 2af) == 2k^2(p + l^2), and l^2 z + 2k^2 p^2 - a l^2 f^2 == 2k^2 p(p + l^2)
        num_s12 = l * l * z + 2 * k * k * p * p - a * l * l * f * f
        assert num_s12 == 2 * k * k * p * (p + l * l)
        assert 2 * z - f * (2 * k * k + 2 * a * f) == 2 * k * k * (p + l * l)
        assert -2 * p * z <= num_s12 <= 2 * p * z
        assert L_hom[1][0] == z / (s_a * p * f) - 2 * k * k / (s_a * p)
        # Verify lambda=1/2 logarithmic derivative sum: (a_{1/2}'/a_{1/2} + b_{1/2}'/b_{1/2}) / f' == l^2 / (2 p f)
        log_sum_coeff = F(1, 2) / f - F(1, 2) / p
        assert log_sum_coeff == l * l / (2 * p * f)
        # Verify lambda=1 logarithmic derivative sum: (a_1'/a_1 + b_1'/b_1) / f' == l^2 / (p f)
        log_sum_lam1 = F(1) / f - F(1) / p
        assert log_sum_lam1 == l * l / (p * f)

    results["lemma_2_1_and_prop_2_4_identities_exact_cases"] = len(ec_cases)

    # 1B. Shifted-channel identity (3.0):
    for s_a, k, xi, l in ec_cases:
        A1_r, A1_i = F(3, 7), F(-5, 11)
        A2_r, A2_i = F(-2, 3), F(7, 5)
        N1_r, N1_i = F(11, 13), F(1, 2)
        N3_r = -k * A2_i + xi * A1_i + (l / s_a) * N1_i
        N3_i = k * A2_r - xi * A1_r - (l / s_a) * N1_r
        lhs_r = N1_r + (s_a / l) * N3_i
        lhs_i = N1_i - (s_a / l) * N3_r
        assert (lhs_r, lhs_i) == ((s_a / l) * (k * A2_r - xi * A1_r), (s_a / l) * (k * A2_i - xi * A1_i))
    results["eq_3_0_shifted_channel_exact"] = True

    # 1C. Exact Duhamel kernel derivation & time-IBP identities (4.9)-(4.11) over Q:
    # For rational (s_a, eta, l, r) on Pythagorean triples (eta, l, r) with eta^2 + l^2 = r^2:
    #   U2 = -(i l / (2 r)) (J_+ + J_-), and dt U1 = -U2 + ... = +(i l / (2 r)) (J_+ + J_-) + ...
    #   Inner oscillatory integral for J_sigma forcing:
    #     (i l / (2 r)) * int_tau^t exp(-i*sigma*w0*(t' - tau)) dt'
    #     = (i l / (2 r)) * [ (1 - exp(-i*sigma*w0*(t - tau))) / (i*sigma*w0) ]
    #   Check exact rational prefactor (i l / (2 r)) / (i*sigma*w0) == sigma*l / (2*s_a*eta),
    #   and exact derivative prefactor -d/dtau K_sigma coeff:
    #     -(sigma*l / (2*s_a*eta)) * (-i*sigma*w0) == i*l / (2*r)  (exact 1/eta and 1/s_a cancellation!).
    pythag_cases = [
        (F(1, 2), F(3), F(4), F(5)),
        (F(2), F(-5), F(12), F(13)),
        (F(3, 7), F(8), F(-15), F(17)),
    ]
    for s_a, eta, l, r in pythag_cases:
        assert eta * eta + l * l == r * r
        w0 = s_a * eta / r
        for sigma in [F(1), F(-1)]:
            # Exact prefactor of K_sigma(t, tau, eta, l) = coeff_K * (1 - exp(-i*sigma*w0*(t-tau))):
            coeff_K = (l / (2 * r)) / (sigma * w0)
            assert coeff_K == sigma * l / (2 * s_a * eta), "Duhamel kernel (4.10) prefactor mismatch"
            # At tau = t, 1 - exp(0) = 0 => K_sigma(t, t) == 0.
            # Derivative: d/dtau [1 - exp(-i*sigma*w0*(t-tau))] = -i*sigma*w0 * exp(-i*sigma*w0*(t-tau))
            # So -d/dtau K_sigma = coeff_K * (+i*sigma*w0) * exp(-i*sigma*w0*(t-tau)); check imaginary part:
            deriv_im = coeff_K * sigma * w0
            assert deriv_im == l / (2 * r), "Kernel derivative (4.11) mismatch"
    results["eqs_4_9_to_4_11_duhamel_kernel_exact_cases"] = len(pythag_cases) * 2

    # 1D. Ertel PV nonlinearity identity (3.14) on arbitrary exact rational jets with div_L U = 0:
    def check_ertel_jet(seed_scale: Fraction, flip_sign: bool = False) -> Fraction:
        s_a = F(3, 2)
        U = [F(2, 3) * seed_scale, F(-5, 7) * seed_scale, F(11, 5) * seed_scale]
        dU = [[F(0)] * 3 for _ in range(3)]
        dU[1][1] = F(3, 4) * seed_scale
        dU[2][2] = F(-7, 6) * seed_scale
        dU[0][0] = -(dU[1][1] + dU[2][2])
        dU[0][1], dU[0][2] = F(5, 3), F(-2, 9)
        dU[1][0], dU[1][2] = F(-4, 5), F(7, 8)
        dU[2][0], dU[2][1] = F(11, 7), F(-3, 5)
        dP = [F(1, 3), F(-2, 5), F(7, 4)]

        ddU = [[[F(0)] * 3 for _ in range(3)] for _ in range(3)]
        for c in [1, 2]:
            for i in range(3):
                for j in range(i, 3):
                    val = F((i + 2) * (j + 3) * (c + 1), 13) * (F(-1) if (i + j + c) % 2 else F(1))
                    ddU[i][j][c] = val
                    ddU[j][i][c] = val
        ddU[1][1][0] = F(5, 11)
        ddU[1][2][0] = ddU[2][1][0] = F(-3, 7)
        ddU[2][2][0] = F(9, 13)
        for m in range(3):
            v = -(ddU[m][1][1] + ddU[m][2][2])
            ddU[m][0][0] = v
            ddU[0][m][0] = v
        ddP = [[F((i + 1) * (j + 1), 17) * (F(-1) if (i + j) % 2 else F(1)) for j in range(3)] for i in range(3)]

        def d_adv(m: int, dF: list[Fraction], ddF: list[list[Fraction]]) -> Fraction:
            return sum(dU[m][j] * dF[j] + U[j] * ddF[m][j] for j in range(3))

        dU1 = [dU[j][0] for j in range(3)]
        dU2 = [dU[j][1] for j in range(3)]
        ddU1 = [[ddU[i][j][0] for j in range(3)] for i in range(3)]
        ddU2 = [[ddU[i][j][1] for j in range(3)] for i in range(3)]
        N3_raw = d_adv(0, dU2, ddU2) - d_adv(1, dU1, ddU1) - (F(1) / s_a) * d_adv(2, dP, ddP)

        Xi = dU[0][1] - dU[1][0] - (F(1) / s_a) * dP[2]
        dXi = [ddU[j][0][1] - ddU[j][1][0] - (F(1) / s_a) * ddP[j][2] for j in range(3)]
        adv_Xi = sum(U[j] * dXi[j] for j in range(3))
        sign_coeff = F(-2) if flip_sign else F(2)
        N3_ertel = (
            adv_Xi
            - dU[2][2] * Xi
            + dU[0][2] * dU[2][1]
            - dU[1][2] * dU[2][0]
            - (F(1) / s_a) * (dU[2][0] * dP[0] + dU[2][1] * dP[1] + sign_coeff * dU[2][2] * dP[2])
        )
        return N3_raw - N3_ertel

    assert check_ertel_jet(F(1)) == 0
    assert check_ertel_jet(F(7, 3)) == 0
    neg_ertel = check_ertel_jet(F(1), flip_sign=True)
    assert neg_ertel != 0
    results["eq_3_14_ertel_pv_exact"] = True
    results["negative_control_ertel_nonzero_residual"] = str(neg_ertel)

    # 1E. Lemma 4.2: Exact pointwise 2D Boussinesq identities (4.4) and (4.5):
    def check_boussinesq_2d_jet(
        seed: Fraction, flip_44: bool = False, flip_45: bool = False
    ) -> tuple[Fraction, Fraction]:
        s_a, nu = F(5, 3), F(1, 100)
        U2, U3, Psi = F(7, 4) * seed, F(-3, 5) * seed, F(11, 7) * seed
        dyU2, dzU2 = F(2, 3), F(-5, 7)
        dyU3, dzU3 = F(13, 11), -dyU2
        dyP, dzP = F(-4, 9), F(8, 5)
        dyyU2, dyzU2, dzzU2 = F(3, 5), F(-2, 7), F(4, 11)
        dyyU3 = F(-7, 13)
        dyOmega = dyzU2 - dyyU3
        dzOmega = dzzU2 - (-dyyU2)
        F_omega_neq = F(3, 17)
        FP_neq = F(-5, 19)
        Omega = dzU2 - dyU3

        H_Omega = -s_a * dyP - (U2 * dyOmega + U3 * dzOmega) - F_omega_neq
        H_Psi = -s_a * U3 - (U2 * dyP + U3 * dzP) - FP_neq
        H_OP = Psi * H_Omega + Omega * H_Psi - 2 * nu * (dyOmega * dyP + dzOmega * dzP)

        eq44_lhs = -(dzU2 * U3 + U2 * dzU3)
        sign_u3 = F(1) if flip_44 else F(-1)
        eq44_rhs = (
            (F(1) / s_a) * H_OP
            + Psi * dyP + U2 * dyU2 + sign_u3 * U3 * dyU3
            + (F(1) / s_a) * (U2 * (dyOmega * Psi + Omega * dyP) + U3 * (dzOmega * Psi + Omega * dzP))
            + (2 * nu / s_a) * (dyOmega * dyP + dzOmega * dzP)
            + (F(1) / s_a) * (Psi * F_omega_neq + Omega * FP_neq)
        )

        H_P2 = 2 * Psi * H_Psi - 2 * nu * (dyP * dyP + dzP * dzP)
        eq45_lhs = -U3 * Psi
        sign_nu45 = F(-1) if flip_45 else F(1)
        eq45_rhs = (
            (F(1) / (2 * s_a)) * H_P2
            + sign_nu45 * (nu / s_a) * (dyP * dyP + dzP * dzP)
            + (F(1) / s_a) * Psi * (U2 * dyP + U3 * dzP + FP_neq)
        )
        return (eq44_lhs - eq44_rhs, eq45_lhs - eq45_rhs)

    for sd in [F(1), F(-3, 5)]:
        r44, r45 = check_boussinesq_2d_jet(sd, flip_44=False, flip_45=False)
        assert r44 == 0 and r45 == 0
    neg44, _ = check_boussinesq_2d_jet(F(1), flip_44=True, flip_45=False)
    _, neg45 = check_boussinesq_2d_jet(F(1), flip_44=False, flip_45=True)
    assert neg44 != 0
    assert neg45 != 0
    results["lemma_4_2_boussinesq_identities_exact"] = True
    results["negative_control_boussinesq_44_nonzero_residual"] = str(neg44)
    results["negative_control_boussinesq_45_nonzero_residual"] = str(neg45)

    # 1E-bis. Exact rational witness checks for rank-<=1 face, Prop 2.4 Region 1b residual,
    # eq. (2.25) & Corollary 2.5 budget, and eq. (3.2) blended weight C_bl(alpha):
    # (a) M_C rank-zero face at alpha=2, k=l=1, xi=0:
    a0, k0, l0, xi0 = F(2), F(1), F(1), F(0)
    p0 = k0 * k0 + xi0 * xi0 + l0 * l0
    MC_face = [
        [a0 * xi0 * (k0 * k0 - xi0 * xi0) / (k0 * p0), (k0 * k0 - xi0 * xi0) * (2 * k0 * k0 - a0 * (k0 * k0 - xi0 * xi0)) / (k0 * p0)],
        [a0 * xi0 * xi0 / (k0 * p0), xi0 * (2 * k0 * k0 - a0 * (k0 * k0 - xi0 * xi0)) / (k0 * p0)],
    ]
    assert all(entry == 0 for row in MC_face for entry in row)

    # (b) Prop 2.4 Region 1b residual bound (squared over Q) at alpha=1, k=1, l=100, xi^2=99:
    a1b, k1b, l1b, f1b, Fmax1b = F(1), F(1), F(100), F(100), F(100)
    p1b = f1b + l1b * l1b
    z1b = 2 * k1b * k1b * p1b + a1b * f1b * f1b
    res1b_sq = 4 * (k1b ** 4) * f1b / (p1b * z1b)
    mid1b_sq = 2 * (k1b ** 2) * f1b / (p1b * p1b)
    hi1b_sq = (k1b ** 2) / (a1b * a1b * Fmax1b)
    assert res1b_sq <= mid1b_sq <= hi1b_sq

    # (c) Eq. (2.25) & Corollary 2.5 exact rational dissipation budget:
    c_v_q, varpi_q, c_star_q = F(3, 50), F(3, 400), F(3, 100)
    assert 1 - 2 * c_v_q == F(22, 25) > 0  # u^2/2 + c_v/(1+u^2) - c_v = u^2(1 - 2c_v + u^2)/(2(1+u^2)) >= 0
    assert c_v_q - 2 * varpi_q == F(9, 200) > c_star_q
    assert 2 - 2 * c_v_q - F(1, 2) == F(69, 50) > c_star_q
    assert c_v_q > c_star_q

    # (d) Eq. (3.2) blended W_blend,00 bound (squared over Q) at alpha=1e-4, nu=1e-6, k=100, l=3, f=45000, Fmax=30000:
    a32, k32, l32, f32, Fmax32 = F(1, 10000), F(100), F(3), F(45000), F(30000)
    p32 = f32 + l32 * l32
    z32 = 2 * k32 * k32 * p32 + a32 * f32 * f32
    W_wkb00_sq = p32 * z32 / (a32 * (f32 ** 3))
    Cbl_sq = max(F(81), 2 * (1 + 1 / a32) * (6 + 2 / a32))
    rhs32_sq = Cbl_sq * (k32 ** 2) * (l32 ** 4) * Fmax32 / (a32 * (f32 ** 4))
    assert W_wkb00_sq <= rhs32_sq
    results["exact_witness_checks_passed"] = True

    # 1F. Exact rational exponent audit matching Proposition 3.1 (3.12) and Proposition 4.4 verbatim:
    max_cubic_ibp = F(0)
    max_quartic_ibp = F(0)
    for b in [F(0), F(1, 6), F(1, 4), F(1, 3), F(2, 5), F(4, 9)]:
        direct_hi_p = F(1, 3) + F(1, 2) + b / 4 + F(1, 18)        # p >= nu^{-8/9} direct un-IBP
        t1_bdry = F(1, 3) + F(5, 4) * b                           # boundary
        t2_comm = F(1, 2) + b / 4 + F(1, 6)                       # commutator dX Psi^(2)
        t3_visc2 = F(1, 6) + F(1, 2) + b / 4                      # viscous nu Delta_L dY^L Psi^(2)
        t4_N1 = F(5, 6) + F(1, 2) + b / 4                         # quartic dY^L N1^(2)
        t5a_v1 = F(1, 3) + (F(9, 4) * b - F(1, 2)) + min(F(1, 6), F(1, 2) - b)  # viscous nu Delta_L dZ U1^(1)
        t5b_lin1 = F(1, 3) + F(1, 2) + F(1, 6)                    # linear U2, Psi in dt U1
        t5c_Nu1 = F(1, 2) + b + F(5, 8)                           # quartic dZ N_u1 (L^2 * L^2 * L^inf)
        t6a_vXi = F(1, 3) + F(1, 2) + b / 4 - F(1, 18)            # viscous nu Delta_L Xi on p < 2 nu^{-8/9}
        t6c_N3 = F(1, 3) + F(1, 2) + b / 4 + F(23, 24)            # quartic N3 on p < 2 nu^{-8/9}
        t7a_Z0 = F(1, 3) + F(1, 2) + b / 4                        # dt(N^2) with M_lin dissipation
        t7b_cut1 = F(1, 3) + F(1, 2) + F(1, 6)                    # dt chi(f1/l1^2)
        t7c_cutp = F(1, 3) + F(1, 2) + b / 4 + F(1, 18)           # dt chi(p/nu^{-8/9})
        cubic_b = max(direct_hi_p, t1_bdry, t2_comm, t3_visc2, t5a_v1, t5b_lin1, t6a_vXi, t7a_Z0, t7b_cut1, t7c_cutp)
        quartic_b = max(t4_N1, t5c_Nu1, t6c_N3)
        assert cubic_b <= F(1), f"Cubic exponent > 1 at beta={b}: {cubic_b}"
        assert quartic_b <= F(137, 72), f"Quartic exponent > 137/72 at beta={b}: {quartic_b}"
        max_cubic_ibp = max(max_cubic_ibp, cubic_b)
        max_quartic_ibp = max(max_quartic_ibp, quartic_b)

    assert max_cubic_ibp == F(1)
    assert max_quartic_ibp == F(137, 72)
    assert F(2) - max_quartic_ibp == F(7, 72)

    for b in [F(4, 9), F(17, 36), F(1, 2)]:
        assert F(4, 3) - F(3, 4) * b <= F(1)

    # Class (v) Minkowski (|l| < nu^{-1/3}) + Fubini (|l| >= nu^{-1/3}) bounds for L^inf_t H^s and nu^{1/2} L^2_t H^{s+1}:
    assert F(2, 3) + F(1, 3) == F(1)  # L^inf_t H^s, |l| < nu^{-1/3}
    assert F(5, 6) + F(1, 6) == F(1)  # L^inf_t H^s, |l| >= nu^{-1/3}
    assert F(2, 3) + F(1, 3) == F(1)  # nu^{1/2} L^2_t H^{s+1}, |l| < nu^{-1/3}
    assert F(1, 3) + F(2, 3) == F(1)  # nu^{1/2} L^2_t H^{s+1}, |l| >= nu^{-1/3}

    # Sobolev regularity thresholds at s = 4:
    assert F(5, 4) + F(13, 8) < F(4)
    assert F(1) + F(1, 4) + F(13, 8) < F(4)
    assert F(2) + F(13, 8) < F(4)
    assert F(1 + 2 + 1) <= F(4)

    results["exact_exponent_audit"] = {
        "max_cubic_nu_inv_exp": str(max_cubic_ibp),
        "max_quartic_nu_inv_exp": str(max_quartic_ibp),
        "quartic_bootstrap_margin_nu_exp": str(F(2) - max_quartic_ibp),
        "class_v_minkowski_fubini_exact_one": True,
        "sobolev_s4_strict_fit": True,
    }
    return results

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(verify_exact_algebraic_identities()["exact_exponent_audit"])
