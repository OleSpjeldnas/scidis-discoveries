"""Linear-scale inequalities used in endgame.txt, in units of k, for sample beta, C, C1 (exact rationals; not part of the proof)."""
def require(ok, *msg):
    if not ok:
        raise SystemExit(f"check failed: {msg}")


from fractions import Fraction as F

def eps_of(ze, be, C1):
    tau = min(ze, be) / 100; sg = tau / 100
    return tau, sg, min(sg / 10**5, be / (10 * C1))

n = 0
for be in (F(1), F(1, 10), F(1, 10**4)):
    for C in (F(2), F(100)):
        for C1 in (F(10), F(10**6)):
            z1 = F(1, 2); e1 = eps_of(z1, be, C1)[2]; z2 = e1 / 10; e2 = eps_of(z2, be, C1)[2]
            rt = e2 / (8 * (C + 4))          # rt = sqrt(theta)
            th = min(rt * rt, e2 / 10)
            clean = 2 * (C + 2) * rt + th
            require(clean <= e2 and 2 * rt <= e2 and th + (C + 2) * rt <= e2 and z2 >= th)
            require(clean + 2 * z2 + th <= e1 and 1 - z2 >= z1 and z2 <= e1)
            for two, ze in ((False, z1), (True, z2)):
                tau, sg, e = eps_of(ze, be, C1)
                As = [ze, (ze + 1) / 2, 1 - ze] if two else [1 - z2, F(1)]
                for A in As:
                    B = 1 - A
                    for a in (A - e, A):
                        checks = {
                            "B1 size": be - 2*e >= be/2 and be/2 >= C1*2*e,
                            "Lemma 1": 2*A - 2*tau - 3*e > A, "r>=5eps": tau - sg > 5*e, "S_X": sg - 3*e > 10**4*e,
                            "S_Q fits": (2*e + sg - tau) + 10**4*e < -7*e - 0,
                            "4.1": sg + (2 + 4 + 3 + 10**4)*e < 2*sg, "Lemma 3": 10**4*e - e > 500*2*e,
                            "L": sg > 3*e, "alpha": 2*A - 2*e - 2*sg > a + sg,
                            "beta": 2*A + B - a - sg - 12*e > A + B - 2*sg,
                            "delta room": tau/2 - 3*e > 9*e, "delta sum": a - e > ze/2, "delta third": ze/6 > tau,
                            "delta FX": A - e - F(8, 10)*(A + sg) > tau/2, "FX/FQ i": tau - e > tau/2, "p": tau/5 > e,
                            "X not in Q": A - e > tau,
                        }
                        if two:
                            checks.update({
                                "y leaves": 2*B - 6*e > B, "B>10eps": B > 10*e, "FQ": (2*B - e) - (B - 10*e) - e > tau/2,
                                "FY": B - e - F(8, 10)*B > tau/2, "Lemma 5 o": B - 10*e > tau,
                                "Lemma 5 contra": be - 5*e > 4*sg + 2*e, "Y not in Q": B - e > tau,
                            })
                        else:
                            checks.update({"X1/2": (2*A - e)/2 > 2*tau, "tau>3eps": tau > 3*e, "bad vs X": A - e > tau, "B small": B <= e})
                        bad = [q for q, v in checks.items() if not v]
                        require(not bad, (be, C, C1, two, A, a, bad))
                        n += 1
print("constants ok:", n, "configurations")
