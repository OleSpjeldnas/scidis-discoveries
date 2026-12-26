# Certificate for Theorem 3.3 (direct comparison for all B>=350): N(B,t) < N(B,0) for t in [t0,t1]. Pure ball arithmetic.
from tail_near import *
STEP = arb("1.03")


def bound(B, J, g0, m, cs, Pb, r0, r1, drop):
    """(l, gap) of (3.8) at the field B; J, g0 belong to this B"""
    TB = 2 * B; c = cs[0]
    for q in cs: c = q if q < c else c
    y1 = TB * c * r1**2; req(y1 > 2, "2Bc r1^2 > 2"); Ua = Ub = Zu = arb(0); K = 20
    for q in cs:
        la = TB * q; G = lambda x: (-la * x * x).exp() * (1 + la * x * x) / (2 * la**2); Zu += PI / la / len(cs)
        for k in range(K):
            s0, s1 = r1 * k / K, r1 * (k + 1) / K; d = 2 * PI * (G(s0) - G(s1)) / len(cs); Ua += d / (1 - s1**2 / r0**2); Ub += d / (1 - s1 / r0)**2
    rho = 2 / B; tail = (-y1).exp(); lg = 2 * PI * (arb("1.5") / rho).log(); sg = sum((abs(q) * r0**(2 * l + 1) for l, q in enumerate(g0)), arb(0))
    eb = (-TB * Pb).exp(); J1 = J['1'] + PI * r0**2 * eb
    F = ((Zu + tail) * J['p0'] + 2 * Ua * (J['p0'] * J['m6']).sqrt() + Ub * J['m4'] + tail * (2 * lg * J1 + 4 * (J['p0'] + J['1'] / r0**2)) + eb * PI * r0**2 * (2 * lg + 2 * sg**2)) / (4 * PI2)
    near = rho * (2 * bound.gam).exp() * (-B * m[0]).exp(); m0 = m_ball(arb(0))[0]
    low = ((2 * PI / B) * (1 - (-B / 8).exp()) - 2 * (-TB * m0).exp()) / TB; req(low > 0, "lower bound of N(0)")
    return U(((F.sqrt() + near)**2 / low).log()), lo(TB * drop)


def run_cell(t0, t1, r0, r1):
    """raises unless l(B)+ln STEP < 2B(m_0-m_{t0}) on a geometric grid of B from 350 up to 2B(m_0-m_{t0})>=1; returns the largest ratio"""
    t = iv(t0, t1); req(0 < t0 < t1, "t-cell"); req(up(m_ball(t)[1]) < 0, "m' < 0"); m, S, sectors, _, ext = circle_data(t); cs = sectors(r1)
    Pb = lo(m[0] - arb(r0)**2 / 4 - ext(r0, -1)); req(Pb > 0, "Phi_b"); r0_, r1_ = arb(r0), arb(r1); req(r0_ - r1_ > 2 / BB, "r0-r1")
    drop = lo(m_ball(arb(0))[0] - m_ball(arb(t0))[0]); req(TB * Pb > 3, "exponent of eb"); bound.gam = U(arb("0.3713") * t.exp()); B = BB; worst = 0.
    while True:
        J, g = integrals(B, t0, t1, r0, r1, False); l, gap = bound(B, J, g[0], m, cs, Pb, r0_, r1_, drop); last = bool(gap >= 1)
        total = l if last else l + STEP.log(); req(total < gap, f"direct tail fails at t0={t0}, B={B}: l={l} gap={gap}")
        worst = max(worst, uu(total / gap))
        if last: return worst
        B = lo(B * STEP * arb("0.9999999"))
