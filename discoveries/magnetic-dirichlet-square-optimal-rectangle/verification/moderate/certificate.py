# One certificate = one process: certificate.py NAME OUTFILE LOGFILE      (NAME as in tables.task_name)
# Exit status 0 and OUTFILE written only if every inequality of the task was proved; anything else (exception, NaN, failed
# side condition, rejected box) gives a non-zero status and no OUTFILE.
import json
import os
import sys
from tables import *
import numpy as np
np.seterr(divide='raise', over='raise', invalid='raise')


class Rejected(Exception):
    pass


def steps(a, b, h):
    """exact grid a, a+h, ..., b"""
    n = (b - a) / h
    if n.denominator != 1 or n < 1:
        raise Rejected('grid %s %s %s' % (a, b, h))
    return [a + h * k for k in range(int(n) + 1)]


def dyadic(x):
    """the double equal to the rational number x"""
    f = float(x)
    if Fr(*f.as_integer_ratio()) != x:
        raise Rejected('not a double: %s' % x)
    return f


def gap_task(i, r, sec, log):
    """Proposition 5.5 on [Ba,Bb] x [g1,g2]: every node (b,g) of the grid"""
    from gap import Gap, shift_nodes
    p = PIECES[i]
    (rects, N2), eta, dg = p['modes'][r], Fr(1, p['eta'][r]), Fr(1, p['dg'][r])
    kappa = p[sec][r]
    bs, gs = steps(p['Ba'], p['Bb'], 2 * eta), steps(G_CUTS[r], G_CUTS[r + 1], dg)
    Eup, kap, h, d, gmax, bmax = float(p['Eup']), float(kappa or 0), dyadic(eta), dyadic(dg), dyadic(gs[-1]), dyadic(bs[-1])
    s = Gap(rects, N2, 0 if sec == 'even' else 1, float(E_TAIL), dyadic((p['Ba'] + p['Bb']) / 2))
    w = s.trial_vector(dyadic((gs[0] + gs[-1]) / 2)) if kappa else np.zeros(s.dim)            # Lemma 5.1 (a), (b)
    worst = None
    for k, g in enumerate(gs):
        g = dyadic(g)
        pk = float(shift_nodes(g, d, gmax))
        A, V = s.node(g, bmax, h, pk * (bmax + Eup) + kap)
        for l, b in enumerate(bs):
            b = dyadic(b)
            shift = (pk * (b + Eup) + kap) * (1 + 2.0**-45)
            M, eps = s.matrix(A, V, b, h, shift, w)
            if k in (0, len(gs) - 1) and l in (0, len(bs) - 1):                               # margin for the log only
                import scipy.linalg as sl
                m = (float(sl.eigvalsh(M, subset_by_index=[0, 0])[0]), eps, b, g)
                worst = m if worst is None or m[0] / m[1] < worst[0] / worst[1] else worst
            if not s.positive(M, eps):
                raise Rejected('gap node b=%r g=%r' % (b, g))
    log.update(dim=s.dim, ring=len(s.M), nodes=len(bs) * len(gs), smallest_eigenvalue=worst[0], rounding_allowance=worst[1], at=worst[2:])
    return [dict(kind='gap', sector=sec, B=[str(p['Ba']), str(p['Bb'])], g=[str(gs[0]), str(gs[-1])], step_B=str(2 * eta), step_g=str(dg),
                 kappa=kappa, Eup=p['Eup'], modes=[list(x) for x in rects], N2=N2, e=E_TAIL, accepted=True)]


def scalar_task(i, log):
    """Item 6.3 and Lemmas 6.6, 6.7 for the boxes of the piece"""
    from scalar import Trial, Ops, Lam, box_away, box_zero, transition
    p = PIECES[i]
    O, par = Ops(p['M']), {'even': Trial(p['M'], 0), 'odd': Trial(p['M'], 1)}
    eta, Eup, r0 = p['heta'], Fr(p['Eup']), Fr(p['r0'])
    if not transition(r0, Fr(1, p['dg'][0]), G_CUTS[1]):                                      # p(g_0) >= 1 in Lemma 6.7
        raise Rejected('transition')
    out, log['boxes'] = [], []
    bs = steps(p['Ba'], p['Bb'], 2 * eta)
    for a, b in zip(bs, bs[1:]):
        B0 = dyadic((a + b) / 2)
        lam = Lam(O, par['even'], B0, dyadic(eta), ORDER_H, float(Eup))
        if not lam.ok:
            raise Rejected('Lam %r' % B0)
        for r, m in [(r, m) for r in range(5) for m in range(PARTS[r])]:
            width = (G_CUTS[r + 1] - G_CUTS[r]) / PARTS[r]
            g1, g2 = G_CUTS[r] + m * width, G_CUTS[r] + (m + 1) * width
            for sec in ('even', 'odd'):
                kappa = p[sec][r]
                if kappa is None:
                    continue
                if r == 0 and sec == 'even':
                    kind, J = 'zero', ORDER_ZERO
                    res = box_zero(O, par[sec], B0, dyadic(eta), dyadic(g2), r0, ORDER_H, J, lam, float(kappa))
                else:
                    kind, J = 'away', p['J']
                    res = box_away(O, par[sec], B0, dyadic(eta), dyadic((g1 + g2) / 2), dyadic((g2 - g1) / 2), ORDER_H, J, SIGMA_DEGREE, lam, float(kappa))
                log['boxes'].append((sec, r, m, B0) + res)
                if res[0] is not True:
                    raise Rejected('scalar box %s g-range %d B0=%r %r' % (sec, r, B0, res))
                box = dict(kind=kind, sector=sec, B=[str(a), str(b)], g=[str(g1), str(g2)], kappa=kappa, Eup=p['Eup'], M=p['M'], I=ORDER_H, J=J, accepted=True)
                if kind == 'zero':
                    box.update(r0=p['r0'], step_g=str(Fr(1, p['dg'][0])))
                out.append(box)
        out.append(dict(kind='Lam', B=[str(a), str(b)], Eup=p['Eup'], M=p['M'], I=ORDER_H, accepted=True))
    return out


def main():
    name, outfile, logfile = sys.argv[1:]
    if os.path.exists(outfile):
        os.remove(outfile)
    task = {task_name(t): t for t in TASKS}[name]
    log = dict(name=name)
    boxes = gap_task(*task[1:], log) if task[0] == 'gap' else scalar_task(task[1], log)
    t = os.times()
    log['cpu_seconds'] = round(t.user + t.system, 1)
    with open(logfile, 'w') as f:
        json.dump(log, f)
    with open(outfile + '.tmp', 'w') as f:
        json.dump(boxes, f)
    os.replace(outfile + '.tmp', outfile)


if __name__ == "__main__":
    try:
        main()
    except BaseException as x:
        print('REJECTED', sys.argv[1:2], type(x).__name__, x, flush=True)
        sys.exit(1)
