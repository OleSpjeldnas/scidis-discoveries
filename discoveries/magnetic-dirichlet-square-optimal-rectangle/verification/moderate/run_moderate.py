#!/usr/bin/env python3
# The certified computation for moderate_field.md.
#   run_moderate.py --jobs N --out DIR              every certificate from nothing, then the coverage check and DIR/moderate_field.json
#   run_moderate.py --jobs N --out DIR --part K/L   only the K-th of L parts of the certificates (K = 1..L), no coverage check
#   run_moderate.py --out DIR --finish              only the coverage check, after all parts have been run with the same programs
# Exit status 0 only if everything asked for was proved (with --part: only that part). A result file alone is no evidence.
import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from tables import *
HERE = os.path.dirname(os.path.abspath(__file__))
PROGRAMS = ['tables.py', 'gap.py', 'scalar.py', 'certificate.py', 'run_moderate.py']
B_MAX, G_NEEDED = Fr(281, 2), Fr(3, 5)            # g = 3/5 is t = ln sqrt 2


def hashes():
    return {p: hashlib.sha256(open(os.path.join(HERE, p), 'rb').read()).hexdigest() for p in PROGRAMS}


def cost(task):
    """rough running time, for the order of the processes only"""
    kind, i, r, _ = task
    p = PIECES[i]
    width = float(p['Bb'] - p['Ba'])
    if kind == 'scalar':
        return width / float(p['heta']) * (p['M'] / 24.)**3 * 3
    return float(G_CUTS[r + 1] - G_CUTS[r]) * p['dg'][r] * (p['modes'][r][1] / 140.)**4 * (2 + .1 * width * p['eta'][r] / 2)


def run(tasks, jobs, out):
    """runs the certificates in independent processes; returns the names of those that did not end with status 0 and an output file"""
    env = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', VECLIB_MAXIMUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')
    todo, running, bad, h = sorted(tasks, key=cost, reverse=True), {}, [], hashes()
    for t in todo:                                                   # nothing old may survive
        for suffix in ('.json', '.log', '.sha', '.err'):
            f = os.path.join(out, 'parts', task_name(t) + suffix)
            if os.path.exists(f):
                os.remove(f)
    while todo or running:
        while todo and len(running) < jobs:
            t = todo.pop(0)
            f = os.path.join(out, 'parts', task_name(t))
            err = open(f + '.err', 'w')
            running[task_name(t)] = (subprocess.Popen([sys.executable, os.path.join(HERE, 'certificate.py'), task_name(t), f + '.json', f + '.log'],
                                                      stdout=err, stderr=err, env=env), f, err)
        for name, (p, f, err) in list(running.items()):
            if p.poll() is None:
                continue
            err.close()
            del running[name]
            if p.returncode != 0 or not os.path.exists(f + '.json') or hashes() != h:
                bad.append(name)
                print('FAILED', name, open(f + '.err').read().strip(), flush=True)
            else:
                with open(f + '.sha', 'w') as g:
                    json.dump(h, g)
        time.sleep(.05)
    return bad


# ------------------------------------------------------------------ coverage in exact rational arithmetic (section 8)
def inside(a, b):
    """rectangle a (B- and g-interval) inside rectangle b"""
    return all(Fr(b[k][0]) <= Fr(a[k][0]) and Fr(a[k][1]) <= Fr(b[k][1]) for k in ('B', 'g'))


def covers(rects, B_end, g_end):
    """the union of the closed rectangles contains [0,B_end] x [0,g_end]"""
    R = [tuple(Fr(x) for x in r['B'] + r['g']) for r in rects]
    bs = sorted({x for r in R for x in r[:2]} | {Fr(0), B_end})
    gs = sorted({x for r in R for x in r[2:]} | {Fr(0), g_end})
    for a, b in zip(bs, bs[1:]):
        S = [r for r in R if r[0] <= a and b <= r[1]]
        for c, d in zip(gs, gs[1:]):
            if 0 <= a and b <= B_end and 0 <= c and d <= g_end and not any(r[2] <= c and d <= r[3] for r in S):
                return False
    return True


def coverage(boxes):
    if not all(b['accepted'] is True for b in boxes):
        return False
    lam = [b for b in boxes if b['kind'] == 'Lam']
    gap = [b for b in boxes if b['kind'] == 'gap']

    def has_lam(b):                                                  # lambda_0 <= B + Eup on the B-interval of b, with the Eup of b
        return covers_line([c['B'] for c in lam if Fr(c['Eup']) <= Fr(b['Eup'])], b['B'])

    def has_gap(b):                                                  # the gap constant used by the scalar box b
        return any(c['sector'] == b['sector'] and c['kappa'] is not None and Fr(c['kappa']) >= Fr(b['kappa']) and Fr(c['Eup']) == Fr(b['Eup'])
                   and (b['kind'] == 'away' or (c['step_g'] == b['step_g'] and Fr(c['g'][0]) == 0)) and inside(b, c) for c in gap)
    good = {'even': [], 'odd': []}
    for b in boxes:
        if b['kind'] in ('zero', 'away') and has_gap(b):
            good[b['sector']].append(b)
        if b['kind'] == 'gap' and b['kappa'] is None and has_lam(b):
            good[b['sector']].append(b)
    for b in good['even'] + good['odd']:
        if b['kind'] != 'gap' and not any(c['B'] == b['B'] and c['Eup'] == b['Eup'] for c in lam):
            return False
    return all(covers(good[s], B_MAX, G_NEEDED) for s in ('even', 'odd'))


def covers_line(intervals, target):
    c, end = Fr(target[0]), Fr(target[1])
    for a, b in sorted((Fr(x), Fr(y)) for x, y in intervals):
        if a <= c:
            c = max(c, b)
    return c >= end


def records(task):
    """what the certificate of this task must have written (gap_task and scalar_task in certificate.py)"""
    kind, i, r, sec = task
    p = PIECES[i]
    if kind == 'gap':
        rects, N2 = p['modes'][r]
        return [dict(kind='gap', sector=sec, B=[str(p['Ba']), str(p['Bb'])], g=[str(G_CUTS[r]), str(G_CUTS[r + 1])], step_B=str(2 * Fr(1, p['eta'][r])),
                     step_g=str(Fr(1, p['dg'][r])), kappa=p[sec][r], Eup=p['Eup'], modes=[list(x) for x in rects], N2=N2, e=E_TAIL, accepted=True)]
    out, n = [], (p['Bb'] - p['Ba']) / (2 * p['heta'])
    for k in range(int(n)):
        c = dict(B=[str(p['Ba'] + 2 * p['heta'] * (k + l)) for l in (0, 1)], Eup=p['Eup'], M=p['M'], I=ORDER_H, accepted=True)
        for r, m, sec in [(r, m, sec) for r in range(5) for m in range(PARTS[r]) for sec in ('even', 'odd') if p[sec][r] is not None]:
            width = (G_CUTS[r + 1] - G_CUTS[r]) / PARTS[r]
            box = dict(c, sector=sec, g=[str(G_CUTS[r] + (m + l) * width) for l in (0, 1)], kappa=p[sec][r])
            zero = r == 0 and sec == 'even'
            out.append(dict(box, kind='zero', J=ORDER_ZERO, r0=p['r0'], step_g=str(Fr(1, p['dg'][0]))) if zero else dict(box, kind='away', J=p['J']))
        out.append(dict(c, kind='Lam'))
    return out


def finish(out):
    boxes, h, cpu, logs = [], hashes(), 0., []
    for t in TASKS:
        f = os.path.join(out, 'parts', task_name(t))
        if json.load(open(f + '.sha')) != h:
            raise RuntimeError('%s was made by other programs' % task_name(t))
        made = json.load(open(f + '.json'))
        if made != records(t):
            raise RuntimeError('%s: the records are not those of the task' % task_name(t))
        boxes += made
        logs.append(json.load(open(f + '.log')))
        cpu += logs[-1]['cpu_seconds']
    if not coverage(boxes):
        raise RuntimeError('coverage')
    boxes = sorted(json.dumps(b, sort_keys=True) for b in boxes)
    statement = {'B': ['0', str(B_MAX)], 'g': ['0', str(G_NEEDED)], 't': ['0', 'ln sqrt 2'], 'claim': 'lambda(B,t) >= lambda(B,0)', 'covered': True}
    with open(os.path.join(out, 'moderate_field.json'), 'w') as f:
        f.write('{"statement": %s,\n"programs": %s,\n"boxes": [\n%s\n]}\n' % (json.dumps(statement, sort_keys=True), json.dumps(h, sort_keys=True), ',\n'.join(boxes)))
    with open(os.path.join(out, 'margins.log'), 'w') as f:
        f.write('\n'.join(json.dumps(x) for x in logs) + '\n')
    print('COVERED: %d records, cpu %.0f s in the certificates' % (len(boxes), cpu))


def main():
    a = argparse.ArgumentParser()
    a.add_argument('--jobs', type=int, default=1)
    a.add_argument('--out', required=True)
    a.add_argument('--part')
    a.add_argument('--finish', action='store_true')
    a = a.parse_args()
    os.makedirs(os.path.join(a.out, 'parts'), exist_ok=True)
    final = os.path.join(a.out, 'moderate_field.json')
    if os.path.exists(final):
        os.remove(final)
    if not a.finish:
        tasks = sorted(TASKS, key=cost, reverse=True)
        if a.part:
            k, l = map(int, a.part.split('/'))
            if not 1 <= k <= l:
                raise ValueError('part')
            tasks = tasks[k - 1::l]
        t0 = time.time()
        bad = run(tasks, a.jobs, a.out)
        print('%d certificates, %d failed, wall %.0f s' % (len(tasks), len(bad), time.time() - t0), flush=True)
        if bad:
            return 1
        if a.part:
            return 0
    finish(a.out)
    return 0


if __name__ == "__main__":
    try:
        status = main()
    except Exception as x:
        print('NOT PROVED:', type(x).__name__, x)
        status = 1
    sys.exit(status)
