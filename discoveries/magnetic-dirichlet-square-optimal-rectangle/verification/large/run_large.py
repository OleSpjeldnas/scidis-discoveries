#!/usr/bin/env python3
"""Runs every certificate of large_field.md and the exact coverage check, and writes DIR/large_field.json.

    python3 run_large.py --jobs N --out DIR          (from nothing; DIR must be new or empty)

The packages numpy and python-flint must be importable.
Every task (one t-cell) runs in its own process, which needs up to 1.5 GB of memory. The exit status is 0 only if every box of the plan is certified and the
coverage check succeeds; any exception, non-finite number, missing file or missing cell gives a non-zero status.
DIR/large_field.json exists only after such a run; it is a statement of what was proved, the evidence is the exit status of a run from nothing.
Optional, for machines with a limit on the length of one command: --max-seconds S stops starting tasks after S seconds (exit status 3 if
tasks are left) and --resume continues in the same DIR; results are reused only if they were made by identical program files.
large_field.json contains only the plan (exact boxes) and accepted = true. Margins and times go to margins.txt."""
import argparse, hashlib, json, math, os, subprocess, sys, time
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
SOURCES = ("geom.py", "err.py", "grids.py", "box_direct.py", "box_near.py", "tail_averages.py", "tail_near.py", "tail_direct.py", "run_large.py")
T = lambda k: k / 100000                             # t-values: correctly rounded doubles of multiples of 1e-5
B_ = lambda k: k / 1000                              # B-values: correctly rounded doubles of multiples of 1e-3


# ---- the plan: fixed boxes, integer arithmetic only
def edges(top, bottom, rule):
    """decreasing B-edges in thousandths; rule: list of (threshold, ratio in 1/10000), first entry with B > threshold applies"""
    out = [top]
    while out[-1] > bottom: q = next(r for thr, r in rule if out[-1] > thr); out.append(max(bottom, out[-1] * 10000 // q))
    return [B_(k) for k in out]


def tcells(start, end, width):
    out = [start]
    while out[-1] < end: out.append(min(end, out[-1] + width(out[-1])))
    return [(T(p), T(q)) for p, q in zip(out, out[1:])]


def plan():
    """list of (certificate, module, t0, t1, B-edges or None, parameters)"""
    P = []
    # Tail: B >= 350
    for i in range(27): P.append(("tail_averages", "tail_averages", T(200 * i), T(200 * i + 200), None, []))
    for i in range(27): P.append(("tail_near", "tail_near", T(200 * i), T(200 * i + 200), None, []))
    for s, e, w, r0, r1 in ((5350, 6070, 180, .38, .32), (6070, 10000, 250, .36, .30), (10000, 20000, 400, .33, .27), (20000, 34658, 600, .30, .24)):
        P += [("tail_direct", "tail_direct", t0, t1, None, [r0, r1]) for t0, t1 in tcells(s, e, lambda t: w)]
    # Bounded: 140 <= B <= 350, near the square
    high = edges(350500, 155000, [(185000, 10200), (0, 10100)])
    P += [("near_high", "box_near", t0, t1, high, [200, 44, 80]) for t0, t1 in tcells(0, 2960, lambda t: 200)]
    P += [("near_low", "box_near", t0, t1, edges(155000, 140000, [(0, 10040)]), [220, 44, 90]) for t0, t1 in tcells(0, 2000, lambda t: 100)]
    P += [("near_low", "box_near", t0, t1, edges(155000, 140000, [(0, 10020)]), [260, 50, 110]) for t0, t1 in tcells(2000, 2960, lambda t: 50)]
    # Bounded away from the square
    e1 = edges(350500, 140000, [(180000, 10030), (150000, 10015), (0, 10008)]); e2 = edges(350500, 140000, [(180000, 10050), (0, 10020)])
    P += [("direct_high", "box_direct", t0, t1, e1 if t0 < .034 else e2, [.40, .36, 240]) for t0, t1 in tcells(2900, 4950, lambda t: 40 + (t - 2900) // 20)]
    e3 = edges(350500, 140000, [(0, 10050)]); e4 = edges(350500, 140000, [(0, 10100)])
    for t0, t1 in tcells(4950, 34658, lambda t: 100 + (t - 4950) // 30): P.append(("direct_all", "box_direct", t0, t1, e3 if t0 < .08 else e4, [.40, .36, 240] if t0 < .1 else [.38, .32, 180] if t0 < .2 else [.35, .31, 160]))
    return P


# ---- one task
def source_digest():
    h = hashlib.sha256()
    for f in SOURCES:
        with open(os.path.join(HERE, f), "rb") as g: h.update(g.read())
    return h.hexdigest()


def run_task(k, out, digest):
    import importlib
    if source_digest() != digest: raise RuntimeError("the program files changed during the run")
    name, module, t0, t1, ed, par = plan()[k]; sys.path.insert(0, HERE); mod = importlib.import_module(module); C = time.process_time()
    if ed is None:
        r = mod.run_cell(t0, t1, *par); extra = [float(x) for x in r[1:]] if isinstance(r, tuple) else []; r = r[0] if isinstance(r, tuple) else r
        boxes = None; ratios = [r]
    else:
        res = mod.run_cell(t0, t1, ed, *par); boxes = [[b1, b2] for b1, b2, _ in res]; ratios = [q for _, _, q in res]; extra = []
        if boxes != [[b1, b2] for b2, b1 in zip(ed, ed[1:])]: raise RuntimeError("boxes differ from the plan")
    if not all(math.isfinite(q) and 0 < q < 1 for q in ratios) or not ratios: raise RuntimeError("ratio")
    j = max(range(len(ratios)), key=ratios.__getitem__)
    d = dict(task=k, digest=digest, name=name, t=[t0, t1], boxes=boxes, accepted=True, count=len(ratios), worst=ratios[j], worst_box=boxes[j] if boxes else None, extra=extra, cpu=time.process_time() - C)
    f = os.path.join(out, f"task_{k:03d}.json")
    with open(f + ".tmp", "w") as h: json.dump(d, h)
    os.replace(f + ".tmp", f)


# ---- exact coverage
def chain(iv_, lo, hi, what):
    """the intervals (exact rationals) cover [lo,hi] without gap"""
    at = lo
    for p, q in sorted(iv_):
        if p > at: raise RuntimeError(f"{what}: gap at {float(at)}")
        at = max(at, q)
    if at < hi: raise RuntimeError(f"{what}: ends at {float(at)}")


def coverage(results):
    F = Fraction; R = {}
    for d in results: R.setdefault(d["name"], []).append(d)
    x = F(2) * F(T(34658)); e = term = F(1)
    for k in range(1, 12): term = term * x / k; e += term
    if not e > 2: raise RuntimeError("end of the t-range is not above ln sqrt 2")                       # exp(2 t_end) > 2
    END = F(T(34658))
    def rect(name, t_lo, t_hi, B_lo=None, B_hi=None):
        """every t-cell of the certificate covers [B_lo,B_hi], and the t-cells cover [t_lo,t_hi]: the rectangle is covered"""
        cells = R[name]
        if B_lo is not None:
            for d in cells: chain([(F(p), F(q)) for p, q in d["boxes"]], F(B_lo), F(B_hi), name)
        elif any(d["boxes"] is not None for d in cells): raise RuntimeError(name)
        chain([(F(d["t"][0]), F(d["t"][1])) for d in cells], F(t_lo), F(t_hi), name)
    # Tail: Proposition 6.2 and LOSS<GAIN on [0,0.054]; direct comparison on [0.0535, end]
    rect("tail_averages", 0, T(5400)); rect("tail_near", 0, T(5400)); rect("tail_direct", T(5350), END)
    # Bounded: (ln N)''<0 on [0,0.0296] for every B in [140,350]; direct comparison on [0.029,0.0495] and [0.0495, end]
    rect("near_high", 0, T(2960), 155, 350); rect("near_low", 0, T(2960), 140, 155); rect("direct_high", T(2900), T(4950), 140, 350)
    rect("direct_all", T(4950), END, 140, 350)
    return {"Tail": "B >= 350, 0 <= t <= ln sqrt 2", "Bounded": "140 <= B <= 350, 0 <= t <= ln sqrt 2"}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--jobs", type=int, default=1); ap.add_argument("--out", required=True); ap.add_argument("--resume", action="store_true")
    ap.add_argument("--max-seconds", type=float, default=float("inf")); ap.add_argument("--task", type=int, help=argparse.SUPPRESS)
    ap.add_argument("--digest", help=argparse.SUPPRESS); a = ap.parse_args()
    if a.task is not None: run_task(a.task, a.out, a.digest); return 0
    digest = source_digest(); start = time.time(); os.makedirs(a.out, exist_ok=True)
    if os.listdir(a.out) and not a.resume: print("DIR is not empty (use --resume to continue a chunked run)"); return 2
    P = plan(); path = lambda k: os.path.join(a.out, f"task_{k:03d}.json"); todo = [k for k in range(len(P)) if not os.path.exists(path(k))]
    running = {}; failed = []; final = os.path.join(a.out, "large_field.json")
    if os.path.exists(final): os.remove(final)
    env = dict(os.environ, **{v: "1" for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS")})
    print(f"{len(P)} tasks, {len(todo)} to run, {a.jobs} processes", flush=True)
    while todo or running:
        while todo and len(running) < a.jobs and not failed and time.time() - start < a.max_seconds:
            k = todo.pop(0)
            running[subprocess.Popen([sys.executable, os.path.abspath(__file__), "--task", str(k), "--out", a.out, "--digest", digest], env=env)] = k
        if not running: break
        time.sleep(.1)
        for p in [p for p in running if p.poll() is not None]:
            k = running.pop(p)
            if p.returncode != 0: failed.append(k); print(f"task {k} {P[k][:4]} FAILED with status {p.returncode}", flush=True)
    if failed: return 1
    if todo: print(f"incomplete: {len(todo)} tasks left; run again with --resume", flush=True); return 3
    results = []
    for k, (name, module, t0, t1, ed, par) in enumerate(P):
        with open(path(k)) as g: d = json.load(g)
        if not (d["task"] == k and d["digest"] == digest and d["name"] == name and d["t"] == [t0, t1] and d["accepted"] is True and d["boxes"] == (None if ed is None else [[p, q] for q, p in zip(ed, ed[1:])]) and d["count"] == (1 if ed is None else len(ed) - 1)
                and all(type(x) is float and math.isfinite(x) for x in [d["worst"]] + d["extra"]) and 0 < d["worst"] < 1): raise RuntimeError(f"result file of task {k} does not match the plan")
        results.append(d)
    cov = coverage(results); names = []; table = {}
    for d in results: names += [d["name"]] if d["name"] not in names else []
    for n in sorted(names): table[n] = [{"t": [repr(x) for x in d["t"]], "B": [[repr(x) for x in b] for b in sorted(d["boxes"])] if d["boxes"] else [["350", "infinity"]], "accepted": True} for d in sorted((d for d in results if d["name"] == n), key=lambda d: d["t"])]
    with open(os.path.join(a.out, "margins.txt"), "w") as g:
        for n in names:
            q = [d for d in results if d["name"] == n]; w = max(q, key=lambda d: d["worst"])
            g.write(f"{n}: t-cells {len(q)}, boxes {sum(d['count'] for d in q)}, largest ratio {w['worst']:.4f} at t {w['t']} B {w['worst_box']}, extra {[max(z) for z in zip(*[d['extra'] for d in q])]}, cpu {sum(d['cpu'] for d in q):.0f} s\n")
        g.write(f"total cpu {sum(d['cpu'] for d in results):.0f} s\n")
    with open(final + ".tmp", "w") as g: json.dump({"coverage": cov, "certificates": table}, g, indent=1, sort_keys=True); g.write("\n")
    os.replace(final + ".tmp", final)
    print(open(os.path.join(a.out, "margins.txt")).read() + "ALL CERTIFIED: " + json.dumps(cov, sort_keys=True), flush=True); return 0


if __name__ == "__main__": sys.exit(main())
