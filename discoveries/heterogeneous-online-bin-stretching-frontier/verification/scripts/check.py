"""Exact checks independent of the Lean code. Uses only Python's standard library."""
import os
import random
import subprocess
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path

A, R, G = F(4, 5), F(77, 40), F(1, 8)
ROOT = Path(__file__).resolve().parents[1]
seen = Counter()


def price(t, x):
    if x <= t:
        return 0
    return t if A*x <= t else x


def inspect(caps, loads, normal, bins, job):
    """Reconstruct the particular separating inequality from the actual prefix."""
    rooms = [R*s - v for s, v in zip(caps, loads)]
    candidates = {0}
    for i, s in enumerate(caps):
        if rooms[i] >= s:
            candidates.add(s)
        if not normal[i] and rooms[i] >= A*s:
            candidates.add(A*s)
    t = max(candidates)
    assert t < job
    end, charges, costs = 0, 0, 0
    deficits = 0
    for i in sorted(range(len(caps)), key=lambda j: (caps[j], j)):
        s, hist, r = caps[i], bins[i], rooms[i]
        w = sum(price(t, x) for x, _, _ in hist)
        assert all(k <= t or x > t for x, k, _ in hist)
        if t < s:
            assert any(x > t for x, _, _ in hist)
        if t < A*s:
            assert all(x > t for x, _, _ in hist)
        delta = price(t, s) - w
        if delta > 0:
            z, _, after = hist[-1]
            assert after and t < A*s and end < z
            assert z + R*delta <= r < job
            end = r
            deficits += 1
        charges += w
        costs += price(t, s)
    assert R*(costs - charges) < job
    assert charges + price(t, job) > costs
    seen["separators"] += 1
    seen["two or more deficits"] += deficits >= 2
    seen["positive cuts"] += t > 0


def route(caps, jobs, factor=R, lower=G, check=True):
    """Direct argmin over original labels, no sorted state or recursive scan."""
    m = len(caps)
    loads, normal = [0]*m, [False]*m
    bins, out = [[] for _ in caps], []
    for x in jobs:
        options = []
        for i, s in enumerate(caps):
            if loads[i] + x <= factor*s:
                k = A*s if not normal[i] and x <= A*s else s
                options.append((k, s, i))
        if not options:
            out.append(None)
            if check:
                inspect(caps, loads, normal, bins, x)
            continue
        k, s, i = min(options)
        out.append(i)
        loads[i] += x
        bins[i].append((x, k, normal[i]))
        assert loads[i] <= factor*s
        if check:
            seen["ordinary" if normal[i] else "cheap" if k < s else "large"] += 1
            seen["equal priority"] += sum(h[0] == k for h in options) > 1
            seen["jump"] += not normal[i] and loads[i] - x < lower*s and loads[i] > (factor-1)*s
        normal[i] |= lower*s <= loads[i] <= (factor - 1)*s
    return out, loads


def control():
    """Failure of one detuned variant on the precise fractional relaxation only."""
    n = 289
    caps = [100]*n + [902] + [1000]*n
    jobs = [96]*n + [100]*(n+1) + [96]*8 + [901]*(n+1)
    out, loads = route(caps, jobs, F(19, 10), F(1, 10), check=False)
    assert out == list(range(n)) + list(range(n, 2*n+1)) + [n]*8 + list(range(n+1, 2*n+1)) + [None]
    assert loads == [96]*n + [868] + [1001]*n
    # Bin rows list multiplicities of sizes, split in proportion to residual capacities.
    rest = 100 + (n+8)*96
    assert rest == 1 + n*99
    rows = [{100: F(1)} for _ in range(n)]
    for s in caps[n:]:
        f = F(s-901, rest)
        rows.append({901: F(1), 100: f, 96: (n+8)*f})
    totals = Counter()
    for s, row in zip(caps, rows, strict=True):
        assert all(0 < x <= s and f >= 0 for x, f in row.items())
        assert sum(x*f for x, f in row.items()) == s
        assert sum(f for x, f in row.items() if x > A*s) <= 1
        totals.update(row)
    assert totals == Counter(jobs)
    for t in {0, *caps, *(A*s for s in caps)}:
        assert sum(price(t, x) for x in jobs) <= sum(price(t, s) for s in caps)
    # The 901s require all larger bins, one per bin. Each remaining 100 needs a 100-bin.
    assert 2*901 > max(caps) and jobs.count(901) == sum(s >= 901 for s in caps)
    assert max(caps)-901 < 100 and jobs.count(100) > caps.count(100)
    print(f"CONTROL PASS 19/10 variant refuses the last of {len(jobs)} jobs, "
          f"{len(rows)} fractional rows valid, no integral packing")
    return caps, jobs


def relaxations():
    # Two equal fractional rows of 1.5 copies each. A 7/12
    # threshold would permit only two copies across both rows.
    assert 2*F(3, 2) == 3 and F(3, 2)*2 == 3 and F(7, 12)*3 < 2 <= A*3
    assert 3 > 2 and 2+2 > 3
    # Both jobs need the unique 20-bin for support, but exceed its work limit.
    caps, jobs = [10, 20], [11, 11]
    assert min(jobs) > min(caps) and sum(jobs) > max(caps)
    for t in {0, *caps, *(A*s for s in caps)}:
        assert sum(price(t, x) for x in jobs) <= sum(price(t, s) for s in caps)
    print("RELAXATIONS PASS fractional example and finite-price example")


def traces():
    yield [40, 41], [37, 40], True
    yield [3, 3], [2, 2, 2], True
    yield [10, 20], [11, 11], True
    yield [4, 40, 48], [4, 5, 6, 33, 40, 50], False
    yield [50, 40], [5, 1], True
    yield [40, 40], [5, 1], True
    yield [40, 40], [38, 1], True
    yield [40, 40], [37, 32], True
    yield [1000, 1000, 1000], [F(1975, 2), 45, 45, 1000], True
    yield [], [], True
    yield [], [1], False
    # All ordered pairs from a small alphabet and all streams through length four.
    for caps in product([1, 2, 3, 4], repeat=2):
        for n in range(5):
            for jobs in product([1, 2, 3, 4], repeat=n):
                yield caps, jobs, False
    rng = random.Random(771925)
    for _ in range(1400):
        caps = [F(rng.choice([7, 10, 20, 21, 25, 40, 40, 63, 80, 85, 100]), rng.randint(1, 5))
                for _ in range(rng.randrange(1, 11))]
        jobs = []
        for s in caps:
            cuts = sorted({0, 80, *rng.choices(range(1, 80), k=rng.randrange(5))})
            group = [(b-a)*s/80 for a, b in zip(cuts, cuts[1:])]
            assert sum(group) == s
            jobs += group
        rng.shuffle(jobs)
        yield caps, jobs, True
        extra = [rng.choice(caps)*rng.choice([G, A, R-1, 1, R, 2]) for _ in range(5)]
        yield caps, jobs + extra, False
    caps, jobs = control()
    yield caps, jobs, True  # Fractional promise suffices at 77/40.


def render(xs):
    return ",".join("-" if x is None else str(x) for x in xs)


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    relaxations()
    inputs, answers = [], []
    jobs_checked = promised = 0
    for caps, jobs, required in traces():
        out, loads = route(caps, jobs)
        if required:
            assert None not in out
            promised += 1
        if not inputs:
            assert out == [0, 0] and loads == [77, 0]
        inputs.append(render(caps) + "|" + render(jobs) + "\n")
        answers.append(render(out))
        jobs_checked += len(jobs)
    actual = subprocess.run(["lake", "env", "lean", "-j", "2", "-DwarningAsError=true",
                             "--run", "Driver.lean"], cwd=ROOT/"lean", text=True,
                            input="".join(inputs), stdout=subprocess.PIPE, check=True)
    for i, (answer, want) in enumerate(zip(actual.stdout.splitlines(), answers, strict=True)):
        assert answer == want, (i, inputs[i], answer, want)
    assert all(seen[k] > 0 for k in ["ordinary", "cheap", "large", "equal priority", "jump",
                                     "two or more deficits", "positive cuts"])
    print(f"DIFFERENTIAL PASS {len(inputs)} streams, {promised} marked promised, "
          f"{jobs_checked} decisions, every label and refusal matched")
    print(dict(sorted(seen.items())))


if __name__ == "__main__":
    main()
