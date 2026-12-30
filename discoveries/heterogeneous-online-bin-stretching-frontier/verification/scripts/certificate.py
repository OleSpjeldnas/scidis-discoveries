"""Independent exact finite-game replay. No Lean output, z3, or float is read."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
import json
import sys

B = Q(14159184612549, 10**13)
UP = B + Q(1, 10**13)
def poly(x):
    return 6*x**3 + 8*x**2 - 17*x - 9


def labels(m, b, z):
    # m is the offline unit capacity. b is the fastest offline capacity
    # and the online threshold on m. z is the online threshold on b.
    d = b-m
    e = m+b-z
    f = (3*d-2*e)/2
    g = d-f
    a = 4*d-3*e
    h = 3*g
    k = d+f
    caps = a, m, b
    thresholds = h, b, z
    moves = {"": f, "X": a, "XZ": k, "Y": g, "YX": e, "YXZ": 2*g, "YZ": h, "Z": h}
    # Path letters describe decisions before the final one or two items.
    # Each string on the right is a complete offline assignment in order.
    leaves = {
        "XY": ((m, b-f), "ZXYZ"),
        "XZY": ((m-f, b-k), "YXZYZ"),
        "XZZ": ((b,), "YXYZ"),
        "YXY": ((m, b-e), "XXZYZ"),
        "YXZY": ((m-g, b-f-2*g), "ZYXZYZ"),
        "YXZZ": ((b,), "XXYYZ"),
        "YY": ((m, b), "XXYZ"),
        "YZY": ((m, b-h), "XXZYZ"),
        "YZZ": ((b,), "XXYZ"),
        "ZY": ((m, b-h), "XZYZ"),
        "ZZ": ((b,), "XYZ"),
    }
    return caps, thresholds, moves, leaves


def loads(jobs, path):
    assert len(jobs) == len(path) and all(c in "XYZ" for c in path)
    return tuple(sum(j for j, k in zip(jobs, path) if k == c) for c in "XYZ")


def minimax(caps, streams):
    # No knowledge of the proposed branching strategy is used. At each
    # prefix the adversary picks the next observed item, then the algorithm
    # picks its bin. Aggregate identical observation histories.
    def play(state, tails):
        values = []
        for item in {s[0] for s in tails if s}:
            after = [s[1:] for s in tails if s and s[0] == item]
            scores = []
            for i in range(3):
                changed = list(state)
                changed[i] += item
                scores.append(play(changed, after))
            values.append(min(scores))
        # All jobs are positive. If an adversary can also stop, it cannot
        # improve its result by doing so before a positive continuation.
        return max(values) if values else max(l/c for l, c in zip(state, caps))
    return play((Q(0),)*3, streams)


def verify(data, label):
    caps, thresholds, moves, leaves = data
    ratio = min(l/c for l,c in zip(thresholds, caps))
    assert ratio > 0 and ratio**2 > 2
    seen, records, streams, completed = set(), [], [], []
    enlarged = 1 + Q(1, 10**14)
    def visit(path, history):
        assert path not in seen
        seen.add(path)
        current = loads(history, path)
        if path in moves:
            assert path not in leaves
            item = moves[path]
            assert item > 0
            for i, ch in enumerate("XYZ"):
                if path+ch in moves or path+ch in leaves:
                    visit(path+ch, history+(item,))
                else:
                    assert current[i]+item >= thresholds[i]
                    # Use the same feasible continuation as the Y branch.
                    assert path+"Y" in leaves
            return
        suffix, offline = leaves[path]
        jobs = history+suffix
        in_use = loads(jobs, offline)
        assert len(jobs) <= 6 and min(jobs) > 0
        assert all(x <= y for x,y in zip(in_use,caps))
        for decisions in product("XYZ", repeat=len(suffix)):
            online = loads(jobs, path+"".join(decisions))
            assert any(x >= y for x,y in zip(online,thresholds))
        records.append(dict(before_final_items=path, jobs=list(map(str, jobs)),
                            offline=offline, offline_loads=list(map(str, in_use))))
        streams.append(jobs)
        extra = tuple(enlarged*c-u for c,u in zip(caps,in_use))
        times = 7-len(jobs)
        new = jobs + (extra[0]/times,)*times + extra[1:]
        assert len(new)==9 and min(new)>0
        assert loads(new, offline+"X"*times+"YZ") == tuple(enlarged*c for c in caps)
        completed.append(new)
    visit("", ())
    assert seen == set(moves) | set(leaves) and len(streams)==11
    value = minimax(caps, streams)
    value_full = minimax(tuple(enlarged*c for c in caps), completed)
    assert value == ratio and value_full == ratio/enlarged
    print(label, "11 offline packings, maximum length", max(map(len, streams)),
          "exact minimax", value, "9-job full-volume minimax", value_full)
    return dict(capacities=list(map(str, caps)), thresholds=list(map(str, thresholds)),
                lower_bound=str(ratio), minimax=str(value), leaves=records)


def small_integer():
    # Look for a convenient integral specialization of the same tree.
    above = lambda i: isqrt(2*i*i)+1
    for m in range(1, 1000):
        b = above(m)
        if (b-m)%2:
            continue
        trial = labels(Q(m), Q(b), Q(above(b)))
        caps, thresholds = trial[:2]
        if 0 < caps[0] <= m and thresholds[0] >= above(int(caps[0])) and min(trial[2].values())>0:
            return trial
    raise AssertionError("no integral example")


def main():
    assert __debug__, "do not disable assertions"
    assert poly(B)<0<poly(UP) and 1 < B < UP
    # Derivative is increasing and positive on [1, infinity).
    assert 18+16-17>0
    small = small_integer()
    assert small[0]==(89,206,292) and small[1]==(126,292,413)
    cert = {"integer":verify(small,"integer"), "rational":verify(labels(Q(1),B,B*B),"rational")}
    assert Q(cert["rational"]["lower_bound"]) == B
    target = Path(__file__).with_name("witness.json")
    if sys.argv[1:]==["--emit"]:
        target.write_text(json.dumps(cert,indent=2)+"\n")
    assert json.loads(target.read_text()) == cert
    print("PASS exact arithmetic, branching, packing, minimax and polynomial bracket")


if __name__=="__main__":
    main()
