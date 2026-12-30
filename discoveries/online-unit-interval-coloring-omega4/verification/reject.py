"""Negative controls for the two Python checkers."""
import gzip
import json
import tempfile
from pathlib import Path
from verify_tree import verify as tree
from check_dag import verify as dag


def must_fail(case, fn):
    try:
        fn()
    except (StopIteration, ValueError) as exc:
        print("REJECT", case, type(exc).__name__, str(exc))
    else:
        raise AssertionError(case)


def prefix(xs):
    return tree(iter(map(str,xs)))


must_fail("truncated after root", lambda: prefix([6322]))
must_fail("overlapping five", lambda: prefix([0,1,2,3,4]))
must_fail("touching endpoints (stronger grid claim)", lambda: prefix([0,1000]))
must_fail("out of range", lambda: prefix([13041]))
with gzip.open("starts.txt.gz", "rb") as f:
    def cut():
        for i,x in enumerate(f):
            if i==1846627:return
            yield x
    must_fail("omitted final leaf", lambda: tree(cut()))
with tempfile.TemporaryDirectory(dir=".") as d:
    path=Path(d)/"mutant"
    rows=Path("proof.dag").read_text().splitlines()
    def change(which,edit):
        row=json.loads(rows[which])
        edit(row)
        sub=rows.copy()
        sub[which]=json.dumps(row)
        path.write_text("\n".join(sub))
        dag(path)
    must_fail("omitted reply", lambda: change(-2,lambda row: row[-1].pop()))
    must_fail("impossible wall gap", lambda: change(-1,lambda row: row[3][0].__setitem__(2,-100)))
    must_fail("insufficient room", lambda: change(-1,lambda row: row[3].clear()))
    must_fail("false conflict", lambda: change(0,lambda row: row[-1][0].__setitem__(1,2)))
