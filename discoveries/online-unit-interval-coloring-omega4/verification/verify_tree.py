"""Standalone certificate replay. Only the Python standard library is needed."""
import gzip
import sys
from collections import Counter
from pathlib import Path

UNIT = 1000
ALL = set(range(6))


def verify(file):
    nodes = 0
    ends = Counter()

    def visit(history):
        nonlocal nodes
        x = int(next(file))
        nodes += 1
        k = len(history) + 1
        if k > 27 or not 0 <= x <= 13040:
            raise ValueError("depth or coordinate out of range")
        if any(abs(y - x) in (0, UNIT) for y, _ in history):
            raise ValueError("two endpoints coincide")
        starts = sorted([x] + [y for y, _ in history])
        if any(b - a <= UNIT for a, b in zip(starts, starts[4:])):
            raise ValueError("five intervals cover a point")

        blocked = {c for y, c in history if abs(x - y) <= UNIT}
        if blocked == ALL:
            ends[k] += 1
            return
        seen = {c for _, c in history}
        if seen != ALL:
            seen.add(min(ALL - seen))  # representative of every unused label
        for c in sorted(seen - blocked):
            visit(history + [(x, c)])

    visit([])
    if next(file, None) is not None:
        raise ValueError("trailing data")
    print("PASS", nodes, "nodes,", sum(ends.values()), "leaves by depth", sorted(ends.items()))


if __name__ == "__main__":
    path = sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("starts.txt.gz")
    with gzip.open(path, "rb") as f:
        verify(f)
