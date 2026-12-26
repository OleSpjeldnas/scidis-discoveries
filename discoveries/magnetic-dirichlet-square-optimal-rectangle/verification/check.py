"""Check the geometry and compatibility of the plans without evaluating bounds."""
import sys
from pathlib import Path

sys.dont_write_bytecode = True
root = Path(__file__).resolve().parent
sys.path[:0] = [str(root / part) for part in ("moderate", "large")]
import run_moderate as m
import run_large as l

boxes = [box for task in m.TASKS for box in m.records(task)]
if (len(m.TASKS), len(boxes)) != (198, 2775) or not m.coverage(boxes):
    raise SystemExit("Moderate plan failed")
cells = []
for name, module, a, b, edges, params in l.plan():
    intervals = None if edges is None else list(zip(edges[1:], edges))
    cells.append(dict(name=name, t=(a,b), boxes=intervals))
l.coverage(cells)
if (len(cells), sum(len(c["boxes"] or [None]) for c in cells)) != (279, 19898):
    raise SystemExit("Large plan failed")
print("Plans cover both regions (198/2775 and 279/19898)")
