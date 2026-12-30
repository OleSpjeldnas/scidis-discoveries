# Verification

Verification instructions, inventory, and checksums for `online-unit-interval-coloring-omega4`.

## Quick start (Python 3 standard library only)

From the discovery root (`online-unit-interval-coloring-omega4/`):

```bash
python3 -I verification/verify_tree.py
python3 -I verification/check_dag.py verification/proof.dag
```

Or run the repository verifier from the `scidis-discoveries` root:

```bash
python3 tools/verify.py online-unit-interval-coloring-omega4
```

## Full cross-check and byte-for-byte rebuild (optional, requires C++20 compiler)

```bash
./verification/replay.sh
```

This runs both Python checkers, compiles `expand.cpp`, `quantize.cpp`, and `tree.cpp` (`-std=c++20 -O3`, defaulting to `CXX=clang++` and `PYTHON=python3`), rebuilds the integer preorder stream from `proof.dag`, counts all `1,328,288,419` labeled positions and `586,443,600` leaves with `tree.cpp` by weighted canonical-branch enumeration (summing exact permutation weights across the `1,846,628` canonical nodes / `814,505` canonical leaves), and compares the rebuilt stream byte for byte against `gzip -dc starts.txt.gz`. Runtime is ~16 seconds.

## Negative controls and branch exploration

Run from `verification/`:

```bash
python3 -B reject.py
python3 -I play.py
python3 -I play.py fb
python3 -I play.py --interactive
```

`reject.py` confirms that 9 deliberately damaged certificates (truncated tree, 5-clique, coincident endpoints, out-of-range coordinate, omitted final leaf, omitted reply, impossible wall gap, insufficient room, false conflict) are all rejected.

## Check inventory

| Claim ID | Method | Command | Expected output |
| :--- | :--- | :--- | :--- |
| `T1` | analytical proof | `paper.md` §4 | Manual review of First-Fit upper bound, offline 4-coloring, canonical-first-use relabeling, and induction; not formalized in a proof assistant |
| `T1` | exact computation | `python3 -I verification/verify_tree.py` | Exit 0; `PASS 1846628 nodes, 814505 leaves by depth [(10, 7), (11, 202), (12, 1766), (13, 8600), (14, 24380), (15, 45493), (16, 61207), (17, 64260), (18, 42496), (19, 34501), (20, 41097), (21, 56784), (22, 90704), (23, 120748), (24, 107036), (25, 68800), (26, 36224), (27, 10200)]` |
| `C1` | exact computation | `python3 -I verification/check_dag.py verification/proof.dag` | Exit 0; `verification/proof.dag ('', [[1, 0, -14]], {'conflicts': 10722, 'continuations': 9716, 'rules': 3539, 'height': 27, 'nominal_nodes': 1436225059, 'nominal_leaves': 642586320})` |

## Certificate checksums

```text
7fc8c3de683778061d8d27bcf3aa58832fb8ad7720e19ef0fc7d5267b480c95a  starts.txt.gz
48c2a36f7338a1b642913d566d58ff0ea3ecae260713d8ac86fe004be75c0e7b  proof.dag
```

Full checksums for all files in `verification/` are stored in `SHA256SUMS`.

## Requirements and limits

- Python 3 standard library only for `verify_tree.py`, `check_dag.py`, `play.py`, and `reject.py`.
- A C++20 compiler (`clang++` or `g++` via `CXX=...`) is required only for `replay.sh`.
- All verification is finite and computer-assisted (not formalized in a proof assistant). It covers only fixed clique number $\omega = 4$ and makes no claim of minimal forcing horizon or asymptotic improvement.
