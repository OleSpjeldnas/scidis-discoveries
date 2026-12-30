# Verification

All primary verification checks use **Python 3 standard library only** with exact arbitrary-precision integer arithmetic (no floating point, no external solver, no network access). Clean Lean 4.37.1 proof files (depending only on `Std`, no Mathlib) are included under `lean/`.

## Run (primary exact-integer verifiers)

From this directory (`verification/`):

```sh
python3 verify.py
python3 forced.py
python3 cycle.py
python3 makeOrbit.py | diff -u lean/Orbit.lean -
```

- `verify.py` verifies both preorder certificate families:
  - `proof-2.gz`–`proof-7.gz` (with volume and age inequalities): **20,541** nodes (3,015 internal).
  - `minimal-1.gz`–`minimal-7.gz` (minimal assumptions, matching `lean/tree-*.txt`): **26,621** nodes (3,902 internal, 22,719 leaves).
- `forced.py` verifies both tie-free integer witnesses:
  - $n = 8$ (`S = 23369`, day 59 peak `46740`, repeat after 388 cuts to 260, period 128, `recurrent False`).
  - $n = 11$ (`S = 21133`, day 1602 peak `42268`, repeat after 1902 cuts to 935, period 967, `recurrent True`).
- `cycle.py` verifies the $n = 8$ stationary-tie orbit (`S = 3639`, 189-cut prefix, 283-cut cycle, peak `7280`, 458 visited states).

## Optional Lean 4.37.1 replay

From `verification/lean/` with Lean 4.37.1 (see `lean/lean-toolchain`):

```sh
for f in Eight.lean Orbit.lean Forced.lean Small.lean; do
  lean -j1 -M1950 -s65536 "$PWD/$f"
done
```

An absolute source path is required when invoking Lean directly on `Small.lean` so its `include_str` expressions locate `tree-1.txt`–`tree-7.txt`.

### Axiom transparency

- `Eight.lean`: `Eight.violation` has **no axioms**; `Eight.unique` uses `[propext, Classical.choice, Quot.sound]`.
- `Forced.lean`: `Forced.verified` has **no axioms**; `Forced.unique` and `Forced.infinitely_many_peaks` use `[propext, Classical.choice, Quot.sound]`.
- `Orbit.lean`: `Orbit.greedy` uses `[propext, Classical.choice, Quot.sound]`; `Orbit.infinitely_many_peaks` uses `[propext, Classical.choice]`.
- `Small.lean`: `Small.safe` uses only `[propext, Classical.choice, Quot.sound]`. `Small.at_most_seven` uses those three standard axioms **plus 7 `native_decide` axioms** (`Small.okN._native.native_decide.ax_1_1` for $n \in \{1, \dots, 7\}$). Kernel-only formal elimination of those 7 axioms for $n \in \{5, 6, 7\}$ remains outstanding.

Exploratory Lean files with failing probes are intentionally excluded from this package.

## Certificate regeneration

`generate.py` produces `proof-*.gz` and `minimal-*.gz` via fraction-free integer dual simplex; `prepare.py` converts `minimal-*.gz` into `tree-*.txt` by hoisting one unit-weighted rate row to the front of each refutation. From a disposable directory inside `verification/`:

```sh
python3 ../generate.py 2 3 4 5 6 7
python3 ../generate.py --minimal 1 2 3 4 5 6 7
python3 ../prepare.py 1 2 3 4 5 6 7
```
