# Verification Guide

All headline theorems (`T1`, `T2`, `T3`) and the tightness/barrier statement (`N1`) are verified in pure-Std Lean 4.37.1 (`leanprover/lean4:v4.37.1`, no Mathlib or external packages).

## 1. Lean Build and Axiom Audits

```sh
cd verification/lean
lake build
```

All 50 modules compile with `warningAsError = true`. During `lake build`:

- `Audit.lean` checks all 11 upper-bound modules:
  `AUDIT PASS 11 modules, 607 declarations, 411 theorem declarations, 0 unfinished terms, 0 unapproved axioms, 9 axiom-free entry points`
- `LowerAudit.lean` checks all 35 lower-bound and equal-pair modules (0 `sorry`, 0 custom axioms, only `propext`, `Classical.choice`, `Quot.sound`).
- `Corollaries.lean` checks `equalPair`, `equalPairCuts`, `sqrtTwo`, `pairAndFailure`, and `fixedAnnouncements`.
- `LocalCheck.lean` checks `fixed`, `two_cases`, `local_gap`, `no_margin`, and `at_endpoint`.

To inspect axiom dependencies of specific declarations after `lake build`:

```sh
cd verification/lean
lake env lean --stdin <<'EOF'
import Streaming
import Online
import Example
import Limit
import LocalCheck
import Endpoint
import Integer
import Main
import Corollaries
#print axioms Window.streaming
#print axioms Window.fractional
#print axioms Window.finite_tests
#print axioms Window.Example.reaches
#print axioms Window.Limit.obstruction
#print axioms Review.two_cases
#print axioms Review.at_endpoint
#print axioms Stretch.Trap.endpoint
#print axioms Stretch.Trap.compact
#print axioms Corollaries.fixedAnnouncements
#print axioms Stretch.Frontier.Extra.New.equal_big
#print axioms Corollaries.equalPairCuts
#print axioms Corollaries.pairAndFailure
EOF
```

All theorem declarations depend only on subsets of `{propext, Classical.choice, Quot.sound}`. Only the nine generic polymorphic online functions in T1 (`Window.init`, `select`, `step`, `run`, `dispatch`, `ledger`, `emit`, `batch`, `assigned`) are claimed axiom-free; closed `Rat` specializations inherit standard axioms via `Rat`'s field instance.

## 2. Exact Python Verifiers (Standard Library Only)

From the package root:

```sh
python3 verification/scripts/check.py
python3 verification/scripts/certificate.py
```

- `check.py` compares the compiled Lean `Driver.lean` against an independent exact-rational reference across 8,268 streams (73,843 decisions, 1,410 marked promised), verifies separating inequalities on every refusal, checks both strict-relaxation examples, and runs the detuned `19/10` fractional control (refusing job 877 on 579 bins while `77/40` accepts it). Expected final line: `DIFFERENTIAL PASS 8268 streams, ... every label and refusal matched`.
- `certificate.py` independently reconstructs all 11 adversary streams from `witness.json`, checks all offline packings and omitted `X` branches, checks the polynomial bracket $F(q) < 0 < F(q+10^{-13})$, and solves the full prefix minimax games in exact rational arithmetic (values $413/292$, $q$, and their $1/(1+10^{-14})$ full-volume completions). Expected final line: `PASS exact arithmetic, branching, packing, minimax and polynomial bracket`.
