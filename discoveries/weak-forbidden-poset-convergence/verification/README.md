# Verifying weak forbidden poset convergence

## Build and audit

The local Lean workspace in `lean/` pins `leanprover/lean4:v4.37.1` and Mathlib `v4.37.1` (`lean/lake-manifest.json`). No compiled `.lake/` build products are bundled in this package.

From the discovery root, run:

```sh
cd verification/lean
lake build PosetConvergence
lake env lean PosetConvergence/AxiomsCheck.lean
```

Or run the self-contained check script:

```sh
bash verification/check_axioms.sh
```

A cold build requires `elan` / `lake` and network access to fetch the pinned Mathlib `v4.37.1` dependency (budget ~7.5–8 GB of disk for the Mathlib cache/build if not reusing an existing `v4.37.1` cache).

## What is checked

The verifier builds `PosetConvergence` and audits the headline declarations listed in `discovery.yaml`:

- `T1`: `PosetConvergence.weak_poset_convergence_list`
- `T2`: `PosetConvergence.weak_poset_convergence_order`, `PosetConvergence.weak_poset_convergence`
- `L1`: `PosetConvergence.extraction_theorem`
- `L2`: `PosetConvergence.slicing_lemma`

Every audited declaration must be a `Prop` defined in `PosetConvergence` or a submodule under `PosetConvergence.*`, emit zero `sorry` warnings, and depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Module map (13,167 total lines across 17 `.lean` files)

| File | Lines | Contents |
|---|---:|---|
| `PosetConvergence.lean` | 15 | Root library import |
| `PosetConvergence/Defs.lean` | 435 | `FinPoset`, `Avoids`, `AvoidsList`, `La`, `LaList`, `centralBinom`, `lubellMass`, `maxLubellInInterval`, `MarkedData`, `MarkedSystem`, `hasWeakCopy_iff_order`, `TransferStatement` |
| `PosetConvergence/Compactness.lean` | 715 | `EInt := WithBot (WithTop ℤ)`, `extract_limiting_pmf`, `exists_finite_approx_of_mem_support` |
| `PosetConvergence/Isolation.lean` | 604 | `sameIndex`, `omitConnected`, `floor_isolation`, `prune_list_components`, `transitionList`, `avoids_of_concat_transitions` |
| `PosetConvergence/Martingale.lean` | 1,007 | Finite-sum martingale concentration |
| `PosetConvergence/Asymptotics.lean` | 1,102 | Binomial tail bounds, Stirling lower bound, `convergence_of_transfer` |
| `PosetConvergence/Slicing.lean` | 556 | Weighted Fubini lower bound and `unifShiftMeasure` CDF properties |
| `PosetConvergence/SlicingMain.lean` | 718 | Continuous order-statistic isolation bound and Chebyshev concentration |
| `PosetConvergence/SlicingLemma.lean` | 530 | Binomial lower bound, median tolerance, retention and pruning lift |
| `PosetConvergence/SlicingTheorem.lean` | 2,009 | Unconditional `slicing_lemma` |
| `PosetConvergence/Extraction.lean` | 601 | `IdealLabel`, `Label`, `colSet`, `occTime` (`w + d ≤ n`), `moveZeroTo`, `insertion_drop_event_le` |
| `PosetConvergence/ExtractionMain.lean` | 490 | `extract_limiting_pmf_family`, `flaggedTimes_eq_hits` |
| `PosetConvergence/ExtractionLimit.lean` | 764 | Truncation Portmanteau, `sampleData`, `uniformPermPMF`, `samplePMF`, face/permutation projections |
| `PosetConvergence/ExtractionConsistency.lean` | 1,925 | `ExtractedLimit`, limiting consistency, `tauOf`, `condNu`, conditional drop bound |
| `PosetConvergence/ExtractionFinal.lean` | 1,352 | `distinctFlaggedHits`, group decomposition, filtration `S`, `avoids_as`, unconditional `extraction_theorem` |
| `PosetConvergence/Main.lean` | 328 | `transfer_of_extraction`, `weak_poset_convergence_list_of_extraction`, `weak_poset_convergence_list`, `weak_poset_convergence`, `LaOrder`, `LaOrder_eq_La`, `weak_poset_convergence_order` |
| `PosetConvergence/AxiomsCheck.lean` | 16 | `#print axioms` audit script (outside root library) |

## Expected axiom output

All main declarations print:

```text
depends on axioms: [propext, Classical.choice, Quot.sound]
```

and `PosetConvergence.omitConnected` prints `does not depend on any axioms`.

## Scope and limitations

- Lean verification establishes deductive correctness of the exact stated definitions and theorems under standard axioms. It does not assess historical priority or novelty.
- No effective convergence rate, limit value, or integrality result is proved.
- The separate full Lubell-mass limit (Griggs–Li Question 8.1) is not formalized in this workspace.
- Formalization adjustments (`w + d ≤ n` explicit in `occTime`, `R := 2 * extRad ω + 1` in `avoids_as`, self-contained `uniformPermPMF`, support guard in `toMarked`) are bookkeeping choices only and do not weaken any theorem statement.
