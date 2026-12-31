# Verification Notes

This package includes both a **complete Lean 4 + Mathlib formalization** of `T1` and `C1` and standalone **exact-arithmetic finite-graph checks**.

## 1. Lean 4 + Mathlib Formalization (`verification/lean/`)

- **Toolchain:** `leanprover/lean4:v4.37.1` with pinned Mathlib `v4.37.1` (`lake-manifest.json`, `autoImplicit = false`).
- **Scope:** **37 modules** (`FkSlab.lean` + 36 submodules in `FkSlab/`), **50,650 lines** total.
- **Headline theorems (in `FkSlab.Main`):**
  - `FkSlab.phat_c_eq_pc` (`T1`): `∀ {d : ℕ}, 3 ≤ d → ∀ {q : ℝ}, 1 ≤ q → FkSlab.phat_c d q = FkSlab.pc d q`
  - `FkSlab.flow_lower_bound_C1` (`C1`): `∀ {d : ℕ}, 3 ≤ d → ∀ {q p : ℝ}, 1 ≤ q → FkSlab.pc d q < p → p ≤ 1 → ∃ L c, 0 < c ∧ ∀ (k M : ℕ), 2 * L + 1 ≤ k → k ≤ M → c * ↑k ^ (d - 2) ≤ (FkSlab.regionGraph (FkSlab.Box d M)).fkExpect (FkSlab.wiredPartition (FkSlab.Box d M)) p q fun ω => ↑(FkSlab.maxEdgeDisjointPaths d k M ω)`
- **Axioms & hygiene:** Zero errors, zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`. Both headline declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.

To build and verify from the discovery root (requires `elan`/`lake` and downloads/builds Mathlib `v4.37.1` if not cached):

    cd verification/lean
    lake build FkSlab
    lake env lean --stdin <<'EOF'
    import FkSlab
    #check @FkSlab.phat_c_eq_pc
    #print axioms FkSlab.phat_c_eq_pc
    #check @FkSlab.flow_lower_bound_C1
    #print axioms FkSlab.flow_lower_bound_C1
    EOF

### Minor tightenings recorded during formalization

No fatal gap was found in the analytical proof. The following minor tightenings were introduced in Lean:

1. `FkSlab.FinGraph.fk_sharp_threshold` (`FkSlab/Local.lean`): `4 * a ≤ c_fe ^ 2` rather than `2 * a ≤ √c_fe` (still holds for all sufficiently small `a` depending only on `p_-, p_+, q`).
2. `FkSlab.ChargeLattice.lemma_charge`: explicit `1 ≤ r` hypothesis.
3. `FkSlab/ChargeTree.lean`: `mesh1D` boundary fix.
4. `FkSlab/ChargeAnnulus.lean` (`distProb_deficit_le_inf`): strict `0 < p₀`, `p₁ < 1` and box enlargement `M := 2 * R_ext`.
5. `FkSlab/GridMain.lean` (`phat_c_le_pc_of_seed`): constant gap `(P - p_star) / 4`, exponent `K_u := d + 4` (from `d + 3`), and `64 * C_rhs` (from `16 * C_rhs`) in `hcap_iter`.
6. `FkSlab/ChargeMain.lean` (`exists_seed_scale`): `Z_err` bumped to `C_D * |B_N|^4 * exp(-log^2 N)`.

## 2. Exact-Arithmetic Finite Checks (`verification/verify_finite_lemmas.py`)

From the discovery root, run

    python3 -I verification/verify_finite_lemmas.py

Python 3.10 or newer suffices (no third-party packages). The script uses integer weights and exact fractions and prints `ALL FINITE LEMMA CHECKS PASSED` only after every check succeeds.

For each of `q = 1, 3/2, 5/2, 17/4` the script enumerates every edge configuration of two fixed four-vertex multigraphs with heterogeneous edge probabilities, including loops and parallel edges. It tests (1) at all sources and nonempty sets A and Y, solves the signed triangular system for one vertex order, checks the weight signs and total, tests the signed bound on containment, intersection and size indicators, and checks deletion monotonicity of Ψ for intersection indicators. Replacing the minimum by a maximum must produce a counterexample on each graph.

For Lemma 4 it enumerates all 256 edge states in each of five fixed exterior examples per `q` and compares normalized densities in both directions, checks quotient connectivity and the FKG bound, and checks each single-edge increment and the summed variance charge against the covariance with the number of open edges.
