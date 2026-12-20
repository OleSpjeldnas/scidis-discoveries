# Verification Guide

## Run

From the root of the `scidis-discoveries` repository:

```bash
python3 tools/verify.py noisy-network-gme-clique-chain-polylog-degree-agme --publish
```

To run the standalone exact-arithmetic Python check directly:

```bash
python3 discoveries/noisy-network-gme-clique-chain-polylog-degree-agme/verification/check_finite.py
```

To build and check the local Lean 4 formalization directly:

```bash
cd discoveries/noisy-network-gme-clique-chain-polylog-degree-agme/verification/lean
lake build
```

## Requirements

- **Python 3** (standard library only; no third-party packages required for `check_finite.py`; `PyYAML` is required for `tools/verify.py`).
- **Lean 4** toolchain pinned in `verification/lean/lean-toolchain` (`leanprover/lean4:v4.36.0`) and Mathlib pinned in `verification/lean/lakefile.toml` and `verification/lean/lake-manifest.json` (revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

## What is checked

| Claim | Artifact / Target | What Is Verified |
| --- | --- | --- |
| **T1** | `verification/lean/NoisyGmeThm1/Main.lean` (`NoisyGmeThm1.theorem_1`) | Connectivity, divergence of `|G_n|`, explicit pointwise degree bound, threshold `1/(d+1) < p_0 < 1` for all `d >= 2`, and `IsDensity ∧ GME` for all `d >= 2`, `p in [p_0, 1]`, `n >= 1`. |
| **T2** | `verification/lean/NoisyGmeThm1/Asymptotic.lean` (`NoisyGmeThm1.degree_eq`, `NoisyGmeThm1.degree_bigO`) | Exact maximum degree `delta_max(G_n) = 3 m(n+2) - 1` and big-O bound `O((log |G_n|)^{log_2 5})`. |
| **T3** | `paper.md` Section 4.5 | Analytical proof only (relies on the published hashing bound of arXiv:2411.12548 Eqs. (36)–(37)); not machine-checked. |
| **C1** | `verification/check_finite.py` | Exact `Fraction`/`Q(i)`/`GF(2)` checks of witness counting, channel identities, all 1,024 five-qubit Paulis, relay edge-disjointness on small `G(k,m)`, auxiliary inequality base/samples, and parameter rules for **T1** and **T3**. |

## How to inspect the evidence

- **Lean 4 proof modules** (`verification/lean/NoisyGmeThm1/`):
  - `QI.lean`: density matrices, finite LOCC channels, closed convex hull of cut-separable states, GME, and Lemma 3.1.
  - `Channels.lean`: isotropic states, depolarising/swapping/qudit-to-qubit identities.
  - `CodeBase.lean`, `DecodeNoise.lean`, `Code513.lean`: concatenated `[[5,1,3]]` distillation (Lemma 5.1).
  - `GraphBase.lean`, `EdgeConvert.lean`, `NetConvert.lean`, `SwapPairs.lean`, `Route.lean`, `Group.lean`, `Detours.lean`, `ChainBound.lean`, `Graph.lean`: clique-chain graph, hop-wise edge-disjointness, and all-pairs repeater (Lemma 6.2).
  - `Parameters.lean`, `Main.lean`, `Asymptotic.lean`: parameter rule `(C)`, `theorem_1`, `degree_eq`, `degree_bigO`, and concrete witnesses `witness_cliqueChain_3_3` (`G(3,3)` connected, 9 vertices, max degree 8) and `witness_rParam_3` (`r(3) = 5`, `m(3) = 3127`).
- **Axiom audit**: `tools/verify.py --publish` verifies that `NoisyGmeThm1.theorem_1` and `NoisyGmeThm1.degree_bigO` depend only on `[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or compiler-trust axioms.
- **Python assertions**: `check_finite.py` prints 11 `PASS` lines followed by `{"endpoint_holds": true}`, verified verbatim against `expected.stdout_lines` in `discovery.yaml`.

## Scope and limitations

- The Lean formalization covers **T1** and **T2** (the self-contained `O((log N)^{log_2 5})` construction). It does **not** formalize **T3** or the external hashing distillation bound.
- `check_finite.py` checks finite sub-domains exhaustively (1,024 five-qubit Paulis, 16 matrix units for the twirl) and samples universal claims as sanity checks; universal claims rely on the written proof and (for **T1**, **T2**) the Lean formalization.
- Automated verification does not substitute for external peer review or human mathematical review.
