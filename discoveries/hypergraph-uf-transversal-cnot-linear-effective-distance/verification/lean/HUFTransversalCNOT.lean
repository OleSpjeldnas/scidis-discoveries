import HUFTransversalCNOT.S1Assembly

/-!
# Linear Effective Distance for Exact-Validity Hypergraph Union-Find on Non-Local Constant-Depth Transversal-CNOT Rotated Surface Codes

Top-level theorem interface for the pure-Std Lean 4 (`v4.37.1`, zero Mathlib,
standard axioms `[propext, Classical.choice, Quot.sound]` only) proof of linear effective distance
for exact-validity Hypergraph Union-Find (HUF) on arbitrary depth-`D` non-local transversal-CNOT
circuits on `m ≥ 2` rotated `[[d², 1, d]]` surface code blocks with `r ≥ 1` rounds per layer of
the encoded McEwen–Bacon–Gidney S1 syndrome-extraction circuit (`arXiv:2602.20238`, Eqs. (S2)–(S10)).
-/

namespace HUFTransversalCNOT

/-- Unfolded definitional equality for `isValidHUFSolution`:
    (1) every hyperedge `e` in `M_sol` is contained in some final grown HUF cluster `hufC H B σ (2 * E) root`,
    (2) `M_sol` has the exact same interior detector syndrome as `s1ErrEdge layers cfg`. -/
theorem isValidHUFSolution_def {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m) (cfg : S1TCNotLoc D r m d → Pauli2)
    (M_sol : Fin (allElemMechs (r := r) (d := d) layers).length → Bool) :
    isValidHUFSolution hD hr layers cfg M_sol =
      let H := s1Hypergraph hD hr layers
      let B := s1Bdry D r m d
      let N := s1ErrEdge layers cfg
      let σ := syndrome H B N
      ((∀ e, M_sol e = true → ∃ root : Fin (s1NumVerts D r m d),
          H.containedIn (hufC H B σ (2 * (allElemMechs (r := r) (d := d) layers).length) root) e = true) ∧
       (∀ v : Fin (s1NumVerts D r m d), B v = false → syndrome H B M_sol v = σ v)) :=
  rfl

/-- Unfolded definitional equality for `hufLogicalFailure`:
    the decoded hyperedge correction `M_sol` disagrees with the physical circuit readout
    on logical observable `Z_{L, j}` (column 0 of block `j`). -/
theorem hufLogicalFailure_def {D r m d : Nat} (hd : 3 ≤ d)
    (layers : Fin D → TransversalMatching m) (cfg : S1TCNotLoc D r m d → Pauli2)
    (M_sol : Fin (allElemMechs (r := r) (d := d) layers).length → Bool) (j : Fin m) :
    hufLogicalFailure hd layers cfg M_sol j =
      (edgeSetLogZ layers M_sol j ⟨0, by omega⟩ ≠
        s1SimLogZ layers (fun l => (cfg l).xBits) j ⟨0, by omega⟩) :=
  rfl

/-- **Termination & Validity (`HUFTransversalCNOT.s1_huf_halts`)**:
    Zero-initialized synchronous exact-validity HUF growth (`hufG H B σ 0 e = 0`, capped counter
    `g(e) ∈ {0, 1, 2}`) on `s1Hypergraph` terminates in at most `2 * E` rounds with every final
    cluster `C = hufC H B σ (2 * E) v` valid (`IsValidCluster H B σ C`). -/
theorem s1_huf_halts {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m) (cfg : S1TCNotLoc D r m d → Pauli2) :
    let H := s1Hypergraph (r := r) (d := d) hD hr layers
    let B := s1Bdry D r m d
    let σ := syndrome H B (s1ErrEdge layers cfg)
    ∀ v : Fin (s1NumVerts D r m d),
      IsValidCluster H B σ (hufC H B σ (2 * (allElemMechs (r := r) (d := d) layers).length) v) :=
  s1_huf_halts_impl hD hr layers cfg

/-- **Local F₂ Solution Completeness (`HUFTransversalCNOT.local_f2_solution_satisfies_isValidHUFSolution`)**:
    Every global correction `M_sol = ∑_C M|_C` assembled from arbitrary per-cluster local F₂
    solutions `M_local root ∈ F₂^{E(C)}` satisfying `π_{C\B}(∂ M_local root) = σ|_{C\B}` on
    each canonical final cluster `C` satisfies `isValidHUFSolution hD hr layers cfg M_sol`. -/
theorem local_f2_solution_satisfies_isValidHUFSolution {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m) (cfg : S1TCNotLoc D r m d → Pauli2)
    (M_local : Fin (s1NumVerts D r m d) → Fin (allElemMechs (r := r) (d := d) layers).length → Bool)
    (hsupp : ∀ root : Fin (s1NumVerts D r m d),
      let H := s1Hypergraph (r := r) (d := d) hD hr layers
      let B := s1Bdry D r m d
      let σ := syndrome H B (s1ErrEdge layers cfg)
      let F_fin := hufF H B σ (2 * (allElemMechs (r := r) (d := d) layers).length)
      isClusterRep H F_fin root = true →
      ∀ e, M_local root e = true → H.containedIn (hufC H B σ (2 * (allElemMechs (r := r) (d := d) layers).length) root) e = true)
    (hsol : ∀ root : Fin (s1NumVerts D r m d),
      let H := s1Hypergraph (r := r) (d := d) hD hr layers
      let B := s1Bdry D r m d
      let σ := syndrome H B (s1ErrEdge layers cfg)
      let F_fin := hufF H B σ (2 * (allElemMechs (r := r) (d := d) layers).length)
      isClusterRep H F_fin root = true →
      ∀ v, hufC H B σ (2 * (allElemMechs (r := r) (d := d) layers).length) root v = true →
        B v = false → syndrome H B (M_local root) v = σ v) :
    let H := s1Hypergraph (r := r) (d := d) hD hr layers
    let B := s1Bdry D r m d
    let σ := syndrome H B (s1ErrEdge layers cfg)
    let F_fin := hufF H B σ (2 * (allElemMechs (r := r) (d := d) layers).length)
    let M_sol : Fin (allElemMechs (r := r) (d := d) layers).length → Bool :=
      fun e => xorFin (fun root => if isClusterRep H F_fin root then M_local root e else false)
    isValidHUFSolution hD hr layers cfg M_sol :=
  local_f2_solution_impl hD hr layers cfg M_local hsupp hsol

/-- **Main Theorem (`HUFTransversalCNOT.main_theorem`)**:
    Fix any integers `D ≥ 1` and `r ≥ 1`. There exist constants `p0(D, r) > 0` and `C_exp > 0`
    (`C_exp = 2175`, so `c = 1 / 2175 > 0`, independent of `d, m`, transversal-CNOT pairing
    topology, local F₂ tie-breaking, and noise distribution) such that for every `m ≥ 2`, odd
    `d ≥ 3`, arbitrary depth-`D` non-local transversal-CNOT circuit `layers` followed by `r`
    rounds per layer of the encoded McEwen–Bacon–Gidney S1 syndrome-extraction circuit, every
    circuit-level local stochastic Pauli error model `(μ, cfg)` with parameter `0 ≤ p < p0`,
    every logical observable `Z_{L, j}`, and every valid exact-validity HUF solution `M_sol`:
      `ℙ[logical failure on Z_{L, j}] ≤ (p / p0)^⌈d / C_exp⌉`. -/
theorem main_theorem {R : Type} [F : LinearOrderedField R]
    (D r : Nat) (hD : 1 ≤ D) (hr : 1 ≤ r) :
    ∃ (p0 : R), F.lt F.zero p0 ∧ ∃ (C_exp : Nat), 0 < C_exp ∧
      ∀ (m d : Nat), 2 ≤ m → (hd : 3 ≤ d) → d % 2 = 1 →
      ∀ (layers : Fin D → TransversalMatching m),
      ∀ {Ω : Type} (μ : FinProb Ω R) (cfg : Ω → S1TCNotLoc D r m d → Pauli2) (p : R),
        F.le F.zero p → F.lt p p0 →
        (∀ S : List (S1TCNotLoc D r m d), S.Nodup →
          F.le (prob μ (fun ω => ∀ loc ∈ S, (cfg ω loc).isFault = true)) (fPow p S.length)) →
      ∀ (j : Fin m),
      ∀ (M_sol : Ω → Fin (allElemMechs (r := r) (d := d) layers).length → Bool),
        (∀ ω ∈ μ.support, isValidHUFSolution hD hr layers (cfg ω) (M_sol ω)) →
      ∀ [DecidablePred (fun ω => hufLogicalFailure (r := r) (d := d) hd layers (cfg ω) (M_sol ω) j)],
        F.le (prob μ (fun ω => hufLogicalFailure (r := r) (d := d) hd layers (cfg ω) (M_sol ω) j))
             (fPow (fDiv p p0) ((d + C_exp - 1) / C_exp)) :=
  main_theorem_impl D r hD hr

end HUFTransversalCNOT
