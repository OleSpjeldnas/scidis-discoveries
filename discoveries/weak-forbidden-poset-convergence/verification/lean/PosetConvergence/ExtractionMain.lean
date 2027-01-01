import PosetConvergence.Extraction

open scoped BigOperators ENNReal

namespace PosetConvergence

/-! ## Section 1 (Part 2): Diagonal Limit, Conditioning (3), and Marked System Extraction

We complete Section 1 of `input/submission.md`:
1. Multi-dimension diagonal extraction of limiting `PMF`s on `ExtSpace (ι d) (κ d)`
   for all `d : ℕ` simultaneously along a single subsequence `φ : ℕ → ℕ`.
2. Finite-sample dimension-0 hit count equality `E_π[|flaggedTimes π|] = lubellMass n F`.
3. Face restriction (fixing a horizontal bit to `0` or `1`) and coordinate permutation
   invariance, passing to the limit `ν d`.
4. Finite drop property a.s. and consistency of the ordered partition `τ` across columns.
5. Conditional expected drop bound (3): `E[H_Q(0) - H_Q(1) | τ = ρ] ≤ 1`.
6. Group decomposition, choice of `K`, `Q_j`-freeness via `exists_finite_approx_of_mem_support`,
   and construction of the `List MarkedSystem` satisfying the extraction theorem.
-/

/-! ### 1. Multi-dimension diagonal extraction -/

/-- Extract a SINGLE strictly increasing subsequence `φ : ℕ → ℕ` along which,
for EVERY dimension `d : ℕ`, every cylinder probability converges and defines a
genuine `PMF (ExtSpace (ι d) (κ d))` with the support-approaching property. -/
theorem extract_limiting_pmf_family
    (ι κ : ℕ → Type)
    [∀ d, Fintype (ι d)] [∀ d, Fintype (κ d)]
    [∀ d, DecidableEq (ι d)] [∀ d, DecidableEq (κ d)]
    (μ : ∀ d : ℕ, ℕ → PMF (FinSpace (ι d) (κ d))) :
    ∃ (φ : ℕ → ℕ)
      (ν : ∀ d : ℕ, PMF (ExtSpace (ι d) (κ d)))
      (pCyl : ∀ d : ℕ, ExtSpace (ι d) (κ d) → ℕ → ℝ),
      StrictMono φ ∧
      (∀ d ω M, Filter.Tendsto
        (fun k => ∑' x, if cylMatch M ω x then (μ d (φ k) x).toReal else 0)
        Filter.atTop (nhds (pCyl d ω M))) ∧
      (∀ d ω, Filter.Tendsto (fun M => pCyl d ω M) Filter.atTop (nhds (ν d ω).toReal)) ∧
      (∀ d ω M, (ν d ω).toReal ≤ pCyl d ω M) ∧
      (∀ d ω M₁ M₂, M₁ ≤ M₂ → pCyl d ω M₂ ≤ pCyl d ω M₁) := by
  classical
  let Pcyl (d n : ℕ) (ω : ExtSpace (ι d) (κ d)) (M : ℕ) : ℝ :=
    ((μ d n).toOuterMeasure {x | cylMatch M ω x}).toReal
  have houter_le_one : ∀ (d n : ℕ) (s : Set (FinSpace (ι d) (κ d))),
      (μ d n).toOuterMeasure s ≤ 1 := fun d n s => by
    calc (μ d n).toOuterMeasure s
        ≤ (μ d n).toOuterMeasure Set.univ := (μ d n).toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := by simp [PMF.toOuterMeasure_apply]
  have hPcyl_eq : ∀ d n ω M,
      Pcyl d n ω M = ∑' x, if cylMatch M ω x then (μ d n x).toReal else 0 := by
    intro d n ω M
    simp only [Pcyl, PMF.toOuterMeasure_apply]
    rw [ENNReal.tsum_toReal_eq (fun x => by
      by_cases h : cylMatch M ω x
      · simp [h, PMF.apply_ne_top]
      · simp [h])]
    congr 1; funext x; by_cases h : cylMatch M ω x <;> simp [h]
  -- Index ALL tests across ALL dimensions `d : ℕ` by a single countable type!
  let TestAll : Type := Σ d : ℕ, (ExtSpace (ι d) (κ d) × ℕ) ⊕ (ι d × ℤ)
  haveI : Countable TestAll := inferInstance
  obtain ⟨enc, henc⟩ := exists_surjective_nat TestAll
  let f : ℕ → ℕ → ℝ := fun idx n =>
    match enc idx with
    | ⟨d, Sum.inl (ω, M)⟩ => Pcyl d n ω M
    | ⟨d, Sum.inr (i, k)⟩ => ((μ d n).toOuterMeasure {x | x.1 i = k}).toReal
  have hf_mem : ∀ idx n, f idx n ∈ Set.Icc (0 : ℝ) 1 := by
    intro idx n
    dsimp [f]
    cases enc idx with
    | mk d s =>
      cases s with
      | inl p =>
        exact ⟨ENNReal.toReal_nonneg,
          (ENNReal.toReal_mono ENNReal.one_ne_top (houter_le_one d n _)).trans_eq ENNReal.toReal_one⟩
      | inr p =>
        exact ⟨ENNReal.toReal_nonneg,
          (ENNReal.toReal_mono ENNReal.one_ne_top (houter_le_one d n _)).trans_eq ENNReal.toReal_one⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := diagonal_subseq_unit_interval f hf_mem
  -- For each fixed dimension `d`, assemble `ν d` and `pCyl d` using the exact tightness argument.
  have hdim : ∀ d : ℕ,
      ∃ (νd : PMF (ExtSpace (ι d) (κ d))) (pCyld : ExtSpace (ι d) (κ d) → ℕ → ℝ),
        (∀ ω M, Filter.Tendsto (fun k => Pcyl d (φ k) ω M) Filter.atTop (nhds (pCyld ω M))) ∧
        (∀ ω, Filter.Tendsto (fun M => pCyld ω M) Filter.atTop (nhds (νd ω).toReal)) ∧
        (∀ ω M, (νd ω).toReal ≤ pCyld ω M) ∧
        (∀ ω M₁ M₂, M₁ ≤ M₂ → pCyld ω M₂ ≤ pCyld ω M₁) := by
    intro d
    have hcyl_exists : ∀ ω M, ∃ l ∈ Set.Icc (0 : ℝ) 1,
        Filter.Tendsto (fun k => Pcyl d (φ k) ω M) Filter.atTop (nhds l) := by
      intro ω M
      obtain ⟨idx, hidx⟩ := henc ⟨d, Sum.inl (ω, M)⟩
      obtain ⟨l, hl, hlim⟩ := hφ_lim idx
      exact ⟨l, hl, by simpa [f, hidx] using hlim⟩
    have hmarg_exists : ∀ i k, ∃ l ∈ Set.Icc (0 : ℝ) 1,
        Filter.Tendsto (fun t => ((μ d (φ t)).toOuterMeasure {x | x.1 i = k}).toReal)
          Filter.atTop (nhds l) := by
      intro i k
      obtain ⟨idx, hidx⟩ := henc ⟨d, Sum.inr (i, k)⟩
      obtain ⟨l, hl, hlim⟩ := hφ_lim idx
      exact ⟨l, hl, by simpa [f, hidx] using hlim⟩
    let pCyld (ω : ExtSpace (ι d) (κ d)) (M : ℕ) : ℝ := Classical.choose (hcyl_exists ω M)
    have hpCyl_mem : ∀ ω M, pCyld ω M ∈ Set.Icc (0 : ℝ) 1 :=
      fun ω M => (Classical.choose_spec (hcyl_exists ω M)).1
    have hpCyl_lim : ∀ ω M, Filter.Tendsto (fun k => Pcyl d (φ k) ω M) Filter.atTop (nhds (pCyld ω M)) :=
      fun ω M => (Classical.choose_spec (hcyl_exists ω M)).2
    let pMarg (i : ι d) (k : ℤ) : ℝ := Classical.choose (hmarg_exists i k)
    have hpMarg_mem : ∀ i k, pMarg i k ∈ Set.Icc (0 : ℝ) 1 :=
      fun i k => (Classical.choose_spec (hmarg_exists i k)).1
    have hpMarg_lim : ∀ i k,
        Filter.Tendsto (fun t => ((μ d (φ t)).toOuterMeasure {x | x.1 i = k}).toReal)
          Filter.atTop (nhds (pMarg i k)) :=
      fun i k => (Classical.choose_spec (hmarg_exists i k)).2
    have hPcyl_anti : ∀ n ω {M₁ M₂}, M₁ ≤ M₂ → Pcyl d n ω M₂ ≤ Pcyl d n ω M₁ := fun n ω _ _ hM =>
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (houter_le_one d n _))
        ((μ d n).toOuterMeasure.mono (fun x hx => cylMatch_anti hM ω x hx))
    have hpCyl_anti : ∀ ω {M₁ M₂}, M₁ ≤ M₂ → pCyld ω M₂ ≤ pCyld ω M₁ := fun ω _ _ hM =>
      le_of_tendsto_of_tendsto (hpCyl_lim ω _) (hpCyl_lim ω _)
        (Filter.Eventually.of_forall (fun k => hPcyl_anti (φ k) ω hM))
    let p (ω : ExtSpace (ι d) (κ d)) : ℝ := ⨅ M : ℕ, pCyld ω M
    have hp_bdd : ∀ ω, BddBelow (Set.range (pCyld ω)) :=
      fun ω => ⟨0, by rintro _ ⟨M, rfl⟩; exact (hpCyl_mem ω M).1⟩
    have hp_le : ∀ ω M, p ω ≤ pCyld ω M := fun ω M => ciInf_le (hp_bdd ω) M
    have hp_nonneg : ∀ ω, 0 ≤ p ω := fun ω => le_ciInf (fun M => (hpCyl_mem ω M).1)
    have hp_lim : ∀ ω, Filter.Tendsto (fun M => pCyld ω M) Filter.atTop (nhds (p ω)) :=
      fun ω => tendsto_atTop_ciInf (fun _ _ h => hpCyl_anti ω h) (hp_bdd ω)
    have hsum_box : ∀ M, ∑ ω ∈ extBox M, pCyld ω M = 1 := by
      intro M
      have hfin_eq : ∀ n, ∑ ω ∈ extBox M, Pcyl d n ω M = 1 := by
        intro n
        have hsum_enn : ∑ ω ∈ extBox M, (μ d n).toOuterMeasure {x | cylMatch M ω x} = 1 := by
          have hpart : ∀ x : FinSpace (ι d) (κ d),
              ∑ ω ∈ extBox M, ({x' : FinSpace (ι d) (κ d) | cylMatch M ω x'}.indicator (μ d n) x) = μ d n x := by
            intro x
            obtain ⟨ω₀, ⟨hω₀b, hω₀m⟩, hω₀u⟩ := exists_unique_cylMatch M x
            rw [Finset.sum_eq_single ω₀]
            · simp [hω₀m]
            · intro ω hω hne
              have : ¬ cylMatch M ω x := fun hm => hne (hω₀u ω ⟨hω, hm⟩)
              simp [this]
            · intro hnot; exact (hnot hω₀b).elim
          simp only [PMF.toOuterMeasure_apply]
          calc ∑ ω ∈ extBox M, ∑' x, ({x' | cylMatch M ω x'}.indicator (μ d n) x)
              = ∑' x, ∑ ω ∈ extBox M, ({x' | cylMatch M ω x'}.indicator (μ d n) x) :=
                (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm
            _ = ∑' x, μ d n x := by congr 1; funext x; exact hpart x
            _ = 1 := PMF.tsum_coe (μ d n)
        calc ∑ ω ∈ extBox M, Pcyl d n ω M
            = (∑ ω ∈ extBox M, (μ d n).toOuterMeasure {x | cylMatch M ω x}).toReal :=
              (ENNReal.toReal_sum (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (houter_le_one d n _))).symm
          _ = 1 := by rw [hsum_enn, ENNReal.toReal_one]
      have hlim_s := tendsto_finsetSum (extBox M) (fun ω _ => hpCyl_lim ω M)
      rw [show (fun k => ∑ ω ∈ extBox M, Pcyl d (φ k) ω M) = fun _ => (1 : ℝ) from funext (fun k => hfin_eq (φ k))] at hlim_s
      exact tendsto_nhds_unique hlim_s tendsto_const_nhds
    have hsum_le_one : ∀ S : Finset (ExtSpace (ι d) (κ d)), ∑ ω ∈ S, p ω ≤ 1 := by
      intro S
      let M : ℕ := S.sup (fun ω => Finset.univ.sup (fun i =>
        match ω.1 i with | ⊥ => 0 | ⊤ => 0 | (k : ℤ) => k.natAbs))
      have hSsub : S ⊆ extBox M := by
        intro ω hω; rw [mem_extBox_iff]; intro i
        cases h : ω.1 i using WithBot.recBotCoe with
        | bot => trivial
        | coe b =>
          cases b using WithTop.recTopCoe with
          | top => trivial
          | coe k =>
            change |k| ≤ (M : ℤ)
            have h1 : k.natAbs ≤ Finset.univ.sup (fun j =>
                match ω.1 j with | ⊥ => 0 | ⊤ => 0 | (z : ℤ) => z.natAbs) := by
              have hle := Finset.le_sup (f := fun j =>
                match ω.1 j with | ⊥ => 0 | ⊤ => 0 | (z : ℤ) => z.natAbs) (Finset.mem_univ i)
              rw [h] at hle; exact hle
            have h2 := Finset.le_sup (f := fun ω' => Finset.univ.sup (fun j =>
                match ω'.1 j with | ⊥ => 0 | ⊤ => 0 | (z : ℤ) => z.natAbs)) hω
            have h3 : k.natAbs ≤ M := h1.trans h2
            have : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k
            omega
      calc ∑ ω ∈ S, p ω
          ≤ ∑ ω ∈ S, pCyld ω M := Finset.sum_le_sum (fun ω _ => hp_le ω M)
        _ ≤ ∑ ω ∈ extBox M, pCyld ω M :=
            Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun ω _ _ => (hpCyl_mem ω M).1)
        _ = 1 := hsum_box M
    have hmarg_summable : ∀ i : ι d, Summable (pMarg i) := by
      intro i
      refine summable_of_sum_le (c := 1) (fun k => (hpMarg_mem i k).1) (fun T => ?_)
      refine le_of_tendsto (tendsto_finsetSum T (fun k _ => hpMarg_lim i k))
        (Filter.Eventually.of_forall fun t => ?_)
      have hsum_enn : ∑ k ∈ T, (μ d (φ t)).toOuterMeasure {x | x.1 i = k} ≤ 1 := by
        simp only [PMF.toOuterMeasure_apply]
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        calc ∑' x, ∑ k ∈ T, ({x' | x'.1 i = k}.indicator (μ d (φ t)) x)
            ≤ ∑' x, μ d (φ t) x := ENNReal.tsum_le_tsum (fun x => by
              by_cases hx : x.1 i ∈ T
              · rw [Finset.sum_eq_single (x.1 i)]
                · simp
                · intro k _ hk; simp [Ne.symm hk]
                · intro hnot; exact (hnot hx).elim
              · rw [Finset.sum_eq_zero (fun k hk => by simp [show x.1 i ≠ k from fun e => hx (e ▸ hk)])]
                exact bot_le)
          _ = 1 := PMF.tsum_coe _
      calc ∑ k ∈ T, ((μ d (φ t)).toOuterMeasure {x | x.1 i = k}).toReal
          = (∑ k ∈ T, (μ d (φ t)).toOuterMeasure {x | x.1 i = k}).toReal :=
            (ENNReal.toReal_sum (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (houter_le_one d (φ t) _))).symm
        _ ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top hsum_enn).trans_eq ENNReal.toReal_one
    have hp_total_ge : ∀ ε > 0, ∃ M₀ : ℕ, 1 - ε ≤ ∑ ω ∈ extBox M₀, p ω := by
      intro ε hε
      let cardι := Fintype.card (ι d)
      by_cases hd0 : cardι = 0
      · refine ⟨0, ?_⟩
        have hcard : IsEmpty (ι d) := Fintype.card_eq_zero_iff.mp hd0
        have hconst : ∀ ω M, pCyld ω M = pCyld ω 0 := fun ω M =>
          tendsto_nhds_unique (hpCyl_lim ω M) (by
            have heq_f : (fun k => Pcyl d (φ k) ω 0) = (fun k => Pcyl d (φ k) ω M) := by
              funext k; dsimp [Pcyl]; congr 2; ext x
              simp only [Set.mem_ofPred_eq, cylMatch]
              constructor <;> rintro ⟨_, h2⟩ <;> exact ⟨fun i => IsEmpty.elim hcard i, h2⟩
            rw [← heq_f]; exact hpCyl_lim ω 0)
        have hp_eq : ∀ ω, p ω = pCyld ω 0 := fun ω =>
          tendsto_nhds_unique (hp_lim ω) (by simpa [hconst ω] using tendsto_const_nhds)
        calc 1 - ε ≤ 1 := by linarith
          _ = ∑ ω ∈ extBox 0, pCyld ω 0 := (hsum_box 0).symm
          _ = ∑ ω ∈ extBox 0, p ω := by simp [hp_eq]
      · have hd_pos : (0 : ℝ) < cardι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
        have htail_i : ∀ i : ι d, ∃ R : ℕ,
            ∀ M > R, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(R : ℤ)) (R : ℤ)),
              pMarg i k ≤ ε / cardι := by
          intro i
          have hs := hmarg_summable i
          have hmono : Filter.Tendsto (fun R : ℕ => Finset.Icc (-(R : ℤ)) (R : ℤ))
              Filter.atTop Filter.atTop := by
            rw [Filter.tendsto_atTop_atTop]; intro S
            refine ⟨S.sup (fun k => k.natAbs), fun R hR k hk => ?_⟩
            have h1 := (Finset.le_sup (f := fun z : ℤ => z.natAbs) hk).trans hR
            rw [Finset.mem_Icc]
            have : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k; omega
          have hbox_tend := hs.hasSum.comp hmono
          rw [Metric.tendsto_atTop] at hbox_tend
          obtain ⟨R, hR⟩ := hbox_tend (ε / cardι) (div_pos hε hd_pos)
          refine ⟨R, fun M hM => ?_⟩
          have hsub : Finset.Icc (-(R : ℤ)) (R : ℤ) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
            Finset.Icc_subset_Icc (by omega) (by omega)
          have hsum_eq := Finset.sum_sdiff hsub (f := pMarg i)
          have hle_tsum := hs.sum_le_tsum (Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun k _ => (hpMarg_mem i k).1)
          have hclose := hR R le_rfl; rw [Real.dist_eq, abs_lt] at hclose
          have hge_lo : ∑' k, pMarg i k - ε / cardι < ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), pMarg i k := by
            dsimp [Function.comp] at hclose; linarith
          linarith
        choose R hR using htail_i
        let M₀ : ℕ := Finset.univ.sup R
        refine ⟨M₀, ?_⟩
        have hlower_M : ∀ M > M₀, 1 - ε ≤ ∑ ω ∈ extBox M₀, pCyld ω M := by
          intro M hM
          have hfin_bound : ∀ n,
              1 - ∑ i : ι d, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                ((μ d n).toOuterMeasure {x | x.1 i = k}).toReal
              ≤ ∑ ω ∈ extBox M₀, Pcyl d n ω M := by
            intro n
            have hcov_enn : (1 : ℝ≥0∞) ≤
                (∑ ω ∈ extBox M₀, (μ d n).toOuterMeasure {x | cylMatch M ω x}) +
                ∑ i : ι d, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                  (μ d n).toOuterMeasure {x | x.1 i = k} := by
              rw [← PMF.tsum_coe (μ d n)]
              simp only [PMF.toOuterMeasure_apply]
              rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
              have h2 : ∑ i : ι d, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                  ∑' x, ({x' | x'.1 i = k}.indicator (μ d n) x) =
                  ∑' x, ∑ i : ι d, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                    ({x' | x'.1 i = k}.indicator (μ d n) x) := by
                calc _ = ∑ i : ι d, ∑' x, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                          ({x' | x'.1 i = k}.indicator (μ d n) x) := by
                          congr 1; funext i; exact (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm
                  _ = _ := (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm
              rw [h2, ← ENNReal.tsum_add]
              refine ENNReal.tsum_le_tsum (fun x => ?_)
              by_cases hbad : ∃ i : ι d, x.1 i ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ))
              · obtain ⟨i₀, hi₀⟩ := hbad
                calc μ d n x
                    = ({x' | x'.1 i₀ = x.1 i₀}.indicator (μ d n) x) := by simp
                  _ ≤ ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                        ({x' | x'.1 i₀ = k}.indicator (μ d n) x) :=
                      Finset.single_le_sum (f := fun k => ({x' | x'.1 i₀ = k}.indicator (μ d n) x))
                        (fun _ _ => bot_le) hi₀
                  _ ≤ ∑ i : ι d, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                        ({x' | x'.1 i = k}.indicator (μ d n) x) :=
                      Finset.single_le_sum
                        (f := fun i => ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                          ({x' | x'.1 i = k}.indicator (μ d n) x))
                        (fun _ _ => bot_le) (Finset.mem_univ i₀)
                  _ ≤ _ := le_add_self
              · push Not at hbad
                let ω : ExtSpace (ι d) (κ d) := (fun i =>
                  if x.1 i < -(M₀ : ℤ) then ⊥
                  else if (M₀ : ℤ) < x.1 i then ⊤
                  else (x.1 i : EInt), x.2)
                have hω_box : ω ∈ extBox M₀ := by
                  rw [mem_extBox_iff]; intro i; dsimp [ω]; split_ifs with h1 h2
                  · trivial
                  · trivial
                  · change |x.1 i| ≤ (M₀ : ℤ); rw [abs_le]; omega
                have hω_match : cylMatch M ω x := by
                  refine ⟨fun i => ?_, rfl⟩; dsimp [ω]
                  have hnot := hbad i
                  simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and] at hnot
                  split_ifs with h1 h2
                  · change x.1 i < -(M : ℤ); by_contra hge; exact hnot (by omega) (by omega)
                  · change (M : ℤ) < x.1 i; by_contra hle; exact hnot (by omega) (by omega)
                  · rfl
                calc μ d n x
                    = ({x' | cylMatch M ω x'}.indicator (μ d n) x) := by simp [hω_match]
                  _ ≤ ∑ ω' ∈ extBox M₀, ({x' | cylMatch M ω' x'}.indicator (μ d n) x) :=
                      Finset.single_le_sum (f := fun ω' => ({x' | cylMatch M ω' x'}.indicator (μ d n) x))
                        (fun _ _ => bot_le) hω_box
                  _ ≤ _ := le_self_add
            have hfin_enn : ∀ s, (μ d n).toOuterMeasure s ≠ ⊤ := fun s =>
              ne_top_of_le_ne_top ENNReal.one_ne_top (houter_le_one d n s)
            have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨
              ENNReal.sum_ne_top.mpr (fun _ _ => hfin_enn _),
              ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => hfin_enn _))⟩) hcov_enn
            rw [ENNReal.toReal_one, ENNReal.toReal_add
              (ENNReal.sum_ne_top.mpr (fun _ _ => hfin_enn _))
              (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => hfin_enn _))),
              ENNReal.toReal_sum (fun _ _ => hfin_enn _),
              ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr (fun _ _ => hfin_enn _))] at htoReal
            have hinner : ∑ i : ι d, (∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                (μ d n).toOuterMeasure {x | x.1 i = k}).toReal =
                ∑ i : ι d, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
                  ((μ d n).toOuterMeasure {x | x.1 i = k}).toReal := by
              congr 1; funext i; exact ENNReal.toReal_sum (fun _ _ => hfin_enn _)
            rw [hinner] at htoReal; linarith
          have hlim_lhs := (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_finsetSum (Finset.univ : Finset (ι d)) (fun i _ =>
              tendsto_finsetSum ((Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)))
                (fun k _ => hpMarg_lim i k)))
          have hlim_rhs := tendsto_finsetSum (extBox M₀) (fun ω _ => hpCyl_lim ω M)
          have hlim_ineq := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
            (Filter.Eventually.of_forall (fun t => hfin_bound (φ t)))
          have herr_le : ∑ i : ι d, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)),
              pMarg i k ≤ ε := by
            calc _ ≤ ∑ i : ι d, ∑ k ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)) \ (Finset.Icc (-(R i : ℤ)) (R i : ℤ)), pMarg i k := by
                    refine Finset.sum_le_sum (fun i _ => ?_)
                    have hRi : R i ≤ M₀ := Finset.le_sup (Finset.mem_univ i)
                    exact Finset.sum_le_sum_of_subset_of_nonneg
                      (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.Icc_subset_Icc (by omega) (by omega)))
                      (fun k _ _ => (hpMarg_mem i k).1)
              _ ≤ ∑ _i : ι d, (ε / cardι) :=
                  Finset.sum_le_sum (fun i _ => hR i M (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hM))
              _ = cardι * (ε / cardι) := by simp [cardι]
              _ = ε := mul_div_cancel₀ ε hd_pos.ne'
          linarith
        exact ge_of_tendsto (tendsto_finsetSum (extBox M₀) (fun ω _ => hp_lim ω))
          (Filter.eventually_atTop.mpr ⟨M₀ + 1, fun M hM => hlower_M M (by omega)⟩)
    have hsum_enn_one : ∑' ω : ExtSpace (ι d) (κ d), ENNReal.ofReal (p ω) = 1 := by
      have hp_summable : Summable p := summable_of_sum_le hp_nonneg hsum_le_one
      have hp_tsum_eq : ∑' ω, p ω = 1 := by
        apply le_antisymm (Real.tsum_le_of_sum_le hp_nonneg hsum_le_one)
        refine le_of_forall_pos_le_add (fun ε hε => ?_)
        obtain ⟨M₀, hM₀⟩ := hp_total_ge ε hε
        linarith [hp_summable.sum_le_tsum (extBox M₀) (fun ω _ => hp_nonneg ω)]
      rw [← ENNReal.ofReal_tsum_of_nonneg hp_nonneg hp_summable, hp_tsum_eq, ENNReal.ofReal_one]
    let νd : PMF (ExtSpace (ι d) (κ d)) :=
      ⟨fun ω => ENNReal.ofReal (p ω), hsum_enn_one ▸ CompleteLattice.summable.hasSum⟩
    have hν_toReal : ∀ ω, (νd ω).toReal = p ω := fun ω => ENNReal.toReal_ofReal (hp_nonneg ω)
    exact ⟨νd, pCyld, hpCyl_lim, fun ω => by simpa [hν_toReal] using hp_lim ω,
      fun ω M => by simpa [hν_toReal] using hp_le ω M,
      fun ω _ _ hM => hpCyl_anti ω hM⟩
  choose ν pCyl hpCyl_lim hp_lim hp_le hpCyl_anti using hdim
  exact ⟨φ, ν, pCyl, hφ_mono, fun d ω M => by simpa [hPcyl_eq] using hpCyl_lim d ω M,
    hp_lim, hp_le, hpCyl_anti⟩

/-! ### 2. Dimension-0 flagged times = hits along the maximal chain -/

/-- In dimension 0, for a `chain (L + 1)`-free family `F` with all ranks in `[l, u]`
and `1 ≤ l ≤ u < w ≤ n`, the distinct flagged chain-label times coincide with the
hit ranks `{t ≤ n | V_t ∈ F}`. -/
lemma flaggedTimes_eq_hits {Ps : List FinPoset} {L n l u w : ℕ}
    (hw : w ≤ n) (hl_pos : 1 ≤ l) (hu_lt_w : u < w)
    (F : Finset (Finset (Fin n)))
    (havoid : Avoids (FinPoset.chain (L + 1)) F)
    (hrank : ∀ X ∈ F, l ≤ X.card ∧ X.card ≤ u)
    (π : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun c : Fin L =>
      colSet (Nat.zero_le n) π ∅ (occTime (Ps := Ps) (Nat.zero_le n) (by omega : w + 0 ≤ n) F π (.chain c) ∅) ∈ F)).image
      (fun c : Fin L => occTime (Ps := Ps) (Nat.zero_le n) (by omega : w + 0 ≤ n) F π (.chain c) ∅) =
    (Finset.range (n + 1)).filter (fun t => colSet (Nat.zero_le n) π ∅ t ∈ F) := by
  classical
  ext t
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨c, hmem, rfl⟩
    have hle : occTime (Ps := Ps) (Nat.zero_le n) (by omega : w + 0 ≤ n) F π (.chain c) ∅ ≤ w := by
      simpa using occTime_le_cutoff (Ps := Ps) (Nat.zero_le n) (by omega : w + 0 ≤ n) F π (.chain c) ∅
    exact ⟨by omega, hmem⟩
  · rintro ⟨ht_lt, hmem⟩
    have ht_le : t ≤ n := by omega
    have hcard_t : (colSet (Nat.zero_le n) π ∅ t).card = t := by
      simpa using card_colSet (Nat.zero_le n) π ∅ ht_le
    have htu : t ≤ u := by rw [← hcard_t]; exact (hrank _ hmem).2
    have htl : l ≤ t := by rw [← hcard_t]; exact (hrank _ hmem).1
    -- Let `k` be the largest chain length in `F ∩ 2^{V_t}`; then `1 ≤ k ≤ L`.
    let hasChain (k : ℕ) (X : Finset (Fin n)) : Prop :=
      HasWeakCopyRel (fun (a b : Fin k) => a < b) (fun A B => A ⊂ B) (fun A => A ∈ F ∧ A ⊆ X)
    let chainLens : Finset ℕ :=
      (Finset.range (L + 1)).filter (fun k => hasChain k (colSet (Nat.zero_le n) π ∅ t))
    have hL_pos : 1 ≤ L := by
      by_contra hL0
      have h0 : L = 0 := by omega
      subst h0
      exact havoid ⟨fun _ => colSet (Nat.zero_le n) π ∅ t,
        fun a b _ => (Fin.eq_zero a).trans (Fin.eq_zero b).symm,
        fun _ => hmem, fun a b h => by
          have : a = b := (Fin.eq_zero a).trans (Fin.eq_zero b).symm
          exact (ne_of_lt h this).elim⟩
    have h1_in : 1 ∈ chainLens := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      exact ⟨fun _ => colSet (Nat.zero_le n) π ∅ t,
        fun a b _ => (Fin.eq_zero a).trans (Fin.eq_zero b).symm,
        fun _ => ⟨hmem, Finset.Subset.rfl⟩,
        fun a b h => by
          have : a = b := (Fin.eq_zero a).trans (Fin.eq_zero b).symm
          exact (ne_of_lt h this).elim⟩
    let k : ℕ := chainLens.max' ⟨1, h1_in⟩
    have hk_in : k ∈ chainLens := Finset.max'_mem chainLens ⟨1, h1_in⟩
    have hk_pos : 1 ≤ k := Finset.le_max' chainLens 1 h1_in
    have hk_le : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_in).1)
    have hk_has : hasChain k (colSet (Nat.zero_le n) π ∅ t) := (Finset.mem_filter.mp hk_in).2
    let c : Fin L := ⟨k - 1, by omega⟩
    have hocc_eq : occTime (Ps := Ps) (Nat.zero_le n) (by omega : w + 0 ≤ n) F π (.chain c) ∅ = t := by
      apply le_antisymm
      · rw [occTime_le_iff]; right
        have hkeq : c.val + 1 = k := by dsimp [c]; omega
        obtain ⟨f, hfinj, hfmem, hflt⟩ := hk_has
        exact ⟨fun i => f ⟨i.val, hkeq ▸ i.isLt⟩,
          fun i j h => Fin.ext (congrArg (fun x : Fin k => x.val) (hfinj h)),
          fun i => hfmem _,
          fun i j h => hflt _ _ (by show i.val < j.val; exact h)⟩
      · by_contra hlt; push Not at hlt
        have hspec := occTime_spec (Ps := Ps) (Nat.zero_le n) (by omega : w + 0 ≤ n) F π (.chain c) ∅
        rcases hspec with hcut | ⟨f, hfinj, hfmem, hflt⟩
        · have hle : occTime (Ps := Ps) (Nat.zero_le n) (by omega : w + 0 ≤ n) F π (.chain c) ∅ ≤ n := by omega
          have := card_colSet (Nat.zero_le n) π ∅ hle
          simp at this; omega
        · -- Extend `f` by appending `V_t ∈ F` to get a `(k + 1)`-chain in `F ∩ 2^{V_t}`!
          have hsub_t : colSet (Nat.zero_le n) π ∅ (occTime (Ps := Ps) (Nat.zero_le n) (by omega : w + 0 ≤ n) F π (.chain c) ∅) ⊂
              colSet (Nat.zero_le n) π ∅ t := by
            refine ssubset_iff_subset_ne.mpr ⟨colSet_mono_time (Nat.zero_le n) π ∅ hlt.le, ?_⟩
            intro heq
            have hc := congrArg Finset.card heq
            rw [card_colSet (Nat.zero_le n) π ∅ (by omega), card_colSet (Nat.zero_le n) π ∅ ht_le] at hc
            omega
          have hkeq : c.val + 1 = k := by dsimp [c]; omega
          let g : Fin (k + 1) → Finset (Fin n) := fun i =>
            if hi : i.val < k then f ⟨i.val, hkeq.symm ▸ hi⟩
            else colSet (Nat.zero_le n) π ∅ t
          have hss_g : ∀ i : Fin k, f ⟨i.val, hkeq.symm ▸ i.isLt⟩ ⊂ colSet (Nat.zero_le n) π ∅ t :=
            fun i => ssubset_of_subset_of_ssubset (hfmem _).2 hsub_t
          have hkp1_has : hasChain (k + 1) (colSet (Nat.zero_le n) π ∅ t) := by
            refine ⟨g, ?_, ?_, ?_⟩
            · intro i j hij
              by_cases hi : i.val < k <;> by_cases hj : j.val < k
              · simp only [g, hi, hj, ↓reduceDIte] at hij
                exact Fin.ext (congrArg (fun x : Fin (c.val + 1) => x.val) (hfinj hij))
              · exfalso; simp only [g, hi, hj, ↓reduceDIte] at hij
                exact (hss_g ⟨i.val, hi⟩).ne hij
              · exfalso; simp only [g, hi, hj, ↓reduceDIte] at hij
                exact (hss_g ⟨j.val, hj⟩).ne hij.symm
              · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
            · intro i
              by_cases hi : i.val < k
              · simp only [g, hi, ↓reduceDIte]
                exact ⟨(hfmem _).1, (hss_g ⟨i.val, hi⟩).subset⟩
              · simp only [g, hi, ↓reduceDIte]
                exact ⟨hmem, Finset.Subset.rfl⟩
            · intro i j hij
              have hj_lt : j.val < k + 1 := j.isLt
              by_cases hi : i.val < k <;> by_cases hj : j.val < k
              · simp only [g, hi, hj, ↓reduceDIte]
                exact hflt _ _ (Fin.mk_lt_mk.mpr (Fin.mk_lt_mk.mp hij))
              · simp only [g, hi, hj, ↓reduceDIte]
                exact hss_g ⟨i.val, hi⟩
              · exfalso; have := Fin.mk_lt_mk.mp hij; omega
              · exfalso; have := Fin.mk_lt_mk.mp hij; omega
          by_cases hkL : k = L
          · rw [hkL] at hkp1_has
            obtain ⟨f', hf'inj, hf'mem, hf'lt⟩ := hkp1_has
            exact havoid ⟨f', hf'inj, fun i => (hf'mem i).1, hf'lt⟩
          · have hmem_kp1 : k + 1 ∈ chainLens :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkp1_has⟩
            have := Finset.le_max' chainLens (k + 1) hmem_kp1
            omega
    exact ⟨c, hocc_eq ▸ hmem, hocc_eq⟩

end PosetConvergence
