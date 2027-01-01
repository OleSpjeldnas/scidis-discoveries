import PosetConvergence.ExtractionConsistency

open scoped BigOperators ENNReal

namespace PosetConvergence

/-! ## Section 1 (Part 5): Group Decomposition, Transition Avoidance, and `extraction_theorem` -/

/-! ### 1. Distinct Flagged Hits in Dimension 0 -/

/-- Number of distinct times in column `∅` at which some chain label `c : Fin L` is flagged. -/
noncomputable def distinctFlaggedHits {Ps : List FinPoset} {L : ℕ}
    (ω : ExtSpace (DataI Ps L 0) (DataK L 0)) : ℕ :=
  letI := Classical.propDecidable
  let flagged : Finset (Fin L) := Finset.univ.filter (fun c => ω.2 (c, ∅) = true)
  -- Two flagged labels share the same time iff their pairwise difference is `0`.
  (flagged.filter (fun c => ∀ c' ∈ flagged, c' < c → ω.1 ((.chain c', ∅), (.chain c, ∅)) ≠ (0 : EInt))).card

lemma distinctFlaggedHits_le_L {Ps : List FinPoset} {L : ℕ}
    (ω : ExtSpace (DataI Ps L 0) (DataK L 0)) :
    distinctFlaggedHits ω ≤ L := by
  unfold distinctFlaggedHits
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin L)

lemma distinctFlaggedHits_truncExt {Ps : List FinPoset} {L M : ℕ} (hM : 1 ≤ M)
    (ω : ExtSpace (DataI Ps L 0) (DataK L 0)) :
    distinctFlaggedHits (truncExt M ω) = distinctFlaggedHits ω := by
  have hzero : ∀ a : EInt, truncEInt M a = (0 : EInt) ↔ a = (0 : EInt) := by
    intro a
    cases a using WithBot.recBotCoe with
    | bot => simp [truncEInt]
    | coe b =>
      cases b using WithTop.recTopCoe with
      | top => simp [truncEInt]
      | coe k =>
        dsimp only [truncEInt]
        split_ifs with h1 h2
        · constructor
          · intro hc; exact (WithBot.bot_ne_coe hc).elim
          · intro hc; have := eint_coe_injective hc; omega
        · constructor
          · intro hc; exact (WithTop.top_ne_coe (WithBot.coe_injective hc)).elim
          · intro hc; have := eint_coe_injective hc; omega
        · rfl
  unfold distinctFlaggedHits
  dsimp only
  congr 1
  ext c
  constructor
  · intro hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    change (truncExt M ω).2 (c, ∅) = true ∧ _ at hc
    exact ⟨hc.1, fun c' hc' hlt => mt (hzero _).mpr (hc.2 c' hc' hlt)⟩
  · intro hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    refine ⟨hc.1, fun c' hc' hlt => mt (hzero _).mp (hc.2 c' ?_ hlt)⟩
    exact hc'

/-- On finite-sample data in dimension `0`, `distinctFlaggedHits` equals the cardinality of
the image of flagged chain-label occurrence times. -/
lemma distinctFlaggedHits_sampleData {Ps : List FinPoset} {L n w : ℕ}
    (hw : w + 0 ≤ n) (F : Finset (Finset (Fin n))) (π : Equiv.Perm (Fin n)) :
    distinctFlaggedHits (embedFin (sampleData (Ps := Ps) (L := L) (Nat.zero_le n) hw F π)) =
    ((Finset.univ.filter (fun c : Fin L =>
      colSet (Nat.zero_le n) π ∅ (occTime (Ps := Ps) (Nat.zero_le n) hw F π (.chain c) ∅) ∈ F)).image
      (fun c : Fin L => occTime (Ps := Ps) (Nat.zero_le n) hw F π (.chain c) ∅)).card := by
  classical
  let t : Fin L → ℕ := fun c => occTime (Ps := Ps) (Nat.zero_le n) hw F π (.chain c) ∅
  let flagged : Finset (Fin L) := Finset.univ.filter (fun c => colSet (Nat.zero_le n) π ∅ (t c) ∈ F)
  have hflag_eq : Finset.univ.filter (fun c : Fin L =>
      (embedFin (sampleData (Ps := Ps) (L := L) (Nat.zero_le n) hw F π)).2 (c, ∅) = true) = flagged := by
    ext c; simp [flagged, t, embedFin, sampleData]
  have hzero_eq : ∀ c₁ c₂ : Fin L,
      (embedFin (sampleData (Ps := Ps) (L := L) (Nat.zero_le n) hw F π)).1 ((.chain c₁, ∅), (.chain c₂, ∅)) = (0 : EInt) ↔
      t c₁ = t c₂ := by
    intro c₁ c₂
    change (((t c₁ : ℤ) - (t c₂ : ℤ) : ℤ) : EInt) = ((0 : ℤ) : EInt) ↔ t c₁ = t c₂
    constructor
    · intro h; have := eint_coe_injective h; omega
    · intro h; rw [h, sub_self]
  have hcard_eq : (flagged.filter (fun c => ∀ c' ∈ flagged, c' < c → t c' ≠ t c)).card =
      (flagged.image t).card := by
    refine Finset.card_bij (fun c _ => t c) ?_ ?_ ?_
    · intro c hc; exact Finset.mem_image_of_mem t (Finset.mem_filter.mp hc).1
    · intro c₁ hc₁ c₂ hc₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Finset.mem_filter.mp hc₂).2 c₁ (Finset.mem_filter.mp hc₁).1 hlt heq
      · exact (Finset.mem_filter.mp hc₁).2 c₂ (Finset.mem_filter.mp hc₂).1 hgt heq.symm
    · intro r hr
      obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hr
      let fiber := flagged.filter (fun c => t c = t c₀)
      have hne : fiber.Nonempty := ⟨c₀, Finset.mem_filter.mpr ⟨hc₀, rfl⟩⟩
      let cmin := fiber.min' hne
      have hcm_in : cmin ∈ fiber := Finset.min'_mem fiber hne
      refine ⟨cmin, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hcm_in).1, ?_⟩,
        (Finset.mem_filter.mp hcm_in).2⟩
      intro c' hc' hlt heq
      have hc'_in : c' ∈ fiber := Finset.mem_filter.mpr ⟨hc', heq.trans (Finset.mem_filter.mp hcm_in).2⟩
      exact not_lt_of_ge (Finset.min'_le fiber c' hc'_in) hlt
  have h1 : distinctFlaggedHits (embedFin (sampleData (Ps := Ps) (L := L) (Nat.zero_le n) hw F π)) =
      (flagged.filter (fun c => ∀ c' ∈ flagged, c' < c → t c' ≠ t c)).card := by
    unfold distinctFlaggedHits
    dsimp only
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hfl_iff : ∀ a : Fin L,
        (embedFin (sampleData (Ps := Ps) (L := L) (Nat.zero_le n) hw F π)).2 (a, ∅) = true ↔ a ∈ flagged := by
      intro a; rw [← hflag_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hfl_iff c).mp h1, fun c' h1' hlt => mt (hzero_eq c' c).mpr (h2 c' ((hfl_iff c').mpr h1') hlt)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hfl_iff c).mpr h1, fun c' h1' hlt => mt (hzero_eq c' c).mp (h2 c' ((hfl_iff c').mp h1') hlt)⟩
  convert h1.trans hcard_eq

/-- Every finite poset `P` with `P.n ≤ L` satisfies `Avoids P F → Avoids (chain (L + 1)) F`. -/
lemma avoids_chain_of_avoids_poset {P : FinPoset} {L n : ℕ} (hPL : P.n ≤ L)
    {F : Finset (Finset (Fin n))} (hF : Avoids P F) : Avoids (FinPoset.chain (L + 1)) F := by
  rintro ⟨f, hfinj, hfmem, hflt⟩
  obtain ⟨e, he⟩ := P.exists_linear_extension
  refine hF ⟨fun x => f ⟨(e x).val, Nat.lt_succ_of_lt (lt_of_lt_of_le (e x).isLt hPL)⟩, ?_, fun x => hfmem _, ?_⟩
  · intro x y hxy
    have h1 := congrArg Fin.val (hfinj hxy)
    exact e.injective (Fin.ext h1)
  · intro x y hxy
    exact hflt _ _ (by show (e x).val < (e y).val; exact he x y hxy)

/-- In dimension `0`, the expected number of distinct flagged hits equals `lubellMass`. -/
lemma expect_hits_samplePMF {Ps : List FinPoset} {L n l u w : ℕ}
    (hL_ge : ∀ P ∈ Ps, P.n ≤ L) (hPs : Ps ≠ [])
    (hw : w + 0 ≤ n) (hl_pos : 1 ≤ l) (hu_lt_w : u < w)
    (F : Finset (Finset (Fin n))) (hFav : AvoidsList Ps F)
    (hFrk : ∀ X ∈ F, l ≤ X.card ∧ X.card ≤ u) :
    ∑' x, (samplePMF (Ps := Ps) (L := L) (Nat.zero_le n) hw F x).toReal *
      (distinctFlaggedHits (embedFin x) : ℝ) = lubellMass n F := by
  classical
  obtain ⟨P₀, hP₀⟩ := List.exists_mem_of_ne_nil Ps hPs
  have hav_chain : Avoids (FinPoset.chain (L + 1)) F :=
    avoids_chain_of_avoids_poset (hL_ge P₀ hP₀) (hFav P₀ hP₀)
  rw [samplePMF_expect]
  have hsum_eq : ∑ π : Equiv.Perm (Fin n),
      (distinctFlaggedHits (embedFin (sampleData (Ps := Ps) (L := L) (Nat.zero_le n) hw F π)) : ℝ) =
      ∑ π : Equiv.Perm (Fin n),
        (((Finset.range (n + 1)).filter (fun t => colSet (Nat.zero_le n) π ∅ t ∈ F)).card : ℝ) := by
    refine Finset.sum_congr rfl (fun π _ => ?_)
    rw [distinctFlaggedHits_sampleData hw F π,
      flaggedTimes_eq_hits (by omega : w ≤ n) hl_pos hu_lt_w F hav_chain hFrk π]
  rw [hsum_eq]
  -- Swap sum over `π` and `t ∈ range (n + 1)`: each set `X ∈ F` of size `t` appears `t! * (n - t)!` times.
  have hcard_eq : ∀ π : Equiv.Perm (Fin n),
      (((Finset.range (n + 1)).filter (fun t => colSet (Nat.zero_le n) π ∅ t ∈ F)).card : ℝ) =
      ∑ t ∈ Finset.range (n + 1), ∑ X ∈ F.filter (fun X => X.card = t),
        if colSet (Nat.zero_le n) π ∅ t = X then (1 : ℝ) else 0 := by
    intro π
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have htle : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    by_cases hmem : colSet (Nat.zero_le n) π ∅ t ∈ F
    · have hct : (colSet (Nat.zero_le n) π ∅ t).card = t := by
        simpa using card_colSet (Nat.zero_le n) π ∅ htle
      simp only [hmem, ↓reduceIte, Nat.cast_one]
      rw [Finset.sum_eq_single (colSet (Nat.zero_le n) π ∅ t)]
      · simp
      · intro X _ hne; simp [Ne.symm hne]
      · intro hn; exact (hn (Finset.mem_filter.mpr ⟨hmem, hct⟩)).elim
    · simp only [hmem, ↓reduceIte, Nat.cast_zero]
      exact (Finset.sum_eq_zero (fun X hX => by
        have hne : colSet (Nat.zero_le n) π ∅ t ≠ X := fun heq => hmem (heq ▸ (Finset.mem_filter.mp hX).1)
        simp [hne])).symm
  simp_rw [hcard_eq]
  rw [Finset.sum_comm]
  have hcount : ∀ t ∈ Finset.range (n + 1), ∀ X : Finset (Fin n), X.card = t →
      (∑ π : Equiv.Perm (Fin n), if colSet (Nat.zero_le n) π ∅ t = X then (1 : ℝ) else 0) =
      (n.factorial : ℝ) / (Nat.choose n t : ℝ) := by
    intro t ht X hXt
    have htle : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hcnt_nat : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        colSet (Nat.zero_le n) π ∅ t = X)).card = t.factorial * (n - t).factorial := by
      let colX := Finset.univ.filter (fun i : Fin n => i.val < t)
      have hcolX_card : colX.card = t := by
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun r hr => ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
        |>.trans (Finset.card_range t)
      have hcol_eq : ∀ π : Equiv.Perm (Fin n), colSet (Nat.zero_le n) π ∅ t = colX.image π := by
        intro π; simp [colSet, horizSet, vertSet, colX]
      -- Pick a bijection `eX : Fin n ≃ Fin n` sending `colX` to `X`.
      obtain ⟨e1⟩ : Nonempty (colX ≃ X) := by
        rw [← Fintype.card_eq]; simp [hcolX_card, hXt]
      obtain ⟨e2⟩ : Nonempty ({i : Fin n // i ∉ colX} ≃ {i : Fin n // i ∉ X}) := by
        rw [← Fintype.card_eq]
        rw [Fintype.card_subtype_compl (fun i : Fin n => i ∈ colX),
            Fintype.card_subtype_compl (fun i : Fin n => i ∈ X)]
        simp [Fintype.card_coe, hcolX_card, hXt]
      let π₀ : Equiv.Perm (Fin n) := Equiv.ofBijective
        (fun i => if h : i ∈ colX then (e1 ⟨i, h⟩).val else (e2 ⟨i, h⟩).val)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
          intro i j hij
          by_cases hi : i ∈ colX <;> by_cases hj : j ∈ colX
          · simp only [hi, hj, ↓reduceDIte] at hij
            exact congrArg Subtype.val (e1.injective (Subtype.ext hij))
          · exfalso; simp only [hi, hj, ↓reduceDIte] at hij
            exact (e2 ⟨j, hj⟩).property (hij ▸ (e1 ⟨i, hi⟩).property)
          · exfalso; simp only [hi, hj, ↓reduceDIte] at hij
            exact (e2 ⟨i, hi⟩).property (hij.symm ▸ (e1 ⟨j, hj⟩).property)
          · simp only [hi, hj, ↓reduceDIte] at hij
            exact congrArg Subtype.val (e2.injective (Subtype.ext hij)), rfl⟩)
      have hπ₀_img : colX.image π₀ = X := by
        ext y; simp only [Finset.mem_image]
        constructor
        · rintro ⟨i, hi, rfl⟩
          change (if h : i ∈ colX then (e1 ⟨i, h⟩).val else (e2 ⟨i, h⟩).val) ∈ X
          simp [hi, (e1 ⟨i, hi⟩).property]
        · intro hy
          refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).property, ?_⟩
          change (if h : (e1.symm ⟨y, hy⟩).val ∈ colX then (e1 ⟨_, h⟩).val else _) = y
          simp [(e1.symm ⟨y, hy⟩).property]
      -- Biject `{π | colX.image π = X}` with `Equiv.Perm colX × Equiv.Perm {i // i ∉ colX}` via `π ↦ π₀⁻¹ * π`.
      let stab := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => colX.image σ = colX)
      have hbij_stab : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => colSet (Nat.zero_le n) π ∅ t = X)).card =
          stab.card := by
        refine Finset.card_bij (fun π _ => π₀⁻¹ * π) ?_ ?_ ?_
        · intro π hπ
          rw [Finset.mem_filter] at hπ ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have h1 : colX.image π = X := by rw [← hcol_eq]; exact hπ.2
          calc colX.image (π₀⁻¹ * π)
              = (colX.image π).image π₀.symm := by
                  ext y; simp only [Finset.mem_image, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
                  exact ⟨fun ⟨a, ha, h⟩ => ⟨π a, ⟨a, ha, rfl⟩, h⟩,
                         fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, h⟩⟩
            _ = (colX.image π₀).image π₀.symm := by rw [h1, hπ₀_img]
            _ = colX := by
                  ext y; simp only [Finset.mem_image]
                  constructor
                  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
                  · intro hy; exact ⟨π₀ y, ⟨y, hy, rfl⟩, π₀.symm_apply_apply y⟩
        · intro _ _ _ _ h; exact mul_left_cancel h
        · intro σ hσ
          refine ⟨π₀ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          rw [hcol_eq]
          calc colX.image (π₀ * σ)
              = (colX.image σ).image π₀ := by ext y; simp [Equiv.Perm.mul_apply]
            _ = colX.image π₀ := by rw [(Finset.mem_filter.mp hσ).2]
            _ = X := hπ₀_img
      rw [hbij_stab]
      let eStab : {σ : Equiv.Perm (Fin n) // colX.image σ = colX} ≃
          Equiv.Perm colX × Equiv.Perm {i : Fin n // i ∉ colX} :=
        { toFun := fun ⟨σ, hσ⟩ =>
            have hmem1 : ∀ i ∈ colX, σ i ∈ colX := fun i hi => by
              rw [← hσ]; exact Finset.mem_image_of_mem σ hi
            have hinv : colX.image σ.symm = colX := by
              ext y; simp only [Finset.mem_image]
              constructor
              · rintro ⟨z, hz, rfl⟩
                rw [← hσ] at hz; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
                simpa using ha
              · intro hy; exact ⟨σ y, hmem1 y hy, σ.symm_apply_apply y⟩
            have hmem2 : ∀ i ∈ colX, σ.symm i ∈ colX := fun i hi => by
              rw [← hinv]; exact Finset.mem_image_of_mem σ.symm hi
            (⟨fun i => ⟨σ i.val, hmem1 i.val i.property⟩,
              fun i => ⟨σ.symm i.val, hmem2 i.val i.property⟩,
              fun i => Subtype.ext (σ.symm_apply_apply i.val),
              fun i => Subtype.ext (σ.apply_symm_apply i.val)⟩,
             ⟨fun i => ⟨σ i.val, fun hm => by
                have hmem_s : σ i.val ∈ colX.image σ := by rwa [hσ]
                obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem_s
                exact i.property (σ.injective hjeq ▸ hj)⟩,
              fun i => ⟨σ.symm i.val, fun hm => by
                have hmem_s : i.val ∈ colX.image σ :=
                  Finset.mem_image.mpr ⟨σ.symm i.val, hm, σ.apply_symm_apply _⟩
                rw [hσ] at hmem_s; exact i.property hmem_s⟩,
              fun i => Subtype.ext (σ.symm_apply_apply i.val),
              fun i => Subtype.ext (σ.apply_symm_apply i.val)⟩)
          invFun := fun ⟨τ₁, τ₂⟩ =>
            ⟨⟨fun i => if h : i ∈ colX then (τ₁ ⟨i, h⟩).val else (τ₂ ⟨i, h⟩).val,
              fun i => if h : i ∈ colX then (τ₁.symm ⟨i, h⟩).val else (τ₂.symm ⟨i, h⟩).val,
              fun i => by by_cases h : i ∈ colX <;> simp [h, (τ₁ _).property, (τ₂ _).property],
              fun i => by by_cases h : i ∈ colX <;> simp [h, (τ₁.symm _).property, (τ₂.symm _).property]⟩,
             by
              ext y; simp only [Finset.mem_image]
              constructor
              · rintro ⟨i, hi, rfl⟩; simp [hi, (τ₁ ⟨i, hi⟩).property]
              · intro hy; refine ⟨(τ₁.symm ⟨y, hy⟩).val, (τ₁.symm ⟨y, hy⟩).property, ?_⟩
                simp [(τ₁.symm ⟨y, hy⟩).property]⟩
          left_inv := fun ⟨σ, hσ⟩ => by
            apply Subtype.ext; ext i; by_cases h : i ∈ colX <;> simp [h]
          right_inv := fun ⟨τ₁, τ₂⟩ => by
            ext i
            · simp [i.property]
            · simp [i.property] }
      have hcard_st : stab.card = Fintype.card {σ : Equiv.Perm (Fin n) // colX.image σ = colX} := by
        rw [Fintype.card_subtype]
      rw [hcard_st, Fintype.card_congr eStab, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm]
      have hc1 : Fintype.card colX = t := by simp [hcolX_card]
      have hc2 : Fintype.card {i : Fin n // i ∉ colX} = n - t := by
        rw [Fintype.card_subtype_compl (fun i : Fin n => i ∈ colX), Fintype.card_fin]
        simp [Fintype.card_coe, hcolX_card]
      rw [hc1, hc2]
    have hlhs : (∑ π : Equiv.Perm (Fin n), if colSet (Nat.zero_le n) π ∅ t = X then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => colSet (Nat.zero_le n) π ∅ t = X)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl (fun π _ => by split_ifs <;> simp)
    rw [hlhs, hcnt_nat]
    have hch : Nat.choose n t * (t.factorial * (n - t).factorial) = n.factorial := by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial htle
    have hch_r : (Nat.choose n t : ℝ) * ((t.factorial * (n - t).factorial : ℕ) : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hch
    have hch_pos : (0 : ℝ) < (Nat.choose n t : ℝ) := by
      exact_mod_cast Nat.choose_pos htle
    rw [eq_div_iff hch_pos.ne']
    linarith
  have hswap : ∑ t ∈ Finset.range (n + 1), ∑ π : Equiv.Perm (Fin n),
        ∑ X ∈ F.filter (fun X => X.card = t), (if colSet (Nat.zero_le n) π ∅ t = X then (1 : ℝ) else 0) =
      ∑ t ∈ Finset.range (n + 1), ∑ X ∈ F.filter (fun X => X.card = t),
        (n.factorial : ℝ) / (Nat.choose n t : ℝ) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun X hX => hcount t ht X (Finset.mem_filter.mp hX).2)
  rw [hswap]
  have hpart : ∑ t ∈ Finset.range (n + 1), ∑ X ∈ F.filter (fun X => X.card = t),
        (n.factorial : ℝ) / (Nat.choose n t : ℝ) =
      (n.factorial : ℝ) * lubellMass n F := by
    unfold lubellMass
    rw [Finset.mul_sum]
    calc _ = ∑ t ∈ Finset.range (n + 1), ∑ X ∈ F.filter (fun X => X.card = t),
              (n.factorial : ℝ) * ((Nat.choose n X.card : ℝ))⁻¹ := by
            refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun X hX => ?_))
            rw [(Finset.mem_filter.mp hX).2, div_eq_mul_inv]
      _ = ∑ X ∈ F, (n.factorial : ℝ) * ((Nat.choose n X.card : ℝ))⁻¹ := by
            rw [← Finset.sum_biUnion]
            · congr 1; ext X; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
              constructor
              · rintro ⟨_, _, hXF, _⟩; exact hXF
              · intro hXF; exact ⟨X.card, Nat.lt_succ_of_le (by
                  have := X.card_le_univ; simpa using this), hXF, rfl⟩
            · intro t₁ _ t₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro X h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp [hfac_ne]

/-! ### 2. The Main Extraction Theorem (Section 1) -/

/-- Full Section 1 extraction theorem matching `Main.lean`'s `hextract` hypothesis. -/
theorem extraction_theorem
    (Ps : List FinPoset) (hne : Ps ≠ []) (hpos : ∀ P ∈ Ps, 0 < P.n)
    (seq : ℕ → ℕ) (l u : ℕ → ℕ) (F : ∀ k, Finset (Finset (Fin (seq k)))) (lam : ℝ)
    (hseq : Filter.Tendsto seq Filter.atTop Filter.atTop)
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hu : Filter.Tendsto (fun k => seq k - u k) Filter.atTop Filter.atTop)
    (hFav : ∀ k, AvoidsList Ps (F k))
    (hFrk : ∀ k, ∀ X ∈ F k, l k ≤ X.card ∧ X.card ≤ u k)
    (hFlub : Filter.Tendsto (fun k => lubellMass (seq k) (F k)) Filter.atTop (nhds lam))
    (hlam_pos : 0 < lam)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : ℕ) (sys : Fin s → MarkedSystem)
      (S : Fin (s + 1) → ∀ P : FinPoset, Finset (Finset (Fin P.n))),
      0 < s ∧
      (∀ P ∈ Ps, (∅ : Finset (Fin P.n)) ∈ S 0 P) ∧
      (∀ P ∈ Ps, (Finset.univ : Finset (Fin P.n)) ∉ S ⟨s, Nat.lt_succ_self s⟩ P) ∧
      (∀ j : Fin s, (sys j).Qs = transitionList Ps (S j.castSucc) (S j.succ)) ∧
      lam - ε ≤ ∑ j : Fin s, (sys j).r := by
  classical
  -- Step 1: Set chain bound `L = max_{P ∈ Ps} |P|` and cutoff `w k = u k + (seq k - u k) / 2`.
  let L : ℕ := Ps.foldr (fun P m => max P.n m) 0
  have hL_ge : ∀ P ∈ Ps, P.n ≤ L := by
    intro P hP
    have hgo : ∀ (Qs : List FinPoset), P ∈ Qs → P.n ≤ Qs.foldr (fun Q m => max Q.n m) 0 := by
      intro Qs; induction Qs with
      | nil => intro h; cases h
      | cons Q Qs ih =>
        intro h; rcases List.mem_cons.mp h with rfl | h'
        · exact le_max_left _ _
        · exact (ih h').trans (le_max_right _ _)
    exact hgo Ps hP
  let w : ℕ → ℕ := fun k => u k + (seq k - u k) / 2
  have hw_u : Filter.Tendsto (fun k => w k - u k) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro N
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hu (2 * N)
    exact ⟨K, fun k hk => by dsimp only [w]; have := hK k hk; omega⟩
  have hseq_w : Filter.Tendsto (fun k => seq k - w k) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro N
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hu (2 * N)
    exact ⟨K, fun k hk => by dsimp only [w]; have := hK k hk; omega⟩
  have hl_le_u : ∀ᶠ k in Filter.atTop, l k ≤ u k := by
    filter_upwards [hFlub.eventually (Ioi_mem_nhds hlam_pos)] with k hk
    by_contra hgt; push Not at hgt
    have hemp : F k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun X hX => by
      have := hFrk k X hX; omega)
    rw [hemp, lubellMass_empty] at hk
    linarith
  -- Step 2: Build the sequence of finite-sample PMFs and extract the diagonal limit.
  let μ : ∀ d : ℕ, ℕ → PMF (FinSpace (DataI Ps L d) (DataK L d)) := fun d k =>
    if h : d ≤ seq k ∧ w k + d ≤ seq k then
      samplePMF (Ps := Ps) (L := L) h.1 h.2 (F k)
    else
      PMF.pure (fun _ => 0, fun _ => false)
  obtain ⟨φ, ν, pCyl, hφ_mono, hlim, hp_lim, hp_le, hp_anti⟩ :=
    extract_limiting_pmf_family (DataI Ps L) (DataK L) μ
  let E : ExtractedLimit Ps L :=
    { seq := seq, l := l, u := u, w := w, F := F, μ := μ, φ := φ, ν := ν, pCyl := pCyl
      hφ_mono := hφ_mono
      hseq := hseq.comp hφ_mono.tendsto_atTop
      hl := hl.comp hφ_mono.tendsto_atTop
      hw_u := hw_u.comp hφ_mono.tendsto_atTop
      hseq_w := hseq_w.comp hφ_mono.tendsto_atTop
      hl_le_u := hφ_mono.tendsto_atTop.eventually hl_le_u
      hFav := hFav
      hFrk := hFrk
      hμ_eq := fun d k hd hw => by dsimp only [μ]; rw [dif_pos ⟨hd, hw⟩]
      hlim := hlim
      hp_lim := hp_lim
      hp_le := hp_le
      hp_anti := hp_anti }
  -- Step 3: `E_{ν 0}[distinctFlaggedHits] = lam` via Portmanteau at radius `1`.
  have hexp_hits : ∑' ω, (E.ν 0 ω).toReal * (distinctFlaggedHits ω : ℝ) = lam := by
    have ht1 := tendsto_expect_of_trunc (E.μ 0) E.φ (E.ν 0) (E.pCyl 0) (E.hlim 0) (E.hp_le 0) 1
      (fun ω => (distinctFlaggedHits ω : ℝ))
      (fun ω => by rw [distinctFlaggedHits_truncExt le_rfl ω])
    have ht2 : Filter.Tendsto (fun k => lubellMass (E.seq (E.φ k)) (E.F (E.φ k)))
        Filter.atTop (nhds lam) := hFlub.comp hφ_mono.tendsto_atTop
    have hev : (fun k => ∑' x, (E.μ 0 (E.φ k) x).toReal * (distinctFlaggedHits (embedFin x) : ℝ)) =ᶠ[Filter.atTop]
        (fun k => lubellMass (E.seq (E.φ k)) (E.F (E.φ k))) := by
      filter_upwards [E.ev_valid 0] with k ⟨hd, hw, hld, hlu, huw⟩
      rw [E.hμ_eq 0 (E.φ k) hd hw]
      exact expect_hits_samplePMF hL_ge hne hw hld (by omega) (E.F (E.φ k)) (E.hFav (E.φ k)) (E.hFrk (E.φ k))
    exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
  -- Step 4: Choose `ρ : TauType Ps L` with `p_ρ > 0` and `E_{ν 0}[hits * 1_{τ = ρ}] ≥ lam * p_ρ`.
  have hex_rho : ∃ ρ : TauType Ps L,
      0 < ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) ∧
      lam * (∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0)) ≤
      ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal * (distinctFlaggedHits ω : ℝ) else 0) := by
    have hsumm₀ : Summable (fun ω => (E.ν 0 ω).toReal) :=
      ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
    have hsumm_h : Summable (fun ω => (E.ν 0 ω).toReal * (distinctFlaggedHits ω : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        (fun ω => mul_le_mul_of_nonneg_left (by exact_mod_cast distinctFlaggedHits_le_L ω) ENNReal.toReal_nonneg)
        (hsumm₀.mul_right (L : ℝ))
    have hpart_p : ∑ ρ : TauType Ps L, ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) = 1 := by
      rw [← Summable.tsum_finsetSum (fun ρ _ =>
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs; exact le_rfl; exact ENNReal.toReal_nonneg) hsumm₀)]
      have : (fun ω => ∑ ρ : TauType Ps L, if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) =
          (fun ω => (E.ν 0 ω).toReal) := funext fun ω => by
        rw [Finset.sum_eq_single (tauOf ω)]
        · simp
        · intro ρ _ hne; simp [Ne.symm hne]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      rw [this]
      have := (ENNReal.tsum_toReal_eq (f := fun ω => E.ν 0 ω) (fun ω => PMF.apply_ne_top _ ω)).symm
      rw [PMF.tsum_coe, ENNReal.toReal_one] at this; exact this
    have hpart_h : ∑ ρ : TauType Ps L,
        ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal * (distinctFlaggedHits ω : ℝ) else 0) = lam := by
      rw [← Summable.tsum_finsetSum (fun ρ _ =>
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs; exact le_rfl; positivity) hsumm_h)]
      have : (fun ω => ∑ ρ : TauType Ps L,
          if tauOf ω = ρ then (E.ν 0 ω).toReal * (distinctFlaggedHits ω : ℝ) else 0) =
          (fun ω => (E.ν 0 ω).toReal * (distinctFlaggedHits ω : ℝ)) := funext fun ω => by
        rw [Finset.sum_eq_single (tauOf ω)]
        · simp
        · intro ρ _ hne; simp [Ne.symm hne]
        · intro hn; exact (hn (Finset.mem_univ _)).elim
      rw [this, hexp_hits]
    by_contra hnone; push Not at hnone
    have hle_all : ∀ ρ ∈ (Finset.univ : Finset (TauType Ps L)),
        ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal * (distinctFlaggedHits ω : ℝ) else 0) ≤
        lam * ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) := by
      intro ρ _
      by_cases hp : 0 < ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0)
      · exact (hnone ρ hp).le
      · have hp0 : ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) = 0 :=
          le_antisymm (not_lt.mp hp) (tsum_nonneg fun _ => by split_ifs <;> positivity)
        have hsum_h0 : ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal * (distinctFlaggedHits ω : ℝ) else 0) = 0 := by
          refine le_antisymm ?_ (tsum_nonneg fun _ => by split_ifs <;> positivity)
          calc _ ≤ (L : ℝ) * ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) := by
                rw [← tsum_mul_left]
                exact (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
                  (fun _ => by split_ifs; exact le_rfl; positivity) hsumm_h).tsum_le_tsum
                  (fun ω => by
                    split_ifs
                    · have := distinctFlaggedHits_le_L ω
                      calc (E.ν 0 ω).toReal * (distinctFlaggedHits ω : ℝ)
                          ≤ (E.ν 0 ω).toReal * (L : ℝ) :=
                            mul_le_mul_of_nonneg_left (by exact_mod_cast this) ENNReal.toReal_nonneg
                        _ = (L : ℝ) * (E.ν 0 ω).toReal := mul_comm _ _
                    · simp)
                  ((Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
                    (fun _ => by split_ifs; exact le_rfl; exact ENNReal.toReal_nonneg) hsumm₀).mul_left (L : ℝ))
            _ = 0 := by rw [hp0, mul_zero]
        rw [hp0, hsum_h0, mul_zero]
    have hex_pos : ∃ ρ ∈ (Finset.univ : Finset (TauType Ps L)),
        0 < ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) := by
      by_contra h0; push Not at h0
      have : ∑ ρ : TauType Ps L, ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) = 0 :=
        Finset.sum_eq_zero (fun ρ hρ =>
          le_antisymm (h0 ρ hρ) (tsum_nonneg fun _ => by split_ifs <;> positivity))
      linarith
    obtain ⟨ρ₀, hρ₀, hp₀⟩ := hex_pos
    have hlt := Finset.sum_lt_sum hle_all ⟨ρ₀, hρ₀, hnone ρ₀ hp₀⟩
    rw [hpart_h, ← Finset.mul_sum, hpart_p, mul_one] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨ρ, hρ_pos, hρ_hits⟩ := hex_rho
  -- Pick a witness `ω₀` in the support of `ν 0` with `tauOf ω₀ = ρ` to read off the exact preorder properties of `ρ`!
  have hex_wit : ∃ ω₀ : ExtSpace (DataI Ps L 0) (DataK L 0), E.ν 0 ω₀ ≠ 0 ∧ tauOf ω₀ = ρ := by
    by_contra hnone; push Not at hnone
    have : ∑' ω, (if tauOf ω = ρ then (E.ν 0 ω).toReal else 0) = 0 :=
      (tsum_congr (fun ω => by
        by_cases h0 : E.ν 0 ω = 0
        · simp [h0]
        · simp [hnone ω h0])).trans tsum_zero
    linarith
  obtain ⟨ω₀, hω₀_ne, hω₀_τ⟩ := hex_wit
  -- Equivalence relation `Q₁ ~ Q₂ ↔ ρ (Q₁, Q₂) = none` and strict group order `ρ (Q₁, Q₂) = some false`.
  let relEq (Q₁ Q₂ : Label Ps L) : Prop := ρ (Q₁, Q₂) = none
  let relLt (Q₁ Q₂ : Label Ps L) : Prop := ρ (Q₁, Q₂) = some false
  have hrelEq_refl : ∀ Q, relEq Q Q := fun Q => by
    dsimp only [relEq]; rw [← hω₀_τ]; dsimp only [tauOf]
    rw [E.supp_diag hω₀_ne (Q, ∅)]; rfl
  have hrelEq_symm : ∀ Q₁ Q₂, relEq Q₁ Q₂ → relEq Q₂ Q₁ := fun Q₁ Q₂ h => by
    dsimp only [relEq] at h ⊢; rw [← hω₀_τ] at h ⊢; dsimp only [tauOf] at h ⊢
    obtain ⟨z, hz⟩ := (eintRel_eq_none_iff _).mp h
    rw [E.supp_antisym_fin hω₀_ne hz]; rfl
  have hrelEq_trans : ∀ Q₁ Q₂ Q₃, relEq Q₁ Q₂ → relEq Q₂ Q₃ → relEq Q₁ Q₃ := fun Q₁ Q₂ Q₃ h1 h2 => by
    dsimp only [relEq] at h1 h2 ⊢; rw [← hω₀_τ] at h1 h2 ⊢; dsimp only [tauOf] at h1 h2 ⊢
    obtain ⟨z₁, hz₁⟩ := (eintRel_eq_none_iff _).mp h1
    obtain ⟨z₂, hz₂⟩ := (eintRel_eq_none_iff _).mp h2
    rw [E.supp_add_fin hω₀_ne hz₁ hz₂]; rfl
  have hrelLt_irrefl : ∀ Q, ¬ relLt Q Q := fun Q h => by
    dsimp only [relLt] at h; rw [← hω₀_τ] at h; dsimp only [tauOf] at h
    rw [E.supp_diag hω₀_ne (Q, ∅)] at h; simp [eintRel] at h
  have hrelLt_trans : ∀ Q₁ Q₂ Q₃, relLt Q₁ Q₂ → relLt Q₂ Q₃ → relLt Q₁ Q₃ := fun Q₁ Q₂ Q₃ h1 h2 => by
    dsimp only [relLt] at h1 h2 ⊢; rw [← hω₀_τ] at h1 h2 ⊢; dsimp only [tauOf] at h1 h2 ⊢
    have b1 := (eintRel_eq_some_false_iff _).mp h1
    have b2 := (eintRel_eq_some_false_iff _).mp h2
    have h13 : ω₀.1 ((Q₁, ∅), (Q₃, ∅)) = ⊥ := by
      cases hc : ω₀.1 ((Q₁, ∅), (Q₃, ∅)) using WithBot.recBotCoe with
      | bot => rfl
      | coe b =>
        cases b using WithTop.recTopCoe with
        | top =>
          obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hω₀_ne 1
          have m1 := hm.1 ((Q₁, ∅), (Q₂, ∅)); rw [b1] at m1; change _ < -(1 : ℤ) at m1
          have m2 := hm.1 ((Q₂, ∅), (Q₃, ∅)); rw [b2] at m2; change _ < -(1 : ℤ) at m2
          have m3 := hm.1 ((Q₁, ∅), (Q₃, ∅)); rw [hc] at m3; change (1 : ℤ) < _ at m3
          dsimp [sampleData] at m1 m2 m3; omega
        | coe z =>
          obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hω₀_ne (z.natAbs + 1)
          have m1 := hm.1 ((Q₁, ∅), (Q₂, ∅)); rw [b1] at m1; change _ < -(z.natAbs + 1 : ℤ) at m1
          have m2 := hm.1 ((Q₂, ∅), (Q₃, ∅)); rw [b2] at m2; change _ < -(z.natAbs + 1 : ℤ) at m2
          have m3 := hm.1 ((Q₁, ∅), (Q₃, ∅)); rw [hc] at m3; change _ = z at m3
          have hza : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
          dsimp [sampleData] at m1 m2 m3; omega
    rw [h13]; rfl
  have hrelLt_eq_left : ∀ Q₁ Q₂ Q₃, relEq Q₁ Q₂ → relLt Q₂ Q₃ → relLt Q₁ Q₃ := fun Q₁ Q₂ Q₃ h1 h2 => by
    dsimp only [relEq, relLt] at h1 h2 ⊢; rw [← hω₀_τ] at h1 h2 ⊢; dsimp only [tauOf] at h1 h2 ⊢
    obtain ⟨z, hz⟩ := (eintRel_eq_none_iff _).mp h1
    have b2 := (eintRel_eq_some_false_iff _).mp h2
    rw [E.supp_add_fin_bot hω₀_ne hz b2]; rfl
  have hrelLt_eq_right : ∀ Q₁ Q₂ Q₃, relLt Q₁ Q₂ → relEq Q₂ Q₃ → relLt Q₁ Q₃ := fun Q₁ Q₂ Q₃ h1 h2 => by
    dsimp only [relEq, relLt] at h1 h2 ⊢; rw [← hω₀_τ] at h1 h2 ⊢; dsimp only [tauOf] at h1 h2 ⊢
    have b1 := (eintRel_eq_some_false_iff _).mp h1
    obtain ⟨z, hz⟩ := (eintRel_eq_none_iff _).mp h2
    have h21 := E.supp_antisym_bot hω₀_ne b1
    have h32 := E.supp_antisym_fin hω₀_ne hz
    rw [E.supp_antisym_top hω₀_ne (E.supp_add_fin_top hω₀_ne h32 h21)]; rfl
  have hrel_trich : ∀ Q₁ Q₂, relLt Q₁ Q₂ ∨ relEq Q₁ Q₂ ∨ relLt Q₂ Q₁ := by
    intro Q₁ Q₂; dsimp only [relLt, relEq]; rw [← hω₀_τ]; dsimp only [tauOf]
    cases hv : ω₀.1 ((Q₁, ∅), (Q₂, ∅)) using WithBot.recBotCoe with
    | bot => left; rfl
    | coe b =>
      cases b using WithTop.recTopCoe with
      | top => right; right; rw [E.supp_antisym_top hω₀_ne hv]; rfl
      | coe z => right; left; rfl
  have hdummy_top : ∀ Q : Label Ps L, ¬ relLt .dummy Q := fun Q hlt => by
    dsimp only [relLt] at hlt; rw [← hω₀_τ] at hlt; dsimp only [tauOf] at hlt
    have hbot := (eintRel_eq_some_false_iff _).mp hlt
    obtain ⟨k, hd, hw, _, _, _, _, π, hm⟩ := E.exists_perm_approx hω₀_ne 1
    have m1 := hm.1 ((.dummy, ∅), (Q, ∅)); rw [hbot] at m1; change _ < -(1 : ℤ) at m1
    have hle := occTime_le_cutoff hd hw (E.F (E.φ k)) π Q ∅
    have hdu := occTime_dummy (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π ∅ (Nat.zero_le _)
    dsimp [sampleData] at m1; omega
  -- Step 5: List the equivalence classes strictly below `.dummy` in increasing order `G 0, ..., G (s - 1)`.
  let repClass (Q : Label Ps L) : Finset (Label Ps L) :=
    Finset.univ.filter (fun Q' => relEq Q Q')
  let nonDummyClasses : Finset (Finset (Label Ps L)) :=
    (Finset.univ.filter (fun Q : Label Ps L => relLt Q .dummy)).image repClass
  have hcl_lt_or_eq : ∀ G₁ ∈ nonDummyClasses, ∀ G₂ ∈ nonDummyClasses,
      G₁ = G₂ ∨ (∀ Q₁ ∈ G₁, ∀ Q₂ ∈ G₂, relLt Q₁ Q₂) ∨ (∀ Q₁ ∈ G₁, ∀ Q₂ ∈ G₂, relLt Q₂ Q₁) := by
    intro G₁ hG₁ G₂ hG₂
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hG₁
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hG₂
    rcases hrel_trich a b with hab | hab | hba
    · right; left; intro x hx y hy
      exact hrelLt_eq_left x a y (hrelEq_symm a x (Finset.mem_filter.mp hx).2)
        (hrelLt_eq_right a b y hab (Finset.mem_filter.mp hy).2)
    · left; ext x; simp only [repClass, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hrelEq_trans b a x (hrelEq_symm a b hab) h,
             fun h => hrelEq_trans a b x hab h⟩
    · right; right; intro x hx y hy
      exact hrelLt_eq_left y b x (hrelEq_symm b y (Finset.mem_filter.mp hy).2)
        (hrelLt_eq_right b a x hba (Finset.mem_filter.mp hx).2)
  -- Order `nonDummyClasses` by a finite strictly increasing enumeration `G : Fin s → Finset (Label Ps L)`.
  let s : ℕ := nonDummyClasses.card
  let rankOf (C : Finset (Label Ps L)) : ℕ :=
    (nonDummyClasses.filter (fun D => ∀ x ∈ D, ∀ y ∈ C, relLt x y)).card
  have hrank_lt : ∀ C ∈ nonDummyClasses, rankOf C < s := fun C hC =>
    Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, by
      intro heq
      have hmem : C ∈ nonDummyClasses.filter (fun D => ∀ x ∈ D, ∀ y ∈ C, relLt x y) := by
        rw [heq]; exact hC
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hC
      have ha_in : a ∈ C := by rw [← ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrelEq_refl a⟩
      exact hrelLt_irrefl a ((Finset.mem_filter.mp hmem).2 a ha_in a ha_in)⟩)
  have hrank_strict : ∀ C₁ ∈ nonDummyClasses, ∀ C₂ ∈ nonDummyClasses,
      (∀ x ∈ C₁, ∀ y ∈ C₂, relLt x y) → rankOf C₁ < rankOf C₂ := by
    intro C₁ hC₁ C₂ hC₂ h12
    refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro D hD
      rw [Finset.mem_filter] at hD ⊢
      refine ⟨hD.1, fun x hx y hy => ?_⟩
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hC₁
      have ha_in : a ∈ C₁ := by rw [← ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrelEq_refl a⟩
      exact hrelLt_trans x a y (hD.2 x hx a ha_in) (h12 a ha_in y hy)
    · intro heq
      have hmem : C₁ ∈ nonDummyClasses.filter (fun D => ∀ x ∈ D, ∀ y ∈ C₂, relLt x y) :=
        Finset.mem_filter.mpr ⟨hC₁, h12⟩
      rw [← heq] at hmem
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hC₁
      have ha_in : a ∈ C₁ := by rw [← ha]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrelEq_refl a⟩
      exact hrelLt_irrefl a ((Finset.mem_filter.mp hmem).2 a ha_in a ha_in)
  have hrank_inj : Set.InjOn rankOf nonDummyClasses := by
    intro C₁ hC₁ C₂ hC₂ heq
    rcases hcl_lt_or_eq C₁ hC₁ C₂ hC₂ with rfl | h12 | h21
    · rfl
    · exact (ne_of_lt (hrank_strict C₁ hC₁ C₂ hC₂ h12) heq).elim
    · exact (ne_of_gt (hrank_strict C₂ hC₂ C₁ hC₁ (fun x hx y hy => h21 y hy x hx)) heq).elim
  have hrank_surj : ∀ j : Fin s, ∃ C ∈ nonDummyClasses, rankOf C = j.val := by
    have himg : nonDummyClasses.image rankOf = Finset.range s := by
      refine Finset.eq_of_subset_of_card_le
        (fun r hr => by obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hr; exact Finset.mem_range.mpr (hrank_lt C hC))
        (by rw [Finset.card_image_of_injOn hrank_inj, Finset.card_range])
    intro j
    have : j.val ∈ nonDummyClasses.image rankOf := by rw [himg]; exact Finset.mem_range.mpr j.isLt
    exact Finset.mem_image.mp this
  let G : Fin s → Finset (Label Ps L) := fun j => Classical.choose (hrank_surj j)
  have hG_mem : ∀ j : Fin s, G j ∈ nonDummyClasses := fun j => (Classical.choose_spec (hrank_surj j)).1
  have hG_rank : ∀ j : Fin s, rankOf (G j) = j.val := fun j => (Classical.choose_spec (hrank_surj j)).2
  have hG_lt : ∀ i j : Fin s, i < j → ∀ x ∈ G i, ∀ y ∈ G j, relLt x y := by
    intro i j hij
    rcases hcl_lt_or_eq (G i) (hG_mem i) (G j) (hG_mem j) with heq | h12 | h21
    · have : i.val = j.val := by rw [← hG_rank i, heq, hG_rank j]
      exact (ne_of_lt hij (Fin.ext this)).elim
    · exact h12
    · have := hrank_strict (G j) (hG_mem j) (G i) (hG_mem i) (fun x hx y hy => h21 y hy x hx)
      rw [hG_rank j, hG_rank i] at this
      exact (not_lt_of_gt hij this).elim
  have hG_rep : ∀ j : Fin s, ∃ q : Label Ps L, q ∈ G j ∧ relLt q .dummy ∧
      ∀ x : Label Ps L, x ∈ G j ↔ relEq q x := by
    intro j
    obtain ⟨q, hq_d, hq_eq⟩ := Finset.mem_image.mp (hG_mem j)
    refine ⟨q, ?_, (Finset.mem_filter.mp hq_d).2, fun x => ?_⟩
    · rw [← hq_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrelEq_refl q⟩
    · rw [← hq_eq]; simp [repClass]
  let rep : Fin s → Label Ps L := fun j => Classical.choose (hG_rep j)
  have hrep_mem : ∀ j : Fin s, rep j ∈ G j := fun j => (Classical.choose_spec (hG_rep j)).1
  have hrep_lt_dummy : ∀ j : Fin s, relLt (rep j) .dummy := fun j => (Classical.choose_spec (hG_rep j)).2.1
  have hrep_iff : ∀ j : Fin s, ∀ x, x ∈ G j ↔ relEq (rep j) x := fun j => (Classical.choose_spec (hG_rep j)).2.2
  -- Every chain label with `ω.2 (c, ∅) = true` (in `ν 0`-support with `tauOf = ρ`) belongs to some `G j`.
  have hhit_in_G : ∀ ω, E.ν 0 ω ≠ 0 → tauOf ω = ρ → ∀ c : Fin L, ω.2 (c, ∅) = true →
      ∃ j : Fin s, Label.chain c ∈ G j := by
    intro ω hω0 hτ c hfl
    have htop := E.supp_dummy_above_hit hω0 c ∅ hfl
    have hlt : relLt (.chain c) .dummy := by
      dsimp only [relLt]; rw [← hτ]; dsimp only [tauOf]
      rw [E.supp_antisym_top hω0 htop]; rfl
    have hcl_in : repClass (.chain c) ∈ nonDummyClasses :=
      Finset.mem_image_of_mem repClass (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    let j : Fin s := ⟨rankOf (repClass (.chain c)), hrank_lt _ hcl_in⟩
    have hGj_eq : G j = repClass (.chain c) :=
      hrank_inj (hG_mem j) hcl_in (hG_rank j)
    exact ⟨j, by rw [hGj_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrelEq_refl _⟩⟩
  -- Step 6: Define `r_j(K)` and pick `K` so that `∑_j r_j(K) ≥ lam - ε` (and `s ≥ 1`).
  let νc : ∀ d : ℕ, PMF (ExtSpace (DataI Ps L d) (DataK L d)) := E.condNu ρ hρ_pos
  let markSet (j : Fin s) (K : ℕ) {d : ℕ} (x : Finset (Fin d))
      (ω : ExtSpace (DataI Ps L d) (DataK L d)) : Finset ℤ :=
    ((Finset.univ.filter (fun c : Fin L =>
      Label.chain c ∈ G j ∧ ω.2 (c, x) = true ∧
      eintRel (ω.1 ((.chain c, x), (rep j, x))) = none ∧
      |eintToInt (ω.1 ((.chain c, x), (rep j, x)))| ≤ (K : ℤ))).image
      (fun c : Fin L => eintToInt (ω.1 ((.chain c, x), (rep j, x)))))
  have hmark_card_le : ∀ j K (d : ℕ) (x : Finset (Fin d)) (ω : ExtSpace (DataI Ps L d) (DataK L d)),
      (markSet j K x ω).card ≤ L := by
    intro j K d x ω
    exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin L))
  have hmark_bound : ∀ j K (d : ℕ) (x : Finset (Fin d)) (ω : ExtSpace (DataI Ps L d) (DataK L d)),
      ∀ z ∈ markSet j K x ω, |z| ≤ (K : ℤ) := by
    intro j K d x ω z hz
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hc).2.2.2.2
  have hmark_col : ∀ j K (d : ℕ) (x : Finset (Fin d)) (ω : ExtSpace (DataI Ps L d) (DataK L d)),
      markSet j K x ω = markSet j K (∅ : Finset (Fin 0)) (projCol x ω) := by
    intro j K d x ω; rfl
  let rOf (j : Fin s) (K : ℕ) : ℝ :=
    ∑' ω, (νc 0 ω).toReal * ((markSet j K ∅ ω).card : ℝ)
  have hr_nn : ∀ j K, 0 ≤ rOf j K := fun j K => tsum_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
  have hsumm_c0 : Summable (fun ω => (νc 0 ω).toReal) :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum_hits_ge : lam ≤ ∑' ω, (νc 0 ω).toReal * (distinctFlaggedHits ω : ℝ) := by
    have hpull : (fun ω => (νc 0 ω).toReal * (distinctFlaggedHits ω : ℝ)) =
        (fun ω => (if tauOf ω = ρ then (E.ν 0 ω).toReal * (distinctFlaggedHits ω : ℝ) else 0) /
          (∑' x, if tauOf x = ρ then (E.ν 0 x).toReal else 0)) := by
      funext ω; dsimp only [νc, ExtractedLimit.condNu]; rw [condPMF_toReal]
      split_ifs <;> ring
    rw [hpull, tsum_div_const, le_div_iff₀ hρ_pos]
    exact hρ_hits
  -- As `K → ∞`, `∑_j rOf j K` dominates `E_{νc 0}[distinctFlaggedHits] ≥ lam`.
  let ε' : ℝ := min ε (lam / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  have hex_K : ∃ K : ℕ, lam - ε' ≤ ∑ j : Fin s, rOf j K := by
    obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp
      (Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        (fun ω => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (distinctFlaggedHits_le_L ω)) ENNReal.toReal_nonneg)
        (hsumm_c0.mul_right (L : ℝ))).hasSum) ε' hε'_pos)
    have hclose := hS₀ S₀ Finset.Subset.rfl
    rw [Real.dist_eq, abs_lt] at hclose
    let rad (ω : ExtSpace (DataI Ps L 0) (DataK L 0)) : ℕ := Finset.univ.sup (fun i =>
      match ω.1 i with | ⊥ => 0 | ⊤ => 0 | (k : ℤ) => k.natAbs)
    let K : ℕ := S₀.sup rad
    refine ⟨K, ?_⟩
    have hpw : ∀ ω ∈ S₀, νc 0 ω ≠ 0 →
        distinctFlaggedHits ω ≤ ∑ j : Fin s, (markSet j K ∅ ω).card := by
      intro ω hωS hωne
      obtain ⟨hν0, hτ⟩ := condPMF_ne_zero (E.ν 0) _ _ hωne
      have hrad : rad ω ≤ K := Finset.le_sup hωS
      let fl := Finset.univ.filter (fun c : Fin L => ω.2 (c, ∅) = true)
      let heads := fl.filter (fun c => ∀ c' ∈ fl, c' < c → ω.1 ((.chain c', ∅), (.chain c, ∅)) ≠ (0 : EInt))
      have hh_eq : distinctFlaggedHits ω = heads.card := by
        unfold distinctFlaggedHits
        refine congrArg Finset.card ?_
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fl, heads]
      rw [hh_eq]
      have hpart : heads = Finset.univ.biUnion (fun j : Fin s => heads.filter (fun c => Label.chain c ∈ G j)) := by
        ext c; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · intro hc
          have hfl : ω.2 (c, ∅) = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
          obtain ⟨j, hj⟩ := hhit_in_G ω hν0 hτ c hfl
          exact ⟨j, hc, hj⟩
        · rintro ⟨_, hc, _⟩; exact hc
      have hdisj : ∀ j₁ ∈ (Finset.univ : Finset (Fin s)), ∀ j₂ ∈ (Finset.univ : Finset (Fin s)), j₁ ≠ j₂ →
          Disjoint (heads.filter (fun c => Label.chain c ∈ G j₁))
                   (heads.filter (fun c => Label.chain c ∈ G j₂)) := by
        intro j₁ _ j₂ _ hne
        rw [Finset.disjoint_left]; intro c h1 h2
        have hg1 := (Finset.mem_filter.mp h1).2
        have hg2 := (Finset.mem_filter.mp h2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hrelLt_irrefl _ (hG_lt j₁ j₂ hlt _ hg1 _ hg2)
        · exact hrelLt_irrefl _ (hG_lt j₂ j₁ hgt _ hg2 _ hg1)
      rw [hpart, Finset.card_biUnion hdisj]
      refine Finset.sum_le_sum (fun j _ => ?_)
      refine Finset.card_le_card_of_injOn
        (fun c => eintToInt (ω.1 ((.chain c, ∅), (rep j, ∅)))) ?_ ?_
      · intro c hc
        have ⟨hch, hcj⟩ := Finset.mem_filter.mp hc
        have hfl : ω.2 (c, ∅) = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hch).1).2
        have hrel : eintRel (ω.1 ((.chain c, ∅), (rep j, ∅))) = none := by
          have : tauOf ω (.chain c, rep j) = none := by
            rw [hτ]; exact hrelEq_symm _ _ ((hrep_iff j (.chain c)).mp hcj)
          exact this
        obtain ⟨z, hz⟩ := (eintRel_eq_none_iff _).mp hrel
        have hzn : z.natAbs ≤ K := by
          have h1 : (match ω.1 ((.chain c, ∅), (rep j, ∅)) with | ⊥ => 0 | ⊤ => 0 | (k : ℤ) => k.natAbs) ≤ rad ω :=
            Finset.le_sup (f := fun i =>
              match ω.1 i with | ⊥ => 0 | ⊤ => 0 | (k : ℤ) => k.natAbs)
              (Finset.mem_univ ((.chain c, ∅), (rep j, ∅)))
          rw [hz] at h1
          exact h1.trans hrad
        have hza : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
        refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj, hfl, hrel, ?_⟩, rfl⟩
        rw [hz]; change |z| ≤ (K : ℤ); omega
      · intro c₁ hc₁ c₂ hc₂ heq
        dsimp only at heq
        have ⟨hh1, hg1⟩ := Finset.mem_filter.mp hc₁
        have ⟨hh2, hg2⟩ := Finset.mem_filter.mp hc₂
        have hr1 : eintRel (ω.1 ((.chain c₁, ∅), (rep j, ∅))) = none := by
          change tauOf ω (.chain c₁, rep j) = none
          rw [hτ]; exact hrelEq_symm _ _ ((hrep_iff j _).mp hg1)
        have hr2 : eintRel (ω.1 ((.chain c₂, ∅), (rep j, ∅))) = none := by
          change tauOf ω (.chain c₂, rep j) = none
          rw [hτ]; exact hrelEq_symm _ _ ((hrep_iff j _).mp hg2)
        obtain ⟨z₁, hz₁⟩ := (eintRel_eq_none_iff _).mp hr1
        obtain ⟨z₂, hz₂⟩ := (eintRel_eq_none_iff _).mp hr2
        rw [hz₁, hz₂] at heq
        have hz_eq : z₁ = z₂ := heq
        have hdiff0 : ω.1 ((.chain c₁, ∅), (.chain c₂, ∅)) = (0 : EInt) := by
          have := E.supp_add_fin hν0 hz₁ (E.supp_antisym_fin hν0 hz₂)
          rw [hz_eq, add_neg_cancel] at this; exact this
        have hdiff0' : ω.1 ((.chain c₂, ∅), (.chain c₁, ∅)) = (0 : EInt) := by
          have := E.supp_antisym_fin hν0 hdiff0; simpa [show ((0 : ℤ) : EInt) = (0 : EInt) from rfl] using this
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (Finset.mem_filter.mp hh2).2 c₁ (Finset.mem_filter.mp hh1).1 hlt hdiff0
        · exact (Finset.mem_filter.mp hh1).2 c₂ (Finset.mem_filter.mp hh2).1 hgt hdiff0'
    have hsum_K_ge : ∑ ω ∈ S₀, (νc 0 ω).toReal * (distinctFlaggedHits ω : ℝ) ≤
        ∑ j : Fin s, rOf j K := by
      calc ∑ ω ∈ S₀, (νc 0 ω).toReal * (distinctFlaggedHits ω : ℝ)
          ≤ ∑ ω ∈ S₀, (νc 0 ω).toReal * (∑ j : Fin s, ((markSet j K ∅ ω).card : ℝ)) := by
              refine Finset.sum_le_sum (fun ω hωS => ?_)
              by_cases h0 : νc 0 ω = 0
              · simp [h0]
              · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpw ω hωS h0) ENNReal.toReal_nonneg
        _ = ∑ j : Fin s, ∑ ω ∈ S₀, (νc 0 ω).toReal * ((markSet j K ∅ ω).card : ℝ) := by
              simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ ∑ j : Fin s, rOf j K := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              exact (Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
                (fun ω => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmark_card_le j K 0 ∅ ω)) ENNReal.toReal_nonneg)
                (hsumm_c0.mul_right (L : ℝ))).sum_le_tsum S₀ (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
    linarith
  obtain ⟨K, hK_sum⟩ := hex_K
  have hs_pos : 0 < s := by
    by_contra h0; have hs0 : s = 0 := by omega
    have hemp : ∑ j : Fin s, rOf j K = 0 := Finset.sum_eq_zero (fun j _ => (by have := j.isLt; omega : False).elim)
    have : lam / 2 ≤ lam - ε' := by linarith [min_le_right ε (lam / 2)]
    linarith
  -- Step 7: Define the order-ideal filtration `S 0 ⊆ S 1 ⊆ ... ⊆ S s` and build `sys : Fin s → MarkedSystem`.
  let S : Fin (s + 1) → ∀ P : FinPoset, Finset (Finset (Fin P.n)) := fun k P =>
    Finset.univ.filter (fun I =>
      ∃ hI : P.IsOrderIdeal I,
        I = ∅ ∨ ∃ (hP : P ∈ Ps) (hneI : I.Nonempty) (hnuI : I ≠ Finset.univ) (j : Fin s),
          j.val < k.val ∧ Label.ideal ⟨P, hP, I, hI, hneI, hnuI⟩ ∈ G j)
  have hS0 : ∀ P ∈ Ps, (∅ : Finset (Fin P.n)) ∈ S 0 P := fun P _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.isOrderIdeal_empty, Or.inl rfl⟩
  have hSs : ∀ P ∈ Ps, (Finset.univ : Finset (Fin P.n)) ∉ S ⟨s, Nat.lt_succ_self s⟩ P := by
    intro P hP hm
    obtain ⟨_, _, hor⟩ := Finset.mem_filter.mp hm
    rcases hor with he | ⟨_, _, hnu, _⟩
    · have : P.n = 0 := by have := congrArg Finset.card he; simpa using this
      exact (hpos P hP).ne' this
    · exact hnu rfl
  have hS_mono : ∀ (j : Fin s) (P : FinPoset), P ∈ Ps → ∀ I ∈ S j.castSucc P, I ∈ S j.succ P := by
    intro j P _ I hI
    obtain ⟨_, hId, hor⟩ := Finset.mem_filter.mp hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hId, ?_⟩
    rcases hor with rfl | ⟨hP, hneI, hnuI, i, hi, hGi⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hP, hneI, hnuI, i, Nat.lt_succ_of_lt hi, hGi⟩
  -- Build `toMarked j d ω : MarkedData d K`, guarded on `νc d ω ≠ 0`.
  let toMarked (j : Fin s) (d : ℕ) (ω : ExtSpace (DataI Ps L d) (DataK L d)) : MarkedData d K :=
    if hω : νc d ω ≠ 0 then
      let hνd : E.ν d ω ≠ 0 := (condPMF_ne_zero (E.ν d) _ _ hω).1
      { h := fun x => -(eintToInt (ω.1 ((rep j, ∅), (rep j, x))))
        h_empty := by rw [E.supp_diag hνd (rep j, ∅)]; simp [eintToInt]
        h_anti := fun x y hxy => by
          obtain ⟨k1, hk1⟩ := E.supp_same_label_fin_nonneg hνd (rep j) x
          obtain ⟨k2, hk2⟩ := E.supp_same_label_fin_nonneg hνd (rep j) y
          have hge := E.supp_anti_horiz hνd (rep j) hxy
          have hstep := E.supp_add_fin hνd (E.supp_antisym_fin hνd hk1) hk2
          have hxy_fin : ω.1 ((rep j, x), (rep j, y)) = (((k2 : ℤ) - (k1 : ℤ) : ℤ) : EInt) := by
            convert hstep using 2; omega
          rw [hxy_fin] at hge
          have : 0 ≤ (k2 : ℤ) - (k1 : ℤ) := (eint_coe_le_coe_iff _ _).mp hge
          rw [hk1, hk2]; dsimp only [eintToInt]
          change -(k2 : ℤ) ≤ -(k1 : ℤ); omega
        M := fun x => markSet j K x ω
        M_bound := fun x z hz => hmark_bound j K d x ω z hz }
    else
      { h := fun _ => 0, h_empty := rfl, h_anti := fun _ _ _ => le_rfl,
        M := fun _ => ∅, M_bound := by simp }
  -- Edge jump law `lawA j` from `νc 1`.
  let lawA (j : Fin s) : PMF ℕ :=
    (νc 1).map (fun ω => (eintToInt (ω.1 ((rep j, ∅), (rep j, {0})))).toNat)
  have hmeanA : ∀ j : Fin s, ∑' a : ℕ, (a : ℝ≥0∞) * lawA j a ≤ 1 := by
    intro j
    have heq_enn : ∑' a : ℕ, (a : ℝ≥0∞) * lawA j a =
        ∑' ω, (eintToInt (ω.1 ((rep j, ∅), (rep j, {0})))).toNat * νc 1 ω := by
      dsimp only [lawA]
      simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      congr 1; funext ω
      rw [tsum_eq_single (eintToInt (ω.1 ((rep j, ∅), (rep j, {0})))).toNat]
      · simp
      · intro a hne; simp [hne]
    rw [heq_enn]
    have htoR : ∀ S_fin : Finset (ExtSpace (DataI Ps L 1) (DataK L 1)),
        ∑ ω ∈ S_fin, ((eintToInt (ω.1 ((rep j, ∅), (rep j, {0})))).toNat : ℝ≥0∞) * νc 1 ω ≤ 1 := by
      intro S_fin
      have hterm : ∀ ω ∈ S_fin,
          ((eintToInt (ω.1 ((rep j, ∅), (rep j, {0})))).toNat : ℝ≥0∞) * νc 1 ω =
          ENNReal.ofReal ((if tauOf ω = ρ
            then (E.ν 1 ω).toReal * (eintToInt (ω.1 ((rep j, ∅), (rep j, {0}))) : ℝ) else 0) /
            (∑' x, if tauOf x = ρ then (E.ν 0 x).toReal else 0)) := by
        intro ω _
        by_cases h0 : νc 1 ω = 0
        · have hnot : ¬ (E.ν 1 ω ≠ 0 ∧ tauOf ω = ρ) := fun hc => by
            have hr : 0 < (νc 1 ω).toReal := by
              dsimp only [νc, ExtractedLimit.condNu]
              rw [condPMF_toReal, E.tau_prob_eq 1 ρ]
              simp only [hc.2, ↓reduceIte]
              exact div_pos (ENNReal.toReal_pos hc.1 (PMF.apply_ne_top _ _)) hρ_pos
            rw [h0, ENNReal.toReal_zero] at hr; exact lt_irrefl 0 hr
          simp only [h0, mul_zero]
          by_cases hτ : tauOf ω = ρ
          · have hν0 : E.ν 1 ω = 0 := by tauto
            simp [hν0]
          · simp [hτ]
        · obtain ⟨hν1, hτ⟩ := condPMF_ne_zero (E.ν 1) _ _ h0
          obtain ⟨k, hk⟩ := E.supp_edge_drop_fin_nonneg hν1 (rep j) ∅ 0 (Finset.notMem_empty _)
          have hk' : ω.1 ((rep j, ∅), (rep j, {0})) = ((k : ℤ) : EInt) := hk
          rw [show (νc 1 ω) = ENNReal.ofReal ((νc 1 ω).toReal) from (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm]
          dsimp only [νc, ExtractedLimit.condNu]
          rw [condPMF_toReal, E.tau_prob_eq 1 ρ]
          simp only [hτ, ↓reduceIte]
          rw [hk']
          change ((k : ℤ).toNat : ℝ≥0∞) * ENNReal.ofReal ((E.ν 1 ω).toReal / (∑' x, if tauOf x = ρ then (E.ν 0 x).toReal else 0)) =
            ENNReal.ofReal ((E.ν 1 ω).toReal * (k : ℝ) / (∑' x, if tauOf x = ρ then (E.ν 0 x).toReal else 0))
          rw [show ((k : ℤ).toNat : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) by
            rw [Int.toNat_natCast, ENNReal.ofReal_natCast]]
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
          congr 1; ring
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun ω _ => by
        by_cases h0 : E.ν 1 ω = 0
        · simp [h0]
        · by_cases hτ : tauOf ω = ρ
          · simp only [hτ, ↓reduceIte]
            obtain ⟨k, hk⟩ := E.supp_edge_drop_fin_nonneg h0 (rep j) ∅ 0 (Finset.notMem_empty _)
            have hk' : ω.1 ((rep j, ∅), (rep j, {0})) = ((k : ℤ) : EInt) := hk
            rw [hk']; dsimp only [eintToInt]
            exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg k)) hρ_pos.le
          · simp [hτ])]
      rw [← Finset.sum_div]
      refine ENNReal.ofReal_le_one.mpr ?_
      rw [div_le_one hρ_pos]
      exact E.cond_drop_bound_sum_le ρ (rep j) S_fin
    exact ENNReal.tsum_eq_iSup_sum ▸ iSup_le htoR
  -- Transition-avoidance proof for every `j : Fin s` and `Q ∈ transitionList Ps (S j.castSucc) (S j.succ)`.
  let sys : Fin s → MarkedSystem := fun j =>
    { K := K
      L := L
      Qs := transitionList Ps (S j.castSucc) (S j.succ)
      Qs_ne := transitionList_ne Ps hne (S j.castSucc) (S j.succ)
        (fun P hP => by
          have := hS0 P hP
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.isOrderIdeal_empty, Or.inl rfl⟩)
        (fun P hP hm => by
          obtain ⟨_, _, hor⟩ := Finset.mem_filter.mp hm
          rcases hor with he | ⟨_, _, hnu, _⟩
          · exact (hpos P hP).ne' (by have := congrArg Finset.card he; simpa using this)
          · exact hnu rfl)
      Qs_pos := transitionList_pos Ps (S j.castSucc) (S j.succ) (hS_mono j)
      r := rOf j K
      r_nonneg := hr_nn j K
      lawA := lawA j
      meanA_le_one := hmeanA j
      law := fun d => (νc d).map (toMarked j d)
      avoids_as := by
        intro d ωm hωm Q hQ ⟨f₀, hfinj₀, hfmem₀, hflt₀⟩
        -- Pull back `ωm` to `ω` in the support of `νc d`.
        have hex_ω : ∃ ω, νc d ω ≠ 0 ∧ toMarked j d ω = ωm := by
          rw [PMF.map_apply] at hωm
          by_contra hnone; push Not at hnone
          apply hωm
          exact (tsum_congr (fun ω => by
            by_cases h0 : νc d ω = 0
            · simp [h0]
            · simp [Ne.symm (hnone ω h0)])).trans tsum_zero
        obtain ⟨ω, hωc, rfl⟩ := hex_ω
        obtain ⟨hνd, hτ⟩ := condPMF_ne_zero (E.ν d) _ _ hωc
        obtain ⟨P, hP, I, J, hI, hJ, hIJ, hIS, hJT, rfl⟩ := (mem_transitionList_iff _ _ _ Q).mp hQ
        have hI_ne_J : I ≠ J := fun heq => hJT (heq ▸ hS_mono j P hP I hIS)
        have hJI_ne : (J \ I).Nonempty :=
          Finset.sdiff_nonempty.mpr (not_subset_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hIJ, hI_ne_J⟩))
        let eJI := (J \ I).equivFin
        let f : ↥(J \ I) → Finset (Fin d) × ℤ := fun a => f₀ (eJI a)
        have hfinj : Function.Injective f := hfinj₀.comp eJI.injective
        have hfmem : ∀ a : ↥(J \ I), (toMarked j d ω).points (f a) := fun a => hfmem₀ (eJI a)
        have hflt : ∀ a b : ↥(J \ I), P.lt a.val b.val → prodLt (f a) (f b) := fun a b hlt =>
          hflt₀ (eJI a) (eJI b) (by change P.lt (eJI.symm (eJI a)).val (eJI.symm (eJI b)).val; simpa using hlt)
        -- For each `a : ↥(J \ I)`, unpack its chain label `c a` with `.chain (c a) ∈ G j`, flag true, and exact integer offset.
        have hfa_spec : ∀ a : ↥(J \ I), ∃ c : Fin L,
            Label.chain c ∈ G j ∧ ω.2 (c, (f a).1) = true ∧
            ∃ z : ℤ, ω.1 ((.chain c, (f a).1), (rep j, (f a).1)) = (z : EInt) ∧
            (f a).2 = -(eintToInt (ω.1 ((rep j, ∅), (rep j, (f a).1)))) + z := by
          intro a
          have hm : (f a).2 - (toMarked j d ω).h (f a).1 ∈ (toMarked j d ω).M (f a).1 := hfmem a
          dsimp only [toMarked] at hm
          rw [dite_eq_left hωc] at hm
          obtain ⟨c, hc, hceq⟩ := Finset.mem_image.mp hm
          obtain ⟨_, hcj, hfl, hrel, _⟩ := Finset.mem_filter.mp hc
          obtain ⟨z, hz⟩ := (eintRel_eq_none_iff _).mp hrel
          refine ⟨c, hcj, hfl, z, hz, ?_⟩
          rw [hz] at hceq
          change z = (f a).2 - (-eintToInt (ω.1 ((rep j, ∅), (rep j, (f a).1)))) at hceq
          omega
        choose cf hcf_G hcf_fl zf hzf hfa_eq using hfa_spec
        -- Pick finite-sample radius `R` larger than ALL finite entries of `ω`.
        let R : ℕ := 2 * extRad ω + 1
        obtain ⟨k, hd, hw, _, _, _, _, π, hmatch⟩ := E.exists_perm_approx hνd R
        have hfin_match : ∀ p : DataI Ps L d, ∀ z : ℤ, ω.1 p = (z : EInt) →
            (sampleData hd hw (E.F (E.φ k)) π).1 p = z := fun p z hz => by
          have := hmatch.1 p; rw [hz] at this; exact this
        have hbot_match : ∀ p : DataI Ps L d, ω.1 p = ⊥ →
            (sampleData hd hw (E.F (E.φ k)) π).1 p < -(R : ℤ) := fun p hb => by
          have := hmatch.1 p; rw [hb] at this; exact this
        have htop_match : ∀ p : DataI Ps L d, ω.1 p = ⊤ →
            (R : ℤ) < (sampleData hd hw (E.F (E.φ k)) π).1 p := fun p ht => by
          have := hmatch.1 p; rw [ht] at this; exact this
        -- Every entry `(c a, x a) - (rep j, ∅)` is exact in the finite sample!
        let occ : Label Ps L → Finset (Fin d) → ℕ :=
          occTime (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π
        have hfa_time : ∀ a : ↥(J \ I),
            ((occ (.chain (cf a)) (f a).1 : ℤ) -
             (occ (rep j) ∅ : ℤ)) = (f a).2 := by
          intro a
          obtain ⟨q, hq⟩ := E.supp_same_label_fin_nonneg hνd (rep j) (f a).1
          have hm1 := hfin_match ((.chain (cf a), (f a).1), (rep j, (f a).1)) (zf a) (hzf a)
          have hm2 := hfin_match ((rep j, ∅), (rep j, (f a).1)) (q : ℤ) hq
          dsimp [sampleData] at hm1 hm2
          have heq := hfa_eq a
          rw [hq] at heq
          change (f a).2 = -(q : ℤ) + zf a at heq
          change ((occTime (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π (.chain (cf a)) (f a).1 : ℤ) -
            (occTime (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π (rep j) ∅ : ℤ)) = (f a).2
          omega
        -- Every flagged `(c a, x a)` belongs to `F (φ k)`.
        have hfa_mem_F : ∀ a : ↥(J \ I),
            colSet hd π (f a).1 (occ (.chain (cf a)) (f a).1) ∈ E.F (E.φ k) := by
          intro a
          have h2 := congrFun hmatch.2 (cf a, (f a).1)
          rw [hcf_fl a] at h2
          dsimp [sampleData] at h2
          exact by simpa using h2.symm
        -- Every occurrence time `H_{c a}(x a, π)` is `≤ seq (φ k) - d`.
        have hfa_le_n : ∀ a : ↥(J \ I),
            occ (.chain (cf a)) (f a).1 ≤ E.seq (E.φ k) - d :=
          fun a => (occTime_le_cutoff hd hw (E.F (E.φ k)) π (.chain (cf a)) (f a).1).trans (by omega)
        -- Helper: `|(f a).2| ≤ R` for every `a : J \ I`.
        have hfa_abs : ∀ a : ↥(J \ I), (f a).2.natAbs ≤ R := by
          intro a
          obtain ⟨q, hq⟩ := E.supp_same_label_fin_nonneg hνd (rep j) (f a).1
          have hqR : q ≤ extRad ω := by
            have := eintNatAbs_le_extRad ω ((rep j, ∅), (rep j, (f a).1)) hq
            simpa using this
          have hzR : (zf a).natAbs ≤ extRad ω :=
            eintNatAbs_le_extRad ω ((.chain (cf a), (f a).1), (rep j, (f a).1)) (hzf a)
          have hza : ((zf a).natAbs : ℤ) = |zf a| := Int.natCast_natAbs (zf a)
          have heq := hfa_eq a
          rw [hq] at heq
          change (f a).2 = -(q : ℤ) + zf a at heq
          have : (f a).2.natAbs ≤ q + (zf a).natAbs := by
            have h1 := Int.natAbs_add_le (-(q : ℤ)) (zf a)
            simpa [heq] using h1
          have hR_def : R = 2 * extRad ω + 1 := rfl
          omega
        -- If `I` is nonempty, `I ∈ G i` for some `i < j`, so `H_I(∅, π) < H_{c a}(x a, π)` for ALL `a : J \ I`.
        have hI_lt_all : ∀ (hneI : I.Nonempty) (a : ↥(J \ I)),
            occ (.ideal ⟨P, hP, I, hI, hneI, fun hu =>
              hI_ne_J (Finset.Subset.antisymm hIJ (hu ▸ Finset.subset_univ J))⟩) ∅
            < occ (.chain (cf a)) (f a).1 := by
          intro hneI a
          let hnuI : I ≠ Finset.univ := fun hu =>
            hI_ne_J (Finset.Subset.antisymm hIJ (hu ▸ Finset.subset_univ J))
          let ilI : IdealLabel Ps := ⟨P, hP, I, hI, hneI, hnuI⟩
          obtain ⟨_, _, hor⟩ := Finset.mem_filter.mp hIS
          have hI_in_Gi : ∃ i : Fin s, i < j ∧ Label.ideal ilI ∈ G i := by
            rcases hor with rfl | ⟨_, _, _, i, hi, hGi⟩
            · exact (Finset.not_nonempty_empty hneI).elim
            · exact ⟨i, hi, hGi⟩
          obtain ⟨i, hij, hGi⟩ := hI_in_Gi
          have hlt_ρ : relLt (.ideal ilI) (rep j) := hG_lt i j hij _ hGi _ (hrep_mem j)
          have hbot_I : ω.1 ((.ideal ilI, ∅), (rep j, ∅)) = ⊥ := by
            dsimp only [relLt] at hlt_ρ
            rw [← hτ] at hlt_ρ; exact (eintRel_eq_some_false_iff _).mp hlt_ρ
          have hmI := hbot_match ((.ideal ilI, ∅), (rep j, ∅)) hbot_I
          dsimp [sampleData] at hmI
          have hfa_a := hfa_abs a
          have hft := hfa_time a
          have : ((f a).2.natAbs : ℤ) = |(f a).2| := Int.natCast_natAbs (f a).2
          change ((occTime (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π (.chain (cf a)) (f a).1 : ℤ) -
            (occTime (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π (rep j) ∅ : ℤ)) = (f a).2 at hft
          change occTime (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π (.ideal ilI) ∅ <
            occTime (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π (.chain (cf a)) (f a).1
          omega
        -- Build the weak copy `gI` of `I` (if nonempty) in `F (φ k) ∩ 2^{V_{H_I(∅, π)}}`.
        have hI_copy : ∃ gI : Fin P.n → Finset (Fin (E.seq (E.φ k))),
            (∀ x ∈ I, gI x ∈ E.F (E.φ k)) ∧
            (∀ x ∈ I, ∀ y ∈ I, gI x = gI y → x = y) ∧
            (∀ x ∈ I, ∀ y ∈ I, P.lt x y → gI x ⊂ gI y) ∧
            (∀ x ∈ I, ∀ a : ↥(J \ I), gI x ⊂ colSet hd π (f a).1 (occ (.chain (cf a)) (f a).1)) := by
          by_cases hneI : I.Nonempty
          · let hnuI : I ≠ Finset.univ := fun hu =>
              hI_ne_J (Finset.Subset.antisymm hIJ (hu ▸ Finset.subset_univ J))
            let ilI : IdealLabel Ps := ⟨P, hP, I, hI, hneI, hnuI⟩
            let tI := occ (.ideal ilI) ∅
            have hspec := occTime_spec (L := L) hd hw (E.F (E.φ k)) π (.ideal ilI) ∅
            rcases hspec with hcut | ⟨fI, hfIi, hfIm, hfIl⟩
            · -- Cutoff contradiction: `tI ≥ w (φ k) > u (φ k) ≥ |colSet ... (H_{c a})|`, contradicting `hI_lt_all`!
              exfalso
              obtain ⟨a₀, ha₀⟩ := hJI_ne
              have hlt := hI_lt_all hneI ⟨a₀, ha₀⟩
              have htI_le : tI ≤ E.seq (E.φ k) - d :=
                (occTime_le_cutoff hd hw (E.F (E.φ k)) π (.ideal ilI) ∅).trans (by omega)
              rw [card_colSet hd π ∅ htI_le] at hcut
              have hFmem := hfa_mem_F ⟨a₀, ha₀⟩
              have hcr := (E.hFrk (E.φ k) _ hFmem).2
              rw [card_colSet hd π (f ⟨a₀, ha₀⟩).1 (hfa_le_n ⟨a₀, ha₀⟩)] at hcr
              have htI_eq : tI = occ (.ideal ⟨P, hP, I, hI, hneI, fun hu =>
                  hI_ne_J (Finset.Subset.antisymm hIJ (hu ▸ Finset.subset_univ J))⟩) ∅ := rfl
              rw [Finset.card_empty] at hcut
              omega
            · let a_def := hJI_ne.choose
              refine ⟨fun x => if hx : x ∈ I then fI ⟨x, hx⟩ else ∅, ?_, ?_, ?_, ?_⟩
              · intro x hx; simp only [hx, ↓reduceDIte]; exact (hfIm ⟨x, hx⟩).1
              · intro x hx y hy hxy
                simp only [hx, hy, ↓reduceDIte] at hxy
                exact congrArg Subtype.val (hfIi hxy)
              · intro x hx y hy hlt
                simp only [hx, hy, ↓reduceDIte]; exact hfIl ⟨x, hx⟩ ⟨y, hy⟩ hlt
              · intro x hx a
                simp only [hx, ↓reduceDIte]
                have hsub1 : fI ⟨x, hx⟩ ⊆ colSet hd π ∅ tI := (hfIm ⟨x, hx⟩).2
                have hlt := hI_lt_all hneI a
                have hss2 : colSet hd π ∅ tI ⊂
                    colSet hd π (f a).1 (occ (.chain (cf a)) (f a).1) :=
                  colSet_strict_mono_prodLt hd π
                    ((occTime_le_cutoff hd hw (E.F (E.φ k)) π (.ideal ilI) ∅).trans (by omega))
                    (hfa_le_n a)
                    ⟨Finset.empty_subset _, Int.ofNat_le.mpr hlt.le,
                      fun heq => hlt.ne (Int.ofNat.inj (congrArg Prod.snd heq))⟩
                exact ssubset_of_subset_of_ssubset hsub1 hss2
          · refine ⟨fun _ => ∅,
              fun x hx => (hneI ⟨x, hx⟩).elim,
              fun x hx => (hneI ⟨x, hx⟩).elim,
              fun x hx => (hneI ⟨x, hx⟩).elim,
              fun x hx => (hneI ⟨x, hx⟩).elim⟩
        obtain ⟨gI, hgI_mem, hgI_inj, hgI_lt, hgI_ss⟩ := hI_copy
        -- Combine `gI` (on `I`) and `a ↦ colSet (f a).1 (H_{c a})` (on `J \ I`) into a weak copy of `J`!
        let g (x : J) : Finset (Fin (E.seq (E.φ k))) :=
          if hx : x.val ∈ I then gI x.val
          else
            let a : ↥(J \ I) := ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩
            colSet hd π (f a).1 (occ (.chain (cf a)) (f a).1)
        have hg_mem : ∀ x : J, g x ∈ E.F (E.φ k) := by
          intro x; dsimp only [g]; split_ifs with hx
          · exact hgI_mem x.val hx
          · exact hfa_mem_F ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩
        have hg_inj : Function.Injective g := by
          intro x y hxy; dsimp only [g] at hxy
          by_cases hx : x.val ∈ I <;> by_cases hy : y.val ∈ I
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact Subtype.ext (hgI_inj x.val hx y.val hy hxy)
          · exfalso; simp only [hx, hy, ↓reduceDIte] at hxy
            exact (hgI_ss x.val hx ⟨y.val, Finset.mem_sdiff.mpr ⟨y.property, hy⟩⟩).ne hxy
          · exfalso; simp only [hx, hy, ↓reduceDIte] at hxy
            exact (hgI_ss y.val hy ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩).ne hxy.symm
          · simp only [hx, hy, ↓reduceDIte] at hxy
            let ax : ↥(J \ I) := ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩
            let ay : ↥(J \ I) := ⟨y.val, Finset.mem_sdiff.mpr ⟨y.property, hy⟩⟩
            have ⟨h1, h2⟩ := colSet_injective hd π (hfa_le_n ax) (hfa_le_n ay) hxy
            have hfa_eq_pt : f ax = f ay := Prod.ext h1 (by
              rw [← hfa_time ax, ← hfa_time ay, h2])
            have hax_eq : ax = ay := hfinj hfa_eq_pt
            exact Subtype.ext (show x.val = y.val from congrArg (fun z : ↥(J \ I) => z.val) hax_eq)
        have hg_lt : ∀ x y : J, P.lt x.val y.val → g x ⊂ g y := by
          intro x y hlt; dsimp only [g]
          by_cases hx : x.val ∈ I <;> by_cases hy : y.val ∈ I
          · simp only [hx, hy, ↓reduceDIte]; exact hgI_lt x.val hx y.val hy hlt
          · simp only [hx, hy, ↓reduceDIte]
            exact hgI_ss x.val hx ⟨y.val, Finset.mem_sdiff.mpr ⟨y.property, hy⟩⟩
          · exact (hx (hI x.val y.val hlt hy)).elim
          · simp only [hx, hy, ↓reduceDIte]
            let ax : ↥(J \ I) := ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩
            let ay : ↥(J \ I) := ⟨y.val, Finset.mem_sdiff.mpr ⟨y.property, hy⟩⟩
            have hpl : prodLt (f ax) (f ay) := hflt ax ay hlt
            refine colSet_strict_mono_prodLt hd π (hfa_le_n ax) (hfa_le_n ay) ⟨hpl.1, ?_, ?_⟩
            · have h2 := hpl.2.1; rw [← hfa_time ax, ← hfa_time ay] at h2
              exact Int.ofNat_le.mpr (by
                show occ (.chain (cf ax)) (f ax).1 ≤ occ (.chain (cf ay)) (f ay).1
                omega)
            · intro heq; apply hpl.2.2
              have h1 := congrArg Prod.fst heq
              have h2 := Int.ofNat.inj (congrArg Prod.snd heq)
              exact Prod.ext h1 (by rw [← hfa_time ax, ← hfa_time ay, h2])
        -- First rule out `J = Finset.univ` (contradicts `Avoids P (F (φ k))`).
        have hnuJ : J ≠ Finset.univ := by
          intro huniv
          refine E.hFav (E.φ k) P hP ⟨fun x => g ⟨x, huniv ▸ Finset.mem_univ x⟩,
            fun x y h => congrArg Subtype.val (hg_inj h),
            fun x => hg_mem _,
            fun x y h => hg_lt _ _ h⟩
        -- Hence `J` is a nonempty proper order ideal of `P`, so `Label.ideal J` exists!
        have hneJ : J.Nonempty := hJI_ne.mono Finset.sdiff_subset
        let ilJ : IdealLabel Ps := ⟨P, hP, J, hJ, hneJ, hnuJ⟩
        -- Since `J ∉ S j.succ P`, `ilJ` is strictly above `rep j` in `τ`!
        have hrep_lt_J : relLt (rep j) (.ideal ilJ) := by
          by_cases hJ_d : relLt (.ideal ilJ) .dummy
          · have hcl : repClass (.ideal ilJ) ∈ nonDummyClasses :=
              Finset.mem_image_of_mem repClass (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ_d⟩)
            let j' : Fin s := ⟨rankOf (repClass (.ideal ilJ)), hrank_lt _ hcl⟩
            have hGj' : G j' = repClass (.ideal ilJ) := hrank_inj (hG_mem j') hcl (hG_rank j')
            have hJ_in : Label.ideal ilJ ∈ G j' := by
              rw [hGj']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrelEq_refl _⟩
            have hj_lt_j' : j < j' := by
              by_contra hle; push Not at hle
              exact hJT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ,
                Or.inr ⟨hP, hneJ, hnuJ, j', Nat.lt_succ_of_le hle, hJ_in⟩⟩)
            exact hG_lt j j' hj_lt_j' _ (hrep_mem j) _ hJ_in
          · -- `ilJ` is in the dummy class (`relEq .dummy ilJ`).
            rcases hrel_trich (.ideal ilJ) .dummy with hlt | heq | hgt
            · exact (hJ_d hlt).elim
            · exact hrelLt_eq_right (rep j) .dummy (.ideal ilJ) (hrep_lt_dummy j) (hrelEq_symm _ _ heq)
            · exact (hdummy_top (.ideal ilJ) hgt).elim
        -- Pick `a_max ∈ J \ I` maximizing `H_{c a}(x a, π)`; then `g` lies in `colSet univ T_max`!
        let a_univ : Finset ↥(J \ I) := Finset.univ
        have ha_ne : a_univ.Nonempty := ⟨⟨hJI_ne.choose, hJI_ne.choose_spec⟩, Finset.mem_univ _⟩
        obtain ⟨a_max, _, hmax⟩ := Finset.exists_max_image a_univ
          (fun a => occ (.chain (cf a)) (f a).1) ha_ne
        let T_max := occ (.chain (cf a_max)) (f a_max).1
        have hg_sub : ∀ x : J, g x ⊆ colSet hd π Finset.univ T_max := by
          intro x; dsimp only [g]
          by_cases hx : x.val ∈ I
          · simp only [hx, ↓reduceDIte]
            exact (hgI_ss x.val hx a_max).subset.trans
              (colSet_mono_horiz hd π (Finset.subset_univ _) T_max)
          · simp only [hx, ↓reduceDIte]
            let ax : ↥(J \ I) := ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩
            exact (colSet_mono_horiz hd π (Finset.subset_univ _) _).trans
              (colSet_mono_time hd π Finset.univ (hmax ax (Finset.mem_univ _)))
        have hJ_occ : occ (.ideal ilJ) Finset.univ ≤ T_max := by
          rw [occTime_le_iff]; right
          exact ⟨g, hg_inj, fun x => ⟨hg_mem x, hg_sub x⟩, fun x y h => hg_lt x y h⟩
        -- Contradiction: `H_J(univ, π) - H_{rep j}(∅, π) > R ≥ T_max - H_{rep j}(∅, π)`!
        have hJ_top : ω.1 ((.ideal ilJ, ∅), (rep j, ∅)) = ⊤ := by
          dsimp only [relLt] at hrep_lt_J
          rw [← hτ] at hrep_lt_J
          exact E.supp_antisym_bot hνd ((eintRel_eq_some_false_iff _).mp hrep_lt_J)
        have hJ_univ_top : ω.1 ((.ideal ilJ, Finset.univ), (rep j, ∅)) = ⊤ := by
          obtain ⟨qJ, hqJ⟩ := E.supp_same_label_fin_nonneg hνd (.ideal ilJ) Finset.univ
          exact E.supp_add_fin_top hνd (E.supp_antisym_fin hνd hqJ) hJ_top
        have hmJ := htop_match ((.ideal ilJ, Finset.univ), (rep j, ∅)) hJ_univ_top
        dsimp [sampleData] at hmJ
        have hfa_a := hfa_abs a_max
        have hft := hfa_time a_max
        have : ((f a_max).2.natAbs : ℤ) = |(f a_max).2| := Int.natCast_natAbs (f a_max).2
        change ((occTime (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π (.chain (cf a_max)) (f a_max).1 : ℤ) -
          (occTime (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π (rep j) ∅ : ℤ)) = (f a_max).2 at hft
        change occTime (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π (.ideal ilJ) Finset.univ ≤
          occTime (Ps := Ps) (L := L) hd hw (E.F (E.φ k)) π (.chain (cf a_max)) (f a_max).1 at hJ_occ
        omega
      card_M_le := by
        intro d ωm hωm x
        rw [PMF.map_apply] at hωm
        by_contra hgt
        apply hωm
        exact (tsum_congr (fun ω => by
          by_cases heq : ωm = toMarked j d ω
          · subst heq
            have hle : ((toMarked j d ω).M x).card ≤ L := by
              dsimp only [toMarked]; split_ifs
              · exact hmark_card_le j K d x ω
              · simp
            exact (hgt hle).elim
          · simp [heq])).trans tsum_zero
      expected_marks := by
        intro d x
        have hsumm_m : Summable (fun ωm : MarkedData d K =>
            (((νc d).map (toMarked j d)) ωm).toReal * ((ωm.M x).card : ℝ)) := by
          have hs_map : Summable (fun ωm : MarkedData d K => (((νc d).map (toMarked j d)) ωm).toReal) :=
            ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
          exact Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
            (fun ωm => by
              by_cases h0 : ((νc d).map (toMarked j d)) ωm = 0
              · simp [h0]
              · have hle : (ωm.M x).card ≤ L := by
                  rw [PMF.map_apply] at h0
                  by_contra hgt; apply h0
                  exact (tsum_congr (fun ω => by
                    by_cases heq : ωm = toMarked j d ω
                    · subst heq
                      have : ((toMarked j d ω).M x).card ≤ L := by
                        dsimp only [toMarked]; split_ifs
                        · exact hmark_card_le j K d x ω
                        · simp
                      exact (hgt this).elim
                    · simp [heq])).trans tsum_zero
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) ENNReal.toReal_nonneg)
            (hs_map.mul_right (L : ℝ))
        rw [pmf_map_expect_eq (νc d) (toMarked j d) (fun ωm => ((ωm.M x).card : ℝ)) (fun _ => Nat.cast_nonneg _) hsumm_m]
        have hmatch : (fun ω => (νc d ω).toReal * (((toMarked j d ω).M x).card : ℝ)) =
            (fun ω => (νc d ω).toReal * ((markSet j K ∅ (projCol x ω)).card : ℝ)) := by
          funext ω; by_cases h0 : νc d ω = 0
          · simp [h0]
          · congr 1
            have : (toMarked j d ω).M x = markSet j K x ω := by
              dsimp only [toMarked]; rw [dite_eq_left h0]
            rw [this, hmark_col]
        rw [hmatch]
        have hs0 : Summable (fun ω₀ => (νc 0 ω₀).toReal * ((markSet j K ∅ ω₀).card : ℝ)) :=
          Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
            (fun ω₀ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hmark_card_le j K 0 ∅ ω₀)) ENNReal.toReal_nonneg)
            (hsumm_c0.mul_right (L : ℝ))
        have hcol_eq := E.condNu_col_consistent ρ hρ_pos d x
        have hmap_exp := pmf_map_expect_eq (νc d) (projCol x) (fun ω₀ => ((markSet j K ∅ ω₀).card : ℝ))
          (fun _ => Nat.cast_nonneg _) (by rwa [hcol_eq])
        rw [hcol_eq] at hmap_exp
        exact hmap_exp.symm
      edge_law := by
        intro d x i hi
        rw [PMF.map_comp]
        have hmap_congr : ((νc d).map (fun ω => ((toMarked j d ω).h x - (toMarked j d ω).h (insert i x)).toNat)) =
            ((νc d).map (fun ω => (eintToInt ((projEdge x i ω).1 ((rep j, ∅), (rep j, {0})))).toNat)) := by
          ext a
          simp only [PMF.map_apply]
          congr 1; funext ω
          by_cases h0 : νc d ω = 0
          · simp [h0]
          · obtain ⟨hνd, _⟩ := condPMF_ne_zero (E.ν d) _ _ h0
            obtain ⟨k1, hk1⟩ := E.supp_same_label_fin_nonneg hνd (rep j) x
            obtain ⟨k2, hk2⟩ := E.supp_edge_drop_fin_nonneg hνd (rep j) x i hi
            have hk_ins := E.supp_add_fin hνd hk1 hk2
            have heq_int : (toMarked j d ω).h x - (toMarked j d ω).h (insert i x) =
                eintToInt ((projEdge x i ω).1 ((rep j, ∅), (rep j, {0}))) := by
              dsimp only [toMarked, projEdge]
              rw [dite_eq_left h0]
              simp only [Finset.notMem_empty, ↓reduceIte, Finset.mem_singleton_self]
              rw [hk1, hk2]
              have hk_ins' : ω.1 ((rep j, ∅), (rep j, insert i x)) = (((k1 + k2 : ℕ) : ℤ) : EInt) := by
                simpa [Nat.cast_add] using hk_ins
              rw [hk_ins']
              change -((k1 : ℤ)) - -(((k1 + k2 : ℕ) : ℤ)) = (k2 : ℤ)
              omega
            rw [heq_int]
        change (νc d).map (fun ω => ((toMarked j d ω).h x - (toMarked j d ω).h (insert i x)).toNat) = lawA j
        rw [hmap_congr]
        change (νc d).map ((fun ω₁ => (eintToInt (ω₁.1 ((rep j, ∅), (rep j, {0})))).toNat) ∘ projEdge x i) = lawA j
        rw [← PMF.map_comp, E.condNu_edge_consistent ρ hρ_pos d x i hi] }
  refine ⟨s, sys, S, hs_pos, hS0, hSs, fun j => rfl, ?_⟩
  have : ε' ≤ ε := min_le_left _ _
  linarith [hK_sum]

end PosetConvergence
