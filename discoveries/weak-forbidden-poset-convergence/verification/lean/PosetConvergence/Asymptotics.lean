import PosetConvergence.Defs

open scoped BigOperators

namespace PosetConvergence

/-! ## LYM inequality and basic bounds -/

/-- A family avoiding a chain of length `L + 1` has Lubell mass at most `L`. -/
theorem lubellMass_le_of_avoids_chain {n L : ℕ} (F : Finset (Finset (Fin n)))
    (hF : Avoids (FinPoset.chain (L + 1)) F) :
    lubellMass n F ≤ (L : ℝ) := by
  classical
  -- Maximal chain determined by a permutation σ : Equiv.Perm (Fin n).
  let chainSet (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
    (Finset.univ.filter (fun i : Fin n => i.val < k)).image σ
  -- For any X : Finset (Fin n), count permutations σ with chainSet σ X.card = X.
  have hchain_eq : ∀ (σ : Equiv.Perm (Fin n)) (k : ℕ), k ≤ n →
      (chainSet σ k).card = k := by
    intro σ k hk
    rw [Finset.card_image_of_injective _ σ.injective]
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_ |>.trans (Finset.card_range k)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; exact Fin.ext h
    · intro r hr
      exact ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩
  have hchain_mono : ∀ (σ : Equiv.Perm (Fin n)) {i j : ℕ}, i < j → j ≤ n →
      chainSet σ i ⊂ chainSet σ j := by
    intro σ i j hij hjn
    refine ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · apply Finset.image_subset_image
      intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hr).2 hij⟩
    · intro heq
      have hcard := congrArg Finset.card heq
      rw [hchain_eq σ i (by omega), hchain_eq σ j hjn] at hcard
      omega
  -- Every permutation σ hits F in at most L ranks.
  have hhit_le : ∀ σ : Equiv.Perm (Fin n),
      ((Finset.range (n + 1)).filter (fun k => chainSet σ k ∈ F)).card ≤ L := by
    intro σ
    by_contra hgt
    push_neg at hgt
    let hits := (Finset.range (n + 1)).filter (fun k => chainSet σ k ∈ F)
    have hcard : L + 1 ≤ hits.card := hgt
    let e := hits.orderEmbOfFin rfl
    apply hF
    refine ⟨fun i => chainSet σ (e ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩), ?_, ?_, ?_⟩
    · intro i j hij
      by_contra hne
      have : i < j ∨ j < i := lt_or_gt_of_ne hne
      rcases this with h | h
      · have hlt : e ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩ < e ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩ :=
          e.strictMono h
        have hjle : e ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩ ≤ n := by
          have := (Finset.mem_filter.mp (hits.orderEmbOfFin_mem rfl ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩)).1
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
        have hss := hchain_mono σ hlt hjle
        exact hss.ne hij
      · have hlt : e ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩ < e ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩ :=
          e.strictMono h
        have hile : e ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩ ≤ n := by
          have := (Finset.mem_filter.mp (hits.orderEmbOfFin_mem rfl ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩)).1
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
        have hss := hchain_mono σ hlt hile
        exact hss.ne hij.symm
    · intro i
      exact (Finset.mem_filter.mp (hits.orderEmbOfFin_mem rfl ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩)).2
    · intro i j hij
      have hlt : e ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩ < e ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩ :=
        e.strictMono hij
      have hjle : e ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩ ≤ n := by
        have := (Finset.mem_filter.mp (hits.orderEmbOfFin_mem rfl ⟨j.val, lt_of_lt_of_le j.isLt hcard⟩)).1
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
      exact hchain_mono σ hlt hjle
  -- Count permutations σ with `chainSet σ X.card = X`.
  have hcount_perm : ∀ X : Finset (Fin n),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => chainSet σ X.card = X)).card =
      X.card.factorial * (n - X.card).factorial := by
    intro X
    by_cases hn : n = 0
    · subst hn
      have hX : X = ∅ := Finset.eq_empty_of_isEmpty X
      subst hX
      simp [chainSet]
    · have hXle : X.card ≤ n := by
        simpa using Finset.card_le_univ X
      -- Construct a bijection between `{σ | chainSet σ X.card = X}` and `Perm X × Perm Xᶜ`.
      let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => chainSet σ X.card = X)
      let eFin1 : Fin X.card ≃ X := X.equivFin.symm
      let eFin2 : Fin (n - X.card) ≃ (Xᶜ : Finset (Fin n)) :=
        (finCongr (by rw [Finset.card_compl]; simp)).trans (Xᶜ : Finset (Fin n)).equivFin.symm
      let bij : (Equiv.Perm (Fin X.card) × Equiv.Perm (Fin (n - X.card))) → S := fun ⟨p, q⟩ =>
        let f : Fin n → Fin n := fun i =>
          if hi : i.val < X.card then (eFin1 (p ⟨i.val, hi⟩)).val
          else (eFin2 (q ⟨i.val - X.card, by omega⟩)).val
        have hfinj : Function.Injective f := by
          intro i j hij
          by_cases hi : i.val < X.card <;> by_cases hj : j.val < X.card
          · simp only [f, hi, hj, ↓reduceDIte] at hij
            have h1 := p.injective (eFin1.injective (Subtype.ext hij))
            have h2 := congrArg Fin.val h1
            exact Fin.ext h2
          · exfalso
            simp only [f, hi, hj, ↓reduceDIte] at hij
            have hm1 : (eFin1 (p ⟨i.val, hi⟩)).val ∈ X := (eFin1 _).property
            have hm2 : (eFin2 (q ⟨j.val - X.card, by omega⟩)).val ∈ Xᶜ := (eFin2 _).property
            rw [hij] at hm1
            exact (Finset.mem_compl.mp hm2) hm1
          · exfalso
            simp only [f, hi, hj, ↓reduceDIte] at hij
            have hm1 : (eFin2 (q ⟨i.val - X.card, by omega⟩)).val ∈ Xᶜ := (eFin2 _).property
            have hm2 : (eFin1 (p ⟨j.val, hj⟩)).val ∈ X := (eFin1 _).property
            rw [hij] at hm1
            exact (Finset.mem_compl.mp hm1) hm2
          · simp only [f, hi, hj, ↓reduceDIte] at hij
            have h1 := q.injective (eFin2.injective (Subtype.ext hij))
            have h2 := congrArg Fin.val h1
            dsimp at h2; ext; omega
        let σ : Equiv.Perm (Fin n) :=
          Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
        ⟨σ, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          apply Finset.eq_of_subset_of_card_le
          · intro y hy
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
            have hi' : i.val < X.card := (Finset.mem_filter.mp hi).2
            change f i ∈ X
            simp only [f, hi', ↓reduceDIte]
            exact (eFin1 _).property
          · rw [hchain_eq σ X.card hXle]⟩
      have hbij_inj : Function.Injective bij := by
        intro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
        have hfun : ∀ i : Fin n, (bij ⟨p₁, q₁⟩).val i = (bij ⟨p₂, q₂⟩).val i :=
          fun i => congrArg (fun x => x.val i) heq
        apply Prod.ext
        · ext i
          have := hfun ⟨i.val, lt_of_lt_of_le i.isLt hXle⟩
          simp only [bij, Equiv.ofBijective_apply, i.isLt, ↓reduceDIte] at this
          have := eFin1.injective (Subtype.ext this)
          exact congrArg Fin.val this
        · ext i
          have hi_ge : ¬ (X.card + i.val < X.card) := by omega
          have hi_lt : X.card + i.val < n := by omega
          have := hfun ⟨X.card + i.val, hi_lt⟩
          simp only [bij, Equiv.ofBijective_apply, hi_ge, ↓reduceDIte] at this
          have := eFin2.injective (Subtype.ext this)
          have hidx : (⟨X.card + i.val - X.card, by omega⟩ : Fin (n - X.card)) = i := by
            ext; dsimp; omega
          rw [hidx] at this
          exact congrArg Fin.val this
      have hbij_surj : Function.Surjective bij := by
        intro ⟨σ, hσ⟩
        have hmem : chainSet σ X.card = X := (Finset.mem_filter.mp hσ).2
        have hσ_maps : ∀ i : Fin X.card, σ ⟨i.val, lt_of_lt_of_le i.isLt hXle⟩ ∈ X := by
          intro i
          have hmem' : σ ⟨i.val, lt_of_lt_of_le i.isLt hXle⟩ ∈ chainSet σ X.card :=
            Finset.mem_image.mpr ⟨⟨i.val, lt_of_lt_of_le i.isLt hXle⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
          rw [hmem] at hmem'
          exact hmem'
        have hσ_compl : ∀ i : Fin (n - X.card), σ ⟨X.card + i.val, by omega⟩ ∈ Xᶜ := by
          intro i
          rw [Finset.mem_compl]
          intro hin
          have hin' : σ ⟨X.card + i.val, by omega⟩ ∈ chainSet σ X.card := hmem.symm ▸ hin
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hin'
          have hj' : j.val < X.card := (Finset.mem_filter.mp hj).2
          have := congrArg Fin.val (σ.injective hjeq)
          dsimp at this; omega
        let pf : Fin X.card → Fin X.card := fun i => eFin1.symm ⟨σ ⟨i.val, lt_of_lt_of_le i.isLt hXle⟩, hσ_maps i⟩
        let qf : Fin (n - X.card) → Fin (n - X.card) := fun i => eFin2.symm ⟨σ ⟨X.card + i.val, by omega⟩, hσ_compl i⟩
        have hp_inj : Function.Injective pf := by
          intro i j hij
          have := congrArg (fun x => (eFin1 x).val) hij
          simp only [pf, Equiv.apply_symm_apply] at this
          have h2 := congrArg Fin.val (σ.injective this)
          exact Fin.ext h2
        have hq_inj : Function.Injective qf := by
          intro i j hij
          have := congrArg (fun x => (eFin2 x).val) hij
          simp only [qf, Equiv.apply_symm_apply] at this
          have := congrArg Fin.val (σ.injective this)
          dsimp at this; ext; omega
        let p : Equiv.Perm (Fin X.card) := Equiv.ofBijective pf ((Fintype.bijective_iff_injective_and_card pf).mpr ⟨hp_inj, rfl⟩)
        let q : Equiv.Perm (Fin (n - X.card)) := Equiv.ofBijective qf ((Fintype.bijective_iff_injective_and_card qf).mpr ⟨hq_inj, rfl⟩)
        refine ⟨⟨p, q⟩, Subtype.ext ?_⟩
        ext i
        change (if hi : i.val < X.card then (eFin1 (p ⟨i.val, hi⟩)).val
          else (eFin2 (q ⟨i.val - X.card, by omega⟩)).val).val = (σ i).val
        by_cases hi : i.val < X.card
        · simp only [hi, ↓reduceDIte, p, Equiv.ofBijective_apply, pf, Equiv.apply_symm_apply]
        · simp only [hi, ↓reduceDIte, q, Equiv.ofBijective_apply, qf, Equiv.apply_symm_apply]
          congr 2; ext; dsimp; omega
      have hcard_eq : Fintype.card S =
          Fintype.card (Equiv.Perm (Fin X.card) × Equiv.Perm (Fin (n - X.card))) :=
        (Fintype.card_of_bijective ⟨hbij_inj, hbij_surj⟩).symm
      rw [← Fintype.card_coe S, hcard_eq, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  -- Double counting: ∑_σ hits(σ) = ∑_{X ∈ F} X.card! * (n - X.card)!.
  have hdouble :
      ∑ σ : Equiv.Perm (Fin n), ((Finset.range (n + 1)).filter (fun k => chainSet σ k ∈ F)).card =
      ∑ X ∈ F, X.card.factorial * (n - X.card).factorial := by
    calc ∑ σ : Equiv.Perm (Fin n), ((Finset.range (n + 1)).filter (fun k => chainSet σ k ∈ F)).card
        = ∑ σ : Equiv.Perm (Fin n), ∑ X ∈ F, if chainSet σ X.card = X then 1 else 0 := by
          congr 1; funext σ
          have hcard_bij :
              ((Finset.range (n + 1)).filter (fun k => chainSet σ k ∈ F)).card =
              (F.filter (fun X => chainSet σ X.card = X)).card := by
            refine Finset.card_bij (fun k _ => chainSet σ k) ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
              exact ⟨hk.2, by rw [hchain_eq σ k (by omega)]⟩
            · intro k₁ hk₁ k₂ hk₂ heq
              have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1)
              have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1)
              have := congrArg Finset.card heq
              rwa [hchain_eq σ k₁ h1, hchain_eq σ k₂ h2] at this
            · intro X hX
              simp only [Finset.mem_filter] at hX
              refine ⟨X.card, ?_, hX.2⟩
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨Nat.lt_succ_of_le (by simpa using Finset.card_le_univ X), hX.2.symm ▸ hX.1⟩
          rw [hcard_bij, Finset.card_filter]
      _ = ∑ X ∈ F, ∑ σ : Equiv.Perm (Fin n), if chainSet σ X.card = X then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ X ∈ F, X.card.factorial * (n - X.card).factorial := by
          congr 1; funext X
          rw [← Finset.card_filter, hcount_perm X]
  have hn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcast : (n.factorial : ℝ) * lubellMass n F ≤ (n.factorial : ℝ) * (L : ℝ) := by
    calc (n.factorial : ℝ) * lubellMass n F
        = ∑ X ∈ F, (n.factorial : ℝ) * ((Nat.choose n X.card : ℝ))⁻¹ := by
          rw [lubellMass, Finset.mul_sum]
      _ = ∑ X ∈ F, ((X.card.factorial * (n - X.card).factorial : ℕ) : ℝ) := by
          congr 1; funext X
          have hXle : X.card ≤ n := by simpa using Finset.card_le_univ X
          have hch := Nat.choose_mul_factorial_mul_factorial hXle
          have hch_pos : (Nat.choose n X.card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos hXle).ne'
          field_simp [hch_pos]
          have : n.factorial = Nat.choose n X.card * (X.card.factorial * (n - X.card).factorial) := by
            linarith [hch]
          exact_mod_cast this
      _ = ((∑ X ∈ F, X.card.factorial * (n - X.card).factorial : ℕ) : ℝ) := by push_cast; rfl
      _ = ((∑ σ : Equiv.Perm (Fin n), ((Finset.range (n + 1)).filter (fun k => chainSet σ k ∈ F)).card : ℕ) : ℝ) := by
          rw [← hdouble]
      _ ≤ ((∑ _σ : Equiv.Perm (Fin n), L : ℕ) : ℝ) := by
          exact_mod_cast Finset.sum_le_sum (fun σ _ => hhit_le σ)
      _ = (n.factorial : ℝ) * (L : ℝ) := by
          simp [Fintype.card_perm, Fintype.card_fin]
  exact le_of_mul_le_mul_left hcast hn_pos

/-- Every `Ps`-free family avoids a chain of length `P.n` for every `P ∈ Ps`. -/
lemma avoids_chain_of_avoidsList {n : ℕ} {Ps : List FinPoset} {P : FinPoset}
    (hP : P ∈ Ps) {F : Finset (Finset (Fin n))} (hF : AvoidsList Ps F) :
    Avoids (FinPoset.chain P.n) F := by
  rintro ⟨f, hfinj, hfmem, hflt⟩
  obtain ⟨e, he⟩ := P.exists_linear_extension
  apply hF P hP
  exact ⟨f ∘ e, hfinj.comp e.injective, fun x => hfmem (e x), fun x y hxy => hflt _ _ (he x y hxy)⟩

/-- Normalized size is bounded above by Lubell mass. -/
lemma card_div_centralBinom_le_lubellMass {n : ℕ} (F : Finset (Finset (Fin n))) :
    (F.card : ℝ) / (centralBinom n : ℝ) ≤ lubellMass n F := by
  have hb_pos : (0 : ℝ) < centralBinom n :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  rw [div_eq_mul_inv, lubellMass]
  calc (F.card : ℝ) * (centralBinom n : ℝ)⁻¹
      = ∑ _X ∈ F, (centralBinom n : ℝ)⁻¹ := by simp
    _ ≤ ∑ X ∈ F, ((Nat.choose n X.card : ℝ))⁻¹ := by
        refine Finset.sum_le_sum (fun X _ => ?_)
        have hXle : X.card ≤ n := by simpa using Finset.card_le_univ X
        have hc_pos : (0 : ℝ) < Nat.choose n X.card := Nat.cast_pos.mpr (Nat.choose_pos hXle)
        exact inv_anti₀ hc_pos (by exact_mod_cast Nat.choose_le_middle X.card n)

/-! ## Elementary Binomial Tail Bound (Chernoff / Hoeffding) -/

lemma cosh_le_exp_sq_div_two (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hterm : ∀ k : ℕ, (x ^ 2 / 2) ^ k / (k.factorial : ℝ) ≥
      x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    intro k
    have hfac : 2 ^ k * k.factorial ≤ (2 * k).factorial := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : 2 * (k + 1) * (2 * k).factorial ≤ (2 * (k + 1)).factorial := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        calc 2 ^ (k + 1) * (k + 1).factorial
            = 2 * (k + 1) * (2 ^ k * k.factorial) := by
              rw [Nat.factorial_succ, pow_succ]; ring
          _ ≤ 2 * (k + 1) * (2 * k).factorial := Nat.mul_le_mul_left _ ih
          _ ≤ (2 * (k + 1)).factorial := hstep
    rw [div_pow, pow_mul, div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact_mod_cast hfac
  have hexp : HasSum (fun k : ℕ => (x ^ 2 / 2) ^ k / (k.factorial : ℝ)) (Real.exp (x ^ 2 / 2)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (x ^ 2 / 2)
    simpa [Real.exp_eq_exp_ℝ] using this
  have hcosh_eq : Real.cosh x = (Real.exp x + Real.exp (-x)) / 2 := Real.cosh_eq x
  rw [hcosh_eq]
  have h1 : HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have h2 : HasSum (fun k : ℕ => (-x) ^ k / (k.factorial : ℝ)) (Real.exp (-x)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (-x)
  -- Group even terms using the power series.
  have hsum_even : HasSum (fun k : ℕ => x ^ (2 * k) / ((2 * k).factorial : ℝ)) ((Real.exp x + Real.exp (-x)) / 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by rw [pow_mul]; positivity)]
    have hlim := ((h1.add h2).div_const 2).tendsto_sum_nat
    have heq_sub : ∀ N : ℕ,
        ∑ i ∈ Finset.range (2 * N), ((x ^ i / (i.factorial : ℝ) + (-x) ^ i / (i.factorial : ℝ)) / 2) =
        ∑ k ∈ Finset.range N, x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, Finset.sum_range_succ]
        have hodd : ((-x) ^ (2 * N + 1)) = -(x ^ (2 * N + 1)) := by
          rw [neg_pow, Odd.neg_one_pow ⟨N, rfl⟩]; ring
        have heven : ((-x) ^ (2 * N)) = x ^ (2 * N) := by
          rw [neg_pow, Even.neg_one_pow ⟨N, by omega⟩]; ring
        rw [heven, hodd]; ring
    have hmul_top : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
    have hsub := hlim.comp hmul_top
    convert hsub using 1
    funext N
    exact (heq_sub N).symm
  rw [← hsum_even.tsum_eq, ← hexp.tsum_eq]
  exact Summable.tsum_le_tsum hterm hsum_even.summable hexp.summable

/-- Chernoff/Hoeffding upper bound on the binomial tail `∑_{|j - n/2| ≥ s} C(n, j)`. -/
theorem binomial_tail_le (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ |(j : ℝ) - (n : ℝ) / 2|),
      (Nat.choose n j : ℝ) ≤
    2 * (2 : ℝ) ^ n * Real.exp (-(2 * s ^ 2 / (n : ℝ))) := by
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, div_zero, neg_zero, Real.exp_zero, mul_one, pow_zero]
    calc ∑ j ∈ (Finset.range (0 + 1)).filter (fun j : ℕ => s ≤ |(j : ℝ) - (0 : ℝ) / 2|), (Nat.choose 0 j : ℝ)
        ≤ ∑ j ∈ Finset.range (0 + 1), (Nat.choose 0 j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ ≤ 2 := by norm_num
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let t : ℝ := 4 * s / (n : ℝ)
    have ht_nonneg : 0 ≤ t := by positivity
    -- Upper mgf bound: ∑ C(n,j) exp(t(j - n/2)) ≤ 2^n exp(n t^2 / 8).
    have hmgf : ∀ u : ℝ,
        ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * Real.exp (u * ((j : ℝ) - (n : ℝ) / 2))
        ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) * u ^ 2 / 8) := by
      intro u
      have hsum_eq : (∑ j ∈ Finset.range (n + 1),
            (Nat.choose n j : ℝ) * Real.exp (u * ((j : ℝ) - (n : ℝ) / 2))) =
            (Real.exp (u / 2) + Real.exp (-(u / 2))) ^ n := by
        rw [add_pow]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : Real.exp (u / 2) ^ j = Real.exp ((j : ℝ) * (u / 2)) := (Real.exp_natCast_mul j (u / 2)).symm
        have h2 : Real.exp (-(u / 2)) ^ (n - j) = Real.exp (((n - j : ℕ) : ℝ) * (-(u / 2))) :=
          (Real.exp_natCast_mul (n - j) (-(u / 2))).symm
        rw [h1, h2]
        have he : Real.exp ((j : ℝ) * (u / 2)) * Real.exp (((n - j : ℕ) : ℝ) * (-(u / 2))) =
            Real.exp (u * ((j : ℝ) - (n : ℝ) / 2)) := by
          rw [← Real.exp_add, Nat.cast_sub hj_le]; congr 1; ring
        have hreord : Real.exp ((j : ℝ) * (u / 2)) * Real.exp (((n - j : ℕ) : ℝ) * (-(u / 2))) * (Nat.choose n j : ℝ) =
            (Nat.choose n j : ℝ) * (Real.exp ((j : ℝ) * (u / 2)) * Real.exp (((n - j : ℕ) : ℝ) * (-(u / 2)))) := mul_comm _ _
        rw [hreord, he]
      rw [hsum_eq]
      have hbase : Real.exp (u / 2) + Real.exp (-(u / 2)) ≤ 2 * Real.exp (u ^ 2 / 8) := by
        have := cosh_le_exp_sq_div_two (u / 2)
        rw [Real.cosh_eq] at this
        have heq : (u / 2) ^ 2 / 2 = u ^ 2 / 8 := by ring
        rw [heq] at this; linarith
      calc (Real.exp (u / 2) + Real.exp (-(u / 2))) ^ n
          ≤ (2 * Real.exp (u ^ 2 / 8)) ^ n :=
            pow_le_pow_left₀ (by positivity) hbase n
        _ = (2 : ℝ) ^ n * (Real.exp (u ^ 2 / 8)) ^ n := mul_pow _ _ _
        _ = (2 : ℝ) ^ n * Real.exp ((n : ℝ) * u ^ 2 / 8) := by
            rw [← Real.exp_nat_mul]; congr 2; ring
    have hupper :
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ (j : ℝ) - (n : ℝ) / 2),
          (Nat.choose n j : ℝ) ≤ (2 : ℝ) ^ n * Real.exp (-(2 * s ^ 2 / (n : ℝ))) := by
      have hexp_pos : 0 < Real.exp (t * s) := Real.exp_pos _
      have hmul : Real.exp (t * s) *
          ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ (j : ℝ) - (n : ℝ) / 2),
            (Nat.choose n j : ℝ) ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8) := by
        rw [Finset.mul_sum]
        calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ (j : ℝ) - (n : ℝ) / 2),
              Real.exp (t * s) * (Nat.choose n j : ℝ)
            ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ (j : ℝ) - (n : ℝ) / 2),
              (Nat.choose n j : ℝ) * Real.exp (t * ((j : ℝ) - (n : ℝ) / 2)) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hsj : s ≤ (j : ℝ) - (n : ℝ) / 2 := (Finset.mem_filter.mp hj).2
              rw [mul_comm (Real.exp _)]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsj ht_nonneg)) (by positivity)
          _ ≤ ∑ j ∈ Finset.range (n + 1),
              (Nat.choose n j : ℝ) * Real.exp (t * ((j : ℝ) - (n : ℝ) / 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8) := hmgf t
      calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ (j : ℝ) - (n : ℝ) / 2),
            (Nat.choose n j : ℝ)
          ≤ ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8)) / Real.exp (t * s) :=
            (le_div_iff₀' hexp_pos).mpr hmul
        _ = (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8 - t * s) := by
            rw [mul_div_assoc, ← Real.exp_sub]
        _ = (2 : ℝ) ^ n * Real.exp (-(2 * s ^ 2 / (n : ℝ))) := by
            congr 2; dsimp [t]; field_simp [hn_pos.ne']; ring
    have hlower :
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ (n : ℝ) / 2 - (j : ℝ)),
          (Nat.choose n j : ℝ) ≤ (2 : ℝ) ^ n * Real.exp (-(2 * s ^ 2 / (n : ℝ))) := by
      have hexp_pos : 0 < Real.exp (t * s) := Real.exp_pos _
      have hmul : Real.exp (t * s) *
          ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ (n : ℝ) / 2 - (j : ℝ)),
            (Nat.choose n j : ℝ) ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) * (-t) ^ 2 / 8) := by
        rw [Finset.mul_sum]
        calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ (n : ℝ) / 2 - (j : ℝ)),
              Real.exp (t * s) * (Nat.choose n j : ℝ)
            ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ (n : ℝ) / 2 - (j : ℝ)),
              (Nat.choose n j : ℝ) * Real.exp ((-t) * ((j : ℝ) - (n : ℝ) / 2)) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hsj : s ≤ (n : ℝ) / 2 - (j : ℝ) := (Finset.mem_filter.mp hj).2
              rw [mul_comm (Real.exp _)]
              have heq : (-t) * ((j : ℝ) - (n : ℝ) / 2) = t * ((n : ℝ) / 2 - (j : ℝ)) := by ring
              rw [heq]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsj ht_nonneg)) (by positivity)
          _ ≤ ∑ j ∈ Finset.range (n + 1),
              (Nat.choose n j : ℝ) * Real.exp ((-t) * ((j : ℝ) - (n : ℝ) / 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) * (-t) ^ 2 / 8) := hmgf (-t)
      calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ (n : ℝ) / 2 - (j : ℝ)),
            (Nat.choose n j : ℝ)
          ≤ ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * (-t) ^ 2 / 8)) / Real.exp (t * s) :=
            (le_div_iff₀' hexp_pos).mpr hmul
        _ = (2 : ℝ) ^ n * Real.exp ((n : ℝ) * (-t) ^ 2 / 8 - t * s) := by
            rw [mul_div_assoc, ← Real.exp_sub]
        _ = (2 : ℝ) ^ n * Real.exp (-(2 * s ^ 2 / (n : ℝ))) := by
            congr 2; dsimp [t]; field_simp [hn_pos.ne']; ring
    let A := (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ (j : ℝ) - (n : ℝ) / 2)
    let B := (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ (n : ℝ) / 2 - (j : ℝ))
    have hsub : (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ |(j : ℝ) - (n : ℝ) / 2|) ⊆ A ∪ B := by
      intro j hj
      simp only [Finset.mem_union, Finset.mem_filter, A, B] at hj ⊢
      rcases le_abs.mp hj.2 with h1 | h2
      · left; exact ⟨hj.1, h1⟩
      · right; exact ⟨hj.1, by linarith⟩
    have hunion : ∑ j ∈ A ∪ B, (Nat.choose n j : ℝ) ≤
        (∑ j ∈ A, (Nat.choose n j : ℝ)) + ∑ j ∈ B, (Nat.choose n j : ℝ) := by
      have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun j => (Nat.choose n j : ℝ))
      have hinter_nn : 0 ≤ ∑ j ∈ A ∩ B, (Nat.choose n j : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
    calc ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => s ≤ |(j : ℝ) - (n : ℝ) / 2|),
          (Nat.choose n j : ℝ)
        ≤ ∑ j ∈ A ∪ B, (Nat.choose n j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (∑ j ∈ A, (Nat.choose n j : ℝ)) + ∑ j ∈ B, (Nat.choose n j : ℝ) := hunion
      _ ≤ 2 * (2 : ℝ) ^ n * Real.exp (-(2 * s ^ 2 / (n : ℝ))) := by linarith

/-- Elementary lower bound `2^n ≤ (n + 1) * centralBinom n`. -/
lemma two_pow_le_succ_mul_centralBinom (n : ℕ) :
    2 ^ n ≤ (n + 1) * centralBinom n := by
  calc 2 ^ n
      = ∑ j ∈ Finset.range (n + 1), Nat.choose n j := (Nat.sum_range_choose n).symm
    _ ≤ ∑ _j ∈ Finset.range (n + 1), centralBinom n :=
        Finset.sum_le_sum (fun j _ => Nat.choose_le_middle j n)
    _ = (n + 1) * centralBinom n := by simp

/-! ## Elementary Central Window Lower Bound (no Stirling needed!) -/

/-- For `k ≤ m / 2`, `C(m, m/2 + k) ≥ C(m, m/2) * exp(-k² / (m - m/2 - k))`. -/
lemma choose_middle_add_ge (m k : ℕ) (hk : m / 2 + k < m) :
    (centralBinom m : ℝ) * Real.exp (-(k : ℝ) ^ 2 / ((m - m / 2 - k : ℕ) : ℝ)) ≤
    (Nat.choose m (m / 2 + k) : ℝ) := by
  let r := m / 2
  have hden_pos : (0 : ℝ) < ((m - r - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : ∀ t < k,
      (Nat.choose m (r + t) : ℝ) ≤
      (Nat.choose m (r + t + 1) : ℝ) * Real.exp ((2 * t + 1 : ℝ) / ((m - r - k : ℕ) : ℝ)) := by
    intro t ht
    have hstep : Nat.choose m (r + t + 1) * (r + t + 1) = Nat.choose m (r + t) * (m - (r + t)) :=
      Nat.choose_succ_right_eq m (r + t)
    have hmt_pos : (0 : ℝ) < ((m - (r + t) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfrac : ((r + t + 1 : ℕ) : ℝ) / ((m - (r + t) : ℕ) : ℝ) ≤
        1 + (2 * t + 1 : ℝ) / ((m - r - k : ℕ) : ℝ) := by
      have h1 : (r + t + 1 : ℝ) - (m - (r + t) : ℕ) ≤ 2 * t + 1 := by
        have hle : r + t ≤ m := by omega
        rw [Nat.cast_sub hle]
        push_cast
        have : 2 * r ≤ m := by omega
        have : (2 * (r : ℝ)) ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (m - r - k : ℕ) ≤ m - (r + t) := by omega
      have h2r : ((m - r - k : ℕ) : ℝ) ≤ ((m - (r + t) : ℕ) : ℝ) := by exact_mod_cast h2
      have hsub_eq : ((r + t + 1 : ℕ) : ℝ) / ((m - (r + t) : ℕ) : ℝ) =
          1 + ((r + t + 1 : ℝ) - ((m - (r + t) : ℕ) : ℝ)) / ((m - (r + t) : ℕ) : ℝ) := by
        field_simp [hmt_pos.ne']; push_cast; ring
      rw [hsub_eq]
      have hfrac_le : ((r + t + 1 : ℝ) - ((m - (r + t) : ℕ) : ℝ)) / ((m - (r + t) : ℕ) : ℝ) ≤
          (2 * t + 1 : ℝ) / ((m - r - k : ℕ) : ℝ) := by
        calc ((r + t + 1 : ℝ) - ((m - (r + t) : ℕ) : ℝ)) / ((m - (r + t) : ℕ) : ℝ)
            ≤ (2 * t + 1 : ℝ) / ((m - (r + t) : ℕ) : ℝ) := div_le_div_of_nonneg_right h1 hmt_pos.le
          _ ≤ (2 * t + 1 : ℝ) / ((m - r - k : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos h2r
      have hsub_eq' : ((r + t + 1 : ℕ) : ℝ) - ((m - (r + t) : ℕ) : ℝ) =
          (r + t + 1 : ℝ) - ((m - (r + t) : ℕ) : ℝ) := by push_cast; rfl
      linarith
    have hexp := hfrac.trans (by
      have := Real.add_one_le_exp ((2 * t + 1 : ℝ) / ((m - r - k : ℕ) : ℝ))
      linarith)
    have hstep_r : (Nat.choose m (r + t) : ℝ) =
        (Nat.choose m (r + t + 1) : ℝ) * (((r + t + 1 : ℕ) : ℝ) / ((m - (r + t) : ℕ) : ℝ)) := by
      field_simp [hmt_pos.ne']
      exact_mod_cast (by linarith [hstep] : Nat.choose m (r + t) * (m - (r + t)) = Nat.choose m (r + t + 1) * (r + t + 1))
    rw [hstep_r]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hprod : (Nat.choose m r : ℝ) ≤
      (Nat.choose m (r + k) : ℝ) * Real.exp ((k : ℝ) ^ 2 / ((m - r - k : ℕ) : ℝ)) := by
    have hind : ∀ j ≤ k,
        (Nat.choose m r : ℝ) ≤
        (Nat.choose m (r + j) : ℝ) * Real.exp ((j : ℝ) ^ 2 / ((m - r - k : ℕ) : ℝ)) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        calc (Nat.choose m r : ℝ)
            ≤ (Nat.choose m (r + j) : ℝ) * Real.exp ((j : ℝ) ^ 2 / ((m - r - k : ℕ) : ℝ)) :=
              ih (by omega)
          _ ≤ ((Nat.choose m (r + j + 1) : ℝ) *
                Real.exp ((2 * j + 1 : ℝ) / ((m - r - k : ℕ) : ℝ))) *
                Real.exp ((j : ℝ) ^ 2 / ((m - r - k : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (hratio j (by omega)) (by positivity)
          _ = (Nat.choose m (r + (j + 1)) : ℝ) *
                Real.exp (((j + 1 : ℕ) : ℝ) ^ 2 / ((m - r - k : ℕ) : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add, show r + j + 1 = r + (j + 1) by omega]
              congr 2; push_cast; ring
    exact hind k le_rfl
  calc (centralBinom m : ℝ) * Real.exp (-(k : ℝ) ^ 2 / ((m - r - k : ℕ) : ℝ))
      = (Nat.choose m r : ℝ) * (Real.exp ((k : ℝ) ^ 2 / ((m - r - k : ℕ) : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]; congr 2; ring
    _ ≤ ((Nat.choose m (r + k) : ℝ) * Real.exp ((k : ℝ) ^ 2 / ((m - r - k : ℕ) : ℝ))) *
        (Real.exp ((k : ℝ) ^ 2 / ((m - r - k : ℕ) : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = (Nat.choose m (r + k) : ℝ) := by field_simp [(Real.exp_pos _).ne']

/-- Symmetric central window lower bound: for `c > 0` and `δ > 0`, eventually in `m`,
every rank `j` with `|j - m/2| ≤ c √m` satisfies `C(m, j) / b_m ≥ exp(-2c²) - δ`. -/
theorem central_window_lower_bound (c : ℝ) (hc : 0 < c) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ j ≤ m, |(j : ℝ) - (m : ℝ) / 2| ≤ c * Real.sqrt m →
        Real.exp (-2 * c ^ 2) - δ ≤ (Nat.choose m j : ℝ) / (centralBinom m : ℝ) := by
  -- Find ε > 0 such that exp(-2 c^2 - ε) ≥ exp(-2 c^2) - δ.
  have hcont : Filter.Tendsto (fun x : ℝ => Real.exp x) (nhds (-2 * c ^ 2)) (nhds (Real.exp (-2 * c ^ 2))) :=
    Real.continuous_exp.continuousAt
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp hcont δ hδ
  have heps_exp : ∀ x : ℝ, -2 * c ^ 2 - η < x → Real.exp (-2 * c ^ 2) - δ ≤ Real.exp x := by
    intro x hx
    by_cases hle : x ≤ -2 * c ^ 2
    · have := hη (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at this
      linarith
    · have := Real.exp_le_exp.mpr (le_of_not_ge hle)
      linarith
  -- Choose M large enough so that `(c√m + 1)² / (m/2 - c√m - 2) < 2c² + η` and `m/2 > c√m + 2`.
  have hsqrt_div : Filter.Tendsto (fun m : ℕ => (c * Real.sqrt m + 2) / (m : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => c / Real.sqrt m) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Filter.Tendsto (fun m : ℕ => 2 / (m : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum := h1.add h2
    simp only [add_zero] at hsum
    refine hsum.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hs_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    field_simp [hm_pos.ne', hs_pos.ne']
    nlinarith [hsq]
  have hratio_lim : Filter.Tendsto
      (fun m : ℕ => ((c + 1 / Real.sqrt m) ^ 2) / (1 / 2 - (c * Real.sqrt m + 2) / (m : ℝ)))
      Filter.atTop (nhds (2 * c ^ 2)) := by
    have hnum : Filter.Tendsto (fun m : ℕ => (c + 1 / Real.sqrt m) ^ 2) Filter.atTop (nhds (c ^ 2)) := by
      have := (tendsto_const_nhds (x := c)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      simpa using this.pow 2
    have hden : Filter.Tendsto (fun m : ℕ => 1 / 2 - (c * Real.sqrt m + 2) / (m : ℝ))
        Filter.atTop (nhds (1 / 2)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hsqrt_div
    have h := hnum.div hden (by norm_num)
    exact by
      convert h using 1
      ring
  have hev1 := hratio_lim.eventually (Iio_mem_nhds (show 2 * c ^ 2 < 2 * c ^ 2 + η by linarith))
  have hev2 := hsqrt_div.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [Filter.eventually_ge_atTop 4, hev1, hev2] with m hm hrat hsd
  intro j hj hdist
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  -- Use symmetry to replace j by j' = max j (m - j) ≥ m / 2.
  let j' := if m / 2 ≤ j then j else m - j
  have hch_eq : Nat.choose m j = Nat.choose m j' := by
    dsimp [j']; split_ifs with h
    · rfl
    · exact (Nat.choose_symm hj).symm
  have hj'_ge : m / 2 ≤ j' := by dsimp [j']; split_ifs <;> omega
  let k := j' - m / 2
  have hj'_eq : j' = m / 2 + k := by omega
  have hk_real : (k : ℝ) ≤ c * Real.sqrt m + 1 := by
    rw [abs_le] at hdist
    have hr : (m : ℝ) / 2 - 1 ≤ (m / 2 : ℕ) := by
      have : m ≤ 2 * (m / 2) + 1 := by omega
      have : (m : ℝ) ≤ 2 * (m / 2 : ℕ) + 1 := by exact_mod_cast this
      linarith
    have hr2 : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      have : 2 * (m / 2) ≤ m := by omega
      have : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    dsimp [k, j']
    split_ifs with h
    · rw [Nat.cast_sub h]; linarith
    · rw [Nat.cast_sub (by omega), Nat.cast_sub hj]; linarith
  have hden_ge : (m : ℝ) * (1 / 2 - (c * Real.sqrt m + 2) / (m : ℝ)) ≤ ((m - m / 2 - k : ℕ) : ℝ) := by
    have hr2 : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      have : 2 * (m / 2) ≤ m := by omega
      have : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have hlt_real : (m / 2 : ℕ) + k < m := by
      have : (m : ℝ) * (1 / 4) < (m : ℝ) * (1 / 2 - (c * Real.sqrt m + 2) / (m : ℝ)) :=
        mul_lt_mul_of_pos_left (by linarith) hm_pos
      have : ((m / 2 : ℕ) : ℝ) + (k : ℝ) < (m : ℝ) := by
        have hsd' : c * Real.sqrt m + 2 < (m : ℝ) / 4 := by
          have := (div_lt_iff₀ hm_pos).mp hsd; linarith
        linarith
      exact_mod_cast this
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hmul : (m : ℝ) * (1 / 2 - (c * Real.sqrt m + 2) / (m : ℝ)) =
        (m : ℝ) / 2 - c * Real.sqrt m - 2 := by field_simp [hm_pos.ne']; ring
    rw [hmul]
    linarith
  have hk_lt : m / 2 + k < m := by
    have hsd' : c * Real.sqrt m + 2 < (m : ℝ) / 4 := by
      have := (div_lt_iff₀ hm_pos).mp hsd; linarith
    have hr2 : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
      have : 2 * (m / 2) ≤ m := by omega
      have : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    have : ((m / 2 + k : ℕ) : ℝ) < (m : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hge := choose_middle_add_ge m k hk_lt
  rw [← hj'_eq, ← hch_eq] at hge
  have hb_pos : (0 : ℝ) < centralBinom m :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self m 2))
  have hdiv : Real.exp (-(k : ℝ) ^ 2 / ((m - m / 2 - k : ℕ) : ℝ)) ≤
      (Nat.choose m j : ℝ) / (centralBinom m : ℝ) :=
    (le_div_iff₀' hb_pos).mpr hge
  have hexp_arg : -2 * c ^ 2 - η < -(k : ℝ) ^ 2 / ((m - m / 2 - k : ℕ) : ℝ) := by
    have hpos_den : (0 : ℝ) < (m : ℝ) * (1 / 2 - (c * Real.sqrt m + 2) / (m : ℝ)) :=
      mul_pos hm_pos (by linarith)
    have hle1 : (k : ℝ) ^ 2 / ((m - m / 2 - k : ℕ) : ℝ) ≤
        ((c * Real.sqrt m + 1) ^ 2) / ((m : ℝ) * (1 / 2 - (c * Real.sqrt m + 2) / (m : ℝ))) := by
      have hden_nn : 0 ≤ (m : ℝ) * (1 / 2 - (c * Real.sqrt m + 2) / (m : ℝ)) := hpos_den.le
      calc (k : ℝ) ^ 2 / ((m - m / 2 - k : ℕ) : ℝ)
          ≤ (c * Real.sqrt m + 1) ^ 2 / ((m - m / 2 - k : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (by positivity) hk_real 2
        _ ≤ (c * Real.sqrt m + 1) ^ 2 / ((m : ℝ) * (1 / 2 - (c * Real.sqrt m + 2) / (m : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) hpos_den hden_ge
    have heq : (c * Real.sqrt m + 1) ^ 2 / ((m : ℝ) * (1 / 2 - (c * Real.sqrt m + 2) / (m : ℝ))) =
        (c + 1 / Real.sqrt m) ^ 2 / (1 / 2 - (c * Real.sqrt m + 2) / (m : ℝ)) := by
      have : (c * Real.sqrt m + 1) ^ 2 = (m : ℝ) * (c + 1 / Real.sqrt m) ^ 2 := by
        field_simp [hs_pos.ne']
        nlinarith [hsq]
      rw [this, mul_div_mul_left _ _ hm_pos.ne']
    rw [heq] at hle1
    have hlt_exp : (k : ℝ) ^ 2 / ((m - m / 2 - k : ℕ) : ℝ) < 2 * c ^ 2 + η := lt_of_le_of_lt hle1 hrat
    rw [neg_div]; linarith [hlt_exp]
  exact (heps_exp _ hexp_arg).trans hdiv

/-! ## Reduction: Transfer Statement (1) ⇒ Weak Poset Convergence -/

/-- Main asymptotic reduction: `TransferStatement Ps` implies convergence of
`LaList n Ps / centralBinom n`. -/
theorem convergence_of_transfer (Ps : List FinPoset) (hne : Ps ≠ [])
    (hpos : ∀ P ∈ Ps, 0 < P.n) (htrans : TransferStatement Ps) :
    ∃ π : ℝ, Filter.Tendsto (fun n => (LaList n Ps : ℝ) / (centralBinom n : ℝ))
      Filter.atTop (nhds π) := by
  classical
  -- Handle singleton case directly.
  by_cases hsing : ∃ P ∈ Ps, P.n = 1
  · obtain ⟨P, hP, h1⟩ := hsing
    refine ⟨0, ?_⟩
    have hzero : ∀ n, LaList n Ps = 0 := by
      intro n
      have hcard0 : ∀ F : Finset (Finset (Fin n)), AvoidsList Ps F → F.card = 0 := by
        intro F hF
        by_contra hnc
        obtain ⟨X, hX⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hnc)
        apply hF P hP
        refine ⟨fun _ => X, fun x y _ => Fin.ext (by have := x.isLt; have := y.isLt; omega),
          fun _ => hX, fun x y hxy => by
            have : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
            subst this; exact (P.irrefl x hxy).elim⟩
      exact le_antisymm
        (csSup_le ⟨0, ∅, avoidsList_empty hpos, rfl⟩ (by rintro k ⟨F, hF, rfl⟩; simp [hcard0 F hF]))
        (Nat.zero_le _)
    simp [hzero]
  · -- Non-singleton case: every `P ∈ Ps` has `P.n ≥ 2`.
    push_neg at hsing
    obtain ⟨P0, hP0⟩ := List.exists_mem_of_ne_nil Ps hne
    let L : ℕ := P0.n - 1
    let ratio (n : ℕ) : ℝ := (LaList n Ps : ℝ) / (centralBinom n : ℝ)
    have hratio_mem : ∀ n, ratio n ∈ Set.Icc (0 : ℝ) (L : ℝ) := by
      intro n
      refine ⟨by positivity, ?_⟩
      obtain ⟨F, hF, hFcard⟩ := exists_LaList_maximizer n Ps hpos
      have hch : Avoids (FinPoset.chain (L + 1)) F := by
        have hlen : L + 1 = P0.n := by have := hpos P0 hP0; omega
        rw [hlen]
        exact avoids_chain_of_avoidsList hP0 hF
      calc ratio n = (F.card : ℝ) / (centralBinom n : ℝ) := by simp [ratio, hFcard]
        _ ≤ lubellMass n F := card_div_centralBinom_le_lubellMass F
        _ ≤ (L : ℝ) := lubellMass_le_of_avoids_chain F hch
    have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop ratio :=
      ⟨L, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n => (hratio_mem n).2)⟩
    have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop ratio :=
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n => (hratio_mem n).1)⟩
    have hcobdd_above : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop ratio :=
      Filter.isCoboundedUnder_le_of_le Filter.atTop (fun n => (hratio_mem n).1)
    have hcobdd_below : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop ratio :=
      Filter.isCoboundedUnder_ge_of_le Filter.atTop (fun n => (hratio_mem n).2)
    let α : ℝ := Filter.limsup ratio Filter.atTop
    let β : ℝ := Filter.liminf ratio Filter.atTop
    suffices hle : α ≤ β by
      have hbl : β ≤ α := Filter.liminf_le_limsup hbdd_above hbdd_below
      have heq : β = α := le_antisymm hbl hle
      exact ⟨α, tendsto_of_liminf_eq_limsup (by rwa [← heq]) rfl hbdd_above hbdd_below⟩
    -- Step 1: Extract a subsequence `seq` with `ratio (seq k) → α` and `seq k → ∞`.
    have hα_exists : ∃ seq : ℕ → ℕ, StrictMono seq ∧
        Filter.Tendsto (fun k => ratio (seq k)) Filter.atTop (nhds α) := by
      -- MapVals along a subsequence converging to limsup.
      have hfreq : ∀ ε > 0, ∃ᶠ n in Filter.atTop, α - ε < ratio n := by
        intro ε hε
        exact Filter.frequently_lt_of_lt_limsup hcobdd_above (by linarith)
      have hle_ev : ∀ ε > 0, ∀ᶠ n in Filter.atTop, ratio n < α + ε := by
        intro ε hε
        exact Filter.eventually_lt_of_limsup_lt (by linarith) hbdd_above
      have hpick : ∀ k : ℕ, ∀ prev : ℕ,
          ∃ n > prev, α - 1 / ((k : ℝ) + 1) < ratio n ∧ ratio n < α + 1 / ((k : ℝ) + 1) := by
        intro k prev
        have hposk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have h1 := hfreq _ hposk
        have h2 := hle_ev _ hposk
        have h3 : ∀ᶠ n in Filter.atTop, prev < n := Filter.eventually_gt_atTop prev
        have hcomb := h1.and_eventually (h2.and h3)
        obtain ⟨n, hn1, hn2, hn3⟩ := hcomb.exists
        exact ⟨n, hn3, hn1, hn2⟩
      let build : ℕ → ℕ :=
        Nat.rec (Classical.choose (hpick 0 0)) (fun k prev => Classical.choose (hpick (k + 1) prev))
      have hbuild_mono : StrictMono build :=
        strictMono_nat_of_lt_succ (fun k => (Classical.choose_spec (hpick (k + 1) (build k))).1)
      have hbuild_lim : Filter.Tendsto (fun k => ratio (build k)) Filter.atTop (nhds α) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
        refine ⟨K, fun k hk => ?_⟩
        have hspec : α - 1 / ((k : ℝ) + 1) < ratio (build k) ∧ ratio (build k) < α + 1 / ((k : ℝ) + 1) := by
          cases k with
          | zero => exact (Classical.choose_spec (hpick 0 0)).2
          | succ k => exact (Classical.choose_spec (hpick (k + 1) (build k))).2
        have hsmall : 1 / ((k : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have : 1 < ε * (K : ℝ) := (div_lt_iff₀' hε).mp hK
          nlinarith
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      exact ⟨build, hbuild_mono, hbuild_lim⟩
    obtain ⟨seq, hseq_mono, hseq_lim⟩ := hα_exists
    -- Step 2: Truncate maximizers to `[n/2 - n^{2/3}, n/2 + n^{2/3}]`.
    let rad (n : ℕ) : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3)
    let low (n : ℕ) : ℕ := Nat.ceil ((n : ℝ) / 2 - rad n)
    let high (n : ℕ) : ℕ := Nat.floor ((n : ℝ) / 2 + rad n)
    have hlow_top : Filter.Tendsto (fun k => low (seq k)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      have hhalf : Filter.Tendsto (fun n : ℕ => (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3))
          Filter.atTop Filter.atTop := by
        have hfact : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 - (n : ℝ) ^ (-(1 : ℝ) / 3)))
            Filter.atTop Filter.atTop := by
          refine Filter.Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
            tendsto_natCast_atTop_atTop ?_
          have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) Filter.atTop (nhds 0) :=
            (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
              |>.congr (fun n => by dsimp; congr 1; ring)
          simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
        refine hfact.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h1 : (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]
          congr 1; norm_num
        rw [mul_sub, h1]
        ring
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp (hhalf.comp hseq_mono.tendsto_atTop) (M : ℝ)
      refine ⟨N, fun k hk => ?_⟩
      exact_mod_cast (hN k hk).trans (Nat.le_ceil _)
    have hhigh_top : Filter.Tendsto (fun k => seq k - high (seq k)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      have hhalf : Filter.Tendsto (fun n : ℕ => (n : ℝ) / 2 - (n : ℝ) ^ ((2 : ℝ) / 3))
          Filter.atTop Filter.atTop := by
        have hfact : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2 - (n : ℝ) ^ (-(1 : ℝ) / 3)))
            Filter.atTop Filter.atTop := by
          refine Filter.Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
            tendsto_natCast_atTop_atTop ?_
          have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 3)) Filter.atTop (nhds 0) :=
            (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
              |>.congr (fun n => by dsimp; congr 1; ring)
          simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
        refine hfact.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h1 : (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]
          congr 1; norm_num
        rw [mul_sub, h1]
        ring
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp (hhalf.comp hseq_mono.tendsto_atTop) ((M : ℝ) + 1)
      refine ⟨N, fun k hk => ?_⟩
      have h1 : (M : ℝ) + 1 ≤ (seq k : ℝ) / 2 - rad (seq k) := hN k hk
      have h2 : (high (seq k) : ℝ) ≤ (seq k : ℝ) / 2 + rad (seq k) :=
        Nat.floor_le (by dsimp [rad]; positivity)
      have hle_n : high (seq k) ≤ seq k := by
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have : (high (seq k) : ℝ) ≤ (seq k : ℝ) := by linarith [h1, h2]
        exact_mod_cast this
      have hdiff : (M : ℝ) ≤ ((seq k - high (seq k) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle_n]; linarith [h1, h2]
      exact_mod_cast hdiff
    -- Truncated maximizers.
    choose Fmax hFmax_av hFmax_card using fun k => exists_LaList_maximizer (seq k) Ps hpos
    let Ftrunc (k : ℕ) : Finset (Finset (Fin (seq k))) :=
      (Fmax k).filter (fun X => low (seq k) ≤ X.card ∧ X.card ≤ high (seq k))
    have hFtrunc_av : ∀ k, AvoidsList Ps (Ftrunc k) :=
      fun k => AvoidsList.mono (fun _ h => h) (Finset.filter_subset _ _) (hFmax_av k)
    have hFtrunc_rk : ∀ k, ∀ X ∈ Ftrunc k, low (seq k) ≤ X.card ∧ X.card ≤ high (seq k) :=
      fun k X hX => (Finset.mem_filter.mp hX).2
    -- Tail fraction vanishes: `((Fmax k).card - (Ftrunc k).card) / centralBinom (seq k) → 0`.
    have htail_zero : Filter.Tendsto
        (fun n : ℕ => (2 * ((n : ℝ) + 1) * Real.exp (-(2 * (n : ℝ) ^ ((1 : ℝ) / 3)))))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun x : ℝ => (x ^ 3 + 1) * Real.exp (-2 * x))
          Filter.atTop (nhds 0) := by
        have hp3 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
        have hp0 := Real.tendsto_exp_neg_atTop_nhds_zero
        have hmul2 : Filter.Tendsto (fun x : ℝ => 2 * x) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id
        have hsum := ((hp3.comp hmul2).const_mul (1 / 8)).add (hp0.comp hmul2)
        simp only [mul_zero, add_zero] at hsum
        refine hsum.congr (fun x => ?_)
        dsimp
        ring
      have h3 := (h2.comp h1).const_mul 2
      simp only [mul_zero] at h3
      refine h3.congr' (Filter.eventually_atTop.mpr ⟨1, fun n _ => ?_⟩)
      dsimp
      have : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [this]; ring_nf
    have htrunc_liminf : ∀ ε > 0, ∀ᶠ k in Filter.atTop, α - ε ≤ lubellMass (seq k) (Ftrunc k) := by
      intro ε hε
      have h1 := hseq_lim.eventually (Ioi_mem_nhds (show α - ε / 2 < α by linarith))
      have h2 := (htail_zero.comp hseq_mono.tendsto_atTop).eventually
        (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))
      filter_upwards [h1, h2] with k hk1 hk2
      let n := seq k
      have hdel : ((Fmax k \ Ftrunc k).card : ℝ) / (centralBinom n : ℝ) ≤
          2 * ((n : ℝ) + 1) * Real.exp (-(2 * (n : ℝ) ^ ((1 : ℝ) / 3))) := by
        have hbad_card : ((Fmax k \ Ftrunc k).card : ℝ) ≤
            ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => rad n ≤ |(j : ℝ) - (n : ℝ) / 2|),
              (Nat.choose n j : ℝ) := by
          have hsub : Fmax k \ Ftrunc k ⊆
              ((Finset.range (n + 1)).filter (fun j : ℕ => rad n ≤ |(j : ℝ) - (n : ℝ) / 2|)).biUnion
                (fun j => Finset.powersetCard j Finset.univ) := by
            intro X hX
            obtain ⟨hXm, hXnt⟩ := Finset.mem_sdiff.mp hX
            have hnot : ¬ (low n ≤ X.card ∧ X.card ≤ high n) := fun h =>
              hXnt (Finset.mem_filter.mpr ⟨hXm, h⟩)
            refine Finset.mem_biUnion.mpr ⟨X.card, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_range]
              refine ⟨Nat.lt_succ_of_le (by have := Finset.card_le_univ X; simpa [n] using this), ?_⟩
              rw [le_abs]
              by_cases hl : X.card < low n
              · right
                have : (X.card : ℝ) < (n : ℝ) / 2 - rad n := by
                  have hlt : X.card < Nat.ceil ((n : ℝ) / 2 - rad n) := hl
                  exact Nat.lt_ceil.mp hlt
                linarith
              · left
                have hh : high n < X.card := by omega
                have hge : (n : ℝ) / 2 + rad n < (X.card : ℝ) := by
                  have hle : (high n : ℝ) + 1 ≤ (X.card : ℝ) := by exact_mod_cast hh
                  have := Nat.lt_floor_add_one ((n : ℝ) / 2 + rad n)
                  linarith
                linarith
            · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, rfl⟩
          calc ((Fmax k \ Ftrunc k).card : ℝ)
              ≤ ((((Finset.range (n + 1)).filter (fun j : ℕ => rad n ≤ |(j : ℝ) - (n : ℝ) / 2|)).biUnion
                  (fun j => Finset.powersetCard j Finset.univ)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
            _ ≤ ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => rad n ≤ |(j : ℝ) - (n : ℝ) / 2|),
                  ((Finset.powersetCard j (Finset.univ : Finset (Fin n))).card : ℝ) := by
                exact_mod_cast Finset.card_biUnion_le
            _ = ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => rad n ≤ |(j : ℝ) - (n : ℝ) / 2|),
                  (Nat.choose n j : ℝ) := by
                congr 1; funext j; simp [Finset.card_powersetCard]
        have hbt := binomial_tail_le n (rad n) (by dsimp [rad]; positivity)
        have hpow_eq : 2 * (rad n) ^ 2 / (n : ℝ) = 2 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
          by_cases hn0 : n = 0
          · simp [hn0, rad]
          · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
            dsimp [rad]
            rw [mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
              show (2 : ℝ) / 3 * (2 : ℕ) = 4 / 3 by norm_num,
              ← Real.rpow_sub_one hn_pos.ne']
            norm_num
        rw [hpow_eq] at hbt
        have hcb := two_pow_le_succ_mul_centralBinom n
        have hcb_r : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (centralBinom n : ℝ) := by exact_mod_cast hcb
        have hb_pos : (0 : ℝ) < centralBinom n :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
        rw [div_le_iff₀ hb_pos]
        calc ((Fmax k \ Ftrunc k).card : ℝ)
            ≤ 2 * (2 : ℝ) ^ n * Real.exp (-(2 * (n : ℝ) ^ ((1 : ℝ) / 3))) := hbad_card.trans hbt
          _ ≤ 2 * (((n : ℝ) + 1) * (centralBinom n : ℝ)) * Real.exp (-(2 * (n : ℝ) ^ ((1 : ℝ) / 3))) := by
              gcongr
          _ = 2 * ((n : ℝ) + 1) * Real.exp (-(2 * (n : ℝ) ^ ((1 : ℝ) / 3))) * (centralBinom n : ℝ) := by ring
      have hcard_eq : (Fmax k).card = (Ftrunc k).card + (Fmax k \ Ftrunc k).card := by
        have hsub : Ftrunc k ⊆ Fmax k := Finset.filter_subset _ _
        have := Finset.card_sdiff_add_card_eq_card hsub
        omega
      have hfrac : ratio n - ((Fmax k \ Ftrunc k).card : ℝ) / (centralBinom n : ℝ) =
          ((Ftrunc k).card : ℝ) / (centralBinom n : ℝ) := by
        dsimp [ratio]; rw [← hFmax_card k, hcard_eq]; push_cast; ring
      have h1' : α - ε / 2 < ratio n := hk1
      have h2' : 2 * ((n : ℝ) + 1) * Real.exp (-(2 * (n : ℝ) ^ ((1 : ℝ) / 3))) < ε / 2 := hk2
      calc α - ε ≤ ratio n - ((Fmax k \ Ftrunc k).card : ℝ) / (centralBinom n : ℝ) := by linarith
        _ = ((Ftrunc k).card : ℝ) / (centralBinom n : ℝ) := hfrac
        _ ≤ lubellMass n (Ftrunc k) := card_div_centralBinom_le_lubellMass (Ftrunc k)
    -- Step 3: Extract a further subsequence `ψ` along which `lubellMass (seq (ψ k)) (Ftrunc (ψ k)) → lam ≥ α`.
    have hlub_mem : ∀ k, lubellMass (seq k) (Ftrunc k) ∈ Set.Icc (0 : ℝ) (L : ℝ) := by
      intro k
      refine ⟨lubellMass_nonneg _ _, ?_⟩
      have hlen : L + 1 = P0.n := by have := hpos P0 hP0; omega
      exact lubellMass_le_of_avoids_chain (Ftrunc k) (hlen.symm ▸ avoids_chain_of_avoidsList hP0 (hFtrunc_av k))
    obtain ⟨lam, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hlub_mem
    have hlam_ge : α ≤ lam := by
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have h1 : ∀ᶠ k in Filter.atTop, α - ε ≤ lubellMass (seq (ψ k)) (Ftrunc (ψ k)) :=
        hψ_mono.tendsto_atTop.eventually (htrunc_liminf ε hε)
      have := ge_of_tendsto hψ_lim h1
      linarith
    -- Step 4: Apply `htrans` on `[m/2 - c√m, m/2 + c√m]` for any fixed `c > 0`.
    have hbeta_ge : ∀ c : ℝ, 0 < c → Real.exp (-2 * c ^ 2) * α ≤ β := by
      intro c hc
      let a (m : ℕ) : ℕ := Nat.ceil ((m : ℝ) / 2 - c * Real.sqrt m)
      let b (m : ℕ) : ℕ := Nat.floor ((m : ℝ) / 2 + c * Real.sqrt m)
      have hwin_ok : ∀ᶠ m : ℕ in Filter.atTop,
          a m ≤ b m ∧ b m ≤ m ∧
          c * Real.sqrt m ≤ ((b m - a m + 1 : ℕ) : ℝ) ∧
          ((b m - a m + 1 : ℕ) : ℝ) ≤ (3 * c) * Real.sqrt m := by
        have hsd : Filter.Tendsto (fun m : ℕ => c * Real.sqrt m / (m : ℝ)) Filter.atTop (nhds 0) := by
          have := tendsto_const_nhds (x := c) |>.div_atTop
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
          refine this.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
          have hs_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
          field_simp [hm_pos.ne', hs_pos.ne']
          dsimp only [Function.comp_apply]
          nlinarith [Real.mul_self_sqrt hm_pos.le]
        have hev1 := hsd.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
        have hev2 := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 / c)
        filter_upwards [Filter.eventually_ge_atTop 4, hev1, hev2] with m hm h1 h2
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hcs_ge : 4 ≤ c * Real.sqrt m := by
          have h2' : 4 / c ≤ Real.sqrt m := h2
          exact (div_le_iff₀' hc).mp h2'
        have hcs_lt : c * Real.sqrt m < (m : ℝ) / 4 := by
          have h1' : c * Real.sqrt m / (m : ℝ) < 1 / 4 := h1
          have hmul := (div_lt_iff₀ hm_pos).mp h1'
          linarith [hmul]
        have ha_le : (a m : ℝ) < (m : ℝ) / 2 - c * Real.sqrt m + 1 :=
          Nat.ceil_lt_add_one (by linarith [hcs_lt])
        have hb_ge : (m : ℝ) / 2 + c * Real.sqrt m - 1 < (b m : ℝ) :=
          Nat.sub_one_lt_floor _
        have ha_ge : (m : ℝ) / 2 - c * Real.sqrt m ≤ (a m : ℝ) := Nat.le_ceil _
        have hb_le : (b m : ℝ) ≤ (m : ℝ) / 2 + c * Real.sqrt m := Nat.floor_le (by positivity)
        have hab : a m ≤ b m := by
          have : (a m : ℝ) ≤ (b m : ℝ) := by linarith
          exact_mod_cast this
        have hbm : b m ≤ m := by
          have : (b m : ℝ) ≤ (m : ℝ) := by linarith
          exact_mod_cast this
        refine ⟨hab, hbm, ?_, ?_⟩
        · rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]; linarith
        · rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]; linarith
      have hwin_ok' : ∀ᶠ m : ℕ in Filter.atTop,
          a m ≤ b m ∧ b m ≤ m ∧
          c * Real.sqrt m ≤ (b m - a m + 1 : ℝ) ∧
          (b m - a m + 1 : ℝ) ≤ (3 * c) * Real.sqrt m := by
        filter_upwards [hwin_ok] with m ⟨hab, hbm, h1, h2⟩
        have hcast : ((b m - a m + 1 : ℕ) : ℝ) = (b m : ℝ) - (a m : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]
        rw [hcast] at h1 h2
        exact ⟨hab, hbm, h1, h2⟩
      have htrans_c := htrans (fun k => seq (ψ k)) (fun k => low (seq (ψ k)))
        (fun k => high (seq (ψ k))) (fun k => Ftrunc (ψ k)) lam
        (hseq_mono.comp hψ_mono).tendsto_atTop
        (hlow_top.comp hψ_mono.tendsto_atTop)
        (hhigh_top.comp hψ_mono.tendsto_atTop)
        (fun k => hFtrunc_av (ψ k))
        (fun k => hFtrunc_rk (ψ k))
        hψ_lim
        a b c (3 * c) hc (by linarith) hwin_ok'
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have hδ1 : 0 < ε / (2 * (L + 1 : ℝ)) := by positivity
      have hδ2 : 0 < ε / 2 := by linarith
      have hev_t := htrans_c (ε / 2) hδ2
      have hev_w := central_window_lower_bound c hc (ε / (2 * (L + 1 : ℝ))) hδ1
      have hev_r : ∀ᶠ m in Filter.atTop,
          Real.exp (-2 * c ^ 2) * α - ε ≤ ratio m := by
        filter_upwards [hev_t, hev_w, hwin_ok] with m ht hw hok
        obtain ⟨G, hGav, hGrk, hGlub⟩ := exists_maxLubellInInterval m Ps hpos (a m) (b m)
        have hG_le : G.card ≤ LaList m Ps := card_le_LaList hGav
        have hsum_ge : (Real.exp (-2 * c ^ 2) - ε / (2 * (L + 1 : ℝ))) * lubellMass m G ≤
            (G.card : ℝ) / (centralBinom m : ℝ) := by
          rw [lubellMass, Finset.mul_sum]
          have : (G.card : ℝ) / (centralBinom m : ℝ) = ∑ _X ∈ G, (centralBinom m : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]; simp
          rw [this]
          refine Finset.sum_le_sum (fun X hX => ?_)
          have hrk := hGrk X hX
          have hdist : |(X.card : ℝ) - (m : ℝ) / 2| ≤ c * Real.sqrt m := by
            rw [abs_le]
            have h1 : (m : ℝ) / 2 - c * Real.sqrt m ≤ (a m : ℝ) := Nat.le_ceil _
            have h2 : (b m : ℝ) ≤ (m : ℝ) / 2 + c * Real.sqrt m := Nat.floor_le (by positivity)
            have h3 : (a m : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hrk.1
            have h4 : (X.card : ℝ) ≤ (b m : ℝ) := by exact_mod_cast hrk.2
            constructor <;> linarith
          have hXle : X.card ≤ m := hrk.2.trans hok.2.1
          have hcw := hw X.card hXle hdist
          have hb_pos : (0 : ℝ) < centralBinom m :=
            Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self m 2))
          have hch_pos : (0 : ℝ) < Nat.choose m X.card := Nat.cast_pos.mpr (Nat.choose_pos hXle)
          have := mul_le_mul_of_nonneg_right hcw (inv_nonneg.mpr hch_pos.le)
          have hcancel : (Nat.choose m X.card : ℝ) / (centralBinom m : ℝ) *
              (Nat.choose m X.card : ℝ)⁻¹ = (centralBinom m : ℝ)⁻¹ := by
            field_simp [hch_pos.ne', hb_pos.ne']
          rwa [hcancel] at this
        have hG_lub_le : lubellMass m G ≤ (L : ℝ) :=
          lubellMass_le_of_avoids_chain G
            ((by have := hpos P0 hP0; omega : L + 1 = P0.n).symm ▸ avoids_chain_of_avoidsList hP0 hGav)
        have hG_lub_ge : lam - ε / 2 ≤ lubellMass m G := by rw [hGlub]; exact ht
        have hexp_le1 : Real.exp (-2 * c ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hratio_ge : (G.card : ℝ) / (centralBinom m : ℝ) ≤ ratio m :=
          div_le_div_of_nonneg_right (by exact_mod_cast hG_le) (by positivity)
        have hL_nn : 0 ≤ lubellMass m G := lubellMass_nonneg m G
        have herr1 : ε / (2 * (L + 1 : ℝ)) * lubellMass m G ≤ ε / 2 := by
          calc ε / (2 * (L + 1 : ℝ)) * lubellMass m G
              ≤ ε / (2 * (L + 1 : ℝ)) * (L + 1 : ℝ) := by
                apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = ε / 2 := by field_simp [show (L + 1 : ℝ) ≠ 0 by positivity]
        calc Real.exp (-2 * c ^ 2) * α - ε
            ≤ Real.exp (-2 * c ^ 2) * lam - ε := by
              have : 0 ≤ Real.exp (-2 * c ^ 2) := (Real.exp_pos _).le; nlinarith
          _ ≤ Real.exp (-2 * c ^ 2) * (lam - ε / 2) - ε / 2 := by nlinarith
          _ ≤ Real.exp (-2 * c ^ 2) * lubellMass m G - ε / 2 := by
              have : 0 ≤ Real.exp (-2 * c ^ 2) := (Real.exp_pos _).le
              nlinarith
          _ ≤ (Real.exp (-2 * c ^ 2) - ε / (2 * (L + 1 : ℝ))) * lubellMass m G := by
              rw [sub_mul]; linarith [herr1]
          _ ≤ ratio m := hsum_ge.trans hratio_ge
      have hli := Filter.le_liminf_of_le hcobdd_below hev_r
      linarith
    -- Step 5: Let c ↓ 0.
    have hcont : Filter.Tendsto (fun c : ℝ => Real.exp (-2 * c ^ 2) * α) (nhds 0) (nhds α) := by
      have h : Continuous (fun c : ℝ => Real.exp (-2 * c ^ 2) * α) := by fun_prop
      simpa using h.tendsto 0
    have hseq_c : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto (hcont.comp hseq_c)
      (Filter.Eventually.of_forall (fun k => hbeta_ge _ (by positivity)))

end PosetConvergence
