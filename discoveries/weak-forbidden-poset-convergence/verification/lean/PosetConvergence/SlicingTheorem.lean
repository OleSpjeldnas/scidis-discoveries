import PosetConvergence.SlicingLemma

open scoped BigOperators ENNReal
open MeasureTheory

namespace PosetConvergence

/-! ## Section 2 (completion): Proof of the Slicing Lemma (Equation (5)) -/

/-- Pushforward expectation helper for `PMF`:
for any `f : α → ℕ` and `φ : ℕ → ℝ` nonnegative with `Summable`,
`∑' ω, (μ ω).toReal * φ (f ω) = ∑' k, ((μ.map f) k).toReal * φ k`. -/
lemma tsum_pmf_map_mul {α : Type*} [Countable α] (μ : PMF α) (f : α → ℕ) (φ : ℕ → ℝ)
    (hφ : ∀ k, 0 ≤ φ k) :
    ∑' ω : α, (μ ω).toReal * φ (f ω) = ∑' k : ℕ, ((μ.map f) k).toReal * φ k := by
  have heq_enn : ∑' ω : α, μ ω * ENNReal.ofReal (φ (f ω)) =
      ∑' k : ℕ, (μ.map f) k * ENNReal.ofReal (φ k) := by
    calc ∑' ω : α, μ ω * ENNReal.ofReal (φ (f ω))
        = ∑' ω : α, ∑' k : ℕ, if k = f ω then μ ω * ENNReal.ofReal (φ k) else 0 := by
          congr 1; funext ω; simp [tsum_ite_eq]
      _ = ∑' k : ℕ, ∑' ω : α, if k = f ω then μ ω * ENNReal.ofReal (φ k) else 0 :=
          ENNReal.tsum_comm
      _ = ∑' k : ℕ, (μ.map f) k * ENNReal.ofReal (φ k) := by
          congr 1; funext k
          rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          congr 1; funext ω; split_ifs <;> simp
  by_cases htop : ∑' k : ℕ, (μ.map f) k * ENNReal.ofReal (φ k) = ⊤
  · have htop' : ∑' ω : α, μ ω * ENNReal.ofReal (φ (f ω)) = ⊤ := heq_enn.trans htop
    have hns1 : ¬ Summable (fun ω => (μ ω).toReal * φ (f ω)) := by
      intro hs
      have hfin : ∑' ω, ENNReal.ofReal ((μ ω).toReal * φ (f ω)) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun ω => mul_nonneg ENNReal.toReal_nonneg (hφ _)) hs]
        exact ENNReal.ofReal_ne_top
      apply hfin
      convert htop' using 1; congr 1; funext ω
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top μ ω)]
    have hns2 : ¬ Summable (fun k => ((μ.map f) k).toReal * φ k) := by
      intro hs
      have hfin : ∑' k, ENNReal.ofReal (((μ.map f) k).toReal * φ k) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg ENNReal.toReal_nonneg (hφ _)) hs]
        exact ENNReal.ofReal_ne_top
      apply hfin
      convert htop using 1; congr 1; funext k
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ k)]
    rw [tsum_eq_zero_of_not_summable hns1, tsum_eq_zero_of_not_summable hns2]
  · have hL := ENNReal.tsum_toReal_eq (f := fun ω => μ ω * ENNReal.ofReal (φ (f ω)))
      (fun ω => ENNReal.mul_ne_top (PMF.apply_ne_top μ ω) ENNReal.ofReal_ne_top)
    have hR := ENNReal.tsum_toReal_eq (f := fun k => (μ.map f) k * ENNReal.ofReal (φ k))
      (fun k => ENNReal.mul_ne_top (PMF.apply_ne_top _ k) ENNReal.ofReal_ne_top)
    have hcongrL : ∑' ω, (μ ω * ENNReal.ofReal (φ (f ω))).toReal =
        ∑' ω, (μ ω).toReal * φ (f ω) := by
      congr 1; funext ω
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hφ _)]
    have hcongrR : ∑' k, ((μ.map f) k * ENNReal.ofReal (φ k)).toReal =
        ∑' k, ((μ.map f) k).toReal * φ k := by
      congr 1; funext k
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hφ _)]
    rw [← hcongrL, ← hcongrR, ← hL, ← hR, heq_enn]

/-- The tail expectation `E_A[max(A - R/2, 0)]` tends to `0` as `R → ∞`
whenever `E[A] ≤ 1`. -/
lemma lawA_excess_tendsto_zero (lawA : PMF ℕ)
    (hmean : ∑' a : ℕ, (a : ℝ≥0∞) * lawA a ≤ 1) :
    Filter.Tendsto (fun R : ℕ => ∑' a : ℕ, (lawA a).toReal * excessR ((R : ℝ) / 2) (a : ℝ))
      Filter.atTop (nhds 0) := by
  have hsumA : Summable (fun a : ℕ => (lawA a).toReal * (a : ℝ)) := by
    have hne : ∑' a : ℕ, (a : ℝ≥0∞) * lawA a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hmean
    have h1 := ENNReal.summable_toReal hne
    refine h1.congr (fun a => ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm]
  have htail_zero : Filter.Tendsto
      (fun R : ℕ => ∑' a : ℕ, if R / 2 < a then (lawA a).toReal * (a : ℝ) else 0)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhs := hsumA.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at hhs
    obtain ⟨N, hN⟩ := hhs ε hε
    refine ⟨2 * N + 2, fun R hR => ?_⟩
    have hge : N ≤ R / 2 := by omega
    have hsum_eq : (∑ a ∈ Finset.range (R / 2 + 1), (lawA a).toReal * (a : ℝ)) +
        (∑' a : ℕ, if R / 2 < a then (lawA a).toReal * (a : ℝ) else 0) =
        ∑' a : ℕ, (lawA a).toReal * (a : ℝ) := by
      have hsub := hsumA.sum_add_tsum_nat_add (R / 2 + 1)
      have htail_eq : ∑' a : ℕ, (if R / 2 < a then (lawA a).toReal * (a : ℝ) else 0) =
          ∑' i : ℕ, (lawA (i + (R / 2 + 1))).toReal * ((i + (R / 2 + 1) : ℕ) : ℝ) := by
        calc ∑' a : ℕ, (if R / 2 < a then (lawA a).toReal * (a : ℝ) else 0)
            = (∑ a ∈ Finset.range (R / 2 + 1), if R / 2 < a then (lawA a).toReal * (a : ℝ) else 0) +
              (∑' i : ℕ, if R / 2 < i + (R / 2 + 1) then
                (lawA (i + (R / 2 + 1))).toReal * ((i + (R / 2 + 1) : ℕ) : ℝ) else 0) :=
              (Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
                (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hsumA).sum_add_tsum_nat_add
                (R / 2 + 1) |>.symm
          _ = ∑' i : ℕ, (lawA (i + (R / 2 + 1))).toReal * ((i + (R / 2 + 1) : ℕ) : ℝ) := by
              have h0 : ∑ a ∈ Finset.range (R / 2 + 1),
                  (if R / 2 < a then (lawA a).toReal * (a : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero (fun a ha => by simp [show ¬ R / 2 < a by have := Finset.mem_range.mp ha; omega])
              rw [h0, zero_add]
              congr 1; funext i; simp [show R / 2 < i + (R / 2 + 1) by omega]
      rw [htail_eq, hsub]
    have hclose := hN (R / 2 + 1) (by omega)
    rw [Real.dist_eq, abs_lt] at hclose
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => by split_ifs <;> positivity))]
    linarith
  refine squeeze_zero (fun R => tsum_nonneg (fun a => mul_nonneg ENNReal.toReal_nonneg (excessR_nonneg _ _)))
    (fun R => ?_) htail_zero
  refine Summable.tsum_le_tsum (fun a => ?_) ?_ ?_
  · by_cases hlt : R / 2 < a
    · simp only [hlt, ↓reduceIte]
      have hle_a : excessR ((R : ℝ) / 2) (a : ℝ) ≤ (a : ℝ) := by
        dsimp [excessR]; rw [abs_of_nonneg (Nat.cast_nonneg a)]
        exact max_le (by linarith [show (0 : ℝ) ≤ (R : ℝ) / 2 by positivity]) (Nat.cast_nonneg a)
      exact mul_le_mul_of_nonneg_left hle_a ENNReal.toReal_nonneg
    · simp only [hlt, ↓reduceIte]
      have hle : (a : ℝ) ≤ (R : ℝ) / 2 := by
        have : 2 * a ≤ R := by omega
        have : 2 * (a : ℝ) ≤ (R : ℝ) := by exact_mod_cast this
        linarith
      have h0 : excessR ((R : ℝ) / 2) (a : ℝ) = 0 := by
        dsimp [excessR]; rw [abs_of_nonneg (Nat.cast_nonneg a), max_eq_right (by linarith)]
      simp [h0]
  · exact Summable.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (excessR_nonneg _ _))
      (fun a => mul_le_mul_of_nonneg_left (by
        dsimp [excessR]; rw [abs_of_nonneg (Nat.cast_nonneg a)]
        exact max_le (by linarith [show (0 : ℝ) ≤ (R : ℝ) / 2 by positivity]) (Nat.cast_nonneg a)) ENNReal.toReal_nonneg)
      hsumA
  · exact Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hsumA

/-- Mean edge drop bound for `sys`:
`∑' ω, (sys.law m ω).toReal * (u_a ω - u_b ω) ≤ (b - a : ℝ)` for `a ≤ b ≤ m`. -/
lemma sys_mean_u_diff_le (sys : MarkedSystem) {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    let u (ω : MarkedData m sys.K) (j : ℕ) : ℝ :=
      (∑ σ : Equiv.Perm (Fin m), (ω.h (prefixSet σ j) : ℝ)) / (m.factorial : ℝ)
    Summable (fun ω => (sys.law m ω).toReal * (u ω a - u ω b)) ∧
    ∑' ω, (sys.law m ω).toReal * (u ω a - u ω b) ≤ ((b - a : ℕ) : ℝ) := by
  intro u
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hmeanA : ∑' k : ℕ, (sys.lawA k).toReal * (k : ℝ) ≤ 1 := by
    have hne : ∑' k : ℕ, (k : ℝ≥0∞) * sys.lawA k ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top sys.meanA_le_one
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top sys.meanA_le_one
    rw [ENNReal.toReal_one, ENNReal.tsum_toReal_eq (fun k =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (PMF.apply_ne_top _ k))] at h1
    convert h1 using 1; congr 1; funext k
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm]
  have hsumA : Summable (fun k : ℕ => (sys.lawA k).toReal * (k : ℝ)) := by
    have hne : ∑' k : ℕ, (k : ℝ≥0∞) * sys.lawA k ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top sys.meanA_le_one
    exact (ENNReal.summable_toReal hne).congr (fun k => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm])
  -- Each single edge `(prefixSet σ k, prefixSet σ (k+1))` has expected drop ≤ 1!
  have hedge : ∀ (σ : Equiv.Perm (Fin m)) (k : ℕ) (hk : k < m),
      Summable (fun ω => (sys.law m ω).toReal * ((ω.h (prefixSet σ k) - ω.h (prefixSet σ (k + 1)) : ℤ) : ℝ)) ∧
      ∑' ω, (sys.law m ω).toReal * ((ω.h (prefixSet σ k) - ω.h (prefixSet σ (k + 1)) : ℤ) : ℝ) ≤ 1 := by
    intro σ k hk
    have hnot : σ ⟨k, hk⟩ ∉ prefixSet σ k := by
      intro hm; obtain ⟨i, hi, hieq⟩ := Finset.mem_image.mp hm
      have := congrArg Fin.val (σ.injective hieq)
      have := (Finset.mem_filter.mp hi).2; dsimp at *; omega
    have hins : prefixSet σ (k + 1) = insert (σ ⟨k, hk⟩) (prefixSet σ k) := by
      ext y; simp only [prefixSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases hik : i = ⟨k, hk⟩
        · left; rw [hik]
        · right; refine ⟨i, ?_, rfl⟩
          have : i.val ≠ k := fun h => hik (Fin.ext h); omega
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
        · exact ⟨i, by omega, rfl⟩
    let dropNat (ω : MarkedData m sys.K) : ℕ :=
      (ω.h (prefixSet σ k) - ω.h (insert (σ ⟨k, hk⟩) (prefixSet σ k))).toNat
    have hdrop_eq : ∀ ω : MarkedData m sys.K,
        ((ω.h (prefixSet σ k) - ω.h (prefixSet σ (k + 1)) : ℤ) : ℝ) = (dropNat ω : ℝ) := by
      intro ω
      rw [hins]
      have hnn : 0 ≤ ω.h (prefixSet σ k) - ω.h (insert (σ ⟨k, hk⟩) (prefixSet σ k)) :=
        sub_nonneg.mpr (ω.h_anti _ _ (Finset.subset_insert _ _))
      dsimp [dropNat]
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm
    have hmap := sys.edge_law m (prefixSet σ k) (σ ⟨k, hk⟩) hnot
    have htsum_eq := tsum_pmf_map_mul (sys.law m) dropNat (fun n => (n : ℝ)) (fun _ => Nat.cast_nonneg _)
    rw [hmap] at htsum_eq
    have hsumm : Summable (fun ω => (sys.law m ω).toReal * (dropNat ω : ℝ)) := by
      have hne : ∑' ω, sys.law m ω * ENNReal.ofReal (dropNat ω : ℝ) ≠ ⊤ := by
        have heq_enn : ∑' ω, sys.law m ω * ENNReal.ofReal (dropNat ω : ℝ) =
            ∑' n : ℕ, ((sys.law m).map dropNat) n * ENNReal.ofReal (n : ℝ) := by
          calc ∑' ω, sys.law m ω * ENNReal.ofReal (dropNat ω : ℝ)
              = ∑' ω, ∑' n, if n = dropNat ω then sys.law m ω * ENNReal.ofReal (n : ℝ) else 0 := by
                congr 1; funext ω; simp [tsum_ite_eq]
            _ = ∑' n, ∑' ω, if n = dropNat ω then sys.law m ω * ENNReal.ofReal (n : ℝ) else 0 :=
                ENNReal.tsum_comm
            _ = ∑' n, ((sys.law m).map dropNat) n * ENNReal.ofReal (n : ℝ) := by
                congr 1; funext n; rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
                congr 1; funext ω; split_ifs <;> simp
        rw [heq_enn, hmap]
        have : ∑' n : ℕ, sys.lawA n * ENNReal.ofReal (n : ℝ) = ∑' n : ℕ, (n : ℝ≥0∞) * sys.lawA n := by
          congr 1; funext n; rw [ENNReal.ofReal_natCast, mul_comm]
        rw [this]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top sys.meanA_le_one
      exact (ENNReal.summable_toReal hne).congr (fun ω => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)])
    refine ⟨hsumm.congr (fun ω => by rw [hdrop_eq]), ?_⟩
    simp_rw [hdrop_eq]
    rw [htsum_eq]
    exact hmeanA
  -- Telescope over `k ∈ [a, b)` and average over `σ`.
  have htele : ∀ ω : MarkedData m sys.K,
      u ω a - u ω b =
      (∑ σ : Equiv.Perm (Fin m), ∑ k ∈ Finset.Ico a b,
        ((ω.h (prefixSet σ k) - ω.h (prefixSet σ (k + 1)) : ℤ) : ℝ)) / (m.factorial : ℝ) := by
    intro ω
    dsimp [u]; rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl (fun σ _ => ?_)
    have : ∀ t, a ≤ t →
        (ω.h (prefixSet σ a) : ℝ) - (ω.h (prefixSet σ t) : ℝ) =
        ∑ k ∈ Finset.Ico a t, ((ω.h (prefixSet σ k) - ω.h (prefixSet σ (k + 1)) : ℤ) : ℝ) := by
      intro t ht
      induction ht with
      | refl => simp
      | @step t hat ih =>
        rw [Finset.sum_Ico_succ_top hat, ← ih]; push_cast; ring
    exact this b hab
  simp_rw [htele]
  have hswap : ∑' ω, (sys.law m ω).toReal *
      ((∑ σ : Equiv.Perm (Fin m), ∑ k ∈ Finset.Ico a b,
        ((ω.h (prefixSet σ k) - ω.h (prefixSet σ (k + 1)) : ℤ) : ℝ)) / (m.factorial : ℝ)) =
      (∑ σ : Equiv.Perm (Fin m), ∑ k ∈ Finset.Ico a b,
        ∑' ω, (sys.law m ω).toReal * ((ω.h (prefixSet σ k) - ω.h (prefixSet σ (k + 1)) : ℤ) : ℝ)) /
      (m.factorial : ℝ) := by
    simp_rw [mul_div_assoc', Finset.mul_sum]
    rw [tsum_div_const, Summable.tsum_finsetSum (fun σ _ =>
      summable_sum (fun k hk => (hedge σ k (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hbm)).1))]
    congr 1; refine Finset.sum_congr rfl (fun σ _ => ?_)
    exact Summable.tsum_finsetSum (fun k hk => (hedge σ k (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hbm)).1)
  have hsumm_u : Summable (fun ω => (sys.law m ω).toReal * (u ω a - u ω b)) := by
    have h1 : Summable (fun ω => ((sys.law m ω).toReal *
        (∑ σ : Equiv.Perm (Fin m), ∑ k ∈ Finset.Ico a b,
          ((ω.h (prefixSet σ k) - ω.h (prefixSet σ (k + 1)) : ℤ) : ℝ))) / (m.factorial : ℝ)) := by
      simp_rw [Finset.mul_sum]
      exact (summable_sum (fun σ _ => summable_sum (fun k hk =>
        (hedge σ k (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hbm)).1))).div_const _
    refine h1.congr (fun ω => ?_)
    rw [htele ω, mul_div_assoc]
  refine ⟨hsumm_u.congr (fun ω => by rw [htele ω]), ?_⟩
  rw [hswap]
  calc (∑ σ : Equiv.Perm (Fin m), ∑ k ∈ Finset.Ico a b,
          ∑' ω, (sys.law m ω).toReal * ((ω.h (prefixSet σ k) - ω.h (prefixSet σ (k + 1)) : ℤ) : ℝ)) /
        (m.factorial : ℝ)
      ≤ (∑ _σ : Equiv.Perm (Fin m), ∑ _k ∈ Finset.Ico a b, (1 : ℝ)) / (m.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hfac_pos.le
        exact Finset.sum_le_sum (fun σ _ => Finset.sum_le_sum (fun k hk =>
          (hedge σ k (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hbm)).2))
    _ = ((b - a : ℕ) : ℝ) := by
        simp [Fintype.card_perm, Fintype.card_fin, hfac_pos.ne']

/-! ### Uniformity of `x.image σ` for fixed rank -/

/-- For any fixed `x : Finset (Fin m)` of cardinality `j ≤ m`, the distribution of
`x.image σ` (for uniform `σ : Perm (Fin m)`) equals that of `prefixSet σ j`. -/
lemma sum_perm_image_eq_sum_prefixSet {m j : ℕ} (x : Finset (Fin m)) (hx : x.card = j)
    (f : Finset (Fin m) → ℝ) :
    ∑ σ : Equiv.Perm (Fin m), f (x.image σ) =
    ∑ σ : Equiv.Perm (Fin m), f (prefixSet σ j) := by
  have hj : j ≤ m := by rw [← hx]; simpa using Finset.card_le_univ x
  -- Construct `τ : Perm (Fin m)` mapping `{i | i.val < j}` onto `x`.
  let e1 : Fin j ≃ x := (finCongr hx.symm).trans x.equivFin.symm
  let e2 : Fin (m - j) ≃ (xᶜ : Finset (Fin m)) :=
    (finCongr (by rw [Finset.card_compl, Fintype.card_fin, hx])).trans (xᶜ).equivFin.symm
  let tf : Fin m → Fin m := fun i =>
    if hi : i.val < j then (e1 ⟨i.val, hi⟩).val
    else (e2 ⟨i.val - j, by omega⟩).val
  have hinj : Function.Injective tf := by
    intro a b hab
    by_cases ha : a.val < j <;> by_cases hb : b.val < j
    · simp only [tf, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (congrArg (fun x : Fin j => x.val) (e1.injective (Subtype.ext hab)))
    · exfalso; simp only [tf, ha, hb, ↓reduceDIte] at hab
      have h1_mem := (e1 ⟨a.val, ha⟩).property; have h2_mem := (e2 ⟨b.val - j, by omega⟩).property
      rw [hab] at h1_mem; exact (Finset.mem_compl.mp h2_mem) h1_mem
    · exfalso; simp only [tf, ha, hb, ↓reduceDIte] at hab
      have h1_mem := (e2 ⟨a.val - j, by omega⟩).property; have h2_mem := (e1 ⟨b.val, hb⟩).property
      rw [hab] at h1_mem; exact (Finset.mem_compl.mp h1_mem) h2_mem
    · simp only [tf, ha, hb, ↓reduceDIte] at hab
      have := congrArg (fun x : Fin (m - j) => x.val) (e2.injective (Subtype.ext hab))
      dsimp at this; ext; omega
  let τ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective tf ((Fintype.bijective_iff_injective_and_card tf).mpr ⟨hinj, rfl⟩)
  have hτ_eq : prefixSet τ j = x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have hi' : i.val < j := (Finset.mem_filter.mp hi).2
      change tf i ∈ x
      simp only [tf, hi', ↓reduceDIte]; exact (e1 _).property
    · rw [card_prefixSet τ hj, hx]
  refine Finset.sum_bij (fun σ _ => σ * τ)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => mul_right_cancel h)
    (fun σ _ => ⟨σ * τ⁻¹, Finset.mem_univ _, by simp⟩)
    (fun σ _ => ?_)
  have himg : prefixSet (σ * τ) j = x.image σ := by
    rw [← hτ_eq, prefixSet, prefixSet, Finset.image_image]
    rfl
  rw [himg]

/-- Averaging over all rank-`j` vertices equals averaging over `σ : Perm (Fin m)`. -/
lemma avg_powersetCard_eq_avg_perm {m j : ℕ} (hj : j ≤ m) (f : Finset (Fin m) → ℝ) :
    (∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), f x) / (Nat.choose m j : ℝ) =
    (∑ σ : Equiv.Perm (Fin m), f (prefixSet σ j)) / (m.factorial : ℝ) := by
  have hch_pos : (0 : ℝ) < Nat.choose m j := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hconst : ∀ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
      ∑ σ : Equiv.Perm (Fin m), f (x.image σ) = ∑ σ : Equiv.Perm (Fin m), f (prefixSet σ j) :=
    fun x hx => sum_perm_image_eq_sum_prefixSet x (Finset.mem_powersetCard.mp hx).2 f
  have hsym : ∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
      ∑ σ : Equiv.Perm (Fin m), f (x.image σ) =
      (m.factorial : ℝ) * ∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), f x := by
    rw [Finset.sum_comm]
    have hperm : ∀ σ : Equiv.Perm (Fin m),
        ∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), f (x.image σ) =
        ∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), f x := by
      intro σ
      refine Finset.sum_bij (fun x _ => x.image σ)
        (fun x hx => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ σ.injective, (Finset.mem_powersetCard.mp hx).2]⟩)
        (fun x₁ _ x₂ _ heq => by
          have := congrArg (fun S => S.image σ.symm) heq
          simpa [Finset.image_image] using this)
        (fun y hy => ⟨y.image σ.symm, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ σ.symm.injective, (Finset.mem_powersetCard.mp hy).2]⟩,
          by simp [Finset.image_image]⟩)
        (fun _ _ => rfl)
    simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hcard : (Finset.powersetCard j (Finset.univ : Finset (Fin m))).card = Nat.choose m j := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul] at hsym
  field_simp [hch_pos.ne', hfac_pos.ne']
  linarith

/-- Expected Lubell mass of marks on rank `j` under `sys.law m` equals `sys.r`. -/
lemma sys_expected_rank_marks (sys : MarkedSystem) {m j : ℕ} (hj : j ≤ m) :
    ∑' ω, (sys.law m ω).toReal *
      ((∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((ω.M x).card : ℝ)) /
        (Nat.choose m j : ℝ)) = sys.r := by
  have hch_pos : (0 : ℝ) < Nat.choose m j := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have hsumm : ∀ x : Finset (Fin m),
      Summable (fun ω => (sys.law m ω).toReal * ((ω.M x).card : ℝ)) := by
    intro x
    have hlaw_s : Summable (fun ω => (sys.law m ω).toReal) :=
      ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
    refine Summable.of_nonneg_of_le (fun ω => by positivity) (fun ω => ?_)
      (hlaw_s.mul_right (sys.L : ℝ))
    by_cases h0 : sys.law m ω = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast sys.card_M_le m ω h0 x) ENNReal.toReal_nonneg
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [tsum_div_const, Summable.tsum_finsetSum (fun x _ => hsumm x)]
  simp_rw [sys.expected_marks m, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hch_pos.ne']

/-! ### The Slicing Lemma (Equation (5)) -/

set_option maxHeartbeats 1200000 in
/-- **Slicing Lemma** (Section 2 of `input/submission.md`):
for any extracted `MarkedSystem` and any sequence of rank intervals `[a m, b m]`
of width `Θ(√m)`, the maximum Lubell mass of a `sys.Qs`-free family on `[a m, b m]`
has `liminf ≥ sys.r`. -/
theorem slicing_lemma (sys : MarkedSystem)
    (a b : ℕ → ℕ) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hwin : ∀ᶠ m in Filter.atTop,
      a m ≤ b m ∧ b m ≤ m ∧
      c₁ * Real.sqrt m ≤ ((b m - a m + 1 : ℕ) : ℝ) ∧
      ((b m - a m + 1 : ℕ) : ℝ) ≤ c₂ * Real.sqrt m)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in Filter.atTop,
      sys.r - ε ≤ maxLubellInInterval m sys.Qs (a m) (b m) := by
  by_cases hr0 : sys.r = 0
  · filter_upwards with m
    have := maxLubellInInterval_nonneg m sys.Qs sys.Qs_pos (a m) (b m)
    linarith
  · have hr_pos : 0 < sys.r := lt_of_le_of_ne sys.r_nonneg (Ne.symm hr0)
    -- Fix η > 0 small enough relative to ε and c₁.
    let η : ℝ := ε * c₁ / (12 * (sys.r + 1))
    have hη_pos : 0 < η := by positivity
    -- Bound on `(b m - a m)` for `sys_spread_div_m_tendsto_zero` (rescaled to arbitrary `c₂`).
    -- We directly scale `spread_m / m → 0` using `c₂`.
    have he_lim_both : ∀ γ > 0, ∀ᶠ m : ℕ in Filter.atTop,
        let u (ω : MarkedData m sys.K) (j : ℕ) : ℝ :=
          (∑ σ : Equiv.Perm (Fin m), (ω.h (prefixSet σ j) : ℝ)) / (m.factorial : ℝ)
        let spread (ω : MarkedData m sys.K) : ℝ :=
          (∑ σ : Equiv.Perm (Fin m), |(ω.h (prefixSet σ (a m)) : ℝ) - u ω (a m)|) / (m.factorial : ℝ) +
          (u ω (a m) - u ω (b m))
        Summable (fun ω => (sys.law m ω).toReal * spread ω) ∧
        (∑' ω, (sys.law m ω).toReal * spread ω) / (m : ℝ) ≤ γ := by
      -- Same proof as `sys_spread_div_m_tendsto_zero` with constant `c₂` in place of `100`!
      intro γ hγ
      have htail := lawA_excess_tendsto_zero sys.lawA sys.meanA_le_one
      obtain ⟨R, hR_lt⟩ := (htail.eventually (Iio_mem_nhds (show (0 : ℝ) < γ / 12 by linarith))).exists
      let Rr : ℝ := max (R : ℝ) 1
      have hRr_pos : 0 < Rr := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hev_sqrt : ∀ᶠ m : ℕ in Filter.atTop, (2 * Rr + c₂) / Real.sqrt m ≤ γ / 2 :=
        ((tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually
          (Iio_mem_nhds (show (0 : ℝ) < γ / 2 by linarith))).mono (fun _ h => h.le)
      have hsumA : Summable (fun d : ℕ => (sys.lawA d).toReal * (d : ℝ)) := by
        have hne : ∑' d : ℕ, (d : ℝ≥0∞) * sys.lawA d ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top sys.meanA_le_one
        exact (ENNReal.summable_toReal hne).congr (fun d => by
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm])
      have hR_le : ∑' d : ℕ, (sys.lawA d).toReal * excessR (Rr / 2) (d : ℝ) ≤ γ / 12 := by
        have h1 : ∑' d : ℕ, (sys.lawA d).toReal * excessR (Rr / 2) (d : ℝ) ≤
            ∑' d : ℕ, (sys.lawA d).toReal * excessR ((R : ℝ) / 2) (d : ℝ) :=
          Summable.tsum_le_tsum (fun d => mul_le_mul_of_nonneg_left (by
              dsimp [excessR]; rw [abs_of_nonneg (Nat.cast_nonneg d)]
              exact max_le_max (by linarith [le_max_left (R : ℝ) 1]) le_rfl) ENNReal.toReal_nonneg)
            (Summable.of_nonneg_of_le (fun d => mul_nonneg ENNReal.toReal_nonneg (excessR_nonneg _ _))
              (fun d => mul_le_mul_of_nonneg_left (by dsimp [excessR]; rw [abs_of_nonneg (Nat.cast_nonneg d)]; exact max_le (by linarith [show (0 : ℝ) ≤ Rr / 2 by positivity]) (Nat.cast_nonneg d)) ENNReal.toReal_nonneg) hsumA)
            (Summable.of_nonneg_of_le (fun d => mul_nonneg ENNReal.toReal_nonneg (excessR_nonneg _ _))
              (fun d => mul_le_mul_of_nonneg_left (by dsimp [excessR]; rw [abs_of_nonneg (Nat.cast_nonneg d)]; exact max_le (by linarith [show (0 : ℝ) ≤ (R : ℝ) / 2 by positivity]) (Nat.cast_nonneg d)) ENNReal.toReal_nonneg) hsumA)
        exact h1.trans hR_lt.le
      filter_upwards [Filter.eventually_ge_atTop 1, hwin, hev_sqrt] with m hm ⟨hab, hbm, _, hhi⟩ hsqrt
      intro u spread
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hsum_law : ∑' ω, (sys.law m ω).toReal = 1 := by
        have := (ENNReal.tsum_toReal_eq (f := fun ω => sys.law m ω) (fun ω => PMF.apply_ne_top _ ω)).symm
        rw [PMF.tsum_coe, ENNReal.toReal_one] at this; exact this
      have hsumm_law : Summable (fun ω => (sys.law m ω).toReal) :=
        ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
      have hu_both := sys_mean_u_diff_le sys hab hbm
      have hba_le : ((b m - a m : ℕ) : ℝ) ≤ c₂ * Real.sqrt m := by
        have : ((b m - a m : ℕ) : ℝ) ≤ ((b m - a m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        exact this.trans hhi
      have hmc_point : ∀ ω : MarkedData m sys.K,
          (∑ σ : Equiv.Perm (Fin m), |(ω.h (prefixSet σ (a m)) : ℝ) - u ω (a m)|) / (m.factorial : ℝ) ≤
          2 * Rr * Real.sqrt m +
          4 * (m : ℝ) * (if hpos : 0 < a m then
            (∑ σ : Equiv.Perm (Fin m),
              excessR (Rr / 2) ((ω.h (prefixSet σ (a m - 1)) - ω.h (prefixSet σ (a m)) : ℤ) : ℝ)) /
            (m.factorial : ℝ) else 0) :=
        fun ω => martingale_concentration_fixed (hab.trans hbm) ω.h ω.h_anti Rr hRr_pos
      have hsum_ex_both :
          Summable (fun ω => (sys.law m ω).toReal *
            (if hpos : 0 < a m then
              (∑ σ : Equiv.Perm (Fin m),
                excessR (Rr / 2) ((ω.h (prefixSet σ (a m - 1)) - ω.h (prefixSet σ (a m)) : ℤ) : ℝ)) /
              (m.factorial : ℝ) else 0)) ∧
          ∑' ω, (sys.law m ω).toReal *
            (if hpos : 0 < a m then
              (∑ σ : Equiv.Perm (Fin m),
                excessR (Rr / 2) ((ω.h (prefixSet σ (a m - 1)) - ω.h (prefixSet σ (a m)) : ℤ) : ℝ)) /
              (m.factorial : ℝ) else 0) ≤ γ / 12 := by
        by_cases hpos : 0 < a m
        · simp only [hpos, ↓reduceDIte]
          have hstep_σ : ∀ σ : Equiv.Perm (Fin m),
              Summable (fun ω => (sys.law m ω).toReal *
                excessR (Rr / 2) ((ω.h (prefixSet σ (a m - 1)) - ω.h (prefixSet σ (a m)) : ℤ) : ℝ)) ∧
              ∑' ω, (sys.law m ω).toReal *
                excessR (Rr / 2) ((ω.h (prefixSet σ (a m - 1)) - ω.h (prefixSet σ (a m)) : ℤ) : ℝ) =
              ∑' d : ℕ, (sys.lawA d).toReal * excessR (Rr / 2) (d : ℝ) := by
            intro σ
            have hkm : a m - 1 < m := by omega
            have hnot : σ ⟨a m - 1, hkm⟩ ∉ prefixSet σ (a m - 1) := by
              intro hmem; obtain ⟨i, hi, hieq⟩ := Finset.mem_image.mp hmem
              have := congrArg Fin.val (σ.injective hieq)
              have := (Finset.mem_filter.mp hi).2; dsimp at *; omega
            have hins : prefixSet σ (a m) = insert (σ ⟨a m - 1, hkm⟩) (prefixSet σ (a m - 1)) := by
              ext y; simp only [prefixSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩
                by_cases hik : i = ⟨a m - 1, hkm⟩
                · left; rw [hik]
                · right; exact ⟨i, by have : i.val ≠ a m - 1 := fun h => hik (Fin.ext h); omega, rfl⟩
              · rintro (rfl | ⟨i, hi, rfl⟩)
                · exact ⟨⟨a m - 1, hkm⟩, by dsimp; omega, rfl⟩
                · exact ⟨i, by omega, rfl⟩
            let dropNat (ω : MarkedData m sys.K) : ℕ :=
              (ω.h (prefixSet σ (a m - 1)) - ω.h (insert (σ ⟨a m - 1, hkm⟩) (prefixSet σ (a m - 1)))).toNat
            have hdrop_eq : ∀ ω : MarkedData m sys.K,
                ((ω.h (prefixSet σ (a m - 1)) - ω.h (prefixSet σ (a m)) : ℤ) : ℝ) = (dropNat ω : ℝ) := by
              intro ω; rw [hins]
              have hnn : 0 ≤ ω.h (prefixSet σ (a m - 1)) - ω.h (insert (σ ⟨a m - 1, hkm⟩) (prefixSet σ (a m - 1))) :=
                sub_nonneg.mpr (ω.h_anti _ _ (Finset.subset_insert _ _))
              exact_mod_cast (Int.toNat_of_nonneg hnn).symm
            have hne : ∑' ω, sys.law m ω * ENNReal.ofReal (dropNat ω : ℝ) ≠ ⊤ := by
              have heq_enn : ∑' ω, sys.law m ω * ENNReal.ofReal (dropNat ω : ℝ) =
                  ∑' n : ℕ, ((sys.law m).map dropNat) n * ENNReal.ofReal (n : ℝ) := by
                calc _ = ∑' ω, ∑' n, if n = dropNat ω then sys.law m ω * ENNReal.ofReal (n : ℝ) else 0 := by
                          congr 1; funext ω; simp [tsum_ite_eq]
                  _ = ∑' n, ∑' ω, if n = dropNat ω then sys.law m ω * ENNReal.ofReal (n : ℝ) else 0 := ENNReal.tsum_comm
                  _ = ∑' n, ((sys.law m).map dropNat) n * ENNReal.ofReal (n : ℝ) := by
                          congr 1; funext n; rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
                          congr 1; funext ω; split_ifs <;> simp
              rw [heq_enn, sys.edge_law m _ _ hnot,
                show ∑' n : ℕ, sys.lawA n * ENNReal.ofReal (n : ℝ) = ∑' n : ℕ, (n : ℝ≥0∞) * sys.lawA n from by
                  congr 1; funext n; rw [ENNReal.ofReal_natCast, mul_comm]]
              exact ne_top_of_le_ne_top ENNReal.one_ne_top sys.meanA_le_one
            have hsd : Summable (fun ω => (sys.law m ω).toReal * (dropNat ω : ℝ)) :=
              (ENNReal.summable_toReal hne).congr (fun ω => by
                rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)])
            refine ⟨Summable.of_nonneg_of_le (fun ω => mul_nonneg ENNReal.toReal_nonneg (excessR_nonneg _ _))
              (fun ω => by
                rw [hdrop_eq]; refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                dsimp [excessR]; rw [abs_of_nonneg (Nat.cast_nonneg _)]
                exact max_le (by linarith [show (0 : ℝ) ≤ Rr / 2 by positivity]) (Nat.cast_nonneg _)) hsd, ?_⟩
            simp_rw [hdrop_eq]
            rw [tsum_pmf_map_mul (sys.law m) dropNat (fun d => excessR (Rr / 2) (d : ℝ))
              (fun _ => excessR_nonneg _ _), sys.edge_law m _ _ hnot]
          refine ⟨?_, ?_⟩
          · have h1 : Summable (fun ω => ((sys.law m ω).toReal *
                ∑ σ : Equiv.Perm (Fin m),
                  excessR (Rr / 2) ((ω.h (prefixSet σ (a m - 1)) - ω.h (prefixSet σ (a m)) : ℤ) : ℝ)) /
                (m.factorial : ℝ)) := by
              simp_rw [Finset.mul_sum]
              exact (summable_sum (fun σ _ => (hstep_σ σ).1)).div_const _
            exact h1.congr (fun ω => mul_div_assoc _ _ _)
          · simp_rw [mul_div_assoc', Finset.mul_sum]
            rw [tsum_div_const, Summable.tsum_finsetSum (fun σ _ => (hstep_σ σ).1)]
            simp_rw [(hstep_σ _).2, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, mul_div_cancel_left₀ _ hfac_pos.ne']
            exact hR_le
        · simp only [hpos, ↓reduceDIte, mul_zero]; exact ⟨summable_zero, by simp; linarith⟩
      have hsumm_sp : Summable (fun ω => (sys.law m ω).toReal * spread ω) :=
        Summable.of_nonneg_of_le
          (fun ω => mul_nonneg ENNReal.toReal_nonneg (add_nonneg
            (div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hfac_pos.le)
            (by
              dsimp [u]; rw [← sub_div, ← Finset.sum_sub_distrib]
              refine div_nonneg (Finset.sum_nonneg (fun σ _ => ?_)) hfac_pos.le
              have hsub : prefixSet σ (a m) ⊆ prefixSet σ (b m) := fun y hy => by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
                exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩, rfl⟩
              exact sub_nonneg.mpr (by exact_mod_cast ω.h_anti _ _ hsub))))
          (fun ω => by
            have hmc := hmc_point ω
            have hnn : 0 ≤ (sys.law m ω).toReal := ENNReal.toReal_nonneg
            change (sys.law m ω).toReal * _ ≤ _
            dsimp only [spread]
            have hmul := mul_le_mul_of_nonneg_left hmc hnn
            linarith)
          (((hsumm_law.mul_right (2 * Rr * Real.sqrt m)).add (hsum_ex_both.1.mul_left (4 * (m : ℝ)))).add hu_both.1)
      have hbound := Summable.tsum_le_tsum
        (fun ω => by
          have hmc := hmc_point ω
          have hnn : 0 ≤ (sys.law m ω).toReal := ENNReal.toReal_nonneg
          dsimp only [spread]
          have hmul := mul_le_mul_of_nonneg_left hmc hnn
          linarith)
        hsumm_sp
        (((hsumm_law.mul_right (2 * Rr * Real.sqrt m)).add (hsum_ex_both.1.mul_left (4 * (m : ℝ)))).add hu_both.1)
      rw [Summable.tsum_add ((hsumm_law.mul_right _).add (hsum_ex_both.1.mul_left _)) hu_both.1,
          Summable.tsum_add (hsumm_law.mul_right _) (hsum_ex_both.1.mul_left _),
          tsum_mul_right, tsum_mul_left, hsum_law, one_mul] at hbound
      have hsq_eq : Real.sqrt m / (m : ℝ) = 1 / Real.sqrt m := by
        have hs_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
        field_simp [hm_pos.ne', hs_pos.ne']; nlinarith [Real.mul_self_sqrt hm_pos.le]
      have h4m : 4 * (m : ℝ) * ∑' ω, (sys.law m ω).toReal * _ ≤ 4 * (m : ℝ) * (γ / 12) :=
        mul_le_mul_of_nonneg_left hsum_ex_both.2 (by positivity)
      refine ⟨hsumm_sp, ?_⟩
      calc (∑' ω, (sys.law m ω).toReal * spread ω) / (m : ℝ)
          ≤ ((2 * Rr + c₂) * Real.sqrt m + 4 * (m : ℝ) * (γ / 12)) / (m : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [hu_both.2, hba_le]) hm_pos.le
        _ = (2 * Rr + c₂) / Real.sqrt m + γ / 3 := by
            rw [add_div, mul_div_assoc, hsq_eq, mul_one_div,
              show 4 * (m : ℝ) * (γ / 12) / (m : ℝ) = γ / 3 by field_simp [hm_pos.ne']; ring]
        _ ≤ γ / 2 + γ / 3 := by linarith
        _ ≤ γ := by linarith
    have he_summ : ∀ᶠ m : ℕ in Filter.atTop,
        let u (ω : MarkedData m sys.K) (j : ℕ) : ℝ :=
          (∑ σ : Equiv.Perm (Fin m), (ω.h (prefixSet σ j) : ℝ)) / (m.factorial : ℝ)
        let spread (ω : MarkedData m sys.K) : ℝ :=
          (∑ σ : Equiv.Perm (Fin m), |(ω.h (prefixSet σ (a m)) : ℝ) - u ω (a m)|) / (m.factorial : ℝ) +
          (u ω (a m) - u ω (b m))
        Summable (fun ω => (sys.law m ω).toReal * spread ω) :=
      (he_lim_both 1 one_pos).mono fun _ h => h.1
    have he_lim : ∀ γ > 0, ∀ᶠ m : ℕ in Filter.atTop,
        let u (ω : MarkedData m sys.K) (j : ℕ) : ℝ :=
          (∑ σ : Equiv.Perm (Fin m), (ω.h (prefixSet σ j) : ℝ)) / (m.factorial : ℝ)
        let spread (ω : MarkedData m sys.K) : ℝ :=
          (∑ σ : Equiv.Perm (Fin m), |(ω.h (prefixSet σ (a m)) : ℝ) - u ω (a m)|) / (m.factorial : ℝ) +
          (u ω (a m) - u ω (b m))
        (∑' ω, (sys.law m ω).toReal * spread ω) / (m : ℝ) ≤ γ :=
      fun γ hγ => (he_lim_both γ hγ).mono fun _ h => h.2
    -- Define deterministic scaling sequences W, δ, k, N.
    let e (m : ℕ) : ℝ :=
      let u (ω : MarkedData m sys.K) (j : ℕ) : ℝ :=
        (∑ σ : Equiv.Perm (Fin m), (ω.h (prefixSet σ j) : ℝ)) / (m.factorial : ℝ)
      let spread (ω : MarkedData m sys.K) : ℝ :=
        (∑ σ : Equiv.Perm (Fin m), |(ω.h (prefixSet σ (a m)) : ℝ) - u ω (a m)|) / (m.factorial : ℝ) +
        (u ω (a m) - u ω (b m))
      ∑' ω, (sys.law m ω).toReal * spread ω
    let W (m : ℕ) : ℝ := Real.sqrt ((m : ℝ) * (Real.sqrt m + max (e m) 0))
    let δ (m : ℕ) : ℝ := Real.sqrt (max (e m) 0 / max (W m) 1) + 1 / ((m : ℝ) + 1)
    let k (m : ℕ) : ℕ := Nat.floor (W m * Real.sqrt (W m / (m : ℝ)))
    let N (m : ℕ) : ℕ := 2 * k m + 1
    -- All key ratios vanish as m → ∞ (using `he_lim`).
    have hW_div_m : Filter.Tendsto (fun m : ℕ => W m / (m : ℝ)) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro γ hγ
      have h1 := he_lim (γ ^ 2 / 2) (by positivity)
      have h2 : ∀ᶠ m : ℕ in Filter.atTop, 1 / Real.sqrt m < γ ^ 2 / 2 :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually
          (Iio_mem_nhds (show (0 : ℝ) < γ ^ 2 / 2 by positivity))
      refine Filter.eventually_atTop.mp ?_
      filter_upwards [Filter.eventually_ge_atTop 1, h1, h2] with m hm hm1 hm2
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hsq : Real.sqrt m / (m : ℝ) = 1 / Real.sqrt m := by
        have hs := Real.sqrt_pos.mpr hm_pos
        field_simp [hm_pos.ne', hs.ne']; nlinarith [Real.mul_self_sqrt hm_pos.le]
      have he_le : max (e m) 0 / (m : ℝ) ≤ γ ^ 2 / 2 := by
        rw [div_le_iff₀ hm_pos]
        apply max_le
        · exact (div_le_iff₀ hm_pos).mp hm1
        · positivity
      have hWsq : (W m / (m : ℝ)) ^ 2 = Real.sqrt m / (m : ℝ) + max (e m) 0 / (m : ℝ) := by
        rw [div_pow]; dsimp [W]
        rw [Real.sq_sqrt (by positivity)]
        field_simp [hm_pos.ne']
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      have hlt : (W m / (m : ℝ)) ^ 2 < γ ^ 2 := by linarith
      nlinarith [show 0 ≤ W m / (m : ℝ) by positivity]
    have hW_ge_sqrt : ∀ m : ℕ, 1 ≤ m → Real.sqrt m ≤ W m := by
      intro m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hsr_ge1 : (1 : ℝ) ≤ Real.sqrt m := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt m := Real.sqrt_le_sqrt (by exact_mod_cast hm)
      refine Real.sqrt_le_sqrt ?_
      have hnn : 0 ≤ max (e m) 0 := le_max_right _ _
      have hmsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      nlinarith
    have hW_top : Filter.Tendsto W Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono' Filter.atTop
        (Filter.eventually_atTop.mpr ⟨1, hW_ge_sqrt⟩)
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hW_pos_ev : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ W m := hW_top.eventually_ge_atTop 1
    have he_div_W : Filter.Tendsto (fun m : ℕ => max (e m) 0 / W m) Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun m => by positivity) ?_ hW_div_m
      filter_upwards [Filter.eventually_ge_atTop 1, hW_pos_ev] with m hm hWm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hWp : 0 < W m := by linarith
      rw [div_le_div_iff₀ hWp hm_pos]
      have hsq : (W m) ^ 2 = (m : ℝ) * (Real.sqrt m + max (e m) 0) :=
        Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m => by
      dsimp [δ]; positivity
    have hδ_lim : Filter.Tendsto δ Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ => Real.sqrt (max (e m) 0 / max (W m) 1))
          Filter.atTop (nhds 0) := by
        have harg : Filter.Tendsto (fun m : ℕ => max (e m) 0 / max (W m) 1) Filter.atTop (nhds 0) :=
          he_div_W.congr' (hW_pos_ev.mono fun m hWm => by dsimp only; rw [max_eq_left hWm])
        have hc : Filter.Tendsto (fun m : ℕ => Real.sqrt (max (e m) 0 / max (W m) 1))
            Filter.atTop (nhds (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp harg
        rwa [Real.sqrt_zero] at hc
      have h2 : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [δ] using h1.add h2
    have hbad_prob_lim : Filter.Tendsto (fun m : ℕ => max (e m) 0 / (δ m * W m)) Filter.atTop (nhds 0) := by
      have hsq_lim : Filter.Tendsto (fun m : ℕ => Real.sqrt (max (e m) 0 / W m)) Filter.atTop (nhds 0) := by
        have hc : Filter.Tendsto (fun m : ℕ => Real.sqrt (max (e m) 0 / W m))
            Filter.atTop (nhds (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp he_div_W
        rwa [Real.sqrt_zero] at hc
      refine squeeze_zero' (Filter.Eventually.of_forall fun m => by positivity) ?_ hsq_lim
      filter_upwards [hW_pos_ev] with m hWm
      have hWp : 0 < W m := by linarith
      have hδm : Real.sqrt (max (e m) 0 / W m) ≤ δ m := by
        dsimp [δ]; rw [max_eq_left hWm]; linarith [show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]
      by_cases he0 : max (e m) 0 = 0
      · simp [he0]
      · have he_pos : 0 < max (e m) 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm he0)
        have hsp_pos : 0 < Real.sqrt (max (e m) 0 / W m) := Real.sqrt_pos.mpr (div_pos he_pos hWp)
        calc max (e m) 0 / (δ m * W m)
            ≤ max (e m) 0 / (Real.sqrt (max (e m) 0 / W m) * W m) :=
              div_le_div_of_nonneg_left he_pos.le (mul_pos hsp_pos hWp) (mul_le_mul_of_nonneg_right hδm hWp.le)
          _ = (max (e m) 0 / W m) / Real.sqrt (max (e m) 0 / W m) := by ring
          _ = Real.sqrt (max (e m) 0 / W m) := by
              rw [div_eq_iff hsp_pos.ne', Real.mul_self_sqrt (by positivity)]
    have hsqrt_Wm : Filter.Tendsto (fun m : ℕ => Real.sqrt (W m / (m : ℝ))) Filter.atTop (nhds 0) := by
      have hc : Filter.Tendsto (fun m : ℕ => Real.sqrt (W m / (m : ℝ)))
          Filter.atTop (nhds (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hW_div_m
      rwa [Real.sqrt_zero] at hc
    have hN_div_W : Filter.Tendsto (fun m : ℕ => (N m : ℝ) / W m) Filter.atTop (nhds 0) := by
      have hup : Filter.Tendsto (fun m : ℕ => 2 * Real.sqrt (W m / (m : ℝ)) + 1 / W m)
          Filter.atTop (nhds 0) := by
        have h1 := hsqrt_Wm.const_mul 2
        have h2 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / W m) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hW_top
        simpa using h1.add h2
      refine squeeze_zero' (Filter.Eventually.of_forall fun m => by positivity) ?_ hup
      filter_upwards [hW_pos_ev] with m hWm
      have hWp : 0 < W m := by linarith
      have hkf : (k m : ℝ) ≤ W m * Real.sqrt (W m / (m : ℝ)) := Nat.floor_le (by positivity)
      have hNr : (N m : ℝ) = 2 * (k m : ℝ) + 1 := by dsimp [N]; push_cast; ring
      rw [hNr, add_div, mul_div_assoc]
      have : 2 * (k m : ℝ) / W m ≤ 2 * Real.sqrt (W m / (m : ℝ)) := by
        rw [div_le_iff₀ hWp]; linarith
      have h2k : 2 * (k m : ℝ) / W m = 2 * ((k m : ℝ) / W m) := mul_div_assoc _ _ _
      linarith
    have hW_sqrt_top : Filter.Tendsto (fun m : ℕ => W m * Real.sqrt (W m / (m : ℝ)))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 8)).comp tendsto_natCast_atTop_atTop)
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hWlb : (m : ℝ) ^ ((3 : ℝ) / 4) ≤ W m := by
        have hsq : ((m : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 ≤ (W m) ^ 2 := by
          rw [show (W m) ^ 2 = (m : ℝ) * (Real.sqrt m + max (e m) 0) from Real.sq_sqrt (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
            show (3 : ℝ) / 4 * (2 : ℕ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add hm_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
          nlinarith [le_max_right (e m) 0]
        exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
      have hsq_eq : (W m * Real.sqrt (W m / (m : ℝ))) ^ 2 = (W m) ^ 3 / (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) hm_pos.le)]; ring
      have hlb_sq : ((m : ℝ) ^ ((5 : ℝ) / 8)) ^ 2 ≤ (W m) ^ 3 / (m : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
          show (5 : ℝ) / 8 * (2 : ℕ) = 5 / 4 by norm_num, le_div_iff₀ hm_pos]
        have hp3 : ((m : ℝ) ^ ((3 : ℝ) / 4)) ^ 3 ≤ (W m) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hWlb 3
        have hp_eq : (m : ℝ) ^ ((5 : ℝ) / 4) * (m : ℝ) = ((m : ℝ) ^ ((3 : ℝ) / 4)) ^ 3 := by
          rw [← Real.rpow_add_one hm_pos.ne', ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
          congr 1; norm_num
        linarith
      rw [← hsq_eq] at hlb_sq
      exact le_of_sq_le_sq hlb_sq (by positivity)
    have hk_ge1 : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ k m :=
      (hW_sqrt_top.eventually_ge_atTop 1).mono fun m h => Nat.le_floor h
    have hW2_div_Nm : Filter.Tendsto (fun m : ℕ => (W m) ^ 2 / ((N m : ℝ) * (m : ℝ)))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun m => by positivity) ?_ hsqrt_Wm
      filter_upwards [Filter.eventually_ge_atTop 1, hW_pos_ev] with m hm hWm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hWp : 0 < W m := by linarith
      have hN_gt : W m * Real.sqrt (W m / (m : ℝ)) < (N m : ℝ) := by
        have := Nat.lt_floor_add_one (W m * Real.sqrt (W m / (m : ℝ)))
        have hNr : (N m : ℝ) = 2 * (k m : ℝ) + 1 := by dsimp [N]; push_cast; ring
        have : 0 ≤ (k m : ℝ) := Nat.cast_nonneg _
        linarith
      have hsr_pos : 0 < Real.sqrt (W m / (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      calc (W m) ^ 2 / ((N m : ℝ) * (m : ℝ))
          ≤ (W m) ^ 2 / ((W m * Real.sqrt (W m / (m : ℝ))) * (m : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hN_gt.le hm_pos.le)
        _ = (W m / (m : ℝ)) / Real.sqrt (W m / (m : ℝ)) := by
            field_simp [hWp.ne', hm_pos.ne', hsr_pos.ne']
        _ = Real.sqrt (W m / (m : ℝ)) := by
            rw [div_eq_iff hsr_pos.ne', Real.mul_self_sqrt (by positivity)]
    -- Eventual error bounds: choose ε' small enough for final ratio.
    let pFail (m : ℕ) : ℝ :=
      2 * (W m) ^ 2 / ((N m : ℝ) * (1 - 2 * δ m) ^ 2 * (η * Real.sqrt m) ^ 2) +
      (N m : ℝ) * (2 * (sys.K : ℝ) + 1) / W m
    have hpFail_lim : Filter.Tendsto pFail Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun m : ℕ => (2 / ((1 - 2 * δ m) ^ 2 * η ^ 2)) * ((W m) ^ 2 / ((N m : ℝ) * (m : ℝ))))
          Filter.atTop (nhds 0) := by
        have hcoeff : Filter.Tendsto (fun m : ℕ => 2 / ((1 - 2 * δ m) ^ 2 * η ^ 2))
            Filter.atTop (nhds (2 / η ^ 2)) := by
          refine tendsto_const_nhds.div ?_ (by positivity)
          have h1' : Filter.Tendsto (fun m : ℕ => (1 - 2 * δ m) ^ 2) Filter.atTop (nhds 1) := by
            have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hδ_lim.const_mul 2)).pow 2
            simpa using this
          have h2' := h1'.mul_const (η ^ 2)
          rwa [one_mul] at h2'
        have hm0 := hcoeff.mul hW2_div_Nm
        rwa [mul_zero] at hm0
      have h2 : Filter.Tendsto (fun m : ℕ => (2 * (sys.K : ℝ) + 1) * ((N m : ℝ) / W m))
          Filter.atTop (nhds 0) := by
        simpa using hN_div_W.const_mul (2 * (sys.K : ℝ) + 1)
      have hsum := h1.add h2; simp only [add_zero] at hsum
      refine hsum.congr' (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hsq : (η * Real.sqrt m) ^ 2 = η ^ 2 * (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le]
      dsimp only [pFail]
      rw [hsq]
      congr 1
      · simp only [div_eq_mul_inv, mul_inv]; ring
      · ring
    let Cprune : ℝ := ((sys.Qs.map FinPoset.n).sum : ℝ)
    have hprune_lim : Filter.Tendsto (fun m : ℕ => Cprune / (c₁ * Real.sqrt m)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop hc₁ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    let errTarget : ℝ := min ε 1 / 8
    have herrTarget_pos : 0 < errTarget := by positivity
    have hev_δ : ∀ᶠ m : ℕ in Filter.atTop, δ m < 1 / 16 :=
      hδ_lim.eventually (Iio_mem_nhds (by norm_num))
    have hev_ηW : ∀ᶠ m : ℕ in Filter.atTop, η * Real.sqrt m ≤ W m / 4 := by
      have hlim : Filter.Tendsto (fun m : ℕ => η * Real.sqrt m / W m) Filter.atTop (nhds 0) := by
        -- η √m / W m ≤ η √m / (m^(3/4)) = η / m^(1/4) → 0!
        have hup : Filter.Tendsto (fun m : ℕ => η * (m : ℝ) ^ (-(1 : ℝ) / 4)) Filter.atTop (nhds 0) := by
          simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
            tendsto_natCast_atTop_atTop |>.congr (fun m => by dsimp; congr 1; ring)).const_mul η
        refine squeeze_zero' (Filter.Eventually.of_forall fun m => by positivity) ?_ hup
        filter_upwards [Filter.eventually_ge_atTop 1, hW_pos_ev] with m hm hWm
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hWlb : (m : ℝ) ^ ((3 : ℝ) / 4) ≤ W m := by
          have hsq : ((m : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 ≤ (W m) ^ 2 := by
            rw [show (W m) ^ 2 = (m : ℝ) * (Real.sqrt m + max (e m) 0) from Real.sq_sqrt (by positivity),
              ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
              show (3 : ℝ) / 4 * (2 : ℕ) = 1 + 1 / 2 by norm_num,
              Real.rpow_add hm_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
            nlinarith [le_max_right (e m) 0]
          nlinarith [show 0 ≤ (m : ℝ) ^ ((3 : ℝ) / 4) by positivity, Real.sqrt_nonneg ((m : ℝ) * (Real.sqrt m + max (e m) 0))]
        calc η * Real.sqrt m / W m
            ≤ η * Real.sqrt m / (m : ℝ) ^ ((3 : ℝ) / 4) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hWlb
          _ = η * (m : ℝ) ^ (-(1 : ℝ) / 4) := by
              rw [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub hm_pos]; congr 2; norm_num
      filter_upwards [hW_pos_ev, hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with m hWm hl
      have := (div_lt_iff₀ (by linarith : 0 < W m)).mp hl
      linarith
    have hev_pFail : ∀ᶠ m : ℕ in Filter.atTop, pFail m ≤ errTarget / (sys.r + 1) :=
      (hpFail_lim.eventually (Iio_mem_nhds (by positivity))).mono fun _ h => h.le
    have hev_bad : ∀ᶠ m : ℕ in Filter.atTop, max (e m) 0 / (δ m * W m) ≤ errTarget / (sys.L + 1) :=
      (hbad_prob_lim.eventually (Iio_mem_nhds (by positivity))).mono fun _ h => h.le
    have hev_Lδ : ∀ᶠ m : ℕ in Filter.atTop, 2 * (sys.L : ℝ) * δ m ≤ errTarget := by
      have : Filter.Tendsto (fun m : ℕ => 2 * (sys.L : ℝ) * δ m) Filter.atTop (nhds 0) := by
        simpa using hδ_lim.const_mul (2 * (sys.L : ℝ))
      exact (this.eventually (Iio_mem_nhds herrTarget_pos)).mono fun _ h => h.le
    have hev_prune : ∀ᶠ m : ℕ in Filter.atTop, Cprune / (c₁ * Real.sqrt m) ≤ errTarget :=
      (hprune_lim.eventually (Iio_mem_nhds herrTarget_pos)).mono fun _ h => h.le
    have hev_K : ∀ᶠ m : ℕ in Filter.atTop, (2 * (sys.K : ℝ) + 2) / (c₁ * Real.sqrt m) ≤ η / c₁ := by
      have : Filter.Tendsto (fun m : ℕ => (2 * (sys.K : ℝ) + 2) / (c₁ * Real.sqrt m))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.const_mul_atTop hc₁ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      exact (this.eventually (Iio_mem_nhds (by positivity))).mono fun _ h => h.le
    have hev_12δ : ∀ᶠ m : ℕ in Filter.atTop, 1 / (1 - 2 * δ m) ≤ 1 + ε / (4 * (sys.r + 1)) := by
      have hlim : Filter.Tendsto (fun m : ℕ => 1 / (1 - 2 * δ m)) Filter.atTop (nhds 1) := by
        have hd : Filter.Tendsto (fun m : ℕ => 1 - 2 * δ m) Filter.atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ_lim.const_mul 2)
        have hq : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (1 - 2 * δ m)) Filter.atTop (nhds (1 / 1)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div hd one_ne_zero
        rwa [div_one] at hq
      exact (hlim.eventually (Iio_mem_nhds (by have := div_pos hε (show 0 < 4 * (sys.r + 1) by positivity); linarith : (1 : ℝ) < 1 + ε / (4 * (sys.r + 1))))).mono
        fun _ h => h.le
    -- Main asymptotic inequality for every sufficiently large `m`!
    filter_upwards [Filter.eventually_ge_atTop 1, hwin, hW_pos_ev, hk_ge1, hev_δ, hev_ηW,
      hev_pFail, hev_bad, hev_Lδ, hev_prune, hev_K, hev_12δ, he_summ] with
      m hm ⟨hab, hbm, hD_lo, _⟩ hWm hkm hδm hηW hpF hbadP hLδ hpr hKm h12δ hsumm_sp_ev
    let D : ℝ := ((b m - a m + 1 : ℕ) : ℝ)
    have hD_pos : 0 < D := by positivity
    let Tm : ℝ := maxLubellInInterval m sys.Qs (a m) (b m)
    have hTm_nn : 0 ≤ Tm := maxLubellInInterval_nonneg m sys.Qs sys.Qs_pos (a m) (b m)
    let u (ω : MarkedData m sys.K) (j : ℕ) : ℝ :=
      (∑ σ : Equiv.Perm (Fin m), (ω.h (prefixSet σ j) : ℝ)) / (m.factorial : ℝ)
    let spread (ω : MarkedData m sys.K) : ℝ :=
      (∑ σ : Equiv.Perm (Fin m), |(ω.h (prefixSet σ (a m)) : ℝ) - u ω (a m)|) / (m.factorial : ℝ) +
      (u ω (a m) - u ω (b m))
    let isGood (ω : MarkedData m sys.K) : Prop :=
      sys.law m ω ≠ 0 ∧ spread ω ≤ δ m * W m
    have hWp : 0 < W m := by linarith
    have h12δ_pos : 0 < 1 - 2 * δ m := by linarith
    letI : Fact (0 < W m) := ⟨hWp⟩
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    -- Per-realization slicing inequality on every good `ω`.
    have hgood_ineq : ∀ ω : MarkedData m sys.K, isGood ω →
        let rtot : ℝ := ∑ j ∈ Finset.Icc (a m) (b m),
          (∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((ω.M x).card : ℝ)) /
          (Nat.choose m j : ℝ)
        (rtot - Cprune - 2 * (sys.L : ℝ) * δ m * D) * (1 - pFail m) ≤
        ((u ω (a m) - u ω (b m)) / (1 - 2 * δ m) + 2 * η * Real.sqrt m + 2 * (sys.K : ℝ) + 2) * Tm := by
      intro ω ⟨hω_ne, hω_sp⟩ rtot
      -- 1. Prune ω.points simultaneously for all Q ∈ sys.Qs.
      let S : Finset (Finset (Fin m) × ℤ) :=
        Finset.univ.biUnion (fun x => (ω.M x).image (fun s => (x, ω.h x + s)))
      have hS_mem : ∀ p : Finset (Fin m) × ℤ, p ∈ S ↔ ω.points p := by
        intro p
        simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, MarkedData.points]
        constructor
        · rintro ⟨x, s, hs, rfl⟩; simpa using hs
        · intro hm; exact ⟨p.1, p.2 - ω.h p.1, hm, by ext <;> simp⟩
      have hS_free : ∀ Q ∈ sys.Qs, ¬ HasWeakCopyRel Q.lt prodLt (fun p => p ∈ S) := by
        intro Q hQ ⟨f, hinj, hmem, hlt⟩
        exact sys.avoids_as m ω hω_ne Q hQ ⟨f, hinj, fun a => (hS_mem _).mp (hmem a), hlt⟩
      obtain ⟨S', comp, hS'S, hdiff_card, hcomp_ne, hcomp_conn, hcomp_closed, hcomp_abs⟩ :=
        prune_list_components sys.Qs sys.Qs_pos prodLt S hS_free
      let M' (x : Finset (Fin m)) : Finset ℤ := (ω.M x).filter (fun s => (x, ω.h x + s) ∈ S')
      have hM'_sub : ∀ x, M' x ⊆ ω.M x := fun x => Finset.filter_subset _ _
      have hM'_bound : ∀ x, ∀ s ∈ M' x, |s| ≤ (sys.K : ℤ) := fun x s hs => ω.M_bound x s (hM'_sub x hs)
      have hM'_card_le : ∀ x, ((M' x).card : ℝ) ≤ (sys.L : ℝ) := fun x => by
        exact_mod_cast (Finset.card_le_card (hM'_sub x)).trans (sys.card_M_le m ω hω_ne x)
      have hS'_iff : ∀ p : Finset (Fin m) × ℤ, p ∈ S' ↔ (p.2 - ω.h p.1) ∈ M' p.1 := by
        intro p; simp only [M', Finset.mem_filter, Prod.mk.eta, add_sub_cancel]
        exact ⟨fun hp => ⟨(hS_mem p).mp (hS'S hp), hp⟩, And.right⟩
      -- Pruning loses at most Cprune in total Lubell mass!
      have hpruned_loss : rtot - Cprune ≤
          ∑ j ∈ Finset.Icc (a m) (b m),
            (∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((M' x).card : ℝ)) /
            (Nat.choose m j : ℝ) := by
        have hloss_eq : rtot - ∑ j ∈ Finset.Icc (a m) (b m),
            (∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((M' x).card : ℝ)) /
            (Nat.choose m j : ℝ) ≤ (S \ S').card := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ j ∈ Finset.Icc (a m) (b m),
                ((∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((ω.M x).card : ℝ)) / (Nat.choose m j : ℝ) -
                 (∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((M' x).card : ℝ)) / (Nat.choose m j : ℝ))
              = ∑ j ∈ Finset.Icc (a m) (b m),
                  (∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
                    (((ω.M x \ M' x).card : ℕ) : ℝ)) / (Nat.choose m j : ℝ) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [← sub_div, ← Finset.sum_sub_distrib]; congr 1
                refine Finset.sum_congr rfl (fun x _ => ?_)
                have := Finset.card_sdiff_add_card_eq_card (hM'_sub x)
                have : ((ω.M x).card : ℝ) - ((M' x).card : ℝ) = ((ω.M x \ M' x).card : ℝ) := by
                  rw [← this]; push_cast; ring
                exact this
            _ ≤ ∑ j ∈ Finset.Icc (a m) (b m),
                  ∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
                    (((ω.M x \ M' x).card : ℕ) : ℝ) := by
                refine Finset.sum_le_sum (fun j hj => ?_)
                have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2.trans hbm
                have hc_ge1 : (1 : ℝ) ≤ Nat.choose m j := by exact_mod_cast Nat.choose_pos hjm
                exact div_le_self (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hc_ge1
            _ ≤ ((Finset.univ.biUnion (fun x => (ω.M x \ M' x).image (fun s => (x, ω.h x + s)))).card : ℝ) := by
                have hcard_eq : (Finset.univ.biUnion (fun x => (ω.M x \ M' x).image (fun s => (x, ω.h x + s)))).card =
                    ∑ x : Finset (Fin m), (ω.M x \ M' x).card := by
                  rw [Finset.card_biUnion]
                  · refine Finset.sum_congr rfl (fun x _ => Finset.card_image_of_injective _ (fun _ _ h => by
                      have := congrArg Prod.snd h; omega))
                  · intro x _ y _ hxy; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
                    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
                    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
                    exact hxy (congrArg Prod.fst h2).symm
                rw [hcard_eq, Nat.cast_sum]
                have hsub : (Finset.Icc (a m) (b m)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin m))) ⊆
                    Finset.univ := Finset.subset_univ _
                have hbi : ∑ j ∈ Finset.Icc (a m) (b m),
                    ∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((ω.M x \ M' x).card : ℝ) =
                    ∑ x ∈ (Finset.Icc (a m) (b m)).biUnion (fun j => Finset.powersetCard j Finset.univ),
                      ((ω.M x \ M' x).card : ℝ) := by
                  symm; refine Finset.sum_biUnion (fun j₁ _ j₂ _ hne => ?_)
                  change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
                  exact hne ((Finset.mem_powersetCard.mp hx1).2.symm.trans (Finset.mem_powersetCard.mp hx2).2)
                rw [hbi]
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
            _ ≤ ((S \ S').card : ℝ) := by
                exact_mod_cast Finset.card_le_card (fun p hp => by
                  obtain ⟨x, _, hpx⟩ := Finset.mem_biUnion.mp hp
                  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hpx
                  obtain ⟨hsM, hsM'⟩ := Finset.mem_sdiff.mp hs
                  exact Finset.mem_sdiff.mpr ⟨(hS_mem _).mpr (by simpa [MarkedData.points] using hsM),
                    fun hS'm => hsM' (Finset.mem_filter.mpr ⟨hsM, hS'm⟩)⟩)
        have hCp : ((S \ S').card : ℝ) ≤ Cprune := by
          dsimp [Cprune]; exact_mod_cast hdiff_card
        linarith
      -- 2. For each rank j ∈ [a m, b m], construct median θ_j ∈ (-W/4, W/4).
      let g (j : ℕ) (σ : Equiv.Perm (Fin m)) : ℝ := (ω.h (prefixSet σ j) : ℝ) - u ω (a m)
      have hg_mean : ∀ j ∈ Finset.Icc (a m) (b m),
          (∑ σ : Equiv.Perm (Fin m), |g j σ|) / (m.factorial : ℝ) ≤ δ m * W m := by
        intro j hj
        have ⟨haj, hjb⟩ := Finset.mem_Icc.mp hj
        have hpw : ∀ σ : Equiv.Perm (Fin m),
            |g j σ| ≤ |(ω.h (prefixSet σ (a m)) : ℝ) - u ω (a m)| +
              ((ω.h (prefixSet σ (a m)) : ℝ) - (ω.h (prefixSet σ (b m)) : ℝ)) := by
          intro σ
          have hs1 : prefixSet σ (a m) ⊆ prefixSet σ j := fun y hy => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_lt_of_le (Finset.mem_filter.mp hi).2 haj⟩, rfl⟩
          have hs2 : prefixSet σ j ⊆ prefixSet σ (b m) := fun y hy => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hjb⟩, rfl⟩
          have h1 : (ω.h (prefixSet σ j) : ℝ) ≤ (ω.h (prefixSet σ (a m)) : ℝ) := by
            exact_mod_cast ω.h_anti _ _ hs1
          have h2 : (ω.h (prefixSet σ (b m)) : ℝ) ≤ (ω.h (prefixSet σ j) : ℝ) := by
            exact_mod_cast ω.h_anti _ _ hs2
          dsimp [g]; rw [abs_le]
          constructor <;> linarith [neg_abs_le ((ω.h (prefixSet σ (a m)) : ℝ) - u ω (a m)),
            le_abs_self ((ω.h (prefixSet σ (a m)) : ℝ) - u ω (a m))]
        calc (∑ σ, |g j σ|) / (m.factorial : ℝ)
            ≤ (∑ σ, (|(ω.h (prefixSet σ (a m)) : ℝ) - u ω (a m)| +
                ((ω.h (prefixSet σ (a m)) : ℝ) - (ω.h (prefixSet σ (b m)) : ℝ)))) / (m.factorial : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _ => hpw σ)) hfac_pos.le
          _ = spread ω := by
              dsimp [spread, u]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_div, sub_div]
          _ ≤ δ m * W m := hω_sp
      have hbad_j : ∀ j ∈ Finset.Icc (a m) (b m),
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => W m / 2 < |g j σ|)).card : ℝ) /
          (m.factorial : ℝ) ≤ 2 * δ m := by
        intro j hj
        have hmk : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => W m / 2 < |g j σ|)).card : ℝ) * (W m / 2) ≤
            ∑ σ : Equiv.Perm (Fin m), |g j σ| := by
          calc _ = ∑ _σ ∈ Finset.univ.filter (fun σ => W m / 2 < |g j σ|), W m / 2 := by simp
            _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ => W m / 2 < |g j σ|), |g j σ| :=
                Finset.sum_le_sum (fun σ hσ => (Finset.mem_filter.mp hσ).2.le)
            _ ≤ ∑ σ, |g j σ| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
        have := hg_mean j hj
        have h1 : ((Finset.univ.filter (fun σ => W m / 2 < |g j σ|)).card : ℝ) / (m.factorial : ℝ) * (W m / 2) ≤ δ m * W m := by
          calc _ = (((Finset.univ.filter (fun σ => W m / 2 < |g j σ|)).card : ℝ) * (W m / 2)) / (m.factorial : ℝ) := by ring
            _ ≤ (∑ σ, |g j σ|) / (m.factorial : ℝ) := div_le_div_of_nonneg_right hmk hfac_pos.le
            _ ≤ δ m * W m := this
        nlinarith
      have hθ_ex : ∀ j ∈ Finset.Icc (a m) (b m),
          ∃ θ ∈ Set.Ioo (-W m / 4) (W m / 4), mixCDF (W m) (g j) θ = 1 / 2 :=
        fun j hj => exists_unique_mixCDF_median hWp (hδ_pos m).le hδm (g j) (hg_mean j hj)
      let θ (j : ℕ) : ℝ := if hj : j ∈ Finset.Icc (a m) (b m) then Classical.choose (hθ_ex j hj) else 0
      have hθ_mem : ∀ j ∈ Finset.Icc (a m) (b m), θ j ∈ Set.Ioo (-W m / 4) (W m / 4) := fun j hj => by
        dsimp [θ]; simp only [hj, ↓reduceDIte]; exact (Classical.choose_spec (hθ_ex j hj)).1
      have hθ_eq : ∀ j ∈ Finset.Icc (a m) (b m), mixCDF (W m) (g j) (θ j) = 1 / 2 := fun j hj => by
        dsimp [θ]; simp only [hj, ↓reduceDIte]; exact (Classical.choose_spec (hθ_ex j hj)).2
      -- Monotonicity of θ_j on [a m, b m] and shift bound (9).
      have hθ_anti : ∀ j₁ ∈ Finset.Icc (a m) (b m), ∀ j₂ ∈ Finset.Icc (a m) (b m),
          j₁ ≤ j₂ → θ j₂ ≤ θ j₁ := by
        intro j₁ hj₁ j₂ hj₂ h12
        by_contra hlt; push Not at hlt
        have hcdf_ge : ∀ t, mixCDF (W m) (g j₁) t ≤ mixCDF (W m) (g j₂) t := fun t => by
          apply div_le_div_of_nonneg_right _ hfac_pos.le
          refine Finset.sum_le_sum (fun σ _ => unifCDF_mono hWp ?_)
          have hs : prefixSet σ j₁ ⊆ prefixSet σ j₂ := fun y hy => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_lt_of_le (Finset.mem_filter.mp hi).2 h12⟩, rfl⟩
          have : (ω.h (prefixSet σ j₂) : ℝ) ≤ (ω.h (prefixSet σ j₁) : ℝ) := by exact_mod_cast ω.h_anti _ _ hs
          dsimp [g]; linarith
        have hstep := mixCDF_sub_ge_on_half hWp (g j₁) (hbad_j j₁ hj₁)
          (s := θ j₁) (t := θ j₂)
          (by linarith [(hθ_mem j₁ hj₁).1]) (by linarith [(hθ_mem j₂ hj₂).2]) hlt.le
        have hpos_rhs : 0 < ((1 - 2 * δ m) / (2 * W m)) * (θ j₂ - θ j₁) := by positivity
        have hle_0 : mixCDF (W m) (g j₂) (θ j₂) - mixCDF (W m) (g j₁) (θ j₁) = 0 := by
          rw [hθ_eq j₁ hj₁, hθ_eq j₂ hj₂, sub_self]
        linarith [hcdf_ge (θ j₂)]
      have hθ_shift : θ (a m) - θ (b m) ≤ (u ω (a m) - u ω (b m)) / (1 - 2 * δ m) := by
        have ha_mem : a m ∈ Finset.Icc (a m) (b m) := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
        have hb_mem : b m ∈ Finset.Icc (a m) (b m) := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
        have hle_θ : θ (b m) ≤ θ (a m) := hθ_anti (a m) ha_mem (b m) hb_mem hab
        have hlow := mixCDF_sub_ge_on_half hWp (g (a m)) (hbad_j (a m) ha_mem)
          (s := θ (b m)) (t := θ (a m))
          (by linarith [(hθ_mem (b m) hb_mem).1]) (by linarith [(hθ_mem (a m) ha_mem).2]) hle_θ
        have hdiff_cdf : mixCDF (W m) (g (b m)) (θ (b m)) - mixCDF (W m) (g (a m)) (θ (b m)) ≤
            (u ω (a m) - u ω (b m)) / (2 * W m) := by
          rw [mixCDF, mixCDF, ← sub_div, ← Finset.sum_sub_distrib]
          calc (∑ σ, (unifCDF (W m) (θ (b m) - g (b m) σ) - unifCDF (W m) (θ (b m) - g (a m) σ))) / (m.factorial : ℝ)
              ≤ (∑ σ, ((ω.h (prefixSet σ (a m)) : ℝ) - (ω.h (prefixSet σ (b m)) : ℝ)) / (2 * W m)) / (m.factorial : ℝ) := by
                apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) hfac_pos.le
                have hlip := unifCDF_lipschitz hWp (θ (b m) - g (a m) σ) (θ (b m) - g (b m) σ)
                have hs : prefixSet σ (a m) ⊆ prefixSet σ (b m) := fun y hy => by
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
                  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩, rfl⟩
                have hdiff_nn : 0 ≤ (ω.h (prefixSet σ (a m)) : ℝ) - (ω.h (prefixSet σ (b m)) : ℝ) :=
                  sub_nonneg.mpr (by exact_mod_cast ω.h_anti _ _ hs)
                have habs_eq : |(θ (b m) - g (b m) σ) - (θ (b m) - g (a m) σ)| =
                    (ω.h (prefixSet σ (a m)) : ℝ) - (ω.h (prefixSet σ (b m)) : ℝ) := by
                  have : (θ (b m) - g (b m) σ) - (θ (b m) - g (a m) σ) =
                      (ω.h (prefixSet σ (a m)) : ℝ) - (ω.h (prefixSet σ (b m)) : ℝ) := by dsimp [g]; ring
                  rw [this, abs_of_nonneg hdiff_nn]
                rw [habs_eq] at hlip
                exact (le_abs_self _).trans hlip
            _ = (u ω (a m) - u ω (b m)) / (2 * W m) := by
                rw [← Finset.sum_div, Finset.sum_sub_distrib, div_right_comm]
                dsimp only [u]
                rw [← sub_div]
        rw [hθ_eq (a m) ha_mem] at hlow
        rw [hθ_eq (b m) hb_mem] at hdiff_cdf
        have hcomb : ((1 - 2 * δ m) / (2 * W m)) * (θ (a m) - θ (b m)) ≤
            (u ω (a m) - u ω (b m)) / (2 * W m) := by linarith only [hlow, hdiff_cdf]
        rw [le_div_iff₀ h12δ_pos]
        have h2W_ne : 2 * W m ≠ 0 := by linarith only [hWp]
        have hmul := mul_le_mul_of_nonneg_right hcomb (by linarith only [hWp] : 0 ≤ 2 * W m)
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ h2W_ne, div_mul_cancel₀ _ h2W_ne] at hmul
        rw [mul_comm]
        exact hmul
      -- 3. Bound the layer count for every realization (σ, u).
      let loLayer : ℤ := ⌈θ (b m) - η * Real.sqrt m - (sys.K : ℝ) - 1⌉
      let hiLayer : ℤ := ⌊θ (a m) + η * Real.sqrt m + (sys.K : ℝ)⌋
      let Layers : Finset ℤ := Finset.Icc loLayer hiLayer
      have hLayers_card : (Layers.card : ℝ) ≤
          (u ω (a m) - u ω (b m)) / (1 - 2 * δ m) + 2 * η * Real.sqrt m + 2 * (sys.K : ℝ) + 2 := by
        by_cases hle_lh : loLayer ≤ hiLayer
        · have hcard_eq : (Layers.card : ℝ) = ((hiLayer - loLayer : ℤ) : ℝ) + 1 := by
            have hc : Layers.card = (hiLayer + 1 - loLayer).toNat := Int.card_Icc loLayer hiLayer
            rw [hc]
            have hnn : 0 ≤ hiLayer + 1 - loLayer := by omega
            have hcast : ((hiLayer + 1 - loLayer).toNat : ℝ) = ((hiLayer + 1 - loLayer : ℤ) : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg hnn
            rw [hcast]; push_cast; ring
          rw [hcard_eq]
          have h1 : (hiLayer : ℝ) ≤ θ (a m) + η * Real.sqrt m + (sys.K : ℝ) := Int.floor_le _
          have h2 : θ (b m) - η * Real.sqrt m - (sys.K : ℝ) - 1 ≤ (loLayer : ℝ) := Int.le_ceil _
          have hsh : θ (a m) - θ (b m) ≤ (u ω (a m) - u ω (b m)) / (1 - 2 * δ m) := hθ_shift
          have hcast_sub : ((hiLayer - loLayer : ℤ) : ℝ) = (hiLayer : ℝ) - (loLayer : ℝ) := by push_cast; rfl
          rw [hcast_sub]
          linarith only [h1, h2, hsh]
        · have hcard0 : Layers.card = 0 := by
            dsimp [Layers]; rw [Finset.card_eq_zero, Finset.Icc_eq_empty_iff]; exact hle_lh
          rw [hcard0, Nat.cast_zero]
          have hnn : 0 ≤ u ω (a m) - u ω (b m) := by
            dsimp [u]; rw [← sub_div, ← Finset.sum_sub_distrib]
            refine div_nonneg (Finset.sum_nonneg fun σ _ => sub_nonneg.mpr ?_) hfac_pos.le
            exact_mod_cast ω.h_anti _ _ (fun y hy => by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩, rfl⟩)
          positivity
      -- 4. Sum per-vertex retained mark lower bound over all x with a m ≤ x.card ≤ b m!
      -- Define tie-free median index `idx σ uv x` and good event `Gx x σ uv`.
      let ua : ℝ := u ω (a m)
      let Hx (x : Finset (Fin m)) (σ : Fin (N m) → Equiv.Perm (Fin m)) (uv : Fin (N m) → ℝ) : Fin (N m) → ℝ :=
        shiftedVec (fun σi => (ω.h (x.image σi) : ℝ) - ua) σ uv
      let Gxi (x : Finset (Fin m)) (i : Fin (N m)) (σ : Fin (N m) → Equiv.Perm (Fin m)) (u : Fin (N m) → ℝ) : Prop :=
        let y : Fin (2 * k m) → ℝ := (Hx x σ u) ∘ i.succAbove
        Hx x σ u i ∈ Set.Icc (θ x.card - η * Real.sqrt m) (θ x.card + η * Real.sqrt m) ∧
        kthLo hkm y < Hx x σ u i ∧ Hx x σ u i < kthHi hkm y ∧
        ∀ r : Fin (2 * k m), 2 * (sys.K : ℝ) + 1 < |y r - Hx x σ u i|
      let Gx (x : Finset (Fin m)) (σ : Fin (N m) → Equiv.Perm (Fin m)) (u : Fin (N m) → ℝ) : Prop :=
        ∃ i : Fin (N m), Gxi x i σ u
      let notie (σ : Fin (N m) → Equiv.Perm (Fin m)) (u : Fin (N m) → ℝ) : Prop :=
        ∀ x ∈ (Finset.Icc (a m) (b m)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin m))),
          Function.Injective (Hx x σ u)
      -- For fixed rank j, show `Gxi x i` are pairwise disjoint across i when `notie`, and P(Gx x) ≥ 1 - pFail m!
      let rkSet : Finset (Finset (Fin m)) :=
        (Finset.Icc (a m) (b m)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin m)))
      have hGxi_med : ∀ x (i : Fin (N m)) σ u, Gxi x i σ u →
          isMedianIdx (k m) (Hx x σ u) i ∧
          (Finset.univ.filter (fun j => Hx x σ u j < Hx x σ u i)).card = k m ∧
          (Finset.univ.filter (fun j => Hx x σ u i < Hx x σ u j)).card = k m ∧
          (∀ j : Fin (N m), j ≠ i → 2 * (sys.K : ℝ) + 1 < |Hx x σ u j - Hx x σ u i|) := by
        intro x i σ u ⟨_, hlo, hhi, hiso⟩
        have hlt_card : (Finset.univ.filter (fun j => Hx x σ u j < Hx x σ u i)).card = k m := by
          let y := (Hx x σ u) ∘ i.succAbove
          have hlo_lt : kthLo hkm y < Hx x σ u i := hlo
          have hhi_gt : Hx x σ u i < kthHi hkm y := hhi
          have hne_att : ((Finset.powersetCard (k m) (Finset.univ : Finset (Fin (2 * k m)))).attach).Nonempty :=
            (Finset.powersetCard_nonempty.mpr (by simp; omega)).attach
          have hS1_ne : ∀ S : {S // S ∈ Finset.powersetCard (k m) (Finset.univ : Finset (Fin (2 * k m)))},
              S.val.Nonempty := fun S => Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.property).2]; omega)
          obtain ⟨S1, _, hS1⟩ := Finset.exists_mem_eq_inf' hne_att (fun S => S.val.sup' (hS1_ne S) y)
          obtain ⟨S2, _, hS2⟩ := Finset.exists_mem_eq_sup' hne_att (fun S => S.val.inf' (hS1_ne S) y)
          have hS1_lt : ∀ r ∈ S1.val, y r < Hx x σ u i := fun r hr => by
            have h1 : y r ≤ S1.val.sup' (hS1_ne S1) y := Finset.le_sup' y hr
            have h2 : S1.val.sup' (hS1_ne S1) y < Hx x σ u i := by rw [← hS1]; exact hlo_lt
            linarith
          have hS2_gt : ∀ r ∈ S2.val, Hx x σ u i < y r := fun r hr => by
            have h1 : S2.val.inf' (hS1_ne S2) y ≤ y r := Finset.inf'_le y hr
            have h2 : Hx x σ u i < S2.val.inf' (hS1_ne S2) y := by rw [← hS2]; exact hhi_gt
            linarith
          have hdisj12 : Disjoint S1.val S2.val := Finset.disjoint_left.mpr fun r h1 h2 => by
            linarith [hS1_lt r h1, hS2_gt r h2]
          have hS1_c : S1.val.card = k m := (Finset.mem_powersetCard.mp S1.property).2
          have hS2_c : S2.val.card = k m := (Finset.mem_powersetCard.mp S2.property).2
          have hcov12 : S1.val ∪ S2.val = Finset.univ := by
            apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            rw [Finset.card_union_of_disjoint hdisj12, hS1_c, hS2_c]; simp; omega
          have heq_lt : Finset.univ.filter (fun j => Hx x σ u j < Hx x σ u i) = S1.val.image i.succAbove := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hlt
              have hne : j ≠ i := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
              obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
              have hr : r ∈ S1.val ∪ S2.val := hcov12.symm ▸ Finset.mem_univ r
              rcases Finset.mem_union.mp hr with h1 | h2
              · exact ⟨r, h1, rfl⟩
              · have := hS2_gt r h2; change Hx x σ u i < Hx x σ u (i.succAbove r) at this; linarith
            · rintro ⟨r, hr, rfl⟩; exact hS1_lt r hr
          rw [heq_lt, Finset.card_image_of_injective _ Fin.succAbove_right_injective, hS1_c]
        have hgt_card : (Finset.univ.filter (fun j => Hx x σ u i < Hx x σ u j)).card = k m := by
          let y := (Hx x σ u) ∘ i.succAbove
          have hne_att : ((Finset.powersetCard (k m) (Finset.univ : Finset (Fin (2 * k m)))).attach).Nonempty :=
            (Finset.powersetCard_nonempty.mpr (by simp; omega)).attach
          have hS_ne : ∀ S : {S // S ∈ Finset.powersetCard (k m) (Finset.univ : Finset (Fin (2 * k m)))},
              S.val.Nonempty := fun S => Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.property).2]; omega)
          obtain ⟨S1, _, hS1⟩ := Finset.exists_mem_eq_inf' hne_att (fun S => S.val.sup' (hS_ne S) y)
          obtain ⟨S2, _, hS2⟩ := Finset.exists_mem_eq_sup' hne_att (fun S => S.val.inf' (hS_ne S) y)
          have hS1_lt : ∀ r ∈ S1.val, y r < Hx x σ u i := fun r hr => by
            have h1 : y r ≤ S1.val.sup' (hS_ne S1) y := Finset.le_sup' y hr
            have h2 : S1.val.sup' (hS_ne S1) y < Hx x σ u i := by rw [← hS1]; exact hlo
            linarith
          have hS2_gt : ∀ r ∈ S2.val, Hx x σ u i < y r := fun r hr => by
            have h1 : S2.val.inf' (hS_ne S2) y ≤ y r := Finset.inf'_le y hr
            have h2 : Hx x σ u i < S2.val.inf' (hS_ne S2) y := by rw [← hS2]; exact hhi
            linarith
          have hdisj12 : Disjoint S1.val S2.val := Finset.disjoint_left.mpr fun r h1 h2 => by
            linarith [hS1_lt r h1, hS2_gt r h2]
          have hS1_c : S1.val.card = k m := (Finset.mem_powersetCard.mp S1.property).2
          have hS2_c : S2.val.card = k m := (Finset.mem_powersetCard.mp S2.property).2
          have hcov12 : S1.val ∪ S2.val = Finset.univ := by
            apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            rw [Finset.card_union_of_disjoint hdisj12, hS1_c, hS2_c]; simp; omega
          have heq_gt : Finset.univ.filter (fun j => Hx x σ u i < Hx x σ u j) = S2.val.image i.succAbove := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hgt
              have hne : j ≠ i := fun e => by rw [e] at hgt; exact lt_irrefl _ hgt
              obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
              have hr : r ∈ S1.val ∪ S2.val := hcov12.symm ▸ Finset.mem_univ r
              rcases Finset.mem_union.mp hr with h1 | h2
              · have := hS1_lt r h1; change Hx x σ u (i.succAbove r) < Hx x σ u i at this; linarith
              · exact ⟨r, h2, rfl⟩
            · rintro ⟨r, hr, rfl⟩; exact hS2_gt r hr
          rw [heq_gt, Finset.card_image_of_injective _ Fin.succAbove_right_injective, hS2_c]
        refine ⟨⟨hlt_card.le, hgt_card.le⟩, hlt_card, hgt_card, fun j hne => ?_⟩
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
        exact hiso r
      have hGxi_disj : ∀ x i₁ i₂ σ u, i₁ ≠ i₂ → Gxi x i₁ σ u → Gxi x i₂ σ u → False := by
        intro x i₁ i₂ σ u hne h1 h2
        have m1 := hGxi_med x i₁ σ u h1
        have m2 := hGxi_med x i₂ σ u h2
        have hlt_or : Hx x σ u i₁ < Hx x σ u i₂ ∨ Hx x σ u i₂ < Hx x σ u i₁ := by
          have hfar := m1.2.2.2 i₂ hne.symm
          rcases lt_abs.mp hfar with hp | hn
          · left; linarith
          · right; linarith
        rcases hlt_or with hlt | hgt
        · have hsub : insert i₁ (Finset.univ.filter (fun j => Hx x σ u j < Hx x σ u i₁)) ⊆
              Finset.univ.filter (fun j => Hx x σ u j < Hx x σ u i₂) := fun j hj => by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rcases hj with rfl | hj
            · exact hlt
            · exact lt_trans hj hlt
          have hnot : i₁ ∉ Finset.univ.filter (fun j => Hx x σ u j < Hx x σ u i₁) := by simp
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot, m1.2.1, m2.2.1] at hc; omega
        · have hsub : insert i₂ (Finset.univ.filter (fun j => Hx x σ u j < Hx x σ u i₂)) ⊆
              Finset.univ.filter (fun j => Hx x σ u j < Hx x σ u i₁) := fun j hj => by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rcases hj with rfl | hj
            · exact hgt
            · exact lt_trans hj hgt
          have hnot : i₂ ∉ Finset.univ.filter (fun j => Hx x σ u j < Hx x σ u i₂) := by simp
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot, m1.2.1, m2.2.1] at hc; omega
      -- Per-vertex expected mark lower bound and probability lower bound!
      let mkOf (x : Finset (Fin m)) (σi : Equiv.Perm (Fin m)) : ℝ := ((M' (x.image σi)).card : ℝ)
      let rx (x : Finset (Fin m)) : ℝ := (∑ σi : Equiv.Perm (Fin m), mkOf x σi) / (m.factorial : ℝ)
      have hprob_Gx : ∀ x ∈ rkSet,
          1 - pFail m ≤ ∑ i : Fin (N m), probPair m (N m) (W m) (Gxi x i) := by
        intro x hx
        have hj_mem : x.card ∈ Finset.Icc (a m) (b m) := by
          obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
          rw [(Finset.mem_powersetCard.mp hxj).2]; exact hj
        let gx (σi : Equiv.Perm (Fin m)) : ℝ := (ω.h (x.image σi) : ℝ) - u ω (a m)
        have hbad_x : ((Finset.univ.filter (fun σi : Equiv.Perm (Fin m) => W m / 2 < |gx σi|)).card : ℝ) /
            (m.factorial : ℝ) ≤ 2 * δ m := by
          have heq_s := sum_perm_image_eq_sum_prefixSet x rfl (fun S => if W m / 2 < |(ω.h S : ℝ) - u ω (a m)| then (1 : ℝ) else 0)
          simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at heq_s
          rw [show ((Finset.univ.filter (fun σi : Equiv.Perm (Fin m) => W m / 2 < |gx σi|)).card : ℝ) =
              ((Finset.univ.filter (fun σi : Equiv.Perm (Fin m) => W m / 2 < |g x.card σi|)).card : ℝ) from heq_s]
          exact hbad_j x.card hj_mem
        have hcdf_eq : ∀ t, mixCDF (W m) gx t = mixCDF (W m) (g x.card) t := fun t => by
          rw [mixCDF, mixCDF]; congr 1
          exact sum_perm_image_eq_sum_prefixSet x rfl (fun S => unifCDF (W m) (t - ((ω.h S : ℝ) - u ω (a m))))
        -- Use `probPair_ties_eq_zero`, `probPair_isolation_fail_le`, `probPair_median_tolerance_fail_le`!
        have hties := probPair_ties_eq_zero m (N m) (W m) hWp gx
        have hiso_f := probPair_isolation_fail_le m (k m) hkm (W m) (2 * (sys.K : ℝ) + 1) hWp (by positivity) gx
        have htol_f := probPair_median_tolerance_fail_le m (k m) (W m) (δ m) (θ x.card) (η * Real.sqrt m)
          hWp (hδ_pos m).le (by linarith) (by positivity) gx hbad_x
          (by rw [hcdf_eq]; exact hθ_eq x.card hj_mem)
          (by linarith [(hθ_mem x.card hj_mem).1]) (by linarith [(hθ_mem x.card hj_mem).2])
        have hcompl : 1 ≤ probPair m (N m) (W m) (Gx x) +
            probPair m (N m) (W m) (fun σ u => ¬ Function.Injective (shiftedVec gx σ u)) +
            probPair m (N m) (W m) (fun σ u =>
              Function.Injective (shiftedVec gx σ u) ∧
              ∃ i : Fin (N m), isMedianIdx (k m) (shiftedVec gx σ u) i ∧
                (Finset.univ.filter (fun j => shiftedVec gx σ u j < shiftedVec gx σ u i)).card = k m ∧
                (Finset.univ.filter (fun j => shiftedVec gx σ u i < shiftedVec gx σ u j)).card = k m ∧
                ∃ j : Fin (N m), j ≠ i ∧ |shiftedVec gx σ u j - shiftedVec gx σ u i| ≤ 2 * (sys.K : ℝ) + 1) +
            probPair m (N m) (W m) (fun σ u =>
              ∃ i : Fin (N m), isMedianIdx (k m) (shiftedVec gx σ u) i ∧
                η * Real.sqrt m < |shiftedVec gx σ u i - θ x.card|) := by
          have h1 : ∀ σ : Fin (N m) → Equiv.Perm (Fin m),
              (1 : ℝ) ≤
                ((piUnifShift (N m) (W m)) {u | Gx x σ u}).toReal +
                ((piUnifShift (N m) (W m)) {u | ¬ Function.Injective (shiftedVec gx σ u)}).toReal +
                ((piUnifShift (N m) (W m)) {u |
                  Function.Injective (shiftedVec gx σ u) ∧
                  ∃ i : Fin (N m), isMedianIdx (k m) (shiftedVec gx σ u) i ∧
                    (Finset.univ.filter (fun j => shiftedVec gx σ u j < shiftedVec gx σ u i)).card = k m ∧
                    (Finset.univ.filter (fun j => shiftedVec gx σ u i < shiftedVec gx σ u j)).card = k m ∧
                    ∃ j : Fin (N m), j ≠ i ∧ |shiftedVec gx σ u j - shiftedVec gx σ u i| ≤ 2 * (sys.K : ℝ) + 1}).toReal +
                ((piUnifShift (N m) (W m)) {u |
                  ∃ i : Fin (N m), isMedianIdx (k m) (shiftedVec gx σ u) i ∧
                    η * Real.sqrt m < |shiftedVec gx σ u i - θ x.card|}).toReal := by
            intro σ
            have hcov : Set.univ ⊆
                {u | Gx x σ u} ∪ {u | ¬ Function.Injective (shiftedVec gx σ u)} ∪
                {u | Function.Injective (shiftedVec gx σ u) ∧
                  ∃ i : Fin (N m), isMedianIdx (k m) (shiftedVec gx σ u) i ∧
                    (Finset.univ.filter (fun j => shiftedVec gx σ u j < shiftedVec gx σ u i)).card = k m ∧
                    (Finset.univ.filter (fun j => shiftedVec gx σ u i < shiftedVec gx σ u j)).card = k m ∧
                    ∃ j : Fin (N m), j ≠ i ∧ |shiftedVec gx σ u j - shiftedVec gx σ u i| ≤ 2 * (sys.K : ℝ) + 1} ∪
                {u | ∃ i : Fin (N m), isMedianIdx (k m) (shiftedVec gx σ u) i ∧
                  η * Real.sqrt m < |shiftedVec gx σ u i - θ x.card|} := by
              intro u _
              by_cases hinj : Function.Injective (shiftedVec gx σ u)
              · obtain ⟨i₀, ⟨hm₀, hbl₀⟩, _⟩ := exists_unique_medianIdx (k m) (shiftedVec gx σ u) hinj
                have hab₀ : (Finset.univ.filter (fun j => shiftedVec gx σ u i₀ < shiftedVec gx σ u j)).card = k m := by
                  have h1 := Finset.card_filter_add_card_filter_not
                    (s := (Finset.univ : Finset (Fin (N m)))) (fun j => shiftedVec gx σ u j < shiftedVec gx σ u i₀)
                  have h2 := Finset.card_filter_add_card_filter_not
                    (s := Finset.univ.filter (fun j => ¬ shiftedVec gx σ u j < shiftedVec gx σ u i₀))
                    (fun j => shiftedVec gx σ u j = shiftedVec gx σ u i₀)
                  have he1 : (Finset.univ.filter (fun j => ¬ shiftedVec gx σ u j < shiftedVec gx σ u i₀)).filter
                      (fun j => shiftedVec gx σ u j = shiftedVec gx σ u i₀) = {i₀} := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                    exact ⟨fun h => hinj h.2, fun h => by subst h; exact ⟨lt_irrefl _, rfl⟩⟩
                  have he2 : (Finset.univ.filter (fun j => ¬ shiftedVec gx σ u j < shiftedVec gx σ u i₀)).filter
                      (fun j => ¬ shiftedVec gx σ u j = shiftedVec gx σ u i₀) =
                      Finset.univ.filter (fun j => shiftedVec gx σ u i₀ < shiftedVec gx σ u j) := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨fun ⟨a, b⟩ => lt_of_le_of_ne (le_of_not_gt a) (Ne.symm b),
                      fun h => ⟨not_lt.mpr h.le, h.ne'⟩⟩
                  rw [he1, he2, Finset.card_singleton] at h2
                  simp only [Finset.card_univ, Fintype.card_fin] at h1
                  rw [hbl₀] at h1
                  change k m + _ = 2 * k m + 1 at h1
                  omega
                by_cases htol : η * Real.sqrt m < |shiftedVec gx σ u i₀ - θ x.card|
                · right; exact ⟨i₀, hm₀, htol⟩
                · by_cases hiso_f : ∃ j : Fin (N m), j ≠ i₀ ∧ |shiftedVec gx σ u j - shiftedVec gx σ u i₀| ≤ 2 * (sys.K : ℝ) + 1
                  · left; right; exact ⟨hinj, i₀, hm₀, hbl₀, hab₀, hiso_f⟩
                  · left; left; left; refine ⟨i₀, ?_, ?_, ?_, ?_⟩
                    · push Not at htol; exact abs_le.mp htol |> fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩
                    · have ⟨hlo_le, _, _, _⟩ := median_between_kthLo_kthHi hkm (shiftedVec gx σ u) i₀ hm₀ hbl₀ hab₀
                      by_contra hge; push Not at hge
                      have heq : kthLo hkm ((shiftedVec gx σ u) ∘ i₀.succAbove) = shiftedVec gx σ u i₀ := le_antisymm hlo_le hge
                      have hne_att : ((Finset.powersetCard (k m) (Finset.univ : Finset (Fin (2 * k m)))).attach).Nonempty :=
                        (Finset.powersetCard_nonempty.mpr (by simp; omega)).attach
                      obtain ⟨S1, _, hS1⟩ := Finset.exists_mem_eq_inf' hne_att
                        (fun S => S.val.sup' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.property).2]; omega))
                          ((shiftedVec gx σ u) ∘ i₀.succAbove))
                      have hS1_ne : S1.val.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S1.property).2]; omega)
                      have hsup : S1.val.sup' hS1_ne ((shiftedVec gx σ u) ∘ i₀.succAbove) = shiftedVec gx σ u i₀ := by
                        rw [← hS1]; exact heq
                      obtain ⟨r, _, hr_eq⟩ := Finset.exists_mem_eq_sup' hS1_ne ((shiftedVec gx σ u) ∘ i₀.succAbove)
                      have heq_v : shiftedVec gx σ u (i₀.succAbove r) = shiftedVec gx σ u i₀ := hr_eq.symm.trans hsup
                      exact Fin.succAbove_ne i₀ r (hinj heq_v)
                    · have ⟨_, hle_hi, _, _⟩ := median_between_kthLo_kthHi hkm (shiftedVec gx σ u) i₀ hm₀ hbl₀ hab₀
                      by_contra hle; push Not at hle
                      have heq : kthHi hkm ((shiftedVec gx σ u) ∘ i₀.succAbove) = shiftedVec gx σ u i₀ := le_antisymm hle hle_hi
                      have hne_att : ((Finset.powersetCard (k m) (Finset.univ : Finset (Fin (2 * k m)))).attach).Nonempty :=
                        (Finset.powersetCard_nonempty.mpr (by simp; omega)).attach
                      obtain ⟨S2, _, hS2⟩ := Finset.exists_mem_eq_sup' hne_att
                        (fun S => S.val.inf' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S.property).2]; omega))
                          ((shiftedVec gx σ u) ∘ i₀.succAbove))
                      have hS2_ne : S2.val.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp S2.property).2]; omega)
                      have hinf : S2.val.inf' hS2_ne ((shiftedVec gx σ u) ∘ i₀.succAbove) = shiftedVec gx σ u i₀ := by
                        rw [← hS2]; exact heq
                      obtain ⟨r, _, hr_eq⟩ := Finset.exists_mem_eq_inf' hS2_ne ((shiftedVec gx σ u) ∘ i₀.succAbove)
                      have heq_v : shiftedVec gx σ u (i₀.succAbove r) = shiftedVec gx σ u i₀ := hr_eq.symm.trans hinf
                      exact Fin.succAbove_ne i₀ r (hinj heq_v)
                    · intro r; push Not at hiso_f; exact hiso_f (i₀.succAbove r) (Fin.succAbove_ne i₀ r)
              · left; left; right; exact hinj
            have hm := measure_mono (μ := piUnifShift (N m) (W m)) hcov
            rw [measure_univ] at hm
            have hadd := hm.trans ((measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
            have ht := ENNReal.toReal_mono (by
              refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
                ⟨measure_ne_top _ _, measure_ne_top _ _⟩, measure_ne_top _ _⟩, measure_ne_top _ _⟩) hadd
            rw [ENNReal.toReal_one,
              ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩, measure_ne_top _ _⟩) (measure_ne_top _ _),
              ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_ne_top _ _),
              ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at ht
            exact ht
          have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (N m) → Equiv.Perm (Fin m)))) (fun σ _ => h1 σ)
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_pi, Fintype.card_perm, Fintype.card_fin, Finset.prod_const,
            nsmul_eq_mul, mul_one, Nat.cast_pow] at hs
          have hden_pos : (0 : ℝ) < (m.factorial : ℝ) ^ (N m) := by positivity
          have hd := div_le_div_of_nonneg_right hs hden_pos.le
          rw [div_self hden_pos.ne', add_div, add_div, add_div] at hd
          exact hd
        have hGx_eq_sum : probPair m (N m) (W m) (Gx x) = ∑ i : Fin (N m), probPair m (N m) (W m) (Gxi x i) := by
          simp only [probPair, ← Finset.sum_div]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun σ _ => ?_)
          have hdisj_u : Pairwise (Function.onFun Disjoint (fun i : Fin (N m) => {u | Gxi x i σ u})) :=
            fun i₁ i₂ hne => Set.disjoint_left.mpr fun u h1 h2 => hGxi_disj x i₁ i₂ σ u hne h1 h2
          have hGm : ∀ i : Fin (N m), MeasurableSet {u | Gxi x i σ u} := fun i => by
            let yOf (u : Fin (N m) → ℝ) : Fin (2 * k m) → ℝ := (Hx x σ u) ∘ i.succAbove
            have hc1 : Continuous (fun u : Fin (N m) → ℝ => Hx x σ u i) :=
              continuous_const.add (continuous_apply i)
            have hcy : Continuous yOf := continuous_pi (fun r => continuous_const.add (continuous_apply _))
            have hlo : Continuous (fun u => kthLo hkm (yOf u)) := (continuous_kthLo hkm).comp hcy
            have hhi : Continuous (fun u => kthHi hkm (yOf u)) := (continuous_kthHi hkm).comp hcy
            have hS_eq : {u : Fin (N m) → ℝ | Gxi x i σ u} =
                ({u | Hx x σ u i ∈ Set.Icc (θ x.card - η * Real.sqrt m) (θ x.card + η * Real.sqrt m)} ∩
                 ({u | kthLo hkm (yOf u) < Hx x σ u i} ∩ {u | Hx x σ u i < kthHi hkm (yOf u)})) ∩
                (⋂ r : Fin (2 * k m), {u | 2 * (sys.K : ℝ) + 1 < |yOf u r - Hx x σ u i|}) := by
              ext uv; simp only [Gxi, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
              exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, ⟨h2, h3⟩⟩, h4⟩,
                     fun ⟨⟨h1, ⟨h2, h3⟩⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
            rw [hS_eq]
            refine ((measurableSet_Icc.preimage hc1.measurable).inter
                    ((measurableSet_lt hlo.measurable hc1.measurable).inter
                     (measurableSet_lt hc1.measurable hhi.measurable))).inter ?_
            refine MeasurableSet.iInter (fun r => ?_)
            exact measurableSet_lt measurable_const
              (continuous_abs.comp (((continuous_apply r).comp hcy).sub hc1)).measurable
          have hun : {u | Gx x σ u} = ⋃ i : Fin (N m), {u | Gxi x i σ u} := by
            ext u; simp [Gx]
          rw [hun, measure_iUnion hdisj_u hGm, tsum_fintype,
            ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
        rw [← hGx_eq_sum]
        have hsum_err : 1 - pFail m ≤ probPair m (N m) (W m) (Gx x) := by
          dsimp only [pFail]
          linarith only [hcompl, hties, hiso_f, htol_f]
        exact hsum_err
      -- Combine per-vertex retained marks against Layers.card * Tm!
      have hLHS_le_RHS :
          ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ *
            ∑ i : Fin (N m),
              (∑ σ : Fin (N m) → Equiv.Perm (Fin m),
                mkOf x (σ i) * ((piUnifShift (N m) (W m)) {u | Gxi x i σ u}).toReal) /
              ((m.factorial : ℝ) ^ (N m))
          ≤ (Layers.card : ℝ) * Tm := by
        -- Upper bound pointwise on every `notie` realization `(σ, u)`!
        have hnotie_zero : probPair m (N m) (W m) (fun σ u => ¬ notie σ u) = 0 := by
          have : ∀ s : Finset (Finset (Fin m)),
              probPair m (N m) (W m) (fun σ u => ∃ x ∈ s, ¬ Function.Injective (Hx x σ u)) = 0 := by
            intro s; induction s using Finset.induction_on with
            | empty => simp [probPair]
            | @insert x s hnot ih =>
              apply le_antisymm _ (probPair_nonneg _ _ _ _)
              calc probPair m (N m) (W m) (fun σ u => ∃ y ∈ insert x s, ¬ Function.Injective (Hx y σ u))
                  ≤ probPair m (N m) (W m) (fun σ u => ¬ Function.Injective (Hx x σ u)) +
                    probPair m (N m) (W m) (fun σ u => ∃ y ∈ s, ¬ Function.Injective (Hx y σ u)) := by
                    simpa only [Finset.mem_insert, exists_eq_or_imp] using
                      probPair_union_le m (N m) (W m)
                        (fun σ u => ¬ Function.Injective (Hx x σ u))
                        (fun σ u => ∃ y ∈ s, ¬ Function.Injective (Hx y σ u))
                _ = 0 + 0 := by rw [probPair_ties_eq_zero m (N m) (W m) hWp _, ih]
                _ = 0 := add_zero 0
          have h1 := this rkSet
          have heq_ev : (fun σ u => ¬ notie σ u) = (fun σ u => ∃ x ∈ rkSet, ¬ Function.Injective (Hx x σ u)) := by
            funext σ; funext u
            exact propext ⟨fun h => by dsimp only [notie] at h; push Not at h; exact h,
              fun ⟨x, hx, hni⟩ hall => hni (hall x hx)⟩
          rwa [heq_ev]
        have hpw_bound : ∀ σ u, notie σ u →
            ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ *
              ∑ i : Fin (N m), (if Gxi x i σ u then mkOf x (σ i) else 0)
            ≤ (Layers.card : ℝ) * Tm := by
          intro σ u hnt
          let kept (x : Finset (Fin m)) : Prop := x ∈ rkSet ∧ Gx x σ u
          let idx (x : Finset (Fin m)) : Fin (N m) :=
            if hx : Gx x σ u then Classical.choose hx else ⟨0, by dsimp [N]; omega⟩
          have hidx_Gxi : ∀ x, Gx x σ u → Gxi x (idx x) σ u := fun x hx => by
            dsimp [idx]; simp only [hx, ↓reduceDIte]; exact Classical.choose_spec hx
          have havoid := retained_points_avoid_Qs (N := N m) (by dsimp [N]; omega)
            sys.Qs ω.h ω.h_anti ua M' hM'_bound comp hcomp_ne hcomp_conn hcomp_closed
            (fun Q hQ ⟨f, hfinj, hfmem, hflt⟩ => hcomp_abs Q hQ ⟨f, hfinj, fun z => (hS'_iff _).mpr (hfmem z), hflt⟩)
            σ u kept idx
            (fun x ⟨_, hGx⟩ => by
              have := (hGxi_med x (idx x) σ u (hidx_Gxi x hGx)).2.1
              have hdiv : N m / 2 = k m := by dsimp [N]; omega
              rw [hdiv]; exact this)
            (fun x ⟨_, hGx⟩ j hne => (hGxi_med x (idx x) σ u (hidx_Gxi x hGx)).2.2.2 j hne)
          -- For each layer ℓ ∈ Layers, the horizontal slice avoids sys.Qs and lies in [a m, b m].
          let slice (ℓ : ℤ) : Finset (Finset (Fin m)) :=
            rkSet.filter (fun x =>
              letI := Classical.propDecidable
              Gx x σ u ∧ (ℓ - ⌊Hx x σ u (idx x)⌋) ∈ M' (x.image (σ (idx x))))
          have hslice_le : ∀ ℓ ∈ Layers, lubellMass m (slice ℓ) ≤ Tm := by
            intro ℓ _
            refine lubellMass_le_maxLubellInInterval (fun Q hQ ⟨f, hfinj, hfmem, hflt⟩ => ?_) (fun x hx => ?_)
            · apply havoid Q hQ
              refine ⟨fun z => (f z, ℓ), fun z₁ z₂ h => hfinj (congrArg Prod.fst h), ?_, ?_⟩
              · intro z
                have hz := Finset.mem_filter.mp (hfmem z)
                refine ⟨⟨hz.1, hz.2.1⟩, ?_⟩
                change ℓ - ⌊Hx (f z) σ u (idx (f z))⌋ ∈ M' ((f z).image (σ (idx (f z))))
                convert hz.2.2
              · intro z₁ z₂ h
                have hss := hflt z₁ z₂ h
                exact ⟨hss.subset, le_rfl, fun heq => hss.ne (congrArg Prod.fst heq)⟩
            · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hx).1
              rw [(Finset.mem_powersetCard.mp hxj).2]; exact Finset.mem_Icc.mp hj
          -- Every kept mark lands in `Layers`!
          have hsum_eq : ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ *
              ∑ i : Fin (N m), (if Gxi x i σ u then mkOf x (σ i) else 0) =
              ∑ ℓ ∈ Layers, lubellMass m (slice ℓ) := by
            have hlayer_sum : ∀ x ∈ rkSet,
                ∑ i : Fin (N m), (if Gxi x i σ u then mkOf x (σ i) else 0) =
                ∑ ℓ ∈ Layers, if (letI := Classical.propDecidable; Gx x σ u ∧ (ℓ - ⌊Hx x σ u (idx x)⌋) ∈ M' (x.image (σ (idx x)))) then (1 : ℝ) else 0 := by
              intro x hx
              by_cases hGx : Gx x σ u
              · rw [Finset.sum_eq_single (idx x)]
                · simp only [hidx_Gxi x hGx, ↓reduceIte, mkOf]
                  have hsub_L : (M' (x.image (σ (idx x)))).image (fun s => ⌊Hx x σ u (idx x)⌋ + s) ⊆ Layers := by
                    intro ℓ hℓ
                    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hℓ
                    have hsb := abs_le.mp (hM'_bound _ _ hs)
                    have htb := (hidx_Gxi x hGx).1
                    have hj_mem : x.card ∈ Finset.Icc (a m) (b m) := by
                      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
                      rw [(Finset.mem_powersetCard.mp hxj).2]; exact hj
                    have hθ_lo := hθ_anti x.card hj_mem (b m) (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩) (Finset.mem_Icc.mp hj_mem).2
                    have hθ_hi := hθ_anti (a m) (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩) x.card hj_mem (Finset.mem_Icc.mp hj_mem).1
                    have hf1 : (⌊Hx x σ u (idx x)⌋ : ℝ) ≤ Hx x σ u (idx x) := Int.floor_le _
                    have hf2 : Hx x σ u (idx x) - 1 < (⌊Hx x σ u (idx x)⌋ : ℝ) := Int.sub_one_lt_floor _
                    rw [Finset.mem_Icc]; constructor
                    · have hle : θ (b m) - η * Real.sqrt m - (sys.K : ℝ) - 1 ≤ ((⌊Hx x σ u (idx x)⌋ + s : ℤ) : ℝ) := by
                        push_cast
                        have hsb1 : -(sys.K : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsb.1
                        linarith only [hf2, htb.1, hθ_lo, hsb1]
                      exact Int.ceil_le.mpr hle
                    · have hle : ((⌊Hx x σ u (idx x)⌋ + s : ℤ) : ℝ) ≤ θ (a m) + η * Real.sqrt m + (sys.K : ℝ) := by
                        push_cast
                        have hsb2 : (s : ℝ) ≤ (sys.K : ℝ) := by exact_mod_cast hsb.2
                        linarith only [hf1, htb.2, hθ_hi, hsb2]
                      exact Int.le_floor.mpr hle
                  have hcard_im : ((M' (x.image (σ (idx x)))).image (fun s => ⌊Hx x σ u (idx x)⌋ + s)).card =
                      (M' (x.image (σ (idx x)))).card :=
                    Finset.card_image_of_injective _ (fun _ _ h => by omega)
                  rw [← hcard_im, ← Finset.sum_filter]
                  have heq_f : Layers.filter (fun ℓ => letI := Classical.propDecidable; Gx x σ u ∧ (ℓ - ⌊Hx x σ u (idx x)⌋) ∈ M' (x.image (σ (idx x)))) =
                      (M' (x.image (σ (idx x)))).image (fun s => ⌊Hx x σ u (idx x)⌋ + s) := by
                    ext ℓ; simp only [Finset.mem_filter, Finset.mem_image, hGx, true_and]
                    constructor
                    · rintro ⟨_, hm⟩; exact ⟨ℓ - ⌊Hx x σ u (idx x)⌋, by convert hm, by omega⟩
                    · rintro ⟨s, hs, rfl⟩; exact ⟨hsub_L (Finset.mem_image_of_mem _ hs), by
                        rw [add_sub_cancel_left]; convert hs⟩
                  rw [heq_f, Finset.sum_const, nsmul_eq_mul, mul_one]
                · intro i _ hne
                  have : ¬ Gxi x i σ u := fun h => hGxi_disj x i (idx x) σ u hne h (hidx_Gxi x hGx)
                  simp [this]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · have h0 : ∀ i : Fin (N m), ¬ Gxi x i σ u := fun i h => hGx ⟨i, h⟩
                simp [h0, hGx]
            calc ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ *
                    ∑ i : Fin (N m), (if Gxi x i σ u then mkOf x (σ i) else 0)
                = ∑ x ∈ rkSet, ∑ ℓ ∈ Layers,
                    if (letI := Classical.propDecidable; Gx x σ u ∧ (ℓ - ⌊Hx x σ u (idx x)⌋) ∈ M' (x.image (σ (idx x))))
                    then ((Nat.choose m x.card : ℝ))⁻¹ else 0 := by
                  refine Finset.sum_congr rfl (fun x hx => ?_)
                  rw [hlayer_sum x hx, Finset.mul_sum]; refine Finset.sum_congr rfl (fun ℓ _ => ?_)
                  split_ifs <;> ring
              _ = ∑ ℓ ∈ Layers, lubellMass m (slice ℓ) := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun ℓ _ => ?_)
                  rw [lubellMass, ← Finset.sum_filter]
          rw [hsum_eq]
          calc ∑ ℓ ∈ Layers, lubellMass m (slice ℓ)
              ≤ ∑ _ℓ ∈ Layers, Tm := Finset.sum_le_sum hslice_le
            _ = (Layers.card : ℝ) * Tm := by simp
        -- Integrate `hpw_bound` over `(σ, u)` under `probPair`!
        let f_tot (σ : Fin (N m) → Equiv.Perm (Fin m)) (u : Fin (N m) → ℝ) : ℝ :=
          ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ *
            ∑ i : Fin (N m), (if Gxi x i σ u then mkOf x (σ i) else 0)
        have hGm : ∀ x i σ, MeasurableSet {uv : Fin (N m) → ℝ | Gxi x i σ uv} := fun x i σ => by
          let yOf (uv : Fin (N m) → ℝ) : Fin (2 * k m) → ℝ := (Hx x σ uv) ∘ i.succAbove
          have hc1 : Continuous (fun uv : Fin (N m) → ℝ => Hx x σ uv i) :=
            continuous_const.add (continuous_apply i)
          have hcy : Continuous yOf := continuous_pi (fun r => continuous_const.add (continuous_apply _))
          have hlo : Continuous (fun uv => kthLo hkm (yOf uv)) := (continuous_kthLo hkm).comp hcy
          have hhi : Continuous (fun uv => kthHi hkm (yOf uv)) := (continuous_kthHi hkm).comp hcy
          have hS_eq : {uv : Fin (N m) → ℝ | Gxi x i σ uv} =
              ({uv | Hx x σ uv i ∈ Set.Icc (θ x.card - η * Real.sqrt m) (θ x.card + η * Real.sqrt m)} ∩
               ({uv | kthLo hkm (yOf uv) < Hx x σ uv i} ∩ {uv | Hx x σ uv i < kthHi hkm (yOf uv)})) ∩
              (⋂ r : Fin (2 * k m), {uv | 2 * (sys.K : ℝ) + 1 < |yOf uv r - Hx x σ uv i|}) := by
            ext uv; simp only [Gxi, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
            exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, ⟨h2, h3⟩⟩, h4⟩,
                   fun ⟨⟨h1, ⟨h2, h3⟩⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
          rw [hS_eq]
          refine ((measurableSet_Icc.preimage hc1.measurable).inter
                  ((measurableSet_lt hlo.measurable hc1.measurable).inter
                   (measurableSet_lt hc1.measurable hhi.measurable))).inter ?_
          refine MeasurableSet.iInter (fun r => ?_)
          exact measurableSet_lt measurable_const
            (continuous_abs.comp (((continuous_apply r).comp hcy).sub hc1)).measurable
        have hint_term : ∀ σ x i,
            Integrable (fun u => if Gxi x i σ u then mkOf x (σ i) else 0) (piUnifShift (N m) (W m)) := by
          intro σ x i
          have heq : (fun u => if Gxi x i σ u then mkOf x (σ i) else 0) =
              {u | Gxi x i σ u}.indicator (fun _ => mkOf x (σ i)) := by
            funext u; simp [Set.indicator]
          rw [heq]
          exact (integrable_const (mkOf x (σ i))).indicator (hGm x i σ)
        have hL_eq : ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ *
            ∑ i : Fin (N m),
              (∑ σ : Fin (N m) → Equiv.Perm (Fin m),
                mkOf x (σ i) * ((piUnifShift (N m) (W m)) {u | Gxi x i σ u}).toReal) /
              ((m.factorial : ℝ) ^ (N m)) =
            (∑ σ : Fin (N m) → Equiv.Perm (Fin m), ∫ u, f_tot σ u ∂(piUnifShift (N m) (W m))) /
            ((m.factorial : ℝ) ^ (N m)) := by
          simp_rw [← Finset.sum_div, mul_div_assoc']
          rw [← Finset.sum_div]; congr 1
          have hswap : ∀ σ : Fin (N m) → Equiv.Perm (Fin m),
              ∫ uv, f_tot σ uv ∂(piUnifShift (N m) (W m)) =
              ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ *
                ∑ i : Fin (N m), mkOf x (σ i) * ((piUnifShift (N m) (W m)) {uv | Gxi x i σ uv}).toReal := by
            intro σ; dsimp [f_tot]
            rw [integral_finsetSum _ (fun x _ => (integrable_finsetSum _ (fun i _ => hint_term σ x i)).const_mul _)]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint_term σ x i)]
            congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
            have : (fun uv => if Gxi x i σ uv then mkOf x (σ i) else 0) =
                {uv | Gxi x i σ uv}.indicator (fun _ => mkOf x (σ i)) := by funext uv; simp [Set.indicator]
            rw [this, integral_indicator_const _ (hGm x i σ), smul_eq_mul, mul_comm, Measure.real_def]
          simp_rw [hswap]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
        rw [hL_eq]
        have hae : ∀ σ : Fin (N m) → Equiv.Perm (Fin m),
            ∫ u, f_tot σ u ∂(piUnifShift (N m) (W m)) ≤ (Layers.card : ℝ) * Tm := by
          intro σ
          have hnull_σ : (piUnifShift (N m) (W m)) {u | ¬ notie σ u} = 0 := by
            have h0 : ∑ σ' : Fin (N m) → Equiv.Perm (Fin m),
                ((piUnifShift (N m) (W m)) {u | ¬ notie σ' u}).toReal = 0 := by
              have hden : (0 : ℝ) < (m.factorial : ℝ) ^ (N m) := by positivity
              exact (div_eq_zero_iff.mp hnotie_zero).resolve_right hden.ne'
            have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)).mp h0 σ (Finset.mem_univ _)
            exact (ENNReal.toReal_eq_zero_iff _).mp heach |>.resolve_right (measure_ne_top _ _)
          have hf_int : Integrable (f_tot σ) (piUnifShift (N m) (W m)) :=
            integrable_finsetSum _ (fun x _ => (integrable_finsetSum _ (fun i _ => hint_term σ x i)).const_mul _)
          have hle_ae : f_tot σ ≤ᵐ[piUnifShift (N m) (W m)] fun _ => (Layers.card : ℝ) * Tm := by
            rw [Filter.EventuallyLE, ae_iff]
            exact measure_mono_null (fun u hu => by intro hnt; exact hu (hpw_bound σ u hnt)) hnull_σ
          calc ∫ u, f_tot σ u ∂(piUnifShift (N m) (W m))
              ≤ ∫ _u, (Layers.card : ℝ) * Tm ∂(piUnifShift (N m) (W m)) :=
                integral_mono_ae hf_int (integrable_const _) hle_ae
            _ = (Layers.card : ℝ) * Tm := by simp
        calc (∑ σ, ∫ u, f_tot σ u ∂(piUnifShift (N m) (W m))) / ((m.factorial : ℝ) ^ (N m))
            ≤ (∑ _σ : Fin (N m) → Equiv.Perm (Fin m), (Layers.card : ℝ) * Tm) / ((m.factorial : ℝ) ^ (N m)) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum (fun σ _ => hae σ)) (by positivity)
          _ = (Layers.card : ℝ) * Tm := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_perm,
                Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
              exact mul_div_cancel_left₀ _ (by positivity)
      -- Assemble `hgood_ineq`!
      have hLHS_ge :
          (rtot - Cprune - 2 * (sys.L : ℝ) * δ m * D) * (1 - pFail m) ≤
          ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ *
            ∑ i : Fin (N m),
              (∑ σ : Fin (N m) → Equiv.Perm (Fin m),
                mkOf x (σ i) * ((piUnifShift (N m) (W m)) {u | Gxi x i σ u}).toReal) /
              ((m.factorial : ℝ) ^ (N m)) := by
        have hper_x : ∀ x ∈ rkSet,
            (rx x - 2 * (sys.L : ℝ) * δ m) * (1 - pFail m) ≤
            ∑ i : Fin (N m),
              (∑ σ : Fin (N m) → Equiv.Perm (Fin m),
                mkOf x (σ i) * ((piUnifShift (N m) (W m)) {u | Gxi x i σ u}).toReal) /
              ((m.factorial : ℝ) ^ (N m)) := by
          intro x hx
          have hj_mem : x.card ∈ Finset.Icc (a m) (b m) := by
            obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
            rw [(Finset.mem_powersetCard.mp hxj).2]; exact hj
          have hbad_x : ((Finset.univ.filter (fun σi : Equiv.Perm (Fin m) => W m / 2 < |(ω.h (x.image σi) : ℝ) - u ω (a m)|)).card : ℝ) /
              (m.factorial : ℝ) ≤ 2 * δ m := by
            have heq_s := sum_perm_image_eq_sum_prefixSet x rfl (fun S => if W m / 2 < |(ω.h S : ℝ) - u ω (a m)| then (1 : ℝ) else 0)
            simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at heq_s
            rw [show ((Finset.univ.filter (fun σi : Equiv.Perm (Fin m) => W m / 2 < |(ω.h (x.image σi) : ℝ) - u ω (a m)|)).card : ℝ) =
                ((Finset.univ.filter (fun σi : Equiv.Perm (Fin m) => W m / 2 < |g x.card σi|)).card : ℝ) from heq_s]
            exact hbad_j x.card hj_mem
          have hret := probPair_retained_marks_ge m (k m) hkm (W m) (δ m) (sys.L : ℝ) (θ x.card) (η * Real.sqrt m)
            hWp (by linarith [(hθ_mem x.card hj_mem).1]) (by linarith [(hθ_mem x.card hj_mem).2]) sys.K
            (fun σi => (ω.h (x.image σi) : ℝ) - u ω (a m)) (mkOf x)
            (fun _ => Nat.cast_nonneg _) (fun σi => hM'_card_le _) hbad_x
          have hp_ge := hprob_Gx x hx
          have hsum_nn : 0 ≤ ∑ i : Fin (N m), probPair m (N m) (W m) (Gxi x i) :=
            Finset.sum_nonneg (fun _ _ => probPair_nonneg _ _ _ _)
          have h1pF_nn : 0 ≤ 1 - pFail m := by
            have hle : errTarget / (sys.r + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              dsimp [errTarget]; linarith [min_le_right ε 1, sys.r_nonneg]
            linarith
          by_cases hpos_r : 0 ≤ rx x - 2 * (sys.L : ℝ) * δ m
          · calc (rx x - 2 * (sys.L : ℝ) * δ m) * (1 - pFail m)
                ≤ (rx x - 2 * (sys.L : ℝ) * δ m) * ∑ i : Fin (N m), probPair m (N m) (W m) (Gxi x i) :=
                  mul_le_mul_of_nonneg_left hp_ge hpos_r
              _ ≤ _ := hret
          · push Not at hpos_r
            exact le_trans (mul_nonpos_of_nonpos_of_nonneg hpos_r.le h1pF_nn)
              (Finset.sum_nonneg (fun _ _ => div_nonneg (Finset.sum_nonneg (fun _ _ =>
                mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)) (by positivity)))
        have hsum_rx : ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ * rx x =
            ∑ j ∈ Finset.Icc (a m) (b m),
              (∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((M' x).card : ℝ)) /
              (Nat.choose m j : ℝ) := by
          have hbi : ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ * rx x =
              ∑ j ∈ Finset.Icc (a m) (b m),
                ∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
                  ((Nat.choose m x.card : ℝ))⁻¹ * rx x :=
            Finset.sum_biUnion (fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
              hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))
          rw [hbi]; refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2.trans hbm
          have hrx_eq : ∀ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
              rx x = (∑ y ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((M' y).card : ℝ)) /
                (Nat.choose m j : ℝ) := fun x hx => by
            dsimp [rx, mkOf]
            rw [sum_perm_image_eq_sum_prefixSet x (Finset.mem_powersetCard.mp hx).2 (fun S => ((M' S).card : ℝ))]
            exact (avg_powersetCard_eq_avg_perm hjm (fun S => ((M' S).card : ℝ))).symm
          have hcard_j : ∀ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), x.card = j :=
            fun x hx => (Finset.mem_powersetCard.mp hx).2
          have hch_pos : (0 : ℝ) < Nat.choose m j := Nat.cast_pos.mpr (Nat.choose_pos hjm)
          calc ∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
                  ((Nat.choose m x.card : ℝ))⁻¹ * rx x
              = ∑ _x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
                  ((Nat.choose m j : ℝ))⁻¹ *
                  ((∑ y ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((M' y).card : ℝ)) /
                    (Nat.choose m j : ℝ)) :=
                Finset.sum_congr rfl (fun x hx => by rw [hcard_j x hx, hrx_eq x hx])
            _ = (∑ y ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((M' y).card : ℝ)) /
                  (Nat.choose m j : ℝ) := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hch_pos.ne', one_mul]
        have hsum_w : ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ = D := by
          have hbi : ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ =
              ∑ j ∈ Finset.Icc (a m) (b m),
                ∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
                  ((Nat.choose m x.card : ℝ))⁻¹ :=
            Finset.sum_biUnion (fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
              hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))
          rw [hbi]
          have heq1 : ∀ j ∈ Finset.Icc (a m) (b m),
              ∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
                ((Nat.choose m x.card : ℝ))⁻¹ = 1 := fun j hj => by
            have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2.trans hbm
            have hch_pos : (0 : ℝ) < Nat.choose m j := Nat.cast_pos.mpr (Nat.choose_pos hjm)
            rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_powersetCard.mp hx).2]),
              Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_inv_cancel₀ hch_pos.ne']
          rw [Finset.sum_congr rfl heq1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          dsimp [D]; congr 1; omega
        calc (rtot - Cprune - 2 * (sys.L : ℝ) * δ m * D) * (1 - pFail m)
            ≤ ((∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ * rx x) - 2 * (sys.L : ℝ) * δ m * D) * (1 - pFail m) := by
              rw [hsum_rx]
              have h1pF_nn' : 0 ≤ 1 - pFail m := by
                have hle : errTarget / (sys.r + 1) ≤ 1 := by
                  rw [div_le_one (by positivity)]; dsimp [errTarget]; linarith [min_le_right ε 1, sys.r_nonneg]
                linarith
              nlinarith only [hpruned_loss, h1pF_nn']
          _ = ∑ x ∈ rkSet, ((Nat.choose m x.card : ℝ))⁻¹ * ((rx x - 2 * (sys.L : ℝ) * δ m) * (1 - pFail m)) := by
              rw [← hsum_w, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun x _ => by ring)
          _ ≤ _ := Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hper_x x hx) (by positivity))
      exact hLHS_ge.trans (hLHS_le_RHS.trans (mul_le_mul_of_nonneg_right hLayers_card hTm_nn))
    -- Take `∑' ω` over good `ω` and divide by `D`.
    have hsum_law : ∑' ω, (sys.law m ω).toReal = 1 := by
      have := (ENNReal.tsum_toReal_eq (f := fun ω => sys.law m ω) (fun ω => PMF.apply_ne_top _ ω)).symm
      rw [PMF.tsum_coe, ENNReal.toReal_one] at this; exact this
    have hsumm_law : Summable (fun ω => (sys.law m ω).toReal) :=
      ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
    let rtotOf (ω : MarkedData m sys.K) : ℝ :=
      ∑ j ∈ Finset.Icc (a m) (b m),
        (∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((ω.M x).card : ℝ)) /
        (Nat.choose m j : ℝ)
    have hrtot_le : ∀ ω, sys.law m ω ≠ 0 → rtotOf ω ≤ (sys.L : ℝ) * D := by
      intro ω hω
      calc rtotOf ω
          ≤ ∑ j ∈ Finset.Icc (a m) (b m),
              (∑ _x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), (sys.L : ℝ)) /
              (Nat.choose m j : ℝ) :=
            Finset.sum_le_sum (fun j _ => div_le_div_of_nonneg_right
              (Finset.sum_le_sum (fun x _ => by exact_mod_cast sys.card_M_le m ω hω x)) (by positivity))
        _ = ∑ _j ∈ Finset.Icc (a m) (b m), (sys.L : ℝ) := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            have hch_pos : (0 : ℝ) < Nat.choose m j := Nat.cast_pos.mpr (Nat.choose_pos ((Finset.mem_Icc.mp hj).2.trans hbm))
            simp [Finset.card_powersetCard, hch_pos.ne']
        _ = (sys.L : ℝ) * D := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            dsimp [D]; rw [mul_comm]; congr 2; omega
    have hsumm_rtot : Summable (fun ω => (sys.law m ω).toReal * rtotOf ω) :=
      Summable.of_nonneg_of_le (fun ω => mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)))
        (fun ω => by
          by_cases h0 : sys.law m ω = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (hrtot_le ω h0) ENNReal.toReal_nonneg)
        (hsumm_law.mul_right ((sys.L : ℝ) * D))
    have hE_rtot : ∑' ω, (sys.law m ω).toReal * rtotOf ω = sys.r * D := by
      have hsr : ∀ j ∈ Finset.Icc (a m) (b m),
          Summable (fun ω => (sys.law m ω).toReal *
            ((∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((ω.M x).card : ℝ)) /
              (Nat.choose m j : ℝ))) := fun j hj =>
        Summable.of_nonneg_of_le (fun ω => by positivity) (fun ω => by
          by_cases h0 : sys.law m ω = 0
          · simp [h0]
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hch_pos : (0 : ℝ) < Nat.choose m j := Nat.cast_pos.mpr (Nat.choose_pos ((Finset.mem_Icc.mp hj).2.trans hbm))
            calc (∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((ω.M x).card : ℝ)) / (Nat.choose m j : ℝ)
                ≤ (∑ _x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), (sys.L : ℝ)) / (Nat.choose m j : ℝ) :=
                  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => by exact_mod_cast sys.card_M_le m ω h0 x)) hch_pos.le
              _ = (sys.L : ℝ) := by simp [Finset.card_powersetCard, hch_pos.ne'])
          (hsumm_law.mul_right (sys.L : ℝ))
      dsimp [rtotOf]; simp_rw [Finset.mul_sum]
      rw [Summable.tsum_finsetSum hsr]
      have hcongr : ∀ j ∈ Finset.Icc (a m) (b m),
          ∑' ω, (sys.law m ω).toReal *
            ((∑ x ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)), ((ω.M x).card : ℝ)) /
              (Nat.choose m j : ℝ)) = sys.r := fun j hj => sys_expected_rank_marks sys ((Finset.mem_Icc.mp hj).2.trans hbm)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      dsimp [D]; rw [mul_comm]; congr 2; omega
    -- Markov bound on bad probability!
    have hspread_nn : ∀ ω : MarkedData m sys.K, 0 ≤ spread ω := fun ω =>
      add_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hfac_pos.le) (by
        dsimp [u]; rw [← sub_div, ← Finset.sum_sub_distrib]
        refine div_nonneg (Finset.sum_nonneg (fun σ _ => ?_)) hfac_pos.le
        have hsub : prefixSet σ (a m) ⊆ prefixSet σ (b m) := fun y hy => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩, rfl⟩
        exact sub_nonneg.mpr (by exact_mod_cast ω.h_anti _ _ hsub))
    have hbad_le : ∑' ω, (if ¬ isGood ω then (sys.law m ω).toReal else 0) ≤ max (e m) 0 / (δ m * W m) := by
      have hsumm_bad : Summable (fun ω => if ¬ isGood ω then (sys.law m ω).toReal else 0) :=
        Summable.of_nonneg_of_le (fun ω => by split_ifs <;> positivity)
          (fun ω => by by_cases hg : isGood ω <;> simp [hg, ENNReal.toReal_nonneg]) hsumm_law
      have hsumm_sp : Summable (fun ω => (sys.law m ω).toReal * spread ω) := hsumm_sp_ev
      have hpw : ∀ ω, (if ¬ isGood ω then (sys.law m ω).toReal else 0) * (δ m * W m) ≤
          (sys.law m ω).toReal * spread ω := fun ω => by
        by_cases hg : isGood ω
        · simp [hg]; exact mul_nonneg ENNReal.toReal_nonneg (hspread_nn ω)
        · simp only [hg, not_false_eq_true, ↓reduceIte]
          by_cases h0 : sys.law m ω = 0
          · simp [h0]
          · have hgt : δ m * W m < spread ω := by
              by_contra hle; push Not at hle; exact hg ⟨h0, hle⟩
            exact mul_le_mul_of_nonneg_left hgt.le ENNReal.toReal_nonneg
      have hmul := Summable.tsum_le_tsum hpw (hsumm_bad.mul_right (δ m * W m)) hsumm_sp
      rw [tsum_mul_right] at hmul
      have hdiv := (le_div_iff₀ (mul_pos (hδ_pos m) hWp)).mpr hmul
      exact hdiv.trans (div_le_div_of_nonneg_right (le_max_left _ _) (mul_pos (hδ_pos m) hWp).le)
    -- Integrate `hgood_ineq` over `ω`!
    have h1pF_nn : 0 ≤ 1 - pFail m := by
      have hle : errTarget / (sys.r + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; dsimp [errTarget]; linarith [min_le_right ε 1, sys.r_nonneg]
      linarith
    have hE_good_rtot :
        sys.r * D - (sys.L : ℝ) * D * (max (e m) 0 / (δ m * W m)) ≤
        ∑' ω, (if isGood ω then (sys.law m ω).toReal * rtotOf ω else 0) := by
      have hsumm_g : Summable (fun ω => if isGood ω then (sys.law m ω).toReal * rtotOf ω else 0) :=
        Summable.of_nonneg_of_le (fun ω => by split_ifs <;> positivity)
          (fun ω => by
            by_cases hg : isGood ω
            · simp [hg]
            · simp [hg]; exact mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)))
          hsumm_rtot
      have hsumm_b : Summable (fun ω => if ¬ isGood ω then (sys.law m ω).toReal * rtotOf ω else 0) :=
        Summable.of_nonneg_of_le (fun ω => by split_ifs <;> positivity)
          (fun ω => by
            by_cases hg : isGood ω
            · simp [hg]; exact mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))
            · simp [hg])
          hsumm_rtot
      have hsplit : (∑' ω, if isGood ω then (sys.law m ω).toReal * rtotOf ω else 0) +
          (∑' ω, if ¬ isGood ω then (sys.law m ω).toReal * rtotOf ω else 0) = sys.r * D := by
        rw [← Summable.tsum_add hsumm_g hsumm_b, ← hE_rtot]
        congr 1; funext ω; by_cases hg : isGood ω <;> simp [hg]
      have hb_le : ∑' ω, (if ¬ isGood ω then (sys.law m ω).toReal * rtotOf ω else 0) ≤
          (sys.L : ℝ) * D * (max (e m) 0 / (δ m * W m)) := by
        have hsumm_bad : Summable (fun ω => if ¬ isGood ω then (sys.law m ω).toReal else 0) :=
          Summable.of_nonneg_of_le (fun ω => by split_ifs <;> positivity)
            (fun ω => by by_cases hg : isGood ω <;> simp [hg, ENNReal.toReal_nonneg]) hsumm_law
        calc ∑' ω, (if ¬ isGood ω then (sys.law m ω).toReal * rtotOf ω else 0)
            ≤ ∑' ω, (sys.L : ℝ) * D * (if ¬ isGood ω then (sys.law m ω).toReal else 0) :=
              Summable.tsum_le_tsum (fun ω => by
                by_cases hg : isGood ω
                · simp [hg]
                · simp only [hg, not_false_eq_true, ↓reduceIte]
                  by_cases h0 : sys.law m ω = 0
                  · simp [h0]
                  · have := hrtot_le ω h0; nlinarith [ENNReal.toReal_nonneg (a := sys.law m ω)])
                hsumm_b (hsumm_bad.mul_left _)
          _ = (sys.L : ℝ) * D * ∑' ω, (if ¬ isGood ω then (sys.law m ω).toReal else 0) := tsum_mul_left
          _ ≤ (sys.L : ℝ) * D * (max (e m) 0 / (δ m * W m)) :=
              mul_le_mul_of_nonneg_left hbad_le (by positivity)
      linarith
    have hu_both := sys_mean_u_diff_le sys hab hbm
    have hsumm_g_r : Summable (fun ω => if isGood ω then (sys.law m ω).toReal * rtotOf ω else 0) :=
      Summable.of_nonneg_of_le (fun ω => by split_ifs <;> positivity)
        (fun ω => by split_ifs <;> [exact le_rfl; exact mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))])
        hsumm_rtot
    have hsumm_LHS : Summable (fun ω => if isGood ω then
        (sys.law m ω).toReal * ((rtotOf ω - Cprune - 2 * (sys.L : ℝ) * δ m * D) * (1 - pFail m)) else 0) := by
      refine Summable.of_norm_bounded (g := fun ω => (sys.law m ω).toReal * (rtotOf ω + Cprune + 2 * (sys.L : ℝ) * δ m * D))
        ((hsumm_rtot.add (hsumm_law.mul_right Cprune)).add (hsumm_law.mul_right (2 * (sys.L : ℝ) * δ m * D)) |>.congr (fun ω => by ring))
        (fun ω => ?_)
      by_cases hg : isGood ω
      · simp only [hg, ↓reduceIte, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (ENNReal.toReal_nonneg (a := sys.law m ω))]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [abs_of_nonneg h1pF_nn]
        have h1 : |rtotOf ω - Cprune - 2 * (sys.L : ℝ) * δ m * D| ≤ rtotOf ω + Cprune + 2 * (sys.L : ℝ) * δ m * D := by
          have hr_nn : 0 ≤ rtotOf ω := Finset.sum_nonneg (fun _ _ => by positivity)
          have hC_nn : 0 ≤ Cprune := Nat.cast_nonneg _
          have hL_nn : 0 ≤ 2 * (sys.L : ℝ) * δ m * D := by positivity
          rw [abs_le]; constructor <;> linarith
        have h2 : 1 - pFail m ≤ 1 := by linarith [show 0 ≤ pFail m by positivity]
        nlinarith [abs_nonneg (rtotOf ω - Cprune - 2 * (sys.L : ℝ) * δ m * D)]
      · simp only [hg, ↓reduceIte, norm_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (by
          have hr_nn : 0 ≤ rtotOf ω := Finset.sum_nonneg (fun _ _ => by positivity)
          positivity)
    have hsumm_RHS : Summable (fun ω => (sys.law m ω).toReal *
        (((u ω (a m) - u ω (b m)) / (1 - 2 * δ m) + 2 * η * Real.sqrt m + 2 * (sys.K : ℝ) + 2) * Tm)) := by
      have h1 := (hu_both.1.div_const (1 - 2 * δ m)).add (hsumm_law.mul_right (2 * η * Real.sqrt m + 2 * (sys.K : ℝ) + 2))
      exact (h1.mul_right Tm).congr (fun ω => by ring)
    have htsum_ineq := Summable.tsum_le_tsum (fun ω => by
        by_cases hg : isGood ω
        · simp only [hg, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hgood_ineq ω hg) ENNReal.toReal_nonneg
        · simp only [hg, ↓reduceIte]
          have hdu_nn : 0 ≤ u ω (a m) - u ω (b m) := by
            dsimp [u]; rw [← sub_div, ← Finset.sum_sub_distrib]
            refine div_nonneg (Finset.sum_nonneg (fun σ _ => ?_)) hfac_pos.le
            have hsub : prefixSet σ (a m) ⊆ prefixSet σ (b m) := fun y hy => by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
              exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hab⟩, rfl⟩
            exact sub_nonneg.mpr (by exact_mod_cast ω.h_anti _ _ hsub)
          exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity) hTm_nn))
      hsumm_LHS hsumm_RHS
    -- Evaluate LHS lower bound and RHS upper bound!
    have hLHS_tsum : (sys.r * D - (sys.L : ℝ) * D * (max (e m) 0 / (δ m * W m)) - Cprune -
        2 * (sys.L : ℝ) * δ m * D) * (1 - pFail m) ≤
        ∑' ω, (if isGood ω then
          (sys.law m ω).toReal * ((rtotOf ω - Cprune - 2 * (sys.L : ℝ) * δ m * D) * (1 - pFail m)) else 0) := by
      have hsumm_g_1 : Summable (fun ω => if isGood ω then (sys.law m ω).toReal else 0) :=
        Summable.of_nonneg_of_le (fun ω => by split_ifs <;> positivity)
          (fun ω => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hsumm_law
      have hg_le1 : ∑' ω, (if isGood ω then (sys.law m ω).toReal else 0) ≤ 1 := by
        rw [← hsum_law]
        exact Summable.tsum_le_tsum (fun ω => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hsumm_g_1 hsumm_law
      have hrew : (fun ω => if isGood ω then
          (sys.law m ω).toReal * ((rtotOf ω - Cprune - 2 * (sys.L : ℝ) * δ m * D) * (1 - pFail m)) else 0) =
          fun ω => (1 - pFail m) * ((if isGood ω then (sys.law m ω).toReal * rtotOf ω else 0) -
            (Cprune + 2 * (sys.L : ℝ) * δ m * D) * (if isGood ω then (sys.law m ω).toReal else 0)) := by
        funext ω; by_cases hg : isGood ω <;> simp [hg]; ring
      rw [hrew, tsum_mul_left, Summable.tsum_sub hsumm_g_r (hsumm_g_1.mul_left _), tsum_mul_left,
        mul_comm _ (1 - pFail m)]
      refine mul_le_mul_of_nonneg_left ?_ h1pF_nn
      have hC_nn : 0 ≤ Cprune + 2 * (sys.L : ℝ) * δ m * D := by positivity
      linarith [hE_good_rtot, mul_le_mul_of_nonneg_left hg_le1 hC_nn]
    have hRHS_tsum : ∑' ω, (sys.law m ω).toReal *
        (((u ω (a m) - u ω (b m)) / (1 - 2 * δ m) + 2 * η * Real.sqrt m + 2 * (sys.K : ℝ) + 2) * Tm) ≤
        (((b m - a m : ℕ) : ℝ) / (1 - 2 * δ m) + 2 * η * Real.sqrt m + 2 * (sys.K : ℝ) + 2) * Tm := by
      have hrew : (fun ω => (sys.law m ω).toReal *
          (((u ω (a m) - u ω (b m)) / (1 - 2 * δ m) + 2 * η * Real.sqrt m + 2 * (sys.K : ℝ) + 2) * Tm)) =
          fun ω => Tm * (((sys.law m ω).toReal * (u ω (a m) - u ω (b m))) / (1 - 2 * δ m) +
            (2 * η * Real.sqrt m + 2 * (sys.K : ℝ) + 2) * (sys.law m ω).toReal) := by
        funext ω; ring
      rw [hrew, tsum_mul_left, Summable.tsum_add (hu_both.1.div_const _) (hsumm_law.mul_left _),
        tsum_div_const, tsum_mul_left, hsum_law, mul_one]
      have hdiv_u := div_le_div_of_nonneg_right hu_both.2 h12δ_pos.le
      rw [mul_comm Tm]
      exact mul_le_mul_of_nonneg_right (by linarith) hTm_nn
    have hfinal := hLHS_tsum.trans (htsum_ineq.trans hRHS_tsum)
    -- Divide by D and finish with clean elementary algebra!
    have hD_ge : c₁ * Real.sqrt m ≤ D := hD_lo
    have hba_le : ((b m - a m : ℕ) : ℝ) ≤ D := by dsimp [D]; exact_mod_cast Nat.le_succ _
    have hLHS_div : sys.r - ε / 2 ≤
        (sys.r - (sys.L : ℝ) * (max (e m) 0 / (δ m * W m)) - Cprune / D -
          2 * (sys.L : ℝ) * δ m) * (1 - pFail m) := by
      have h1 : (sys.L : ℝ) * (max (e m) 0 / (δ m * W m)) ≤ errTarget := by
        calc _ ≤ (sys.L : ℝ) * (errTarget / (sys.L + 1)) := mul_le_mul_of_nonneg_left hbadP (Nat.cast_nonneg _)
          _ ≤ (sys.L + 1 : ℝ) * (errTarget / (sys.L + 1)) := by nlinarith [show 0 ≤ errTarget / (sys.L + 1) by positivity]
          _ = errTarget := mul_div_cancel₀ _ (by positivity)
      have h2 : Cprune / D ≤ errTarget :=
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hD_ge).trans hpr
      have h3 : (sys.r - 3 * errTarget) * (1 - pFail m) ≥ sys.r - 3 * errTarget - errTarget := by
        have hp_le : sys.r * pFail m ≤ errTarget := by
          calc sys.r * pFail m ≤ sys.r * (errTarget / (sys.r + 1)) := mul_le_mul_of_nonneg_left hpF sys.r_nonneg
            _ ≤ (sys.r + 1) * (errTarget / (sys.r + 1)) := by nlinarith [show 0 ≤ errTarget / (sys.r + 1) by positivity]
            _ = errTarget := mul_div_cancel₀ _ (by positivity)
        have hpF_nn : 0 ≤ pFail m := by positivity
        nlinarith [herrTarget_pos]
      have he4 : 4 * errTarget ≤ ε / 2 := by dsimp [errTarget]; linarith [min_le_left ε 1]
      nlinarith [h1pF_nn, h1, h2, hLδ, h3, he4]
    have hRHS_div : (((b m - a m : ℕ) : ℝ) / (1 - 2 * δ m) + 2 * η * Real.sqrt m + 2 * (sys.K : ℝ) + 2) / D
        ≤ 1 + ε / (2 * (sys.r + 1)) := by
      have h1 : ((b m - a m : ℕ) : ℝ) / (1 - 2 * δ m) / D ≤ 1 / (1 - 2 * δ m) := by
        rw [div_right_comm]; exact div_le_div_of_nonneg_right ((div_le_one hD_pos).mpr hba_le) h12δ_pos.le
      have h2 : 2 * η * Real.sqrt m / D ≤ 2 * η / c₁ := by
        calc 2 * η * Real.sqrt m / D ≤ 2 * η * Real.sqrt m / (c₁ * Real.sqrt m) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge
          _ = 2 * η / c₁ := by
              have hsr : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m by omega))
              field_simp [hc₁.ne', hsr.ne']
      have h3 : (2 * (sys.K : ℝ) + 2) / D ≤ η / c₁ :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge).trans hKm
      have hη_eq : 3 * η / c₁ = ε / (4 * (sys.r + 1)) := by
        dsimp [η]; field_simp [hc₁.ne', show (sys.r + 1 : ℝ) ≠ 0 by positivity]; ring
      have h23 : 2 * η / c₁ + η / c₁ = 3 * η / c₁ := by ring
      have h44 : ε / (4 * (sys.r + 1)) + ε / (4 * (sys.r + 1)) = ε / (2 * (sys.r + 1)) := by
        field_simp [show (sys.r + 1 : ℝ) ≠ 0 by positivity]; ring
      rw [add_div, add_div, add_div]
      have h3' : 2 * (sys.K : ℝ) / D + 2 / D = (2 * (sys.K : ℝ) + 2) / D := (add_div _ _ _).symm
      linarith only [h1, h12δ, h2, h3, h3', hη_eq, h23, h44]
    have hdiv_final := div_le_div_of_nonneg_right hfinal hD_pos.le
    have hL_eq : ((sys.r * D - (sys.L : ℝ) * D * (max (e m) 0 / (δ m * W m)) - Cprune -
        2 * (sys.L : ℝ) * δ m * D) * (1 - pFail m)) / D =
        (sys.r - (sys.L : ℝ) * (max (e m) 0 / (δ m * W m)) - Cprune / D -
          2 * (sys.L : ℝ) * δ m) * (1 - pFail m) := by
      field_simp [hD_pos.ne']
    rw [hL_eq, mul_div_right_comm] at hdiv_final
    have hTm_ineq : sys.r - ε / 2 ≤ (1 + ε / (2 * (sys.r + 1))) * Tm :=
      hLHS_div.trans (hdiv_final.trans (mul_le_mul_of_nonneg_right hRHS_div hTm_nn))
    have hfactor_le : (1 + ε / (2 * (sys.r + 1))) * (sys.r - ε) ≤ sys.r - ε / 2 := by
      have : (ε / (2 * (sys.r + 1))) * sys.r ≤ ε / 2 := by
        calc _ ≤ (ε / (2 * (sys.r + 1))) * (sys.r + 1) := by nlinarith [show 0 ≤ ε / (2 * (sys.r + 1)) by positivity]
          _ = ε / 2 := by field_simp [show (sys.r + 1 : ℝ) ≠ 0 by positivity]
      nlinarith [show 0 ≤ ε / (2 * (sys.r + 1)) by positivity]
    by_contra hlt; push Not at hlt
    have : (1 + ε / (2 * (sys.r + 1))) * Tm < (1 + ε / (2 * (sys.r + 1))) * (sys.r - ε) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    linarith

end PosetConvergence
