import SingleHeadAttentionLB.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace SingleHeadAttentionLB

/-!
# Bilinear Rank, Block Splitting, Recursive Arithmetic Circuits, and `ω_ℝ(1, a, 1)`

This file proves:
1. `hasBilinearRank_ge_sq`: `HasBilinearRank N m r → 1 ≤ m → N * N ≤ r`.
2. `hasBilinearRank_block_split`: if `N ≤ 3 * N'` and `m ≤ 3 * m'`, then
   `HasBilinearRank N' m' r → HasBilinearRank N m (27 * r)`.
3. `rpow_omegaR_le_of_hasBilinearRank`: for `0 < a`, `a < 1`, `2 ≤ N`,
   `HasBilinearRank N (mOf a N) r → (N : ℝ) ^ omegaR a ≤ (r : ℝ)`.
-/

/-! ## 1. Bilinear Rank Lower Bound `r ≥ N^2` -/

theorem hasBilinearRank_ge_sq {N m r : ℕ} (hr : HasBilinearRank N m r) (hm : 1 ≤ m) :
    N * N ≤ r := by
  rcases hr with ⟨α, β, γ, hγ⟩
  let q0 : Fin m := ⟨0, hm⟩
  -- Linear map Φ : (Fin r → ℝ) →ₗ[ℝ] (Fin N × Fin N → ℝ)
  let Φ : (Fin r → ℝ) →ₗ[ℝ] (Fin N × Fin N → ℝ) :=
    { toFun := fun v p => ∑ l : Fin r, γ p.1 p.2 l * v l
      map_add' := fun u v => by
        ext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext p; simp [Finset.mul_sum, mul_left_comm] }
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro f _
    -- Write f as a linear combination of standard basis vectors Pi.single (i0, j0) 1
    have hf : f = ∑ p : Fin N × Fin N, f p • Pi.single p (1 : ℝ) := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hf]
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    -- Realize Pi.single p 1 via rank-1 matrices A = E_{p.1, q0}, B = E_{q0, p.2}
    let A : Matrix (Fin N) (Fin m) ℝ := fun i q => if i = p.1 ∧ q = q0 then 1 else 0
    let B : Matrix (Fin m) (Fin N) ℝ := fun q j => if q = q0 ∧ j = p.2 then 1 else 0
    refine ⟨fun l => (∑ a : Fin N, ∑ q : Fin m, α l a q * A a q) *
        (∑ q : Fin m, ∑ b : Fin N, β l q b * B q b), ?_⟩
    ext ⟨i, j⟩
    have hAB := hγ A B i j
    have hprod : (A * B) i j = (Pi.single p (1 : ℝ) : Fin N × Fin N → ℝ) (i, j) := by
      rw [Matrix.mul_apply]
      simp only [A, B, Pi.single_apply]
      by_cases hi : i = p.1 <;> by_cases hj : j = p.2
      · subst hi; subst hj
        simp only [true_and, and_true, ↓reduceIte]
        rw [Finset.sum_eq_single q0]
        · simp
        · intro q _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ q0) h
      · simp [hi, hj, Prod.ext_iff]
      · simp [hi, hj, Prod.ext_iff]
      · simp [hi, hj, Prod.ext_iff]
    calc Φ _ (i, j)
        = ∑ l : Fin r, γ i j l * ((∑ a, ∑ q, α l a q * A a q) *
            (∑ q, ∑ b, β l q b * B q b)) := rfl
      _ = ∑ l : Fin r, γ i j l * (∑ a, ∑ q, α l a q * A a q) *
            (∑ q, ∑ b, β l q b * B q b) := by
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = (A * B) i j := hAB.symm
      _ = (Pi.single p (1 : ℝ) : Fin N × Fin N → ℝ) (i, j) := hprod
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using hle

/-! ## 2. Block Splitting: `3 × 3 × 3` -/

theorem hasBilinearRank_block_split {N m N' m' r : ℕ}
    (hr : HasBilinearRank N' m' r) (hN' : 0 < N') (hm' : 0 < m')
    (hN : N ≤ 3 * N') (hm : m ≤ 3 * m') :
    HasBilinearRank N m (27 * r) := by
  rcases hr with ⟨α, β, γ, hγ⟩
  -- Equiv (Fin 3 × Fin 3 × Fin 3) × Fin r ≃ Fin (27 * r)
  let e3 : Fin 3 × Fin 3 × Fin 3 ≃ Fin 27 :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let eAll : (Fin 3 × Fin 3 × Fin 3) × Fin r ≃ Fin (27 * r) :=
    (Equiv.prodCongr e3 (Equiv.refl _)).trans finProdFinEquiv
  -- Block embedding helpers
  let padA (a b : Fin 3) (A : Matrix (Fin N) (Fin m) ℝ) : Matrix (Fin N') (Fin m') ℝ :=
    fun p q =>
      if h : a.1 * N' + p.1 < N ∧ b.1 * m' + q.1 < m then
        A ⟨a.1 * N' + p.1, h.1⟩ ⟨b.1 * m' + q.1, h.2⟩
      else 0
  let padB (b c : Fin 3) (B : Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin m') (Fin N') ℝ :=
    fun q s =>
      if h : b.1 * m' + q.1 < m ∧ c.1 * N' + s.1 < N then
        B ⟨b.1 * m' + q.1, h.1⟩ ⟨c.1 * N' + s.1, h.2⟩
      else 0
  -- Define α', β', γ' indexed by Fin (27 * r)
  let α' : Fin (27 * r) → Matrix (Fin N) (Fin m) ℝ := fun idx i q =>
    let ⟨⟨a, b, _⟩, l⟩ := eAll.symm idx
    if i.1 / N' = a.1 ∧ q.1 / m' = b.1 then
      α l ⟨i.1 % N', Nat.mod_lt _ hN'⟩ ⟨q.1 % m', Nat.mod_lt _ hm'⟩
    else 0
  let β' : Fin (27 * r) → Matrix (Fin m) (Fin N) ℝ := fun idx q j =>
    let ⟨⟨_, b, c⟩, l⟩ := eAll.symm idx
    if q.1 / m' = b.1 ∧ j.1 / N' = c.1 then
      β l ⟨q.1 % m', Nat.mod_lt _ hm'⟩ ⟨j.1 % N', Nat.mod_lt _ hN'⟩
    else 0
  let γ' : Fin N → Fin N → Fin (27 * r) → ℝ := fun i j idx =>
    let ⟨⟨a, _, c⟩, l⟩ := eAll.symm idx
    if i.1 / N' = a.1 ∧ j.1 / N' = c.1 then
      γ ⟨i.1 % N', Nat.mod_lt _ hN'⟩ ⟨j.1 % N', Nat.mod_lt _ hN'⟩ l
    else 0
  refine ⟨α', β', γ', fun A B i j => ?_⟩
  -- Reindex sum over Fin (27 * r) to ((Fin 3 × Fin 3 × Fin 3) × Fin r)
  rw [← eAll.sum_comp]
  simp only [α', β', γ', Equiv.symm_apply_apply]
  have hi3 : i.1 / N' < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hj3 : j.1 / N' < 3 := Nat.div_lt_of_lt_mul (by omega)
  let ai : Fin 3 := ⟨i.1 / N', hi3⟩
  let cj : Fin 3 := ⟨j.1 / N', hj3⟩
  -- Helper: inner sum for α' matches padA
  have hsumA : ∀ (a b : Fin 3) (l : Fin r),
      (∑ i' : Fin N, ∑ q : Fin m,
        (if i'.1 / N' = a.1 ∧ q.1 / m' = b.1 then
          α l ⟨i'.1 % N', Nat.mod_lt _ hN'⟩ ⟨q.1 % m', Nat.mod_lt _ hm'⟩ else 0) * A i' q) =
      ∑ p : Fin N', ∑ q' : Fin m', α l p q' * padA a b A p q' := by
    intro a b l
    -- Compare double sums via bijection between valid indices
    have h1 : ∀ i' : Fin N,
        (∑ q : Fin m,
          (if i'.1 / N' = a.1 ∧ q.1 / m' = b.1 then
            α l ⟨i'.1 % N', Nat.mod_lt _ hN'⟩ ⟨q.1 % m', Nat.mod_lt _ hm'⟩ else 0) * A i' q) =
        if i'.1 / N' = a.1 then
          ∑ q' : Fin m', α l ⟨i'.1 % N', Nat.mod_lt _ hN'⟩ q' *
            (if hq : b.1 * m' + q'.1 < m then A i' ⟨b.1 * m' + q'.1, hq⟩ else 0)
        else 0 := by
      intro i'
      by_cases hi' : i'.1 / N' = a.1
      · simp only [hi', true_and, ↓reduceIte]
        symm
        refine Finset.sum_bij_ne_zero (fun q' _ hne => ⟨b.1 * m' + q'.1, by
          by_contra h; simp [h] at hne⟩) ?_ ?_ ?_ ?_
        · intro q' _ _; exact Finset.mem_univ _
        · intro q1 _ _ q2 _ _ heq
          have : b.1 * m' + q1.1 = b.1 * m' + q2.1 := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro q _ hne
          have hqb : q.1 / m' = b.1 := by
            by_contra h; simp [h] at hne
          refine ⟨⟨q.1 % m', Nat.mod_lt _ hm'⟩, Finset.mem_univ _, ?_, ?_⟩
          · have hlt : b.1 * m' + q.1 % m' < m := by
              have := Nat.div_add_mod q.1 m'; rw [hqb, Nat.mul_comm] at this; omega
            have hqeq : (⟨b.1 * m' + q.1 % m', hlt⟩ : Fin m) = q := by
              ext; have := Nat.div_add_mod q.1 m'; rw [hqb, Nat.mul_comm] at this; omega
            simpa [hlt, hqeq, hqb] using hne
          · ext; have := Nat.div_add_mod q.1 m'; rw [hqb, Nat.mul_comm] at this; omega
        · intro q' _ hne
          have hlt : b.1 * m' + q'.1 < m := by
            by_contra h; simp [h] at hne
          have hdiv : (b.1 * m' + q'.1) / m' = b.1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hm', Nat.div_eq_of_lt q'.2, add_zero]
          have hmod : (b.1 * m' + q'.1) % m' = q'.1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q'.2]
          simp [hlt, hdiv, hmod]
      · simp [hi']
    simp_rw [h1]
    symm
    refine Finset.sum_bij_ne_zero (fun p _ hne => ⟨a.1 * N' + p.1, by
      by_contra h
      apply hne
      apply Finset.sum_eq_zero; intro q' _
      simp [padA, h]⟩) ?_ ?_ ?_ ?_
    · intro p _ _; exact Finset.mem_univ _
    · intro p1 _ _ p2 _ _ heq
      have : a.1 * N' + p1.1 = a.1 * N' + p2.1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro i' _ hne
      have hia : i'.1 / N' = a.1 := by by_contra h; simp [h] at hne
      have hlt : a.1 * N' + i'.1 % N' < N := by
        have := Nat.div_add_mod i'.1 N'; rw [hia, Nat.mul_comm] at this; omega
      have hieq : (⟨a.1 * N' + i'.1 % N', hlt⟩ : Fin N) = i' := by
        ext; have := Nat.div_add_mod i'.1 N'; rw [hia, Nat.mul_comm] at this; omega
      refine ⟨⟨i'.1 % N', Nat.mod_lt _ hN'⟩, Finset.mem_univ _, ?_, ?_⟩
      · simpa [padA, hlt, hieq, hia] using hne
      · exact hieq
    · intro p _ hne
      have hlt : a.1 * N' + p.1 < N := by
        by_contra h; apply hne; apply Finset.sum_eq_zero; intro q' _; simp [padA, h]
      have hdiv : (a.1 * N' + p.1) / N' = a.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hN', Nat.div_eq_of_lt p.2, add_zero]
      have hmod : (a.1 * N' + p.1) % N' = p.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2]
      simp only [hdiv, ↓reduceIte, padA, hlt, true_and]
      refine Finset.sum_congr rfl fun q' _ => ?_
      have : (⟨(a.1 * N' + p.1) % N', Nat.mod_lt _ hN'⟩ : Fin N') = p := Fin.ext hmod
      rw [this]
  have hsumB : ∀ (b c : Fin 3) (l : Fin r),
      (∑ q : Fin m, ∑ j' : Fin N,
        (if q.1 / m' = b.1 ∧ j'.1 / N' = c.1 then
          β l ⟨q.1 % m', Nat.mod_lt _ hm'⟩ ⟨j'.1 % N', Nat.mod_lt _ hN'⟩ else 0) * B q j') =
      ∑ q' : Fin m', ∑ s : Fin N', β l q' s * padB b c B q' s := by
    intro b c l
    have h1 : ∀ q : Fin m,
        (∑ j' : Fin N,
          (if q.1 / m' = b.1 ∧ j'.1 / N' = c.1 then
            β l ⟨q.1 % m', Nat.mod_lt _ hm'⟩ ⟨j'.1 % N', Nat.mod_lt _ hN'⟩ else 0) * B q j') =
        if q.1 / m' = b.1 then
          ∑ s : Fin N', β l ⟨q.1 % m', Nat.mod_lt _ hm'⟩ s *
            (if hs : c.1 * N' + s.1 < N then B q ⟨c.1 * N' + s.1, hs⟩ else 0)
        else 0 := by
      intro q
      by_cases hqb : q.1 / m' = b.1
      · simp only [hqb, true_and, ↓reduceIte]
        symm
        refine Finset.sum_bij_ne_zero (fun s _ hne => ⟨c.1 * N' + s.1, by
          by_contra h; simp [h] at hne⟩) ?_ ?_ ?_ ?_
        · intro s _ _; exact Finset.mem_univ _
        · intro s1 _ _ s2 _ _ heq
          have : c.1 * N' + s1.1 = c.1 * N' + s2.1 := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro j' _ hne
          have hjc : j'.1 / N' = c.1 := by by_contra h; simp [h] at hne
          have hlt : c.1 * N' + j'.1 % N' < N := by
            have := Nat.div_add_mod j'.1 N'; rw [hjc, Nat.mul_comm] at this; omega
          have hjeq : (⟨c.1 * N' + j'.1 % N', hlt⟩ : Fin N) = j' := by
            ext; have := Nat.div_add_mod j'.1 N'; rw [hjc, Nat.mul_comm] at this; omega
          refine ⟨⟨j'.1 % N', Nat.mod_lt _ hN'⟩, Finset.mem_univ _, ?_, hjeq⟩
          simpa [hlt, hjeq, hjc] using hne
        · intro s _ hne
          have hlt : c.1 * N' + s.1 < N := by by_contra h; simp [h] at hne
          have hdiv : (c.1 * N' + s.1) / N' = c.1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hN', Nat.div_eq_of_lt s.2, add_zero]
          have hmod : (c.1 * N' + s.1) % N' = s.1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
          simp [hlt, hdiv, hmod]
      · simp [hqb]
    simp_rw [h1]
    symm
    refine Finset.sum_bij_ne_zero (fun q' _ hne => ⟨b.1 * m' + q'.1, by
      by_contra h
      apply hne
      apply Finset.sum_eq_zero; intro s _
      simp [padB, h]⟩) ?_ ?_ ?_ ?_
    · intro q' _ _; exact Finset.mem_univ _
    · intro q1 _ _ q2 _ _ heq
      have : b.1 * m' + q1.1 = b.1 * m' + q2.1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro q _ hne
      have hqb : q.1 / m' = b.1 := by by_contra h; simp [h] at hne
      have hlt : b.1 * m' + q.1 % m' < m := by
        have := Nat.div_add_mod q.1 m'; rw [hqb, Nat.mul_comm] at this; omega
      have hqeq : (⟨b.1 * m' + q.1 % m', hlt⟩ : Fin m) = q := by
        ext; have := Nat.div_add_mod q.1 m'; rw [hqb, Nat.mul_comm] at this; omega
      refine ⟨⟨q.1 % m', Nat.mod_lt _ hm'⟩, Finset.mem_univ _, ?_, hqeq⟩
      simpa [padB, hlt, hqeq, hqb] using hne
    · intro q' _ hne
      have hlt : b.1 * m' + q'.1 < m := by
        by_contra h; apply hne; apply Finset.sum_eq_zero; intro s _; simp [padB, h]
      have hdiv : (b.1 * m' + q'.1) / m' = b.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm', Nat.div_eq_of_lt q'.2, add_zero]
      have hmod : (b.1 * m' + q'.1) % m' = q'.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q'.2]
      simp only [hdiv, ↓reduceIte, padB, hlt, true_and]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : (⟨(b.1 * m' + q'.1) % m', Nat.mod_lt _ hm'⟩ : Fin m') = q' := Fin.ext hmod
      rw [this]
  -- Now evaluate the RHS sum over ((a, b, c), l)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  -- Only a = ai and c = cj contribute
  rw [Finset.sum_eq_single ai]
  · rw [Fintype.sum_prod_type]
    have hsum_c : ∀ b : Fin 3,
        (∑ c : Fin 3, ∑ l : Fin r,
          (if i.1 / N' = ai.1 ∧ j.1 / N' = c.1 then
            γ ⟨i.1 % N', Nat.mod_lt _ hN'⟩ ⟨j.1 % N', Nat.mod_lt _ hN'⟩ l else 0) *
          (∑ i' : Fin N, ∑ q : Fin m,
            (if i'.1 / N' = ai.1 ∧ q.1 / m' = b.1 then
              α l ⟨i'.1 % N', Nat.mod_lt _ hN'⟩ ⟨q.1 % m', Nat.mod_lt _ hm'⟩ else 0) * A i' q) *
          (∑ q : Fin m, ∑ j' : Fin N,
            (if q.1 / m' = b.1 ∧ j'.1 / N' = c.1 then
              β l ⟨q.1 % m', Nat.mod_lt _ hm'⟩ ⟨j'.1 % N', Nat.mod_lt _ hN'⟩ else 0) * B q j')) =
        (padA ai b A * padB b cj B) ⟨i.1 % N', Nat.mod_lt _ hN'⟩ ⟨j.1 % N', Nat.mod_lt _ hN'⟩ := by
      intro b
      rw [Finset.sum_eq_single cj]
      · have hcond : i.1 / N' = ai.1 ∧ j.1 / N' = cj.1 := ⟨rfl, rfl⟩
        simp only [hcond, and_self, ↓reduceIte]
        have hsum_eq : (∑ l : Fin r,
            γ ⟨i.1 % N', Nat.mod_lt _ hN'⟩ ⟨j.1 % N', Nat.mod_lt _ hN'⟩ l *
            (∑ i' : Fin N, ∑ q : Fin m,
              (if i'.1 / N' = ai.1 ∧ q.1 / m' = b.1 then
                α l ⟨i'.1 % N', Nat.mod_lt _ hN'⟩ ⟨q.1 % m', Nat.mod_lt _ hm'⟩ else 0) * A i' q) *
            (∑ q : Fin m, ∑ j' : Fin N,
              (if q.1 / m' = b.1 ∧ j'.1 / N' = cj.1 then
                β l ⟨q.1 % m', Nat.mod_lt _ hm'⟩ ⟨j'.1 % N', Nat.mod_lt _ hN'⟩ else 0) * B q j')) =
            ∑ l : Fin r,
              γ ⟨i.1 % N', Nat.mod_lt _ hN'⟩ ⟨j.1 % N', Nat.mod_lt _ hN'⟩ l *
              (∑ p : Fin N', ∑ q' : Fin m', α l p q' * padA ai b A p q') *
              (∑ q' : Fin m', ∑ s : Fin N', β l q' s * padB b cj B q' s) :=
          Finset.sum_congr rfl fun l _ =>
            congrArg₂ (· * ·) (congrArg (γ ⟨i.1 % N', Nat.mod_lt _ hN'⟩ ⟨j.1 % N', Nat.mod_lt _ hN'⟩ l * ·) (hsumA ai b l)) (hsumB b cj l)
        exact hsum_eq.trans (hγ (padA ai b A) (padB b cj B) ⟨i.1 % N', Nat.mod_lt _ hN'⟩
          ⟨j.1 % N', Nat.mod_lt _ hN'⟩).symm
      · intro c _ hc
        have hne : j.1 / N' ≠ c.1 := fun h => hc (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ cj) h
    rw [Finset.sum_congr rfl fun b _ => hsum_c b]
    simp only [Matrix.mul_apply]
    -- Sum over b : Fin 3 and q' : Fin m' equals sum over q : Fin m
    have hprod_eq :
        (∑ b : Fin 3, ∑ q' : Fin m',
          padA ai b A ⟨i.1 % N', Nat.mod_lt _ hN'⟩ q' * padB b cj B q' ⟨j.1 % N', Nat.mod_lt _ hN'⟩) =
        ∑ p : Fin 3 × Fin m',
          padA ai p.1 A ⟨i.1 % N', Nat.mod_lt _ hN'⟩ p.2 * padB p.1 cj B p.2 ⟨j.1 % N', Nat.mod_lt _ hN'⟩ :=
      (Fintype.sum_prod_type fun p : Fin 3 × Fin m' =>
        padA ai p.1 A ⟨i.1 % N', Nat.mod_lt _ hN'⟩ p.2 * padB p.1 cj B p.2 ⟨j.1 % N', Nat.mod_lt _ hN'⟩).symm
    refine Eq.trans ?_ hprod_eq.symm
    symm
    refine Finset.sum_bij_ne_zero (fun p _ hne => ⟨p.1.1 * m' + p.2.1, by
      by_contra h; simp [padA, h] at hne⟩) ?_ ?_ ?_ ?_
    · intro p _ _; exact Finset.mem_univ _
    · intro p1 _ _ p2 _ _ heq
      have hval : p1.1.1 * m' + p1.2.1 = p2.1.1 * m' + p2.2.1 := congrArg Fin.val heq
      have hd1 : (p1.1.1 * m' + p1.2.1) / m' = p1.1.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm', Nat.div_eq_of_lt p1.2.2, add_zero]
      have hd2 : (p2.1.1 * m' + p2.2.1) / m' = p2.1.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm', Nat.div_eq_of_lt p2.2.2, add_zero]
      have hm1 : (p1.1.1 * m' + p1.2.1) % m' = p1.2.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p1.2.2]
      have hm2 : (p2.1.1 * m' + p2.2.1) % m' = p2.2.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p2.2.2]
      rw [hval] at hd1 hm1
      exact Prod.ext (Fin.ext (hd1.symm.trans hd2)) (Fin.ext (hm1.symm.trans hm2))
    · intro q _ hne
      have hq3 : q.1 / m' < 3 := Nat.div_lt_of_lt_mul (by omega)
      let bq : Fin 3 := ⟨q.1 / m', hq3⟩
      let q' : Fin m' := ⟨q.1 % m', Nat.mod_lt _ hm'⟩
      have hlti : ai.1 * N' + i.1 % N' < N := by
        simp only [ai]; have := Nat.div_add_mod i.1 N'; rw [Nat.mul_comm] at this; omega
      have hltj : cj.1 * N' + j.1 % N' < N := by
        simp only [cj]; have := Nat.div_add_mod j.1 N'; rw [Nat.mul_comm] at this; omega
      have hltq : bq.1 * m' + q'.1 < m := by
        simp only [bq, q']; have := Nat.div_add_mod q.1 m'; rw [Nat.mul_comm] at this; omega
      have hieq : (⟨ai.1 * N' + i.1 % N', hlti⟩ : Fin N) = i := by
        ext; simp only [ai]; have := Nat.div_add_mod i.1 N'; rw [Nat.mul_comm] at this; omega
      have hjeq : (⟨cj.1 * N' + j.1 % N', hltj⟩ : Fin N) = j := by
        ext; simp only [cj]; have := Nat.div_add_mod j.1 N'; rw [Nat.mul_comm] at this; omega
      have hqeq : (⟨bq.1 * m' + q'.1, hltq⟩ : Fin m) = q := by
        ext; simp only [bq, q']; have := Nat.div_add_mod q.1 m'; rw [Nat.mul_comm] at this; omega
      refine ⟨(bq, q'), Finset.mem_univ _, ?_, hqeq⟩
      simpa [padA, padB, hlti, hltj, hltq, hieq, hjeq, hqeq] using hne
    · intro p _ hne
      have hlti : ai.1 * N' + i.1 % N' < N := by
        simp only [ai]; have := Nat.div_add_mod i.1 N'; rw [Nat.mul_comm] at this; omega
      have hltj : cj.1 * N' + j.1 % N' < N := by
        simp only [cj]; have := Nat.div_add_mod j.1 N'; rw [Nat.mul_comm] at this; omega
      have hltq : p.1.1 * m' + p.2.1 < m := by
        by_contra h; simp [padA, h] at hne
      have hieq : (⟨ai.1 * N' + i.1 % N', hlti⟩ : Fin N) = i := by
        ext; simp only [ai]; have := Nat.div_add_mod i.1 N'; rw [Nat.mul_comm] at this; omega
      have hjeq : (⟨cj.1 * N' + j.1 % N', hltj⟩ : Fin N) = j := by
        ext; simp only [cj]; have := Nat.div_add_mod j.1 N'; rw [Nat.mul_comm] at this; omega
      simp [padA, padB, hlti, hltj, hltq, hieq, hjeq]
  · intro a _ ha
    have hne : i.1 / N' ≠ a.1 := fun h => ha (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ ai) h

/-! ## 3. Arithmetic Circuit Builder & Recursive Block Multiplication -/

namespace ArithBuilder

/-- Monotone embedding of operands into a larger wire prefix. -/
def liftOp {nIn k m : ℕ} (h : k ≤ m) : Operand nIn k → Operand nIn m
  | .inp i => .inp i
  | .const c => .const c
  | .wire j => .wire ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩

/-- Monotone embedding of gates. -/
def liftGate {nIn k m : ℕ} (h : k ≤ m) : ArithGate nIn k → ArithGate nIn m
  | .add u v => .add (liftOp h u) (liftOp h v)
  | .sub u v => .sub (liftOp h u) (liftOp h v)
  | .mul u v => .mul (liftOp h u) (liftOp h v)

/-- Remap operands of a circuit `C` into a host circuit with `nIn'` inputs and base offset `base`. -/
def remapOp {nIn nIn' base k : ℕ} (inOps : Fin nIn → Operand nIn' base) :
    Operand nIn k → Operand nIn' (base + k)
  | .inp i => liftOp (Nat.le_add_right base k) (inOps i)
  | .const c => .const c
  | .wire j => .wire ⟨base + j.1, Nat.add_lt_add_left j.2 base⟩

def remapGate {nIn nIn' base k : ℕ} (inOps : Fin nIn → Operand nIn' base) :
    ArithGate nIn k → ArithGate nIn' (base + k)
  | .add u v => .add (remapOp inOps u) (remapOp inOps v)
  | .sub u v => .sub (remapOp inOps u) (remapOp inOps v)
  | .mul u v => .mul (remapOp inOps u) (remapOp inOps v)

/-- A gate prefix builder (an `ArithCircuit` without designated outputs yet). -/
structure State (nIn : ℕ) where
  size : ℕ
  gates : (k : Fin size) → ArithGate nIn k.1

def empty (nIn : ℕ) : State nIn := ⟨0, fun k => Fin.elim0 k⟩

def State.evalPrefix {nIn : ℕ} (S : State nIn) (x : Fin nIn → ℝ) :
    (m : ℕ) → m ≤ S.size → Fin m → ℝ
  | 0, _, j => Fin.elim0 j
  | m + 1, hm, j =>
      let prev := S.evalPrefix x m (Nat.le_of_succ_le hm)
      if h : j.1 < m then
        prev ⟨j.1, h⟩
      else
        match S.gates ⟨m, hm⟩ with
        | .add u v => ArithCircuit.evalOp x prev u + ArithCircuit.evalOp x prev v
        | .sub u v => ArithCircuit.evalOp x prev u - ArithCircuit.evalOp x prev v
        | .mul u v => ArithCircuit.evalOp x prev u * ArithCircuit.evalOp x prev v

def State.evalOp {nIn : ℕ} (S : State nIn) (x : Fin nIn → ℝ) (op : Operand nIn S.size) : ℝ :=
  ArithCircuit.evalOp x (S.evalPrefix x S.size le_rfl) op

def State.toCircuit {nOut nIn : ℕ} (S : State nIn) (outputs : Fin nOut → Operand nIn S.size) :
    ArithCircuit nOut nIn :=
  ⟨S.size, S.gates, outputs⟩

lemma evalPrefix_toCircuit {nOut nIn : ℕ} (S : State nIn)
    (outputs : Fin nOut → Operand nIn S.size) (x : Fin nIn → ℝ) :
    ∀ m (hm : m ≤ S.size), (S.toCircuit outputs).evalPrefix x m hm = S.evalPrefix x m hm := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    ext j
    have hm' : m + 1 ≤ (S.toCircuit outputs).size := hm
    have hih : (S.toCircuit outputs).evalPrefix x m (Nat.le_of_succ_le hm') =
        S.evalPrefix x m (Nat.le_of_succ_le hm) := ih (Nat.le_of_succ_le hm)
    show (S.toCircuit outputs).evalPrefix x (m + 1) hm' j = S.evalPrefix x (m + 1) hm j
    rw [ArithCircuit.evalPrefix.eq_def, State.evalPrefix.eq_def]
    dsimp only
    split_ifs with hlt
    · exact congrFun hih ⟨j.1, hlt⟩
    · have hgates : (S.toCircuit outputs).gates ⟨m, hm'⟩ = S.gates ⟨m, hm⟩ := rfl
      rw [hgates]
      cases S.gates ⟨m, hm⟩ <;> simp only [hih]

lemma eval_toCircuit {nOut nIn : ℕ} (S : State nIn)
    (outputs : Fin nOut → Operand nIn S.size) (x : Fin nIn → ℝ) (o : Fin nOut) :
    (S.toCircuit outputs).eval x o = S.evalOp x (outputs o) := by
  change ArithCircuit.evalOp x ((S.toCircuit outputs).evalPrefix x S.size le_rfl) (outputs o) =
    ArithCircuit.evalOp x (S.evalPrefix x S.size le_rfl) (outputs o)
  rw [evalPrefix_toCircuit]

lemma evalPrefix_congr {nIn : ℕ} (S₁ S₂ : State nIn) (x : Fin nIn → ℝ)
    (m : ℕ) (h1 : m ≤ S₁.size) (h2 : m ≤ S₂.size)
    (hg : ∀ (k : ℕ) (hk : k < m), S₁.gates ⟨k, Nat.lt_of_lt_of_le hk h1⟩ =
      S₂.gates ⟨k, Nat.lt_of_lt_of_le hk h2⟩) :
    S₁.evalPrefix x m h1 = S₂.evalPrefix x m h2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext j
    simp only [State.evalPrefix]
    have hprev := ih (Nat.le_of_succ_le h1) (Nat.le_of_succ_le h2)
      (fun k hk => hg k (Nat.lt_succ_of_lt hk))
    rw [hprev]
    split_ifs with hlt
    · rfl
    · have hgm : S₁.gates ⟨m, h1⟩ = S₂.gates ⟨m, h2⟩ := hg m (Nat.lt_succ_self m)
      rw [hgm]
      cases S₂.gates ⟨m, h2⟩ <;> rfl

lemma evalPrefix_lt {nIn : ℕ} (S : State nIn) (x : Fin nIn → ℝ)
    {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ S.size) (j : Fin m₁) :
    S.evalPrefix x m₂ h2 ⟨j.1, Nat.lt_of_lt_of_le j.2 h12⟩ =
      S.evalPrefix x m₁ (le_trans h12 h2) j := by
  induction h12 with
  | refl => rfl
  | step h ih =>
    rename_i k
    simp only [State.evalPrefix, show j.1 < k from Nat.lt_of_lt_of_le j.2 h, ↓reduceDIte]
    exact ih (Nat.le_of_succ_le h2)

lemma evalOp_liftOp {nIn : ℕ} (S : State nIn) (x : Fin nIn → ℝ)
    {k : ℕ} (hk : k ≤ S.size) (op : Operand nIn k) :
    S.evalOp x (liftOp hk op) = ArithCircuit.evalOp x (S.evalPrefix x k hk) op := by
  cases op with
  | inp i => rfl
  | const c => rfl
  | wire j => exact evalPrefix_lt S x hk le_rfl j

/-- Push a single gate onto `State`. -/
def State.push {nIn : ℕ} (S : State nIn) (g : ArithGate nIn S.size) : State nIn where
  size := S.size + 1
  gates k := if h : k.1 < S.size then S.gates ⟨k.1, h⟩ else by
    have heq : S.size = k.1 := by omega
    exact heq ▸ g

lemma evalPrefix_push {nIn : ℕ} (S : State nIn) (g : ArithGate nIn S.size) (x : Fin nIn → ℝ) :
    (S.push g).evalPrefix x S.size (Nat.le_succ S.size) = S.evalPrefix x S.size le_rfl := by
  apply evalPrefix_congr
  intro k hk
  simp [State.push, hk]

lemma evalOp_push_lift {nIn : ℕ} (S : State nIn) (g : ArithGate nIn S.size)
    (x : Fin nIn → ℝ) (op : Operand nIn S.size) :
    (S.push g).evalOp x (liftOp (Nat.le_succ S.size) op) = S.evalOp x op :=
  (evalOp_liftOp (S.push g) x (Nat.le_succ S.size) op).trans (by rw [evalPrefix_push]; rfl)

lemma evalOp_push_last {nIn : ℕ} (S : State nIn) (g : ArithGate nIn S.size) (x : Fin nIn → ℝ) :
    (S.push g).evalOp x (.wire ⟨S.size, Nat.lt_succ_self S.size⟩) =
      match g with
      | .add u v => S.evalOp x u + S.evalOp x v
      | .sub u v => S.evalOp x u - S.evalOp x v
      | .mul u v => S.evalOp x u * S.evalOp x v := by
  change (S.push g).evalPrefix x (S.size + 1) le_rfl ⟨S.size, Nat.lt_succ_self S.size⟩ = _
  simp only [State.evalPrefix, lt_irrefl, ↓reduceDIte]
  rw [evalPrefix_push]
  have hgate : (S.push g).gates ⟨S.size, Nat.lt_succ_self S.size⟩ = g := by
    simp [State.push]
  rw [hgate]
  cases g <;> rfl

/-- Add a linear combination `∑ (c, op) ∈ terms, c * evalOp op` using at most `2 * terms.length` gates. -/
def addLinearComb {nIn : ℕ} (S : State nIn) :
    (terms : List (ℝ × Operand nIn S.size)) →
    Σ S' : State nIn, Operand nIn S'.size × PLift (S.size ≤ S'.size)
  | [] => ⟨S, .const 0, ⟨le_rfl⟩⟩
  | (c, op) :: rest =>
      let S1 := S.push (.mul (.const c) op)
      let prodOp : Operand nIn S1.size := .wire ⟨S.size, Nat.lt_succ_self S.size⟩
      let hS1 : S.size ≤ S1.size := Nat.le_succ S.size
      let rest' : List (ℝ × Operand nIn S1.size) := rest.map fun p => (p.1, liftOp hS1 p.2)
      let ⟨S2, sumOp, ⟨h12⟩⟩ := addLinearComb S1 rest'
      let S3 := S2.push (.add (liftOp h12 prodOp) sumOp)
      ⟨S3, .wire ⟨S2.size, Nat.lt_succ_self S2.size⟩,
        ⟨le_trans (Nat.le_succ S.size) (le_trans h12 (Nat.le_succ S2.size))⟩⟩
termination_by terms => terms.length
decreasing_by simp only [List.length_map, List.length_cons]; omega

lemma addLinearComb_size {nIn : ℕ} (S : State nIn)
    (terms : List (ℝ × Operand nIn S.size)) :
    (addLinearComb S terms).1.size = S.size + 2 * terms.length := by
  match terms with
  | [] => simp [addLinearComb]
  | (c, op) :: tl =>
    simp only [addLinearComb, List.length_cons]
    let S1 := S.push (.mul (.const c) op)
    let hS1 : S.size ≤ S1.size := Nat.le_succ S.size
    let rest' : List (ℝ × Operand nIn S1.size) := tl.map fun p => (p.1, liftOp hS1 p.2)
    have h := addLinearComb_size S1 rest'
    simp only [rest', List.length_map, S1, State.push] at h ⊢
    omega
termination_by terms.length
decreasing_by simp only [List.length_map, List.length_cons]; omega

lemma addLinearComb_gates_eq {nIn : ℕ} (S : State nIn)
    (terms : List (ℝ × Operand nIn S.size))
    (k : ℕ) (hk : k < S.size) :
    (addLinearComb S terms).1.gates
      ⟨k, Nat.lt_of_lt_of_le hk (addLinearComb S terms).2.2.down⟩ = S.gates ⟨k, hk⟩ := by
  match terms with
  | [] => rw [addLinearComb]
  | (c, op) :: tl =>
    rw [addLinearComb]
    dsimp only
    set S1 := S.push (.mul (.const c) op)
    let hS1 : S.size ≤ S1.size := Nat.le_succ S.size
    set rest' : List (ℝ × Operand nIn S1.size) := tl.map fun p => (p.1, liftOp hS1 p.2)
    have h12 : S1.size ≤ (addLinearComb S1 rest').1.size := (addLinearComb S1 rest').2.2.down
    have hk1 : k < S1.size := Nat.lt_succ_of_lt hk
    have hk2 : k < (addLinearComb S1 rest').1.size := Nat.lt_of_lt_of_le hk1 h12
    change (if h : k < (addLinearComb S1 rest').1.size then
      (addLinearComb S1 rest').1.gates ⟨k, h⟩ else _) = S.gates ⟨k, hk⟩
    simp only [hk2, ↓reduceDIte]
    rw [addLinearComb_gates_eq S1 rest' k hk1]
    simp [S1, State.push, hk]
termination_by terms.length
decreasing_by simp only [List.length_map, List.length_cons]; omega

lemma addLinearComb_eval {nIn : ℕ} (S : State nIn)
    (terms : List (ℝ × Operand nIn S.size)) (x : Fin nIn → ℝ) :
    (addLinearComb S terms).1.evalOp x (addLinearComb S terms).2.1 =
      (terms.map fun p => p.1 * S.evalOp x p.2).sum := by
  match terms with
  | [] => rw [addLinearComb]; rfl
  | (c, op) :: tl =>
    rw [addLinearComb]
    simp only [List.map_cons, List.sum_cons]
    set S1 := S.push (.mul (.const c) op)
    let hS1 : S.size ≤ S1.size := Nat.le_succ S.size
    set rest' : List (ℝ × Operand nIn S1.size) := tl.map fun p => (p.1, liftOp hS1 p.2)
    set res := addLinearComb S1 rest'
    rw [evalOp_push_last]
    dsimp only
    have hsum := addLinearComb_eval S1 rest' x
    have hmap : (rest'.map fun p => p.1 * S1.evalOp x p.2) =
        (tl.map fun p => p.1 * S.evalOp x p.2) := by
      simp only [rest', List.map_map]
      congr 1; funext p
      simp only [Function.comp_apply]
      rw [evalOp_push_lift]
    rw [hmap] at hsum
    have hprod : res.1.evalOp x (liftOp res.2.2.down (.wire ⟨S.size, Nat.lt_succ_self S.size⟩)) =
        c * S.evalOp x op := by
      rw [evalOp_liftOp]
      have hcongr : res.1.evalPrefix x S1.size res.2.2.down = S1.evalPrefix x S1.size le_rfl :=
        evalPrefix_congr _ _ _ _ _ _ fun k hk => addLinearComb_gates_eq S1 rest' k hk
      rw [hcongr]
      exact evalOp_push_last S (.mul (.const c) op) x
    rw [hprod, hsum]
termination_by terms.length
decreasing_by simp only [List.length_map, List.length_cons]; omega

/-- Embed an existing `ArithCircuit` into `State` by appending its `C.size` gates. -/
def addCircuit {nOut mIn nIn : ℕ} (S : State nIn) (C : ArithCircuit nOut mIn)
    (inOps : Fin mIn → Operand nIn S.size) :
    Σ S' : State nIn, (Fin nOut → Operand nIn S'.size) × PLift (S.size ≤ S'.size) :=
  let S' : State nIn :=
    { size := S.size + C.size
      gates := fun k =>
        if h : k.1 < S.size then
          S.gates ⟨k.1, h⟩
        else
          let j := k.1 - S.size
          have hj : j < C.size := by omega
          have heq : S.size + j = k.1 := by omega
          heq ▸ remapGate inOps (C.gates ⟨j, hj⟩) }
  ⟨S', fun o => remapOp inOps (C.outputs o), ⟨Nat.le_add_right S.size C.size⟩⟩

lemma addCircuit_size {nOut mIn nIn : ℕ} (S : State nIn) (C : ArithCircuit nOut mIn)
    (inOps : Fin mIn → Operand nIn S.size) :
    (addCircuit S C inOps).1.size = S.size + C.size := rfl

lemma addCircuit_gates_lt {nOut mIn nIn : ℕ} (S : State nIn) (C : ArithCircuit nOut mIn)
    (inOps : Fin mIn → Operand nIn S.size) (k : ℕ) (hk : k < S.size) :
    (addCircuit S C inOps).1.gates ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)⟩ =
      S.gates ⟨k, hk⟩ := by
  simp [addCircuit, hk]

lemma addCircuit_eval {nOut mIn nIn : ℕ} (S : State nIn) (C : ArithCircuit nOut mIn)
    (inOps : Fin mIn → Operand nIn S.size) (x : Fin nIn → ℝ) (o : Fin nOut) :
    (addCircuit S C inOps).1.evalOp x ((addCircuit S C inOps).2.1 o) =
      C.eval (fun i => S.evalOp x (inOps i)) o := by
  set S' := (addCircuit S C inOps).1
  set y : Fin mIn → ℝ := fun i => S.evalOp x (inOps i)
  -- First, prefix S.size of S' matches S
  have hbase : S'.evalPrefix x S.size (Nat.le_add_right _ _) = S.evalPrefix x S.size le_rfl :=
    evalPrefix_congr _ _ _ _ _ _ fun k hk => addCircuit_gates_lt S C inOps k hk
  -- Next, by induction on m ≤ C.size, prefix S.size + m of S' matches C's prefix m
  have hpref : ∀ (m : ℕ) (hm : m ≤ C.size) (j : Fin m),
      S'.evalPrefix x (S.size + m) (Nat.add_le_add_left hm S.size)
        ⟨S.size + j.1, Nat.add_lt_add_left j.2 S.size⟩ =
      C.evalPrefix y m hm j := by
    intro m
    induction m with
    | zero => intro _ j; exact Fin.elim0 j
    | succ m ih =>
      intro hm j
      have hEvalRemap : ∀ (op : Operand mIn m),
          ArithCircuit.evalOp x (S'.evalPrefix x (S.size + m)
            (Nat.add_le_add_left (Nat.le_of_succ_le hm) S.size)) (remapOp inOps op) =
          ArithCircuit.evalOp y (C.evalPrefix y m (Nat.le_of_succ_le hm)) op := by
        intro op
        cases op with
        | inp i =>
          simp only [remapOp, ArithCircuit.evalOp, y, State.evalOp]
          cases h_in : inOps i with
          | inp idx => rfl
          | const c => rfl
          | wire w =>
            simp only [liftOp]
            exact (evalPrefix_lt S' x (Nat.le_add_right S.size m)
              (Nat.add_le_add_left (Nat.le_of_succ_le hm) S.size) w).trans (congrFun hbase w)
        | const c => rfl
        | wire w =>
          simp only [remapOp, ArithCircuit.evalOp]
          exact ih (Nat.le_of_succ_le hm) w
      change S'.evalPrefix x ((S.size + m) + 1) (Nat.add_le_add_left hm S.size)
        ⟨S.size + j.1, Nat.add_lt_add_left j.2 S.size⟩ = C.evalPrefix y (m + 1) hm j
      by_cases hlt : j.1 < m
      · have hlt' : S.size + j.1 < S.size + m := Nat.add_lt_add_left hlt S.size
        simp only [State.evalPrefix, hlt', ↓reduceDIte, ArithCircuit.evalPrefix, hlt]
        exact ih (Nat.le_of_succ_le hm) ⟨j.1, hlt⟩
      · have hjeq : j.1 = m := by omega
        have hlt' : ¬ (S.size + j.1 < S.size + m) := by omega
        simp only [State.evalPrefix, hlt', ↓reduceDIte, ArithCircuit.evalPrefix, hlt]
        have hgate : S'.gates ⟨S.size + m, Nat.add_lt_add_left hm S.size⟩ =
            remapGate inOps (C.gates ⟨m, hm⟩) := by
          simp only [S', addCircuit, show ¬ (S.size + m < S.size) by omega, ↓reduceDIte]
          have hcast : ∀ (m' : ℕ) (hm' : m' < C.size) (heq : S.size + m' = S.size + m),
              heq ▸ remapGate inOps (C.gates ⟨m', hm'⟩) = remapGate inOps (C.gates ⟨m, hm⟩) := by
            intro m' hm' heq
            have : m' = m := Nat.add_left_cancel heq
            subst this
            rfl
          exact hcast (S.size + m - S.size) _ _
        rw [hgate]
        cases hcg : C.gates ⟨m, hm⟩ with
        | add u v => simp only [remapGate, hEvalRemap]
        | sub u v => simp only [remapGate, hEvalRemap]
        | mul u v => simp only [remapGate, hEvalRemap]
  -- Evaluate the output operand
  change ArithCircuit.evalOp x (S'.evalPrefix x (S.size + C.size) le_rfl) (remapOp inOps (C.outputs o)) =
    ArithCircuit.evalOp y (C.evalPrefix y C.size le_rfl) (C.outputs o)
  cases ho : C.outputs o with
  | inp i =>
    simp only [remapOp, ArithCircuit.evalOp, y, State.evalOp]
    cases h_in : inOps i with
    | inp idx => rfl
    | const c => rfl
    | wire w =>
      simp only [liftOp]
      exact (evalPrefix_lt S' x (Nat.le_add_right S.size C.size) le_rfl w).trans (congrFun hbase w)
  | const c => rfl
  | wire w =>
    simp only [remapOp, ArithCircuit.evalOp]
    exact hpref C.size le_rfl w

/-- Batch-add `M` linear combinations over operands of `S`. -/
def addManyLinearCombs {nIn : ℕ} :
    (M : ℕ) → (S : State nIn) → (Fin M → List (ℝ × Operand nIn S.size)) →
    Σ S' : State nIn, (Fin M → Operand nIn S'.size) × PLift (S.size ≤ S'.size)
  | 0, S, _ => ⟨S, Fin.elim0, ⟨le_rfl⟩⟩
  | M + 1, S, terms =>
      let res1 := addLinearComb S (terms 0)
      let restTerms : Fin M → List (ℝ × Operand nIn res1.1.size) := fun i =>
        (terms i.succ).map fun p => (p.1, liftOp res1.2.2.down p.2)
      let res2 := addManyLinearCombs M res1.1 restTerms
      let ops : Fin (M + 1) → Operand nIn res2.1.size :=
        Fin.cons (liftOp res2.2.2.down res1.2.1) res2.2.1
      ⟨res2.1, ops, ⟨le_trans res1.2.2.down res2.2.2.down⟩⟩

lemma addManyLinearCombs_size_le {nIn : ℕ} (M B : ℕ) (S : State nIn)
    (terms : Fin M → List (ℝ × Operand nIn S.size))
    (hB : ∀ i : Fin M, (terms i).length ≤ B) :
    (addManyLinearCombs M S terms).1.size ≤ S.size + 2 * B * M := by
  induction M generalizing S with
  | zero => simp [addManyLinearCombs]
  | succ M ih =>
    simp only [addManyLinearCombs]
    set res1 := addLinearComb S (terms 0)
    set restTerms : Fin M → List (ℝ × Operand nIn res1.1.size) := fun i =>
      (terms i.succ).map fun p => (p.1, liftOp res1.2.2.down p.2)
    have h1 : res1.1.size = S.size + 2 * (terms 0).length := addLinearComb_size S (terms 0)
    have h0 : (terms 0).length ≤ B := hB 0
    have h2 := ih res1.1 restTerms (fun i => by simpa [restTerms] using hB i.succ)
    have hmul : 2 * B * (M + 1) = 2 * B + 2 * B * M := by ring
    change (addManyLinearCombs M res1.1 restTerms).1.size ≤ S.size + 2 * B * (M + 1)
    omega

lemma addManyLinearCombs_gates_lt {nIn : ℕ} (M : ℕ) (S : State nIn)
    (terms : Fin M → List (ℝ × Operand nIn S.size)) (k : ℕ) (hk : k < S.size) :
    (addManyLinearCombs M S terms).1.gates
      ⟨k, Nat.lt_of_lt_of_le hk (addManyLinearCombs M S terms).2.2.down⟩ = S.gates ⟨k, hk⟩ := by
  induction M generalizing S with
  | zero => rfl
  | succ M ih =>
    simp only [addManyLinearCombs]
    set res1 := addLinearComb S (terms 0)
    set restTerms : Fin M → List (ℝ × Operand nIn res1.1.size) := fun i =>
      (terms i.succ).map fun p => (p.1, liftOp res1.2.2.down p.2)
    have hk1 : k < res1.1.size := Nat.lt_of_lt_of_le hk res1.2.2.down
    rw [ih res1.1 restTerms hk1]
    exact addLinearComb_gates_eq S (terms 0) k hk

lemma addManyLinearCombs_eval {nIn : ℕ} (M : ℕ) (S : State nIn)
    (terms : Fin M → List (ℝ × Operand nIn S.size)) (x : Fin nIn → ℝ) (i : Fin M) :
    (addManyLinearCombs M S terms).1.evalOp x ((addManyLinearCombs M S terms).2.1 i) =
      ((terms i).map fun p => p.1 * S.evalOp x p.2).sum := by
  induction M generalizing S with
  | zero => exact Fin.elim0 i
  | succ M ih =>
    simp only [addManyLinearCombs]
    set res1 := addLinearComb S (terms 0)
    set restTerms : Fin M → List (ℝ × Operand nIn res1.1.size) := fun i =>
      (terms i.succ).map fun p => (p.1, liftOp res1.2.2.down p.2)
    set res2 := addManyLinearCombs M res1.1 restTerms
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]
      rw [evalOp_liftOp]
      have hcongr : res2.1.evalPrefix x res1.1.size res2.2.2.down =
          res1.1.evalPrefix x res1.1.size le_rfl :=
        evalPrefix_congr _ _ _ _ _ _ fun k hk => addManyLinearCombs_gates_lt M res1.1 restTerms k hk
      rw [hcongr]
      exact addLinearComb_eval S (terms 0) x
    · intro j
      simp only [Fin.cons_succ]
      rw [ih res1.1 restTerms j]
      simp only [restTerms, List.map_map]
      congr 1; apply List.map_congr_left; intro p _
      simp only [Function.comp_apply]
      have hcongr : res1.1.evalPrefix x S.size res1.2.2.down = S.evalPrefix x S.size le_rfl :=
        evalPrefix_congr _ _ _ _ _ _ fun k hk => addLinearComb_gates_eq S (terms 0) k hk
      rw [evalOp_liftOp, hcongr]; rfl

/-- Batch-add `R` copies of `C` applied to `inOps l` (operands of `S`). -/
def addManyCircuits {nOut mIn nIn : ℕ} :
    (R : ℕ) → (S : State nIn) → (C : ArithCircuit nOut mIn) →
    (Fin R → Fin mIn → Operand nIn S.size) →
    Σ S' : State nIn, (Fin R → Fin nOut → Operand nIn S'.size) × PLift (S.size ≤ S'.size)
  | 0, S, _, _ => ⟨S, Fin.elim0, ⟨le_rfl⟩⟩
  | R + 1, S, C, inOps =>
      let res1 := addCircuit S C (inOps 0)
      let restIn : Fin R → Fin mIn → Operand nIn res1.1.size := fun l j =>
        liftOp res1.2.2.down (inOps l.succ j)
      let res2 := addManyCircuits R res1.1 C restIn
      let ops : Fin (R + 1) → Fin nOut → Operand nIn res2.1.size :=
        Fin.cons (fun o => liftOp res2.2.2.down (res1.2.1 o)) res2.2.1
      ⟨res2.1, ops, ⟨le_trans res1.2.2.down res2.2.2.down⟩⟩

lemma addManyCircuits_size {nOut mIn nIn : ℕ} (R : ℕ) (S : State nIn)
    (C : ArithCircuit nOut mIn) (inOps : Fin R → Fin mIn → Operand nIn S.size) :
    (addManyCircuits R S C inOps).1.size = S.size + R * C.size := by
  induction R generalizing S with
  | zero => simp [addManyCircuits]
  | succ R ih =>
    simp only [addManyCircuits]
    have h := ih (addCircuit S C (inOps 0)).1
      (fun l j => liftOp (addCircuit S C (inOps 0)).2.2.down (inOps l.succ j))
    rw [h, addCircuit_size]; ring

lemma addManyCircuits_gates_lt {nOut mIn nIn : ℕ} (R : ℕ) (S : State nIn)
    (C : ArithCircuit nOut mIn) (inOps : Fin R → Fin mIn → Operand nIn S.size)
    (k : ℕ) (hk : k < S.size) :
    (addManyCircuits R S C inOps).1.gates
      ⟨k, Nat.lt_of_lt_of_le hk (addManyCircuits R S C inOps).2.2.down⟩ = S.gates ⟨k, hk⟩ := by
  induction R generalizing S with
  | zero => rfl
  | succ R ih =>
    simp only [addManyCircuits]
    set res1 := addCircuit S C (inOps 0)
    have hk1 : k < res1.1.size := Nat.lt_of_lt_of_le hk res1.2.2.down
    rw [ih res1.1 _ hk1]
    exact addCircuit_gates_lt S C (inOps 0) k hk

lemma addManyCircuits_eval {nOut mIn nIn : ℕ} (R : ℕ) (S : State nIn)
    (C : ArithCircuit nOut mIn) (inOps : Fin R → Fin mIn → Operand nIn S.size)
    (x : Fin nIn → ℝ) (l : Fin R) (o : Fin nOut) :
    (addManyCircuits R S C inOps).1.evalOp x ((addManyCircuits R S C inOps).2.1 l o) =
      C.eval (fun j => S.evalOp x (inOps l j)) o := by
  induction R generalizing S with
  | zero => exact Fin.elim0 l
  | succ R ih =>
    simp only [addManyCircuits]
    set res1 := addCircuit S C (inOps 0)
    set restIn : Fin R → Fin mIn → Operand nIn res1.1.size := fun l j =>
      liftOp res1.2.2.down (inOps l.succ j)
    set res2 := addManyCircuits R res1.1 C restIn
    refine Fin.cases ?_ ?_ l
    · simp only [Fin.cons_zero]
      rw [evalOp_liftOp]
      have hcongr : res2.1.evalPrefix x res1.1.size res2.2.2.down =
          res1.1.evalPrefix x res1.1.size le_rfl :=
        evalPrefix_congr _ _ _ _ _ _ fun k hk => addManyCircuits_gates_lt R res1.1 C restIn k hk
      rw [hcongr]
      exact addCircuit_eval S C (inOps 0) x o
    · intro l'
      simp only [Fin.cons_succ]
      rw [ih res1.1 restIn l']
      congr 1; funext j
      have hcongr : res1.1.evalPrefix x S.size res1.2.2.down = S.evalPrefix x S.size le_rfl :=
        evalPrefix_congr _ _ _ _ _ _ fun k hk => addCircuit_gates_lt S C (inOps 0) k hk
      simp only [restIn]
      rw [evalOp_liftOp, hcongr]; rfl

end ArithBuilder

/-- Zero-pad an `N × m` by `m × N` circuit into any smaller `M × m'`. -/
lemma matMulComputes_zero_pad {N m M m' : ℕ} (hM : M ≤ N) (hm' : m' ≤ m)
    (C : ArithCircuit (N * N) (N * m + m * N)) (hC : MatMulComputes N m C) :
    ∃ C' : ArithCircuit (M * M) (M * m' + m' * M),
      MatMulComputes M m' C' ∧ C'.size = C.size := by
  let inOps : Fin (N * m + m * N) → Operand (M * m' + m' * M) (ArithBuilder.empty (M * m' + m' * M)).size := fun idx =>
    match finSumFinEquiv.symm idx with
    | .inl p =>
        let q := finProdFinEquiv.symm p
        if h : q.1.1 < M ∧ q.2.1 < m' then
          .inp (finSumFinEquiv (.inl (finProdFinEquiv (⟨q.1.1, h.1⟩, ⟨q.2.1, h.2⟩))))
        else .const 0
    | .inr p =>
        let q := finProdFinEquiv.symm p
        if h : q.1.1 < m' ∧ q.2.1 < M then
          .inp (finSumFinEquiv (.inr (finProdFinEquiv (⟨q.1.1, h.1⟩, ⟨q.2.1, h.2⟩))))
        else .const 0
  let res := ArithBuilder.addCircuit (ArithBuilder.empty (M * m' + m' * M)) C inOps
  let outOps : Fin (M * M) → Operand (M * m' + m' * M) res.1.size := fun p =>
    let q := finProdFinEquiv.symm p
    res.2.1 (finProdFinEquiv (⟨q.1.1, Nat.lt_of_lt_of_le q.1.2 hM⟩,
      ⟨q.2.1, Nat.lt_of_lt_of_le q.2.2 hM⟩))
  refine ⟨res.1.toCircuit outOps, ?_, by
    change res.1.size = C.size
    dsimp only [res]
    rw [ArithBuilder.addCircuit_size]
    simp [ArithBuilder.empty]⟩
  intro A B i j
  rw [ArithBuilder.eval_toCircuit]
  simp only [outOps, Equiv.symm_apply_apply]
  dsimp only [res]
  rw [ArithBuilder.addCircuit_eval]
  let A' : Matrix (Fin N) (Fin m) ℝ := fun p q =>
    if h : p.1 < M ∧ q.1 < m' then A ⟨p.1, h.1⟩ ⟨q.1, h.2⟩ else 0
  let B' : Matrix (Fin m) (Fin N) ℝ := fun q s =>
    if h : q.1 < m' ∧ s.1 < M then B ⟨q.1, h.1⟩ ⟨s.1, h.2⟩ else 0
  have hpack : (fun idx => (ArithBuilder.empty _).evalOp (packMatMul A B) (inOps idx)) =
      packMatMul A' B' := by
    funext idx
    simp only [inOps, packMatMul, ArithBuilder.State.evalOp]
    cases h : finSumFinEquiv.symm idx with
    | inl p =>
      dsimp only
      split_ifs with hlt
      · simp only [ArithCircuit.evalOp, packMatMul, A', Equiv.symm_apply_apply, hlt, and_self, ↓reduceDIte]
      · simp only [ArithCircuit.evalOp, A', hlt, ↓reduceDIte]
    | inr p =>
      dsimp only
      split_ifs with hlt
      · simp only [ArithCircuit.evalOp, packMatMul, B', Equiv.symm_apply_apply, hlt, and_self, ↓reduceDIte]
      · simp only [ArithCircuit.evalOp, B', hlt, ↓reduceDIte]
  rw [hpack, hC A' B']
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [A', B', i.2, j.2, true_and, and_true]
  symm
  refine Finset.sum_bij_ne_zero (fun q _ _ => ⟨q.1, Nat.lt_of_lt_of_le q.2 hm'⟩) ?_ ?_ ?_ ?_
  · intro q _ _; exact Finset.mem_univ _
  · intro q1 _ _ q2 _ _ heq; exact Fin.ext (Fin.mk.inj heq)
  · intro q _ hne
    have hq : q.1 < m' := by by_contra h; simp [h] at hne
    exact ⟨⟨q.1, hq⟩, Finset.mem_univ _, by simpa [hq] using hne, rfl⟩
  · intro q _ _; simp [q.2]

/-- Recursive block arithmetic circuits for `N₁^k × m₁^k` by `m₁^k × N₁^k` given
`HasBilinearRank N₁ m₁ r`, with size `≤ (1 + 6 * r * N₁ * N₁ * k) * r^k`. -/
theorem recursive_matmul_circuit {N₁ m₁ r : ℕ}
    (hr : HasBilinearRank N₁ m₁ r) (hN₁ : 1 ≤ N₁) (hm₁ : 1 ≤ m₁) (hmN : m₁ ≤ N₁) :
    ∀ k : ℕ, ∃ C : ArithCircuit (N₁ ^ k * N₁ ^ k) (N₁ ^ k * m₁ ^ k + m₁ ^ k * N₁ ^ k),
      MatMulComputes (N₁ ^ k) (m₁ ^ k) C ∧
      C.size ≤ (1 + 6 * r * N₁ * N₁ * k) * r ^ k := by
  have hr_ge : N₁ * N₁ ≤ r := hasBilinearRank_ge_sq hr hm₁
  rcases hr with ⟨α, β, γ, hγ⟩
  intro k
  induction k with
  | zero =>
    let n0 := N₁ ^ 0 * m₁ ^ 0 + m₁ ^ 0 * N₁ ^ 0
    let S := (ArithBuilder.empty n0).push (.mul (.inp ⟨0, by simp [n0]⟩) (.inp ⟨1, by simp [n0]⟩))
    refine ⟨S.toCircuit (fun _ => .wire ⟨0, by simp [S, ArithBuilder.State.push, ArithBuilder.empty]⟩), ?_,
      by simp [ArithBuilder.State.toCircuit, S, ArithBuilder.State.push, ArithBuilder.empty]⟩
    intro A B i j
    have hi0 : i.1 < 1 := by simpa only [pow_zero] using i.2
    have hj0 : j.1 < 1 := by simpa only [pow_zero] using j.2
    have hi : i = ⟨0, by simp⟩ := Fin.ext (by change i.1 = 0; omega)
    have hj : j = ⟨0, by simp⟩ := Fin.ext (by change j.1 = 0; omega)
    subst hi; subst hj
    refine (ArithBuilder.eval_toCircuit S _ (packMatMul A B) _).trans ?_
    have hev : S.evalOp (packMatMul A B) (.wire ⟨0, by simp [S, ArithBuilder.State.push, ArithBuilder.empty]⟩) =
        ArithBuilder.State.evalOp (ArithBuilder.empty n0) (packMatMul A B) (.inp ⟨0, by simp [n0]⟩) *
        ArithBuilder.State.evalOp (ArithBuilder.empty n0) (packMatMul A B) (.inp ⟨1, by simp [n0]⟩) :=
      ArithBuilder.evalOp_push_last (ArithBuilder.empty n0) (.mul (.inp ⟨0, by simp [n0]⟩) (.inp ⟨1, by simp [n0]⟩)) (packMatMul A B)
    rw [hev, Matrix.mul_apply]
    have hsum : (∑ x : Fin (m₁ ^ 0), A ⟨0, by simp⟩ x * B x ⟨0, by simp⟩) =
        A ⟨0, by simp⟩ ⟨0, by simp⟩ * B ⟨0, by simp⟩ ⟨0, by simp⟩ := by
      rw [Finset.sum_eq_single ⟨0, by simp⟩]
      · intro q _ hq
        exfalso; apply hq; apply Fin.ext
        have hq0 : q.1 < 1 := by simpa only [pow_zero] using q.2
        change q.1 = 0; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    simp only [ArithBuilder.State.evalOp, ArithCircuit.evalOp, packMatMul]
    have h0 : finSumFinEquiv.symm (⟨0, by simp⟩ : Fin (N₁ ^ 0 * m₁ ^ 0 + m₁ ^ 0 * N₁ ^ 0)) =
        Sum.inl ⟨0, by simp⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by rw [finSumFinEquiv_apply_left]; rfl))
    have h1 : finSumFinEquiv.symm (⟨1, by simp⟩ : Fin (N₁ ^ 0 * m₁ ^ 0 + m₁ ^ 0 * N₁ ^ 0)) =
        Sum.inr ⟨0, by simp⟩ :=
      finSumFinEquiv.symm_apply_eq.mpr (Fin.ext (by rw [finSumFinEquiv_apply_right]; simp))
    have hp : finProdFinEquiv.symm (⟨0, by simp⟩ : Fin (N₁ ^ 0 * m₁ ^ 0)) =
        (⟨0, by simp⟩, ⟨0, by simp⟩) := finProdFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
    have hq : finProdFinEquiv.symm (⟨0, by simp⟩ : Fin (m₁ ^ 0 * N₁ ^ 0)) =
        (⟨0, by simp⟩, ⟨0, by simp⟩) := finProdFinEquiv.symm_apply_eq.mpr (Fin.ext (by simp))
    rw [h0, h1]
    dsimp only
    rw [hp, hq]
  | succ k ih =>
    rcases ih with ⟨Ck, hCk, hCk_size⟩
    let Nk := N₁ ^ k
    let mk := m₁ ^ k
    let N' := N₁ ^ (k + 1)
    let m' := m₁ ^ (k + 1)
    have hN'_eq : N' = N₁ * Nk := by simp [N', Nk, pow_succ']
    have hm'_eq : m' = m₁ * mk := by simp [m', mk, pow_succ']
    let eN : Fin N₁ × Fin Nk ≃ Fin N' := finProdFinEquiv.trans (finCongr hN'_eq.symm)
    let em : Fin m₁ × Fin mk ≃ Fin m' := finProdFinEquiv.trans (finCongr hm'_eq.symm)
    let nIn := N' * m' + m' * N'
    let opA (p : Fin N₁) (i' : Fin Nk) (q : Fin m₁) (j' : Fin mk) : Operand nIn (ArithBuilder.empty nIn).size :=
      .inp (finSumFinEquiv (.inl (finProdFinEquiv (eN (p, i'), em (q, j')))))
    let opB (q : Fin m₁) (j' : Fin mk) (s : Fin N₁) (k' : Fin Nk) : Operand nIn 0 :=
      .inp (finSumFinEquiv (.inr (finProdFinEquiv (em (q, j'), eN (s, k')))))
    -- Step 1: compute U_l (i', j') for all (l, (i', j')) : Fin r × Fin (Nk * mk)
    let eU : Fin r × Fin (Nk * mk) ≃ Fin (r * (Nk * mk)) := finProdFinEquiv
    let termsU : Fin (r * (Nk * mk)) → List (ℝ × Operand nIn (ArithBuilder.empty nIn).size) := fun idx =>
      let ⟨l, pq⟩ := eU.symm idx
      let ⟨i', j'⟩ := finProdFinEquiv.symm pq
      (List.finRange (N₁ * m₁)).map fun ab =>
        let ⟨p, q⟩ := finProdFinEquiv.symm ab
        (α l p q, opA p i' q j')
    let resU := ArithBuilder.addManyLinearCombs (r * (Nk * mk)) (ArithBuilder.empty nIn) termsU
    -- Step 2: compute V_l (j', k') for all (l, (j', k')) : Fin r × Fin (mk * Nk)
    let eV : Fin r × Fin (mk * Nk) ≃ Fin (r * (mk * Nk)) := finProdFinEquiv
    let termsV : Fin (r * (mk * Nk)) → List (ℝ × Operand nIn resU.1.size) := fun idx =>
      let ⟨l, qs⟩ := eV.symm idx
      let ⟨j', k'⟩ := finProdFinEquiv.symm qs
      (List.finRange (m₁ * N₁)).map fun ab =>
        let ⟨q, s⟩ := finProdFinEquiv.symm ab
        (β l q s, ArithBuilder.liftOp (Nat.zero_le _) (opB q j' s k'))
    let resV := ArithBuilder.addManyLinearCombs (r * (mk * Nk)) resU.1 termsV
    -- Step 3: apply Ck to (U_l, V_l) for each l : Fin r
    let inOpsCk : Fin r → Fin (Nk * mk + mk * Nk) → Operand nIn resV.1.size := fun l idx =>
      match finSumFinEquiv.symm idx with
      | .inl pq => ArithBuilder.liftOp resV.2.2.down (resU.2.1 (eU (l, pq)))
      | .inr qs => resV.2.1 (eV (l, qs))
    let resP := ArithBuilder.addManyCircuits r resV.1 Ck inOpsCk
    -- Step 4: combine P_l into output (A*B)_{(i,i'),(j,j')}
    let termsOut : Fin (N' * N') → List (ℝ × Operand nIn resP.1.size) := fun idx =>
      let ⟨ii', jj'⟩ := finProdFinEquiv.symm idx
      let ⟨i, i'⟩ := eN.symm ii'
      let ⟨j, j'⟩ := eN.symm jj'
      (List.finRange r).map fun l =>
        (γ i j l, resP.2.1 l (finProdFinEquiv (i', j')))
    let resOut := ArithBuilder.addManyLinearCombs (N' * N') resP.1 termsOut
    refine ⟨resOut.1.toCircuit resOut.2.1, ?_, ?_⟩
    · -- Correctness
      intro A B ii' jj'
      rw [ArithBuilder.eval_toCircuit]
      set x := packMatMul A B
      -- Helper: eval of termsU
      have hU_eval : ∀ (l : Fin r) (i' : Fin Nk) (j' : Fin mk),
          resU.1.evalOp x (resU.2.1 (eU (l, finProdFinEquiv (i', j')))) =
            ∑ p : Fin N₁, ∑ q : Fin m₁, α l p q * A (eN (p, i')) (em (q, j')) := by
        intro l i' j'
        dsimp only [resU]
        rw [ArithBuilder.addManyLinearCombs_eval]
        simp only [termsU, Equiv.symm_apply_apply, List.map_map]
        rw [← Fin.sum_univ_def, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        simp only [Function.comp_apply, Equiv.symm_apply_apply, opA, x, packMatMul,
          ArithBuilder.State.evalOp, ArithCircuit.evalOp]
      -- Helper: eval of termsV
      have hV_eval : ∀ (l : Fin r) (j' : Fin mk) (k' : Fin Nk),
          resV.1.evalOp x (resV.2.1 (eV (l, finProdFinEquiv (j', k')))) =
            ∑ q : Fin m₁, ∑ s : Fin N₁, β l q s * B (em (q, j')) (eN (s, k')) := by
        intro l j' k'
        dsimp only [resV]
        rw [ArithBuilder.addManyLinearCombs_eval]
        simp only [termsV, Equiv.symm_apply_apply, List.map_map]
        rw [← Fin.sum_univ_def, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [Function.comp_apply, Equiv.symm_apply_apply, opB, x, packMatMul,
          ArithBuilder.State.evalOp, ArithCircuit.evalOp, ArithBuilder.liftOp]
      -- Helper: eval of resP
      have hP_eval : ∀ (l : Fin r) (i' j' : Fin Nk),
          resP.1.evalOp x (resP.2.1 l (finProdFinEquiv (i', j'))) =
            ((Matrix.of fun a b => ∑ p : Fin N₁, ∑ q : Fin m₁, α l p q * A (eN (p, a)) (em (q, b))) *
             (Matrix.of fun b c => ∑ q : Fin m₁, ∑ s : Fin N₁, β l q s * B (em (q, b)) (eN (s, c)))) i' j' := by
        intro l i' j'
        dsimp only [resP]
        rw [ArithBuilder.addManyCircuits_eval]
        let Ul : Matrix (Fin Nk) (Fin mk) ℝ := fun a b =>
          ∑ p : Fin N₁, ∑ q : Fin m₁, α l p q * A (eN (p, a)) (em (q, b))
        let Vl : Matrix (Fin mk) (Fin Nk) ℝ := fun b c =>
          ∑ q : Fin m₁, ∑ s : Fin N₁, β l q s * B (em (q, b)) (eN (s, c))
        have hin : (fun idx => resV.1.evalOp x (inOpsCk l idx)) = packMatMul Ul Vl := by
          funext idx
          simp only [inOpsCk, packMatMul]
          cases h : finSumFinEquiv.symm idx with
          | inl pq =>
            have hcongr : resV.1.evalPrefix x resU.1.size resV.2.2.down =
                resU.1.evalPrefix x resU.1.size le_rfl :=
              ArithBuilder.evalPrefix_congr _ _ _ _ _ _ fun idx' hidx' =>
                ArithBuilder.addManyLinearCombs_gates_lt _ _ _ idx' hidx'
            rw [ArithBuilder.evalOp_liftOp, hcongr]
            have hpq : pq = finProdFinEquiv (finProdFinEquiv.symm pq) := (Equiv.apply_symm_apply _ _).symm
            conv_lhs => rw [hpq]
            exact hU_eval l (finProdFinEquiv.symm pq).1 (finProdFinEquiv.symm pq).2
          | inr qs =>
            have hqs : qs = finProdFinEquiv (finProdFinEquiv.symm qs) := (Equiv.apply_symm_apply _ _).symm
            conv_lhs => rw [hqs]
            exact hV_eval l (finProdFinEquiv.symm qs).1 (finProdFinEquiv.symm qs).2
        rw [hin]
        exact hCk Ul Vl i' j'
      -- Evaluate resOut
      dsimp only [resOut]
      rw [ArithBuilder.addManyLinearCombs_eval]
      simp only [termsOut, Equiv.symm_apply_apply, List.map_map]
      rw [← Fin.sum_univ_def]
      set i := (eN.symm ii').1
      set i' := (eN.symm ii').2
      set j := (eN.symm jj').1
      set j' := (eN.symm jj').2
      have hii' : ii' = eN (i, i') := (Equiv.apply_symm_apply eN ii').symm
      have hjj' : jj' = eN (j, j') := (Equiv.apply_symm_apply eN jj').symm
      have hstep : (∑ l : Fin r, γ i j l * resP.1.evalOp x (resP.2.1 l (finProdFinEquiv (i', j')))) =
          ∑ b : Fin mk,
            (∑ l : Fin r, γ i j l *
              (∑ p : Fin N₁, ∑ q : Fin m₁, α l p q * A (eN (p, i')) (em (q, b))) *
              (∑ q : Fin m₁, ∑ s : Fin N₁, β l q s * B (em (q, b)) (eN (s, j')))) := by
        calc ∑ l : Fin r, γ i j l * resP.1.evalOp x (resP.2.1 l (finProdFinEquiv (i', j')))
            = ∑ l : Fin r, ∑ b : Fin mk,
                γ i j l *
                  ((∑ p : Fin N₁, ∑ q : Fin m₁, α l p q * A (eN (p, i')) (em (q, b))) *
                   (∑ q : Fin m₁, ∑ s : Fin N₁, β l q s * B (em (q, b)) (eN (s, j')))) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [hP_eval, Matrix.mul_apply, Finset.mul_sum]
              simp only [Matrix.of_apply]
          _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
      simpa only [Function.comp_apply] using hstep.trans (by
        have hinner : ∀ b : Fin mk,
            (∑ l : Fin r, γ i j l *
              (∑ p : Fin N₁, ∑ q : Fin m₁, α l p q * A (eN (p, i')) (em (q, b))) *
              (∑ q : Fin m₁, ∑ s : Fin N₁, β l q s * B (em (q, b)) (eN (s, j')))) =
            ∑ q : Fin m₁, A (eN (i, i')) (em (q, b)) * B (em (q, b)) (eN (j, j')) := by
          intro b
          let Ab : Matrix (Fin N₁) (Fin m₁) ℝ := fun p q => A (eN (p, i')) (em (q, b))
          let Bb : Matrix (Fin m₁) (Fin N₁) ℝ := fun q s => B (em (q, b)) (eN (s, j'))
          exact (hγ Ab Bb i j).symm
        simp_rw [hinner]
        rw [Finset.sum_comm]
        have hprod_sum :
            (∑ q : Fin m₁, ∑ b : Fin mk, A (eN (i, i')) (em (q, b)) * B (em (q, b)) (eN (j, j'))) =
              ∑ p : Fin m₁ × Fin mk, A (eN (i, i')) (em p) * B (em p) (eN (j, j')) :=
          (Fintype.sum_prod_type fun p : Fin m₁ × Fin mk => A (eN (i, i')) (em p) * B (em p) (eN (j, j'))).symm
        have hem_sum :
            (∑ p : Fin m₁ × Fin mk, A (eN (i, i')) (em p) * B (em p) (eN (j, j'))) =
              ∑ q : Fin m', A (eN (i, i')) q * B q (eN (j, j')) :=
          Equiv.sum_comp em (fun q : Fin m' => A (eN (i, i')) q * B q (eN (j, j')))
        calc ∑ q : Fin m₁, ∑ b : Fin mk, A (eN (i, i')) (em (q, b)) * B (em (q, b)) (eN (j, j'))
            = ∑ p : Fin m₁ × Fin mk, A (eN (i, i')) (em p) * B (em p) (eN (j, j')) := hprod_sum
          _ = ∑ q : Fin m', A (eN (i, i')) q * B q (eN (j, j')) := hem_sum
          _ = (A * B) (eN (i, i')) (eN (j, j')) := Matrix.mul_apply.symm
          _ = (A * B) ii' jj' := by rw [← hii', ← hjj'])
    · -- Size bound
      have hU_sz : resU.1.size ≤ 0 + 2 * (N₁ * m₁) * (r * (Nk * mk)) :=
        ArithBuilder.addManyLinearCombs_size_le (r * (Nk * mk)) (N₁ * m₁)
          (ArithBuilder.empty nIn) termsU (fun idx => by simp [termsU, List.length_map, List.length_finRange])
      have hV_sz : resV.1.size ≤ resU.1.size + 2 * (m₁ * N₁) * (r * (mk * Nk)) :=
        ArithBuilder.addManyLinearCombs_size_le _ (m₁ * N₁) _ termsV
          (fun idx => by simp [termsV])
      have hP_sz : resP.1.size = resV.1.size + r * Ck.size :=
        ArithBuilder.addManyCircuits_size r resV.1 Ck inOpsCk
      have hOut_sz : resOut.1.size ≤ resP.1.size + 2 * r * (N' * N') :=
        ArithBuilder.addManyLinearCombs_size_le _ r _ termsOut
          (fun idx => by simp [termsOut])
      have hmk_le : mk ≤ Nk := Nat.pow_le_pow_left hmN k
      have hNk2_le : Nk * Nk ≤ r ^ k := by
        calc Nk * Nk = (N₁ * N₁) ^ k := by simp [Nk, mul_pow]
          _ ≤ r ^ k := Nat.pow_le_pow_left hr_ge k
      have h1 : N₁ * m₁ * (Nk * mk) ≤ N₁ * N₁ * (Nk * Nk) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left N₁ hmN) (Nat.mul_le_mul_left Nk hmk_le)
      have h2 : m₁ * N₁ * (mk * Nk) ≤ N₁ * N₁ * (Nk * Nk) := by
        have : m₁ * N₁ * (mk * Nk) = N₁ * m₁ * (Nk * mk) := by ring
        omega
      have h3 : N' * N' = N₁ * N₁ * (Nk * Nk) := by
        rw [hN'_eq]; ring
      have htotal : resOut.1.size ≤ r * Ck.size + 6 * r * N₁ * N₁ * (Nk * Nk) := by
        calc resOut.1.size
            ≤ resP.1.size + 2 * r * (N' * N') := hOut_sz
          _ = resV.1.size + r * Ck.size + 2 * r * (N' * N') := by rw [hP_sz]
          _ ≤ (resU.1.size + 2 * (m₁ * N₁) * (r * (mk * Nk))) + r * Ck.size + 2 * r * (N' * N') := by omega
          _ ≤ (2 * (N₁ * m₁) * (r * (Nk * mk)) + 2 * (m₁ * N₁) * (r * (mk * Nk))) + r * Ck.size + 2 * r * (N' * N') := by omega
          _ = r * Ck.size + 2 * r * (N₁ * m₁ * (Nk * mk)) + 2 * r * (m₁ * N₁ * (mk * Nk)) + 2 * r * (N' * N') := by ring
          _ ≤ r * Ck.size + 2 * r * (N₁ * N₁ * (Nk * Nk)) + 2 * r * (N₁ * N₁ * (Nk * Nk)) + 2 * r * (N₁ * N₁ * (Nk * Nk)) := by
              rw [h3]; gcongr
          _ = r * Ck.size + 6 * r * N₁ * N₁ * (Nk * Nk) := by ring
      calc (resOut.1.toCircuit resOut.2.1).size = resOut.1.size := rfl
        _ ≤ r * Ck.size + 6 * r * N₁ * N₁ * (Nk * Nk) := htotal
        _ ≤ r * ((1 + 6 * r * N₁ * N₁ * k) * r ^ k) + 6 * r * N₁ * N₁ * r ^ k := by
            gcongr
        _ ≤ r * ((1 + 6 * r * N₁ * N₁ * k) * r ^ k) + 6 * r * N₁ * N₁ * (r * r ^ k) := by
            have hr1 : 1 ≤ r := le_trans (by nlinarith) hr_ge
            gcongr
            exact Nat.le_mul_of_pos_left _ (by omega)
        _ = (1 + 6 * r * N₁ * N₁ * (k + 1)) * r ^ (k + 1) := by ring

/-! ## 4. Main Bilinear Rank → `ω_ℝ(1, a, 1)` Lower Bound -/

/-- For `a ∈ (0, 1)` and `N ≥ 2`, if `HasBilinearRank N (mOf a N) r`, then
`N ^ (omegaR a) ≤ r`. -/
theorem rpow_omegaR_le_of_hasBilinearRank {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {N r : ℕ} (hN : 2 ≤ N) (hr : HasBilinearRank N (mOf a N) r) :
    (N : ℝ) ^ omegaR a ≤ (r : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hm_ge1 : 1 ≤ mOf a N := by
    unfold mOf
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hN_pos a)
  have hm_leN : mOf a N ≤ N := by
    unfold mOf
    rw [Nat.ceil_le]
    calc (N : ℝ) ^ a ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) ha1.le
      _ = (N : ℝ) := Real.rpow_one _
  have hr_ge : N * N ≤ r := hasBilinearRank_ge_sq hr hm_ge1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    have : 1 ≤ r := by nlinarith
    exact_mod_cast (show 0 < r by omega)
  -- Set β = log r / log N, so N ^ β = r. Show omegaR a ≤ β.
  set β : ℝ := Real.log (r : ℝ) / Real.log (N : ℝ)
  have hNβ : (N : ℝ) ^ β = (r : ℝ) := by
    rw [Real.rpow_def_of_pos hN_pos]
    simp only [β]
    rw [mul_div_cancel₀ _ hlogN_pos.ne', Real.exp_log hr_pos]
  rw [← hNβ]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  -- Show omegaR a ≤ β by showing omegaR a ≤ β + δ for every δ > 0
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  -- Lower bound on the set in omegaR a (all β' ≥ 0? Actually just show β + δ ∈ S and BddBelow S)
  have hbdd : BddBelow { γ : ℝ | ∃ c > (0 : ℝ), ∀ M : ℕ, 1 ≤ M →
      ∃ C : ArithCircuit (M * M) (M * mOf a M + mOf a M * M),
        MatMulComputes M (mOf a M) C ∧ (C.size : ℝ) ≤ c * (M : ℝ) ^ γ } := by
    -- Any γ in the set must satisfy 0 ≤ γ? Actually (C.size : ℝ) ≥ 0, wait: at M = 2,
    -- C.size could be 0? No, for M ≥ 1, (A * B) is quadratic so C.size ≥ 1!
    -- Even simpler: C computes (A * B) 0 0 = A 0 0 * B 0 0, which cannot be computed by 0 gates!
    refine ⟨-1, ?_⟩
    rintro γ ⟨c, hc, hM⟩
    -- Show γ ≥ -1? Wait: if c is huge, C.size ≥ 1 only gives 1 ≤ c * M^γ for ALL M ≥ 1,
    -- so M^γ ≥ 1/c for all M ≥ 1, which forces γ ≥ 0!
    by_contra hlt
    push Not at hlt
    -- Pick M large enough that c * M^γ < 1 explicitly
    have hneg : 0 < -γ := by linarith
    set t : ℝ := (c + 1) ^ ((-γ)⁻¹)
    set M : ℕ := Nat.ceil t + 1
    have hM1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by linarith) _
    have ht_lt_M : t < (M : ℝ) := by
      have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
      have h2 : (M : ℝ) = (Nat.ceil t : ℝ) + 1 := by simp [M]
      linarith
    have hlt1 : c * (M : ℝ) ^ γ < 1 := by
      have h1 : c + 1 < (M : ℝ) ^ (-γ) := by
        have hpow : t ^ (-γ) = c + 1 := by
          simp only [t]
          rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hneg.ne', Real.rpow_one]
        rw [← hpow]
        exact Real.rpow_lt_rpow ht_pos.le ht_lt_M hneg
      have hMγ_pos : 0 < (M : ℝ) ^ γ := Real.rpow_pos_of_pos hM_pos γ
      have h2 : (c + 1) * (M : ℝ) ^ γ < 1 := by
        calc (c + 1) * (M : ℝ) ^ γ
            < (M : ℝ) ^ (-γ) * (M : ℝ) ^ γ := by gcongr
          _ = (M : ℝ) ^ (-γ + γ) := (Real.rpow_add hM_pos (-γ) γ).symm
          _ = 1 := by simp
      nlinarith
    rcases hM M hM1 with ⟨C, hC, hCsz⟩
    have hsz_ge1 : 1 ≤ C.size := by
      by_contra h0
      have hsz0 : C.size = 0 := by omega
      -- With 0 gates, output (0, 0) is either a constant or a single input coordinate
      let q0 : Fin (mOf a M) := ⟨0, by
        unfold mOf
        exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hM_pos a)⟩
      let i0 : Fin M := ⟨0, hM1⟩
      -- Test on (A, B) with A = t * E_{0,0}, B = t * E_{0,0}: output must be t^2,
      -- which is neither constant nor linear in t!
      let mkA (s : ℝ) : Matrix (Fin M) (Fin (mOf a M)) ℝ := fun i q => if i = i0 ∧ q = q0 then s else 0
      let mkB (s : ℝ) : Matrix (Fin (mOf a M)) (Fin M) ℝ := fun q j => if q = q0 ∧ j = i0 then s else 0
      have heval : ∀ s : ℝ, C.eval (packMatMul (mkA s) (mkB s)) (finProdFinEquiv (i0, i0)) = s * s := by
        intro s
        rw [hC (mkA s) (mkB s) i0 i0]
        rw [Matrix.mul_apply]
        simp only [mkA, mkB, true_and, and_true]
        rw [Finset.sum_eq_single q0]
        · simp
        · intro q _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ q0) h
      cases ho : C.outputs (finProdFinEquiv (i0, i0)) with
      | const d =>
        have h0' := heval 0
        have h1' := heval 1
        simp [ArithCircuit.eval, ArithCircuit.evalOp, ho] at h0' h1'
        linarith
      | wire w => exact absurd w.2 (by omega)
      | inp idx =>
        have h0' := heval 0
        have h1' := heval 1
        have h2' := heval 2
        simp only [ArithCircuit.eval, ArithCircuit.evalOp, ho, packMatMul] at h0' h1' h2'
        cases hidx : finSumFinEquiv.symm idx with
        | inl p =>
          simp only [hidx, mkA] at h0' h1' h2'
          split_ifs at h0' h1' h2' <;> linarith
        | inr p =>
          simp only [hidx, mkB] at h0' h1' h2'
          split_ifs at h0' h1' h2' <;> linarith
    have hge1 : (1 : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast hsz_ge1
    linarith
  -- Now show β + δ is in the set defining omegaR a
  refine csInf_le hbdd ?_
  -- Use recursive_matmul_circuit and bound (1 + C0 * k) ≤ K * (N^k)^δ
  set C0 : ℕ := 6 * r * N * N
  -- Since (N : ℝ)^δ > 1, ∃ K > 0 such that ∀ k : ℕ, (1 + C0 * k : ℝ) ≤ K * ((N : ℝ)^δ)^k
  have hNδ_gt1 : (1 : ℝ) < (N : ℝ) ^ δ := Real.one_lt_rpow hN_gt1 hδ
  have hlog_pos : 0 < δ * Real.log (N : ℝ) := mul_pos hδ hlogN_pos
  -- Elementary bound: for all x ≥ 0, 1 + x ≤ exp x, so for all k : ℕ,
  -- (k : ℝ) ≤ (1 / (δ * log N)) * exp(δ * log N * k) = (1 / (δ * log N)) * (N^k)^δ
  set K : ℝ := 1 + (C0 : ℝ) / (δ * Real.log (N : ℝ))
  have hK_pos : 0 < K := by positivity
  refine ⟨K * (N : ℝ) ^ (β + δ), by positivity, fun M hM => ?_⟩
  -- Choose k ≥ 1 minimal such that M ≤ N^k (so N^(k-1) < M, hence N^k < N * M)
  have hexk : ∃ k : ℕ, 1 ≤ k ∧ M ≤ N ^ k := by
    refine ⟨max M 1, le_max_right _ _, ?_⟩
    calc M ≤ max M 1 := le_max_left _ _
      _ ≤ 2 ^ (max M 1) := Nat.lt_two_pow_self.le
      _ ≤ N ^ (max M 1) := Nat.pow_le_pow_left hN _
  classical
  let k := Nat.find hexk
  have hk_spec : 1 ≤ k ∧ M ≤ N ^ k := Nat.find_spec hexk
  have hk_le : (N ^ k : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
    by_cases hk1 : k = 1
    · rw [hk1, pow_one]
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith
    · have hk_pred_ge1 : 1 ≤ k - 1 := by omega
      have hlt : ¬ (1 ≤ k - 1 ∧ M ≤ N ^ (k - 1)) := Nat.find_min hexk (by omega)
      have hprev : N ^ (k - 1) < M := by omega
      have hpow : N ^ k = N * N ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      exact_mod_cast (by rw [hpow]; nlinarith : N ^ k ≤ N * M)
  -- Check mOf a M ≤ (mOf a N)^k
  have hm_pad : mOf a M ≤ (mOf a N) ^ k := by
    unfold mOf
    rw [Nat.ceil_le]
    have h1 : ((N : ℝ) ^ a) ^ k ≤ ((Nat.ceil ((N : ℝ) ^ a) : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le a) (Nat.le_ceil _) k
    have h2 : (M : ℝ) ^ a ≤ ((N ^ k : ℕ) : ℝ) ^ a :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk_spec.2) ha0.le
    have h3 : ((N ^ k : ℕ) : ℝ) ^ a = ((N : ℝ) ^ a) ^ k := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_mul hN_pos.le, mul_comm]
    calc (M : ℝ) ^ a ≤ ((N ^ k : ℕ) : ℝ) ^ a := h2
      _ = ((N : ℝ) ^ a) ^ k := h3
      _ ≤ ((Nat.ceil ((N : ℝ) ^ a) : ℕ) : ℝ) ^ k := h1
      _ = (((Nat.ceil ((N : ℝ) ^ a)) ^ k : ℕ) : ℝ) := by push_cast; rfl
  -- Get recursive circuit for (N^k, (mOf a N)^k) and zero-pad to (M, mOf a M)
  rcases recursive_matmul_circuit hr (by omega) hm_ge1 hm_leN k with ⟨Ck, hCk, hCk_sz⟩
  rcases matMulComputes_zero_pad hk_spec.2 hm_pad Ck hCk with ⟨CM, hCM, hCM_sz⟩
  refine ⟨CM, hCM, ?_⟩
  rw [hCM_sz]
  -- Bound Ck.size ≤ (1 + C0 * k) * r^k ≤ K * (N^k)^(β + δ) ≤ K * N^(β + δ) * M^(β + δ)
  have h1 : (Ck.size : ℝ) ≤ (1 + (C0 : ℝ) * (k : ℝ)) * (r : ℝ) ^ k := by
    exact_mod_cast hCk_sz
  have hlin : (1 + (C0 : ℝ) * (k : ℝ)) ≤ K * ((N ^ k : ℕ) : ℝ) ^ δ := by
    have hexp : (δ * Real.log (N : ℝ)) * (k : ℝ) ≤ Real.exp ((δ * Real.log (N : ℝ)) * (k : ℝ)) :=
      (Real.add_one_le_exp _).trans' (by linarith)
    have hpow_eq : Real.exp ((δ * Real.log (N : ℝ)) * (k : ℝ)) = ((N ^ k : ℕ) : ℝ) ^ δ := by
      push_cast
      rw [Real.rpow_def_of_pos (pow_pos hN_pos k), Real.log_pow]
      congr 1; ring
    have hpow_ge1 : (1 : ℝ) ≤ ((N ^ k : ℕ) : ℝ) ^ δ := by
      apply Real.one_le_rpow _ hδ.le
      exact_mod_cast (show 1 ≤ N ^ k from Nat.one_le_pow k N (by omega))
    have hk_bound : (k : ℝ) ≤ ((N ^ k : ℕ) : ℝ) ^ δ / (δ * Real.log (N : ℝ)) := by
      rw [le_div_iff₀ hlog_pos, ← hpow_eq]
      linarith
    calc (1 : ℝ) + (C0 : ℝ) * (k : ℝ)
        ≤ 1 * ((N ^ k : ℕ) : ℝ) ^ δ + (C0 : ℝ) * (((N ^ k : ℕ) : ℝ) ^ δ / (δ * Real.log (N : ℝ))) := by
          rw [one_mul]; gcongr
      _ = K * ((N ^ k : ℕ) : ℝ) ^ δ := by simp only [K]; ring
  have hrk : (r : ℝ) ^ k = ((N ^ k : ℕ) : ℝ) ^ β := by
    rw [← hNβ]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_mul hN_pos.le, mul_comm]
  have hβ_pos : 0 ≤ β + δ := by
    have h1r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by nlinarith)
    have : 0 ≤ β := div_nonneg (Real.log_nonneg h1r) hlogN_pos.le
    linarith
  calc (Ck.size : ℝ)
      ≤ (1 + (C0 : ℝ) * (k : ℝ)) * (r : ℝ) ^ k := h1
    _ ≤ (K * ((N ^ k : ℕ) : ℝ) ^ δ) * ((N ^ k : ℕ) : ℝ) ^ β := by
        rw [hrk]; gcongr
    _ = K * ((N ^ k : ℕ) : ℝ) ^ (β + δ) := by
        rw [mul_assoc, ← Real.rpow_add (by exact_mod_cast (Nat.pow_pos (show 0 < N by omega))), add_comm]
    _ ≤ K * ((N : ℝ) * (M : ℝ)) ^ (β + δ) := by
        gcongr
        exact_mod_cast hk_le
    _ = K * (N : ℝ) ^ (β + δ) * (M : ℝ) ^ (β + δ) := by
        rw [Real.mul_rpow hN_pos.le (by positivity), mul_assoc]

end SingleHeadAttentionLB
