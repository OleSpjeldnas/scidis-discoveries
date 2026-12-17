import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix BigOperators

namespace Balla

/-- Standard Euclidean dot product on R^d. -/
def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i : Fin d, u i * v i

/-- Existence of n equiangular unit vectors in R^d with common angle cosine alpha. -/
def HasEquiangularLines (d : ℕ) (α : ℝ) (n : ℕ) : Prop :=
  ∃ V : Fin n → (Fin d → ℝ),
    (∀ i, dot (V i) (V i) = 1) ∧ (∀ i j, i ≠ j → |dot (V i) (V j)| = α)

/-- The conjectured upper bound in Conjecture 5.1 of Ge-Liu (2026) / Balla (2025, Conj. 1.7)
for odd reciprocal 1 / (2k + 1). -/
def ballaBound (k d : ℕ) : ℕ :=
  max (Nat.choose (4 * k ^ 2 + 4 * k) 2) (((k + 1) * (d - 1)) / k)

/-- A positive semidefinite real matrix G with diagonal 1, off-diagonal +-alpha, and rank <= d
is the Gram matrix of n equiangular lines in R^d with angle cosine alpha. -/
theorem hasEquiangularLines_of_psd_rank
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d n : ℕ} {α : ℝ} (G : Matrix ι ι ℝ)
    (hcard : Fintype.card ι = n)
    (hpsd : G.PosSemidef)
    (hdiag : ∀ i, G i i = 1)
    (hoff : ∀ i j, i ≠ j → |G i j| = α)
    (hrank : G.rank ≤ d) :
    HasEquiangularLines d α n := by
  classical
  have hH : G.IsHermitian := hpsd.isHermitian
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  let lam : ι → ℝ := hH.eigenvalues
  have hlam_nonneg : ∀ j, 0 ≤ lam j := fun j => hpsd.eigenvalues_nonneg j
  have hspec : G = U * Matrix.diagonal lam * Uᵀ := by
    have h1 := hH.spectral_theorem
    simpa [U, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  let S : Finset ι := Finset.univ.filter (fun j => lam j ≠ 0)
  have hcardS : S.card = G.rank := by
    have hU_unit : IsUnit U.det := by
      have hUU : U * Uᵀ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hH.eigenvectorUnitary
      have hmul : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (fun h => by simp [h] at hmul)
    have hUT_unit : IsUnit Uᵀ.det := by
      rw [Matrix.det_transpose]
      exact hU_unit
    have hrank_eq : G.rank = (Matrix.diagonal lam).rank := by
      rw [hspec]
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUT_unit]
      rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU_unit]
    rw [hrank_eq]
    rw [Matrix.rank_diagonal]
    exact (Fintype.card_subtype (fun j => lam j ≠ 0)).symm
  have hS_le_d : S.card ≤ d := hcardS.symm ▸ hrank
  let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let eι : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let vec : ι → (Fin d → ℝ) := fun i r =>
    if hr : (r : ℕ) < S.card then
      let j : S := eS.symm ⟨r, hr⟩
      U i j.1 * Real.sqrt (lam j.1)
    else 0
  have hdot : ∀ i₁ i₂ : ι, dot (vec i₁) (vec i₂) = G i₁ i₂ := by
    intro i₁ i₂
    unfold dot vec
    have hsum1 : ∑ r : Fin d,
        (if hr : (r : ℕ) < S.card then U i₁ (eS.symm ⟨r, hr⟩).1 * Real.sqrt (lam (eS.symm ⟨r, hr⟩).1) else 0) *
        (if hr : (r : ℕ) < S.card then U i₂ (eS.symm ⟨r, hr⟩).1 * Real.sqrt (lam (eS.symm ⟨r, hr⟩).1) else 0)
        = ∑ s : Fin S.card,
          (U i₁ (eS.symm s).1 * Real.sqrt (lam (eS.symm s).1)) *
          (U i₂ (eS.symm s).1 * Real.sqrt (lam (eS.symm s).1)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hS_le_d)))]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro s _
          simp
        · intro a _ b _ h
          exact Fin.castLE_injective hS_le_d h
      · intro r _ hr
        have hnot : ¬ ((r : ℕ) < S.card) := by
          intro hlt
          apply hr
          exact Finset.mem_image.mpr ⟨⟨r, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hnot]
    rw [hsum1]
    rw [Equiv.sum_comp eS.symm (fun j : S =>
      (U i₁ j.1 * Real.sqrt (lam j.1)) * (U i₂ j.1 * Real.sqrt (lam j.1)))]
    rw [Finset.sum_coe_sort S (fun j =>
      (U i₁ j * Real.sqrt (lam j)) * (U i₂ j * Real.sqrt (lam j)))]
    have hterm : ∀ j : ι,
        (U i₁ j * Real.sqrt (lam j)) * (U i₂ j * Real.sqrt (lam j)) =
        U i₁ j * lam j * U i₂ j := by
      intro j
      have hsq : Real.sqrt (lam j) * Real.sqrt (lam j) = lam j :=
        Real.mul_self_sqrt (hlam_nonneg j)
      calc (U i₁ j * Real.sqrt (lam j)) * (U i₂ j * Real.sqrt (lam j))
          = U i₁ j * (Real.sqrt (lam j) * Real.sqrt (lam j)) * U i₂ j := by ring
        _ = U i₁ j * lam j * U i₂ j := by rw [hsq]
    simp_rw [hterm]
    rw [Finset.sum_filter]
    have hfilter : ∑ j : ι, (if lam j ≠ 0 then U i₁ j * lam j * U i₂ j else 0) =
        ∑ j : ι, U i₁ j * lam j * U i₂ j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : lam j = 0
      · simp [hj]
      · simp [hj]
    rw [hfilter, hspec]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  refine ⟨fun a => vec (eι a), ?_, ?_⟩
  · intro a
    rw [hdot, hdiag]
  · intro a b hab
    rw [hdot]
    exact hoff (eι a) (eι b) (fun h => hab (eι.injective h))

/-- Purely arithmetic verification that for every m >= 2, the symplectic generalized quadrangle
W(q) with q = 2^(2m+1) and k = 2^(m+1) beats both branches of ballaBound k d. -/
theorem balla_arithmetic_bounds (m : ℕ) (hm : 2 ≤ m) :
    let q : ℕ := 2 ^ (2 * m + 1)
    let k : ℕ := 2 ^ (m + 1)
    let v : ℕ := 2 * (q + 1) * (q ^ 2 + 1)
    let f : ℕ := q * (q + 1) ^ 2 / 2
    let d : ℕ := v - f
    3 ≤ k ∧ 1 ≤ d ∧ 2 ∣ q * (q + 1) ^ 2 ∧ f < v ∧
      Nat.choose (4 * k ^ 2 + 4 * k) 2 < v ∧
      ((k + 1) * (d - 1)) / k < v ∧
      ballaBound k d < v := by
  intro q k v f d
  have hq_ge : 32 ≤ q := by
    have h1 : 5 ≤ 2 * m + 1 := by omega
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) h1
  have hk_ge : 8 ≤ k := by
    have h1 : 3 ≤ m + 1 := by omega
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) h1
  have hk2 : k ^ 2 = 2 * q := by
    dsimp only [k, q]
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have h2dvd : 2 ∣ q * (q + 1) ^ 2 := by
    have h2q : 2 ∣ q := by
      dsimp only [q]
      rw [pow_succ']
      exact dvd_mul_right 2 _
    exact dvd_mul_of_dvd_left h2q _
  have h2f : 2 * f = q * (q + 1) ^ 2 := Nat.mul_div_cancel' h2dvd
  have hf_lt_v : f < v := by
    have h : 2 * f < 2 * v := by
      rw [h2f]
      dsimp only [v]
      nlinarith
    omega
  have hd_ge : 1 ≤ d := by omega
  have h4k_le_q : 4 * k ≤ q := by
    nlinarith
  have hchoose_lt : Nat.choose (4 * k ^ 2 + 4 * k) 2 < v := by
    rw [Nat.choose_two_right]
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
    have hsub : 4 * k ^ 2 + 4 * k - 1 ≤ 4 * k ^ 2 + 4 * k := Nat.sub_le _ _
    have h1 : (4 * k ^ 2 + 4 * k) * (4 * k ^ 2 + 4 * k - 1) ≤ (4 * k ^ 2 + 4 * k) ^ 2 := by
      nlinarith
    have h2 : (4 * k ^ 2 + 4 * k) ^ 2 < 2 * v := by
      dsimp only [v]
      nlinarith
    omega
  have hlin_lt : ((k + 1) * (d - 1)) / k < v := by
    have hk_pos : 0 < k := by omega
    rw [Nat.div_lt_iff_lt_mul hk_pos]
    have h1 : (k + 1) * (d - 1) ≤ (k + 1) * d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : 2 * ((k + 1) * d) < 2 * (v * k) := by
      have hd_add : d + f = v := Nat.sub_add_cancel (le_of_lt hf_lt_v)
      have h3 : 2 * v < 2 * ((k + 1) * f) := by
        have h2f' : 2 * ((k + 1) * f) = (k + 1) * (2 * f) := by ring
        rw [h2f', h2f]
        dsimp only [v]
        nlinarith
      nlinarith
    omega
  refine ⟨by omega, hd_ge, h2dvd, hf_lt_v, hchoose_lt, hlin_lt, ?_⟩
  unfold ballaBound
  exact max_lt hchoose_lt hlin_lt

end Balla
