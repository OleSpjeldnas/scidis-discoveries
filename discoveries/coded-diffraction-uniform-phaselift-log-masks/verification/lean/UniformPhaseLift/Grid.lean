import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset

namespace UniformPhaseLift

/-- Complex numbers with coordinates in `{-Q, …, Q} / q`. -/
noncomputable def grid (q Q : ℕ) : Finset ℂ :=
  ((Finset.Icc (-(Q : ℤ)) Q) ×ˢ (Finset.Icc (-(Q : ℤ)) Q)).image
    fun p => (⟨(p.1 : ℝ) / q, (p.2 : ℝ) / q⟩ : ℂ)

lemma card_grid (q Q : ℕ) : (grid q Q).card ≤ (2 * Q + 1) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Icc, pow_two]
  have : ((Q : ℤ) + 1 - -(Q : ℤ)).toNat = 2 * Q + 1 := by omega
  rw [this]

lemma zero_mem_grid (q Q : ℕ) : (0 : ℂ) ∈ grid q Q := by
  refine Finset.mem_image.2 ⟨(0, 0), by simp, ?_⟩
  apply Complex.ext <;> simp

lemma grid_nonzero {q Q : ℕ} (hq : 0 < q) {w : ℂ} (hw : w ∈ grid q Q) (h0 : w ≠ 0) :
    1 / (q : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by
  obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.1 hw
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply h0
    apply Complex.ext <;> simp [h.1, h.2]
  have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ a ^ 2 + b ^ 2 := by
      rcases hab with h | h
      · nlinarith [sq_nonneg b, Int.one_le_abs h, sq_abs a, abs_nonneg a]
      · nlinarith [sq_nonneg a, Int.one_le_abs h, sq_abs b, abs_nonneg b]
    exact_mod_cast this
  rw [Complex.sq_norm, Complex.normSq_apply]
  have e : (a : ℝ) / q * ((a : ℝ) / q) + (b : ℝ) / q * ((b : ℝ) / q) = ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) / q ^ 2 := by
    field_simp
  simp only [e]
  gcongr

/-- Rounding to the grid. -/
noncomputable def rnd (q : ℕ) (w : ℂ) : ℂ := ⟨(⌊q * w.re⌋ : ℝ) / q, (⌊q * w.im⌋ : ℝ) / q⟩

lemma rnd_sub {q : ℕ} (hq : 0 < q) (w : ℂ) : ‖w - rnd q w‖ ≤ 2 / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have key : ∀ t : ℝ, |t - (⌊q * t⌋ : ℝ) / q| ≤ 1 / q := by
    intro t
    have h1 := Int.floor_le (q * t)
    have h2 := (Int.lt_floor_add_one (q * t)).le
    have e : t - (⌊q * t⌋ : ℝ) / q = (q * t - ⌊q * t⌋) / q := by field_simp
    rw [e, abs_of_nonneg (div_nonneg (by linarith) hqr.le)]
    gcongr; linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have := add_le_add (key w.re) (key w.im)
  calc _ ≤ _ := this
    _ = _ := by ring

lemma rnd_mem {q K : ℕ} (hq : 0 < q) {w : ℂ} (hw : ‖w‖ + 1 ≤ K) : rnd q w ∈ grid q (q * K) := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have key : ∀ t : ℝ, |t| ≤ ‖w‖ → ⌊q * t⌋ ∈ Finset.Icc (-((q * K : ℕ) : ℤ)) ((q * K : ℕ) : ℤ) := by
    intro t ht
    have h1 := abs_le.1 ht
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast
      nlinarith
    · have h2 : (⌊q * t⌋ : ℝ) ≤ ((q * K : ℕ) : ℤ) := by
        refine (Int.floor_le _).trans ?_
        push_cast; nlinarith
      exact_mod_cast h2
  refine Finset.mem_image.2 ⟨(⌊q * w.re⌋, ⌊q * w.im⌋), ?_, rfl⟩
  exact Finset.mem_product.2 ⟨key _ (Complex.abs_re_le_norm w), key _ (Complex.abs_im_le_norm w)⟩

/-- Weighted count of grid vectors: each nonzero coordinate costs `exp (-b)`. -/
lemma sum_weights (n : ℕ) (G : Finset ℂ) (h0 : (0 : ℂ) ∈ G) {b : ℝ}
    (hb : (G.card : ℝ) * Real.exp (-b) * n ≤ 1) :
    ∑ z ∈ Fintype.piFinset (fun _ : Fin n => G),
      Real.exp (-b * ((Finset.univ.filter fun j => z j ≠ 0).card : ℝ)) ≤ 3 := by
  have h1 : ∀ z : Fin n → ℂ, Real.exp (-b * ((Finset.univ.filter fun j => z j ≠ 0).card : ℝ))
      = ∏ j, (if z j ≠ 0 then Real.exp (-b) else 1) := by
    intro z
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← Real.exp_nat_mul, mul_comm]
  simp_rw [h1]
  rw [← Finset.prod_univ_sum (fun _ : Fin n => G) (fun _ w => if w ≠ 0 then Real.exp (-b) else 1)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ∑ w ∈ G, (if w ≠ 0 then Real.exp (-b) else (1 : ℝ)) ≤ 1 + G.card * Real.exp (-b) := by
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [ne_eq, not_true_eq_false, ite_false]
    gcongr
    calc _ ≤ ∑ _w ∈ G.erase 0, Real.exp (-b) := by
          refine Finset.sum_le_sum fun w hw => ?_
          simp [Finset.ne_of_mem_erase hw]
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr; exact Finset.erase_subset _ _
  have h3 : 0 ≤ ∑ w ∈ G, (if w ≠ 0 then Real.exp (-b) else (1 : ℝ)) :=
    Finset.sum_nonneg fun w _ => by split_ifs <;> positivity
  calc _ ≤ (1 + G.card * Real.exp (-b)) ^ n := pow_le_pow_left₀ h3 h2 n
    _ ≤ (Real.exp (G.card * Real.exp (-b))) ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        linarith [Real.add_one_le_exp (G.card * Real.exp (-b))]
    _ = Real.exp (G.card * Real.exp (-b) * n) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hb
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

end UniformPhaseLift
