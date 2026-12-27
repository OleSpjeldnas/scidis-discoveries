import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.Chebyshev

open Finset

namespace UniformPhaseLift

/-- `E n j k = conj (f_k j) = exp (-2πi jk/n)`. -/
noncomputable def E (n : ℕ) (j k : Fin n) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / n))

lemma norm_E (n : ℕ) (j k : Fin n) : ‖E n j k‖ = 1 := by
  have : -(2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / n)
      = ((-(2 * Real.pi * (j : ℕ) * (k : ℕ) / n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [E, this, Complex.norm_exp_ofReal_mul_I]

lemma sum_exp_eq_zero {n : ℕ} (hn : 0 < n) {a : ℤ} (ha : ¬ (n : ℤ) ∣ a) :
    ∑ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * a / n * (k : ℕ)) = 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set r := Complex.exp (2 * Real.pi * Complex.I * a / n) with hr
  have h1 : r ≠ 1 := by
    intro h
    rw [hr, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    apply ha
    refine ⟨m, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h3 : (a : ℂ) = n * m := by
      field_simp at hm
      have : (2 * Real.pi * Complex.I : ℂ) * a = (2 * Real.pi * Complex.I : ℂ) * (n * m) := by
        linear_combination (2 * Real.pi * Complex.I : ℂ) * hm
      exact mul_left_cancel₀ h2 this
    exact_mod_cast h3
  have h2 : r ^ n = 1 := by
    rw [hr, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨a, by field_simp⟩
  have h3 : ∀ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * a / n * (k : ℕ)) = r ^ (k : ℕ) := by
    intro k; rw [hr, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [h3]
  rw [Fin.sum_univ_eq_sum_range (fun k => r ^ k) n]
  have h4 := geom_sum_mul r n
  rw [h2, sub_self] at h4
  exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h1)

/-- Parseval's identity for the `m`-th powers of the characters, when they are still distinct. -/
theorem parseval {n : ℕ} (hn : 0 < n) (m : ℕ)
    (hm : ∀ j j' : Fin n, j ≠ j' → ¬ (n : ℤ) ∣ m * ((j' : ℕ) - (j : ℕ) : ℤ))
    (J : Finset (Fin n)) (b : Fin n → ℂ) :
    ∑ k, ‖∑ j ∈ J, E n j k ^ m * b j‖ ^ 2 = n * ∑ j ∈ J, ‖b j‖ ^ 2 := by
  have hc : ∑ k, (∑ j ∈ J, E n j k ^ m * b j) * star (∑ j ∈ J, E n j k ^ m * b j)
      = (n : ℂ) * ∑ j ∈ J, b j * star (b j) := by
    simp_rw [star_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    have key : ∀ j', ∑ k, E n j k ^ m * b j * star (E n j' k ^ m * b j')
        = if j = j' then (n : ℂ) * (b j * star (b j')) else 0 := by
      intro j'
      have e : ∀ k, E n j k ^ m * b j * star (E n j' k ^ m * b j')
          = Complex.exp (2 * Real.pi * Complex.I * ((m * ((j' : ℕ) - (j : ℕ) : ℤ) : ℤ) : ℂ) / n * (k : ℕ))
            * (b j * star (b j')) := by
        intro k
        have e1 : star (E n j' k) = Complex.exp (2 * Real.pi * Complex.I * (j' : ℕ) * (k : ℕ) / n) := by
          rw [E, Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp only [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast,
            map_ofNat]
          ring
        rw [star_mul', star_pow, e1, E, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        have : Complex.exp (2 * Real.pi * Complex.I * ((m * ((j' : ℕ) - (j : ℕ) : ℤ) : ℤ) : ℂ) / n * (k : ℕ))
            = Complex.exp (m * -(2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / n))
              * Complex.exp (m * (2 * Real.pi * Complex.I * (j' : ℕ) * (k : ℕ) / n)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [this]; ring
      simp_rw [e]
      rw [← Finset.sum_mul]
      by_cases hjj : j = j'
      · subst hjj; simp
      · rw [sum_exp_eq_zero hn (hm j j' hjj)]; simp [hjj]
    simp_rw [key]
    rw [Finset.sum_ite_eq, ite_eq_left hj]
  have e : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [← Complex.normSq_eq_norm_sq]; exact Complex.mul_conj _
  simp_rw [e] at hc
  exact_mod_cast hc

lemma not_dvd_one {n : ℕ} (j j' : Fin n) (h : j ≠ j') :
    ¬ (n : ℤ) ∣ ((1 : ℕ) : ℤ) * ((j' : ℕ) - (j : ℕ) : ℤ) := by
  intro hd
  rw [Nat.cast_one, one_mul] at hd
  have h1 := j.isLt; have h2 := j'.isLt
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  exact h (Fin.ext (by omega))

lemma not_dvd_two {n : ℕ} (hn : Odd n) (j j' : Fin n) (h : j ≠ j') :
    ¬ (n : ℤ) ∣ ((2 : ℕ) : ℤ) * ((j' : ℕ) - (j : ℕ) : ℤ) := by
  intro hd
  have hc : IsCoprime (n : ℤ) ((2 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_right.2 hn)
  exact not_dvd_one j j' h (by rw [Nat.cast_one, one_mul]; exact hc.dvd_of_dvd_mul_left hd)

/-- Average over masks and frequencies. -/
noncomputable def avg {L n : ℕ} (f : Fin L → Fin n → ℝ) : ℝ := (∑ l, ∑ k, f l k) / (L * n)

section avg
variable {L n : ℕ}

lemma avg_mono {f g : Fin L → Fin n → ℝ} (h : ∀ l k, f l k ≤ g l k) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun l _ => sum_le_sum fun k _ => h l k) (by positivity)

lemma avg_nonneg {f : Fin L → Fin n → ℝ} (h : ∀ l k, 0 ≤ f l k) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun l _ => sum_nonneg fun k _ => h l k) (by positivity)

lemma avg_add (f g : Fin L → Fin n → ℝ) : avg (fun l k => f l k + g l k) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_sub (f g : Fin L → Fin n → ℝ) : avg (fun l k => f l k - g l k) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

lemma avg_const_mul (c : ℝ) (f : Fin L → Fin n → ℝ) : avg (fun l k => c * f l k) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_const (hL : 0 < L) (hn : 0 < n) (c : ℝ) : avg (fun (_ : Fin L) (_ : Fin n) => c) = c := by
  have h1 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h2 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [avg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma abs_avg_le (f : Fin L → Fin n → ℝ) : |avg f| ≤ avg fun l k => |f l k| := by
  unfold avg
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ L * n by positivity)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun l _ => abs_sum_le_sum_abs _ _)) (by positivity)

lemma abs_avg_le_sqrt (hL : 0 < L) (hn : 0 < n) (f : Fin L → Fin n → ℝ) :
    |avg f| ≤ √(avg fun l k => f l k ^ 2) := by
  refine Real.abs_le_sqrt ?_
  have h : 0 ≤ avg fun l k => (f l k - avg f) ^ 2 := avg_nonneg fun _ _ => sq_nonneg _
  have e : (avg fun l k => (f l k - avg f) ^ 2) = (avg fun l k => f l k ^ 2) - avg f ^ 2 := by
    have : (fun l k => (f l k - avg f) ^ 2)
        = fun l k => (f l k ^ 2 - (2 * avg f) * f l k) + avg f ^ 2 := by
      ext l k; ring
    rw [this, avg_add, avg_sub, avg_const_mul, avg_const hL hn]; ring
  linarith

end avg

end UniformPhaseLift
