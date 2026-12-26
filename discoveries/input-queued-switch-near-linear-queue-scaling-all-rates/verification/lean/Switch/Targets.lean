import Switch.SchemeDefs

/-! # Target matrices (Section 3.3) -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Switch
namespace TargetsAux

lemma one_le_Lam {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Lam n := by
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold Lam
  linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * n)]

lemma exists_of_real_lt_one {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (p : α → Prop) (h : ν.real {ω | ¬ p ω} < 1) : ∃ ω, p ω := by
  by_contra hne
  push Not at hne
  have : {ω | ¬ p ω} = Set.univ := Set.eq_univ_of_forall hne
  rw [this, probReal_univ] at h
  exact lt_irrefl _ h

variable {n : ℕ} {lam : Fin n → Fin n → ℝ}

lemma exists_target (hC : ConcentrationStatement) (hn : 1 ≤ n) (hA : Adm lam) (D : ClassData lam)
    {τ : ℕ} (L : Levels (Lam n) D.kap τ) (j : ℕ) (hj : j < L.m) :
    ∃ ω : Om n, Good D ((L.a j : ℝ) - L.Dl j) (L.Dl j)
      (countOn D.mask (Finset.range (L.a j - L.Dl j)) ω) := by
  have h1 : L.Dl j ≤ L.a j := L.Dl_le j hj
  have h2 : L.a j ≤ L.t j := by
    unfold Levels.a Levels.e Levels.t
    calc 2 ^ j * (2 ^ L.h * τ - ∑ i ∈ Finset.Ico (j + 1) L.m, L.c i)
        ≤ 2 ^ j * (2 ^ L.h * τ) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 2 ^ (L.h + j) * τ := by rw [pow_add]; ring
  have hjm : (j:ℝ) ≤ L.m := by exact_mod_cast hj.le
  have hL := one_le_Lam hn
  have key := hC n hn lam hA D (Finset.range (L.a j - L.Dl j)) (L.t j) (Lam n + (L.m - j : ℝ))
    (L.Dl j) (by rw [Finset.card_range]; omega) (by linarith) (Nat.cast_nonneg _)
    (by exact_mod_cast h1.trans h2) (L.Dl_sq j hj)
  rw [Finset.card_range, Nat.cast_sub h1] at key
  exact exists_of_real_lt_one (mu lam) _
    (key.trans_lt (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)))

end TargetsAux

theorem targets (hC : ConcentrationStatement) : TargetsStatement := by
  classical
  intro n hn lam hA D τ L
  have h := TargetsAux.exists_target hC hn hA D L
  choose ω hω using h
  refine ⟨⟨fun j => if hj : j < L.m then
    countOn D.mask (Finset.range (L.a j - L.Dl j)) (ω j hj) else 0, ?_, ?_⟩⟩
  · intro j i u hm
    by_cases hj : j < L.m
    · simp [hj, countOn, maskN, hm]
    · simp [hj]
  · intro j hj
    simpa only [hj, dite_true] using hω j hj

end Switch
