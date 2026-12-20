import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
namespace NoisyGmeThm1

/-! ## 1. Visibility threshold `p₀ = 3 / √10` -/

/-- Visibility threshold `p₀ := 3 / √10`, so `p₀² = 9 / 10`. -/
noncomputable def p0 : ℝ := 3 / Real.sqrt 10

lemma p0_pos : 0 < p0 := by
  unfold p0; positivity

lemma p0_sq : p0 ^ 2 = 9 / 10 := by
  unfold p0
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

lemma p0_lt_one : p0 < 1 := by
  have h1 : p0 ^ 2 < 1 ^ 2 := by rw [p0_sq]; norm_num
  nlinarith [p0_pos]

lemma inv_succ_lt_p0 {d : ℕ} (hd : 2 ≤ d) : 1 / ((d : ℝ) + 1) < p0 := by
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1 / ((d : ℝ) + 1)) ≤ 1 / 3 := by gcongr; linarith
  have h2 : (1 / 3 : ℝ) ^ 2 < p0 ^ 2 := by rw [p0_sq]; norm_num
  have h3 : (1 / 3 : ℝ) < p0 := by nlinarith [p0_pos]
  linarith

/-! ## 2. Auxiliary inequality `3 t³ ≤ (4/3)^{t/2}` for `t = 2^s ≥ 128` -/

/-- Exact integer form of `3 t³ ≤ (4/3)^{t/2}` for `t = 2^s`, `s ≥ 7` (`t ≥ 128`). -/
lemma aux_ineq_nat : ∀ s : ℕ, 7 ≤ s → 3 * (2 ^ s) ^ 3 * 3 ^ (2 ^ (s - 1)) ≤ 4 ^ (2 ^ (s - 1)) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 8 * 3 ^ (2 ^ (k - 1)) ≤ 4 ^ (2 ^ (k - 1)) := by
      have hbase : 8 * 3 ^ 64 ≤ 4 ^ 64 := by norm_num
      have hpow : 64 ≤ 2 ^ (k - 1) := by
        calc 64 = 2 ^ 6 := by norm_num
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmono : ∀ n : ℕ, 64 ≤ n → 8 * 3 ^ n ≤ 4 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact hbase
        | succ m _ ihm =>
          rw [pow_succ, pow_succ]
          omega
      exact hmono _ hpow
    have h2k : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      omega
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, h2k, pow_add 3, pow_add 4, pow_succ]
    calc 3 * (2 ^ k * 2) ^ 3 * (3 ^ (2 ^ (k - 1)) * 3 ^ (2 ^ (k - 1)))
        = (3 * (2 ^ k) ^ 3 * 3 ^ (2 ^ (k - 1))) * (8 * 3 ^ (2 ^ (k - 1))) := by ring
      _ ≤ 4 ^ (2 ^ (k - 1)) * 4 ^ (2 ^ (k - 1)) := Nat.mul_le_mul ih hstep

/-! ## 3. Parameter rule `(C)`, existence, minimality, and degree bound -/

/-- Exact integer condition `(C)`: `k² (5^r + 2) 3^{2^r} < 10 · 4^{2^r}`. -/
def condC (k r : ℕ) : Prop :=
  k ^ 2 * (5 ^ r + 2) * 3 ^ (2 ^ r) < 10 * 4 ^ (2 ^ r)

instance (k r : ℕ) : Decidable (condC k r) := by
  unfold condC; infer_instance

lemma five_pow_le_eight_pow (n : ℕ) : 5 ^ n ≤ (2 ^ n) ^ 3 := by
  calc 5 ^ n ≤ 8 ^ n := Nat.pow_le_pow_left (by omega) n
    _ = (2 ^ 3) ^ n := by norm_num
    _ = (2 ^ n) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]

/-- Existence of `r ≥ 1` satisfying `(C)` for every `k : ℕ`. -/
lemma exists_condC (k : ℕ) : ∃ r : ℕ, 1 ≤ r ∧ condC k r := by
  let s := max 7 (k + 1)
  refine ⟨s + 1, by omega, ?_⟩
  have hs7 : 7 ≤ s := le_max_left _ _
  set t := 2 ^ s
  have ht_ge_k : k ≤ t := by
    calc k ≤ k + 1 := Nat.le_succ k
      _ ≤ s := le_max_right _ _
      _ ≤ 2 ^ s := le_of_lt (Nat.lt_two_pow_self)
  have ht_pos : 1 ≤ t := Nat.one_le_pow _ _ (by omega)
  have haux := aux_ineq_nat s hs7
  have hsq : (3 * t ^ 3) ^ 2 * 3 ^ t ≤ 4 ^ t := by
    have h2s : t = 2 ^ (s - 1) + 2 ^ (s - 1) := by
      have : s = (s - 1) + 1 := by omega
      dsimp only [t]; conv_lhs => rw [this, pow_succ]
      omega
    rw [h2s, pow_add 3, pow_add 4, ← h2s, sq]
    calc 3 * t ^ 3 * (3 * t ^ 3) * (3 ^ (2 ^ (s - 1)) * 3 ^ (2 ^ (s - 1)))
        = (3 * t ^ 3 * 3 ^ (2 ^ (s - 1))) * (3 * t ^ 3 * 3 ^ (2 ^ (s - 1))) := by ring
      _ ≤ 4 ^ (2 ^ (s - 1)) * 4 ^ (2 ^ (s - 1)) := Nat.mul_le_mul haux haux
  have hpow4 : (3 * t ^ 3) ^ 4 * 3 ^ (2 ^ (s + 1)) ≤ 4 ^ (2 ^ (s + 1)) := by
    have h2 : 2 ^ (s + 1) = t + t := by dsimp only [t]; rw [pow_succ]; omega
    rw [h2, pow_add, pow_add]
    calc (3 * t ^ 3) ^ 4 * (3 ^ t * 3 ^ t)
        = ((3 * t ^ 3) ^ 2 * 3 ^ t) * ((3 * t ^ 3) ^ 2 * 3 ^ t) := by ring
      _ ≤ 4 ^ t * 4 ^ t := Nat.mul_le_mul hsq hsq
  have h5 : 5 ^ (s + 1) + 2 ≤ 6 * t ^ 3 := by
    rw [pow_succ]
    have h5s : 5 ^ s ≤ t ^ 3 := five_pow_le_eight_pow s
    have ht3 : 2 ≤ t ^ 3 := le_trans (show 2 ≤ t by exact Nat.le_trans (by decide : 2 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) hs7)) (Nat.le_self_pow (by decide) _)
    omega
  have hlhs : k ^ 2 * (5 ^ (s + 1) + 2) < 10 * (3 * t ^ 3) ^ 4 := by
    have hk2 : k ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ht_ge_k 2
    have h1 : k ^ 2 * (5 ^ (s + 1) + 2) ≤ t ^ 2 * (6 * t ^ 3) := Nat.mul_le_mul hk2 h5
    have ht5 : t ^ 5 ≤ t ^ 12 := Nat.pow_le_pow_right ht_pos (by omega)
    nlinarith [ht5, Nat.one_le_pow 12 t ht_pos]
  unfold condC
  have h3pos : 0 < 3 ^ (2 ^ (s + 1)) := Nat.pow_pos (by omega)
  calc k ^ 2 * (5 ^ (s + 1) + 2) * 3 ^ (2 ^ (s + 1))
      < 10 * (3 * t ^ 3) ^ 4 * 3 ^ (2 ^ (s + 1)) := Nat.mul_lt_mul_of_pos_right hlhs h3pos
    _ = 10 * ((3 * t ^ 3) ^ 4 * 3 ^ (2 ^ (s + 1))) := by ring
    _ ≤ 10 * 4 ^ (2 ^ (s + 1)) := Nat.mul_le_mul_left 10 hpow4

/-- Least `r ≥ 1` satisfying `(C)` for parameter `k`. -/
noncomputable def rParam (k : ℕ) : ℕ :=
  Nat.find (exists_condC k)

lemma rParam_pos (k : ℕ) : 1 ≤ rParam k := (Nat.find_spec (exists_condC k)).1
lemma rParam_spec (k : ℕ) : condC k (rParam k) := (Nat.find_spec (exists_condC k)).2
lemma rParam_min {k r : ℕ} (hr1 : 1 ≤ r) (hr : r < rParam k) : ¬ condC k r :=
  fun h => Nat.find_min (exists_condC k) hr ⟨hr1, h⟩

/-- Cluster size `m(k) := 5^{r(k)} + 2`. -/
noncomputable def mParam (k : ℕ) : ℕ := 5 ^ rParam k + 2

/-- Exact bound on `t = 2^{r(k) - 1}`: `t ≤ max 128 (4 log_{4/3} |G(k, m(k))|)`. -/
lemma tParam_le_max {k : ℕ} (hk : 3 ≤ k) :
    ((2 ^ (rParam k - 1) : ℕ) : ℝ) ≤
      max 128 (4 * Real.log ((k * mParam k : ℕ) : ℝ) / Real.log (4 / 3)) := by
  set r := rParam k
  set t := 2 ^ (r - 1)
  have hr1 : 1 ≤ r := rParam_pos k
  by_cases ht : t < 128
  · exact le_trans (by exact_mod_cast le_of_lt ht) (le_max_left _ _)
  · push_neg at ht
    have hr2 : 2 ≤ r := by
      by_contra hlt; have : r = 1 := by omega
      dsimp only [t] at ht; rw [this] at ht; norm_num at ht
    have hfail : ¬ condC k (r - 1) := rParam_min (by omega) (by omega)
    unfold condC at hfail; push_neg at hfail
    have hs7 : 7 ≤ r - 1 := by
      by_contra hlt
      have : 2 ^ (r - 1) < 2 ^ 7 := Nat.pow_lt_pow_right (by omega) (by omega)
      norm_num at this; omega
    have haux := aux_ineq_nat (r - 1) hs7
    have h5 : 5 ^ (r - 1) + 2 ≤ 3 * t ^ 3 := by
      have h1 := five_pow_le_eight_pow (r - 1)
      have ht3 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide))
      change 5 ^ (r - 1) ≤ t ^ 3 at h1; omega
    have ht_split : t = 2 ^ (r - 1 - 1) + 2 ^ (r - 1 - 1) := by
      have : r - 1 = (r - 1 - 1) + 1 := by omega
      dsimp only [t]; conv_lhs => rw [this, pow_succ]
      omega
    have hnat : 10 * 4 ^ (2 ^ (r - 1 - 1)) ≤ k ^ 2 * 3 ^ (2 ^ (r - 1 - 1)) := by
      have hmul : 10 * 4 ^ t ≤ k ^ 2 * (3 * t ^ 3) * 3 ^ t :=
        le_trans hfail (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5))
      rw [ht_split, pow_add 3, pow_add 4, ← ht_split] at hmul
      have hchain :
          k ^ 2 * (3 * t ^ 3) * (3 ^ (2 ^ (r - 1 - 1)) * 3 ^ (2 ^ (r - 1 - 1))) ≤
          k ^ 2 * 4 ^ (2 ^ (r - 1 - 1)) * 3 ^ (2 ^ (r - 1 - 1)) := by
        calc k ^ 2 * (3 * t ^ 3) * (3 ^ (2 ^ (r - 1 - 1)) * 3 ^ (2 ^ (r - 1 - 1)))
            = k ^ 2 * (3 * t ^ 3 * 3 ^ (2 ^ (r - 1 - 1))) * 3 ^ (2 ^ (r - 1 - 1)) := by ring
          _ ≤ k ^ 2 * 4 ^ (2 ^ (r - 1 - 1)) * 3 ^ (2 ^ (r - 1 - 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ haux)
      have htot := le_trans hmul hchain
      have h4pos : 0 < 4 ^ (2 ^ (r - 1 - 1)) := Nat.pow_pos (by omega)
      nlinarith
    have hreal : (4 / 3 : ℝ) ^ (2 ^ (r - 1 - 1)) ≤ (k : ℝ) ^ 2 := by
      have h3pos : (0 : ℝ) < 3 ^ (2 ^ (r - 1 - 1)) := by positivity
      have hr : (10 : ℝ) * (4 : ℝ) ^ (2 ^ (r - 1 - 1)) ≤ (k : ℝ) ^ 2 * (3 : ℝ) ^ (2 ^ (r - 1 - 1)) := by
        exact_mod_cast hnat
      rw [div_pow, div_le_iff₀ h3pos]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) (2 ^ (r - 1 - 1))]
    have hlog := Real.log_le_log (by positivity) hreal
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    have hhalf : ((2 ^ (r - 1 - 1) : ℕ) : ℝ) ≤ 2 * Real.log (k : ℝ) / Real.log (4 / 3) := by
      rw [le_div_iff₀ hlog43_pos]; push_cast at hlog ⊢; linarith
    have ht_eq : (t : ℝ) = 2 * ((2 ^ (r - 1 - 1) : ℕ) : ℝ) := by
      have : t = 2 * 2 ^ (r - 1 - 1) := by omega
      rw [this]; push_cast; ring
    have hk_le_N : (k : ℝ) ≤ ((k * mParam k : ℕ) : ℝ) := by
      have hm1 : 1 ≤ mParam k := by unfold mParam; exact le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _)
      exact_mod_cast Nat.le_mul_of_pos_right k hm1
    have hlog_mono : Real.log (k : ℝ) ≤ Real.log ((k * mParam k : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hk_le_N
    refine le_trans ?_ (le_max_right _ _)
    rw [ht_eq]
    calc 2 * ((2 ^ (r - 1 - 1) : ℕ) : ℝ)
        ≤ 2 * (2 * Real.log (k : ℝ) / Real.log (4 / 3)) := by linarith
      _ = 4 * Real.log (k : ℝ) / Real.log (4 / 3) := by ring
      _ ≤ 4 * Real.log ((k * mParam k : ℕ) : ℝ) / Real.log (4 / 3) := by gcongr

end NoisyGmeThm1
