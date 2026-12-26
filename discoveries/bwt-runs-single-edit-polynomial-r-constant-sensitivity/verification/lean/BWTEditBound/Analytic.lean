import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

namespace BWTEditBound

/-- Elementary bound `log x / √x ≤ 2 / e` for all `x > 0`, using only `log y ≤ y - 1`. -/
lemma log_div_sqrt_le {x : ℝ} (hx : 0 < x) :
    Real.log x / Real.sqrt x ≤ 2 / Real.exp 1 := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 := Real.log_le_sub_one_of_pos (div_pos hsx he)
  rw [Real.log_div (ne_of_gt hsx) (ne_of_gt he), Real.log_exp, Real.log_sqrt (le_of_lt hx)] at h1
  have h2 : Real.log x / 2 ≤ Real.sqrt x / Real.exp 1 := by linarith
  rw [div_le_div_iff₀ hsx he]
  linarith [(div_le_div_iff₀ two_pos he).mp h2]

/-- Numerical constant `2 / (e * log 2) ≤ 1.07`. -/
lemma two_div_e_log2_le : 2 / (Real.exp 1 * Real.log 2) ≤ (1.07 : ℝ) := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hl2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hpos : 0 < Real.exp 1 * Real.log 2 := mul_pos (Real.exp_pos 1) (Real.log_pos (by norm_num))
  rw [div_le_iff₀ hpos]
  nlinarith

/-- Real upper bound on `Nat.log b n`. -/
lemma nat_log_le_real_log_div {b n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) :
    (Nat.log b n : ℝ) ≤ Real.log n / Real.log b := by
  have hpow : b ^ Nat.log b n ≤ n := Nat.pow_log_le_self b (by omega)
  have hpow_r : (b : ℝ) ^ Nat.log b n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlog := Real.log_le_log (pow_pos hbp _) hpow_r
  rw [Real.log_pow] at hlog
  have hlb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  exact (le_div_iff₀ hlb).mpr hlog

/-- Parameter choice `B = max 4 ⌈√√r⌉₊`. -/
noncomputable def chosenB (r : ℕ) : ℕ :=
  max 4 ⌈Real.sqrt (Real.sqrt (r : ℝ))⌉₊

lemma four_le_chosenB (r : ℕ) : 4 ≤ chosenB r :=
  le_max_left _ _

lemma chosenB_ge_fourth_root {r : ℕ} :
    Real.sqrt (Real.sqrt (r : ℝ)) ≤ (chosenB r : ℝ) := by
  calc
    Real.sqrt (Real.sqrt (r : ℝ)) ≤ (⌈Real.sqrt (Real.sqrt (r : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (chosenB r : ℝ) := by exact_mod_cast le_max_right 4 _

lemma chosenB_le_four_fourth_root {r : ℕ} (hr : 2 ≤ r) :
    (chosenB r : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (r : ℝ)) := by
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (r : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have h2 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
      simpa using Real.sqrt_le_sqrt h1
    simpa using Real.sqrt_le_sqrt h2
  have hceil : (⌈Real.sqrt (Real.sqrt (r : ℝ))⌉₊ : ℝ) ≤ Real.sqrt (Real.sqrt (r : ℝ)) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by linarith))
  unfold chosenB
  push_cast
  have : max (4 : ℝ) (⌈Real.sqrt (Real.sqrt (r : ℝ))⌉₊ : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (r : ℝ)) := by
    apply max_le <;> linarith
  simpa [Nat.cast_max] using this

/-- Section 6 analytic closure: from the combinatorial inequality (4) with `B = chosenB r`,
    we obtain `r' ≤ 12000 * r * log n / log r`. -/
theorem analytic_closure {n r r' : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcomb : r' ≤ 19 * r + 87 * r * (1 + Nat.log (chosenB r) n) +
      41 * (8 * (chosenB r) ^ 2 * (1 + Nat.log 2 n)) + 4) :
    (r' : ℝ) ≤ 12000 * (r : ℝ) * (Real.log (n : ℝ) / Real.log (r : ℝ)) := by
  set B := chosenB r
  set L := 1 + Nat.log B n
  set G := 8 * B ^ 2 * (1 + Nat.log 2 n)
  set s := Real.sqrt (Real.sqrt (r : ℝ))
  set lam := Real.log (n : ℝ) / Real.log (r : ℝ)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlr_pos : 0 < Real.log (r : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hln_ge : Real.log (r : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hr_pos (by exact_mod_cast hrn)
  have hlam_ge : 1 ≤ lam := (one_le_div hlr_pos).mpr hln_ge
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hr_pos)
  have hs_sq : s * s = Real.sqrt (r : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hB_ge : s ≤ (B : ℝ) := chosenB_ge_fourth_root
  have hB_le : (B : ℝ) ≤ 4 * s := chosenB_le_four_fourth_root hr
  have hB4 : 4 ≤ B := four_le_chosenB r
  -- Bound on L: L ≤ 5 * lam
  have hlogB : Real.log (r : ℝ) / 4 ≤ Real.log (B : ℝ) := by
    have h1 : Real.log s ≤ Real.log (B : ℝ) := Real.log_le_log hs_pos hB_ge
    have h2 : Real.log s = Real.log (r : ℝ) / 4 := by
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (le_of_lt hr_pos)]
      ring
    linarith
  have hL_le : (L : ℝ) ≤ 5 * lam := by
    have hnat : (Nat.log B n : ℝ) ≤ Real.log (n : ℝ) / Real.log (B : ℝ) :=
      nat_log_le_real_log_div (by omega) (by omega)
    have hdiv : Real.log (n : ℝ) / Real.log (B : ℝ) ≤ Real.log (n : ℝ) / (Real.log (r : ℝ) / 4) := by
      have hln_nn : 0 ≤ Real.log (n : ℝ) := le_of_lt (lt_of_lt_of_le hlr_pos hln_ge)
      exact div_le_div_of_nonneg_left hln_nn (by linarith) hlogB
    have heq : Real.log (n : ℝ) / (Real.log (r : ℝ) / 4) = 4 * lam := by
      simp only [lam]; field_simp
    calc
      (L : ℝ) = 1 + (Nat.log B n : ℝ) := by simp [L]
      _ ≤ 1 + 4 * lam := by linarith
      _ ≤ 5 * lam := by linarith
  -- Bound on G: G ≤ 274 * lam * r
  have hB2_le : (B : ℝ) ^ 2 ≤ 16 * Real.sqrt (r : ℝ) := by
    have h1 : (B : ℝ) ^ 2 ≤ (4 * s) ^ 2 := by nlinarith
    have h2 : (4 * s) ^ 2 = 16 * Real.sqrt (r : ℝ) := by
      calc (4 * s) ^ 2 = 16 * (s * s) := by ring
        _ = 16 * Real.sqrt (r : ℝ) := by rw [hs_sq]
    linarith
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hG_log : (1 + Nat.log 2 n : ℝ) ≤ 2 * (Real.log (n : ℝ) / Real.log (2 : ℝ)) := by
    have h1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) (by omega)
    have h2 : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log (2 : ℝ) :=
      nat_log_le_real_log_div (by decide) (by omega)
    have h1r : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast h1
    linarith
  have hlogr_sqrt : Real.log (r : ℝ) / Real.log (2 : ℝ) ≤ (1.07 : ℝ) * Real.sqrt (r : ℝ) := by
    have h1 := log_div_sqrt_le hr_pos
    have h2 := two_div_e_log2_le
    have hsr_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
    have h3 : Real.log (r : ℝ) / (Real.log (2 : ℝ) * Real.sqrt (r : ℝ)) ≤ (1.07 : ℝ) := by
      calc
        Real.log (r : ℝ) / (Real.log (2 : ℝ) * Real.sqrt (r : ℝ))
            = (Real.log (r : ℝ) / Real.sqrt (r : ℝ)) / Real.log (2 : ℝ) := by ring
        _ ≤ (2 / Real.exp 1) / Real.log (2 : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hlog2_pos)
        _ = 2 / (Real.exp 1 * Real.log (2 : ℝ)) := by ring
        _ ≤ (1.07 : ℝ) := h2
    calc
      Real.log (r : ℝ) / Real.log (2 : ℝ)
          = (Real.log (r : ℝ) / (Real.log (2 : ℝ) * Real.sqrt (r : ℝ))) * Real.sqrt (r : ℝ) := by
            field_simp
      _ ≤ (1.07 : ℝ) * Real.sqrt (r : ℝ) := mul_le_mul_of_nonneg_right h3 (le_of_lt hsr_pos)
  have hG_le : (G : ℝ) ≤ 274 * lam * (r : ℝ) := by
    have hG_cast : (G : ℝ) = 8 * (B : ℝ) ^ 2 * (1 + Nat.log 2 n : ℝ) := by
      simp [G]
    have hlogn_eq : Real.log (n : ℝ) = lam * Real.log (r : ℝ) := by
      simp only [lam]; field_simp
    have hsq_r : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt (le_of_lt hr_pos)
    calc
      (G : ℝ) = 8 * (B : ℝ) ^ 2 * (1 + Nat.log 2 n : ℝ) := hG_cast
      _ ≤ 8 * (16 * Real.sqrt (r : ℝ)) * (2 * (Real.log (n : ℝ) / Real.log (2 : ℝ))) := by
        apply mul_le_mul
        · nlinarith
        · exact hG_log
        · positivity
        · positivity
      _ = 256 * lam * Real.sqrt (r : ℝ) * (Real.log (r : ℝ) / Real.log (2 : ℝ)) := by
        rw [hlogn_eq]; ring
      _ ≤ 256 * lam * Real.sqrt (r : ℝ) * ((1.07 : ℝ) * Real.sqrt (r : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hlogr_sqrt
        have := Real.sqrt_nonneg (r : ℝ)
        positivity
      _ = 256 * (1.07 : ℝ) * lam * (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) := by ring
      _ = 273.92 * lam * (r : ℝ) := by rw [hsq_r]; ring
      _ ≤ 274 * lam * (r : ℝ) := by
        have hnn : 0 ≤ lam * (r : ℝ) := mul_nonneg (by linarith) (le_of_lt hr_pos)
        nlinarith
  -- Combine into (4)
  have hcomb_r : (r' : ℝ) ≤ 19 * (r : ℝ) + 87 * (r : ℝ) * (L : ℝ) + 41 * (G : ℝ) + 4 := by
    exact_mod_cast hcomb
  have hlamr : 1 ≤ lam * (r : ℝ) := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hres : (r' : ℝ) ≤ 12000 * (r : ℝ) * lam := by
    nlinarith
  exact hres

/-- Side (B) asymptotic corollary from the main bound. -/
theorem side_b_from_bound
    (len r r' : ℕ → ℕ)
    (h_le : ∀ k, r k ≤ len k)
    (h_bound : ∀ k, 2 ≤ len k → 2 ≤ r k →
      (r' k : ℝ) ≤ 12000 * (r k : ℝ) * (Real.log (len k : ℝ) / Real.log (r k : ℝ)))
    (h_r_inf : Filter.Tendsto (fun k => (r k : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun k => (r' k : ℝ) / ((r k : ℝ) * Real.log (len k : ℝ)))
      Filter.atTop (nhds 0) := by
  have h_log_r_inf : Filter.Tendsto (fun k => Real.log (r k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp h_r_inf
  have h_upper : Filter.Tendsto (fun k => (12000 : ℝ) / Real.log (r k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h_log_r_inf
  have h_ev : ∀ᶠ k in Filter.atTop, (2 : ℝ) ≤ (r k : ℝ) :=
    h_r_inf.eventually (Filter.eventually_ge_atTop (2 : ℝ))
  refine squeeze_zero' ?_ ?_ h_upper
  · exact Filter.Eventually.of_forall (fun k => by
      have h1 : (0 : ℝ) ≤ (r' k : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (r k : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ Real.log (len k : ℝ) := by
        cases hlk : len k with
        | zero => simp
        | succ m => exact Real.log_nonneg (by exact_mod_cast (Nat.succ_pos m))
      exact div_nonneg h1 (mul_nonneg h2 h3))
  · filter_upwards [h_ev] with k hk
    have hrk : 2 ≤ r k := by exact_mod_cast hk
    have hlk : 2 ≤ len k := le_trans hrk (h_le k)
    have hrp : (0 : ℝ) < (r k : ℝ) := by exact_mod_cast (by omega : 0 < r k)
    have hlp : 0 < Real.log (len k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < len k))
    have hlrp : 0 < Real.log (r k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < r k))
    have hb := h_bound k hlk hrk
    rw [div_le_div_iff₀ (mul_pos hrp hlp) hlrp]
    have h1 : (r' k : ℝ) * Real.log (r k : ℝ) ≤ 12000 * (r k : ℝ) * Real.log (len k : ℝ) := by
      have := mul_le_mul_of_nonneg_right hb (le_of_lt hlrp)
      have heq : 12000 * (r k : ℝ) * (Real.log (len k : ℝ) / Real.log (r k : ℝ)) * Real.log (r k : ℝ)
          = 12000 * (r k : ℝ) * Real.log (len k : ℝ) := by field_simp
      linarith
    linarith

end BWTEditBound
