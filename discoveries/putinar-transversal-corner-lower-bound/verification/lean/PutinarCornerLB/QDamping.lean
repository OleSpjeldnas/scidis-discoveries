import PutinarCornerLB.QUnivariate

/-!
# The Fejér damping kernel and the damped Markov lemmas

`Q_m(y) = (1 - T_m(y)) / (1 - y)` and `D(u) = Q_m(1 - 2u/λ) / m²`. We prove `D(0) = 1`,
`0 ≤ D ≤ 1` and `u D(u) ≤ λ / m²` on `[0, λ]`, then (DM-deriv) and (DM-incr).
-/

noncomputable section

namespace PutinarCornerLB

open Polynomial OptimalConvergenceRates

/-- `T_m'(1) = m²` (re-proved; the library copy lives in an unrelated heavy module). -/
theorem chebT_derivative_eval_one (m : ℕ) :
    (Polynomial.derivative (chebyshevT m)).eval 1 = (m : ℝ) ^ 2 := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    match m with
    | 0 => simp [chebyshevT_zero]
    | 1 => simp [chebyshevT_one]
    | n + 2 =>
      rw [chebyshevT_succ_succ]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_ofNat, zero_mul, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [chebyshevT_eval_one, ih (n + 1) (by omega), ih n (by omega)]
      norm_num
      ring

/-- The polynomial `Q_m` with `1 - T_m = (1 - X) * Q_m`. -/
def fejerQ (m : ℕ) : ℝ[X] := -((1 - chebyshevT m) /ₘ (X - C 1))

theorem fejerQ_spec (m : ℕ) : (1 - X) * fejerQ m = 1 - chebyshevT m := by
  have hroot : (1 - chebyshevT m).IsRoot 1 := by
    simp [Polynomial.IsRoot, chebyshevT_eval_one]
  have := (Polynomial.mul_divByMonic_eq_iff_isRoot).2 hroot
  rw [fejerQ]
  calc (1 - X) * -((1 - chebyshevT m) /ₘ (X - C 1))
      = (X - C 1) * ((1 - chebyshevT m) /ₘ (X - C 1)) := by simp; ring
    _ = 1 - chebyshevT m := this

theorem fejerQ_natDegree (m : ℕ) : (fejerQ m).natDegree ≤ m := by
  rw [fejerQ, natDegree_neg, natDegree_divByMonic _ (monic_X_sub_C 1)]
  have : (1 - chebyshevT m).natDegree ≤ m := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_one, natDegree_chebyshevT]; simp
  omega

theorem fejerQ_eval_one (m : ℕ) : (fejerQ m).eval 1 = (m : ℝ) ^ 2 := by
  have h := congrArg (fun p => (Polynomial.derivative p).eval 1) (fejerQ_spec m)
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, eval_add,
    eval_mul, eval_sub, eval_one, eval_X, zero_sub, sub_self, zero_mul, add_zero] at h
  simp only [eval_neg, eval_one, chebT_derivative_eval_one] at h
  linarith

/-- On `[-1, 1]`: `0 ≤ (1 - y) Q_m(y) ≤ 2` and `Q_m(y) ≤ m²`, `0 ≤ Q_m(y)`. -/
theorem fejerQ_bounds (m : ℕ) (y : ℝ) (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    0 ≤ (fejerQ m).eval y ∧ (fejerQ m).eval y ≤ (m : ℝ) ^ 2 ∧
      (1 - y) * (fejerQ m).eval y ≤ 2 := by
  have hspec : (1 - y) * (fejerQ m).eval y = 1 - (chebyshevT m).eval y := by
    have := congrArg (fun p => p.eval y) (fejerQ_spec m)
    simpa using this
  have hT := abs_le.mp (chebyshevT_abs_le_one m y hy1 hy2)
  rcases eq_or_lt_of_le hy2 with h | h
  · subst h; rw [fejerQ_eval_one]; refine ⟨by positivity, le_rfl, by simp⟩
  · have hpos : 0 < 1 - y := by linarith
    -- mean value theorem for `T_m` on `[y, 1]`
    have hmvt : 1 - (chebyshevT m).eval y ≤ (m : ℝ) ^ 2 * (1 - y) := by
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => (chebyshevT m).eval t)
        (f' := fun t => (Polynomial.derivative (chebyshevT m)).eval t)
        (s := Set.Icc (-1 : ℝ) 1) (C := (m : ℝ) ^ 2) (x := y) (y := 1)
        (fun t _ => ((chebyshevT m).hasDerivAt t).hasDerivWithinAt)
        (fun t ht => by
          rw [Real.norm_eq_abs]; exact chebyshevT_deriv_bound_k1 m t ht.1 ht.2)
        (convex_Icc _ _) ⟨hy1, hy2⟩ ⟨by norm_num, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, chebyshevT_eval_one,
        abs_of_pos (by linarith : (0 : ℝ) < 1 - y)] at this
      linarith [le_abs_self (1 - (chebyshevT m).eval y)]
    refine ⟨?_, ?_, by rw [hspec]; linarith⟩
    · by_contra hneg; push Not at hneg
      have : (1 - y) * (fejerQ m).eval y < 0 := mul_neg_of_pos_of_neg hpos hneg
      linarith
    · by_contra hgt; push Not at hgt
      have : (1 - y) * (m : ℝ) ^ 2 < (1 - y) * (fejerQ m).eval y :=
        mul_lt_mul_of_pos_left hgt hpos
      linarith

/-- The damping kernel `D(u) = Q_m(1 - 2u/λ) / m²`. -/
def dampD (m : ℕ) (lam : ℝ) : ℝ[X] :=
  C (1 / (m : ℝ) ^ 2) * (fejerQ m).comp (C 1 - C (2 / lam) * X)

theorem dampD_natDegree (m : ℕ) (lam : ℝ) : (dampD m lam).natDegree ≤ m := by
  rw [dampD]
  apply (natDegree_C_mul_le _ _).trans
  have hlin : (C 1 - C (2 / lam) * X : ℝ[X]).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_C]
    exact max_le (Nat.zero_le _) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  calc ((fejerQ m).comp (C 1 - C (2 / lam) * X)).natDegree
      ≤ (fejerQ m).natDegree * (C 1 - C (2 / lam) * X : ℝ[X]).natDegree := natDegree_comp_le
    _ ≤ m * 1 := Nat.mul_le_mul (fejerQ_natDegree m) hlin
    _ = m := by ring

theorem dampD_eval (m : ℕ) (lam u : ℝ) :
    (dampD m lam).eval u = (fejerQ m).eval (1 - 2 / lam * u) / (m : ℝ) ^ 2 := by
  simp [dampD]; ring

theorem dampD_eval_zero (m : ℕ) (hm : 1 ≤ m) (lam : ℝ) : (dampD m lam).eval 0 = 1 := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [dampD_eval, show (1 : ℝ) - 2 / lam * 0 = 1 by ring, fejerQ_eval_one]
  exact div_self (pow_ne_zero 2 this)

/-- Properties of the damping kernel on `[0, λ]`. -/
theorem dampD_bounds (m : ℕ) (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 < lam) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ lam) :
    0 ≤ (dampD m lam).eval u ∧ (dampD m lam).eval u ≤ 1 ∧
      u * (dampD m lam).eval u ≤ lam / (m : ℝ) ^ 2 := by
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    positivity
  set y := 1 - 2 / lam * u with hy
  have hy1 : -1 ≤ y := by
    rw [hy]
    have : 2 / lam * u ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hlam]; linarith
    linarith
  have hy2 : y ≤ 1 := by
    rw [hy]
    have : 0 ≤ 2 / lam * u := by positivity
    linarith
  obtain ⟨h0, h1, h2⟩ := fejerQ_bounds m y hy1 hy2
  rw [dampD_eval, ← hy]
  refine ⟨by positivity, by rw [div_le_one hm2]; exact h1, ?_⟩
  have key : u * (fejerQ m).eval y ≤ lam := by
    have hu : u = lam / 2 * (1 - y) := by rw [hy]; field_simp; ring
    have : lam / 2 * ((1 - y) * (fejerQ m).eval y) ≤ lam / 2 * 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [hu]; nlinarith
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hm2]
  exact key

/-- (DM-deriv) the damped Markov derivative bound at the endpoint `0`. -/
theorem dm_deriv (r : ℕ) (hr : 1 ≤ r) {lam E F : ℝ} (hlam : 0 < lam) (hE : 0 ≤ E)
    (hF : 0 ≤ F) (h : ℝ[X]) (hdeg : h.natDegree ≤ r) (h0 : h.eval 0 = 0)
    (hb : ∀ s, 0 ≤ s → s ≤ lam → |h.eval s| ≤ E + F * s ^ 2) :
    |(Polynomial.derivative h).eval 0| ≤
      (3 * r : ℝ) ^ 2 * (2 / lam) * (E + F * (lam / (r : ℝ) ^ 2) ^ 2) := by
  set D := dampD r lam
  set G := D ^ 2 * h
  have hGdeg : G.natDegree ≤ 3 * r := by
    apply (natDegree_mul_le).trans
    have h1 := natDegree_pow_le (p := D) (n := 2)
    have h2 : D.natDegree ≤ r := dampD_natDegree r lam
    omega
  have hGb : ∀ s, 0 ≤ s → s ≤ lam → |G.eval s| ≤ E + F * (lam / (r : ℝ) ^ 2) ^ 2 := by
    intro s hs0 hs1
    obtain ⟨d0, d1, d2⟩ := dampD_bounds r hr hlam s hs0 hs1
    have hhb := hb s hs0 hs1
    simp only [G, eval_mul, eval_pow, abs_mul, abs_pow]
    rw [abs_of_nonneg (show 0 ≤ D.eval s from d0)]
    have hD2 : D.eval s ^ 2 ≤ 1 := by nlinarith
    calc D.eval s ^ 2 * |h.eval s| ≤ D.eval s ^ 2 * (E + F * s ^ 2) :=
          mul_le_mul_of_nonneg_left hhb (by positivity)
      _ = D.eval s ^ 2 * E + F * (s * D.eval s) ^ 2 := by ring
      _ ≤ 1 * E + F * (lam / (r : ℝ) ^ 2) ^ 2 := by
          have hsd : (s * D.eval s) ^ 2 ≤ (lam / (r : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hs0 d0) d2 2
          have := mul_le_mul_of_nonneg_right hD2 hE
          have := mul_le_mul_of_nonneg_left hsd hF
          linarith
      _ = E + F * (lam / (r : ℝ) ^ 2) ^ 2 := by ring
  have hM : 0 ≤ E + F * (lam / (r : ℝ) ^ 2) ^ 2 := by positivity
  have hmk := markov_affine G (3 * r) hGdeg (α := 0) (β := lam) hlam hM hGb 0 le_rfl hlam.le
  have hG' : (Polynomial.derivative G).eval 0 = (Polynomial.derivative h).eval 0 := by
    simp only [G, derivative_mul, derivative_pow, eval_add, eval_mul, h0, eval_pow,
      D, dampD_eval_zero r hr]
    simp
  rw [hG', sub_zero] at hmk
  simpa using hmk

/-- (DM-incr) the damped increment bound near the endpoint `0`. -/
theorem dm_incr (r : ℕ) (hr : 1 ≤ r) {lam B α : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B) (hα : 0 ≤ α)
    (hαl : α ≤ lam / (8 * (r : ℝ) ^ 2)) (H : ℝ[X]) (hdeg : H.natDegree ≤ r)
    (hb : ∀ u, α ≤ u → u ≤ lam → H.eval u ^ 2 ≤ B + 2 * u) :
    |H.eval 0 - H.eval α| ≤
      (8 * Real.exp 6 + 2) * (r : ℝ) ^ 2 * α * Real.sqrt (B + 2 * lam / (r : ℝ) ^ 2) / lam := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  set M := Real.sqrt (B + 2 * lam / (r : ℝ) ^ 2) with hMdef
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hα8 : α * (8 * (r : ℝ) ^ 2) ≤ lam := by rwa [le_div_iff₀ (by positivity)] at hαl
  have hαlam : α < lam := by nlinarith
  set D := dampD r lam
  set G := D * H
  have hGdeg : G.natDegree ≤ 2 * r := by
    apply (natDegree_mul_le).trans
    have : D.natDegree ≤ r := dampD_natDegree r lam
    omega
  -- bound on `[α, λ]`
  have hGb : ∀ u, α ≤ u → u ≤ lam → |G.eval u| ≤ M := by
    intro u hu0 hu1
    obtain ⟨d0, d1, d2⟩ := dampD_bounds r hr hlam u (hα.trans hu0) hu1
    have hHb := hb u hu0 hu1
    have hsq : (G.eval u) ^ 2 ≤ B + 2 * lam / (r : ℝ) ^ 2 := by
      simp only [G, eval_mul]
      have h2 : 2 * (u * D.eval u) * D.eval u ≤ 2 * (lam / (r : ℝ) ^ 2) * 1 := by
        apply mul_le_mul (by linarith) d1 d0 (by positivity)
      calc (D.eval u * H.eval u) ^ 2 = D.eval u ^ 2 * H.eval u ^ 2 := by ring
        _ ≤ D.eval u ^ 2 * (B + 2 * u) := mul_le_mul_of_nonneg_left hHb (by positivity)
        _ = D.eval u ^ 2 * B + 2 * (u * D.eval u) * D.eval u := by ring
        _ ≤ 1 * B + 2 * (lam / (r : ℝ) ^ 2) * 1 := by
            gcongr
            nlinarith
        _ = B + 2 * lam / (r : ℝ) ^ 2 := by ring
    exact Real.abs_le_sqrt hsq
  -- Chebyshev extension to `[0, λ]`
  have hext : ∀ u, 0 ≤ u → u ≤ lam → |G.eval u| ≤ Real.exp 6 * M := by
    intro u hu0 hu1
    apply cheb_extend G (2 * r) (by omega) hGdeg hαlam hGb u _ hu1
    have : α ≤ (lam - α) / ((2 * r : ℕ) : ℝ) ^ 2 := by
      push_cast
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hE0 : 0 ≤ Real.exp 6 * M := by positivity
  have hGinc := markov_affine_incr G (2 * r) hGdeg (α := 0) (β := lam) hlam hE0 hext 0 α
    le_rfl hlam.le hα hαlam.le
  -- the kernel near `0`
  have hDb : ∀ u, 0 ≤ u → u ≤ lam → |D.eval u| ≤ 1 := by
    intro u hu0 hu1
    obtain ⟨d0, d1, _⟩ := dampD_bounds r hr hlam u hu0 hu1
    rw [abs_of_nonneg d0]; exact d1
  have hDinc := markov_affine_incr D r (dampD_natDegree r lam) (α := 0) (β := lam) hlam
    zero_le_one hDb 0 α le_rfl hlam.le hα hαlam.le
  rw [show D.eval 0 = 1 from dampD_eval_zero r hr lam] at hDinc
  -- `|H(α)| ≤ M`
  have hHα : |H.eval α| ≤ M := by
    apply Real.abs_le_sqrt
    have := hb α le_rfl hαlam.le
    have : 2 * α ≤ 2 * lam / (r : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hG0 : G.eval 0 = H.eval 0 := by simp [G, D, dampD_eval_zero r hr lam]
  have hsplit : H.eval 0 - H.eval α =
      (G.eval 0 - G.eval α) + (D.eval α - 1) * H.eval α := by
    rw [hG0]; simp only [G, eval_mul]; ring
  rw [hsplit]
  push_cast at hGinc hDinc
  simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hα] at hGinc hDinc
  rw [abs_sub_comm] at hDinc
  calc |(G.eval 0 - G.eval α) + (D.eval α - 1) * H.eval α|
      ≤ |G.eval 0 - G.eval α| + |D.eval α - 1| * |H.eval α| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ (2 * (r : ℝ)) ^ 2 * (2 / lam) * (Real.exp 6 * M) * α +
          (r : ℝ) ^ 2 * (2 / lam) * 1 * α * M := by
        gcongr
    _ = (8 * Real.exp 6 + 2) * (r : ℝ) ^ 2 * α * M / lam := by
        field_simp; ring

end PutinarCornerLB
