import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace WseptExponent

open MeasureTheory Set

/-- θ(m) = (m-1)/(2m), the conjectured exact exponent. -/
noncomputable def theta (m : ℕ) : ℝ := ((m : ℝ) - 1) / (2 * (m : ℝ))

/-- Δ-free part of the MASS constant (pieces 1, 2, 3 of the split). -/
noncomputable def constA (m : ℕ) (cH cW : ℝ) : ℝ :=
  1 / Real.sqrt cW + cH ^ (-(1 / ((m : ℝ) + 1))) / (1 - 2 / ((m : ℝ) + 1)) + 1 / 2

/-- Coefficient of the Δ-dependent part (piece 4 of the split). -/
noncomputable def constB (m : ℕ) (cH : ℝ) : ℝ :=
  3 / 2 * cH ^ (-(1 / (2 * (m : ℝ))))

/-- The MASS constant `A + B (Δ+1)^θ (log (Δ+2))^(1-θ)`. -/
noncomputable def CM (m : ℕ) (cH cW Δ : ℝ) : ℝ :=
  constA m cH cW + constB m cH * (Δ + 1) ^ theta m * (Real.log (Δ + 2)) ^ (1 - theta m)

/-! ### Auxiliary lemmas (pure real algebra / pointwise bounds) -/

lemma rpow_pow' {x : ℝ} (hx : 0 < x) (a : ℝ) (k : ℕ) : (x ^ a) ^ k = x ^ (a * (k : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]

/-- Piece 2 pointwise bound: HSB gives `q ≤ cH^{-1/(m+1)} s^{2/(m+1)} u^{-2/(m+1)}` when `s^2 = O`. -/
lemma le_g (m : ℕ) {cH O u q s : ℝ} (hcH : 0 < cH) (hs : 0 < s) (hO : s ^ 2 = O) (hu : 0 < u)
    (hH : cH * u ^ 2 * q ^ (m + 1) ≤ O) :
    q ≤ cH ^ (-(1 / ((m : ℝ) + 1))) * s ^ (2 / ((m : ℝ) + 1)) * u ^ (-(2 / ((m : ℝ) + 1))) := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hcast : (((m + 1 : ℕ)) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have h1 := Real.rpow_pos_of_pos hcH (-(1 / ((m : ℝ) + 1)))
  have h2 := Real.rpow_pos_of_pos hs (2 / ((m : ℝ) + 1))
  have h3 := Real.rpow_pos_of_pos hu (-(2 / ((m : ℝ) + 1)))
  have hgpos : 0 < cH ^ (-(1 / ((m : ℝ) + 1))) * s ^ (2 / ((m : ℝ) + 1)) *
      u ^ (-(2 / ((m : ℝ) + 1))) := by positivity
  have hgpow : cH * u ^ 2 * (cH ^ (-(1 / ((m : ℝ) + 1))) * s ^ (2 / ((m : ℝ) + 1)) *
      u ^ (-(2 / ((m : ℝ) + 1)))) ^ (m + 1) = O := by
    rw [mul_pow, mul_pow, rpow_pow' hcH, rpow_pow' hs, rpow_pow' hu, hcast]
    have e1 : -(1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = -1 := by field_simp
    have e2 : (2 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = 2 := by field_simp
    have e3 : -(2 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = -2 := by field_simp
    rw [e1, e2, e3, Real.rpow_neg_one, Real.rpow_neg hu.le, Real.rpow_two, Real.rpow_two, ← hO]
    field_simp
  by_contra h
  rw [not_le] at h
  have h4 := pow_lt_pow_left₀ h hgpos.le (by omega : m + 1 ≠ 0)
  have h5 := mul_lt_mul_of_pos_left h4 (by positivity : (0 : ℝ) < cH * u ^ 2)
  linarith

/-- Piece 4 pointwise bound (case `α u < 1`). -/
lemma le_beta_div (m : ℕ) (hm : 2 ≤ m) {cH O α β u q : ℝ} (hcH : 0 < cH) (hα : 0 < α)
    (hβ : 0 ≤ β) (hu : 0 < u) (hαu : α * u < 1)
    (hpar : O ≤ cH * β ^ (m + 1) * α ^ (m - 1))
    (hH : cH * u ^ 2 * q ^ (m + 1) ≤ O) : q ≤ β / u := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [show n + 2 + 1 = n + 3 by omega] at hpar hH
  rw [show n + 2 - 1 = n + 1 by omega] at hpar
  by_contra h
  rw [not_le] at h
  have h0 : 0 ≤ β / u := div_nonneg hβ hu.le
  have hpow : (β / u) ^ (n + 3) < q ^ (n + 3) := pow_lt_pow_left₀ h h0 (by omega)
  have hαle : α ≤ 1 / u := by rw [le_div_iff₀ hu]; linarith
  have hαpow : α ^ (n + 1) ≤ (1 / u) ^ (n + 1) := pow_le_pow_left₀ hα.le hαle _
  have hu2 : u ^ 2 * (1 / u) ^ 2 = 1 := by field_simp
  have hid : cH * u ^ 2 * (β / u) ^ (n + 3) = cH * β ^ (n + 3) * (1 / u) ^ (n + 1) := by
    calc cH * u ^ 2 * (β / u) ^ (n + 3)
        = cH * β ^ (n + 3) * (1 / u) ^ (n + 1) * (u ^ 2 * (1 / u) ^ 2) := by
          rw [div_eq_mul_one_div β u, mul_pow]; ring
      _ = cH * β ^ (n + 3) * (1 / u) ^ (n + 1) := by rw [hu2, mul_one]
  have hβpow : 0 ≤ cH * β ^ (n + 3) := by positivity
  have h3 : cH * β ^ (n + 3) * α ^ (n + 1) ≤ cH * u ^ 2 * (β / u) ^ (n + 3) := by
    rw [hid]; exact mul_le_mul_of_nonneg_left hαpow hβpow
  have h2 : cH * u ^ 2 * (β / u) ^ (n + 3) < cH * u ^ 2 * q ^ (n + 3) :=
    mul_lt_mul_of_pos_left hpow (by positivity)
  linarith

lemma theta_mul (m : ℕ) (hm : 2 ≤ m) : theta m * (((2 * m : ℕ)) : ℝ) = (((m - 1 : ℕ)) : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  unfold theta
  rw [Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  field_simp

/-- Parameter identity for piece 4: `cH β^{m+1} α^{m-1} = s^2` for the chosen `α, β`. -/
lemma param_identity (m : ℕ) (hm : 2 ≤ m) {cH D s c X Lg Y : ℝ} (hcH : 0 < cH) (hD : 0 < D)
    (hs : 0 < s) (hLg : 0 < Lg)
    (hc2 : c ^ (2 * m) = cH⁻¹) (hX2 : X ^ (2 * m) = D ^ (m - 1))
    (hY2 : Y ^ (2 * m) = Lg ^ (m - 1)) :
    s ^ 2 ≤ cH * (c * X * s / Y) ^ (m + 1) * (c * X * Lg / (Y * D * s)) ^ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [show n + 2 + 1 = n + 3 by omega, show n + 2 - 1 = n + 1 by omega]
  rw [show n + 2 - 1 = n + 1 by omega, show 2 * (n + 2) = 2 * n + 4 by omega] at hX2 hY2
  rw [show 2 * (n + 2) = 2 * n + 4 by omega] at hc2
  have key : cH * (c * X * s / Y) ^ (n + 3) * (c * X * Lg / (Y * D * s)) ^ (n + 1) =
      cH * c ^ (2 * n + 4) * X ^ (2 * n + 4) * s ^ 2 * (s * s⁻¹) ^ (n + 1) * Lg ^ (n + 1) *
        (Y⁻¹) ^ (2 * n + 4) * (D⁻¹) ^ (n + 1) := by
    ring
  rw [key, mul_inv_cancel₀ hs.ne', one_pow, inv_pow, inv_pow, hc2, hX2, hY2]
  apply le_of_eq
  field_simp

/-- Lemma MASS (deterministic real-analysis core): from the WRK bound below `tstar`, the HSB bound above
`tstar`, and the SCV moment bound, the total mass `∫ Q` is at most `CM · sqrt O`. -/
theorem main (m : ℕ) (hm : 2 ≤ m) (Q : ℝ → ℝ) (O cH cW Δ tstar : ℝ)
    (hO : 0 < O) (hcH : 0 < cH) (hcW : 0 < cW) (hΔ : 0 ≤ Δ) (ht : 0 ≤ tstar)
    (hQnn : ∀ u, 0 ≤ Q u) (hQanti : AntitoneOn Q (Set.Ioi 0))
    (hQint : MeasureTheory.IntegrableOn Q (Set.Ioi 0))
    (huQint : MeasureTheory.IntegrableOn (fun u => u * Q u) (Set.Ioi 0))
    (hWRK : ∫ u in (0:ℝ)..tstar, Q u ≤ Real.sqrt (O / cW))
    (hHSB : ∀ u, tstar ≤ u → 0 < u → cH * u ^ 2 * Q u ^ (m + 1) ≤ O)
    (hmom : ∫ u in Set.Ioi 0, u * Q u ≤ (Δ + 1) * O / 2) :
    ∫ u in Set.Ioi 0, Q u ≤ CM m cH cW Δ * Real.sqrt O := by
  -- basic quantities
  obtain ⟨s, hsd⟩ : ∃ s, s = Real.sqrt O := ⟨_, rfl⟩
  rw [← hsd]
  have hs : 0 < s := hsd ▸ Real.sqrt_pos.mpr hO
  have hsO : s ^ 2 = O := by rw [hsd]; exact Real.sq_sqrt hO.le
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hΔ1 : 0 < Δ + 1 := by linarith
  obtain ⟨S, hSd⟩ : ∃ S, S = (Δ + 1) * s := ⟨_, rfl⟩
  have hS : 0 < S := by rw [hSd]; positivity
  have hsS : s ≤ S := by rw [hSd]; nlinarith
  obtain ⟨a, had⟩ : ∃ a, a = max tstar s := ⟨_, rfl⟩
  obtain ⟨b, hbd⟩ : ∃ b, b = max a S := ⟨_, rfl⟩
  have hta : tstar ≤ a := had ▸ le_max_left _ _
  have hsa : s ≤ a := had ▸ le_max_right _ _
  have hab : a ≤ b := hbd ▸ le_max_left _ _
  have hSb : S ≤ b := hbd ▸ le_max_right _ _
  have hapos : 0 < a := lt_of_lt_of_le hs hsa
  have hbpos : 0 < b := lt_of_lt_of_le hapos hab
  -- integrability on the pieces
  have hI0 : IntegrableOn Q (Ioc 0 tstar) := hQint.mono_set (fun x hx => hx.1)
  have hIt : IntegrableOn Q (Ioi tstar) :=
    hQint.mono_set (fun x hx => lt_of_le_of_lt ht hx)
  have hI2 : IntegrableOn Q (Ioc tstar a) :=
    hQint.mono_set (fun x hx => lt_of_le_of_lt ht hx.1)
  have hIa : IntegrableOn Q (Ioi a) := hQint.mono_set (fun x hx => lt_trans hapos hx)
  have hI4 : IntegrableOn Q (Ioc a b) := hQint.mono_set (fun x hx => lt_trans hapos hx.1)
  have hI3 : IntegrableOn Q (Ioi b) := hQint.mono_set (fun x hx => lt_trans hbpos hx)
  -- decomposition of the integral
  have disj : ∀ x y : ℝ, Disjoint (Ioc x y) (Ioi y) := fun x y =>
    Set.disjoint_left.mpr (fun z hz hz' => (not_lt.mpr hz.2) hz')
  have e1 : ∫ u in Ioi 0, Q u = (∫ u in Ioc 0 tstar, Q u) + ∫ u in Ioi tstar, Q u := by
    rw [← setIntegral_union (disj 0 tstar) measurableSet_Ioi hI0 hIt, Ioc_union_Ioi_eq_Ioi ht]
  have e2 : ∫ u in Ioi tstar, Q u = (∫ u in Ioc tstar a, Q u) + ∫ u in Ioi a, Q u := by
    rw [← setIntegral_union (disj tstar a) measurableSet_Ioi hI2 hIa, Ioc_union_Ioi_eq_Ioi hta]
  have e3 : ∫ u in Ioi a, Q u = (∫ u in Ioc a b, Q u) + ∫ u in Ioi b, Q u := by
    rw [← setIntegral_union (disj a b) measurableSet_Ioi hI4 hI3, Ioc_union_Ioi_eq_Ioi hab]
  -- moment integral restricted to subsets of (0, ∞)
  have huQnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun u => u * Q u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (le_of_lt hu) (hQnn u)
  have mom_sub : ∀ T : Set ℝ, T ⊆ Ioi 0 → ∫ u in T, u * Q u ≤ (Δ + 1) * O / 2 := by
    intro T hT
    exact le_trans (setIntegral_mono_set huQint huQnn (Filter.Eventually.of_forall (fun x hx => hT hx))) hmom
  ---------------- piece 1 ----------------
  have p1 : ∫ u in Ioc 0 tstar, Q u ≤ s / Real.sqrt cW := by
    rw [← intervalIntegral.integral_of_le ht]
    calc ∫ u in (0:ℝ)..tstar, Q u ≤ Real.sqrt (O / cW) := hWRK
      _ = s / Real.sqrt cW := by rw [hsd]; exact Real.sqrt_div hO.le cW
  ---------------- piece 2 ----------------
  obtain ⟨p, hpd⟩ : ∃ p, p = 2 / ((m : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = cH ^ (-(1 / ((m : ℝ) + 1))) := ⟨_, rfl⟩
  have hp1 : p < 1 := by rw [hpd, div_lt_one hm1]; linarith
  have hd : 0 < d := hdd ▸ Real.rpow_pos_of_pos hcH _
  have hsub2 : Ioc tstar a ⊆ Ioc 0 s := by
    intro x hx
    refine ⟨lt_of_le_of_lt ht hx.1, ?_⟩
    have hx2 := hx.2
    rw [had, le_max_iff] at hx2
    rcases hx2 with h | h
    · exact absurd h (not_le.mpr hx.1)
    · exact h
  have hgint : IntegrableOn (fun u => d * s ^ p * u ^ (-p)) (Ioc 0 s) := by
    have hii := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s)
      (r := -p) (by linarith)).const_mul (d * s ^ p)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).mp hii
  have hgval : ∫ u in Ioc 0 s, d * s ^ p * u ^ (-p) = d * s / (1 - p) := by
    rw [← intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith))]
    rw [show -p + 1 = 1 - p by ring, Real.zero_rpow (by linarith : (1 - p) ≠ 0), sub_zero]
    have hsp : s ^ p * s ^ (1 - p) = s := by
      rw [← Real.rpow_add hs]; simp
    calc d * s ^ p * (s ^ (1 - p) / (1 - p)) = d * (s ^ p * s ^ (1 - p)) / (1 - p) := by ring
      _ = d * s / (1 - p) := by rw [hsp]
  have p2 : ∫ u in Ioc tstar a, Q u ≤ d * s / (1 - p) := by
    calc ∫ u in Ioc tstar a, Q u ≤ ∫ u in Ioc tstar a, d * s ^ p * u ^ (-p) := by
          refine setIntegral_mono_on hI2 (hgint.mono_set hsub2) measurableSet_Ioc ?_
          intro u hu
          have hu0 : 0 < u := lt_of_le_of_lt ht hu.1
          have := le_g m hcH hs hsO hu0 (hHSB u hu.1.le hu0)
          rw [← hpd, ← hdd] at this
          exact this
      _ ≤ ∫ u in Ioc 0 s, d * s ^ p * u ^ (-p) := by
          refine setIntegral_mono_set hgint ?_ (Filter.Eventually.of_forall (fun x hx => hsub2 hx))
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact mul_nonneg (by positivity) (Real.rpow_nonneg hu.1.le _)
      _ = d * s / (1 - p) := hgval
  ---------------- piece 4 ----------------
  obtain ⟨Lg, hLgd⟩ : ∃ L, L = Real.log (Δ + 2) := ⟨_, rfl⟩
  have hLg : 0 < Lg := by rw [hLgd]; exact Real.log_pos (by linarith)
  obtain ⟨X, hXd⟩ : ∃ X, X = (Δ + 1) ^ theta m := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = Lg ^ theta m := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = cH ^ (-(1 / (2 * (m : ℝ)))) := ⟨_, rfl⟩
  have hX : 0 < X := hXd ▸ Real.rpow_pos_of_pos hΔ1 _
  have hY : 0 < Y := hYd ▸ Real.rpow_pos_of_pos hLg _
  have hc : 0 < c := hcd ▸ Real.rpow_pos_of_pos hcH _
  have hX2 : X ^ (2 * m) = (Δ + 1) ^ (m - 1) := by
    rw [hXd, rpow_pow' hΔ1, theta_mul m hm, Real.rpow_natCast]
  have hY2 : Y ^ (2 * m) = Lg ^ (m - 1) := by
    rw [hYd, rpow_pow' hLg, theta_mul m hm, Real.rpow_natCast]
  have hc2 : c ^ (2 * m) = cH⁻¹ := by
    rw [hcd, rpow_pow' hcH]
    have : -(1 / (2 * (m : ℝ))) * (((2 * m : ℕ)) : ℝ) = -1 := by
      push_cast; field_simp
    rw [this, Real.rpow_neg_one]
  obtain ⟨α, hαd⟩ : ∃ α, α = c * X * Lg / (Y * (Δ + 1) * s) := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ β, β = c * X * s / Y := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hαd]; positivity
  have hβ : 0 < β := by rw [hβd]; positivity
  have hpar : O ≤ cH * β ^ (m + 1) * α ^ (m - 1) := by
    rw [hαd, hβd, ← hsO]
    exact param_identity m hm hcH hΔ1 hs hLg hc2 hX2 hY2
  have hsub4 : Ioc a b ⊆ Ioc s S := by
    intro x hx
    refine ⟨lt_of_le_of_lt hsa hx.1, ?_⟩
    have hx2 := hx.2
    rw [hbd, le_max_iff] at hx2
    rcases hx2 with h | h
    · exact absurd h (not_le.mpr hx.1)
    · exact h
  have hinvII : IntervalIntegrable (fun x : ℝ => x⁻¹) volume s S := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_inv₀.mono ?_
    intro x hx
    rw [Set.mem_uIcc] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases hx with h | h <;> linarith
  have hinvint : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc s S) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsS).mp hinvII
  have J2 : ∫ u in Ioc a b, u⁻¹ ≤ Lg := by
    calc ∫ u in Ioc a b, u⁻¹ ≤ ∫ u in Ioc s S, u⁻¹ := by
          refine setIntegral_mono_set hinvint ?_ (Filter.Eventually.of_forall (fun x hx => hsub4 hx))
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact inv_nonneg.mpr (le_of_lt (lt_trans hs hu.1))
      _ = Real.log (Δ + 1) := by
          rw [← intervalIntegral.integral_of_le hsS, integral_inv_of_pos hs hS, hSd]
          congr 1
          field_simp
      _ ≤ Lg := by rw [hLgd]; exact Real.log_le_log hΔ1 (by linarith)
  have huQ4 : IntegrableOn (fun u => u * Q u) (Ioc a b) :=
    huQint.mono_set (fun x hx => lt_trans hapos hx.1)
  have hinv4 : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc a b) := hinvint.mono_set hsub4
  have p4 : ∫ u in Ioc a b, Q u ≤ α * ((Δ + 1) * O / 2) + β * Lg := by
    calc ∫ u in Ioc a b, Q u ≤ ∫ u in Ioc a b, (α * (u * Q u) + β * u⁻¹) := by
          refine setIntegral_mono_on hI4 ((huQ4.const_mul α).add (hinv4.const_mul β))
            measurableSet_Ioc ?_
          intro u hu
          have hu0 : 0 < u := lt_trans hapos hu.1
          have htu : tstar ≤ u := le_trans hta hu.1.le
          have hA : 0 ≤ α * (u * Q u) := mul_nonneg hα.le (mul_nonneg hu0.le (hQnn u))
          have hB : 0 ≤ β * u⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr hu0.le)
          by_cases hαu : α * u < 1
          · have := le_beta_div m hm hcH hα hβ.le hu0 hαu hpar (hHSB u htu hu0)
            rw [div_eq_mul_inv] at this
            linarith
          · rw [not_lt] at hαu
            have : Q u ≤ α * (u * Q u) := by
              rw [← mul_assoc]; exact le_mul_of_one_le_left (hQnn u) hαu
            linarith
      _ = α * (∫ u in Ioc a b, u * Q u) + β * (∫ u in Ioc a b, u⁻¹) := by
          rw [integral_add (huQ4.const_mul α) (hinv4.const_mul β), integral_const_mul,
            integral_const_mul]
      _ ≤ α * ((Δ + 1) * O / 2) + β * Lg := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (mom_sub _ (fun x hx => lt_trans hapos hx.1)) hα.le
          · exact mul_le_mul_of_nonneg_left J2 hβ.le
  ---------------- piece 3 ----------------
  have huQ3 : IntegrableOn (fun u => u * Q u) (Ioi b) :=
    huQint.mono_set (fun x hx => lt_trans hbpos hx)
  have p3 : ∫ u in Ioi b, Q u ≤ S⁻¹ * ((Δ + 1) * O / 2) := by
    calc ∫ u in Ioi b, Q u ≤ ∫ u in Ioi b, S⁻¹ * (u * Q u) := by
          refine setIntegral_mono_on hI3 (huQ3.const_mul S⁻¹) measurableSet_Ioi ?_
          intro u hu
          have hSu : 1 ≤ S⁻¹ * u := by
            rw [inv_mul_eq_div, one_le_div hS]
            exact le_trans hSb (le_of_lt hu)
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (hQnn u) hSu
      _ = S⁻¹ * ∫ u in Ioi b, u * Q u := integral_const_mul _ _
      _ ≤ S⁻¹ * ((Δ + 1) * O / 2) :=
          mul_le_mul_of_nonneg_left (mom_sub _ (fun x hx => lt_trans hbpos hx))
            (inv_nonneg.mpr hS.le)
  ---------------- closed forms ----------------
  have p3val : S⁻¹ * ((Δ + 1) * O / 2) = s / 2 := by
    rw [hSd, ← hsO]; field_simp
  have hLgpow : Lg ^ (1 - theta m) = Lg / Y := by
    rw [Real.rpow_sub hLg, Real.rpow_one, hYd]
  have p4val : α * ((Δ + 1) * O / 2) + β * Lg = constB m cH * X * (Lg / Y) * s := by
    rw [hαd, hβd, ← hsO, constB, ← hcd]
    field_simp
    ring
  have hCM : CM m cH cW Δ * s =
      s / Real.sqrt cW + d * s / (1 - p) + s / 2 + constB m cH * X * (Lg / Y) * s := by
    rw [CM, constA, ← hLgd, ← hXd, hLgpow, ← hdd, ← hpd]
    ring
  rw [e1, e2, e3, hCM]
  linarith [p1, p2, p3, p4, p3val, p4val]

end WseptExponent
