import FkSlab.Charge

/-!
# Deletion Distance, Arm-Cap Bound, Grid Iteration, and Good Square (§6)

This module formalizes the core finite-volume theorems of §6:
1. `delDist` and its properties (`delDist_eq_zero_of_not`, `delDist_le_openCount`,
   `delDist_le_diff`, `delDist_mono`).
2. `fk_del_dist_diff_ineq` and `fk_del_dist_integrated` (`\eqref{del}`):
   for any nontrivial increasing event `A` on a finite graph `G` and `0 < a ≤ b < 1`,
   `P_b(A^c) ≤ exp(-4 * (b - a) * E_a[delDist A])`.
3. `fk_arm_cap_chernoff` (`\eqref{cap}`):
   elementary binomial-domination exponential tail bound (zero measure theory):
   if `∀ S ⊆ I, P(∀ i ∈ S, E i) ≤ p^|S|` and `0 < p < t`, then
   `P(#{i ∈ I : E i} ≥ t * |I|) ≤ exp(-|I| * (t * log(t/p) - (t - p)))`.
4. `fk_grid_kappa_lower`: `0.9 * ∏_{j < i} (1 - 2^{-j-6}) > 0.87` for all `i : ℕ`.
5. `fk_grid_exponent_growth`: for `d ≥ 3`, `η_i * s_i^2 * λ_i^{d-1}` grows as `≥ 32^i`.
6. `fk_good_square_sum_lt_half` (§6.1):
   for `δ > 0` with `128 * δ^(1/169) ≤ 1/40`,
   `∑_{k=1}^{N} 2 * (2k+1)^2 * 8^{2k} * δ^{k/169} < 1/2` uniformly for all `N : ℕ`.
-/

namespace FkSlab.FinGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### Deletion distance `D_del(A)` and `\eqref{del}` -/

/-- The minimum number of open edges whose deletion turns `ω` into a configuration where `A` fails;
equals `0` when `¬ A ω`. -/
noncomputable def delDist (A : Config E → Prop) (ω : Config E) : ℕ :=
  sInf {k : ℕ | ∃ ω' : Config E, ω' ≤ ω ∧ ¬ A ω' ∧
    openCount ω - openCount ω' = k}

lemma openCount_le_of_le {ω₁ ω₂ : Config E} (hle : ω₁ ≤ ω₂) :
    openCount ω₁ ≤ openCount ω₂ := by
  unfold openCount
  exact Finset.card_le_card fun e he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle e (Finset.mem_filter.mp he).2⟩

lemma delDist_eq_zero_of_not {A : Config E → Prop} {ω : Config E} (h : ¬ A ω) :
    delDist A ω = 0 := by
  unfold delDist
  have hmem : 0 ∈ {k : ℕ | ∃ ω' : Config E, ω' ≤ ω ∧ ¬ A ω' ∧ openCount ω - openCount ω' = k} :=
    ⟨ω, le_rfl, h, Nat.sub_self _⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)

lemma delDist_le_diff {A : Config E → Prop} {ω ω' : Config E} (hle : ω' ≤ ω) (hnot : ¬ A ω') :
    delDist A ω ≤ openCount ω - openCount ω' := by
  unfold delDist
  exact Nat.sInf_le ⟨ω', hle, hnot, rfl⟩

lemma delDist_le_openCount {A : Config E → Prop} (hfalse : ¬ A (fun _ => false)) (ω : Config E) :
    delDist A ω ≤ openCount ω := by
  have hle : (fun _ : E => false) ≤ ω := fun _ h => by cases h
  have h0 : openCount (fun _ : E => false) = 0 := by unfold openCount; simp
  have := delDist_le_diff hle hfalse
  rwa [h0, Nat.sub_zero] at this

lemma delDist_mono {A : Config E → Prop}
    (hA_inc : ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → A ω₁ → A ω₂)
    (hfalse : ¬ A (fun _ => false)) :
    IsIncreasing (fun ω => (delDist A ω : ℝ)) := by
  intro ω₁ ω₂ hle
  suffices hnat : delDist A ω₁ ≤ delDist A ω₂ by dsimp only; exact_mod_cast hnat
  have hne : ({k : ℕ | ∃ ω' : Config E, ω' ≤ ω₂ ∧ ¬ A ω' ∧ openCount ω₂ - openCount ω' = k}).Nonempty :=
    ⟨openCount ω₂, (fun _ => false), (fun _ h => by cases h), hfalse, by unfold openCount; simp⟩
  obtain ⟨ω₂', hle₂, hnot₂, hdiff₂⟩ := Nat.sInf_mem hne
  let ω₁' : Config E := cfgMin ω₁ ω₂'
  have hle₁ : ω₁' ≤ ω₁ := fun e he => by simp only [ω₁', cfgMin, Bool.and_eq_true] at he; exact he.1
  have hle₁₂ : ω₁' ≤ ω₂' := fun e he => by simp only [ω₁', cfgMin, Bool.and_eq_true] at he; exact he.2
  have hnot₁ : ¬ A ω₁' := fun h1 => hnot₂ (hA_inc ω₁' ω₂' hle₁₂ h1)
  have hdel₁ : delDist A ω₁ ≤ openCount ω₁ - openCount ω₁' := delDist_le_diff hle₁ hnot₁
  -- Notice `{e : ω₁ e = true ∧ ω₁' e = false} ⊆ {e : ω₂ e = true ∧ ω₂' e = false}`.
  have hsub_eq : ∀ {a b : Config E}, b ≤ a →
      openCount a - openCount b = (Finset.univ.filter (fun e => a e = true ∧ b e = false)).card := by
    intro a b hba
    have hsub : Finset.univ.filter (fun e => b e = true) ⊆ Finset.univ.filter (fun e => a e = true) :=
      fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba e (Finset.mem_filter.mp he).2⟩
    have hsdiff : Finset.univ.filter (fun e => a e = true) \ Finset.univ.filter (fun e => b e = true) =
        Finset.univ.filter (fun e => a e = true ∧ b e = false) := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h : b e <;> simp
    unfold openCount
    rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hcard_le : openCount ω₁ - openCount ω₁' ≤ openCount ω₂ - openCount ω₂' := by
    rw [hsub_eq hle₁, hsub_eq hle₂]
    refine Finset.card_le_card fun e he => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    refine ⟨hle e he.1, ?_⟩
    have hmin := he.2; dsimp only [ω₁', cfgMin] at hmin
    rw [he.1, Bool.true_and] at hmin; exact hmin
  calc delDist A ω₁ ≤ openCount ω₁ - openCount ω₁' := hdel₁
    _ ≤ openCount ω₂ - openCount ω₂' := hcard_le
    _ = delDist A ω₂ := hdiff₂

/-- Pointwise differential deletion-distance inequality `\eqref{del}`:
for any nontrivial increasing event `A`, `p ∈ (0, 1)`, `q ≥ 1`, and `P_p(A^c) > 0`,
`E_p[delDist A] ≤ ∑_e (E_p[ω_e] - E_p[ω_e | A^c])`. -/
theorem fk_del_dist_mean_le_diff (G : FinGraph V E) (ξ : Setoid V) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (A : Config E → Prop) [DecidablePred A]
    (hA_inc : ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → A ω₁ → A ω₂)
    (hfalse : ¬ A (fun _ => false))
    (hAc_pos : 0 < G.fkEventProb ξ p q (fun ω => ¬ A ω)) :
    G.fkExpect ξ p q (fun ω => (delDist A ω : ℝ)) ≤
    ∑ e : E, (G.fkExpect ξ p q (fun ω => if ω e = true then 1 else 0) -
      G.fkExpect ξ p q (fun ω => if ¬ A ω then (if ω e = true then 1 else 0) else 0) /
        G.fkEventProb ξ p q (fun ω => ¬ A ω)) := by
  let f : Config E → ℝ := fun ω => if ¬ A ω then (openCount ω : ℝ) else 0
  let g : Config E → ℝ := fun ω => (openCount ω : ℝ) - (delDist A ω : ℝ)
  have hfg : ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → f ω₁ ≤ g ω₂ := by
    intro ω₁ ω₂ hle; dsimp only [f, g]
    by_cases h1 : ¬ A ω₁
    · rw [if_pos h1]
      have hdel := delDist_le_diff hle h1
      have hcnt : openCount ω₁ ≤ openCount ω₂ := openCount_le_of_le hle
      have h1r : (delDist A ω₂ : ℝ) ≤ (openCount ω₂ : ℝ) - (openCount ω₁ : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr hdel
        rwa [Nat.cast_sub hcnt] at this
      linarith
    · rw [if_neg h1]
      have hle_cnt : (delDist A ω₂ : ℝ) ≤ (openCount ω₂ : ℝ) := by
        exact_mod_cast delDist_le_openCount hfalse ω₂
      linarith
  have hAc_dec : ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → ¬ A ω₂ → ¬ A ω₁ :=
    fun ω₁ ω₂ hle h2 h1 => h2 (hA_inc ω₁ ω₂ hle h1)
  have hhol := G.fk_holley_cond_dec ξ hp0 hp1 hq (fun ω => ¬ A ω) hAc_dec hAc_pos hfg
  have hopen_eq : ∀ ω : Config E,
      (openCount ω : ℝ) = ∑ e : E, (if ω e = true then (1 : ℝ) else 0) := fun ω => by
    unfold openCount; simp [Finset.sum_boole]
  have hLHS : (∑ ω : Config E, if ¬ A ω then G.fkProb ξ p q ω * f ω else 0) /
        G.fkEventProb ξ p q (fun ω => ¬ A ω) =
      ∑ e : E, G.fkExpect ξ p q (fun ω => if ¬ A ω then (if ω e = true then 1 else 0) else 0) /
        G.fkEventProb ξ p q (fun ω => ¬ A ω) := by
    rw [← Finset.sum_div]; congr 1
    unfold fkExpect
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [f]
    by_cases h : ¬ A ω
    · rw [if_pos h, if_pos h, hopen_eq ω, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [if_pos h]
    · rw [if_neg h]; exact (Finset.sum_eq_zero fun e _ => by rw [if_neg h, mul_zero]).symm
  have hRHS : G.fkExpect ξ p q g =
      (∑ e : E, G.fkExpect ξ p q (fun ω => if ω e = true then 1 else 0)) -
      G.fkExpect ξ p q (fun ω => (delDist A ω : ℝ)) := by
    unfold fkExpect; dsimp only [g]
    have h1 : (∑ ω : Config E, G.fkProb ξ p q ω * ((openCount ω : ℝ) - (delDist A ω : ℝ))) =
        (∑ ω : Config E, G.fkProb ξ p q ω * (openCount ω : ℝ)) -
        ∑ ω : Config E, G.fkProb ξ p q ω * (delDist A ω : ℝ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _
    rw [h1]; congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => by rw [← Finset.mul_sum, ← hopen_eq ω]
  rw [hLHS, hRHS] at hhol
  rw [Finset.sum_sub_distrib]
  linarith [hhol]

/-- Integrated deletion-distance inequality `\eqref{del}`:
for any nontrivial increasing event `A` on a finite graph `G`, `q ≥ 1`, and `0 < a ≤ b < 1`,
`P_b(A^c) ≤ exp(-4 * (b - a) * E_a[delDist A])`. -/
theorem fk_del_dist_integrated (G : FinGraph V E) (ξ : Setoid V) {q a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) (hq : 1 ≤ q)
    (A : Config E → Prop) [DecidablePred A]
    (hA_inc : ∀ ω₁ ω₂ : Config E, ω₁ ≤ ω₂ → A ω₁ → A ω₂)
    (hfalse : ¬ A (fun _ => false)) :
    G.fkEventProb ξ b q (fun ω => ¬ A ω) ≤
    Real.exp (-4 * (b - a) * G.fkExpect ξ a q (fun ω => (delDist A ω : ℝ))) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  -- For every `t ∈ (0, 1)`, `P_t(A^c) > 0` because `ω = false` has positive weight!
  have hAc_pos : ∀ t : ℝ, 0 < t → t < 1 → 0 < G.fkEventProb ξ t q (fun ω => ¬ A ω) := by
    intro t ht0 ht1
    unfold fkEventProb
    have h0_pos : 0 < G.fkProb ξ t q (fun _ => false) := by
      unfold fkProb
      exact div_pos (G.fkWeight_pos ξ ht0 ht1 hq0 _) (G.fkZ_pos ξ ht0 ht1 hq0)
    calc 0 < G.fkProb ξ t q (fun _ => false) := h0_pos
      _ = (if ¬ A (fun _ => false) then G.fkProb ξ t q (fun _ => false) else 0) := by rw [if_pos hfalse]
      _ ≤ ∑ ω : Config E, if ¬ A ω then G.fkProb ξ t q ω else 0 :=
          Finset.single_le_sum (f := fun ω => if ¬ A ω then G.fkProb ξ t q ω else 0) (fun ω _ => by
            by_cases h : ¬ A ω
            · rw [if_pos h]; exact G.fkProb_nonneg ξ ht0.le ht1.le hq0 ω
            · rw [if_neg h]) (Finset.mem_univ _)
      _ = _ := Finset.sum_congr rfl fun ω _ => by congr 1
  let F (t : ℝ) : ℝ := -Real.log (G.fkEventProb ξ t q (fun ω => ¬ A ω))
  let d (t : ℝ) : ℝ := (∑ e : E,
    (G.fkExpect ξ t q (fun ω => if ω e = true then 1 else 0) -
     G.fkExpect ξ t q (fun ω => if ¬ A ω then (if ω e = true then 1 else 0) else 0) /
       G.fkEventProb ξ t q (fun ω => ¬ A ω))) / (t * (1 - t))
  have hsub_Ioo : Set.uIcc a b ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hb1⟩
  have hF_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (d t) t := fun t ht =>
    G.hasDerivAt_neg_log_fkEventProb ξ hq0 (fun ω => ¬ A ω)
      (hsub_Ioo ht).1 (hsub_Ioo ht).2 (hAc_pos t (hsub_Ioo ht).1 (hsub_Ioo ht).2)
  have hAc_cont : ContinuousOn (fun t => G.fkEventProb ξ t q (fun ω => ¬ A ω)) (Set.uIcc a b) := by
    have heq : (fun t => G.fkEventProb ξ t q (fun ω => ¬ A ω)) =
        (fun t => G.fkExpect ξ t q (fun ω => if ¬ A ω then 1 else 0)) := by
      funext t; unfold fkEventProb fkExpect
      exact Finset.sum_congr rfl fun ω _ => by by_cases h : ¬ A ω <;> simp [h]
    rw [heq]; exact (G.continuousOn_fkExpect ξ hq0 _).mono hsub_Ioo
  have hd_cont : ContinuousOn d (Set.uIcc a b) := by
    have hsum : ∀ (s : Finset E), ContinuousOn (fun t => ∑ e ∈ s,
        (G.fkExpect ξ t q (fun ω => if ω e = true then 1 else 0) -
         G.fkExpect ξ t q (fun ω => if ¬ A ω then (if ω e = true then 1 else 0) else 0) /
           G.fkEventProb ξ t q (fun ω => ¬ A ω))) (Set.uIcc a b) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert e s he ih =>
        simp_rw [Finset.sum_insert he]
        exact (((G.continuousOn_fkExpect ξ hq0 _).mono hsub_Ioo).sub
          (((G.continuousOn_fkExpect ξ hq0 _).mono hsub_Ioo).div hAc_cont
            fun t ht => (hAc_pos t (hsub_Ioo ht).1 (hsub_Ioo ht).2).ne')).add ih
    exact (hsum Finset.univ).div ((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn)
      fun t ht => (mul_pos (hsub_Ioo ht).1 (sub_pos.mpr (hsub_Ioo ht).2)).ne'
  have hftc : (∫ t in a..b, d t) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hd_cont.intervalIntegrable
  have hpt_ge : ∀ t ∈ Set.Icc a b,
      4 * G.fkExpect ξ a q (fun ω => (delDist A ω : ℝ)) ≤ d t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
    have hmean_ge : G.fkExpect ξ a q (fun ω => (delDist A ω : ℝ)) ≤
        G.fkExpect ξ t q (fun ω => (delDist A ω : ℝ)) :=
      G.fk_mono le_rfl ha0.le ht.1 ht1.le hq (delDist_mono hA_inc hfalse)
    have hdel_le := G.fk_del_dist_mean_le_diff ξ ht0 ht1 hq A hA_inc hfalse (hAc_pos t ht0 ht1)
    have hprod_pos : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.mpr ht1)
    have hprod_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hE_nn : 0 ≤ G.fkExpect ξ a q (fun ω => (delDist A ω : ℝ)) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (G.fkProb_nonneg ξ ha0.le (hab.trans hb1.le) hq0 ω) (Nat.cast_nonneg _)
    dsimp only [d]
    rw [le_div_iff₀ hprod_pos]
    calc 4 * G.fkExpect ξ a q (fun ω => (delDist A ω : ℝ)) * (t * (1 - t))
        ≤ 4 * G.fkExpect ξ a q (fun ω => (delDist A ω : ℝ)) * (1 / 4) :=
          mul_le_mul_of_nonneg_left hprod_le (by linarith)
      _ = G.fkExpect ξ a q (fun ω => (delDist A ω : ℝ)) := by ring
      _ ≤ G.fkExpect ξ t q (fun ω => (delDist A ω : ℝ)) := hmean_ge
      _ ≤ _ := hdel_le
  have hint_ge : 4 * (b - a) * G.fkExpect ξ a q (fun ω => (delDist A ω : ℝ)) ≤ F b - F a := by
    rw [← hftc]
    have hconst : (∫ _t in a..b, 4 * G.fkExpect ξ a q (fun ω => (delDist A ω : ℝ))) =
        4 * (b - a) * G.fkExpect ξ a q (fun ω => (delDist A ω : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hab intervalIntegrable_const hd_cont.intervalIntegrable hpt_ge
  have hFa_nn : 0 ≤ F a := by
    dsimp only [F]
    have hle1 : G.fkEventProb ξ a q (fun ω => ¬ A ω) ≤ 1 := by
      unfold fkEventProb
      calc _ ≤ ∑ ω : Config E, G.fkProb ξ a q ω :=
            Finset.sum_le_sum fun ω _ => by
              split_ifs
              · exact le_rfl
              · exact G.fkProb_nonneg ξ ha0.le (hab.trans hb1.le) hq0 ω
        _ = 1 := G.sum_fkProb_eq_one ξ ha0.le (hab.trans hb1.le) hq0
    linarith [Real.log_nonpos (hAc_pos a ha0 (lt_of_le_of_lt hab hb1)).le hle1]
  have hlog_le : Real.log (G.fkEventProb ξ b q (fun ω => ¬ A ω)) ≤
      -4 * (b - a) * G.fkExpect ξ a q (fun ω => (delDist A ω : ℝ)) := by
    dsimp only [F] at hint_ge hFa_nn; linarith
  have hb_pos := hAc_pos b (lt_of_lt_of_le ha0 hab) hb1
  calc G.fkEventProb ξ b q (fun ω => ¬ A ω)
      = Real.exp (Real.log (G.fkEventProb ξ b q (fun ω => ¬ A ω))) := (Real.exp_log hb_pos).symm
    _ ≤ Real.exp (-4 * (b - a) * G.fkExpect ξ a q (fun ω => (delDist A ω : ℝ))) :=
        Real.exp_le_exp.mpr hlog_le

/-! ### Elementary Chernoff tail bound for binomial domination (`\eqref{cap}`) -/

/-- Elementary binomial-domination exponential tail bound used in `\eqref{cap}`:
if a finite probability measure `μ` on `Ω` satisfies `∀ S ⊆ I, μ(∀ i ∈ S, E i) ≤ p^{|S|}`
with `0 < p < t`, then
`μ(#{i ∈ I : E i} ≥ t * |I|) ≤ exp(-|I| * (t * log(t / p) - (t - p)))`. -/
theorem fk_arm_cap_chernoff {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (μ : Ω → ℝ) (hμ_nn : ∀ ω, 0 ≤ μ ω)
    (I : Finset ι) (ev : ι → Ω → Prop) [∀ i, DecidablePred (ev i)]
    {p t : ℝ} (hp0 : 0 < p) (hpt : p < t)
    (hdom : ∀ S : Finset ι, S ⊆ I →
      (∑ ω : Ω, if ∀ i ∈ S, ev i ω then μ ω else 0) ≤ p ^ S.card) :
    (∑ ω : Ω, if t * (I.card : ℝ) ≤ ((I.filter (fun i => ev i ω)).card : ℝ) then μ ω else 0) ≤
    Real.exp (-(I.card : ℝ) * (t * Real.log (t / p) - (t - p))) := by
  set lam : ℝ := Real.log (t / p)
  have hlam_pos : 0 < lam := Real.log_pos (by rw [one_lt_div hp0]; exact hpt)
  have hexp_lam : Real.exp lam = t / p := Real.exp_log (div_pos (hp0.trans hpt) hp0)
  have hexp_sub_nn : 0 ≤ Real.exp lam - 1 := by linarith [Real.one_le_exp hlam_pos.le]
  -- Expand `∏_{i ∈ I} (1 + (e^λ - 1) 1_{ev i ω}) = ∑_{S ⊆ I} (e^λ - 1)^{|S|} 1_{∀ i ∈ S, ev i ω}`.
  have hprod_exp : ∀ ω : Ω,
      Real.exp (lam * ((I.filter (fun i => ev i ω)).card : ℝ)) =
      ∑ S ∈ I.powerset, (Real.exp lam - 1) ^ S.card * if ∀ i ∈ S, ev i ω then (1 : ℝ) else 0 := by
    intro ω
    have h1 : Real.exp (lam * ((I.filter (fun i => ev i ω)).card : ℝ)) =
        ∏ i ∈ I, (1 + (Real.exp lam - 1) * if ev i ω then (1 : ℝ) else 0) := by
      rw [show lam * ((I.filter (fun i => ev i ω)).card : ℝ) =
          ∑ i ∈ I, if ev i ω then lam else 0 by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]]
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
    rw [h1]
    have hprod_eq : (∏ i ∈ I, (1 + (Real.exp lam - 1) * if ev i ω then (1 : ℝ) else 0)) =
        ∏ i ∈ I, ((Real.exp lam - 1) * (if ev i ω then (1 : ℝ) else 0) + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hprod_eq, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_const_one, mul_one]
    by_cases hS : ∀ i ∈ S, ev i ω
    · rw [if_pos hS, mul_one]
      calc (∏ i ∈ S, (Real.exp lam - 1) * if ev i ω then (1 : ℝ) else 0)
          = ∏ _i ∈ S, (Real.exp lam - 1) :=
            Finset.prod_congr rfl fun i hi => by rw [if_pos (hS i hi), mul_one]
        _ = (Real.exp lam - 1) ^ S.card := by rw [Finset.prod_const]
    · rw [if_neg hS, mul_zero]
      push_neg at hS
      obtain ⟨i, hi, hni⟩ := hS
      exact Finset.prod_eq_zero hi (by rw [if_neg hni, mul_zero])
  -- Take expectation and apply `hdom`.
  have hmgf : (∑ ω : Ω, μ ω * Real.exp (lam * ((I.filter (fun i => ev i ω)).card : ℝ))) ≤
      Real.exp ((I.card : ℝ) * (t - p)) := by
    calc (∑ ω : Ω, μ ω * Real.exp (lam * ((I.filter (fun i => ev i ω)).card : ℝ)))
        = ∑ S ∈ I.powerset, (Real.exp lam - 1) ^ S.card *
            ∑ ω : Ω, if ∀ i ∈ S, ev i ω then μ ω else 0 := by
          simp_rw [hprod_exp, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h : ∀ i ∈ S, ev i ω
          · simp [h, mul_comm]
          · simp [h]
      _ ≤ ∑ S ∈ I.powerset, (Real.exp lam - 1) ^ S.card * p ^ S.card :=
          Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
            (hdom S (Finset.mem_powerset.mp hS)) (pow_nonneg hexp_sub_nn _)
      _ = ∑ S ∈ I.powerset, ((Real.exp lam - 1) * p) ^ S.card :=
          Finset.sum_congr rfl fun S _ => (mul_pow _ _ _).symm
      _ = (1 + (Real.exp lam - 1) * p) ^ I.card := by
          have := Finset.prod_add (s := I) (f := fun _ => (Real.exp lam - 1) * p) (g := fun _ => (1 : ℝ))
          simpa [Finset.prod_const, add_comm] using this.symm
      _ = (1 + (t - p)) ^ I.card := by
          congr 1; rw [hexp_lam]; field_simp [hp0.ne']
      _ ≤ (Real.exp (t - p)) ^ I.card :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp (t - p) |>.trans_eq' (by ring)) _
      _ = Real.exp ((I.card : ℝ) * (t - p)) := by rw [← Real.exp_nat_mul]
  -- Exponential Markov inequality.
  have hmk : Real.exp (lam * (t * (I.card : ℝ))) *
      (∑ ω : Ω, if t * (I.card : ℝ) ≤ ((I.filter (fun i => ev i ω)).card : ℝ) then μ ω else 0) ≤
      ∑ ω : Ω, μ ω * Real.exp (lam * ((I.filter (fun i => ev i ω)).card : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : t * (I.card : ℝ) ≤ ((I.filter (fun i => ev i ω)).card : ℝ)
    · rw [if_pos h, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hlam_pos.le)) (hμ_nn ω)
    · rw [if_neg h, mul_zero]
      exact mul_nonneg (hμ_nn ω) (Real.exp_pos _).le
  have hcomb := hmk.trans hmgf
  calc (∑ ω : Ω, if t * (I.card : ℝ) ≤ ((I.filter (fun i => ev i ω)).card : ℝ) then μ ω else 0)
      = Real.exp (-(lam * (t * (I.card : ℝ)))) *
          (Real.exp (lam * (t * (I.card : ℝ))) *
            ∑ ω : Ω, if t * (I.card : ℝ) ≤ ((I.filter (fun i => ev i ω)).card : ℝ) then μ ω else 0) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(lam * (t * (I.card : ℝ)))) * Real.exp ((I.card : ℝ) * (t - p)) :=
        mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le
    _ = Real.exp (-(I.card : ℝ) * (t * Real.log (t / p) - (t - p))) := by
        rw [← Real.exp_add]; congr 1; dsimp only [lam]; ring

/-! ### Geometric iteration constants (§6) -/

/-- Density parameter lower bound for the §6 grid iteration:
`0.9 * ∏_{j < i} (1 - 2^{-j-6}) > 0.87` for every `i : ℕ`. -/
theorem fk_grid_kappa_lower (i : ℕ) :
    (87 : ℝ) / 100 < (9 : ℝ) / 10 * ∏ j ∈ Finset.range i, (1 - ((2 : ℝ) ^ (j + 6))⁻¹) := by
  have hprod : 1 - ∑ j ∈ Finset.range i, ((2 : ℝ) ^ (j + 6))⁻¹ ≤
      ∏ j ∈ Finset.range i, (1 - ((2 : ℝ) ^ (j + 6))⁻¹) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      set x := ((2 : ℝ) ^ (i + 6))⁻¹
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by
        dsimp only [x]; rw [inv_le_one₀ (by positivity)]
        exact one_le_pow₀ (by norm_num)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range i, ((2 : ℝ) ^ (j + 6))⁻¹ :=
        Finset.sum_nonneg fun _ _ => by positivity
      calc 1 - (∑ j ∈ Finset.range i, ((2 : ℝ) ^ (j + 6))⁻¹ + x)
          ≤ (1 - ∑ j ∈ Finset.range i, ((2 : ℝ) ^ (j + 6))⁻¹) * (1 - x) := by nlinarith
        _ ≤ (∏ j ∈ Finset.range i, (1 - ((2 : ℝ) ^ (j + 6))⁻¹)) * (1 - x) :=
            mul_le_mul_of_nonneg_right ih (by linarith)
  have hgeo : ∑ j ∈ Finset.range i, ((2 : ℝ) ^ (j + 6))⁻¹ < (1 : ℝ) / 32 := by
    have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((2 : ℝ) ^ j)⁻¹ = 2 - 2 * ((2 : ℝ) ^ n)⁻¹ := by
      intro n; induction n with
      | zero => simp
      | succ n ihn => rw [Finset.sum_range_succ, ihn, pow_succ]; field_simp; ring
    have heq : ∑ j ∈ Finset.range i, ((2 : ℝ) ^ (j + 6))⁻¹ =
        (1 / 64 : ℝ) * ∑ j ∈ Finset.range i, ((2 : ℝ) ^ j)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; field_simp; norm_num
    rw [heq, hsum i]
    have : (0 : ℝ) < 2 * ((2 : ℝ) ^ i)⁻¹ := by positivity
    linarith
  linarith [hprod, hgeo]

/-- Geometric growth of the deletion-distance exponent for `d ≥ 3` (§6):
with `s_i = 2^{-i-6}`, `λ_i = Λ_0 * 16^i`, `η_i = η_0 * 2^{-i}`,
`η_i * s_i^2 * λ_i^{d-1} ≥ η_0 * 2^{-12} * Λ_0^{d-1} * 32^i`. -/
theorem fk_grid_exponent_growth {d : ℕ} (hd : 3 ≤ d) {η₀ Λ₀ : ℝ}
    (hη₀ : 0 ≤ η₀) (hΛ₀ : 1 ≤ Λ₀) (i : ℕ) :
    η₀ * ((2 : ℝ) ^ (12 : ℕ))⁻¹ * Λ₀ ^ (d - 1) * (32 : ℝ) ^ i ≤
    (η₀ * ((2 : ℝ) ^ i)⁻¹) * (((2 : ℝ) ^ (i + 6))⁻¹) ^ 2 * (Λ₀ * (16 : ℝ) ^ i) ^ (d - 1) := by
  have hd2 : 2 ≤ d - 1 := by omega
  have h16 : (256 : ℝ) ^ i ≤ ((16 : ℝ) ^ i) ^ (d - 1) := by
    calc (256 : ℝ) ^ i = ((16 : ℝ) ^ 2) ^ i := by norm_num
      _ = ((16 : ℝ) ^ i) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((16 : ℝ) ^ i) ^ (d - 1) := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hd2
  have hpow : (η₀ * ((2 : ℝ) ^ i)⁻¹) * (((2 : ℝ) ^ (i + 6))⁻¹) ^ 2 * (Λ₀ * (16 : ℝ) ^ i) ^ (d - 1) =
      η₀ * ((2 : ℝ) ^ (12 : ℕ))⁻¹ * Λ₀ ^ (d - 1) * (((2 : ℝ) ^ i)⁻¹ ^ 3 * ((16 : ℝ) ^ i) ^ (d - 1)) := by
    rw [mul_pow, pow_add, mul_inv, mul_pow]; field_simp
  rw [hpow]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hη₀ (by positivity)) (pow_nonneg (by linarith) _))
  calc (32 : ℝ) ^ i = ((2 : ℝ) ^ i)⁻¹ ^ 3 * (256 : ℝ) ^ i := by
        rw [inv_pow, ← pow_mul, show (256 : ℝ) ^ i = (2 : ℝ) ^ (8 * i) by
          rw [pow_mul]; norm_num]
        rw [show (32 : ℝ) ^ i = (2 : ℝ) ^ (5 * i) by rw [pow_mul]; norm_num]
        rw [show 8 * i = 5 * i + i * 3 by ring, pow_add]; field_simp
    _ ≤ ((2 : ℝ) ^ i)⁻¹ ^ 3 * ((16 : ℝ) ^ i) ^ (d - 1) :=
        mul_le_mul_of_nonneg_left h16 (by positivity)

/-! ### Good-square Peierls / DFS sum (§6.1) -/

/-- Exact finite sum bound for the §6.1 good-square argument:
if `δ > 0` satisfies `128 * δ^{1/169} ≤ 1 / 40`, then for every cutoff `N : ℕ`,
`∑_{k=1}^{N} 2 * (2k + 1)^2 * 8^{2k} * δ^{k / 169} < 1 / 2`. -/
theorem fk_good_square_sum_lt_half {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_small : 128 * δ ^ ((1 : ℝ) / 169) ≤ 1 / 40) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, 2 * (2 * (k : ℝ) + 1) ^ 2 * (8 : ℝ) ^ (2 * k) *
      δ ^ ((k : ℝ) / 169) < 1 / 2 := by
  set r : ℝ := 128 * δ ^ ((1 : ℝ) / 169)
  have hr0 : 0 < r := by positivity
  have hr_le : r ≤ 1 / 40 := hδ_small
  have hterm : ∀ k : ℕ, 1 ≤ k →
      2 * (2 * (k : ℝ) + 1) ^ 2 * (8 : ℝ) ^ (2 * k) * δ ^ ((k : ℝ) / 169) ≤ 18 * r ^ k := by
    intro k hk
    have hpoly : (2 * (k : ℝ) + 1) ^ 2 ≤ 9 * (2 : ℝ) ^ k := by
      clear hk hδ_small hr0 hr_le
      induction k with
      | zero => norm_num
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; norm_num
        · by_cases hk1 : k = 1
          · subst hk1; norm_num
          · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
            push_cast
            have hstep : (2 * (k : ℝ) + 3) ^ 2 ≤ 2 * (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
            calc (2 * ((k : ℝ) + 1) + 1) ^ 2 = (2 * (k : ℝ) + 3) ^ 2 := by ring
              _ ≤ 2 * (2 * (k : ℝ) + 1) ^ 2 := hstep
              _ ≤ 2 * (9 * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
              _ = 9 * (2 : ℝ) ^ (k + 1) := by ring
    have h8 : (8 : ℝ) ^ (2 * k) = (64 : ℝ) ^ k := by rw [pow_mul]; norm_num
    have hδk : δ ^ ((k : ℝ) / 169) = (δ ^ ((1 : ℝ) / 169)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ0.le]; congr 1; ring
    have hrk : r ^ k = (2 : ℝ) ^ k * (64 : ℝ) ^ k * (δ ^ ((1 : ℝ) / 169)) ^ k := by
      dsimp only [r]; rw [mul_pow, show (128 : ℝ) ^ k = (2 : ℝ) ^ k * (64 : ℝ) ^ k by
        rw [← mul_pow]; norm_num]
    rw [h8, hδk, hrk]
    calc 2 * (2 * (k : ℝ) + 1) ^ 2 * (64 : ℝ) ^ k * (δ ^ ((1 : ℝ) / 169)) ^ k
        ≤ 2 * (9 * (2 : ℝ) ^ k) * (64 : ℝ) ^ k * (δ ^ ((1 : ℝ) / 169)) ^ k := by
          have : 0 ≤ (64 : ℝ) ^ k * (δ ^ ((1 : ℝ) / 169)) ^ k := by positivity
          nlinarith [hpoly]
      _ = 18 * ((2 : ℝ) ^ k * (64 : ℝ) ^ k * (δ ^ ((1 : ℝ) / 169)) ^ k) := by ring
  have hgeo : ∑ k ∈ Finset.Icc 1 N, r ^ k ≤ r / (1 - r) := by
    have hsum : ∑ k ∈ Finset.Icc 1 N, r ^ k = r * ∑ j ∈ Finset.range N, r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        rw [← pow_succ', Nat.sub_add_cancel hk.1]
    have hgeom : ∀ n : ℕ, (1 - r) * ∑ j ∈ Finset.range n, r ^ j = 1 - r ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have h1r : 0 < 1 - r := by linarith
    have hle : ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ h1r]
      have : 0 ≤ r ^ N := by positivity
      linarith [hgeom N]
    rw [hsum]; calc r * ∑ j ∈ Finset.range N, r ^ j ≤ r * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hle hr0.le
      _ = r / (1 - r) := by ring
  calc ∑ k ∈ Finset.Icc 1 N, 2 * (2 * (k : ℝ) + 1) ^ 2 * (8 : ℝ) ^ (2 * k) * δ ^ ((k : ℝ) / 169)
      ≤ ∑ k ∈ Finset.Icc 1 N, 18 * r ^ k :=
        Finset.sum_le_sum fun k hk => hterm k (Finset.mem_Icc.mp hk).1
    _ = 18 * ∑ k ∈ Finset.Icc 1 N, r ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ 18 * (r / (1 - r)) := mul_le_mul_of_nonneg_left hgeo (by norm_num)
    _ < 1 / 2 := by
        have h1r : 0 < 1 - r := by linarith
        rw [show 18 * (r / (1 - r)) = 18 * r / (1 - r) by ring, div_lt_iff₀ h1r]
        linarith [hr_le]

end FkSlab.FinGraph
