import UniformPhaseLift.Uniform
import UniformPhaseLift.Trig

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace UniformPhaseLift

variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
  {v : X → ℂ} {M : ℝ} {κ : ℂ} {L n : ℕ}

/-- The empirical second moments of all columns are at most `1 + γ`. -/
lemma col_bound (h : Law ν v M κ) (hL : 0 < L) {γ : ℝ} (hγ : 0 ≤ γ) :
    P (Fin L × Fin n) ν {d | ∃ j, 1 + γ ≤ (∑ l, ‖v (d (l, j))‖ ^ 2) / L}
      ≤ ENNReal.ofReal (n * Real.exp (-2 * γ ^ 2 / (M ^ 4 / L))) := by
  have hv := h.meas
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hM : 0 < M := lt_of_lt_of_le one_pos h.one_le
  have hb2 : ∀ x, ‖v x‖ ^ 2 ≤ M ^ 2 := fun x => pow_le_pow_left₀ (norm_nonneg _) (h.bd x) 2
  have hone : ∀ j : Fin n, P (Fin L × Fin n) ν {d | 1 + γ ≤ (∑ l, ‖v (d (l, j))‖ ^ 2) / L}
      ≤ ENNReal.ofReal (Real.exp (-2 * γ ^ 2 / (M ^ 4 / L))) := by
    intro j
    set f : (Fin L × Fin n → X) → ℝ := fun d => (∑ l, ‖v (d (l, j))‖ ^ 2) / L with hf
    have hmp : ∀ p : Fin L × Fin n, Measurable fun d : Fin L × Fin n → X => ‖v (d p)‖ ^ 2 := fun p =>
      ((hv.comp (measurable_pi_apply p)).norm).pow_const 2
    have hfm : Measurable f := (Finset.measurable_sum _ fun l _ => hmp (l, j)).div_const _
    have hip : ∀ p : Fin L × Fin n, Integrable (fun d : Fin L × Fin n → X => ‖v (d p)‖ ^ 2)
        (P (Fin L × Fin n) ν) := fun p => integrable_of_bdd (hmp p) ⟨M ^ 2, fun d => by
          rw [abs_of_nonneg (by positivity)]; exact hb2 _⟩
    have hEp : ∀ p : Fin L × Fin n, ∫ d : Fin L × Fin n → X, ‖v (d p)‖ ^ 2 ∂(P (Fin L × Fin n) ν) = 1 := by
      intro p
      have hev := measurePreserving_eval (fun _ : Fin L × Fin n => ν) p
      have h1 := integral_map (μ := P (Fin L × Fin n) ν) hev.measurable.aemeasurable
        (f := fun x => ‖v x‖ ^ 2) (hv.norm.pow_const 2).aestronglyMeasurable
      rw [hev.map_eq, h.two] at h1
      exact h1.symm
    have hE : ∫ d, f d ∂(P (Fin L × Fin n) ν) = 1 := by
      rw [hf, integral_div, integral_finsetSum _ fun l _ => hip (l, j)]
      simp only [hEp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact div_self hLr.ne'
    have hfb : Bdd f := ⟨M ^ 2, fun d => by
      have h0 : 0 ≤ ∑ l, ‖v (d (l, j))‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
      rw [hf]; simp only
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hLr]
      calc _ ≤ ∑ _l : Fin L, M ^ 2 := Finset.sum_le_sum fun l _ => hb2 _
        _ = _ := by simp; ring⟩
    have hd : ∀ x p u u', |f (Function.update x p u) - f (Function.update x p u')|
        ≤ if p.2 = j then M ^ 2 / L else 0 := by
      rintro x ⟨l0, j0⟩ u u'
      simp only [hf]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      by_cases hj : j0 = j
      · subst hj
        rw [Finset.sum_eq_single l0]
        · simp only [Function.update_self, ite_true]
          rw [abs_div, abs_of_pos hLr]
          gcongr
          have a1 := hb2 u; have a2 := hb2 u'
          have a3 : 0 ≤ ‖v u‖ ^ 2 := by positivity
          have a4 : 0 ≤ ‖v u'‖ ^ 2 := by positivity
          rw [abs_le]; constructor <;> linarith
        · intro l _ hl
          have hne : ((l, j0) : Fin L × Fin n) ≠ (l0, j0) := by simp [hl]
          rw [Function.update_of_ne hne, Function.update_of_ne hne, sub_self]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · simp only [hj, ite_false]
        rw [Finset.sum_eq_zero, zero_div, abs_zero]
        intro l _
        have hne : ((l, j) : Fin L × Fin n) ≠ (l0, j0) := by
          simp only [ne_eq, Prod.mk.injEq, not_and]; intro _ h'; exact hj h'.symm
        rw [Function.update_of_ne hne, Function.update_of_ne hne, sub_self]
    have hsum : ∑ p : Fin L × Fin n, (if p.2 = j then M ^ 2 / (L : ℝ) else 0) ^ 2 ≤ M ^ 4 / L := by
      rw [Fintype.sum_prod_type]
      simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine le_of_eq ?_
      field_simp
    have h1 := mcdiarmid ν hfm hfb hd hsum (by positivity) hγ
    rw [hE] at h1
    refine (measure_mono fun d hd' => ?_).trans h1
    have : 1 + γ ≤ f d := hd'
    show γ ≤ f d - 1
    linarith
  have hU : {d : Fin L × Fin n → X | ∃ j, 1 + γ ≤ (∑ l, ‖v (d (l, j))‖ ^ 2) / L}
      = ⋃ j ∈ (Finset.univ : Finset (Fin n)), {d | 1 + γ ≤ (∑ l, ‖v (d (l, j))‖ ^ 2) / L} := by
    ext d; simp
  rw [hU]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ => hone j).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

lemma avg_sq_le (hn : 0 < n) {γ : ℝ} {d : Fin L × Fin n → X}
    (hc : ∀ j, (∑ l, ‖v (d (l, j))‖ ^ 2) / L ≤ 1 + γ) {u : Fin n → ℂ} (hu : ∑ j, ‖u j‖ ^ 2 = 1) :
    (avg fun l k => ‖S v u Finset.univ d l k‖ ^ 2) ≤ 1 + γ := by
  have h1 := energy_eq (L := L) hn (fun l j => v (d (l, j))) u Finset.univ
  have h2 : (avg fun l k => ‖S v u Finset.univ d l k‖ ^ 2)
      = (∑ l, ∑ j, ‖v (d (l, j))‖ ^ 2 * ‖u j‖ ^ 2) / L := h1
  rw [h2, Finset.sum_comm, Finset.sum_div]
  calc _ ≤ ∑ j, (1 + γ) * ‖u j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.sum_mul, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (hc j) (by positivity)
    _ = 1 + γ := by rw [← Finset.mul_sum, hu, mul_one]

/-- Deterministic consequence of the uniform law and the column bound. -/
lemma separation (h : Law ν v M κ) (hκ : Even n → κ = 0) (hL : 0 < L) (hn : 0 < n) {s r δ γ : ℝ}
    (hs : 1 ≤ s) (hs2 : s ^ 2 = 80 * (11520 * Real.exp (M ^ 2 / 2))) (hr : 1 ≤ r) (hr2 : r ^ 2 = 640 * s ^ 2)
    (hδ : 3840 * (s ^ 2 * r ^ 2) * δ = 1) (hγ : 320 * s ^ 2 * γ = 1) {d : Fin L × Fin n → X}
    (hd : Unif ν v 4 δ d) (hc : ∀ j, (∑ l, ‖v (d (l, j))‖ ^ 2) / L ≤ 1 + γ) {y : Fin n → ℂ}
    (hy : ∑ j, ‖y j‖ ^ 2 = 1) :
    19 / 10 ≤ (avg fun l k => qt s (S v y Finset.univ d l k) * ‖S v y Finset.univ d l k‖ ^ 2) ∧
    ∀ u : Fin n → ℂ, ∑ j, ‖u j‖ ^ 2 = 1 → ∑ j, y j * star (u j) = 0 →
      (avg fun l k => qt s (S v y Finset.univ d l k) * ‖S v u Finset.univ d l k‖ ^ 2) ≤ 6 / 5 := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hsq : 0 < s ^ 2 := by positivity
  have hrq : 0 < r ^ 2 := by positivity
  have hδ0 : 0 < δ := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3840 * (s ^ 2 * r ^ 2) by positivity) (not_lt.1 hneg)
    linarith
  have hprod : s ^ 2 * r ^ 2 * δ = 1 / 3840 := by linarith
  constructor
  · have h1 := (abs_le.1 (Q2_close h.meas hL hn hs hs hd hy hy)).1
    have h2 := mean_Q2_ge (L := L) h hκ hL hn hs0 hy
    have h3 : 2 * (11520 * Real.exp (M ^ 2 / 2)) / s ^ 2 = 1 / 40 := by
      rw [div_eq_iff hsq.ne', hs2]; ring
    have h4 : s ^ 2 * s ^ 2 * δ ≤ 1 / 3840 := by
      rw [← hprod]
      have : s ^ 2 ≤ r ^ 2 := by linarith
      gcongr
    have h5 : Q2 v s s y y d ≤ avg fun l k => qt s (S v y Finset.univ d l k) * ‖S v y Finset.univ d l k‖ ^ 2 :=
      avg_mono fun l k => mul_le_mul_of_nonneg_left (qt_le_sq hs0 _) (qt_nonneg _ _)
    linarith
  · intro u hu hyu
    have h1 := (abs_le.1 (Q2_close h.meas hL hn hs hr hd hy hu)).2
    have h2 := mean_Q2_le (L := L) h hκ hL hn hs0 hr0 hy hu hyu
    have h3 := (abs_le.1 (Q1_close h.meas hL hn hr hd hu)).1
    have h4 := mean_Q1_ge (L := L) h hκ hL hn hr0 hu
    have h5 := avg_sq_le hn hc hu
    have h6 : (avg fun l k => qt s (S v y Finset.univ d l k) * ‖S v u Finset.univ d l k‖ ^ 2)
        ≤ Q2 v s r y u d + 8 * s ^ 2 * ((avg fun l k => ‖S v u Finset.univ d l k‖ ^ 2) - Q1 v r u d) := by
      unfold Q2 Q1
      rw [← avg_sub, ← avg_const_mul, ← avg_add]
      refine avg_mono fun l k => ?_
      have b1 := qt_le s (S v y Finset.univ d l k)
      have b2 := sub_nonneg.2 (qt_le_sq hr0 (S v u Finset.univ d l k))
      have b3 := mul_le_mul_of_nonneg_right b1 b2
      linarith
    have h7 : (avg fun l k => ‖S v u Finset.univ d l k‖ ^ 2) - Q1 v r u d ≤ γ + 2 / r ^ 2 + 4 * r ^ 2 * δ := by
      linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 8 * s ^ 2 by positivity)
    have h9 : 8 * s ^ 2 * (γ + 2 / r ^ 2 + 4 * r ^ 2 * δ) = 1 / 40 + 1 / 40 + 1 / 120 := by
      have e1 : 8 * s ^ 2 * γ = 1 / 40 := by linarith
      have e2 : 8 * s ^ 2 * (2 / r ^ 2) = 1 / 40 := by rw [hr2]; field_simp; norm_num
      have e3 : 8 * s ^ 2 * (4 * r ^ 2 * δ) = 1 / 120 := by linarith
      rw [mul_add, mul_add, e1, e2, e3]
    linarith

/-- **Quadratic comparison, uniformly over signals.** -/
theorem uniform_separation {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ s : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ω : ℝ, 1 ≤ ω → ∀ L : ℕ, C * ω * Real.log n ≤ L →
      0 < L ∧
      ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [CompactSpace X]
        [SecondCountableTopology X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
        (v : X → ℂ) (κ : ℂ), Law ν v M κ → Continuous v → (Even n → κ = 0) →
      ∃ B : Set (Fin L × Fin n → X), MeasurableSet B ∧
        P (Fin L × Fin n) ν B ≤ ENNReal.ofReal (Real.exp (-(ω * Real.log n))) ∧
        ∀ d ∉ B, ∀ y : Fin n → ℂ, ∑ j, ‖y j‖ ^ 2 = 1 →
          19 / 10 ≤ (avg fun l k => qt s (S v y Finset.univ d l k) * ‖S v y Finset.univ d l k‖ ^ 2) ∧
          ∀ u : Fin n → ℂ, ∑ j, ‖u j‖ ^ 2 = 1 → ∑ j, y j * star (u j) = 0 →
            (avg fun l k => qt s (S v y Finset.univ d l k) * ‖S v u Finset.univ d l k‖ ^ 2) ≤ 6 / 5 := by
  have hM0 : 0 < M := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = √(80 * (11520 * Real.exp (M ^ 2 / 2))) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 80 * (11520 * Real.exp (M ^ 2 / 2)) := by rw [hs, Real.sq_sqrt (by positivity)]
  have hexp : 1 ≤ Real.exp (M ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.2 (by linarith)
  have hsq : 0 < s ^ 2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = √(640 * s ^ 2) := ⟨_, rfl⟩
  have hr2 : r ^ 2 = 640 * s ^ 2 := by rw [hr, Real.sq_sqrt (by positivity)]
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Real.one_le_sqrt.2 (by have := one_le_pow₀ hs1 (n := 2); linarith)
  have hrq : 0 < r ^ 2 := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / (3840 * (s ^ 2 * r ^ 2)) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 1 / (320 * s ^ 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hδ1 : 3840 * (s ^ 2 * r ^ 2) * δ = 1 := by rw [hδ]; field_simp
  have hγ1 : 320 * s ^ 2 * γ = 1 := by rw [hγ]; field_simp
  obtain ⟨C0, hC0, hU⟩ := uniform_cos hM (show (0 : ℝ) ≤ 4 by norm_num) hδ0
  have hC1 : 0 < 5 * M ^ 4 / (2 * γ ^ 2) := by positivity
  refine ⟨C0 + 5 * M ^ 4 / (2 * γ ^ 2), by linarith, s, ?_⟩
  intro n hn ω hω L hL
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have ht2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnr
  have ht : 1 / 2 < Real.log n := log_two_gt.trans_le ht2
  have hW : Real.log n ≤ ω * Real.log n := le_mul_of_one_le_left (by linarith) hω
  have hW0 : 0 < ω * Real.log n := by linarith
  have q1 := mul_pos hC0 hW0
  have q2 := mul_pos hC1 hW0
  have hL1 : C0 * ω * Real.log n ≤ L := by nlinarith
  have hL2 : 5 * M ^ 4 / (2 * γ ^ 2) * (ω * Real.log n) ≤ L := by nlinarith
  have hLr : (0 : ℝ) < L := by linarith
  have hLp : 0 < L := by exact_mod_cast hLr
  refine ⟨hLp, ?_⟩
  intro X _ _ _ _ _ _ ν _ v κ hlaw hv hκ
  obtain ⟨B1, hB1m, hB1P, hB1⟩ := hU n hn ω hω L hL1 X ν v κ hlaw hv hκ
  have hcol := col_bound (L := L) (n := n) hlaw hLp hγ0.le
  obtain ⟨B2, hB2s, hB2m, hB2P⟩ := exists_measurable_superset (P (Fin L × Fin n) ν)
    {d | ∃ j, 1 + γ ≤ (∑ l, ‖v (d (l, j))‖ ^ 2) / L}
  refine ⟨B1 ∪ B2, hB1m.union hB2m, ?_, ?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add hB1P (hB2P.trans_le hcol)).trans ?_)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : -2 * γ ^ 2 / (M ^ 4 / L) = -(2 * γ ^ 2 * L / M ^ 4) := by field_simp
    have h1 : 5 * (ω * Real.log n) ≤ 2 * γ ^ 2 * L / M ^ 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hL2
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : (n : ℝ) * Real.exp (-2 * γ ^ 2 / (M ^ 4 / L)) ≤ Real.exp (-(4 * ω * Real.log n)) := by
      rw [e1]
      calc _ = Real.exp (Real.log n + -(2 * γ ^ 2 * L / M ^ 4)) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-(4 * ω * Real.log n))
        = Real.exp (-(3 * (ω * Real.log n))) * Real.exp (-(ω * Real.log n)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-(3 * (ω * Real.log n))) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have := Real.add_one_le_exp (3 * (ω * Real.log n)); linarith
    have h5 := Real.exp_pos (-(ω * Real.log n))
    have h6 := mul_le_mul_of_nonneg_right h4 h5.le
    linarith
  · intro d hd y hy
    have hd1 : d ∉ B1 := fun h' => hd (Or.inl h')
    have hd2 : ∀ j, (∑ l, ‖v (d (l, j))‖ ^ 2) / L ≤ 1 + γ := by
      intro j
      by_contra h'
      exact hd (Or.inr (hB2s ⟨j, (not_le.1 h').le⟩))
    exact separation hlaw hκ hLp hn0 hs1 hs2 hr1 hr2 hδ1 hγ1 (hB1 d hd1) hd2 hy

end UniformPhaseLift
