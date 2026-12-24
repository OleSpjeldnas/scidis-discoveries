import CubeRootScheduling.Opt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousOn
import Mathlib.Basic.ENNReal.Real

namespace CubeRootScheduling.Lower

open scoped BigOperators
open MeasureTheory

noncomputable section

/-!
# General Measure-Theoretic Scheduling Definitions

This module defines:
1. `GeneralSchedule n`: cumulative-work schedules `work : Fin n → ℝ → ℝ` satisfying
   zero initial work, monotonicity on `[0, ∞)`, and unit-capacity increments.
2. `completionTime` and `totalCompletionTime` in `ENNReal`.
3. `MeasurableRateSchedule n` and its canonical embedding `toGeneralSchedule` via
   `∫ u in (0 : ℝ)..t, rate k u`.
4. `GeneralCausalRandomizedScheduler` on an arbitrary probability space `(Ω, μ)`
   and `expectedCost`.
5. `MeasurableRateCausalScheduler` with no-completion rate trajectory `r0` and
   its canonical embedding `toGeneral : GeneralCausalRandomizedScheduler`.
-/

/-- A general continuous-time preemptive single-machine schedule for `n` jobs,
    represented by cumulative work `work k t` allocated to job `k` by time `t`. -/
structure GeneralSchedule (n : ℕ) where
  work : Fin n → ℝ → ℝ
  work_zero : ∀ k, work k 0 = 0
  work_mono : ∀ k, MonotoneOn (work k) (Set.Ici 0)
  work_capacity : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → ∑ k : Fin n, (work k t - work k s) ≤ t - s

namespace GeneralSchedule

variable {n : ℕ} (S : GeneralSchedule n)

lemma work_nonneg (k : Fin n) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.work k t := by
  have h := S.work_mono k (le_rfl : (0 : ℝ) ≤ 0) ht ht
  rwa [S.work_zero k] at h

lemma work_sub_nonneg (k : Fin n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    0 ≤ S.work k t - S.work k s := by
  have h := S.work_mono k hs (le_trans hs hst) hst
  linarith

lemma sum_work_le {t : ℝ} (ht : 0 ≤ t) : ∑ k : Fin n, S.work k t ≤ t := by
  have h := S.work_capacity le_rfl ht
  simp only [S.work_zero, sub_zero] at h
  exact h

lemma work_sub_le (k : Fin n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    S.work k t - S.work k s ≤ t - s := by
  calc
    S.work k t - S.work k s
        ≤ ∑ j : Fin n, (S.work j t - S.work j s) :=
          Finset.single_le_sum (fun j _ => S.work_sub_nonneg j hs hst) (Finset.mem_univ k)
    _ ≤ t - s := S.work_capacity hs hst

lemma work_le_self (k : Fin n) {t : ℝ} (ht : 0 ≤ t) : S.work k t ≤ t := by
  have h := S.work_sub_le k le_rfl ht
  simp only [S.work_zero, sub_zero] at h
  exact h

lemma work_continuousOn (k : Fin n) : ContinuousOn (S.work k) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε, hε, fun y hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  rcases le_total x y with hle | hle
  · have h1 := S.work_sub_nonneg k hx hle
    have h2 := S.work_sub_le k hx hle
    rw [abs_of_nonneg h1]
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
    linarith
  · have h1 := S.work_sub_nonneg k hy hle
    have h2 := S.work_sub_le k hy hle
    rw [abs_sub_comm, abs_of_nonneg h1]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
    linarith

end GeneralSchedule

/-- Completion time of job `k` under schedule `S` and true sizes `q`, taking values in `ENNReal`. -/
def completionTime {n : ℕ} (S : GeneralSchedule n) (q : Fin n → ℝ) (k : Fin n) : ENNReal :=
  sInf { t : ENNReal | ∃ r : ℝ, 0 ≤ r ∧ t = ENNReal.ofReal r ∧ q k ≤ S.work k r }

lemma le_work_completionTime_toReal {n : ℕ} (S : GeneralSchedule n) (q : Fin n → ℝ) (k : Fin n)
    (hne : completionTime S q k ≠ ⊤) :
    q k ≤ S.work k (completionTime S q k).toReal := by
  set T : ℝ := (completionTime S q k).toReal
  have hT_nonneg : 0 ≤ T := ENNReal.toReal_nonneg
  have hT_eq : ENNReal.ofReal T = completionTime S q k := ENNReal.ofReal_toReal hne
  by_contra hlt
  push Not at hlt
  set δ : ℝ := q k - S.work k T
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hlb : ENNReal.ofReal (T + δ) ≤ completionTime S q k := by
    refine le_sInf fun t ht => ?_
    rcases ht with ⟨r, hr0, rfl, hqr⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hrlt
    push Not at hrlt
    rcases le_total r T with hrT | hTr
    · have hmono : S.work k r ≤ S.work k T := S.work_mono k hr0 hT_nonneg hrT
      linarith
    · have hlip : S.work k r - S.work k T ≤ r - T := S.work_sub_le k hT_nonneg hTr
      linarith
  rw [← hT_eq] at hlb
  have hlt_enn : ENNReal.ofReal T < ENNReal.ofReal (T + δ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact not_lt_of_ge hlb hlt_enn

lemma ofReal_le_completionTime_of_lt {n : ℕ} (S : GeneralSchedule n) (q : Fin n → ℝ) (k : Fin n)
    {T : ℝ} (_hT : 0 ≤ T) (hlt : ∀ t, 0 ≤ t → t < T → S.work k t < q k) :
    ENNReal.ofReal T ≤ completionTime S q k := by
  refine le_sInf fun t ht => ?_
  rcases ht with ⟨r, hr0, rfl, hqr⟩
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra hrlt
  push Not at hrlt
  exact not_lt_of_ge hqr (hlt r hr0 hrlt)

/-- Total completion time of all `n` jobs under schedule `S` and true sizes `q`. -/
def totalCompletionTime {n : ℕ} (S : GeneralSchedule n) (q : Fin n → ℝ) : ENNReal :=
  ∑ k : Fin n, completionTime S q k

/-- A schedule specified by Lebesgue-measurable processing-rate functions `rate k : ℝ → ℝ`
    satisfying nonnegativity and unit capacity a.e. on `[0, ∞)`. -/
structure MeasurableRateSchedule (n : ℕ) where
  rate : Fin n → ℝ → ℝ
  rate_measurable : ∀ k, Measurable (rate k)
  rate_nonneg : ∀ k t, 0 ≤ rate k t
  rate_sum_le : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))),
    ∑ k : Fin n, rate k t ≤ 1

namespace MeasurableRateSchedule

variable {n : ℕ} (R : MeasurableRateSchedule n)

lemma rate_le_one_ae (k : Fin n) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici (0 : ℝ))), R.rate k t ≤ 1 := by
  filter_upwards [R.rate_sum_le] with t ht
  exact le_trans (Finset.single_le_sum (fun j _ => R.rate_nonneg j t) (Finset.mem_univ k)) ht

lemma intervalIntegrable_rate (k : Fin n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (R.rate k) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
  have hsub : Set.Ioc s t ⊆ Set.Ici (0 : ℝ) := fun u hu => le_trans hs (le_of_lt hu.1)
  have hle_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioc s t)), R.rate k u ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset hsub (R.rate_le_one_ae k)
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc s t) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine hconst.mono' (R.rate_measurable k).aestronglyMeasurable ?_
  filter_upwards [hle_ae] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (R.rate_nonneg k u)]
  exact hu

/-- Convert a `MeasurableRateSchedule` to a `GeneralSchedule` via cumulative integrals. -/
def toGeneralSchedule : GeneralSchedule n where
  work k t := ∫ u in (0 : ℝ)..t, R.rate k u
  work_zero k := intervalIntegral.integral_same
  work_mono k := by
    intro s hs t ht hst
    have hadd : (∫ u in (0 : ℝ)..s, R.rate k u) + (∫ u in s..t, R.rate k u) =
        ∫ u in (0 : ℝ)..t, R.rate k u :=
      intervalIntegral.integral_add_adjacent_intervals
        (R.intervalIntegrable_rate k le_rfl hs)
        (R.intervalIntegrable_rate k hs hst)
    have hnonneg : 0 ≤ ∫ u in s..t, R.rate k u :=
      intervalIntegral.integral_nonneg hst (fun u _ => R.rate_nonneg k u)
    linarith
  work_capacity := by
    intro s t hs hst
    have hsub : ∀ k : Fin n,
        (∫ u in (0 : ℝ)..t, R.rate k u) - (∫ u in (0 : ℝ)..s, R.rate k u) =
          ∫ u in s..t, R.rate k u := by
      intro k
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (R.intervalIntegrable_rate k le_rfl hs)
        (R.intervalIntegrable_rate k hs hst)
      linarith
    simp_rw [hsub, intervalIntegral.integral_of_le hst]
    have hint : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        IntegrableOn (R.rate k) (Set.Ioc s t) volume := fun k _ =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp (R.intervalIntegrable_rate k hs hst)
    have hsum_both : ∀ (S : Finset (Fin n)),
        IntegrableOn (fun u => ∑ k ∈ S, R.rate k u) (Set.Ioc s t) volume ∧
        (∑ k ∈ S, ∫ u in Set.Ioc s t, R.rate k u) =
          ∫ u in Set.Ioc s t, ∑ k ∈ S, R.rate k u := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        refine ⟨by simp, by simp⟩
      | cons a S ha ih =>
        have hadd_int : IntegrableOn (fun u => R.rate a u + ∑ k ∈ S, R.rate k u)
            (Set.Ioc s t) volume :=
          (hint a (Finset.mem_univ a)).add ih.1
        refine ⟨?_, ?_⟩
        · simpa [Finset.sum_cons, Finset.sum_insert ha] using hadd_int
        · rw [Finset.sum_cons, ih.2, ← integral_add (hint a (Finset.mem_univ a)) ih.1]
          simp [Finset.sum_insert ha]
    have hsum_eq := (hsum_both Finset.univ).2
    have hint_sum := (hsum_both Finset.univ).1
    rw [hsum_eq]
    have hsub_set : Set.Ioc s t ⊆ Set.Ici (0 : ℝ) := fun u hu => le_trans hs (le_of_lt hu.1)
    have hsum_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioc s t)), ∑ k : Fin n, R.rate k u ≤ 1 :=
      ae_restrict_of_ae_restrict_of_subset hsub_set R.rate_sum_le
    have hint_one : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc s t) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    calc
      ∫ u in Set.Ioc s t, ∑ k : Fin n, R.rate k u
          ≤ ∫ u in Set.Ioc s t, (1 : ℝ) :=
            integral_mono_ae hint_sum hint_one hsum_ae
      _ = ∫ u in s..t, (1 : ℝ) := (intervalIntegral.integral_of_le hst).symm
      _ = t - s := by simp

end MeasurableRateSchedule

/-- A general causal randomized scheduler on an arbitrary probability space `(Ω, μ)`. -/
structure GeneralCausalRandomizedScheduler where
  Ω : Type
  instMeas : MeasurableSpace Ω
  μ : MeasureTheory.Measure Ω
  instProb : MeasureTheory.IsProbabilityMeasure μ
  run : (n : ℕ) → (y p : Fin n → ℝ) → Ω → GeneralSchedule n
  work_measurable : ∀ n y p k t, Measurable (fun ω => (run n y p ω).work k t)
  cost_measurable : ∀ n y p, Measurable (fun ω => totalCompletionTime (run n y p ω) p)
  causal : ∀ n y p q ω (T : ℝ), 0 ≤ T →
    (∀ k, ∀ t, 0 ≤ t → t < T → (run n y q ω).work k t < min (p k) (q k)) →
    ∀ k, ∀ t, 0 ≤ t → t ≤ T → (run n y p ω).work k t = (run n y q ω).work k t

attribute [instance] GeneralCausalRandomizedScheduler.instMeas
attribute [instance] GeneralCausalRandomizedScheduler.instProb

/-- Expected total completion time of `A` on instance `(n, y, p)`. -/
def expectedCost (A : GeneralCausalRandomizedScheduler) (n : ℕ) (y p : Fin n → ℝ) : ENNReal :=
  ∫⁻ ω, totalCompletionTime (A.run n y p ω) p ∂A.μ

/-- A causal randomized scheduler specified by measurable rate trajectories and a
    no-completion rate trajectory `r0` depending only on `(n, y, ω)`. -/
structure MeasurableRateCausalScheduler where
  Ω : Type
  instMeas : MeasurableSpace Ω
  μ : MeasureTheory.Measure Ω
  instProb : MeasureTheory.IsProbabilityMeasure μ
  r0 : (n : ℕ) → (y : Fin n → ℝ) → Ω → MeasurableRateSchedule n
  runRate : (n : ℕ) → (y p : Fin n → ℝ) → Ω → MeasurableRateSchedule n
  work_measurable : ∀ n y p k t,
    Measurable (fun ω => ((runRate n y p ω).toGeneralSchedule).work k t)
  cost_measurable : ∀ n y p,
    Measurable (fun ω => totalCompletionTime ((runRate n y p ω).toGeneralSchedule) p)
  causal_rate : ∀ n y p ω (T : ℝ), 0 ≤ T →
    (∀ k, ∀ t, 0 ≤ t → t < T → ((r0 n y ω).toGeneralSchedule).work k t < p k) →
    ∀ k, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc 0 T)),
      (runRate n y p ω).rate k t = (r0 n y ω).rate k t

attribute [instance] MeasurableRateCausalScheduler.instMeas
attribute [instance] MeasurableRateCausalScheduler.instProb

namespace MeasurableRateCausalScheduler

private lemma work_eq_r0_of_lt (A : MeasurableRateCausalScheduler)
    (n : ℕ) (y p : Fin n → ℝ) (ω : A.Ω) {T : ℝ} (hT : 0 ≤ T)
    (hlt : ∀ k, ∀ t, 0 ≤ t → t < T → ((A.r0 n y ω).toGeneralSchedule).work k t < p k) :
    ∀ k, ∀ t, 0 ≤ t → t ≤ T →
      ((A.runRate n y p ω).toGeneralSchedule).work k t =
        ((A.r0 n y ω).toGeneralSchedule).work k t := by
  have hae := A.causal_rate n y p ω T hT hlt
  intro k t ht0 htT
  change (∫ u in (0 : ℝ)..t, (A.runRate n y p ω).rate k u) =
    ∫ u in (0 : ℝ)..t, (A.r0 n y ω).rate k u
  rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioc (0 : ℝ) T := Set.Ioc_subset_Ioc_right htT
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub (hae k))

/-- Embed any `MeasurableRateCausalScheduler` into `GeneralCausalRandomizedScheduler`. -/
def toGeneral (A : MeasurableRateCausalScheduler) : GeneralCausalRandomizedScheduler where
  Ω := A.Ω
  instMeas := A.instMeas
  μ := A.μ
  instProb := A.instProb
  run n y p ω := (A.runRate n y p ω).toGeneralSchedule
  work_measurable := A.work_measurable
  cost_measurable := A.cost_measurable
  causal := by
    intro n y p q ω T hT hlt
    let S0 := (A.r0 n y ω).toGeneralSchedule
    let Sq := (A.runRate n y q ω).toGeneralSchedule
    let Sp := (A.runRate n y p ω).toGeneralSchedule
    have h0q : ∀ k, ∀ t, 0 ≤ t → t < T → S0.work k t < q k := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨k0, t0, ht0_0, ht0_T, hq0⟩
      let B : Set ℝ := { t : ℝ | 0 ≤ t ∧ ∃ k : Fin n, q k ≤ S0.work k t }
      have hB_ne : B.Nonempty := ⟨t0, ht0_0, k0, hq0⟩
      have hB_bdd : BddBelow B := ⟨0, fun t ht => ht.1⟩
      set t1 : ℝ := sInf B
      have ht1_0 : 0 ≤ t1 := le_csInf hB_ne (fun t ht => ht.1)
      have ht1_le : t1 ≤ t0 := csInf_le hB_bdd ⟨ht0_0, k0, hq0⟩
      have ht1_T : t1 < T := lt_of_le_of_lt ht1_le ht0_T
      have hlt_t1 : ∀ k, ∀ t, 0 ≤ t → t < t1 → S0.work k t < q k := by
        intro k t ht0 htt1
        by_contra hge
        push Not at hge
        have hmem : t ∈ B := ⟨ht0, k, hge⟩
        exact not_lt_of_ge (csInf_le hB_bdd hmem) htt1
      have heq_t1 := A.work_eq_r0_of_lt n y q ω ht1_0 hlt_t1
      have hex_k1 : ∃ k : Fin n, q k ≤ S0.work k t1 := by
        by_contra hall
        push Not at hall
        have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k0, Finset.mem_univ k0⟩
        obtain ⟨km, _, hkm⟩ := Finset.exists_min_image Finset.univ (fun k => q k - S0.work k t1) huniv_ne
        set δ : ℝ := q km - S0.work km t1
        have hδ : 0 < δ := sub_pos.mpr (hall km)
        have hlb : t1 + δ ≤ t1 := by
          refine le_csInf hB_ne fun r hr => ?_
          rcases hr with ⟨hr0, kr, hqr⟩
          have ht1r : t1 ≤ r := csInf_le hB_bdd ⟨hr0, kr, hqr⟩
          have hlip : S0.work kr r - S0.work kr t1 ≤ r - t1 := S0.work_sub_le kr ht1_0 ht1r
          have hδ_le : δ ≤ q kr - S0.work kr t1 := hkm kr (Finset.mem_univ kr)
          linarith
        linarith
      rcases hex_k1 with ⟨k1, hqk1⟩
      have hq_eq : Sq.work k1 t1 = S0.work k1 t1 := heq_t1 k1 t1 ht1_0 le_rfl
      have hlt_q := hlt k1 t1 ht1_0 ht1_T
      have hmin_le : min (p k1) (q k1) ≤ q k1 := min_le_right _ _
      linarith
    have heq_q := A.work_eq_r0_of_lt n y q ω hT h0q
    have h0p : ∀ k, ∀ t, 0 ≤ t → t < T → S0.work k t < p k := by
      intro k t ht0 htT
      have hEq : Sq.work k t = S0.work k t := heq_q k t ht0 (le_of_lt htT)
      have hlt_p := hlt k t ht0 htT
      have hmin_le : min (p k) (q k) ≤ p k := min_le_left _ _
      linarith
    have heq_p := A.work_eq_r0_of_lt n y p ω hT h0p
    intro k t ht0 htT
    exact (heq_p k t ht0 htT).trans (heq_q k t ht0 htT).symm

end MeasurableRateCausalScheduler

/-- Expected total completion time of a `MeasurableRateCausalScheduler`. -/
def expectedRateCost (A : MeasurableRateCausalScheduler) (n : ℕ) (y p : Fin n → ℝ) : ENNReal :=
  ∫⁻ ω, totalCompletionTime ((A.runRate n y p ω).toGeneralSchedule) p ∂A.μ

lemma expectedRateCost_eq_expectedCost (A : MeasurableRateCausalScheduler)
    (n : ℕ) (y p : Fin n → ℝ) :
    expectedRateCost A n y p = expectedCost A.toGeneral n y p :=
  rfl

end

end CubeRootScheduling.Lower
