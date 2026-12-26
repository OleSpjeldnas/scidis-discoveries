import Switch.StationaryB
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Vanishing discount: from a causal policy to a stationary policy -/

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

set_option linter.deprecated false

namespace Switch
namespace Stat

variable {n : ℕ} {lam : Fin n → Fin n → ℝ}

/-- Abel summation: discounted sums are controlled by linear bounds on partial sums. -/
lemma abel (r : ℕ → ℝ) (b B a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (h : ∀ T : ℕ, ∑ t ∈ Finset.range T, r t ≤ b * T + B) (N : ℕ) :
    (1 - a) * ∑ t ∈ Finset.range N, a ^ t * r t ≤ b + (1 - a) * B := by
  have hD : ∀ T : ℕ, ∑ t ∈ Finset.range T, (r t - b) ≤ B := by
    intro T
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith [h T]
  have key : ∀ N : ℕ, ∑ t ∈ Finset.range N, a ^ t * (r t - b) ≤
      B * (1 - a ^ N) + a ^ N * ∑ t ∈ Finset.range N, (r t - b) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hd := hD (N + 1)
      rw [Finset.sum_range_succ] at hd ⊢
      rw [Finset.sum_range_succ, pow_succ]
      have hp : 0 ≤ a ^ N * (1 - a) := mul_nonneg (pow_nonneg ha0 N) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hd hp]
  have hpN : 0 ≤ a ^ N := pow_nonneg ha0 N
  have h1 : ∑ t ∈ Finset.range N, a ^ t * (r t - b) ≤ B := by
    have := mul_le_mul_of_nonneg_left (hD N) hpN
    linarith [key N]
  have h2 : ∑ t ∈ Finset.range N, a ^ t * (r t - b) =
      ∑ t ∈ Finset.range N, a ^ t * r t - b * ∑ t ∈ Finset.range N, a ^ t := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h3 := mul_neg_geom_sum a N
  have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - a)
  rw [h2] at h4
  have h5 : 0 ≤ b * a ^ N := mul_nonneg hb hpN
  have h6 : b * ((1 - a) * ∑ t ∈ Finset.range N, a ^ t) = b * (1 - a ^ N) := by rw [h3]
  nlinarith

lemma W_bound (hP : ProbToolsStatement) (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1)
    (ψ : CausalPolicy n) (b B : ℝ) (hb : 0 ≤ b)
    (h : ∀ T : ℕ, ∑ t ∈ Finset.range T, ∫ ω, (total (qproc ψ t ω) : ℝ) ∂(mu lam) ≤ b * T + B)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (1 - ENNReal.ofReal a) * W lam (ENNReal.ofReal a) 0 ≤ ENNReal.ofReal (b + (1 - a) * B) := by
  unfold W
  rw [ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  have hV := V_le_causal (α := ENNReal.ofReal a) hP h0 h1 ψ k 0
  simp only [add_zero, V, lintegral_zero, mul_zero] at hV
  refine (mul_le_mul_right hV _).trans ?_
  have hc : ∀ t, ∫⁻ ω, (total (qproc ψ t ω) : ℝ≥0∞) ∂(mu lam) =
      ENNReal.ofReal (∫ ω, (total (qproc ψ t ω) : ℝ) ∂(mu lam)) := by
    intro t
    rw [ofReal_integral_eq_lintegral_ofReal]
    · simp
    · exact (hP n lam).2.1 0 t _ fun ω ω' h => by rw [qproc_causal ψ t ω ω' h]
    · exact Eventually.of_forall fun ω => Nat.cast_nonneg _
  have hnn : ∀ t, 0 ≤ ∫ ω, (total (qproc ψ t ω) : ℝ) ∂(mu lam) := fun t =>
    integral_nonneg fun ω => Nat.cast_nonneg _
  simp_rw [hc, ← ENNReal.ofReal_pow ha0, ← ENNReal.ofReal_mul (pow_nonneg ha0 _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (pow_nonneg ha0 t) (hnn t),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ha0, ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (abel _ b B a ha0 ha1 hb h k)

lemma finite_total (c : ℕ) : {x : QMat n | total x ≤ c}.Finite := by
  refine (Set.Finite.pi' fun _ : Fin n => Set.Finite.pi' fun _ : Fin n =>
    Set.finite_Iic c).subset fun x hx => ?_
  intro i j
  show x i j ≤ c
  refine le_trans ?_ hx
  unfold total
  exact (Finset.single_le_sum (f := fun j => x i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, x i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- Markov's inequality. -/
lemma markov (m : QMat n → ℝ≥0∞) (c : ℕ) :
    ∑' x, m x ≤ ∑ x ∈ (finite_total (n := n) c).toFinset, m x +
      (∑' x, m x * (total x : ℝ≥0∞)) * ((c + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have e : ∑ x ∈ (finite_total (n := n) c).toFinset, m x = ∑' x, if total x ≤ c then m x else 0 := by
    rw [tsum_eq_sum (s := (finite_total (n := n) c).toFinset) (by
      intro x hx
      exact if_neg (by simpa using hx))]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [if_pos (by simpa using hx)]
  rw [e, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  split_ifs with h
  · exact le_self_add
  · rw [zero_add, mul_assoc]
    have h2 : ((c + 1 : ℕ) : ℝ≥0∞) ≤ (total x : ℝ≥0∞) := by exact_mod_cast (by omega : c + 1 ≤ total x)
    calc m x = m x * (((c + 1 : ℕ) : ℝ≥0∞) * ((c + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _), mul_one]
      _ ≤ _ := by gcongr

/-- Limits of discounted optimal policies and of their occupation laws. -/
lemma exists_limit (a : ℕ → ℝ≥0∞) (ha : Tendsto a atTop (𝓝 1)) (D : ℕ → ℝ≥0∞) (b : ℝ≥0∞)
    (hb : b ≠ ⊤) (hD : Tendsto D atTop (𝓝 b)) (πs : ℕ → QMat n → Sched n) (νs : ℕ → QMat n → ℝ≥0∞)
    (hs : ∀ m, Serves (πs m)) (h1 : ∀ m, ∑' x, νs m x = 1)
    (hinv : ∀ m y, a m * ∑' x, νs m x * trans lam (πs m) x y ≤ νs m y)
    (hc : ∀ m, ∑' x, νs m x * (total x : ℝ≥0∞) ≤ D m) :
    ∃ (π : QMat n → Sched n) (ν : QMat n → ℝ≥0∞), Serves π ∧ ∑' x, ν x = 1 ∧
      (∀ y, ∑' x, ν x * trans lam π x y ≤ ν y) ∧ ∑' x, ν x * (total x : ℝ≥0∞) ≤ b := by
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have ha' := ha.mono_left hU
  have hD' := hD.mono_left hU
  have hp : ∀ x, ∃ s, ∀ᶠ m in (U : Filter ℕ), πs m x = s := by
    intro x
    obtain ⟨s, h⟩ := (U.map fun m => πs m x).eq_pure_of_finite
    refine ⟨s, ?_⟩
    have : ({s} : Set (Sched n)) ∈ U.map fun m => πs m x := by rw [h]; exact Set.mem_singleton s
    exact this
  have hn : ∀ x, ∃ l, Tendsto (fun m => νs m x) (U : Filter ℕ) (𝓝 l) := by
    intro x
    obtain ⟨l, _, h⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_univ (X := ℝ≥0∞))
      (U.map fun m => νs m x) (by simp)
    exact ⟨l, h⟩
  choose π hπ using hp
  choose ν hν using hn
  have hcost : ∑' x, ν x * (total x : ℝ≥0∞) ≤ b := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum F fun x _ =>
      ENNReal.Tendsto.mul_const (hν x) (Or.inr (ENNReal.natCast_ne_top _))) hD'
      (Eventually.of_forall fun m => ?_)
    exact (ENNReal.sum_le_tsum F).trans (hc m)
  refine ⟨π, ν, ?_, le_antisymm ?_ ?_, ?_, hcost⟩
  · intro x hx
    obtain ⟨m, hm⟩ := (hπ x).exists
    rw [← hm]
    exact hs m x hx
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => le_of_tendsto (tendsto_finsetSum F fun x _ => hν x)
      (Eventually.of_forall fun m => ?_)
    exact (ENNReal.sum_le_tsum F).trans (h1 m).le
  · have hstep : ∀ c : ℕ, 1 ≤ ∑' x, ν x + b * ((c + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      intro c
      have hl := (tendsto_finsetSum (finite_total (n := n) c).toFinset fun x _ => hν x).add
        (ENNReal.Tendsto.mul_const (b := ((c + 1 : ℕ) : ℝ≥0∞)⁻¹) hD' (Or.inr (by simp)))
      refine (ge_of_tendsto hl (Eventually.of_forall fun m => ?_)).trans
        (add_le_add (ENNReal.sum_le_tsum _) le_rfl)
      rw [← h1 m]
      exact (markov (νs m) c).trans (add_le_add le_rfl (by gcongr; exact hc m))
    have hl : Tendsto (fun c : ℕ => ∑' x, ν x + b * ((c + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop
        (𝓝 (∑' x, ν x + b * 0)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (Or.inr hb))
    simpa using ge_of_tendsto hl (Eventually.of_forall hstep)
  · intro y
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    have hl : Tendsto (fun m => a m * ∑ x ∈ F, νs m x * trans lam (πs m) x y) (U : Filter ℕ)
        (𝓝 (1 * ∑ x ∈ F, ν x * trans lam π x y)) := by
      refine ENNReal.Tendsto.mul ha' (Or.inl one_ne_zero) (tendsto_finsetSum F fun x _ => ?_)
        (Or.inr ENNReal.one_ne_top)
      refine (ENNReal.Tendsto.mul_const (hν x) (Or.inr (trans_ne_top (lam := lam) (π := π) x y))).congr' ?_
      filter_upwards [hπ x] with m hm
      simp only [trans, hm]
    rw [one_mul] at hl
    refine le_of_tendsto_of_tendsto hl (hν y) (Eventually.of_forall fun m => ?_)
    exact (mul_le_mul_right (ENNReal.sum_le_tsum F) _).trans (hinv m y)

end Stat

open Stat in
/-- A causal policy with long-run mean backlog `b` gives a stationary policy of cost at most `b`. -/
theorem stationary (hP : ProbToolsStatement) : StationaryStatement := by
  intro n lam h0 h1 ψ b B0 hb h
  have h1' : ∀ i j, lam i j ≤ 1 := fun i j => (h1 i j).le
  let e : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have he0 : ∀ m, 0 < e m := fun m => by positivity
  have he1 : ∀ m, e m ≤ 1 := fun m => by
    refine (div_le_one (by positivity)).2 ?_
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hel : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hocc := fun m => exists_occ (α := ENNReal.ofReal (1 - e m)) h0 h1'
    (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith [he0 m]))
  choose πs νs hs hm hinv hc using hocc
  obtain ⟨π, ν, hsπ, hν1, hνinv, hνc⟩ := exists_limit (lam := lam)
    (fun m => ENNReal.ofReal (1 - e m))
    (by simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub hel))
    (fun m => ENNReal.ofReal (b + (1 - (1 - e m)) * B0)) (ENNReal.ofReal b) ENNReal.ofReal_ne_top
    (by
      refine ENNReal.tendsto_ofReal ?_
      have : Tendsto (fun m => b + e m * B0) atTop (𝓝 (b + 0 * B0)) :=
        tendsto_const_nhds.add (hel.mul_const B0)
      simpa using this)
    πs νs hs hm hinv
    (fun m => (hc m).trans (W_bound hP h0 h1' ψ b B0 hb h (1 - e m) (by linarith [he1 m])
      (by linarith [he0 m])))
  obtain ⟨hpr, hst⟩ := posRec_of_superinv h0 h1 hsπ ν hνinv hν1
  refine ⟨π, hpr, ?_⟩
  unfold cost
  rw [if_pos hpr]
  simp_rw [hst]
  exact hνc

end Switch
