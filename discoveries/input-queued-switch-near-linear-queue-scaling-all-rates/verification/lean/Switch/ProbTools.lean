import Switch.Statements
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-! # Functions of finitely many slots -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Switch

/-- The coordinates of the slots of `[s, t)`. -/
private def slots (n s t : ℕ) : Finset (ℕ × Fin n × Fin n) := Finset.Ico s t ×ˢ Finset.univ

/-- Extension by `false`. -/
private def extendF {n : ℕ} (S : Finset (ℕ × Fin n × Fin n)) (x : S → Bool) : Om n :=
  fun e => if h : e ∈ S then x ⟨e, h⟩ else false

private lemma factor_slots {n s t : ℕ} {β : Type} (f : Om n → β)
    (hf : ∀ ω ω', AgreeOn s t ω ω' → f ω = f ω') :
    f = (fun x => f (extendF (slots n s t) x)) ∘ fun ω (e : slots n s t) => ω e := by
  funext ω
  refine hf _ _ fun r h1 h2 i j => ?_
  have h : (r, i, j) ∈ slots n s t := by simp [slots, h1, h2]
  simp [extendF, h]

private lemma restr_measurable {n : ℕ} (S : Finset (ℕ × Fin n × Fin n)) :
    Measurable fun (ω : Om n) (e : S) => ω e :=
  Measurable.of_eval fun e => measurable_pi_apply (e : ℕ × Fin n × Fin n)

private lemma meas_slots {n s t : ℕ} {β : Type} [MeasurableSpace β] (f : Om n → β)
    (hf : ∀ ω ω', AgreeOn s t ω ω' → f ω = f ω') : Measurable f := by
  rw [factor_slots f hf]
  exact (Measurable.of_discrete).comp (restr_measurable _)

private lemma integrable_slots {n s t : ℕ} (lam : Fin n → Fin n → ℝ) (f : Om n → ℝ)
    (hf : ∀ ω ω', AgreeOn s t ω ω' → f ω = f ω') : Integrable f (mu lam) := by
  obtain ⟨C, hC⟩ := (Set.finite_range
    fun x : slots n s t → Bool => ‖f (extendF (slots n s t) x)‖).bddAbove
  refine Integrable.of_bound (meas_slots f hf).aestronglyMeasurable C (.of_forall fun ω => ?_)
  rw [factor_slots f hf]
  exact hC ⟨_, rfl⟩

private lemma indep_coords {n : ℕ} (lam : Fin n → Fin n → ℝ) :
    iIndepFun (fun (e : ℕ × Fin n × Fin n) (ω : Om n) => ω e) (mu lam) :=
  iIndepFun_infinitePi (P := fun e : ℕ × Fin n × Fin n => bern (lam e.2.1 e.2.2))
    (X := fun _ x => x) fun _ => measurable_id

private lemma mul_slots {n s t s' t' : ℕ} (lam : Fin n → Fin n → ℝ) (f g : Om n → ℝ) (h : t ≤ s')
    (hf : ∀ ω ω', AgreeOn s t ω ω' → f ω = f ω') (hg : ∀ ω ω', AgreeOn s' t' ω ω' → g ω = g ω') :
    ∫ ω, f ω * g ω ∂(mu lam) = (∫ ω, f ω ∂(mu lam)) * ∫ ω, g ω ∂(mu lam) := by
  have hd : Disjoint (slots n s t) (slots n s' t') := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [slots, Finset.mem_product, Finset.mem_Ico, Finset.mem_univ, and_true] at h1 h2
    omega
  have hi : IndepFun f g (mu lam) := by
    have h0 := (indep_coords lam).indepFun_finset _ _ hd fun e => measurable_pi_apply e
    have h1 := h0.comp (φ := fun x => f (extendF (slots n s t) x))
      (ψ := fun x => g (extendF (slots n s' t') x)) Measurable.of_discrete Measurable.of_discrete
    rw [factor_slots f hf, factor_slots g hg]
    exact h1
  exact hi.integral_fun_mul_eq_mul_integral (meas_slots f hf).aestronglyMeasurable
    (meas_slots g hg).aestronglyMeasurable

private lemma mean_slot {n : ℕ} {lam : Fin n → Fin n → ℝ} (h : Adm lam) (r : ℕ) (i j : Fin n) :
    ∫ ω, ((ω (r, i, j)).toNat : ℝ) ∂(mu lam) = lam i j := by
  have hp : MeasurePreserving (fun ω : Om n => ω (r, i, j)) (mu lam) (bern (lam i j)) :=
    measurePreserving_eval_infinitePi
      (fun e : ℕ × Fin n × Fin n => bern (lam e.2.1 e.2.2)) (r, i, j)
  have h1 := integral_map (μ := mu lam) hp.measurable.aemeasurable
    (f := fun b : Bool => (b.toNat : ℝ)) Measurable.of_discrete.aestronglyMeasurable
  rw [← h1, hp.map_eq, bern, max_eq_right (le_min (h.nonneg i j) zero_le_one),
    min_eq_left (h.le_one i j), integral_add_measure, integral_smul_measure, integral_smul_measure]
  · simp [h.nonneg i j]
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem probTools : ProbToolsStatement := fun _ lam =>
  ⟨fun _ _ _ _ f hf => meas_slots f hf, fun _ _ f hf => integrable_slots lam f hf,
    fun _ _ _ _ f g h hf hg => mul_slots lam f g h hf hg,
    fun h r i j => mean_slot h r i j, indep_coords lam⟩

end Switch
