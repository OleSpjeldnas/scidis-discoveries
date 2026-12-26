import Switch.StationaryA
import Mathlib.Probability.Independence.Integration
import Mathlib.Order.CompleteBooleanAlgebra

/-! # Discounted value iteration and its comparison with a causal policy -/

open MeasureTheory
open scoped BigOperators ENNReal

set_option linter.deprecated false

namespace Switch
namespace Stat

variable {n : ℕ} {lam : Fin n → Fin n → ℝ} {α : ℝ≥0∞}

instance : Finite (Sched n) := Subtype.finite
instance : Nonempty (Sched n) := ⟨⟨fun _ _ => false, by simp [IsSched]⟩⟩

/-- Value iteration for the discounted total backlog. -/
noncomputable def V (lam : Fin n → Fin n → ℝ) (α : ℝ≥0∞) : ℕ → QMat n → ℝ≥0∞
  | 0, _ => 0
  | k + 1, x => (total x : ℝ≥0∞) + α * ⨅ s : Sched n, ∑ a, pr lam a * V lam α k (next x s a)

lemma total_mono {x y : QMat n} (h : x ≤ y) : total x ≤ total y :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

lemma next_mono {x y : QMat n} (h : x ≤ y) (s : Sched n) (a : Arr n) : next x s a ≤ next y s a := by
  intro i j
  have : x i j ≤ y i j := h i j
  show x i j - (s.1 i j).toNat + (a i j).toNat ≤ y i j - (s.1 i j).toNat + (a i j).toNat
  omega

lemma V_mono (k : ℕ) : Monotone (V lam α k) := by
  induction k with
  | zero => intro x y _; simp [V]
  | succ k ih =>
    intro x y h
    simp only [V]
    refine add_le_add (by exact_mod_cast total_mono h) (mul_le_mul_right (iInf_mono fun s => ?_) _)
    exact Finset.sum_le_sum fun a _ => mul_le_mul_right (ih (next_mono h s a)) _

lemma V_succ (k : ℕ) (x : QMat n) : V lam α k x ≤ V lam α (k + 1) x := by
  induction k generalizing x with
  | zero => simp [V]
  | succ k ih =>
    rw [V, V]
    refine add_le_add le_rfl (mul_le_mul_right (iInf_mono fun s => ?_) _)
    exact Finset.sum_le_sum fun a _ => mul_le_mul_right (ih _) _

/-- The discounted value. -/
noncomputable def W (lam : Fin n → Fin n → ℝ) (α : ℝ≥0∞) (x : QMat n) : ℝ≥0∞ := ⨆ k, V lam α k x

lemma W_mono : Monotone (W lam α) := fun _ _ h => iSup_mono fun k => V_mono k h

lemma exists_min (x : QMat n) :
    ∃ s : Sched n, (total x : ℝ≥0∞) + α * ∑ a, pr lam a * W lam α (next x s a) ≤ W lam α x := by
  have hmk : ∀ s : Sched n, Monotone fun k => ∑ a, pr lam a * V lam α k (next x s a) := by
    intro s
    refine monotone_nat_of_le_succ fun k => ?_
    exact Finset.sum_le_sum fun a _ => mul_le_mul_right (V_succ _ _) _
  obtain ⟨s, hs⟩ := exists_eq_ciInf_of_finite
    (f := fun s : Sched n => ⨆ k, ∑ a, pr lam a * V lam α k (next x s a))
  refine ⟨s, ?_⟩
  have e : ∑ a, pr lam a * W lam α (next x s a) = ⨆ k, ∑ a, pr lam a * V lam α k (next x s a) := by
    unfold W
    simp_rw [ENNReal.mul_iSup]
    exact ENNReal.finsetSum_iSup_of_monotone fun a =>
      monotone_nat_of_le_succ fun k => mul_le_mul_right (V_succ _ _) _
  rw [e, hs, ← iSup_iInf_of_monotone hmk, ENNReal.mul_iSup, ENNReal.add_iSup]
  refine iSup_le fun k => ?_
  exact le_iSup (fun k => V lam α k x) (k + 1)

/-- One single packet. -/
def single (i j : Fin n) : Sched n :=
  ⟨fun i' j' => decide (i' = i ∧ j' = j), by
    constructor <;> intro a b c h1 h2 <;> simp_all⟩

lemma exists_policy : ∃ π : QMat n → Sched n, Serves π ∧
    ∀ x, (total x : ℝ≥0∞) + α * ∑ a, pr lam a * W lam α (next x (π x) a) ≤ W lam α x := by
  have : ∀ x : QMat n, ∃ s : Sched n, (x ≠ 0 → ∃ i j, s.1 i j = true ∧ 0 < x i j) ∧
      (total x : ℝ≥0∞) + α * ∑ a, pr lam a * W lam α (next x s a) ≤ W lam α x := by
    intro x
    obtain ⟨s, hs⟩ := exists_min (lam := lam) (α := α) x
    by_cases hx : x ≠ 0 → ∃ i j, s.1 i j = true ∧ 0 < x i j
    · exact ⟨s, hx, hs⟩
    push Not at hx
    obtain ⟨hx0, hn⟩ := hx
    obtain ⟨i, j, hij⟩ : ∃ i j, 0 < x i j := by
      by_contra hc
      push Not at hc
      exact hx0 (funext fun i => funext fun j => Nat.le_zero.1 (hc i j))
    refine ⟨single i j, fun _ => ⟨i, j, by simp [single], hij⟩, le_trans ?_ hs⟩
    refine add_le_add le_rfl (mul_le_mul_right (Finset.sum_le_sum fun a _ =>
      mul_le_mul_right (W_mono fun i' j' => ?_) _) _)
    have := hn i' j'
    show x i' j' - ((single i j).1 i' j').toNat + (a i' j').toNat ≤
      x i' j' - (s.1 i' j').toNat + (a i' j').toNat
    cases h : s.1 i' j'
    · simp
    · have := this h
      omega
  choose π h1 h2 using this
  exact ⟨π, h1, h2⟩

/-! ### One slot of the arrival process -/

lemma mu_coord (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1) (t : ℕ) (i j : Fin n) (b : Bool) :
    mu lam {ω | ω (t, i, j) = b} = ENNReal.ofReal (if b then lam i j else 1 - lam i j) := by
  have h := (measurePreserving_eval_infinitePi
    (fun e : ℕ × Fin n × Fin n => bern (lam e.2.1 e.2.2)) (t, i, j)).measure_preimage
    (MeasurableSet.singleton b).nullMeasurableSet
  have e : (Function.eval (t, i, j) ⁻¹' {b} : Set (Om n)) = {ω | ω (t, i, j) = b} := rfl
  rw [e] at h
  unfold mu
  rw [h]
  have hm : max 0 (min (lam i j) 1) = lam i j := by rw [min_eq_left (h1 i j), max_eq_right (h0 i j)]
  cases b <;> simp [bern, hm]

lemma mu_slot (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1)
    (hind : ProbabilityTheory.iIndepFun (fun (e : ℕ × Fin n × Fin n) (ω : Om n) => ω e) (mu lam))
    (t : ℕ) (a : Arr n) : mu lam {ω | (fun i j => ω (t, i, j)) = a} = pr lam a := by
  have hi := hind.precomp (g := fun p : Fin n × Fin n => (t, p)) (fun p q h => by simpa using h)
  have h := hi.meas_iInter (s := fun p => {ω | ω (t, p) = a p.1 p.2})
    (fun p => ⟨{a p.1 p.2}, MeasurableSet.singleton _, rfl⟩)
  have e : {ω : Om n | (fun i j => ω (t, i, j)) = a} = ⋂ p : Fin n × Fin n, {ω | ω (t, p) = a p.1 p.2} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, funext_iff, Prod.forall]
  rw [e, h]
  unfold pr arrProb
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
    split_ifs
    · exact h0 i j
    · linarith [h1 i j]]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => by
    split_ifs
    · exact h0 i j
    · linarith [h1 i j]]
  exact Finset.prod_congr rfl fun j _ => mu_coord h0 h1 t i j _

/-- Averaging over the arrivals of slot `t`, given the slots before. -/
lemma lint_step (hP : ProbToolsStatement) (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1)
    (t : ℕ) (F : Om n → Arr n → ℝ≥0∞)
    (hF : ∀ a ω ω', AgreeOn 0 t ω ω' → F ω a = F ω' a) :
    ∫⁻ ω, F ω (fun i j => ω (t, i, j)) ∂(mu lam) = ∑ a, pr lam a * ∫⁻ ω, F ω a ∂(mu lam) := by
  classical
  have hind := (hP n lam).2.2.2.2
  have hm : ∀ a, Measurable fun ω => F ω a := fun a => (hP n lam).1 _ 0 t _ (hF a)
  have hslot : ∀ a : Arr n, MeasurableSet {ω : Om n | (fun i j => ω (t, i, j)) = a} := by
    intro a
    have : Measurable fun ω : Om n => (fun i j => ω (t, i, j) : Arr n) := by fun_prop
    exact this (MeasurableSet.singleton a)
  have e : ∀ ω : Om n, F ω (fun i j => ω (t, i, j)) =
      ∑ a, F ω a * ({ω : Om n | (fun i j => ω (t, i, j)) = a}.indicator 1 ω) := by
    intro ω
    rw [Finset.sum_eq_single (fun i j => ω (t, i, j))]
    · simp
    · intro b _ hb
      rw [Set.indicator_of_notMem (by simpa using hb.symm), mul_zero]
    · simp
  simp_rw [e]
  refine (lintegral_finsetSum _ fun a _ => (hm a).mul (measurable_one.indicator (hslot a))).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  let S : Finset (ℕ × Fin n × Fin n) := Finset.range t ×ˢ Finset.univ
  let T : Finset (ℕ × Fin n × Fin n) := {t} ×ˢ Finset.univ
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    rintro ⟨r, p⟩ h h'
    simp only [S, T, Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at h h'
    omega
  have hI := hind.indepFun_finset S T hST (fun e => measurable_pi_apply e)
  let φ : (S → Bool) → ℝ≥0∞ := fun u => F (fun e => if h : e ∈ S then u ⟨e, h⟩ else false) a
  let ψ : (T → Bool) → ℝ≥0∞ := fun u =>
    if ∀ i j, u ⟨(t, i, j), by simp [T]⟩ = a i j then 1 else 0
  have hI2 := hI.comp (φ := φ) (ψ := ψ) (measurable_of_finite _) (measurable_of_finite _)
  have e1 : (φ ∘ fun (ω : Om n) (i : S) => ω i) = fun ω => F ω a := by
    funext ω
    refine hF a _ _ fun r _ hr i j => ?_
    have : (r, i, j) ∈ S := by simp [S, hr]
    simp [this]
  have e2 : (ψ ∘ fun (ω : Om n) (i : T) => ω i) =
      {ω : Om n | (fun i j => ω (t, i, j)) = a}.indicator 1 := by
    funext ω
    simp [ψ, Set.indicator_apply, funext_iff]
  rw [e1, e2] at hI2
  rw [ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hm a)
    (measurable_one.indicator (hslot a)) hI2, lintegral_indicator_one (hslot a),
    mu_slot h0 h1 hind, mul_comm]

lemma qproc_causal (ψ : CausalPolicy n) (t : ℕ) (ω ω' : Om n) (h : AgreeOn 0 t ω ω') :
    qproc ψ t ω = qproc ψ t ω' := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h' : AgreeOn 0 t ω ω' := fun r hr hrt => h r hr (by omega)
    simp only [qproc]
    rw [ih h', ψ.causal t ω ω' h']
    congr 1
    funext i j
    exact h t (Nat.zero_le _) (Nat.lt_succ_self _) i j

/-- Value iteration is a lower bound for the discounted cost of every causal policy. -/
lemma V_le_causal (hP : ProbToolsStatement) (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1)
    (ψ : CausalPolicy n) (j m : ℕ) :
    V lam α (j + m) 0 ≤ ∑ t ∈ Finset.range j, α ^ t * ∫⁻ ω, (total (qproc ψ t ω) : ℝ≥0∞) ∂(mu lam) +
      α ^ j * ∫⁻ ω, V lam α m (qproc ψ j ω) ∂(mu lam) := by
  induction j generalizing m with
  | zero => simp [qproc]
  | succ j ih =>
    have hmeas : ∀ f : QMat n → ℝ≥0∞, Measurable fun ω => f (qproc ψ j ω) := fun f =>
      (hP n lam).1 _ 0 j _ fun ω ω' h => by rw [qproc_causal ψ j ω ω' h]
    have hcz : ∀ (a : Arr n) (ω ω' : Om n), AgreeOn 0 j ω ω' →
        V lam α m (next (qproc ψ j ω) (ψ.act j ω) a) = V lam α m (next (qproc ψ j ω') (ψ.act j ω') a) :=
      fun a ω ω' h => by rw [qproc_causal ψ j ω ω' h, ψ.causal j ω ω' h]
    have key : ∫⁻ ω, V lam α (m + 1) (qproc ψ j ω) ∂(mu lam) ≤
        ∫⁻ ω, (total (qproc ψ j ω) : ℝ≥0∞) ∂(mu lam) +
          α * ∫⁻ ω, V lam α m (qproc ψ (j + 1) ω) ∂(mu lam) := by
      have e := lint_step hP h0 h1 j
        (fun ω a => V lam α m (next (qproc ψ j ω) (ψ.act j ω) a)) hcz
      have hm2 : ∀ a, Measurable fun ω => V lam α m (next (qproc ψ j ω) (ψ.act j ω) a) := fun a =>
        (hP n lam).1 _ 0 j _ (hcz a)
      simp only [qproc]
      rw [e]
      simp_rw [← lintegral_const_mul _ (hm2 _)]
      rw [← lintegral_finsetSum _ fun a _ => (hm2 a).const_mul _,
        ← lintegral_const_mul _ (Finset.measurable_sum _ fun a _ => (hm2 a).const_mul _),
        ← lintegral_add_left (hmeas fun q => (total q : ℝ≥0∞))]
      refine lintegral_mono fun ω => ?_
      simp only [V]
      exact add_le_add le_rfl (mul_le_mul_right (iInf_le _ (ψ.act j ω)) _)
    have := ih (m + 1)
    rw [show j + 1 + m = j + (m + 1) by ring, Finset.sum_range_succ]
    refine this.trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ((mul_le_mul_right key _).trans_eq ?_)
    ring

/-! ### Occupation laws -/

/-- Law of the chain at time `t`, started from `0`. -/
noncomputable def law (lam : Fin n → Fin n → ℝ) (π : QMat n → Sched n) : ℕ → QMat n → ℝ≥0∞
  | 0, x => if x = 0 then 1 else 0
  | t + 1, y => ∑' x, law lam π t x * trans lam π x y

lemma law_mass (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1) (π : QMat n → Sched n) (t : ℕ) :
    ∑' x, law lam π t x = 1 := by
  induction t with
  | zero => simp [law]
  | succ t ih => simp only [law]; rw [mass_step h0 h1, ih]

lemma law_cost (π : QMat n → Sched n) (U : QMat n → ℝ≥0∞)
    (hU : ∀ x, (total x : ℝ≥0∞) + α * ∑ a, pr lam a * U (next x (π x) a) ≤ U x) (k : ℕ) :
    ∑ t ∈ Finset.range k, α ^ t * ∑' x, law lam π t x * (total x : ℝ≥0∞) +
      α ^ k * ∑' x, law lam π k x * U x ≤ U 0 := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, law]
    rw [tsum_eq_single 0 (by intro x hx; simp [hx])]
    simp
  | succ k ih =>
    refine le_trans ?_ ih
    rw [Finset.sum_range_succ, add_assoc]
    refine add_le_add le_rfl ?_
    have e : ∑' y, law lam π (k + 1) y * U y =
        ∑' x, law lam π k x * ∑ a, pr lam a * U (next x (π x) a) := by
      simp only [law]
      simp_rw [← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun x => ?_
      rw [← tsum_trans, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => mul_assoc _ _ _
    rw [e, pow_succ, mul_assoc, ← mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine mul_le_mul_right (ENNReal.tsum_le_tsum fun x => ?_) _
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_right (hU x) _

/-- Discounted optimal policy and its occupation law. -/
theorem exists_occ (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1) (hα : α < 1) :
    ∃ (π : QMat n → Sched n) (ν : QMat n → ℝ≥0∞), Serves π ∧ ∑' x, ν x = 1 ∧
      (∀ y, α * ∑' x, ν x * trans lam π x y ≤ ν y) ∧
      ∑' x, ν x * (total x : ℝ≥0∞) ≤ (1 - α) * W lam α 0 := by
  obtain ⟨π, hs, hπ⟩ := exists_policy (lam := lam) (α := α)
  refine ⟨π, fun x => (1 - α) * ∑' t, α ^ t * law lam π t x, hs, ?_, ?_, ?_⟩
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, law_mass h0 h1, mul_one]
    rw [ENNReal.tsum_geometric]
    exact ENNReal.mul_inv_cancel (tsub_pos_of_lt hα).ne' (by simp)
  · intro y
    simp_rw [mul_assoc, ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [mul_left_comm, ENNReal.tsum_comm]
    refine mul_le_mul_right ?_ _
    rw [tsum_eq_zero_add' (f := fun t => α ^ t * law lam π t y) ENNReal.summable,
      ← ENNReal.tsum_mul_left]
    refine le_trans (ENNReal.tsum_le_tsum fun t => ?_) le_add_self
    simp only [law, mul_assoc]
    rw [ENNReal.tsum_mul_left, pow_succ', mul_assoc]
  · simp_rw [mul_assoc, ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.tsum_comm]
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun k => le_trans le_self_add (law_cost π _ hπ k)

end Stat
end Switch
