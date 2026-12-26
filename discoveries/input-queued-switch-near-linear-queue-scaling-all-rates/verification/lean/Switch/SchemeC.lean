import Switch.SchemeB
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Probability bounds for the batching scheme -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Switch
namespace SchemePf

variable {n : ℕ} {lam : Fin n → Fin n → ℝ}

/-! ## Functions of finitely many slots -/

/-- `f` depends on finitely many slots. -/
def Fd (f : Om n → ℝ) : Prop := ∃ T, ∀ ω ω', AgreeOn 0 T ω ω' → f ω = f ω'

lemma AgreeOn.mono {s t s' t' : ℕ} {ω ω' : Om n} (h : AgreeOn s t ω ω') (h1 : s ≤ s') (h2 : t' ≤ t) :
    AgreeOn s' t' ω ω' := fun r hr hr' => h r (h1.trans hr) (hr'.trans_le h2)

lemma Fd.const (c : ℝ) : Fd (fun _ : Om n => c) := ⟨0, fun _ _ _ => rfl⟩

lemma Fd.map₂ {f g : Om n → ℝ} (hf : Fd f) (hg : Fd g) (F : ℝ → ℝ → ℝ) : Fd (fun ω => F (f ω) (g ω)) := by
  obtain ⟨T, hT⟩ := hf
  obtain ⟨T', hT'⟩ := hg
  refine ⟨max T T', fun ω ω' h => ?_⟩
  simp only [hT ω ω' (AgreeOn.mono h le_rfl (le_max_left _ _)),
    hT' ω ω' (AgreeOn.mono h le_rfl (le_max_right _ _))]

lemma Fd.map {f : Om n → ℝ} (hf : Fd f) (F : ℝ → ℝ) : Fd (fun ω => F (f ω)) :=
  hf.map₂ hf (fun a _ => F a)

lemma Fd.sum {ι : Type*} (s : Finset ι) {f : ι → Om n → ℝ} (h : ∀ i ∈ s, Fd (f i)) :
    Fd (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Fd.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).map₂ (ih fun i hi => h i (by simp [hi])) (· + ·)

lemma Fd.int (hP : ProbToolsStatement) {f : Om n → ℝ} (hf : Fd f) : Integrable f (mu lam) := by
  obtain ⟨T, hT⟩ := hf
  exact (hP n lam).2.1 0 T f hT

/-! ## Arrivals at a port -/

lemma fd_entry (e : ℕ × Fin n × Fin n) : Fd (fun ω : Om n => ((ω e).toNat : ℝ)) :=
  ⟨e.1 + 1, fun ω ω' h => by beta_reduce; rw [show ω e = ω' e from h e.1 (Nat.zero_le _) (Nat.lt_succ_self _) _ _]⟩

/-- the entries counted by the degree of the arrivals of `[s,t)` at `v` -/
def pts (mask : Fin n → Fin n → Bool) (s t : ℕ) (v : Port n) : Finset (ℕ × Fin n) :=
  Finset.Ico s t ×ˢ Finset.univ.filter (fun p => mask (ent v p).1 (ent v p).2 = true)

lemma deg_Ar (mask : Fin n → Fin n → Bool) (s t : ℕ) (v : Port n) (ω : Om n) :
    (deg (Ar mask s t ω) v : ℝ) = ∑ e ∈ pts mask s t v, ((ω (e.1, ent v e.2)).toNat : ℝ) := by
  unfold pts
  rw [Finset.sum_product_right, Finset.sum_filter, deg_eq]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold Ar maskN arrivals
  split_ifs <;> simp

lemma sum_rates (mask : Fin n → Fin n → Bool) {s t : ℕ} (h : s ≤ t) (v : Port n) :
    ∑ e ∈ pts mask s t v, lam (ent v e.2).1 (ent v e.2).2 = ((t : ℝ) - s) * degR (masked lam mask) v := by
  unfold pts
  rw [Finset.sum_product_right, Finset.sum_filter, degR_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold masked
  split_ifs
  · simp [Nat.cast_sub h]
  · simp

lemma fd_Ar (mask : Fin n → Fin n → Bool) (s t : ℕ) (v : Port n) :
    Fd (fun ω : Om n => (deg (Ar mask s t ω) v : ℝ)) := by
  simp only [deg_Ar]
  exact Fd.sum _ fun e _ => fd_entry _

lemma int_Ar (hP : ProbToolsStatement) (hA : Adm lam) (mask : Fin n → Fin n → Bool) {s t : ℕ} (h : s ≤ t)
    (v : Port n) :
    ∫ ω, (deg (Ar mask s t ω) v : ℝ) ∂(mu lam) = ((t : ℝ) - s) * degR (masked lam mask) v := by
  simp only [deg_Ar]
  rw [integral_finsetSum _ fun e _ => (fd_entry _).int hP, ← sum_rates mask h]
  exact Finset.sum_congr rfl fun e _ => (hP n lam).2.2.2.1 hA e.1 _ _

/-- an entry as a real random variable -/
def Y (e : ℕ × Fin n × Fin n) (ω : Om n) : ℝ := ((ω e).toNat : ℝ)

lemma Y_meas (e : ℕ × Fin n × Fin n) : Measurable (Y e) :=
  (measurable_of_countable (fun b : Bool => (b.toNat : ℝ))).comp (measurable_pi_apply e)

lemma Y_memLp (e : ℕ × Fin n × Fin n) : MemLp (Y e) 2 (mu lam) :=
  MemLp.of_bound (Y_meas e).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by unfold Y; cases ω e <;> simp)

lemma Y_indep (hP : ProbToolsStatement) {e e' : ℕ × Fin n × Fin n} (h : e ≠ e') :
    IndepFun (Y e) (Y e') (mu lam) :=
  ((hP n lam).2.2.2.2.indepFun h).comp (φ := fun b : Bool => (b.toNat : ℝ))
    (ψ := fun b : Bool => (b.toNat : ℝ)) (measurable_of_countable _) (measurable_of_countable _)

lemma Y_int (hP : ProbToolsStatement) (hA : Adm lam) (r : ℕ) (a : Fin n × Fin n) :
    ∫ ω, Y (r, a) ω ∂(mu lam) = lam a.1 a.2 := (hP n lam).2.2.2.1 hA r a.1 a.2

lemma Y_var (hP : ProbToolsStatement) (hA : Adm lam) (r : ℕ) (a : Fin n × Fin n) :
    variance (Y (r, a)) (mu lam) ≤ lam a.1 a.2 := by
  refine (variance_le_expectation_sq (Y_meas _).aestronglyMeasurable).trans (le_of_eq ?_)
  rw [← Y_int hP hA r a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.pow_apply, Y]
  cases ω (r, a) <;> simp

lemma var_Ar (hP : ProbToolsStatement) (hA : Adm lam) (mask : Fin n → Fin n → Bool) {s t : ℕ} (h : s ≤ t)
    (v : Port n) :
    ∫ ω, ((deg (Ar mask s t ω) v : ℝ) - ((t : ℝ) - s) * degR (masked lam mask) v) ^ 2 ∂(mu lam) ≤
      ((t : ℝ) - s) * degR (masked lam mask) v := by
  have hvar := IndepFun.variance_sum (μ := mu lam) (s := pts mask s t v)
    (X := fun e => Y (e.1, ent v e.2)) (fun e _ => Y_memLp _) (by
      intro e _ e' _ hne
      refine Y_indep hP ?_
      intro heq
      rw [Prod.mk.injEq] at heq
      exact hne (Prod.ext heq.1 (ent_inj v heq.2)))
  have hsum : (∑ e ∈ pts mask s t v, Y (e.1, ent v e.2)) =
      fun ω => (deg (Ar mask s t ω) v : ℝ) := by
    funext ω; rw [Finset.sum_apply, deg_Ar]; rfl
  rw [hsum, variance_eq_integral ((fd_Ar mask s t v).int hP).aemeasurable, int_Ar hP hA mask h] at hvar
  rw [hvar, ← sum_rates mask h]
  exact Finset.sum_le_sum fun e _ => Y_var hP hA _ _

/-! ## Failure probabilities -/

lemma exp_small {H : ℝ} {k : ℕ} (h : (k : ℝ) ≤ H) : Real.exp (-(12 * H)) ≤ (1 / 100000) ^ k := by
  have h1 : Real.exp (-12) ≤ 1 / 100000 := by
    have h2 : (100000:ℝ) ≤ Real.exp 12 := by
      have h3 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc (100000:ℝ) ≤ 2.7 ^ 12 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  calc Real.exp (-(12 * H)) ≤ Real.exp (k * (-12)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-12) ^ k := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 _

lemma geo {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 3) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), r ^ (j - i) ≤ 3 / 2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have : ∑ i ∈ Finset.range (j + 1), r ^ (j + 1 - i) = r * ∑ i ∈ Finset.range (j + 1), r ^ (j - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), pow_succ']
    rw [this, Nat.sub_self, pow_zero]
    nlinarith

lemma geo2 (m : ℕ) : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (m - i) ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (m + 1 - i) =
        1 / 2 * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (m - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub (Finset.mem_range.mp hi).le, pow_succ']
    rw [this, Nat.add_sub_cancel_left, pow_one]
    linarith

lemma geo3 {j m : ℕ} (hj : j < m) :
    ∑ i ∈ Finset.range (j + 1), (2:ℝ) ^ (j - i) * (2 * (1 / 100000) ^ (1 + (m - i))) ≤
      3 * (1 / 100000) ^ (1 + (m - j)) := by
  have h : ∀ i ∈ Finset.range (j + 1), (2:ℝ) ^ (j - i) * (2 * (1 / 100000) ^ (1 + (m - i))) =
      2 * (1 / 100000) ^ (1 + (m - j)) * (2 / 100000) ^ (j - i) := by
    intro i hi
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e1 : 1 + (m - i) = 1 + (m - j) + (j - i) := by omega
    have e2 : (2 / 100000 : ℝ) = 2 * (1 / 100000) := by norm_num
    rw [e1, pow_add _ (1 + (m - j)), e2, mul_pow]; ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
  have := geo (r := 2 / 100000) (by norm_num) (by norm_num) j
  have h2 : (0:ℝ) < (1 / 100000) ^ (1 + (m - j)) := by positivity
  nlinarith

variable {D : ClassData lam} {τ : ℕ} {L : Levels (Lam n) D.kap τ} {N : Targets D L}

lemma Lam_ge (hn : 1 ≤ n) : 1 ≤ Lam n := by
  unfold Lam
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * n)]

lemma bad_prob (hC : ConcentrationStatement) (hn : 1 ≤ n) (hA : Adm lam) (N : Targets D L)
    {i : ℕ} (hi : i < L.m) (b : ℕ) :
    (mu lam).real {ω | ¬ N.GoodAt i (b * L.t i) ω} ≤ 2 * (1 / 100000) ^ (1 + (L.m - i)) := by
  have hla := Lam_ge hn
  have hmi : ((L.m - i : ℕ) : ℝ) = (L.m : ℝ) - i := Nat.cast_sub hi.le
  have hpos : (0:ℝ) ≤ (L.m : ℝ) - i := by rw [← hmi]; exact Nat.cast_nonneg _
  have hD : (L.Dl i : ℝ) ≤ L.t i := by
    have : L.Dl i ≤ L.t i := (L.Dl_le i hi).trans (a_le_t L i)
    exact_mod_cast this
  have hex : Real.exp (-(12 * (Lam n + (L.m - i : ℝ)))) ≤ (1 / 100000) ^ (1 + (L.m - i)) := by
    apply exp_small; push_cast [hmi]; linarith
  have key : ∀ T : Finset ℕ, T.card ≤ L.t i →
      (mu lam).real {ω | ¬ Good D (T.card : ℝ) (L.Dl i) (countOn D.mask T ω)} ≤
        (1 / 100000) ^ (1 + (L.m - i)) := fun T hT =>
    (hC n hn lam hA D T (L.t i) (Lam n + (L.m - i : ℝ)) (L.Dl i) hT (by linarith) (Nat.cast_nonneg _) hD
      (L.Dl_sq i hi)).trans hex
  have h1 := key (L.el i (b * L.t i)) (by rw [el_card]; exact a_le_t L i)
  have h2 := key (L.el' i (b * L.t i)) (by rw [el'_card]; exact a'_le_t L i)
  rw [el_card] at h1
  rw [el'_card] at h2
  have hsub : {ω | ¬ N.GoodAt i (b * L.t i) ω} ⊆
      {ω | ¬ Good D (L.a i : ℝ) (L.Dl i) (countOn D.mask (L.el i (b * L.t i)) ω)} ∪
      {ω | ¬ Good D (L.a' i : ℝ) (L.Dl i) (countOn D.mask (L.el' i (b * L.t i)) ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Targets.GoodAt] at hω ⊢
    exact not_and_or.mp hω
  have h3 := (measureReal_mono (μ := mu lam) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  linarith

lemma fail_prob (hC : ConcentrationStatement) (hn : 1 ≤ n) (hA : Adm lam) (sf : SelFacts N)
    {j : ℕ} (hj : j < L.m) (b : ℕ) :
    (mu lam).real {ω | ¬ (N.sel j (b * L.t j) ω).2} ≤ 3 * (1 / 100000) ^ (1 + (L.m - j)) := by
  have hsub : {ω | ¬ (N.sel j (b * L.t j) ω).2} ⊆ ⋃ i ∈ Finset.range (j + 1),
      ⋃ b' ∈ Finset.range (2 ^ (j - i)), {ω | ¬ N.GoodAt i ((b * 2 ^ (j - i) + b') * L.t i) ω} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not, Finset.mem_range] at hcon
    refine hω (sf.succeeds j hj b ω fun i hi b' hb' => ?_)
    have h := hcon i (by omega) b' hb'
    have e : (b * 2 ^ (j - i) + b') * L.t i = b * L.t j + b' * L.t i := by
      have : (2:ℕ) ^ j = 2 ^ (j - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
      rw [t_eq L j, t_eq L i, this]; ring
    rwa [e] at h
  refine (measureReal_mono (μ := mu lam) hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (geo3 hj)
  have hi' : i < L.m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun b' _ => bad_prob hC hn hA N hi' _).trans (le_of_eq ?_)
  simp

lemma fd_fail (sf : SelFacts N) (j b : ℕ) : Fd (fail N j b) := by
  refine ⟨b * L.t j + L.t j, fun ω ω' h => ?_⟩
  unfold fail
  rw [sf.causal j (b * L.t j) ω ω' (AgreeOn.mono h (Nat.zero_le _) le_rfl)]

lemma int_fail (hP : ProbToolsStatement) (hC : ConcentrationStatement) (hn : 1 ≤ n) (hA : Adm lam)
    (sf : SelFacts N) {j : ℕ} (hj : j < L.m) (b : ℕ) :
    ∫ ω, fail N j b ω ∂(mu lam) ≤ 3 * (1 / 100000) ^ (1 + (L.m - j)) := by
  refine le_trans (le_of_eq ?_) (fail_prob hC hn hA sf hj b)
  have hm : Measurable (fun ω => ¬ (N.sel j (b * L.t j) ω).2) :=
    (hP n lam).1 Prop (b * L.t j) (b * L.t j + L.t j) _ fun ω ω' h => by rw [sf.causal j _ ω ω' h]
  have hset : MeasurableSet {ω | ¬ (N.sel j (b * L.t j) ω).2} := measurableSet_setOfPred.mpr hm
  rw [← integral_indicator_one hset]
  congr 1
  funext ω
  unfold fail Set.indicator
  by_cases h : (N.sel j (b * L.t j) ω).2 <;> simp [h]

lemma fd_Th (sf : SelFacts N) (v J k b) : Fd (Th N v J k b) :=
  Fd.sum _ fun j _ => Fd.sum _ fun b' _ => (fd_fail sf j b').map (fun y => (N.f j v : ℝ) * y)

lemma int_Th (hP : ProbToolsStatement) (hC : ConcentrationStatement) (hn : 1 ≤ n) (hA : Adm lam)
    (sf : SelFacts N) {j : ℕ} (hj : j < L.m) (b : ℕ) (v : Port n) :
    ∫ ω, Th N v (j + 1) j b ω ∂(mu lam) ≤
      1 / 100 * (1 / 2) ^ (L.m - j) * (2 ^ (L.h + L.m) * degR D.Q v) := by
  have hq := q_nonneg hA D v
  have hS : 0 ≤ (2:ℝ) ^ (L.h + L.m) * degR D.Q v := by positivity
  unfold Th
  rw [integral_finsetSum _ fun i _ => (Fd.sum _ fun b' _ =>
    (fd_fail sf i b').map (fun y => (N.f i v : ℝ) * y)).int hP]
  have h1 : ∀ i ∈ Finset.range (j + 1),
      ∫ ω, ∑ b' ∈ Finset.Ico (b * 2 ^ (j - i)) ((b + 1) * 2 ^ (j - i)), (N.f i v : ℝ) * fail N i b' ω ∂(mu lam)
      ≤ (2:ℝ) ^ (j - i) * (2 * (1 / 100000) ^ (1 + (L.m - i))) *
        (3 / 2 * (2 ^ (L.h + L.m) * degR D.Q v)) := by
    intro i hi
    have hi' : i < L.m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj
    rw [integral_finsetSum _ fun b' _ => ((fd_fail sf i b').map (fun y => (N.f i v : ℝ) * y)).int hP]
    have h2 : ∀ b' ∈ Finset.Ico (b * 2 ^ (j - i)) ((b + 1) * 2 ^ (j - i)),
        ∫ ω, (N.f i v : ℝ) * fail N i b' ω ∂(mu lam) ≤
        (2 ^ (L.h + L.m) * degR D.Q v) * (3 * (1 / 100000) ^ (1 + (L.m - i))) := by
      intro b' _
      rw [integral_const_mul]
      exact mul_le_mul (f_le sf hA hi' v) (int_fail hP hC hn hA sf hi' b')
        (integral_nonneg (fail_nonneg N i b')) hS
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    have : (b + 1) * 2 ^ (j - i) - b * 2 ^ (j - i) = 2 ^ (j - i) := by
      rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    rw [Finset.sum_const, Nat.card_Ico, this, nsmul_eq_mul]
    push_cast; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (geo3 hj) (by positivity)).trans ?_
  have h3 : (1 / 100000 : ℝ) ^ (L.m - j) ≤ (1 / 2) ^ (L.m - j) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h4 : 3 * (1 / 100000 : ℝ) ^ (1 + (L.m - j)) * (3 / 2) ≤ 1 / 100 * (1 / 2) ^ (L.m - j) := by
    rw [pow_add, pow_one]
    have : (0:ℝ) < (1 / 100000) ^ (L.m - j) := by positivity
    linarith
  calc _ = 3 * (1 / 100000 : ℝ) ^ (1 + (L.m - j)) * (3 / 2) * (2 ^ (L.h + L.m) * degR D.Q v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 hS

lemma Th_sq (N : Targets D L) (v : Port n) (b : ℕ) (ω : Om n) :
    Th N v L.m L.m b ω ^ 2 ≤ ∑ j ∈ Finset.range L.m,
      ∑ b' ∈ Finset.Ico (b * 2 ^ (L.m - j)) ((b + 1) * 2 ^ (L.m - j)),
        ((2:ℝ) ^ (L.m - j) * 2 ^ (L.m - j) * (N.f j v : ℝ) ^ 2) * fail N j b' ω := by
  unfold Th
  set θ : ℕ → ℝ := fun j => ∑ b' ∈ Finset.Ico (b * 2 ^ (L.m - j)) ((b + 1) * 2 ^ (L.m - j)),
    (N.f j v : ℝ) * fail N j b' ω with hθ
  have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range L.m) (r := θ)
    (f := fun j => (1 / 2 : ℝ) ^ (L.m - j)) (g := fun j => (2:ℝ) ^ (L.m - j) * θ j ^ 2)
    (fun j _ => by positivity) (fun j _ => by positivity)
    (fun j _ => le_of_eq (by rw [← mul_assoc, ← mul_pow]; norm_num))
  have h2 : 0 ≤ ∑ j ∈ Finset.range L.m, (2:ℝ) ^ (L.m - j) * θ j ^ 2 :=
    Finset.sum_nonneg fun j _ => by positivity
  refine (h1.trans (mul_le_of_le_one_left h2 (geo2 L.m))).trans (Finset.sum_le_sum fun j _ => ?_)
  have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico (b * 2 ^ (L.m - j)) ((b + 1) * 2 ^ (L.m - j)))
    (f := fun b' => (N.f j v : ℝ) * fail N j b' ω)
  have e : (b + 1) * 2 ^ (L.m - j) - b * 2 ^ (L.m - j) = 2 ^ (L.m - j) := by
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [Nat.card_Ico, e] at h3
  simp only [mul_pow, fail_sq] at h3
  push_cast at h3
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

lemma int_Th_sq (hP : ProbToolsStatement) (hC : ConcentrationStatement) (hn : 1 ≤ n) (hA : Adm lam)
    (sf : SelFacts N) (b : ℕ) (v : Port n) :
    ∫ ω, Th N v L.m L.m b ω ^ 2 ∂(mu lam) ≤ 3 / 100000 * (2 ^ (L.h + L.m) * degR D.Q v) ^ 2 := by
  have hq := q_nonneg hA D v
  set S : ℝ := 2 ^ (L.h + L.m) * degR D.Q v with hSd
  have hS : 0 ≤ S := by positivity
  have fd1 : ∀ j b', Fd (fun ω => ((2:ℝ) ^ (L.m - j) * 2 ^ (L.m - j) * (N.f j v : ℝ) ^ 2) * fail N j b' ω) :=
    fun j b' => (fd_fail sf j b').map (fun y => ((2:ℝ) ^ (L.m - j) * 2 ^ (L.m - j) * (N.f j v : ℝ) ^ 2) * y)
  refine (integral_mono (((fd_Th sf v L.m L.m b).map (· ^ 2)).int hP)
    ((Fd.sum _ fun j _ => Fd.sum _ fun b' _ => fd1 j b').int hP) (Th_sq N v b)).trans ?_
  rw [integral_finsetSum _ fun j _ => (Fd.sum _ fun b' _ => fd1 j b').int hP]
  have h1 : ∀ j ∈ Finset.range L.m,
      ∫ ω, ∑ b' ∈ Finset.Ico (b * 2 ^ (L.m - j)) ((b + 1) * 2 ^ (L.m - j)),
        ((2:ℝ) ^ (L.m - j) * 2 ^ (L.m - j) * (N.f j v : ℝ) ^ 2) * fail N j b' ω ∂(mu lam) ≤
      3 / 100000 * S ^ 2 * (1 / 2) ^ (L.m - j) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [integral_finsetSum _ fun b' _ => (fd1 j b').int hP]
    have h2 : ∀ b' ∈ Finset.Ico (b * 2 ^ (L.m - j)) ((b + 1) * 2 ^ (L.m - j)),
        ∫ ω, ((2:ℝ) ^ (L.m - j) * 2 ^ (L.m - j) * (N.f j v : ℝ) ^ 2) * fail N j b' ω ∂(mu lam) ≤
        ((2:ℝ) ^ (L.m - j) * 2 ^ (L.m - j) * S ^ 2) * (3 * (1 / 100000) ^ (1 + (L.m - j))) := by
      intro b' _
      rw [integral_const_mul]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) (int_fail hP hC hn hA sf hj' b')
        (integral_nonneg (fail_nonneg N j b')) (by positivity)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (f_le sf hA hj' v) 2
    refine (Finset.sum_le_sum h2).trans ?_
    have e : (b + 1) * 2 ^ (L.m - j) - b * 2 ^ (L.m - j) = 2 ^ (L.m - j) := by
      rw [add_mul, one_mul, Nat.add_sub_cancel_left]
    rw [Finset.sum_const, Nat.card_Ico, e, nsmul_eq_mul]
    have h3 : (2:ℝ) ^ (L.m - j) * 2 ^ (L.m - j) * 2 ^ (L.m - j) * (1 / 100000) ^ (L.m - j) ≤
        (1 / 2) ^ (L.m - j) := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc _ = 3 / 100000 * S ^ 2 *
        ((2:ℝ) ^ (L.m - j) * 2 ^ (L.m - j) * 2 ^ (L.m - j) * (1 / 100000) ^ (L.m - j)) := by
          push_cast; rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) (geo2 L.m)

end SchemePf
end Switch
