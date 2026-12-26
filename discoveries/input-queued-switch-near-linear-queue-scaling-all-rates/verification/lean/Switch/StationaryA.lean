import Switch.Statements
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Stationary chains: invariant measures, the cycle formula and the stationary law -/

open MeasureTheory
open scoped BigOperators ENNReal

set_option linter.deprecated false

namespace Switch
namespace Stat

variable {n : ℕ} {lam : Fin n → Fin n → ℝ} {π : QMat n → Sched n}

/-- One-slot arrival weight in `ℝ≥0∞`. -/
noncomputable def pr (lam : Fin n → Fin n → ℝ) (a : Arr n) : ℝ≥0∞ := ENNReal.ofReal (arrProb lam a)

lemma arrProb_nonneg (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1) (a : Arr n) :
    0 ≤ arrProb lam a := by
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
  split_ifs
  · exact h0 i j
  · linarith [h1 i j]

lemma sum_arrProb : ∑ a : Arr n, arrProb lam a = 1 := by
  have h : ∀ i, ∑ r : Fin n → Bool, ∏ j, (if r j then lam i j else 1 - lam i j) = 1 := by
    intro i
    have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
      (fun j b => if b then lam i j else 1 - lam i j)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin n → Bool)))
      (fun i r => ∏ j, (if r j then lam i j else 1 - lam i j))
  rw [Fintype.piFinset_univ] at this
  unfold arrProb
  rw [← this]
  simp [h]

lemma sum_pr (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1) : ∑ a : Arr n, pr lam a = 1 := by
  unfold pr
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => arrProb_nonneg h0 h1 a, sum_arrProb]
  simp

lemma tsum_trans (x : QMat n) (f : QMat n → ℝ≥0∞) :
    ∑' y, trans lam π x y * f y = ∑ a, pr lam a * f (next x (π x) a) := by
  unfold trans pr
  simp_rw [Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tsum_eq_single (next x (π x) a)]
  · simp
  · intro y hy
    simp [Ne.symm hy]

lemma tsum_trans_one (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1) (x : QMat n) :
    ∑' y, trans lam π x y = 1 := by
  have := tsum_trans (lam := lam) (π := π) x (fun _ => 1)
  simpa [sum_pr h0 h1] using this

lemma trans_ne_top (x y : QMat n) : trans lam π x y ≠ ⊤ := by
  unfold trans
  refine ENNReal.sum_ne_top.2 fun a _ => ?_
  split_ifs <;> simp

/-- Mass is preserved by one step. -/
lemma mass_step (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1) (m : QMat n → ℝ≥0∞) :
    ∑' y, ∑' x, m x * trans lam π x y = ∑' x, m x := by
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, tsum_trans_one h0 h1, mul_one]

/-- If `f ≤ g` with equal finite sums then `f = g`. -/
lemma eq_of_le_of_tsum {ι : Type*} {f g : ι → ℝ≥0∞} (h : ∀ x, f x ≤ g x) (hs : ∑' x, f x = ∑' x, g x)
    (hf : ∑' x, f x ≠ ⊤) : ∀ x, f x = g x := by
  have h2 : ∑' x, g x = ∑' x, f x + ∑' x, (g x - f x) := by
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun x => (add_tsub_cancel_of_le (h x)).symm
  have h3 : ∑' x, (g x - f x) = 0 := by
    rw [← hs] at h2
    exact (ENNReal.add_right_inj hf).1 (by rw [← h2, add_zero])
  intro x
  exact le_antisymm (h x) (tsub_eq_zero_iff_le.1 (ENNReal.tsum_eq_zero.1 h3 x))

/-- `π` serves at least one packet in every nonzero state. -/
def Serves (π : QMat n → Sched n) : Prop :=
  ∀ x, x ≠ 0 → ∃ i j, (π x).1 i j = true ∧ 0 < x i j

lemma total_next_lt {x : QMat n} {s : Sched n} {i j : Fin n} (hs : s.1 i j = true) (hx : 0 < x i j) :
    total (next x s fun _ _ => false) < total x := by
  unfold total
  refine Finset.sum_lt_sum (fun i' _ => Finset.sum_le_sum fun j' _ => ?_)
    ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun j' _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩⟩
  · simp [next]
  · simp [next]
  · simp [next, hs, hx]

lemma total_eq_zero {x : QMat n} (h : total x = 0) : x = 0 := by
  unfold total at h
  funext i j
  have := (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff.1 this) j (Finset.mem_univ _)

lemma pr_empty_pos (h1 : ∀ i j, lam i j < 1) : 0 < pr lam (fun _ _ => false) := by
  unfold pr arrProb
  refine ENNReal.ofReal_pos.2 (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_)
  simpa using h1 i j

/-- A superinvariant measure that vanishes at `0` vanishes. -/
lemma vanish (h1 : ∀ i j, lam i j < 1) (hπ : Serves π) (d : QMat n → ℝ≥0∞)
    (hd : ∀ y, ∑' x, d x * trans lam π x y ≤ d y) (hd0 : d 0 = 0) : ∀ x, d x = 0 := by
  have key : ∀ N x, total x ≤ N → d x = 0 := by
    intro N
    induction N with
    | zero => intro x hx; rw [total_eq_zero (Nat.le_zero.1 hx)]; exact hd0
    | succ N ih =>
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact hd0
      obtain ⟨i, j, hs, hp⟩ := hπ x hx0
      have hlt := total_next_lt hs hp
      have hy := ih _ (by omega : total (next x (π x) fun _ _ => false) ≤ N)
      have h2 := (ENNReal.le_tsum x).trans (hd (next x (π x) fun _ _ => false))
      rw [hy] at h2
      have h3 : 0 < trans lam π x (next x (π x) fun _ _ => false) := by
        unfold trans
        refine lt_of_lt_of_le (pr_empty_pos h1) ?_
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_univ (fun _ _ => false : Arr n)))
        simp [pr]
      rcases mul_eq_zero.1 (le_antisymm h2 (zero_le)) with h | h
      · exact h
      · exact absurd h h3.ne'
  exact fun x => key _ x le_rfl

/-- Expected number of visits before the first return. -/
noncomputable def G (lam : Fin n → Fin n → ℝ) (π : QMat n → Sched n) (x : QMat n) : ℝ≥0∞ :=
  ∑' k, taboo lam π k x

lemma tsum_G : ∑' x, G lam π x = meanReturn lam π := by
  unfold G meanReturn; exact ENNReal.tsum_comm

lemma G_zero : G lam π 0 = 1 := by
  unfold G
  rw [tsum_eq_single 0]
  · simp [taboo]
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [taboo]

lemma G_step {y : QMat n} (hy : y ≠ 0) : ∑' x, G lam π x * trans lam π x y = G lam π y := by
  unfold G
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm, tsum_eq_zero_add' (f := fun k => taboo lam π k y) ENNReal.summable]
  simp [taboo, hy]

/-- For a positive recurrent chain the cycle formula gives an invariant measure. -/
lemma G_inv (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1) (hp : PosRec lam π) (y : QMat n) :
    ∑' x, G lam π x * trans lam π x y = G lam π y := by
  by_cases hy : y = 0
  swap; · exact G_step hy
  subst hy
  have hm := mass_step (π := π) h0 h1 (G lam π)
  have hfin : ∑' x, G lam π x ≠ ⊤ := by rw [tsum_G]; exact hp
  rw [ENNReal.tsum_eq_add_tsum_ite 0] at hm
  rw [ENNReal.tsum_eq_add_tsum_ite (f := G lam π) 0] at hm hfin
  refine (ENNReal.add_left_inj (ne_top_of_le_ne_top hfin le_add_self)).1 (Eq.trans ?_ hm)
  congr 1
  refine tsum_congr fun y => ?_
  split_ifs with h
  · rfl
  · exact (G_step h).symm

lemma le_of_superinv (m : QMat n → ℝ≥0∞) (hm : ∀ y, ∑' x, m x * trans lam π x y ≤ m y) (x : QMat n) :
    m 0 * G lam π x ≤ m x := by
  have key : ∀ N x, m 0 * ∑ k ∈ Finset.range N, taboo lam π k x ≤ m x := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro y
      rw [Finset.sum_range_succ']
      by_cases hy : y = 0
      · subst hy; simp [taboo]
      · simp only [taboo, hy, ite_false, add_zero]
        rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left]
        refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) (hm y)
        rw [← Finset.sum_mul, ← mul_assoc]
        gcongr
        exact ih x
  unfold G
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
  exact iSup_le fun N => key N x

/-- A superinvariant probability gives positive recurrence and is the stationary law. -/
theorem posRec_of_superinv (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j < 1) (hπ : Serves π)
    (m : QMat n → ℝ≥0∞) (hm : ∀ y, ∑' x, m x * trans lam π x y ≤ m y) (hs : ∑' x, m x = 1) :
    PosRec lam π ∧ ∀ x, statLaw lam π x = m x := by
  have h1' : ∀ i j, lam i j ≤ 1 := fun i j => (h1 i j).le
  have hinv := eq_of_le_of_tsum hm (mass_step h0 h1' m) (by rw [mass_step h0 h1' m, hs]; simp)
  have hm0 : m 0 ≠ 0 := by
    intro h
    have := vanish h1 hπ m hm h
    simp [this] at hs
  have hle := le_of_superinv m hm
  have hmt : ∀ x, m x ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hs ▸ ENNReal.le_tsum x)
  have hMR : m 0 * meanReturn lam π ≤ 1 := by
    rw [← tsum_G, ← ENNReal.tsum_mul_left, ← hs]
    exact ENNReal.tsum_le_tsum hle
  have hp : PosRec lam π := by
    intro h
    rw [h, ENNReal.mul_top hm0] at hMR
    exact absurd hMR (by simp)
  have hGt : ∀ x, m 0 * G lam π x ≠ ⊤ := fun x => ne_top_of_le_ne_top (hmt x) (hle x)
  have hdec : ∀ x, m x = m 0 * G lam π x + (m x - m 0 * G lam π x) := fun x =>
    (add_tsub_cancel_of_le (hle x)).symm
  have hd : ∀ y, ∑' x, (m x - m 0 * G lam π x) * trans lam π x y ≤ m y - m 0 * G lam π y := by
    intro y
    have e := hinv y
    have e2 : ∑' x, m x * trans lam π x y = m 0 * G lam π y +
        ∑' x, (m x - m 0 * G lam π x) * trans lam π x y := by
      rw [← G_inv h0 h1' hp y, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine tsum_congr fun x => ?_
      conv_lhs => rw [hdec x]
      rw [add_mul, mul_assoc]
    rw [e2] at e
    exact (ENNReal.eq_sub_of_add_eq (hGt y) (by rw [add_comm]; exact e)).le
  have hz := vanish h1 hπ _ hd (by simp [G_zero])
  have heq : ∀ x, m x = m 0 * G lam π x := fun x => by
    conv_lhs => rw [hdec x, hz x, add_zero]
  have hmr : m 0 * meanReturn lam π = 1 := by
    rw [← tsum_G, ← ENNReal.tsum_mul_left, ← hs]
    exact tsum_congr fun x => (heq x).symm
  refine ⟨hp, fun x => ?_⟩
  change G lam π x / meanReturn lam π = m x
  rw [heq x, ENNReal.eq_inv_of_mul_eq_one_left hmr, mul_comm, ENNReal.div_eq_inv_mul, mul_comm]

end Stat

/-- Under positive recurrence the cycle formula is an invariant probability. -/
theorem statLaw_invariant {n : ℕ} {lam : Fin n → Fin n → ℝ} {π : QMat n → Sched n}
    (hp : PosRec lam π) (h0 : ∀ i j, 0 ≤ lam i j) (h1 : ∀ i j, lam i j ≤ 1) :
    ∑' x, statLaw lam π x = 1 ∧
      ∀ y, ∑' x, statLaw lam π x * trans lam π x y = statLaw lam π y := by
  have e : ∀ x, statLaw lam π x = (meanReturn lam π)⁻¹ * Stat.G lam π x := fun x =>
    ENNReal.div_eq_inv_mul
  have hne : meanReturn lam π ≠ 0 := by
    intro h
    rw [← Stat.tsum_G] at h
    have := ENNReal.tsum_eq_zero.1 h 0
    simp [Stat.G_zero] at this
  constructor
  · simp_rw [e, ENNReal.tsum_mul_left, Stat.tsum_G]
    exact ENNReal.inv_mul_cancel hne hp
  · intro y
    simp_rw [e, mul_assoc, ENNReal.tsum_mul_left, Stat.G_inv h0 h1 hp]

end Switch
