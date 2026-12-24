import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

namespace MRGridH1Sphere

open BigOperators

/-- Alternating sum of a labeling `x` of the complete bipartite graph `K_{m,ι}` along the closed walk that
visits rows `r 0, r 1, ..., r (k-1)` and uses column `c t` for the edge between rows `r t` and `r (t+1)`. -/
def cycleSum {m : ℕ} {ι V : Type*} [AddCommGroup V] (x : Fin m → ι → V) {k : ℕ}
    (r : Fin k → Fin m) (c : Fin k → ι) : V :=
  ∑ t : Fin k, (x (r t) (c t) - x (r (finRotate k t)) (c t))

/-- No zero-sum simple cycle (BDG arXiv:2509.15013, Prop. 7: MR (m,n,1,1,1) grid code condition). -/
def IsMR {m : ℕ} {ι V : Type*} [AddCommGroup V] (x : Fin m → ι → V) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (r : Fin k → Fin m) (c : Fin k → ι),
    Function.Injective r → Function.Injective c → cycleSum x r c ≠ 0

/-- Row weights of the three coordinate blocks. -/
def wt : Fin 3 → Fin 4 → ℤ := ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3]]

/-- Four-row labeling: column `(u, v)` gets `(w₀ᵢ u, w₁ᵢ v, w₂ᵢ (u + v))` in row `i`. -/
def lab4 (d : ℕ) (i : Fin 4) (p : (Fin d → ℤ) × (Fin d → ℤ)) :
    (Fin d → ℤ) × (Fin d → ℤ) × (Fin d → ℤ) :=
  (wt 0 i • p.1, wt 1 i • p.2, wt 2 i • (p.1 + p.2))

/-- `2u`, `2v` and `2(u+v)` lie on three fixed spheres (integer centres, so half-integer centres for u, v, u+v). -/
def OnSpheres (d : ℕ) (za zb zc : Fin d → ℤ) (ra rb rc : ℤ) (p : (Fin d → ℤ) × (Fin d → ℤ)) : Prop :=
  (∑ l, (2 * p.1 l - za l) ^ 2 = ra) ∧ (∑ l, (2 * p.2 l - zb l) ^ 2 = rb) ∧
    (∑ l, (2 * (p.1 l + p.2 l) - zc l) ^ 2 = rc)

/-! ### Helpers for `four_row_mr` -/

/-- For `k ≥ 2` the rotation has no fixed point. -/
lemma finRotate_ne_self {k : ℕ} (hk : 2 ≤ k) (t : Fin k) : finRotate k t ≠ t := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  intro h
  have h' := congrArg Fin.val h
  rw [coe_finRotate] at h'
  split_ifs at h' with hl
  · rw [hl] at h'
    simp at h'
  · omega

/-- Coefficient of the column `c t` in block `e` of the cycle sum. -/
def coef (e : Fin 3) {k : ℕ} (r : Fin k → Fin 4) (t : Fin k) : ℤ :=
  wt e (r t) - wt e (r (finRotate k t))

lemma sum_coef (e : Fin 3) {k : ℕ} (r : Fin k → Fin 4) : ∑ t, coef e r t = 0 := by
  unfold coef
  rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate k) (fun t => wt e (r t)), sub_self]

/-- Lemma A (sign-pattern form). Points `P t` with `2 P t - z` on a common sphere, a zero-sum
relation `∑ a t • P t = 0` with `∑ a t = 0` and `a t ≥ 0` for `t ≠ s`: every `t` with `a t > 0`
has `P t = P s`. -/
lemma sphere_eq {k d : ℕ} (P : Fin k → Fin d → ℤ) (z : Fin d → ℤ) (R : ℤ)
    (hP : ∀ t, ∑ l, (2 * P t l - z l) ^ 2 = R) (a : Fin k → ℤ) (ha : ∑ t, a t = 0)
    (haP : ∑ t, a t • P t = 0) (s : Fin k) (hs : ∀ t, t ≠ s → 0 ≤ a t)
    (t : Fin k) (hat : 0 < a t) : P t = P s := by
  set Y : Fin k → Fin d → ℤ := fun t l => 2 * P t l - z l with hY
  have hYR : ∀ t, ∑ l, Y t l ^ 2 = R := hP
  have hlin : ∀ l, ∑ t, a t * Y t l = 0 := by
    intro l
    have h1 : ∑ t, a t * P t l = 0 := by
      have := congrFun haP l
      simpa [Finset.sum_apply] using this
    calc ∑ t, a t * Y t l = 2 * ∑ t, a t * P t l - (∑ t, a t) * z l := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          simp only [hY]; ring
      _ = 0 := by rw [h1, ha]; ring
  have key : ∑ t, a t * ∑ l, (Y t l - Y s l) ^ 2 = 0 := by
    have e : ∀ t, a t * ∑ l, (Y t l - Y s l) ^ 2 =
        a t * R - 2 * ∑ l, (a t * Y t l) * Y s l + a t * ∑ l, Y s l ^ 2 := by
      intro t
      rw [← hYR t, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring
    rw [Finset.sum_congr rfl (fun t _ => e t), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ha, ← Finset.sum_mul, ha, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, hlin]
    simp
  have hnn : ∀ t ∈ (Finset.univ : Finset (Fin k)), 0 ≤ a t * ∑ l, (Y t l - Y s l) ^ 2 := by
    intro t _
    by_cases hts : t = s
    · subst hts; simp
    · exact mul_nonneg (hs t hts) (Finset.sum_nonneg (fun l _ => sq_nonneg _))
  have ht0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp key t (Finset.mem_univ t)
  have hsum0 : ∑ l, (Y t l - Y s l) ^ 2 = 0 := by
    rcases mul_eq_zero.mp ht0 with h | h
    · exact absurd h hat.ne'
    · exact h
  have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (Y t l - Y s l))).mp hsum0
  funext l
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (hl l (Finset.mem_univ l))
  simp only [hY] at this
  linarith

/-- Exactly one entry of the minority sign (strictly). -/
def Strict {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ s, (∀ t, t ≠ s → 0 < a t) ∨ (∀ t, t ≠ s → a t < 0)

instance {k : ℕ} (a : Fin k → ℤ) : Decidable (Strict a) := by unfold Strict; infer_instance

/-- At most one negative entry and some positive entry besides it. -/
def Pat {k : ℕ} (a : Fin k → ℤ) : Prop :=
  ∃ s, (∀ t, t ≠ s → 0 ≤ a t) ∧ ∃ t, t ≠ s ∧ 0 < a t

instance {k : ℕ} (a : Fin k → ℤ) : Decidable (Pat a) := by unfold Pat; infer_instance

/-- `Pat` for `a` or for `-a`. -/
def PE {k : ℕ} (a : Fin k → ℤ) : Prop := Pat a ∨ Pat (fun t => -a t)

instance {k : ℕ} (a : Fin k → ℤ) : Decidable (PE a) := by unfold PE; infer_instance

lemma neg_rel {k d : ℕ} (P : Fin k → Fin d → ℤ) (a : Fin k → ℤ) (ha : ∑ t, a t = 0)
    (haP : ∑ t, a t • P t = 0) : ∑ t, (-a t) = 0 ∧ ∑ t, (-a t) • P t = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_neg_distrib, ha, neg_zero]
  · simp only [neg_smul, Finset.sum_neg_distrib, haP, neg_zero]

lemma all_eq_of_strict {k d : ℕ} (P : Fin k → Fin d → ℤ) (z : Fin d → ℤ) (R : ℤ)
    (hP : ∀ t, ∑ l, (2 * P t l - z l) ^ 2 = R) (a : Fin k → ℤ) (ha : ∑ t, a t = 0)
    (haP : ∑ t, a t • P t = 0) (h : Strict a) : ∃ s, ∀ t, P t = P s := by
  obtain ⟨s, h | h⟩ := h
  · refine ⟨s, fun t => ?_⟩
    by_cases hts : t = s
    · rw [hts]
    · exact sphere_eq P z R hP a ha haP s (fun t' h' => (h t' h').le) t (h t hts)
  · obtain ⟨ha', haP'⟩ := neg_rel P a ha haP
    refine ⟨s, fun t => ?_⟩
    by_cases hts : t = s
    · rw [hts]
    · exact sphere_eq P z R hP (fun t => -a t) ha' haP' s
        (fun t' h' => neg_nonneg.mpr (h t' h').le) t (neg_pos.mpr (h t hts))

lemma pair_of_pe {k d : ℕ} (P : Fin k → Fin d → ℤ) (z : Fin d → ℤ) (R : ℤ)
    (hP : ∀ t, ∑ l, (2 * P t l - z l) ^ 2 = R) (a : Fin k → ℤ) (ha : ∑ t, a t = 0)
    (haP : ∑ t, a t • P t = 0) (h : PE a) : ∃ s t, t ≠ s ∧ P t = P s := by
  rcases h with ⟨s, hs, t, hts, hat⟩ | ⟨s, hs, t, hts, hat⟩
  · exact ⟨s, t, hts, sphere_eq P z R hP a ha haP s hs t hat⟩
  · obtain ⟨ha', haP'⟩ := neg_rel P a ha haP
    exact ⟨s, t, hts, sphere_eq P z R hP (fun t => -a t) ha' haP' s hs t hat⟩

/-- Eliminate the entry at index `0` from two relations. -/
def comb (α β : Fin 4 → ℤ) (t : Fin 4) : ℤ := β 0 * α t - α 0 * β t

lemma comb_sum (α β : Fin 4 → ℤ) (hα : ∑ t, α t = 0) (hβ : ∑ t, β t = 0) :
    ∑ t, comb α β t = 0 := by
  simp only [comb, Finset.sum_sub_distrib, ← Finset.mul_sum, hα, hβ, mul_zero, sub_zero]

lemma comb_smul {d : ℕ} (α β : Fin 4 → ℤ) (P : Fin 4 → Fin d → ℤ) (hα : ∑ t, α t • P t = 0)
    (hβ : ∑ t, β t • P t = 0) : ∑ t, comb α β t • P t = 0 := by
  simp only [comb, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hα, hβ,
    smul_zero, sub_zero]

/-- Coefficients written with `t + 1` (kernel-friendly). -/
def cf {n : ℕ} (e : Fin 3) (r : Fin (n + 1) → Fin 4) (t : Fin (n + 1)) : ℤ :=
  wt e (r t) - wt e (r (t + 1))

lemma coef_eq_cf {n : ℕ} (e : Fin 3) (r : Fin (n + 1) → Fin 4) : coef e r = cf e r := by
  funext t
  simp [coef, cf]

lemma cert2 : ∀ a b : Fin 4, a ≠ b →
    Strict (cf 0 ![a, b]) ∧ Strict (cf 1 ![a, b]) := by
  decide

lemma cert3 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    Strict (cf 0 ![a, b, c]) ∧ Strict (cf 1 ![a, b, c]) := by
  decide

/-- The three classes of Hamiltonian row orders. -/
def Good4 (f : Fin 3 → Fin 4 → ℤ) : Prop :=
  (Strict (f 2) ∧ PE (comb (f 0) (f 1))) ∨ (Strict (f 0) ∧ PE (comb (f 1) (f 2))) ∨
    (Strict (f 1) ∧ PE (comb (f 0) (f 2)))

instance (f : Fin 3 → Fin 4 → ℤ) : Decidable (Good4 f) := by unfold Good4; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
lemma cert4 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Good4 (fun e => cf e ![a, b, c, d]) := by
  decide

/-- Cycles of length `2` or `3`: blocks `0` and `1` each force all points equal. -/
lemma core_small {k d : ℕ} (hk : 2 ≤ k) (r : Fin k → Fin 4)
    (u v : Fin k → Fin d → ℤ) (za zb : Fin d → ℤ) (ra rb : ℤ)
    (hu : ∀ t, ∑ l, (2 * u t l - za l) ^ 2 = ra) (hv : ∀ t, ∑ l, (2 * v t l - zb l) ^ 2 = rb)
    (hcol : ∀ s t, u t = u s → v t = v s → t = s)
    (E0 : ∑ t, coef 0 r t • u t = 0) (E1 : ∑ t, coef 1 r t • v t = 0)
    (h0 : Strict (coef 0 r)) (h1 : Strict (coef 1 r)) : False := by
  obtain ⟨s, hs⟩ := all_eq_of_strict u za ra hu _ (sum_coef 0 r) E0 h0
  obtain ⟨s', hs'⟩ := all_eq_of_strict v zb rb hv _ (sum_coef 1 r) E1 h1
  have h01 := hcol ⟨0, by omega⟩ ⟨1, by omega⟩ ((hs _).trans (hs _).symm) ((hs' _).trans (hs' _).symm)
  simp [Fin.ext_iff] at h01

lemma core4 {d : ℕ} (r : Fin 4 → Fin 4)
    (u v : Fin 4 → Fin d → ℤ) (za zb zc : Fin d → ℤ) (ra rb rc : ℤ)
    (hu : ∀ t, ∑ l, (2 * u t l - za l) ^ 2 = ra) (hv : ∀ t, ∑ l, (2 * v t l - zb l) ^ 2 = rb)
    (hw : ∀ t, ∑ l, (2 * (u + v) t l - zc l) ^ 2 = rc)
    (hcol : ∀ s t, u t = u s → v t = v s → t = s)
    (E0 : ∑ t, coef 0 r t • u t = 0) (E1 : ∑ t, coef 1 r t • v t = 0)
    (E2 : ∑ t, coef 2 r t • (u + v) t = 0) (hg : Good4 (fun e => coef e r)) : False := by
  rcases hg with ⟨h2, hp⟩ | ⟨h0, hp⟩ | ⟨h1, hp⟩
  · -- class σ₂: all `u + v` equal
    obtain ⟨s, hs⟩ := all_eq_of_strict (u + v) zc rc hw _ (sum_coef 2 r) E2 h2
    have hvt : ∀ t, v t = (u + v) s - u t := by
      intro t; rw [← hs t]; simp
    have E1' : ∑ t, coef 1 r t • u t = 0 := by
      have : ∑ t, coef 1 r t • v t = - ∑ t, coef 1 r t • u t := by
        simp only [hvt, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_coef, zero_smul,
          zero_sub]
      rw [this] at E1
      exact neg_eq_zero.mp E1
    obtain ⟨s', t', hne, heq⟩ := pair_of_pe u za ra hu _
      (comb_sum _ _ (sum_coef 0 r) (sum_coef 1 r)) (comb_smul _ _ u E0 E1') hp
    exact hne (hcol s' t' heq (by rw [hvt t', hvt s', heq]))
  · -- class σ₀: all `u` equal
    obtain ⟨s, hs⟩ := all_eq_of_strict u za ra hu _ (sum_coef 0 r) E0 h0
    have E2' : ∑ t, coef 2 r t • v t = 0 := by
      have : ∑ t, coef 2 r t • (u + v) t = ∑ t, coef 2 r t • v t := by
        simp only [Pi.add_apply, hs, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
          sum_coef, zero_smul, zero_add]
      rw [← this]; exact E2
    obtain ⟨s', t', hne, heq⟩ := pair_of_pe v zb rb hv _
      (comb_sum _ _ (sum_coef 1 r) (sum_coef 2 r)) (comb_smul _ _ v E1 E2') hp
    exact hne (hcol s' t' (by rw [hs t', hs s']) heq)
  · -- class σ₁: all `v` equal
    obtain ⟨s, hs⟩ := all_eq_of_strict v zb rb hv _ (sum_coef 1 r) E1 h1
    have E2' : ∑ t, coef 2 r t • u t = 0 := by
      have : ∑ t, coef 2 r t • (u + v) t = ∑ t, coef 2 r t • u t := by
        simp only [Pi.add_apply, hs, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
          sum_coef, zero_smul, add_zero]
      rw [← this]; exact E2
    obtain ⟨s', t', hne, heq⟩ := pair_of_pe u za ra hu _
      (comb_sum _ _ (sum_coef 0 r) (sum_coef 2 r)) (comb_smul _ _ u E0 E2') hp
    exact hne (hcol s' t' heq (by rw [hs t', hs s']))

lemma core {k d : ℕ} (hk : 2 ≤ k) (hk4 : k ≤ 4) (r : Fin k → Fin 4) (hr : Function.Injective r)
    (u v : Fin k → Fin d → ℤ) (za zb zc : Fin d → ℤ) (ra rb rc : ℤ)
    (hu : ∀ t, ∑ l, (2 * u t l - za l) ^ 2 = ra) (hv : ∀ t, ∑ l, (2 * v t l - zb l) ^ 2 = rb)
    (hw : ∀ t, ∑ l, (2 * (u + v) t l - zc l) ^ 2 = rc)
    (hcol : ∀ s t, u t = u s → v t = v s → t = s)
    (E0 : ∑ t, coef 0 r t • u t = 0) (E1 : ∑ t, coef 1 r t • v t = 0)
    (E2 : ∑ t, coef 2 r t • (u + v) t = 0) : False := by
  interval_cases k
  · have hr' : ![r 0, r 1] = r := by funext i; fin_cases i <;> rfl
    obtain ⟨h0, h1⟩ := cert2 (r 0) (r 1) (hr.ne (by decide))
    simp only [hr', ← coef_eq_cf] at h0 h1
    exact core_small hk r u v za zb ra rb hu hv hcol E0 E1 h0 h1
  · have hr' : ![r 0, r 1, r 2] = r := by funext i; fin_cases i <;> rfl
    obtain ⟨h0, h1⟩ := cert3 (r 0) (r 1) (r 2) (hr.ne (by decide)) (hr.ne (by decide))
      (hr.ne (by decide))
    simp only [hr', ← coef_eq_cf] at h0 h1
    exact core_small hk r u v za zb ra rb hu hv hcol E0 E1 h0 h1
  · have hr' : ![r 0, r 1, r 2, r 3] = r := by funext i; fin_cases i <;> rfl
    have hg := cert4 (r 0) (r 1) (r 2) (r 3) (hr.ne (by decide)) (hr.ne (by decide))
      (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide))
    rw [hr'] at hg
    simp only [← coef_eq_cf] at hg
    exact core4 r u v za zb zc ra rb rc hu hv hw hcol E0 E1 E2 hg

lemma cyc_components {d k : ℕ} (r : Fin k → Fin 4) (q : Fin k → (Fin d → ℤ) × (Fin d → ℤ)) :
    ∑ t, (lab4 d (r t) (q t) - lab4 d (r (finRotate k t)) (q t)) =
      (∑ t, coef 0 r t • (q t).1, ∑ t, coef 1 r t • (q t).2,
        ∑ t, coef 2 r t • ((q t).1 + (q t).2)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [Prod.fst_sum]; simp [lab4, coef, sub_smul]
  · rw [Prod.snd_sum, Prod.fst_sum]; simp [lab4, coef, sub_smul]
  · rw [Prod.snd_sum, Prod.snd_sum]
    simp only [lab4, coef, sub_smul, Prod.snd_sub]

/-- Core theorem: the four-row labeling has no zero-sum simple cycle on any set of columns lying on the spheres. -/
theorem four_row_mr (d : ℕ) (za zb zc : Fin d → ℤ) (ra rb rc : ℤ) :
    IsMR (fun (i : Fin 4) (p : {p : (Fin d → ℤ) × (Fin d → ℤ) // OnSpheres d za zb zc ra rb rc p}) =>
      lab4 d i p.1) := by
  intro k hk r c hr hc hsum
  have hk4 : k ≤ 4 := by simpa using Fintype.card_le_of_injective r hr
  have h3 := (cyc_components (d := d) r (fun t => (c t).1)).symm.trans hsum
  rw [Prod.mk_eq_zero, Prod.mk_eq_zero] at h3
  obtain ⟨E0, E1, E2⟩ := h3
  exact core hk hk4 r hr (fun t => (c t).1.1) (fun t => (c t).1.2) za zb zc ra rb rc
    (fun t => (c t).2.1) (fun t => (c t).2.2.1) (fun t => (c t).2.2.2)
    (fun s t h1 h2 => hc (Subtype.ext (Prod.ext h1 h2))) E0 E1 E2

/-- Extension by one private integer coordinate per extra row. -/
def extend {e : ℕ} {ι V : Type*} [AddCommGroup V] (x : Fin 4 → ι → V) (τ : ι → ℤ) (i : Fin (4 + e)) (j : ι) :
    V × (Fin e → ℤ) :=
  if h : (i : ℕ) < 4 then (x ⟨i, h⟩ j, 0) else (0, Pi.single (⟨(i : ℕ) - 4, by omega⟩ : Fin e) (τ j))

lemma extend_snd {e : ℕ} {ι V : Type*} [AddCommGroup V] (x : Fin 4 → ι → V) (τ : ι → ℤ)
    (i : Fin (4 + e)) (j : ι) (l : Fin e) :
    (extend x τ i j).2 l = if (i : ℕ) = (l : ℕ) + 4 then τ j else 0 := by
  unfold extend
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · simp only [Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  · simp only [Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega

theorem extend_mr {e : ℕ} {ι V : Type*} [AddCommGroup V] (x : Fin 4 → ι → V) (hx : IsMR x)
    (τ : ι → ℤ) (hτ : Function.Injective τ) : IsMR (extend (e := e) x τ) := by
  intro k hk r c hr hc hsum
  by_cases hall : ∀ t, ((r t : ℕ) < 4)
  · let r' : Fin k → Fin 4 := fun t => ⟨r t, hall t⟩
    have hr' : Function.Injective r' := by
      intro a b h
      apply hr
      apply Fin.ext
      have := congrArg Fin.val h
      exact this
    apply hx k hk r' c hr' hc
    have h1 := congrArg Prod.fst hsum
    unfold cycleSum at h1 ⊢
    rw [Prod.fst_sum] at h1
    simpa [extend, hall, r'] using h1
  · obtain ⟨t0, ht0⟩ : ∃ t, 4 ≤ (r t : ℕ) := by
      by_contra hne
      exact hall (fun t => by
        by_contra h
        exact hne ⟨t, by omega⟩)
    have hlt := (r t0).isLt
    let j : Fin e := ⟨(r t0 : ℕ) - 4, by omega⟩
    have hj : (j : ℕ) + 4 = r t0 := by simp only [j]; omega
    have h2 := congrFun (congrArg Prod.snd hsum) j
    unfold cycleSum at h2
    rw [Prod.snd_sum, Finset.sum_apply] at h2
    simp only [Prod.snd_sub, Pi.sub_apply, extend_snd, hj, Finset.sum_sub_distrib,
      Prod.snd_zero, Pi.zero_apply] at h2
    set t1 := (finRotate k).symm t0 with ht1
    have hrot : finRotate k t1 = t0 := by rw [ht1]; exact (finRotate k).apply_symm_apply t0
    have hA : ∑ t, (if (r t : ℕ) = r t0 then τ (c t) else 0) = τ (c t0) := by
      rw [Finset.sum_eq_single t0]
      · simp
      · intro b _ hb
        refine ite_eq_right_iff.mpr (fun h => absurd (hr (Fin.ext h)) hb)
      · simp
    have hB : ∑ t, (if (r (finRotate k t) : ℕ) = r t0 then τ (c t) else 0) = τ (c t1) := by
      rw [Finset.sum_eq_single t1]
      · simp [hrot]
      · intro b _ hb
        refine ite_eq_right_iff.mpr (fun h => absurd ?_ hb)
        have := hr (Fin.ext h)
        rw [← hrot] at this
        exact (finRotate k).injective this
      · simp
    rw [hA, hB, sub_eq_zero] at h2
    have h01 := hc (hτ h2)
    rw [← h01] at hrot
    exact finRotate_ne_self hk t0 hrot

/-- Injective additive maps preserve the MR property. -/
theorem map_mr {m : ℕ} {ι V W : Type*} [AddCommGroup V] [AddCommGroup W] (x : Fin m → ι → V) (hx : IsMR x)
    (φ : V →+ W) (hφ : Function.Injective φ) : IsMR (fun i j => φ (x i j)) := by
  intro k hk r c hr hc hsum
  apply hx k hk r c hr hc
  apply hφ
  rw [map_zero]
  unfold cycleSum at hsum ⊢
  rw [map_sum]
  simpa [map_sub] using hsum

/-- Mixed-radix encoding of an integer vector: coordinate `l` has place value `∏_{l' < l} Lv l'`. -/
def encode {D : ℕ} (Lv : Fin D → ℕ) (z : Fin D → ℤ) : ℤ :=
  ∑ l : Fin D, z l * ∏ l' ∈ Finset.univ.filter (fun l' : Fin D => l' < l), (Lv l' : ℤ)

lemma encode_sub {D : ℕ} (Lv : Fin D → ℕ) (a b : Fin D → ℤ) :
    encode Lv (a - b) = encode Lv a - encode Lv b := by
  simp [encode, sub_mul, Finset.sum_sub_distrib]

lemma encode_sum {D k : ℕ} (Lv : Fin D → ℕ) (f : Fin k → Fin D → ℤ) :
    encode Lv (∑ t, f t) = ∑ t, encode Lv (f t) := by
  simp only [encode, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma encode_castSucc {n : ℕ} (Lv : Fin (n + 1) → ℕ) (z : Fin (n + 1) → ℤ) :
    encode Lv z = encode (fun l => Lv l.castSucc) (fun l => z l.castSucc) +
      z (Fin.last n) * ∏ l : Fin n, (Lv l.castSucc : ℤ) := by
  unfold encode
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun l _ => ?_)
    congr 1
    rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]
    simp [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last l).le]
  · congr 1
    rw [Finset.prod_filter, Fin.prod_univ_castSucc]
    simp [Fin.castSucc_lt_last]

/-- Mixed-radix bound and uniqueness. -/
lemma encode_bound : ∀ {D : ℕ} (Lv : Fin D → ℕ) (z : Fin D → ℤ), (∀ l, |z l| < Lv l) →
    |encode Lv z| < ∏ l, (Lv l : ℤ) ∧ (encode Lv z = 0 → z = 0)
  | 0, Lv, z, _ => by
    refine ⟨by simp [encode], fun _ => funext (fun l => l.elim0)⟩
  | n + 1, Lv, z, hz => by
    obtain ⟨h1, h2⟩ := encode_bound (fun l => Lv l.castSucc) (fun l => z l.castSucc)
      (fun l => hz _)
    rw [encode_castSucc, Fin.prod_univ_castSucc]
    set E := encode (fun l => Lv l.castSucc) (fun l => z l.castSucc)
    set P := ∏ l : Fin n, (Lv l.castSucc : ℤ)
    have hP : 0 < P := lt_of_le_of_lt (abs_nonneg _) h1
    have hzl := hz (Fin.last n)
    have hE1 : |E| ≤ P - 1 := by linarith [Int.lt_iff_add_one_le.mp h1]
    have hz1 : |z (Fin.last n)| ≤ (Lv (Fin.last n) : ℤ) - 1 := by
      linarith [Int.lt_iff_add_one_le.mp hzl]
    constructor
    · calc |E + z (Fin.last n) * P| ≤ |E| + |z (Fin.last n) * P| := abs_add_le _ _
        _ = |E| + |z (Fin.last n)| * P := by rw [abs_mul, abs_of_pos hP]
        _ ≤ (P - 1) + ((Lv (Fin.last n) : ℤ) - 1) * P := by nlinarith
        _ < P * (Lv (Fin.last n) : ℤ) := by nlinarith
    · intro h0
      have hzl0 : z (Fin.last n) = 0 := by
        by_contra hne
        have h1' : 1 ≤ |z (Fin.last n)| := Int.one_le_abs hne
        have h3 : P ≤ |z (Fin.last n) * P| := by
          rw [abs_mul, abs_of_pos hP]; nlinarith
        have h4 : |z (Fin.last n) * P| = |E| := by
          rw [show z (Fin.last n) * P = -E by linarith, abs_neg]
        linarith
      have hE0 : E = 0 := by rw [hzl0, zero_mul, add_zero] at h0; exact h0
      have h5 := h2 hE0
      funext l
      refine Fin.lastCases ?_ (fun i => ?_) l
      · exact hzl0
      · exact congrFun h5 i

/-- Reduction of the mixed-radix encoding modulo a large prime preserves the MR property. -/
theorem encode_mr {m D : ℕ} {ι : Type*} (x : Fin m → ι → Fin D → ℤ) (hx : IsMR x)
    (Lv : Fin D → ℕ) (hM : ∀ i j l, 2 * (m : ℤ) * |x i j l| < (Lv l : ℤ))
    (p : ℕ) [Fact p.Prime] (hp : ∏ l, Lv l ≤ p) :
    IsMR (fun i j => ((encode Lv (x i j) : ℤ) : ZMod p)) := by
  intro k hk r c hr hc hsum
  have hkm : k ≤ m := by simpa using Fintype.card_le_of_injective r hr
  have hs0 : cycleSum x r c ≠ 0 := hx k hk r c hr hc
  have hcast : cycleSum (fun i j => ((encode Lv (x i j) : ℤ) : ZMod p)) r c =
      ((encode Lv (cycleSum x r c) : ℤ) : ZMod p) := by
    unfold cycleSum
    rw [encode_sum]
    push_cast
    simp [encode_sub]
  have hbd : ∀ l, |cycleSum x r c l| < Lv l := by
    intro l
    have hterm : ∀ t, 2 * (m : ℤ) * |x (r t) (c t) l - x (r (finRotate k t)) (c t) l| ≤
        2 * ((Lv l : ℤ) - 1) := by
      intro t
      have h1 := Int.lt_iff_add_one_le.mp (hM (r t) (c t) l)
      have h2 := Int.lt_iff_add_one_le.mp (hM (r (finRotate k t)) (c t) l)
      have h3 := abs_sub (x (r t) (c t) l) (x (r (finRotate k t)) (c t) l)
      have hm0 : (0 : ℤ) ≤ 2 * m := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 hm0]
    have hsl : cycleSum x r c l = ∑ t, (x (r t) (c t) l - x (r (finRotate k t)) (c t) l) := by
      unfold cycleSum; rw [Finset.sum_apply]; rfl
    have hL : (1 : ℤ) ≤ Lv l := by
      have := hM (r ⟨0, by omega⟩) (c ⟨0, by omega⟩) l
      have : (0 : ℤ) ≤ 2 * (m : ℤ) * |x (r ⟨0, by omega⟩) (c ⟨0, by omega⟩) l| := by positivity
      omega
    have hA : 2 * (m : ℤ) * |cycleSum x r c l| ≤ 2 * (k : ℤ) * ((Lv l : ℤ) - 1) := by
      rw [hsl]
      calc 2 * (m : ℤ) * |∑ t, (x (r t) (c t) l - x (r (finRotate k t)) (c t) l)|
          ≤ 2 * (m : ℤ) * ∑ t, |x (r t) (c t) l - x (r (finRotate k t)) (c t) l| := by
            apply mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ t, 2 * (m : ℤ) * |x (r t) (c t) l - x (r (finRotate k t)) (c t) l| := by
            rw [Finset.mul_sum]
        _ ≤ ∑ _t : Fin k, 2 * ((Lv l : ℤ) - 1) := Finset.sum_le_sum (fun t _ => hterm t)
        _ = 2 * (k : ℤ) * ((Lv l : ℤ) - 1) := by
            simp [Finset.sum_const, Finset.card_univ]; ring
    have hkm' : (k : ℤ) ≤ m := by exact_mod_cast hkm
    have hm1 : (1 : ℤ) ≤ m := by omega
    have hB : (m : ℤ) * |cycleSum x r c l| ≤ m * ((Lv l : ℤ) - 1) := by nlinarith
    have hC : |cycleSum x r c l| ≤ (Lv l : ℤ) - 1 := le_of_mul_le_mul_left hB (by omega)
    omega
  obtain ⟨hb1, hb2⟩ := encode_bound Lv (cycleSum x r c) hbd
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hsum
  have hpz : ∏ l, (Lv l : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  exact hs0 (hb2 (Int.eq_zero_of_abs_lt_dvd hsum (lt_of_lt_of_le hb1 hpz)))

end MRGridH1Sphere
