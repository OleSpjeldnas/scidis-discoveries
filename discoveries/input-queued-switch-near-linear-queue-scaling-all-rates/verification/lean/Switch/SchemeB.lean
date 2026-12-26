import Switch.SchemeA
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # Degrees, sizes and numerical bounds for the batching scheme -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Switch
namespace SchemePf

variable {n : ℕ} {lam : Fin n → Fin n → ℝ}

/-! ## Degrees as sums over the entries at a port -/

/-- The `p`-th pair at the port `v`. -/
def ent : Port n → Fin n → Fin n × Fin n
  | .inl i, p => (i, p)
  | .inr j, p => (p, j)

lemma deg_eq (q : QMat n) (v : Port n) : deg q v = ∑ p, q (ent v p).1 (ent v p).2 := by
  cases v <;> rfl

lemma degR_eq (Q : Fin n → Fin n → ℝ) (v : Port n) : degR Q v = ∑ p, Q (ent v p).1 (ent v p).2 := by
  cases v <;> rfl

lemma ent_inj (v : Port n) : Function.Injective (ent v) := by
  cases v <;> intro p q h <;> simpa [ent] using h

lemma total_eq (q : QMat n) : total q = ∑ i, deg q (.inl i) := rfl

lemma wt_eq (Q : Fin n → Fin n → ℝ) : wt Q = ∑ i, degR Q (.inl i) := rfl

variable {D : ClassData lam} {La : ℝ} {τ : ℕ} {L : Levels La D.kap τ} {N : Targets D L}

open Classical in
/-- indicator of a failure -/
noncomputable def fail (N : Targets D L) (j b : ℕ) (ω : Om n) : ℝ :=
  if (N.sel j (b * L.t j) ω).2 then 0 else 1

lemma fail_nonneg (N : Targets D L) (j b ω) : 0 ≤ fail N j b ω := by
  unfold fail; split_ifs <;> norm_num

lemma fail_sq (N : Targets D L) (j b ω) : fail N j b ω ^ 2 = fail N j b ω := by
  unfold fail; split_ifs <;> norm_num

lemma deg_x (sf : SelFacts N) (j b ω v) :
    (deg (x N j b ω) v : ℝ) = N.f j v * (1 - fail N j b ω) := by
  unfold fail
  split_ifs with h
  · rw [x, sf.xs_ok j _ ω h v]; ring
  · rw [x, sf.xs_fail j _ ω h, deg_eq]; simp

lemma deg_x_le (sf : SelFacts N) (j b ω v) : deg (x N j b ω) v ≤ N.f j v := by
  have h := deg_x sf j b ω v
  have h1 := fail_nonneg N j b ω
  have h2 : (0:ℝ) ≤ N.f j v := Nat.cast_nonneg _
  have : (deg (x N j b ω) v : ℝ) ≤ N.f j v := by rw [h]; nlinarith
  exact_mod_cast this

/-- weight of the failures below a `j`-block -/
noncomputable def Th (N : Targets D L) (v : Port n) (J k b : ℕ) (ω : Om n) : ℝ :=
  ∑ j ∈ Finset.range J, ∑ b' ∈ Finset.Ico (b * 2 ^ (k - j)) ((b + 1) * 2 ^ (k - j)),
    (N.f j v : ℝ) * fail N j b' ω

lemma sum_deg_x (sf : SelFacts N) (v : Port n) (J k b : ℕ) (ω : Om n) :
    ∑ j ∈ Finset.range J, ∑ b' ∈ Finset.Ico (b * 2 ^ (k - j)) ((b + 1) * 2 ^ (k - j)),
      (deg (x N j b' ω) v : ℝ) =
      ∑ j ∈ Finset.range J, (2:ℝ) ^ (k - j) * N.f j v - Th N v J k b ω := by
  unfold Th
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [deg_x sf, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico]
  have : (b + 1) * 2 ^ (k - j) - b * 2 ^ (k - j) = 2 ^ (k - j) := by
    rw [add_mul, one_mul, Nat.add_sub_cancel_left]
  rw [this]; simp

lemma F_sum (sf : SelFacts N) (v : Port n) (j : ℕ) (hj : j < L.m) :
    ∑ i ∈ Finset.range (j + 1), (2:ℝ) ^ (j - i) * N.f i v = N.F j v := by
  induction j with
  | zero => simp [Targets.f]
  | succ j ih =>
    have h : (2 * N.F j v + N.f (j + 1) v : ℝ) = N.F (j + 1) v := by exact_mod_cast sf.F_step j hj v
    rw [Finset.sum_range_succ, ← h, ← ih (by omega), Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), pow_succ]; ring
    · simp

lemma F_sum' (sf : SelFacts N) (v : Port n) :
    ∑ i ∈ Finset.range L.m, (2:ℝ) ^ (L.m - i) * N.f i v = 2 * N.F (L.m - 1) v := by
  obtain ⟨k, hk⟩ : ∃ k, L.m = k + 1 := ⟨L.m - 1, by have := L.hm; omega⟩
  rw [hk, Nat.add_sub_cancel, ← F_sum sf v k (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), pow_succ]; ring

lemma deg_leftover (sf : SelFacts N) (b ω v) :
    (deg (leftover D.mask τ L.h L.m (x N) b ω) v : ℝ) =
      deg (Ar D.mask (b * L.t L.m) ((b + 1) * L.t L.m) ω) v - 2 * N.F (L.m - 1) v +
        Th N v L.m L.m b ω := by
  have h1 := sum_deg_x sf v L.m L.m b ω
  rw [F_sum' sf] at h1
  have h2 : deg (Ar D.mask (b * L.t L.m) ((b + 1) * L.t L.m) ω) v =
      deg (leftover D.mask τ L.h L.m (x N) b ω) v +
      ∑ j ∈ Finset.range L.m, ∑ b' ∈ Finset.Ico (b * 2 ^ (L.m - j)) ((b + 1) * 2 ^ (L.m - j)),
        deg (x N j b' ω) v := by
    simp only [deg_eq, ← leftover_add sf, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have h3 : (deg (Ar D.mask (b * L.t L.m) ((b + 1) * L.t L.m) ω) v : ℝ) =
      deg (leftover D.mask τ L.h L.m (x N) b ω) v +
      ∑ j ∈ Finset.range L.m, ∑ b' ∈ Finset.Ico (b * 2 ^ (L.m - j)) ((b + 1) * 2 ^ (L.m - j)),
        (deg (x N j b' ω) v : ℝ) := by exact_mod_cast h2
  linarith

lemma deg_X (sf : SelFacts N) (j b ω v) (hj : j < L.m) :
    (deg (X N j b ω) v : ℝ) = N.F j v - Th N v (j + 1) j b ω := by
  have h1 := sum_deg_x sf v (j + 1) j b ω
  rw [F_sum sf v j hj] at h1
  rw [← h1]
  have h2 : deg (X N j b ω) v =
      ∑ i ∈ Finset.range (j + 1), ∑ b' ∈ Finset.Ico (b * 2 ^ (j - i)) ((b + 1) * 2 ^ (j - i)),
        deg (x N i b' ω) v := by
    simp only [deg_eq, X_eq_sum sf]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  exact_mod_cast h2

lemma deg_uncollected (sf : SelFacts N) (s ω v) :
    (deg (Ar D.mask 0 s ω) v : ℝ) - deg (collected D.mask τ L.h L.m (x N) s ω) v =
      ∑ j ∈ Finset.range L.m, (if s / L.t j % 2 = 1 then
        ((deg (Ar D.mask ((s / L.t j - 1) * L.t j) ((s / L.t j - 1 + 1) * L.t j) ω) v : ℝ) -
          deg (X N j (s / L.t j - 1) ω) v) else 0) +
      deg (Ar D.mask (s / L.t 0 * L.t 0) s ω) v := by
  simp only [deg_eq]
  push_cast
  rw [← Finset.sum_sub_distrib]
  simp only [uncollected sf, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Finset.sum_sub_distrib]
  · simp

/-! ## Eligible slots -/

lemma card_filter_mod (p e c K : ℕ) (he : e ≤ p) :
    ((Finset.Ico (c * p) (c * p + K * p)).filter (fun r => r % p < e)).card = K * e := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : Finset.Ico (c * p) (c * p + (K + 1) * p) =
        Finset.Ico (c * p) (c * p + K * p) ∪ Finset.Ico (c * p + K * p) (c * p + (K + 1) * p) :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by nlinarith)).symm
    have h2 : (Finset.Ico (c * p + K * p) (c * p + (K + 1) * p)).filter (fun r => r % p < e) =
        Finset.Ico ((c + K) * p) ((c + K) * p + e) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ico]
      have e1 : c * p + K * p = (c + K) * p := by ring
      have e2 : c * p + (K + 1) * p = (c + K) * p + p := by ring
      rw [e1, e2]
      constructor
      · rintro ⟨⟨ha, hb⟩, hc⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
        rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)] at hc
        omega
      · rintro ⟨ha, hb⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
        rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
        omega
    rw [h1, Finset.filter_union, Finset.card_union_of_disjoint, ih, h2]
    · simp; ring
    · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma e_le (L : Levels La D.kap τ) (j : ℕ) : L.e j ≤ 2 ^ L.h * τ := Nat.sub_le _ _

lemma t_eq (L : Levels La D.kap τ) (j : ℕ) : L.t j = 2 ^ j * (2 ^ L.h * τ) := by
  unfold Levels.t; rw [pow_add]; ring

lemma el_card (L : Levels La D.kap τ) (j b : ℕ) : (L.el j (b * L.t j)).card = L.a j := by
  unfold Levels.el Levels.a
  rw [t_eq, ← mul_assoc b]
  exact card_filter_mod _ _ _ _ (e_le L j)

lemma el'_card (L : Levels La D.kap τ) (j b : ℕ) : (L.el' j (b * L.t j)).card = L.a' j := by
  cases j with
  | zero => rfl
  | succ j =>
    change ((Finset.Ico (b * L.t (j + 1)) (b * L.t (j + 1) + L.t (j + 1))).filter
      (fun r => r % (2 ^ L.h * τ) < L.e j)).card = 2 * (2 ^ j * L.e j)
    rw [t_eq, ← mul_assoc b, card_filter_mod _ _ _ _ (e_le L j), pow_succ]; ring

lemma a_le_t (L : Levels La D.kap τ) (j : ℕ) : L.a j ≤ L.t j := by
  rw [t_eq]; exact Nat.mul_le_mul_left _ (e_le L j)

lemma a'_le_t (L : Levels La D.kap τ) (j : ℕ) : L.a' j ≤ L.t j := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => rw [t_succ]; exact Nat.mul_le_mul_left _ (a_le_t L j)

lemma t_le_a (L : Levels La D.kap τ) {j : ℕ} (hj : j < L.m) : L.t j ≤ L.a j + 15 * L.Dl j := by
  refine le_trans ?_ (Nat.add_le_add_left (L.gap j hj) _)
  rw [t_eq]; unfold Levels.a Levels.e
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

lemma a_last (L : Levels La D.kap τ) : L.a (L.m - 1) = L.t (L.m - 1) := by
  have := L.hm
  rw [t_eq]; unfold Levels.a Levels.e
  rw [Nat.sub_add_cancel this]; simp

lemma t_last (L : Levels La D.kap τ) : L.t L.m = 2 * L.t (L.m - 1) := by
  have := L.hm
  rw [← t_succ, Nat.sub_add_cancel this]

/-! ## Numerical bounds. `S = 2^(h+m)`. -/

lemma q_nonneg (hA : Adm lam) (D : ClassData lam) (v) : 0 ≤ degR D.Q v := by
  rw [degR_eq]
  refine Finset.sum_nonneg fun p _ => ?_
  unfold ClassData.Q masked
  split_ifs
  · exact hA.nonneg _ _
  · exact le_rfl

lemma q_dich (hA : Adm lam) (D : ClassData lam) (v) : degR D.Q v = 0 ∨ D.kap ≤ degR D.Q v := by
  have hQ : ∀ i j, 0 ≤ D.Q i j := by
    intro i j; unfold ClassData.Q masked; split_ifs
    · exact hA.nonneg _ _
    · exact le_rfl
  by_cases h : ({v} : Finset (Port n)) = cell D.part (D.part v)
  · left
    rw [degR_eq]
    refine Finset.sum_eq_zero fun p _ => ?_
    unfold ClassData.Q masked
    split_ifs with hm
    · exfalso
      have h1 := D.inside _ _ hm
      cases v with
      | inl i =>
        have : (Sum.inr p : Port n) ∈ cell D.part (D.part (.inl i)) := by
          simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1.symm
        rw [← h] at this; simp at this
      | inr j =>
        have : (Sum.inl p : Port n) ∈ cell D.part (D.part (.inr j)) := by
          simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1
        rw [← h] at this; simp at this
    · rfl
  · right
    refine (D.conn (D.part v) {v} (by simp [cell]) (by simp) h).trans ?_
    unfold cutw rect
    cases v with
    | inl i =>
      have h2 : ∀ i' j', ¬ ((Sum.inl i' : Port n) ∈ cell D.part (D.part (.inl i)) \ {.inl i} ∧
          (Sum.inr j' : Port n) ∈ cell D.part (D.part (.inl i)) \
            (cell D.part (D.part (.inl i)) \ {.inl i})) := by
        intro i' j'; simp
      simp only [h2, ite_false, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i (by
        intro i' _ hi'; exact Finset.sum_eq_zero fun j _ => by simp [hi']) (by simp)]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs
      · exact le_rfl
      · exact hQ _ _
    | inr j =>
      have h2 : ∀ i' j', ¬ ((Sum.inl i' : Port n) ∈ ({.inr j} : Finset (Port n)) ∧
          (Sum.inr j' : Port n) ∈ cell D.part (D.part (.inr j)) \ {.inr j}) := by
        intro i' j'; simp
      simp only [h2, ite_false, Finset.sum_const_zero, zero_add]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_eq_single j (by intro j' _ hj'; simp [hj']) (by simp)]
      split_ifs
      · exact le_rfl
      · exact hQ _ _

lemma t0_le (L : Levels La D.kap τ) : (L.t 0 : ℝ) ≤ 2 ^ (L.h + L.m) := by
  have : L.t 0 ≤ 2 ^ (L.h + L.m) := by
    unfold Levels.t; rw [add_zero, pow_add]; exact Nat.mul_le_mul_left _ L.tau_le
  exact_mod_cast this

lemma f_le' (sf : SelFacts N) (hA : Adm lam) {j : ℕ} (hj : j < L.m) (v) :
    (N.f j v : ℝ) ≤ (5 * L.Dl j + if j = 0 then 2 ^ (L.h + L.m) else 0) * degR D.Q v := by
  have hq := q_nonneg hA D v
  rcases Nat.eq_zero_or_pos j with rfl | h
  · refine (sf.f_zero v).trans (mul_le_mul_of_nonneg_right ?_ hq)
    have := t0_le L
    unfold Levels.t at this
    have h2 : (0:ℝ) ≤ L.Dl 0 := Nat.cast_nonneg _
    simp only [add_zero, ite_true] at this ⊢
    linarith
  · simpa [Nat.pos_iff_ne_zero.mp h] using sf.f_succ j h hj v

lemma f_le (sf : SelFacts N) (hA : Adm lam) {j : ℕ} (hj : j < L.m) (v) :
    (N.f j v : ℝ) ≤ 2 ^ (L.h + L.m) * degR D.Q v := by
  have hq := q_nonneg hA D v
  rcases Nat.eq_zero_or_pos j with rfl | h
  · refine (sf.f_zero v).trans (mul_le_mul_of_nonneg_right ?_ hq)
    exact t0_le L
  · refine (sf.f_succ j h hj v).trans (mul_le_mul_of_nonneg_right ?_ hq)
    have := L.Dl_small j hj
    have h3 : (0:ℝ) < 2 ^ (L.h + L.m) := by positivity
    linarith

lemma mean_gap (sf : SelFacts N) (hA : Adm lam) (v) :
    0 ≤ L.t L.m * degR D.Q v - 2 * N.F (L.m - 1) v ∧
    L.t L.m * degR D.Q v - 2 * N.F (L.m - 1) v ≤ 0.022 * (2 ^ (L.h + L.m) * degR D.Q v) := by
  have hm := L.hm
  have hq := q_nonneg hA D v
  have h1 := sf.F_lo (L.m - 1) (by omega) v
  have h2 := sf.F_hi (L.m - 1) (by omega) v
  have h3 := L.Dl_small (L.m - 1) (by omega)
  rw [a_last] at h1 h2
  rw [t_last]
  push_cast
  have h4 : (0:ℝ) ≤ L.Dl (L.m - 1) := Nat.cast_nonneg _
  have h5 := mul_nonneg h4 hq
  have h6 := mul_le_mul_of_nonneg_right h3 hq
  constructor <;> nlinarith

lemma t_sub_F (sf : SelFacts N) (hA : Adm lam) {j : ℕ} (hj : j < L.m) (v) :
    L.t j * degR D.Q v - N.F j v ≤ 16.1 * L.Dl j * degR D.Q v := by
  have hq := q_nonneg hA D v
  have h1 := sf.F_lo j hj v
  have h2 : (L.t j : ℝ) ≤ L.a j + 15 * L.Dl j := by exact_mod_cast t_le_a L hj
  have h3 := mul_le_mul_of_nonneg_right h2 hq
  nlinarith

lemma f_cap (sf : SelFacts N) (hA : Adm lam) (v) :
    ∑ j ∈ Finset.range L.m, (N.f j v : ℝ) / 2 ^ (L.h + j) ≤ τ * degR D.Q v := by
  have hq := q_nonneg hA D v
  have h0 : ∑ j ∈ Finset.range L.m, (N.f j v : ℝ) / 2 ^ (L.h + j) =
      (2 * N.F (L.m - 1) v) / 2 ^ (L.h + L.m) := by
    rw [← F_sum' sf, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_range.mp hj).le
    have : (2:ℝ) ^ (L.h + L.m) = 2 ^ (L.h + j) * 2 ^ (L.m - j) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  rw [h0, div_le_iff₀ (by positivity)]
  have h1 := (mean_gap sf hA v).1
  have h2 : (L.t L.m : ℝ) = 2 ^ (L.h + L.m) * τ := by unfold Levels.t; push_cast; ring
  rw [h2] at h1
  linarith

lemma transit (sf : SelFacts N) (hA : Adm lam) :
    ∑ j ∈ Finset.range L.m, ∑ i, (N.f j (.inl i) : ℝ) ≤ 2 * 2 ^ (L.h + L.m) * wt D.Q := by
  rw [Finset.sum_comm, wt_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hq := q_nonneg hA D (.inl i)
  refine (Finset.sum_le_sum fun j hj => f_le' sf hA (Finset.mem_range.mp hj) (.inl i)).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := L.Dl_sum
  have h2 : ∑ j ∈ Finset.range L.m, (if j = 0 then (2:ℝ) ^ (L.h + L.m) else 0) = 2 ^ (L.h + L.m) := by
    have := L.hm
    rw [Finset.sum_ite_eq' (Finset.range L.m) 0]; simp; omega
  rw [h2]
  have h3 : (0:ℝ) < 2 ^ (L.h + L.m) := by positivity
  linarith

end SchemePf
end Switch
