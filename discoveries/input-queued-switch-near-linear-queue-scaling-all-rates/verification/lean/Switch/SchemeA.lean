import Switch.SchemeDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Chebyshev

/-! # Deterministic part of the batching scheme -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Switch
namespace SchemePf

/-! ## Dyadic bookkeeping for abstract sequences -/

lemma sum_Ico_double (g : ℕ → ℕ) (b k : ℕ) :
    ∑ r ∈ Finset.Ico (b * (2 * k)) ((b + 1) * (2 * k)), g r =
      ∑ r ∈ Finset.Ico (2 * b * k) ((2 * b + 1) * k), g r +
      ∑ r ∈ Finset.Ico ((2 * b + 1) * k) ((2 * b + 1 + 1) * k), g r := by
  rw [Finset.sum_Ico_consecutive _ (by nlinarith) (by nlinarith)]
  congr 2 <;> ring

lemma gen_block' (x X : ℕ → ℕ → ℕ) (j : ℕ)
    (hj : ∀ b, X j b = ∑ i ∈ Finset.range (j + 1),
      ∑ b' ∈ Finset.Ico (b * 2 ^ (j - i)) ((b + 1) * 2 ^ (j - i)), x i b') (b : ℕ) :
    ∑ i ∈ Finset.range (j + 1),
      ∑ b' ∈ Finset.Ico (b * 2 ^ (j + 1 - i)) ((b + 1) * 2 ^ (j + 1 - i)), x i b' =
      X j (2 * b) + X j (2 * b + 1) := by
  rw [hj, hj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.succ_sub hi', pow_succ', sum_Ico_double]

lemma gen_block (x X : ℕ → ℕ → ℕ) (h0 : ∀ b, X 0 b = x 0 b)
    (hs : ∀ j b, X (j + 1) b = x (j + 1) b + (X j (2 * b) + X j (2 * b + 1))) (j : ℕ) :
    ∀ b, X j b = ∑ i ∈ Finset.range (j + 1),
      ∑ b' ∈ Finset.Ico (b * 2 ^ (j - i)) ((b + 1) * 2 ^ (j - i)), x i b' := by
  induction j with
  | zero => intro b; simp [h0]
  | succ j ih =>
    intro b
    rw [Finset.sum_range_succ, gen_block' x X j ih b, hs]
    simp [add_comm]

lemma sum_range_half (g : ℕ → ℕ) (q : ℕ) :
    ∑ b ∈ Finset.range q, g b = ∑ b ∈ Finset.range (q / 2), (g (2 * b) + g (2 * b + 1)) +
      if q % 2 = 1 then g (q - 1) else 0 := by
  have key : ∀ k, ∑ b ∈ Finset.range (2 * k), g b =
      ∑ b ∈ Finset.range k, (g (2 * b) + g (2 * b + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ring
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · have : q = 2 * (q / 2) := by omega
    simp only [h]
    conv_lhs => rw [this]
    simp [key]
  · have : q = 2 * (q / 2) + 1 := by omega
    simp only [h, ite_true]
    conv_lhs => rw [this]
    rw [Finset.sum_range_succ, key]
    congr 2
    omega

lemma gen_prefix (x X : ℕ → ℕ → ℕ) (h0 : ∀ b, X 0 b = x 0 b)
    (hs : ∀ j b, X (j + 1) b = x (j + 1) b + (X j (2 * b) + X j (2 * b + 1)))
    (q : ℕ → ℕ) (hq : ∀ j, q (j + 1) = q j / 2) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (q i), x i b =
      ∑ b ∈ Finset.range (q (j + 1)), (X j (2 * b) + X j (2 * b + 1)) +
      ∑ i ∈ Finset.range (j + 1), if q i % 2 = 1 then X i (q i - 1) else 0 := by
  induction j with
  | zero =>
    simp only [zero_add, Finset.sum_range_one]
    rw [hq, ← sum_range_half]
    exact Finset.sum_congr rfl fun b _ => (h0 b).symm
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun i => if q i % 2 = 1 then _ else _) (j + 1),
      hq (j + 1)]
    have h1 := sum_range_half (X (j + 1)) (q (j + 1))
    have h2 : ∑ b ∈ Finset.range (q (j + 1)), X (j + 1) b =
        ∑ b ∈ Finset.range (q (j + 1)), x (j + 1) b +
        ∑ b ∈ Finset.range (q (j + 1)), (X j (2 * b) + X j (2 * b + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => hs j b
    omega

/-! ## Arrivals -/

variable {n : ℕ} {lam : Fin n → Fin n → ℝ}

/-- Masked arrivals of `[s,t)`. -/
def Ar (mask : Fin n → Fin n → Bool) (s t : ℕ) (ω : Om n) : QMat n := maskN mask (arrivals ω s t)

lemma Ar_eq_countOn (mask : Fin n → Fin n → Bool) (s t : ℕ) (ω : Om n) :
    Ar mask s t ω = countOn mask (Finset.Ico s t) ω := rfl

lemma Ar_add (mask : Fin n → Fin n → Bool) {s t r : ℕ} (h1 : s ≤ t) (h2 : t ≤ r) (ω : Om n) (i u) :
    Ar mask s r ω i u = Ar mask s t ω i u + Ar mask t r ω i u := by
  unfold Ar maskN arrivals
  split_ifs
  · exact (Finset.sum_Ico_consecutive _ h1 h2).symm
  · rfl

lemma countOn_mono (mask : Fin n → Fin n → Bool) {T T' : Finset ℕ} (h : T ⊆ T') (ω : Om n) (i u) :
    countOn mask T ω i u ≤ countOn mask T' ω i u := by
  unfold countOn maskN
  split_ifs
  · exact Finset.sum_le_sum_of_subset h
  · exact le_rfl

lemma Ar_double (mask : Fin n → Fin n → Bool) (t b : ℕ) (ω : Om n) (i u) :
    Ar mask (b * (2 * t)) ((b + 1) * (2 * t)) ω i u =
      Ar mask (2 * b * t) ((2 * b + 1) * t) ω i u +
      Ar mask ((2 * b + 1) * t) ((2 * b + 1 + 1) * t) ω i u := by
  rw [← Ar_add _ (by nlinarith) (by nlinarith)]
  congr 1 <;> ring

lemma Ar_range (mask : Fin n → Fin n → Bool) (t q : ℕ) (ω : Om n) (i u) :
    Ar mask 0 (q * t) ω i u = ∑ b ∈ Finset.range q, Ar mask (b * t) ((b + 1) * t) ω i u := by
  induction q with
  | zero => simp [Ar, maskN, arrivals]
  | succ q ih => rw [Finset.sum_range_succ, ← ih, ← Ar_add _ (Nat.zero_le _) (by nlinarith)]

/-! ## The selections -/

variable {D : ClassData lam} {La : ℝ} {τ : ℕ} {L : Levels La D.kap τ} {N : Targets D L}

lemma t_succ (L : Levels La D.kap τ) (j : ℕ) : L.t (j + 1) = 2 * L.t j := by
  unfold Levels.t; rw [← add_assoc, pow_succ]; ring

lemma q_succ (L : Levels La D.kap τ) (s j : ℕ) : s / L.t (j + 1) = s / L.t j / 2 := by
  rw [t_succ, mul_comm, Nat.div_div_eq_div_mul]

/-- all packets selected in the `b`-th `j`-block -/
noncomputable def X (N : Targets D L) (j b : ℕ) (ω : Om n) : QMat n := (N.sel j (b * L.t j) ω).1

/-- level `j` selection of the `b`-th `j`-block -/
noncomputable def x (N : Targets D L) (j b : ℕ) (ω : Om n) : QMat n := N.xs j (b * L.t j) ω

lemma X_zero (N : Targets D L) (b ω i u) : X N 0 b ω i u = x N 0 b ω i u := by
  simp [X, x, Targets.xs, Targets.low]

lemma X_succ (sf : SelFacts N) (j b ω i u) :
    X N (j + 1) b ω i u = x N (j + 1) b ω i u + (X N j (2 * b) ω i u + X N j (2 * b + 1) ω i u) := by
  have h := sf.low_le (j + 1) (b * L.t (j + 1)) ω i u
  have e1 : b * L.t (j + 1) = 2 * b * L.t j := by rw [t_succ]; ring
  have e2 : N.low (j + 1) (b * L.t (j + 1)) ω i u = X N j (2 * b) ω i u + X N j (2 * b + 1) ω i u := by
    have e3 : (2 * b + 1) * L.t j = 2 * b * L.t j + L.t j := by ring
    unfold X; rw [e3, e1]; rfl
  unfold x Targets.xs
  rw [e2] at h ⊢
  unfold X at h ⊢
  omega

lemma el_subset (L : Levels La D.kap τ) (j b : ℕ) :
    L.el j (b * L.t j) ⊆ Finset.Ico (b * L.t j) ((b + 1) * L.t j) := by
  have : (b + 1) * L.t j = b * L.t j + L.t j := by ring
  rw [this]; exact Finset.filter_subset _ _

lemma X_le_Ar (sf : SelFacts N) {j : ℕ} (hj : j < L.m) (b ω i u) :
    X N j b ω i u ≤ Ar D.mask (b * L.t j) ((b + 1) * L.t j) ω i u :=
  (sf.sel_le j hj b ω i u).trans (countOn_mono _ (el_subset L j b) ω i u)

/-- packets of the `m`-block `b` selected in it -/
lemma block_sum (sf : SelFacts N) (b ω i u) :
    ∑ j ∈ Finset.range L.m, ∑ b' ∈ Finset.Ico (b * 2 ^ (L.m - j)) ((b + 1) * 2 ^ (L.m - j)), x N j b' ω i u =
      X N (L.m - 1) (2 * b) ω i u + X N (L.m - 1) (2 * b + 1) ω i u := by
  obtain ⟨k, hk⟩ : ∃ k, L.m = k + 1 := ⟨L.m - 1, by have := L.hm; omega⟩
  rw [hk]
  exact gen_block' (fun j b => x N j b ω i u) (fun j b => X N j b ω i u) k
    (gen_block (fun j b => x N j b ω i u) (fun j b => X N j b ω i u) (fun b => X_zero N b ω i u)
      (fun j b => X_succ sf j b ω i u) k) b

lemma X_eq_sum (sf : SelFacts N) (j b ω i u) :
    X N j b ω i u = ∑ i' ∈ Finset.range (j + 1),
      ∑ b' ∈ Finset.Ico (b * 2 ^ (j - i')) ((b + 1) * 2 ^ (j - i')), x N i' b' ω i u :=
  gen_block (fun j b => x N j b ω i u) (fun j b => X N j b ω i u) (fun b => X_zero N b ω i u)
      (fun j b => X_succ sf j b ω i u) j b

lemma block_le (sf : SelFacts N) (b ω i u) :
    X N (L.m - 1) (2 * b) ω i u + X N (L.m - 1) (2 * b + 1) ω i u ≤
      Ar D.mask (b * L.t L.m) ((b + 1) * L.t L.m) ω i u := by
  obtain ⟨k, hk⟩ : ∃ k, L.m = k + 1 := ⟨L.m - 1, by have := L.hm; omega⟩
  have h1 := X_le_Ar sf (j := k) (by omega) (2 * b) ω i u
  have h2 := X_le_Ar sf (j := k) (by omega) (2 * b + 1) ω i u
  rw [hk, t_succ, Ar_double]
  simp only [Nat.add_sub_cancel]
  exact Nat.add_le_add h1 h2

/-- the leftover of a block, as an addition -/
lemma leftover_add (sf : SelFacts N) (b ω i u) :
    leftover D.mask τ L.h L.m (x N) b ω i u +
      ∑ j ∈ Finset.range L.m, ∑ b' ∈ Finset.Ico (b * 2 ^ (L.m - j)) ((b + 1) * 2 ^ (L.m - j)),
        x N j b' ω i u = Ar D.mask (b * L.t L.m) ((b + 1) * L.t L.m) ω i u := by
  refine Nat.sub_add_cancel ?_
  rw [block_sum sf]
  exact block_le sf b ω i u

lemma collected_eq (sf : SelFacts N) (s ω i u) :
    collected D.mask τ L.h L.m (x N) s ω i u =
      ∑ b ∈ Finset.range (s / L.t L.m), Ar D.mask (b * L.t L.m) ((b + 1) * L.t L.m) ω i u +
      ∑ j ∈ Finset.range L.m, if s / L.t j % 2 = 1 then X N j (s / L.t j - 1) ω i u else 0 := by
  obtain ⟨k, hk⟩ : ∃ k, L.m = k + 1 := ⟨L.m - 1, by have := L.hm; omega⟩
  have h1 := gen_prefix (fun j b => x N j b ω i u) (fun j b => X N j b ω i u) (fun b => X_zero N b ω i u)
      (fun j b => X_succ sf j b ω i u) (fun j => s / L.t j) (fun j => q_succ L s j) k
  have h2 : ∑ b ∈ Finset.range (s / L.t L.m), Ar D.mask (b * L.t L.m) ((b + 1) * L.t L.m) ω i u =
      ∑ b ∈ Finset.range (s / L.t L.m), leftover D.mask τ L.h L.m (x N) b ω i u +
      ∑ b ∈ Finset.range (s / L.t L.m), (X N k (2 * b) ω i u + X N k (2 * b + 1) ω i u) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← leftover_add sf, block_sum sf]
    simp [hk]
  rw [← hk] at h1
  rw [h2]
  unfold collected
  change ∑ j ∈ Finset.range L.m, ∑ b ∈ Finset.range (s / L.t j), x N j b ω i u +
    ∑ b ∈ Finset.range (s / L.t L.m), leftover D.mask τ L.h L.m (x N) b ω i u = _
  rw [h1]
  ring

lemma arrivals_eq (L : Levels La D.kap τ) (s : ℕ) (ω : Om n) (i u) :
    Ar D.mask 0 s ω i u =
      ∑ b ∈ Finset.range (s / L.t L.m), Ar D.mask (b * L.t L.m) ((b + 1) * L.t L.m) ω i u +
      ∑ j ∈ Finset.range L.m, (if s / L.t j % 2 = 1 then
        Ar D.mask ((s / L.t j - 1) * L.t j) ((s / L.t j - 1 + 1) * L.t j) ω i u else 0) +
      Ar D.mask (s / L.t 0 * L.t 0) s ω i u := by
  obtain ⟨k, hk⟩ : ∃ k, L.m = k + 1 := ⟨L.m - 1, by have := L.hm; omega⟩
  have hA : ∀ j b, Ar D.mask (b * L.t (j + 1)) ((b + 1) * L.t (j + 1)) ω i u =
      Ar D.mask (2 * b * L.t j) ((2 * b + 1) * L.t j) ω i u +
      Ar D.mask ((2 * b + 1) * L.t j) ((2 * b + 1 + 1) * L.t j) ω i u := by
    intro j b; rw [t_succ, Ar_double]
  have h1 := gen_prefix (fun j b => if j = 0 then Ar D.mask (b * L.t j) ((b + 1) * L.t j) ω i u else 0)
      (fun j b => Ar D.mask (b * L.t j) ((b + 1) * L.t j) ω i u) (fun b => by simp)
      (fun j b => by simp [hA]) (fun j => s / L.t j) (fun j => q_succ L s j) k
  rw [Finset.sum_eq_single_of_mem 0 (by simp) (by intro j _ hj; simp [hj])] at h1
  simp only [ite_true] at h1
  rw [← Ar_range] at h1
  rw [Ar_add D.mask (Nat.zero_le _) (Nat.div_mul_le_self s (L.t 0)), h1, hk]
  congr 2
  exact Finset.sum_congr rfl fun b _ => (hA k b).symm

/-- what has not been collected -/
lemma uncollected (sf : SelFacts N) (s ω i u) :
    (Ar D.mask 0 s ω i u : ℝ) - collected D.mask τ L.h L.m (x N) s ω i u =
      ∑ j ∈ Finset.range L.m, (if s / L.t j % 2 = 1 then
        ((Ar D.mask ((s / L.t j - 1) * L.t j) ((s / L.t j - 1 + 1) * L.t j) ω i u : ℝ) -
          X N j (s / L.t j - 1) ω i u) else 0) +
      Ar D.mask (s / L.t 0 * L.t 0) s ω i u := by
  rw [collected_eq sf, arrivals_eq L]
  have : ∀ j, (if s / L.t j % 2 = 1 then
        ((Ar D.mask ((s / L.t j - 1) * L.t j) ((s / L.t j - 1 + 1) * L.t j) ω i u : ℝ) -
          X N j (s / L.t j - 1) ω i u) else 0) = 
        ((if s / L.t j % 2 = 1 then
        Ar D.mask ((s / L.t j - 1) * L.t j) ((s / L.t j - 1 + 1) * L.t j) ω i u else 0 : ℕ) : ℝ) -
        ((if s / L.t j % 2 = 1 then X N j (s / L.t j - 1) ω i u else 0 : ℕ) : ℝ) := by
    intro j; split_ifs <;> simp
  simp only [this, Finset.sum_sub_distrib]
  push_cast
  ring

lemma collected_le (sf : SelFacts N) (s ω i u) :
    collected D.mask τ L.h L.m (x N) s ω i u ≤ Ar D.mask 0 s ω i u := by
  rw [collected_eq sf, arrivals_eq L]
  refine le_trans (Nat.add_le_add_left (Finset.sum_le_sum fun j hj => ?_) _) (Nat.le_add_right _ _)
  split_ifs
  · exact X_le_Ar sf (Finset.mem_range.mp hj) _ ω i u
  · exact le_rfl

end SchemePf
end Switch
