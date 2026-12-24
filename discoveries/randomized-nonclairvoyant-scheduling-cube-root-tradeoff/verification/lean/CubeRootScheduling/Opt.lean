import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CubeRootScheduling

open scoped BigOperators

noncomputable section

/-- Optimal clairvoyant total completion time (SPT cost) for job sizes `p : Fin n → ℝ`. -/
def optCost (n : ℕ) (p : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) + ∑ i : Fin n, p i) / 2

lemma optCost_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) :
    0 ≤ optCost n p := by
  unfold optCost
  have h1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_min (hp i) (hp j)
  have h2 : 0 ≤ ∑ i : Fin n, p i := Finset.sum_nonneg fun i _ => hp i
  linarith

lemma optCost_pos {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℝ} (hp : ∀ j, 0 < p j) :
    0 < optCost n p := by
  unfold optCost
  have h1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_min (le_of_lt (hp i)) (le_of_lt (hp j))
  let j0 : Fin n := ⟨0, by omega⟩
  have h2 : 0 < ∑ i : Fin n, p i := by
    calc (0 : ℝ) < p j0 := hp j0
      _ ≤ ∑ i : Fin n, p i :=
        Finset.single_le_sum (fun i _ => le_of_lt (hp i)) (Finset.mem_univ j0)
  linarith

lemma optCost_perm {n : ℕ} (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    optCost n (p ∘ σ) = optCost n p := by
  unfold optCost
  have h1 : ∑ i : Fin n, ∑ j : Fin n, min (p (σ i)) (p (σ j)) =
      ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) := by
    rw [Equiv.sum_comp σ (fun i => ∑ j : Fin n, min (p i) (p (σ j)))]
    congr 1; ext i
    exact Equiv.sum_comp σ (fun j => min (p i) (p j))
  have h2 : ∑ i : Fin n, p (σ i) = ∑ i : Fin n, p i := Equiv.sum_comp σ p
  simp only [Function.comp_apply, h1, h2]

lemma optCost_mono {n : ℕ} {p q : Fin n → ℝ} (h : ∀ j, p j ≤ q j) :
    optCost n p ≤ optCost n q := by
  unfold optCost
  have h1 : ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) ≤
      ∑ i : Fin n, ∑ j : Fin n, min (q i) (q j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => min_le_min (h i) (h j)
  have h2 : ∑ i : Fin n, p i ≤ ∑ i : Fin n, q i := Finset.sum_le_sum fun i _ => h i
  linarith

lemma optCost_eq_spt_of_monotone {n : ℕ} {q : Fin n → ℝ} (hq : Monotone q) :
    optCost n q = ∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) * q i := by
  unfold optCost
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, min (q i) (q j) =
      ∑ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), q i) +
      ∑ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), q j) := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext i
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun j : Fin n => i ≤ j)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      exact min_eq_left (hq hj.2)
    · have hfilt : Finset.univ.filter (fun j : Fin n => ¬ i ≤ j) =
          Finset.univ.filter (fun j : Fin n => j < i) := by
        ext j; simp [not_le]
      rw [hfilt]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_filter] at hj
      exact min_eq_right (hq (le_of_lt hj.2))
  have hswap : ∑ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), q j) =
      ∑ j : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i), q j) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  have hplus : ∑ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), q i) +
      ∑ i : Fin n, q i =
      ∑ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), q i) := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext i
    have hunion : Finset.univ.filter (fun j : Fin n => i ≤ j) =
        insert i (Finset.univ.filter (fun j : Fin n => i < j)) := by
      ext j
      simp [le_iff_eq_or_lt, eq_comm]
    rw [hunion, Finset.sum_insert (by simp)]
    ring
  have hcard : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i ≤ j)).card = n - i.1 := by
    intro i
    have hbij : (Finset.univ.filter (fun j : Fin n => i ≤ j)).card =
        (Finset.Ico i.1 n).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_Ico.mpr ⟨hj.2, j.2⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_iff_val_le_val.mpr hk.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hge : ∑ i : Fin n, (∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), q i) =
      ∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) * q i := by
    congr 1; ext i
    rw [Finset.sum_const, nsmul_eq_mul, hcard i]
  rw [hsplit, hswap, add_assoc, hplus, hge]
  ring

/-- Exact SPT equivalence for `optCost`. -/
theorem optCost_eq_spt (n : ℕ) (p : Fin n → ℝ) :
    optCost n p = ∑ i : Fin n, ((n - i.1 : ℕ) : ℝ) * p (Tuple.sort p i) := by
  have hperm := optCost_perm p (Tuple.sort p)
  rw [← hperm]
  exact optCost_eq_spt_of_monotone (Tuple.monotone_sort p)

lemma optCost_subset_le {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f)
    {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) :
    optCost m (p ∘ f) ≤ optCost n p := by
  unfold optCost
  have h1 : ∑ i : Fin m, ∑ j : Fin m, min (p (f i)) (p (f j)) ≤
      ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) := by
    calc ∑ i : Fin m, ∑ j : Fin m, min (p (f i)) (p (f j))
        ≤ ∑ i : Fin m, ∑ j : Fin n, min (p (f i)) (p j) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_image (f := fun j => min (p (f i)) (p j)) (g := f)
            (fun a _ b _ hab => hf hab)]
          exact Finset.sum_le_univ_sum_of_nonneg (fun j => le_min (hp (f i)) (hp j))
      _ = ∑ i ∈ Finset.univ.image f, ∑ j : Fin n, min (p i) (p j) := by
          rw [Finset.sum_image (fun a _ b _ hab => hf hab)]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) :=
          Finset.sum_le_univ_sum_of_nonneg (fun i =>
            Finset.sum_nonneg fun j _ => le_min (hp i) (hp j))
  have h2 : ∑ i : Fin m, p (f i) ≤ ∑ i : Fin n, p i := by
    rw [← Finset.sum_image (f := p) (g := f) (fun a _ b _ hab => hf hab)]
    exact Finset.sum_le_univ_sum_of_nonneg hp
  simp only [Function.comp_apply]
  linarith

lemma sum_min_le_two_optCost {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) :
    ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) ≤ 2 * optCost n p := by
  unfold optCost
  have h2 : 0 ≤ ∑ i : Fin n, p i := Finset.sum_nonneg fun i _ => hp i
  linarith

lemma sum_le_optCost {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) :
    ∑ i : Fin n, p i ≤ optCost n p := by
  unfold optCost
  have hdiag : ∑ i : Fin n, p i ≤ ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc p i = min (p i) (p i) := (min_self (p i)).symm
      _ ≤ ∑ j : Fin n, min (p i) (p j) :=
        Finset.single_le_sum (fun j _ => le_min (hp i) (hp j)) (Finset.mem_univ i)
  linarith

/-- Packing lower bound: if a subset `S` has every job of size at least `a ≥ 0`, then
    `optCost n p ≥ |S|(|S| + 1)/2 * a`. -/
lemma packing_lower_bound {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (S : Finset (Fin n)) {a : ℝ} (hS : ∀ j ∈ S, a ≤ p j) :
    (S.card : ℝ) * ((S.card : ℝ) + 1) / 2 * a ≤ optCost n p := by
  unfold optCost
  have h1 : (S.card : ℝ) * (S.card : ℝ) * a ≤ ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) := by
    calc (S.card : ℝ) * (S.card : ℝ) * a
        = ∑ _i ∈ S, ∑ _j ∈ S, a := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, min (p i) (p j) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            le_min (hS i hi) (hS j hj)
      _ ≤ ∑ i ∈ S, ∑ j : Fin n, min (p i) (p j) :=
          Finset.sum_le_sum fun i _ =>
            Finset.sum_le_univ_sum_of_nonneg (fun j => le_min (hp i) (hp j))
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) :=
          Finset.sum_le_univ_sum_of_nonneg (fun i =>
            Finset.sum_nonneg fun j _ => le_min (hp i) (hp j))
  have h2 : (S.card : ℝ) * a ≤ ∑ i : Fin n, p i := by
    calc (S.card : ℝ) * a = ∑ _i ∈ S, a := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, p i := Finset.sum_le_sum fun i hi => hS i hi
      _ ≤ ∑ i : Fin n, p i := Finset.sum_le_univ_sum_of_nonneg hp
  linarith

/-- Quadratic packing lower bound: `|S|^2 / 2 * a ≤ optCost n p`. -/
lemma packing_lower_bound_sq {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (S : Finset (Fin n)) {a : ℝ} (ha : 0 ≤ a) (hS : ∀ j ∈ S, a ≤ p j) :
    (S.card : ℝ) ^ 2 / 2 * a ≤ optCost n p := by
  have h := packing_lower_bound hp S hS
  have hcard : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Tail lower bound: if every job in `S` has size at least `a`, then for all jobs,
    `|S| * (∑ i, min (p i) a) / 2 ≤ optCost n p`. -/
lemma tail_lower_bound {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (S : Finset (Fin n)) {a : ℝ} (hS : ∀ j ∈ S, a ≤ p j) :
    (S.card : ℝ) * (∑ i : Fin n, min (p i) a) / 2 ≤ optCost n p := by
  have h1 : (S.card : ℝ) * (∑ i : Fin n, min (p i) a) ≤
      ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) := by
    calc (S.card : ℝ) * (∑ i : Fin n, min (p i) a)
        = ∑ i : Fin n, ∑ _j ∈ S, min (p i) a := by
          rw [Finset.mul_sum]
          congr 1; ext i
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, ∑ j ∈ S, min (p i) (p j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
            min_le_min le_rfl (hS j hj)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) :=
          Finset.sum_le_sum fun i _ =>
            Finset.sum_le_univ_sum_of_nonneg (fun j => le_min (hp i) (hp j))
  have h2 := sum_min_le_two_optCost hp
  linarith

/-- Disjoint tail lower bound: if `T` and `S` are disjoint and every job in `S` has size ≥ `a`,
    then `|S| * ∑ i ∈ T, min (p i) a ≤ optCost n p`. -/
lemma tail_lower_bound_disjoint {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (T S : Finset (Fin n)) (hdisj : Disjoint T S) {a : ℝ} (hS : ∀ j ∈ S, a ≤ p j) :
    (S.card : ℝ) * (∑ i ∈ T, min (p i) a) ≤ optCost n p := by
  have hTS : (S.card : ℝ) * (∑ i ∈ T, min (p i) a) ≤
      ∑ i ∈ T, ∑ j ∈ S, min (p i) (p j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj => min_le_min le_rfl (hS j hj)
  have hST : (S.card : ℝ) * (∑ i ∈ T, min (p i) a) ≤
      ∑ i ∈ S, ∑ j ∈ T, min (p i) (p j) := by
    rw [Finset.sum_comm]
    calc (S.card : ℝ) * (∑ i ∈ T, min (p i) a)
        ≤ ∑ i ∈ T, ∑ j ∈ S, min (p i) (p j) := hTS
      _ = ∑ i ∈ T, ∑ j ∈ S, min (p j) (p i) := by
          congr 1; ext i; congr 1; ext j; exact min_comm _ _
  have hboth : ∑ i ∈ T, ∑ j ∈ S, min (p i) (p j) + ∑ i ∈ S, ∑ j ∈ T, min (p i) (p j) ≤
      ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) := by
    have hA : ∑ i ∈ T, ∑ j ∈ S, min (p i) (p j) ≤ ∑ i ∈ T, ∑ j : Fin n, min (p i) (p j) :=
      Finset.sum_le_sum fun i _ =>
        Finset.sum_le_univ_sum_of_nonneg (fun j => le_min (hp i) (hp j))
    have hB : ∑ i ∈ S, ∑ j ∈ T, min (p i) (p j) ≤ ∑ i ∈ S, ∑ j : Fin n, min (p i) (p j) :=
      Finset.sum_le_sum fun i _ =>
        Finset.sum_le_univ_sum_of_nonneg (fun j => le_min (hp i) (hp j))
    have hU : ∑ i ∈ T, ∑ j : Fin n, min (p i) (p j) + ∑ i ∈ S, ∑ j : Fin n, min (p i) (p j) =
        ∑ i ∈ T ∪ S, ∑ j : Fin n, min (p i) (p j) :=
      (Finset.sum_union hdisj).symm
    have hle : ∑ i ∈ T ∪ S, ∑ j : Fin n, min (p i) (p j) ≤
        ∑ i : Fin n, ∑ j : Fin n, min (p i) (p j) :=
      Finset.sum_le_univ_sum_of_nonneg (fun i =>
        Finset.sum_nonneg fun j _ => le_min (hp i) (hp j))
    linarith
  have h2 := sum_min_le_two_optCost hp
  linarith

end

end CubeRootScheduling
