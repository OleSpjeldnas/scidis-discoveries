import Switch.Statements
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # König's theorem: a bipartite multigraph of degree `≤ d` is a union of `d` matchings -/

open scoped BigOperators

namespace Switch

/-- A matrix with all row and column sums `d + 1` has a permutation in its support. -/
lemma koenig_perm {n d : ℕ} (P : QMat n) (hr : ∀ i, ∑ j, P i j = d + 1)
    (hc : ∀ j, ∑ i, P i j = d + 1) :
    ∃ σ : Fin n → Fin n, Function.Injective σ ∧ ∀ i, 0 < P i (σ i) := by
  classical
  have key := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i : Fin n => Finset.univ.filter (fun j => 0 < P i j))).1 (by
      intro S
      set B := S.biUnion (fun i : Fin n => Finset.univ.filter (fun j => 0 < P i j)) with hB
      have h1 : ∀ i ∈ S, ∑ j ∈ B, P i j = d + 1 := by
        intro i hi
        rw [← hr i]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        by_contra h
        exact hj (Finset.mem_biUnion.2 ⟨i, hi, by simpa using Nat.pos_of_ne_zero h⟩)
      have h2 : S.card * (d + 1) = ∑ j ∈ B, ∑ i ∈ S, P i j := by
        rw [Finset.sum_comm, Finset.sum_congr rfl h1]; simp
      have h3 : ∑ j ∈ B, ∑ i ∈ S, P i j ≤ B.card * (d + 1) := by
        rw [← smul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro j _
        rw [← hc j]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      exact Nat.le_of_mul_le_mul_right (h2 ▸ h3) (Nat.succ_pos d))
  obtain ⟨σ, hσ, h⟩ := key
  exact ⟨σ, hσ, fun i => by simpa using h i⟩

lemma koenig_ite_row {n : ℕ} (a b i : Fin n) :
    ∑ j, (if i = a ∧ j = b then 1 else 0 : ℕ) = if i = a then 1 else 0 := by
  by_cases h : i = a <;> simp [h]

lemma koenig_ite_col {n : ℕ} (a b j : Fin n) :
    ∑ i, (if i = a ∧ j = b then 1 else 0 : ℕ) = if j = b then 1 else 0 := by
  by_cases h : j = b <;> simp [h]

/-- Padding to a matrix with all row and column sums `d`. -/
lemma koenig_pad {n d : ℕ} : ∀ (m : ℕ) (M : QMat n), n * d - ∑ i, ∑ j, M i j ≤ m →
    (∀ i, ∑ j, M i j ≤ d) → (∀ j, ∑ i, M i j ≤ d) →
    ∃ P : QMat n, (∀ i j, M i j ≤ P i j) ∧ (∀ i, ∑ j, P i j = d) ∧ ∀ j, ∑ i, P i j = d := by
  intro m
  induction m with
  | zero =>
    intro M hm hr hc
    have hnd : ∑ _i : Fin n, d = n * d := by simp
    have e1 : ∑ i, ∑ j, M i j = ∑ _i : Fin n, d :=
      le_antisymm (Finset.sum_le_sum fun i _ => hr i) (by omega)
    have e2 : ∑ j, ∑ i, M i j = ∑ _i : Fin n, d := by rw [Finset.sum_comm]; exact e1
    exact ⟨M, fun _ _ => le_rfl,
      fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => hr i).1 e1 i (Finset.mem_univ _),
      fun j => (Finset.sum_eq_sum_iff_of_le fun i _ => hc i).1 e2 j (Finset.mem_univ _)⟩
  | succ m ih =>
    intro M hm hr hc
    have hnd : ∑ _i : Fin n, d = n * d := by simp
    by_cases h : n * d ≤ ∑ i, ∑ j, M i j
    · exact ih M (by omega) hr hc
    have ha : ∃ a, ∑ j, M a j < d := by
      by_contra hcon
      push Not at hcon
      exact h (hnd ▸ Finset.sum_le_sum fun i _ => hcon i)
    have hb : ∃ b, ∑ i, M i b < d := by
      by_contra hcon
      push Not at hcon
      apply h
      rw [Finset.sum_comm]
      exact hnd ▸ Finset.sum_le_sum fun i _ => hcon i
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    obtain ⟨P, h1, h2, h3⟩ := ih (fun i j => M i j + if i = a ∧ j = b then 1 else 0)
      (by
        simp only [Finset.sum_add_distrib, koenig_ite_row]
        simp
        omega)
      (by
        intro i
        rw [Finset.sum_add_distrib, koenig_ite_row]
        have := hr i
        split_ifs with hi
        · subst hi; omega
        · omega)
      (by
        intro j
        rw [Finset.sum_add_distrib, koenig_ite_col]
        have := hc j
        split_ifs with hi
        · subst hi; omega
        · omega)
    exact ⟨P, fun i j => le_trans (Nat.le_add_right _ _) (h1 i j), h2, h3⟩

/-- Decomposition below a regular matrix. -/
lemma koenig_regular {n : ℕ} : ∀ (d : ℕ) (M P : QMat n), (∀ i j, M i j ≤ P i j) →
    (∀ i, ∑ j, P i j = d) → (∀ j, ∑ i, P i j = d) →
    ∃ s : Fin d → Sched n, ∀ i j, M i j = ∑ k, ((s k).1 i j).toNat := by
  intro d
  induction d with
  | zero =>
    intro M P hMP hr _
    refine ⟨fun k => k.elim0, fun i j => ?_⟩
    have := (Finset.sum_eq_zero_iff.1 (hr i)) j (Finset.mem_univ _)
    have := hMP i j
    simp; omega
  | succ d ih =>
    intro M P hMP hr hc
    obtain ⟨σ, hσ, hpos⟩ := koenig_perm P hr hc
    have hbij : Function.Bijective σ := Finite.injective_iff_bijective.1 hσ
    have hle : ∀ i j, (if σ i = j then 1 else 0) ≤ P i j := by
      intro i j
      split_ifs with h
      · subst h; exact hpos i
      · exact Nat.zero_le _
    have hrow : ∀ i, ∑ j, (if σ i = j then 1 else 0 : ℕ) = 1 := by intro i; simp
    have hcol : ∀ j, ∑ i, (if σ i = j then 1 else 0 : ℕ) = 1 := by
      intro j
      obtain ⟨a, rfl⟩ := hbij.2 j
      simp [hσ.eq_iff]
    obtain ⟨s, hs⟩ := ih (fun i j => M i j - if σ i = j then 1 else 0)
      (fun i j => P i j - if σ i = j then 1 else 0)
      (fun i j => Nat.sub_le_sub_right (hMP i j) _)
      (fun i => by
        have := Finset.sum_tsub_distrib Finset.univ (fun j _ => hle i j)
        rw [this, hr, hrow]; rfl)
      (fun j => by
        have := Finset.sum_tsub_distrib Finset.univ (fun i _ => hle i j)
        rw [this, hc, hcol]; rfl)
    refine ⟨Fin.cons ⟨fun i j => decide (σ i = j ∧ 0 < M i j), ?_, ?_⟩ s, fun i j => ?_⟩
    · intro i j j' h h'
      simp only [decide_eq_true_eq] at h h'
      exact h.1.symm.trans h'.1
    · intro i i' j h h'
      simp only [decide_eq_true_eq] at h h'
      exact hσ (h.1.trans h'.1.symm)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hs i j]
      by_cases h : σ i = j <;> by_cases h' : 0 < M i j <;> simp [h, h'] <;> omega

theorem koenig : KoenigStatement := by
  intro n d M hM
  obtain ⟨P, h1, h2, h3⟩ := koenig_pad (d := d) _ M le_rfl (fun i => hM (.inl i))
    (fun j => hM (.inr j))
  exact koenig_regular d M P h1 h2 h3

end Switch
