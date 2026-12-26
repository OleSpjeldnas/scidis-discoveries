import Switch.Statements
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Cut decomposition of a rate matrix into traffic classes -/

open scoped BigOperators

namespace Switch

/-- Weight of the entries joining different parts. -/
noncomputable def crossW {n : ℕ} (Q : Fin n → Fin n → ℝ) (part : Port n → ℕ) : ℝ :=
  ∑ i, ∑ j, if part (.inl i) = part (.inr j) then 0 else Q i j

lemma mem_cell {n : ℕ} (part : Port n → ℕ) (c : ℕ) (v : Port n) :
    v ∈ cell part c ↔ part v = c := by simp [cell]

/-- Splitting `S` off a part adds at most the internal cut of `S` to the crossing weight. -/
lemma crossW_split {n : ℕ} (Q : Fin n → Fin n → ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (part : Port n → ℕ) (c M : ℕ) (S : Finset (Port n)) (hS : S ⊆ cell part c)
    (hM : ∀ v, part v ≠ M) :
    crossW Q (fun v => if v ∈ S then M else part v)
      ≤ crossW Q part + cutw Q (cell part c) S := by
  unfold crossW cutw rect
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h0 := hQ i j
  have hi := hM (.inl i)
  have hj := hM (.inr j)
  have hSi : Sum.inl i ∈ S → part (.inl i) = c := fun h => (mem_cell _ _ _).1 (hS h)
  have hSj : Sum.inr j ∈ S → part (.inr j) = c := fun h => (mem_cell _ _ _).1 (hS h)
  simp only [Finset.mem_sdiff, mem_cell]
  by_cases h1 : Sum.inl i ∈ S <;> by_cases h2 : Sum.inr j ∈ S <;>
    by_cases h3 : part (.inl i) = part (.inr j)
  · simp [h1, h2, h3]
  · exact absurd ((hSi h1).trans (hSj h2).symm) h3
  · have h4 : part (.inr j) = c := h3 ▸ hSi h1
    simp [h1, h2, h4, hSi h1, Ne.symm (h4 ▸ hj)]
  · simp only [h1, h2, h3, ite_true, ite_false]
    split_ifs <;> linarith
  · have h4 : part (.inl i) = c := h3.trans (hSj h2)
    simp [h1, h2, h4, hSj h2, h4 ▸ hi]
  · simp only [h1, h2, h3, ite_true, ite_false]
    split_ifs <;> linarith
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]

/-- Splitting a proper nonempty subset off a part gives one more part. -/
lemma card_split {n : ℕ} (part : Port n → ℕ) (c M : ℕ) (S : Finset (Port n))
    (hS : S ⊆ cell part c) (hne : S.Nonempty) (hpr : S ≠ cell part c) (hM : ∀ v, part v ≠ M) :
    (Finset.univ.image part).card + 1
      ≤ (Finset.univ.image (fun v => if v ∈ S then M else part v)).card := by
  have hnot : M ∉ Finset.univ.image part := by simpa using hM
  rw [← Finset.card_insert_of_notMem hnot]
  refine Finset.card_le_card fun x hx => ?_
  rcases Finset.mem_insert.1 hx with rfl | hx
  · obtain ⟨v, hv⟩ := hne
    exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, by simp [hv]⟩
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    by_cases hv : v ∈ S
    · obtain ⟨w, hw, hwS⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hS, hpr⟩)
      refine Finset.mem_image.2 ⟨w, Finset.mem_univ _, ?_⟩
      simp [hwS, (mem_cell _ _ _).1 hw, (mem_cell _ _ _).1 (hS hv)]
    · exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, by simp [hv]⟩

/-- Cut decomposition (1.1). -/
lemma exists_cut_partition {n : ℕ} (hn : 1 ≤ n) (Q : Fin n → Fin n → ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (θ : ℝ) (hθ : 0 < θ) :
    ∃ part : Port n → ℕ,
      (∀ c, ∀ S ⊆ cell part c, S.Nonempty → S ≠ cell part c → θ ≤ cutw Q (cell part c) S) ∧
      crossW Q part ≤ θ * (2 * n - 1) := by
  classical
  let P : ℕ → Prop := fun k => ∃ part : Port n → ℕ,
    k ≤ (Finset.univ.image part).card ∧ crossW Q part ≤ θ * ((k : ℝ) - 1)
  have hcard : ∀ part : Port n → ℕ, (Finset.univ.image part).card ≤ 2 * n := fun part => by
    refine Finset.card_image_le.trans ?_
    simp [two_mul]
  have hP1 : P 1 := by
    refine ⟨fun _ => 0, ?_, by simp [crossW]⟩
    exact Finset.card_pos.2 ⟨0, Finset.mem_image.2 ⟨.inl ⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨part, hk, hw⟩ : P (Nat.findGreatest P (2 * n)) :=
    Nat.findGreatest_spec (m := 1) (by omega) hP1
  set k := Nat.findGreatest P (2 * n) with hkdef
  refine ⟨part, fun c S hS hne hpr => ?_, hw.trans ?_⟩
  · by_contra hlt
    push Not at hlt
    have hM : ∀ v, part v ≠ Finset.univ.sup part + 1 := fun v => by
      have := Finset.le_sup (f := part) (Finset.mem_univ v)
      omega
    have h1 := crossW_split Q hQ part c _ S hS hM
    have h2 := card_split part c _ S hS hne hpr hM
    have hP : P (k + 1) := ⟨_, (Nat.succ_le_succ hk).trans h2, by push_cast; linarith⟩
    have h3 : k + 1 ≤ 2 * n := ((Nat.succ_le_succ hk).trans h2).trans (hcard _)
    have := Nat.le_findGreatest h3 hP
    omega
  · have h4 : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk.trans (hcard _)
    exact mul_le_mul_of_nonneg_left (by linarith) hθ.le

/-- Dropping the entries joining different parts does not change internal cuts. -/
lemma cutw_inside {n : ℕ} (lam : Fin n → Fin n → ℝ) (m : Fin n → Fin n → Bool)
    (part : Port n → ℕ) (c : ℕ) (S : Finset (Port n)) (hS : S ⊆ cell part c) :
    cutw (masked lam (fun i j => m i j && decide (part (.inl i) = part (.inr j)))) (cell part c) S
      = cutw (masked lam m) (cell part c) S := by
  have key : ∀ T ⊆ cell part c,
      rect (masked lam (fun i j => m i j && decide (part (.inl i) = part (.inr j)))) (cell part c) T
        = rect (masked lam m) (cell part c) T := by
    intro T hT
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : Sum.inl i ∈ T ∧ Sum.inr j ∈ cell part c \ T
    · have h1 := (mem_cell _ _ _).1 (hT h.1)
      have h2 := (mem_cell _ _ _).1 (Finset.mem_sdiff.1 h.2).1
      simp [masked, h1, h2]
    · simp only [ite_eq_right h]
  unfold cutw
  rw [key S hS, key _ Finset.sdiff_subset]

lemma masked_nonneg {n : ℕ} {lam : Fin n → Fin n → ℝ} (h : Adm lam) (m : Fin n → Fin n → Bool)
    (i j : Fin n) : 0 ≤ masked lam m i j := by
  unfold masked
  split_ifs
  · exact h.nonneg i j
  · exact le_rfl

lemma wt_masked_mono {n : ℕ} {lam : Fin n → Fin n → ℝ} (h : Adm lam)
    (m m' : Fin n → Fin n → Bool) (hm : ∀ i j, m i j = true → m' i j = true) :
    wt (masked lam m) ≤ wt (masked lam m') := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases h1 : m i j = true
  · simp [masked, h1, hm i j h1]
  · have := masked_nonneg h m' i j
    simpa [masked, h1] using this

/-- The first `k` classes, with the residual weight after `k` steps. -/
lemma classes_upto {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → Fin n → ℝ) (h : Adm lam) (k : ℕ) :
    ∃ (cls : Fin k → ClassData lam) (own : Fin n → Fin n → Option (Fin k)),
      (∀ c i j, (cls c).mask i j = true ↔ own i j = some c) ∧
      wt (masked lam (fun i j => (own i j).isNone)) ≤ (1 / 2 : ℝ) ^ k * (2 * n) := by
  induction k with
  | zero =>
    refine ⟨fun c => c.elim0, fun _ _ => none, fun c => c.elim0, ?_⟩
    have h1 : wt (masked lam (fun _ _ => (none : Option (Fin 0)).isNone)) ≤ ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => by simpa [masked] using h.row i
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    simp only [pow_zero, one_mul]
    linarith
  | succ k ih =>
    obtain ⟨cls, own, hown, hw⟩ := ih
    set R : Fin n → Fin n → Bool := fun i j => (own i j).isNone with hR
    have hθ : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
    obtain ⟨part, hconn, hcross⟩ :=
      exists_cut_partition hn (masked lam R) (masked_nonneg h R) _ hθ
    let D : ClassData lam :=
      { mask := fun i j => R i j && decide (part (.inl i) = part (.inr j))
        part := part
        kap := (1 / 2) ^ (k + 1)
        kap_pos := hθ
        kap_le := pow_le_one₀ (by norm_num) (by norm_num)
        inside := fun i j hij => by simpa using (Bool.and_eq_true_iff.1 hij).2
        conn := fun c S hS hne hpr => by
          rw [cutw_inside lam R part c S hS]
          exact hconn c S hS hne hpr
        weight := by
          refine (wt_masked_mono h _ R fun i j hij => (Bool.and_eq_true_iff.1 hij).1).trans
            (hw.trans (le_of_eq ?_))
          rw [pow_succ]; ring }
    refine ⟨Fin.snoc cls D, fun i j => (own i j).elim
      (if part (.inl i) = part (.inr j) then some (Fin.last k) else none)
      (fun c => some c.castSucc), fun c i j => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun c => ?_) c
      · rw [Fin.snoc_last]
        change (R i j && decide (part (.inl i) = part (.inr j))) = true ↔ _
        cases ho : own i j with
        | none => simp [hR, ho]
        | some c' => simp [hR, ho, Fin.castSucc_ne_last]
      · rw [Fin.snoc_castSucc, hown]
        cases ho : own i j with
        | none =>
          by_cases hp : part (.inl i) = part (.inr j) <;>
            simp [ho, hp, (Fin.castSucc_ne_last c).symm]
        | some c' => simp [ho]
    · have he : wt (masked lam (fun i j => ((own i j).elim
          (if part (.inl i) = part (.inr j) then some (Fin.last k) else none)
          (fun c => some c.castSucc)).isNone)) = crossW (masked lam R) part := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        cases ho : own i j <;> by_cases hp : part (.inl i) = part (.inr j) <;>
          simp [masked, hR, ho, hp]
      rw [he]
      exact hcross.trans (mul_le_mul_of_nonneg_left (by linarith) hθ.le)

/-- The number of steps is at most `2 Λ`. -/
lemma clog_le_Lam {n : ℕ} (hn : 1 ≤ n) : (Nat.clog 2 (2 * n) : ℝ) ≤ 2 * Lam n := by
  have h1 : 2 ^ (Nat.clog 2 (2 * n)).pred < 2 * n := Nat.pow_pred_clog_lt_self 2 (by omega)
  have h2 : ((2 : ℝ) ^ (Nat.clog 2 (2 * n)).pred) ≤ 2 * n := by exact_mod_cast h1.le
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 : (Nat.clog 2 (2 * n) : ℝ) ≤ ((Nat.clog 2 (2 * n)).pred : ℕ) + 1 := by
    exact_mod_cast Nat.le_succ_of_pred_le le_rfl
  have h5 := Real.log_two_gt_d9
  have h6 : (0 : ℝ) ≤ ((Nat.clog 2 (2 * n)).pred : ℕ) := Nat.cast_nonneg _
  unfold Lam
  nlinarith

theorem classes : ClassesStatement := by
  intro n hn lam h
  obtain ⟨cls, own, hown, hw⟩ := classes_upto hn lam h (Nat.clog 2 (2 * n))
  refine ⟨_, cls, own, clog_le_Lam hn, hown, hw.trans ?_⟩
  have h1 : ((2 : ℝ) * n) ≤ 2 ^ Nat.clog 2 (2 * n) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (2 * n)
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
  exact h1

end Switch
