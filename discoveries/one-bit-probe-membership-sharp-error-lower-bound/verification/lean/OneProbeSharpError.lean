import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset Classical

namespace OneProbeSharpError

abbrev Outcome (m : ℕ) := (Fin m × (Bool → Bool)) ⊕ Bool

def answer {m : ℕ} (x : Fin m → Bool) : Outcome m → Bool
  | .inl (j, f) => f (x j)
  | .inr b => b

noncomputable def mismatch (a b : Bool) : ℝ := if a = b then 0 else 1

private theorem mismatch_nonneg (a b : Bool) : 0 ≤ mismatch a b := by
  unfold mismatch
  split <;> norm_num

private theorem mismatch_triangle (a b c : Bool) :
    mismatch a b ≤ mismatch a c + mismatch b c := by
  cases a <;> cases b <;> cases c <;> norm_num [mismatch]

private theorem mismatch_compl (a b : Bool) : mismatch a b + mismatch a (!b) = 1 := by
  cases a <;> cases b <;> norm_num [mismatch]

structure Scheme (n r m : ℕ) (ε : ℝ) where
  encode : Finset (Fin n) → Fin m → Bool
  w : Fin n → Outcome m → ℝ
  nonneg : ∀ i j, 0 ≤ w i j
  total : ∀ i, ∑ j, w i j = 1
  error : ∀ S : Finset (Fin n), S.card ≤ r → ∀ i,
    (∑ j, w i j * mismatch (decide (i ∈ S)) (answer (encode S) j)) ≤ ε

private theorem encode_inj {n r m : ℕ} {ε : ℝ} (Q : Scheme n r m ε)
    (he : ε ≤ 1/4) {S T : Finset (Fin n)} (hs : S.card ≤ r) (ht : T.card ≤ r)
    (h : Q.encode S = Q.encode T) : S = T := by
  classical
  ext i
  by_contra hne
  have hb : decide (i ∈ T) = !(decide (i ∈ S)) := by
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all
  have hm (a b : Bool) : mismatch a b + mismatch (!a) b = 1 := by
    cases a <;> cases b <;> norm_num [mismatch]
  have hx := Q.error S hs i
  have hy := Q.error T ht i
  rw [← h, hb] at hy
  have hz : (∑ j, (Q.w i j * mismatch (decide (i ∈ S)) (answer (Q.encode S) j) +
      Q.w i j * mismatch (!(decide (i ∈ S))) (answer (Q.encode S) j))) = 1 := by
    simpa only [← mul_add, hm, mul_one] using Q.total i
  rw [sum_add_distrib] at hz
  linarith

private theorem bits_pos {n r m : ℕ} {ε : ℝ} (Q : Scheme n r m ε)
    (he : ε ≤ 1/4) (hn : 0 < n) (hr : 1 ≤ r) : 1 ≤ m := by
  classical
  by_contra h
  have hm : m = 0 := by omega
  subst m
  let i : Fin n := ⟨0, hn⟩
  have hi := encode_inj Q he (S := ∅) (T := {i}) (by simp) (by simpa using hr)
  have heq : Q.encode ∅ = Q.encode {i} := by
    funext j
    exact Fin.elim0 j
  simpa using hi heq

private theorem outcome_card (m : ℕ) : Fintype.card (Outcome m) = 4*m+2 := by
  simp [Outcome, Fintype.card_sum, Fintype.card_prod, Nat.mul_comm]

private theorem choose_le_bits {n r m : ℕ} {ε : ℝ} (Q : Scheme n r m ε)
    (he : ε ≤ 1/4) : n.choose r ≤ 2^m := by
  classical
  let F := (univ : Finset (Fin n)).powersetCard r
  have h := Fintype.card_le_of_injective (fun S : F => Q.encode S.val) (by
    intro S T h
    apply Subtype.ext
    exact encode_inj Q he (mem_powersetCard.mp S.property).2.le
      (mem_powersetCard.mp T.property).2.le h)
  simpa [F, card_powersetCard, Fintype.card_fun] using h

private def toggle {n : ℕ} (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun b h := if h = i then !b h else b h
  invFun b h := if h = i then !b h else b h
  left_inv b := by funext h; by_cases hh : h = i <;> simp [hh]
  right_inv b := by funext h; by_cases hh : h = i <;> simp [hh]

private theorem label_sum {n : ℕ} (i h : Fin n) :
    (∑ b : Fin n → Bool, mismatch (b i) (b h)) =
      (if i = h then 0 else (Fintype.card (Fin n → Bool) : ℝ) / 2) := by
  classical
  by_cases hh : i = h
  · subst h; simp [mismatch]
  · rw [ite_eq_right hh]
    have ht := Equiv.sum_comp (toggle h) (fun b => mismatch (b i) (b h))
    have hs : (∑ b : Fin n → Bool, (mismatch (b i) (b h) + mismatch ((toggle h b) i) ((toggle h b) h))) =
        (Fintype.card (Fin n → Bool) : ℝ) := by
      simp [toggle, hh, mismatch_compl]
    rw [sum_add_distrib, ht] at hs
    linarith

private theorem weight_le_one {n : ℕ} {J : Type} [Fintype J] {w : Fin n → J → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i, ∑ j, w i j = 1) (i : Fin n) (j : J) : w i j ≤ 1 := by
  classical
  rw [← hs i]
  exact single_le_sum (fun k _ => hw i k) (mem_univ j)

private def earlier {n : ℕ} {J : Type} (w : Fin n → J → ℝ) (i h : Fin n) (j : J) : Prop :=
  w i j < w h j ∨ w i j = w h j ∧ h < i

private theorem earlier_irrefl {n : ℕ} {J : Type} (w : Fin n → J → ℝ) (i : Fin n) (j : J) :
    ¬ earlier w i i j := by simp [earlier]

private theorem earlier_trans {n : ℕ} {J : Type} {w : Fin n → J → ℝ} {i h k : Fin n} {j : J}
    (hh : earlier w i h j) (hk : earlier w h k j) : earlier w i k j := by
  rcases hh with hh | ⟨he, hl⟩ <;> rcases hk with hk | ⟨he2, hl2⟩
  · exact Or.inl (hh.trans hk)
  · exact Or.inl (he2 ▸ hh)
  · exact Or.inl (he.symm ▸ hk)
  · exact Or.inr ⟨he.trans he2, hl2.trans hl⟩

private theorem earlier_total {n : ℕ} {J : Type} {w : Fin n → J → ℝ} {i h : Fin n} (hh : i ≠ h) (j : J) :
    earlier w i h j ∨ earlier w h i j := by
  rcases lt_trichotomy (w i j) (w h j) with hw | hw | hw
  · exact Or.inl (Or.inl hw)
  · rcases lt_or_gt_of_ne hh with hi | hi
    · exact Or.inr (Or.inr ⟨hw.symm, hi⟩)
    · exact Or.inl (Or.inr ⟨hw, hi⟩)
  · exact Or.inr (Or.inl hw)

private theorem earlier_le {n : ℕ} {J : Type} {w : Fin n → J → ℝ} {i h : Fin n} {j : J}
    (hh : earlier w i h j) : w i j ≤ w h j :=
  hh.elim le_of_lt (fun h => h.1.le)

noncomputable def predecessors {n : ℕ} {J : Type} (w : Fin n → J → ℝ) (i : Fin n) (j : J) : Finset (Fin n) := by
  classical
  exact univ.filter (fun h => earlier w i h j)

private theorem mem_predecessors {n : ℕ} {J : Type} {w : Fin n → J → ℝ} {i h : Fin n} {j : J} :
    h ∈ predecessors w i j ↔ earlier w i h j := by classical simp [predecessors]

noncomputable def hit {n : ℕ} {J : Type} (w : Fin n → J → ℝ) (i : Fin n) (j : J) (B : Finset (Fin n)) : ℝ := by
  classical
  exact if ∃ h ∈ B, h ∈ predecessors w i j then w i j else 0

noncomputable def damage {n : ℕ} {J : Type} [Fintype J] (w : Fin n → J → ℝ) (i : Fin n) (B : Finset (Fin n)) : ℝ :=
  ∑ j, hit w i j B

private theorem hit_nonneg {n : ℕ} {J : Type} {w : Fin n → J → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (i : Fin n) (j : J) (B : Finset (Fin n)) : 0 ≤ hit w i j B := by
  classical
  unfold hit
  split <;> simp [hw]

private theorem hit_mono {n : ℕ} {J : Type} {w : Fin n → J → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (i : Fin n) (j : J) {B C : Finset (Fin n)} (h : B ⊆ C) :
    hit w i j B ≤ hit w i j C := by
  classical
  unfold hit
  split_ifs with hb hc hc
  · rfl
  · exact False.elim (hc (by obtain ⟨k, hk, hk2⟩ := hb; exact ⟨k, h hk, hk2⟩))
  · exact hw i j
  · rfl

private theorem damage_mono {n : ℕ} {J : Type} [Fintype J] {w : Fin n → J → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (i : Fin n) {B C : Finset (Fin n)} (h : B ⊆ C) :
    damage w i B ≤ damage w i C :=
  sum_le_sum (fun j _ => hit_mono hw i j h)

private theorem exists_first {n : ℕ} {J : Type} (w : Fin n → J → ℝ) (j : J)
    (B : Finset (Fin n)) (hn : B.Nonempty) :
    ∃ u ∈ B, ∀ i ∈ B, i = u ∨ earlier w i u j := by
  classical
  induction B using Finset.induction_on with
  | empty => simp at hn
  | @insert a B ha ih =>
    by_cases hB : B.Nonempty
    · obtain ⟨u, hu, hf⟩ := ih hB
      have hau : a ≠ u := fun hh => ha (hh ▸ hu)
      rcases earlier_total hau j with h | h
      · refine ⟨u, mem_insert_of_mem hu, ?_⟩
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact Or.inr h
        · exact hf i hi
      · refine ⟨a, mem_insert_self _ _, ?_⟩
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact Or.inl rfl
        · rcases hf i hi with rfl | hi
          · exact Or.inr h
          · exact Or.inr (earlier_trans hi h)
    · rw [not_nonempty_iff_eq_empty.mp hB]
      simp

/-- Average weighted disagreements over uniform labels to bound the weight
below the first row in one column. -/
private theorem column_loss {n : ℕ} {J : Type} (w : Fin n → J → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (j : J) (B : Finset (Fin n)) (ans : (Fin n → Bool) → Bool) :
    (Fintype.card (Fin n → Bool) : ℝ) * (∑ i ∈ B, hit w i j B) ≤
      4 * ∑ b : Fin n → Bool, ∑ i ∈ B, w i j * mismatch (b i) (ans b) := by
  classical
  let T := ∑ i ∈ B, w i j
  let N : ℝ := Fintype.card (Fin n → Bool)
  let E := fun b : Fin n → Bool => ∑ i ∈ B, w i j * mismatch (b i) (ans b)
  let L := ∑ i ∈ B, hit w i j B
  change N * L ≤ 4 * ∑ b, E b
  have hT : 0 ≤ T := sum_nonneg (fun i _ => hw i j)
  have hE : 0 ≤ ∑ b, E b := sum_nonneg (fun b _ => sum_nonneg (fun i _ =>
    mul_nonneg (hw i j) (mismatch_nonneg _ _)))
  rcases hT.eq_or_lt with hzero | hpos
  · have hl : L ≤ T := sum_le_sum (fun i _ => by
      unfold hit
      split <;> simp [hw])
    exact (mul_nonpos_of_nonneg_of_nonpos (by dsimp [N]; positivity) (hzero ▸ hl)).trans (by positivity)
  have hB : B.Nonempty := by
    by_contra h
    simp [T, not_nonempty_iff_eq_empty.mp h] at hpos
  obtain ⟨u, hu, hfirst⟩ := exists_first w j B hB
  have hmax (i : Fin n) (hi : i ∈ B) : w i j ≤ w u j := by
    rcases hfirst i hi with rfl | h
    · rfl
    · exact earlier_le h
  have hL : L = T - w u j := by
    have hmiss : ¬ ∃ h ∈ B, h ∈ predecessors w u j := by
      rintro ⟨i, hi, hh⟩
      rw [mem_predecessors] at hh
      rcases hfirst i hi with rfl | hf
      · exact earlier_irrefl _ _ _ hh
      · exact earlier_irrefl _ _ _ (earlier_trans hh hf)
    dsimp [L, T]
    rw [← sum_erase_add B (fun i => hit w i j B) hu, ← sum_erase_add B (fun i => w i j) hu]
    have hEq : ∑ i ∈ B.erase u, hit w i j B = ∑ i ∈ B.erase u, w i j := by
      apply sum_congr rfl
      intro i hi
      have hf := (hfirst i (mem_of_mem_erase hi)).resolve_left (ne_of_mem_erase hi)
      unfold hit
      simp [show ∃ h ∈ B, h ∈ predecessors w i j from ⟨u, hu, mem_predecessors.mpr hf⟩]
    rw [hEq]
    simp [hit, hmiss]
  let P := fun b : Fin n → Bool => ∑ i ∈ B, ∑ h ∈ B, (w i j * w h j) * mismatch (b i) (b h)
  have hpoint (b : Fin n → Bool) : P b ≤ 2 * T * E b := by
    calc
      P b ≤ ∑ i ∈ B, ∑ h ∈ B, (w i j * w h j) *
          (mismatch (b i) (ans b) + mismatch (b h) (ans b)) := by
        exact sum_le_sum (fun i _ => sum_le_sum (fun h _ =>
          mul_le_mul_of_nonneg_left (mismatch_triangle _ _ _) (mul_nonneg (hw i j) (hw h j))))
      _ = 2 * T * E b := by
        simp only [mul_add, sum_add_distrib]
        have h1 (i : Fin n) : (∑ h ∈ B, w i j * w h j * mismatch (b i) (ans b)) =
            (w i j * mismatch (b i) (ans b)) * T := by
          rw [mul_sum]
          apply sum_congr rfl
          intro h hh
          ring
        have h2 (i : Fin n) : (∑ h ∈ B, w i j * w h j * mismatch (b h) (ans b)) =
            w i j * E b := by simp [E, mul_sum, mul_assoc]
        simp only [h1, h2, ← sum_mul]
        change E b * T + T * E b = _
        ring
  have hsumhi : (∑ b, P b) ≤ 2 * T * ∑ b, E b := by
    rw [mul_sum]
    exact sum_le_sum (fun b _ => hpoint b)
  have hsumlo : N / 2 * (T * L) ≤ ∑ b, P b := by
    have hinner (i : Fin n) (hi : i ∈ B) :
        (∑ h ∈ B, (w i j * w h j) * (if i = h then 0 else N / 2)) =
          N / 2 * (w i j * (T - w i j)) := by
      have he : (∑ h ∈ B.erase i, w h j) = T - w i j := by
        have h := sum_erase_add B (fun h => w h j) hi
        linarith
      rw [← sum_erase_add _ _ hi]
      simp only [ite_true, mul_zero, add_zero]
      rw [← he, mul_sum, mul_sum]
      apply sum_congr rfl
      intro h hh
      rw [ite_eq_right (Ne.symm (ne_of_mem_erase hh))]
      ring
    have heq : (∑ b, P b) = N / 2 * (∑ i ∈ B, w i j * (T - w i j)) := by
      unfold P
      rw [sum_comm]
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      simp_rw [← mul_sum, label_sum]
      exact hinner i hi
    rw [heq, hL]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [N]; positivity)
    change (∑ i ∈ B, w i j) * (T - w u j) ≤ _
    rw [sum_mul]
    exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (by linarith [hmax i hi]) (hw i j))
  apply le_of_mul_le_mul_left (a := T) _ hpos
  nlinarith [hsumlo.trans hsumhi]

private theorem scheme_expands {n r m : ℕ} {ε : ℝ} (Q : Scheme n r m ε)
    (B : Finset (Fin n)) (hB : B.card ≤ r) :
    ∑ i ∈ B, damage Q.w i B ≤ (4*ε) * B.card := by
  classical
  let N : ℝ := Fintype.card (Fin n → Bool)
  let A := fun b : Fin n → Bool => B.filter (fun i => b i = true)
  let f := fun (b : Fin n → Bool) i j => Q.w i j * mismatch (b i) (answer (Q.encode (A b)) j)
  have hN : 0 < N := by dsimp [N]; positivity
  have hrow (b : Fin n → Bool) (i : Fin n) (hi : i ∈ B) : ∑ j, f b i j ≤ ε := by
    have hl : decide (i ∈ A b) = b i := by cases hb : b i <;> simp [A, hi, hb]
    simpa only [f, hl] using Q.error (A b) ((card_filter_le _ _).trans hB) i
  have hcol (j : Outcome m) : N * (∑ i ∈ B, hit Q.w i j B) ≤
      4 * ∑ b, ∑ i ∈ B, f b i j := column_loss Q.w Q.nonneg j B _
  apply le_of_mul_le_mul_left (a := N) _ hN
  calc
    N * (∑ i ∈ B, damage Q.w i B) = ∑ j, N * ∑ i ∈ B, hit Q.w i j B := by
      unfold damage
      rw [sum_comm, mul_sum]
    _ ≤ ∑ j, 4 * ∑ b, ∑ i ∈ B, f b i j := sum_le_sum (fun j _ => hcol j)
    _ = 4 * ∑ b, ∑ i ∈ B, ∑ j, f b i j := by
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro b hb
      rw [sum_comm]
    _ ≤ N * ((4*ε) * B.card) := by
      have h : (∑ b : Fin n → Bool, ∑ i ∈ B, ∑ j, f b i j) ≤ ∑ _b : Fin n → Bool, ∑ _i ∈ B, ε :=
        sum_le_sum (fun b _ => sum_le_sum (fun i hi => hrow b i hi))
      calc
        _ ≤ 4 * (∑ _b : Fin n → Bool, ∑ _i ∈ B, ε) := mul_le_mul_of_nonneg_left h (by norm_num)
        _ = _ := by simp [N]; ring

section Expansion
variable {n r : ℕ} {J : Type} [Fintype J] {w : Fin n → J → ℝ} {θ : ℝ}

private theorem damage_nonneg (hw : ∀ i j, 0 ≤ w i j) (i : Fin n) (B : Finset (Fin n)) :
    0 ≤ damage w i B := sum_nonneg (fun j _ => hit_nonneg hw i j B)

private theorem damage_insert (hw : ∀ i j, 0 ≤ w i j) (hθ : 0 ≤ θ) (hr : 2 ≤ r)
    (hex : ∀ B : Finset (Fin n), B.card ≤ r → ∑ i ∈ B, damage w i B ≤ θ * B.card)
    (i h : Fin n) (B : Finset (Fin n)) : damage w i (insert h B) ≤ damage w i B + 2*θ := by
  classical
  have hpair (j : J) : hit w i j (insert h B) ≤ hit w i j B + hit w i j ({i,h} : Finset _) := by
    by_cases hh : h ∈ predecessors w i j
    · have hp : ∃ k ∈ ({i,h} : Finset _), k ∈ predecessors w i j := ⟨h, by simp, hh⟩
      have hi : ∃ k ∈ insert h B, k ∈ predecessors w i j := ⟨h, mem_insert_self _ _, hh⟩
      have h1 : hit w i j (insert h B) = w i j := ite_eq_left hi
      have h2 : hit w i j ({i,h} : Finset _) = w i j := ite_eq_left hp
      rw [h1, h2]
      linarith [hit_nonneg hw i j B]
    · have he : (∃ k ∈ insert h B, k ∈ predecessors w i j) ↔ (∃ k ∈ B, k ∈ predecessors w i j) := by
        constructor
        · rintro ⟨k, hk, hk2⟩
          rcases mem_insert.mp hk with rfl | hk
          · exact (hh hk2).elim
          · exact ⟨k, hk, hk2⟩
        · rintro ⟨k, hk, hp⟩
          exact ⟨k, mem_insert_of_mem hk, hp⟩
      have hn := hit_nonneg hw i j ({i,h} : Finset _)
      simpa only [hit, he, le_add_iff_nonneg_right] using hn
  have hp : ({i,h} : Finset _).card ≤ 2 := by
    by_cases he : i = h
    · simp [he]
    · simp [he]
  have hd : damage w i ({i,h} : Finset _) ≤ 2*θ := calc
    _ ≤ ∑ k ∈ ({i,h} : Finset _), damage w k ({i,h} : Finset _) :=
      single_le_sum (fun k _ => damage_nonneg hw k _) (by simp)
    _ ≤ θ * ({i,h} : Finset _).card := hex _ (hp.trans hr)
    _ ≤ 2*θ := by rw [mul_comm 2]; gcongr; exact_mod_cast hp
  calc
    _ ≤ ∑ j, (hit w i j B + hit w i j ({i,h} : Finset _)) := sum_le_sum (fun j _ => hpair j)
    _ = damage w i B + damage w i ({i,h} : Finset _) := sum_add_distrib
    _ ≤ _ := by linarith

private theorem few_targets (hw : ∀ i j, 0 ≤ w i j) (hθ : 0 < θ) (hr : 16 ≤ r)
    (hex : ∀ B : Finset (Fin n), B.card ≤ r → ∑ i ∈ B, damage w i B ≤ θ * B.card)
    (B : Finset (Fin n)) (hB : B.card ≤ r/2) :
    (univ.filter (fun i : Fin n => 8*θ ≤ damage w i B)).card ≤ r := by
  classical
  let G := univ.filter (fun i : Fin n => 8*θ ≤ damage w i B)
  by_contra h
  have hg : r/2 ≤ G.card := by change ¬ G.card ≤ r at h; omega
  obtain ⟨T, hTG, hT⟩ := exists_subset_card_eq hg
  let C := B ∪ T
  have hC : C.card ≤ r := by
    have hh := card_union_le B T
    dsimp [C]
    omega
  have ht : T ⊆ C := subset_union_right
  have hlow : (T.card : ℝ) * (8*θ) ≤ ∑ i ∈ C, damage w i C := calc
    _ = ∑ _i ∈ T, 8*θ := by simp
    _ ≤ ∑ i ∈ T, damage w i C := by
      apply sum_le_sum
      intro i hi
      exact (mem_filter.mp (hTG hi)).2.trans (damage_mono hw i subset_union_left)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => damage_nonneg hw i C)
  have hcast : (C.card : ℝ) ≤ r := by exact_mod_cast hC
  have hhigh := (hex C hC).trans (mul_le_mul_of_nonneg_left hcast hθ.le)
  have hnat : r < 8 * T.card := by omega
  have hreal : (r : ℝ) < 8 * T.card := by exact_mod_cast hnat
  nlinarith [mul_lt_mul_of_pos_right hreal hθ, hlow.trans hhigh]

end Expansion

private noncomputable def rankOf {n : ℕ} {J : Type} (w : Fin n → J → ℝ) (i : Fin n) (j : J) : ℕ :=
  (predecessors w i j).card

private theorem rank_strict {n : ℕ} {J : Type} {w : Fin n → J → ℝ} {i h : Fin n} {j : J}
    (hh : earlier w i h j) : rankOf w h j < rankOf w i j := by
  classical
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  constructor
  · intro k hk
    exact mem_predecessors.mpr (earlier_trans hh (mem_predecessors.mp hk))
  · intro he
    exact earlier_irrefl w h j (mem_predecessors.mp (he ▸ mem_predecessors.mpr hh))

private theorem rank_injective {n : ℕ} {J : Type} (w : Fin n → J → ℝ) (j : J) :
    Function.Injective (fun i => rankOf w i j) := by
  intro i h he
  change rankOf w i j = rankOf w h j at he
  by_contra hne
  rcases earlier_total (w := w) hne j with hh | hh
  · have := rank_strict hh; omega
  · have := rank_strict hh; omega

-- The increments of this function pay the logarithmic charges of distinct ranks.
private noncomputable def charge (A : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else k * (1 + Real.log (A/k))

private theorem charge_le (A : ℝ) (hA : 0 < A) (k : ℕ) : charge A k ≤ A := by
  by_cases hk : k = 0
  · simpa [charge, hk] using hA.le
  · have hp : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hl := Real.log_le_sub_one_of_pos (div_pos hA hp)
    have h := mul_le_mul_of_nonneg_left hl hp.le
    have he : (k : ℝ) * (A / k) = A := by field_simp
    simp only [charge, ite_eq_right hk]
    linarith [mul_add (k : ℝ) 1 (Real.log (A/k)), mul_sub (k : ℝ) (A/k) 1]

private theorem charge_step (A : ℝ) (hA : 0 < A) (k : ℕ) :
    Real.log (A / (k+1 : ℕ)) ≤ charge A (k+1) - charge A k := by
  by_cases hk : k = 0
  · subst k; simp [charge]
  have hp : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hq : 0 < (k : ℝ) + 1 := by positivity
  have hlog : Real.log (A / k) = Real.log (A / ((k : ℝ)+1)) + Real.log (((k : ℝ)+1) / k) := by
    rw [← Real.log_mul (div_ne_zero hA.ne.symm hq.ne.symm) (div_ne_zero hq.ne.symm hp.ne.symm)]
    congr 1
    field_simp
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  have he : (k : ℝ) * (((k : ℝ)+1) / k) = (k : ℝ)+1 := by field_simp
  simp [charge, hk, hlog]
  nlinarith only [h, he]

private def kept {n : ℕ} {J : Type} (w : Fin n → J → ℝ) (A D : ℝ) (i : Fin n) (j : J) : Prop :=
  (rankOf w i j : ℝ) * Real.exp (D * w i j) ≥ A

private theorem reject_column {n : ℕ} {J : Type} [Fintype J] {w : Fin n → J → ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i, ∑ j, w i j = 1) {A D : ℝ} (hA : 0 < A) (hD : 0 < D)
    (j : J) : (∑ i ∈ univ.filter (fun i => ¬ kept w A D i j), w i j) ≤ 1 + A/D := by
  classical
  let R := univ.filter (fun i => ¬ kept w A D i j)
  let P := R.filter (fun i => rankOf w i j ≠ 0)
  let Z := R.filter (fun i => rankOf w i j = 0)
  have hsplit : (∑ i ∈ Z, w i j) + (∑ i ∈ P, w i j) = ∑ i ∈ R, w i j :=
    sum_filter_add_sum_filter_not R (fun i => rankOf w i j = 0) _
  have hz : (∑ i ∈ Z, w i j) ≤ 1 := by
    have hc : Z.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi h hh
      exact rank_injective w j ((mem_filter.mp hi).2.trans (mem_filter.mp hh).2.symm)
    calc
      _ ≤ ∑ _i ∈ Z, (1 : ℝ) := sum_le_sum (fun i _ => weight_le_one hw hs i j)
      _ ≤ 1 := by simpa using (show (Z.card : ℝ) ≤ 1 by exact_mod_cast hc)
  let K := ⌊A⌋₊
  let idx := fun i => rankOf w i j - 1
  let g := fun k : ℕ => charge A (k+1) - charge A k
  have hstep (i : Fin n) (hi : i ∈ P) : rankOf w i j = idx i + 1 := by
    have hp := (mem_filter.mp hi).2
    change rankOf w i j = rankOf w i j - 1 + 1
    omega
  have hlog (i : Fin n) (hi : i ∈ P) : D * w i j ≤ Real.log (A / (rankOf w i j : ℝ)) := by
    have hrank : 0 < (rankOf w i j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (mem_filter.mp hi).2
    have hrej : (rankOf w i j : ℝ) * Real.exp (D * w i j) < A := lt_of_not_ge (mem_filter.mp (mem_filter.mp hi).1).2
    apply le_of_lt
    rw [← Real.exp_lt_exp, Real.exp_log (div_pos hA hrank)]
    exact (lt_div_iff₀ hrank).mpr (by simpa [mul_comm] using hrej)
  have hidx (i : Fin n) (hi : i ∈ P) : idx i ∈ range K := by
    have h := (Real.log_nonneg_iff (div_pos hA (by rw [hstep i hi]; positivity))).mp
      ((mul_nonneg hD.le (hw i j)).trans (hlog i hi))
    have hrank : (rankOf w i j : ℝ) ≤ A := by
      simpa using (le_div_iff₀ (by rw [hstep i hi]; positivity)).mp h
    have hk : rankOf w i j ≤ K := (Nat.le_floor_iff hA.le).mpr hrank
    have he := hstep i hi
    exact mem_range.mpr (by omega)
  have hbound : ∑ i ∈ P, D * w i j ≤ ∑ k ∈ range K, g k := by
    apply sum_le_sum_of_injOn idx
    · intro i hi h hh he
      exact rank_injective w j (by change rankOf w i j = rankOf w h j; rw [hstep i hi, hstep h hh, he])
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      exact hidx i hi
    · intro i hi
      have hl := hlog i hi
      rw [hstep i hi] at hl
      exact hl.trans (charge_step A hA (idx i))
    · intro k hk _
      have hka : (k+1 : ℕ) ≤ K := by have := mem_range.mp hk; omega
      have hc : ((k+1 : ℕ) : ℝ) ≤ A := ((Nat.le_floor_iff hA.le).mp hka)
      exact (Real.log_nonneg ((one_le_div (by positivity)).mpr hc)).trans (charge_step A hA k)
  have hh : (∑ i ∈ P, w i j) ≤ A/D := by
    apply (le_div_iff₀ hD).mpr
    rw [mul_comm, mul_sum]
    apply hbound.trans
    rw [sum_range_sub]
    simpa [charge] using charge_le A hA K
  change (∑ i ∈ R, w i j) ≤ _
  rw [← hsplit]
  exact add_le_add hz hh

section Transport
variable {n r : ℕ} {J : Type} [Fintype J] {w : Fin n → J → ℝ} {θ A D p : ℝ}

private theorem many_retained (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i, ∑ j, w i j = 1)
    (hA : 0 < A) (hD : 0 < D) (hbudget : (Fintype.card J : ℝ) * (1+A/D) ≤ n/8) :
    (n : ℝ)/2 ≤ ((univ.filter (fun i => (1/2 : ℝ) ≤ ∑ j ∈ univ.filter (kept w A D i), w i j)).card : ℝ) := by
  classical
  let G := univ.filter (fun i => (1/2 : ℝ) ≤ ∑ j ∈ univ.filter (kept w A D i), w i j)
  let R := univ.filter (fun i : Fin n => i ∉ G)
  let f := fun i j => if ¬ kept w A D i j then w i j else 0
  have hnon (i : Fin n) (j : J) : 0 ≤ f i j := by unfold f; split <;> simp [hw]
  have htotal : ∑ i, ∑ j, f i j ≤ n/8 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _j : J, (1 + A/D) := by
        apply sum_le_sum
        intro j hj
        simpa only [f, sum_filter] using reject_column hw hs hA hD j
      _ ≤ _ := by simpa only [sum_const, card_univ, nsmul_eq_mul] using hbudget
  have hrow (i : Fin n) (hi : i ∈ R) : (1/2 : ℝ) ≤ ∑ j, f i j := by
    have hbad : ¬ (1/2 : ℝ) ≤ ∑ j ∈ univ.filter (kept w A D i), w i j := by
      simpa [R, G] using hi
    have h := sum_filter_add_sum_filter_not (univ : Finset J) (kept w A D i) (w i)
    rw [hs, sum_filter (p := fun j => ¬ kept w A D i j)] at h
    change _ + (∑ j, f i j) = _ at h
    linarith
  have hR : (R.card : ℝ) * (1/2) ≤ n/8 := calc
    _ = ∑ _i ∈ R, (1/2 : ℝ) := by simp
    _ ≤ ∑ i ∈ R, ∑ j, f i j := sum_le_sum hrow
    _ ≤ ∑ i, ∑ j, f i j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sum_nonneg (fun j _ => hnon i j))
    _ ≤ _ := htotal
  have hc : G.card + R.card = n := by
    have he := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => i ∈ G)
    simpa [R] using he
  have hcast : (G.card : ℝ) + R.card = n := by exact_mod_cast hc
  have hn : (0 : ℝ) ≤ n := by positivity
  change _ ≤ (G.card : ℝ)
  linarith

private theorem transport (hw : ∀ i j, 0 ≤ w i j) (hθ : 0 < θ) (hθsmall : θ ≤ 1/64) (hr : 2 ≤ r)
    (hex : ∀ B : Finset (Fin n), B.card ≤ r → ∑ i ∈ B, damage w i B ≤ θ * B.card)
    (hp : 0 < p) (hA : 0 < A) (hD : 0 < D) (hpA : 512*θ ≤ p*A)
    (i : Fin n) (hmass : (1/2 : ℝ) ≤ ∑ j ∈ univ.filter (kept w A D i), w i j) :
    (∑ B : Finset (Fin n), p^B.card) / (2 * Real.exp (D * (10*θ))) ≤
      ∑ B ∈ (univ : Finset (Finset (Fin n))).filter (fun B => 8*θ ≤ damage w i B), p^B.card := by
  classical
  let V := fun B : Finset (Fin n) => p^B.card * Real.exp (D * min (damage w i B) (10*θ))
  let bad := fun B : Finset (Fin n) => damage w i B < 8*θ
  let active := fun B j => bad B ∧ kept w A D i j ∧ ¬ ∃ h ∈ B, h ∈ predecessors w i j
  let U := fun j => ((univ : Finset (Finset (Fin n))) ×ˢ (univ : Finset (Fin n))).filter
    (fun x => active x.1 j ∧ x.2 ∈ predecessors w i j)
  let target := fun x : Finset (Fin n) × Fin n => insert x.2 x.1
  let flow := fun j (x : Finset (Fin n) × Fin n) => V x.1 * w i j / (rankOf w i j : ℝ)
  let incoming := fun j C => if damage w i C ≤ 10*θ then V C * hit w i j C / (p*A) else 0
  have hV (B : Finset (Fin n)) : 0 ≤ V B := by dsimp [V]; positivity
  have hsend {j : J} {x : Finset (Fin n) × Fin n} (hx : x ∈ U j) :
      active x.1 j ∧ x.2 ∈ predecessors w i j := (mem_filter.mp hx).2
  have hposrank {j : J} (hk : kept w A D i j) : 0 < (rankOf w i j : ℝ) := by
    have h : 0 ≤ (rankOf w i j : ℝ) := by positivity
    rcases h.eq_or_lt with hz | hh
    · unfold kept at hk
      rw [← hz, zero_mul] at hk
      linarith
    · exact hh
  -- A receiver has exactly one earlier row in a column that sent it mass.
  have hinj (j : J) : Set.InjOn target ↑(U j) := by
    rintro ⟨B,h⟩ hB ⟨C,k⟩ hC he
    change insert h B = insert k C at he
    have hb := hsend hB
    have hc := hsend hC
    have hh : h ∈ insert k C := he ▸ mem_insert_self h B
    have hhk := (mem_insert.mp hh).resolve_right (fun hh => hc.1.2.2 ⟨h, hh, hb.2⟩)
    subst k
    have hbno : h ∉ B := fun hh => hb.1.2.2 ⟨h, hh, hb.2⟩
    have hcno : h ∉ C := fun hh => hc.1.2.2 ⟨h, hh, hc.2⟩
    have heq : B = C := by
      have hErase := congrArg (fun T : Finset (Fin n) => T.erase h) he
      simpa [erase_insert, hbno, hcno] using hErase
    subst C
    rfl
  have hflow (j : J) (x : Finset (Fin n) × Fin n) (hx : x ∈ U j) :
      flow j x ≤ incoming j (target x) := by
    rcases x with ⟨B,h⟩
    obtain ⟨⟨hb, hk, hno⟩, hh⟩ := hsend hx
    let C := insert h B
    have hB : damage w i B < 8*θ := hb
    have hC : damage w i C ≤ 10*θ := by
      have hc := damage_insert hw hθ.le hr hex i h B
      change damage w i C ≤ _ at hc
      linarith
    have hnB : h ∉ B := fun hm => hno ⟨h, hm, hh⟩
    have hhit : hit w i j C = w i j := ite_eq_left ⟨h, mem_insert_self _ _, hh⟩
    have hunhit : hit w i j B = 0 := ite_eq_right hno
    have hdiff : w i j ≤ damage w i C - damage w i B := by
      unfold damage
      rw [← sum_sub_distrib]
      calc
        _ = hit w i j C - hit w i j B := by rw [hhit, hunhit, sub_zero]
        _ ≤ _ := single_le_sum (fun k _ => sub_nonneg.mpr (hit_mono hw i k (subset_insert h B))) (mem_univ j)
    have hv : V C = V B * (p * Real.exp (D * (damage w i C - damage w i B))) := by
      have hbcap : damage w i B ≤ 10*θ := by linarith
      have hceq : C.card = B.card+1 := card_insert_of_notMem hnB
      have hsplit : D * damage w i C = D * damage w i B + D * (damage w i C - damage w i B) := by ring
      dsimp only [V]
      rw [min_eq_left hC, min_eq_left hbcap, hceq, pow_succ, hsplit, Real.exp_add]
      ring
    have hm : p*A ≤ p * (Real.exp (D * (damage w i C - damage w i B)) * (rankOf w i j : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff hD.le)
      exact (show A ≤ _ from hk).trans (by rw [mul_comm]; gcongr)
    have hmul : V B * (p*A) ≤ V C * (rankOf w i j : ℝ) := by
      rw [hv]
      calc
        _ ≤ V B * (p * (Real.exp (D * (damage w i C - damage w i B)) * (rankOf w i j : ℝ))) :=
          mul_le_mul_of_nonneg_left hm (hV B)
        _ = _ := by ring
    change V B * w i j / (rankOf w i j : ℝ) ≤ incoming j C
    dsimp only [incoming]
    rw [ite_eq_left hC, hhit]
    apply (div_le_div_iff₀ (hposrank hk) (mul_pos hp hA)).mpr
    calc
      _ = (V B * (p*A)) * w i j := by ring
      _ ≤ (V C * (rankOf w i j : ℝ)) * w i j := mul_le_mul_of_nonneg_right hmul (hw i j)
      _ = _ := by ring
  have hupper (j : J) : ∑ x ∈ U j, flow j x ≤ ∑ C, incoming j C := by
    apply sum_le_sum_of_injOn target (hinj j) (subset_univ _) (hflow j)
    intro C _ _
    dsimp only [incoming]
    split
    · exact div_nonneg (mul_nonneg (hV C) (hit_nonneg hw i j C)) (mul_nonneg hp.le hA.le)
    · rfl
  have hout (j : J) : ∑ x ∈ U j, flow j x = ∑ B, if active B j then V B * w i j else 0 := by
    unfold U
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro B hB
    by_cases ha : active B j
    · simp only [ha, true_and, ite_true, flow]
      rw [← sum_filter]
      have hf : (univ.filter (fun h => h ∈ predecessors w i j)) = predecessors w i j := by ext h; simp
      rw [hf, sum_const, nsmul_eq_mul]
      change (rankOf w i j : ℝ) * (V B * w i j / (rankOf w i j : ℝ)) = _
      field_simp [(hposrank ha.2.1).ne.symm]
    · simp [ha]
  have hgain (B : Finset (Fin n)) : (if bad B then (3/8) * V B else 0) ≤
      ∑ j, if active B j then V B * w i j else 0 := by
    by_cases hb : bad B
    · have hpoint (j : J) : (if kept w A D i j then w i j else 0) ≤
          (if active B j then w i j else 0) + hit w i j B := by
        by_cases hk : kept w A D i j <;> by_cases hh : ∃ h ∈ B, h ∈ predecessors w i j <;>
          simp only [active, hb, hk, hh, hit, and_false, not_true_eq_false,
            not_false_eq_true, and_true, ite_true, ite_false, zero_add, add_zero, le_refl, hw]
      have hg := sum_le_sum (fun j (_ : j ∈ (univ : Finset J)) => hpoint j)
      rw [sum_add_distrib, ← sum_filter] at hg
      have hbound : (3/8 : ℝ) ≤ ∑ j, if active B j then w i j else 0 := by
        change damage w i B < 8*θ at hb
        change _ ≤ (∑ j, if active B j then w i j else 0) + damage w i B at hg
        linarith
      rw [ite_eq_left (show bad B from hb), mul_comm (3/8 : ℝ)]
      calc
        _ ≤ V B * ∑ j, if active B j then w i j else 0 := mul_le_mul_of_nonneg_left hbound (hV B)
        _ = _ := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j hj
          split <;> simp_all
    · rw [ite_eq_right hb]
      exact sum_nonneg (fun j _ => by split; exact mul_nonneg (hV B) (hw i j); rfl)
  have hreceiving (C : Finset (Fin n)) : (∑ j, incoming j C) ≤ (1/32) * V C := by
    by_cases hc : damage w i C ≤ 10*θ
    · simp only [incoming, hc, ite_true, div_eq_mul_inv]
      rw [← sum_mul, ← mul_sum, ← div_eq_mul_inv]
      apply (div_le_iff₀ (mul_pos hp hA)).mpr
      change V C * damage w i C ≤ _
      have hm : damage w i C ≤ (1/32) * (p*A) := by linarith
      calc
        _ ≤ V C * ((1/32) * (p*A)) := mul_le_mul_of_nonneg_left hm (hV C)
        _ = _ := by ring
    · simpa [incoming, hc] using (show 0 ≤ (1/32 : ℝ) * V C by positivity)
  let Good := (univ : Finset (Finset (Fin n))).filter (fun B => 8*θ ≤ damage w i B)
  let Bad := (univ : Finset (Finset (Fin n))).filter bad
  have hmove : (3/8 : ℝ) * (∑ B ∈ Bad, V B) ≤ (1/32) * ∑ C, V C := calc
    _ = ∑ B, if bad B then (3/8 : ℝ) * V B else 0 := by rw [mul_sum, sum_filter]
    _ ≤ ∑ B, ∑ j, if active B j then V B * w i j else 0 := sum_le_sum (fun B _ => hgain B)
    _ = ∑ j, ∑ x ∈ U j, flow j x := by rw [sum_comm]; exact sum_congr rfl (fun j _ => (hout j).symm)
    _ ≤ ∑ j, ∑ C, incoming j C := sum_le_sum (fun j _ => hupper j)
    _ ≤ _ := by rw [sum_comm, mul_sum]; exact sum_le_sum (fun C _ => hreceiving C)
  have hpartition : (∑ B ∈ Bad, V B) + (∑ B ∈ Good, V B) = ∑ B, V B := by
    simpa [Bad, Good, bad, not_lt] using sum_filter_add_sum_filter_not univ bad V
  have hbadnon : 0 ≤ ∑ B ∈ Bad, V B := sum_nonneg (fun B _ => hV B)
  have hmajor : (∑ B, V B) ≤ 2 * ∑ B ∈ Good, V B := by linarith
  have hbase (B : Finset (Fin n)) : p^B.card ≤ V B := by
    have he : 1 ≤ Real.exp (D * min (damage w i B) (10*θ)) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact mul_nonneg hD.le (le_min (damage_nonneg hw i B) (by positivity))
    simpa [V] using mul_le_mul_of_nonneg_left he (show 0 ≤ p^B.card by positivity)
  have hcap (B : Finset (Fin n)) : V B ≤ Real.exp (D * (10*θ)) * p^B.card := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le)) (by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  change (∑ B : Finset (Fin n), p^B.card) ≤ (∑ B ∈ Good, p^B.card) * (2 * Real.exp (D * (10*θ)))
  calc
    _ ≤ ∑ B, V B := sum_le_sum (fun B _ => hbase B)
    _ ≤ 2 * ∑ B ∈ Good, V B := hmajor
    _ ≤ 2 * ∑ B ∈ Good, Real.exp (D * (10*θ)) * p^B.card := by gcongr; exact hcap _
    _ = _ := by rw [← mul_sum]; ring

end Transport

private theorem subset_weight_sum (n : ℕ) (p : ℝ) :
    (∑ B : Finset (Fin n), p^B.card) = (1+p)^n := by
  classical
  have hp := prod_add (fun _ : Fin n => p) (fun _ => (1 : ℝ)) univ
  simpa [add_comm p 1, powerset_univ] using hp.symm

private theorem half_exp_le_two : Real.exp (1/2) ≤ 2 := by
  have hs : Real.exp (1/2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hp := Real.exp_pos (1/2)
  nlinarith [Real.exp_one_lt_d9, sq_nonneg (Real.exp (1/2) - 2)]

private theorem subset_tail {n r : ℕ} {p : ℝ} (hn : (0 : ℝ) < n)
    (hp : 0 < p) (hparam : p = (r : ℝ)/(64*n)) :
    (∑ B ∈ (univ : Finset (Finset (Fin n))).filter (fun B => r/2 < B.card), p^B.card) ≤
      Real.exp (-(7/32) * r) := by
  classical
  let F := (univ : Finset (Finset (Fin n))).filter (fun B => r/2 < B.card)
  change (∑ B ∈ F, p^B.card) ≤ _
  have hpoint (B : Finset (Fin n)) (hB : B ∈ F) : Real.exp ((r : ℝ)/4) * p^B.card ≤ (2*p)^B.card := by
    have hh : r/2 < B.card := (mem_filter.mp hB).2
    have hnat : r ≤ 2 * B.card := by omega
    have hreal : (r : ℝ) ≤ 2 * B.card := by exact_mod_cast hnat
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ Real.exp ((B.card : ℝ) * (1/2)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (1/2)^B.card := Real.exp_nat_mul _ _
      _ ≤ 2^B.card := pow_le_pow_left₀ (Real.exp_pos _).le half_exp_le_two _
  have hprod : Real.exp ((r : ℝ)/4) * (∑ B ∈ F, p^B.card) ≤ Real.exp ((r : ℝ)/32) := calc
    _ ≤ ∑ B ∈ F, (2*p)^B.card := by rw [mul_sum]; exact sum_le_sum hpoint
    _ ≤ ∑ B : Finset (Fin n), (2*p)^B.card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun B _ _ => by positivity)
    _ = (1+2*p)^n := subset_weight_sum _ _
    _ ≤ Real.exp (2*p)^n := by
      apply pow_le_pow_left₀ (by positivity)
      simpa [add_comm] using Real.add_one_le_exp (2*p)
    _ = _ := by
      rw [← Real.exp_nat_mul, hparam]
      congr 1
      field_simp
      ring
  apply le_of_mul_le_mul_left (a := Real.exp ((r : ℝ)/4)) _ (Real.exp_pos _)
  rw [← Real.exp_add]
  simpa only [show (r : ℝ)/4 + -(7/32) * r = r/32 by ring] using hprod

/-- Sum row bounds and use the expansion condition on small sets. The larger
sets are paid for by the binomial tail. -/
private theorem combine_rows {n r : ℕ} {J : Type} [Fintype J]
    {w : Fin n → J → ℝ} {θ A D p : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i, ∑ j, w i j = 1)
    (hθ : 0 < θ) (hθsmall : θ ≤ 1/64) (hr : 16 ≤ r)
    (hex : ∀ B : Finset (Fin n), B.card ≤ r → ∑ i ∈ B, damage w i B ≤ θ * B.card)
    (hn : (0 : ℝ) < n) (hp : 0 < p) (hparam : p = (r : ℝ)/(64*n))
    (hA : 0 < A) (hD : 0 < D) (hpA : 512*θ ≤ p*A)
    (hbudget : (Fintype.card J : ℝ) * (1+A/D) ≤ n/8) :
    1 / (4 * Real.exp (D * (10*θ))) ≤ (r : ℝ)/n + Real.exp (-(7/32)*r) := by
  classical
  let L := Real.exp (D * (10*θ))
  let Z := ∑ B : Finset (Fin n), p^B.card
  let G := univ.filter (fun i => (1/2 : ℝ) ≤ ∑ j ∈ univ.filter (kept w A D i), w i j)
  let K := fun B => (univ : Finset (Fin n)).filter (fun i => 8*θ ≤ damage w i B)
  let F := (univ : Finset (Finset (Fin n))).filter (fun B => r/2 < B.card)
  let f := fun (i : Fin n) (B : Finset (Fin n)) => if i ∈ K B then p^B.card else 0
  have hL : 0 < L := Real.exp_pos _
  have hZ : 1 ≤ Z := by
    rw [show Z = (1+p)^n from subset_weight_sum n p]
    exact one_le_pow₀ (by linarith)
  have hG : (n : ℝ)/2 ≤ (G.card : ℝ) := many_retained hw hs hA hD hbudget
  have hrow (i : Fin n) (hi : i ∈ G) : Z/(2*L) ≤ ∑ B, f i B := by
    have h := transport hw hθ hθsmall (by omega) hex hp hA hD hpA i (mem_filter.mp hi).2
    simpa [f, K, sum_filter, Z, L] using h
  have hsum (B : Finset (Fin n)) : (∑ i, f i B) = ((K B).card : ℝ) * p^B.card := by
    unfold f
    rw [← sum_filter]
    have he : univ.filter (fun i => i ∈ K B) = K B := by ext i; simp
    rw [he, sum_const, nsmul_eq_mul]
  have hlow : (n : ℝ)/2 * (Z/(2*L)) ≤ ∑ B, ((K B).card : ℝ) * p^B.card := calc
    _ ≤ (G.card : ℝ) * (Z/(2*L)) := mul_le_mul_of_nonneg_right hG (by positivity)
    _ = ∑ _i ∈ G, Z/(2*L) := by simp
    _ ≤ ∑ i ∈ G, ∑ B, f i B := sum_le_sum hrow
    _ ≤ ∑ i, ∑ B, f i B := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      sum_nonneg (fun B _ => by unfold f; split <;> positivity))
    _ = _ := by simp only [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Finset (Fin n)))), hsum]
  have hhigh : (∑ B, ((K B).card : ℝ) * p^B.card) ≤ (r : ℝ)*Z + n * (Real.exp (-(7/32)*r) * Z) := by
    have hk (B : Finset (Fin n)) : ((K B).card : ℝ) * p^B.card ≤
        (r : ℝ)*p^B.card + (if r/2 < B.card then n*p^B.card else 0) := by
      by_cases hh : r/2 < B.card
      · have hc : (K B).card ≤ n := by simpa using card_le_univ (K B)
        have hcR : ((K B).card : ℝ) ≤ n := by exact_mod_cast hc
        have hle := mul_le_mul_of_nonneg_right hcR (show 0 ≤ p^B.card by positivity)
        rw [ite_eq_left hh]
        linarith [show 0 ≤ (r : ℝ)*p^B.card by positivity]
      · have hc := few_targets hw hθ hr hex B (Nat.le_of_not_gt hh)
        have hcR : ((K B).card : ℝ) ≤ r := by exact_mod_cast hc
        simpa [hh] using mul_le_mul_of_nonneg_right hcR (show 0 ≤ p^B.card by positivity)
    calc
      _ ≤ ∑ B : Finset (Fin n), ((r : ℝ)*p^B.card + (if r/2 < B.card then n*p^B.card else 0)) := sum_le_sum (fun B _ => hk B)
      _ = (r : ℝ)*Z + n * (∑ B ∈ F, p^B.card) := by rw [sum_add_distrib, ← sum_filter, ← mul_sum, ← mul_sum]
      _ ≤ _ := by
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ hn.le
        exact (subset_tail hn hp hparam).trans (by simpa using mul_le_mul_of_nonneg_left hZ (Real.exp_pos (-(7/32)*(r : ℝ))).le)
  change 1 / (4 * L) ≤ (r : ℝ)/n + Real.exp (-(7/32)*r)
  apply le_of_mul_le_mul_left (a := (n : ℝ)*Z) _ (by positivity)
  convert hlow.trans hhigh using 1
  · field_simp
    norm_num
  · field_simp

private theorem log_ratio_ge_four {x : ℝ} (hx : 64 ≤ x) : 4 ≤ Real.log x := by
  have hfour : Real.exp 4 = Real.exp 1 ^ 4 := by simp
  have hpow : Real.exp 1 ^ 4 ≤ (11/4 : ℝ)^4 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 4
  have h : Real.exp 4 ≤ x := by rw [hfour]; linarith
  rw [← Real.log_exp 4]
  exact Real.log_le_log (Real.exp_pos _) h

private theorem extract_exponent {n r : ℕ} {X : ℝ} (hn : (0 : ℝ) < n) (hr : (0 : ℝ) < r)
    (hsize : 64 ≤ (n : ℝ)/r) (hr16 : (16 : ℝ) ≤ r)
    (h : 1/(4*Real.exp X) ≤ (r : ℝ)/n + Real.exp (-(7/32)*r)) :
    min (r : ℝ) (Real.log ((n : ℝ)/r)) ≤ 32*X := by
  let ℓ := Real.log ((n : ℝ)/r)
  let q := min ℓ ((7/32)*(r : ℝ))
  have hl : 4 ≤ ℓ := log_ratio_ge_four hsize
  have hq : (7/2 : ℝ) ≤ q := le_min (by linarith) (by linarith)
  have hq1 : q ≤ ℓ := min_le_left _ _
  have hq2 : q ≤ (7/32)*(r : ℝ) := min_le_right _ _
  have hratio : (r : ℝ)/n = Real.exp (-ℓ) := by
    rw [Real.exp_neg, show ℓ = Real.log ((n : ℝ)/r) from rfl, Real.exp_log (div_pos hn hr)]
    field_simp
  have hbound : 1/(4*Real.exp X) ≤ 2*Real.exp (-q) := calc
    _ ≤ (r : ℝ)/n + Real.exp (-(7/32)*r) := h
    _ ≤ Real.exp (-q) + Real.exp (-q) := by
      rw [hratio]
      exact add_le_add (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
    _ = _ := by ring
  have hx : Real.exp (-X) ≤ 8 * Real.exp (-q) := by
    have he : Real.exp (-X) = 4 * (1/(4*Real.exp X)) := by rw [Real.exp_neg]; field_simp
    rw [he]
    linarith
  have h8 : Real.log 8 ≤ 3 := by
    have htwo := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hh := Real.log_pow 2 3
    norm_num at hh
    linarith
  have hX : q/7 ≤ X := by
    rw [← Real.exp_log (show (0 : ℝ) < 8 by norm_num), ← Real.exp_add, Real.exp_le_exp] at hx
    linarith
  have hmin : min (r : ℝ) ℓ ≤ (32/7)*q := by
    rcases le_total ℓ ((7/32)*(r : ℝ)) with hh | hh
    · rw [show q = ℓ from min_eq_left hh]
      exact (min_le_right _ _).trans (by linarith)
    · rw [show q = (7/32)*(r : ℝ) from min_eq_right hh]
      exact (min_le_left _ _).trans (by linarith)
  exact hmin.trans (by linarith)

private theorem large_error_count {n r m : ℕ} {ε : ℝ} (Q : Scheme n r m ε)
    (hn : (0 : ℝ) < n) (hr : (0 : ℝ) < r) (hsize : 64*r ≤ n) (he : ε ≤ 1/4) :
    (r : ℝ) * Real.log ((n : ℝ)/r) / 2 ≤ m := by
  have hs : (64 : ℝ)*r ≤ n := by exact_mod_cast hsize
  have hden : (0 : ℝ) < 2*r := by positivity
  have hratio : 4 ≤ (n : ℝ)/r := (le_div_iff₀ hr).mpr (by linarith)
  have hbase : (n : ℝ)/2 ≤ ((n+1-r : ℕ) : ℝ) := by
    have hnat : n ≤ 2*(n+1-r) := by omega
    have hcast : (n : ℝ) ≤ 2*((n+1-r : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hfact : (r.factorial : ℝ) ≤ (r : ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have hchoose : ((n : ℝ)/(2*r))^r ≤ (n.choose r : ℝ) := calc
    _ ≤ (((n+1-r : ℕ) : ℝ) / r)^r := by
      apply pow_le_pow_left₀ (by positivity)
      rw [show (n : ℝ)/(2*r) = ((n : ℝ)/2)/r by ring]
      exact div_le_div_of_nonneg_right hbase hr.le
    _ ≤ ((n+1-r : ℕ) : ℝ)^r / (r.factorial : ℝ) := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfact
    _ ≤ _ := Nat.pow_le_choose r n
  have hbits : (n.choose r : ℝ) ≤ (2 : ℝ)^m := by exact_mod_cast choose_le_bits Q he
  have hl := Real.log_le_log (show 0 < ((n : ℝ)/(2*r))^r by positivity) (hchoose.trans hbits)
  rw [Real.log_pow, Real.log_pow] at hl
  have hl2 : Real.log ((n : ℝ)/(2*r)) = Real.log ((n : ℝ)/r) - Real.log 2 := by
    rw [show (n : ℝ)/(2*r) = ((n : ℝ)/r)/2 by ring,
      Real.log_div (div_ne_zero hn.ne.symm hr.ne.symm) (by norm_num)]
  have htwo := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h4 := Real.log_le_log (show (0 : ℝ) < 4 by norm_num) hratio
  have hlog4 := Real.log_pow 2 2
  norm_num at hlog4
  have hhalf : Real.log ((n : ℝ)/r) / 2 ≤ Real.log ((n : ℝ)/(2*r)) := by linarith
  have hm : (0 : ℝ) ≤ m := by positivity
  calc
    _ = (r : ℝ) * (Real.log ((n : ℝ)/r) / 2) := by ring
    _ ≤ (r : ℝ) * Real.log ((n : ℝ)/(2*r)) := mul_le_mul_of_nonneg_left hhalf hr.le
    _ ≤ (m : ℝ) * Real.log 2 := hl
    _ ≤ _ := by nlinarith only [htwo, hm, mul_le_mul_of_nonneg_left htwo hm]

/-- A randomized membership query can use any distribution on reads with Boolean
response maps and on constant responses. The encoder guarantee is required only
for input sets of size at most `r`. -/
theorem main {n r m : ℕ} {ε : ℝ} (hr : 16 ≤ r) (hn : 64*r ≤ n)
    (he : 0 < ε) (hemax : ε ≤ 1/4) (Q : Scheme n r m ε) :
    (m : ℝ) ≥ (1 / (2:ℝ)^40) * min (n:ℝ)
      ((r:ℝ) * min (r:ℝ) (Real.log ((n:ℝ)/r)) / ε^2) := by
  classical
  have hr16 : (16 : ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < r := by linarith
  have hnsize : (64 : ℝ)*r ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hratio : 64 ≤ (n : ℝ)/r := (le_div_iff₀ hrpos).mpr hnsize
  have hesq : 0 < ε^2 := by positivity
  let ℓ := Real.log ((n : ℝ)/r)
  let v := min (r : ℝ) ℓ
  have hℓ : 4 ≤ ℓ := log_ratio_ge_four hratio
  have hv : 0 ≤ v := le_min hrpos.le (by linarith)
  change (1 / (2:ℝ)^40) * min (n:ℝ) ((r:ℝ)*v / ε^2) ≤ m
  by_cases hsmall : ε ≤ 1/256
  · have hm : 1 ≤ m := bits_pos Q hemax (by omega) (by omega)
    let M : ℝ := Fintype.card (Outcome m)
    have hM : M = 4*(m : ℝ)+2 := by
      change (Fintype.card (Outcome m) : ℝ) = _
      exact_mod_cast outcome_card m
    have hMpos : 0 < M := by rw [hM]; positivity
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hMle : M ≤ 6*(m : ℝ) := by linarith
    by_cases hdim : (n : ℝ)/16 ≤ M
    · calc
        _ ≤ (1 / (2:ℝ)^40) * (n : ℝ) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ _ := by norm_num; linarith
    have hdimlt : M < (n : ℝ)/16 := lt_of_not_ge hdim
    let θ := 4*ε
    let p := (r : ℝ)/(64*n)
    let A := 32768*θ*(n : ℝ)/r
    let D := 16*A*M/(n : ℝ)
    have hθ : 0 < θ := by dsimp [θ]; positivity
    have hθsmall : θ ≤ 1/64 := by dsimp [θ]; linarith
    have hp : 0 < p := by dsimp [p]; positivity
    have hA : 0 < A := by dsimp [A]; positivity
    have hD : 0 < D := by dsimp [D]; positivity
    have hpA : 512*θ ≤ p*A := by
      have h : 512*θ = p*A := by dsimp [p, A]; field_simp; ring
      exact h.le
    have hbudget : M*(1+A/D) ≤ (n : ℝ)/8 := by
      have hAD : A/D = (n : ℝ)/(16*M) := by dsimp [D]; field_simp
      have hb : M*(1+A/D) = M+(n : ℝ)/16 := by rw [hAD]; field_simp
      linarith
    have hc := combine_rows Q.nonneg Q.total hθ hθsmall hr (scheme_expands Q) hnpos hp rfl hA hD hpA hbudget
    have hx := extract_exponent hnpos hrpos hratio hr16 hc
    change v ≤ 32*(D*(10*θ)) at hx
    have hDX : D*(10*θ) = 83886080 * M * ε^2 / (r : ℝ) := by
      dsimp [D, A, θ]
      field_simp
      ring
    rw [hDX] at hx
    have hmul := mul_le_mul_of_nonneg_left hx hrpos.le
    have hb : (r : ℝ)*v / ε^2 ≤ 2684354560 * M := by
      apply (div_le_iff₀ hesq).mpr
      calc
        _ ≤ (r : ℝ) * (32 * (83886080*M*ε^2 / (r : ℝ))) := hmul
        _ = _ := by field_simp; ring
    calc
      _ ≤ (1 / (2:ℝ)^40) * ((r : ℝ)*v / ε^2) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ (1 / (2:ℝ)^40) * (2684354560*M) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := by norm_num; linarith
  · have hlarge : (1/256 : ℝ) < ε := lt_of_not_ge hsmall
    have hcount := large_error_count Q hnpos hrpos hn hemax
    change (r : ℝ)*ℓ/2 ≤ m at hcount
    have hm : (0 : ℝ) ≤ m := by positivity
    have hvle : v ≤ ℓ := min_le_right _ _
    have hrv : (r : ℝ)*v ≤ 2*(m : ℝ) := by linarith [mul_le_mul_of_nonneg_left hvle hrpos.le]
    have hinv : 1 / ε^2 ≤ (65536 : ℝ) := by
      apply (div_le_iff₀ hesq).mpr
      nlinarith [sq_nonneg (ε - 1/256)]
    have hb : (r : ℝ)*v / ε^2 ≤ 131072 * (m : ℝ) := calc
      _ = ((r : ℝ)*v) * (1/ε^2) := by ring
      _ ≤ ((r : ℝ)*v) * 65536 := mul_le_mul_of_nonneg_left hinv (mul_nonneg hrpos.le hv)
      _ ≤ _ := by linarith
    calc
      _ ≤ (1 / (2:ℝ)^40) * ((r : ℝ)*v / ε^2) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ (1 / (2:ℝ)^40) * (131072*(m : ℝ)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := by norm_num; linarith

end OneProbeSharpError
