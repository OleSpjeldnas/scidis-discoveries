import KautzSingletonDD.Design
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Field.GeomSum

namespace KautzSingletonDD
open Finset

open Classical in
/-- Probability that a uniformly random `n`-subset of the finite pool `V` satisfies `E`. -/
noncomputable def uprob {α : Type*} (V : Finset α) (n : ℕ) (E : Finset α → Prop) : ℝ :=
  ((V.powersetCard n).filter E).card / ((V.card.choose n : ℕ) : ℝ)

section CovHelpers

variable {α : Type*}

open Classical in
/-- Number of `m`-subsets of `P` satisfying `E`. -/
noncomputable def cnt (P : Finset α) (m : ℕ) (E : Finset α → Prop) : ℕ :=
  ((P.powersetCard m).filter E).card

lemma uprob_eq_cnt (P : Finset α) (m : ℕ) (E : Finset α → Prop) :
    uprob P m E = (cnt P m E : ℝ) / ((P.card.choose m : ℕ) : ℝ) := rfl

lemma cnt_mono (P : Finset α) (m : ℕ) {E E' : Finset α → Prop}
    (h : ∀ T ⊆ P, T.card = m → E T → E' T) : cnt P m E ≤ cnt P m E' := by
  unfold cnt
  apply Finset.card_le_card
  intro T hT
  simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
  exact ⟨hT.1, h T hT.1.1 hT.1.2 hT.2⟩

lemma cnt_congr (P : Finset α) (m : ℕ) {E E' : Finset α → Prop}
    (h : ∀ T ⊆ P, T.card = m → (E T ↔ E' T)) : cnt P m E = cnt P m E' :=
  le_antisymm (cnt_mono P m fun T h1 h2 => (h T h1 h2).1)
    (cnt_mono P m fun T h1 h2 => (h T h1 h2).2)

lemma cnt_true (P : Finset α) (m : ℕ) : cnt P m (fun _ => True) = P.card.choose m := by
  unfold cnt
  simp [Finset.card_powersetCard]

lemma cnt_le (P : Finset α) (m : ℕ) (E : Finset α → Prop) : cnt P m E ≤ P.card.choose m := by
  rw [← cnt_true]; exact cnt_mono P m fun _ _ _ _ => trivial

lemma uprob_nonneg (P : Finset α) (m : ℕ) (E : Finset α → Prop) : 0 ≤ uprob P m E := by
  rw [uprob_eq_cnt]; positivity

lemma uprob_le_one (P : Finset α) (m : ℕ) (E : Finset α → Prop) : uprob P m E ≤ 1 := by
  rw [uprob_eq_cnt]
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast cnt_le P m E

variable [DecidableEq α]

/-- Conditioning on the trace `T ∩ B`. -/
lemma cnt_split (P B : Finset α) (hB : B ⊆ P) (m : ℕ) (Φ : Finset α → Finset α → Prop) :
    cnt P m (fun T => Φ (T ∩ B) (T \ B)) =
      ∑ S ∈ B.powerset, if S.card ≤ m then cnt (P \ B) (m - S.card) (Φ S) else 0 := by
  unfold cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun T => T ∩ B) (t := B.powerset)
    (fun T _ => by simp)]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.mem_powerset] at hS
  split_ifs with hm
  · apply Finset.card_nbij' (fun T => T \ B) (fun T' => T' ∪ S)
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
      obtain ⟨⟨⟨hTP, hTc⟩, hΦ⟩, hTS⟩ := hT
      refine ⟨⟨Finset.sdiff_subset_sdiff hTP le_rfl, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff, Finset.inter_comm, hTS, hTc]
      · rw [← hTS]; exact hΦ
    · intro T' hT'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT' ⊢
      obtain ⟨⟨hT'P, hT'c⟩, hΦ⟩ := hT'
      have hdisj : Disjoint T' S := by
        rw [Finset.disjoint_left]
        intro x hx hxS
        have := hT'P hx
        rw [Finset.mem_sdiff] at this
        exact this.2 (hS hxS)
      have e1 : (T' ∪ S) ∩ B = S := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxB⟩
          · exact absurd hxB (Finset.mem_sdiff.1 (hT'P hx)).2
          · exact hx
        · intro hx; exact ⟨Or.inr hx, hS hx⟩
      have e2 : (T' ∪ S) \ B = T' := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxB⟩
          · exact hx
          · exact absurd (hS hx) hxB
        · intro hx; exact ⟨Or.inl hx, (Finset.mem_sdiff.1 (hT'P hx)).2⟩
      refine ⟨⟨⟨Finset.union_subset (hT'P.trans Finset.sdiff_subset) (hS.trans hB), ?_⟩, ?_⟩, e1⟩
      · rw [Finset.card_union_of_disjoint hdisj, hT'c]; omega
      · rw [e1, e2]; exact hΦ
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter] at hT
      rw [← hT.2]
      exact Finset.sdiff_union_inter T B
    · intro T' hT'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT'
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact hx
        · exact absurd (hS hx) hxB
      · intro hx; exact ⟨Or.inl hx, (Finset.mem_sdiff.1 (hT'.1.1 hx)).2⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T hT hTS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    apply hm
    rw [← hTS, ← hT.1.2]
    exact Finset.card_le_card Finset.inter_subset_left

omit [DecidableEq α] in
lemma cnt_and_const (Q : Finset α) (j : ℕ) (p : Prop) [Decidable p] (E : Finset α → Prop) :
    cnt Q j (fun T => p ∧ E T) = if p then cnt Q j E else 0 := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]; exact cnt_congr Q j fun T _ _ => by simp
  · simp only [hp, ↓reduceIte]
    rw [cnt_congr Q j (E' := fun _ => False) fun T _ _ => by simp]
    unfold cnt; simp

/-- One-step double counting: `N_j (|Q| - j) ≤ N_{j+1} (j+1)` for an up-closed event. -/
lemma cnt_step (Q : Finset α) (j : ℕ) (Ψ : Finset α → Prop)
    (hΨ : ∀ T T', T ⊆ T' → Ψ T → Ψ T') :
    cnt Q j Ψ * (Q.card - j) ≤ cnt Q (j + 1) Ψ * (j + 1) := by
  unfold cnt
  apply Finset.card_mul_le_card_mul (fun T T' => T ⊆ T')
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨hTQ, hTc⟩, hΨT⟩ := hT
    have hinj : Set.InjOn (fun a => insert a T) ((Q \ T : Finset α) : Set α) := by
      intro a ha a' ha' h
      simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at ha ha'
      have : a ∈ insert a' T := by
        simp only at h; rw [← h]; exact Finset.mem_insert_self a T
      rcases Finset.mem_insert.1 this with h1 | h1
      · exact h1
      · exact absurd h1 ha.2
    have hcard : #((Q \ T).image (fun a => insert a T)) = Q.card - j := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset hTQ, hTc]
    rw [← hcard]
    apply Finset.card_le_card
    intro T' hT'
    rw [Finset.mem_image] at hT'
    obtain ⟨a, ha, rfl⟩ := hT'
    rw [Finset.mem_sdiff] at ha
    rw [Finset.mem_bipartiteAbove]
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨⟨Finset.insert_subset ha.1 hTQ, ?_⟩, hΨ T _ (Finset.subset_insert a T) hΨT⟩,
      Finset.subset_insert a T⟩
    rw [Finset.card_insert_of_notMem ha.2, hTc]
  · intro T' hT'
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT'
    calc #(Finset.bipartiteBelow (fun T T' => T ⊆ T') _ T')
        ≤ #(T'.powersetCard j) := by
          apply Finset.card_le_card
          intro T hT
          rw [Finset.mem_bipartiteBelow] at hT
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
          exact ⟨hT.2, hT.1.1.2⟩
      _ = j + 1 := by
          rw [Finset.card_powersetCard, hT'.1.2, Nat.choose_succ_self_right]

lemma cnt_cross_step (Q : Finset α) (j : ℕ) (Ψ : Finset α → Prop)
    (hΨ : ∀ T T', T ⊆ T' → Ψ T → Ψ T') :
    cnt Q j Ψ * Q.card.choose (j + 1) ≤ Q.card.choose j * cnt Q (j + 1) Ψ := by
  have h1 := cnt_step Q j Ψ hΨ
  have h2 := Nat.choose_succ_right_eq Q.card j
  refine le_of_mul_le_mul_right ?_ (Nat.succ_pos j)
  calc cnt Q j Ψ * Q.card.choose (j + 1) * (j + 1)
      = Q.card.choose j * (cnt Q j Ψ * (Q.card - j)) := by
        rw [mul_assoc, h2]; ring
    _ ≤ Q.card.choose j * (cnt Q (j + 1) Ψ * (j + 1)) := Nat.mul_le_mul_left _ h1
    _ = Q.card.choose j * cnt Q (j + 1) Ψ * (j + 1) := by ring

/-- `N_j / C_j ≤ N_m / C_m` for `j ≤ m`, cross-multiplied. -/
lemma cnt_cross (Q : Finset α) (Ψ : Finset α → Prop)
    (hΨ : ∀ T T', T ⊆ T' → Ψ T → Ψ T') {j m : ℕ} (hjm : j ≤ m) :
    cnt Q j Ψ * Q.card.choose m ≤ Q.card.choose j * cnt Q m Ψ := by
  induction m, hjm using Nat.le_induction with
  | base => rw [mul_comm]
  | succ m hjm ih =>
    have st := cnt_cross_step Q m Ψ hΨ
    by_cases hC : Q.card.choose m = 0
    · rw [Nat.choose_eq_zero_iff] at hC
      rw [Nat.choose_eq_zero_of_lt (by omega : Q.card < m + 1)]
      simp
    · refine le_of_mul_le_mul_right ?_ (Nat.pos_of_ne_zero hC)
      calc cnt Q j Ψ * Q.card.choose (m + 1) * Q.card.choose m
          = (cnt Q j Ψ * Q.card.choose m) * Q.card.choose (m + 1) := by ring
        _ ≤ (Q.card.choose j * cnt Q m Ψ) * Q.card.choose (m + 1) := Nat.mul_le_mul_right _ ih
        _ = Q.card.choose j * (cnt Q m Ψ * Q.card.choose (m + 1)) := by ring
        _ ≤ Q.card.choose j * (Q.card.choose m * cnt Q (m + 1) Ψ) := Nat.mul_le_mul_left _ st
        _ = Q.card.choose j * cnt Q (m + 1) Ψ * Q.card.choose m := by ring

lemma sum_powerset_split_empty (B : Finset α) (f : Finset α → ℕ) :
    ∑ S ∈ B.powerset, f S = (∑ S ∈ B.powerset, if S.Nonempty then f S else 0) + f ∅ := by
  rw [← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not B.powerset (fun S => S.Nonempty)]
  congr 1
  have : B.powerset.filter (fun S => ¬ S.Nonempty) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
  rw [this, Finset.sum_singleton]

lemma div_le_div_mul_div_aux {a h y Ω : ℝ} (hΩ : 0 ≤ Ω) (H : a * Ω ≤ h * y) : a / Ω ≤ h / Ω * (y / Ω) := by
  rcases hΩ.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [div_mul_div_comm, div_le_div_iff₀ h0 (by positivity)]
    nlinarith

/-- Negative correlation: hitting `B` and an up-closed event of the part outside `B`. -/
lemma uprob_hit_and_le (P B : Finset α) (hB : B ⊆ P) (m : ℕ) (Ψ : Finset α → Prop)
    (hΨ : ∀ T T', T ⊆ T' → Ψ T → Ψ T') :
    uprob P m (fun T => (T ∩ B).Nonempty ∧ Ψ (T \ B)) ≤
      uprob P m (fun T => (T ∩ B).Nonempty) * uprob P m (fun T => Ψ (T \ B)) := by
  set Q := P \ B with hQ
  -- g E S = count of the fibre over the trace `S`
  let g : (Finset α → Prop) → Finset α → ℕ := fun E S =>
    if S.card ≤ m then cnt Q (m - S.card) E else 0
  have hX : ∀ E : Finset α → Prop, cnt P m (fun T => (T ∩ B).Nonempty ∧ E (T \ B)) =
      ∑ S ∈ B.powerset, if S.Nonempty then g E S else 0 := by
    intro E
    have := cnt_split P B hB m (fun S T' => S.Nonempty ∧ E T')
    beta_reduce at this
    rw [this]
    apply Finset.sum_congr rfl
    intro S _
    rw [cnt_and_const]
    by_cases h1 : S.Nonempty <;> by_cases h2 : S.card ≤ m <;> simp [g, h1, h2, hQ]
  have hY : ∀ E : Finset α → Prop, cnt P m (fun T => E (T \ B)) =
      (∑ S ∈ B.powerset, if S.Nonempty then g E S else 0) + cnt Q m E := by
    intro E
    have := cnt_split P B hB m (fun _ T' => E T')
    beta_reduce at this
    rw [this]
    have h2 := sum_powerset_split_empty B (g E)
    simp only [g] at h2 ⊢
    rw [h2]
    simp
  have hXT : cnt P m (fun T => (T ∩ B).Nonempty) =
      ∑ S ∈ B.powerset, if S.Nonempty then g (fun _ => True) S else 0 := by
    rw [← hX]; exact cnt_congr P m fun T _ _ => by simp
  have hΩ : P.card.choose m =
      (∑ S ∈ B.powerset, if S.Nonempty then g (fun _ => True) S else 0) + Q.card.choose m := by
    rw [← cnt_true, ← cnt_true Q]
    exact hY (fun _ => True)
  -- key termwise inequality
  have hkey : cnt P m (fun T => (T ∩ B).Nonempty ∧ Ψ (T \ B)) * Q.card.choose m ≤
      cnt P m (fun T => (T ∩ B).Nonempty) * cnt Q m Ψ := by
    rw [hX, hXT, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro S _
    by_cases h1 : S.Nonempty
    · simp only [h1, ↓reduceIte, g]
      by_cases h2 : S.card ≤ m
      · simp only [h2, ↓reduceIte]
        rw [cnt_true]
        exact cnt_cross Q Ψ hΨ (Nat.sub_le m S.card)
      · simp [h2]
    · simp [h1]
  rw [uprob_eq_cnt, uprob_eq_cnt, uprob_eq_cnt]
  apply div_le_div_mul_div_aux (by positivity)
  rw [hΩ, hY Ψ, ← hXT]
  have := hkey
  have e : ∀ x y z w : ℕ, x * z ≤ y * w →
      (x : ℝ) * ((y + z : ℕ) : ℝ) ≤ y * ((x + w : ℕ) : ℝ) := by
    intro x y z w h
    have : (x : ℝ) * z ≤ y * w := by exact_mod_cast h
    push_cast
    nlinarith
  rw [hX Ψ] at this ⊢
  exact e _ _ _ _ this

omit [DecidableEq α] in
lemma uprob_congr (P : Finset α) (m : ℕ) {E E' : Finset α → Prop}
    (h : ∀ T ⊆ P, T.card = m → (E T ↔ E' T)) : uprob P m E = uprob P m E' := by
  rw [uprob_eq_cnt, uprob_eq_cnt, cnt_congr P m h]

omit [DecidableEq α] in
lemma uprob_mono (P : Finset α) (m : ℕ) {E E' : Finset α → Prop}
    (h : ∀ T ⊆ P, T.card = m → E T → E' T) : uprob P m E ≤ uprob P m E' := by
  rw [uprob_eq_cnt, uprob_eq_cnt]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast cnt_mono P m h

/-- Lemma O: hitting all of a family of disjoint bins. -/
lemma uprob_hit_all_le {ι : Type*} [DecidableEq ι] (P : Finset α) (m : ℕ) (B : ι → Finset α)
    (J : Finset ι) (q : ℝ) (hq : 0 ≤ q) (hBP : ∀ y ∈ J, B y ⊆ P)
    (hdisj : ∀ y ∈ J, ∀ y' ∈ J, y ≠ y' → Disjoint (B y) (B y'))
    (hhit : ∀ y ∈ J, uprob P m (fun T => (T ∩ B y).Nonempty) ≤ q) :
    uprob P m (fun T => ∀ y ∈ J, (T ∩ B y).Nonempty) ≤ q ^ J.card := by
  induction J using Finset.induction_on with
  | empty => simpa using uprob_le_one P m _
  | insert y J hy ih =>
    have hBP' : ∀ y' ∈ J, B y' ⊆ P := fun y' h => hBP y' (Finset.mem_insert_of_mem h)
    have hdisj' : ∀ y₁ ∈ J, ∀ y₂ ∈ J, y₁ ≠ y₂ → Disjoint (B y₁) (B y₂) :=
      fun y₁ h₁ y₂ h₂ => hdisj y₁ (Finset.mem_insert_of_mem h₁) y₂ (Finset.mem_insert_of_mem h₂)
    have hhit' : ∀ y' ∈ J, uprob P m (fun T => (T ∩ B y').Nonempty) ≤ q :=
      fun y' h => hhit y' (Finset.mem_insert_of_mem h)
    have hsd : ∀ T : Finset α, ∀ y' ∈ J, (T \ B y) ∩ B y' = T ∩ B y' := by
      intro T y' hy'
      have hd := hdisj y (Finset.mem_insert_self y J) y' (Finset.mem_insert_of_mem hy')
        (fun h => hy (h ▸ hy'))
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun h3 => Finset.disjoint_left.1 hd h3 h2⟩, h2⟩
    have e1 : uprob P m (fun T => ∀ y' ∈ insert y J, (T ∩ B y').Nonempty) =
        uprob P m (fun T => (T ∩ B y).Nonempty ∧
          (fun T' => ∀ y' ∈ J, (T' ∩ B y').Nonempty) (T \ B y)) := by
      apply uprob_congr
      intro T _ _
      simp only [Finset.forall_mem_insert]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun y' hy' => (hsd T y' hy').symm ▸ h2 y' hy'⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun y' hy' => hsd T y' hy' ▸ h2 y' hy'⟩
    have e2 : uprob P m (fun T => (fun T' => ∀ y' ∈ J, (T' ∩ B y').Nonempty) (T \ B y)) =
        uprob P m (fun T => ∀ y' ∈ J, (T ∩ B y').Nonempty) := by
      apply uprob_congr
      intro T _ _
      simp only
      constructor
      · intro h y' hy'; exact hsd T y' hy' ▸ h y' hy'
      · intro h y' hy'; exact (hsd T y' hy').symm ▸ h y' hy'
    rw [e1, Finset.card_insert_of_notMem hy, pow_succ']
    have hΨ : ∀ T T' : Finset α, T ⊆ T' → (∀ y' ∈ J, (T ∩ B y').Nonempty) →
        (∀ y' ∈ J, (T' ∩ B y').Nonempty) := by
      intro T T' hTT' h y' hy'
      exact (h y' hy').mono (Finset.inter_subset_inter_right hTT')
    have hc := uprob_hit_and_le P (B y) (hBP y (Finset.mem_insert_self y J)) m
      (fun T' => ∀ y' ∈ J, (T' ∩ B y').Nonempty) hΨ
    rw [e2] at hc
    exact hc.trans (mul_le_mul (hhit y (Finset.mem_insert_self y J)) (ih hBP' hdisj' hhit')
        (uprob_nonneg _ _ _) hq)

omit [DecidableEq α] in
/-- `C(p, m) (1 - b/L)^m ≤ C(p - β, m)` when `β ≤ b ≤ L` and `L + m ≤ p`. -/
lemma choose_sub_ge (p β : ℕ) (b L : ℝ) (hL : 0 < L) (hbL : b ≤ L) (hβ : (β : ℝ) ≤ b) :
    ∀ m : ℕ, L + m ≤ p → (p.choose m : ℝ) * (1 - b / L) ^ m ≤ ((p - β).choose m : ℝ)
  | 0, _ => by simp
  | m + 1, hp => by
    have hp' : L + m ≤ p := by push_cast at hp; linarith
    have ih := choose_sub_ge p β b L hL hbL hβ m hp'
    have hβm : β + m + 1 ≤ p := by
      have : (β : ℝ) + m + 1 ≤ p := by push_cast at hp; linarith
      exact_mod_cast this
    have h1 := Nat.choose_succ_right_eq (p - β) m
    have h2 := Nat.choose_succ_right_eq p m
    have h1' : (((p - β).choose (m + 1) : ℕ) : ℝ) * (m + 1) =
        ((p - β).choose m : ℝ) * ((p : ℝ) - β - m) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) h1
      simp only [Nat.cast_mul] at this
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    have h2' : ((p.choose (m + 1) : ℕ) : ℝ) * (m + 1) = (p.choose m : ℝ) * ((p : ℝ) - m) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) h2
      simp only [Nat.cast_mul] at this
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    have hx0 : 0 ≤ 1 - b / L := by
      rw [sub_nonneg, div_le_one hL]; exact hbL
    have hb0 : 0 ≤ b := le_trans (Nat.cast_nonneg _) hβ
    have hkey : ((p : ℝ) - m) * (1 - b / L) ≤ (p : ℝ) - β - m := by
      have hpm : L ≤ (p : ℝ) - m := by push_cast at hp; linarith
      have : b ≤ ((p : ℝ) - m) * (b / L) := by
        rw [mul_div_assoc', le_div_iff₀ hL]; nlinarith
      nlinarith
    have hpos : (0 : ℝ) < m + 1 := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    rw [h1', pow_succ]
    calc (p.choose (m + 1) : ℝ) * ((1 - b / L) ^ m * (1 - b / L)) * (m + 1)
        = ((p.choose (m + 1) : ℕ) : ℝ) * (m + 1) * ((1 - b / L) ^ m * (1 - b / L)) := by ring
      _ = ((p.choose m : ℝ) * (1 - b / L) ^ m) * (((p : ℝ) - m) * (1 - b / L)) := by
        rw [h2']; ring
      _ ≤ ((p - β).choose m : ℝ) * ((p : ℝ) - β - m) := by
        apply mul_le_mul ih hkey (mul_nonneg (by push_cast at hp; linarith) hx0)
        positivity

omit [DecidableEq α] in
lemma cnt_add_cnt_not (P : Finset α) (m : ℕ) (E : Finset α → Prop) :
    cnt P m E + cnt P m (fun T => ¬ E T) = P.card.choose m := by
  unfold cnt
  rw [Finset.card_filter_add_card_filter_not, Finset.card_powersetCard]

/-- Single bin: `P(T ∩ B ≠ ∅) ≤ 1 - (1 - b/L)^m`. -/
lemma uprob_hit_le (P B : Finset α) (hB : B ⊆ P) (m : ℕ) (b L : ℝ) (hL : 0 < L) (hbL : b ≤ L)
    (hβ : (B.card : ℝ) ≤ b) (hp : L + m ≤ P.card) :
    uprob P m (fun T => (T ∩ B).Nonempty) ≤ 1 - (1 - b / L) ^ m := by
  have hnot : cnt P m (fun T => ¬ (T ∩ B).Nonempty) = (P.card - B.card).choose m := by
    rw [← Finset.card_sdiff_of_subset hB, ← cnt_true]
    unfold cnt
    congr 1
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.not_nonempty_iff_eq_empty,
      Finset.subset_sdiff, and_true, Finset.disjoint_iff_inter_eq_empty]
    tauto
  have hsum := cnt_add_cnt_not P m (fun T => (T ∩ B).Nonempty)
  rw [hnot] at hsum
  have hge := choose_sub_ge P.card B.card b L hL hbL hβ m hp
  have hCpos : (0 : ℝ) < P.card.choose m := by
    have : m ≤ P.card := by
      have : (m : ℝ) ≤ P.card := by linarith
      exact_mod_cast this
    exact_mod_cast Nat.choose_pos this
  rw [uprob_eq_cnt, div_le_iff₀ hCpos]
  have : (cnt P m (fun T => (T ∩ B).Nonempty) : ℝ) + ((P.card - B.card).choose m : ℕ) =
      P.card.choose m := by exact_mod_cast hsum
  nlinarith

omit [DecidableEq α] in
lemma cnt_eq_uprob_mul (P : Finset α) (m : ℕ) (E : Finset α → Prop) :
    (cnt P m E : ℝ) = uprob P m E * (P.card.choose m : ℝ) := by
  rw [uprob_eq_cnt]
  rcases eq_or_ne (P.card.choose m) 0 with h | h
  · have := cnt_le P m E
    rw [h, Nat.le_zero] at this
    simp [this]
  · field_simp

/-- `C(c,r) C(v-c,n-r) ≤ C(v,n) (c n/(v-n))^r` for `r ≤ n < v`, `c ≤ v`. -/
lemma choose_mul_choose_le (c v n r : ℕ) (hrn : r ≤ n) (hnv : n < v) :
    (c.choose r : ℝ) * ((v - c).choose (n - r) : ℝ) ≤
      (v.choose n : ℝ) * ((c : ℝ) * n / ((v : ℝ) - n)) ^ r := by
  have hvn : (0 : ℝ) < (v : ℝ) - n := by
    have : (n : ℝ) < v := by exact_mod_cast hnv
    linarith
  by_cases hrc : r ≤ c
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  have hA : (v - c).choose (n - r) ≤ (v - r).choose (n - r) := Nat.choose_le_choose _ (by omega)
  have hB : v.choose n * n.choose r = v.choose r * (v - r).choose (n - r) := Nat.choose_mul hrn
  have hvr : (0 : ℝ) < v.choose r := by exact_mod_cast Nat.choose_pos (by omega)
  have hF0 : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hF1 : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hc := Nat.choose_le_pow_div (α := ℝ) r c
  have hn := Nat.choose_le_pow_div (α := ℝ) r n
  have hv := Nat.pow_le_choose (α := ℝ) r v
  have hv1 : (v : ℝ) - n ≤ ((v + 1 - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have : (r : ℝ) ≤ n := by exact_mod_cast hrn
    linarith
  set X : ℝ := (c : ℝ) * n / ((v : ℝ) - n) with hX
  have hX0 : 0 ≤ X := by positivity
  have hXv : X * ((v : ℝ) - n) = (c : ℝ) * n := by rw [hX]; field_simp
  -- `C(c,r) C(n,r) ≤ X^r C(v,r)`
  have hcore : (c.choose r : ℝ) * (n.choose r : ℝ) ≤ X ^ r * (v.choose r : ℝ) := by
    calc (c.choose r : ℝ) * (n.choose r : ℝ)
        ≤ ((c : ℝ) ^ r / r.factorial) * ((n : ℝ) ^ r / r.factorial) :=
          mul_le_mul hc hn (by positivity) (by positivity)
      _ = ((c : ℝ) ^ r * (n : ℝ) ^ r) / (r.factorial * r.factorial) := by
          rw [div_mul_div_comm]
      _ ≤ ((c : ℝ) ^ r * (n : ℝ) ^ r) / r.factorial := by
          apply div_le_div_of_nonneg_left (by positivity) hF0
          nlinarith
      _ = (X * ((v : ℝ) - n)) ^ r / r.factorial := by rw [hXv, mul_pow]
      _ = X ^ r * (((v : ℝ) - n) ^ r / r.factorial) := by rw [mul_pow, mul_div_assoc]
      _ ≤ X ^ r * ((((v + 1 - r : ℕ) : ℝ)) ^ r / r.factorial) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div_of_nonneg_right _ hF0.le
          exact pow_le_pow_left₀ hvn.le hv1 r
      _ ≤ X ^ r * (v.choose r : ℝ) := mul_le_mul_of_nonneg_left hv (by positivity)
  have hB' : (v.choose n : ℝ) * (n.choose r : ℝ) = (v.choose r : ℝ) * ((v - r).choose (n - r) : ℝ) := by
    exact_mod_cast hB
  have hA' : ((v - c).choose (n - r) : ℝ) ≤ ((v - r).choose (n - r) : ℝ) := by exact_mod_cast hA
  refine le_of_mul_le_mul_right ?_ hvr
  calc (c.choose r : ℝ) * ((v - c).choose (n - r) : ℝ) * (v.choose r : ℝ)
      ≤ (c.choose r : ℝ) * ((v - r).choose (n - r) : ℝ) * (v.choose r : ℝ) := by gcongr
    _ = (c.choose r : ℝ) * ((v.choose r : ℝ) * ((v - r).choose (n - r) : ℝ)) := by ring
    _ = (c.choose r : ℝ) * ((v.choose n : ℝ) * (n.choose r : ℝ)) := by rw [hB']
    _ = (v.choose n : ℝ) * ((c.choose r : ℝ) * (n.choose r : ℝ)) := by ring
    _ ≤ (v.choose n : ℝ) * (X ^ r * (v.choose r : ℝ)) := mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = (v.choose n : ℝ) * X ^ r * (v.choose r : ℝ) := by ring

lemma geom_sum_le_inv (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) (N : ℕ) :
    ∑ r ∈ Finset.range N, t ^ r ≤ 1 / (1 - t) := by
  have h := geom_sum_mul t N
  have hp := pow_nonneg h0 N
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end CovHelpers

/-- Coverage lemma. `R` uniform `n`-subset of `V`; tests `y ∈ Y` with membership `mem y s`.
Each pool element lies in at most `K` tests of `Y`; each test contains at most `b` pool elements;
two distinct tests share at most `c2` pool elements. With `Cn := |Y|^2 c2`,
`p' := 1 - (1 - b/(|V| - Cn - n))^n` and `t := n Cn / ((|V| - n) p'^K) < 1`,
`P(every test of Y contains an element of R) ≤ p'^|Y| / (1 - t)`. -/
theorem coverage_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (V : Finset α) (n : ℕ) (Y : Finset ι) (mem : ι → α → Prop) (K b c2 : ℕ)
    (hK : ∀ s ∈ V, ∀ Y' ⊆ Y, (∀ y ∈ Y', mem y s) → Y'.card ≤ K)
    (hb : ∀ y ∈ Y, ∀ B ⊆ V, (∀ s ∈ B, mem y s) → B.card ≤ b)
    (hc2 : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ∀ B ⊆ V, (∀ s ∈ B, mem y s ∧ mem y' s) → B.card ≤ c2)
    (hn : 1 ≤ n) (hb1 : 1 ≤ b)
    (hV : Y.card ^ 2 * c2 + n + b < V.card)
    (ht : (n : ℝ) * (Y.card ^ 2 * c2 : ℕ) /
        (((V.card : ℝ) - n) * (1 - (1 - (b : ℝ) / ((V.card : ℝ) - (Y.card ^ 2 * c2 : ℕ) - n)) ^ n) ^ K) < 1) :
    uprob V n (fun R => ∀ y ∈ Y, ∃ s ∈ R, mem y s) ≤
      (1 - (1 - (b : ℝ) / ((V.card : ℝ) - (Y.card ^ 2 * c2 : ℕ) - n)) ^ n) ^ Y.card /
      (1 - (n : ℝ) * (Y.card ^ 2 * c2 : ℕ) /
        (((V.card : ℝ) - n) * (1 - (1 - (b : ℝ) / ((V.card : ℝ) - (Y.card ^ 2 * c2 : ℕ) - n)) ^ n) ^ K)) := by
  classical
  set Cn : ℕ := Y.card ^ 2 * c2 with hCn
  set L : ℝ := (V.card : ℝ) - (Cn : ℝ) - n with hLdef
  set x : ℝ := 1 - (b : ℝ) / L with hx
  set p' : ℝ := 1 - x ^ n with hp'
  set t : ℝ := (n : ℝ) * (Cn : ℝ) / (((V.card : ℝ) - n) * p' ^ K) with ht_def
  -- real-number facts
  have hVr : (Cn : ℝ) + n + b < V.card := by exact_mod_cast hV
  have hb0 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hbL : (b : ℝ) < L := by rw [hLdef]; linarith
  have hL0 : 0 < L := by linarith
  have hx0 : 0 ≤ x := by
    rw [hx, sub_nonneg, div_le_one hL0]; exact hbL.le
  have hx1 : x < 1 := by
    have : 0 < (b : ℝ) / L := div_pos (by linarith) hL0
    rw [hx]; linarith
  have hxn : x ^ n < 1 := pow_lt_one₀ hx0 hx1 (by omega)
  have hp0 : 0 < p' := by rw [hp']; linarith
  have hp1 : p' ≤ 1 := by have := pow_nonneg hx0 n; rw [hp']; linarith
  have hpK : 0 < p' ^ K := pow_pos hp0 K
  have hnv : n < V.card := by omega
  have hvn : (0 : ℝ) < (V.card : ℝ) - n := by
    have : (n : ℝ) < V.card := by exact_mod_cast hnv
    linarith
  have t0 : 0 ≤ t := by rw [ht_def]; positivity
  have ht1 : t < 1 := ht
  -- combinatorial objects
  let C : Finset α := V.filter (fun s => 2 ≤ (Y.filter (fun y => mem y s)).card)
  let P : Finset α := V \ C
  let Bin : ι → Finset α := fun y => P.filter (mem y)
  let Y'' : Finset α → Finset ι := fun S => Y.filter (fun y => ∀ s ∈ S, ¬ mem y s)
  have hCV : C ⊆ V := Finset.filter_subset _ _
  have hCcard : C.card ≤ Cn := by
    have hCsub : C ⊆ Y.offDiag.biUnion
        (fun pr => V.filter (fun s => mem pr.1 s ∧ mem pr.2 s)) := by
      intro s hs
      simp only [C, Finset.mem_filter] at hs
      obtain ⟨hsV, h2⟩ := hs
      obtain ⟨y, hy, y', hy', hne⟩ := Finset.one_lt_card.1 (by omega :
        1 < (Y.filter (fun y => mem y s)).card)
      rw [Finset.mem_filter] at hy hy'
      rw [Finset.mem_biUnion]
      exact ⟨(y, y'), Finset.mem_offDiag.2 ⟨hy.1, hy'.1, hne⟩,
        Finset.mem_filter.2 ⟨hsV, hy.2, hy'.2⟩⟩
    calc C.card ≤ _ := Finset.card_le_card hCsub
      _ ≤ Y.offDiag.card * c2 := by
          apply Finset.card_biUnion_le_card_mul
          intro pr hpr
          rw [Finset.mem_offDiag] at hpr
          exact hc2 pr.1 hpr.1 pr.2 hpr.2.1 hpr.2.2 _ (Finset.filter_subset _ _)
            (fun s hs => (Finset.mem_filter.1 hs).2)
      _ ≤ Cn := by
          rw [Finset.offDiag_card, hCn, sq]
          exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hCle : C.card ≤ V.card := Finset.card_le_card hCV
  have hPcard : P.card = V.card - C.card := Finset.card_sdiff_of_subset hCV
  have hBinP : ∀ y, Bin y ⊆ P := fun y => Finset.filter_subset _ _
  have hBinb : ∀ y ∈ Y, (Bin y).card ≤ b := fun y hy =>
    hb y hy (Bin y) ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      (fun s hs => (Finset.mem_filter.1 hs).2)
  have hBindisj : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → Disjoint (Bin y) (Bin y') := by
    intro y hy y' hy' hne
    rw [Finset.disjoint_left]
    intro s hs hs'
    simp only [Bin, P, C, Finset.mem_filter, Finset.mem_sdiff] at hs hs'
    apply hs.1.2
    refine ⟨hs.1.1, ?_⟩
    calc 2 = ({y, y'} : Finset ι).card := (Finset.card_pair hne).symm
      _ ≤ _ := by
          apply Finset.card_le_card
          intro z hz
          rw [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.2 ⟨hy, hs.2⟩
          · exact Finset.mem_filter.2 ⟨hy', hs'.2⟩
  have hY'' : ∀ S ⊆ C, Y.card ≤ (Y'' S).card + K * S.card := by
    intro S hS
    have hsub : Y ⊆ Y'' S ∪ S.biUnion (fun s => Y.filter (fun y => mem y s)) := by
      intro y hy
      by_cases h : ∀ s ∈ S, ¬ mem y s
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hy, h⟩)
      · simp only [not_forall, not_not] at h
        obtain ⟨s, hs, hm⟩ := h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨hy, hm⟩⟩)
    calc Y.card ≤ _ := Finset.card_le_card hsub
      _ ≤ (Y'' S).card + (S.biUnion (fun s => Y.filter (fun y => mem y s))).card :=
          Finset.card_union_le _ _
      _ ≤ (Y'' S).card + S.card * K := by
          apply Nat.add_le_add_left
          apply Finset.card_biUnion_le_card_mul
          intro s hs
          exact hK s (hCV (hS hs)) _ (Finset.filter_subset _ _)
            (fun y hy => (Finset.mem_filter.1 hy).2)
      _ = (Y'' S).card + K * S.card := by rw [mul_comm]
  -- per-fibre bound
  have hfib : ∀ S ⊆ C, S.card ≤ n →
      (cnt P (n - S.card) (fun T => ∀ y ∈ Y'' S, (T ∩ Bin y).Nonempty) : ℝ) ≤
        p' ^ Y.card / (p' ^ K) ^ S.card * (P.card.choose (n - S.card) : ℝ) := by
    intro S hS _
    have hmn : n - S.card ≤ n := Nat.sub_le _ _
    have hLm : L + ((n - S.card : ℕ) : ℝ) ≤ P.card := by
      rw [hPcard, Nat.cast_sub hCle, hLdef]
      have h1 : ((n - S.card : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
      have h2 : (C.card : ℝ) ≤ Cn := by exact_mod_cast hCcard
      linarith
    have hU : uprob P (n - S.card) (fun T => ∀ y ∈ Y'' S, (T ∩ Bin y).Nonempty) ≤
        p' ^ (Y'' S).card := by
      apply uprob_hit_all_le P (n - S.card) Bin (Y'' S) p' hp0.le (fun y _ => hBinP y)
      · intro y hy y' hy' hne
        exact hBindisj y (Finset.mem_filter.1 hy).1 y' (Finset.mem_filter.1 hy').1 hne
      · intro y hy
        refine (uprob_hit_le P (Bin y) (hBinP y) (n - S.card) b L hL0 hbL.le
          (by exact_mod_cast hBinb y (Finset.mem_filter.1 hy).1) hLm).trans ?_
        rw [hp']
        have := pow_le_pow_of_le_one hx0 hx1.le hmn
        linarith
    have hpow : p' ^ (Y'' S).card ≤ p' ^ Y.card / (p' ^ K) ^ S.card := by
      rw [le_div_iff₀ (pow_pos hpK _), ← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one hp0.le hp1 (hY'' S hS)
    rw [cnt_eq_uprob_mul]
    exact mul_le_mul_of_nonneg_right (hU.trans hpow) (by positivity)
  -- main count
  have hcount : (cnt V n (fun R => ∀ y ∈ Y, ∃ s ∈ R, mem y s) : ℝ) ≤
      p' ^ Y.card * (V.card.choose n : ℝ) * ∑ r ∈ Finset.range (C.card + 1), t ^ r := by
    have h1 : cnt V n (fun R => ∀ y ∈ Y, ∃ s ∈ R, mem y s) ≤
        cnt V n (fun R => (fun S T => ∀ y ∈ Y'' S, (T ∩ Bin y).Nonempty) (R ∩ C) (R \ C)) := by
      apply cnt_mono
      intro R hRV _ hcov y hy
      simp only [Y'', Finset.mem_filter] at hy
      obtain ⟨s, hsR, hms⟩ := hcov y hy.1
      have hsC : s ∉ C := fun h => hy.2 s (Finset.mem_inter.2 ⟨hsR, h⟩) hms
      exact ⟨s, Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hsR, hsC⟩,
        Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hRV hsR, hsC⟩, hms⟩⟩⟩
    rw [cnt_split V C hCV n (fun S T => ∀ y ∈ Y'' S, (T ∩ Bin y).Nonempty)] at h1
    have h1' : (cnt V n (fun R => ∀ y ∈ Y, ∃ s ∈ R, mem y s) : ℝ) ≤
        ∑ S ∈ C.powerset, (if S.card ≤ n then
          (cnt P (n - S.card) (fun T => ∀ y ∈ Y'' S, (T ∩ Bin y).Nonempty) : ℝ) else 0) := by
      have := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at this
      exact this
    let g : ℕ → ℝ := fun r =>
      if r ≤ n then p' ^ Y.card / (p' ^ K) ^ r * (P.card.choose (n - r) : ℝ) else 0
    have h2 : ∑ S ∈ C.powerset, (if S.card ≤ n then
          (cnt P (n - S.card) (fun T => ∀ y ∈ Y'' S, (T ∩ Bin y).Nonempty) : ℝ) else 0) ≤
        ∑ S ∈ C.powerset, g S.card := by
      apply Finset.sum_le_sum
      intro S hS
      rw [Finset.mem_powerset] at hS
      simp only [g]
      split_ifs with hSn
      · exact hfib S hS hSn
      · exact le_rfl
    rw [Finset.sum_powerset_apply_card] at h2
    have h3 : ∑ r ∈ Finset.range (C.card + 1), C.card.choose r • g r ≤
        ∑ r ∈ Finset.range (C.card + 1), p' ^ Y.card * (V.card.choose n : ℝ) * t ^ r := by
      apply Finset.sum_le_sum
      intro r _
      rw [nsmul_eq_mul]
      simp only [g]
      split_ifs with hrn
      · have hbin := choose_mul_choose_le C.card V.card n r hrn hnv
        rw [← hPcard] at hbin
        have hratio : ((C.card : ℝ) * n / ((V.card : ℝ) - n)) ^ r / (p' ^ K) ^ r ≤ t ^ r := by
          rw [← div_pow]
          apply pow_le_pow_left₀ (by positivity)
          rw [ht_def, div_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : (C.card : ℝ) ≤ Cn := by exact_mod_cast hCcard
          nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        calc (C.card.choose r : ℝ) * (p' ^ Y.card / (p' ^ K) ^ r * (P.card.choose (n - r) : ℝ))
            = p' ^ Y.card * ((C.card.choose r : ℝ) * (P.card.choose (n - r) : ℝ)) / (p' ^ K) ^ r := by
              ring
          _ ≤ p' ^ Y.card * ((V.card.choose n : ℝ) *
                ((C.card : ℝ) * n / ((V.card : ℝ) - n)) ^ r) / (p' ^ K) ^ r := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left hbin (by positivity)
          _ = p' ^ Y.card * (V.card.choose n : ℝ) *
                (((C.card : ℝ) * n / ((V.card : ℝ) - n)) ^ r / (p' ^ K) ^ r) := by ring
          _ ≤ p' ^ Y.card * (V.card.choose n : ℝ) * t ^ r :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
      · rw [mul_zero]; positivity
    rw [← Finset.mul_sum] at h3
    linarith
  -- finish
  have hCv : (0 : ℝ) < (V.card.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hnv.le
  have hg := geom_sum_le_inv t t0 ht1 (C.card + 1)
  rw [uprob_eq_cnt, div_le_iff₀ hCv]
  calc (cnt V n (fun R => ∀ y ∈ Y, ∃ s ∈ R, mem y s) : ℝ)
      ≤ p' ^ Y.card * (V.card.choose n : ℝ) * ∑ r ∈ Finset.range (C.card + 1), t ^ r := hcount
    _ ≤ p' ^ Y.card * (V.card.choose n : ℝ) * (1 / (1 - t)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = p' ^ Y.card / (1 - t) * (V.card.choose n : ℝ) := by ring

end KautzSingletonDD
