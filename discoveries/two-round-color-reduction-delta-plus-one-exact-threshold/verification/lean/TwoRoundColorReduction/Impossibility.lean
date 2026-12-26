import TwoRoundColorReduction.Model
import TwoRoundColorReduction.TreeExtraction
import TwoRoundColorReduction.Pi15Core

namespace TwoRoundColorReduction

section ImpossibilityHelpers

open Classical

/-- If `¬ NSupp N x y a` and `N.o x y C`, then `C` contains a set avoiding `a`. -/
theorem exists_avoid_of_not_NSupp {Δ k : Nat} (N : NormPi15 Δ k)
    {x y : Fin k} {a : Fin (Δ + 1)} (hnot : ¬ NSupp N x y a)
    {C : Coll Δ} (hC : N.o x y C) :
    ∃ U : ColorSet Δ, C U ∧ ¬ U a := by
  apply Classical.byContradiction
  intro hall
  apply hnot
  refine ⟨C, hC, fun U hU => ?_⟩
  apply Classical.byContradiction
  intro hna
  exact hall ⟨U, hU, hna⟩

/-- If `NInt N y a` and `x ≠ y` and `N.o x y C`, then `C` contains a set avoiding `a`. -/
theorem exists_avoid_of_NInt {Δ k : Nat} (N : NormPi15 Δ k)
    {x y : Fin k} (hxy : x ≠ y) {a : Fin (Δ + 1)} (hint : NInt N y a)
    {C : Coll Δ} (hC : N.o x y C) :
    ∃ U : ColorSet Δ, C U ∧ ¬ U a :=
  exists_avoid_of_not_NSupp N (fun hsup => NSupp_disjoint N hxy hsup (hint x hxy)) hC

/-- Cardinality of a disjoint union of two predicates on `Fin n`. -/
theorem cardPred_or_disj {n : Nat} {P Q : Fin n → Prop}
    (hdisj : ∀ a, ¬ (P a ∧ Q a)) :
    cardPred (fun a => P a ∨ Q a) = cardPred P + cardPred Q := by
  unfold cardPred countFin
  dsimp only
  have hgen : ∀ l : List (Fin n),
      l.countP (fun a => decide (P a ∨ Q a)) =
      l.countP (fun a => decide (P a)) + l.countP (fun a => decide (Q a)) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons]
      by_cases hp : P x <;> by_cases hq : Q x
      · exact False.elim (hdisj x ⟨hp, hq⟩)
      · have h1 : decide (P x ∨ Q x) = true := decide_eq_true (Or.inl hp)
        have h2 : decide (P x) = true := decide_eq_true hp
        have h3 : decide (Q x) = false := decide_eq_false hq
        rw [h1, h2, h3, ih]; simp; omega
      · have h1 : decide (P x ∨ Q x) = true := decide_eq_true (Or.inr hq)
        have h2 : decide (P x) = false := decide_eq_false hp
        have h3 : decide (Q x) = true := decide_eq_true hq
        rw [h1, h2, h3, ih]; simp; omega
      · have h1 : decide (P x ∨ Q x) = false := decide_eq_false (by rintro (h | h) <;> contradiction)
        have h2 : decide (P x) = false := decide_eq_false hp
        have h3 : decide (Q x) = false := decide_eq_false hq
        rw [h1, h2, h3, ih]; simp
  have hcongr : (List.finRange n).countP (fun x => @decide (P x ∨ Q x) (propDecidable _)) =
      (List.finRange n).countP (fun a => decide (P a ∨ Q a)) := by
    apply List.countP_congr
    intro x _
    by_cases h : P x ∨ Q x <;> simp [h]
  rw [hcongr]
  exact hgen (List.finRange n)

/-- Cardinality of a pairwise disjoint union of three predicates on `Fin n`. -/
theorem cardPred_disj3_le {n : Nat} {P₁ P₂ P₃ : Fin n → Prop}
    (h12 : ∀ a, ¬ (P₁ a ∧ P₂ a))
    (h13 : ∀ a, ¬ (P₁ a ∧ P₃ a))
    (h23 : ∀ a, ¬ (P₂ a ∧ P₃ a)) :
    cardPred P₁ + cardPred P₂ + cardPred P₃ ≤ n := by
  have h1 : cardPred (fun a => (P₁ a ∨ P₂ a) ∨ P₃ a) =
      cardPred (fun a => P₁ a ∨ P₂ a) + cardPred P₃ :=
    cardPred_or_disj (fun a ⟨h12a, h3a⟩ => by
      rcases h12a with h1a | h2a
      · exact h13 a ⟨h1a, h3a⟩
      · exact h23 a ⟨h2a, h3a⟩)
  rw [cardPred_or_disj h12] at h1
  rw [← h1]
  exact cardPred_le _

/-- If `cardPred P = 0`, then `∀ a, ¬ P a`. -/
theorem not_of_cardPred_zero {n : Nat} {P : Fin n → Prop} (h0 : cardPred P = 0) :
    ∀ a : Fin n, ¬ P a := by
  intro a ha
  have h1 : 1 ≤ cardPred P := by
    have hle := cardPred_mono (P := fun x => x = a) (Q := P) (fun x hx => hx ▸ ha)
    rw [cardPred_singleton] at hle
    exact hle
  omega

/-- If `2 ≤ cardPred P`, then `P` contains two distinct elements. -/
theorem exists_pair_of_cardPred_ge2 {n : Nat} {P : Fin n → Prop} (h2 : 2 ≤ cardPred P) :
    ∃ a b : Fin n, a ≠ b ∧ P a ∧ P b := by
  obtain ⟨ι, hinj, hmem⟩ := exists_inj_into_pred 2 P h2
  refine ⟨ι ⟨0, by omega⟩, ι ⟨1, by omega⟩, ?_, hmem ⟨0, by omega⟩, hmem ⟨1, by omega⟩⟩
  intro heq
  have h01 := congrArg Fin.val (hinj _ _ heq)
  simp only at h01
  omega

/-- If `cardPred P = 2` and `a ≠ b` with `P a ∧ P b`, then `P x ↔ x = a ∨ x = b`. -/
theorem eq_pair_of_cardPred_eq2 {n : Nat} {P : Fin n → Prop} (h2 : cardPred P = 2)
    {a b : Fin n} (hab : a ≠ b) (ha : P a) (hb : P b) :
    ∀ x : Fin n, P x ↔ x = a ∨ x = b := by
  intro x
  constructor
  · intro hx
    apply Classical.byContradiction
    intro hne
    have hxa : x ≠ a := fun h => hne (Or.inl h)
    have hxb : x ≠ b := fun h => hne (Or.inr h)
    have h3 : cardPred (fun y : Fin n => y = x ∨ y = a ∨ y = b) = 3 := by
      rw [cardPred_insert (by intro h; rcases h with rfl | rfl <;> contradiction),
          cardPred_insert (by simp [hab]), cardPred_singleton]
    have hle := cardPred_mono (P := fun y => y = x ∨ y = a ∨ y = b) (Q := P) (by
      intro y hy
      rcases hy with rfl | rfl | rfl
      · exact hx
      · exact ha
      · exact hb)
    omega
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

/-- If `∀ a, ∃ b ≠ a, P b`, then `2 ≤ cardPred P`. -/
theorem cardPred_ge2_of_forall_exists_ne {n : Nat} (hn : 0 < n) {P : Fin n → Prop}
    (h : ∀ a : Fin n, ∃ b : Fin n, b ≠ a ∧ P b) :
    2 ≤ cardPred P := by
  obtain ⟨b₁, _, hb₁⟩ := h ⟨0, hn⟩
  obtain ⟨b₂, hb₂ne, hb₂⟩ := h b₁
  have h2 : cardPred (fun x : Fin n => x = b₂ ∨ x = b₁) = 2 := by
    rw [cardPred_insert (by simp [hb₂ne]), cardPred_singleton]
  have hle := cardPred_mono (P := fun x => x = b₂ ∨ x = b₁) (Q := P) (by
    rintro x (rfl | rfl) <;> assumption)
  omega

/-- At most one color in `Fin k` can have all outgoing edges thick. -/
theorem at_most_one_all_thick {Δ k : Nat} (hΔ : 4 ≤ Δ) (N : NormPi15 Δ k)
    {x y : Fin k} (hx : ∀ z : Fin k, z ≠ x → HasThick N x z)
    (hy : ∀ z : Fin k, z ≠ y → HasThick N y z) :
    x = y := by
  apply Classical.byContradiction
  intro hxy
  have hne : x ≠ y := hxy
  exact lemma23_not_both_thick hΔ N hne ⟨hx y hne.symm, hy x hne⟩

/-- Pick 3 distinct elements of `Fin 4` avoiding a given element `b₀`. -/
def other3Fin4 (b₀ : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  match b₀.val with
  | 0 => (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)
  | 1 => (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)
  | 2 => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩)
  | _ => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)

theorem other3Fin4_spec (b₀ : Fin 4) :
    let (b₁, b₂, b₃) := other3Fin4 b₀
    b₁ ≠ b₀ ∧ b₂ ≠ b₀ ∧ b₃ ≠ b₀ ∧ b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
    ∀ z : Fin 4, z = b₀ ∨ z = b₁ ∨ z = b₂ ∨ z = b₃ := by
  rcases b₀ with ⟨v, hv⟩
  have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv4 with rfl | rfl | rfl | rfl <;>
    refine ⟨Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by simp),
            Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by simp),
            Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by simp), ?_⟩ <;>
    (intro ⟨w, hw⟩; have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega;
     rcases this with rfl | rfl | rfl | rfl <;> simp)

/-- Pick the 2 other elements of `Fin 3` avoiding a given element `b₀`. -/
def other2Fin3 (b₀ : Fin 3) : Fin 3 × Fin 3 :=
  match b₀.val with
  | 0 => (⟨1, by omega⟩, ⟨2, by omega⟩)
  | 1 => (⟨0, by omega⟩, ⟨2, by omega⟩)
  | _ => (⟨0, by omega⟩, ⟨1, by omega⟩)

theorem other2Fin3_spec (b₀ : Fin 3) :
    let (b₁, b₂) := other2Fin3 b₀
    b₁ ≠ b₀ ∧ b₂ ≠ b₀ ∧ b₁ ≠ b₂ ∧ ∀ z : Fin 3, z = b₀ ∨ z = b₁ ∨ z = b₂ := by
  rcases b₀ with ⟨v, hv⟩
  have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv3 with rfl | rfl | rfl <;>
    refine ⟨Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by simp),
            Fin.ne_of_val_ne (by simp), ?_⟩ <;>
    (intro ⟨w, hw⟩; have : w = 0 ∨ w = 1 ∨ w = 2 := by omega;
     rcases this with rfl | rfl | rfl <;> simp)

end ImpossibilityHelpers

section CaseDelta4

open Classical

/-- Case `Δ = 4, k = 4` (`m' = 9`): No normalized `NormPi15 4 4` exists. -/
theorem no_norm_4_4 : ¬ Nonempty (NormPi15 4 4) := by
  rintro ⟨N⟩
  -- Pick `b₀ : Fin 4` so that the other 3 colors each have a non-thick outgoing edge.
  let b₀ : Fin 4 :=
    if h : ∃ b : Fin 4, ∀ z : Fin 4, z ≠ b → HasThick N b z
    then Classical.choose h else ⟨0, by omega⟩
  have hnotThick : ∀ b : Fin 4, b ≠ b₀ → ∃ x : Fin 4, x ≠ b ∧ ¬ HasThick N b x := by
    intro b hne
    apply Classical.byContradiction
    intro hall
    have hallT : ∀ z : Fin 4, z ≠ b → HasThick N b z := by
      intro z hzb
      apply Classical.byContradiction
      intro hnt
      exact hall ⟨z, hzb, hnt⟩
    have hex : ∃ b : Fin 4, ∀ z : Fin 4, z ≠ b → HasThick N b z := ⟨b, hallT⟩
    have hb0 : ∀ z : Fin 4, z ≠ b₀ → HasThick N b₀ z := by
      simp only [b₀, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    exact hne (at_most_one_all_thick (by omega) N hallT hb0)
  obtain ⟨b₁, b₂, b₃, hspec⟩ : ∃ b₁ b₂ b₃ : Fin 4,
      b₁ ≠ b₀ ∧ b₂ ≠ b₀ ∧ b₃ ≠ b₀ ∧ b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ := by
    have hs := other3Fin4_spec b₀
    exact ⟨(other3Fin4 b₀).1, (other3Fin4 b₀).2.1, (other3Fin4 b₀).2.2,
      hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
  obtain ⟨h10, h20, h30, h12, h13, h23⟩ := hspec
  -- Helper: for any `b ≠ b₀` and two distinct `y₁, y₂ ≠ b`, the common support
  -- `NSupp N b y₁ a ∧ NSupp N b y₂ a` has cardinality at least 2.
  have hpair_ge2 : ∀ (b y₁ y₂ : Fin 4), b ≠ b₀ → y₁ ≠ b → y₂ ≠ b →
      2 ≤ cardPred (fun a : Fin 5 => NSupp N b y₁ a ∧ NSupp N b y₂ a) := by
    intro b y₁ y₂ hb0 hy1 hy2
    obtain ⟨x, hxb, hnt⟩ := hnotThick b hb0
    apply cardPred_ge2_of_forall_exists_ne (by omega)
    intro a
    let A : ColorSet 4 := fun c => c = a
    have hA : cardPred A = 1 := cardPred_singleton a
    let nbrs : Fin (4 - 1) → Fin 4 := fun j =>
      if j.val = 0 then x else if j.val = 1 then y₁ else y₂
    have hnbrs : ∀ j : Fin (4 - 1), nbrs j ≠ b := by
      intro j
      simp only [nbrs]
      by_cases h0 : j.val = 0
      · simp [h0, hxb]
      · by_cases h1 : j.val = 1
        · simp [h0, h1, hy1]
        · simp [h0, h1, hy2]
    obtain ⟨C, hC, hvalid⟩ := N.node_valid b 1 (by omega) A hA nbrs hnbrs
    have hC0 : N.o b x (C ⟨0, by omega⟩) := hC ⟨0, by omega⟩
    obtain ⟨U₀, hU₀, hU₀_le⟩ := exists_thin_of_not_thick N hnt hC0
    obtain ⟨a', hna', hall⟩ := lemma25_align (by omega) N (by omega) hnbrs hC hvalid hU₀ (by omega)
    refine ⟨a', hna', ?_, ?_⟩
    · exact ⟨C ⟨1, by omega⟩, hC ⟨1, by omega⟩, hall ⟨1, by omega⟩ (by simp)⟩
    · exact ⟨C ⟨2, by omega⟩, hC ⟨2, by omega⟩, hall ⟨2, by omega⟩ (by simp)⟩
  let A₁ : ColorSet 4 := fun a => NSupp N b₁ b₂ a ∧ NSupp N b₁ b₃ a
  let A₂ : ColorSet 4 := fun a => NSupp N b₂ b₁ a ∧ NSupp N b₂ b₃ a
  let A₃ : ColorSet 4 := fun a => NSupp N b₃ b₁ a ∧ NSupp N b₃ b₂ a
  have hA1 : 2 ≤ cardPred A₁ := hpair_ge2 b₁ b₂ b₃ h10 h12.symm h13.symm
  have hA2 : 2 ≤ cardPred A₂ := hpair_ge2 b₂ b₁ b₃ h20 h12 h23.symm
  have hA3 : 2 ≤ cardPred A₃ := hpair_ge2 b₃ b₁ b₂ h30 h13 h23
  have hsum := cardPred_disj3_le (P₁ := A₁) (P₂ := A₂) (P₃ := A₃)
    (fun a ⟨h1, h2⟩ => NSupp_disjoint N h12 h1.1 h2.1)
    (fun a ⟨h1, h3⟩ => NSupp_disjoint N h13 h1.2 h3.1)
    (fun a ⟨h2, h3⟩ => NSupp_disjoint N h23 h2.2 h3.2)
  omega

end CaseDelta4

section CaseDelta5

open Classical

/-- Case `Δ = 5, k = 4` (`m' = 10`): No normalized `NormPi15 5 4` exists. -/
theorem no_norm_5_4 : ¬ Nonempty (NormPi15 5 4) := by
  rintro ⟨N⟩
  -- Every color with a non-thick outgoing edge has `cardPred (NInt N b) ≥ 2`.
  have hint_ge2 : ∀ b : Fin 4, (∃ x : Fin 4, x ≠ b ∧ ¬ HasThick N b x) →
      2 ≤ cardPred (NInt N b) := by
    intro b ⟨x, hxb, hnt⟩
    have hs := other3Fin4_spec b
    let y₁ := (other3Fin4 b).1
    let y₂ := (other3Fin4 b).2.1
    let y₃ := (other3Fin4 b).2.2
    have hy1 : y₁ ≠ b := hs.1
    have hy2 : y₂ ≠ b := hs.2.1
    have hy3 : y₃ ≠ b := hs.2.2.1
    have hcov : ∀ z : Fin 4, z ≠ b → z = y₁ ∨ z = y₂ ∨ z = y₃ := by
      intro z hzb
      rcases hs.2.2.2.2.2.2 z with rfl | rfl | rfl | rfl
      · exact False.elim (hzb rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    apply cardPred_ge2_of_forall_exists_ne (by omega)
    intro a
    let A : ColorSet 5 := fun c => c = a
    have hA : cardPred A = 1 := cardPred_singleton a
    let nbrs : Fin (5 - 1) → Fin 4 := fun j =>
      if j.val = 0 then x
      else if j.val = 1 then y₁
      else if j.val = 2 then y₂
      else y₃
    have hnbrs : ∀ j : Fin (5 - 1), nbrs j ≠ b := by
      intro j
      simp only [nbrs]
      by_cases h0 : j.val = 0
      · simp [h0, hxb]
      · by_cases h1 : j.val = 1
        · simp [h0, h1, hy1]
        · by_cases h2 : j.val = 2
          · simp [h0, h1, h2, hy2]
          · simp [h0, h1, h2, hy3]
    obtain ⟨C, hC, hvalid⟩ := N.node_valid b 1 (by omega) A hA nbrs hnbrs
    have hC0 : N.o b x (C ⟨0, by omega⟩) := hC ⟨0, by omega⟩
    obtain ⟨U₀, hU₀, hU₀_le⟩ := exists_thin_of_not_thick N hnt hC0
    obtain ⟨a', hna', hall⟩ := lemma25_align (by omega) N (by omega) hnbrs hC hvalid hU₀ (by omega)
    refine ⟨a', hna', fun z hzb => ?_⟩
    rcases hcov z hzb with rfl | rfl | rfl
    · exact ⟨C ⟨1, by omega⟩, hC ⟨1, by omega⟩, hall ⟨1, by omega⟩ (by simp)⟩
    · exact ⟨C ⟨2, by omega⟩, hC ⟨2, by omega⟩, hall ⟨2, by omega⟩ (by simp)⟩
    · exact ⟨C ⟨3, by omega⟩, hC ⟨3, by omega⟩, hall ⟨3, by omega⟩ (by simp)⟩
  -- Pick `b₀ : Fin 4` so that the other 3 colors each have a non-thick outgoing edge.
  let b₀ : Fin 4 :=
    if h : ∃ b : Fin 4, ∀ z : Fin 4, z ≠ b → HasThick N b z
    then Classical.choose h else ⟨0, by omega⟩
  have hnotThick : ∀ b : Fin 4, b ≠ b₀ → ∃ x : Fin 4, x ≠ b ∧ ¬ HasThick N b x := by
    intro b hne
    apply Classical.byContradiction
    intro hall
    have hallT : ∀ z : Fin 4, z ≠ b → HasThick N b z := by
      intro z hzb
      apply Classical.byContradiction
      intro hnt
      exact hall ⟨z, hzb, hnt⟩
    have hex : ∃ b : Fin 4, ∀ z : Fin 4, z ≠ b → HasThick N b z := ⟨b, hallT⟩
    have hb0 : ∀ z : Fin 4, z ≠ b₀ → HasThick N b₀ z := by
      simp only [b₀, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    exact hne (at_most_one_all_thick (by omega) N hallT hb0)
  let b₁ := (other3Fin4 b₀).1
  let b₂ := (other3Fin4 b₀).2.1
  let b₃ := (other3Fin4 b₀).2.2
  have hs := other3Fin4_spec b₀
  have h10 : b₁ ≠ b₀ := hs.1
  have h20 : b₂ ≠ b₀ := hs.2.1
  have h30 : b₃ ≠ b₀ := hs.2.2.1
  have h12 : b₁ ≠ b₂ := hs.2.2.2.1
  have h13 : b₁ ≠ b₃ := hs.2.2.2.2.1
  have h23 : b₂ ≠ b₃ := hs.2.2.2.2.2.1
  -- `NInt N b₁`, `NInt N b₂`, `NInt N b₃` each have cardinality 2 and partition `Fin 6`.
  have hI1_ge : 2 ≤ cardPred (NInt N b₁) := hint_ge2 b₁ (hnotThick b₁ h10)
  have hI2_ge : 2 ≤ cardPred (NInt N b₂) := hint_ge2 b₂ (hnotThick b₂ h20)
  have hI3_ge : 2 ≤ cardPred (NInt N b₃) := hint_ge2 b₃ (hnotThick b₃ h30)
  have hsum_le : cardPred (NInt N b₁) + cardPred (NInt N b₂) + cardPred (NInt N b₃) ≤ 6 :=
    cardPred_disj3_le
      (fun a ⟨h1, h2⟩ => NInt_disjoint N h12 h1 h2)
      (fun a ⟨h1, h3⟩ => NInt_disjoint N h13 h1 h3)
      (fun a ⟨h2, h3⟩ => NInt_disjoint N h23 h2 h3)
  have hI1_eq : cardPred (NInt N b₁) = 2 := by omega
  have hI2_eq : cardPred (NInt N b₂) = 2 := by omega
  have hI3_eq : cardPred (NInt N b₃) = 2 := by omega
  obtain ⟨p1a, p1b, hp1ne, hp1a, hp1b⟩ := exists_pair_of_cardPred_ge2 hI1_ge
  obtain ⟨p2a, p2b, hp2ne, hp2a, hp2b⟩ := exists_pair_of_cardPred_ge2 hI2_ge
  obtain ⟨p3a, p3b, hp3ne, hp3a, hp3b⟩ := exists_pair_of_cardPred_ge2 hI3_ge
  have hP1_iff := eq_pair_of_cardPred_eq2 hI1_eq hp1ne hp1a hp1b
  have hP2_iff := eq_pair_of_cardPred_eq2 hI2_eq hp2ne hp2a hp2b
  have hP3_iff := eq_pair_of_cardPred_eq2 hI3_eq hp3ne hp3a hp3b
  have hpart : ∀ a : Fin 6, NInt N b₁ a ∨ NInt N b₂ a ∨ NInt N b₃ a := by
    have hunion : cardPred (fun a : Fin 6 => (NInt N b₁ a ∨ NInt N b₂ a) ∨ NInt N b₃ a) = 6 := by
      rw [cardPred_or_disj (fun a ⟨h12a, h3a⟩ => by
            rcases h12a with h1a | h2a
            · exact NInt_disjoint N h13 h1a h3a
            · exact NInt_disjoint N h23 h2a h3a),
          cardPred_or_disj (fun a ⟨h1a, h2a⟩ => NInt_disjoint N h12 h1a h2a)]
      omega
    have hcompl := cardPred_add_compl (fun a : Fin 6 => (NInt N b₁ a ∨ NInt N b₂ a) ∨ NInt N b₃ a)
    have hzero : cardPred (fun a : Fin 6 => ¬ ((NInt N b₁ a ∨ NInt N b₂ a) ∨ NInt N b₃ a)) = 0 := by omega
    intro a
    apply Classical.byContradiction
    intro hno
    exact not_of_cardPred_zero hzero a (fun h => by
      rcases h with (h1 | h2) | h3
      · exact hno (Or.inl h1)
      · exact hno (Or.inr (Or.inl h2))
      · exact hno (Or.inr (Or.inr h3)))
  -- State 1: `(b₁ | b₀, b₃, b₃, NInt N b₁)` gives `C₁₀ ∈ o b₁ b₀` with every `U ∈ C₁₀` meeting `NInt N b₂`.
  have hState1 : ∃ C₁₀ : Coll 5, N.o b₁ b₀ C₁₀ ∧ ∀ U : ColorSet 5, C₁₀ U → U p2a ∨ U p2b := by
    let nbrs : Fin (5 - 2) → Fin 4 := fun j => if j.val = 0 then b₀ else b₃
    have hnbrs : ∀ j : Fin (5 - 2), nbrs j ≠ b₁ := by
      intro j; simp only [nbrs]; split
      · exact h10.symm
      · exact h13.symm
    obtain ⟨C, hC, hvalid⟩ := N.node_valid b₁ 2 (by omega) (NInt N b₁) hI1_eq nbrs hnbrs
    refine ⟨C ⟨0, by omega⟩, hC ⟨0, by omega⟩, fun U₀ hU₀ => ?_⟩
    obtain ⟨U₁, hU₁, hU₁a⟩ := exists_avoid_of_NInt N h13 hp3a (hC ⟨1, by omega⟩)
    obtain ⟨U₂, hU₂, hU₂b⟩ := exists_avoid_of_NInt N h13 hp3b (hC ⟨2, by omega⟩)
    let Us : Fin (5 - 2) → ColorSet 5 := fun j =>
      if j.val = 0 then U₀ else if j.val = 1 then U₁ else U₂
    have hUs : ∀ j : Fin (5 - 2), C j (Us j) := by
      intro ⟨v, hv⟩
      have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv3 with rfl | rfl | rfl
      · simpa [Us] using hU₀
      · simpa [Us] using hU₁
      · simpa [Us] using hU₂
    obtain ⟨a, hn1, haU⟩ := hvalid Us hUs
    rcases hpart a with h1 | h2 | h3
    · exact False.elim (hn1 h1)
    · rcases (hP2_iff a).mp h2 with rfl | rfl
      · exact Or.inl (haU ⟨0, by omega⟩)
      · exact Or.inr (haU ⟨0, by omega⟩)
    · rcases (hP3_iff a).mp h3 with rfl | rfl
      · exact False.elim (hU₁a (haU ⟨1, by omega⟩))
      · exact False.elim (hU₂b (haU ⟨2, by omega⟩))
  -- State 2: `(b₂ | b₀, b₃, b₃, NInt N b₂)` gives `C₂₀ ∈ o b₂ b₀` with every `U ∈ C₂₀` meeting `NInt N b₁`.
  have hState2 : ∃ C₂₀ : Coll 5, N.o b₂ b₀ C₂₀ ∧ ∀ U : ColorSet 5, C₂₀ U → U p1a ∨ U p1b := by
    let nbrs : Fin (5 - 2) → Fin 4 := fun j => if j.val = 0 then b₀ else b₃
    have hnbrs : ∀ j : Fin (5 - 2), nbrs j ≠ b₂ := by
      intro j; simp only [nbrs]; split
      · exact h20.symm
      · exact h23.symm
    obtain ⟨C, hC, hvalid⟩ := N.node_valid b₂ 2 (by omega) (NInt N b₂) hI2_eq nbrs hnbrs
    refine ⟨C ⟨0, by omega⟩, hC ⟨0, by omega⟩, fun U₀ hU₀ => ?_⟩
    obtain ⟨U₁, hU₁, hU₁a⟩ := exists_avoid_of_NInt N h23 hp3a (hC ⟨1, by omega⟩)
    obtain ⟨U₂, hU₂, hU₂b⟩ := exists_avoid_of_NInt N h23 hp3b (hC ⟨2, by omega⟩)
    let Us : Fin (5 - 2) → ColorSet 5 := fun j =>
      if j.val = 0 then U₀ else if j.val = 1 then U₁ else U₂
    have hUs : ∀ j : Fin (5 - 2), C j (Us j) := by
      intro ⟨v, hv⟩
      have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv3 with rfl | rfl | rfl
      · simpa [Us] using hU₀
      · simpa [Us] using hU₁
      · simpa [Us] using hU₂
    obtain ⟨a, hn2, haU⟩ := hvalid Us hUs
    rcases hpart a with h1 | h2 | h3
    · rcases (hP1_iff a).mp h1 with rfl | rfl
      · exact Or.inl (haU ⟨0, by omega⟩)
      · exact Or.inr (haU ⟨0, by omega⟩)
    · exact False.elim (hn2 h2)
    · rcases (hP3_iff a).mp h3 with rfl | rfl
      · exact False.elim (hU₁a (haU ⟨1, by omega⟩))
      · exact False.elim (hU₂b (haU ⟨2, by omega⟩))
  -- State 3: `(b₃ | b₀, b₁, b₂, NInt N b₃)` gives `C₃₀ ∈ o b₃ b₀` with every `U ∈ C₃₀`
  -- containing all of `P₁` OR all of `P₂`.
  have hState3 : ∃ C₃₀ : Coll 5, N.o b₃ b₀ C₃₀ ∧
      ∀ U : ColorSet 5, C₃₀ U → (U p1a ∧ U p1b) ∨ (U p2a ∧ U p2b) := by
    let nbrs : Fin (5 - 2) → Fin 4 := fun j =>
      if j.val = 0 then b₀ else if j.val = 1 then b₁ else b₂
    have hnbrs : ∀ j : Fin (5 - 2), nbrs j ≠ b₃ := by
      intro j; simp only [nbrs]
      by_cases h0 : j.val = 0
      · simp [h0, h30.symm]
      · by_cases h1 : j.val = 1
        · simp [h0, h1, h13]
        · simp [h0, h1, h23]
    obtain ⟨C, hC, hvalid⟩ := N.node_valid b₃ 2 (by omega) (NInt N b₃) hI3_eq nbrs hnbrs
    refine ⟨C ⟨0, by omega⟩, hC ⟨0, by omega⟩, fun U₀ hU₀ => ?_⟩
    apply Classical.byContradiction
    intro hno
    have hnot1 : ¬ (U₀ p1a ∧ U₀ p1b) := fun h => hno (Or.inl h)
    have hnot2 : ¬ (U₀ p2a ∧ U₀ p2b) := fun h => hno (Or.inr h)
    -- Pick `U₁ ∈ C 1` killing whichever of `{p1a, p1b}` is in `U₀` (at most one is).
    have hex1 : ∃ U₁, C ⟨1, by omega⟩ U₁ ∧ ¬ (U₀ p1a ∧ U₁ p1a) ∧ ¬ (U₀ p1b ∧ U₁ p1b) := by
      by_cases ha : U₀ p1a
      · have hnb : ¬ U₀ p1b := fun hb => hnot1 ⟨ha, hb⟩
        obtain ⟨U₁, hU₁, hna⟩ := exists_avoid_of_NInt N h13.symm hp1a (hC ⟨1, by omega⟩)
        exact ⟨U₁, hU₁, fun ⟨_, h⟩ => hna h, fun ⟨h, _⟩ => hnb h⟩
      · obtain ⟨U₁, hU₁, hnb⟩ := exists_avoid_of_NInt N h13.symm hp1b (hC ⟨1, by omega⟩)
        exact ⟨U₁, hU₁, fun ⟨h, _⟩ => ha h, fun ⟨_, h⟩ => hnb h⟩
    have hex2 : ∃ U₂, C ⟨2, by omega⟩ U₂ ∧ ¬ (U₀ p2a ∧ U₂ p2a) ∧ ¬ (U₀ p2b ∧ U₂ p2b) := by
      by_cases ha : U₀ p2a
      · have hnb : ¬ U₀ p2b := fun hb => hnot2 ⟨ha, hb⟩
        obtain ⟨U₂, hU₂, hna⟩ := exists_avoid_of_NInt N h23.symm hp2a (hC ⟨2, by omega⟩)
        exact ⟨U₂, hU₂, fun ⟨_, h⟩ => hna h, fun ⟨h, _⟩ => hnb h⟩
      · obtain ⟨U₂, hU₂, hnb⟩ := exists_avoid_of_NInt N h23.symm hp2b (hC ⟨2, by omega⟩)
        exact ⟨U₂, hU₂, fun ⟨h, _⟩ => ha h, fun ⟨_, h⟩ => hnb h⟩
    obtain ⟨U₁, hU₁, hkill1a, hkill1b⟩ := hex1
    obtain ⟨U₂, hU₂, hkill2a, hkill2b⟩ := hex2
    let Us : Fin (5 - 2) → ColorSet 5 := fun j =>
      if j.val = 0 then U₀ else if j.val = 1 then U₁ else U₂
    have hUs : ∀ j : Fin (5 - 2), C j (Us j) := by
      intro ⟨v, hv⟩
      have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv3 with rfl | rfl | rfl
      · simpa [Us] using hU₀
      · simpa [Us] using hU₁
      · simpa [Us] using hU₂
    obtain ⟨a, hn3, haU⟩ := hvalid Us hUs
    rcases hpart a with h1 | h2 | h3
    · rcases (hP1_iff a).mp h1 with rfl | rfl
      · exact hkill1a ⟨haU ⟨0, by omega⟩, haU ⟨1, by omega⟩⟩
      · exact hkill1b ⟨haU ⟨0, by omega⟩, haU ⟨1, by omega⟩⟩
    · rcases (hP2_iff a).mp h2 with rfl | rfl
      · exact hkill2a ⟨haU ⟨0, by omega⟩, haU ⟨2, by omega⟩⟩
      · exact hkill2b ⟨haU ⟨0, by omega⟩, haU ⟨2, by omega⟩⟩
    · exact hn3 h3
  -- State 4: `(b₀ | b₁, b₂, b₃, b₃, b₃, ∅)` gives a contradiction!
  obtain ⟨C₁₀, hC₁₀, hS1⟩ := hState1
  obtain ⟨C₂₀, hC₂₀, hS2⟩ := hState2
  obtain ⟨C₃₀, hC₃₀, hS3⟩ := hState3
  let nbrs0 : Fin (5 - 0) → Fin 4 := fun j =>
    if j.val = 0 then b₁ else if j.val = 1 then b₂ else b₃
  have hnbrs0 : ∀ j : Fin (5 - 0), nbrs0 j ≠ b₀ := by
    intro j; simp only [nbrs0]
    by_cases h0 : j.val = 0
    · simp [h0, h10]
    · by_cases h1 : j.val = 1
      · simp [h0, h1, h20]
      · simp [h0, h1, h30]
  have hempty : cardPred (fun _ : Fin 6 => False) = 0 := by
    unfold cardPred countFin; simp
  obtain ⟨E, hE, hvalid0⟩ := N.node_valid b₀ 0 (by omega) (fun _ => False) hempty nbrs0 hnbrs0
  obtain ⟨U30, W2, hU30, hW2, hdisj3⟩ := N.edge_compat b₃ b₀ h30 C₃₀ (E ⟨2, by omega⟩) hC₃₀ (hE ⟨2, by omega⟩)
  obtain ⟨W3, hW3, hW3a⟩ := exists_avoid_of_NInt N h30.symm hp3a (hE ⟨3, by omega⟩)
  obtain ⟨W4, hW4, hW4b⟩ := exists_avoid_of_NInt N h30.symm hp3b (hE ⟨4, by omega⟩)
  rcases hS3 U30 hU30 with ⟨hp1aU, hp1bU⟩ | ⟨hp2aU, hp2bU⟩
  · -- `W2` avoids both `p1a` and `p1b`. Use `C₁₀` on `E 0` to kill one of `P₂`, and `E 1` to kill the other.
    obtain ⟨U10, W0, hU10, hW0, hdisj1⟩ := N.edge_compat b₁ b₀ h10 C₁₀ (E ⟨0, by omega⟩) hC₁₀ (hE ⟨0, by omega⟩)
    have hexW1 : ∃ W1, E ⟨1, by omega⟩ W1 ∧ ¬ (W0 p2a ∧ W1 p2a) ∧ ¬ (W0 p2b ∧ W1 p2b) := by
      rcases hS1 U10 hU10 with ha | hb
      · obtain ⟨W1, hW1, hnb⟩ := exists_avoid_of_NInt N h20.symm hp2b (hE ⟨1, by omega⟩)
        exact ⟨W1, hW1, fun ⟨h, _⟩ => hdisj1 p2a ⟨ha, h⟩, fun ⟨_, h⟩ => hnb h⟩
      · obtain ⟨W1, hW1, hna⟩ := exists_avoid_of_NInt N h20.symm hp2a (hE ⟨1, by omega⟩)
        exact ⟨W1, hW1, fun ⟨_, h⟩ => hna h, fun ⟨h, _⟩ => hdisj1 p2b ⟨hb, h⟩⟩
    obtain ⟨W1, hW1, hk2a, hk2b⟩ := hexW1
    let Ws : Fin (5 - 0) → ColorSet 5 := fun j =>
      if j.val = 0 then W0 else if j.val = 1 then W1
      else if j.val = 2 then W2 else if j.val = 3 then W3 else W4
    have hWs : ∀ j : Fin (5 - 0), E j (Ws j) := by
      intro ⟨v, hv⟩
      have hv5 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
      rcases hv5 with rfl | rfl | rfl | rfl | rfl
      · exact hW0
      · exact hW1
      · exact hW2
      · exact hW3
      · exact hW4
    obtain ⟨a, _, haW⟩ := hvalid0 Ws hWs
    rcases hpart a with h1 | h2 | h3
    · rcases (hP1_iff a).mp h1 with ha | ha
      · exact hdisj3 p1a ⟨hp1aU, ha ▸ haW ⟨2, by omega⟩⟩
      · exact hdisj3 p1b ⟨hp1bU, ha ▸ haW ⟨2, by omega⟩⟩
    · rcases (hP2_iff a).mp h2 with ha | ha
      · exact hk2a ⟨ha ▸ haW ⟨0, by omega⟩, ha ▸ haW ⟨1, by omega⟩⟩
      · exact hk2b ⟨ha ▸ haW ⟨0, by omega⟩, ha ▸ haW ⟨1, by omega⟩⟩
    · rcases (hP3_iff a).mp h3 with ha | ha
      · exact hW3a (ha ▸ haW ⟨3, by omega⟩)
      · exact hW4b (ha ▸ haW ⟨4, by omega⟩)
  · -- `W2` avoids both `p2a` and `p2b`. Use `C₂₀` on `E 1` to kill one of `P₁`, and `E 0` to kill the other.
    obtain ⟨U20, W1, hU20, hW1, hdisj2⟩ := N.edge_compat b₂ b₀ h20 C₂₀ (E ⟨1, by omega⟩) hC₂₀ (hE ⟨1, by omega⟩)
    have hexW0 : ∃ W0, E ⟨0, by omega⟩ W0 ∧ ¬ (W1 p1a ∧ W0 p1a) ∧ ¬ (W1 p1b ∧ W0 p1b) := by
      rcases hS2 U20 hU20 with ha | hb
      · obtain ⟨W0, hW0, hnb⟩ := exists_avoid_of_NInt N h10.symm hp1b (hE ⟨0, by omega⟩)
        exact ⟨W0, hW0, fun ⟨h, _⟩ => hdisj2 p1a ⟨ha, h⟩, fun ⟨_, h⟩ => hnb h⟩
      · obtain ⟨W0, hW0, hna⟩ := exists_avoid_of_NInt N h10.symm hp1a (hE ⟨0, by omega⟩)
        exact ⟨W0, hW0, fun ⟨_, h⟩ => hna h, fun ⟨h, _⟩ => hdisj2 p1b ⟨hb, h⟩⟩
    obtain ⟨W0, hW0, hk1a, hk1b⟩ := hexW0
    let Ws : Fin (5 - 0) → ColorSet 5 := fun j =>
      if j.val = 0 then W0 else if j.val = 1 then W1
      else if j.val = 2 then W2 else if j.val = 3 then W3 else W4
    have hWs : ∀ j : Fin (5 - 0), E j (Ws j) := by
      intro ⟨v, hv⟩
      have hv5 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
      rcases hv5 with rfl | rfl | rfl | rfl | rfl
      · exact hW0
      · exact hW1
      · exact hW2
      · exact hW3
      · exact hW4
    obtain ⟨a, _, haW⟩ := hvalid0 Ws hWs
    rcases hpart a with h1 | h2 | h3
    · rcases (hP1_iff a).mp h1 with ha | ha
      · exact hk1a ⟨ha ▸ haW ⟨1, by omega⟩, ha ▸ haW ⟨0, by omega⟩⟩
      · exact hk1b ⟨ha ▸ haW ⟨1, by omega⟩, ha ▸ haW ⟨0, by omega⟩⟩
    · rcases (hP2_iff a).mp h2 with ha | ha
      · exact hdisj3 p2a ⟨hp2aU, ha ▸ haW ⟨2, by omega⟩⟩
      · exact hdisj3 p2b ⟨hp2bU, ha ▸ haW ⟨2, by omega⟩⟩
    · rcases (hP3_iff a).mp h3 with ha | ha
      · exact hW3a (ha ▸ haW ⟨3, by omega⟩)
      · exact hW4b (ha ▸ haW ⟨4, by omega⟩)

end CaseDelta5

section CaseDeltaGe6

open Classical

/-- Case `Δ ≥ 6, k = 3` (`m' = Δ + 4`): No normalized `NormPi15 Δ 3` exists. -/
theorem no_norm_ge6_3 (Δ : Nat) (hΔ : 6 ≤ Δ) : ¬ Nonempty (NormPi15 Δ 3) := by
  rintro ⟨N⟩
  -- Step 1: No color `b₀ : Fin 3` has both outgoing edges thick.
  have hnoAllThick : ∀ b₀ : Fin 3, ∃ x : Fin 3, x ≠ b₀ ∧ ¬ HasThick N b₀ x := by
    intro b₀
    apply Classical.byContradiction
    intro hall
    have hallT : ∀ z : Fin 3, z ≠ b₀ → HasThick N b₀ z := by
      intro z hzb
      apply Classical.byContradiction
      intro hnt
      exact hall ⟨z, hzb, hnt⟩
    let b₁ := (other2Fin3 b₀).1
    let b₂ := (other2Fin3 b₀).2
    have hs := other2Fin3_spec b₀
    have h10 : b₁ ≠ b₀ := hs.1
    have h20 : b₂ ≠ b₀ := hs.2.1
    have h12 : b₁ ≠ b₂ := hs.2.2.1
    have hcov : ∀ z : Fin 3, z = b₀ ∨ z = b₁ ∨ z = b₂ := hs.2.2.2
    -- Helper: if `HasThick N b₀ x`, then `cardPred (NInt N x) ≥ Δ - 2`.
    have hbig : ∀ x y : Fin 3, x ≠ b₀ → y ≠ b₀ → x ≠ y →
        (∀ z : Fin 3, z ≠ x → z = b₀ ∨ z = y) →
        Δ - 2 ≤ cardPred (NInt N x) := by
      intro x y hx0 _ hxy hcovx
      apply Classical.byContradiction
      intro hlt
      have hle : cardPred (NInt N x) ≤ Δ - 3 := by omega
      -- Extend `NInt N x` to a set `A` of cardinality `Δ - 3`.
      let need := (Δ - 3) - cardPred (NInt N x)
      have hcompl : need ≤ cardPred (fun a : Fin (Δ + 1) => ¬ NInt N x a) := by
        have := cardPred_add_compl (NInt N x)
        omega
      obtain ⟨ι, hinj, hmem⟩ := exists_inj_into_pred need (fun a => ¬ NInt N x a) hcompl
      let extra : ColorSet Δ := fun a => ∃ t : Fin need, ι t = a
      have hextra_card : cardPred extra = need := cardPred_image_inj need ι hinj
      let A : ColorSet Δ := fun a => NInt N x a ∨ extra a
      have hA_card : cardPred A = Δ - 3 := by
        have hdisj : ∀ a, ¬ (NInt N x a ∧ extra a) := by
          intro a ⟨h1, h2⟩
          obtain ⟨t, ht⟩ := h2
          exact hmem t (ht ▸ h1)
        rw [cardPred_or_disj hdisj, hextra_card]
        omega
      let nbrs : Fin (Δ - (Δ - 3)) → Fin 3 := fun j =>
        if j.val = 2 then y else b₀
      have hnbrs : ∀ j : Fin (Δ - (Δ - 3)), nbrs j ≠ x := by
        intro j; simp only [nbrs]; split
        · exact hxy.symm
        · exact hx0.symm
      obtain ⟨C, hC, hvalid⟩ := N.node_valid x (Δ - 3) (by omega) A hA_card nbrs hnbrs
      have hC0 : N.o x b₀ (C ⟨0, by omega⟩) := hC ⟨0, by omega⟩
      obtain ⟨U₀, hU₀, hU₀_le⟩ := lemma23_compat N hx0.symm (hallT x hx0) hC0
      obtain ⟨a, hnAa, hallA⟩ := lemma25_align (by omega) N (by omega) hnbrs hC hvalid hU₀ (by omega)
      have hint_a : NInt N x a := by
        intro z hzx
        rcases hcovx z hzx with rfl | rfl
        · exact ⟨C ⟨1, by omega⟩, hC ⟨1, by omega⟩, hallA ⟨1, by omega⟩ (by simp)⟩
        · exact ⟨C ⟨2, by omega⟩, hC ⟨2, by omega⟩, hallA ⟨2, by omega⟩ (by simp)⟩
      exact hnAa (Or.inl hint_a)
    have h1 := hbig b₁ b₂ h10 h20 h12 (fun z hzb => by
      rcases hcov z with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact False.elim (hzb rfl)
      · exact Or.inr rfl)
    have h2 := hbig b₂ b₁ h20 h10 h12.symm (fun z hzb => by
      rcases hcov z with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hzb rfl))
    have hsum : cardPred (NInt N b₁) + cardPred (NInt N b₂) ≤ Δ + 1 := by
      rw [← cardPred_or_disj (fun a ⟨h1a, h2a⟩ => NInt_disjoint N h12 h1a h2a)]
      exact cardPred_le _
    omega
  -- Hence every `b : Fin 3` has `cardPred (NInt N b) ≥ 2`.
  have hint_ge2 : ∀ b : Fin 3, 2 ≤ cardPred (NInt N b) := by
    intro b
    obtain ⟨x, hxb, hnt⟩ := hnoAllThick b
    let y₁ := (other2Fin3 b).1
    let y₂ := (other2Fin3 b).2
    have hs := other2Fin3_spec b
    have hy1 : y₁ ≠ b := hs.1
    have hy2 : y₂ ≠ b := hs.2.1
    apply cardPred_ge2_of_forall_exists_ne (by omega)
    intro a
    let A : ColorSet Δ := fun c => c = a
    have hA : cardPred A = 1 := cardPred_singleton a
    let nbrs : Fin (Δ - 1) → Fin 3 := fun j =>
      if j.val = 0 then x else if j.val = 1 then y₁ else y₂
    have hnbrs : ∀ j : Fin (Δ - 1), nbrs j ≠ b := by
      intro j; simp only [nbrs]
      by_cases h0 : j.val = 0
      · simp [h0, hxb]
      · by_cases h1 : j.val = 1
        · simp [h0, h1, hy1]
        · simp [h0, h1, hy2]
    obtain ⟨C, hC, hvalid⟩ := N.node_valid b 1 (by omega) A hA nbrs hnbrs
    have hC0 : N.o b x (C ⟨0, by omega⟩) := hC ⟨0, by omega⟩
    obtain ⟨U₀, hU₀, hU₀_le⟩ := exists_thin_of_not_thick N hnt hC0
    obtain ⟨a', hna', hall⟩ := lemma25_align (by omega) N (by omega) hnbrs hC hvalid hU₀ (by omega)
    refine ⟨a', hna', fun z hzb => ?_⟩
    rcases hs.2.2.2 z with rfl | rfl | rfl
    · exact False.elim (hzb rfl)
    · exact ⟨C ⟨1, by omega⟩, hC ⟨1, by omega⟩, hall ⟨1, by omega⟩ (by simp)⟩
    · exact ⟨C ⟨2, by omega⟩, hC ⟨2, by omega⟩, hall ⟨2, by omega⟩ (by simp)⟩
  -- Step 2: Pick a pair `P i = {pa i, pb i} ⊆ NInt N i` for each `i : Fin 3`,
  -- an extra color `c7` outside `P 0 ∪ P 1 ∪ P 2`, and the remainder `R`.
  let pa : Fin 3 → Fin (Δ + 1) := fun i => Classical.choose (exists_pair_of_cardPred_ge2 (hint_ge2 i))
  let pb : Fin 3 → Fin (Δ + 1) := fun i => Classical.choose (Classical.choose_spec (exists_pair_of_cardPred_ge2 (hint_ge2 i)))
  have hpair_spec : ∀ i : Fin 3, pa i ≠ pb i ∧ NInt N i (pa i) ∧ NInt N i (pb i) := fun i =>
    Classical.choose_spec (Classical.choose_spec (exists_pair_of_cardPred_ge2 (hint_ge2 i)))
  let inP : Fin 3 → ColorSet Δ := fun i a => a = pa i ∨ a = pb i
  have hinP_int : ∀ i a, inP i a → NInt N i a := by
    rintro i a (rfl | rfl)
    · exact (hpair_spec i).2.1
    · exact (hpair_spec i).2.2
  have hinP_card : ∀ i, cardPred (inP i) = 2 := by
    intro i
    rw [cardPred_insert (by simp [(hpair_spec i).1]), cardPred_singleton]
  have hinP_disj : ∀ i j, i ≠ j → ∀ a, ¬ (inP i a ∧ inP j a) :=
    fun i j hij a ⟨hi, hj⟩ => NInt_disjoint N hij (hinP_int i a hi) (hinP_int j a hj)
  let allP : ColorSet Δ := fun a => inP ⟨0, by omega⟩ a ∨ inP ⟨1, by omega⟩ a ∨ inP ⟨2, by omega⟩ a
  have hallP_card : cardPred allP = 6 := by
    have h01 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have h02 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have h12 : (⟨1, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by simp)
    have h1 : cardPred (fun a => inP ⟨0, by omega⟩ a ∨ (inP ⟨1, by omega⟩ a ∨ inP ⟨2, by omega⟩ a)) =
        cardPred (inP ⟨0, by omega⟩) + cardPred (fun a => inP ⟨1, by omega⟩ a ∨ inP ⟨2, by omega⟩ a) :=
      cardPred_or_disj (fun a ⟨h0, h12a⟩ => by
        rcases h12a with h1 | h2
        · exact hinP_disj ⟨0, by omega⟩ ⟨1, by omega⟩ h01 a ⟨h0, h1⟩
        · exact hinP_disj ⟨0, by omega⟩ ⟨2, by omega⟩ h02 a ⟨h0, h2⟩)
    rw [cardPred_or_disj (hinP_disj ⟨1, by omega⟩ ⟨2, by omega⟩ h12)] at h1
    rw [hinP_card, hinP_card, hinP_card] at h1
    exact h1
  have hnotAllP : 1 ≤ cardPred (fun a : Fin (Δ + 1) => ¬ allP a) := by
    have := cardPred_add_compl allP
    omega
  obtain ⟨ι7, _, hι7⟩ := exists_inj_into_pred 1 (fun a => ¬ allP a) hnotAllP
  let c7 : Fin (Δ + 1) := ι7 ⟨0, by omega⟩
  have hc7_notP : ∀ i : Fin 3, ¬ inP i c7 := by
    intro ⟨v, hv⟩ hmem
    apply hι7 ⟨0, by omega⟩
    have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases hv3 with rfl | rfl | rfl
    · exact Or.inl hmem
    · exact Or.inr (Or.inl hmem)
    · exact Or.inr (Or.inr hmem)
  let R : ColorSet Δ := fun a => ¬ allP a ∧ a ≠ c7
  have hR_card : cardPred R = Δ - 6 := by
    have h1 : cardPred (fun a => allP a ∨ a = c7) = 7 := by
      rw [cardPred_or_disj (fun a ⟨ha, heq⟩ => hι7 ⟨0, by omega⟩ (heq ▸ ha)),
          hallP_card, cardPred_singleton]
    have hcompl := cardPred_add_compl (fun a => allP a ∨ a = c7)
    have hcongr : cardPred R = cardPred (fun a => ¬ (allP a ∨ a = c7)) := by
      apply cardPred_congr
      intro a; simp only [R, not_or]
    omega
  -- Helper: any `a` outside `R` and outside `inP x` is either `c7` or in one of the other two `inP`s.
  have hdecomp : ∀ (i j l : Fin 3), i ≠ j → i ≠ l → j ≠ l →
      ∀ a : Fin (Δ + 1), ¬ R a → inP i a ∨ inP j a ∨ inP l a ∨ a = c7 := by
    intro i j l hij hil hjl a hnR
    by_cases hc : a = c7
    · exact Or.inr (Or.inr (Or.inr hc))
    · have hall : allP a := by
        apply Classical.byContradiction
        intro hno
        exact hnR ⟨hno, hc⟩
      have hcov : ∀ z : Fin 3, z = i ∨ z = j ∨ z = l := by
        intro z
        rcases (other2Fin3_spec i).2.2.2 z with rfl | h1 | h2
        · exact Or.inl rfl
        · rcases (other2Fin3_spec i).2.2.2 j with rfl | hj1 | hj2
          · exact False.elim (hij rfl)
          · exact Or.inr (Or.inl (h1.trans hj1.symm))
          · rcases (other2Fin3_spec i).2.2.2 l with rfl | hl1 | hl2
            · exact False.elim (hil rfl)
            · exact Or.inr (Or.inr (h1.trans hl1.symm))
            · exact False.elim (hjl (hj2.trans hl2.symm))
        · rcases (other2Fin3_spec i).2.2.2 j with rfl | hj1 | hj2
          · exact False.elim (hij rfl)
          · rcases (other2Fin3_spec i).2.2.2 l with rfl | hl1 | hl2
            · exact False.elim (hil rfl)
            · exact False.elim (hjl (hj1.trans hl1.symm))
            · exact Or.inr (Or.inr (h2.trans hl2.symm))
          · exact Or.inr (Or.inl (h2.trans hj2.symm))
      have hmem : ∃ z : Fin 3, inP z a := by
        rcases hall with h0 | h1 | h2
        · exact ⟨⟨0, by omega⟩, h0⟩
        · exact ⟨⟨1, by omega⟩, h1⟩
        · exact ⟨⟨2, by omega⟩, h2⟩
      obtain ⟨z, hz⟩ := hmem
      rcases hcov z with rfl | rfl | rfl
      · exact Or.inl hz
      · exact Or.inr (Or.inl hz)
      · exact Or.inr (Or.inr (Or.inl hz))
  -- Helper: cardinality of `inP x ∪ R` is `Δ - 4`.
  have hcard_PR : ∀ x : Fin 3, cardPred (fun a => inP x a ∨ R a) = Δ - 4 := by
    intro x
    have hdisj : ∀ a, ¬ (inP x a ∧ R a) := by
      intro a ⟨hx, hna, _⟩
      apply hna
      rcases x with ⟨v, hv⟩
      have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv3 with rfl | rfl | rfl
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
    rw [cardPred_or_disj hdisj, hinP_card x, hR_card]
    omega
  -- Helper: cardinality of `inP x ∪ {c7} ∪ R` is `Δ - 3`.
  have hcard_PcR : ∀ x : Fin 3, cardPred (fun a => (inP x a ∨ R a) ∨ a = c7) = Δ - 3 := by
    intro x
    have hdisj : ∀ a, ¬ ((inP x a ∨ R a) ∧ a = c7) := by
      rintro a ⟨hx | ⟨_, hne⟩, rfl⟩
      · exact hc7_notP x hx
      · exact hne rfl
    rw [cardPred_or_disj hdisj, hcard_PR x, cardPred_singleton]
    omega
  -- Fact 1: For distinct `i, j, l : Fin 3` and `C ∈ o i j`, some `U ∈ C` misses an element of `inP l`.
  have hFact1 : ∀ (i j l : Fin 3), i ≠ j → i ≠ l → j ≠ l →
      ∀ C : Coll Δ, N.o i j C → ∃ U : ColorSet Δ, C U ∧ (¬ U (pa l) ∨ ¬ U (pb l)) := by
    intro i j l hij hil hjl C hC
    apply Classical.byContradiction
    intro hno
    have hall : ∀ U : ColorSet Δ, C U → U (pa l) ∧ U (pb l) := by
      intro U hU
      apply Classical.byContradiction
      intro hnab
      apply hno
      refine ⟨U, hU, ?_⟩
      by_cases ha : U (pa l)
      · exact Or.inr (fun hb => hnab ⟨ha, hb⟩)
      · exact Or.inl ha
    -- State `(j | i, i, i, inP j ∪ {c7} ∪ R)` (`r = Δ - 3`, 3 copies of `i`).
    let A : ColorSet Δ := fun a => (inP j a ∨ R a) ∨ a = c7
    obtain ⟨D, hD, hvalid⟩ := N.node_valid j (Δ - 3) (by omega) A (hcard_PcR j)
      (fun _ => i) (fun _ => hij)
    obtain ⟨V0, hV0, hV0a⟩ := exists_avoid_of_NInt N hij.symm (hpair_spec i).2.1 (hD ⟨0, by omega⟩)
    obtain ⟨V1, hV1, hV1b⟩ := exists_avoid_of_NInt N hij.symm (hpair_spec i).2.2 (hD ⟨1, by omega⟩)
    obtain ⟨U, V2, hU, hV2, hdisj⟩ := N.edge_compat i j hij C (D ⟨2, by omega⟩) hC (hD ⟨2, by omega⟩)
    let Vs : Fin (Δ - (Δ - 3)) → ColorSet Δ := fun t =>
      if t.val = 0 then V0 else if t.val = 1 then V1 else V2
    have hVs : ∀ t : Fin (Δ - (Δ - 3)), D t (Vs t) := by
      intro ⟨v, hv⟩
      have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv3 with rfl | rfl | rfl <;> simp [Vs, hV0, hV1, hV2]
    obtain ⟨a, hnA, haV⟩ := hvalid Vs hVs
    have hnR : ¬ R a := fun h => hnA (Or.inl (Or.inr h))
    rcases hdecomp i j l hij hil hjl a hnR with (rfl | rfl) | hj' | (rfl | rfl) | rfl
    · exact hV0a (haV ⟨0, by omega⟩)
    · exact hV1b (haV ⟨1, by omega⟩)
    · exact hnA (Or.inl (Or.inl hj'))
    · exact hdisj (pa l) ⟨(hall U hU).1, haV ⟨2, by omega⟩⟩
    · exact hdisj (pb l) ⟨(hall U hU).2, haV ⟨2, by omega⟩⟩
    · exact hnA (Or.inr rfl)
  -- Helper for extracting a collection whose sets hit at least 2 of `{pa q, pb q, c7}`.
  have hHit2 : ∀ (u v q : Fin 3), u ≠ v → u ≠ q → v ≠ q → ¬ NSupp N u q c7 →
      ∃ F : Coll Δ, N.o u v F ∧
        ∀ V : ColorSet Δ, F V → (V (pa q) ∧ V (pb q)) ∨ (V (pa q) ∧ V c7) ∨ (V (pb q) ∧ V c7) := by
    intro u v q huv huq hvq hns
    -- State `(u | v, v, v, q, inP u ∪ R)` (`r = Δ - 4`, 3 copies of `v`, 1 of `q`).
    let A : ColorSet Δ := fun a => inP u a ∨ R a
    let nbrs : Fin (Δ - (Δ - 4)) → Fin 3 := fun t => if t.val = 3 then q else v
    have hnbrs : ∀ t : Fin (Δ - (Δ - 4)), nbrs t ≠ u := by
      intro t; simp only [nbrs]; split
      · exact huq.symm
      · exact huv.symm
    obtain ⟨C, hC, hvalid⟩ := N.node_valid u (Δ - 4) (by omega) A (hcard_PR u) nbrs hnbrs
    refine ⟨C ⟨2, by omega⟩, hC ⟨2, by omega⟩, fun V2 hV2 => ?_⟩
    apply Classical.byContradiction
    intro hno
    -- At most 1 of `{pa q, pb q, c7}` is in `V2`; pick `V3 ∈ C 3` avoiding that one!
    have hex3 : ∃ V3, C ⟨3, by omega⟩ V3 ∧
        ¬ (V2 (pa q) ∧ V3 (pa q)) ∧ ¬ (V2 (pb q) ∧ V3 (pb q)) ∧ ¬ (V2 c7 ∧ V3 c7) := by
      by_cases ha : V2 (pa q)
      · have hnb : ¬ V2 (pb q) := fun hb => hno (Or.inl ⟨ha, hb⟩)
        have hnc : ¬ V2 c7 := fun hc => hno (Or.inr (Or.inl ⟨ha, hc⟩))
        obtain ⟨V3, hV3, hna⟩ := exists_avoid_of_NInt N huq (hpair_spec q).2.1 (hC ⟨3, by omega⟩)
        exact ⟨V3, hV3, fun ⟨_, h⟩ => hna h, fun ⟨h, _⟩ => hnb h, fun ⟨h, _⟩ => hnc h⟩
      · by_cases hb : V2 (pb q)
        · have hnc : ¬ V2 c7 := fun hc => hno (Or.inr (Or.inr ⟨hb, hc⟩))
          obtain ⟨V3, hV3, hnb⟩ := exists_avoid_of_NInt N huq (hpair_spec q).2.2 (hC ⟨3, by omega⟩)
          exact ⟨V3, hV3, fun ⟨h, _⟩ => ha h, fun ⟨_, h⟩ => hnb h, fun ⟨h, _⟩ => hnc h⟩
        · obtain ⟨V3, hV3, hnc⟩ := exists_avoid_of_not_NSupp N hns (hC ⟨3, by omega⟩)
          exact ⟨V3, hV3, fun ⟨h, _⟩ => ha h, fun ⟨h, _⟩ => hb h, fun ⟨_, h⟩ => hnc h⟩
    obtain ⟨V0, hV0, hV0a⟩ := exists_avoid_of_NInt N huv (hpair_spec v).2.1 (hC ⟨0, by omega⟩)
    obtain ⟨V1, hV1, hV1b⟩ := exists_avoid_of_NInt N huv (hpair_spec v).2.2 (hC ⟨1, by omega⟩)
    obtain ⟨V3, hV3, hka, hkb, hkc⟩ := hex3
    let Vs : Fin (Δ - (Δ - 4)) → ColorSet Δ := fun t =>
      if t.val = 0 then V0 else if t.val = 1 then V1 else if t.val = 2 then V2 else V3
    have hVs : ∀ t : Fin (Δ - (Δ - 4)), C t (Vs t) := by
      intro ⟨w, hw⟩
      have hw4 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases hw4 with rfl | rfl | rfl | rfl <;> simp [Vs, hV0, hV1, hV2, hV3]
    obtain ⟨a, hnA, haV⟩ := hvalid Vs hVs
    have hnR : ¬ R a := fun h => hnA (Or.inr h)
    rcases hdecomp u v q huv huq hvq a hnR with hu' | (rfl | rfl) | (rfl | rfl) | rfl
    · exact hnA (Or.inl hu')
    · exact hV0a (haV ⟨0, by omega⟩)
    · exact hV1b (haV ⟨1, by omega⟩)
    · exact hka ⟨haV ⟨2, by omega⟩, haV ⟨3, by omega⟩⟩
    · exact hkb ⟨haV ⟨2, by omega⟩, haV ⟨3, by omega⟩⟩
    · exact hkc ⟨haV ⟨2, by omega⟩, haV ⟨3, by omega⟩⟩
  -- Fact 2: Every color `j : Fin 3` has in-degree ≥ 1 for `c7` in `NSupp`.
  have hFact2 : ∀ (i j l : Fin 3), i ≠ j → i ≠ l → j ≠ l →
      NSupp N i j c7 ∨ NSupp N l j c7 := by
    intro i j l hij hil hjl
    apply Classical.byContradiction
    intro hno
    have hnij : ¬ NSupp N i j c7 := fun h => hno (Or.inl h)
    have hnlj : ¬ NSupp N l j c7 := fun h => hno (Or.inr h)
    obtain ⟨Dstar, hDstar, hDhit2⟩ := hHit2 l i j hil.symm hjl.symm hij hnlj
    -- State `(i | j, j, l, l, inP i ∪ R)` (`r = Δ - 4`).
    let A : ColorSet Δ := fun a => inP i a ∨ R a
    let nbrs : Fin (Δ - (Δ - 4)) → Fin 3 := fun t => if t.val < 2 then j else l
    have hnbrs : ∀ t : Fin (Δ - (Δ - 4)), nbrs t ≠ i := by
      intro t; simp only [nbrs]; split
      · exact hij.symm
      · exact hil.symm
    obtain ⟨E, hE, hvalid⟩ := N.node_valid i (Δ - 4) (by omega) A (hcard_PR i) nbrs hnbrs
    obtain ⟨V, W2, hV, hW2, hdisj⟩ := N.edge_compat l i hil.symm Dstar (E ⟨2, by omega⟩) hDstar (hE ⟨2, by omega⟩)
    -- `E 1` kills one of `inP l` (Fact 1), and `E 3` kills the other (via `NInt N l`).
    obtain ⟨W1, hW1, hW1miss⟩ := hFact1 i j l hij hil hjl (E ⟨1, by omega⟩) (hE ⟨1, by omega⟩)
    have hexW3 : ∃ W3, E ⟨3, by omega⟩ W3 ∧ ¬ (W1 (pa l) ∧ W3 (pa l)) ∧ ¬ (W1 (pb l) ∧ W3 (pb l)) := by
      rcases hW1miss with hna | hnb
      · obtain ⟨W3, hW3, hnb'⟩ := exists_avoid_of_NInt N hil (hpair_spec l).2.2 (hE ⟨3, by omega⟩)
        exact ⟨W3, hW3, fun ⟨h, _⟩ => hna h, fun ⟨_, h⟩ => hnb' h⟩
      · obtain ⟨W3, hW3, hna'⟩ := exists_avoid_of_NInt N hil (hpair_spec l).2.1 (hE ⟨3, by omega⟩)
        exact ⟨W3, hW3, fun ⟨_, h⟩ => hna' h, fun ⟨h, _⟩ => hnb h⟩
    obtain ⟨W3, hW3, hkla, hklb⟩ := hexW3
    -- `W2` avoids ≥ 2 of `{pa j, pb j, c7}`; `E 0` kills the remaining one!
    have hexW0 : ∃ W0, E ⟨0, by omega⟩ W0 ∧
        ¬ (W2 (pa j) ∧ W0 (pa j)) ∧ ¬ (W2 (pb j) ∧ W0 (pb j)) ∧ ¬ (W2 c7 ∧ W0 c7) := by
      rcases hDhit2 V hV with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
      · obtain ⟨W0, hW0, hnc⟩ := exists_avoid_of_not_NSupp N hnij (hE ⟨0, by omega⟩)
        exact ⟨W0, hW0, fun ⟨h, _⟩ => hdisj (pa j) ⟨ha, h⟩, fun ⟨h, _⟩ => hdisj (pb j) ⟨hb, h⟩, fun ⟨_, h⟩ => hnc h⟩
      · obtain ⟨W0, hW0, hnb⟩ := exists_avoid_of_NInt N hij (hpair_spec j).2.2 (hE ⟨0, by omega⟩)
        exact ⟨W0, hW0, fun ⟨h, _⟩ => hdisj (pa j) ⟨ha, h⟩, fun ⟨_, h⟩ => hnb h, fun ⟨h, _⟩ => hdisj c7 ⟨hc, h⟩⟩
      · obtain ⟨W0, hW0, hna⟩ := exists_avoid_of_NInt N hij (hpair_spec j).2.1 (hE ⟨0, by omega⟩)
        exact ⟨W0, hW0, fun ⟨_, h⟩ => hna h, fun ⟨h, _⟩ => hdisj (pb j) ⟨hb, h⟩, fun ⟨h, _⟩ => hdisj c7 ⟨hc, h⟩⟩
    obtain ⟨W0, hW0, hkja, hkjb, hkjc⟩ := hexW0
    let Ws : Fin (Δ - (Δ - 4)) → ColorSet Δ := fun t =>
      if t.val = 0 then W0 else if t.val = 1 then W1 else if t.val = 2 then W2 else W3
    have hWs : ∀ t : Fin (Δ - (Δ - 4)), E t (Ws t) := by
      intro ⟨w, hw⟩
      have hw4 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases hw4 with rfl | rfl | rfl | rfl <;> simp [Ws, hW0, hW1, hW2, hW3]
    obtain ⟨a, hnA, haW⟩ := hvalid Ws hWs
    have hnR : ¬ R a := fun h => hnA (Or.inr h)
    rcases hdecomp i j l hij hil hjl a hnR with hi' | (rfl | rfl) | (rfl | rfl) | rfl
    · exact hnA (Or.inl hi')
    · exact hkja ⟨haW ⟨2, by omega⟩, haW ⟨0, by omega⟩⟩
    · exact hkjb ⟨haW ⟨2, by omega⟩, haW ⟨0, by omega⟩⟩
    · exact hkla ⟨haW ⟨1, by omega⟩, haW ⟨3, by omega⟩⟩
    · exact hklb ⟨haW ⟨1, by omega⟩, haW ⟨3, by omega⟩⟩
    · exact hkjc ⟨haW ⟨2, by omega⟩, haW ⟨0, by omega⟩⟩
  -- Step 3: `NSupp _ _ c7` forms a directed 3-cycle `i → j → l → i`.
  have hcycle : ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      NSupp N i j c7 ∧ NSupp N j l c7 ∧ NSupp N l i c7 := by
    let c0 : Fin 3 := ⟨0, by omega⟩
    let c1 : Fin 3 := ⟨1, by omega⟩
    let c2 : Fin 3 := ⟨2, by omega⟩
    have h01 : c0 ≠ c1 := Fin.ne_of_val_ne (by simp [c0, c1])
    have h02 : c0 ≠ c2 := Fin.ne_of_val_ne (by simp [c0, c2])
    have h12 : c1 ≠ c2 := Fin.ne_of_val_ne (by simp [c1, c2])
    have hin0 := hFact2 c1 c0 c2 h01.symm h12 h02
    have hin1 := hFact2 c0 c1 c2 h01 h02 h12
    have hin2 := hFact2 c0 c2 c1 h02 h01 h12.symm
    rcases hin0 with h10 | h20
    · -- `1 → 0`, so `¬ (0 → 1)`, hence `2 → 1` (from `hin1`), so `¬ (1 → 2)`, hence `0 → 2` (from `hin2`).
      have h21 : NSupp N c2 c1 c7 := by
        rcases hin1 with h01s | h21s
        · exact False.elim (NSupp_disjoint N h01 h01s h10)
        · exact h21s
      have h02s : NSupp N c0 c2 c7 := by
        rcases hin2 with h02s | h12s
        · exact h02s
        · exact False.elim (NSupp_disjoint N h12 h12s h21)
      exact ⟨c0, c2, c1, h02, h01, h12.symm, h02s, h21, h10⟩
    · -- `2 → 0`, so `¬ (0 → 2)`, hence `1 → 2` (from `hin2`), so `¬ (2 → 1)`, hence `0 → 1` (from `hin1`).
      have h12s : NSupp N c1 c2 c7 := by
        rcases hin2 with h02s | h12s
        · exact False.elim (NSupp_disjoint N h02 h02s h20)
        · exact h12s
      have h01s : NSupp N c0 c1 c7 := by
        rcases hin1 with h01s | h21s
        · exact h01s
        · exact False.elim (NSupp_disjoint N h12 h12s h21s)
      exact ⟨c0, c1, c2, h01, h02, h12, h01s, h12s, h20⟩
  obtain ⟨i, j, l, hij, hil, hjl, hsij, hsjl, hsli⟩ := hcycle
  have hnji : ¬ NSupp N j i c7 := fun h => NSupp_disjoint N hij hsij h
  have hnlj : ¬ NSupp N l j c7 := fun h => NSupp_disjoint N hjl hsjl h
  -- From `(j | l, l, l, i, inP j ∪ R)` via `hHit2`: `F ∈ o j l` with every `V ∈ F` hitting ≥ 2 of `{pa i, pb i, c7}`.
  obtain ⟨F, hF, hFhit2⟩ := hHit2 j l i hjl hij.symm hil.symm hnji
  -- Final kill: state `(l | i, j, j, j, inP l ∪ R)` (`r = Δ - 4`).
  let A : ColorSet Δ := fun a => inP l a ∨ R a
  let nbrs : Fin (Δ - (Δ - 4)) → Fin 3 := fun t => if t.val = 0 then i else j
  have hnbrs : ∀ t : Fin (Δ - (Δ - 4)), nbrs t ≠ l := by
    intro t; simp only [nbrs]; split
    · exact hil
    · exact hjl
  obtain ⟨D, hD, hvalid⟩ := N.node_valid l (Δ - 4) (by omega) A (hcard_PR l) nbrs hnbrs
  obtain ⟨V, W1, hV, hW1, hdisj⟩ := N.edge_compat j l hjl F (D ⟨1, by omega⟩) hF (hD ⟨1, by omega⟩)
  rcases hFhit2 V hV with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · -- `W1` avoids both `pa i` and `pb i`.
    -- `D 0` kills one of `inP j` (Fact 1), `D 2` kills the other of `inP j`, `D 3` kills `c7` (`¬ NSupp N l j c7`).
    obtain ⟨W0, hW0, hW0miss⟩ := hFact1 l i j hil.symm hjl.symm hij (D ⟨0, by omega⟩) (hD ⟨0, by omega⟩)
    have hexW2 : ∃ W2, D ⟨2, by omega⟩ W2 ∧ ¬ (W0 (pa j) ∧ W2 (pa j)) ∧ ¬ (W0 (pb j) ∧ W2 (pb j)) := by
      rcases hW0miss with hna | hnb
      · obtain ⟨W2, hW2, hnb'⟩ := exists_avoid_of_NInt N hjl.symm (hpair_spec j).2.2 (hD ⟨2, by omega⟩)
        exact ⟨W2, hW2, fun ⟨h, _⟩ => hna h, fun ⟨_, h⟩ => hnb' h⟩
      · obtain ⟨W2, hW2, hna'⟩ := exists_avoid_of_NInt N hjl.symm (hpair_spec j).2.1 (hD ⟨2, by omega⟩)
        exact ⟨W2, hW2, fun ⟨_, h⟩ => hna' h, fun ⟨h, _⟩ => hnb h⟩
    obtain ⟨W2, hW2, hkja, hkjb⟩ := hexW2
    obtain ⟨W3, hW3, hW3c⟩ := exists_avoid_of_not_NSupp N hnlj (hD ⟨3, by omega⟩)
    let Ws : Fin (Δ - (Δ - 4)) → ColorSet Δ := fun t =>
      if t.val = 0 then W0 else if t.val = 1 then W1 else if t.val = 2 then W2 else W3
    have hWs : ∀ t : Fin (Δ - (Δ - 4)), D t (Ws t) := by
      intro ⟨w, hw⟩
      have hw4 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases hw4 with rfl | rfl | rfl | rfl <;> simp [Ws, hW0, hW1, hW2, hW3]
    obtain ⟨a, hnA, haW⟩ := hvalid Ws hWs
    have hnR : ¬ R a := fun h => hnA (Or.inr h)
    rcases hdecomp i j l hij hil hjl a hnR with (rfl | rfl) | (rfl | rfl) | hl' | rfl
    · exact hdisj (pa i) ⟨ha, haW ⟨1, by omega⟩⟩
    · exact hdisj (pb i) ⟨hb, haW ⟨1, by omega⟩⟩
    · exact hkja ⟨haW ⟨0, by omega⟩, haW ⟨2, by omega⟩⟩
    · exact hkjb ⟨haW ⟨0, by omega⟩, haW ⟨2, by omega⟩⟩
    · exact hnA (Or.inl hl')
    · exact hW3c (haW ⟨3, by omega⟩)
  · -- `W1` avoids `pa i` and `c7`. `D 0` kills `pb i`, `D 2, D 3` kill `pa j, pb j`.
    obtain ⟨W0, hW0, hW0b⟩ := exists_avoid_of_NInt N hil.symm (hpair_spec i).2.2 (hD ⟨0, by omega⟩)
    obtain ⟨W2, hW2, hW2a⟩ := exists_avoid_of_NInt N hjl.symm (hpair_spec j).2.1 (hD ⟨2, by omega⟩)
    obtain ⟨W3, hW3, hW3b⟩ := exists_avoid_of_NInt N hjl.symm (hpair_spec j).2.2 (hD ⟨3, by omega⟩)
    let Ws : Fin (Δ - (Δ - 4)) → ColorSet Δ := fun t =>
      if t.val = 0 then W0 else if t.val = 1 then W1 else if t.val = 2 then W2 else W3
    have hWs : ∀ t : Fin (Δ - (Δ - 4)), D t (Ws t) := by
      intro ⟨w, hw⟩
      have hw4 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases hw4 with rfl | rfl | rfl | rfl <;> simp [Ws, hW0, hW1, hW2, hW3]
    obtain ⟨a, hnA, haW⟩ := hvalid Ws hWs
    have hnR : ¬ R a := fun h => hnA (Or.inr h)
    rcases hdecomp i j l hij hil hjl a hnR with (rfl | rfl) | (rfl | rfl) | hl' | rfl
    · exact hdisj (pa i) ⟨ha, haW ⟨1, by omega⟩⟩
    · exact hW0b (haW ⟨0, by omega⟩)
    · exact hW2a (haW ⟨2, by omega⟩)
    · exact hW3b (haW ⟨3, by omega⟩)
    · exact hnA (Or.inl hl')
    · exact hdisj c7 ⟨hc, haW ⟨1, by omega⟩⟩
  · -- `W1` avoids `pb i` and `c7`. `D 0` kills `pa i`, `D 2, D 3` kill `pa j, pb j`.
    obtain ⟨W0, hW0, hW0a⟩ := exists_avoid_of_NInt N hil.symm (hpair_spec i).2.1 (hD ⟨0, by omega⟩)
    obtain ⟨W2, hW2, hW2a⟩ := exists_avoid_of_NInt N hjl.symm (hpair_spec j).2.1 (hD ⟨2, by omega⟩)
    obtain ⟨W3, hW3, hW3b⟩ := exists_avoid_of_NInt N hjl.symm (hpair_spec j).2.2 (hD ⟨3, by omega⟩)
    let Ws : Fin (Δ - (Δ - 4)) → ColorSet Δ := fun t =>
      if t.val = 0 then W0 else if t.val = 1 then W1 else if t.val = 2 then W2 else W3
    have hWs : ∀ t : Fin (Δ - (Δ - 4)), D t (Ws t) := by
      intro ⟨w, hw⟩
      have hw4 : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases hw4 with rfl | rfl | rfl | rfl <;> simp [Ws, hW0, hW1, hW2, hW3]
    obtain ⟨a, hnA, haW⟩ := hvalid Ws hWs
    have hnR : ¬ R a := fun h => hnA (Or.inr h)
    rcases hdecomp i j l hij hil hjl a hnR with (rfl | rfl) | (rfl | rfl) | hl' | rfl
    · exact hW0a (haW ⟨0, by omega⟩)
    · exact hdisj (pb i) ⟨hb, haW ⟨1, by omega⟩⟩
    · exact hW2a (haW ⟨2, by omega⟩)
    · exact hW3b (haW ⟨3, by omega⟩)
    · exact hnA (Or.inl hl')
    · exact hdisj c7 ⟨hc, haW ⟨1, by omega⟩⟩

end CaseDeltaGe6

section MainImpossibility

/-- Monotonicity: any `TwoRoundAlgo Δ m₂` restricts to a `TwoRoundAlgo Δ m₁` for `m₁ ≤ m₂`. -/
def restrictAlgo {Δ m₁ m₂ : Nat} (hle : m₁ ≤ m₂) (A : TwoRoundAlgo Δ m₂) :
    TwoRoundAlgo Δ m₁ where
  run G c :=
    A.run G ⟨fun v => ⟨(c.val v).val, by have := (c.val v).isLt; omega⟩,
      fun u v hadj heq => c.property u v hadj (Fin.ext (congrArg (Fin.val (n := m₂)) heq))⟩
  proper G c u v hadj :=
    A.proper G ⟨fun v => ⟨(c.val v).val, by have := (c.val v).isLt; omega⟩,
      fun u v hadj heq => c.property u v hadj (Fin.ext (congrArg (Fin.val (n := m₂)) heq))⟩ u v hadj
  local2 G₁ G₂ c₁ c₂ v₁ v₂ iso :=
    A.local2 G₁ G₂
      ⟨fun v => ⟨(c₁.val v).val, by have := (c₁.val v).isLt; omega⟩,
        fun u v hadj heq => c₁.property u v hadj (Fin.ext (congrArg (Fin.val (n := m₂)) heq))⟩
      ⟨fun v => ⟨(c₂.val v).val, by have := (c₂.val v).isLt; omega⟩,
        fun u v hadj heq => c₂.property u v hadj (Fin.ext (congrArg (Fin.val (n := m₂)) heq))⟩
      v₁ v₂
      { toFun := iso.toFun
        invFun := iso.invFun
        left_inv := iso.left_inv
        right_inv := iso.right_inv
        map_root := iso.map_root
        map_adj := iso.map_adj
        map_color := fun x => Fin.ext (congrArg (Fin.val (n := m₁)) (iso.map_color x))
        map_deg := iso.map_deg }

/-- Main impossibility theorem: for every `Δ ≥ 4` and `m' > mStar Δ`,
    no deterministic two-round anonymous LOCAL algorithm reduces `m'` colors to `Δ + 1`. -/
theorem no_algo_above_mStar (Δ : Nat) (hΔ : 4 ≤ Δ) (m' : Nat) (hm' : mStar Δ < m') :
    ¬ Nonempty (TwoRoundAlgo Δ m') := by
  rintro ⟨A⟩
  have hA1 : TwoRoundAlgo Δ (mStar Δ + 1) := restrictAlgo (by omega) A
  by_cases h4 : Δ = 4
  · subst h4
    have hS : Pi15Sol 4 (4 + 1 + 4) := extractPi15 (by omega) (by omega) hA1
    exact no_norm_4_4 (normalizePi15 hS)
  · by_cases h5 : Δ = 5
    · subst h5
      have hS : Pi15Sol 5 (5 + 1 + 4) := extractPi15 (by omega) (by omega) hA1
      exact no_norm_5_4 (normalizePi15 hS)
    · have hge6 : 6 ≤ Δ := by omega
      have hm : mStar Δ + 1 = Δ + 1 + 3 := by
        unfold mStar
        split <;> omega
      have hA3 : TwoRoundAlgo Δ (Δ + 1 + 3) := hm ▸ hA1
      have hS : Pi15Sol Δ (Δ + 1 + 3) := extractPi15 (by omega) (by omega) hA3
      exact no_norm_ge6_3 Δ hge6 (normalizePi15 hS)

end MainImpossibility

end TwoRoundColorReduction
