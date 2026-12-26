import TwoRoundColorReduction.TreeExtraction

/-!
# Normal Form and Core Combinatorial Lemmas for Π_{1.5}

Formalizes:
- `cardPred P`: cardinality of a predicate `P : Fin n → Prop` (using classical decidability).
- `NormPi15 Δ k`: normalized Π_{1.5} solution on `k` core input colors with arbitrary blocker
  subsets `A ⊆ Fin (Δ + 1)` of size `r ≤ Δ` and `Δ - r` core neighbors.
- `normalizePi15` (Lemma 18): any `Pi15Sol Δ (Δ + 1 + k)` yields a `NormPi15 Δ k`.
- `lemma20`: for `x ≠ y` and `C ∈ o x y`, `|⋂ C| ≤ 1`.
- `lemma23_compat` and `lemma23_not_both_thick`: thickness dichotomy for `Δ ≥ 4`.
- `lemma25_align`: alignment lemma (if `C 0` contains a set `U₀` with `|U₀| ≤ Δ - 1 - r`,
  then there exists `a ∉ A` contained in `⋂ C j` for all `j ≥ 1`).
-/

namespace TwoRoundColorReduction

open Classical

section CardPred

/-- Cardinality of a predicate `P : Fin n → Prop`. -/
noncomputable def cardPred {n : Nat} (P : Fin n → Prop) : Nat :=
  countFin n (fun x => decide (P x))

theorem cardPred_le {n : Nat} (P : Fin n → Prop) : cardPred P ≤ n :=
  countFin_le n _

theorem countP_mono {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, l.countP p ≤ l.countP q := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    cases hpa : p a with
    | false =>
      cases q a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    | true =>
      have hqa := h a hpa
      simp only [↓reduceIte, hqa]
      omega

theorem cardPred_mono {n : Nat} {P Q : Fin n → Prop} (h : ∀ x, P x → Q x) :
    cardPred P ≤ cardPred Q := by
  unfold cardPred countFin
  apply countP_mono
  intro x hx
  rw [decide_eq_true_eq] at hx ⊢
  exact h x hx

theorem cardPred_congr {n : Nat} {P Q : Fin n → Prop} (h : ∀ x, P x ↔ Q x) :
    cardPred P = cardPred Q :=
  Nat.le_antisymm (cardPred_mono (fun x hx => (h x).mp hx))
                  (cardPred_mono (fun x hx => (h x).mpr hx))

theorem countP_strict_mono {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (∃ x ∈ l, q x = true ∧ p x = false) → l.countP p < l.countP q := by
  intro l
  induction l with
  | nil => rintro ⟨_, hmem, _⟩; cases hmem
  | cons a t ih =>
    rintro ⟨x, hmem, hqx, hpx⟩
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [hpx, hqx, Bool.false_eq_true, ↓reduceIte]
      have hle := countP_mono p q h t
      omega
    · have hlt := ih ⟨x, hmem', hqx, hpx⟩
      cases hpa : p a with
      | false =>
        cases q a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      | true =>
        have hqa := h a hpa
        simp only [↓reduceIte, hqa]
        omega

theorem cardPred_strict_mono {n : Nat} {P Q : Fin n → Prop}
    (h : ∀ x, P x → Q x) (hex : ∃ x, Q x ∧ ¬ P x) :
    cardPred P < cardPred Q := by
  unfold cardPred countFin
  apply countP_strict_mono
  · intro x hx
    rw [decide_eq_true_eq] at hx ⊢
    exact h x hx
  · obtain ⟨x, hqx, hpx⟩ := hex
    exact ⟨x, List.mem_finRange x, decide_eq_true hqx, decide_eq_false hpx⟩

theorem countP_add_compl {α : Type} (p : α → Bool) :
    ∀ l : List α, l.countP p + l.countP (fun x => !p x) = l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem cardPred_add_compl {n : Nat} (P : Fin n → Prop) :
    cardPred P + cardPred (fun x => ¬ P x) = n := by
  unfold cardPred countFin
  dsimp only
  have heq : (List.finRange n).countP (fun x => @decide (¬ P x) (propDecidable _)) =
      (List.finRange n).countP (fun x => !(@decide (P x) (propDecidable _))) := by
    apply List.countP_congr
    intro x _
    by_cases h : P x <;> simp [h]
  rw [heq, countP_add_compl, List.length_finRange]

theorem cardPred_disjoint_add {n : Nat} {P Q : Fin n → Prop}
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    cardPred (fun x => P x ∨ Q x) = cardPred P + cardPred Q := by
  unfold cardPred countFin
  dsimp only
  have hgen : ∀ l : List (Fin n),
      l.countP (fun x => decide (P x ∨ Q x)) =
      l.countP (fun x => decide (P x)) + l.countP (fun x => decide (Q x)) := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons]
      by_cases hp : P a <;> by_cases hq : Q a
      · exact False.elim (hdisj a ⟨hp, hq⟩)
      · have h1 : decide (P a ∨ Q a) = true := decide_eq_true (Or.inl hp)
        have h2 : decide (P a) = true := decide_eq_true hp
        have h3 : decide (Q a) = false := decide_eq_false hq
        rw [h1, h2, h3]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have h1 : decide (P a ∨ Q a) = true := decide_eq_true (Or.inr hq)
        have h2 : decide (P a) = false := decide_eq_false hp
        have h3 : decide (Q a) = true := decide_eq_true hq
        rw [h1, h2, h3]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have h1 : decide (P a ∨ Q a) = false := decide_eq_false (fun h => h.elim hp hq)
        have h2 : decide (P a) = false := decide_eq_false hp
        have h3 : decide (Q a) = false := decide_eq_false hq
        rw [h1, h2, h3]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hcongr : (List.finRange n).countP (fun x => @decide (P x ∨ Q x) (propDecidable _)) =
      (List.finRange n).countP (fun x => decide (P x ∨ Q x)) := by
    apply List.countP_congr
    intro x _
    by_cases h : P x ∨ Q x <;> simp [h]
  rw [hcongr]
  exact hgen (List.finRange n)

theorem cardPred_le_sum_disjoint {n : Nat} {P Q : Fin n → Prop}
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    cardPred P + cardPred Q ≤ n := by
  rw [← cardPred_disjoint_add hdisj]
  exact cardPred_le _

theorem cardPred_pos_iff {n : Nat} {P : Fin n → Prop} :
    0 < cardPred P ↔ ∃ x, P x := by
  unfold cardPred countFin
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨x, _, hx⟩; exact ⟨x, of_decide_eq_true hx⟩
  · rintro ⟨x, hx⟩; exact ⟨x, List.mem_finRange x, decide_eq_true hx⟩

theorem cardPred_zero_iff {n : Nat} {P : Fin n → Prop} :
    cardPred P = 0 ↔ ∀ x, ¬ P x := by
  constructor
  · intro h x hx
    have hpos : 0 < cardPred P := cardPred_pos_iff.mpr ⟨x, hx⟩
    omega
  · intro hall
    by_cases hpos : 0 < cardPred P
    · obtain ⟨x, hx⟩ := cardPred_pos_iff.mp hpos
      exact False.elim (hall x hx)
    · omega

theorem cardPred_singleton {n : Nat} (a : Fin n) :
    cardPred (fun x => x = a) = 1 := by
  unfold cardPred countFin
  dsimp only
  have hgen : ∀ (l : List (Fin n)), l.Nodup →
      l.countP (fun x => decide (x = a)) = if a ∈ l then 1 else 0 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons b t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.countP_cons, List.mem_cons]
      by_cases hba : b = a
      · subst hba
        have hnot : b ∉ t := hnd.1
        rw [ih hnd.2]
        simp [hnot]
      · have hne : a ≠ b := Ne.symm hba
        rw [ih hnd.2]
        simp [hba, hne]
  have hcongr : (List.finRange n).countP (fun x => @decide (x = a) (propDecidable _)) =
      (List.finRange n).countP (fun x => decide (x = a)) := by
    apply List.countP_congr
    intro x _
    by_cases h : x = a <;> simp [h]
  rw [hcongr, hgen (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

theorem cardPred_insert {n : Nat} {P : Fin n → Prop} {a : Fin n} (ha : ¬ P a) :
    cardPred (fun x => x = a ∨ P x) = cardPred P + 1 := by
  rw [cardPred_disjoint_add, cardPred_singleton]
  · omega
  · intro x ⟨rfl, hpx⟩; exact ha hpx

theorem cardPred_erase {n : Nat} {P : Fin n → Prop} {a : Fin n} (ha : P a) :
    cardPred (fun x => P x ∧ x ≠ a) + 1 = cardPred P := by
  have heq : cardPred P = cardPred (fun x => x = a ∨ (P x ∧ x ≠ a)) := by
    apply cardPred_congr
    intro x
    by_cases hx : x = a
    · subst hx; simp [ha]
    · simp [hx]
  rw [heq, cardPred_insert (by simp)]

theorem cardPred_le_one_iff {n : Nat} {P : Fin n → Prop} :
    cardPred P ≤ 1 ↔ ∀ x y, P x → P y → x = y := by
  constructor
  · intro hle x y hx hy
    by_cases hxy : x = y
    · exact hxy
    · have hsub : cardPred (fun z => z = x ∨ z = y) ≤ cardPred P := by
        apply cardPred_mono
        rintro z (rfl | rfl) <;> assumption
      have h2 : cardPred (fun z => z = x ∨ z = y) = 2 := by
        rw [cardPred_insert (by simp [hxy]), cardPred_singleton]
      omega
  · intro hall
    by_cases hex : ∃ x, P x
    · obtain ⟨x, hx⟩ := hex
      have hle : cardPred P ≤ cardPred (fun y => y = x) := by
        apply cardPred_mono
        intro y hy; exact hall y x hy hx
      rw [cardPred_singleton] at hle
      exact hle
    · have h0 : cardPred P = 0 := cardPred_zero_iff.mpr (fun x hx => hex ⟨x, hx⟩)
      omega

theorem cardPred_ge_two_iff {n : Nat} {P : Fin n → Prop} :
    2 ≤ cardPred P ↔ ∃ x y, x ≠ y ∧ P x ∧ P y := by
  constructor
  · intro hge
    apply Classical.byContradiction
    intro hno
    have hle1 : cardPred P ≤ 1 := cardPred_le_one_iff.mpr fun x y hx hy => by
      by_cases hxy : x = y
      · exact hxy
      · exact False.elim (hno ⟨x, y, hxy, hx, hy⟩)
    omega
  · rintro ⟨x, y, hxy, hx, hy⟩
    have hsub : cardPred (fun z => z = x ∨ z = y) ≤ cardPred P := by
      apply cardPred_mono
      rintro z (rfl | rfl) <;> assumption
    rw [cardPred_insert (by simp [hxy]), cardPred_singleton] at hsub
    exact hsub

theorem cardPred_sub_le {n : Nat} (P Q : Fin n → Prop) :
    cardPred P ≤ cardPred (fun x => P x ∧ ¬ Q x) + cardPred Q := by
  have h1 : cardPred P ≤ cardPred (fun x => (P x ∧ ¬ Q x) ∨ Q x) := by
    apply cardPred_mono
    intro x hpx
    by_cases hqx : Q x
    · exact Or.inr hqx
    · exact Or.inl ⟨hpx, hqx⟩
  rw [cardPred_disjoint_add] at h1
  · exact h1
  · intro x ⟨⟨_, hnq⟩, hq⟩; exact hnq hq

/-- If `f : Fin n → Fin m` is injective on `P`, then `cardPred P ≤ m`. -/
theorem cardPred_le_of_inj {n m : Nat} (P : Fin n → Prop) (f : Fin n → Fin m)
    (hinj : ∀ x y, P x → P y → f x = f y → x = y) :
    cardPred P ≤ m := by
  have hle : cardPred P ≤ cardPred (fun y : Fin m => ∃ x : Fin n, P x ∧ f x = y) := by
    unfold cardPred countFin
    have hgen : ∀ (l : List (Fin n)), l.Nodup →
        l.countP (fun x => decide (P x)) ≤
        (List.finRange m).countP (fun y => decide (∃ x ∈ l, P x ∧ f x = y)) := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.countP_cons]
        by_cases hpa : P a
        · simp only [decide_eq_true hpa, ↓reduceIte]
          have hlt : (List.finRange m).countP (fun y => decide (∃ x ∈ t, P x ∧ f x = y)) <
              (List.finRange m).countP (fun y => decide (∃ x ∈ a :: t, P x ∧ f x = y)) := by
            apply countP_strict_mono
            · intro y hy
              rw [decide_eq_true_eq] at hy ⊢
              obtain ⟨x, hx, hpx, hfx⟩ := hy
              exact ⟨x, List.mem_cons_of_mem a hx, hpx, hfx⟩
            · refine ⟨f a, List.mem_finRange (f a), ?_, ?_⟩
              · rw [decide_eq_true_eq]; exact ⟨a, List.mem_cons_self, hpa, rfl⟩
              · rw [decide_eq_false_iff_not]
                rintro ⟨x, hxt, hpx, hfx⟩
                have heq := hinj x a hpx hpa hfx
                subst heq
                exact hnd.1 hxt
          have iht := ih hnd.2
          omega
        · simp only [decide_eq_false hpa, Bool.false_eq_true, ↓reduceIte]
          have hle' : (List.finRange m).countP (fun y => decide (∃ x ∈ t, P x ∧ f x = y)) ≤
              (List.finRange m).countP (fun y => decide (∃ x ∈ a :: t, P x ∧ f x = y)) := by
            apply countP_mono
            intro y hy
            rw [decide_eq_true_eq] at hy ⊢
            obtain ⟨x, hx, hpx, hfx⟩ := hy
            exact ⟨x, List.mem_cons_of_mem a hx, hpx, hfx⟩
          have iht := ih hnd.2
          omega
    have h1 := hgen (List.finRange n) (List.nodup_finRange n)
    have h2 : (List.finRange m).countP (fun y => decide (∃ x ∈ List.finRange n, P x ∧ f x = y)) =
        (List.finRange m).countP (fun x => @decide (∃ x_1 : Fin n, P x_1 ∧ f x_1 = x) (propDecidable _)) := by
      apply List.countP_congr
      intro y _
      by_cases h : ∃ x : Fin n, P x ∧ f x = y
      · have h' : ∃ x ∈ List.finRange n, P x ∧ f x = y := by
          obtain ⟨x, hx⟩ := h; exact ⟨x, List.mem_finRange x, hx⟩
        simp [h]
      · have h' : ¬ ∃ x ∈ List.finRange n, P x ∧ f x = y := by
          rintro ⟨x, _, hx⟩; exact h ⟨x, hx⟩
        simp [h]
    dsimp only
    rw [← h2]
    exact h1
  exact Nat.le_trans hle (cardPred_le _)

/-- If `k ≤ cardPred P`, there exists an injection `ι : Fin k → Fin n` into `P`. -/
theorem exists_inj_into_pred {n : Nat} : ∀ (k : Nat) (P : Fin n → Prop),
    k ≤ cardPred P →
    ∃ ι : Fin k → Fin n, (∀ i j, ι i = ι j → i = j) ∧ ∀ i, P (ι i) := by
  intro k
  induction k with
  | zero =>
    intro P _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro P hk
    have hpos : 0 < cardPred P := by omega
    obtain ⟨a, ha⟩ := cardPred_pos_iff.mp hpos
    let P' : Fin n → Prop := fun x => P x ∧ x ≠ a
    have hcard' : cardPred P' + 1 = cardPred P := cardPred_erase ha
    obtain ⟨ι', hinj', hmem'⟩ := ih P' (by omega)
    let ι : Fin (k + 1) → Fin n := fun i =>
      if hi : i.val < k then ι' ⟨i.val, hi⟩ else a
    refine ⟨ι, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · simp only [ι, hi, hj, ↓reduceDIte] at hij
        have heq := hinj' ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · simp only [ι, hi, hj, ↓reduceDIte] at hij
        exact False.elim ((hmem' ⟨i.val, hi⟩).2 hij)
      · simp only [ι, hi, hj, ↓reduceDIte] at hij
        exact False.elim ((hmem' ⟨j.val, hj⟩).2 hij.symm)
      · exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.val < k
      · simp only [ι, hi, ↓reduceDIte]; exact (hmem' ⟨i.val, hi⟩).1
      · simp only [ι, hi, ↓reduceDIte]; exact ha

/-- If `cardPred P = k`, there exists a bijection `ι : Fin k → Fin n` onto `P`. -/
theorem exists_bij_onto_pred {n : Nat} : ∀ (k : Nat) (P : Fin n → Prop),
    cardPred P = k →
    ∃ ι : Fin k → Fin n, (∀ i j, ι i = ι j → i = j) ∧ (∀ i, P (ι i)) ∧
      (∀ x, P x → ∃ i, ι i = x) := by
  intro k
  induction k with
  | zero =>
    intro P hcard
    have h0 := cardPred_zero_iff.mp hcard
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun x hx => False.elim (h0 x hx)⟩
  | succ k ih =>
    intro P hcard
    have hpos : 0 < cardPred P := by omega
    obtain ⟨a, ha⟩ := cardPred_pos_iff.mp hpos
    let P' : Fin n → Prop := fun x => P x ∧ x ≠ a
    have hcard' : cardPred P' = k := by
      have h1 := cardPred_erase ha
      dsimp only [P']
      omega
    obtain ⟨ι', hinj', hmem', hsurj'⟩ := ih P' hcard'
    let ι : Fin (k + 1) → Fin n := fun i =>
      if hi : i.val < k then ι' ⟨i.val, hi⟩ else a
    refine ⟨ι, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · simp only [ι, hi, hj, ↓reduceDIte] at hij
        exact Fin.ext (by simpa using congrArg Fin.val (hinj' ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij))
      · simp only [ι, hi, hj, ↓reduceDIte] at hij
        exact False.elim ((hmem' ⟨i.val, hi⟩).2 hij)
      · simp only [ι, hi, hj, ↓reduceDIte] at hij
        exact False.elim ((hmem' ⟨j.val, hj⟩).2 hij.symm)
      · exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.val < k
      · simp only [ι, hi, ↓reduceDIte]; exact (hmem' ⟨i.val, hi⟩).1
      · simp only [ι, hi, ↓reduceDIte]; exact ha
    · intro x hpx
      by_cases hxa : x = a
      · subst hxa
        refine ⟨⟨k, by omega⟩, ?_⟩
        simp [ι]
      · obtain ⟨j, hj⟩ := hsurj' x ⟨hpx, hxa⟩
        refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp [ι, j.isLt, hj]

/-- Exact image cardinality of an injection `f : Fin k → Fin n`. -/
theorem cardPred_image_inj {n : Nat} : ∀ (k : Nat) (f : Fin k → Fin n),
    (∀ i j, f i = f j → i = j) →
    cardPred (fun x : Fin n => ∃ i : Fin k, f i = x) = k := by
  intro k
  induction k with
  | zero =>
    intro f _
    exact cardPred_zero_iff.mpr (fun x ⟨i, _⟩ => Fin.elim0 i)
  | succ k ih =>
    intro f hinj
    let f' : Fin k → Fin n := fun i => f ⟨i.val, by omega⟩
    have hinj' : ∀ i j, f' i = f' j → i = j := by
      intro i j h
      have heq := hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ h
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    have hnot : ¬ (∃ i : Fin k, f' i = f ⟨k, by omega⟩) := by
      rintro ⟨i, hi⟩
      have heq := hinj ⟨i.val, by omega⟩ ⟨k, by omega⟩ hi
      have hval := congrArg Fin.val heq
      simp only at hval
      omega
    have hcongr : cardPred (fun x : Fin n => ∃ i : Fin (k + 1), f i = x) =
        cardPred (fun x : Fin n => x = f ⟨k, by omega⟩ ∨ ∃ i : Fin k, f' i = x) := by
      apply cardPred_congr
      intro x
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.val < k
        · exact Or.inr ⟨⟨i.val, hi⟩, rfl⟩
        · have hik : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; simp only; omega)
          exact Or.inl (congrArg f hik)
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨⟨k, by omega⟩, rfl⟩
        · exact ⟨⟨i.val, by omega⟩, rfl⟩
    rw [hcongr, cardPred_insert hnot, ih f' hinj']

end CardPred

section Normalization

/-- Support of edge `x ⇀ y` in an unnormalized `Pi15Sol`. -/
def Supp {Δ m' : Nat} (S : Pi15Sol Δ m') (x y : Fin m') (a : Fin (Δ + 1)) : Prop :=
  ∃ C : Coll Δ, S.o x y C ∧ ∀ U : ColorSet Δ, C U → U a

/-- Internal color `a` of input color `x` in an unnormalized `Pi15Sol`. -/
def IntColor {Δ m' : Nat} (S : Pi15Sol Δ m') (x : Fin m') (a : Fin (Δ + 1)) : Prop :=
  ∀ y : Fin m', y ≠ x → Supp S x y a

theorem IntColor_disjoint {Δ m' : Nat} (S : Pi15Sol Δ m') {x y : Fin m'} (hxy : x ≠ y)
    {a : Fin (Δ + 1)} (hx : IntColor S x a) (hy : IntColor S y a) : False := by
  obtain ⟨C, hC, hCa⟩ := hx y hxy.symm
  obtain ⟨D, hD, hDa⟩ := hy x hxy
  obtain ⟨U, V, hU, hV, hdisj⟩ := S.edge_compat x y hxy C D hC hD
  exact hdisj a ⟨hCa U hU, hDa V hV⟩

/-- Normalized Π_{1.5} solution on `k` core input colors with arbitrary blocker subsets
    `A ⊆ Fin (Δ + 1)` of size `r ≤ Δ` and `Δ - r` core neighbors. -/
structure NormPi15 (Δ k : Nat) where
  o : Fin k → Fin k → Coll Δ → Prop
  edge_compat : ∀ x y : Fin k, x ≠ y → ∀ C D : Coll Δ,
    o x y C → o y x D → ∃ U V : ColorSet Δ, C U ∧ D V ∧ ∀ a : Fin (Δ + 1), ¬ (U a ∧ V a)
  node_valid : ∀ (x : Fin k) (r : Nat), r ≤ Δ →
    ∀ (A : ColorSet Δ), cardPred A = r →
    ∀ (nbrs : Fin (Δ - r) → Fin k), (∀ j, nbrs j ≠ x) →
    ∃ C : Fin (Δ - r) → Coll Δ, (∀ j, o x (nbrs j) (C j)) ∧
      ∀ U : Fin (Δ - r) → ColorSet Δ, (∀ j, C j (U j)) →
        ∃ a : Fin (Δ + 1), ¬ A a ∧ ∀ j, U j a

/-- Strong induction helper for Lemma 18 (`normalizePi15`). -/
theorem normalizePi15_aux {Δ k : Nat} :
    ∀ (bound : Nat) (S : Pi15Sol Δ (Δ + 1 + k)),
      cardPred (fun x : Fin (Δ + 1 + k) => ∀ a : Fin (Δ + 1), ¬ IntColor S x a) ≤ bound →
      Nonempty (NormPi15 Δ k) := by
  intro bound
  induction bound with
  | zero =>
    intro S hle
    -- Impossible if k > 0; if k = 0, trivial `NormPi15 Δ 0`
    by_cases hk : k = 0
    · subst hk
      exact ⟨{
        o := fun x => Fin.elim0 x
        edge_compat := fun x => Fin.elim0 x
        node_valid := fun x => Fin.elim0 x
      }⟩
    · -- Show `cardPred (I_empty) ≥ k`, contradicting `≤ 0`
      let hasInt : Fin (Δ + 1 + k) → Prop := fun x => ∃ a : Fin (Δ + 1), IntColor S x a
      have hhasInt_le : cardPred hasInt ≤ Δ + 1 := by
        let f : Fin (Δ + 1 + k) → Fin (Δ + 1) := fun x =>
          if h : hasInt x then Classical.choose h else ⟨0, by omega⟩
        apply cardPred_le_of_inj hasInt f
        intro x y hx hy hf
        by_cases hxy : x = y
        · exact hxy
        · simp only [f, hx, hy, ↓reduceDIte] at hf
          have hxa : IntColor S x (Classical.choose hx) := Classical.choose_spec hx
          have hya : IntColor S y (Classical.choose hy) := Classical.choose_spec hy
          rw [← hf] at hya
          exact False.elim (IntColor_disjoint S hxy hxa hya)
      have hcompl := cardPred_add_compl hasInt
      have hcongr : cardPred (fun x => ¬ hasInt x) =
          cardPred (fun x => ∀ a, ¬ IntColor S x a) := by
        apply cardPred_congr
        intro x
        simp only [hasInt, not_exists]
      omega
  | succ b ih =>
    intro S hle
    let I_empty : Fin (Δ + 1 + k) → Prop := fun x => ∀ a : Fin (Δ + 1), ¬ IntColor S x a
    by_cases hstep : ∃ (x₀ : Fin (Δ + 1 + k)) (a₀ : Fin (Δ + 1)),
        I_empty x₀ ∧ ∀ y : Fin (Δ + 1 + k), y ≠ x₀ → ¬ Supp S y x₀ a₀
    · -- Enlarge `S.o` by adding `{{a₀}}` on all edges `x₀ ⇀ y` (`y ≠ x₀`)
      obtain ⟨x₀, a₀, hx₀, hnoSupp⟩ := hstep
      let S' : Pi15Sol Δ (Δ + 1 + k) := {
        o := fun x y C => S.o x y C ∨ (x = x₀ ∧ y ≠ x₀ ∧ C = fun U => U = fun a => a = a₀)
        edge_compat := by
          intro x y hxy C D hC hD
          rcases hC with hC | ⟨rfl, _, rfl⟩
          · rcases hD with hD | ⟨rfl, _, rfl⟩
            · exact S.edge_compat x y hxy C D hC hD
            · have hns := hnoSupp x hxy
              have hexU : ∃ U, C U ∧ ¬ U a₀ := by
                apply Classical.byContradiction
                intro hall
                apply hns
                refine ⟨C, hC, fun U hU => ?_⟩
                apply Classical.byContradiction
                intro hna
                exact hall ⟨U, hU, hna⟩
              obtain ⟨U, hU, hna⟩ := hexU
              exact ⟨U, fun a => a = a₀, hU, rfl, fun a ⟨hua, haeq⟩ => hna (haeq ▸ hua)⟩
          · rcases hD with hD | ⟨heq, _, _⟩
            · have hns := hnoSupp y hxy.symm
              have hexV : ∃ V, D V ∧ ¬ V a₀ := by
                apply Classical.byContradiction
                intro hall
                apply hns
                refine ⟨D, hD, fun V hV => ?_⟩
                apply Classical.byContradiction
                intro hna
                exact hall ⟨V, hV, hna⟩
              obtain ⟨V, hV, hna⟩ := hexV
              exact ⟨fun a => a = a₀, V, rfl, hV, fun a ⟨haeq, hva⟩ => hna (haeq ▸ hva)⟩
            · exact False.elim (hxy heq.symm)
        node_valid := by
          intro x nbrs hnbrs
          obtain ⟨C, hC, hvalid⟩ := S.node_valid x nbrs hnbrs
          exact ⟨C, fun j => Or.inl (hC j), hvalid⟩
      }
      -- `I_empty S'` is strictly smaller than `I_empty S`
      have hsub : ∀ x, (∀ a, ¬ IntColor S' x a) → I_empty x := by
        intro x hx a hInt
        apply hx a
        intro y hy
        obtain ⟨C, hC, hCa⟩ := hInt y hy
        exact ⟨C, Or.inl hC, hCa⟩
      have hnewInt : IntColor S' x₀ a₀ := by
        intro y hy
        refine ⟨fun U => U = fun a => a = a₀, Or.inr ⟨rfl, hy, rfl⟩, ?_⟩
        intro U hU
        rw [hU]
      have hlt : cardPred (fun x => ∀ a, ¬ IntColor S' x a) < cardPred I_empty := by
        apply cardPred_strict_mono hsub
        refine ⟨x₀, hx₀, fun h => h a₀ hnewInt⟩
      dsimp only [I_empty] at hlt
      exact ih S' (by omega)
    · -- No enlargement possible: every `x ∈ I_empty` and `a : Fin (Δ + 1)` has `y ≠ x` with `Supp S y x a`
      have hblock : ∀ x : Fin (Δ + 1 + k), I_empty x → ∀ a : Fin (Δ + 1),
          ∃ y : Fin (Δ + 1 + k), y ≠ x ∧ Supp S y x a := by
        intro x hx a
        apply Classical.byContradiction
        intro hno
        apply hstep
        refine ⟨x, a, hx, fun y hy hs => hno ⟨y, hy, hs⟩⟩
      -- Show `k ≤ cardPred I_empty`
      let hasInt : Fin (Δ + 1 + k) → Prop := fun x => ∃ a : Fin (Δ + 1), IntColor S x a
      have hhasInt_le : cardPred hasInt ≤ Δ + 1 := by
        let f : Fin (Δ + 1 + k) → Fin (Δ + 1) := fun x =>
          if h : hasInt x then Classical.choose h else ⟨0, by omega⟩
        apply cardPred_le_of_inj hasInt f
        intro x y hx hy hf
        by_cases hxy : x = y
        · exact hxy
        · simp only [f, hx, hy, ↓reduceDIte] at hf
          have hxa : IntColor S x (Classical.choose hx) := Classical.choose_spec hx
          have hya : IntColor S y (Classical.choose hy) := Classical.choose_spec hy
          rw [← hf] at hya
          exact False.elim (IntColor_disjoint S hxy hxa hya)
      have hcompl := cardPred_add_compl hasInt
      have hcongr : cardPred (fun x => ¬ hasInt x) = cardPred I_empty := by
        apply cardPred_congr
        intro x
        simp only [hasInt, I_empty, not_exists]
      have hk_le : k ≤ cardPred I_empty := by omega
      obtain ⟨ι, hinj, hmem⟩ := exists_inj_into_pred k I_empty hk_le
      refine ⟨{
        o := fun x y C => S.o (ι x) (ι y) C
        edge_compat := fun x y hxy C D hC hD =>
          S.edge_compat (ι x) (ι y) (fun h => hxy (hinj x y h)) C D hC hD
        node_valid := by
          intro x r hr A hA nbrs hnbrs
          obtain ⟨α, _, hαmem, hαsurj⟩ := exists_bij_onto_pred r A hA
          -- For each `t : Fin r`, pick blocker neighbor `y_t ≠ ι x` with `Supp S y_t (ι x) (α t)`
          have hblk : ∀ t : Fin r, ∃ y : Fin (Δ + 1 + k), y ≠ ι x ∧ Supp S y (ι x) (α t) :=
            fun t => hblock (ι x) (hmem x) (α t)
          let yB : Fin r → Fin (Δ + 1 + k) := fun t => Classical.choose (hblk t)
          have hyB_ne : ∀ t : Fin r, yB t ≠ ι x := fun t => (Classical.choose_spec (hblk t)).1
          have hyB_supp : ∀ t : Fin r, Supp S (yB t) (ι x) (α t) := fun t => (Classical.choose_spec (hblk t)).2
          let allNbrs : Fin Δ → Fin (Δ + 1 + k) := fun j =>
            if hj : j.val < Δ - r then ι (nbrs ⟨j.val, hj⟩)
            else yB ⟨j.val - (Δ - r), by omega⟩
          have hallNbrs : ∀ j : Fin Δ, allNbrs j ≠ ι x := by
            intro j
            by_cases hj : j.val < Δ - r
            · simp only [allNbrs, hj, ↓reduceDIte]
              intro heq; exact hnbrs ⟨j.val, hj⟩ (hinj _ _ heq)
            · simp only [allNbrs, hj, ↓reduceDIte]
              exact hyB_ne _
          obtain ⟨Call, hCall, hvalid⟩ := S.node_valid (ι x) allNbrs hallNbrs
          refine ⟨fun j => Call ⟨j.val, by omega⟩, ?_, ?_⟩
          · intro j
            have h1 := hCall ⟨j.val, by omega⟩
            simp only [allNbrs, j.isLt, ↓reduceDIte] at h1
            exact h1
          · intro U hU
            -- For each `t : Fin r`, pick `W_t ∈ Call (Δ - r + t)` avoiding `α t`
            have hW_ex : ∀ t : Fin r, ∃ W : ColorSet Δ,
                Call ⟨Δ - r + t.val, by omega⟩ W ∧ ¬ W (α t) := by
              intro t
              obtain ⟨Dt, hDt, hDt_a⟩ := hyB_supp t
              have hCt : S.o (ι x) (yB t) (Call ⟨Δ - r + t.val, by omega⟩) := by
                have h1 := hCall ⟨Δ - r + t.val, by omega⟩
                have hnot : ¬ (Δ - r + t.val < Δ - r) := by omega
                have hsub : Δ - r + t.val - (Δ - r) = t.val := by omega
                simp only [allNbrs, hnot, ↓reduceDIte, hsub] at h1
                exact h1
              obtain ⟨W, V, hW, hV, hdisj⟩ := S.edge_compat (ι x) (yB t) (hyB_ne t).symm _ Dt hCt hDt
              exact ⟨W, hW, fun hWa => hdisj (α t) ⟨hWa, hDt_a V hV⟩⟩
            let W : Fin r → ColorSet Δ := fun t => Classical.choose (hW_ex t)
            have hW_mem : ∀ t : Fin r, Call ⟨Δ - r + t.val, by omega⟩ (W t) :=
              fun t => (Classical.choose_spec (hW_ex t)).1
            have hW_not : ∀ t : Fin r, ¬ W t (α t) :=
              fun t => (Classical.choose_spec (hW_ex t)).2
            let Uall : Fin Δ → ColorSet Δ := fun j =>
              if hj : j.val < Δ - r then U ⟨j.val, hj⟩
              else W ⟨j.val - (Δ - r), by omega⟩
            have hUall : ∀ j : Fin Δ, Call j (Uall j) := by
              intro j
              by_cases hj : j.val < Δ - r
              · simp only [Uall, hj, ↓reduceDIte]; exact hU ⟨j.val, hj⟩
              · simp only [Uall, hj, ↓reduceDIte]
                have hspec := hW_mem ⟨j.val - (Δ - r), by omega⟩
                have heq : (⟨Δ - r + (j.val - (Δ - r)), by omega⟩ : Fin Δ) = j := Fin.ext (by simp only; omega)
                exact (show ∀ (x y : Fin Δ), x = y → ∀ U, Call x U → Call y U from by rintro _ _ rfl _ h; exact h) _ _ heq _ hspec
            obtain ⟨a, ha⟩ := hvalid Uall hUall
            refine ⟨a, ?_, ?_⟩
            · intro hAa
              obtain ⟨t, ht⟩ := hαsurj a hAa
              have h1 := ha ⟨Δ - r + t.val, by omega⟩
              have hnot : ¬ (Δ - r + t.val < Δ - r) := by omega
              simp only [Uall, hnot, ↓reduceDIte] at h1
              have hteq : (⟨Δ - r + t.val - (Δ - r), by omega⟩ : Fin r) = t := Fin.ext (by simp only; omega)
              rw [hteq, ← ht] at h1
              exact hW_not t h1
            · intro j
              have h1 := ha ⟨j.val, by omega⟩
              simp only [Uall, j.isLt, ↓reduceDIte] at h1
              exact h1
      }⟩

/-- Lemma 18: Any `Pi15Sol Δ (Δ + 1 + k)` yields a normalized `NormPi15 Δ k`. -/
theorem normalizePi15 {Δ k : Nat} (S : Pi15Sol Δ (Δ + 1 + k)) :
    Nonempty (NormPi15 Δ k) :=
  normalizePi15_aux (Δ + 1 + k) S (cardPred_le _)

end Normalization

section CoreLemmas

/-- Support of edge `x ⇀ y` in a normalized `NormPi15 Δ k`. -/
def NSupp {Δ k : Nat} (N : NormPi15 Δ k) (x y : Fin k) (a : Fin (Δ + 1)) : Prop :=
  ∃ C : Coll Δ, N.o x y C ∧ ∀ U : ColorSet Δ, C U → U a

/-- Internal color `a` of core color `x` in `NormPi15 Δ k`. -/
def NInt {Δ k : Nat} (N : NormPi15 Δ k) (x : Fin k) (a : Fin (Δ + 1)) : Prop :=
  ∀ y : Fin k, y ≠ x → NSupp N x y a

theorem NSupp_disjoint {Δ k : Nat} (N : NormPi15 Δ k) {x y : Fin k} (hxy : x ≠ y)
    {a : Fin (Δ + 1)} (hx : NSupp N x y a) (hy : NSupp N y x a) : False := by
  obtain ⟨C, hC, hCa⟩ := hx
  obtain ⟨D, hD, hDa⟩ := hy
  obtain ⟨U, V, hU, hV, hdisj⟩ := N.edge_compat x y hxy C D hC hD
  exact hdisj a ⟨hCa U hU, hDa V hV⟩

theorem NInt_disjoint {Δ k : Nat} (N : NormPi15 Δ k) {x y : Fin k} (hxy : x ≠ y)
    {a : Fin (Δ + 1)} (hx : NInt N x a) (hy : NInt N y a) : False :=
  NSupp_disjoint N hxy (hx y hxy.symm) (hy x hxy)

/-- Lemma 20: For `Δ ≥ 2`, `x ≠ y`, and `C ∈ N.o x y`, `|⋂ C| ≤ 1`. -/
theorem lemma20 {Δ k : Nat} (hΔ : 2 ≤ Δ) (N : NormPi15 Δ k)
    {x y : Fin k} (hxy : x ≠ y) {C : Coll Δ} (hC : N.o x y C)
    {a₁ a₂ : Fin (Δ + 1)} (h1 : ∀ U, C U → U a₁) (h2 : ∀ U, C U → U a₂) :
    a₁ = a₂ := by
  by_cases heq : a₁ = a₂
  · exact heq
  · let A : ColorSet Δ := fun a => a ≠ a₁ ∧ a ≠ a₂
    have hA_compl : cardPred (fun a : Fin (Δ + 1) => ¬ A a) = 2 := by
      have hcongr : cardPred (fun a : Fin (Δ + 1) => ¬ A a) =
          cardPred (fun a : Fin (Δ + 1) => a = a₁ ∨ a = a₂) := by
        apply cardPred_congr
        intro a
        simp only [A]
        by_cases h1' : a = a₁ <;> by_cases h2' : a = a₂ <;> simp [h1', h2']
      rw [hcongr, cardPred_insert (by simp [heq]), cardPred_singleton]
    have hA_card : cardPred A = Δ - 1 := by
      have := cardPred_add_compl A
      omega
    obtain ⟨D, hD, hvalid⟩ := N.node_valid y (Δ - 1) (by omega) A hA_card
      (fun _ => x) (fun _ => hxy)
    have hD0 : N.o y x (D ⟨0, by omega⟩) := hD ⟨0, by omega⟩
    obtain ⟨U, V, hU, hV, hdisj⟩ := N.edge_compat x y hxy C (D ⟨0, by omega⟩) hC hD0
    obtain ⟨a, hnAa, hVa⟩ := hvalid (fun _ => V) (fun j => by
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
      rw [hj]; exact hV)
    have ha12 : a = a₁ ∨ a = a₂ := by
      apply Classical.byContradiction
      intro hno
      apply hnAa
      exact ⟨fun h => hno (Or.inl h), fun h => hno (Or.inr h)⟩
    rcases ha12 with rfl | rfl
    · exact False.elim (hdisj a ⟨h1 U hU, hVa ⟨0, by omega⟩⟩)
    · exact False.elim (hdisj a ⟨h2 U hU, hVa ⟨0, by omega⟩⟩)

/-- Every `C ∈ N.o x y` (`x ≠ y`, `Δ ≥ 2`) is nonempty. -/
theorem coll_nonempty {Δ k : Nat} (hΔ : 2 ≤ Δ) (N : NormPi15 Δ k)
    {x y : Fin k} (hxy : x ≠ y) {C : Coll Δ} (hC : N.o x y C) :
    ∃ U, C U := by
  apply Classical.byContradiction
  intro hno
  have h01 := lemma20 hΔ N hxy hC (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩)
    (fun U hU => False.elim (hno ⟨U, hU⟩))
    (fun U hU => False.elim (hno ⟨U, hU⟩))
  have := congrArg Fin.val h01
  simp only at this
  omega

/-- A collection `C` is thick if every `U ∈ C` has `|U| ≥ Δ - 1`. -/
def IsThick {Δ : Nat} (C : Coll Δ) : Prop :=
  ∀ U : ColorSet Δ, C U → Δ - 1 ≤ cardPred U

/-- Edge `x ⇀ y` admits a thick collection. -/
def HasThick {Δ k : Nat} (N : NormPi15 Δ k) (x y : Fin k) : Prop :=
  ∃ C : Coll Δ, N.o x y C ∧ IsThick C

/-- Lemma 23 (compatibility): If `x ⇀ y` has a thick collection, then every `D ∈ o y x`
    contains a set of size at most `2`. -/
theorem lemma23_compat {Δ k : Nat} (N : NormPi15 Δ k)
    {x y : Fin k} (hxy : x ≠ y) (hthick : HasThick N x y)
    {D : Coll Δ} (hD : N.o y x D) :
    ∃ V : ColorSet Δ, D V ∧ cardPred V ≤ 2 := by
  obtain ⟨C, hC, hCT⟩ := hthick
  obtain ⟨U, V, hU, hV, hdisj⟩ := N.edge_compat x y hxy C D hC hD
  have hUge : Δ - 1 ≤ cardPred U := hCT U hU
  have hsum : cardPred U + cardPred V ≤ Δ + 1 := cardPred_le_sum_disjoint hdisj
  exact ⟨V, hV, by omega⟩

/-- Lemma 23 (asymmetry): For `Δ ≥ 4` and `x ≠ y`, not both `x ⇀ y` and `y ⇀ x` are thick. -/
theorem lemma23_not_both_thick {Δ k : Nat} (hΔ : 4 ≤ Δ) (N : NormPi15 Δ k)
    {x y : Fin k} (hxy : x ≠ y) :
    ¬ (HasThick N x y ∧ HasThick N y x) := by
  rintro ⟨h1, ⟨D, hD, hDT⟩⟩
  obtain ⟨V, hV, hVle⟩ := lemma23_compat N hxy h1 hD
  have hVge := hDT V hV
  omega

/-- If `¬ HasThick N x y`, then every `C ∈ N.o x y` contains a set of size `≤ Δ - 2`. -/
theorem exists_thin_of_not_thick {Δ k : Nat} (N : NormPi15 Δ k)
    {x y : Fin k} (hnt : ¬ HasThick N x y) {C : Coll Δ} (hC : N.o x y C) :
    ∃ U : ColorSet Δ, C U ∧ cardPred U ≤ Δ - 2 := by
  apply Classical.byContradiction
  intro hno
  apply hnt
  refine ⟨C, hC, fun U hU => ?_⟩
  apply Classical.byContradiction
  intro hlt
  apply hno
  exact ⟨U, hU, by omega⟩

/-- Combinatorial helper for Lemma 25 (Hall-free cyclic-shift proof):
    Given `s ≤ M` and `bad : Fin M → Option (Fin s)` such that every `i : Fin s` has
    some `t : Fin M` with `bad t ≠ some i`, there exists an injection `φ : Fin s → Fin M`
    such that `∀ i, bad (φ i) ≠ some i`. -/
theorem exists_avoiding_inj {s M : Nat} (hsM : s ≤ M) (bad : Fin M → Option (Fin s))
    (hallow : ∀ i : Fin s, ∃ t : Fin M, bad t ≠ some i) :
    ∃ φ : Fin s → Fin M, (∀ i j, φ i = φ j → i = j) ∧ ∀ i, bad (φ i) ≠ some i := by
  let hasBad : Fin s → Prop := fun i => ∃ t : Fin M, bad t = some i
  let r := cardPred hasBad
  by_cases hr0 : r = 0
  · have hnone := cardPred_zero_iff.mp hr0
    refine ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h), fun i hbad => ?_⟩
    exact hnone i ⟨⟨i.val, by omega⟩, hbad⟩
  · by_cases hr1 : r = 1
    · obtain ⟨i₀, hi₀⟩ := cardPred_pos_iff.mp (by omega : 0 < cardPred hasBad)
      have honly : ∀ i, hasBad i → i = i₀ := fun i hi =>
        cardPred_le_one_iff.mp (by omega : cardPred hasBad ≤ 1) i i₀ hi hi₀
      obtain ⟨t₀, ht₀⟩ := hallow i₀
      let φ : Fin s → Fin M := fun i =>
        if i = i₀ then t₀
        else if i.val = t₀.val then ⟨i₀.val, by omega⟩
        else ⟨i.val, by omega⟩
      refine ⟨φ, ?_, ?_⟩
      · intro i j hij
        by_cases hi : i = i₀ <;> by_cases hj : j = i₀
        · rw [hi, hj]
        · simp only [φ, hi, hj, ↓reduceIte] at hij
          by_cases hjt : j.val = t₀.val
          · simp only [hjt, ↓reduceIte] at hij
            have hval := congrArg Fin.val hij
            simp only at hval
            exact False.elim (hj (Fin.ext (by omega)))
          · simp only [hjt, ↓reduceIte] at hij
            have hval := congrArg Fin.val hij
            simp only at hval
            exact False.elim (hjt hval.symm)
        · simp only [φ, hi, hj, ↓reduceIte] at hij
          by_cases hit : i.val = t₀.val
          · simp only [hit, ↓reduceIte] at hij
            have hval := congrArg Fin.val hij
            simp only at hval
            exact False.elim (hi (Fin.ext (by omega)))
          · simp only [hit, ↓reduceIte] at hij
            have hval := congrArg Fin.val hij
            simp only at hval
            exact False.elim (hit hval)
        · simp only [φ, hi, hj, ↓reduceIte] at hij
          by_cases hit : i.val = t₀.val <;> by_cases hjt : j.val = t₀.val
          · exact Fin.ext (by omega)
          · simp only [hit, hjt, ↓reduceIte] at hij
            have hval := congrArg Fin.val hij
            simp only at hval
            exact False.elim (hj (Fin.ext hval.symm))
          · simp only [hit, hjt, ↓reduceIte] at hij
            have hval := congrArg Fin.val hij
            simp only at hval
            exact False.elim (hi (Fin.ext hval))
          · simp only [hit, hjt, ↓reduceIte] at hij
            exact Fin.ext (by simpa using congrArg Fin.val hij)
      · intro i
        by_cases hi : i = i₀
        · subst hi; simp only [φ, ↓reduceIte]; exact ht₀
        · intro hbad
          exact hi (honly i ⟨φ i, hbad⟩)
    · -- `r ≥ 2`: cyclic shift on `hasBad`, arbitrary injection on `¬ hasBad`
      have hr2 : 2 ≤ r := by omega
      obtain ⟨e, he_inj, he_mem, he_surj⟩ := exists_bij_onto_pred r hasBad rfl
      let w : Fin r → Fin M := fun q => Classical.choose (he_mem q)
      have hw_bad : ∀ q : Fin r, bad (w q) = some (e q) := fun q => Classical.choose_spec (he_mem q)
      have hw_inj : ∀ q₁ q₂, w q₁ = w q₂ → q₁ = q₂ := by
        intro q₁ q₂ h
        have h1 := hw_bad q₁
        rw [h, hw_bad q₂] at h1
        injection h1 with h2
        exact he_inj q₁ q₂ h2.symm
      let inW : Fin M → Prop := fun t => ∃ q : Fin r, w q = t
      have hinW_card : cardPred inW = r := cardPred_image_inj r w hw_inj
      have hnotW_card : cardPred (fun t : Fin M => ¬ inW t) = M - r := by
        have := cardPred_add_compl inW
        omega
      have hnotB_card : cardPred (fun i : Fin s => ¬ hasBad i) = s - r := by
        have := cardPred_add_compl hasBad
        omega
      obtain ⟨eRem, heRem_inj, heRem_mem, heRem_surj⟩ :=
        exists_bij_onto_pred (s - r) (fun i : Fin s => ¬ hasBad i) hnotB_card
      obtain ⟨tRem, htRem_inj, htRem_mem⟩ :=
        exists_inj_into_pred (s - r) (fun t : Fin M => ¬ inW t) (by omega)
      -- Define `φ : Fin s → Fin M`
      let φ : Fin s → Fin M := fun i =>
        if h : hasBad i then
          let q := Classical.choose (he_surj i h)
          w ⟨(q.val + 1) % r, Nat.mod_lt _ (by omega)⟩
        else
          let p := Classical.choose (heRem_surj i h)
          tRem p
      refine ⟨φ, ?_, ?_⟩
      · intro i j hij
        by_cases hi : hasBad i <;> by_cases hj : hasBad j
        · simp only [φ, hi, hj, ↓reduceDIte] at hij
          have hq := hw_inj _ _ hij
          have hqval := congrArg Fin.val hq
          simp only at hqval
          let qi := Classical.choose (he_surj i hi)
          let qj := Classical.choose (he_surj j hj)
          have hqi_eq : e qi = i := Classical.choose_spec (he_surj i hi)
          have hqj_eq : e qj = j := Classical.choose_spec (he_surj j hj)
          have hmod_inj : ∀ a b : Nat, a < r → b < r → (a + 1) % r = (b + 1) % r → a = b := by
            intro a b ha hb hmod
            by_cases ha1 : a + 1 < r <;> by_cases hb1 : b + 1 < r
            · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod; omega
            · have hb_eq : b + 1 = r := by omega
              rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self] at hmod; omega
            · have ha_eq : a + 1 = r := by omega
              rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hmod; omega
            · omega
          have heq_q : qi = qj := Fin.ext (hmod_inj qi.val qj.val qi.isLt qj.isLt hqval)
          rw [← hqi_eq, ← hqj_eq, heq_q]
        · simp only [φ, hi, hj, ↓reduceDIte] at hij
          exact False.elim (htRem_mem _ ⟨_, hij⟩)
        · simp only [φ, hi, hj, ↓reduceDIte] at hij
          exact False.elim (htRem_mem _ ⟨_, hij.symm⟩)
        · simp only [φ, hi, hj, ↓reduceDIte] at hij
          have hp := htRem_inj _ _ hij
          have hpi := Classical.choose_spec (heRem_surj i hi)
          have hpj := Classical.choose_spec (heRem_surj j hj)
          rw [← hpi, ← hpj, hp]
      · intro i
        by_cases hi : hasBad i
        · simp only [φ, hi, ↓reduceDIte]
          let q := Classical.choose (he_surj i hi)
          have hq_eq : e q = i := Classical.choose_spec (he_surj i hi)
          rw [hw_bad]
          intro hsome
          injection hsome with he_eq
          have hqeq := he_inj _ q (he_eq.trans hq_eq.symm)
          have hqval := congrArg Fin.val hqeq
          simp only at hqval
          have hlt := q.isLt
          by_cases h1 : q.val + 1 < r
          · rw [Nat.mod_eq_of_lt h1] at hqval; omega
          · have h2 : q.val + 1 = r := by omega
            rw [h2, Nat.mod_self] at hqval; omega
        · intro hbad
          exact hi ⟨φ i, hbad⟩

/-- Lemma 25 (Alignment): In a valid node output `C : Fin (Δ - r) → Coll Δ` for
    `(x, A, nbrs)` with `r + 2 ≤ Δ`, if `C ⟨0, _⟩` contains a set `U₀` with
    `cardPred U₀ ≤ Δ - 1 - r`, then there exists `a : Fin (Δ + 1)` with `¬ A a`
    such that `∀ j : Fin (Δ - r), j.val ≠ 0 → ∀ V, C j V → V a`. -/
theorem lemma25_align {Δ k : Nat} (hΔ : 2 ≤ Δ) (N : NormPi15 Δ k)
    {x : Fin k} {r : Nat} (hr : r + 2 ≤ Δ)
    {A : ColorSet Δ} {nbrs : Fin (Δ - r) → Fin k} (hnbrs : ∀ j, nbrs j ≠ x)
    {C : Fin (Δ - r) → Coll Δ}
    (hC : ∀ j, N.o x (nbrs j) (C j))
    (hvalid : ∀ U : Fin (Δ - r) → ColorSet Δ, (∀ j, C j (U j)) →
      ∃ a : Fin (Δ + 1), ¬ A a ∧ ∀ j, U j a)
    {U₀ : ColorSet Δ} (hU₀ : C ⟨0, by omega⟩ U₀)
    (hU₀_le : cardPred U₀ ≤ Δ - 1 - r) :
    ∃ a : Fin (Δ + 1), ¬ A a ∧ ∀ j : Fin (Δ - r), j.val ≠ 0 → ∀ V, C j V → V a := by
  apply Classical.byContradiction
  intro hno
  let S : ColorSet Δ := fun a => U₀ a ∧ ¬ A a
  have hS_le : cardPred S ≤ Δ - 1 - r :=
    Nat.le_trans (cardPred_mono (fun a ha => ha.1)) hU₀_le
  let s := cardPred S
  let M := Δ - 1 - r
  obtain ⟨e, he_inj, he_mem, he_surj⟩ := exists_bij_onto_pred s S rfl
  let slot : Fin M → Fin (Δ - r) := fun t => ⟨t.val + 1, by omega⟩
  let Core : Fin M → ColorSet Δ := fun t a => ∀ V, C (slot t) V → V a
  -- By Lemma 20, each `Core t` has at most 1 element
  have hCore_uniq : ∀ t a₁ a₂, Core t a₁ → Core t a₂ → a₁ = a₂ := fun t a₁ a₂ h1 h2 =>
    lemma20 hΔ N (hnbrs (slot t)).symm (hC (slot t)) h1 h2
  let bad : Fin M → Option (Fin s) := fun t =>
    if h : ∃ i : Fin s, Core t (e i) then some (Classical.choose h) else none
  have hallow : ∀ i : Fin s, ∃ t : Fin M, bad t ≠ some i := by
    intro i
    apply Classical.byContradiction
    intro hall
    apply hno
    refine ⟨e i, (he_mem i).2, ?_⟩
    intro j hj
    let t : Fin M := ⟨j.val - 1, by omega⟩
    have hslot : slot t = j := Fin.ext (by simp [slot, t]; omega)
    have hbad_eq : bad t = some i := by
      apply Classical.byContradiction
      intro hne
      exact hall ⟨t, hne⟩
    have hcore : Core t (e i) := by
      simp only [bad] at hbad_eq
      split at hbad_eq
      · rename_i hex
        injection hbad_eq with hch
        rw [← hch]
        exact Classical.choose_spec hex
      · cases hbad_eq
    rw [← hslot]
    exact hcore
  obtain ⟨φ, hφ_inj, hφ_good⟩ := exists_avoiding_inj (s := s) (M := M) hS_le bad hallow
  -- For each `t : Fin M`, pick `V_t ∈ C (slot t)` such that if `φ i = t`, then `¬ V_t (e i)`
  have hVt_ex : ∀ t : Fin M, ∃ V : ColorSet Δ, C (slot t) V ∧
      ∀ i : Fin s, φ i = t → ¬ V (e i) := by
    intro t
    by_cases him : ∃ i : Fin s, φ i = t
    · obtain ⟨i, rfl⟩ := him
      have hnotCore : ¬ Core (φ i) (e i) := by
        intro hc
        have hbad_eq : bad (φ i) = some i := by
          have hex : ∃ i' : Fin s, Core (φ i) (e i') := ⟨i, hc⟩
          simp only [bad, hex, ↓reduceDIte]
          congr 1
          have hc' := Classical.choose_spec hex
          exact he_inj _ _ (hCore_uniq (φ i) _ _ hc' hc)
        exact hφ_good i hbad_eq
      have hexV : ∃ V, C (slot (φ i)) V ∧ ¬ V (e i) := by
        apply Classical.byContradiction
        intro hall
        apply hnotCore
        intro V hV
        apply Classical.byContradiction
        intro hnv
        exact hall ⟨V, hV, hnv⟩
      obtain ⟨V, hV, hnv⟩ := hexV
      refine ⟨V, hV, fun j hj => ?_⟩
      have hji := hφ_inj j i hj
      subst hji
      exact hnv
    · obtain ⟨V, hV⟩ := coll_nonempty hΔ N (hnbrs (slot t)).symm (hC (slot t))
      exact ⟨V, hV, fun i hi => False.elim (him ⟨i, hi⟩)⟩
  let Vt : Fin M → ColorSet Δ := fun t => Classical.choose (hVt_ex t)
  have hVt_mem : ∀ t : Fin M, C (slot t) (Vt t) := fun t => (Classical.choose_spec (hVt_ex t)).1
  have hVt_avoid : ∀ t : Fin M, ∀ i : Fin s, φ i = t → ¬ Vt t (e i) := fun t => (Classical.choose_spec (hVt_ex t)).2
  let U : Fin (Δ - r) → ColorSet Δ := fun j =>
    if hj : j.val = 0 then U₀
    else Vt ⟨j.val - 1, by omega⟩
  have hU : ∀ j : Fin (Δ - r), C j (U j) := by
    intro j
    by_cases hj : j.val = 0
    · simp only [U, hj, ↓reduceDIte]
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj0]; exact hU₀
    · simp only [U, hj, ↓reduceDIte]
      have hspec := hVt_mem ⟨j.val - 1, by omega⟩
      have hslot : slot ⟨j.val - 1, by omega⟩ = j := Fin.ext (by simp [slot]; omega)
      exact (show ∀ (x y : Fin (Δ - r)), x = y → ∀ U, C x U → C y U from by rintro _ _ rfl _ h; exact h) _ _ hslot _ hspec
  obtain ⟨a, hnAa, haU⟩ := hvalid U hU
  have hU0a : U₀ a := by
    have h1 := haU ⟨0, by omega⟩
    simp only [U, ↓reduceDIte] at h1
    exact h1
  obtain ⟨i, hi⟩ := he_surj a ⟨hU0a, hnAa⟩
  let t := φ i
  have h1 := haU (slot t)
  have hne0 : (slot t).val ≠ 0 := by simp [slot]
  simp only [U, hne0, ↓reduceDIte] at h1
  have hteq : (⟨(slot t).val - 1, by omega⟩ : Fin M) = t := Fin.ext (by simp [slot])
  rw [hteq] at h1
  have hspec := hVt_avoid t i rfl
  rw [hi] at hspec
  exact hspec h1

end CoreLemmas

end TwoRoundColorReduction
