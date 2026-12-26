import Mathlib.Data.List.Lex
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Order.Basic

namespace BWTEditBound

/-! ## Core BWT and single-edit definitions -/

/-- Number of adjacent unequal pairs (transitions / switches) in a list. -/
def numSwitches {α : Type*} [DecidableEq α] : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a = b then 0 else 1) + numSwitches (b :: t)

/-- Number of maximal runs of consecutive equal letters in a list. -/
def numRuns {α : Type*} [DecidableEq α] : List α → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => (if a = b then 0 else 1) + numRuns (b :: t)

/-- All `T.length` cyclic rotations of `T`, with multiplicity (no end-of-string marker). -/
def rotations {α : Type*} (T : List α) : List (List α) :=
  (List.range T.length).map (fun i => T.rotate i)

/-- The `T.length` cyclic rotations of `T` sorted in standard lexicographic order. -/
def sortedRotations {α : Type*} [LinearOrder α] (T : List α) : List (List α) :=
  (rotations T).mergeSort (fun a b => decide (a ≤ b))

/-- The Burrows-Wheeler Transform of `T` (last column of sorted cyclic rotations). -/
def bwt {α : Type*} [LinearOrder α] (T : List α) : List α :=
  (sortedRotations T).filterMap List.getLast?

/-- Number of equal-letter runs in the BWT of `T`. -/
def bwtRuns {α : Type*} [LinearOrder α] (T : List α) : ℕ :=
  numRuns (bwt T)

/-- Single character edit: one insertion, one deletion, or one substitution. -/
inductive SingleEdit {α : Type*} : List α → List α → Prop
  | insert (u v : List α) (c : α) : SingleEdit (u ++ v) (u ++ [c] ++ v)
  | delete (u v : List α) (c : α) : SingleEdit (u ++ [c] ++ v) (u ++ v)
  | subst  (u v : List α) (c c' : α) : SingleEdit (u ++ [c] ++ v) (u ++ [c'] ++ v)

/-! ## Properties of `numSwitches` and `numRuns` -/

theorem numRuns_eq_switches_add_one {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l ≠ [] → numRuns l = numSwitches l + 1
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: t, _ => by
    simp only [numRuns, numSwitches, numRuns_eq_switches_add_one (List.cons_ne_nil b t)]
    omega

theorem numRuns_le_length {α : Type*} [DecidableEq α] :
    ∀ (l : List α), numRuns l ≤ l.length
  | [] => Nat.zero_le 0
  | [_] => Nat.le_refl 1
  | a :: b :: t => by
    have ih := numRuns_le_length (b :: t)
    simp only [numRuns, List.length_cons] at ih ⊢
    split_ifs <;> omega

theorem numSwitches_le_pred_length {α : Type*} [DecidableEq α] :
    ∀ (l : List α), numSwitches l ≤ l.length - 1
  | [] => Nat.zero_le 0
  | [_] => Nat.zero_le 0
  | a :: b :: t => by
    have ih := numSwitches_le_pred_length (b :: t)
    simp only [numSwitches, List.length_cons] at ih ⊢
    split_ifs <;> omega

theorem numSwitches_cons_le {α : Type*} [DecidableEq α] (a : α) :
    ∀ (l : List α), numSwitches (a :: l) ≤ numSwitches l + 1
  | [] => Nat.zero_le 1
  | b :: t => by
    simp only [numSwitches]
    split_ifs <;> omega

theorem numSwitches_append {α : Type*} [DecidableEq α] :
    ∀ (l₁ l₂ : List α),
      numSwitches (l₁ ++ l₂) =
        numSwitches l₁ + numSwitches l₂ +
          match l₁.getLast?, l₂.head? with
          | some a, some b => if a = b then 0 else 1
          | _, _ => 0
  | [], l₂ => by simp [numSwitches]
  | [a], [] => by simp [numSwitches]
  | [a], b :: t => by simp only [List.singleton_append, numSwitches, List.getLast?_singleton, List.head?_cons]; omega
  | a :: c :: t, l₂ => by
    have ih := numSwitches_append (c :: t) l₂
    simp only [List.cons_append, numSwitches, List.getLast?_cons_cons] at ih ⊢
    omega

theorem numSwitches_append_le {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    numSwitches (l₁ ++ l₂) ≤ numSwitches l₁ + numSwitches l₂ + 1 := by
  rw [numSwitches_append]
  cases l₁.getLast? with
  | none => dsimp only; omega
  | some a =>
    cases l₂.head? with
    | none => dsimp only; omega
    | some b => dsimp only; split_ifs <;> omega

theorem numSwitches_cons_cons_le {α : Type*} [DecidableEq α] (a x : α) :
    ∀ (t : List α), numSwitches (a :: t) ≤ numSwitches (a :: x :: t)
  | [] => Nat.zero_le _
  | b :: rest => by
    simp only [numSwitches]
    by_cases h1 : a = b
    · simp only [h1, ite_true]; omega
    · simp only [h1, ite_false]
      by_cases h2 : a = x
      · simp only [h2, ite_true] at h1 ⊢
        have : x ≠ b := h1
        simp [this]
      · simp only [h2, ite_false]; omega

theorem numSwitches_sublist_le_aux {α : Type*} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ →
      numSwitches l₁ ≤ numSwitches l₂ ∧
      ∀ a, numSwitches (a :: l₁) ≤ numSwitches (a :: l₂)
  | _, _, .slnil => ⟨Nat.le_refl 0, fun _ => Nat.le_refl 0⟩
  | l₁, b :: l₂, .cons _ h => by
    obtain ⟨h1, h2⟩ := numSwitches_sublist_le_aux h
    refine ⟨le_trans h1 ?_, fun a => le_trans (h2 a) (numSwitches_cons_cons_le a b l₂)⟩
    cases l₂ with
    | nil => exact Nat.zero_le _
    | cons c t => dsimp only [numSwitches]; split_ifs <;> omega
  | a :: l₁, _ :: l₂, .cons_cons _ h => by
    obtain ⟨_, h2⟩ := numSwitches_sublist_le_aux h
    refine ⟨h2 a, fun c => ?_⟩
    simp only [numSwitches]
    have := h2 a
    omega

theorem numRuns_sublist_le {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : numRuns l₁ ≤ numRuns l₂ := by
  cases l₁ with
  | nil => exact Nat.zero_le _
  | cons a t =>
    have h₂ : l₂ ≠ [] := by intro he; subst he; simp at h
    rw [numRuns_eq_switches_add_one (List.cons_ne_nil a t), numRuns_eq_switches_add_one h₂]
    have := (numSwitches_sublist_le_aux h).1
    omega

theorem numSwitches_insert_le_add_two {α : Type*} [DecidableEq α] (x : α) :
    ∀ (l₁ l₂ : List α), numSwitches (l₁ ++ x :: l₂) ≤ numSwitches (l₁ ++ l₂) + 2
  | [], l₂ => by simp only [List.nil_append]; exact le_trans (numSwitches_cons_le x l₂) (by omega)
  | [a], [] => by simp only [List.singleton_append, numSwitches]; split_ifs <;> omega
  | [a], b :: t => by simp only [List.singleton_append, numSwitches]; split_ifs <;> omega
  | a :: c :: t, l₂ => by
    have ih := numSwitches_insert_le_add_two x (c :: t) l₂
    simp only [List.cons_append, numSwitches] at ih ⊢
    omega

theorem numRuns_insert_le_add_two {α : Type*} [DecidableEq α] (x : α) (l₁ l₂ : List α) :
    numRuns (l₁ ++ x :: l₂) ≤ numRuns (l₁ ++ l₂) + 2 := by
  rw [numRuns_eq_switches_add_one (by simp)]
  cases h : l₁ ++ l₂ with
  | nil =>
    have h₁ : l₁ = [] := (List.append_eq_nil_iff.mp h).1
    have h₂ : l₂ = [] := (List.append_eq_nil_iff.mp h).2
    subst h₁; subst h₂; simp [numSwitches, numRuns]
  | cons a t =>
    rw [numRuns_eq_switches_add_one (List.cons_ne_nil a t), ← h]
    have := numSwitches_insert_le_add_two x l₁ l₂
    omega

theorem numSwitches_reverse {α : Type*} [DecidableEq α] :
    ∀ (l : List α), numSwitches l.reverse = numSwitches l
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := numSwitches_reverse (b :: t)
    have hrev : (a :: b :: t).reverse = (b :: t).reverse ++ [a] := List.reverse_cons
    rw [hrev, numSwitches_append, ih]
    have hlast : (b :: t).reverse.getLast? = some b := by
      simp [List.getLast?_reverse]
    rw [hlast]
    dsimp only [numSwitches, List.head?_cons]
    have heq : (if b = a then 0 else 1) = (if a = b then 0 else 1) := by
      by_cases h : a = b <;> simp [h, eq_comm]
    omega

theorem numRuns_reverse {α : Type*} [DecidableEq α] (l : List α) :
    numRuns l.reverse = numRuns l := by
  cases l with
  | nil => rfl
  | cons a t =>
    rw [numRuns_eq_switches_add_one (by simp), numRuns_eq_switches_add_one (List.cons_ne_nil a t),
      numSwitches_reverse]

theorem numSwitches_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) :
    ∀ (l : List α), numSwitches (l.map f) = numSwitches l
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp only [List.map_cons, numSwitches, hf.eq_iff]
    exact congrArg _ (numSwitches_map_inj hf (b :: t))

theorem numRuns_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) :
    numRuns (l.map f) = numRuns l := by
  cases l with
  | nil => rfl
  | cons a t =>
    simp only [List.map_cons]
    rw [numRuns_eq_switches_add_one (List.cons_ne_nil _ _),
      numRuns_eq_switches_add_one (List.cons_ne_nil _ _)]
    have := numSwitches_map_inj hf (a :: t)
    simpa only [List.map_cons] using congrArg (· + 1) this

/-- Removing one occurrence from a list yields a split `l = l₁ ++ x :: l₂` with `l.erase x = l₁ ++ l₂`. -/
theorem erase_eq_append_of_mem {α : Type*} [DecidableEq α] {l : List α} {x : α} (hx : x ∈ l) :
    ∃ l₁ l₂, l = l₁ ++ x :: l₂ ∧ l.erase x = l₁ ++ l₂ := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    by_cases ha : a = x
    · subst ha
      exact ⟨[], t, rfl, by simp⟩
    · have ht : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm ha)
      obtain ⟨l₁, l₂, h1, h2⟩ := ih ht
      refine ⟨a :: l₁, l₂, by simp [h1], ?_⟩
      have hne : (a == x) = false := beq_false_of_ne ha
      simp [hne, h2]

/-- Deleting one occurrence of an element reduces `numSwitches` by at most 2. -/
theorem numSwitches_erase_le_add_two {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    numSwitches l ≤ numSwitches (l.erase x) + 2 := by
  by_cases hx : x ∈ l
  · obtain ⟨l₁, l₂, h1, h2⟩ := erase_eq_append_of_mem hx
    rw [h2, h1]
    exact numSwitches_insert_le_add_two x l₁ l₂
  · rw [List.erase_of_not_mem hx]; omega

/-- Counting switches through a monotone bucket map `f : β → ℕ`. -/
theorem numSwitches_map_le_of_mono_nat {α β : Type*} [DecidableEq α]
    (f : β → ℕ) (g : ℕ → α) :
    ∀ {l : List β}, l.Pairwise (fun a b => f a ≤ f b) →
      ∀ {lo hi : ℕ}, (∀ x ∈ l, lo ≤ f x ∧ f x ≤ hi) →
        numSwitches (l.map (fun x => g (f x))) ≤ hi - lo
  | [], _, _, _, _ => Nat.zero_le _
  | [_], _, _, _, _ => Nat.zero_le _
  | a :: b :: t, hp, lo, hi, hb => by
    rw [List.pairwise_cons] at hp
    have hab : f a ≤ f b := hp.1 b (by simp)
    have hlo_a : lo ≤ f a := (hb a (by simp)).1
    have hhi_b : f b ≤ hi := (hb b (by simp)).2
    have ih := numSwitches_map_le_of_mono_nat f g hp.2 (lo := f b) (hi := hi) (by
      intro x hx
      refine ⟨?_, (hb x (by simp [hx])).2⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_refl _
      · exact (List.pairwise_cons.mp hp.2).1 x hx)
    simp only [List.map_cons, numSwitches] at ih ⊢
    by_cases hfa : f a = f b
    · have : g (f a) = g (f b) := congrArg g hfa
      simp only [this, ite_true]; omega
    · have hlt : f a < f b := lt_of_le_of_ne hab hfa
      by_cases hg : g (f a) = g (f b) <;> simp only [hg, ite_true, ite_false] <;> omega

/-- Inserting a list `cs` immediately before `y` inside `xs ++ y :: rest`. -/
theorem numSwitches_insert_block_le {α : Type*} [DecidableEq α]
    (xs cs : List α) (y : α) (rest : List α) :
    numSwitches (xs ++ cs ++ y :: rest) ≤
      numSwitches (xs ++ y :: rest) + numSwitches cs + (if cs = [] then 0 else 2) := by
  by_cases hc : cs = []
  · subst hc; simp
  · simp only [hc, ite_false]
    rw [List.append_assoc, numSwitches_append xs (cs ++ y :: rest),
      numSwitches_append cs (y :: rest), numSwitches_append xs (y :: rest)]
    have h1 : (match cs.getLast?, (y :: rest).head? with
      | some a, some b => if a = b then 0 else 1 | _, _ => 0) ≤ 1 := by
      cases cs.getLast? with
      | none => dsimp only; omega
      | some a => cases (y :: rest).head? with | none => dsimp only; omega | some b => dsimp only; split_ifs <;> omega
    have h2 : (match xs.getLast?, (cs ++ y :: rest).head? with
      | some a, some b => if a = b then 0 else 1 | _, _ => 0) ≤ 1 := by
      cases xs.getLast? with
      | none => dsimp only; omega
      | some a => cases (cs ++ y :: rest).head? with | none => dsimp only; omega | some b => dsimp only; split_ifs <;> omega
    omega

theorem numSwitches_insert_same_color {α : Type*} [DecidableEq α]
    (xs cs : List α) (y : α) (rest : List α) (hsame : ∀ c ∈ cs, c = y) :
    numSwitches (xs ++ cs ++ y :: rest) = numSwitches (xs ++ y :: rest) := by
  induction cs with
  | nil => simp
  | cons c t ih =>
    have hc : c = y := hsame c (by simp)
    subst hc
    have iht := ih (fun c' hc' => hsame c' (by simp [hc']))
    have hhead : (t ++ c :: rest).head? = some c := by
      cases t with
      | nil => simp
      | cons d u =>
        have hd : d = c := hsame d (by simp)
        simp [hd]
    have hcs : numSwitches (c :: (t ++ c :: rest)) = numSwitches (t ++ c :: rest) := by
      cases t with
      | nil => simp [numSwitches]
      | cons d u =>
        have hd : d = c := hsame d (by simp)
        simp [hd, numSwitches]
    have hstep : numSwitches (xs ++ c :: (t ++ c :: rest)) = numSwitches (xs ++ (t ++ c :: rest)) := by
      rw [numSwitches_append xs (c :: (t ++ c :: rest)), numSwitches_append xs (t ++ c :: rest)]
      simp [hhead, hcs]
    rw [List.append_assoc] at iht ⊢
    exact hstep.trans iht

/-! ## Rotation helpers -/

theorem length_rotate_eq {α : Type*} (T : List α) (k : ℕ) : (T.rotate k).length = T.length :=
  List.length_rotate T k

theorem map_rotate_eq {α β : Type*} (f : α → β) (T : List α) (k : ℕ) :
    (T.map f).rotate k = (T.rotate k).map f :=
  (List.map_rotate f T k).symm

theorem rotate_nil_eq {α : Type*} (k : ℕ) : ([] : List α).rotate k = [] := by
  simp

/-! ## Sorted rotation invariance, rotation invariance, and OrderDual invariance -/

theorem sortedRotations_perm {α : Type*} [LinearOrder α] (T : List α) :
    (sortedRotations T).Perm (rotations T) :=
  List.mergeSort_perm _ _

theorem sortedRotations_pairwise {α : Type*} [LinearOrder α] (T : List α) :
    (sortedRotations T).Pairwise (fun a b => a ≤ b) := by
  have hp := List.pairwise_mergeSort (l := rotations T) (le := fun a b => decide (a ≤ b))
    (fun a b c h1 h2 => by simp at h1 h2 ⊢; exact le_trans h1 h2)
    (fun a b => by simp; exact le_total a b)
  exact hp.imp (by intro a b h; simpa using h)

theorem perm_sorted_eq {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (hperm : l₁.Perm l₂) (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) :
    l₁ = l₂ :=
  hperm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hab hba) h₁ h₂

theorem bwt_eq_of_sorted_perm {α : Type*} [LinearOrder α] {T : List α}
    {L : List (List α)} (hperm : L.Perm (rotations T)) (hp : L.Pairwise (· ≤ ·)) :
    L.filterMap List.getLast? = bwt T := by
  have heq : L = sortedRotations T :=
    perm_sorted_eq (hperm.trans (sortedRotations_perm T).symm) hp (sortedRotations_pairwise T)
  simp [bwt, heq]

theorem bwt_length {α : Type*} [LinearOrder α] (T : List α) :
    (bwt T).length = T.length := by
  have hmem : ∀ w ∈ sortedRotations T, w.length = T.length := by
    intro w hw
    have hw' : w ∈ rotations T := (sortedRotations_perm T).subset hw
    simp [rotations] at hw'
    obtain ⟨i, _, rfl⟩ := hw'
    exact length_rotate_eq T i
  have hfm : ∀ (L : List (List α)), (∀ w ∈ L, w.getLast?.isSome) →
      (L.filterMap List.getLast?).length = L.length := by
    intro L hL
    induction L with
    | nil => rfl
    | cons a t ih =>
      have ha := hL a (by simp)
      cases hga : a.getLast? with
      | none => simp [hga] at ha
      | some x => simp [hga, ih (fun w hw => hL w (by simp [hw]))]
  cases hT : T.length with
  | zero =>
    have hrot : rotations T = [] := by simp [rotations, hT]
    have hs : sortedRotations T = [] := by
      have hp := (sortedRotations_perm T).symm
      rw [hrot] at hp
      exact hp.nil_eq.symm
    simp [bwt, hs]
  | succ k =>
    have hs := hfm (sortedRotations T) (by
      intro w hw
      have hlen : w.length = k + 1 := (hmem w hw).trans hT
      have hne : w ≠ [] := by intro he; subst he; simp at hlen
      exact Option.isSome_iff_exists.mpr ⟨w.getLast hne, List.getLast?_eq_getLast_of_ne_nil hne⟩)
    have hlen_sr : (sortedRotations T).length = (rotations T).length :=
      (sortedRotations_perm T).length_eq
    simpa [bwt, rotations, hT] using hs.trans hlen_sr

theorem bwtRuns_le_length {α : Type*} [LinearOrder α] (T : List α) :
    bwtRuns T ≤ T.length := by
  simpa [bwtRuns, bwt_length] using numRuns_le_length (bwt T)

theorem rotations_rotate_perm {α : Type*} (T : List α) (k : ℕ) :
    (rotations (T.rotate k)).Perm (rotations T) := by
  by_cases hT : T.length = 0
  · have : T = [] := List.eq_nil_of_length_eq_zero hT
    subst this; simp [rotations]
  · have hpos : 0 < T.length := Nat.pos_of_ne_zero hT
    have h1 : rotations (T.rotate k) = (List.range T.length).map (fun i => T.rotate ((k + i) % T.length)) := by
      simp only [rotations, length_rotate_eq]
      refine List.map_congr_left ?_
      intro i _
      rw [List.rotate_rotate, ← List.rotate_mod]
    rw [h1]
    have hnd : ((List.range T.length).map (fun i => (k + i) % T.length)).Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj hij
      simp only [List.mem_range] at hi hj
      have hmod1 : (k % T.length + i) % T.length = (k % T.length + j) % T.length := by
        simpa [Nat.add_mod] using hij
      have hkm : k % T.length < T.length := Nat.mod_lt k hpos
      have hmod_eq : ∀ a, a < 2 * T.length → a % T.length = if a < T.length then a else a - T.length := by
        intro a ha
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h), Nat.mod_eq_of_lt (by omega)]
      have hi2 : k % T.length + i < 2 * T.length := by omega
      have hj2 : k % T.length + j < 2 * T.length := by omega
      rw [hmod_eq (k % T.length + i) hi2, hmod_eq (k % T.length + j) hj2] at hmod1
      split_ifs at hmod1 <;> omega
    have hperm_idx : ((List.range T.length).map (fun i => (k + i) % T.length)).Perm (List.range T.length) := by
      refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr ?_
      intro x
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨i, _, rfl⟩; exact Nat.mod_lt _ hpos
      · intro hx
        refine ⟨(x + T.length - k % T.length) % T.length, Nat.mod_lt _ hpos, ?_⟩
        have hkm : k % T.length < T.length := Nat.mod_lt k hpos
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hadd : k + (x + T.length - k % T.length) = (k / T.length + 1) * T.length + x := by
          have h1 : k = T.length * (k / T.length) + k % T.length := (Nat.div_add_mod k T.length).symm
          have h2 : (k / T.length + 1) * T.length = T.length * (k / T.length) + T.length := Nat.succ_mul _ _ |>.trans (by rw [Nat.mul_comm])
          omega
        rw [hadd, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx]
    have := hperm_idx.map (fun i => T.rotate i)
    simpa [rotations, List.map_map, Function.comp_def] using this

theorem bwtRuns_rotate {α : Type*} [LinearOrder α] (T : List α) (k : ℕ) :
    bwtRuns (T.rotate k) = bwtRuns T := by
  have hbwt : bwt (T.rotate k) = bwt T := by
    have hperm : (sortedRotations (T.rotate k)).Perm (rotations T) :=
      (sortedRotations_perm (T.rotate k)).trans (rotations_rotate_perm T k)
    exact bwt_eq_of_sorted_perm hperm (sortedRotations_pairwise (T.rotate k))
  simp [bwtRuns, hbwt]

/-- `List.le` characterization on equal-length lists, independent of `LE'` vs `instLE`. -/
theorem list_le_cons_cons_iff {α : Type*} [LinearOrder α] (a b : α) (xs ys : List α) :
    (a :: xs ≤ b :: ys) ↔ a < b ∨ (a = b ∧ xs ≤ ys) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  change List.Lex (· < ·) (a :: xs) (b :: ys) ∨ a :: xs = b :: ys ↔
    a < b ∨ (a = b ∧ (List.Lex (· < ·) xs ys ∨ xs = ys))
  constructor
  · rintro (h | h)
    · cases h with
      | rel hab => exact Or.inl hab
      | cons htl => exact Or.inr ⟨rfl, Or.inl htl⟩
    · injection h with ha hxs
      exact Or.inr ⟨ha, Or.inr hxs⟩
  · rintro (hab | ⟨rfl, h | rfl⟩)
    · exact Or.inl (List.Lex.rel hab)
    · exact Or.inl (List.Lex.cons h)
    · exact Or.inr rfl

theorem list_le_orderDual_iff {α : Type*} [LinearOrder α] :
    ∀ {x y : List α}, x.length = y.length →
      (x.map OrderDual.toDual ≤ y.map OrderDual.toDual ↔ y ≤ x)
  | [], [], _ => by simp
  | a :: xs, b :: ys, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.map_cons, list_le_cons_cons_iff]
    rw [list_le_orderDual_iff hlen]
    have hlt_dual : (OrderDual.toDual a < OrderDual.toDual b) ↔ b < a := Iff.rfl
    have heq_dual : (OrderDual.toDual a = OrderDual.toDual b) ↔ a = b := OrderDual.toDual.injective.eq_iff
    rw [hlt_dual, heq_dual]
    simp only [eq_comm]

theorem bwtRuns_orderDual {α : Type*} [LinearOrder α] (T : List α) :
    bwtRuns (T.map OrderDual.toDual) = bwtRuns T := by
  let L : List (List (OrderDual α)) := (sortedRotations T).reverse.map (List.map OrderDual.toDual)
  have hrot_map : rotations (T.map OrderDual.toDual) = (rotations T).map (List.map OrderDual.toDual) := by
    simp only [rotations, List.length_map, List.map_map, Function.comp_def]
    refine List.map_congr_left ?_
    intro i _
    exact map_rotate_eq OrderDual.toDual T i
  have hperm : L.Perm (rotations (T.map OrderDual.toDual)) := by
    rw [hrot_map]
    exact ((List.reverse_perm _).trans (sortedRotations_perm T)).map (List.map OrderDual.toDual)
  have hlen_eq : ∀ w ∈ sortedRotations T, w.length = T.length := by
    intro w hw
    have hw' := (sortedRotations_perm T).subset hw
    simp [rotations] at hw'
    obtain ⟨i, _, rfl⟩ := hw'
    exact length_rotate_eq T i
  have hp : L.Pairwise (· ≤ ·) := by
    rw [List.pairwise_map, List.pairwise_reverse]
    refine (sortedRotations_pairwise T).imp_of_mem ?_
    intro a b ha hb hab
    exact (list_le_orderDual_iff ((hlen_eq b hb).trans (hlen_eq a ha).symm)).mpr hab
  have hbwt_aux : ∀ (S : List (List α)),
      (S.map (List.map OrderDual.toDual)).filterMap List.getLast? =
        (S.filterMap List.getLast?).map OrderDual.toDual := by
    intro S
    induction S with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.filterMap_cons, List.getLast?_map]
      cases a.getLast? <;> simp [ih]
  have hbwt : bwt (T.map OrderDual.toDual) = (bwt T).reverse.map OrderDual.toDual := by
    rw [← bwt_eq_of_sorted_perm hperm hp]
    simp only [L, bwt]
    rw [hbwt_aux, List.filterMap_reverse]
  rw [bwtRuns, bwtRuns, hbwt, numRuns_map_inj OrderDual.toDual.injective, numRuns_reverse]

/-! ## Infinite words (`ωWord α`) with lexicographic `LinearOrder` -/

/-- Infinite words over `α`, wrapped in a structure to avoid polluting `ℕ → α` instances. -/
structure ωWord (α : Type*) where
  fn : ℕ → α

instance {α : Type*} : CoeFun (ωWord α) (fun _ => ℕ → α) := ⟨ωWord.fn⟩

@[ext]
theorem ωWord.ext {α : Type*} {x y : ωWord α} (h : ∀ i, x i = y i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

/-- Strict lexicographic order on `ωWord α`. -/
def ωLt {α : Type*} [LT α] (x y : ωWord α) : Prop :=
  ∃ i, (∀ j < i, x j = y j) ∧ x i < y i

theorem ωLt_irrefl {α : Type*} [LinearOrder α] (x : ωWord α) : ¬ ωLt x x := by
  rintro ⟨i, _, hi⟩; exact lt_irrefl _ hi

theorem ωLt_trans {α : Type*} [LinearOrder α] {x y z : ωWord α}
    (hxy : ωLt x y) (hyz : ωLt y z) : ωLt x z := by
  obtain ⟨i, hi_eq, hi_lt⟩ := hxy
  obtain ⟨j, hj_eq, hj_lt⟩ := hyz
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, ?_, ?_⟩
    · intro k hk; exact (hi_eq k hk).trans (hj_eq k (lt_trans hk hij))
    · rwa [← hj_eq i hij]
  · refine ⟨i, ?_, lt_trans hi_lt hj_lt⟩
    intro k hk; exact (hi_eq k hk).trans (hj_eq k hk)
  · refine ⟨j, ?_, ?_⟩
    · intro k hk; exact (hi_eq k (lt_trans hk hji)).trans (hj_eq k hk)
    · rwa [hi_eq j hji]

theorem ωLt_trichotomous {α : Type*} [LinearOrder α] (x y : ωWord α) :
    ωLt x y ∨ x = y ∨ ωLt y x := by
  classical
  by_cases h : ∃ i, x i ≠ y i
  · let i := Nat.find h
    have hi_ne : x i ≠ y i := Nat.find_spec h
    have hi_eq : ∀ j < i, x j = y j := by
      intro j hj; by_contra hne; exact Nat.find_min h hj hne
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · left; exact ⟨i, hi_eq, hlt⟩
    · right; right; exact ⟨i, fun j hj => (hi_eq j hj).symm, hgt⟩
  · push Not at h
    right; left; exact ωWord.ext h

noncomputable instance {α : Type*} [LinearOrder α] : LinearOrder (ωWord α) where
  lt := ωLt
  le x y := ωLt x y ∨ x = y
  le_refl x := Or.inr rfl
  le_trans x y z h1 h2 := by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact Or.inl (ωLt_trans h1 h2)
      · exact Or.inl h1
    · exact h2
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | heq)
      · exact ωLt_irrefl x (ωLt_trans h h')
      · subst heq; exact ωLt_irrefl _ h
    · rintro ⟨h1, h2⟩
      rcases h1 with h1 | rfl
      · exact h1
      · exact absurd (Or.inr rfl) h2
  le_antisymm x y h1 h2 := by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact absurd (ωLt_trans h1 h2) (ωLt_irrefl x)
      · rfl
    · rfl
  le_total x y := by
    rcases ωLt_trichotomous x y with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

theorem ωWord.lt_iff {α : Type*} [LinearOrder α] (x y : ωWord α) :
    x < y ↔ ∃ i, (∀ j < i, x j = y j) ∧ x i < y i := Iff.rfl

/-- Prepend a finite word to an infinite word. -/
def prepend {α : Type*} (w : List α) (x : ωWord α) : ωWord α where
  fn i := if h : i < w.length then w[i] else x (i - w.length)

@[simp] theorem prepend_apply_lt {α : Type*} (w : List α) (x : ωWord α) {i : ℕ} (hi : i < w.length) :
    prepend w x i = w[i] := dite_eq_left hi

@[simp] theorem prepend_apply_ge {α : Type*} (w : List α) (x : ωWord α) {i : ℕ} (hi : w.length ≤ i) :
    prepend w x i = x (i - w.length) := dite_eq_right (not_lt_of_ge hi)

@[simp] theorem prepend_nil {α : Type*} (x : ωWord α) : prepend [] x = x := by
  ext i; simp [prepend]

theorem prepend_append {α : Type*} (u v : List α) (x : ωWord α) :
    prepend (u ++ v) x = prepend u (prepend v x) := by
  ext i
  by_cases h1 : i < u.length
  · have h12 : i < u.length + v.length := by omega
    simp [prepend, h1, h12, List.getElem_append_left h1]
  · by_cases h2 : i < (u ++ v).length
    · have h2' : i - u.length < v.length := by simp at h2; omega
      have h2sum : i < u.length + v.length := by simpa using h2
      simp [prepend, h1, h2sum, h2', List.getElem_append_right (Nat.le_of_not_lt h1)]
    · have h2' : ¬ i - u.length < v.length := by simp at h2; omega
      have hsub : i - (u ++ v).length = i - u.length - v.length := by simp; omega
      change (if h : i < (u ++ v).length then (u ++ v)[i] else x (i - (u ++ v).length)) =
        (if h : i < u.length then u[i] else
          if h' : i - u.length < v.length then v[i - u.length] else x (i - u.length - v.length))
      rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h2', hsub]

theorem prepend_lt_prepend_iff {α : Type*} [LinearOrder α] (w : List α) (x y : ωWord α) :
    prepend w x < prepend w y ↔ x < y := by
  constructor
  · rintro ⟨i, hi_eq, hi_lt⟩
    have hge : w.length ≤ i := by
      by_contra hlt; push Not at hlt
      simp [prepend, hlt] at hi_lt
    refine ⟨i - w.length, ?_, by simpa [prepend, not_lt_of_ge hge] using hi_lt⟩
    intro j hj
    have := hi_eq (j + w.length) (by omega)
    simpa [prepend, show ¬ j + w.length < w.length by omega] using this
  · rintro ⟨i, hi_eq, hi_lt⟩
    refine ⟨w.length + i, ?_, ?_⟩
    · intro j hj
      by_cases hjw : j < w.length
      · simp [prepend, hjw]
      · simp only [prepend_apply_ge w _ (Nat.le_of_not_lt hjw)]
        exact hi_eq (j - w.length) (by omega)
    · simpa [prepend, show ¬ w.length + i < w.length by omega] using hi_lt

theorem prepend_le_prepend_iff {α : Type*} [LinearOrder α] (w : List α) (x y : ωWord α) :
    prepend w x ≤ prepend w y ↔ x ≤ y := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, prepend_lt_prepend_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right; ext i
      have := congrArg (fun z : ωWord α => z (w.length + i)) h
      simpa [prepend, show ¬ w.length + i < w.length by omega] using this
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr rfl

theorem prepend_inj {α : Type*} (w : List α) {x y : ωWord α} (h : prepend w x = prepend w y) :
    x = y := by
  ext i
  have := congrArg (fun z : ωWord α => z (w.length + i)) h
  simpa [prepend, show ¬ w.length + i < w.length by omega] using this

/-- Periodic infinite word `w^∞` for a nonempty finite word `w`. -/
def repeatInf {α : Type*} (w : List α) (hw : 0 < w.length) : ωWord α where
  fn i := w[i % w.length]'(Nat.mod_lt i hw)

theorem repeatInf_apply {α : Type*} (w : List α) (hw : 0 < w.length) (i : ℕ) :
    repeatInf w hw i = w[i % w.length]'(Nat.mod_lt i hw) := rfl

theorem repeatInf_eq_prepend {α : Type*} (w : List α) (hw : 0 < w.length) :
    repeatInf w hw = prepend w (repeatInf w hw) := by
  ext i
  by_cases hi : i < w.length
  · simp [repeatInf, prepend, hi, Nat.mod_eq_of_lt hi]
  · change w[i % w.length]'(Nat.mod_lt i hw) =
      if h : i < w.length then w[i] else w[(i - w.length) % w.length]'(Nat.mod_lt _ hw)
    rw [dite_eq_right hi]
    congr 1
    exact Nat.mod_eq_sub_mod (Nat.le_of_not_lt hi)

theorem repeatInf_rotate {α : Type*} (w : List α) (hw : 0 < w.length) (k : ℕ) :
    ∀ i, repeatInf (w.rotate k) (by rw [length_rotate_eq]; exact hw) i = repeatInf w hw (i + k) := by
  intro i
  change (w.rotate k)[i % (w.rotate k).length]'(Nat.mod_lt i (by rw [length_rotate_eq]; exact hw)) =
    w[(i + k) % w.length]'(Nat.mod_lt _ hw)
  rw [List.getElem_rotate]
  congr 1
  rw [length_rotate_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]

theorem repeatInf_append_rotate {α : Type*} (u v : List α) (h : 0 < (u ++ v).length) :
    repeatInf (u ++ v) h = prepend u (repeatInf (v ++ u) (by simp at h ⊢; omega)) := by
  ext i
  by_cases hi : i < u.length
  · have hi' : i < u.length + v.length := by omega
    simp [repeatInf, prepend, hi, Nat.mod_eq_of_lt hi', List.getElem_append_left hi]
  · change (u ++ v)[i % (u ++ v).length]'(Nat.mod_lt i h) =
      if h' : i < u.length then u[i] else repeatInf (v ++ u) _ (i - u.length)
    rw [dite_eq_right hi]
    have hrot : (u ++ v).rotate u.length = v ++ u := by
      rw [List.rotate_eq_drop_append_take (by simp)]
      simp
    have h1 := repeatInf_rotate (u ++ v) h u.length (i - u.length)
    have h2 : (i - u.length) + u.length = i := by omega
    rw [h2] at h1
    change repeatInf (u ++ v) h i = repeatInf (v ++ u) _ (i - u.length)
    rw [← h1]
    simp only [repeatInf_apply]
    congr 1
    exact congrArg (fun l => (i - u.length) % l.length) hrot

theorem repeatInf_eq_iff {α : Type*} {x y : List α} (hx : 0 < x.length) (hy : 0 < y.length)
    (hlen : x.length = y.length) :
    repeatInf x hx = repeatInf y hy ↔ x = y := by
  constructor
  · intro h
    refine List.ext_getElem hlen ?_
    intro i hi₁ hi₂
    have := congrArg (fun z : ωWord α => z i) h
    simpa [repeatInf, Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] using this
  · intro h; subst h; rfl

theorem repeatInf_le_iff {α : Type*} [LinearOrder α] {x y : List α}
    (hx : 0 < x.length) (hy : 0 < y.length) (hlen : x.length = y.length) :
    repeatInf x hx ≤ repeatInf y hy ↔ x ≤ y := by
  have hlt : repeatInf x hx < repeatInf y hy ↔ x < y := by
    constructor
    · rintro ⟨i, hi_eq, hi_lt⟩
      have hi : i < x.length := by
        by_contra hge; push Not at hge
        have hmod : i % x.length < i := lt_of_lt_of_le (Nat.mod_lt i hx) hge
        have h1 := hi_eq (i % x.length) hmod
        have h2 : repeatInf x hx (i % x.length) = repeatInf x hx i := by
          simp [repeatInf]
        have h3 : repeatInf y hy (i % x.length) = repeatInf y hy i := by
          simp [repeatInf, ← hlen]
        rw [h2, h3] at h1
        exact ne_of_lt hi_lt h1
      have hiy : i < y.length := hlen ▸ hi
      have rec_lt : ∀ (a b : List α) (ha : a.length = b.length) (k : ℕ) (hk : k < a.length),
          (∀ j (hj : j < k), a[j]'(lt_trans hj hk) = b[j]'(ha ▸ lt_trans hj hk)) →
          a[k]'hk < b[k]'(ha ▸ hk) → List.Lex (· < ·) a b := by
        intro a b
        induction a generalizing b with
        | nil => intro _ k hk; simp at hk
        | cons ca as ih =>
          cases b with
          | nil => intro ha; simp at ha
          | cons cb bs =>
            intro ha k hk heq hkl
            have ha' : as.length = bs.length := by simpa using ha
            cases k with
            | zero => exact List.Lex.rel hkl
            | succ m =>
              have hab : ca = cb := heq 0 (Nat.zero_lt_succ m)
              subst hab
              exact List.Lex.cons (ih bs ha' m (Nat.lt_of_succ_lt_succ hk)
                (fun j hj => heq (j + 1) (Nat.succ_lt_succ hj)) hkl)
      exact rec_lt x y hlen i hi
        (fun j hj => by
          have := hi_eq j hj
          simpa [repeatInf, Nat.mod_eq_of_lt (lt_trans hj hi),
            Nat.mod_eq_of_lt (lt_trans hj hiy)] using this)
        (by simpa [repeatInf, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hiy] using hi_lt)
    · intro h
      have rec_ω : ∀ (a b : List α) (ha : a.length = b.length), List.Lex (· < ·) a b →
          ∃ k, ∃ (hk : k < a.length),
            (∀ j (hj : j < k), a[j]'(lt_trans hj hk) = b[j]'(ha ▸ lt_trans hj hk)) ∧
            a[k]'hk < b[k]'(ha ▸ hk) := by
        intro a b
        induction a generalizing b with
        | nil => intro ha hlt; cases b with | nil => cases hlt | cons _ _ => simp at ha
        | cons ca as ih =>
          cases b with
          | nil => intro ha; simp at ha
          | cons cb bs =>
            intro ha hlt
            have ha' : as.length = bs.length := by simpa using ha
            cases hlt with
            | rel hab => exact ⟨0, Nat.zero_lt_succ _, fun j hj => by omega, hab⟩
            | cons htail =>
              obtain ⟨k, hk, heq, hkl⟩ := ih bs ha' htail
              refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, hkl⟩
              intro j hj
              cases j with
              | zero => rfl
              | succ m => exact heq m (Nat.lt_of_succ_lt_succ hj)
      obtain ⟨k, hk, heq, hkl⟩ := rec_ω x y hlen h
      have hky : k < y.length := hlen ▸ hk
      refine ⟨k, ?_, by simpa [repeatInf, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hky] using hkl⟩
      intro j hj
      simpa [repeatInf, Nat.mod_eq_of_lt (lt_trans hj hk),
        Nat.mod_eq_of_lt (lt_trans hj hky)] using heq j hj
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl (hlt.mp h)
    · exact Or.inr ((repeatInf_eq_iff hx hy hlen).mp h)
  · rintro (h | h)
    · exact Or.inl (hlt.mpr h)
    · exact Or.inr ((repeatInf_eq_iff hx hy hlen).mpr h)

/-- Cylinder of a finite word `w`: infinite words having `w` as prefix. -/
def inCyl {α : Type*} (w : List α) (x : ωWord α) : Prop :=
  ∀ i (hi : i < w.length), x i = w[i]

theorem inCyl_iff_exists_prepend {α : Type*} (w : List α) (x : ωWord α) :
    inCyl w x ↔ ∃ y : ωWord α, x = prepend w y := by
  constructor
  · intro h
    refine ⟨⟨fun i => x (w.length + i)⟩, ?_⟩
    ext i
    by_cases hi : i < w.length
    · simp [prepend, hi, h i hi]
    · simp only [prepend_apply_ge w _ (Nat.le_of_not_lt hi)]
      congr 1; omega
  · rintro ⟨y, rfl⟩ i hi
    simp [prepend, hi]

theorem inCyl_prepend {α : Type*} (w : List α) (x : ωWord α) : inCyl w (prepend w x) :=
  (inCyl_iff_exists_prepend w _).mpr ⟨x, rfl⟩

theorem inCyl_convex {α : Type*} [LinearOrder α] {w : List α} {y z y' : ωWord α}
    (h1 : y ≤ z) (h2 : z ≤ y') (hy : inCyl w y) (hy' : inCyl w y') :
    inCyl w z := by
  classical
  intro i hi
  by_contra hne
  have hex : ∃ k, ∃ (hk : k < w.length), z k ≠ w[k] := ⟨i, hi, hne⟩
  let k := Nat.find hex
  obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hex
  have hk_eq : ∀ j (hj : j < k), z j = w[j]'(lt_trans hj hk_lt) := by
    intro j hj; by_contra h
    exact Nat.find_min hex hj ⟨lt_trans hj hk_lt, h⟩
  rcases lt_or_gt_of_ne hk_ne with hkl | hkg
  · exact not_lt_of_ge h1 ⟨k, fun j hj => by rw [hy j (lt_trans hj hk_lt), hk_eq j hj],
      by rwa [hy k hk_lt]⟩
  · exact not_lt_of_ge h2 ⟨k, fun j hj => by rw [hk_eq j hj, hy' j (lt_trans hj hk_lt)],
      by rwa [hy' k hk_lt]⟩

theorem not_inCyl_lt_or_gt {α : Type*} [LinearOrder α] {w : List α} {z : ωWord α}
    (hz : ¬ inCyl w z) :
    (∀ y, inCyl w y → z < y) ∨ (∀ y, inCyl w y → y < z) := by
  classical
  have hex : ∃ k, ∃ (hk : k < w.length), z k ≠ w[k] := by
    simp only [inCyl] at hz; push Not at hz; exact hz
  let k := Nat.find hex
  obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hex
  have hk_eq : ∀ j (hj : j < k), z j = w[j]'(lt_trans hj hk_lt) := by
    intro j hj; by_contra h
    exact Nat.find_min hex hj ⟨lt_trans hj hk_lt, h⟩
  rcases lt_or_gt_of_ne hk_ne with hkl | hkg
  · left
    intro y hy
    exact ⟨k, fun j hj => by rw [hk_eq j hj, hy j (lt_trans hj hk_lt)], by rwa [hy k hk_lt]⟩
  · right
    intro y hy
    exact ⟨k, fun j hj => by rw [hy j (lt_trans hj hk_lt), hk_eq j hj], by rwa [hy k hk_lt]⟩

/-! ## Nonvacuity witness -/

theorem nonvacuity_witness :
    ∃ (T T' : List Bool), 2 ≤ T.length ∧ 2 ≤ bwtRuns T ∧ SingleEdit T T' := by
  refine ⟨[false, true], [true, true], by decide, ?_, SingleEdit.subst [] [true] false true⟩
  have hbwt : bwt [false, true] = [true, false] := by
    have hperm : ([[false, true], [true, false]] : List (List Bool)).Perm (rotations [false, true]) := by
      simp [rotations, List.range_succ, List.rotate_eq_drop_append_take_mod]
    have hp : ([[false, true], [true, false]] : List (List Bool)).Pairwise (· ≤ ·) := by
      simp [List.pairwise_cons]
      exact (list_le_cons_cons_iff false true [true] [false]).mpr (Or.inl (by decide))
    have := bwt_eq_of_sorted_perm hperm hp
    simpa using this.symm
  simp [bwtRuns, hbwt, numRuns]

end BWTEditBound
