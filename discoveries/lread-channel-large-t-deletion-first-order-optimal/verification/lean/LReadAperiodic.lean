import LReadFineWilf
import LReadChannel
import LReadCollapse
import LReadBadBurst

namespace LRead

/-! # Aperiodic Good Set and Case 3b `l1`-Norm Bound (Lemmas 7–8)

This module formalizes Section 3 of `proof_elementary.md` in pure-Std Lean 4.36.0:
- **Section 1**: Thresholds `D1`, `D2`, decidable periodicity / good-word predicates `IsGoodWord`,
  and exact enumeration `allWords` / `goodWords`.
- **Section 2 (Lemma 7)**: Cardinality bound `4 * (goodWords q l t n u v).length ≥ 3 * q ^ n`
  for all sufficiently large `n ≥ N_good`, using the exact integer generating-function bound
  `8 * 2^16 < 3^12`.
- **Section 3 (Lemma 8.1)**: Case 3 ordered pair count `≤ (t + 1)^3 * 4^t * q^n * (n + 2*l)^t`.
- **Section 4 (Lemma 8.2)**: Case 3b support and `l1`-norm bound on `G_n`.
-/

/-! ## Section 1: Basic Counting, Periodicity, and Good-Word Definitions -/

/-- Threshold `D1(n) = 3 * (⌊log2 n⌋ + 1)` for Condition (C1). -/
def D1 (n : Nat) : Nat := 3 * (Nat.log2 n + 1)

/-- Threshold `D2(n) = 12 * (⌊log2 n⌋ + 1)` for Condition (C2). -/
def D2 (n : Nat) : Nat := 12 * (Nat.log2 n + 1)

/-- `w` contains a substring of length `L` with period `p`. -/
def HasPeriodicSubstring {q : Nat} (w : Word q) (p L : Nat) : Prop :=
  ∃ i, i + L ≤ w.length ∧ HasPeriod (slice w i (i + L)) p

/-- Boolean checker for `HasPeriodicSubstring w p L`. -/
def hasPeriodicSubstringB {q : Nat} (w : Word q) (p L : Nat) : Bool :=
  (List.range (w.length + 1)).any fun i =>
    decide (i + L ≤ w.length) && hasPeriodB (slice w i (i + L)) p

theorem hasPeriodicSubstringB_eq_true_iff {q : Nat} (w : Word q) (p L : Nat) :
    hasPeriodicSubstringB w p L = true ↔ HasPeriodicSubstring w p L := by
  unfold hasPeriodicSubstringB HasPeriodicSubstring
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    hasPeriodB_eq_true_iff]
  constructor
  · rintro ⟨i, _, hle, hper⟩
    exact ⟨i, hle, hper⟩
  · rintro ⟨i, hle, hper⟩
    exact ⟨i, by omega, hle, hper⟩

instance instDecidableHasPeriodicSubstring {q : Nat} (w : Word q) (p L : Nat) :
    Decidable (HasPeriodicSubstring w p L) :=
  decidable_of_iff (hasPeriodicSubstringB w p L = true) (hasPeriodicSubstringB_eq_true_iff w p L)

/-- Condition (C1): `u ++ x ++ v` has no substring of period `p ∈ [1, d0 t]` and length `D1 n`. -/
def SatisfiesC1 {q : Nat} (t n : Nat) (u v x : Word q) : Prop :=
  ∀ p, 1 ≤ p → p ≤ LRead.d0 t → ¬ HasPeriodicSubstring (u ++ x ++ v) p (D1 n)

def satisfiesC1B {q : Nat} (t n : Nat) (u v x : Word q) : Bool :=
  (List.range (LRead.d0 t + 1)).all fun p =>
    if 1 ≤ p then !hasPeriodicSubstringB (u ++ x ++ v) p (D1 n) else true

theorem satisfiesC1B_eq_true_iff {q : Nat} (t n : Nat) (u v x : Word q) :
    satisfiesC1B t n u v x = true ↔ SatisfiesC1 t n u v x := by
  unfold satisfiesC1B SatisfiesC1
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro hall p hp1 hpd0 hsub
    have h := hall p (by omega)
    simp only [hp1, ↓reduceIte] at h
    have ht := (hasPeriodicSubstringB_eq_true_iff (u ++ x ++ v) p (D1 n)).mpr hsub
    rw [ht] at h
    exact Bool.noConfusion h
  · intro hC1 p hp
    by_cases hp1 : 1 ≤ p
    · simp only [hp1, ↓reduceIte]
      cases hb : hasPeriodicSubstringB (u ++ x ++ v) p (D1 n)
      · rfl
      · exfalso
        exact hC1 p hp1 (by omega)
          ((hasPeriodicSubstringB_eq_true_iff (u ++ x ++ v) p (D1 n)).mp hb)
    · simp only [hp1, ↓reduceIte]

instance instDecidableSatisfiesC1 {q : Nat} (t n : Nat) (u v x : Word q) :
    Decidable (SatisfiesC1 t n u v x) :=
  decidable_of_iff (satisfiesC1B t n u v x = true) (satisfiesC1B_eq_true_iff t n u v x)

/-- Condition (C2): `collapse l t (u ++ x ++ v)` has no substring of period `s ∈ [1, 5*l]`
    and length `D2 n`. -/
def SatisfiesC2 {q : Nat} (l t n : Nat) (u v x : Word q) : Prop :=
  ∀ s, 1 ≤ s → s ≤ 5 * l → ¬ HasPeriodicSubstring (collapse l t (u ++ x ++ v)) s (D2 n)

def satisfiesC2B {q : Nat} (l t n : Nat) (u v x : Word q) : Bool :=
  (List.range (5 * l + 1)).all fun s =>
    if 1 ≤ s then !hasPeriodicSubstringB (collapse l t (u ++ x ++ v)) s (D2 n) else true

theorem satisfiesC2B_eq_true_iff {q : Nat} (l t n : Nat) (u v x : Word q) :
    satisfiesC2B l t n u v x = true ↔ SatisfiesC2 l t n u v x := by
  unfold satisfiesC2B SatisfiesC2
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro hall s hs1 hs5 hsub
    have h := hall s (by omega)
    simp only [hs1, ↓reduceIte] at h
    have ht := (hasPeriodicSubstringB_eq_true_iff (collapse l t (u ++ x ++ v)) s (D2 n)).mpr hsub
    rw [ht] at h
    exact Bool.noConfusion h
  · intro hC2 s hs
    by_cases hs1 : 1 ≤ s
    · simp only [hs1, ↓reduceIte]
      cases hb : hasPeriodicSubstringB (collapse l t (u ++ x ++ v)) s (D2 n)
      · rfl
      · exfalso
        exact hC2 s hs1 (by omega)
          ((hasPeriodicSubstringB_eq_true_iff (collapse l t (u ++ x ++ v)) s (D2 n)).mp hb)
    · simp only [hs1, ↓reduceIte]

instance instDecidableSatisfiesC2 {q : Nat} (l t n : Nat) (u v x : Word q) :
    Decidable (SatisfiesC2 l t n u v x) :=
  decidable_of_iff (satisfiesC2B l t n u v x = true) (satisfiesC2B_eq_true_iff l t n u v x)

/-- Membership in the aperiodic good set `G_n`: length `n` plus Conditions (C1) and (C2). -/
def IsGoodWord {q : Nat} (l t n : Nat) (u v x : Word q) : Prop :=
  x.length = n ∧ SatisfiesC1 t n u v x ∧ SatisfiesC2 l t n u v x

instance instDecidableIsGoodWord {q : Nat} (l t n : Nat) (u v x : Word q) :
    Decidable (IsGoodWord l t n u v x) := by
  unfold IsGoodWord
  infer_instance

/-- Complete duplicate-free enumeration of `Σ_q^n`. -/
def allWords (q : Nat) : Nat → List (Word q)
  | 0 => [[]]
  | n + 1 => (List.finRange q).flatMap fun a => (allWords q n).map fun w => a :: w

/-- The aperiodic good set `G_n ⊆ Σ_q^n`. -/
def goodWords (q l t n : Nat) (u v : Word q) : List (Word q) :=
  (allWords q n).filter fun x => decide (IsGoodWord l t n u v x)

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb])), Nat.succ_mul, Nat.add_comm]

theorem allWords_length (q n : Nat) : (allWords q n).length = q ^ n := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    simp only [allWords]
    rw [length_flatMap_const _ _ (q ^ n) (fun a _ => by rw [List.length_map, ih])]
    rw [List.length_finRange, Nat.pow_succ, Nat.mul_comm]

theorem mem_allWords_iff {q n : Nat} (w : Word q) :
    w ∈ allWords q n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [allWords, List.mem_singleton]
    constructor
    · intro h; subst h; rfl
    · exact List.eq_nil_of_length_eq_zero
  | succ n ih =>
    simp only [allWords, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, _, u, hu, rfl⟩
      simp [(ih u).mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons a u =>
        refine ⟨a, List.mem_finRange a, u, (ih u).mpr (by simpa using hlen), rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, nodup_map_inj hinj h.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfab⟩
    exact h.1 (hinj b a hfab ▸ hb)

private theorem nodup_flatMap {α β : Type} {f : α → List β} :
    ∀ {l : List α},
      l.Nodup →
      (∀ a ∈ l, (f a).Nodup) →
      (∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ b, b ∈ f a1 → b ∉ f a2) →
      (l.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: as, hnd, hndf, hdisj => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hndf a (by simp), nodup_flatMap hnd.2
      (fun x hx => hndf x (by simp [hx]))
      (fun x hx y hy hne => hdisj x (by simp [hx]) y (by simp [hy]) hne), ?_⟩
    intro b hb1 b' hb2 hbeq
    subst hbeq
    rw [List.mem_flatMap] at hb2
    rcases hb2 with ⟨a2, ha2, hb2⟩
    have hne : a ≠ a2 := fun heq => hnd.1 (heq ▸ ha2)
    exact hdisj a (by simp) a2 (by simp [ha2]) hne b hb1 hb2

theorem allWords_nodup (q n : Nat) : (allWords q n).Nodup := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    unfold allWords
    apply nodup_flatMap (List.nodup_finRange q)
    · intro a _
      exact nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
    · intro a1 _ a2 _ hne b hb1 hb2
      rw [List.mem_map] at hb1 hb2
      rcases hb1 with ⟨u1, _, rfl⟩
      rcases hb2 with ⟨u2, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

theorem goodWords_nodup (q l t n : Nat) (u v : Word q) :
    (goodWords q l t n u v).Nodup :=
  (allWords_nodup q n).filter _

theorem mem_goodWords_iff {q l t n : Nat} {u v x : Word q} :
    x ∈ goodWords q l t n u v ↔ IsGoodWord l t n u v x := by
  unfold goodWords
  simp only [List.mem_filter, mem_allWords_iff, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h; exact ⟨h.1, h⟩

/-! ### Elementary `Nodup` Counting Helpers -/

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ a ∈ l1, a ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (by simp)
    have hlen_er : (l2.erase a).length + 1 = l2.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    have hih : as.length ≤ (l2.erase a).length := by
      apply nodup_length_le_of_subset as (l2.erase a) hnd.2
      intro b hb
      have hne : b ≠ a := fun heq => hnd.1 (heq ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hsub b (by simp [hb]))
    simp only [List.length_cons]
    omega

theorem nodup_length_le_of_inj {α β : Type} [DecidableEq β]
    (l1 : List α) (l2 : List β) (f : α → β)
    (hnd : l1.Nodup)
    (hmap : ∀ a ∈ l1, f a ∈ l2)
    (hinj : ∀ a1 ∈ l1, ∀ a2 ∈ l1, f a1 = f a2 → a1 = a2) :
    l1.length ≤ l2.length := by
  have hnd_map : (l1.map f).Nodup := by
    induction l1 with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 (fun x hx => hmap x (by simp [hx]))
        (fun x hx y hy h => hinj x (by simp [hx]) y (by simp [hy]) h)⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b, hb, hfb⟩
      have heq := hinj b (by simp [hb]) a (by simp) hfb
      exact hnd.1 (heq ▸ hb)
  have hsub : ∀ b ∈ l1.map f, b ∈ l2 := by
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨a, ha, rfl⟩
    exact hmap a ha
  have hle := nodup_length_le_of_subset (l1.map f) l2 hnd_map hsub
  rwa [List.length_map] at hle

theorem filter_compl_length_add {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [hp] <;> omega

theorem filter_or_length_le {α : Type} (l : List α) (p1 p2 : α → Bool) :
    (l.filter (fun x => p1 x || p2 x)).length ≤
      (l.filter p1).length + (l.filter p2).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases h1 : p1 a <;> cases h2 : p2 a <;> simp [h1, h2] <;> omega

theorem filter_any_length_le {α β : Type} (l : List α) (bs : List β) (p : β → α → Bool) :
    (l.filter (fun x => bs.any (fun b => p b x))).length ≤
      (bs.map (fun b => (l.filter (p b)).length)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    have h1 := filter_or_length_le l (p b) (fun x => bs.any (fun b' => p b' x))
    omega

theorem filter_mono_length_le {α : Type} (l : List α) (p1 p2 : α → Bool)
    (h : ∀ x ∈ l, p1 x = true → p2 x = true) :
    (l.filter p1).length ≤ (l.filter p2).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have hih := ih (fun x hx => h x (by simp [hx]))
    cases h1 : p1 a
    · simp only [List.filter_cons, h1]
      cases p2 a <;> simp <;> omega
    · have h2 : p2 a = true := h a (by simp) h1
      simp only [List.filter_cons, h1, h2, ↓reduceIte, List.length_cons]
      omega

theorem sum_map_le_const {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a (by simp)
    have hih := ih (fun b hb => h b (by simp [hb]))
    rw [Nat.succ_mul]
    omega

theorem sum_mul_const_left {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    c * (l.map f).sum = (l.map (fun a => c * f a)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

theorem sum_mul_const_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map f).sum * c = (l.map (fun a => f a * c)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]

/-! ## Section 2: Lemma 7 (Aperiodic Good Set `G_n`) -/

/-! ### Part 2A: Bound for Condition (C1) -/

private theorem word_eq_of_periodic_compress {q l n p i : Nat} {u v x y : Word q}
    (hu : u.length = l) (hv : v.length = l) (hx : x.length = n) (hy : y.length = n)
    (hp : 1 ≤ p) (hi : i + D1 n ≤ n + 2 * l)
    (hD1 : 2 * l + p ≤ D1 n)
    (hper_x : HasPeriod (slice (u ++ x ++ v) i (i + D1 n)) p)
    (hper_y : HasPeriod (slice (u ++ y ++ v) i (i + D1 n)) p)
    (hcomp : x.take (max i l - l + p) ++ x.drop (min (i + D1 n) (l + n) - l) =
             y.take (max i l - l + p) ++ y.drop (min (i + D1 n) (l + n) - l)) :
    x = y := by
  let a' := max i l - l
  let b' := min (i + D1 n) (l + n) - l
  change x.take (a' + p) ++ x.drop b' = y.take (a' + p) ++ y.drop b' at hcomp
  have hab : a' + p ≤ b' ∧ b' ≤ n := by omega
  have htake_len_x : (x.take (a' + p)).length = a' + p := by
    rw [List.length_take]; omega
  have htake_len_y : (y.take (a' + p)).length = a' + p := by
    rw [List.length_take]; omega
  have htake : x.take (a' + p) = y.take (a' + p) := by
    have h1 := congrArg (List.take (a' + p)) hcomp
    rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self] at h1
    rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self] at h1
    exact h1
  have hdrop : x.drop b' = y.drop b' := by
    rw [htake] at hcomp
    exact List.append_cancel_left hcomp
  apply List.ext_getElem (by omega)
  intro k
  refine Nat.strongRecOn (motive := fun k => ∀ (hkx : k < x.length) (hky : k < y.length),
    x[k]'hkx = y[k]'hky) k ?_
  intro k ih hkx hky
  by_cases hk1 : k < a' + p
  · have h1 := congrArg (fun s => s[k]?) htake
    simp only [List.getElem?_take, hk1, ↓reduceIte,
      List.getElem?_eq_getElem hkx, List.getElem?_eq_getElem hky, Option.some.injEq] at h1
    exact h1
  · by_cases hk2 : b' ≤ k
    · have h1 := congrArg (fun s => s[k - b']?) hdrop
      have hkb : b' + (k - b') = k := by omega
      simp only [List.getElem?_drop, hkb, List.getElem?_eq_getElem hkx,
        List.getElem?_eq_getElem hky, Option.some.injEq] at h1
      exact h1
    · have hstep : ∀ (z : Word q) (hz : z.length = n),
          HasPeriod (slice (u ++ z ++ v) i (i + D1 n)) p →
          z[k]'(by omega) = z[k - p]'(by omega) := by
        intro z hz hper
        have hwz : (u ++ z ++ v).length = n + 2 * l := by simp [hu, hv, hz]; omega
        have hidx_len : (slice (u ++ z ++ v) i (i + D1 n)).length = D1 n := by
          rw [slice_length _ i (i + D1 n) (by omega)]; omega
        have hr : (l + (k - p) - i) + p < (slice (u ++ z ++ v) i (i + D1 n)).length := by
          rw [hidx_len]; omega
        have hpeq := hper.2 (l + (k - p) - i) hr
        rw [slice_getElem _ i (i + D1 n) (l + (k - p) - i) (by omega),
            slice_getElem _ i (i + D1 n) (l + (k - p) - i + p) (by omega)] at hpeq
        have he1 : i + (l + (k - p) - i) = l + (k - p) := by omega
        have he2 : i + (l + (k - p) - i + p) = l + k := by omega
        have hget : ∀ m (hm : m < n),
            (u ++ z ++ v)[l + m]'(by omega) = z[m]'(by omega) := by
          intro m hm
          rw [List.getElem_append_left (by simp [hu, hz]; omega)]
          rw [List.getElem_append_right (by omega)]
          simp [hu]
        have hleft : (u ++ z ++ v)[i + (l + (k - p) - i)]'(by omega) = z[k - p]'(by omega) := by
          simpa [he1] using hget (k - p) (by omega)
        have hright : (u ++ z ++ v)[i + (l + (k - p) - i + p)]'(by omega) = z[k]'(by omega) := by
          simpa [he2] using hget k (by omega)
        rw [hleft, hright] at hpeq
        exact hpeq.symm
      rw [hstep x hx hper_x, hstep y hy hper_y]
      exact ih (k - p) (by omega) (by omega) (by omega)

private theorem badC1_fixed_pi_bound {q l n p i : Nat} (u v : Word q)
    (hq : 2 ≤ q) (hu : u.length = l) (hv : v.length = l)
    (hp : 1 ≤ p) (hD1 : 2 * l + p ≤ D1 n) :
    ((allWords q n).filter (fun x =>
      decide (i + D1 n ≤ (u ++ x ++ v).length) &&
      hasPeriodB (slice (u ++ x ++ v) i (i + D1 n)) p)).length * q ^ (D1 n) ≤
      q ^ (n + 2 * l + p) := by
  by_cases hi : i + D1 n ≤ n + 2 * l
  · let a' := max i l - l
    let b' := min (i + D1 n) (l + n) - l
    let targetLen := n - (b' - (a' + p))
    have hle_card : ((allWords q n).filter (fun x =>
        decide (i + D1 n ≤ (u ++ x ++ v).length) &&
        hasPeriodB (slice (u ++ x ++ v) i (i + D1 n)) p)).length ≤
        (allWords q targetLen).length := by
      apply nodup_length_le_of_inj _ (allWords q targetLen)
        (fun x => x.take (a' + p) ++ x.drop b')
        ((allWords_nodup q n).filter _)
      · intro x hx
        rw [List.mem_filter, mem_allWords_iff] at hx
        rw [mem_allWords_iff, List.length_append, List.length_take, List.length_drop, hx.1]
        omega
      · intro x hx y hy hcomp
        rw [List.mem_filter, mem_allWords_iff, Bool.and_eq_true, decide_eq_true_eq,
          hasPeriodB_eq_true_iff] at hx hy
        exact word_eq_of_periodic_compress hu hv hx.1 hy.1 hp hi hD1 hx.2.2 hy.2.2 hcomp
    rw [allWords_length] at hle_card
    have hpow : targetLen + D1 n ≤ n + 2 * l + p := by omega
    calc _ ≤ q ^ targetLen * q ^ (D1 n) := Nat.mul_le_mul_right _ hle_card
      _ = q ^ (targetLen + D1 n) := (Nat.pow_add q targetLen (D1 n)).symm
      _ ≤ q ^ (n + 2 * l + p) := Nat.pow_le_pow_right (by omega) hpow
  · have hzero : ((allWords q n).filter (fun x =>
        decide (i + D1 n ≤ (u ++ x ++ v).length) &&
        hasPeriodB (slice (u ++ x ++ v) i (i + D1 n)) p)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx
      have hlen : x.length = n := (mem_allWords_iff x).mp hx
      have hwlen : (u ++ x ++ v).length = n + 2 * l := by simp [hu, hv, hlen]; omega
      rw [hwlen]
      simp [hi]
    rw [hzero, Nat.zero_mul]
    exact Nat.zero_le _

theorem badC1_count_bound {q l t n : Nat} (u v : Word q)
    (hq : 2 ≤ q) (hu : u.length = l) (hv : v.length = l)
    (hD1 : 2 * l + LRead.d0 t ≤ D1 n) :
    ((allWords q n).filter (fun x => !satisfiesC1B t n u v x)).length * q ^ (D1 n) ≤
      (LRead.d0 t + 1) * (n + 2 * l + 1) * q ^ (n + 2 * l + LRead.d0 t) := by
  have hmono : ((allWords q n).filter (fun x => !satisfiesC1B t n u v x)).length ≤
      ((allWords q n).filter (fun x =>
        (List.range (LRead.d0 t + 1)).any fun p =>
          decide (1 ≤ p) &&
          (List.range (n + 2 * l + 1)).any fun i =>
            decide (i + D1 n ≤ (u ++ x ++ v).length) &&
            hasPeriodB (slice (u ++ x ++ v) i (i + D1 n)) p)).length := by
    apply filter_mono_length_le
    intro x hx hbad
    have hlen : x.length = n := (mem_allWords_iff x).mp hx
    have hwlen : (u ++ x ++ v).length = n + 2 * l := by simp [hu, hv, hlen]; omega
    have hnot : ¬ SatisfiesC1 t n u v x := by
      intro hsat
      have ht := (satisfiesC1B_eq_true_iff t n u v x).mpr hsat
      simp [ht] at hbad
    unfold SatisfiesC1 at hnot
    -- Find witnessing p and i via satisfiesC1B
    unfold satisfiesC1B at hbad
    rw [Bool.not_eq_true'] at hbad
    have hne : (List.range (LRead.d0 t + 1)).all (fun p =>
        if 1 ≤ p then !hasPeriodicSubstringB (u ++ x ++ v) p (D1 n) else true) ≠ true := by
      rw [hbad]; decide
    have hex : ∃ p ∈ List.range (LRead.d0 t + 1),
        (if 1 ≤ p then !hasPeriodicSubstringB (u ++ x ++ v) p (D1 n) else true) = false := by
      refine Classical.byContradiction fun hno => ?_
      apply hne
      rw [List.all_eq_true]
      intro p hp
      cases hval : (if 1 ≤ p then !hasPeriodicSubstringB (u ++ x ++ v) p (D1 n) else true)
      · exfalso; exact hno ⟨p, hp, hval⟩
      · rfl
    rcases hex with ⟨p, hp_mem, hp_false⟩
    have hp1 : 1 ≤ p := Classical.byContradiction fun hlt => by
      simp only [hlt, ↓reduceIte] at hp_false
      exact Bool.noConfusion hp_false
    simp only [hp1, ↓reduceIte, Bool.not_eq_false'] at hp_false
    have hsub := (hasPeriodicSubstringB_eq_true_iff (u ++ x ++ v) p (D1 n)).mp hp_false
    rcases hsub with ⟨i, hi_le, hper⟩
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨p, List.mem_range.mp hp_mem, hp1, i, by omega, hi_le,
      (hasPeriodB_eq_true_iff _ p).mpr hper⟩
  have h1 := filter_any_length_le (allWords q n) (List.range (LRead.d0 t + 1)) (fun p x =>
    decide (1 ≤ p) &&
    (List.range (n + 2 * l + 1)).any fun i =>
      decide (i + D1 n ≤ (u ++ x ++ v).length) &&
      hasPeriodB (slice (u ++ x ++ v) i (i + D1 n)) p)
  have hle_sum : ((allWords q n).filter (fun x => !satisfiesC1B t n u v x)).length * q ^ (D1 n) ≤
      ((List.range (LRead.d0 t + 1)).map (fun p =>
        ((allWords q n).filter (fun x =>
          decide (1 ≤ p) &&
          (List.range (n + 2 * l + 1)).any fun i =>
            decide (i + D1 n ≤ (u ++ x ++ v).length) &&
            hasPeriodB (slice (u ++ x ++ v) i (i + D1 n)) p)).length * q ^ (D1 n))).sum := by
    rw [← sum_mul_const_right]
    exact Nat.mul_le_mul_right _ (Nat.le_trans hmono h1)
  refine Nat.le_trans hle_sum ?_
  have hbound_each : ∀ p ∈ List.range (LRead.d0 t + 1),
      ((allWords q n).filter (fun x =>
        decide (1 ≤ p) &&
        (List.range (n + 2 * l + 1)).any fun i =>
          decide (i + D1 n ≤ (u ++ x ++ v).length) &&
          hasPeriodB (slice (u ++ x ++ v) i (i + D1 n)) p)).length * q ^ (D1 n) ≤
      (n + 2 * l + 1) * q ^ (n + 2 * l + LRead.d0 t) := by
    intro p hp_mem
    have hp_le : p ≤ LRead.d0 t := by have := List.mem_range.mp hp_mem; omega
    by_cases hp1 : 1 ≤ p
    · have hf_eq : (allWords q n).filter (fun x =>
          decide (1 ≤ p) &&
          (List.range (n + 2 * l + 1)).any fun i =>
            decide (i + D1 n ≤ (u ++ x ++ v).length) &&
            hasPeriodB (slice (u ++ x ++ v) i (i + D1 n)) p) =
          (allWords q n).filter (fun x =>
            (List.range (n + 2 * l + 1)).any fun i =>
              decide (i + D1 n ≤ (u ++ x ++ v).length) &&
              hasPeriodB (slice (u ++ x ++ v) i (i + D1 n)) p) := by
        simp [hp1]
      rw [hf_eq]
      have h2 := filter_any_length_le (allWords q n) (List.range (n + 2 * l + 1))
        (fun i x => decide (i + D1 n ≤ (u ++ x ++ v).length) &&
          hasPeriodB (slice (u ++ x ++ v) i (i + D1 n)) p)
      have h3 := Nat.mul_le_mul_right (q ^ (D1 n)) h2
      rw [sum_mul_const_right] at h3
      refine Nat.le_trans h3 ?_
      have h4 := sum_map_le_const (List.range (n + 2 * l + 1))
        (fun i => ((allWords q n).filter (fun x =>
          decide (i + D1 n ≤ (u ++ x ++ v).length) &&
          hasPeriodB (slice (u ++ x ++ v) i (i + D1 n)) p)).length * q ^ (D1 n))
        (q ^ (n + 2 * l + LRead.d0 t)) (fun i _ => by
          have hb := badC1_fixed_pi_bound (q := q) (l := l) (n := n) (p := p) (i := i)
            u v hq hu hv hp1 (by omega)
          exact Nat.le_trans hb (Nat.pow_le_pow_right (by omega) (by omega)))
      rwa [List.length_range] at h4
    · have hzero : ((allWords q n).filter (fun x =>
          decide (1 ≤ p) &&
          (List.range (n + 2 * l + 1)).any fun i =>
            decide (i + D1 n ≤ (u ++ x ++ v).length) &&
            hasPeriodB (slice (u ++ x ++ v) i (i + D1 n)) p)).length = 0 := by
        simp [hp1]
      rw [hzero, Nat.zero_mul]; exact Nat.zero_le _
  have hfinal := sum_map_le_const (List.range (LRead.d0 t + 1)) _
    ((n + 2 * l + 1) * q ^ (n + 2 * l + LRead.d0 t)) hbound_each
  rw [List.length_range] at hfinal
  simpa [Nat.mul_assoc] using hfinal

/-! ### Part 2B: Pure-`Nat` Generating Function and Bound for Condition (C2) -/

/-- Exact integer generating-function sum:
    `geomSum q M ps = ∑_{k_1, ..., k_r : ∑ k_i p_i ≤ M} q ^ (M - ∑ k_i p_i)`. -/
def geomSum (q M : Nat) : List Nat → Nat
  | [] => q ^ M
  | p :: ps =>
    if p = 0 then geomSum q M ps
    else ((List.range (M / p + 1)).map fun k => geomSum q (M - k * p) ps).sum

private theorem geom_series_p1_tight (q : Nat) (hq : 2 ≤ q) :
    ∀ M, ((List.range (M + 1)).map fun k => q ^ (M - k)).sum + 1 ≤ 2 * q ^ M
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton, Nat.sub_self, Nat.pow_zero]
    have hmap : ((List.range (M + 1)).map fun k => q ^ (M + 1 - k)).sum =
        q * ((List.range (M + 1)).map fun k => q ^ (M - k)).sum := by
      rw [sum_mul_const_left]
      congr 1
      apply List.map_congr_left
      intro k hk
      have hk_le : k ≤ M := by have := List.mem_range.mp hk; omega
      have hsub : M + 1 - k = (M - k) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    rw [hmap]
    have ih := geom_series_p1_tight q hq M
    have h1 : q * (((List.range (M + 1)).map fun k => q ^ (M - k)).sum + 1) ≤ q * (2 * q ^ M) :=
      Nat.mul_le_mul_left q ih
    rw [Nat.mul_add, Nat.mul_one] at h1
    have h2 : q * (2 * q ^ M) = 2 * q ^ (M + 1) := by
      rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm q (q ^ M)]
    omega

private theorem geom_series_p2_tight (q p : Nat) (hq : 2 ≤ q) (hp : 2 ≤ p) :
    ∀ M, 3 * ((List.range (M / p + 1)).map fun k => q ^ (M - k * p)).sum + 1 ≤ 4 * q ^ M := by
  intro M
  refine Nat.strongRecOn (motive := fun M =>
    3 * ((List.range (M / p + 1)).map fun k => q ^ (M - k * p)).sum + 1 ≤ 4 * q ^ M) M ?_
  intro M ih
  by_cases hMp : M < p
  · have hdiv : M / p = 0 := Nat.div_eq_of_lt hMp
    rw [hdiv]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton,
      List.sum_singleton, Nat.zero_mul, Nat.sub_zero]
    have hq1 : 1 ≤ q ^ M := Nat.one_le_pow M q (by omega)
    omega
  · have hge : p ≤ M := by omega
    have hdiv : M / p = (M - p) / p + 1 := by
      rw [Nat.div_eq_sub_div (by omega) hge]
    rw [hdiv, List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.zero_mul, Nat.sub_zero]
    have hshift : ((List.range ((M - p) / p + 1)).map Nat.succ |>.map
        fun k => q ^ (M - k * p)).sum =
        ((List.range ((M - p) / p + 1)).map fun k => q ^ (M - p - k * p)).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro k _
      have hsub : M - (k + 1) * p = M - p - k * p := by
        rw [Nat.succ_mul]; omega
      simp [Function.comp, hsub]
    rw [hshift]
    have hih := ih (M - p) (by omega)
    have hqp : 4 ≤ q ^ p := by
      have h1 : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
      have h2 : q ^ 2 ≤ q ^ p := Nat.pow_le_pow_right (by omega) hp
      omega
    have hpow_eq : q ^ (M - p) * q ^ p = q ^ M := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hge]
    have h4le : 4 * q ^ (M - p) ≤ q ^ M := by
      calc 4 * q ^ (M - p) ≤ q ^ p * q ^ (M - p) := Nat.mul_le_mul_right _ hqp
        _ = q ^ (M - p) * q ^ p := Nat.mul_comm _ _
        _ = q ^ M := hpow_eq
    omega

/-- Exact integer generating-function bound:
    `3 ^ c2 * geomSum q M ps ≤ 2 ^ c1 * 4 ^ c2 * q ^ M`
    where `c1` counts `p = 1` and `c2` counts `p ≥ 2` in `ps`. -/
theorem geomSum_bound (q : Nat) (hq : 2 ≤ q) :
    ∀ (ps : List Nat) (M : Nat),
      (∀ p ∈ ps, 1 ≤ p) →
      3 ^ (ps.filter (fun p => decide (2 ≤ p))).length * geomSum q M ps ≤
        2 ^ (ps.filter (fun p => decide (p = 1))).length *
        4 ^ (ps.filter (fun p => decide (2 ≤ p))).length * q ^ M
  | [], M, _ => by simp [geomSum]
  | p :: ps, M, hall => by
    have hp1 : 1 ≤ p := hall p (by simp)
    have hps : ∀ r ∈ ps, 1 ≤ r := fun r hr => hall r (by simp [hr])
    have hp0 : p ≠ 0 := by omega
    simp only [geomSum, hp0, ↓reduceIte]
    let c1 := (ps.filter (fun r => decide (r = 1))).length
    let c2 := (ps.filter (fun r => decide (2 ≤ r))).length
    by_cases hp_eq1 : p = 1
    · subst hp_eq1
      have hf1 : ((1 :: ps).filter (fun r => decide (r = 1))).length = c1 + 1 := by
        simp [c1]
      have hf2 : ((1 :: ps).filter (fun r => decide (2 ≤ r))).length = c2 := by
        simp [c2]
      rw [hf1, hf2]
      have hterm : ((List.range (M + 1)).map fun k =>
          3 ^ c2 * geomSum q (M - k) ps).sum ≤
          ((List.range (M + 1)).map fun k =>
            2 ^ c1 * 4 ^ c2 * q ^ (M - k)).sum := by
        induction (List.range (M + 1)) with
        | nil => simp
        | cons k ks ihk =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (geomSum_bound q hq ps (M - k) hps) ihk
      have hser := geom_series_p1_tight q hq M
      have hdiv : M / 1 = M := Nat.div_one M
      rw [hdiv]
      have hm1 : (fun k => geomSum q (M - k * 1) ps) = (fun k => geomSum q (M - k) ps) := by
        funext k; simp
      rw [hm1]
      calc 3 ^ c2 * ((List.range (M + 1)).map fun k => geomSum q (M - k) ps).sum
          = ((List.range (M + 1)).map fun k => 3 ^ c2 * geomSum q (M - k) ps).sum :=
            sum_mul_const_left _ _ _
        _ ≤ ((List.range (M + 1)).map fun k => 2 ^ c1 * 4 ^ c2 * q ^ (M - k)).sum := hterm
        _ = 2 ^ c1 * 4 ^ c2 * ((List.range (M + 1)).map fun k => q ^ (M - k)).sum :=
            (sum_mul_const_left _ _ _).symm
        _ ≤ 2 ^ c1 * 4 ^ c2 * (2 * q ^ M) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (c1 + 1) * 4 ^ c2 * q ^ M := by
            rw [Nat.pow_succ]; ac_rfl
    · have hp2 : 2 ≤ p := by omega
      have hf1 : ((p :: ps).filter (fun r => decide (r = 1))).length = c1 := by
        simp [hp_eq1, c1]
      have hf2 : ((p :: ps).filter (fun r => decide (2 ≤ r))).length = c2 + 1 := by
        simp [hp2, c2]
      rw [hf1, hf2]
      have hterm : ((List.range (M / p + 1)).map fun k =>
          3 ^ c2 * geomSum q (M - k * p) ps).sum ≤
          ((List.range (M / p + 1)).map fun k =>
            2 ^ c1 * 4 ^ c2 * q ^ (M - k * p)).sum := by
        induction (List.range (M / p + 1)) with
        | nil => simp
        | cons k ks ihk =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (geomSum_bound q hq ps (M - k * p) hps) ihk
      have hser := geom_series_p2_tight q p hq hp2 M
      calc 3 ^ (c2 + 1) * ((List.range (M / p + 1)).map fun k => geomSum q (M - k * p) ps).sum
          = 3 * (3 ^ c2 * ((List.range (M / p + 1)).map fun k => geomSum q (M - k * p) ps).sum) := by
            rw [Nat.pow_succ, Nat.mul_comm (3 ^ c2) 3, Nat.mul_assoc]
        _ = 3 * ((List.range (M / p + 1)).map fun k => 3 ^ c2 * geomSum q (M - k * p) ps).sum := by
            rw [sum_mul_const_left]
        _ ≤ 3 * ((List.range (M / p + 1)).map fun k => 2 ^ c1 * 4 ^ c2 * q ^ (M - k * p)).sum :=
            Nat.mul_le_mul_left 3 hterm
        _ = 3 * (2 ^ c1 * 4 ^ c2 * ((List.range (M / p + 1)).map fun k => q ^ (M - k * p)).sum) := by
            rw [← sum_mul_const_left]
        _ = 2 ^ c1 * 4 ^ c2 * (3 * ((List.range (M / p + 1)).map fun k => q ^ (M - k * p)).sum) := by
            ac_rfl
        _ ≤ 2 ^ c1 * 4 ^ c2 * (4 * q ^ M) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ c1 * 4 ^ (c2 + 1) * q ^ M := by
            rw [Nat.pow_succ]; ac_rfl

/-- Key exact integer inequality `8 * 2^16 < 3^12` powering the (C2) decay `n^{-3}`. -/
theorem key_genfn_ineq : 8 * 2 ^ 16 < 3 ^ 12 := by decide

/-- Consequence of `8 * 2^16 < 3^12` for `K = Nat.log2 n + 1`:
    if `3 * c1 ≤ 12 * K` and `c2 ≤ 12 * K` and `q ≥ 2`, then
    `8 ^ K * geomSum q M ps ≤ q ^ (M + 12 * K)`. -/
theorem geomSum_decay {q M K : Nat} (ps : List Nat) (hq : 2 ≤ q)
    (hall : ∀ p ∈ ps, 1 ≤ p)
    (hc1 : 3 * (ps.filter (fun p => decide (p = 1))).length ≤ 12 * K)
    (hc2 : (ps.filter (fun p => decide (2 ≤ p))).length ≤ 12 * K) :
    8 ^ K * geomSum q M ps ≤ q ^ (M + 12 * K) := by
  let c1 := (ps.filter (fun p => decide (p = 1))).length
  let c2 := (ps.filter (fun p => decide (2 ≤ p))).length
  have hc1' : c1 ≤ 4 * K := by omega
  have hgb := geomSum_bound q hq ps M hall
  -- Multiply by 3^(12*K - c2) and 8^K:
  have h1 : 3 ^ (12 * K) * (8 ^ K * geomSum q M ps) ≤
      8 ^ K * 2 ^ c1 * 4 ^ c2 * 3 ^ (12 * K - c2) * q ^ M := by
    have hsplit : 3 ^ (12 * K) = 3 ^ (12 * K - c2) * 3 ^ c2 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hc2]
    rw [hsplit]
    calc 3 ^ (12 * K - c2) * 3 ^ c2 * (8 ^ K * geomSum q M ps)
        = 8 ^ K * 3 ^ (12 * K - c2) * (3 ^ c2 * geomSum q M ps) := by ac_rfl
      _ ≤ 8 ^ K * 3 ^ (12 * K - c2) * (2 ^ c1 * 4 ^ c2 * q ^ M) :=
          Nat.mul_le_mul_left _ hgb
      _ = 8 ^ K * 2 ^ c1 * 4 ^ c2 * 3 ^ (12 * K - c2) * q ^ M := by ac_rfl
  -- Note 4^c2 * 3^(12*K - c2) ≤ 4^(12*K) since 3 ≤ 4:
  have h43 : 4 ^ c2 * 3 ^ (12 * K - c2) ≤ 4 ^ (12 * K) := by
    calc 4 ^ c2 * 3 ^ (12 * K - c2)
        ≤ 4 ^ c2 * 4 ^ (12 * K - c2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 4 ^ (c2 + (12 * K - c2)) := (Nat.pow_add 4 c2 (12 * K - c2)).symm
      _ = 4 ^ (12 * K) := by rw [Nat.add_sub_of_le hc2]
  -- And 8^K * 2^c1 * 4^(12*K) ≤ 8^K * 2^(4*K) * 4^(12*K) = (8 * 2^16)^K * 2^(12*K) ≤ 3^(12*K) * q^(12*K)
  have h2c1 : 2 ^ c1 ≤ 2 ^ (4 * K) := Nat.pow_le_pow_right (by decide) hc1'
  have hbase : 8 ^ K * 2 ^ (4 * K) * 4 ^ (12 * K) = (8 * 2 ^ 16) ^ K * 2 ^ (12 * K) := by
    have h4 : 4 ^ (12 * K) = (2 ^ 2) ^ (12 * K) := rfl
    rw [h4, ← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul]
    rw [Nat.mul_assoc, Nat.mul_assoc]
    congr 1
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have hineqK : (8 * 2 ^ 16) ^ K ≤ 3 ^ (12 * K) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt key_genfn_ineq) K
  have h2qK : 2 ^ (12 * K) ≤ q ^ (12 * K) := Nat.pow_le_pow_left hq (12 * K)
  have hcomb : 3 ^ (12 * K) * (8 ^ K * geomSum q M ps) ≤ 3 ^ (12 * K) * q ^ (M + 12 * K) := by
    calc 3 ^ (12 * K) * (8 ^ K * geomSum q M ps)
        ≤ 8 ^ K * 2 ^ c1 * (4 ^ c2 * 3 ^ (12 * K - c2)) * q ^ M := by
          simpa [Nat.mul_assoc] using h1
      _ ≤ 8 ^ K * 2 ^ (4 * K) * 4 ^ (12 * K) * q ^ M := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h2c1) h43
      _ = (8 * 2 ^ 16) ^ K * 2 ^ (12 * K) * q ^ M := by rw [hbase]
      _ ≤ 3 ^ (12 * K) * q ^ (12 * K) * q ^ M := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul hineqK h2qK
      _ = 3 ^ (12 * K) * (q ^ M * q ^ (12 * K)) := by ac_rfl
      _ = 3 ^ (12 * K) * q ^ (M + 12 * K) := by rw [Nat.pow_add]
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide : 0 < 3))

/-! ### Part 2C: Condition (C2) Count Bound and Lemma 7 -/

def shiftLeftCP (a : Nat) (P : CheckPattern) : CheckPattern :=
  ⟨P.i - a, P.j - a, P.p⟩

def shiftRightCP (a : Nat) (Q : CheckPattern) : CheckPattern :=
  ⟨Q.i + a, Q.j + a, Q.p⟩

def interiorPatterns {q : Nat} (l t D : Nat) (S0 : Word q) : List CheckPattern :=
  (checkPatterns l t S0).filter (fun Q =>
    decide (2 * l + 1 ≤ Q.i ∧ Q.i < D - (2 * l + 1) ∧ Q.j < D))

private theorem slice_of_slice {q : Nat} (z : Word q) (a D i j : Nat)
    (haD : a + D ≤ z.length) (hij : i ≤ j) (hjD : j ≤ D) :
    slice (slice z a (a + D)) i j = slice z (a + i) (a + j) := by
  have hlenS : (slice z a (a + D)).length = D := by
    have := slice_length z a (a + D) haD; omega
  have hlen1 : (slice (slice z a (a + D)) i j).length = j - i :=
    slice_length _ i j (by omega)
  have hlen2 : (slice z (a + i) (a + j)).length = j - i := by
    have := slice_length z (a + i) (a + j) (by omega); omega
  apply List.ext_getElem (by omega)
  intro r hr1 hr2
  rw [slice_getElem _ i j r hr1, slice_getElem z a (a + D) (i + r) (by omega),
      slice_getElem z (a + i) (a + j) r hr2]
  congr 1; omega

private theorem isCheckPattern_slice_iff {q : Nat} (l t : Nat) (z : Word q)
    (a D : Nat) (haD : a + D ≤ z.length) (Q : CheckPattern)
    (hQi : 1 ≤ Q.i) (hQj : Q.j < D) (hQp : Q.p ≤ Q.i) (hQip : Q.i - 1 + Q.p < D) :
    IsCheckPattern l t z (shiftRightCP a Q) ↔ IsCheckPattern l t (slice z a (a + D)) Q := by
  have hlenS : (slice z a (a + D)).length = D := by
    have := slice_length z a (a + D) haD; omega
  unfold IsCheckPattern shiftRightCP
  dsimp only
  have hsub : Q.j + a - (Q.i + a) = Q.j - Q.i := by omega
  constructor
  · rintro ⟨hlt, hle, hp1, hpd0, hLMin, hper, hmin, hLM, hRM⟩
    have hQi_le_Qj : Q.i ≤ Q.j := by omega
    have hsl : slice (slice z a (a + D)) Q.i Q.j = slice z (Q.i + a) (Q.j + a) := by
      have h := slice_of_slice z a D Q.i Q.j haD hQi_le_Qj (by omega)
      simpa [Nat.add_comm] using h
    refine ⟨by omega, by omega, hp1, hpd0, by omega, ?_, ?_, ?_, ?_⟩
    · rw [hsl]; exact hper
    · intro p' hp'1 hp'lt hper'
      rw [hsl] at hper'
      exact hmin p' hp'1 hp'lt hper'
    · unfold IsLeftMaximal
      right
      intro h1 h2 heq
      rcases hLM with h0 | hLM
      · omega
      · apply hLM (by omega) (by omega)
        rw [slice_getElem z a (a + D) (Q.i - 1) (by omega),
            slice_getElem z a (a + D) (Q.i - 1 + Q.p) (by omega)] at heq
        have he1 : a + (Q.i - 1) = Q.i + a - 1 := by omega
        have he2 : a + (Q.i - 1 + Q.p) = Q.i + a - 1 + Q.p := by omega
        simpa [he1, he2] using heq
    · unfold IsRightMaximal
      right
      intro h1 h2 heq
      rcases hRM with h0 | hRM
      · omega
      · apply hRM (by omega) (by omega)
        rw [slice_getElem z a (a + D) Q.j (by omega),
            slice_getElem z a (a + D) (Q.j - Q.p) (by omega)] at heq
        have he1 : a + Q.j = Q.j + a := by omega
        have he2 : a + (Q.j - Q.p) = Q.j + a - Q.p := by omega
        simpa [he1, he2] using heq
  · rintro ⟨hlt, hle, hp1, hpd0, hLMin, hper, hmin, hLM, hRM⟩
    have hQi_le_Qj : Q.i ≤ Q.j := by omega
    have hsl : slice (slice z a (a + D)) Q.i Q.j = slice z (Q.i + a) (Q.j + a) := by
      have h := slice_of_slice z a D Q.i Q.j haD hQi_le_Qj (by omega)
      simpa [Nat.add_comm] using h
    refine ⟨by omega, by omega, hp1, hpd0, by omega, ?_, ?_, ?_, ?_⟩
    · rw [← hsl]; exact hper
    · intro p' hp'1 hp'lt hper'
      rw [← hsl] at hper'
      exact hmin p' hp'1 hp'lt hper'
    · unfold IsLeftMaximal
      right
      intro h1 h2 heq
      rcases hLM with h0 | hLM
      · omega
      · apply hLM (by omega) (by omega)
        rw [slice_getElem z a (a + D) (Q.i - 1) (by omega),
            slice_getElem z a (a + D) (Q.i - 1 + Q.p) (by omega)]
        have he1 : a + (Q.i - 1) = Q.i + a - 1 := by omega
        have he2 : a + (Q.i - 1 + Q.p) = Q.i + a - 1 + Q.p := by omega
        simpa [he1, he2] using heq
    · unfold IsRightMaximal
      right
      intro h1 h2 heq
      rcases hRM with h0 | hRM
      · omega
      · apply hRM (by omega) (by omega)
        rw [slice_getElem z a (a + D) Q.j (by omega),
            slice_getElem z a (a + D) (Q.j - Q.p) (by omega)]
        have he1 : a + Q.j = Q.j + a := by omega
        have he2 : a + (Q.j - Q.p) = Q.j + a - Q.p := by omega
        simpa [he1, he2] using heq

private theorem midPatterns_map_shiftLeft_eq {q : Nat} (l t D a : Nat) (w : Word q)
    (ht : t + 2 ≤ l) (haD : a + D ≤ (collapse l t w).length) (hD : 4 * l + 2 ≤ D) :
    let z := collapse l t w
    ((checkPatterns l t z).filter (fun P =>
      decide (a + 2 * l + 1 ≤ P.i ∧ P.i < a + D - (2 * l + 1)))).map (shiftLeftCP a) =
    interiorPatterns l t D (slice z a (a + D)) := by
  intro z
  have hpw_z := checkPatterns_pairwise_lt l t z ht
  have hpw_S := checkPatterns_pairwise_lt l t (slice z a (a + D)) ht
  apply checkPatterns_eq_of_pairwise_iff
  · have hfilt_pw := List.Pairwise.filter
      (fun P : CheckPattern => decide (a + 2 * l + 1 ≤ P.i ∧ P.i < a + D - (2 * l + 1))) hpw_z
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {P Q} hP hQ hlt => by
      simp only [List.mem_filter, decide_eq_true_eq] at hP hQ
      unfold shiftLeftCP; dsimp only; omega) hfilt_pw
  · exact List.Pairwise.filter _ hpw_S
  · intro Q
    simp only [List.mem_map, List.mem_filter, interiorPatterns, decide_eq_true_eq]
    constructor
    · rintro ⟨P, ⟨hP_mem, hPi1, hPi2⟩, rfl⟩
      have hP_len : P.len < 2 * l :=
        patternLengths_collapse_lt_two_l l t w ht P.len
          (List.mem_map.mpr ⟨P, hP_mem, rfl⟩)
      have hP_cp := (mem_checkPatterns_iff l t z P).mp hP_mem
      have hP_lt := hP_cp.1
      have hQ_eq : shiftRightCP a (shiftLeftCP a P) = P := by
        cases P with
        | mk pi pj pp =>
          unfold shiftRightCP shiftLeftCP CheckPattern.len at *
          dsimp only at *
          have hi : pi - a + a = pi := by omega
          have hj : pj - a + a = pj := by omega
          simp [hi, hj]
      have hQ_cp : IsCheckPattern l t (slice z a (a + D)) (shiftLeftCP a P) := by
        have hPp := hP_cp.2.2.2.1
        rw [← isCheckPattern_slice_iff l t z a D haD (shiftLeftCP a P)
          (by unfold shiftLeftCP; dsimp only; omega)
          (by unfold shiftLeftCP CheckPattern.len at *; dsimp only at *; omega)
          (by unfold shiftLeftCP LRead.d0 at *; dsimp only; omega)
          (by unfold shiftLeftCP LRead.d0 at *; dsimp only; omega)]
        rw [hQ_eq]; exact hP_cp
      refine ⟨(mem_checkPatterns_iff l t _ _).mpr hQ_cp, ?_⟩
      unfold shiftLeftCP CheckPattern.len at *
      dsimp only at *
      omega
    · rintro ⟨hQ_mem, hQi1, hQi2, hQj⟩
      have hQ_cp := (mem_checkPatterns_iff l t _ Q).mp hQ_mem
      have hQp := hQ_cp.2.2.2.1
      have hP_cp : IsCheckPattern l t z (shiftRightCP a Q) :=
        (isCheckPattern_slice_iff l t z a D haD Q (by omega) hQj
          (by unfold LRead.d0 at *; omega) (by unfold LRead.d0 at *; omega)).mpr hQ_cp
      refine ⟨shiftRightCP a Q, ⟨(mem_checkPatterns_iff l t z _).mpr hP_cp, ?_, ?_⟩, ?_⟩
      · unfold shiftRightCP; dsimp only; omega
      · unfold shiftRightCP; dsimp only; omega
      · cases Q; unfold shiftLeftCP shiftRightCP; simp

/-- Helper for decomposing `expandAux` into left/mid/right segments. -/
def expandAuxFrom {q : Nat} (wbar u : Word q) : List (CheckPattern × Nat) → Word q
  | [] => u
  | (Pbar, L) :: rest =>
    let u' := expandAuxFrom wbar u rest
    let d := L - Pbar.len
    let block := slice wbar Pbar.i (Pbar.i + Pbar.p)
    insertAt u' Pbar.i (repeatList (d / Pbar.p) block)

private theorem expandAux_eq_expandAuxFrom {q : Nat} (wbar : Word q) (xs : List (CheckPattern × Nat)) :
    expandAux wbar xs = expandAuxFrom wbar wbar xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨Pbar, L⟩
    simp only [expandAux, expandAuxFrom, ih]

private theorem expandAuxFrom_append {q : Nat} (wbar u : Word q)
    (xs ys : List (CheckPattern × Nat)) :
    expandAuxFrom wbar u (xs ++ ys) = expandAuxFrom wbar (expandAuxFrom wbar u ys) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨Pbar, L⟩
    simp only [List.cons_append, expandAuxFrom, ih]

/-- Expand only the interior segment `mid0` using shifted interior patterns `Q` and repeat counts `k`. -/
def expandMid {q : Nat} (S0 : Word q) (I0 : Nat) (mid0 : Word q) :
    List (CheckPattern × Nat) → Word q
  | [] => mid0
  | (Q, k) :: rest =>
    let m := expandMid S0 I0 mid0 rest
    let block := slice S0 Q.i (Q.i + Q.p)
    insertAt m (Q.i - I0) (repeatList k block)

private theorem insertAt_length_eq {α : Type} (u s : List α) (i : Nat) (hi : i ≤ u.length) :
    (insertAt u i s).length = u.length + s.length := by
  unfold insertAt
  simp only [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left hi]
  omega

private theorem insertAt_append_right {α : Type} (p u s : List α) (i : Nat)
    (hi : p.length ≤ i) :
    insertAt (p ++ u) i s = p ++ insertAt u (i - p.length) s := by
  unfold insertAt
  rw [List.take_append, List.take_of_length_le hi, List.drop_append,
      List.drop_eq_nil_of_le hi, List.nil_append]
  simp [List.append_assoc]

private theorem insertAt_append_left {α : Type} (p u s : List α) (i : Nat)
    (hi : i ≤ p.length) :
    insertAt (p ++ u) i s = insertAt p i s ++ u := by
  unfold insertAt
  rw [List.take_append_of_le_length hi, List.drop_append_of_le_length hi]
  simp [List.append_assoc]

private theorem expandMid_length {q : Nat} (S0 : Word q) (I0 : Nat) (mid0 : Word q)
    (qs : List (CheckPattern × Nat))
    (hbound : ∀ pk ∈ qs, I0 ≤ pk.1.i ∧ pk.1.i - I0 ≤ mid0.length ∧ pk.1.i + pk.1.p ≤ S0.length) :
    (expandMid S0 I0 mid0 qs).length = mid0.length + (qs.map (fun pk => pk.2 * pk.1.p)).sum := by
  induction qs with
  | nil => simp [expandMid]
  | cons pk rest ih =>
    rcases pk with ⟨Q, k⟩
    have hQ := hbound (Q, k) (by simp)
    dsimp only at hQ
    have hrest := ih (fun x hx => hbound x (by simp [hx]))
    simp only [expandMid, List.map_cons, List.sum_cons]
    have hlen_ins := insertAt_length_eq (expandMid S0 I0 mid0 rest)
      (repeatList k (slice S0 Q.i (Q.i + Q.p))) (Q.i - I0) (by omega)
    rw [hlen_ins, hrest, repeatList_length, slice_length S0 Q.i (Q.i + Q.p) hQ.2.2]
    have hsub : Q.i + Q.p - Q.i = Q.p := Nat.add_sub_cancel_left Q.i Q.p
    rw [hsub]
    omega

private theorem expandAuxFrom_right {q : Nat} (z pref suf : Word q) (cut : Nat)
    (hcut : pref.length = cut) (xs : List (CheckPattern × Nat))
    (hxs : ∀ x ∈ xs, cut ≤ x.1.i) :
    ∃ suf', expandAuxFrom z (pref ++ suf) xs = pref ++ suf' := by
  induction xs with
  | nil => exact ⟨suf, rfl⟩
  | cons x rest ih =>
    rcases x with ⟨Pbar, L⟩
    rcases ih (fun y hy => hxs y (by simp [hy])) with ⟨suf', hsuf'⟩
    have hP := hxs (Pbar, L) (by simp)
    dsimp only at hP
    simp only [expandAuxFrom, hsuf']
    rw [insertAt_append_right pref suf' _ Pbar.i (by omega)]
    exact ⟨_, rfl⟩

private theorem expandAuxFrom_mid {q : Nat} (z : Word q) (a D I0 : Nat)
    (haD : a + D ≤ z.length) (pref mid0 suf : Word q)
    (hpref : pref.length = a + I0) (hmid0 : mid0.length = D - 2 * I0)
    (ps : List CheckPattern) (Ls : List Nat) (hlen : ps.length = Ls.length)
    (hps : ∀ P ∈ ps, a + I0 ≤ P.i ∧ P.i < a + D - I0 ∧ P.i + P.p ≤ a + D) :
    expandAuxFrom z (pref ++ mid0 ++ suf) (ps.zip Ls) =
      pref ++
      expandMid (slice z a (a + D)) I0 mid0
        ((ps.map (shiftLeftCP a)).zip (List.zipWith (fun P L => (L - P.len) / P.p) ps Ls)) ++
      suf := by
  induction ps generalizing Ls with
  | nil =>
    cases Ls with
    | nil => simp [expandAuxFrom, expandMid]
    | cons _ _ => simp at hlen
  | cons P rest ih =>
    cases Ls with
    | nil => simp at hlen
    | cons L Ls' =>
      have hP := hps P (by simp)
      have hih := ih Ls' (by simpa using hlen) (fun Q hQ => hps Q (by simp [hQ]))
      simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons, expandAuxFrom, expandMid]
      rw [hih]
      let m := expandMid (slice z a (a + D)) I0 mid0
        ((rest.map (shiftLeftCP a)).zip (List.zipWith (fun P L => (L - P.len) / P.p) rest Ls'))
      have hm_ge : mid0.length ≤ m.length := by
        have hml : m.length = mid0.length +
            (((rest.map (shiftLeftCP a)).zip (List.zipWith (fun P L => (L - P.len) / P.p) rest Ls')).map
              (fun pk => pk.2 * pk.1.p)).sum :=
          expandMid_length (slice z a (a + D)) I0 mid0
            ((rest.map (shiftLeftCP a)).zip (List.zipWith (fun P L => (L - P.len) / P.p) rest Ls'))
            (fun pk hpk => by
              have h1 := List.of_mem_zip hpk
              rcases List.mem_map.mp h1.1 with ⟨Q, hQ, hQeq⟩
              have hQb := hps Q (by simp [hQ])
              rw [← hQeq]
              unfold shiftLeftCP; dsimp only
              have hlenS : (slice z a (a + D)).length = D := by
                have := slice_length z a (a + D) haD; omega
              omega)
        omega
      have hblk : slice z P.i (P.i + P.p) =
          slice (slice z a (a + D)) (P.i - a) (P.i - a + P.p) := by
        have h := slice_of_slice z a D (P.i - a) (P.i - a + P.p) haD (by omega) (by omega)
        have h1 : a + (P.i - a) = P.i := by omega
        have h2 : a + (P.i - a + P.p) = P.i + P.p := by omega
        rw [h1, h2] at h
        exact h.symm
      change insertAt (pref ++ m ++ suf) P.i (repeatList ((L - P.len) / P.p) (slice z P.i (P.i + P.p))) =
        pref ++ insertAt m ((shiftLeftCP a P).i - I0)
          (repeatList ((L - P.len) / P.p)
            (slice (slice z a (a + D)) (shiftLeftCP a P).i ((shiftLeftCP a P).i + (shiftLeftCP a P).p))) ++ suf
      rw [List.append_assoc]
      rw [insertAt_append_right pref (m ++ suf) _ P.i (by omega)]
      rw [insertAt_append_left m suf _ (P.i - pref.length) (by omega)]
      have hidx : P.i - pref.length = (shiftLeftCP a P).i - I0 := by
        unfold shiftLeftCP; dsimp only; omega
      have hblk' : slice z P.i (P.i + P.p) =
          slice (slice z a (a + D)) (shiftLeftCP a P).i ((shiftLeftCP a P).i + (shiftLeftCP a P).p) := by
        unfold shiftLeftCP; dsimp only; exact hblk
      rw [hidx, hblk', List.append_assoc]

/-- Strengthened version tracking `pref.length ≤ pref'.length`. -/
private theorem expandAuxFrom_left_ge {q : Nat} (z pref restW : Word q) (cut : Nat)
    (hcut : cut ≤ pref.length) (xs : List (CheckPattern × Nat))
    (hxs : ∀ x ∈ xs, x.1.i < cut) :
    ∃ pref', cut ≤ pref'.length ∧ expandAuxFrom z (pref ++ restW) xs = pref' ++ restW := by
  induction xs with
  | nil => exact ⟨pref, hcut, rfl⟩
  | cons x rest ih =>
    rcases x with ⟨Pbar, L⟩
    rcases ih (fun y hy => hxs y (by simp [hy])) with ⟨pref', hlen', hpref'⟩
    have hP := hxs (Pbar, L) (by simp)
    dsimp only at hP
    simp only [expandAuxFrom, hpref']
    rw [insertAt_append_left pref' restW _ Pbar.i (by omega)]
    refine ⟨insertAt pref' Pbar.i _, ?_, rfl⟩
    have hlen_ins := insertAt_length_eq pref' (repeatList ((L - Pbar.len) / Pbar.p)
      (slice z Pbar.i (Pbar.i + Pbar.p))) Pbar.i (by omega)
    omega

private theorem split_list_by_mono {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.Pairwise (fun a b => p b = true → p a = true) →
      xs = xs.filter p ++ xs.filter (fun x => !p x)
  | [], _ => rfl
  | a :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    have ih := split_list_by_mono p rest hpw.2
    cases hpa : p a
    · have hnone : rest.filter p = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb hpb
        have := hpw.1 b hb hpb
        rw [hpa] at this; exact Bool.noConfusion this
      have hall : rest.filter (fun x => !p x) = rest := by
        apply List.filter_eq_self.mpr
        intro b hb
        cases hpb : p b
        · rfl
        · have := hpw.1 b hb hpb
          rw [hpa] at this; exact Bool.noConfusion this
      simp [hpa, hnone, hall]
    · simp only [List.filter_cons, hpa, Bool.not_true, ↓reduceIte, List.cons_append]
      congr 1

private theorem expand_contains_expandMid {q : Nat} (l t D a : Nat) (w : Word q)
    (ht : t + 2 ≤ l) (haD : a + D ≤ (collapse l t w).length) (hD : 4 * l + 2 ≤ D) :
    let z := collapse l t w
    let S0 := slice z a (a + D)
    let I0 := 2 * l + 1
    let mid0 := slice S0 I0 (D - I0)
    let qs := interiorPatterns l t D S0
    ∃ A : Nat, ∃ ks : List Nat,
      ks.length = qs.length ∧
      let M_word := expandMid S0 I0 mid0 (qs.zip ks)
      A + M_word.length ≤ w.length ∧
      slice w A (A + M_word.length) = M_word := by
  intro z S0 I0 mid0 qs
  have hpw_z := checkPatterns_pairwise_lt l t z ht
  let ps := checkPatterns l t z
  let leftPs := ps.filter (fun P => decide (P.i < a + I0))
  let restPs := ps.filter (fun P => !decide (P.i < a + I0))
  have hsplit1 : ps = leftPs ++ restPs :=
    split_list_by_mono (fun P : CheckPattern => decide (P.i < a + I0)) ps
      (List.Pairwise.imp (fun {P Q} hlt hQ => by
        simp only [decide_eq_true_eq] at hQ ⊢; omega) hpw_z)
  have hpw_rest : restPs.Pairwise (fun P Q => P.i < Q.i) :=
    List.Pairwise.filter _ hpw_z
  let midPs := restPs.filter (fun P => decide (P.i < a + D - I0))
  let rightPs := restPs.filter (fun P => !decide (P.i < a + D - I0))
  have hsplit2 : restPs = midPs ++ rightPs :=
    split_list_by_mono (fun P : CheckPattern => decide (P.i < a + D - I0)) restPs
      (List.Pairwise.imp (fun {P Q} hlt hQ => by
        simp only [decide_eq_true_eq] at hQ ⊢; omega) hpw_rest)
  have hmid_eq : midPs = ps.filter (fun P => decide (a + I0 ≤ P.i ∧ P.i < a + D - I0)) := by
    dsimp only [midPs, restPs]
    rw [List.filter_filter]
    congr 1; funext P
    by_cases h1 : P.i < a + I0 <;> by_cases h2 : P.i < a + D - I0 <;> simp [h1, h2] <;> omega
  have hmid_shift : midPs.map (shiftLeftCP a) = qs := by
    rw [hmid_eq]
    exact midPatterns_map_shiftLeft_eq l t D a w ht haD hD
  let Ls := patternLengths l t w
  have hLs_len : ps.length = Ls.length := by
    dsimp only [ps, Ls, patternLengths]
    rw [List.length_map, checkPatterns_collapse_length l t w ht]
  let Ls_L := Ls.take leftPs.length
  let Ls_rest := Ls.drop leftPs.length
  let Ls_M := Ls_rest.take midPs.length
  let Ls_R := Ls_rest.drop midPs.length
  have hlen_L : leftPs.length = Ls_L.length := by
    dsimp only [Ls_L]; rw [List.length_take]; rw [hsplit1, List.length_append] at hLs_len; omega
  have hlen_M : midPs.length = Ls_M.length := by
    dsimp only [Ls_M, Ls_rest]; rw [List.length_take, List.length_drop]
    rw [hsplit1, hsplit2, List.length_append, List.length_append] at hLs_len; omega
  have hzip_split : ps.zip Ls = leftPs.zip Ls_L ++ midPs.zip Ls_M ++ rightPs.zip Ls_R := by
    have hLs1 : Ls = Ls_L ++ Ls_rest := (List.take_append_drop leftPs.length Ls).symm
    have hLs2 : Ls_rest = Ls_M ++ Ls_R := (List.take_append_drop midPs.length Ls_rest).symm
    rw [hsplit1, hsplit2, hLs1, hLs2, List.zip_append hlen_L, List.zip_append hlen_M,
        List.append_assoc]
  have hw_eq : w = expandAuxFrom z z (leftPs.zip Ls_L ++ midPs.zip Ls_M ++ rightPs.zip Ls_R) := by
    have hex := expand_collapse l t w ht
    unfold expand at hex
    rw [expandAux_eq_expandAuxFrom] at hex
    rw [← hzip_split]
    exact hex.symm
  have hz_len : a + D ≤ z.length := haD
  -- Step 1: Decompose z = pref0 ++ mid0 ++ suf0
  let pref0 := z.take (a + I0)
  let suf0 := z.drop (a + D - I0)
  have hz_split : z = pref0 ++ mid0 ++ suf0 := by
    have hmid_z : mid0 = slice z (a + I0) (a + D - I0) := by
      have h := slice_of_slice z a D I0 (D - I0) haD (by omega) (by omega)
      have h2 : a + (D - I0) = a + D - I0 := by omega
      rw [h2] at h; exact h
    rw [hmid_z]
    dsimp only [pref0, suf0, slice]
    have h1 : z.take (a + I0) ++ (z.drop (a + I0)).take (a + D - I0 - (a + I0)) =
        z.take (a + D - I0) := by
      rw [← List.take_append_drop (a + I0) (z.take (a + D - I0))]
      rw [List.take_take, Nat.min_eq_left (by omega)]
      congr 1
      rw [List.drop_take]
    rw [h1, List.take_append_drop]
  -- Step 2: Right part leaves pref0 ++ mid0 intact
  have hright_bound : ∀ x ∈ rightPs.zip Ls_R, a + D - I0 ≤ x.1.i := by
    intro x hx
    have h1 := (List.of_mem_zip hx).1
    simp only [rightPs, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    omega
  have hprefmid_len : (pref0 ++ mid0).length = a + D - I0 := by
    rw [List.length_append]
    have hp_len : pref0.length = a + I0 := by
      dsimp only [pref0]; rw [List.length_take]; omega
    have hm_len : mid0.length = D - 2 * I0 := by
      dsimp only [mid0]
      have hSlen : S0.length = D := by
        dsimp only [S0]; have := slice_length z a (a + D) hz_len; omega
      have := slice_length S0 I0 (D - I0) (by omega); omega
    omega
  rcases expandAuxFrom_right z (pref0 ++ mid0) suf0 (a + D - I0) hprefmid_len
    (rightPs.zip Ls_R) hright_bound with ⟨suf1, hsuf1⟩
  -- Step 3: Middle part produces expandMid
  have hmid_bound : ∀ P ∈ midPs, a + I0 ≤ P.i ∧ P.i < a + D - I0 ∧ P.i + P.p ≤ a + D := by
    intro P hP
    rw [hmid_eq] at hP
    simp only [List.mem_filter, decide_eq_true_eq] at hP
    have hP_cp := (mem_checkPatterns_iff l t z P).mp hP.1
    have hP_len := patternLengths_collapse_lt_two_l l t w ht P.len
      (List.mem_map.mpr ⟨P, hP.1, rfl⟩)
    unfold CheckPattern.len at hP_len
    have hp_le : P.p ≤ LRead.d0 t := hP_cp.2.2.2.1
    have hd0 : 2 * LRead.d0 t ≤ l - 1 := two_mul_d0_le_sub_one ht
    omega
  have hpref0_len : pref0.length = a + I0 := by
    dsimp only [pref0]; rw [List.length_take]; omega
  have hmid0_len : mid0.length = D - 2 * I0 := by
    dsimp only [mid0]
    have hSlen : S0.length = D := by
      dsimp only [S0]; have := slice_length z a (a + D) hz_len; omega
    have := slice_length S0 I0 (D - I0) (by omega); omega
  let ks := List.zipWith (fun P L => (L - P.len) / P.p) midPs Ls_M
  have hmid_eq_w := expandAuxFrom_mid z a D I0 hz_len pref0 mid0 suf1 hpref0_len hmid0_len
    midPs Ls_M hlen_M hmid_bound
  rw [hmid_shift] at hmid_eq_w
  -- Step 4: Left part only modifies pref0
  have hleft_bound : ∀ x ∈ leftPs.zip Ls_L, x.1.i < a + I0 := by
    intro x hx
    have h1 := (List.of_mem_zip hx).1
    simp only [leftPs, List.mem_filter, decide_eq_true_eq] at h1
    exact h1.2
  let M_word := expandMid S0 I0 mid0 (qs.zip ks)
  rcases expandAuxFrom_left_ge z pref0 (M_word ++ suf1) (a + I0) (by omega)
    (leftPs.zip Ls_L) hleft_bound with ⟨pref1, _, hpref1⟩
  have hw_final : w = pref1 ++ M_word ++ suf1 := by
    have hstepR : expandAuxFrom z z (rightPs.zip Ls_R) = pref0 ++ mid0 ++ suf1 :=
      (congrArg (fun w0 => expandAuxFrom z w0 (rightPs.zip Ls_R)) hz_split).trans hsuf1
    rw [hw_eq, expandAuxFrom_append, expandAuxFrom_append, hstepR, hmid_eq_w,
        List.append_assoc, hpref1, ← List.append_assoc]
  refine ⟨pref1.length, ks, ?_, ?_, ?_⟩
  · dsimp only [ks]
    rw [List.length_zipWith, ← hmid_shift, List.length_map, hlen_M, Nat.min_self]
  · dsimp only [M_word] at hw_final
    rw [hw_final, List.length_append, List.length_append]; omega
  · dsimp only [M_word] at hw_final
    rw [hw_final]
    unfold slice
    rw [List.append_assoc, List.drop_left]
    have hsub : pref1.length + (expandMid S0 I0 mid0 (qs.zip ks)).length - pref1.length =
        (expandMid S0 I0 mid0 (qs.zip ks)).length :=
      Nat.add_sub_cancel_left _ _
    rw [hsub, List.take_left]

/-- Number of `x ∈ allWords q n` matching a fixed substring `M_word` at offset `A` in `u ++ x ++ v`. -/
private theorem count_match_slice_le {q l n A : Nat} (u v M_word : Word q)
    (hq : 1 ≤ q) (hu : u.length = l) (hv : v.length = l)
    (hAM : A + M_word.length ≤ n + 2 * l) :
    ((allWords q n).filter (fun x =>
      decide (slice (u ++ x ++ v) A (A + M_word.length) = M_word))).length ≤
      q ^ (n + 2 * l - M_word.length) := by
  let a1 := min n (A - l)
  let a2 := n - (A + M_word.length - l)
  let f : Word q → Word q × Word q := fun x => (x.take (A - l), x.drop (A + M_word.length - l))
  let target := (allWords q a1).flatMap fun w1 => (allWords q a2).map fun w2 => (w1, w2)
  have htarget_len : target.length = q ^ a1 * q ^ a2 := by
    dsimp only [target]
    rw [List.length_flatMap]
    have hconst : ((allWords q a1).map fun w1 => ((allWords q a2).map fun w2 => (w1, w2)).length).sum =
        (allWords q a1).length * q ^ a2 := by
      have : ((allWords q a1).map fun w1 => ((allWords q a2).map fun w2 => (w1, w2)).length) =
          (allWords q a1).map fun _ => q ^ a2 := by
        congr 1; funext w1; rw [List.length_map, allWords_length]
      rw [this]
      clear this
      induction (allWords q a1) with
      | nil => simp
      | cons _ xs ih => simp [List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]
    rw [hconst, allWords_length]
  have hmem : ∀ x ∈ (allWords q n).filter (fun x =>
      decide (slice (u ++ x ++ v) A (A + M_word.length) = M_word)), f x ∈ target := by
    intro x hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    have hx_len := (mem_allWords_iff x).mp hx.1
    simp only [target, List.mem_flatMap, List.mem_map]
    refine ⟨x.take (A - l), ?_, x.drop (A + M_word.length - l), ?_, rfl⟩
    · exact (mem_allWords_iff _).mpr (by rw [List.length_take, hx_len, Nat.min_comm])
    · exact (mem_allWords_iff _).mpr (by rw [List.length_drop, hx_len])
  have hinj : ∀ x ∈ (allWords q n).filter (fun x =>
      decide (slice (u ++ x ++ v) A (A + M_word.length) = M_word)),
      ∀ y ∈ (allWords q n).filter (fun x =>
      decide (slice (u ++ x ++ v) A (A + M_word.length) = M_word)),
      f x = f y → x = y := by
    intro x hx y hy hxy
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    have hx_len := (mem_allWords_iff x).mp hx.1
    have hy_len := (mem_allWords_iff y).mp hy.1
    have htake : x.take (A - l) = y.take (A - l) := congrArg Prod.fst hxy
    have hdrop : x.drop (A + M_word.length - l) = y.drop (A + M_word.length - l) := congrArg Prod.snd hxy
    apply List.ext_getElem (by omega)
    intro r hr1 hr2
    by_cases h1 : r < A - l
    · have hget := congrArg (fun s => s[r]?) htake
      simp only [List.getElem?_take, h1, ↓reduceIte, List.getElem?_eq_getElem hr1,
        List.getElem?_eq_getElem hr2] at hget
      exact Option.some.inj hget
    · by_cases h2 : A + M_word.length - l ≤ r
      · have hget := congrArg (fun s => s[r - (A + M_word.length - l)]?) hdrop
        simp only [List.getElem?_drop] at hget
        have he : A + M_word.length - l + (r - (A + M_word.length - l)) = r := by omega
        rw [he, List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hr2] at hget
        exact Option.some.inj hget
      · -- A - l ≤ r < A + M_word.length - l, so l + r ∈ [A, A + M_word.length)
        have hw1_len : (u ++ x ++ v).length = n + 2 * l := by
          simp only [List.length_append, hu, hv, hx_len]; omega
        have hw2_len : (u ++ y ++ v).length = n + 2 * l := by
          simp only [List.length_append, hu, hv, hy_len]; omega
        have hpos : A ≤ l + r ∧ l + r < A + M_word.length := by omega
        have hidx_M : l + r - A < M_word.length := by omega
        have hx_M := congrArg (fun s => s[l + r - A]?) hx.2
        have hy_M := congrArg (fun s => s[l + r - A]?) hy.2
        have hlen_sx : l + r - A < (slice (u ++ x ++ v) A (A + M_word.length)).length := by
          rw [slice_length _ A (A + M_word.length) (by omega)]; omega
        have hlen_sy : l + r - A < (slice (u ++ y ++ v) A (A + M_word.length)).length := by
          rw [slice_length _ A (A + M_word.length) (by omega)]; omega
        have hmx : (slice (u ++ x ++ v) A (A + M_word.length))[l + r - A]'hlen_sx =
            (slice (u ++ y ++ v) A (A + M_word.length))[l + r - A]'hlen_sy := by
          have hopt : (slice (u ++ x ++ v) A (A + M_word.length))[l + r - A]? =
              (slice (u ++ y ++ v) A (A + M_word.length))[l + r - A]? := by rw [hx_M, hy_M]
          rw [List.getElem?_eq_getElem hlen_sx, List.getElem?_eq_getElem hlen_sy] at hopt
          exact Option.some.inj hopt
        rw [slice_getElem _ A (A + M_word.length) (l + r - A) _,
            slice_getElem _ A (A + M_word.length) (l + r - A) _] at hmx
        have hadd : A + (l + r - A) = l + r := by omega
        have hget_x : (u ++ x ++ v)[l + r]'(by omega) = x[r]'hr1 := by
          rw [List.getElem_append_left (by simp only [List.length_append, hu, hx_len]; omega)]
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        have hget_y : (u ++ y ++ v)[l + r]'(by omega) = y[r]'hr2 := by
          rw [List.getElem_append_left (by simp only [List.length_append, hu, hy_len]; omega)]
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        have hmx2 : (u ++ x ++ v)[l + r]'(by omega) = (u ++ y ++ v)[l + r]'(by omega) := by
          simpa only [hadd] using hmx
        rw [hget_x, hget_y] at hmx2
        exact hmx2
  have hnodup_filt := (allWords_nodup q n).filter (fun x =>
      decide (slice (u ++ x ++ v) A (A + M_word.length) = M_word))
  have hnodup_map : (((allWords q n).filter (fun x =>
      decide (slice (u ++ x ++ v) A (A + M_word.length) = M_word))).map f).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hnodup_filt.imp_of_mem (fun {x y} hx hy hne hfeq => hne (hinj x hx y hy hfeq))
  have hcard := nodup_length_le_of_subset
    (((allWords q n).filter (fun x =>
      decide (slice (u ++ x ++ v) A (A + M_word.length) = M_word))).map f)
    target hnodup_map
    (fun z hz => by
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      exact hmem x hx)
  rw [List.length_map, htarget_len, ← Nat.pow_add] at hcard
  have hexp : a1 + a2 ≤ n + 2 * l - M_word.length := by
    dsimp only [a1, a2]; omega
  exact Nat.le_trans hcard (Nat.pow_le_pow_right hq hexp)

/-- Enumeration of all repeat-count tuples `ks` with `∑ k_m * p_m ≤ M`. -/
def validKs : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | M, p :: ps =>
    (List.range (M / p + 1)).flatMap fun k =>
      (validKs (M - k * p) ps).map (k :: ·)

private theorem mem_validKs {M : Nat} {ps ks : List Nat}
    (hall : ∀ p ∈ ps, 1 ≤ p)
    (hlen : ks.length = ps.length)
    (hsum : (List.zipWith (· * ·) ks ps).sum ≤ M) :
    ks ∈ validKs M ps := by
  induction ps generalizing M ks with
  | nil =>
    cases ks with
    | nil => simp [validKs]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases ks with
    | nil => simp at hlen
    | cons k ks' =>
      have hp1 : 1 ≤ p := hall p (by simp)
      simp only [List.zipWith_cons_cons, List.sum_cons] at hsum
      simp only [validKs, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨k, ?_, ks', ?_, rfl⟩
      · have hkp : k * p ≤ M := by omega
        have : k ≤ M / p := (Nat.le_div_iff_mul_le hp1).mpr hkp
        omega
      · exact ih (fun r hr => hall r (by simp [hr])) (by simpa using hlen) (by omega)

private theorem sum_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sum_map_le_sum_map {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private theorem validKs_geomSum_eq (q : Nat) :
    ∀ (ps : List Nat) (M : Nat), (∀ p ∈ ps, 1 ≤ p) →
      ((validKs M ps).map fun ks => q ^ (M - (List.zipWith (· * ·) ks ps).sum)).sum =
      geomSum q M ps
  | [], M, _ => by simp [validKs, geomSum]
  | p :: ps, M, hall => by
    have hp0 : p ≠ 0 := by have := hall p (by simp); omega
    simp only [validKs, geomSum, hp0, ↓reduceIte, sum_flatMap]
    congr 1; apply List.map_congr_left
    intro k _
    rw [List.map_map]
    have hfn : ((fun ks => q ^ (M - (List.zipWith (· * ·) ks (p :: ps)).sum)) ∘ (k :: ·)) =
        (fun ks => q ^ ((M - k * p) - (List.zipWith (· * ·) ks ps).sum)) := by
      funext ks
      simp only [Function.comp, List.zipWith_cons_cons, List.sum_cons, Nat.sub_sub]
    rw [hfn, validKs_geomSum_eq q ps (M - k * p) (fun r hr => hall r (by simp [hr]))]

/-- Disjoint period-1 check patterns of length ≥ 3 in `[0, D)` satisfy `3 * c1 ≤ D`. -/
private theorem period1_count_bound {q : Nat} (l t D : Nat) (S0 : Word q)
    (ht : t + 2 ≤ l) (ht2 : 2 ≤ t) (_hS0 : S0.length = D) :
    3 * (((interiorPatterns l t D S0).map CheckPattern.p).filter (fun p => decide (p = 1))).length ≤ D := by
  let qs := interiorPatterns l t D S0
  have hlen_eq : ((qs.map CheckPattern.p).filter (fun p => decide (p = 1))).length =
      (qs.filter (fun Q => decide (Q.p = 1))).length := by
    clear _hS0
    induction qs with
    | nil => simp
    | cons Q rest ih =>
      by_cases h : Q.p = 1 <;> simp [h, ih]
  rw [hlen_eq]
  let ps1 := qs.filter (fun Q => decide (Q.p = 1))
  have hpw_i : ps1.Pairwise (fun P Q => P.i < Q.i) :=
    List.Pairwise.filter _ (List.Pairwise.filter _ (checkPatterns_pairwise_lt l t S0 ht))
  have hmem_ps1 : ∀ P ∈ ps1, P ∈ checkPatterns l t S0 ∧ P.p = 1 ∧ P.j < D := by
    intro P hP
    simp only [ps1, qs, interiorPatterns, List.mem_filter, decide_eq_true_eq] at hP
    exact ⟨hP.1.1, hP.2, hP.1.2.2.2⟩
  have hdisj : ps1.Pairwise (fun P Q => P.j ≤ Q.i) := by
    exact List.Pairwise.imp_of_mem (fun {P Q} hP hQ hlt => by
      have hP' := hmem_ps1 P hP
      have hQ' := hmem_ps1 Q hQ
      have hP_cp := (mem_checkPatterns_iff l t S0 P).mp hP'.1
      have hQ_cp := (mem_checkPatterns_iff l t S0 Q).mp hQ'.1
      have hne : P ≠ Q := fun h => by rw [h] at hlt; omega
      have hov := checkPattern_overlap_bound l t S0 ht P Q hP_cp hQ_cp hne
      unfold overlapLen at hov
      have hPj_lt_Qj := checkPatterns_j_lt_of_i_lt l t S0 ht hP'.1 hQ'.1 hlt
      rw [hP'.2.1, hQ'.2.1] at hov
      have hgcd : Nat.gcd 1 1 = 1 := rfl
      rw [hgcd] at hov
      have hmin : min P.j Q.j = P.j := Nat.min_eq_left (by omega)
      have hmax : max P.i Q.i = Q.i := Nat.max_eq_right (by omega)
      rw [hmin, hmax] at hov
      omega) hpw_i
  have hlen3 : ∀ P ∈ ps1, P.i + 3 ≤ P.j := by
    intro P hP
    have hP' := hmem_ps1 P hP
    have hP_cp := (mem_checkPatterns_iff l t S0 P).mp hP'.1
    have hLMin := hP_cp.2.2.2.2.1
    unfold CheckPattern.len LMin LRead.d0 at hLMin
    rw [hP'.2.1] at hLMin
    omega
  have haux : ∀ (L : List CheckPattern) (lb : Nat),
      L.Pairwise (fun P Q => P.j ≤ Q.i) →
      (∀ P ∈ L, lb ≤ P.i ∧ P.i + 3 ≤ P.j ∧ P.j < D) →
      3 * L.length ≤ D - lb := by
    intro L
    induction L with
    | nil => intro lb _ _; simp
    | cons P rest ih =>
      intro lb hpw hm
      rw [List.pairwise_cons] at hpw
      have hP := hm P (by simp)
      have hrest := ih P.j hpw.2 (fun Q hQ =>
        ⟨hpw.1 Q hQ, (hm Q (by simp [hQ])).2⟩)
      simp only [List.length_cons]
      omega
  have hres := haux ps1 0 hdisj (fun P hP => ⟨Nat.zero_le _, hlen3 P hP, (hmem_ps1 P hP).2.2⟩)
  simpa using hres

private theorem period2_count_bound {q : Nat} (l t D : Nat) (S0 : Word q)
    (ht : t + 2 ≤ l) (hS0 : S0.length = D) :
    (((interiorPatterns l t D S0).map CheckPattern.p).filter (fun p => decide (2 ≤ p))).length ≤ D := by
  calc (((interiorPatterns l t D S0).map CheckPattern.p).filter (fun p => decide (2 ≤ p))).length
      ≤ ((interiorPatterns l t D S0).map CheckPattern.p).length := List.length_filter_le _ _
    _ = (interiorPatterns l t D S0).length := List.length_map _
    _ ≤ (checkPatterns l t S0).length := List.length_filter_le _ _
    _ ≤ S0.length := checkPatterns_length_le_word_length l t S0 ht
    _ = D := hS0

/-- Periodic word of length `L` generated by repeating `base` (of length `s ≥ 1`). -/
def periodicWord {q : Nat} (L : Nat) (base : Word q) : Word q :=
  (repeatList (L / base.length + 1) base).take L

private theorem periodicWord_length {q : Nat} (L : Nat) (base : Word q) (hb : 1 ≤ base.length) :
    (periodicWord L base).length = L := by
  unfold periodicWord
  rw [List.length_take, repeatList_length]
  have hge : L ≤ (L / base.length + 1) * base.length := by
    have h1 := Nat.div_add_mod L base.length
    have h2 := Nat.mod_lt L (by omega : 0 < base.length)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (L / base.length) base.length]
    omega
  exact Nat.min_eq_left hge

private theorem eq_periodicWord_of_hasPeriod {q : Nat} (S0 : Word q) (s : Nat)
    (hs : 1 ≤ s) (hsle : s ≤ S0.length) (hper : HasPeriod S0 s) :
    S0 = periodicWord S0.length (S0.take s) := by
  have hblen : (S0.take s).length = s := by rw [List.length_take]; omega
  have hplen : (periodicWord S0.length (S0.take s)).length = S0.length :=
    periodicWord_length S0.length (S0.take s) (by omega)
  apply List.ext_getElem hplen.symm
  intro r hr1 hr2
  have hr_rep : r < (repeatList (S0.length / (S0.take s).length + 1) (S0.take s)).length := by
    rw [repeatList_length, hblen]
    have h1 := Nat.div_add_mod S0.length s
    have h2 := Nat.mod_lt S0.length (by omega : 0 < s)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (S0.length / s) s]
    omega
  simp only [periodicWord, List.getElem_take]
  rw [repeatList_getElem _ (S0.take s) (by omega) r hr_rep, List.getElem_take]
  -- S0[r] = S0[r % s] since HasPeriod S0 s
  have hdiv : r % s + (r / s) * s = r := by
    have := Nat.div_add_mod r s
    rw [Nat.mul_comm] at this
    omega
  have hper' := hasPeriod_add_mul S0 s hper (r / s) (r % s) (by omega)
  have hmin : min s S0.length = s := Nat.min_eq_left (by omega)
  simpa [hmin, hdiv] using hper'.symm

/-- Fixed `(S0, A)` count bound for Condition (C2) via `geomSum_decay`. -/
private theorem badC2_fixed_S0_A_bound {q l t n A : Nat} (u v S0 : Word q)
    (hq : 2 ≤ q) (ht : t + 2 ≤ l) (ht2 : 2 ≤ t)
    (hu : u.length = l) (hv : v.length = l)
    (hD : 4 * l + 2 ≤ D2 n) (hS0 : S0.length = D2 n) :
    let I0 := 2 * l + 1
    let mid0 := slice S0 I0 (D2 n - I0)
    let qs := interiorPatterns l t (D2 n) S0
    let M := n + 2 * l - mid0.length
    8 ^ (Nat.log2 n + 1) *
      ((allWords q n).filter (fun x =>
        (validKs M (qs.map CheckPattern.p)).any fun ks =>
          let M_word := expandMid S0 I0 mid0 (qs.zip ks)
          decide (A + M_word.length ≤ n + 2 * l ∧
            slice (u ++ x ++ v) A (A + M_word.length) = M_word))).length ≤
      q ^ (n + 6 * l + 2) := by
  intro I0 mid0 qs M
  have hmid0_len : mid0.length = D2 n - (4 * l + 2) := by
    dsimp only [mid0, I0]
    have := slice_length S0 (2 * l + 1) (D2 n - (2 * l + 1)) (by omega)
    omega
  have h1 := filter_any_length_le (allWords q n) (validKs M (qs.map CheckPattern.p))
    (fun ks x =>
      let M_word := expandMid S0 I0 mid0 (qs.zip ks)
      decide (A + M_word.length ≤ n + 2 * l ∧
        slice (u ++ x ++ v) A (A + M_word.length) = M_word))
  have hqs_bound : ∀ Q ∈ qs, I0 ≤ Q.i ∧ Q.i - I0 ≤ mid0.length ∧ Q.i + Q.p ≤ S0.length := by
    intro Q hQ
    simp only [qs, interiorPatterns, List.mem_filter, decide_eq_true_eq] at hQ
    have hQ_cp := (mem_checkPatterns_iff l t S0 Q).mp hQ.1
    have hLMin := hQ_cp.2.2.2.2.1
    unfold CheckPattern.len LMin at hLMin
    omega
  have hqs_p1 : ∀ p ∈ qs.map CheckPattern.p, 1 ≤ p := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨Q, hQ, rfl⟩
    simp only [qs, interiorPatterns, List.mem_filter] at hQ
    exact ((mem_checkPatterns_iff l t S0 Q).mp hQ.1).2.2.1
  have h2 : ((validKs M (qs.map CheckPattern.p)).map fun ks =>
      ((allWords q n).filter fun x =>
        let M_word := expandMid S0 I0 mid0 (qs.zip ks)
        decide (A + M_word.length ≤ n + 2 * l ∧
          slice (u ++ x ++ v) A (A + M_word.length) = M_word)).length).sum ≤
      ((validKs M (qs.map CheckPattern.p)).map fun ks =>
        q ^ (M - (List.zipWith (· * ·) ks (qs.map CheckPattern.p)).sum)).sum := by
    apply sum_map_le_sum_map
    intro ks _
    dsimp only
    let M_word := expandMid S0 I0 mid0 (qs.zip ks)
    by_cases hAM : A + M_word.length ≤ n + 2 * l
    · have hfilt_eq : ((allWords q n).filter fun x =>
          decide (A + M_word.length ≤ n + 2 * l ∧
            slice (u ++ x ++ v) A (A + M_word.length) = M_word)) =
          ((allWords q n).filter fun x =>
            decide (slice (u ++ x ++ v) A (A + M_word.length) = M_word)) := by
        congr 1; funext x; simp [hAM]
      rw [hfilt_eq]
      have hcnt := count_match_slice_le u v M_word (by omega) hu hv hAM
      have hMlen : M_word.length =
          mid0.length + (List.zipWith (· * ·) ks (qs.map CheckPattern.p)).sum := by
        have hlen := expandMid_length S0 I0 mid0 (qs.zip ks) (fun pk hpk =>
          hqs_bound pk.1 (List.of_mem_zip hpk).1)
        rw [hlen]
        congr 1
        have hsum_zip : ∀ (ps : List CheckPattern) (ks : List Nat),
            ((ps.zip ks).map (fun pk => pk.2 * pk.1.p)).sum =
            (List.zipWith (· * ·) ks (ps.map CheckPattern.p)).sum := by
          intro ps
          induction ps with
          | nil => intro ks; simp
          | cons Q rest ih =>
            intro ks
            cases ks with
            | nil => simp
            | cons k ks' => simp [ih ks']
        exact hsum_zip qs ks
      have hexp : n + 2 * l - M_word.length =
          M - (List.zipWith (· * ·) ks (qs.map CheckPattern.p)).sum := by
        dsimp only [M]; rw [hMlen]; omega
      rw [hexp] at hcnt
      exact hcnt
    · have hnil : ((allWords q n).filter fun x =>
          decide (A + M_word.length ≤ n + 2 * l ∧
            slice (u ++ x ++ v) A (A + M_word.length) = M_word)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x _; simp [hAM]
      rw [hnil]; simp
  by_cases hmid_le : mid0.length ≤ n + 2 * l
  · have hgeom := Nat.le_trans h1 (Nat.le_trans h2 (by rw [validKs_geomSum_eq q (qs.map CheckPattern.p) M hqs_p1]; exact Nat.le_refl _))
    have hdec := geomSum_decay (q := q) (M := M) (K := Nat.log2 n + 1) (qs.map CheckPattern.p) hq
      hqs_p1
      (by simpa [D2, qs] using period1_count_bound l t (D2 n) S0 ht ht2 hS0)
      (by simpa [D2, qs] using period2_count_bound l t (D2 n) S0 ht hS0)
    have hM_add : M + 12 * (Nat.log2 n + 1) ≤ n + 6 * l + 2 := by
      dsimp only [M]; unfold D2 at hmid0_len; omega
    calc 8 ^ (Nat.log2 n + 1) * _
        ≤ 8 ^ (Nat.log2 n + 1) * geomSum q M (qs.map CheckPattern.p) :=
          Nat.mul_le_mul_left _ hgeom
      _ ≤ q ^ (M + 12 * (Nat.log2 n + 1)) := hdec
      _ ≤ q ^ (n + 6 * l + 2) := Nat.pow_le_pow_right (by omega) hM_add
  · have hnil : ((allWords q n).filter (fun x =>
        (validKs M (qs.map CheckPattern.p)).any fun ks =>
          let M_word := expandMid S0 I0 mid0 (qs.zip ks)
          decide (A + M_word.length ≤ n + 2 * l ∧
            slice (u ++ x ++ v) A (A + M_word.length) = M_word))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x _
      simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
      intro ks _ hAM _
      have hlen := expandMid_length S0 I0 mid0 (qs.zip ks) (fun pk hpk =>
        hqs_bound pk.1 (List.of_mem_zip hpk).1)
      omega
    rw [hnil]; simp

/-- Condition (C2) violation count bound (Lemma 7, second half). -/
theorem badC2_count_bound {q l t n : Nat} (u v : Word q)
    (hq : 2 ≤ q) (ht : t + 2 ≤ l) (ht2 : 2 ≤ t)
    (hu : u.length = l) (hv : v.length = l)
    (hD : 5 * l ≤ D2 n) :
    8 ^ (Nat.log2 n + 1) *
      ((allWords q n).filter (fun x => !satisfiesC2B l t n u v x)).length ≤
      5 * l * q ^ (5 * l) * (n + 2 * l + 1) * q ^ (n + 6 * l + 2) := by
  have hD4 : 4 * l + 2 ≤ D2 n := by omega
  let candS0 : List (Word q) :=
    (List.range (5 * l)).flatMap fun s0 =>
      (allWords q (s0 + 1)).map fun base => periodicWord (D2 n) base
  have hcandS0_len : candS0.length ≤ 5 * l * q ^ (5 * l) := by
    dsimp only [candS0]
    rw [List.length_flatMap]
    have hle := sum_map_le_const (List.range (5 * l))
      (fun s0 => ((allWords q (s0 + 1)).map fun base => periodicWord (D2 n) base).length)
      (q ^ (5 * l)) (fun s0 hs0 => by
        rw [List.length_map, allWords_length]
        have := List.mem_range.mp hs0
        exact Nat.pow_le_pow_right (by omega) (by omega))
    simpa [List.length_range] using hle
  let predS0A : Word q → Nat → Word q → Bool := fun S0 A x =>
    let I0 := 2 * l + 1
    let mid0 := slice S0 I0 (D2 n - I0)
    let qs := interiorPatterns l t (D2 n) S0
    let M := n + 2 * l - mid0.length
    (validKs M (qs.map CheckPattern.p)).any fun ks =>
      let M_word := expandMid S0 I0 mid0 (qs.zip ks)
      decide (A + M_word.length ≤ n + 2 * l ∧
        slice (u ++ x ++ v) A (A + M_word.length) = M_word)
  have hmono : ((allWords q n).filter (fun x => !satisfiesC2B l t n u v x)).length ≤
      ((allWords q n).filter (fun x =>
        candS0.any fun S0 => (List.range (n + 2 * l + 1)).any fun A => predS0A S0 A x)).length := by
    apply filter_mono_length_le
    intro x hx_mem hbad
    have hx_len := (mem_allWords_iff x).mp hx_mem
    have hnotC2 : ¬ SatisfiesC2 l t n u v x := by
      intro hC2
      have := (satisfiesC2B_eq_true_iff l t n u v x).mpr hC2
      rw [this] at hbad; exact Bool.noConfusion hbad
    -- Extract witness s ∈ [1, 5*l] and a with a + D2 n ≤ z.length
    have hex : ∃ s, 1 ≤ s ∧ s ≤ 5 * l ∧ HasPeriodicSubstring (collapse l t (u ++ x ++ v)) s (D2 n) := by
      apply Classical.byContradiction
      intro hno
      apply hnotC2
      intro s hs1 hs5 hsub
      exact hno ⟨s, hs1, hs5, hsub⟩
    rcases hex with ⟨s, hs1, hs5, a, haD, hper⟩
    let w := u ++ x ++ v
    have hw_len : w.length = n + 2 * l := by
      dsimp only [w]; simp only [List.length_append, hu, hv, hx_len]; omega
    let z := collapse l t w
    let S0 := slice z a (a + D2 n)
    have hS0_len : S0.length = D2 n := by
      dsimp only [S0]; have := slice_length z a (a + D2 n) haD; omega
    have hS0_cand : S0 ∈ candS0 := by
      simp only [candS0, List.mem_flatMap, List.mem_map, List.mem_range]
      refine ⟨s - 1, by omega, S0.take s, ?_, ?_⟩
      · exact (mem_allWords_iff _).mpr (by rw [List.length_take]; omega)
      · have heq := eq_periodicWord_of_hasPeriod S0 s hs1 (by omega) hper
        rw [hS0_len] at heq
        exact heq.symm
    rcases expand_contains_expandMid l t (D2 n) a w ht haD hD4 with ⟨A, ks, hks_len, hAM, hslice⟩
    let I0 := 2 * l + 1
    let mid0 := slice S0 I0 (D2 n - I0)
    let qs := interiorPatterns l t (D2 n) S0
    let M := n + 2 * l - mid0.length
    have hMlen : (expandMid S0 I0 mid0 (qs.zip ks)).length =
        mid0.length + (List.zipWith (· * ·) ks (qs.map CheckPattern.p)).sum := by
      have hqs_b : ∀ Q ∈ qs, I0 ≤ Q.i ∧ Q.i - I0 ≤ mid0.length ∧ Q.i + Q.p ≤ S0.length := by
        intro Q hQ
        simp only [qs, interiorPatterns, List.mem_filter, decide_eq_true_eq] at hQ
        have hQ_cp := (mem_checkPatterns_iff l t S0 Q).mp hQ.1
        have hLMin := hQ_cp.2.2.2.2.1
        unfold CheckPattern.len LMin at hLMin
        have hm_len : mid0.length = D2 n - (4 * l + 2) := by
          dsimp only [mid0, I0]
          have := slice_length S0 (2 * l + 1) (D2 n - (2 * l + 1)) (by omega); omega
        omega
      rw [expandMid_length S0 I0 mid0 (qs.zip ks) (fun pk hpk => hqs_b pk.1 (List.of_mem_zip hpk).1)]
      congr 1
      clear hqs_b hslice hAM hks_len
      induction qs generalizing ks with
      | nil => simp
      | cons Q rest ih =>
        cases ks with
        | nil => simp
        | cons k ks' => simp [ih ks']
    have hks_mem : ks ∈ validKs M (qs.map CheckPattern.p) := by
      apply mem_validKs
      · intro p hp
        rcases List.mem_map.mp hp with ⟨Q, hQ, rfl⟩
        simp only [qs, interiorPatterns, List.mem_filter] at hQ
        exact ((mem_checkPatterns_iff l t S0 Q).mp hQ.1).2.2.1
      · rw [List.length_map]; exact hks_len
      · dsimp only [M, S0, mid0, qs, z, I0] at hMlen hAM ⊢; omega
    simp only [List.any_eq_true, List.mem_range]
    refine ⟨S0, hS0_cand, A, by omega, ?_⟩
    simp only [predS0A, List.any_eq_true, decide_eq_true_eq]
    exact ⟨ks, hks_mem, by dsimp only [S0, mid0, qs, z, I0] at hAM ⊢; omega, hslice⟩
  have hunion1 := filter_any_length_le (allWords q n) candS0
    (fun S0 x => (List.range (n + 2 * l + 1)).any fun A => predS0A S0 A x)
  have hstep1 := Nat.mul_le_mul_left (8 ^ (Nat.log2 n + 1)) (Nat.le_trans hmono hunion1)
  rw [sum_mul_const_left] at hstep1
  refine Nat.le_trans hstep1 ?_
  have hS0_each : ∀ S0 ∈ candS0,
      8 ^ (Nat.log2 n + 1) *
        ((allWords q n).filter (fun x =>
          (List.range (n + 2 * l + 1)).any fun A => predS0A S0 A x)).length ≤
      (n + 2 * l + 1) * q ^ (n + 6 * l + 2) := by
    intro S0 hS0_mem
    simp only [candS0, List.mem_flatMap, List.mem_map, List.mem_range] at hS0_mem
    rcases hS0_mem with ⟨s0, hs0, base, hbase_mem, rfl⟩
    have hS0_len : (periodicWord (D2 n) base).length = D2 n :=
      periodicWord_length (D2 n) base (by have := (mem_allWords_iff base).mp hbase_mem; omega)
    have hunion2 := filter_any_length_le (allWords q n) (List.range (n + 2 * l + 1))
      (fun A x => predS0A (periodicWord (D2 n) base) A x)
    have hm := Nat.mul_le_mul_left (8 ^ (Nat.log2 n + 1)) hunion2
    rw [sum_mul_const_left] at hm
    refine Nat.le_trans hm ?_
    have hA := sum_map_le_const (List.range (n + 2 * l + 1))
      (fun A => 8 ^ (Nat.log2 n + 1) *
        ((allWords q n).filter (fun x => predS0A (periodicWord (D2 n) base) A x)).length)
      (q ^ (n + 6 * l + 2))
      (fun A _ => badC2_fixed_S0_A_bound u v (periodicWord (D2 n) base) hq ht ht2 hu hv hD4 hS0_len)
    simpa [List.length_range] using hA
  have htot := sum_map_le_const candS0
    (fun S0 => 8 ^ (Nat.log2 n + 1) *
      ((allWords q n).filter (fun x =>
        (List.range (n + 2 * l + 1)).any fun A => predS0A S0 A x)).length)
    ((n + 2 * l + 1) * q ^ (n + 6 * l + 2))
    hS0_each
  calc _ ≤ candS0.length * ((n + 2 * l + 1) * q ^ (n + 6 * l + 2)) := htot
    _ ≤ (5 * l * q ^ (5 * l)) * ((n + 2 * l + 1) * q ^ (n + 6 * l + 2)) :=
        Nat.mul_le_mul_right _ hcandS0_len
    _ = 5 * l * q ^ (5 * l) * (n + 2 * l + 1) * q ^ (n + 6 * l + 2) := by ac_rfl

/-- Direct strong-induction proof of `n < 2 ^ (Nat.log2 n + 1)`. -/
theorem lt_two_pow_log2_succ : ∀ n : Nat, n < 2 ^ (Nat.log2 n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 2
    · have : 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.one_le_pow _ _ (by decide)
      cases n with
      | zero => decide
      | succ m =>
        have hm : m = 0 := by omega
        subst hm; decide
    · rw [Nat.log2_def]
      have hge : 2 ≤ n := by omega
      simp only [hge, ↓reduceIte]
      have hsub := ih (n / 2) (Nat.div_lt_self (by omega) (by decide))
      rw [Nat.pow_succ]
      omega

/-- Lemma 7: For fixed `q ≥ 2`, `l ≥ t + 2`, `t ≥ 2`, there exists `N_good` such that
    for all `n ≥ N_good` and any boundary strings `u, v` of length `l`,
    `4 * (goodWords q l t n u v).length ≥ 3 * q ^ n`. -/
theorem goodWords_card_ge (q l t : Nat) (hq : 2 ≤ q) (ht : t + 2 ≤ l) (ht2 : 2 ≤ t) :
    ∃ N_good : Nat, ∀ n ≥ N_good, ∀ (u v : Word q), u.length = l → v.length = l →
      3 * q ^ n ≤ 4 * (goodWords q l t n u v).length := by
  let C1 := (LRead.d0 t + 1) * (2 * l + 2) * q ^ (2 * l + LRead.d0 t)
  let C2 := 5 * l * (2 * l + 2) * q ^ (11 * l + 2)
  let N_good := max (2 ^ (5 * l)) (8 * (C1 + C2) + 1)
  refine ⟨N_good, fun n hn u v hu hv => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hlog_ge : 5 * l ≤ Nat.log2 n + 1 := by
    have hlt := lt_two_pow_log2_succ n
    have hpow : 2 ^ (5 * l) ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    apply Classical.byContradiction
    intro hlt'
    have hle : Nat.log2 n + 1 ≤ 5 * l := by omega
    have : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (5 * l) := Nat.pow_le_pow_right (by decide) hle
    omega
  have hD5 : 5 * l ≤ D2 n := by unfold D2; omega
  have hn3_lt : n ^ 3 ≤ 8 ^ (Nat.log2 n + 1) := by
    have hlt := lt_two_pow_log2_succ n
    have h8 : 8 ^ (Nat.log2 n + 1) = (2 ^ (Nat.log2 n + 1)) ^ 3 := by
      have : (8 : Nat) = 2 ^ 3 := rfl
      rw [this, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    rw [h8]
    exact Nat.pow_le_pow_left (Nat.le_of_lt hlt) 3
  -- Bound badC1: 8 * badC1 ≤ q ^ n
  let bad1 := ((allWords q n).filter (fun x => !satisfiesC1B t n u v x)).length
  let bad2 := ((allWords q n).filter (fun x => !satisfiesC2B l t n u v x)).length
  have hbad1_raw := badC1_count_bound (q := q) (l := l) (t := t) (n := n) u v hq hu hv
    (by unfold D1 LRead.d0; omega)
  have hqD1_ge : n ^ 3 ≤ q ^ (D1 n) := by
    unfold D1
    calc n ^ 3 ≤ 8 ^ (Nat.log2 n + 1) := hn3_lt
      _ = 2 ^ (3 * (Nat.log2 n + 1)) := by
          have : (8 : Nat) = 2 ^ 3 := rfl
          rw [this, ← Nat.pow_mul]
      _ ≤ q ^ (3 * (Nat.log2 n + 1)) := Nat.pow_le_pow_left hq _
  have hn2l : n + 2 * l + 1 ≤ (2 * l + 2) * n := by
    have : (2 * l + 2) * n = n + (2 * l + 1) * n := by
      have h : 2 * l + 2 = 1 + (2 * l + 1) := by omega
      rw [h, Nat.add_mul, Nat.one_mul]
    have : 2 * l + 1 ≤ (2 * l + 1) * n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hbad1 : 8 * bad1 ≤ q ^ n := by
    have h1 : n ^ 3 * bad1 ≤ C1 * n * q ^ n := by
      calc n ^ 3 * bad1
          ≤ bad1 * q ^ (D1 n) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hqD1_ge
        _ ≤ (LRead.d0 t + 1) * (n + 2 * l + 1) * q ^ (n + 2 * l + LRead.d0 t) := hbad1_raw
        _ ≤ (LRead.d0 t + 1) * ((2 * l + 2) * n) * q ^ (n + 2 * l + LRead.d0 t) := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left _ hn2l
        _ = C1 * n * q ^ n := by
            dsimp only [C1]
            have hpow : q ^ (n + 2 * l + LRead.d0 t) = q ^ n * q ^ (2 * l + LRead.d0 t) := by
              rw [Nat.add_assoc, Nat.pow_add]
            rw [hpow]; ac_rfl
    have hC1n : 8 * C1 ≤ n ^ 2 := by
      have hge : 8 * C1 ≤ n := by
        have : 8 * (C1 + C2) + 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
        omega
      calc 8 * C1 ≤ n := hge
        _ = n * 1 := (Nat.mul_one n).symm
        _ ≤ n * n := Nat.mul_le_mul_left n hn1
        _ = n ^ 2 := by rw [Nat.pow_two]
    have hmul : n ^ 3 * (8 * bad1) ≤ n ^ 3 * q ^ n := by
      calc n ^ 3 * (8 * bad1) = 8 * (n ^ 3 * bad1) := by ac_rfl
        _ ≤ 8 * (C1 * n * q ^ n) := Nat.mul_le_mul_left 8 h1
        _ = (8 * C1) * n * q ^ n := by ac_rfl
        _ ≤ n ^ 2 * n * q ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC1n)
        _ = n ^ 3 * q ^ n := by
            have : n ^ 3 = n ^ 2 * n := by rw [Nat.pow_succ]
            rw [this]
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < n))
  -- Bound badC2: 8 * bad2 ≤ q ^ n
  have hbad2_raw := badC2_count_bound (q := q) (l := l) (t := t) (n := n) u v hq ht ht2 hu hv hD5
  have hbad2 : 8 * bad2 ≤ q ^ n := by
    have h1 : n ^ 3 * bad2 ≤ C2 * n * q ^ n := by
      calc n ^ 3 * bad2
          ≤ 8 ^ (Nat.log2 n + 1) * bad2 := Nat.mul_le_mul_right _ hn3_lt
        _ ≤ 5 * l * q ^ (5 * l) * (n + 2 * l + 1) * q ^ (n + 6 * l + 2) := hbad2_raw
        _ ≤ 5 * l * q ^ (5 * l) * ((2 * l + 2) * n) * q ^ (n + 6 * l + 2) := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left _ hn2l
        _ = C2 * n * q ^ n := by
            dsimp only [C2]
            have hpow : q ^ (5 * l) * q ^ (n + 6 * l + 2) = q ^ (11 * l + 2) * q ^ n := by
              rw [← Nat.pow_add, ← Nat.pow_add]
              congr 1; omega
            calc 5 * l * q ^ (5 * l) * ((2 * l + 2) * n) * q ^ (n + 6 * l + 2)
                = 5 * l * (2 * l + 2) * n * (q ^ (5 * l) * q ^ (n + 6 * l + 2)) := by ac_rfl
              _ = 5 * l * (2 * l + 2) * n * (q ^ (11 * l + 2) * q ^ n) := by rw [hpow]
              _ = 5 * l * (2 * l + 2) * q ^ (11 * l + 2) * n * q ^ n := by ac_rfl
    have hC2n : 8 * C2 ≤ n ^ 2 := by
      have hge : 8 * C2 ≤ n := by
        have : 8 * (C1 + C2) + 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
        omega
      calc 8 * C2 ≤ n := hge
        _ = n * 1 := (Nat.mul_one n).symm
        _ ≤ n * n := Nat.mul_le_mul_left n hn1
        _ = n ^ 2 := by rw [Nat.pow_two]
    have hmul : n ^ 3 * (8 * bad2) ≤ n ^ 3 * q ^ n := by
      calc n ^ 3 * (8 * bad2) = 8 * (n ^ 3 * bad2) := by ac_rfl
        _ ≤ 8 * (C2 * n * q ^ n) := Nat.mul_le_mul_left 8 h1
        _ = (8 * C2) * n * q ^ n := by ac_rfl
        _ ≤ n ^ 2 * n * q ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC2n)
        _ = n ^ 3 * q ^ n := by
            have : n ^ 3 = n ^ 2 * n := by rw [Nat.pow_succ]
            rw [this]
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega : 0 < n))
  -- Combine: goodWords + bad ≤ q^n, bad ≤ bad1 + bad2
  have hcomp := filter_compl_length_add (allWords q n)
    (fun x => satisfiesC1B t n u v x && satisfiesC2B l t n u v x)
  rw [allWords_length] at hcomp
  have hbad_le : ((allWords q n).filter (fun x => !(satisfiesC1B t n u v x && satisfiesC2B l t n u v x))).length ≤
      bad1 + bad2 := by
    have hnot : (fun x => !(satisfiesC1B t n u v x && satisfiesC2B l t n u v x)) =
        (fun x => !satisfiesC1B t n u v x || !satisfiesC2B l t n u v x) := by
      funext x; simp [Bool.not_and]
    rw [hnot]
    exact filter_or_length_le (allWords q n) (fun x => !satisfiesC1B t n u v x)
      (fun x => !satisfiesC2B l t n u v x)
  have hgood_eq : goodWords q l t n u v =
      (allWords q n).filter (fun x => satisfiesC1B t n u v x && satisfiesC2B l t n u v x) := by
    unfold goodWords
    have hgen : ∀ (L : List (Word q)), (∀ x ∈ L, x.length = n) →
        L.filter (fun x => decide (IsGoodWord l t n u v x)) =
        L.filter (fun x => satisfiesC1B t n u v x && satisfiesC2B l t n u v x) := by
      intro L hL
      induction L with
      | nil => rfl
      | cons x xs ih =>
        have hxlen : x.length = n := hL x (by simp)
        have hcond : decide (IsGoodWord l t n u v x) =
            (satisfiesC1B t n u v x && satisfiesC2B l t n u v x) := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Bool.and_eq_true, satisfiesC1B_eq_true_iff,
            satisfiesC2B_eq_true_iff, IsGoodWord, hxlen, true_and]
        simp only [List.filter_cons, hcond, ih (fun y hy => hL y (by simp [hy]))]
    exact hgen (allWords q n) (fun x hx => (mem_allWords_iff x).mp hx)
  rw [hgood_eq]
  omega

end LRead
