import BWTEditBound.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Basic

/-!
# Section 1: Reduction to inserted rows

Formalizes the setup `T = U ++ a`, `T' = U ++ b` with `X ≤ V`, the domain
`dom = { d | 1 ≤ d < m }`, keys `k_d = s_d X`, slots `l_d`, mismatches, old runs `R`,
properties (1.0), (1a), (1b), color links, slot links, counting inequalities (1) and (1'),
degree-2 endpoint bounds, and the basic equation (2).
-/

namespace BWTEditBound

/-! ## General list & adjacent-pair helpers -/

/-- Consecutive pairs of a list. -/
def adjPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: adjPairs (b :: t)

lemma adjPairs_length {α : Type*} : ∀ l : List α, (adjPairs l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: t => by
    simp only [adjPairs, List.length_cons]
    have := adjPairs_length (b :: t)
    simp only [List.length_cons] at this
    omega

lemma mem_adjPairs_mem_left {α : Type*} :
    ∀ {l : List α} {p : α × α}, p ∈ adjPairs l → p.1 ∈ l
  | [], _, h => by simp [adjPairs] at h
  | [_], _, h => by simp [adjPairs] at h
  | a :: b :: t, p, h => by
    simp only [adjPairs, List.mem_cons] at h
    rcases h with rfl | ht
    · simp
    · exact List.mem_cons_of_mem a (mem_adjPairs_mem_left ht)

lemma mem_adjPairs_mem_right {α : Type*} :
    ∀ {l : List α} {p : α × α}, p ∈ adjPairs l → p.2 ∈ l
  | [], _, h => by simp [adjPairs] at h
  | [_], _, h => by simp [adjPairs] at h
  | a :: b :: t, p, h => by
    simp only [adjPairs, List.mem_cons] at h
    rcases h with rfl | ht
    · simp
    · exact List.mem_cons_of_mem a (mem_adjPairs_mem_right ht)

lemma mem_adjPairs_rel {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {p : α × α}, p ∈ adjPairs l → R p.1 p.2
  | [], _, _, h => by simp [adjPairs] at h
  | [_], _, _, h => by simp [adjPairs] at h
  | a :: b :: t, hp, p, h => by
    rw [List.pairwise_cons] at hp
    simp only [adjPairs, List.mem_cons] at h
    rcases h with rfl | ht
    · exact hp.1 b (by simp)
    · exact mem_adjPairs_rel hp.2 ht

lemma adjPairs_nodup {α : Type*} :
    ∀ {l : List α}, l.Nodup → (adjPairs l).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_nil
  | a :: b :: t, hn => by
    rw [List.nodup_cons] at hn
    simp only [adjPairs, List.nodup_cons]
    refine ⟨fun h => hn.1 (mem_adjPairs_mem_left h), adjPairs_nodup hn.2⟩

lemma mem_adjPairs_iff_split {α : Type*} {l : List α} {a b : α} :
    (a, b) ∈ adjPairs l ↔ ∃ u v, l = u ++ a :: b :: v := by
  induction l with
  | nil => simp [adjPairs]
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [adjPairs, List.not_mem_nil, false_iff, not_exists]
      intro u v h
      cases u <;> simp at h
    | cons y s =>
      simp only [adjPairs, List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨u, v, huv⟩)
        · exact ⟨[], s, rfl⟩
        · exact ⟨x :: u, v, by simp [huv]⟩
      · rintro ⟨u, v, huv⟩
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at huv
          left; exact ⟨huv.1.symm, huv.2.1.symm⟩
        | cons z u' =>
          simp only [List.cons_append, List.cons.injEq] at huv
          right; exact ⟨u', v, huv.2⟩

lemma adjPairs_filter_of_mem {α : Type*} (p : α → Bool) {l : List α} {a b : α}
    (h : (a, b) ∈ adjPairs l) (ha : p a = true) (hb : p b = true) :
    (a, b) ∈ adjPairs (l.filter p) := by
  rcases mem_adjPairs_iff_split.mp h with ⟨u, v, rfl⟩
  rw [mem_adjPairs_iff_split]
  refine ⟨u.filter p, v.filter p, ?_⟩
  simp [List.filter_append, ha, hb]

lemma adjPairs_fst_inj {α : Type*} {l : List α} (hn : l.Nodup) {a b₁ b₂ : α}
    (h₁ : (a, b₁) ∈ adjPairs l) (h₂ : (a, b₂) ∈ adjPairs l) : b₁ = b₂ := by
  induction l with
  | nil => simp [adjPairs] at h₁
  | cons x t ih =>
    cases t with
    | nil => simp [adjPairs] at h₁
    | cons y s =>
      rw [List.nodup_cons] at hn
      simp only [adjPairs, List.mem_cons, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨hax, rfl⟩ | h₂
      · rfl
      · exact absurd (mem_adjPairs_mem_left h₂) hn.1
      · subst hax; exact absurd (mem_adjPairs_mem_left h₁) hn.1
      · exact ih hn.2 h₁ h₂

lemma adjPairs_snd_inj {α : Type*} {l : List α} (hn : l.Nodup) {a₁ a₂ b : α}
    (h₁ : (a₁, b) ∈ adjPairs l) (h₂ : (a₂, b) ∈ adjPairs l) : a₁ = a₂ := by
  induction l with
  | nil => simp [adjPairs] at h₁
  | cons x t ih =>
    cases t with
    | nil => simp [adjPairs] at h₁
    | cons y s =>
      rw [List.nodup_cons] at hn
      simp only [adjPairs, List.mem_cons, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨rfl, hby⟩ | h₂
      · rfl
      · exfalso
        have hmem : b ∈ s := by
          cases s with
          | nil => simp [adjPairs] at h₂
          | cons z s' =>
            simp only [adjPairs, List.mem_cons, Prod.mk.injEq] at h₂
            rcases h₂ with ⟨_, rfl⟩ | h₂
            · exact List.mem_cons_self
            · exact mem_adjPairs_mem_right h₂
        exact (List.nodup_cons.mp hn.2).1 hmem
      · exfalso
        have hmem : b ∈ s := by
          cases s with
          | nil => simp [adjPairs] at h₁
          | cons z s' =>
            simp only [adjPairs, List.mem_cons, Prod.mk.injEq] at h₁
            rcases h₁ with ⟨_, hbz⟩ | h₁
            · rw [← hbz]; exact List.mem_cons_self
            · exact mem_adjPairs_mem_right h₁
        rw [hby] at hmem; exact (List.nodup_cons.mp hn.2).1 hmem
      · exact ih hn.2 h₁ h₂

lemma numSwitches_map_eq_adjPairs_count {α β : Type*} [DecidableEq β]
    (f : α → β) : ∀ l : List α,
    numSwitches (l.map f) = ((adjPairs l).filter (fun p => decide (f p.1 ≠ f p.2))).length
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp only [List.map_cons, numSwitches, adjPairs, List.filter_cons]
    have ih := numSwitches_map_eq_adjPairs_count f (b :: t)
    simp only [List.map_cons] at ih
    by_cases h : f a = f b
    · simp [h, ih]
    · simp [h, ih]; omega

lemma adjPairs_fst_card_le_one {α : Type*} [DecidableEq α] {l : List α} (hn : l.Nodup)
    (P : α × α → Prop) [DecidablePred P] (a : α) :
    ((adjPairs l).toFinset.filter (fun p => P p ∧ p.1 = a)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro p hp q hq
  simp only [Finset.mem_filter, List.mem_toFinset] at hp hq
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  dsimp only at hp hq
  have h1 : p1 = q1 := hp.2.2.trans hq.2.2.symm
  subst h1
  exact Prod.ext rfl (adjPairs_fst_inj hn hp.1 hq.1)

lemma adjPairs_snd_card_le_one {α : Type*} [DecidableEq α] {l : List α} (hn : l.Nodup)
    (P : α × α → Prop) [DecidablePred P] (b : α) :
    ((adjPairs l).toFinset.filter (fun p => P p ∧ p.2 = b)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro p hp q hq
  simp only [Finset.mem_filter, List.mem_toFinset] at hp hq
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  dsimp only at hp hq
  have h2 : p2 = q2 := hp.2.2.trans hq.2.2.symm
  subst h2
  exact Prod.ext (adjPairs_snd_inj hn hp.1 hq.1) rfl

lemma adjPairs_endpoint_card_le_two {α : Type*} [DecidableEq α] {l : List α} (hn : l.Nodup)
    (P : α × α → Prop) [DecidablePred P] (x : α) :
    ((adjPairs l).toFinset.filter (fun p => P p ∧ (p.1 = x ∨ p.2 = x))).card ≤ 2 := by
  have hsub : (adjPairs l).toFinset.filter (fun p => P p ∧ (p.1 = x ∨ p.2 = x)) ⊆
      (adjPairs l).toFinset.filter (fun p => P p ∧ p.1 = x) ∪
      (adjPairs l).toFinset.filter (fun p => P p ∧ p.2 = x) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
    rcases hp.2.2 with h1 | h2
    · left; exact ⟨hp.1, hp.2.1, h1⟩
    · right; exact ⟨hp.1, hp.2.1, h2⟩
  calc _ ≤ ((adjPairs l).toFinset.filter (fun p => P p ∧ p.1 = x) ∪
            (adjPairs l).toFinset.filter (fun p => P p ∧ p.2 = x)).card := Finset.card_le_card hsub
    _ ≤ ((adjPairs l).toFinset.filter (fun p => P p ∧ p.1 = x)).card +
        ((adjPairs l).toFinset.filter (fun p => P p ∧ p.2 = x)).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (adjPairs_fst_card_le_one hn P x) (adjPairs_snd_card_le_one hn P x)
    _ = 2 := rfl

lemma adjPairs_interiors_disjoint {l : List ℕ} (hs : l.Pairwise (· < ·))
    {d₁ e₁ d₂ e₂ : ℕ} (h₁ : (d₁, e₁) ∈ adjPairs l) (h₂ : (d₂, e₂) ∈ adjPairs l)
    (hne : (d₁, e₁) ≠ (d₂, e₂)) :
    e₁ ≤ d₂ ∨ e₂ ≤ d₁ := by
  induction l with
  | nil => simp [adjPairs] at h₁
  | cons x t ih =>
    cases t with
    | nil => simp [adjPairs] at h₁
    | cons y s =>
      rw [List.pairwise_cons] at hs
      simp only [adjPairs, List.mem_cons, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨rfl, rfl⟩ | h₂
      · exact absurd rfl hne
      · left
        have hm := mem_adjPairs_mem_left h₂
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hms
        · exact le_refl _
        · exact le_of_lt ((List.pairwise_cons.mp hs.2).1 d₂ hms)
      · right
        have hm := mem_adjPairs_mem_left h₁
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hms
        · exact le_refl _
        · exact le_of_lt ((List.pairwise_cons.mp hs.2).1 d₁ hms)
      · exact ih hs.2 h₁ h₂

lemma adjPairs_endpoint_card_le_two_biUnion {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (L : ι → List α) (hnd : ∀ i ∈ I, (L i).Nodup)
    (P : α × α → Prop) [DecidablePred P] (x : α)
    (huniq : ∀ i ∈ I, ∀ j ∈ I, x ∈ L i → x ∈ L j → i = j) :
    ((I.biUnion (fun i => (adjPairs (L i)).toFinset)).filter
      (fun p => P p ∧ (p.1 = x ∨ p.2 = x))).card ≤ 2 := by
  by_cases hex : ∃ i ∈ I, x ∈ L i
  · rcases hex with ⟨i₀, hi₀, hx₀⟩
    have hsub : (I.biUnion (fun i => (adjPairs (L i)).toFinset)).filter
        (fun p => P p ∧ (p.1 = x ∨ p.2 = x)) ⊆
        (adjPairs (L i₀)).toFinset.filter (fun p => P p ∧ (p.1 = x ∨ p.2 = x)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset] at hp ⊢
      rcases hp.1 with ⟨j, hj, hpj⟩
      have hxj : x ∈ L j := by
        rcases hp.2.2 with h1 | h2
        · rw [← h1]; exact mem_adjPairs_mem_left hpj
        · rw [← h2]; exact mem_adjPairs_mem_right hpj
      have hjeq : j = i₀ := huniq j hj i₀ hi₀ hxj hx₀
      subst hjeq
      exact ⟨hpj, hp.2⟩
    exact le_trans (Finset.card_le_card hsub) (adjPairs_endpoint_card_le_two (hnd i₀ hi₀) P x)
  · push Not at hex
    have hempty : (I.biUnion (fun i => (adjPairs (L i)).toFinset)).filter
        (fun p => P p ∧ (p.1 = x ∨ p.2 = x)) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset, Finset.notMem_empty,
        iff_false]
      rintro ⟨⟨j, hj, hpj⟩, _, h1 | h2⟩
      · exact hex j hj (h1 ▸ mem_adjPairs_mem_left hpj)
      · exact hex j hj (h2 ▸ mem_adjPairs_mem_right hpj)
    rw [hempty, Finset.card_empty]; exact Nat.zero_le 2

/-- Given lists of inserted blocks `bs` and elements `xs` of the same length,
    produce `b₀ ++ [x₀] ++ b₁ ++ [x₁] ++ ...`. -/
def spliceBlocks {α : Type*} : List (List α) → List α → List α
  | b :: bs, x :: xs => b ++ [x] ++ spliceBlocks bs xs
  | _, _ => []

lemma numSwitches_spliceBlocks_le {α : Type*} [DecidableEq α] :
    ∀ (pre : List α) (bs : List (List α)) (xs : List α),
      bs.length = xs.length →
      numSwitches (pre ++ spliceBlocks bs xs) ≤
        numSwitches (pre ++ xs) +
          (List.zipWith (fun b x => if ∀ c ∈ b, c = x then 0 else numSwitches b + 2) bs xs).sum
  | pre, [], [], _ => by simp [spliceBlocks]
  | pre, b :: bs, x :: xs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [spliceBlocks, List.zipWith_cons_cons, List.sum_cons]
    have hpre : pre ++ (b ++ [x] ++ spliceBlocks bs xs) =
        (pre ++ b ++ [x]) ++ spliceBlocks bs xs := by simp [List.append_assoc]
    rw [hpre]
    have ih := numSwitches_spliceBlocks_le (pre ++ b ++ [x]) bs xs hlen
    have hstep : numSwitches (pre ++ b ++ [x] ++ xs) ≤
        numSwitches (pre ++ x :: xs) +
          (if ∀ c ∈ b, c = x then 0 else numSwitches b + 2) := by
      have h1 : pre ++ b ++ [x] ++ xs = pre ++ b ++ x :: xs := by simp [List.append_assoc]
      rw [h1]
      by_cases hall : ∀ c ∈ b, c = x
      · rw [ite_eq_left hall, Nat.add_zero]
        exact le_of_eq (numSwitches_insert_same_color pre b x xs hall)
      · simp only [hall, ite_false]
        have hnb : b ≠ [] := by
          intro he; subst he; exact hall (fun c hc => by simp at hc)
        have hb := numSwitches_insert_block_le pre b x xs
        simp only [hnb, ite_false] at hb
        exact hb
    have hassoc : pre ++ b ++ [x] ++ xs = (pre ++ b ++ [x]) ++ xs := by simp [List.append_assoc]
    rw [← hassoc] at ih
    omega

lemma filterMap_eq_map_of_forall_eq_some {α β : Type*} {l : List α} {f : α → Option β} {g : α → β}
    (h : ∀ x ∈ l, f x = some (g x)) : l.filterMap f = l.map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap_cons, List.map_cons, h a (by simp)]
    exact congrArg (g a :: ·) (ih (fun x hx => h x (by simp [hx])))

lemma bwt_eq_map_getLastD {α : Type*} [LinearOrder α] {T : List α} (hT : 0 < T.length)
    (dflt : α) :
    bwt T = (sortedRotations T).map (fun w => w.getLastD dflt) := by
  unfold bwt
  apply filterMap_eq_map_of_forall_eq_some
  intro w hw
  have hm : w ∈ rotations T := (sortedRotations_perm T).subset hw
  simp only [rotations, List.mem_map, List.mem_range] at hm
  rcases hm with ⟨i, _, rfl⟩
  have hne : T.rotate i ≠ [] := by
    intro h; have := congrArg List.length h; rw [length_rotate_eq] at this; exact absurd this (Nat.ne_of_gt hT)
  have aux : ∀ (l : List α) (hl : l ≠ []), l.getLast? = some (l.getLastD dflt) := by
    intro l hl; cases l with
    | nil => exact absurd rfl hl
    | cons a t => rw [List.getLastD, List.getLast?_eq_some_getLast (List.cons_ne_nil a t)]
  exact aux _ hne

lemma list_le_of_repeatInf_le_eq_len {α : Type*} [LinearOrder α] {x y : List α}
    (hx : 0 < x.length) (hy : 0 < y.length) (hlen : x.length = y.length)
    (h : repeatInf x hx ≤ repeatInf y hy) : x ≤ y :=
  (repeatInf_le_iff hx hy hlen).mp h

lemma repeatInf_le_of_list_le_eq_len {α : Type*} [LinearOrder α] {x y : List α}
    (hx : 0 < x.length) (hy : 0 < y.length) (hlen : x.length = y.length)
    (h : x ≤ y) : repeatInf x hx ≤ repeatInf y hy :=
  (repeatInf_le_iff hx hy hlen).mpr h

/-! ## The Setup structure -/

/-- Canonical reduced setup from Section 1: `T = U ++ a`, `T' = U ++ b`, `m = |U| ≥ 1`,
    `a.length ≤ 1`, `b.length ≤ 1`, `X ≤ V`. -/
structure Setup (α : Type*) [LinearOrder α] where
  U : List α
  a : List α
  b : List α
  hm : 1 ≤ U.length
  ha : a.length ≤ 1
  hb : b.length ≤ 1
  hXV : repeatInf (b ++ U) (by simp; omega) ≤ repeatInf (a ++ U) (by simp; omega)

namespace Setup

variable {α : Type*} [LinearOrder α] (S : Setup α)

/-- `m = |U|`. -/
def m : ℕ := S.U.length

/-- `n = |T| = |U ++ a|`. -/
def n : ℕ := (S.U ++ S.a).length

lemma m_pos : 0 < S.m := S.hm
lemma m_le_n : S.m ≤ S.n := by simp [m, n]
lemma n_pos : 0 < S.n := lt_of_lt_of_le S.m_pos S.m_le_n

lemma h_aU_pos : 0 < (S.a ++ S.U).length := by simp; have := S.hm; omega
lemma h_bU_pos : 0 < (S.b ++ S.U).length := by simp; have := S.hm; omega

/-- `V = (a ++ U)^∞`. -/
def V : ωWord α := repeatInf (S.a ++ S.U) S.h_aU_pos

/-- `X = (b ++ U)^∞`. -/
def X : ωWord α := repeatInf (S.b ++ S.U) S.h_bU_pos

lemma X_le_V : S.X ≤ S.V := S.hXV

/-- Domain `[1, m)`. -/
def dom : Finset ℕ := Finset.Ico 1 S.m

lemma mem_dom_iff {d : ℕ} : d ∈ S.dom ↔ 1 ≤ d ∧ d < S.m := by simp [dom]

lemma dom_lt_n {d : ℕ} (hd : d ∈ S.dom) : d < S.n :=
  lt_of_lt_of_le (S.mem_dom_iff.mp hd).2 S.m_le_n

/-- Suffix `s_d` of `U` of length `d` (for `d ≤ m`). -/
def s (d : ℕ) : List α := S.U.drop (S.m - d)

lemma s_length {d : ℕ} (hd : d ≤ S.m) : (S.s d).length = d := by
  unfold m at hd
  simp only [s, List.length_drop, m]; omega

lemma s_append_eq_U (d : ℕ) : S.U.take (S.m - d) ++ S.s d = S.U :=
  List.take_append_drop (S.m - d) S.U

lemma s_suffix_of_le {d e : ℕ} (hde : d ≤ e) (he : e ≤ S.m) :
    S.s d <:+ S.s e := by
  refine ⟨(S.U.drop (S.m - e)).take (e - d), ?_⟩
  simp only [s]
  have h1 : S.m - d = (S.m - e) + (e - d) := by omega
  rw [h1, ← List.drop_drop]
  exact List.take_append_drop (e - d) (S.U.drop (S.m - e))

/-- The letter `c_d` preceding `s_d` in `U` (for `1 ≤ d < m`). -/
def c (d : ℕ) : α :=
  if h : 1 ≤ d ∧ d < S.m then
    S.U[S.m - d - 1]'(by unfold m at h ⊢; omega)
  else
    S.U[0]'(by have := S.hm; omega)

lemma c_eq_getElem {d : ℕ} (hd : d ∈ S.dom) :
    S.c d = S.U[S.m - d - 1]'(by rw [mem_dom_iff] at hd; unfold m at hd ⊢; omega) := by
  simp only [c, dite_eq_left (S.mem_dom_iff.mp hd)]

/-- Key `k_d = s_d X`. -/
def k (d : ℕ) : ωWord α := prepend (S.s d) S.X

lemma k_le_sV {d : ℕ} : S.k d ≤ prepend (S.s d) S.V :=
  (prepend_le_prepend_iff (S.s d) S.X S.V).mpr S.X_le_V

lemma s_getElem {d i : ℕ} (hd : d ≤ S.m) (hi : i < d) :
    (S.s d)[i]'(by rw [S.s_length hd]; exact hi) =
      S.U[S.m - d + i]'(by unfold m at hd ⊢; omega) := by
  simp only [s, List.getElem_drop]

lemma c_eq_s_getElem {d e : ℕ} (hd : d ∈ S.dom) (he : e ∈ S.dom) (hde : d < e) :
    S.c d = (S.s e)[e - d - 1]'(by
      rw [S.s_length (le_of_lt (S.mem_dom_iff.mp he).2)]; omega) := by
  rw [S.c_eq_getElem hd, S.s_getElem (le_of_lt (S.mem_dom_iff.mp he).2) (by omega)]
  congr 1; have := (S.mem_dom_iff.mp hd).1; have := (S.mem_dom_iff.mp he).2; omega

/-- Basic equation (2): if `d < e` in `dom` and `s_d, s_e` are prefixes of a common `ωWord Y`,
    then `s_e = s_d ++ s_{e - d}`. -/
lemma eq_2 {d e : ℕ} (hd : d ∈ S.dom) (he : e ∈ S.dom) (hde : d < e)
    {Y : ωWord α} (hYd : inCyl (S.s d) Y) (hYe : inCyl (S.s e) Y) :
    S.s e = S.s d ++ S.s (e - d) := by
  have hdm : d ≤ S.m := le_of_lt (S.mem_dom_iff.mp hd).2
  have hem : e ≤ S.m := le_of_lt (S.mem_dom_iff.mp he).2
  have hhm : e - d ≤ S.m := by omega
  apply List.ext_getElem
  · rw [S.s_length hem, List.length_append, S.s_length hdm, S.s_length hhm]; omega
  · intro i hi1 hi2
    rw [S.s_length hem] at hi1
    by_cases hid : i < d
    · rw [List.getElem_append_left (by rw [S.s_length hdm]; exact hid)]
      have h1 := hYe i (by rw [S.s_length hem]; exact hi1)
      have h2 := hYd i (by rw [S.s_length hdm]; exact hid)
      exact h1.symm.trans h2
    · rw [List.getElem_append_right (by rw [S.s_length hdm]; omega)]
      rw [S.s_getElem hem hi1, S.s_getElem hhm (by rw [S.s_length hdm]; omega)]
      congr 1
      rw [S.s_length hdm]; omega

/-- The old word `T = U ++ a`. -/
def oldWord : List α := S.U ++ S.a

/-- The new word `T' = U ++ b`. -/
def newWord : List α := S.U ++ S.b

/-- Sorted rotations of `oldWord`. -/
def oldRows : List (List α) := sortedRotations S.oldWord

lemma oldRows_length : S.oldRows.length = S.n := by
  simp [oldRows, n, oldWord, (sortedRotations_perm (S.U ++ S.a)).length_eq, rotations]

lemma oldRows_elem_length (l : Fin S.n) :
    (S.oldRows[l.val]'(by rw [S.oldRows_length]; exact l.isLt)).length = S.n := by
  have hm : S.oldRows[l.val]'(by rw [S.oldRows_length]; exact l.isLt) ∈ rotations S.oldWord :=
    (sortedRotations_perm S.oldWord).subset (List.getElem_mem _)
  simp only [rotations, List.mem_map, List.mem_range] at hm
  rcases hm with ⟨i, _, hi⟩
  rw [← hi, length_rotate_eq]; rfl

/-- Key `Y_l` of old row `l`. -/
def oldKey (l : Fin S.n) : ωWord α :=
  repeatInf (S.oldRows[l.val]'(by rw [S.oldRows_length]; exact l.isLt))
    (by rw [S.oldRows_elem_length l]; exact S.n_pos)

/-- Color (last letter) of old row `l`. -/
def oldCol (l : Fin S.n) : α :=
  (S.oldRows[l.val]'(by rw [S.oldRows_length]; exact l.isLt)).getLast
    (by intro h; have := S.oldRows_elem_length l; rw [h] at this; exact absurd this (ne_of_lt S.n_pos))

/-- List of colors of all old rows in sorted order (= `bwt oldWord`). -/
def oldColList : List α :=
  (List.finRange S.n).map S.oldCol

lemma oldColList_length : S.oldColList.length = S.n := by
  simp [oldColList]

lemma bwt_oldWord_eq_oldColList : bwt S.oldWord = S.oldColList := by
  rw [bwt_eq_map_getLastD (show 0 < S.oldWord.length from S.n_pos) (S.oldWord.getLast (List.ne_nil_of_length_pos S.n_pos))]
  apply List.ext_getElem
  · rw [List.length_map]; change S.oldRows.length = S.oldColList.length; rw [S.oldRows_length, oldColList, List.length_map, List.length_finRange]
  · intro i hi1 hi2
    simp only [List.getElem_map, oldColList, List.getElem_finRange, oldCol]
    have hi : i < S.n := by simp [oldColList] at hi2; exact hi2
    have hne : S.oldRows[i]'(by rw [S.oldRows_length]; exact hi) ≠ [] := by
      intro h; have := congrArg List.length h
      rw [S.oldRows_elem_length ⟨i, hi⟩] at this
      exact absurd this (Nat.ne_of_gt S.n_pos)
    have aux : ∀ (l : List α) (hl : l ≠ []), l.getLastD (S.oldWord.getLast (List.ne_nil_of_length_pos S.n_pos)) = l.getLast hl := by
      intro l hl; cases l with
      | nil => exact absurd rfl hl
      | cons a t => simp [List.getLastD]
    exact aux _ hne

/-- Number of runs `r = bwtRuns oldWord`. -/
def r : ℕ := bwtRuns S.oldWord

lemma r_eq_numRuns : S.r = numRuns S.oldColList := by
  rw [r, bwtRuns, S.bwt_oldWord_eq_oldColList]

lemma r_pos : 0 < S.r := by
  rw [S.r_eq_numRuns, numRuns_eq_switches_add_one]
  · omega
  · intro h; have := S.oldColList_length; rw [h] at this; exact absurd this (ne_of_lt S.n_pos)

lemma oldKey_mono {l₁ l₂ : Fin S.n} (h : l₁ ≤ l₂) : S.oldKey l₁ ≤ S.oldKey l₂ := by
  by_cases heq : l₁ = l₂
  · subst heq; exact le_refl _
  · have hlt : l₁.val < l₂.val := lt_of_le_of_ne h (fun hv => heq (Fin.ext hv))
    have hpw := sortedRotations_pairwise S.oldWord
    have hle := List.pairwise_iff_getElem.mp hpw l₁.val l₂.val
      (by rw [show (sortedRotations S.oldWord).length = S.n from S.oldRows_length]; exact l₁.isLt)
      (by rw [show (sortedRotations S.oldWord).length = S.n from S.oldRows_length]; exact l₂.isLt)
      hlt
    exact repeatInf_le_of_list_le_eq_len _ _
      ((S.oldRows_elem_length l₁).trans (S.oldRows_elem_length l₂).symm) hle

lemma oldCol_eq_of_oldKey_eq {l₁ l₂ : Fin S.n} (h : S.oldKey l₁ = S.oldKey l₂) :
    S.oldCol l₁ = S.oldCol l₂ := by
  have heq : S.oldRows[l₁.val]'(by rw [S.oldRows_length]; exact l₁.isLt) =
      S.oldRows[l₂.val]'(by rw [S.oldRows_length]; exact l₂.isLt) :=
    (repeatInf_eq_iff _ _ ((S.oldRows_elem_length l₁).trans (S.oldRows_elem_length l₂).symm)).mp h
  unfold oldCol
  congr 1

/-- Existence of an old row with key `prepend (s_d) V` and color `c_d`. -/
lemma exists_old_row_sdV {d : ℕ} (hd : d ∈ S.dom) :
    ∃ l : Fin S.n, S.oldKey l = prepend (S.s d) S.V ∧ S.oldCol l = S.c d := by
  have hdm : d < S.m := (S.mem_dom_iff.mp hd).2
  have hi : S.m - d < S.n := by
    have := S.m_le_n; have := (S.mem_dom_iff.mp hd).1; omega
  have hmem : S.oldWord.rotate (S.m - d) ∈ S.oldRows := by
    exact (sortedRotations_perm S.oldWord).symm.subset
      (List.mem_map_of_mem (f := fun i => S.oldWord.rotate i) (List.mem_range.mpr hi))
  rcases List.getElem_of_mem hmem with ⟨idx, hidx, hrot⟩
  let l : Fin S.n := ⟨idx, by rw [← S.oldRows_length]; exact hidx⟩
  refine ⟨l, ?_, ?_⟩
  · unfold oldKey
    have heq_list : S.oldRows[l.val]'(by rw [S.oldRows_length]; exact l.isLt) =
        S.s d ++ (S.a ++ S.U.take (S.m - d)) := by
      change S.oldRows[idx]'hidx = _
      rw [hrot]
      unfold oldWord s
      rw [List.rotate_eq_drop_append_take_mod, Nat.mod_eq_of_lt (by simp only [List.length_append]; change S.m - d < S.m + S.a.length; have h1 := (S.mem_dom_iff.mp hd).1; have h2 := (S.mem_dom_iff.mp hd).2; omega)]
      simp [List.drop_append, List.take_append, m, List.append_assoc]
    have hrot_pos : 0 < (S.s d ++ (S.a ++ S.U.take (S.m - d))).length := by
      rw [← heq_list, S.oldRows_elem_length l]; exact S.n_pos
    have hkey_eq : repeatInf (S.oldRows[l.val]'(by rw [S.oldRows_length]; exact l.isLt))
        (by rw [S.oldRows_elem_length l]; exact S.n_pos) =
        repeatInf (S.s d ++ (S.a ++ S.U.take (S.m - d))) hrot_pos := by
      ext j; simp [repeatInf, heq_list]
    rw [hkey_eq]
    have h1 := repeatInf_append_rotate (S.s d) (S.a ++ S.U.take (S.m - d)) hrot_pos
    rw [h1]
    congr 1
    have haU : S.a ++ S.U.take (S.m - d) ++ S.s d = (S.a ++ S.U) := by
      rw [List.append_assoc, S.s_append_eq_U]
    ext j; simp [V, repeatInf, haU]
  · unfold oldCol
    have heq_list : S.oldRows[l.val]'(by rw [S.oldRows_length]; exact l.isLt) =
        S.s d ++ S.a ++ S.U.take (S.m - d) := by
      change S.oldRows[idx]'hidx = _
      rw [hrot]
      unfold oldWord s
      rw [List.rotate_eq_drop_append_take_mod, Nat.mod_eq_of_lt (by simp only [List.length_append]; change S.m - d < S.m + S.a.length; have h1 := (S.mem_dom_iff.mp hd).1; have h2 := (S.mem_dom_iff.mp hd).2; omega)]
      simp [List.drop_append, List.take_append, m, List.append_assoc]
    have htake_len : (S.U.take (S.m - d)).length = S.m - d := by
      rw [List.length_take]; unfold m; omega
    have htake_ne : S.U.take (S.m - d) ≠ [] := by
      intro h; have := congrArg List.length h; simp [htake_len] at this; omega
    have hlast : (S.s d ++ S.a ++ S.U.take (S.m - d)).getLast (by simp [htake_ne]) =
        (S.U.take (S.m - d)).getLast htake_ne := List.getLast_append_of_ne_nil _ htake_ne
    have hlast_eq : (S.U.take (S.m - d)).getLast htake_ne = S.c d := by
      rw [List.getLast_eq_getElem, S.c_eq_getElem hd]
      simp only [List.getElem_take, htake_len]
    calc _ = (S.s d ++ S.a ++ S.U.take (S.m - d)).getLast (by simp [htake_ne]) := by
            congr 1
      _ = (S.U.take (S.m - d)).getLast htake_ne := hlast
      _ = S.c d := hlast_eq

/-- Shifting an old row forward by `t` letters gives another old row, and for `t ≥ 1`
    its color is the `(t - 1)`-st letter of the original key. -/
lemma exists_old_row_shift (l : Fin S.n) (t : ℕ) :
    ∃ l' : Fin S.n,
      (∀ i, S.oldKey l' i = S.oldKey l (i + t)) ∧
      (1 ≤ t → S.oldCol l' = S.oldKey l (t - 1)) := by
  have hm : S.oldRows[l.val]'(by rw [S.oldRows_length]; exact l.isLt) ∈ rotations S.oldWord :=
    (sortedRotations_perm S.oldWord).subset (List.getElem_mem _)
  simp only [rotations, List.mem_map, List.mem_range] at hm
  rcases hm with ⟨idx0, hidx0, hrot0⟩
  let w := S.oldRows[l.val]'(by rw [S.oldRows_length]; exact l.isLt)
  have hw_len : w.length = S.n := S.oldRows_elem_length l
  have hmem' : w.rotate t ∈ S.oldRows := by
    have : w.rotate t = S.oldWord.rotate ((idx0 + t) % S.n) := by
      dsimp only [w]
      rw [← hrot0, List.rotate_rotate, List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod]
      have hlen : S.oldWord.length = S.n := rfl
      rw [hlen, Nat.mod_mod]
    rw [this]
    exact (sortedRotations_perm S.oldWord).symm.subset
      (List.mem_map_of_mem (f := fun i => S.oldWord.rotate i)
        (List.mem_range.mpr (Nat.mod_lt _ S.n_pos)))
  rcases List.getElem_of_mem hmem' with ⟨idx', hidx', hrot'⟩
  let l' : Fin S.n := ⟨idx', by rw [← S.oldRows_length]; exact hidx'⟩
  refine ⟨l', ?_, ?_⟩
  · intro i
    have heq := repeatInf_rotate w (by rw [hw_len]; exact S.n_pos) t
    unfold oldKey
    have hl'_eq : S.oldRows[l'.val]'(by rw [S.oldRows_length]; exact l'.isLt) = w.rotate t := hrot'
    have h1 : (repeatInf (S.oldRows[l'.val]'(by rw [S.oldRows_length]; exact l'.isLt))
        (by rw [S.oldRows_elem_length l']; exact S.n_pos)) i =
        (repeatInf (w.rotate t) (by rw [length_rotate_eq, hw_len]; exact S.n_pos)) i := by
      simp [repeatInf, hl'_eq]
    rw [h1]
    simpa only [repeatInf_apply, hw_len, S.oldRows_elem_length l] using heq i
  · intro ht
    unfold oldCol oldKey
    have hl'_eq : S.oldRows[l'.val]'(by rw [S.oldRows_length]; exact l'.isLt) = w.rotate t := hrot'
    have hne : w.rotate t ≠ [] := by
      intro h; have := congrArg List.length h; rw [List.length_rotate, hw_len] at this
      exact absurd this (Nat.ne_of_gt S.n_pos)
    have hlast : (S.oldRows[l'.val]'(by rw [S.oldRows_length]; exact l'.isLt)).getLast
        (by rw [hl'_eq]; exact hne) = (w.rotate t).getLast hne := by
      congr 1
    rw [hlast, List.getLast_eq_getElem, List.getElem_rotate]
    simp only [repeatInf_apply, length_rotate_eq]
    congr 1
    have hmod : ((w.length - 1) + t) % w.length = (t - 1) % w.length := by
      have hpos : 0 < w.length := by rw [hw_len]; exact S.n_pos
      have : (w.length - 1) + t = (t - 1) + w.length := by omega
      rw [this, Nat.add_mod_right]
    exact hmod

/-- Slot `l_d`: index of the first old row with key `≥ k_d`. -/
noncomputable def slot (d : ℕ) : Fin S.n := by
  classical
  exact if h : d ∈ S.dom then
    let ex : ∃ idx : ℕ, ∃ hidx : idx < S.n, S.k d ≤ S.oldKey ⟨idx, hidx⟩ := by
      rcases S.exists_old_row_sdV h with ⟨l, hkey, _⟩
      exact ⟨l.val, l.isLt, hkey ▸ S.k_le_sV⟩
    ⟨Nat.find ex, (Nat.find_spec ex).1⟩
  else ⟨0, S.n_pos⟩

lemma slot_spec {d : ℕ} (hd : d ∈ S.dom) : S.k d ≤ S.oldKey (S.slot d) := by
  classical
  simp only [slot, dite_eq_left hd]
  let ex : ∃ idx : ℕ, ∃ hidx : idx < S.n, S.k d ≤ S.oldKey ⟨idx, hidx⟩ := by
    rcases S.exists_old_row_sdV hd with ⟨l, hkey, _⟩
    exact ⟨l.val, l.isLt, hkey ▸ S.k_le_sV⟩
  exact (Nat.find_spec ex).2

lemma slot_min {d : ℕ} (hd : d ∈ S.dom) {l : Fin S.n} (hl : S.k d ≤ S.oldKey l) :
    S.slot d ≤ l := by
  classical
  simp only [slot, dite_eq_left hd]
  change Nat.find _ ≤ l.val
  exact Nat.find_min' _ ⟨l.isLt, hl⟩

lemma slot_mono {d e : ℕ} (hd : d ∈ S.dom) (he : e ∈ S.dom) (h : S.k d ≤ S.k e) :
    S.slot d ≤ S.slot e :=
  S.slot_min hd (le_trans h (S.slot_spec he))

lemma slot_eq_of_k_eq {d e : ℕ} (hd : d ∈ S.dom) (he : e ∈ S.dom) (h : S.k d = S.k e) :
    S.slot d = S.slot e :=
  le_antisymm (S.slot_mono hd he (le_of_eq h)) (S.slot_mono he hd (le_of_eq h.symm))

lemma oldKey_lt_k_of_lt_slot {d : ℕ} (hd : d ∈ S.dom) {l : Fin S.n} (hl : l < S.slot d) :
    S.oldKey l < S.k d := by
  by_contra h
  push Not at h
  exact not_le_of_gt hl (S.slot_min hd h)

lemma slot_le_of_oldKey_eq {d : ℕ} (hd : d ∈ S.dom) {l : Fin S.n} (h : S.oldKey l = prepend (S.s d) S.V) :
    S.slot d ≤ l :=
  S.slot_min hd (h ▸ S.k_le_sV)

/-- Property (1.0): `s_d` is a prefix of `Y_{l_d}`. -/
lemma eq_1_0 {d : ℕ} (hd : d ∈ S.dom) : inCyl (S.s d) (S.oldKey (S.slot d)) := by
  rcases S.exists_old_row_sdV hd with ⟨l, hkey, _⟩
  have hle : S.slot d ≤ l := S.slot_le_of_oldKey_eq hd hkey
  exact inCyl_convex (S.slot_spec hd) (by rw [← hkey]; exact S.oldKey_mono hle) (inCyl_prepend (S.s d) S.X) (inCyl_prepend (S.s d) S.V)

/-- Mismatch predicate: `d ∈ dom` and `c_d ≠ oldCol (slot d)`. -/
def isMismatch (d : ℕ) : Prop :=
  d ∈ S.dom ∧ S.c d ≠ S.oldCol (S.slot d)

noncomputable instance : DecidablePred S.isMismatch := by
  classical infer_instance

/-- Active slots: slots containing at least one mismatch. -/
noncomputable def activeSlots : Finset (Fin S.n) := by
  classical
  exact (S.dom.filter S.isMismatch).image S.slot

/-- Run index of old row `l`: number of color switches strictly before or at `l`. -/
def runId (l : Fin S.n) : ℕ :=
  numSwitches (S.oldColList.take (l.val + 1))

lemma runId_mono {l₁ l₂ : Fin S.n} (h : l₁ ≤ l₂) : S.runId l₁ ≤ S.runId l₂ := by
  unfold runId
  have hsub : (S.oldColList.take (l₁.val + 1)).Sublist (S.oldColList.take (l₂.val + 1)) := by
    have heq : S.oldColList.take (l₁.val + 1) =
        (S.oldColList.take (l₂.val + 1)).take (l₁.val + 1) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [heq]; exact List.take_sublist _ _
  exact (numSwitches_sublist_le_aux hsub).1

lemma runId_lt_r (l : Fin S.n) : S.runId l < S.r := by
  rw [S.r_eq_numRuns, numRuns_eq_switches_add_one]
  · have h1 : S.runId l ≤ numSwitches S.oldColList :=
      (numSwitches_sublist_le_aux (List.take_sublist _ _)).1
    omega
  · intro h; have := S.oldColList_length; rw [h] at this; exact absurd this (ne_of_lt S.n_pos)

lemma numSwitches_take_succ (l : Fin S.n) (h : l.val + 1 < S.n) :
    numSwitches (S.oldColList.take (l.val + 2)) =
      numSwitches (S.oldColList.take (l.val + 1)) +
        if S.oldCol l = S.oldCol ⟨l.val + 1, h⟩ then 0 else 1 := by
  have htake : S.oldColList.take (l.val + 2) =
      S.oldColList.take (l.val + 1) ++ [S.oldCol ⟨l.val + 1, h⟩] := by
    rw [List.take_succ_eq_append_getElem (by rw [S.oldColList_length]; exact h)]
    congr 1; simp [oldColList]
  rw [htake, numSwitches_append]
  have hlast : (S.oldColList.take (l.val + 1)).getLast? = some (S.oldCol l) := by
    have htake1 : S.oldColList.take (l.val + 1) = S.oldColList.take l.val ++ [S.oldCol l] := by
      rw [List.take_succ_eq_append_getElem (by rw [S.oldColList_length]; exact l.isLt)]
      congr 1; simp [oldColList]
    rw [htake1, List.getLast?_append_of_ne_nil _ (by simp)]
    simp
  simp [hlast, numSwitches]

lemma runId_eq_iff_const_color {l₁ l₂ : Fin S.n} (hle : l₁ ≤ l₂) :
    S.runId l₁ = S.runId l₂ ↔ ∀ l : Fin S.n, l₁ ≤ l → l ≤ l₂ → S.oldCol l = S.oldCol l₁ := by
  constructor
  · intro heq l h1 h2
    have hl : ∀ k : ℕ, l₁.val ≤ k → k < l₂.val →
        ∀ hk : k < S.n, ∀ hk1 : k + 1 < S.n, S.oldCol ⟨k, hk⟩ = S.oldCol ⟨k + 1, hk1⟩ := by
      intro k hk1 hk2 hk hk1s
      have hs := S.numSwitches_take_succ ⟨k, hk⟩ hk1s
      have hle1 : S.runId l₁ ≤ S.runId ⟨k, hk⟩ := S.runId_mono hk1
      have hle2 : S.runId ⟨k + 1, hk1s⟩ ≤ S.runId l₂ := S.runId_mono hk2
      by_contra hne
      simp only [hne, ite_false] at hs
      have : S.runId ⟨k + 1, hk1s⟩ = S.runId ⟨k, hk⟩ + 1 := hs
      omega
    have hind : ∀ t : ℕ, ∀ ht : l₁.val + t ≤ l₂.val,
        S.oldCol ⟨l₁.val + t, lt_of_le_of_lt ht l₂.isLt⟩ = S.oldCol l₁ := by
      intro t
      induction t with
      | zero => intro _; congr 1
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hstep := hl (l₁.val + t) (by omega) (by omega)
          (lt_of_le_of_lt (by omega) l₂.isLt) (lt_of_le_of_lt ht l₂.isLt)
        exact hstep.symm.trans hprev
    have := hind (l.val - l₁.val) (by omega)
    have hfin : (⟨l₁.val + (l.val - l₁.val), lt_of_le_of_lt (by omega) l₂.isLt⟩ : Fin S.n) = l := Fin.ext (by dsimp only; omega)
    simpa [hfin] using this
  · intro hconst
    have hind : ∀ t : ℕ, ∀ ht : l₁.val + t ≤ l₂.val,
        S.runId ⟨l₁.val + t, lt_of_le_of_lt ht l₂.isLt⟩ = S.runId l₁ := by
      intro t
      induction t with
      | zero => intro _; congr 1
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hl1_lt : l₁.val + t < S.n := lt_of_le_of_lt (by omega) l₂.isLt
        have hl2_lt : l₁.val + t + 1 < S.n := lt_of_le_of_lt ht l₂.isLt
        have hs := S.numSwitches_take_succ ⟨l₁.val + t, hl1_lt⟩ hl2_lt
        have hc1 := hconst ⟨l₁.val + t, hl1_lt⟩ (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))
        have hc2 := hconst ⟨l₁.val + t + 1, hl2_lt⟩ (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr ht)
        have hceq : S.oldCol ⟨l₁.val + t, hl1_lt⟩ = S.oldCol ⟨l₁.val + t + 1, hl2_lt⟩ :=
          hc1.trans hc2.symm
        simp only [hceq, ite_true, Nat.add_zero] at hs
        change numSwitches (S.oldColList.take (l₁.val + t + 2)) = S.runId l₁
        rw [hs]
        exact hprev
    have := hind (l₂.val - l₁.val) (by omega)
    have hfin : (⟨l₁.val + (l₂.val - l₁.val), lt_of_le_of_lt (by omega) l₂.isLt⟩ : Fin S.n) = l₂ := Fin.ext (by dsimp only; omega)
    simpa [hfin] using this.symm

lemma oldCol_eq_of_runId_eq {l₁ l₂ : Fin S.n} (h : S.runId l₁ = S.runId l₂) :
    S.oldCol l₁ = S.oldCol l₂ := by
  rcases le_total l₁ l₂ with hle | hle
  · exact ((S.runId_eq_iff_const_color hle).mp h l₂ hle (le_refl _)).symm
  · exact ((S.runId_eq_iff_const_color hle).mp h.symm l₁ hle (le_refl _))

lemma exists_runId_eq {R : ℕ} (hR : R < S.r) : ∃ l : Fin S.n, S.runId l = R := by
  have hind : ∀ i : ℕ, (hi : i < S.n) → ∀ R ≤ S.runId ⟨i, hi⟩, ∃ l : Fin S.n, S.runId l = R := by
    intro i
    induction i with
    | zero =>
      intro hi R hle
      have h0 : S.runId ⟨0, hi⟩ = 0 := by
        unfold runId
        have : (S.oldColList.take 1).length = 1 := by
          rw [List.length_take, S.oldColList_length]; omega
        cases hl : S.oldColList.take 1 with
        | nil => rw [hl] at this; simp at this
        | cons x t =>
          rw [hl] at this; simp at this; subst this; rfl
      rw [h0] at hle
      have : R = 0 := by omega
      subst this; exact ⟨⟨0, hi⟩, h0⟩
    | succ i ih =>
      intro hi R hle
      by_cases hEq : R = S.runId ⟨i + 1, hi⟩
      · exact ⟨⟨i + 1, hi⟩, hEq.symm⟩
      · have hs := S.numSwitches_take_succ ⟨i, by omega⟩ hi
        have hle' : S.runId ⟨i + 1, hi⟩ ≤ S.runId ⟨i, by omega⟩ + 1 := by
          change numSwitches (S.oldColList.take (i + 2)) ≤ numSwitches (S.oldColList.take (i + 1)) + 1
          rw [hs]; split_ifs <;> simp
        exact ih (by omega) R (by omega)
  have hlast : S.runId ⟨S.n - 1, by have := S.n_pos; omega⟩ = S.r - 1 := by
    unfold runId
    have htake : S.oldColList.take (S.n - 1 + 1) = S.oldColList := by
      have : S.n - 1 + 1 = S.n := by have := S.n_pos; omega
      rw [this, ← S.oldColList_length, List.take_length]
    rw [htake, S.r_eq_numRuns, numRuns_eq_switches_add_one]
    · omega
    · intro h; have := S.oldColList_length; rw [h] at this; exact absurd this (ne_of_lt S.n_pos)
  exact hind (S.n - 1) (by have := S.n_pos; omega) R (by omega)

/-- The last row index of run `R` (for `R < r`). -/
noncomputable def runEnd (R : ℕ) : Fin S.n := by
  classical
  exact if hR : R < S.r then
    let ex : ∃ l : Fin S.n, S.runId l = R ∧ ∀ l' : Fin S.n, S.runId l' = R → l' ≤ l := by
      let fs := Finset.univ.filter (fun l : Fin S.n => S.runId l = R)
      have hne : fs.Nonempty := by
        rcases S.exists_runId_eq hR with ⟨l, hl⟩
        exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
      refine ⟨fs.max' hne, ?_, ?_⟩
      · exact (Finset.mem_filter.mp (Finset.max'_mem fs hne)).2
      · intro l' hl'
        exact Finset.le_max' fs l' (Finset.mem_filter.mpr ⟨Finset.mem_univ l', hl'⟩)
    Classical.choose ex
  else ⟨0, S.n_pos⟩

lemma runEnd_spec {R : ℕ} (hR : R < S.r) :
    S.runId (S.runEnd R) = R ∧ ∀ l' : Fin S.n, S.runId l' = R → l' ≤ S.runEnd R := by
  classical
  simp only [runEnd, dite_eq_left hR]
  exact Classical.choose_spec (p := fun l : Fin S.n => S.runId l = R ∧ ∀ l' : Fin S.n, S.runId l' = R → l' ≤ l) _

lemma runEnd_runId {R : ℕ} (hR : R < S.r) : S.runId (S.runEnd R) = R :=
  (S.runEnd_spec hR).1

lemma le_runEnd {R : ℕ} (hR : R < S.r) {l : Fin S.n} (hl : S.runId l = R) :
    l ≤ S.runEnd R :=
  (S.runEnd_spec hR).2 l hl

/-- Key `Z_R` of the last row of run `R`. -/
noncomputable def Z (R : ℕ) : ωWord α := S.oldKey (S.runEnd R)

/-- Color of run `R`. -/
noncomputable def runColor (R : ℕ) : α := S.oldCol (S.runEnd R)

lemma oldCol_eq_runColor {l : Fin S.n} : S.oldCol l = S.runColor (S.runId l) :=
  S.oldCol_eq_of_runId_eq (S.runEnd_runId (S.runId_lt_r l)).symm

lemma k_le_Z_of_runId {d R : ℕ} (hd : d ∈ S.dom) (hR : S.runId (S.slot d) = R) :
    S.k d ≤ S.Z R := by
  have hlt : R < S.r := hR ▸ S.runId_lt_r (S.slot d)
  exact le_trans (S.slot_spec hd) (S.oldKey_mono (S.le_runEnd hlt hR))

/-- Property (1a): if `d` is a mismatch lying in `R`, every old row from `slot d` to `runEnd R`
    starts with `s_d`; in particular `s_d` is a prefix of `Z R`. -/
lemma eq_1a {d : ℕ} (hd : S.isMismatch d) :
    ∀ l : Fin S.n, S.slot d ≤ l → l ≤ S.runEnd (S.runId (S.slot d)) → inCyl (S.s d) (S.oldKey l) := by
  rcases S.exists_old_row_sdV hd.1 with ⟨lV, hkeyV, hcolV⟩
  have hR_lt : S.runId (S.slot d) < S.r := S.runId_lt_r (S.slot d)
  have hslot_le : S.slot d ≤ lV := S.slot_le_of_oldKey_eq hd.1 hkeyV
  have hend_lt : S.runEnd (S.runId (S.slot d)) < lV := by
    by_contra h
    push Not at h
    have hrun : S.runId lV = S.runId (S.slot d) := by
      have h1 : S.runId (S.slot d) ≤ S.runId lV := S.runId_mono hslot_le
      have h2 : S.runId lV ≤ S.runId (S.slot d) := by
        simpa [S.runEnd_runId hR_lt] using S.runId_mono h
      omega
    have hcol : S.c d = S.oldCol (S.slot d) := by
      rw [← hcolV]
      exact S.oldCol_eq_of_runId_eq hrun
    exact hd.2 hcol
  intro l h1 h2
  exact inCyl_convex (le_trans (S.slot_spec hd.1) (S.oldKey_mono h1)) (by rw [← hkeyV]; exact S.oldKey_mono (le_trans h2 (le_of_lt hend_lt))) (inCyl_prepend (S.s d) S.X) (inCyl_prepend (S.s d) S.V)

lemma eq_1a_Z {d : ℕ} (hd : S.isMismatch d) :
    inCyl (S.s d) (S.Z (S.runId (S.slot d))) :=
  S.eq_1a hd _ (S.le_runEnd (S.runId_lt_r (S.slot d)) rfl) (le_refl _)

/-- Property (1b): if `d` is a mismatch lying in `R`, every old row with key in `[k_d, Z R]`
    has color `runColor R`. -/
lemma eq_1b {d : ℕ} (hd : S.isMismatch d) {l : Fin S.n}
    (h1 : S.k d ≤ S.oldKey l) (h2 : S.oldKey l ≤ S.Z (S.runId (S.slot d))) :
    S.oldCol l = S.runColor (S.runId (S.slot d)) := by
  have hge : S.slot d ≤ l := S.slot_min hd.1 h1
  set hend := S.runEnd (S.runId (S.slot d))
  by_cases hle : l ≤ hend
  · have hrun : S.runId l = S.runId (S.slot d) :=
      le_antisymm
        (by simpa [hend, S.runEnd_runId (S.runId_lt_r (S.slot d))] using S.runId_mono hle)
        (S.runId_mono hge)
    rw [S.oldCol_eq_runColor, hrun]
  · push Not at hle
    have hkeq : S.oldKey l = S.Z (S.runId (S.slot d)) :=
      le_antisymm h2 (S.oldKey_mono (le_of_lt hle))
    exact S.oldCol_eq_of_oldKey_eq hkeq

/-! ## Key order on subsets of `dom` -/

/-- Key-order comparator: smaller key first, ties broken by smaller length `d`. -/
noncomputable def keyLe (d e : ℕ) : Prop :=
  S.k d < S.k e ∨ (S.k d = S.k e ∧ d ≤ e)

noncomputable instance : DecidableRel S.keyLe := by
  classical infer_instance

lemma keyLe_refl (d : ℕ) : S.keyLe d d := Or.inr ⟨rfl, le_refl d⟩

lemma keyLe_trans {a b c : ℕ} (h1 : S.keyLe a b) (h2 : S.keyLe b c) : S.keyLe a c := by
  rcases h1 with h1 | ⟨he1, hle1⟩ <;> rcases h2 with h2 | ⟨he2, hle2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, le_trans hle1 hle2⟩

lemma keyLe_antisymm {a b : ℕ} (h1 : S.keyLe a b) (h2 : S.keyLe b a) : a = b := by
  rcases h1 with h1 | ⟨he1, hle1⟩ <;> rcases h2 with h2 | ⟨he2, hle2⟩
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · exact absurd h1 (by simp [he2])
  · exact absurd h2 (by simp [he1])
  · exact le_antisymm hle1 hle2

lemma keyLe_total (a b : ℕ) : S.keyLe a b ∨ S.keyLe b a := by
  rcases lt_trichotomy (S.k a) (S.k b) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a b with hle | hle
    · exact Or.inl (Or.inr ⟨h, hle⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hle⟩)
  · exact Or.inr (Or.inl h)

/-- Elements of a finite set `F ⊆ ℕ` sorted in key order. -/
noncomputable def sortByKey (F : Finset ℕ) : List ℕ :=
  F.toList.mergeSort (fun a b => decide (S.keyLe a b))

lemma sortByKey_perm (F : Finset ℕ) : (S.sortByKey F).Perm F.toList :=
  List.mergeSort_perm _ _

lemma sortByKey_mem {F : Finset ℕ} {d : ℕ} : d ∈ S.sortByKey F ↔ d ∈ F := by
  rw [(S.sortByKey_perm F).mem_iff, Finset.mem_toList]

lemma sortByKey_nodup (F : Finset ℕ) : (S.sortByKey F).Nodup :=
  (S.sortByKey_perm F).nodup_iff.mpr F.nodup_toList

lemma sortByKey_pairwise (F : Finset ℕ) : (S.sortByKey F).Pairwise S.keyLe := by
  have h := List.pairwise_mergeSort
    (le := fun a b => decide (S.keyLe a b))
    (fun a b c h1 h2 => decide_eq_true (S.keyLe_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by
      rcases S.keyLe_total a b with hab | hba
      · simp [hab]
      · simp [hba])
    F.toList
  exact h.imp (fun h => of_decide_eq_true h)

lemma sortByKey_eq_of_perm {F : Finset ℕ} {l : List ℕ}
    (hperm : l.Perm F.toList) (hpw : l.Pairwise S.keyLe) :
    l = S.sortByKey F := by
  refine List.Perm.eq_of_pairwise ?_ hpw (S.sortByKey_pairwise F)
    (hperm.trans (S.sortByKey_perm F).symm)
  intro a b _ _ h1 h2
  exact S.keyLe_antisymm h1 h2

lemma sortByKey_filter (F : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (S.sortByKey F).filter (fun d => decide (p d)) = S.sortByKey (F.filter p) := by
  apply S.sortByKey_eq_of_perm
  · have hnd1 : ((S.sortByKey F).filter (fun d => decide (p d))).Nodup :=
      (S.sortByKey_nodup F).filter _
    have hnd2 : (F.filter p).toList.Nodup := (F.filter p).nodup_toList
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    simp [S.sortByKey_mem, Finset.mem_filter, Finset.mem_toList]
  · exact (S.sortByKey_pairwise F).filter _

lemma sortByKey_append_of_lt {F : Finset ℕ} {p : ℕ → Prop} [DecidablePred p]
    (hsep : ∀ a ∈ F, ∀ b ∈ F, p a → ¬ p b → S.k a < S.k b) :
    S.sortByKey F = S.sortByKey (F.filter p) ++ S.sortByKey (F.filter (fun x => ¬ p x)) := by
  symm
  apply S.sortByKey_eq_of_perm
  · have hnd : (S.sortByKey (F.filter p) ++ S.sortByKey (F.filter (fun x => ¬ p x))).Nodup := by
      rw [List.nodup_append]
      refine ⟨S.sortByKey_nodup _, S.sortByKey_nodup _, ?_⟩
      intro a ha b hb heq
      subst heq
      rw [S.sortByKey_mem, Finset.mem_filter] at ha hb
      exact hb.2 ha.2
    rw [List.perm_ext_iff_of_nodup hnd F.nodup_toList]
    intro x
    simp only [List.mem_append, S.sortByKey_mem, Finset.mem_filter, Finset.mem_toList]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; by_cases hp : p x <;> [left; right] <;> exact ⟨hx, hp⟩
  · rw [List.pairwise_append]
    refine ⟨S.sortByKey_pairwise _, S.sortByKey_pairwise _, ?_⟩
    intro a ha b hb
    rw [S.sortByKey_mem, Finset.mem_filter] at ha hb
    exact Or.inl (hsep a ha.1 b hb.1 ha.2 hb.2)

/-! ## Slots, color links, and slot links -/

/-- Elements of `dom` lying in slot `l`. -/
noncomputable def slotDom (l : Fin S.n) : Finset ℕ :=
  S.dom.filter (fun d => S.slot d = l)

/-- Elements of `dom` lying in run `R`. -/
noncomputable def runDom (R : ℕ) : Finset ℕ :=
  S.dom.filter (fun d => S.runId (S.slot d) = R)

/-- Normalize an unordered pair of distinct lengths to `(min, max)`. -/
def normPair (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 ≤ p.2 then p else (p.2, p.1)

/-- Adjacent pairs in the key-ordered list of slot `l` with different colors,
    normalized so `d < e`. -/
noncomputable def slotColorLinks (l : Fin S.n) : Finset (ℕ × ℕ) :=
  (((adjPairs (S.sortByKey (S.slotDom l))).filter
    (fun p => decide (S.c p.1 ≠ S.c p.2))).map normPair).toFinset

/-- All color links across all slots. -/
noncomputable def colorLinks : Finset (ℕ × ℕ) :=
  Finset.univ.biUnion S.slotColorLinks

lemma mem_colorLinks_props {d e : ℕ} (h : (d, e) ∈ S.colorLinks) :
    d ∈ S.dom ∧ e ∈ S.dom ∧ d < e ∧ S.slot d = S.slot e ∧ S.c d ≠ S.c e ∧
      (∃ l, ((d, e) ∈ adjPairs (S.sortByKey (S.slotDom l)) ∨
             (e, d) ∈ adjPairs (S.sortByKey (S.slotDom l)))) := by
  simp only [colorLinks, Finset.mem_biUnion, Finset.mem_univ, true_and,
    slotColorLinks, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  rcases h with ⟨l, ⟨a, b⟩, ⟨hab, hcol⟩, hnorm⟩
  have ha_mem : a ∈ S.slotDom l := S.sortByKey_mem.mp (mem_adjPairs_mem_left hab)
  have hb_mem : b ∈ S.slotDom l := S.sortByKey_mem.mp (mem_adjPairs_mem_right hab)
  simp only [slotDom, Finset.mem_filter] at ha_mem hb_mem
  have hne : a ≠ b := fun heq => hcol (by rw [heq])
  unfold normPair at hnorm
  by_cases hle : a ≤ b
  · simp only [hle, ite_true, Prod.mk.injEq] at hnorm
    rcases hnorm with ⟨rfl, rfl⟩
    exact ⟨ha_mem.1, hb_mem.1, lt_of_le_of_ne hle hne, ha_mem.2.trans hb_mem.2.symm,
      hcol, l, Or.inl hab⟩
  · simp only [hle, ite_false, Prod.mk.injEq] at hnorm
    rcases hnorm with ⟨rfl, rfl⟩
    exact ⟨hb_mem.1, ha_mem.1, lt_of_not_ge hle, hb_mem.2.trans ha_mem.2.symm,
      hcol.symm, l, Or.inr hab⟩

lemma colorLink_eq_2 {d e : ℕ} (h : (d, e) ∈ S.colorLinks) :
    S.s e = S.s d ++ S.s (e - d) := by
  rcases S.mem_colorLinks_props h with ⟨hd, he, hde, hslot, _, _⟩
  exact S.eq_2 hd he hde (S.eq_1_0 hd) (hslot ▸ S.eq_1_0 he)

lemma colorLink_isMismatch_or {d e : ℕ} (h : (d, e) ∈ S.colorLinks) :
    S.isMismatch d ∨ S.isMismatch e := by
  rcases S.mem_colorLinks_props h with ⟨hd, he, _, hslot, hcol, _⟩
  by_cases h1 : S.c d = S.oldCol (S.slot d)
  · right; exact ⟨he, fun h2 => hcol (h1.trans (hslot ▸ h2.symm))⟩
  · left; exact ⟨hd, h1⟩

lemma colorLink_slot_active {d e : ℕ} (h : (d, e) ∈ S.colorLinks) :
    S.slot d ∈ S.activeSlots := by
  rcases S.mem_colorLinks_props h with ⟨hd, he, _, hslot, _, _⟩
  rcases S.colorLink_isMismatch_or h with hm | hm
  · exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hm⟩, rfl⟩
  · exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hm⟩, hslot.symm⟩

lemma slotColorLinks_card_eq (l : Fin S.n) :
    (S.slotColorLinks l).card =
      ((adjPairs (S.sortByKey (S.slotDom l))).filter
        (fun p => decide (S.c p.1 ≠ S.c p.2))).length := by
  unfold slotColorLinks
  have hnd : (((adjPairs (S.sortByKey (S.slotDom l))).filter
      (fun p => decide (S.c p.1 ≠ S.c p.2))).map normPair).Nodup := by
    apply List.Nodup.map_on
    · intro p hp q hq heq
      simp only [List.mem_filter, decide_eq_true_eq] at hp hq
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      unfold normPair at heq
      by_cases h1 : p1 ≤ p2 <;> by_cases h2 : q1 ≤ q2
      · simp only [h1, h2, ite_true] at heq; exact heq
      · simp only [h1, h2, ite_true, ite_false, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hp_lt := mem_adjPairs_rel (S.sortByKey_pairwise (S.slotDom l)) hp.1
        have hq_lt := mem_adjPairs_rel (S.sortByKey_pairwise (S.slotDom l)) hq.1
        exact absurd (S.keyLe_antisymm hp_lt hq_lt) (by omega)
      · simp only [h1, h2, ite_true, ite_false, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hp_lt := mem_adjPairs_rel (S.sortByKey_pairwise (S.slotDom l)) hp.1
        have hq_lt := mem_adjPairs_rel (S.sortByKey_pairwise (S.slotDom l)) hq.1
        exact absurd (S.keyLe_antisymm hp_lt hq_lt) (by omega)
      · simp only [h1, h2, ite_false, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩; rfl
    · exact (adjPairs_nodup (S.sortByKey_nodup (S.slotDom l))).filter _
  rw [List.toFinset_card_of_nodup hnd, List.length_map]

lemma slotColorLinks_eq_zero_of_not_active {l : Fin S.n} (hl : l ∉ S.activeSlots) :
    (S.slotColorLinks l).card = 0 := by
  rw [S.slotColorLinks_card_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p hp
  simp only [decide_eq_true_eq, not_not]
  have ha : p.1 ∈ S.slotDom l := S.sortByKey_mem.mp (mem_adjPairs_mem_left hp)
  have hb : p.2 ∈ S.slotDom l := S.sortByKey_mem.mp (mem_adjPairs_mem_right hp)
  simp only [slotDom, Finset.mem_filter] at ha hb
  have h1 : S.c p.1 = S.oldCol l := by
    by_contra hne
    exact hl (Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨ha.1, ha.1, ha.2 ▸ hne⟩, ha.2⟩)
  have h2 : S.c p.2 = S.oldCol l := by
    by_contra hne
    exact hl (Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hb.1, hb.1, hb.2 ▸ hne⟩, hb.2⟩)
  exact h1.trans h2.symm

lemma colorLinks_card_eq_sum :
    S.colorLinks.card = ∑ l ∈ S.activeSlots, (S.slotColorLinks l).card := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin S.n)) S.slotColorLinks := by
    intro l₁ _ l₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨d, e⟩ h1 h2
    simp only [slotColorLinks, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨⟨a1, b1⟩, ⟨hab1, _⟩, hn1⟩
    rcases h2 with ⟨⟨a2, b2⟩, ⟨hab2, _⟩, hn2⟩
    have hd1 : S.slot d = l₁ := by
      have ha : a1 ∈ S.slotDom l₁ := S.sortByKey_mem.mp (mem_adjPairs_mem_left hab1)
      have hb : b1 ∈ S.slotDom l₁ := S.sortByKey_mem.mp (mem_adjPairs_mem_right hab1)
      simp only [slotDom, Finset.mem_filter] at ha hb
      unfold normPair at hn1; split_ifs at hn1 <;> simp only [Prod.mk.injEq] at hn1
      · exact hn1.1 ▸ ha.2
      · exact hn1.1 ▸ hb.2
    have hd2 : S.slot d = l₂ := by
      have ha : a2 ∈ S.slotDom l₂ := S.sortByKey_mem.mp (mem_adjPairs_mem_left hab2)
      have hb : b2 ∈ S.slotDom l₂ := S.sortByKey_mem.mp (mem_adjPairs_mem_right hab2)
      simp only [slotDom, Finset.mem_filter] at ha hb
      unfold normPair at hn2; split_ifs at hn2 <;> simp only [Prod.mk.injEq] at hn2
      · exact hn2.1 ▸ ha.2
      · exact hn2.1 ▸ hb.2
    exact hne (hd1.symm.trans hd2)
  unfold colorLinks
  rw [Finset.card_biUnion hdisj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro l _ hl
  exact S.slotColorLinks_eq_zero_of_not_active hl

/-- Every length `x` is an endpoint of at most 2 color links. -/
lemma colorLinks_endpoint_card_le_two (x : ℕ) :
    (S.colorLinks.filter (fun p => p.1 = x ∨ p.2 = x)).card ≤ 2 := by
  by_cases hx : x ∈ S.dom
  · let l := S.slot x
    have hsub : S.colorLinks.filter (fun p => p.1 = x ∨ p.2 = x) ⊆
        (((adjPairs (S.sortByKey (S.slotDom l))).toFinset.filter
          (fun p => p.1 = x ∨ p.2 = x)).image normPair) := by
      intro ⟨d, e⟩ hp
      simp only [Finset.mem_filter] at hp
      rcases S.mem_colorLinks_props hp.1 with ⟨_, _, hde, hslot, _, l', hab⟩
      have hl' : l' = l := by
        rcases hab with hab | hab
        · have hm := S.sortByKey_mem.mp (mem_adjPairs_mem_left hab)
          simp only [slotDom, Finset.mem_filter] at hm
          rcases hp.2 with hpx | hpx
          · subst hpx; exact hm.2.symm
          · subst hpx; exact hm.2.symm.trans hslot
        · have hm := S.sortByKey_mem.mp (mem_adjPairs_mem_right hab)
          simp only [slotDom, Finset.mem_filter] at hm
          rcases hp.2 with hpx | hpx
          · subst hpx; exact hm.2.symm
          · subst hpx; exact hm.2.symm.trans hslot
      subst hl'
      refine Finset.mem_image.mpr ?_
      rcases hab with hab | hab
      · exact ⟨(d, e), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hab, hp.2⟩,
          by simp [normPair, le_of_lt hde]⟩
      · exact ⟨(e, d), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hab, hp.2.symm⟩,
          by simp [normPair, not_le_of_gt hde]⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ((adjPairs (S.sortByKey (S.slotDom l))).toFinset.filter
            (fun p => p.1 = x ∨ p.2 = x)).card := Finset.card_image_le
      _ ≤ 2 := by
        have := adjPairs_endpoint_card_le_two (S.sortByKey_nodup (S.slotDom l)) (fun _ => True) x
        simpa using this
  · have hempty : S.colorLinks.filter (fun p => p.1 = x ∨ p.2 = x) = ∅ := by
      ext ⟨d, e⟩
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hce, rfl | rfl⟩
      · exact hx (S.mem_colorLinks_props hce).1
      · exact hx (S.mem_colorLinks_props hce).2.1
    rw [hempty, Finset.card_empty]; exact Nat.zero_le 2

/-- Least mismatch length in an active slot `l`. -/
noncomputable def minMismatch (l : Fin S.n) : ℕ := by
  classical
  exact if h : l ∈ S.activeSlots then
    ((S.dom.filter (fun d => S.isMismatch d ∧ S.slot d = l)).min' (by
      rcases Finset.mem_image.mp h with ⟨d, hd, hdl⟩
      simp only [Finset.mem_filter] at hd
      exact ⟨d, Finset.mem_filter.mpr ⟨hd.1, hd.2, hdl⟩⟩))
  else 0

lemma minMismatch_spec {l : Fin S.n} (hl : l ∈ S.activeSlots) :
    S.isMismatch (S.minMismatch l) ∧ S.slot (S.minMismatch l) = l := by
  classical
  simp only [minMismatch, dite_eq_left hl]
  have hne : (S.dom.filter (fun d => S.isMismatch d ∧ S.slot d = l)).Nonempty := by
    rcases Finset.mem_image.mp hl with ⟨d, hd, hdl⟩
    simp only [Finset.mem_filter] at hd
    exact ⟨d, Finset.mem_filter.mpr ⟨hd.1, hd.2, hdl⟩⟩
  have hm := Finset.min'_mem _ hne
  simp only [Finset.mem_filter] at hm
  exact ⟨hm.2.1, hm.2.2⟩

lemma minMismatch_inj {l₁ l₂ : Fin S.n} (h1 : l₁ ∈ S.activeSlots) (h2 : l₂ ∈ S.activeSlots)
    (heq : S.minMismatch l₁ = S.minMismatch l₂) : l₁ = l₂ := by
  rw [← (S.minMismatch_spec h1).2, ← (S.minMismatch_spec h2).2, heq]

/-- Active slots belonging to run `R`. -/
noncomputable def runActiveSlots (R : ℕ) : Finset (Fin S.n) :=
  S.activeSlots.filter (fun l => S.runId l = R)

/-- Chosen representative mismatch lengths of run `R`, sorted increasingly. -/
noncomputable def repList (R : ℕ) : List ℕ :=
  ((S.runActiveSlots R).image S.minMismatch).sort (· ≤ ·)

lemma repList_nodup (R : ℕ) : (S.repList R).Nodup :=
  Finset.sort_nodup _ _

lemma repList_pairwise_lt (R : ℕ) : (S.repList R).Pairwise (· < ·) := by
  have hs := Finset.pairwise_sort ((S.runActiveSlots R).image S.minMismatch) (· ≤ ·)
  have hnd := S.repList_nodup R
  exact (List.pairwise_and_iff.mpr ⟨hs, hnd⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)

lemma repList_length (R : ℕ) : (S.repList R).length = (S.runActiveSlots R).card := by
  unfold repList
  rw [Finset.length_sort, Finset.card_image_of_injOn]
  intro l₁ hl₁ l₂ hl₂ heq
  exact S.minMismatch_inj (Finset.mem_filter.mp hl₁).1 (Finset.mem_filter.mp hl₂).1 heq

lemma mem_repList_iff {R d : ℕ} :
    d ∈ S.repList R ↔ ∃ l ∈ S.runActiveSlots R, S.minMismatch l = d := by
  simp [repList, Finset.mem_sort]

/-- Slot links of run `R`. -/
noncomputable def runSlotLinks (R : ℕ) : Finset (ℕ × ℕ) :=
  (adjPairs (S.repList R)).toFinset

/-- All slot links across all runs. -/
noncomputable def slotLinks : Finset (ℕ × ℕ) :=
  (Finset.range S.r).biUnion S.runSlotLinks

lemma mem_runSlotLinks_props {R d e : ℕ} (h : (d, e) ∈ S.runSlotLinks R) :
    d < e ∧ S.isMismatch d ∧ S.isMismatch e ∧
      S.runId (S.slot d) = R ∧ S.runId (S.slot e) = R ∧ S.slot d ≠ S.slot e := by
  rw [runSlotLinks, List.mem_toFinset] at h
  have hlt : d < e := mem_adjPairs_rel (S.repList_pairwise_lt R) h
  rcases S.mem_repList_iff.mp (mem_adjPairs_mem_left h) with ⟨l1, hl1, hd⟩
  rcases S.mem_repList_iff.mp (mem_adjPairs_mem_right h) with ⟨l2, hl2, he⟩
  have ha1 := (Finset.mem_filter.mp hl1).1
  have hr1 := (Finset.mem_filter.mp hl1).2
  have ha2 := (Finset.mem_filter.mp hl2).1
  have hr2 := (Finset.mem_filter.mp hl2).2
  have hs1 := S.minMismatch_spec ha1
  have hs2 := S.minMismatch_spec ha2
  subst hd; subst he
  refine ⟨hlt, hs1.1, hs2.1, by rw [hs1.2]; exact hr1, by rw [hs2.2]; exact hr2, ?_⟩
  intro heq
  rw [hs1.2, hs2.2] at heq
  subst heq
  exact lt_irrefl _ hlt

lemma mem_slotLinks_run {d e : ℕ} (h : (d, e) ∈ S.slotLinks) :
    S.runId (S.slot d) < S.r ∧ (d, e) ∈ S.runSlotLinks (S.runId (S.slot d)) := by
  simp only [slotLinks, Finset.mem_biUnion, Finset.mem_range] at h
  rcases h with ⟨R, hR, hmem⟩
  have hreq := (S.mem_runSlotLinks_props hmem).2.2.2.1
  subst hreq
  exact ⟨hR, hmem⟩

/-- Counting inequality (1'): `S ≤ r + #slotLinks`. -/
lemma counting_1_prime : S.activeSlots.card ≤ S.r + S.slotLinks.card := by
  have hdisj : Set.PairwiseDisjoint (Finset.range S.r) S.runSlotLinks := by
    intro R₁ _ R₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨d, e⟩ h1 h2
    exact hne ((S.mem_runSlotLinks_props h1).2.2.2.1.symm.trans
      (S.mem_runSlotLinks_props h2).2.2.2.1)
  have hpart : S.activeSlots.card = ∑ R ∈ Finset.range S.r, (S.runActiveSlots R).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext l
      simp only [Finset.mem_biUnion, Finset.mem_range, runActiveSlots, Finset.mem_filter]
      constructor
      · intro hl; exact ⟨S.runId l, S.runId_lt_r l, hl, rfl⟩
      · rintro ⟨_, _, hl, _⟩; exact hl
    · intro R₁ _ R₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro l h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hslot_card : S.slotLinks.card = ∑ R ∈ Finset.range S.r, (S.runSlotLinks R).card :=
    Finset.card_biUnion hdisj
  rw [hpart, hslot_card]
  have hle : ∑ R ∈ Finset.range S.r, (S.runActiveSlots R).card ≤
      ∑ R ∈ Finset.range S.r, (1 + (S.runSlotLinks R).card) := by
    apply Finset.sum_le_sum
    intro R _
    rw [runSlotLinks, List.toFinset_card_of_nodup (adjPairs_nodup (S.repList_nodup R)),
      adjPairs_length, S.repList_length]
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range] at hle
  simpa [mul_one] using hle

/-- Every length `x` is an endpoint of at most 2 slot links. -/
lemma slotLinks_endpoint_card_le_two (x : ℕ) :
    (S.slotLinks.filter (fun p => p.1 = x ∨ p.2 = x)).card ≤ 2 := by
  have h := adjPairs_endpoint_card_le_two_biUnion (Finset.range S.r) S.repList ?_ (fun _ => True) x ?_
  refine le_trans (Finset.card_le_card ?_) h
  intro p hp; simp only [slotLinks, runSlotLinks, Finset.mem_filter, Finset.mem_biUnion, true_and] at hp ⊢; exact hp
  · intro R _; exact S.repList_nodup R
  · intro R₁ _ R₂ _ h1 h2
    rcases S.mem_repList_iff.mp h1 with ⟨l1, hl1, hx1⟩
    rcases S.mem_repList_iff.mp h2 with ⟨l2, hl2, hx2⟩
    have hs1 := (S.minMismatch_spec (Finset.mem_filter.mp hl1).1).2
    have hs2 := (S.minMismatch_spec (Finset.mem_filter.mp hl2).1).2
    have hr1 := (Finset.mem_filter.mp hl1).2
    have hr2 := (Finset.mem_filter.mp hl2).2
    have hl_eq : l1 = l2 := by rw [← hs1, ← hs2, hx1, hx2]
    subst hl_eq
    exact hr1.symm.trans hr2

/-- Slot links of the same run have pairwise disjoint interiors `[d, e]`. -/
lemma slotLink_disjoint_interiors {R d₁ e₁ d₂ e₂ : ℕ}
    (h1 : (d₁, e₁) ∈ S.runSlotLinks R) (h2 : (d₂, e₂) ∈ S.runSlotLinks R)
    (hne : (d₁, e₁) ≠ (d₂, e₂)) : e₁ ≤ d₂ ∨ e₂ ≤ d₁ :=
  adjPairs_interiors_disjoint (S.repList_pairwise_lt R)
    (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2) hne

/-- Two lengths in `runDom R` that are adjacent in `slotDom l` are also adjacent in `runDom R`. -/
lemma adjPairs_slotDom_in_runDom {R : ℕ} {l : Fin S.n} (hlR : S.runId l = R) {a b : ℕ}
    (h : (a, b) ∈ adjPairs (S.sortByKey (S.slotDom l))) :
    (a, b) ∈ adjPairs (S.sortByKey (S.runDom R)) := by
  have hpart : S.sortByKey (S.runDom R) =
      (S.sortByKey (S.runDom R)).filter (fun x => decide (S.slot x < l)) ++
      (S.sortByKey (S.runDom R)).filter (fun x => decide (S.slot x = l)) ++
      (S.sortByKey (S.runDom R)).filter (fun x => decide (l < S.slot x)) := by
    have h1 := S.sortByKey_append_of_lt (F := S.runDom R) (p := fun x => S.slot x < l)
      (fun x hx y hy hxl hyl => by
        by_contra hn; push Not at hn
        exact hyl (lt_of_le_of_lt (S.slot_mono (Finset.mem_filter.mp (show y ∈ S.dom.filter _ from hy)).1 (Finset.mem_filter.mp (show x ∈ S.dom.filter _ from hx)).1 hn) hxl))
    have h2 := S.sortByKey_append_of_lt (F := (S.runDom R).filter (fun x => ¬ S.slot x < l))
      (p := fun x => S.slot x = l)
      (fun x hx y hy hxe hyn => by
        simp only [Finset.mem_filter, runDom] at hx hy
        have hly : l < S.slot y := lt_of_le_of_ne (not_lt.mp hy.2) (Ne.symm hyn)
        by_contra hn; push Not at hn
        have := S.slot_mono hy.1.1 hx.1.1 hn
        rw [hxe] at this; exact not_le_of_gt hly this)
    have hfeq : ((S.runDom R).filter (fun x => ¬ S.slot x < l)).filter (fun x => S.slot x = l) =
        S.slotDom l := by
      ext x; simp only [Finset.mem_filter, runDom, slotDom]
      constructor
      · rintro ⟨⟨⟨hx, _⟩, _⟩, hxl⟩; exact ⟨hx, hxl⟩
      · rintro ⟨hx, hxl⟩; exact ⟨⟨⟨hx, hxl ▸ hlR⟩, by rw [hxl]; exact lt_irrefl l⟩, hxl⟩
    have hfilter_eq : (S.sortByKey (S.runDom R)).filter (fun x => decide (S.slot x < l)) ++
        (S.sortByKey (S.runDom R)).filter (fun x => decide (S.slot x = l)) ++
        (S.sortByKey (S.runDom R)).filter (fun x => decide (l < S.slot x)) =
        S.sortByKey ((S.runDom R).filter (fun x => S.slot x < l)) ++
        S.sortByKey (((S.runDom R).filter (fun x => ¬ S.slot x < l)).filter (fun x => S.slot x = l)) ++
        S.sortByKey (((S.runDom R).filter (fun x => ¬ S.slot x < l)).filter (fun x => ¬ S.slot x = l)) := by
      rw [S.sortByKey_filter, S.sortByKey_filter, S.sortByKey_filter]
      congr 1
      · congr 1; congr 1; ext x; simp only [Finset.mem_filter]; exact ⟨fun ⟨hx, he⟩ => ⟨⟨hx, by rw [he]; exact lt_irrefl _⟩, he⟩, fun ⟨⟨hx, _⟩, he⟩ => ⟨hx, he⟩⟩
      · congr 1; ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx, hlx⟩ => ⟨⟨hx, not_lt.mpr (le_of_lt hlx)⟩, ne_of_gt hlx⟩,
               fun ⟨⟨hx, hnl⟩, hne⟩ => ⟨hx, lt_of_le_of_ne (not_lt.mp hnl) (Ne.symm hne)⟩⟩
    rw [hfilter_eq, List.append_assoc, ← h2, ← h1]
  rw [hpart]
  have hmid : (S.sortByKey (S.runDom R)).filter (fun x => decide (S.slot x = l)) =
      S.sortByKey (S.slotDom l) := by
    rw [S.sortByKey_filter]; congr 1
    ext x; simp only [Finset.mem_filter, runDom, slotDom]
    constructor
    · rintro ⟨⟨hx, _⟩, hxl⟩; exact ⟨hx, hxl⟩
    · rintro ⟨hx, hxl⟩; exact ⟨⟨hx, hxl ▸ hlR⟩, hxl⟩
  rw [hmid]
  rcases mem_adjPairs_iff_split.mp h with ⟨u, v, huv⟩
  rw [mem_adjPairs_iff_split]
  exact ⟨(S.sortByKey (S.runDom R)).filter (fun x => decide (S.slot x < l)) ++ u,
    v ++ (S.sortByKey (S.runDom R)).filter (fun x => decide (l < S.slot x)),
    by simp [huv, List.append_assoc]⟩

/-! ## Counting inequality (1) -/

private lemma numRuns_of_sublist_len_add {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} {l₁ l₂ : List α}, l₁.Sublist l₂ → l₂.length = l₁.length + k →
      numRuns l₂ ≤ numRuns l₁ + 2 * k
  | 0, l₁, l₂, hs, hlen => by
    have heq : l₁ = l₂ := hs.eq_of_length (by omega)
    subst heq; omega
  | k + 1, l₁, l₂, hs, hlen => by
    have hlt_len : l₁.length < l₂.length := by omega
    have hsplit : ∃ (u v : List α) (x : α), l₂ = u ++ [x] ++ v ∧ l₁.Sublist (u ++ v) := by
      clear hlen
      have aux : ∀ {a b : List α}, a.Sublist b → a.length < b.length →
          ∃ u v x, b = u ++ [x] ++ v ∧ a.Sublist (u ++ v) := by
        intro a b hab
        induction hab with
        | slnil => intro h; omega
        | cons x h ih =>
          rename_i a b
          intro _
          exact ⟨[], b, x, by simp, h⟩
        | cons_cons x h ih =>
          rename_i a b
          intro hlt
          simp only [List.length_cons] at hlt
          rcases ih (by omega) with ⟨u, v, y, rfl, hs⟩
          exact ⟨x :: u, v, y, by simp [List.append_assoc], hs.cons_cons x⟩
      exact aux hs hlt_len
    rcases hsplit with ⟨u, v, x, rfl, hs'⟩
    have hlen' : (u ++ v).length = l₁.length + k := by
      simp [List.length_append] at hlen ⊢; omega
    have h1 : numRuns (u ++ [x] ++ v) ≤ numRuns (u ++ v) + 2 := by
      simpa [List.append_assoc] using numRuns_insert_le_add_two x u v
    have h2 := numRuns_of_sublist_len_add hs' hlen'
    omega

private lemma sublist_sorted_of_perm_sublist {α : Type*} [LinearOrder α]
    {a b c : List α} (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·))
    (hperm : b.Perm (a ++ c)) : a.Sublist b := by
  have aux : ∀ (l₁ l₂ : List α), l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) →
      (∀ x, l₁.count x ≤ l₂.count x) → l₁.Sublist l₂ := by
    intro l₁
    induction l₁ with
    | nil => intros; exact List.nil_sublist _
    | cons x xs ih =>
      intro l₂ hl₁ hl₂ hcnt
      induction l₂ with
      | nil =>
        have := hcnt x; simp at this
      | cons y ys ihy =>
        simp only [List.pairwise_cons] at hl₁ hl₂
        by_cases hxy : x = y
        · subst hxy
          refine List.Sublist.cons_cons x (ih ys hl₁.2 hl₂.2 ?_)
          intro z
          have := hcnt z
          simp only [List.count_cons] at this
          omega
        · have hxl2 : x ∈ y :: ys := by
            by_contra hnm
            have hc0 : (y :: ys).count x = 0 := List.count_eq_zero.mpr hnm
            have := hcnt x
            simp only [List.count_cons_self] at this
            omega
          have hxy_lt : y < x := by
            rcases List.mem_cons.mp hxl2 with rfl | hmem
            · exact (hxy rfl).elim
            · exact lt_of_le_of_ne (hl₂.1 x hmem) (Ne.symm hxy)
          have hcnt' : ∀ z, (x :: xs).count z ≤ ys.count z := by
            intro z
            have := hcnt z
            by_cases hzy : z = y
            · subst hzy
              have hnot : z ∉ x :: xs := by
                intro hm
                rcases List.mem_cons.mp hm with rfl | hxm
                · exact hxy rfl
                · exact not_lt_of_ge (hl₁.1 z hxm) hxy_lt
              simp [List.count_eq_zero.mpr hnot]
            · have hne_beq : (y == z) = false := beq_false_of_ne (Ne.symm hzy)
              simpa [List.count_cons, hne_beq] using this
          exact List.Sublist.cons y (ihy hl₂.2 hcnt')
  refine aux a b ha hb ?_
  intro x
  rw [hperm.count_eq, List.count_append]
  omega

/-- Counting inequality (1): `r(T') ≤ r + 2S + M + 4`. -/
theorem counting_1 :
    bwtRuns S.newWord ≤ S.r + 2 * S.activeSlots.card + S.colorLinks.card + 4 := by
  let slotList : Fin S.n → List ℕ := fun l => S.sortByKey (S.slotDom l)
  let slotBlock : Fin S.n → List α := fun l => (slotList l).map S.c
  let bs : List (List α) := (List.finRange S.n).map slotBlock
  let xs : List α := S.oldColList
  have hlen_bs_xs : bs.length = xs.length := by
    simp [bs, xs, S.oldColList_length]
  -- Bound numSwitches (spliceBlocks bs xs)
  have hsplice : numSwitches (spliceBlocks bs xs) ≤
      numSwitches xs +
        (List.zipWith (fun b x => if ∀ c ∈ b, c = x then 0 else numSwitches b + 2) bs xs).sum := by
    simpa using numSwitches_spliceBlocks_le [] bs xs hlen_bs_xs
  have hxs_eq : xs = (List.finRange S.n).map S.oldCol := by
    simp [xs, oldColList]
  have hzip_eq :
      (List.zipWith (fun b x => if ∀ c ∈ b, c = x then 0 else numSwitches b + 2) bs xs) =
      (List.finRange S.n).map (fun l =>
        if ∀ ch ∈ slotBlock l, ch = S.oldCol l then 0 else numSwitches (slotBlock l) + 2) := by
    rw [hxs_eq]
    simp only [bs, List.zipWith_map_left, List.zipWith_map_right]
    clear hlen_bs_xs hsplice hxs_eq
    induction List.finRange S.n with
    | nil => simp
    | cons l ls ih => simp
  have hsum_le :
      (List.zipWith (fun b x => if ∀ c ∈ b, c = x then 0 else numSwitches b + 2) bs xs).sum ≤
        S.colorLinks.card + 2 * S.activeSlots.card := by
    rw [hzip_eq]
    have heq_sum :
        ((List.finRange S.n).map (fun l =>
          if ∀ ch ∈ slotBlock l, ch = S.oldCol l then 0 else numSwitches (slotBlock l) + 2)).sum =
        ∑ l : Fin S.n,
          (if ∀ ch ∈ slotBlock l, ch = S.oldCol l then 0 else numSwitches (slotBlock l) + 2) := by
      have hnd : (List.finRange S.n).Nodup := List.nodup_finRange S.n
      rw [← List.sum_toFinset _ hnd]
      congr 1
      ext l; simp
    rw [heq_sum]
    have hterm : ∀ l : Fin S.n,
        (if ∀ ch ∈ slotBlock l, ch = S.oldCol l then 0 else numSwitches (slotBlock l) + 2) ≤
        if l ∈ S.activeSlots then (S.slotColorLinks l).card + 2 else 0 := by
      intro l
      by_cases hl : l ∈ S.activeSlots
      · simp only [hl, ite_true]
        split_ifs
        · omega
        · have := S.slotColorLinks_card_eq l
          change numSwitches ((S.sortByKey (S.slotDom l)).map S.c) + 2 ≤ (S.slotColorLinks l).card + 2
          rw [numSwitches_map_eq_adjPairs_count, ← this]
      · simp only [hl, ite_false]
        have hall : ∀ ch ∈ slotBlock l, ch = S.oldCol l := by
          intro ch hch
          simp only [slotBlock, slotList, List.mem_map, S.sortByKey_mem] at hch
          rcases hch with ⟨d, hd, rfl⟩
          simp only [slotDom, Finset.mem_filter] at hd
          by_contra hne
          apply hl
          have hmis : S.isMismatch d := ⟨hd.1, by rw [hd.2]; exact hne⟩
          exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd.1, hmis⟩, hd.2⟩
        rw [ite_eq_left hall]
    calc ∑ l : Fin S.n,
          (if ∀ ch ∈ slotBlock l, ch = S.oldCol l then 0 else numSwitches (slotBlock l) + 2)
        ≤ ∑ l : Fin S.n, (if l ∈ S.activeSlots then (S.slotColorLinks l).card + 2 else 0) :=
          Finset.sum_le_sum (fun l _ => hterm l)
      _ = ∑ l ∈ S.activeSlots, ((S.slotColorLinks l).card + 2) := by
          rw [← Finset.sum_filter]
          congr 1; ext l; simp
      _ = (∑ l ∈ S.activeSlots, (S.slotColorLinks l).card) + 2 * S.activeSlots.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const]; simp [mul_comm]
      _ = S.colorLinks.card + 2 * S.activeSlots.card := by
          rw [S.colorLinks_card_eq_sum]
  -- domRows and its sublist relation to spliceBlocks
  let domRows : List ℕ := (List.finRange S.n).flatMap slotList
  have hsub_splice : (domRows.map S.c).Sublist (spliceBlocks bs xs) := by
    have haux : ∀ (ls : List (Fin S.n)),
        ((ls.flatMap slotList).map S.c).Sublist
          (spliceBlocks (ls.map slotBlock) (ls.map S.oldCol)) := by
      intro ls
      induction ls with
      | nil => simp [spliceBlocks]
      | cons l ls ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, spliceBlocks]
        have h1 : (slotList l).map S.c = slotBlock l := rfl
        rw [h1]
        have : slotBlock l ++ ((ls.flatMap slotList).map S.c) =
            slotBlock l ++ [] ++ ((ls.flatMap slotList).map S.c) := by simp
        rw [this]
        have := (List.Sublist.refl (slotBlock l)).append
          ((List.nil_sublist [S.oldCol l]).append ih)
        simpa [List.append_assoc] using this
    rw [hxs_eq]
    exact haux (List.finRange S.n)
  have hdom_runs_le : numRuns (domRows.map S.c) ≤
      S.r + 2 * S.activeSlots.card + S.colorLinks.card := by
    have hne_xs : xs ≠ [] := by
      intro h; have := congrArg List.length h; simp [xs, S.oldColList_length] at this
      have := S.n_pos; omega
    have hne_sp : spliceBlocks bs xs ≠ [] := by
      intro h
      have hsub_xs : xs.Sublist (spliceBlocks bs xs) := by
        rw [hxs_eq]
        have aux2 : ∀ (ls : List (Fin S.n)),
            (ls.map S.oldCol).Sublist (spliceBlocks (ls.map slotBlock) (ls.map S.oldCol)) := by
          intro ls
          induction ls with
          | nil => simp [spliceBlocks]
          | cons l ls ih =>
            simp only [List.map_cons, spliceBlocks]
            have : S.oldCol l :: ls.map S.oldCol = [] ++ [S.oldCol l] ++ ls.map S.oldCol := by simp
            rw [this]
            have := (List.nil_sublist (slotBlock l)).append ((List.Sublist.refl [S.oldCol l]).append ih)
            simpa [List.append_assoc] using this
        exact aux2 (List.finRange S.n)
      rw [h] at hsub_xs
      exact hne_xs (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsub_xs.length_le))
    have h1 := numRuns_sublist_le hsub_splice
    have h2 := numRuns_eq_switches_add_one hne_sp
    have h3 := numRuns_eq_switches_add_one hne_xs
    rw [S.r_eq_numRuns]
    change numRuns (domRows.map S.c) ≤ numRuns xs + 2 * S.activeSlots.card + S.colorLinks.card
    omega
  -- Relate domRows to rotations of S.newWord
  let rotOf : ℕ → List α := fun i => S.newWord.rotate i
  let domRots : List (List α) := domRows.map (fun d => rotOf (S.m - d))
  have hdom_mem_iff : ∀ d, d ∈ domRows ↔ d ∈ S.dom := by
    intro d
    simp only [domRows, slotList, List.mem_flatMap, List.mem_finRange, true_and,
      S.sortByKey_mem, slotDom, Finset.mem_filter]
    constructor
    · rintro ⟨_, hd, _⟩; exact hd
    · intro hd; exact ⟨S.slot d, hd, rfl⟩
  have hdom_nodup : domRows.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun l _ => S.sortByKey_nodup _, ?_⟩
    refine (List.nodup_finRange S.n).pairwise_of_forall_ne ?_
    intro l₁ _ l₂ _ hne
    intro d hd₁ hd₂
    rw [S.sortByKey_mem] at hd₁ hd₂
    simp only [slotDom, Finset.mem_filter] at hd₁ hd₂
    exact hne (hd₁.2.symm.trans hd₂.2)
  have hdom_perm_Ico : domRows.Perm (List.range' 1 (S.m - 1)) := by
    refine (List.perm_ext_iff_of_nodup hdom_nodup List.nodup_range').mpr ?_
    intro d; rw [hdom_mem_iff, S.mem_dom_iff, List.mem_range'_1]; have := S.m_pos; omega
  have hnew_len : S.newWord.length = S.m + S.b.length := by simp [newWord, m]
  have hnew_pos : 0 < S.newWord.length := by rw [hnew_len]; have := S.m_pos; omega
  have hrot_rep : ∀ d ∈ S.dom,
      repeatInf (rotOf (S.m - d)) (by simp [rotOf]; exact hnew_pos) = S.k d := by
    intro d hd
    have hdm := (S.mem_dom_iff.mp hd)
    have hdecomp : S.newWord = S.U.take (S.m - d) ++ (S.s d ++ S.b) := by
      rw [newWord, ← List.append_assoc, S.s_append_eq_U d]
    have htlen : (S.U.take (S.m - d)).length = S.m - d := by
      rw [List.length_take]; change min (S.m - d) S.m = S.m - d; omega
    have hrot_eq : rotOf (S.m - d) = S.s d ++ (S.b ++ S.U.take (S.m - d)) := by
      change S.newWord.rotate (S.m - d) = _
      rw [hdecomp]
      conv_lhs => arg 2; rw [← htlen]
      rw [List.rotate_append_length_eq, List.append_assoc]
    have hbu_eq : (S.b ++ S.U.take (S.m - d)) ++ S.s d = S.b ++ S.U := by
      rw [List.append_assoc, S.s_append_eq_U d]
    have hpos1 : 0 < (S.s d ++ (S.b ++ S.U.take (S.m - d))).length := by
      rw [← hrot_eq]; simp [rotOf]; exact hnew_pos
    have hpos2 : 0 < (S.b ++ S.U).length := by
      simp [List.length_append]; have := S.m_pos; unfold m at this; omega
    have h1 : repeatInf (rotOf (S.m - d)) (by simp [rotOf]; exact hnew_pos) =
        repeatInf (S.s d ++ (S.b ++ S.U.take (S.m - d))) hpos1 := by
      ext i; simp [repeatInf, hrot_eq]
    rw [h1, repeatInf_append_rotate (S.s d) (S.b ++ S.U.take (S.m - d)) hpos1]
    change prepend (S.s d) _ = prepend (S.s d) (repeatInf (S.b ++ S.U) hpos2)
    congr 1; ext i; simp [repeatInf, hbu_eq]
  have hrot_last : ∀ d ∈ S.dom,
      (rotOf (S.m - d)).getLast (by simp [rotOf]; exact List.ne_nil_of_length_pos hnew_pos) = S.c d := by
    intro d hd
    have hdm := S.mem_dom_iff.mp hd
    have hdecomp : S.newWord = S.U.take (S.m - d) ++ (S.s d ++ S.b) := by
      rw [newWord, ← List.append_assoc, S.s_append_eq_U d]
    have htlen : (S.U.take (S.m - d)).length = S.m - d := by
      rw [List.length_take]; change min (S.m - d) S.m = S.m - d; omega
    have hrot_eq : rotOf (S.m - d) = (S.s d ++ S.b) ++ S.U.take (S.m - d) := by
      change S.newWord.rotate (S.m - d) = _
      rw [hdecomp]
      conv_lhs => arg 2; rw [← htlen]
      rw [List.rotate_append_length_eq]
    have htne : S.U.take (S.m - d) ≠ [] := by
      intro h; have := congrArg List.length h; rw [htlen] at this; simp at this; omega
    have hlast_eq : (rotOf (S.m - d)).getLast (by simp [rotOf]; exact List.ne_nil_of_length_pos hnew_pos) =
        (S.U.take (S.m - d)).getLast htne := by
      calc (rotOf (S.m - d)).getLast _
          = ((S.s d ++ S.b) ++ S.U.take (S.m - d)).getLast (by simp [htne]) := by congr 1
        _ = (S.U.take (S.m - d)).getLast htne := List.getLast_append_of_ne_nil _ htne
    rw [hlast_eq, S.c_eq_getElem hd, List.getLast_eq_getElem]
    simp only [List.getElem_take, htlen]
  have hdomRots_sorted : domRots.Pairwise (· ≤ ·) := by
    have hdom_sorted : domRows.Pairwise (fun d e => S.k d ≤ S.k e) := by
      refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
      · intro l _
        exact (S.sortByKey_pairwise (S.slotDom l)).imp (fun h => by
          rcases h with hlt | ⟨heq, _⟩
          · exact le_of_lt hlt
          · exact le_of_eq heq)
      · have hfr : (List.finRange S.n).Pairwise (· < ·) := List.pairwise_lt_finRange S.n
        exact hfr.imp (fun {l₁ l₂} hlt d hd e he => by
          rw [S.sortByKey_mem] at hd he
          simp only [slotDom, Finset.mem_filter] at hd he
          have hd_le : S.k d ≤ S.oldKey l₁ := by rw [← hd.2]; exact S.slot_spec hd.1
          have hl_lt : S.oldKey l₁ < S.k e := S.oldKey_lt_k_of_lt_slot he.1 (by rw [he.2]; exact hlt)
          exact le_of_lt (lt_of_le_of_lt hd_le hl_lt))
    refine List.pairwise_map.mpr ?_
    refine (hdom_sorted.imp_of_mem ?_)
    intro d e hd he hk
    have hdm := (hdom_mem_iff d).mp hd
    have hem := (hdom_mem_iff e).mp he
    refine list_le_of_repeatInf_le_eq_len
      (by simp [rotOf]; exact hnew_pos)
      (by simp [rotOf]; exact hnew_pos)
      (by simp [rotOf]) ?_
    rw [hrot_rep d hdm, hrot_rep e hem]
    exact hk
  -- Extra rotations
  let extraIdxs : List ℕ := if S.b.length = 0 then [0] else [0, S.m]
  let extraRots : List (List α) := extraIdxs.map rotOf
  have hextra_len : extraRots.length ≤ 2 := by
    simp only [extraRots, extraIdxs]; split_ifs <;> simp
  have hidxs_perm : (domRows.map (fun d => S.m - d) ++ extraIdxs).Perm (List.range S.newWord.length) := by
    have h1 : (domRows.map (fun d => S.m - d)).Perm (List.range' 1 (S.m - 1)) := by
      have hico := (hdom_perm_Ico.map (fun d => S.m - d))
      refine hico.trans ?_
      have hnod : ((List.range' 1 (S.m - 1)).map (fun d => S.m - d)).Nodup := by
        refine List.Nodup.map_on ?_ List.nodup_range'
        intro x hx y hy hxy
        simp only [List.mem_range'] at hx hy; omega
      refine (List.perm_ext_iff_of_nodup hnod List.nodup_range').mpr ?_
      intro i
      simp only [List.mem_map, List.mem_range'_1]
      constructor
      · rintro ⟨d, ⟨h1, h2⟩, rfl⟩; exact ⟨by omega, by omega⟩
      · intro ⟨h1, h2⟩; exact ⟨S.m - i, ⟨by omega, by omega⟩, by omega⟩
    have h2 : (List.range' 1 (S.m - 1) ++ extraIdxs).Perm (List.range S.newWord.length) := by
      have hnd1 : (List.range' 1 (S.m - 1) ++ extraIdxs).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_range', ?_, ?_⟩
        · simp only [extraIdxs]; split_ifs <;> simp; exact ne_of_lt S.m_pos
        · intro i hi j hj heq
          subst heq
          simp only [List.mem_range'] at hi
          simp only [extraIdxs] at hj
          split_ifs at hj <;> simp at hj <;> omega
      refine (List.perm_ext_iff_of_nodup hnd1 List.nodup_range).mpr ?_
      intro i
      simp only [List.mem_append, List.mem_range'_1, List.mem_range, extraIdxs, hnew_len]
      have hb := S.hb
      have hm := S.m_pos
      by_cases h0 : S.b.length = 0
      · simp only [h0, ite_true, List.mem_cons, List.not_mem_nil, or_false, Nat.add_zero]; omega
      · simp only [h0, ite_false, List.mem_cons, List.not_mem_nil, or_false]; omega
    exact (h1.append_right extraIdxs).trans h2
  have hrot_perm : (sortedRotations S.newWord).Perm (domRots ++ extraRots) := by
    have h := (sortedRotations_perm S.newWord)
    refine h.trans ?_
    simp only [rotations]
    have hm := hidxs_perm.symm.map rotOf
    simpa [domRots, extraRots, rotOf, List.map_append, List.map_map, Function.comp_def] using hm
  have hsub_rots : domRots.Sublist (sortedRotations S.newWord) :=
    sublist_sorted_of_perm_sublist hdomRots_sorted (sortedRotations_pairwise S.newWord) hrot_perm
  have hlen_rots : (sortedRotations S.newWord).length = domRots.length + extraRots.length := by
    rw [hrot_perm.length_eq, List.length_append]
  have hsub_bwt : (domRows.map S.c).Sublist (bwt S.newWord) := by
    let dflt : α := (S.newWord.getLast (by intro h; simp [h] at hnew_pos))
    have heq_bwt : bwt S.newWord = (sortedRotations S.newWord).map (fun w => w.getLastD dflt) :=
      bwt_eq_map_getLastD hnew_pos dflt
    have heq_dom : domRows.map S.c = domRots.map (fun w => w.getLastD dflt) := by
      simp only [domRots, List.map_map, Function.comp_def]
      refine List.map_congr_left ?_
      intro d hd
      have hdm := (hdom_mem_iff d).mp hd
      have hne : rotOf (S.m - d) ≠ [] := by
        intro h; have := congrArg List.length h; rw [length_rotate_eq] at this; exact absurd this (Nat.ne_of_gt hnew_pos)
      have aux : ∀ (l : List α) (hl : l ≠ []), l.getLastD dflt = l.getLast hl := by
        intro l hl; cases l with
        | nil => exact absurd rfl hl
        | cons a t => simp [List.getLastD]
      rw [aux _ hne, hrot_last d hdm]
    rw [heq_dom, heq_bwt]
    exact hsub_rots.map _
  have hlen_bwt : (bwt S.newWord).length = (domRows.map S.c).length + extraRots.length := by
    rw [bwt_length, List.length_map]
    have h1 := hlen_rots
    simp only [domRots, List.length_map] at h1
    have h2 : (sortedRotations S.newWord).length = S.newWord.length := by
      rw [(sortedRotations_perm S.newWord).length_eq]; simp [rotations]
    omega
  have hbwt_le := numRuns_of_sublist_len_add hsub_bwt hlen_bwt
  rw [bwtRuns]
  omega

end Setup

/-! ## Main reduction from `SingleEdit T T'` -/

private lemma repeatInf_map_toDual_le {α : Type*} [LinearOrder α]
    {x y : List α} (hx : 0 < x.length) (hy : 0 < y.length)
    (h : repeatInf y hy ≤ repeatInf x hx) :
    repeatInf (x.map OrderDual.toDual) (by simp [hx]) ≤
      repeatInf (y.map OrderDual.toDual) (by simp [hy]) := by
  by_contra hlt
  push Not at hlt
  rw [ωWord.lt_iff] at hlt
  rcases hlt with ⟨i, hpre, hlti⟩
  have hrev : repeatInf x hx < repeatInf y hy := by
    rw [ωWord.lt_iff]
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      have hj' := hpre j hj
      simp only [repeatInf_apply, List.getElem_map, List.length_map] at hj'
      exact (OrderDual.toDual.injective hj').symm
    · simp only [repeatInf_apply, List.getElem_map, List.length_map] at hlti
      exact hlti
  exact not_le_of_gt hrev h

/-- Reduce any single edit `SingleEdit T T'` (with `2 ≤ T.length`) to a canonical `Setup`. -/
theorem reduce_single_edit {α : Type*} [LinearOrder α]
    (T T' : List α) (h_len : 2 ≤ T.length) (h_edit : SingleEdit T T') :
    (∃ S : Setup α, S.n = T.length ∧ bwtRuns S.oldWord = bwtRuns T ∧ bwtRuns S.newWord = bwtRuns T') ∨
    (∃ S : Setup (OrderDual α), S.n = T.length ∧ bwtRuns S.oldWord = bwtRuns T ∧ bwtRuns S.newWord = bwtRuns T') := by
  have mk : ∀ (U a b : List α), 1 ≤ U.length → a.length ≤ 1 → b.length ≤ 1 →
      (U ++ a).length = T.length →
      bwtRuns (U ++ a) = bwtRuns T → bwtRuns (U ++ b) = bwtRuns T' →
      (∃ S : Setup α, S.n = T.length ∧ bwtRuns S.oldWord = bwtRuns T ∧ bwtRuns S.newWord = bwtRuns T') ∨
      (∃ S : Setup (OrderDual α), S.n = T.length ∧ bwtRuns S.oldWord = bwtRuns T ∧ bwtRuns S.newWord = bwtRuns T') := by
    intro U a b hm ha hb hlen hro hrn
    by_cases hXV : repeatInf (b ++ U) (by simp; omega) ≤ repeatInf (a ++ U) (by simp; omega)
    · left
      exact ⟨⟨U, a, b, hm, ha, hb, hXV⟩, hlen, hro, hrn⟩
    · right
      have hle : repeatInf (a ++ U) (by simp; omega) ≤ repeatInf (b ++ U) (by simp; omega) :=
        le_of_not_ge hXV
      have hdual := repeatInf_map_toDual_le (by simp; omega) (by simp; omega) hle
      refine ⟨⟨U.map OrderDual.toDual, a.map OrderDual.toDual, b.map OrderDual.toDual,
        by simp [hm], by simp [ha], by simp [hb], ?_⟩, ?_, ?_, ?_⟩
      · simpa [List.map_append] using hdual
      · simp [Setup.n, List.length_append] at hlen ⊢; exact hlen
      · simp only [Setup.oldWord, ← List.map_append, bwtRuns_orderDual]; exact hro
      · simp only [Setup.newWord, ← List.map_append, bwtRuns_orderDual]; exact hrn
  cases h_edit with
  | insert u v c =>
    refine mk (v ++ u) [] [c] (by simp at h_len ⊢; omega) (by simp) (by simp)
      (by simp; omega) ?_ ?_
    · have h := bwtRuns_rotate (u ++ v) u.length
      rw [List.rotate_append_length_eq] at h
      simpa using h
    · have h := bwtRuns_rotate (u ++ [c] ++ v) (u.length + 1)
      have heq : (u ++ [c] ++ v).rotate (u.length + 1) = v ++ u ++ [c] := by
        have hl : (u ++ [c]).length = u.length + 1 := by simp
        rw [← hl, List.rotate_append_length_eq, List.append_assoc]
      rw [heq] at h; exact h
  | delete u v c =>
    refine mk (v ++ u) [c] [] (by simp at h_len ⊢; omega) (by simp) (by simp)
      (by simp; omega) ?_ ?_
    · have h := bwtRuns_rotate (u ++ [c] ++ v) (u.length + 1)
      have heq : (u ++ [c] ++ v).rotate (u.length + 1) = v ++ u ++ [c] := by
        have hl : (u ++ [c]).length = u.length + 1 := by simp
        rw [← hl, List.rotate_append_length_eq, List.append_assoc]
      rw [heq] at h; exact h
    · have h := bwtRuns_rotate (u ++ v) u.length
      rw [List.rotate_append_length_eq] at h
      simpa using h
  | subst u v c c' =>
    refine mk (v ++ u) [c] [c'] (by simp at h_len ⊢; omega) (by simp) (by simp)
      (by simp; omega) ?_ ?_
    · have h := bwtRuns_rotate (u ++ [c] ++ v) (u.length + 1)
      have heq : (u ++ [c] ++ v).rotate (u.length + 1) = v ++ u ++ [c] := by
        have hl : (u ++ [c]).length = u.length + 1 := by simp
        rw [← hl, List.rotate_append_length_eq, List.append_assoc]
      rw [heq] at h; exact h
    · have h := bwtRuns_rotate (u ++ [c'] ++ v) (u.length + 1)
      have heq : (u ++ [c'] ++ v).rotate (u.length + 1) = v ++ u ++ [c'] := by
        have hl : (u ++ [c']).length = u.length + 1 := by simp
        rw [← hl, List.rotate_append_length_eq, List.append_assoc]
      rw [heq] at h; exact h

end BWTEditBound
