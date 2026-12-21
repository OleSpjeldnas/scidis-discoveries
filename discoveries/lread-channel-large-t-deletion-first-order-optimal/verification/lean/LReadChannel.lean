/-
LReadChannel: Channel definitions, reconstruction algorithm, and Lemma 1.
Pure Std Lean 4 (no Mathlib).
-/

abbrev Word (q : Nat) := List (Fin q)

def readVec {q : Nat} (l : Nat) (w : Word q) : List (Word q) :=
  (List.range (w.length + 1 - l)).map (fun i => (w.drop i).take l)

def InDelChannel {q : Nat} (l t : Nat) (w : Word q) (R' : List (Word q)) : Prop :=
  R'.Sublist (readVec l w) ∧ R'.length + t = (readVec l w).length

def IsLReadTDelCode (q l t n : Nat) (u v : Word q) (C : List (Word q)) : Prop :=
  C.Nodup ∧
  (∀ x, x ∈ C → x.length = n) ∧
  (∀ x y R', x ∈ C → y ∈ C →
    InDelChannel l t (u ++ x ++ v) R' →
    InDelChannel l t (u ++ y ++ v) R' → x = y)

theorem isLReadTDelCode_nil (q l t n : Nat) (u v : Word q) :
    IsLReadTDelCode q l t n u v [] := by
  refine ⟨List.nodup_nil, ?_, ?_⟩
  · intro x hx
    cases hx
  · intro x y R' hx
    cases hx

def d0 (t : Nat) : Nat := t / 2

theorem readVec_length {q : Nat} (l : Nat) (w : Word q) :
    (readVec l w).length = w.length + 1 - l := by
  simp [readVec]

theorem readVec_getElem {q : Nat} (l : Nat) (w : Word q) (i : Nat)
    (hi : i < (readVec l w).length) :
    (readVec l w)[i] = (w.drop i).take l := by
  simp [readVec]

theorem readVec_elem_length {q : Nat} (l : Nat) (w : Word q) (i : Nat)
    (hi : i < (readVec l w).length) :
    ((readVec l w)[i]).length = l := by
  rw [readVec_getElem]
  rw [readVec_length] at hi
  simp only [List.length_take, List.length_drop]
  omega

def maxOverlapAux {α : Type} [DecidableEq α] (a b : List α) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if a.drop (a.length - (k + 1)) == b.take (k + 1) then k + 1
    else maxOverlapAux a b k

def maxOverlap {α : Type} [DecidableEq α] (a b : List α) : Nat :=
  maxOverlapAux a b (min a.length b.length)

theorem maxOverlapAux_le {α : Type} [DecidableEq α] (a b : List α) :
    ∀ k, maxOverlapAux a b k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    simp only [maxOverlapAux]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (maxOverlapAux_le a b k) (Nat.le_succ k)

theorem maxOverlap_le_left {α : Type} [DecidableEq α] (a b : List α) :
    maxOverlap a b ≤ a.length :=
  Nat.le_trans (maxOverlapAux_le a b _) (Nat.min_le_left _ _)

theorem maxOverlap_le_right {α : Type} [DecidableEq α] (a b : List α) :
    maxOverlap a b ≤ b.length :=
  Nat.le_trans (maxOverlapAux_le a b _) (Nat.min_le_right _ _)

theorem maxOverlapAux_eq {α : Type} [DecidableEq α] (a b : List α) :
    ∀ k, a.drop (a.length - maxOverlapAux a b k) = b.take (maxOverlapAux a b k)
  | 0 => by simp [maxOverlapAux]
  | k + 1 => by
    simp only [maxOverlapAux]
    split
    · rename_i h
      exact beq_iff_eq.mp h
    · exact maxOverlapAux_eq a b k

theorem maxOverlap_eq {α : Type} [DecidableEq α] (a b : List α) :
    a.drop (a.length - maxOverlap a b) = b.take (maxOverlap a b) :=
  maxOverlapAux_eq a b _

theorem le_maxOverlapAux {α : Type} [DecidableEq α] (a b : List α) :
    ∀ k j, j ≤ k → a.drop (a.length - j) = b.take j → j ≤ maxOverlapAux a b k
  | 0, j, hjk, _ => by omega
  | k + 1, j, hjk, heq => by
    simp only [maxOverlapAux]
    split
    · exact hjk
    · rename_i hne
      have hj : j ≤ k := by
        if hjeq : j = k + 1 then
          subst hjeq
          exact absurd (beq_iff_eq.mpr heq) hne
        else
          omega
      exact le_maxOverlapAux a b k j hj heq

theorem le_maxOverlap {α : Type} [DecidableEq α] (a b : List α) (j : Nat)
    (hjl : j ≤ a.length) (hjr : j ≤ b.length)
    (heq : a.drop (a.length - j) = b.take j) :
    j ≤ maxOverlap a b :=
  le_maxOverlapAux a b (min a.length b.length) j (Nat.le_min.mpr ⟨hjl, hjr⟩) heq

def reconstruct {α : Type} [DecidableEq α] : List (List α) → List α
  | [] => []
  | [r] => r
  | r1 :: r2 :: rs =>
    let k := maxOverlap r1 r2
    r1.take (r1.length - k) ++ reconstruct (r2 :: rs)

theorem list_getElem_le_sum : ∀ (ds : List Nat) (i : Nat) (hi : i < ds.length),
    ds[i] ≤ ds.sum
  | [], i, hi => by simp at hi
  | d :: ds, 0, _ => by simp
  | d :: ds, i + 1, hi => by
    simp only [List.getElem_cons_succ, List.sum_cons]
    have h := list_getElem_le_sum ds i (by simpa using hi)
    omega

theorem list_sum_two_le : ∀ (ds : List Nat) (j1 j2 : Nat)
    (hj1 : j1 < ds.length) (hj2 : j2 < ds.length) (_ : j1 ≠ j2),
    ds[j1] + ds[j2] ≤ ds.sum
  | [], j1, _, hj1, _, _ => by simp at hj1
  | d :: ds, 0, 0, _, _, hne => (hne rfl).elim
  | d :: ds, 0, j2 + 1, _, hj2, _ => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
    have h := list_getElem_le_sum ds j2 (by simpa using hj2)
    omega
  | d :: ds, j1 + 1, 0, hj1, _, _ => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
    have h := list_getElem_le_sum ds j1 (by simpa using hj1)
    omega
  | d :: ds, j1 + 1, j2 + 1, hj1, hj2, hne => by
    simp only [List.getElem_cons_succ, List.sum_cons]
    have h := list_sum_two_le ds j1 j2 (by simpa using hj1) (by simpa using hj2) (by omega)
    omega

theorem at_most_one_bad_burst (t : Nat) (ds : List Nat) (hsum : ds.sum ≤ t)
    (j1 j2 : Nat) (hj1 : j1 < ds.length) (hj2 : j2 < ds.length)
    (hb1 : d0 t < ds[j1]) (hb2 : d0 t < ds[j2]) :
    j1 = j2 := by
  if heq : j1 = j2 then
    exact heq
  else
    have htwo := list_sum_two_le ds j1 j2 hj1 hj2 heq
    simp only [d0] at hb1 hb2
    omega

def IsSublistAt {α : Type} (l1 l2 : List α) (idxs : List Nat) : Prop :=
  idxs.length = l1.length ∧
  idxs.Pairwise (· < ·) ∧
  ∀ k (hk : k < idxs.length), ∃ (h1 : k < l1.length) (h2 : idxs[k] < l2.length),
    l1[k] = l2[idxs[k]]

theorem sublist_exists_indices {α : Type} : ∀ {l1 l2 : List α},
    l1.Sublist l2 → ∃ idxs, IsSublistAt l1 l2 idxs
  | _, _, List.Sublist.slnil => by
    refine ⟨[], rfl, List.Pairwise.nil, ?_⟩
    intro k hk
    simp at hk
  | _, a :: l2, List.Sublist.cons _ hsub => by
    rcases sublist_exists_indices hsub with ⟨idxs, hlen, hpw, hget⟩
    refine ⟨idxs.map (· + 1), ?_, ?_, ?_⟩
    · simp [hlen]
    · rw [List.pairwise_map]
      exact hpw.imp (fun {x y} hxy => Nat.add_lt_add_right hxy 1)
    · intro k hk
      simp only [List.length_map] at hk
      rcases hget k hk with ⟨h1, h2, heq⟩
      refine ⟨h1, by simp only [List.getElem_map, List.length_cons]
                     omega, ?_⟩
      simp [heq]
  | a :: l1, _ :: l2, List.Sublist.cons_cons _ hsub => by
    rcases sublist_exists_indices hsub with ⟨idxs, hlen, hpw, hget⟩
    refine ⟨0 :: idxs.map (· + 1), ?_, ?_, ?_⟩
    · simp [hlen]
    · refine List.Pairwise.cons ?_ ?_
      · intro x hx
        simp only [List.mem_map] at hx
        rcases hx with ⟨y, _, rfl⟩
        omega
      · rw [List.pairwise_map]
        exact hpw.imp (fun {x y} hxy => Nat.add_lt_add_right hxy 1)
    · intro k hk
      cases k with
      | zero =>
        exact ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl⟩
      | succ k' =>
        simp only [List.length_cons, List.length_map] at hk
        rcases hget k' (by omega) with ⟨h1, h2, heq⟩
        refine ⟨by simp only [List.length_cons]
                   omega,
                by simp only [List.getElem_cons_succ, List.getElem_map, List.length_cons]
                   omega, ?_⟩
        simp [heq]

theorem true_overlap_le_maxOverlap {q : Nat} (l : Nat) (w : Word q)
    (i i' : Nat) (hi : i < i') (hgap : i' - i ≤ l)
    (hi' : i' + l ≤ w.length) :
    l - (i' - i) ≤ maxOverlap ((w.drop i).take l) ((w.drop i').take l) := by
  have ha : ((w.drop i).take l).length = l := by
    simp only [List.length_take, List.length_drop]
    omega
  have hb : ((w.drop i').take l).length = l := by
    simp only [List.length_take, List.length_drop]
    omega
  apply le_maxOverlap ((w.drop i).take l) ((w.drop i').take l) (l - (i' - i)) (by omega) (by omega)
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_take, ha, hb]
    omega
  · intro r hr1 hr2
    simp only [List.getElem_drop, List.getElem_take, ha]
    congr 1
    omega

theorem false_overlap_periodic {q : Nat} (l : Nat) (w : Word q)
    (i i' k : Nat) (hi : i < i') (hi' : i' + l ≤ w.length)
    (hk : k = maxOverlap ((w.drop i).take l) ((w.drop i').take l)) :
    ∀ r (hr : r < k),
      w[i + (l - k) + r]'(by
        have hkl := maxOverlap_le_left ((w.drop i).take l) ((w.drop i').take l)
        simp only [List.length_take, List.length_drop] at hkl
        omega) =
      w[i' + r]'(by
        have hkr := maxOverlap_le_right ((w.drop i).take l) ((w.drop i').take l)
        simp only [List.length_take, List.length_drop] at hkr
        omega) := by
  have heq := maxOverlap_eq ((w.drop i).take l) ((w.drop i').take l)
  rw [← hk] at heq
  have ha : ((w.drop i).take l).length = l := by
    simp only [List.length_take, List.length_drop]
    omega
  have hkl : k ≤ l := by
    rw [hk]
    have := maxOverlap_le_left ((w.drop i).take l) ((w.drop i').take l)
    simp only [List.length_take, List.length_drop] at this
    omega
  rw [ha] at heq
  intro r hr
  have hget := congrArg (fun lst => lst[r]?) heq
  simp only [List.getElem?_drop, List.getElem?_take] at hget
  have h1 : l - k + r < l := by omega
  have h2 : i + (l - k + r) < w.length := by omega
  have h3 : r < l := by omega
  have h4 : i' + r < w.length := by omega
  simp only [h1, h3, ↓reduceIte, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h4] at hget
  simp only [hr, ↓reduceIte, Option.some.injEq] at hget
  simpa [Nat.add_assoc] using hget
