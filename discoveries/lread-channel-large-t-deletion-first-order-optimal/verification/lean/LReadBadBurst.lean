/-
  LReadBadBurst.lean
  Pure-Std Lean 4 (v4.36.0) formalization of:
  - Lemma 4 (Localized Collapse under a Single Bad Burst)
  - Lemma 5 (Collapse-Preserving Bad-Burst Single-Index Monotonicity)
-/
import LReadChannel
import LReadFineWilf
import LReadCollapse

namespace LRead

/-! ## Section 1: Auxiliary List and Check-Pattern Lemmas -/

/-- Strict monotonicity of right endpoints `P.j < Q.j` along `checkPatterns`. -/
theorem checkPatterns_j_lt_of_i_lt {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    {P Q : CheckPattern} (hP : P ∈ checkPatterns l t w) (hQ : Q ∈ checkPatterns l t w)
    (hi : P.i < Q.i) : P.j < Q.j := by
  if hlt : P.j < Q.j then exact hlt else
  exfalso
  have hle : Q.j ≤ P.j := by omega
  have hP_cp := (mem_checkPatterns_iff l t w P).mp hP
  have hQ_cp := (mem_checkPatterns_iff l t w Q).mp hQ
  have hne : P ≠ Q := fun heq => by subst heq; omega
  have hov := checkPattern_overlap_bound l t w ht P Q hP_cp hQ_cp hne
  have hov_eq : overlapLen P Q = Q.j - Q.i := by
    unfold overlapLen
    omega
  have hQ_len : LMin l t Q.p ≤ Q.j - Q.i := hQ_cp.2.2.2.2.1
  have hge_add : Q.p + P.p ≤ LMin l t Q.p := LMin_ge_add ht hP_cp.2.2.2.1
  have hP_pos := hP_cp.2.2.1
  have hQ_pos := hQ_cp.2.2.1
  have hgcd : 1 ≤ Nat.gcd P.p Q.p := Nat.gcd_pos_of_pos_left Q.p hP_pos
  omega

/-- For distinct check patterns `P, Q` with `P.i < Q.i`, `overlapLen P Q = P.j - Q.i`. -/
theorem overlapLen_eq_sub_of_i_lt {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    {P Q : CheckPattern} (hP : P ∈ checkPatterns l t w) (hQ : Q ∈ checkPatterns l t w)
    (hi : P.i < Q.i) : overlapLen P Q = P.j - Q.i := by
  have hj := checkPatterns_j_lt_of_i_lt l t w ht hP hQ hi
  unfold overlapLen
  omega

/-- Strict monotonicity of `P.j` across `checkPatterns`. -/
theorem checkPatterns_pairwise_j_lt {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    (checkPatterns l t w).Pairwise (fun P Q => P.j < Q.j) := by
  have hpw := checkPatterns_pairwise_lt l t w ht
  have haux : ∀ (ps : List CheckPattern),
      ps.Pairwise (fun P Q => P.i < Q.i) →
      (∀ P ∈ ps, P ∈ checkPatterns l t w) →
      ps.Pairwise (fun P Q => P.j < Q.j) := by
    intro ps hp hm
    induction ps with
    | nil => exact List.Pairwise.nil
    | cons P qs ih =>
      have hp' := List.pairwise_cons.mp hp
      refine List.pairwise_cons.mpr ⟨?_, ih hp'.2 (fun Q hQ => hm Q (by simp [hQ]))⟩
      intro Q hQ
      exact checkPatterns_j_lt_of_i_lt l t w ht (hm P (by simp)) (hm Q (by simp [hQ])) (hp'.1 Q hQ)
  exact haux _ hpw (fun P hP => hP)

/-- Core disjointness for two check patterns with `P.i < Q.i`: `P.i + delCount l t P ≤ Q.i`. -/
theorem core_disjoint_of_lt {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    {P Q : CheckPattern} (hP_cp : IsCheckPattern l t w P) (hQ_cp : IsCheckPattern l t w Q)
    (hi : P.i < Q.i) : P.i + delCount l t P ≤ Q.i := by
  have hcd := checkPattern_core_disjoint_left l t w ht P Q hP_cp hQ_cp hi
  have hdl := delCount_le l t P hP_cp.2.2.2.2.1
  dsimp only [CheckPattern.len] at hdl
  omega

/-- Core disjointness along any sublist of `checkPatterns`: `P.i + delCount l t P ≤ Q.i`. -/
theorem pairwise_core_disjoint_of_sublist {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (ps : List CheckPattern)
    (hpw : ps.Pairwise (fun P Q => P.i < Q.i))
    (hmem : ∀ P ∈ ps, P ∈ checkPatterns l t w) :
    ps.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) := by
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons P qs ih =>
    have hp' := List.pairwise_cons.mp hpw
    refine List.pairwise_cons.mpr ⟨?_, ih hp'.2 (fun Q hQ => hmem Q (by simp [hQ]))⟩
    intro Q hQ
    have hP_cp := (mem_checkPatterns_iff l t w P).mp (hmem P (by simp))
    have hQ_cp := (mem_checkPatterns_iff l t w Q).mp (hmem Q (by simp [hQ]))
    exact core_disjoint_of_lt l t w ht hP_cp hQ_cp (hp'.1 Q hQ)

/-- Two lists strictly sorted by `P.i` with identical membership are equal. -/
private theorem eq_of_pairwise_i_lt_iff :
    ∀ (xs ys : List CheckPattern),
      xs.Pairwise (fun P Q => P.i < Q.i) →
      ys.Pairwise (fun P Q => P.i < Q.i) →
      (∀ P, P ∈ xs ↔ P ∈ ys) →
      xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hiff => by
    have := (hiff y).mpr (by simp)
    simp at this
  | x :: _, [], _, _, hiff => by
    have := (hiff x).mp (by simp)
    simp at this
  | x :: xs, y :: ys, hpx, hpy, hiff => by
    have hpx' := List.pairwise_cons.mp hpx
    have hpy' := List.pairwise_cons.mp hpy
    have hx_in : x ∈ y :: ys := (hiff x).mp (by simp)
    have hy_in : y ∈ x :: xs := (hiff y).mpr (by simp)
    have hxy : x = y := by
      rcases List.mem_cons.mp hx_in with h | hx_tail
      · exact h
      · rcases List.mem_cons.mp hy_in with h | hy_tail
        · exact h.symm
        · have h1 := hpy'.1 x hx_tail
          have h2 := hpx'.1 y hy_tail
          omega
    subst hxy
    congr 1
    apply eq_of_pairwise_i_lt_iff xs ys hpx'.2 hpy'.2
    intro P
    constructor
    · intro hP
      have hP_in : P ∈ x :: ys := (hiff P).mp (by simp [hP])
      rcases List.mem_cons.mp hP_in with rfl | h
      · have := hpx'.1 P hP; omega
      · exact h
    · intro hP
      have hP_in : P ∈ x :: xs := (hiff P).mpr (by simp [hP])
      rcases List.mem_cons.mp hP_in with rfl | h
      · have := hpy'.1 P hP; omega
      · exact h

/-- Splitting a list by a downward-closed predicate into `filter p ++ filter (¬ p)`. -/
private theorem split_by_mono_pred {α : Type} (p : α → Bool) :
    ∀ (xs : List α),
      xs.Pairwise (fun a b => p b = true → p a = true) →
      xs = xs.filter p ++ xs.filter (fun a => !p a)
  | [], _ => rfl
  | x :: xs, hpw => by
    have hp := List.pairwise_cons.mp hpw
    have ih := split_by_mono_pred p xs hp.2
    cases hpx : p x
    · have hnone : xs.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        intro hpy
        have := hp.1 y hy hpy
        rw [hpx] at this
        cases this
      have hall : xs.filter (fun a => !p a) = xs := by
        rw [List.filter_eq_self]
        intro y hy
        cases hpy : p y with
        | false => rfl
        | true =>
          have := hp.1 y hy hpy
          rw [hpx] at this
          cases this
      simp [List.filter, hpx, hnone, hall]
    · simp only [List.filter, hpx, Bool.not_true, List.cons_append]
      congr 1

/-- Sum of `delCount` over pairwise core-disjoint patterns inside `[lb, ub]` is `≤ ub - lb`. -/
private theorem delSum_le_span (l t : Nat) :
    ∀ (ps : List CheckPattern) (lb ub : Nat),
      ps.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) →
      (∀ P ∈ ps, lb ≤ P.i ∧ P.i + delCount l t P ≤ ub) →
      lb ≤ ub →
      (ps.map (delCount l t)).sum ≤ ub - lb
  | [], _, _, _, _, _ => by simp
  | P :: qs, lb, ub, hpw, hmem, hlu => by
    have hp := List.pairwise_cons.mp hpw
    have hP := hmem P (by simp)
    have hih := delSum_le_span l t qs (P.i + delCount l t P) ub hp.2
      (fun Q hQ => ⟨hp.1 Q hQ, (hmem Q (by simp [hQ])).2⟩) hP.2
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Sum of `f` at a single member is `≤` total sum. -/
private theorem mem_le_map_sum {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (x : α), x ∈ xs → f x ≤ (xs.map f).sum
  | [], _, hx => by simp at hx
  | y :: ys, x, hx => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := mem_le_map_sum f ys x h
      omega

/-- Sum of `f` at two distinct members of a `Nodup` list is `≤` total sum. -/
private theorem two_mem_le_map_sum {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (x y : α),
      xs.Nodup → x ∈ xs → y ∈ xs → x ≠ y → f x + f y ≤ (xs.map f).sum
  | [], _, _, _, hx, _, _ => by simp at hx
  | z :: zs, x, y, hnd, hx, hy, hne => by
    have hnd' := List.pairwise_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · have := mem_le_map_sum f zs y hy'
        omega
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have := mem_le_map_sum f zs x hx'
        omega
      · have := two_mem_le_map_sum f zs x y hnd'.2 hx' hy' hne
        omega

/-- A `Pairwise (P.i < Q.i)` list is `Nodup`. -/
private theorem nodup_of_pairwise_i_lt :
    ∀ (ps : List CheckPattern), ps.Pairwise (fun P Q => P.i < Q.i) → ps.Nodup
  | [], _ => List.Pairwise.nil
  | P :: qs, hpw => by
    have hp := List.pairwise_cons.mp hpw
    exact List.pairwise_cons.mpr ⟨fun Q hQ heq => by subst heq; have := hp.1 P hQ; omega,
      nodup_of_pairwise_i_lt qs hp.2⟩

/-! ## Section 2: `collapseAux` Prefix/Suffix Preservation Lemmas -/

private theorem shortenAt_eq_take_append_drop {q : Nat} (u : Word q) (a b : Nat) :
    shortenAt u a b = u.take a ++ u.drop b := by
  unfold shortenAt slice
  simp only [List.drop_zero, Nat.sub_zero]
  congr 1
  exact List.take_of_length_le (by simp)

private theorem shortenAt_drop_right {q : Nat} (u : Word q) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (hcu : c ≤ u.length) :
    (shortenAt u a b).drop (c - (b - a)) = u.drop c := by
  rw [shortenAt_eq_take_append_drop]
  have hta : (u.take a).length = a := by simp; omega
  rw [List.drop_append, hta, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop]
  rw [show b + (c - (b - a) - a) = c by omega]

private theorem shortenAt_take_eq {q : Nat} (u1 u2 : Word q) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (h1 : c ≤ u1.length) (h2 : c ≤ u2.length)
    (heq : u1.take c = u2.take c) :
    (shortenAt u1 a b).take (c - (b - a)) = (shortenAt u2 a b).take (c - (b - a)) := by
  rw [shortenAt_eq_take_append_drop, shortenAt_eq_take_append_drop]
  have ht1 : (u1.take a).length = a := by simp; omega
  have ht2 : (u2.take a).length = a := by simp; omega
  rw [List.take_append, List.take_append, ht1, ht2]
  have ha_eq : u1.take a = u2.take a := by
    have h1' : (u1.take c).take a = u1.take a := by rw [List.take_take]; congr 1; omega
    have h2' : (u2.take c).take a = u2.take a := by rw [List.take_take]; congr 1; omega
    rw [← h1', ← h2', heq]
  have htake_a1 : (u1.take a).take (c - (b - a)) = u1.take a := List.take_of_length_le (by omega)
  have htake_a2 : (u2.take a).take (c - (b - a)) = u2.take a := List.take_of_length_le (by omega)
  rw [htake_a1, htake_a2, ha_eq]
  congr 1
  have hsub : c - (b - a) - a = c - b := by omega
  rw [hsub]
  have hd1 : (u1.drop b).take (c - b) = (u1.take c).drop b := by
    rw [List.drop_take]
  have hd2 : (u2.drop b).take (c - b) = (u2.take c).drop b := by
    rw [List.drop_take]
  rw [hd1, hd2, heq]

private theorem shortenAt_drop_left {q : Nat} (u : Word q) (k a b : Nat)
    (hka : k ≤ a) (hab : a ≤ b) :
    (shortenAt u a b).drop k = shortenAt (u.drop k) (a - k) (b - k) := by
  rw [shortenAt_eq_take_append_drop, shortenAt_eq_take_append_drop]
  by_cases hku : k ≤ u.length
  · have hta : (u.take a).length = min a u.length := List.length_take
    rw [List.drop_append]
    have h1 : (u.take a).drop k = (u.drop k).take (a - k) := by rw [List.drop_take]
    rw [h1]
    have h2 : k - (u.take a).length = 0 := by rw [hta]; omega
    rw [h2, List.drop_zero, List.drop_drop]
    have hb : k + (b - k) = b := by omega
    rw [hb]
  · have h1 : u.length ≤ k := by omega
    have h2 : (u.take a ++ u.drop b).length ≤ k := by
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    rw [List.drop_of_length_le h2, List.drop_of_length_le h1]
    simp

private theorem collapseAux_drop_unchanged {q : Nat} (l t : Nat) (v : Word q) :
    ∀ (ps : List CheckPattern) (cut : Nat),
      ps.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) →
      (∀ P ∈ ps, P.i + delCount l t P ≤ cut) →
      cut ≤ v.length →
      (collapseAux l t v ps).drop (cut - (ps.map (delCount l t)).sum) = v.drop cut ∧
      (collapseAux l t v ps).length = v.length - (ps.map (delCount l t)).sum
  | [], cut, _, _, _ => by simp [collapseAux]
  | P :: qs, cut, hpw, hle, hcut => by
    have hp := List.pairwise_cons.mp hpw
    have hP := hle P (by simp)
    have hih := collapseAux_drop_unchanged l t v qs cut hp.2 (fun Q hQ => hle Q (by simp [hQ])) hcut
    have hspan := delSum_le_span l t qs (P.i + delCount l t P) cut hp.2
      (fun Q hQ => ⟨hp.1 Q hQ, hle Q (by simp [hQ])⟩) hP
    let u := collapseAux l t v qs
    let dqs := (qs.map (delCount l t)).sum
    have hP_le_c : P.i + delCount l t P ≤ cut - dqs := by dsimp only [dqs]; omega
    have hc_le_u : cut - dqs ≤ u.length := by dsimp only [u, dqs]; omega
    simp only [collapseAux, List.map_cons, List.sum_cons]
    constructor
    · have hsh := shortenAt_drop_right u P.i (P.i + delCount l t P) (cut - dqs)
        (by omega) hP_le_c hc_le_u
      have hsub1 : (P.i + delCount l t P) - P.i = delCount l t P := by omega
      have hsub2 : cut - (delCount l t P + dqs) = (cut - dqs) - delCount l t P := by omega
      rw [hsub1] at hsh
      rw [hsub2, hsh, hih.1]
    · have hlen := shortenAt_length u P.i (P.i + delCount l t P) (by omega) (by omega)
      dsimp only [u, dqs] at hlen ⊢
      omega

private theorem collapseAux_take_unchanged {q : Nat} (l t : Nat) (u1 u2 : Word q) :
    ∀ (ps : List CheckPattern) (iL : Nat),
      ps.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) →
      (∀ P ∈ ps, P.i + delCount l t P ≤ iL) →
      iL ≤ u1.length → iL ≤ u2.length →
      u1.take iL = u2.take iL →
      (collapseAux l t u1 ps).take (iL - (ps.map (delCount l t)).sum) =
        (collapseAux l t u2 ps).take (iL - (ps.map (delCount l t)).sum) ∧
      (collapseAux l t u1 ps).length = u1.length - (ps.map (delCount l t)).sum ∧
      (collapseAux l t u2 ps).length = u2.length - (ps.map (delCount l t)).sum
  | [], iL, _, _, _, _, heq => by simp [collapseAux, heq]
  | P :: qs, iL, hpw, hle, h1, h2, heq => by
    have hp := List.pairwise_cons.mp hpw
    have hP := hle P (by simp)
    have hih := collapseAux_take_unchanged l t u1 u2 qs iL hp.2
      (fun Q hQ => hle Q (by simp [hQ])) h1 h2 heq
    have hspan := delSum_le_span l t qs (P.i + delCount l t P) iL hp.2
      (fun Q hQ => ⟨hp.1 Q hQ, hle Q (by simp [hQ])⟩) hP
    let v1 := collapseAux l t u1 qs
    let v2 := collapseAux l t u2 qs
    let dqs := (qs.map (delCount l t)).sum
    have hP_le_c : P.i + delCount l t P ≤ iL - dqs := by dsimp only [dqs]; omega
    have hc1 : iL - dqs ≤ v1.length := by dsimp only [v1, dqs]; omega
    have hc2 : iL - dqs ≤ v2.length := by dsimp only [v2, dqs]; omega
    simp only [collapseAux, List.map_cons, List.sum_cons]
    refine ⟨?_, ?_, ?_⟩
    · have hsh := shortenAt_take_eq v1 v2 P.i (P.i + delCount l t P) (iL - dqs)
        (by omega) hP_le_c hc1 hc2 hih.1
      have hsub1 : (P.i + delCount l t P) - P.i = delCount l t P := by omega
      have hsub2 : iL - (delCount l t P + dqs) = (iL - dqs) - delCount l t P := by omega
      rw [hsub1] at hsh
      rw [hsub2, hsh]
    · have hlen1 := shortenAt_length v1 P.i (P.i + delCount l t P) (by omega) (by omega)
      dsimp only [v1, dqs] at hlen1 ⊢
      omega
    · have hlen2 := shortenAt_length v2 P.i (P.i + delCount l t P) (by omega) (by omega)
      dsimp only [v2, dqs] at hlen2 ⊢
      omega

private theorem collapseAux_take_right_unchanged {q : Nat} (l t : Nat) (v : Word q) :
    ∀ (ps : List CheckPattern) (iL : Nat),
      (∀ P ∈ ps, iL ≤ P.i) →
      (collapseAux l t v ps).take iL = v.take iL
  | [], _, _ => rfl
  | P :: qs, iL, hle => by
    have hP := hle P (by simp)
    have hih := collapseAux_take_right_unchanged l t v qs iL (fun Q hQ => hle Q (by simp [hQ]))
    simp only [collapseAux, shortenAt_eq_take_append_drop]
    have htake : ((collapseAux l t v qs).take P.i ++
        (collapseAux l t v qs).drop (P.i + delCount l t P)).take iL =
        (collapseAux l t v qs).take iL := by
      by_cases hlen : iL ≤ (collapseAux l t v qs).length
      · have hta : ((collapseAux l t v qs).take P.i).length = min P.i (collapseAux l t v qs).length :=
          List.length_take
        rw [List.take_append_of_le_length (by omega), List.take_take]
        congr 1; omega
      · have hlen' : (collapseAux l t v qs).length ≤ iL := by omega
        have hta : (collapseAux l t v qs).take P.i = collapseAux l t v qs :=
          List.take_of_length_le (by omega)
        have hdb : (collapseAux l t v qs).drop (P.i + delCount l t P) = [] :=
          List.drop_of_length_le (by omega)
        rw [hta, hdb, List.append_nil]
    rw [htake, hih]

private def shiftDown (delta : Nat) (P : CheckPattern) : CheckPattern :=
  ⟨P.i - delta, P.j - delta, P.p⟩

private theorem delCount_shiftDown (l t delta : Nat) (P : CheckPattern)
    (h : delta ≤ P.i) (hij : P.i ≤ P.j) :
    delCount l t (shiftDown delta P) = delCount l t P := by
  unfold delCount shiftDown CheckPattern.len
  dsimp only
  have hsub : P.j - delta - (P.i - delta) = P.j - P.i := by omega
  rw [hsub]

private theorem collapseAux_drop_shift {q : Nat} (l t delta a : Nat) (w1 w2 : Word q) :
    ∀ (suf : List CheckPattern),
      (∀ P ∈ suf, a + delta ≤ P.i ∧ P.i ≤ P.j) →
      w1.drop (a + delta) = w2.drop a →
      (collapseAux l t w1 suf).drop (a + delta) =
        (collapseAux l t w2 (suf.map (shiftDown delta))).drop a
  | [], _, hdrop => hdrop
  | P :: qs, hmem, hdrop => by
    have hP := hmem P (by simp)
    have hih := collapseAux_drop_shift l t delta a w1 w2 qs
      (fun Q hQ => hmem Q (by simp [hQ])) hdrop
    simp only [List.map_cons, collapseAux]
    have hdel : delCount l t (shiftDown delta P) = delCount l t P :=
      delCount_shiftDown l t delta P (by omega) hP.2
    rw [hdel]
    rw [shortenAt_drop_left _ (a + delta) P.i (P.i + delCount l t P) hP.1 (by omega)]
    rw [shortenAt_drop_left _ a (shiftDown delta P).i ((shiftDown delta P).i + delCount l t P)
      (by simp [shiftDown]; omega) (by omega)]
    rw [hih]
    have h1 : P.i - (a + delta) = (shiftDown delta P).i - a := by simp [shiftDown]; omega
    have h2 : P.i + delCount l t P - (a + delta) =
        (shiftDown delta P).i + delCount l t P - a := by simp [shiftDown]; omega
    rw [h1, h2]

/-! ## Section 3: Lemma 4 (Localized Collapse under a Single Bad Burst) -/

private theorem isCheckPattern_iff_left' {q : Nat} (l t : Nat) (w' : Word q) (ht : t + 2 ≤ l)
    (a delta : Nat) (ha : a + delta ≤ w'.length)
    (P : CheckPattern) (hPj : P.j < a) :
    IsCheckPattern l t w' P ↔ IsCheckPattern l t (shortenAt w' a (a + delta)) P := by
  let w2 := shortenAt w' a (a + delta)
  have hw2_len : w2.length = w'.length - delta := by
    have := shortenAt_length w' a (a + delta) (by omega) ha
    simpa [w2, Nat.add_sub_cancel_left] using this
  have hslice : slice w2 P.i P.j = slice w' P.i P.j :=
    shortenAt_slice_left w' a (a + delta) P.i P.j (by omega) ha (by omega)
  have h2d0 := two_mul_d0_le_sub_one ht
  have hleft : 1 ≤ P.p → P.p ≤ d0 t → LMin l t P.p ≤ P.j - P.i →
      (IsLeftMaximal w' P.i P.p ↔ IsLeftMaximal w2 P.i P.p) := by
    intro hp1 hp2 hlen
    have hplen : P.p < P.j - P.i := by unfold LMin at hlen; omega
    unfold IsLeftMaximal
    constructor <;> intro h
    · rcases h with h0 | hne
      · exact Or.inl h0
      · right
        intro h1 h2
        have h1' : P.i - 1 < w'.length := by omega
        have h2' : P.i - 1 + P.p < w'.length := by omega
        have hne' := hne h1' h2'
        rw [shortenAt_getElem_lt w' a (a + delta) (P.i - 1) (by omega) ha (by omega)]
        rw [shortenAt_getElem_lt w' a (a + delta) (P.i - 1 + P.p) (by omega) ha (by omega)]
        exact hne'
    · rcases h with h0 | hne
      · exact Or.inl h0
      · right
        intro h1 h2
        have h1' : P.i - 1 < w2.length := by omega
        have h2' : P.i - 1 + P.p < w2.length := by omega
        have hne' := hne h1' h2'
        rw [shortenAt_getElem_lt w' a (a + delta) (P.i - 1) (by omega) ha (by omega)] at hne'
        rw [shortenAt_getElem_lt w' a (a + delta) (P.i - 1 + P.p) (by omega) ha (by omega)] at hne'
        exact hne'
  have hright : 1 ≤ P.p → P.p ≤ d0 t → LMin l t P.p ≤ P.j - P.i →
      (IsRightMaximal w' P.j P.p ↔ IsRightMaximal w2 P.j P.p) := by
    intro hp1 hp2 hlen
    unfold IsRightMaximal
    constructor <;> intro h
    · rcases h with hend | hne
      · exfalso; omega
      · right
        intro h1 h2
        have h1' : P.j - P.p < w'.length := by omega
        have h2' : P.j < w'.length := by omega
        have hne' := hne h1' h2'
        have heq1 := shortenAt_getElem_lt w' a (a + delta) (P.j - P.p) (by omega) ha (by omega)
        have heq2 := shortenAt_getElem_lt w' a (a + delta) P.j (by omega) ha (by omega)
        dsimp only [w2]
        rw [heq1, heq2]
        exact hne'
    · rcases h with hend | hne
      · exfalso; omega
      · right
        intro h1 h2
        have h1' : P.j - P.p < w2.length := by omega
        have h2' : P.j < w2.length := by omega
        have hne' := hne h1' h2'
        have heq1 := shortenAt_getElem_lt w' a (a + delta) (P.j - P.p) (by omega) ha (by omega)
        have heq2 := shortenAt_getElem_lt w' a (a + delta) P.j (by omega) ha (by omega)
        dsimp only [w2] at hne'
        rw [heq1, heq2] at hne'
        exact hne'
  constructor <;> intro hcp
  · rcases hcp with ⟨hij, hjw, hp1, hp2, hlen, hper, hmin, hlm, hrm⟩
    refine ⟨hij, by dsimp only [w2] at hw2_len; omega, hp1, hp2, hlen, ?_, ?_, (hleft hp1 hp2 hlen).mp hlm, (hright hp1 hp2 hlen).mp hrm⟩
    · rw [hslice]; exact hper
    · intro p' hp'1 hp'2; rw [hslice]; exact hmin p' hp'1 hp'2
  · rcases hcp with ⟨hij, hjw, hp1, hp2, hlen, hper, hmin, hlm, hrm⟩
    refine ⟨hij, by dsimp only [w2] at hw2_len; omega, hp1, hp2, hlen, ?_, ?_, (hleft hp1 hp2 hlen).mpr hlm, (hright hp1 hp2 hlen).mpr hrm⟩
    · rw [← hslice]; exact hper
    · intro p' hp'1 hp'2; rw [← hslice]; exact hmin p' hp'1 hp'2

private theorem isCheckPattern_iff_right {q : Nat} (l t : Nat) (w' : Word q) (ht : t + 2 ≤ l)
    (a delta : Nat) (ha : a + delta ≤ w'.length)
    (P : CheckPattern) (hPi : a + delta < P.i) :
    IsCheckPattern l t w' P ↔
      IsCheckPattern l t (shortenAt w' a (a + delta)) (shiftDown delta P) := by
  let w2 := shortenAt w' a (a + delta)
  have hw2_len : w2.length = w'.length - delta := by
    have := shortenAt_length w' a (a + delta) (by omega) ha
    simpa [w2, Nat.add_sub_cancel_left] using this
  have h2d0 := two_mul_d0_le_sub_one ht
  have hslice : P.i ≤ P.j → P.j ≤ w'.length →
      slice w2 (P.i - delta) (P.j - delta) = slice w' P.i P.j := by
    intro hij hjw
    have h := shortenAt_slice_right w' a (a + delta) (P.i - delta) (P.j - delta)
      (by omega) ha (by omega) (by omega)
    have h1 : P.i - delta + (a + delta - a) = P.i := by omega
    have h2 : P.j - delta + (a + delta - a) = P.j := by omega
    rw [h1, h2] at h
    exact h
  have hget : ∀ k (hk : a ≤ k) (hk2 : k < w2.length),
      w2[k]'hk2 = w'[k + delta]'(by omega) := by
    intro k hk hk2
    have h := shortenAt_getElem_ge w' a (a + delta) k (by omega) ha hk (by omega)
    have hsub : k + (a + delta - a) = k + delta := by omega
    simpa [w2, hsub] using h
  constructor <;> intro hcp
  · rcases hcp with ⟨hij, hjw, hp1, hp2, hlen, hper, hmin, hlm, hrm⟩
    have hsl := hslice (by omega) hjw
    have hplen : P.p < P.j - P.i := by unfold LMin at hlen; omega
    refine ⟨by simp [shiftDown]; omega, by simp [shiftDown]; dsimp only [w2] at hw2_len; omega, hp1, hp2,
      by simp [shiftDown]; omega, ?_, ?_, ?_, ?_⟩
    · simp only [shiftDown]; rw [hsl]; exact hper
    · intro p' hp'1 hp'2; simp only [shiftDown]; rw [hsl]; exact hmin p' hp'1 hp'2
    · rcases hlm with h0 | hlm
      · omega
      · right
        intro h1 h2
        simp only [shiftDown] at h1 h2 ⊢
        rw [hget (P.i - delta - 1) (by omega) h1, hget (P.i - delta - 1 + P.p) (by omega) h2]
        have he1 : P.i - delta - 1 + delta = P.i - 1 := by omega
        have he2 : P.i - delta - 1 + P.p + delta = P.i - 1 + P.p := by omega
        have hne := hlm (by omega) (by omega)
        simpa [he1, he2] using hne
    · rcases hrm with hend | hrm
      · left; simp only [shiftDown]; dsimp only [w2] at hw2_len; omega
      · right
        intro h1 h2
        simp only [shiftDown] at h1 h2 ⊢
        rw [hget (P.j - delta - P.p) (by omega) h1, hget (P.j - delta) (by omega) h2]
        have he1 : P.j - delta - P.p + delta = P.j - P.p := by omega
        have he2 : P.j - delta + delta = P.j := by omega
        dsimp only [w2] at hw2_len
        have hne := hrm (by omega) (by omega)
        simpa [he1, he2] using hne
  · rcases hcp with ⟨hij, hjw, hp1, hp2, hlen, hper, hmin, hlm, hrm⟩
    simp only [shiftDown] at hij hjw hlen hper hmin hlm hrm
    have hij' : P.i < P.j := by omega
    have hjw' : P.j ≤ w'.length := by dsimp only [w2] at hw2_len; omega
    have hsl := hslice (by omega) hjw'
    have hplen : P.p < P.j - P.i := by unfold LMin at hlen; omega
    refine ⟨hij', hjw', hp1, hp2, by omega, ?_, ?_, ?_, ?_⟩
    · rw [← hsl]; exact hper
    · intro p' hp'1 hp'2; rw [← hsl]; exact hmin p' hp'1 hp'2
    · rcases hlm with h0 | hlm
      · omega
      · right
        intro h1 h2
        have h1' : P.i - delta - 1 < w2.length := by omega
        have h2' : P.i - delta - 1 + P.p < w2.length := by omega
        have hne := hlm h1' h2'
        rw [hget (P.i - delta - 1) (by omega) h1', hget (P.i - delta - 1 + P.p) (by omega) h2'] at hne
        have he1 : P.i - delta - 1 + delta = P.i - 1 := by omega
        have he2 : P.i - delta - 1 + P.p + delta = P.i - 1 + P.p := by omega
        simpa [he1, he2] using hne
    · rcases hrm with hend | hrm
      · left; dsimp only [w2] at hw2_len; omega
      · right
        intro h1 h2
        have h1' : P.j - delta - P.p < w2.length := by omega
        have h2' : P.j - delta < w2.length := by omega
        have hne := hrm h1' h2'
        rw [hget (P.j - delta - P.p) (by omega) h1', hget (P.j - delta) (by omega) h2'] at hne
        have he1 : P.j - delta - P.p + delta = P.j - P.p := by omega
        have he2 : P.j - delta + delta = P.j := by omega
        simpa [he1, he2] using hne

/-- Fold computing the maximum of `Q.i + delCount l t Q` over a list, floored at `init`. -/
private def maxDelEnd (l t : Nat) (init : Nat) (ps : List CheckPattern) : Nat :=
  ps.foldl (fun acc Q => max acc (Q.i + delCount l t Q)) init

private theorem maxDelEnd_spec (l t : Nat) :
    ∀ (ps : List CheckPattern) (init : Nat),
      init ≤ maxDelEnd l t init ps ∧
      (∀ Q ∈ ps, Q.i + delCount l t Q ≤ maxDelEnd l t init ps) ∧
      (maxDelEnd l t init ps = init ∨ ∃ Q ∈ ps, maxDelEnd l t init ps = Q.i + delCount l t Q)
  | [], init => ⟨Nat.le_refl _, fun _ h => by simp at h, Or.inl rfl⟩
  | P :: qs, init => by
    unfold maxDelEnd
    simp only [List.foldl_cons]
    have hih := maxDelEnd_spec l t qs (max init (P.i + delCount l t P))
    dsimp only [maxDelEnd] at hih
    refine ⟨by omega, ?_, ?_⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · omega
      · exact hih.2.1 Q hQ'
    · rcases hih.2.2 with heq | ⟨Q, hQ, heq⟩
      · by_cases hle : init ≤ P.i + delCount l t P
        · right; exact ⟨P, by simp, by omega⟩
        · left; omega
      · right; exact ⟨Q, by simp [hQ], heq⟩

/-- Fold computing the minimum of `Q.i` over a list, capped at `init`. -/
private def minStart (init : Nat) (ps : List CheckPattern) : Nat :=
  ps.foldl (fun acc Q => min acc Q.i) init

private theorem minStart_spec :
    ∀ (ps : List CheckPattern) (init : Nat),
      minStart init ps ≤ init ∧
      (∀ Q ∈ ps, minStart init ps ≤ Q.i) ∧
      (minStart init ps = init ∨ ∃ Q ∈ ps, minStart init ps = Q.i)
  | [], init => ⟨Nat.le_refl _, fun _ h => by simp at h, Or.inl rfl⟩
  | P :: qs, init => by
    unfold minStart
    simp only [List.foldl_cons]
    have hih := minStart_spec qs (min init P.i)
    dsimp only [minStart] at hih
    refine ⟨by omega, ?_, ?_⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · omega
      · exact hih.2.1 Q hQ'
    · rcases hih.2.2 with heq | ⟨Q, hQ, heq⟩
      · by_cases hle : P.i ≤ init
        · right; exact ⟨P, by simp, by omega⟩
        · left; omega
      · right; exact ⟨Q, by simp [hQ], heq⟩

private theorem collapseAux_length_of_cd {q : Nat} (l t : Nat) (w : Word q) :
    ∀ (ps : List CheckPattern),
      ps.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) →
      (∀ P ∈ ps, P.i + delCount l t P ≤ w.length) →
      (collapseAux l t w ps).length = w.length - (ps.map (delCount l t)).sum
  | [], _, _ => by simp [collapseAux]
  | P :: ps, hpw, hle => by
    have hpw' := List.pairwise_cons.mp hpw
    have ih := collapseAux_length_of_cd l t w ps hpw'.2 (fun Q hQ => hle Q (by simp [hQ]))
    have hP_le := hle P (by simp)
    have hspan := delSum_le_span l t ps (P.i + delCount l t P) w.length hpw'.2
      (fun Q hQ => ⟨hpw'.1 Q hQ, hle Q (by simp [hQ])⟩) hP_le
    simp only [collapseAux, List.map_cons, List.sum_cons]
    have hsh := shortenAt_length (collapseAux l t w ps) P.i (P.i + delCount l t P) (by omega) (by omega)
    omega

/-- Lemma 4 (Localized Collapse under a Single Bad Burst):
    Under a single bad burst deleting `delta ≤ t ≤ l - 2` symbols at position `a`,
    `collapse l t w' = P ++ U ++ S` and `collapse l t (shortenAt w' a (a + delta)) = P ++ V ++ S`
    with `U.length ≤ 5 * l` and `V.length ≤ 5 * l`. -/
private theorem collapsedPatternsAux_getElem (l t : Nat) :
    ∀ (ps : List CheckPattern) (acc k : Nat)
      (hk1 : k < (collapsedPatternsAux l t acc ps).length)
      (hk2 : k < ps.length),
      (collapsedPatternsAux l t acc ps)[k]'hk1 =
        ⟨ps[k].i - acc - ((ps.take k).map (delCount l t)).sum,
         ps[k].j - acc - ((ps.take k).map (delCount l t)).sum - delCount l t ps[k],
         ps[k].p⟩
  | [], _, _, hk1, _ => by simp [collapsedPatternsAux] at hk1
  | P :: qs, acc, 0, _, _ => by
    simp only [collapsedPatternsAux, List.getElem_cons_zero, List.take_zero, List.map_nil,
      List.sum_nil, Nat.sub_zero]
  | P :: qs, acc, k + 1, hk1, hk2 => by
    simp only [collapsedPatternsAux, List.getElem_cons_succ, List.take_succ_cons,
      List.map_cons, List.sum_cons]
    have hih := collapsedPatternsAux_getElem l t qs (acc + delCount l t P) k
      (by simpa [collapsedPatternsAux] using hk1) (by simpa using hk2)
    rw [hih]
    congr 1 <;> omega

private theorem take_drop_decomp {α : Type} (xs : List α) (a b : Nat) (hab : a ≤ b) :
    xs = xs.take a ++ (xs.take b).drop a ++ xs.drop b := by
  have h1 : xs = xs.take b ++ xs.drop b := (List.take_append_drop b xs).symm
  have h2 : xs.take b = (xs.take b).take a ++ (xs.take b).drop a := (List.take_append_drop a (xs.take b)).symm
  rw [List.take_take, Nat.min_eq_left hab] at h2
  rw [h2] at h1; exact h1

private theorem collapsed_pref_le (l t iL : Nat)
    (pref1 mid1 suf1 : List CheckPattern)
    (hpref1_cd : pref1.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i))
    (hpref_le_iL : ∀ R ∈ pref1, R.i + delCount l t R ≤ iL)
    (m : Nat) (hmlt : m < pref1.length) (hm1 : m < (pref1 ++ mid1 ++ suf1).length) :
    ((pref1 ++ mid1 ++ suf1)[m]'hm1).i - (((pref1 ++ mid1 ++ suf1).take m).map (delCount l t)).sum ≤
      iL - (pref1.map (delCount l t)).sum := by
  have hsplit : pref1 = pref1.take m ++ pref1.drop m := (List.take_append_drop m pref1).symm
  have htake_eq : (pref1 ++ mid1 ++ suf1).take m = pref1.take m := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega)]
  have hget_eq : (pref1 ++ mid1 ++ suf1)[m]'hm1 = pref1[m]'hmlt := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hmlt]
  have hdrop_cd : (pref1.drop m).Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) :=
    List.Pairwise.sublist (List.drop_sublist m pref1) hpref1_cd
  have hdrop_span := delSum_le_span l t (pref1.drop m) (pref1[m]'hmlt).i iL hdrop_cd
    (fun R hR => by
      have hR_pref : R ∈ pref1 := List.mem_of_mem_drop hR
      have hR_le : R.i + delCount l t R ≤ iL := hpref_le_iL R hR_pref
      have hR_ge : (pref1[m]'hmlt).i ≤ R.i := by
        have hcons : pref1.drop m = pref1[m]'hmlt :: pref1.drop (m + 1) := List.drop_eq_getElem_cons hmlt
        rw [hcons] at hR
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact Nat.le_refl _
        · have hpw_m := List.pairwise_cons.mp (hcons ▸ hdrop_cd)
          have := hpw_m.1 R hR'
          omega
      exact ⟨hR_ge, hR_le⟩)
    (by have := hpref_le_iL (pref1[m]'hmlt) (List.getElem_mem hmlt); omega)
  have hdPref_split : (pref1.map (delCount l t)).sum =
      ((pref1.take m).map (delCount l t)).sum + ((pref1.drop m).map (delCount l t)).sum := by
    have h1 := congrArg (fun xs => (xs.map (delCount l t)).sum) hsplit
    rw [List.map_append, List.sum_append] at h1
    exact h1
  have hmi : (pref1[m]'hmlt).i ≤ iL := by
    have := hpref_le_iL _ (List.getElem_mem hmlt); omega
  rw [htake_eq, hget_eq]
  omega

private theorem collapsed_mid_bounds (l t iL cutR : Nat)
    (pref1 mid1 suf1 : List CheckPattern)
    (hmid1_cd : mid1.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i))
    (hiL_le_mid1 : ∀ R ∈ mid1, iL ≤ R.i)
    (hmid1_le_cutR : ∀ R ∈ mid1, R.i + delCount l t R ≤ cutR)
    (m : Nat) (hge : pref1.length ≤ m) (hlt : m < pref1.length + mid1.length)
    (hm1 : m < (pref1 ++ mid1 ++ suf1).length) :
    iL - (pref1.map (delCount l t)).sum ≤
      ((pref1 ++ mid1 ++ suf1)[m]'hm1).i - (((pref1 ++ mid1 ++ suf1).take m).map (delCount l t)).sum ∧
    ((pref1 ++ mid1 ++ suf1)[m]'hm1).i - (((pref1 ++ mid1 ++ suf1).take m).map (delCount l t)).sum ≤
      cutR - (mid1.map (delCount l t)).sum - (pref1.map (delCount l t)).sum := by
  let k := m - pref1.length
  have hk : k < mid1.length := by omega
  have htake_eq : (pref1 ++ mid1 ++ suf1).take m = pref1 ++ mid1.take k := by
    rw [List.append_assoc, List.take_append, List.take_of_length_le hge,
      List.take_append_of_le_length (by omega)]
  have hget_eq : (pref1 ++ mid1 ++ suf1)[m]'hm1 = mid1[k]'hk := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right hge]
  have htake_sum : (((pref1 ++ mid1 ++ suf1).take m).map (delCount l t)).sum =
      (pref1.map (delCount l t)).sum + ((mid1.take k).map (delCount l t)).sum := by
    rw [htake_eq, List.map_append, List.sum_append]
  have hmid_take_cd : (mid1.take k).Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) :=
    List.Pairwise.sublist (List.take_sublist k mid1) hmid1_cd
  have hmid_drop_cd : (mid1.drop k).Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) :=
    List.Pairwise.sublist (List.drop_sublist k mid1) hmid1_cd
  have htake_span := delSum_le_span l t (mid1.take k) iL (mid1[k]'hk).i hmid_take_cd
    (fun R hR => by
      have hR_mid : R ∈ mid1 := List.mem_of_mem_take hR
      have hR_ge := hiL_le_mid1 R hR_mid
      obtain ⟨j, hj, hRj⟩ := List.getElem_of_mem hR
      have hj_lt : j < k := by rw [List.length_take] at hj; omega
      have hRj_eq : mid1[j]'(by omega) = R := by simpa [List.getElem_take] using hRj
      have hcd := List.pairwise_iff_getElem.mp hmid1_cd j k (by omega) hk hj_lt
      rw [hRj_eq] at hcd
      exact ⟨hR_ge, hcd⟩)
    (hiL_le_mid1 _ (List.getElem_mem hk))
  have hdrop_span := delSum_le_span l t (mid1.drop k) (mid1[k]'hk).i cutR hmid_drop_cd
    (fun R hR => by
      have hR_mid : R ∈ mid1 := List.mem_of_mem_drop hR
      have hR_le := hmid1_le_cutR R hR_mid
      have hR_ge : (mid1[k]'hk).i ≤ R.i := by
        have hcons : mid1.drop k = mid1[k]'hk :: mid1.drop (k + 1) := List.drop_eq_getElem_cons hk
        rw [hcons] at hR
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact Nat.le_refl _
        · have hpw_k := List.pairwise_cons.mp (hcons ▸ hmid_drop_cd)
          have := hpw_k.1 R hR'
          omega
      exact ⟨hR_ge, hR_le⟩)
    (by have := hmid1_le_cutR _ (List.getElem_mem hk); omega)
  have hdMid1_split : (mid1.map (delCount l t)).sum =
      ((mid1.take k).map (delCount l t)).sum + ((mid1.drop k).map (delCount l t)).sum := by
    have h1 := congrArg (fun xs => (xs.map (delCount l t)).sum) (List.take_append_drop k mid1).symm
    rw [List.map_append, List.sum_append] at h1
    exact h1
  have h1 := hiL_le_mid1 _ (List.getElem_mem hk)
  have h2 := hmid1_le_cutR _ (List.getElem_mem hk)
  rw [htake_sum, hget_eq]
  omega

private theorem collapsed_suf_ge (l t cutR : Nat)
    (pref1 mid1 suf1 : List CheckPattern)
    (hsuf1_cd : suf1.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i))
    (hcutR_le_suf : ∀ R ∈ suf1, cutR ≤ R.i)
    (m : Nat) (hge : pref1.length + mid1.length ≤ m)
    (hm1 : m < (pref1 ++ mid1 ++ suf1).length) :
    cutR - (mid1.map (delCount l t)).sum - (pref1.map (delCount l t)).sum ≤
      ((pref1 ++ mid1 ++ suf1)[m]'hm1).i - (((pref1 ++ mid1 ++ suf1).take m).map (delCount l t)).sum := by
  let k := m - (pref1.length + mid1.length)
  have hk : k < suf1.length := by
    rw [List.length_append, List.length_append] at hm1; omega
  have htake_eq : (pref1 ++ mid1 ++ suf1).take m = pref1 ++ mid1 ++ suf1.take k := by
    rw [List.take_append, List.take_of_length_le (by simp; omega)]
    congr 1; simp [k]
  have hget_eq : (pref1 ++ mid1 ++ suf1)[m]'hm1 = suf1[k]'hk := by
    rw [List.getElem_append_right (by simp; omega)]
    congr 1; simp [k]
  have htake_sum : (((pref1 ++ mid1 ++ suf1).take m).map (delCount l t)).sum =
      (pref1.map (delCount l t)).sum + (mid1.map (delCount l t)).sum + ((suf1.take k).map (delCount l t)).sum := by
    rw [htake_eq, List.map_append, List.map_append, List.sum_append, List.sum_append]
  have hsuf_take_cd : (suf1.take k).Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) :=
    List.Pairwise.sublist (List.take_sublist k suf1) hsuf1_cd
  have htake_span := delSum_le_span l t (suf1.take k) cutR (suf1[k]'hk).i hsuf_take_cd
    (fun R hR => by
      have hR_suf : R ∈ suf1 := List.mem_of_mem_take hR
      have hR_ge := hcutR_le_suf R hR_suf
      obtain ⟨j, hj, hRj⟩ := List.getElem_of_mem hR
      have hj_lt : j < k := by rw [List.length_take] at hj; omega
      have hRj_eq : suf1[j]'(by omega) = R := by simpa [List.getElem_take] using hRj
      have hcd := List.pairwise_iff_getElem.mp hsuf1_cd j k (by omega) hk hj_lt
      rw [hRj_eq] at hcd
      exact ⟨hR_ge, hcd⟩)
    (hcutR_le_suf _ (List.getElem_mem hk))
  have h1 := hcutR_le_suf _ (List.getElem_mem hk)
  rw [htake_sum, hget_eq]
  omega

set_option maxHeartbeats 800000 in
theorem bad_burst_localized_collapse_ext {q : Nat} (l t : Nat) (w' : Word q) (ht : t + 2 ≤ l)
    (a delta : Nat) (hdelta : delta ≤ t) (ha : a + delta ≤ w'.length) :
    ∃ (P U V S : Word q) (kPref kMid1 kMid2 kSuf : Nat),
      collapse l t w' = P ++ U ++ S ∧
      collapse l t (shortenAt w' a (a + delta)) = P ++ V ++ S ∧
      U.length ≤ 5 * l ∧
      V.length ≤ 5 * l ∧
      (patternLengths l t w').length = kPref + kMid1 + kSuf ∧
      (patternLengths l t (shortenAt w' a (a + delta))).length = kPref + kMid2 + kSuf ∧
      (patternLengths l t w').take kPref =
        (patternLengths l t (shortenAt w' a (a + delta))).take kPref ∧
      (patternLengths l t w').drop (kPref + kMid1) =
        (patternLengths l t (shortenAt w' a (a + delta))).drop (kPref + kMid2) ∧
      (∀ m (hm : m < (checkPatterns l t (collapse l t w')).length),
        m < kPref → (checkPatterns l t (collapse l t w'))[m].i ≤ P.length) ∧
      (∀ m (hm : m < (checkPatterns l t (collapse l t w')).length),
        kPref ≤ m → m < kPref + kMid1 →
          P.length ≤ (checkPatterns l t (collapse l t w'))[m].i ∧
          (checkPatterns l t (collapse l t w'))[m].i ≤ P.length + U.length) ∧
      (∀ m (hm : m < (checkPatterns l t (collapse l t w')).length),
        kPref + kMid1 ≤ m → P.length + U.length ≤ (checkPatterns l t (collapse l t w'))[m].i) := by
  let w1 := w'
  have ha' : a + delta ≤ w1.length := ha
  let w2 := shortenAt w' a (a + delta)
  have hw2_len : w2.length = w1.length - delta := by
    have := shortenAt_length w' a (a + delta) (by omega) ha
    simpa [Nat.add_sub_cancel_left] using this
  let ps1 := checkPatterns l t w1
  let ps2 := checkPatterns l t w2
  have hpw1_i := checkPatterns_pairwise_lt l t w1 ht
  have hpw2_i := checkPatterns_pairwise_lt l t w2 ht
  have hpw1_j := checkPatterns_pairwise_j_lt l t w1 ht
  have hpw2_j := checkPatterns_pairwise_j_lt l t w2 ht
  -- Partition ps1 = pref1 ++ mid1 ++ suf1
  let pref1 := ps1.filter (fun P => decide (P.j < a))
  let rest1 := ps1.filter (fun P => !decide (P.j < a))
  have hps1_split1 : ps1 = pref1 ++ rest1 := by
    apply split_by_mono_pred (fun P => decide (P.j < a)) ps1
    exact List.Pairwise.imp (fun {P Q} hlt hQ => by
      simp only [decide_eq_true_eq] at hQ ⊢; omega) hpw1_j
  let mid1 := rest1.filter (fun P => decide (P.i ≤ a + delta))
  let suf1 := rest1.filter (fun P => !decide (P.i ≤ a + delta))
  have hrest1_pw : rest1.Pairwise (fun P Q => P.i < Q.i) :=
    List.Pairwise.filter _ hpw1_i
  have hrest1_split : rest1 = mid1 ++ suf1 := by
    apply split_by_mono_pred (fun P => decide (P.i ≤ a + delta)) rest1
    exact List.Pairwise.imp (fun {P Q} hlt hQ => by
      simp only [decide_eq_true_eq] at hQ ⊢; omega) hrest1_pw
  have hps1_eq : ps1 = pref1 ++ mid1 ++ suf1 := by
    rw [hps1_split1, hrest1_split, List.append_assoc]
  -- Partition ps2 = pref2 ++ mid2 ++ suf2
  let pref2 := ps2.filter (fun P => decide (P.j < a))
  let rest2 := ps2.filter (fun P => !decide (P.j < a))
  have hps2_split1 : ps2 = pref2 ++ rest2 := by
    apply split_by_mono_pred (fun P => decide (P.j < a)) ps2
    exact List.Pairwise.imp (fun {P Q} hlt hQ => by
      simp only [decide_eq_true_eq] at hQ ⊢; omega) hpw2_j
  let mid2 := rest2.filter (fun P => decide (P.i ≤ a))
  let suf2 := rest2.filter (fun P => !decide (P.i ≤ a))
  have hrest2_pw : rest2.Pairwise (fun P Q => P.i < Q.i) :=
    List.Pairwise.filter _ hpw2_i
  have hrest2_split : rest2 = mid2 ++ suf2 := by
    apply split_by_mono_pred (fun P => decide (P.i ≤ a)) rest2
    exact List.Pairwise.imp (fun {P Q} hlt hQ => by
      simp only [decide_eq_true_eq] at hQ ⊢; omega) hrest2_pw
  have hps2_eq : ps2 = pref2 ++ mid2 ++ suf2 := by
    rw [hps2_split1, hrest2_split, List.append_assoc]
  -- Membership characterizations
  have hpref1_mem : ∀ P, P ∈ pref1 ↔ P ∈ ps1 ∧ P.j < a := by
    intro P; simp [pref1]
  have hpref2_mem : ∀ P, P ∈ pref2 ↔ P ∈ ps2 ∧ P.j < a := by
    intro P; simp [pref2]
  have hmid1_mem : ∀ P, P ∈ mid1 ↔ P ∈ ps1 ∧ a ≤ P.j ∧ P.i ≤ a + delta := by
    intro P; simp [mid1, rest1]; omega
  have hmid2_mem : ∀ P, P ∈ mid2 ↔ P ∈ ps2 ∧ a ≤ P.j ∧ P.i ≤ a := by
    intro P; simp [mid2, rest2]; omega
  have hsuf1_mem : ∀ P, P ∈ suf1 ↔ P ∈ ps1 ∧ a + delta < P.i := by
    intro P
    simp only [suf1, rest1, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, Nat.not_le]
    constructor
    · intro ⟨⟨hP, _⟩, hi⟩; exact ⟨hP, hi⟩
    · intro ⟨hP, hi⟩
      have hcp := (mem_checkPatterns_iff l t w1 P).mp hP
      exact ⟨⟨hP, by have := hcp.1; omega⟩, hi⟩
  have hsuf2_mem : ∀ P, P ∈ suf2 ↔ P ∈ ps2 ∧ a < P.i := by
    intro P
    simp only [suf2, rest2, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, Nat.not_le]
    constructor
    · intro ⟨⟨hP, _⟩, hi⟩; exact ⟨hP, hi⟩
    · intro ⟨hP, hi⟩
      have hcp := (mem_checkPatterns_iff l t w2 P).mp hP
      exact ⟨⟨hP, by have := hcp.1; omega⟩, hi⟩
  -- Show pref1 = pref2
  have hpref_eq : pref1 = pref2 := by
    apply eq_of_pairwise_i_lt_iff pref1 pref2 (List.Pairwise.filter _ hpw1_i) (List.Pairwise.filter _ hpw2_i)
    intro P
    rw [hpref1_mem, hpref2_mem, mem_checkPatterns_iff, mem_checkPatterns_iff]
    constructor
    · intro ⟨hcp, hj⟩; exact ⟨(isCheckPattern_iff_left' l t w' ht a delta ha P hj).mp hcp, hj⟩
    · intro ⟨hcp, hj⟩; exact ⟨(isCheckPattern_iff_left' l t w' ht a delta ha P hj).mpr hcp, hj⟩
  -- Show suf2 = suf1.map (shiftDown delta)
  have hsuf1_pw : suf1.Pairwise (fun P Q => P.i < Q.i) := List.Pairwise.filter _ hrest1_pw
  have hsuf_eq : suf2 = suf1.map (shiftDown delta) := by
    have hmap_pw : (suf1.map (shiftDown delta)).Pairwise (fun P Q => P.i < Q.i) := by
      rw [List.pairwise_map]
      have haux : ∀ (xs : List CheckPattern),
          xs.Pairwise (fun P Q => P.i < Q.i) →
          (∀ P ∈ xs, a + delta < P.i) →
          xs.Pairwise (fun P Q => (shiftDown delta P).i < (shiftDown delta Q).i) := by
        intro xs hp hm
        induction xs with
        | nil => exact List.Pairwise.nil
        | cons P qs ih =>
          have hp' := List.pairwise_cons.mp hp
          refine List.pairwise_cons.mpr ⟨?_, ih hp'.2 (fun Q hQ => hm Q (by simp [hQ]))⟩
          intro Q hQ
          have hP := hm P (by simp)
          have hlt := hp'.1 Q hQ
          simp only [shiftDown]; omega
      exact haux suf1 hsuf1_pw (fun P hP => (hsuf1_mem P).mp hP |>.2)
    apply eq_of_pairwise_i_lt_iff suf2 (suf1.map (shiftDown delta))
      (List.Pairwise.filter _ hrest2_pw) hmap_pw
    intro Q
    rw [hsuf2_mem, List.mem_map]
    constructor
    · intro ⟨hQ_ps2, hQa⟩
      refine ⟨⟨Q.i + delta, Q.j + delta, Q.p⟩, ?_, by simp [shiftDown]⟩
      rw [hsuf1_mem, mem_checkPatterns_iff]
      refine ⟨?_, by dsimp only; omega⟩
      have hQ_cp := (mem_checkPatterns_iff l t w2 Q).mp hQ_ps2
      have hiff := isCheckPattern_iff_right l t w' ht a delta ha ⟨Q.i + delta, Q.j + delta, Q.p⟩ (by dsimp only; omega)
      have hsd : shiftDown delta ⟨Q.i + delta, Q.j + delta, Q.p⟩ = Q := by simp [shiftDown]
      rw [hsd] at hiff
      exact hiff.mpr hQ_cp
    · intro ⟨P, hP_suf1, hPQ⟩
      have ⟨hP_ps1, hPa⟩ := (hsuf1_mem P).mp hP_suf1
      have hP_cp := (mem_checkPatterns_iff l t w1 P).mp hP_ps1
      have hQ_cp := (isCheckPattern_iff_right l t w' ht a delta ha P hPa).mp hP_cp
      rw [hPQ] at hQ_cp
      refine ⟨(mem_checkPatterns_iff l t w2 Q).mpr hQ_cp, ?_⟩
      rw [← hPQ]; simp [shiftDown]; omega
  -- Define cut points iL and cutR
  let iL := min (minStart a mid1) (minStart a mid2)
  have hiL1 := minStart_spec mid1 a
  have hiL2 := minStart_spec mid2 a
  have hiL_le_a : iL ≤ a := by omega
  have hiL_le_mid1 : ∀ Q ∈ mid1, iL ≤ Q.i := fun Q hQ => Nat.le_trans (Nat.min_le_left _ _) (hiL1.2.1 Q hQ)
  have hiL_le_mid2 : ∀ Q ∈ mid2, iL ≤ Q.i := fun Q hQ => Nat.le_trans (Nat.min_le_right _ _) (hiL2.2.1 Q hQ)
  let end1 := maxDelEnd l t (a + delta) mid1
  let end2 := maxDelEnd l t a mid2
  have hend1 := maxDelEnd_spec l t mid1 (a + delta)
  have hend2 := maxDelEnd_spec l t mid2 a
  let cutR := max end1 (end2 + delta)
  -- Establish v1 := collapseAux l t w1 suf1, v2 := collapseAux l t w2 suf2
  let v1 := collapseAux l t w1 suf1
  let v2 := collapseAux l t w2 suf2
  have hv_drop : v1.drop (a + delta) = v2.drop a := by
    have hdrop0 : w1.drop (a + delta) = w2.drop a := by
      dsimp only [w1, w2]
      rw [shortenAt_eq_take_append_drop]
      have hta : (w'.take a).length = a := by simp; omega
      rw [List.drop_append, List.drop_of_length_le (Nat.le_of_eq hta), List.nil_append, hta, Nat.sub_self, List.drop_zero]
    rw [show v2 = collapseAux l t w2 (suf1.map (shiftDown delta)) by rw [← hsuf_eq]]
    exact collapseAux_drop_shift l t delta a w1 w2 suf1 (fun P hP => by
      have ⟨hP1, hPa⟩ := (hsuf1_mem P).mp hP
      have hcp := (mem_checkPatterns_iff l t w1 P).mp hP1
      exact ⟨by omega, by have := hcp.1; omega⟩) hdrop0
  have hsuf1_cd : suf1.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) :=
    pairwise_core_disjoint_of_sublist l t w1 ht suf1 hsuf1_pw (fun P hP => (hsuf1_mem P).mp hP |>.1)
  have hsuf2_cd : suf2.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) :=
    pairwise_core_disjoint_of_sublist l t w2 ht suf2 (List.Pairwise.filter _ hrest2_pw)
      (fun P hP => (hsuf2_mem P).mp hP |>.1)
  have hv1_len : v1.length = w1.length - (suf1.map (delCount l t)).sum :=
    collapseAux_length_of_cd l t w1 suf1 hsuf1_cd (fun P hP => by
      have hcp := (mem_checkPatterns_iff l t w1 P).mp ((hsuf1_mem P).mp hP).1
      have hdl := delCount_le l t P hcp.2.2.2.2.1
      dsimp only [CheckPattern.len] at hdl
      have := hcp.1; have := hcp.2.1; omega)
  have hv2_len : v2.length = w2.length - (suf2.map (delCount l t)).sum :=
    collapseAux_length_of_cd l t w2 suf2 hsuf2_cd (fun P hP => by
      have hcp := (mem_checkPatterns_iff l t w2 P).mp ((hsuf2_mem P).mp hP).1
      have hdl := delCount_le l t P hcp.2.2.2.2.1
      dsimp only [CheckPattern.len] at hdl
      have := hcp.1; have := hcp.2.1; omega)
  have hsuf_del_eq : (suf2.map (delCount l t)).sum = (suf1.map (delCount l t)).sum := by
    rw [hsuf_eq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro P hP
    have ⟨hP1, hPa⟩ := (hsuf1_mem P).mp hP
    have hcp := (mem_checkPatterns_iff l t w1 P).mp hP1
    exact delCount_shiftDown l t delta P (by omega) (by have := hcp.1; omega)
  have hv_len_rel : v1.length = v2.length + delta := by
    have h1 : (v1.drop (a + delta)).length = (v2.drop a).length := by rw [hv_drop]
    simp only [List.length_drop] at h1
    -- Also a + delta ≤ v1.length since all suf1 have i > a + delta
    have ha1_v1 : a + delta ≤ v1.length := by
      have hspan := delSum_le_span l t suf1 (a + delta) w1.length hsuf1_cd
        (fun P hP => by
          have ⟨hP1, hPa⟩ := (hsuf1_mem P).mp hP
          have hcp := (mem_checkPatterns_iff l t w1 P).mp hP1
          have hdl := delCount_le l t P hcp.2.2.2.2.1
          dsimp only [CheckPattern.len] at hdl
          exact ⟨by omega, by have := hcp.1; have := hcp.2.1; omega⟩) ha'
      omega
    have ha2_v2 : a ≤ v2.length := by
      have hspan := delSum_le_span l t suf1 (a + delta) w1.length hsuf1_cd
        (fun P hP => by
          have ⟨hP1, hPa⟩ := (hsuf1_mem P).mp hP
          have hcp := (mem_checkPatterns_iff l t w1 P).mp hP1
          have hdl := delCount_le l t P hcp.2.2.2.2.1
          dsimp only [CheckPattern.len] at hdl
          exact ⟨by omega, by have := hcp.1; have := hcp.2.1; omega⟩) ha'
      rw [hv2_len, hsuf_del_eq, hw2_len]
      clear hv_drop hv1_len hv2_len hsuf_del_eq hend1 hend2 hiL1 hiL2 hsuf1_cd hsuf2_cd hsuf_eq hpref_eq
      omega
    clear hv_drop hend1 hend2 hiL1 hiL2 hsuf1_cd hsuf2_cd hsuf_eq hpref_eq
    omega
  -- Check end1 ≤ v1.length and end2 ≤ v2.length
  have hend1_le_v1 : end1 ≤ v1.length := by
    dsimp only [end1]
    rcases hend1.2.2 with heq | ⟨Q, hQ, heq⟩
    · rw [heq]
      have hspan := delSum_le_span l t suf1 (a + delta) w1.length hsuf1_cd
        (fun P hP => by
          have ⟨hP1, hPa⟩ := (hsuf1_mem P).mp hP
          have hcp := (mem_checkPatterns_iff l t w1 P).mp hP1
          have hdl := delCount_le l t P hcp.2.2.2.2.1
          dsimp only [CheckPattern.len] at hdl
          exact ⟨by omega, by have := hcp.1; have := hcp.2.1; omega⟩) ha'
      rw [hv1_len]; clear hv_drop hv1_len hv2_len hsuf_del_eq hend1 hend2 hiL1 hiL2 hsuf1_cd hsuf2_cd hsuf_eq hpref_eq; omega
    · rw [heq]
      have hQ_ps1 := ((hmid1_mem Q).mp hQ).1
      have hQ_cp := (mem_checkPatterns_iff l t w1 Q).mp hQ_ps1
      have hdlQ := delCount_le l t Q hQ_cp.2.2.2.2.1
      dsimp only [CheckPattern.len] at hdlQ
      have hQ_le_w1 : Q.i + delCount l t Q ≤ w1.length := by have := hQ_cp.1; have := hQ_cp.2.1; omega
      have hspan := delSum_le_span l t suf1 (Q.i + delCount l t Q) w1.length hsuf1_cd
        (fun P hP => by
          have hP_ps1 := ((hsuf1_mem P).mp hP).1
          have hP_cp := (mem_checkPatterns_iff l t w1 P).mp hP_ps1
          have hdlP := delCount_le l t P hP_cp.2.2.2.2.1
          dsimp only [CheckPattern.len] at hdlP
          have hpw := hpw1_i
          change ps1.Pairwise (fun P1 P2 => P1.i < P2.i) at hpw
          rw [hps1_eq] at hpw
          have hQP : Q.i < P.i := (List.pairwise_append.mp hpw).2.2 Q (by simp [hQ]) P hP
          have hcd := checkPattern_core_disjoint_left l t w1 ht Q P hQ_cp hP_cp hQP
          exact ⟨by omega, by have := hP_cp.1; have := hP_cp.2.1; omega⟩) hQ_le_w1
      rw [hv1_len]; clear hv_drop hv1_len hv2_len hsuf_del_eq hend1 hend2 hiL1 hiL2 hsuf1_cd hsuf2_cd hsuf_eq hpref_eq; omega
  have hend2_le_v2 : end2 ≤ v2.length := by
    dsimp only [end2]
    rcases hend2.2.2 with heq | ⟨Q, hQ, heq⟩
    · rw [heq]
      have hspan := delSum_le_span l t suf1 (a + delta) w1.length hsuf1_cd
        (fun P hP => by
          have ⟨hP1, hPa⟩ := (hsuf1_mem P).mp hP
          have hcp := (mem_checkPatterns_iff l t w1 P).mp hP1
          have hdl := delCount_le l t P hcp.2.2.2.2.1
          dsimp only [CheckPattern.len] at hdl
          exact ⟨by omega, by have := hcp.1; have := hcp.2.1; omega⟩) ha'
      rw [hv2_len, hsuf_del_eq, hw2_len]
      clear hv_drop hv1_len hv2_len hsuf_del_eq hend1 hend2 hiL1 hiL2 hsuf1_cd hsuf2_cd hsuf_eq hpref_eq; omega
    · rw [heq]
      have hQ_ps2 := ((hmid2_mem Q).mp hQ).1
      have hQ_cp := (mem_checkPatterns_iff l t w2 Q).mp hQ_ps2
      have hdlQ := delCount_le l t Q hQ_cp.2.2.2.2.1
      dsimp only [CheckPattern.len] at hdlQ
      have hQ_le_w2 : Q.i + delCount l t Q ≤ w2.length := by have := hQ_cp.1; have := hQ_cp.2.1; omega
      have hspan := delSum_le_span l t suf2 (Q.i + delCount l t Q) w2.length hsuf2_cd
        (fun P hP => by
          have hP_ps2 := ((hsuf2_mem P).mp hP).1
          have hP_cp := (mem_checkPatterns_iff l t w2 P).mp hP_ps2
          have hdlP := delCount_le l t P hP_cp.2.2.2.2.1
          dsimp only [CheckPattern.len] at hdlP
          have hpw := hpw2_i
          change ps2.Pairwise (fun P1 P2 => P1.i < P2.i) at hpw
          rw [hps2_eq] at hpw
          have hQP : Q.i < P.i := (List.pairwise_append.mp hpw).2.2 Q (by simp [hQ]) P hP
          have hcd := checkPattern_core_disjoint_left l t w2 ht Q P hQ_cp hP_cp hQP
          exact ⟨by omega, by have := hP_cp.1; have := hP_cp.2.1; omega⟩) hQ_le_w2
      rw [hv2_len]; clear hv_drop hv1_len hv2_len hsuf_del_eq hend1 hend2 hiL1 hiL2 hsuf1_cd hsuf2_cd hsuf_eq hpref_eq; omega
  have hcutR_le_v1 : cutR ≤ v1.length := by omega
  have hcutR_le_v2 : cutR - delta ≤ v2.length := by omega
  -- Common prefix P and common suffix S
  let dPref := (pref1.map (delCount l t)).sum
  let dMid1 := (mid1.map (delCount l t)).sum
  let dMid2 := (mid2.map (delCount l t)).sum
  have hpref1_cd : pref1.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) :=
    pairwise_core_disjoint_of_sublist l t w1 ht pref1 (List.Pairwise.filter _ hpw1_i)
      (fun P hP => (hpref1_mem P).mp hP |>.1)
  have hmid1_cd : mid1.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) :=
    pairwise_core_disjoint_of_sublist l t w1 ht mid1 (List.Pairwise.filter _ hrest1_pw)
      (fun P hP => (hmid1_mem P).mp hP |>.1)
  have hmid2_cd : mid2.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) :=
    pairwise_core_disjoint_of_sublist l t w2 ht mid2 (List.Pairwise.filter _ hrest2_pw)
      (fun P hP => (hmid2_mem P).mp hP |>.1)
  have hpref_le_iL : ∀ R ∈ pref1, R.i + delCount l t R ≤ iL := by
    intro R hR
    have ⟨hR1, hRj⟩ := (hpref1_mem R).mp hR
    have hR1_cp := (mem_checkPatterns_iff l t w1 R).mp hR1
    have hR2 : R ∈ pref2 := hpref_eq ▸ hR
    have ⟨hR2_ps, _⟩ := (hpref2_mem R).mp hR2
    have hR2_cp := (mem_checkPatterns_iff l t w2 R).mp hR2_ps
    have hdl := delCount_le l t R hR1_cp.2.2.2.2.1
    dsimp only [CheckPattern.len] at hdl
    have hR_ij := hR1_cp.1
    have hle1 : R.i + delCount l t R ≤ minStart a mid1 := by
      rcases hiL1.2.2 with heq | ⟨Q, hQ, heq⟩
      · rw [heq]; omega
      · rw [heq]
        have ⟨hQ1, _, _⟩ := (hmid1_mem Q).mp hQ
        have hQ_cp := (mem_checkPatterns_iff l t w1 Q).mp hQ1
        have hRQ : R.i < Q.i := by
          have hpw := hpw1_i
          change ps1.Pairwise (fun P1 P2 => P1.i < P2.i) at hpw
          rw [hps1_eq] at hpw
          exact (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2 R hR Q hQ
        have hcd := checkPattern_core_disjoint_left l t w1 ht R Q hR1_cp hQ_cp hRQ
        omega
    have hle2 : R.i + delCount l t R ≤ minStart a mid2 := by
      rcases hiL2.2.2 with heq | ⟨Q, hQ, heq⟩
      · rw [heq]; omega
      · rw [heq]
        have ⟨hQ2, _, _⟩ := (hmid2_mem Q).mp hQ
        have hQ_cp := (mem_checkPatterns_iff l t w2 Q).mp hQ2
        have hRQ : R.i < Q.i := by
          have hpw := hpw2_i
          change ps2.Pairwise (fun P1 P2 => P1.i < P2.i) at hpw
          rw [hps2_eq] at hpw
          exact (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2 R hR2 Q hQ
        have hcd := checkPattern_core_disjoint_left l t w2 ht R Q hR2_cp hQ_cp hRQ
        omega
    exact Nat.le_min.mpr ⟨hle1, hle2⟩
  let u1 := collapseAux l t v1 mid1
  let u2 := collapseAux l t v2 mid2
  have hc1_eq : collapse l t w1 = collapseAux l t u1 pref1 := by
    change collapseAux l t w1 ps1 = _
    rw [hps1_eq, collapseAux_append, collapseAux_append]
  have hc2_eq : collapse l t w2 = collapseAux l t u2 pref1 := by
    change collapseAux l t w2 ps2 = _
    rw [hps2_eq, ← hpref_eq, collapseAux_append, collapseAux_append]
  -- u1 and u2 agree on take iL
  have hu1_take : u1.take iL = w1.take iL := by
    have h1 : u1.take iL = v1.take iL :=
      collapseAux_take_right_unchanged l t v1 mid1 iL hiL_le_mid1
    have h2 : v1.take iL = w1.take iL :=
      collapseAux_take_right_unchanged l t w1 suf1 iL (fun Q hQ => by
        have := (hsuf1_mem Q).mp hQ |>.2; omega)
    rw [h1, h2]
  have hu2_take : u2.take iL = w2.take iL := by
    have h1 : u2.take iL = v2.take iL :=
      collapseAux_take_right_unchanged l t v2 mid2 iL hiL_le_mid2
    have h2 : v2.take iL = w2.take iL :=
      collapseAux_take_right_unchanged l t w2 suf2 iL (fun Q hQ => by
        have := (hsuf2_mem Q).mp hQ |>.2; omega)
    rw [h1, h2]
  have hw_take : w1.take iL = w2.take iL := by
    dsimp only [w1, w2]
    rw [shortenAt_eq_take_append_drop]
    have hta : (w'.take a).length = a := by simp; omega
    rw [List.take_append_of_le_length (by omega), List.take_take]
    congr 1; omega
  have hu1_drop := collapseAux_drop_unchanged l t v1 mid1 cutR hmid1_cd
    (fun Q hQ => Nat.le_trans (hend1.2.1 Q hQ) (Nat.le_max_left _ _)) hcutR_le_v1
  have hu2_drop := collapseAux_drop_unchanged l t v2 mid2 (cutR - delta) hmid2_cd
    (fun Q hQ => by have := hend2.2.1 Q hQ; omega) hcutR_le_v2
  have hdMid1_le : dMid1 ≤ cutR - iL :=
    delSum_le_span l t mid1 iL cutR hmid1_cd
      (fun Q hQ => ⟨hiL_le_mid1 Q hQ, Nat.le_trans (hend1.2.1 Q hQ) (Nat.le_max_left _ _)⟩)
      (by omega)
  have hdMid2_le : dMid2 ≤ (cutR - delta) - iL :=
    delSum_le_span l t mid2 iL (cutR - delta) hmid2_cd
      (fun Q hQ => ⟨hiL_le_mid2 Q hQ, by have := hend2.2.1 Q hQ; omega⟩)
      (by omega)
  have hdPref_le : dPref ≤ iL :=
    delSum_le_span l t pref1 0 iL hpref1_cd
      (fun R hR => ⟨Nat.zero_le _, hpref_le_iL R hR⟩) (Nat.zero_le _)
  have hu1_len : u1.length = v1.length - dMid1 := hu1_drop.2
  have hu2_len : u2.length = v2.length - dMid2 := hu2_drop.2
  have hc_take := collapseAux_take_unchanged l t u1 u2 pref1 iL hpref1_cd hpref_le_iL
    (by omega) (by omega) (by rw [hu1_take, hu2_take, hw_take])
  have hc1_drop := collapseAux_drop_unchanged l t u1 pref1 (cutR - dMid1) hpref1_cd
    (fun R hR => by have := hpref_le_iL R hR; omega) (by omega)
  have hc2_drop := collapseAux_drop_unchanged l t u2 pref1 (cutR - delta - dMid2) hpref1_cd
    (fun R hR => by have := hpref_le_iL R hR; omega) (by omega)
  have hv_drop_cutR : v1.drop cutR = v2.drop (cutR - delta) := by
    have h1 : v1.drop cutR = (v1.drop (a + delta)).drop (cutR - (a + delta)) := by
      rw [List.drop_drop]; congr 1; omega
    have h2 : v2.drop (cutR - delta) = (v2.drop a).drop (cutR - (a + delta)) := by
      rw [List.drop_drop]; congr 1; omega
    rw [h1, h2, hv_drop]
  -- Now construct P, U, V, S
  let c1 := collapse l t w1
  let c2 := collapse l t w2
  let pLen := iL - dPref
  let uEnd := cutR - dMid1 - dPref
  let vEnd := cutR - delta - dMid2 - dPref
  let P := c1.take pLen
  let U := (c1.take uEnd).drop pLen
  let V := (c2.take vEnd).drop pLen
  let S := v1.drop cutR
  have hP_eq : c2.take pLen = P := by
    change (collapse l t w2).take pLen = (collapse l t w1).take pLen
    rw [hc1_eq, hc2_eq]
    exact hc_take.1.symm
  have hS1_eq : c1.drop uEnd = S := by
    change (collapse l t w1).drop uEnd = v1.drop cutR
    rw [hc1_eq, hc1_drop.1, hu1_drop.1]
  have hS2_eq : c2.drop vEnd = S := by
    change (collapse l t w2).drop vEnd = v1.drop cutR
    rw [hc2_eq, hc2_drop.1, hu2_drop.1, ← hv_drop_cutR]
  have hc1_decomp : c1 = P ++ U ++ S := by
    have h := take_drop_decomp c1 pLen uEnd (by omega)
    rw [hS1_eq] at h; exact h
  have hc2_decomp : c2 = P ++ V ++ S := by
    have h := take_drop_decomp c2 pLen vEnd (by omega)
    rw [hP_eq, hS2_eq] at h; exact h
  have hU_len : U.length = (cutR - iL) - dMid1 := by
    have hc1_len : c1.length = v1.length - dMid1 - dPref := by
      change (collapse l t w1).length = _
      rw [hc1_eq, hc1_drop.2, hu1_drop.2]
    simp only [U, List.length_drop, List.length_take]
    omega
  have hV_len : V.length = (cutR - delta - iL) - dMid2 := by
    have hc2_len : c2.length = v2.length - dMid2 - dPref := by
      change (collapse l t w2).length = _
      rw [hc2_eq, hc2_drop.2, hu2_drop.2]
    simp only [V, List.length_drop, List.length_take]
    omega
  -- Now prove U.length ≤ 5 * l and V.length ≤ 5 * l!
  have hmid1_nd : mid1.Nodup := nodup_of_pairwise_i_lt mid1 (List.Pairwise.filter _ hrest1_pw)
  have hmid2_nd : mid2.Nodup := nodup_of_pairwise_i_lt mid2 (List.Pairwise.filter _ hrest2_pw)
  -- Helper: bound left piece (a - iL) in w1 (either < 2*l or covered by a Q_L ∈ mid1)
  have hleft1 : a - iL < 2 * l ∨ ∃ QL ∈ mid1, QL.i = iL ∧ a ≤ QL.j := by
    by_cases h1 : iL = a
    · left; omega
    · have hor : (∃ Q ∈ mid1, iL = Q.i) ∨ (∃ Q ∈ mid2, iL = Q.i) := by
        by_cases hm : minStart a mid1 ≤ minStart a mid2
        · have hiL_eq : iL = minStart a mid1 := Nat.min_eq_left hm
          rcases hiL1.2.2 with heq | ⟨Q, hQ, heq⟩
          · omega
          · left; exact ⟨Q, hQ, by omega⟩
        · have hiL_eq : iL = minStart a mid2 := Nat.min_eq_right (Nat.le_of_not_ge hm)
          rcases hiL2.2.2 with heq | ⟨Q, hQ, heq⟩
          · omega
          · right; exact ⟨Q, hQ, by omega⟩
      rcases hor with ⟨Q, hQ, hiL_Q⟩ | ⟨Q, hQ, hiL_Q⟩
      · right; exact ⟨Q, hQ, hiL_Q.symm, (hmid1_mem Q).mp hQ |>.2.1⟩
      · have ⟨hQ_ps2, hQa, _⟩ := (hmid2_mem Q).mp hQ
        have hQ_cp := (mem_checkPatterns_iff l t w2 Q).mp hQ_ps2
        by_cases hshort : a - Q.i < LMin l t Q.p + Q.p
        · left
          have := LMin_add_sub_one_lt_two_l ht hQ_cp.2.2.2.1
          omega
        · right
          have hsl_eq : slice w1 Q.i a = slice w2 Q.i a :=
            (shortenAt_slice_left w1 a (a + delta) Q.i a (by omega) ha (Nat.le_refl _)).symm
          have hper_w1 : HasPeriod (slice w1 Q.i (Q.i + (a - Q.i - Q.p) + Q.p)) Q.p := by
            rw [show Q.i + (a - Q.i - Q.p) + Q.p = a by omega, hsl_eq]
            have hsub : slice w2 Q.i a = slice (slice w2 Q.i Q.j) 0 (a - Q.i) := by
              rw [slice_slice w2 Q.i Q.j 0 (a - Q.i) hQ_cp.2.1 (by omega)]
              congr 1 <;> omega
            rw [hsub]
            exact hasPeriod_slice (slice w2 Q.i Q.j) Q.p 0 (a - Q.i) hQ_cp.2.2.2.2.2.1
          rcases extend_to_checkPattern l t w1 ht Q.i (a - Q.i - Q.p) Q.p hQ_cp.2.2.1 hQ_cp.2.2.2.1
            (by omega) (by omega) hper_w1 with ⟨QL, hQL_ps1, hQL_i, hQL_j, _⟩
          have hQL_a : a ≤ QL.j := by omega
          have hQL_mid1 : QL ∈ mid1 := (hmid1_mem QL).mpr ⟨hQL_ps1, hQL_a, by omega⟩
          have hQL_i_ge : iL ≤ QL.i := hiL_le_mid1 QL hQL_mid1
          exact ⟨QL, hQL_mid1, by omega, hQL_a⟩
  -- Helper: bound left piece (a - iL) in w2 (either < 2*l or covered by a Q_L ∈ mid2)
  have hleft2 : a - iL < 2 * l ∨ ∃ QL ∈ mid2, QL.i = iL ∧ a ≤ QL.j := by
    by_cases h1 : iL = a
    · left; omega
    · have hor : (∃ Q ∈ mid1, iL = Q.i) ∨ (∃ Q ∈ mid2, iL = Q.i) := by
        by_cases hm : minStart a mid1 ≤ minStart a mid2
        · have hiL_eq : iL = minStart a mid1 := Nat.min_eq_left hm
          rcases hiL1.2.2 with heq | ⟨Q, hQ, heq⟩
          · omega
          · left; exact ⟨Q, hQ, by omega⟩
        · have hiL_eq : iL = minStart a mid2 := Nat.min_eq_right (Nat.le_of_not_ge hm)
          rcases hiL2.2.2 with heq | ⟨Q, hQ, heq⟩
          · omega
          · right; exact ⟨Q, hQ, by omega⟩
      rcases hor with ⟨Q, hQ, hiL_Q⟩ | ⟨Q, hQ, hiL_Q⟩
      · have ⟨hQ_ps1, hQa, _⟩ := (hmid1_mem Q).mp hQ
        have hQ_cp := (mem_checkPatterns_iff l t w1 Q).mp hQ_ps1
        by_cases hshort : a - Q.i < LMin l t Q.p + Q.p
        · left
          have := LMin_add_sub_one_lt_two_l ht hQ_cp.2.2.2.1
          omega
        · right
          have hsl_eq : slice w2 Q.i a = slice w1 Q.i a :=
            shortenAt_slice_left w1 a (a + delta) Q.i a (by omega) ha (Nat.le_refl _)
          have hper_w2 : HasPeriod (slice w2 Q.i (Q.i + (a - Q.i - Q.p) + Q.p)) Q.p := by
            rw [show Q.i + (a - Q.i - Q.p) + Q.p = a by omega, hsl_eq]
            have hsub : slice w1 Q.i a = slice (slice w1 Q.i Q.j) 0 (a - Q.i) := by
              rw [slice_slice w1 Q.i Q.j 0 (a - Q.i) hQ_cp.2.1 (by omega)]
              congr 1 <;> omega
            rw [hsub]
            exact hasPeriod_slice (slice w1 Q.i Q.j) Q.p 0 (a - Q.i) hQ_cp.2.2.2.2.2.1
          rcases extend_to_checkPattern l t w2 ht Q.i (a - Q.i - Q.p) Q.p hQ_cp.2.2.1 hQ_cp.2.2.2.1
            (by omega) (by omega) hper_w2 with ⟨QL, hQL_ps2, hQL_i, hQL_j, _⟩
          have hQL_a : a ≤ QL.j := by omega
          have hQL_mid2 : QL ∈ mid2 := (hmid2_mem QL).mpr ⟨hQL_ps2, hQL_a, by omega⟩
          have hQL_i_ge : iL ≤ QL.i := hiL_le_mid2 QL hQL_mid2
          exact ⟨QL, hQL_mid2, by omega, hQL_a⟩
      · right; exact ⟨Q, hQ, hiL_Q.symm, (hmid2_mem Q).mp hQ |>.2.1⟩
  -- Helper: bound right piece (cutR - (a + delta)) in w1 (either = 0 or covered by QR ∈ mid1 with cutR ≤ QR.j)
  have hright1 : cutR - (a + delta) < 2 * l ∨ ∃ QR ∈ mid1, cutR ≤ QR.j := by
    clear hc1_decomp hc2_decomp hc1_eq hc2_eq hU_len hV_len hS1_eq hS2_eq hu1_drop hu2_drop hu1_len hu2_len hleft1 hleft2
    by_cases hc0 : cutR = a + delta
    · left; omega
    · by_cases h12 : end2 + delta ≤ end1
      · right
        have hcut_eq : cutR = end1 := Nat.max_eq_left h12
        rcases hend1.2.2 with heq | ⟨Q, hQ, heq⟩
        · omega
        · have ⟨hQ_ps1, _, _⟩ := (hmid1_mem Q).mp hQ
          have hQ_cp := (mem_checkPatterns_iff l t w1 Q).mp hQ_ps1
          have hdl := delCount_le l t Q hQ_cp.2.2.2.2.1
          dsimp only [CheckPattern.len] at hdl
          exact ⟨Q, hQ, by omega⟩
      · have hcut_eq : cutR = end2 + delta := Nat.max_eq_right (Nat.le_of_not_ge h12)
        rcases hend2.2.2 with heq | ⟨Q, hQ, heq⟩
        · omega
        · have ⟨hQ_ps2, _, hQi⟩ := (hmid2_mem Q).mp hQ
          have hQ_cp := (mem_checkPatterns_iff l t w2 Q).mp hQ_ps2
          have hdl := delCount_le l t Q hQ_cp.2.2.2.2.1
          dsimp only [CheckPattern.len] at hdl
          by_cases hshort : Q.j - a < LMin l t Q.p + Q.p
          · left
            have := LMin_add_sub_one_lt_two_l ht hQ_cp.2.2.2.1
            omega
          · right
            have hsl_eq : slice w1 (a + delta) (Q.j + delta) = slice w2 a Q.j := by
              have hqj := hQ_cp.2.1
              have h := shortenAt_slice_right w1 a (a + delta) a Q.j
                (Nat.le_add_right a delta) (by omega) (Nat.le_refl _) (by omega)
              simpa [Nat.add_sub_cancel_left] using h.symm
            have hper_w1 : HasPeriod (slice w1 (a + delta) ((a + delta) + (Q.j - a - Q.p) + Q.p)) Q.p := by
              rw [show (a + delta) + (Q.j - a - Q.p) + Q.p = Q.j + delta by omega, hsl_eq]
              have hsub : slice w2 a Q.j = slice (slice w2 Q.i Q.j) (a - Q.i) (Q.j - Q.i) := by
                rw [slice_slice w2 Q.i Q.j (a - Q.i) (Q.j - Q.i) hQ_cp.2.1 (by omega)]
                congr 1 <;> omega
              rw [hsub]
              exact hasPeriod_slice (slice w2 Q.i Q.j) Q.p (a - Q.i) (Q.j - Q.i) hQ_cp.2.2.2.2.2.1
            rcases extend_to_checkPattern l t w1 ht (a + delta) (Q.j - a - Q.p) Q.p
              hQ_cp.2.2.1 hQ_cp.2.2.2.1 (by omega) (by have := hQ_cp.2.1; omega) hper_w1 with
              ⟨QR, hQR_ps1, hQR_i, hQR_j, _⟩
            have hQR_mid1 : QR ∈ mid1 := (hmid1_mem QR).mpr ⟨hQR_ps1, by omega, hQR_i⟩
            exact ⟨QR, hQR_mid1, by omega⟩
  -- Helper: bound right piece (cutR - delta - a) in w2 (either = 0 or covered by QR ∈ mid2 with cutR - delta ≤ QR.j)
  have hright2 : cutR - (a + delta) < 2 * l ∨ ∃ QR ∈ mid2, cutR - delta ≤ QR.j := by
    clear hc1_decomp hc2_decomp hc1_eq hc2_eq hU_len hV_len hS1_eq hS2_eq hu1_drop hu2_drop hu1_len hu2_len hleft1 hleft2 hright1
    by_cases hc0 : cutR = a + delta
    · left; omega
    · by_cases h12 : end1 ≤ end2 + delta
      · right
        have hcut_eq : cutR = end2 + delta := Nat.max_eq_right h12
        rcases hend2.2.2 with heq | ⟨Q, hQ, heq⟩
        · omega
        · have ⟨hQ_ps2, _, _⟩ := (hmid2_mem Q).mp hQ
          have hQ_cp := (mem_checkPatterns_iff l t w2 Q).mp hQ_ps2
          have hdl := delCount_le l t Q hQ_cp.2.2.2.2.1
          dsimp only [CheckPattern.len] at hdl
          exact ⟨Q, hQ, by omega⟩
      · have hcut_eq : cutR = end1 := Nat.max_eq_left (Nat.le_of_not_ge h12)
        rcases hend1.2.2 with heq | ⟨Q, hQ, heq⟩
        · omega
        · have ⟨hQ_ps1, _, hQi⟩ := (hmid1_mem Q).mp hQ
          have hQ_cp := (mem_checkPatterns_iff l t w1 Q).mp hQ_ps1
          have hdl := delCount_le l t Q hQ_cp.2.2.2.2.1
          dsimp only [CheckPattern.len] at hdl
          by_cases hshort : Q.j - (a + delta) < LMin l t Q.p + Q.p
          · left
            have := LMin_add_sub_one_lt_two_l ht hQ_cp.2.2.2.1
            omega
          · right
            have hsl_eq : slice w2 a (Q.j - delta) = slice w1 (a + delta) Q.j := by
              have hqj := hQ_cp.2.1
              have h := shortenAt_slice_right w1 a (a + delta) a (Q.j - delta)
                (Nat.le_add_right a delta) (by omega) (Nat.le_refl _) (by omega)
              simp only [Nat.add_sub_cancel_left] at h
              rw [show Q.j - delta + delta = Q.j by omega] at h
              exact h
            have hper_w2 : HasPeriod (slice w2 a (a + (Q.j - (a + delta) - Q.p) + Q.p)) Q.p := by
              rw [show a + (Q.j - (a + delta) - Q.p) + Q.p = Q.j - delta by omega, hsl_eq]
              have hsub : slice w1 (a + delta) Q.j =
                  slice (slice w1 Q.i Q.j) (a + delta - Q.i) (Q.j - Q.i) := by
                rw [slice_slice w1 Q.i Q.j (a + delta - Q.i) (Q.j - Q.i) hQ_cp.2.1 (by omega)]
                congr 1 <;> omega
              rw [hsub]
              exact hasPeriod_slice (slice w1 Q.i Q.j) Q.p (a + delta - Q.i) (Q.j - Q.i) hQ_cp.2.2.2.2.2.1
            rcases extend_to_checkPattern l t w2 ht a (Q.j - (a + delta) - Q.p) Q.p
              hQ_cp.2.2.1 hQ_cp.2.2.2.1 (by omega) (by have := hQ_cp.2.1; omega) hper_w2 with
              ⟨QR, hQR_ps2, hQR_i, hQR_j, _⟩
            have hQR_mid2 : QR ∈ mid2 := (hmid2_mem QR).mpr ⟨hQR_ps2, by omega, hQR_i⟩
            exact ⟨QR, hQR_mid2, by omega⟩
  -- Combine bounds for U.length ≤ 5 * l
  have hU_bound : U.length ≤ 5 * l := by
    rw [hU_len]
    clear hc1_decomp hc2_decomp hc1_eq hc2_eq hU_len hV_len hS1_eq hS2_eq hu1_drop hu2_drop hu1_len hu2_len hleft2 hright2
    rcases hleft1 with hL_lt | ⟨QL, hQL_mid, hQL_i, hQL_j⟩
    · rcases hright1 with hR0 | ⟨QR, hQR_mid, hQR_j⟩
      · omega
      · have hQR_cp := (mem_checkPatterns_iff l t w1 QR).mp ((hmid1_mem QR).mp hQR_mid).1
        have hQR_lt := len_sub_delCount_lt_two_l l t QR ht hQR_cp.2.2.1 hQR_cp.2.2.2.1 hQR_cp.2.2.2.2.1
        have hQR_i := ((hmid1_mem QR).mp hQR_mid).2.2
        have hQR_le : delCount l t QR ≤ dMid1 := mem_le_map_sum (delCount l t) mid1 QR hQR_mid
        unfold CheckPattern.len at hQR_lt
        omega
    · have hQL_cp := (mem_checkPatterns_iff l t w1 QL).mp ((hmid1_mem QL).mp hQL_mid).1
      have hQL_lt := len_sub_delCount_lt_two_l l t QL ht hQL_cp.2.2.1 hQL_cp.2.2.2.1 hQL_cp.2.2.2.2.1
      unfold CheckPattern.len at hQL_lt
      rcases hright1 with hR0 | ⟨QR, hQR_mid, hQR_j⟩
      · have hQL_le : delCount l t QL ≤ dMid1 := mem_le_map_sum (delCount l t) mid1 QL hQL_mid
        omega
      · by_cases heq : QL = QR
        · subst heq
          have hQL_le : delCount l t QL ≤ dMid1 := mem_le_map_sum (delCount l t) mid1 QL hQL_mid
          omega
        · have hQR_cp := (mem_checkPatterns_iff l t w1 QR).mp ((hmid1_mem QR).mp hQR_mid).1
          have hQR_lt := len_sub_delCount_lt_two_l l t QR ht hQR_cp.2.2.1 hQR_cp.2.2.2.1 hQR_cp.2.2.2.2.1
          have hQR_i := ((hmid1_mem QR).mp hQR_mid).2.2
          have hboth := two_mem_le_map_sum (delCount l t) mid1 QL QR hmid1_nd hQL_mid hQR_mid heq
          unfold CheckPattern.len at hQR_lt
          omega
  -- Combine bounds for V.length ≤ 5 * l
  have hV_bound : V.length ≤ 5 * l := by
    rw [hV_len]
    clear hc1_decomp hc2_decomp hc1_eq hc2_eq hU_len hV_len hS1_eq hS2_eq hu1_drop hu2_drop hu1_len hu2_len hleft1 hright1 hU_bound
    rcases hleft2 with hL_lt | ⟨QL, hQL_mid, hQL_i, hQL_j⟩
    · rcases hright2 with hR0 | ⟨QR, hQR_mid, hQR_j⟩
      · omega
      · have hQR_cp := (mem_checkPatterns_iff l t w2 QR).mp ((hmid2_mem QR).mp hQR_mid).1
        have hQR_lt := len_sub_delCount_lt_two_l l t QR ht hQR_cp.2.2.1 hQR_cp.2.2.2.1 hQR_cp.2.2.2.2.1
        have hQR_i := ((hmid2_mem QR).mp hQR_mid).2.2
        have hQR_le : delCount l t QR ≤ dMid2 := mem_le_map_sum (delCount l t) mid2 QR hQR_mid
        unfold CheckPattern.len at hQR_lt
        omega
    · have hQL_cp := (mem_checkPatterns_iff l t w2 QL).mp ((hmid2_mem QL).mp hQL_mid).1
      have hQL_lt := len_sub_delCount_lt_two_l l t QL ht hQL_cp.2.2.1 hQL_cp.2.2.2.1 hQL_cp.2.2.2.2.1
      unfold CheckPattern.len at hQL_lt
      rcases hright2 with hR0 | ⟨QR, hQR_mid, hQR_j⟩
      · have hQL_le : delCount l t QL ≤ dMid2 := mem_le_map_sum (delCount l t) mid2 QL hQL_mid
        omega
      · by_cases heq : QL = QR
        · subst heq
          have hQL_le : delCount l t QL ≤ dMid2 := mem_le_map_sum (delCount l t) mid2 QL hQL_mid
          omega
        · have hQR_cp := (mem_checkPatterns_iff l t w2 QR).mp ((hmid2_mem QR).mp hQR_mid).1
          have hQR_lt := len_sub_delCount_lt_two_l l t QR ht hQR_cp.2.2.1 hQR_cp.2.2.2.1 hQR_cp.2.2.2.2.1
          have hQR_i := ((hmid2_mem QR).mp hQR_mid).2.2
          have hboth := two_mem_le_map_sum (delCount l t) mid2 QL QR hmid2_nd hQL_mid hQR_mid heq
          unfold CheckPattern.len at hQR_lt
          omega
  -- Pattern-length prefix/suffix alignment and collapsed index bounds
  have hlen_pL1 : (patternLengths l t w1).length = pref1.length + mid1.length + suf1.length := by
    change (ps1.map CheckPattern.len).length = _
    rw [hps1_eq]; simp [Nat.add_assoc]
  have hlen_pL2 : (patternLengths l t w2).length = pref1.length + mid2.length + suf1.length := by
    change (ps2.map CheckPattern.len).length = _
    rw [hps2_eq, ← hpref_eq, hsuf_eq]; simp [Nat.add_assoc]
  have htake_pL : (patternLengths l t w1).take pref1.length = (patternLengths l t w2).take pref1.length := by
    change (ps1.map CheckPattern.len).take pref1.length = (ps2.map CheckPattern.len).take pref1.length
    rw [hps1_eq, hps2_eq, ← hpref_eq, List.map_append, List.map_append, List.map_append, List.map_append,
      List.append_assoc, List.append_assoc]
    rw [List.take_left' (by simp), List.take_left' (by simp)]
  have hdrop_pL : (patternLengths l t w1).drop (pref1.length + mid1.length) =
      (patternLengths l t w2).drop (pref1.length + mid2.length) := by
    change (ps1.map CheckPattern.len).drop (pref1.length + mid1.length) =
      (ps2.map CheckPattern.len).drop (pref1.length + mid2.length)
    rw [hps1_eq, hps2_eq, ← hpref_eq, hsuf_eq, List.map_append, List.map_append, List.map_append, List.map_append]
    rw [List.drop_left' (by simp), List.drop_left' (by simp), List.map_map]
    apply List.map_congr_left
    intro Q hQ
    have hQ1 := (hsuf1_mem Q).mp hQ
    have hQ_cp := (mem_checkPatterns_iff l t w1 Q).mp hQ1.1
    simp only [Function.comp_apply, shiftDown, CheckPattern.len]
    have := hQ_cp.1; omega
  have hP_len_eq : P.length = pLen := by
    have hc1_len : c1.length = v1.length - dMid1 - dPref := by
      change (collapse l t w1).length = _
      rw [hc1_eq, hc1_drop.2, hu1_drop.2]
    have hle : pLen ≤ c1.length := by
      have h1 : iL ≤ cutR := Nat.le_trans hiL_le_a (Nat.le_trans (Nat.le_add_right a delta) (Nat.le_trans hend1.1 (Nat.le_max_left _ _)))
      have h2 : cutR - dMid1 ≤ v1.length - dMid1 := Nat.sub_le_sub_right hcutR_le_v1 dMid1
      have h3 : iL ≤ cutR - dMid1 := by exact Nat.le_sub_of_add_le (by have := Nat.add_le_add_left hdMid1_le iL; rw [Nat.add_sub_of_le h1] at this; exact this)
      rw [hc1_len]
      exact Nat.sub_le_sub_right (Nat.le_trans h3 h2) dPref
    simp only [P, List.length_take]
    exact Nat.min_eq_left hle
  have hPU_len_eq : P.length + U.length = uEnd := by
    rw [hP_len_eq, hU_len]
    have h1 : iL ≤ cutR := Nat.le_trans hiL_le_a (Nat.le_trans (Nat.le_add_right a delta) (Nat.le_trans hend1.1 (Nat.le_max_left _ _)))
    dsimp only [pLen, uEnd]
    have h2 : iL + dMid1 ≤ cutR := by
      have := Nat.add_le_add_left hdMid1_le iL
      rw [Nat.add_sub_of_le h1] at this; exact this
    have h3 : (iL - dPref) + (cutR - iL - dMid1) = cutR - dMid1 - dPref := by
      have hsub1 : cutR - iL - dMid1 = cutR - dMid1 - iL := by
        rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm]
      have hle_sub : iL ≤ cutR - dMid1 := Nat.le_sub_of_add_le h2
      rw [hsub1, Nat.add_comm, ← Nat.add_sub_assoc hdPref_le, Nat.sub_add_cancel hle_sub]
    exact h3
  have hcol_get : ∀ m (hm : m < (checkPatterns l t (collapse l t w1)).length) (hm1 : m < ps1.length),
      (checkPatterns l t (collapse l t w1))[m]'hm =
        ⟨ps1[m].i - ((ps1.take m).map (delCount l t)).sum,
         ps1[m].j - ((ps1.take m).map (delCount l t)).sum - delCount l t ps1[m],
         ps1[m].p⟩ := by
    intro m hm hm1
    have hcc := checkPatterns_collapse l t w1 ht
    have hget : (checkPatterns l t (collapse l t w1))[m]'hm =
        (collapsedPatternsAux l t 0 ps1)[m]'(by simpa [hcc] using hm) := by
      simp [hcc]; rfl
    rw [hget, collapsedPatternsAux_getElem l t ps1 0 m _ hm1]
    simp only [Nat.sub_zero]
  have hps1_len_eq : (checkPatterns l t (collapse l t w1)).length = ps1.length :=
    checkPatterns_collapse_length l t w1 ht
  have hps1_cd : ps1.Pairwise (fun P Q => P.i + delCount l t P ≤ Q.i) :=
    pairwise_core_disjoint_of_sublist l t w1 ht ps1 hpw1_i (fun P hP => hP)
  have hcutR_le_suf : ∀ R ∈ suf1, cutR ≤ R.i := by
    intro R hR
    have hR1 := (hsuf1_mem R).mp hR
    have hR_end1 : end1 ≤ R.i := by
      dsimp only [end1]
      rcases hend1.2.2 with heq | ⟨Q, hQ, heq⟩
      · rw [heq]; omega
      · rw [heq]
        have hcd := hps1_cd
        rw [hps1_eq] at hcd
        exact (List.pairwise_append.mp hcd).2.2 Q (by simp [hQ]) R hR
    have hR_end2 : end2 + delta ≤ R.i := by
      dsimp only [end2]
      rcases hend2.2.2 with heq | ⟨Q, hQ, heq⟩
      · rw [heq]; omega
      · rw [heq]
        have hR2 : shiftDown delta R ∈ suf2 := by
          rw [hsuf_eq]; exact List.mem_map_of_mem hR
        have hps2_cd : ps2.Pairwise (fun P1 P2 => P1.i + delCount l t P1 ≤ P2.i) :=
          pairwise_core_disjoint_of_sublist l t w2 ht ps2 hpw2_i (fun P hP => hP)
        rw [hps2_eq] at hps2_cd
        have hcd := (List.pairwise_append.mp hps2_cd).2.2 Q (by simp [hQ]) _ hR2
        simp only [shiftDown] at hcd
        omega
    exact Nat.max_le.mpr ⟨hR_end1, hR_end2⟩
  have hcol_pref : ∀ m (hm : m < (checkPatterns l t (collapse l t w1)).length),
      m < pref1.length → (checkPatterns l t (collapse l t w1))[m].i ≤ P.length := by
    intro m hm hmlt
    have hm1 : m < ps1.length := by rw [← hps1_len_eq]; exact hm
    rw [hcol_get m hm hm1, hP_len_eq]
    have h := collapsed_pref_le l t iL pref1 mid1 suf1 hpref1_cd hpref_le_iL m hmlt (hps1_eq ▸ hm1)
    simpa [← hps1_eq, pLen, dPref] using h
  have hcol_mid : ∀ m (hm : m < (checkPatterns l t (collapse l t w1)).length),
      pref1.length ≤ m → m < pref1.length + mid1.length →
        P.length ≤ (checkPatterns l t (collapse l t w1))[m].i ∧
        (checkPatterns l t (collapse l t w1))[m].i ≤ P.length + U.length := by
    intro m hm hge hlt
    have hm1 : m < ps1.length := by rw [← hps1_len_eq]; exact hm
    rw [hcol_get m hm hm1, hPU_len_eq, hP_len_eq]
    have hmid1_le_cutR : ∀ R ∈ mid1, R.i + delCount l t R ≤ cutR := fun R hR =>
      Nat.le_trans (hend1.2.1 R hR) (Nat.le_max_left _ _)
    have h := collapsed_mid_bounds l t iL cutR pref1 mid1 suf1 hmid1_cd hiL_le_mid1 hmid1_le_cutR
      m hge hlt (hps1_eq ▸ hm1)
    simpa [← hps1_eq, pLen, uEnd, dPref, dMid1] using h
  have hcol_suf : ∀ m (hm : m < (checkPatterns l t (collapse l t w1)).length),
      pref1.length + mid1.length ≤ m → P.length + U.length ≤ (checkPatterns l t (collapse l t w1))[m].i := by
    intro m hm hge
    have hm1 : m < ps1.length := by rw [← hps1_len_eq]; exact hm
    rw [hcol_get m hm hm1, hPU_len_eq]
    have h := collapsed_suf_ge l t cutR pref1 mid1 suf1 hsuf1_cd hcutR_le_suf m hge (hps1_eq ▸ hm1)
    simpa [← hps1_eq, uEnd, dPref, dMid1] using h
  exact ⟨P, U, V, S, pref1.length, mid1.length, mid2.length, suf1.length,
    hc1_decomp, hc2_decomp, hU_bound, hV_bound,
    hlen_pL1, hlen_pL2, htake_pL, hdrop_pL, hcol_pref, hcol_mid, hcol_suf⟩

theorem bad_burst_localized_collapse {q : Nat} (l t : Nat) (w' : Word q) (ht : t + 2 ≤ l)
    (a delta : Nat) (hdelta : delta ≤ t) (ha : a + delta ≤ w'.length) :
    ∃ P U V S : Word q,
      collapse l t w' = P ++ U ++ S ∧
      collapse l t (shortenAt w' a (a + delta)) = P ++ V ++ S ∧
      U.length ≤ 5 * l ∧
      V.length ≤ 5 * l := by
  rcases bad_burst_localized_collapse_ext l t w' ht a delta hdelta ha with
    ⟨P, U, V, S, _, _, _, _, hc1, hc2, hU, hV, _⟩
  exact ⟨P, U, V, S, hc1, hc2, hU, hV⟩

/-! ## Section 4: Lemma 5 (Collapse-Preserving Bad-Burst Single-Index Monotonicity) -/

/-- Find the smallest index `k < n` where `xs[k] ≠ ys[k]`, given `xs ≠ ys` and equal lengths. -/
private theorem exists_first_ne :
    ∀ (xs ys : List Nat),
      xs.length = ys.length → xs ≠ ys →
      ∃ m0, ∃ h1 : m0 < xs.length, ∃ h2 : m0 < ys.length,
        xs[m0]'h1 ≠ ys[m0]'h2 ∧
        ∀ m (hm1 : m < xs.length) (hm2 : m < ys.length), m < m0 → xs[m]'hm1 = ys[m]'hm2
  | [], [], _, hne => absurd rfl hne
  | x :: xs, y :: ys, hlen, hne => by
    by_cases hxy : x = y
    · subst hxy
      have htail : xs ≠ ys := fun h => hne (by rw [h])
      rcases exists_first_ne xs ys (by simpa using hlen) htail with ⟨m0, h1, h2, hmne, hprev⟩
      refine ⟨m0 + 1, by simpa using h1, by simpa using h2, hmne, ?_⟩
      intro m hm1 hm2 hlt
      cases m with
      | zero => rfl
      | succ m' => exact hprev m' (by simpa using hm1) (by simpa using hm2) (by omega)
    · exact ⟨0, by simp, by simp, hxy, fun m _ _ hlt => by omega⟩
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- Find the largest index `k < n` where `xs[k] ≠ ys[k]`, given `xs ≠ ys` and equal lengths. -/
private theorem exists_last_ne :
    ∀ (xs ys : List Nat),
      xs.length = ys.length → xs ≠ ys →
      ∃ m1, ∃ h1 : m1 < xs.length, ∃ h2 : m1 < ys.length,
        xs[m1]'h1 ≠ ys[m1]'h2 ∧
        ∀ m (hm1 : m < xs.length) (hm2 : m < ys.length), m1 < m → xs[m]'hm1 = ys[m]'hm2
  | [], [], _, hne => absurd rfl hne
  | x :: xs, y :: ys, hlen, hne => by
    by_cases htail : xs = ys
    · subst htail
      have hxy : x ≠ y := fun h => hne (by rw [h])
      refine ⟨0, by simp, by simp, hxy, ?_⟩
      intro m hm1 hm2 hgt
      cases m with
      | zero => omega
      | succ m' => rfl
    · rcases exists_last_ne xs ys (by simpa using hlen) htail with ⟨m1, h1, h2, hmne, hafter⟩
      refine ⟨m1 + 1, by simpa using h1, by simpa using h2, hmne, ?_⟩
      intro m hm1 hm2 hgt
      cases m with
      | zero => omega
      | succ m' => exact hafter m' (by simpa using hm1) (by simpa using hm2) (by omega)
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

private theorem take_delSum_le_i {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (k : Nat) (hk : k < (checkPatterns l t w).length) :
    (((checkPatterns l t w).take k).map (delCount l t)).sum ≤ (checkPatterns l t w)[k].i := by
  let ps := checkPatterns l t w
  have hpw := checkPatterns_pairwise_lt l t w ht
  have hsp : ps = ps.take k ++ ps.drop k := (List.take_append_drop k ps).symm
  change ps.Pairwise _ at hpw
  rw [hsp] at hpw
  have hcd := pairwise_core_disjoint_of_sublist l t w ht (ps.take k)
    (List.pairwise_append.mp hpw).1 (fun P hP => List.mem_of_mem_take hP)
  have hPk := (mem_checkPatterns_iff l t w ps[k]).mp (List.getElem_mem hk)
  have hmem_drop : ps[k] ∈ ps.drop k := by
    have : (ps.drop k)[0]'(by simp [ps]; omega) = ps[k] := by simp [ps]
    rw [← this]; exact List.getElem_mem _
  simpa [ps] using delSum_le_span l t (ps.take k) 0 ps[k].i hcd (fun P hP => by
    have hlt := (List.pairwise_append.mp hpw).2.2 P hP ps[k] hmem_drop
    have hP_cp := (mem_checkPatterns_iff l t w P).mp (List.mem_of_mem_take hP)
    exact ⟨Nat.zero_le _, core_disjoint_of_lt l t w ht hP_cp hPk hlt⟩) (Nat.zero_le _)

/-- Lemma 5 (Collapse-Preserving Bad-Burst Single-Index Monotonicity):
    Under a single bad burst `w' → shortenAt w' a (a + delta)` with `delta > 0`,
    visible gap `sigma1 ≤ d0 t` (so `m1 ≥ l - 1 - d0 t` and `m1 ≥ delta + 1`),
    `HasPeriod (slice w' a (a + m1 + delta)) delta`, and `collapse l t w' = collapse l t w_hat`,
    there exists a single index `m0` such that `L_{m0}(w') = L_{m0}(w_hat) + delta` and
    `L_m(w') = L_m(w_hat)` for all `m ≠ m0`. -/
private theorem checkPattern_p_lt_len {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (P : CheckPattern) (hP : IsCheckPattern l t w P) : P.p < P.j - P.i := by
  have h1 := hP.2.2.2.2.1
  have h2 := hP.2.2.2.1
  have h2d0 := two_mul_d0_le_sub_one ht
  unfold LMin at h1
  omega

private theorem claimA_bound {q : Nat} (l t : Nat) (ht : t + 2 ≤ l)
    (w1 w2 : Word q) (a m1 : Nat) (P1 P2 : CheckPattern)
    (hP1 : IsCheckPattern l t w1 P1) (hP2 : IsCheckPattern l t w2 P2)
    (hp_eq : P1.p = P2.p) (hi_eq : P1.i = P2.i)
    (hne : P1.j - P1.i ≠ P2.j - P2.i)
    (hw_le : w2.length ≤ w1.length) (hm1_le : a + m1 ≤ w2.length)
    (hagree : ∀ x (hx1 : x < w1.length) (hx2 : x < w2.length), x < a + m1 → w1[x]'hx1 = w2[x]'hx2) :
    a + m1 ≤ P1.i + min (P1.j - P1.i) (P2.j - P2.i) := by
  by_cases hok : a + m1 ≤ P1.i + min (P1.j - P1.i) (P2.j - P2.i)
  · exact hok
  exfalso
  have hlt' : P1.i + min (P1.j - P1.i) (P2.j - P2.i) < a + m1 := by omega
  have hL1_gt : P1.p < P1.j - P1.i := checkPattern_p_lt_len l t w1 ht P1 hP1
  have hL2_gt : P2.p < P2.j - P2.i := checkPattern_p_lt_len l t w2 ht P2 hP2
  by_cases h12 : P1.j - P1.i < P2.j - P2.i
  · have hx_lt : P1.j < a + m1 := by omega
    rcases hP1.2.2.2.2.2.2.2.2 with hend | hrm1
    · omega
    · have hrm1' := hrm1 (by have := hP1.2.1; omega) (by have := hP1.2.1; omega)
      have hper2 := hP2.2.2.2.2.2.1.2 (P1.j - P1.p - P2.i) (by rw [slice_length w2 P2.i P2.j hP2.2.1]; omega)
      rw [slice_getElem w2 P2.i P2.j (P1.j - P1.p - P2.i) (by rw [slice_length w2 P2.i P2.j hP2.2.1]; omega),
          slice_getElem w2 P2.i P2.j (P1.j - P1.p - P2.i + P2.p) (by rw [slice_length w2 P2.i P2.j hP2.2.1]; omega)] at hper2
      have he1 : P2.i + (P1.j - P1.p - P2.i) = P1.j - P1.p := by omega
      have he2 : P2.i + (P1.j - P1.p - P2.i + P2.p) = P1.j := by omega
      have hper2' : w2[P1.j - P1.p]'(by have := hP2.2.1; omega) = w2[P1.j]'(by have := hP2.2.1; omega) := by
        simpa [he1, he2] using hper2
      rw [← hagree P1.j (by have := hP1.2.1; omega) (by have := hP2.2.1; omega) hx_lt,
          ← hagree (P1.j - P1.p) (by have := hP1.2.1; omega) (by have := hP2.2.1; omega) (by omega)] at hper2'
      exact hrm1' hper2'
  · have hx_lt : P2.j < a + m1 := by omega
    rcases hP2.2.2.2.2.2.2.2.2 with hend | hrm2
    · omega
    · have hrm2' := hrm2 (by have := hP2.2.1; omega) (by have := hP2.2.1; omega)
      have hper1 := hP1.2.2.2.2.2.1.2 (P2.j - P2.p - P1.i) (by rw [slice_length w1 P1.i P1.j hP1.2.1]; omega)
      rw [slice_getElem w1 P1.i P1.j (P2.j - P2.p - P1.i) (by rw [slice_length w1 P1.i P1.j hP1.2.1]; omega),
          slice_getElem w1 P1.i P1.j (P2.j - P2.p - P1.i + P1.p) (by rw [slice_length w1 P1.i P1.j hP1.2.1]; omega)] at hper1
      have he1 : P1.i + (P2.j - P2.p - P1.i) = P2.j - P2.p := by omega
      have he2 : P1.i + (P2.j - P2.p - P1.i + P1.p) = P2.j := by omega
      have hper1' : w1[P2.j - P2.p]'(by have := hP1.2.1; omega) = w1[P2.j]'(by have := hP1.2.1; omega) := by
        simpa [he1, he2] using hper1
      rw [hagree P2.j (by have := hP1.2.1; omega) (by have := hP2.2.1; omega) hx_lt,
          hagree (P2.j - P2.p) (by have := hP1.2.1; omega) (by have := hP2.2.1; omega) (by omega)] at hper1'
      exact hrm2' hper1'

private theorem claimB_bound {q : Nat} (l t : Nat) (ht : t + 2 ≤ l)
    (w1 w2 : Word q) (a delta : Nat) (P1 P2 : CheckPattern)
    (hP1 : IsCheckPattern l t w1 P1) (hP2 : IsCheckPattern l t w2 P2)
    (hp_eq : P1.p = P2.p) (hj_eq : P1.j = P2.j + delta)
    (hne : P1.j - P1.i ≠ P2.j - P2.i)
    (hw_len : w2.length + delta = w1.length)
    (hagree : ∀ x (hx2 : x < w2.length), a ≤ x → w2[x]'hx2 = w1[x + delta]'(by omega)) :
    P2.j - min (P1.j - P1.i) (P2.j - P2.i) ≤ a := by
  by_cases hok : P2.j - min (P1.j - P1.i) (P2.j - P2.i) ≤ a
  · exact hok
  exfalso
  have hgt' : a < P2.j - min (P1.j - P1.i) (P2.j - P2.i) := by omega
  have hR1_gt : P1.p < P1.j - P1.i := checkPattern_p_lt_len l t w1 ht P1 hP1
  have hR2_gt : P2.p < P2.j - P2.i := checkPattern_p_lt_len l t w2 ht P2 hP2
  by_cases h12 : P1.j - P1.i < P2.j - P2.i
  · have hx2_ge : a ≤ P1.i - 1 - delta := by omega
    rcases hP1.2.2.2.2.2.2.2.1 with h0 | hlm1
    · omega
    · have hlm1' := hlm1 (by have := hP1.2.1; omega) (by have := hP1.2.1; omega)
      have hper2 := hP2.2.2.2.2.2.1.2 (P1.i - 1 - delta - P2.i) (by rw [slice_length w2 P2.i P2.j hP2.2.1]; omega)
      rw [slice_getElem w2 P2.i P2.j (P1.i - 1 - delta - P2.i) (by rw [slice_length w2 P2.i P2.j hP2.2.1]; omega),
          slice_getElem w2 P2.i P2.j (P1.i - 1 - delta - P2.i + P2.p) (by rw [slice_length w2 P2.i P2.j hP2.2.1]; omega)] at hper2
      have he1 : P2.i + (P1.i - 1 - delta - P2.i) = P1.i - 1 - delta := by omega
      have he2 : P2.i + (P1.i - 1 - delta - P2.i + P2.p) = P1.i - 1 - delta + P1.p := by omega
      have hper2' : w2[P1.i - 1 - delta]'(by have := hP2.2.1; omega) = w2[P1.i - 1 - delta + P1.p]'(by have := hP2.2.1; omega) := by
        simpa [he1, he2] using hper2
      rw [hagree (P1.i - 1 - delta) (by have := hP2.2.1; omega) hx2_ge,
          hagree (P1.i - 1 - delta + P1.p) (by have := hP2.2.1; omega) (by omega)] at hper2'
      have he3 : P1.i - 1 - delta + delta = P1.i - 1 := by omega
      have he4 : P1.i - 1 - delta + P1.p + delta = P1.i - 1 + P1.p := by omega
      have hper1' : w1[P1.i - 1]'(by have := hP1.2.1; omega) = w1[P1.i - 1 + P1.p]'(by have := hP1.2.1; omega) := by
        simpa [he3, he4] using hper2'
      exact hlm1' hper1'
  · have hx2_ge : a ≤ P2.i - 1 := by omega
    rcases hP2.2.2.2.2.2.2.2.1 with h0 | hlm2
    · omega
    · have hlm2' := hlm2 (by have := hP2.2.1; omega) (by have := hP2.2.1; omega)
      have hper1 := hP1.2.2.2.2.2.1.2 (P2.i - 1 + delta - P1.i) (by rw [slice_length w1 P1.i P1.j hP1.2.1]; omega)
      rw [slice_getElem w1 P1.i P1.j (P2.i - 1 + delta - P1.i) (by rw [slice_length w1 P1.i P1.j hP1.2.1]; omega),
          slice_getElem w1 P1.i P1.j (P2.i - 1 + delta - P1.i + P1.p) (by rw [slice_length w1 P1.i P1.j hP1.2.1]; omega)] at hper1
      have he1 : P1.i + (P2.i - 1 + delta - P1.i) = P2.i - 1 + delta := by omega
      have he2 : P1.i + (P2.i - 1 + delta - P1.i + P1.p) = P2.i - 1 + P2.p + delta := by omega
      have hper1' : w1[P2.i - 1 + delta]'(by have := hP1.2.1; omega) = w1[P2.i - 1 + P2.p + delta]'(by have := hP1.2.1; omega) := by
        simpa [he1, he2] using hper1
      rw [hagree (P2.i - 1) (by have := hP2.2.1; omega) hx2_ge,
          hagree (P2.i - 1 + P2.p) (by have := hP2.2.1; omega) (by omega)] at hlm2'
      exact hlm2' hper1'

private theorem len_diff_ge_p (l t : Nat) (P1 P2 : CheckPattern)
    (hL1 : LMin l t P1.p ≤ P1.j - P1.i) (hL2 : LMin l t P2.p ≤ P2.j - P2.i)
    (hp_eq : P1.p = P2.p) (hne : P1.j - P1.i ≠ P2.j - P2.i)
    (hsub : P1.j - P1.i - delCount l t P1 = P2.j - P2.i - delCount l t P2) :
    P1.j - P1.i + P1.p ≤ P2.j - P2.i ∨ P2.j - P2.i + P1.p ≤ P1.j - P1.i := by
  have hd1 := delCount_dvd l t P1
  have hd2 := delCount_dvd l t P2
  rw [← hp_eq] at hd2
  rcases hd1 with ⟨k1, hk1⟩
  rcases hd2 with ⟨k2, hk2⟩
  have hdl1 := delCount_le l t P1 hL1
  have hdl2 := delCount_le l t P2 hL2
  dsimp only [CheckPattern.len] at hdl1 hdl2
  by_cases h12 : k1 < k2
  · left
    have : P1.p * k1 + P1.p ≤ P1.p * k2 := by
      calc P1.p * k1 + P1.p = P1.p * (k1 + 1) := by rw [Nat.mul_succ]
        _ ≤ P1.p * k2 := Nat.mul_le_mul_left P1.p (by omega)
    omega
  · right
    have hk_ne : k1 ≠ k2 := fun heq => by rw [heq] at hk1; omega
    have h21 : k2 < k1 := by omega
    have : P1.p * k2 + P1.p ≤ P1.p * k1 := by
      calc P1.p * k2 + P1.p = P1.p * (k2 + 1) := by rw [Nat.mul_succ]
        _ ≤ P1.p * k1 := Nat.mul_le_mul_left P1.p (by omega)
    omega

private theorem step3_contradiction (l t a m1 delta p0 p1 i0_1 j0_1 i0_2 j0_2 i1_1 j1_1 i1_2 j1_2 : Nat)
    (ht : t + 2 ≤ l) (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ t)
    (hm1_gap : l - 1 - d0 t ≤ m1) (hm1_delta : delta + 1 ≤ m1)
    (hi0_le1 : i0_1 ≤ j0_1) (hi0_le2 : i0_2 ≤ j0_2)
    (hi1_le1 : i1_1 ≤ j1_1) (hi1_le2 : i1_2 ≤ j1_2)
    (hi0_eq : i0_1 = i0_2) (hj1_eq : j1_1 = j1_2 + delta)
    (hi_lt1 : i0_1 < i1_1) (hi_lt2 : i0_2 < i1_2)
    (hclaimA : a + m1 ≤ i0_1 + min (j0_1 - i0_1) (j0_2 - i0_2))
    (hclaimB : j1_2 - min (j1_1 - i1_1) (j1_2 - i1_2) ≤ a)
    (hov1_le : j0_1 - i1_1 ≤ p0 + p1 - 2) (hov2_le : j0_2 - i1_2 ≤ p0 + p1 - 2)
    (hp0_pos : 1 ≤ p0) (hp1_pos : 1 ≤ p1)
    (hp0_le : p0 ≤ d0 t) (hp1_le : p1 ≤ d0 t)
    (hL_diff : j0_1 - i0_1 + p0 ≤ j0_2 - i0_2 ∨ j0_2 - i0_2 + p0 ≤ j0_1 - i0_1)
    (hR_diff : j1_1 - i1_1 + p1 ≤ j1_2 - i1_2 ∨ j1_2 - i1_2 + p1 ≤ j1_1 - i1_1)
    (hLMin0 : p0 + p1 ≤ l - 1 - d0 t + p0) (hLMin1 : p1 + p0 ≤ l - 1 - d0 t + p1) :
    False := by
  rcases hL_diff with hL2_gt | hL1_gt
  · omega
  · rcases hR_diff with hR2_gt | hR1_gt
    · omega
    · omega

private theorem collapse_eq_idx_rel {q : Nat} (l t : Nat) (w1 w2 : Word q)
    (ht : t + 2 ≤ l) (hcol : collapse l t w1 = collapse l t w2) :
    (checkPatterns l t w1).length = (checkPatterns l t w2).length ∧
    ∀ k (hk1 : k < (checkPatterns l t w1).length) (hk2 : k < (checkPatterns l t w2).length),
      (checkPatterns l t w1)[k].p = (checkPatterns l t w2)[k].p ∧
      (checkPatterns l t w1)[k].i - (((checkPatterns l t w1).take k).map (delCount l t)).sum =
        (checkPatterns l t w2)[k].i - (((checkPatterns l t w2).take k).map (delCount l t)).sum ∧
      ((checkPatterns l t w1)[k].j - (checkPatterns l t w1)[k].i) - delCount l t (checkPatterns l t w1)[k] =
        ((checkPatterns l t w2)[k].j - (checkPatterns l t w2)[k].i) - delCount l t (checkPatterns l t w2)[k] := by
  have hcp_col_eq : collapsedPatternsAux l t 0 (checkPatterns l t w1) =
      collapsedPatternsAux l t 0 (checkPatterns l t w2) := by
    rw [← checkPatterns_collapse l t w1 ht, ← checkPatterns_collapse l t w2 ht, hcol]
  have hlen_ps : (checkPatterns l t w1).length = (checkPatterns l t w2).length := by
    have h1 := collapsedPatternsAux_length l t 0 (checkPatterns l t w1)
    have h2 := collapsedPatternsAux_length l t 0 (checkPatterns l t w2)
    have h3 : (collapsedPatternsAux l t 0 (checkPatterns l t w1)).length =
        (collapsedPatternsAux l t 0 (checkPatterns l t w2)).length := by
      rw [hcp_col_eq]
    omega
  refine ⟨hlen_ps, ?_⟩
  intro k hk1 hk2
  have h1 : k < (collapsedPatternsAux l t 0 (checkPatterns l t w1)).length := by
    rw [collapsedPatternsAux_length]; exact hk1
  have h2 : k < (collapsedPatternsAux l t 0 (checkPatterns l t w2)).length := by
    rw [collapsedPatternsAux_length]; exact hk2
  have hget : (collapsedPatternsAux l t 0 (checkPatterns l t w1))[k]'h1 =
      (collapsedPatternsAux l t 0 (checkPatterns l t w2))[k]'h2 := by
    simp [hcp_col_eq]
  rw [collapsedPatternsAux_getElem l t (checkPatterns l t w1) 0 k h1 hk1,
      collapsedPatternsAux_getElem l t (checkPatterns l t w2) 0 k h2 hk2] at hget
  simp only [Nat.sub_zero, CheckPattern.mk.injEq] at hget
  have hP1 := (mem_checkPatterns_iff l t w1 (checkPatterns l t w1)[k]).mp (List.getElem_mem hk1)
  have hP2 := (mem_checkPatterns_iff l t w2 (checkPatterns l t w2)[k]).mp (List.getElem_mem hk2)
  have hdl1 := delCount_le l t (checkPatterns l t w1)[k] hP1.2.2.2.2.1
  have hdl2 := delCount_le l t (checkPatterns l t w2)[k] hP2.2.2.2.2.1
  have hacc1 := take_delSum_le_i l t w1 ht k hk1
  have hacc2 := take_delSum_le_i l t w2 ht k hk2
  refine ⟨hget.2.2, hget.1, ?_⟩
  have := hP1.1; have := hP2.1
  dsimp only [CheckPattern.len] at hdl1 hdl2
  omega

private theorem split_delSum (l t : Nat) (ps : List CheckPattern) (k : Nat) (hk : k < ps.length) :
    (ps.map (delCount l t)).sum =
      ((ps.take k).map (delCount l t)).sum + delCount l t ps[k] +
      ((ps.drop (k + 1)).map (delCount l t)).sum := by
  have hsp : ps = ps.take k ++ [ps[k]] ++ ps.drop (k + 1) := by
    calc ps = ps.take k ++ ps.drop k := (List.take_append_drop k ps).symm
      _ = ps.take k ++ (ps[k] :: ps.drop (k + 1)) := by rw [List.drop_eq_getElem_cons hk]
      _ = ps.take k ++ [ps[k]] ++ ps.drop (k + 1) := by simp
  have hsp' := congrArg (fun xs => (xs.map (delCount l t)).sum) hsp
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hsp'
  exact hsp'

private theorem step3_from_patterns {q : Nat} (l t : Nat) (w1 w2 : Word q)
    (ht : t + 2 ≤ l) (a m1 delta : Nat)
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ t)
    (hm1_gap : l - 1 - d0 t ≤ m1) (hm1_delta : delta + 1 ≤ m1)
    (P01 P02 P11 P12 : CheckPattern)
    (hP0_1 : IsCheckPattern l t w1 P01) (hP0_2 : IsCheckPattern l t w2 P02)
    (hP1_1 : IsCheckPattern l t w1 P11) (hP1_2 : IsCheckPattern l t w2 P12)
    (hmem0_1 : P01 ∈ checkPatterns l t w1) (hmem0_2 : P02 ∈ checkPatterns l t w2)
    (hmem1_1 : P11 ∈ checkPatterns l t w1) (hmem1_2 : P12 ∈ checkPatterns l t w2)
    (hi_lt1 : P01.i < P11.i) (hi_lt2 : P02.i < P12.i)
    (hm0_ne : P01.j - P01.i ≠ P02.j - P02.i)
    (hm1s_ne : P11.j - P11.i ≠ P12.j - P12.i)
    (hp0_eq : P01.p = P02.p) (hp1_eq : P11.p = P12.p)
    (hrem0 : (P01.j - P01.i) - delCount l t P01 = (P02.j - P02.i) - delCount l t P02)
    (hrem1 : (P11.j - P11.i) - delCount l t P11 = (P12.j - P12.i) - delCount l t P12)
    (hm0_i_eq : P01.i = P02.i) (hm1s_j_eq : P11.j = P12.j + delta)
    (hclaimA : a + m1 ≤ P01.i + min (P01.j - P01.i) (P02.j - P02.i))
    (hclaimB : P12.j - min (P11.j - P11.i) (P12.j - P12.i) ≤ a) : False := by
  have hov1 := checkPattern_overlap_bound l t w1 ht P01 P11 hP0_1 hP1_1
    (fun heq => by rw [heq] at hi_lt1
                   omega)
  have hov2 := checkPattern_overlap_bound l t w2 ht P02 P12 hP0_2 hP1_2
    (fun heq => by rw [heq] at hi_lt2
                   omega)
  have hov1_eq := overlapLen_eq_sub_of_i_lt l t w1 ht hmem0_1 hmem1_1 hi_lt1
  have hov2_eq := overlapLen_eq_sub_of_i_lt l t w2 ht hmem0_2 hmem1_2 hi_lt2
  have hgcd1 : 1 ≤ Nat.gcd P01.p P11.p := Nat.gcd_pos_of_pos_left _ hP0_1.2.2.1
  have hov1_le : P01.j - P11.i ≤ P01.p + P11.p - 2 := by omega
  have hov2_le : P02.j - P12.i ≤ P01.p + P11.p - 2 := by
    rw [← hp0_eq, ← hp1_eq] at hov2
    omega
  have hL_diff := len_diff_ge_p l t P01 P02 hP0_1.2.2.2.2.1 hP0_2.2.2.2.2.1 hp0_eq hm0_ne hrem0
  have hR_diff := len_diff_ge_p l t P11 P12 hP1_1.2.2.2.2.1 hP1_2.2.2.2.2.1 hp1_eq hm1s_ne hrem1
  have hLMin0 : P01.p + P11.p ≤ LMin l t P01.p := LMin_ge_add ht hP1_1.2.2.2.1
  have hLMin1 : P11.p + P01.p ≤ LMin l t P11.p := LMin_ge_add ht hP0_1.2.2.2.1
  unfold LMin at hLMin0 hLMin1
  exact step3_contradiction l t a m1 delta P01.p P11.p P01.i P01.j P02.i P02.j P11.i P11.j P12.i P12.j
    ht hdelta_pos hdelta_le hm1_gap hm1_delta
    (Nat.le_of_lt hP0_1.1) (Nat.le_of_lt hP0_2.1) (Nat.le_of_lt hP1_1.1) (Nat.le_of_lt hP1_2.1)
    hm0_i_eq hm1s_j_eq hi_lt1 hi_lt2 hclaimA hclaimB hov1_le hov2_le
    hP0_1.2.2.1 hP1_1.2.2.1 hP0_1.2.2.2.1 hP1_1.2.2.2.1 hL_diff hR_diff hLMin0 hLMin1

private theorem hm1s_j_eq_aux (l t : Nat) (P1 P2 : CheckPattern) (t1 r1 t2 r2 delta : Nat)
    (hij1 : P1.i < P1.j) (hij2 : P2.i < P2.j)
    (hdl1 : LMin l t P1.p + delCount l t P1 ≤ P1.len) (hdl2 : LMin l t P2.p + delCount l t P2 ≤ P2.len)
    (hacc1 : t1 ≤ P1.i) (hacc2 : t2 ≤ P2.i)
    (hdrop : r1 = r2)
    (htot : t1 + delCount l t P1 + r1 = t2 + delCount l t P2 + r2 + delta)
    (hi : P1.i - t1 = P2.i - t2)
    (hlen : P1.len - delCount l t P1 = P2.len - delCount l t P2) :
    P1.j = P2.j + delta := by
  unfold CheckPattern.len at hdl1 hdl2 hlen
  omega

private theorem hlen_m0_aux (l t : Nat) (ps1 ps2 : List CheckPattern) (m0 m1s delta : Nat)
    (hm0_1 : m0 < ps1.length) (hm0_2 : m0 < ps2.length)
    (heq : m0 = m1s)
    (htake : ((ps1.take m0).map (delCount l t)).sum = ((ps2.take m0).map (delCount l t)).sum)
    (hdrop : ((ps1.drop (m1s + 1)).map (delCount l t)).sum = ((ps2.drop (m1s + 1)).map (delCount l t)).sum)
    (htot : (ps1.map (delCount l t)).sum = (ps2.map (delCount l t)).sum + delta)
    (hdl1 : LMin l t ps1[m0].p + delCount l t ps1[m0] ≤ ps1[m0].len)
    (hdl2 : LMin l t ps2[m0].p + delCount l t ps2[m0] ≤ ps2[m0].len)
    (hrem : ps1[m0].len - delCount l t ps1[m0] = ps2[m0].len - delCount l t ps2[m0]) :
    ps1[m0].len = ps2[m0].len + delta := by
  subst heq
  have hs1 := split_delSum l t ps1 m0 hm0_1
  have hs2 := split_delSum l t ps2 m0 hm0_2
  omega

private theorem take_delSum_eq_of_before (l t : Nat) (ps1 ps2 : List CheckPattern) (m0 : Nat)
    (hlen_ps : ps1.length = ps2.length)
    (hidx_rel : ∀ m (hm1 : m < ps1.length) (hm2 : m < ps2.length),
      ps1[m].p = ps2[m].p ∧
      ps1[m].i - ((ps1.take m).map (delCount l t)).sum =
        ps2[m].i - ((ps2.take m).map (delCount l t)).sum ∧
      ps1[m].len - delCount l t ps1[m] = ps2[m].len - delCount l t ps2[m])
    (hbefore : ∀ m (hm1 : m < (ps1.map CheckPattern.len).length)
      (hm2 : m < (ps2.map CheckPattern.len).length), m < m0 →
      (ps1.map CheckPattern.len)[m]'hm1 = (ps2.map CheckPattern.len)[m]'hm2) :
    ((ps1.take m0).map (delCount l t)).sum = ((ps2.take m0).map (delCount l t)).sum := by
  congr 1
  apply List.ext_getElem
  · simp [hlen_ps]
  · intro k hk1 hk2
    simp only [List.length_map, List.length_take] at hk1 hk2
    simp only [List.getElem_map, List.getElem_take]
    have hk1' : k < ps1.length := Nat.lt_of_lt_of_le hk1 (Nat.min_le_right _ _)
    have hk2' : k < ps2.length := Nat.lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
    have hkm : k < m0 := Nat.lt_of_lt_of_le hk1 (Nat.min_le_left _ _)
    have hlen_m := hbefore k (by simpa using hk1') (by simpa using hk2') hkm
    have hrel := hidx_rel k hk1' hk2'
    simp only [List.getElem_map, CheckPattern.len] at hlen_m
    simp only [delCount, CheckPattern.len]
    rw [hlen_m, hrel.1]

private theorem drop_delSum_eq_of_after (l t : Nat) (ps1 ps2 : List CheckPattern) (m1s : Nat)
    (hlen_ps : ps1.length = ps2.length)
    (hidx_rel : ∀ m (hm1 : m < ps1.length) (hm2 : m < ps2.length),
      ps1[m].p = ps2[m].p ∧
      ps1[m].i - ((ps1.take m).map (delCount l t)).sum =
        ps2[m].i - ((ps2.take m).map (delCount l t)).sum ∧
      ps1[m].len - delCount l t ps1[m] = ps2[m].len - delCount l t ps2[m])
    (hafter : ∀ m (hm1 : m < (ps1.map CheckPattern.len).length)
      (hm2 : m < (ps2.map CheckPattern.len).length), m1s < m →
      (ps1.map CheckPattern.len)[m]'hm1 = (ps2.map CheckPattern.len)[m]'hm2) :
    ((ps1.drop (m1s + 1)).map (delCount l t)).sum = ((ps2.drop (m1s + 1)).map (delCount l t)).sum := by
  congr 1
  apply List.ext_getElem
  · simp [hlen_ps]
  · intro k hk1 hk2
    simp only [List.length_map, List.length_drop] at hk1 hk2
    simp only [List.getElem_map, List.getElem_drop]
    have hk1' : m1s + 1 + k < ps1.length := by omega
    have hk2' : m1s + 1 + k < ps2.length := by omega
    have hkm : m1s < m1s + 1 + k := by omega
    have hlen_m := hafter (m1s + 1 + k) (by simpa using hk1') (by simpa using hk2') hkm
    have hrel := hidx_rel (m1s + 1 + k) hk1' hk2'
    simp only [List.getElem_map, CheckPattern.len] at hlen_m
    simp only [delCount, CheckPattern.len]
    rw [hlen_m, hrel.1]

private theorem bad_burst_single_index_core {q : Nat} (l t : Nat)
    (w1 w2 : Word q) (ps1 ps2 : List CheckPattern) (ht : t + 2 ≤ l) (a m1 delta : Nat)
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ t)
    (hm1_gap : l - 1 - d0 t ≤ m1) (hm1_delta : delta + 1 ≤ m1)
    (hab : a + m1 + delta ≤ w1.length)
    (hw2_len : w2.length = w1.length - delta)
    (hagree_left : ∀ x (hx1 : x < w1.length) (hx2 : x < w2.length),
      x < a + m1 → w1[x]'hx1 = w2[x]'hx2)
    (hagree_right : ∀ x (hx2 : x < w2.length),
      a ≤ x → w2[x]'hx2 = w1[x + delta]'(by omega))
    (hlen_ps : ps1.length = ps2.length)
    (hidx_rel : ∀ m (hm1 : m < ps1.length) (hm2 : m < ps2.length),
      ps1[m].p = ps2[m].p ∧
      ps1[m].i - ((ps1.take m).map (delCount l t)).sum =
        ps2[m].i - ((ps2.take m).map (delCount l t)).sum ∧
      ps1[m].len - delCount l t ps1[m] = ps2[m].len - delCount l t ps2[m])
    (hL_ne : ps1.map CheckPattern.len ≠ ps2.map CheckPattern.len)
    (hmem1 : ∀ P ∈ ps1, IsCheckPattern l t w1 P)
    (hmem2 : ∀ P ∈ ps2, IsCheckPattern l t w2 P)
    (hpair1 : ps1.Pairwise (fun P Q => P.i < Q.i))
    (hpair2 : ps2.Pairwise (fun P Q => P.i < Q.i))
    (hacc1 : ∀ m (hm : m < ps1.length), ((ps1.take m).map (delCount l t)).sum ≤ ps1[m].i)
    (hacc2 : ∀ m (hm : m < ps2.length), ((ps2.take m).map (delCount l t)).sum ≤ ps2[m].i)
    (hdel_tot_diff : (ps1.map (delCount l t)).sum = (ps2.map (delCount l t)).sum + delta) :
    ∃ m0, ∃ h1 : m0 < (ps1.map CheckPattern.len).length,
      ∃ h2 : m0 < (ps2.map CheckPattern.len).length,
      (ps1.map CheckPattern.len)[m0]'h1 =
        (ps2.map CheckPattern.len)[m0]'h2 + delta ∧
      ∀ m (hm1 : m < (ps1.map CheckPattern.len).length)
        (hm2 : m < (ps2.map CheckPattern.len).length),
        m ≠ m0 →
        (ps1.map CheckPattern.len)[m]'hm1 =
          (ps2.map CheckPattern.len)[m]'hm2 := by
  have hlen_L : (ps1.map CheckPattern.len).length = (ps2.map CheckPattern.len).length := by
    simp only [List.length_map]
    exact hlen_ps
  rcases exists_first_ne (ps1.map CheckPattern.len) (ps2.map CheckPattern.len) hlen_L hL_ne with
    ⟨m0, hm0_L1, hm0_L2, hm0_ne, hbefore⟩
  rcases exists_last_ne (ps1.map CheckPattern.len) (ps2.map CheckPattern.len) hlen_L hL_ne with
    ⟨m1s, hm1s_L1, hm1s_L2, hm1s_ne, hafter⟩
  have hm0_1 : m0 < ps1.length := by simpa using hm0_L1
  have hm0_2 : m0 < ps2.length := by simpa using hm0_L2
  have hm1s_1 : m1s < ps1.length := by simpa using hm1s_L1
  have hm1s_2 : m1s < ps2.length := by simpa using hm1s_L2
  have hm0_le_m1s : m0 ≤ m1s := by
    if hle : m0 ≤ m1s then exact hle else
    exfalso
    exact hm0_ne (hafter m0 hm0_L1 hm0_L2 (Nat.lt_of_not_ge hle))
  have htake_del_eq : ((ps1.take m0).map (delCount l t)).sum =
      ((ps2.take m0).map (delCount l t)).sum :=
    take_delSum_eq_of_before l t ps1 ps2 m0 hlen_ps hidx_rel hbefore
  have hdrop_del_eq : ((ps1.drop (m1s + 1)).map (delCount l t)).sum =
      ((ps2.drop (m1s + 1)).map (delCount l t)).sum :=
    drop_delSum_eq_of_after l t ps1 ps2 m1s hlen_ps hidx_rel hafter
  have hm0_rel := hidx_rel m0 hm0_1 hm0_2
  have hm0_i_eq : ps1[m0].i = ps2[m0].i := by
    have ha1 := hacc1 m0 hm0_1
    have ha2 := hacc2 m0 hm0_2
    have hr := hm0_rel.2.1
    rw [htake_del_eq] at ha1 hr
    exact (Nat.sub_eq_iff_eq_add ha1).mp hr ▸ (Nat.sub_add_cancel ha2)
  have hm1s_rel := hidx_rel m1s hm1s_1 hm1s_2
  have hP0_1 := hmem1 ps1[m0] (List.getElem_mem hm0_1)
  have hP0_2 := hmem2 ps2[m0] (List.getElem_mem hm0_2)
  have hP1_1 := hmem1 ps1[m1s] (List.getElem_mem hm1s_1)
  have hP1_2 := hmem2 ps2[m1s] (List.getElem_mem hm1s_2)
  have hm1s_j_eq : ps1[m1s].j = ps2[m1s].j + delta := by
    have hs1 := split_delSum l t ps1 m1s hm1s_1
    have hs2 := split_delSum l t ps2 m1s hm1s_2
    have htot : ((ps1.take m1s).map (delCount l t)).sum + delCount l t ps1[m1s] +
        ((ps1.drop (m1s + 1)).map (delCount l t)).sum =
      ((ps2.take m1s).map (delCount l t)).sum + delCount l t ps2[m1s] +
        ((ps2.drop (m1s + 1)).map (delCount l t)).sum + delta := by
      rw [← hs1, ← hs2]
      exact hdel_tot_diff
    exact hm1s_j_eq_aux l t ps1[m1s] ps2[m1s]
      ((ps1.take m1s).map (delCount l t)).sum ((ps1.drop (m1s + 1)).map (delCount l t)).sum
      ((ps2.take m1s).map (delCount l t)).sum ((ps2.drop (m1s + 1)).map (delCount l t)).sum
      delta hP1_1.1 hP1_2.1
      (delCount_le l t _ hP1_1.2.2.2.2.1) (delCount_le l t _ hP1_2.2.2.2.2.1)
      (hacc1 m1s hm1s_1) (hacc2 m1s hm1s_2)
      hdrop_del_eq htot hm1s_rel.2.1 hm1s_rel.2.2
  have hw2_le_w1 : w2.length ≤ w1.length := hw2_len ▸ Nat.sub_le w1.length delta
  have ham1_le_w2 : a + m1 ≤ w2.length := hw2_len ▸ Nat.le_sub_of_add_le hab
  have hclaimA := claimA_bound l t ht w1 w2 a m1 ps1[m0] ps2[m0]
    hP0_1 hP0_2 hm0_rel.1 hm0_i_eq
    (by simpa [CheckPattern.len] using hm0_ne)
    hw2_le_w1 ham1_le_w2 hagree_left
  have hw2_add : w2.length + delta = w1.length :=
    hw2_len ▸ Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left delta (a + m1)) hab)
  have hclaimB := claimB_bound l t ht w1 w2 a delta ps1[m1s] ps2[m1s]
    hP1_1 hP1_2 hm1s_rel.1 hm1s_j_eq
    (by simpa [CheckPattern.len] using hm1s_ne) hw2_add hagree_right
  have hm0_eq_m1s : m0 = m1s := by
    if heq : m0 = m1s then exact heq else
    exfalso
    have hlt_idx : m0 < m1s := Nat.lt_of_le_of_ne hm0_le_m1s heq
    have hi_lt1 := List.pairwise_iff_getElem.mp hpair1 m0 m1s hm0_1 hm1s_1 hlt_idx
    have hi_lt2 := List.pairwise_iff_getElem.mp hpair2 m0 m1s hm0_2 hm1s_2 hlt_idx
    exact step3_from_patterns l t w1 w2 ht a m1 delta hdelta_pos hdelta_le hm1_gap hm1_delta
      ps1[m0] ps2[m0] ps1[m1s] ps2[m1s]
      hP0_1 hP0_2 hP1_1 hP1_2
      ((mem_checkPatterns_iff l t w1 _).mpr hP0_1) ((mem_checkPatterns_iff l t w2 _).mpr hP0_2)
      ((mem_checkPatterns_iff l t w1 _).mpr hP1_1) ((mem_checkPatterns_iff l t w2 _).mpr hP1_2)
      hi_lt1 hi_lt2
      (by simpa [CheckPattern.len] using hm0_ne)
      (by simpa [CheckPattern.len] using hm1s_ne)
      hm0_rel.1 hm1s_rel.1 hm0_rel.2.2 hm1s_rel.2.2 hm0_i_eq hm1s_j_eq hclaimA hclaimB
  have hother : ∀ m (hm1 : m < (ps1.map CheckPattern.len).length)
      (hm2 : m < (ps2.map CheckPattern.len).length),
      m ≠ m0 → (ps1.map CheckPattern.len)[m]'hm1 = (ps2.map CheckPattern.len)[m]'hm2 := by
    intro m hm1 hm2 hne
    by_cases hlt : m < m0
    · exact hbefore m hm1 hm2 hlt
    · exact hafter m hm1 hm2 (hm0_eq_m1s ▸ Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hne))
  have hlen_m0 : (ps1.map CheckPattern.len)[m0]'hm0_L1 =
      (ps2.map CheckPattern.len)[m0]'hm0_L2 + delta := by
    simp only [List.getElem_map]
    exact hlen_m0_aux l t ps1 ps2 m0 m1s delta hm0_1 hm0_2 hm0_eq_m1s
      htake_del_eq hdrop_del_eq hdel_tot_diff
      (delCount_le l t _ hP0_1.2.2.2.2.1) (delCount_le l t _ hP0_2.2.2.2.2.1) hm0_rel.2.2
  exact ⟨m0, hm0_L1, hm0_L2, hlen_m0, hother⟩

private theorem bad_burst_collapse_preserving_single_index_aux {q : Nat} (l t : Nat)
    (w1 w2 : Word q) (ht : t + 2 ≤ l) (a m1 delta : Nat)
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ t)
    (hm1_gap : l - 1 - d0 t ≤ m1) (hm1_delta : delta + 1 ≤ m1)
    (hab : a + m1 + delta ≤ w1.length)
    (hw2_len : w2.length = w1.length - delta)
    (hagree_left : ∀ x (hx1 : x < w1.length) (hx2 : x < w2.length),
      x < a + m1 → w1[x]'hx1 = w2[x]'hx2)
    (hagree_right : ∀ x (hx2 : x < w2.length),
      a ≤ x → w2[x]'hx2 = w1[x + delta]'(by omega))
    (hcol : collapse l t w1 = collapse l t w2) :
    ∃ m0, ∃ h1 : m0 < (patternLengths l t w1).length,
      ∃ h2 : m0 < (patternLengths l t w2).length,
      (patternLengths l t w1)[m0]'h1 =
        (patternLengths l t w2)[m0]'h2 + delta ∧
      ∀ m (hm1 : m < (patternLengths l t w1).length)
        (hm2 : m < (patternLengths l t w2).length),
        m ≠ m0 →
        (patternLengths l t w1)[m]'hm1 =
          (patternLengths l t w2)[m]'hm2 := by
  obtain ⟨hlen_ps, hidx_rel⟩ := collapse_eq_idx_rel l t w1 w2 ht hcol
  have hL_ne : (checkPatterns l t w1).map CheckPattern.len ≠
      (checkPatterns l t w2).map CheckPattern.len := by
    intro heq
    have hw_eq := collapse_injective l t ht w1 w2 hcol heq
    have : w1.length = w2.length := by rw [hw_eq]
    omega
  have hdel_tot_diff : ((checkPatterns l t w1).map (delCount l t)).sum =
      ((checkPatterns l t w2).map (delCount l t)).sum + delta := by
    have hsum1 := collapse_length_add_delSum l t w1 ht
    have hsum2 := collapse_length_add_delSum l t w2 ht
    have hcl : (collapse l t w1).length = (collapse l t w2).length := by rw [hcol]
    omega
  exact bad_burst_single_index_core l t w1 w2 (checkPatterns l t w1) (checkPatterns l t w2)
    ht a m1 delta hdelta_pos hdelta_le hm1_gap hm1_delta hab hw2_len hagree_left hagree_right
    hlen_ps hidx_rel hL_ne
    (fun P hP => (mem_checkPatterns_iff l t w1 P).mp hP)
    (fun P hP => (mem_checkPatterns_iff l t w2 P).mp hP)
    (checkPatterns_pairwise_lt l t w1 ht) (checkPatterns_pairwise_lt l t w2 ht)
    (fun m hm => take_delSum_le_i l t w1 ht m hm)
    (fun m hm => take_delSum_le_i l t w2 ht m hm)
    hdel_tot_diff

/-- Lemma 5 (Collapse-Preserving Bad-Burst Single-Index Monotonicity):
    Under a single bad burst `w' → shortenAt w' a (a + delta)` with `delta > 0`,
    visible gap `sigma1 ≤ d0 t` (so `m1 ≥ l - 1 - d0 t` and `m1 ≥ delta + 1`),
    `HasPeriod (slice w' a (a + m1 + delta)) delta`, and `collapse l t w' = collapse l t w_hat`,
    there exists a single index `m0` such that `L_{m0}(w') = L_{m0}(w_hat) + delta` and
    `L_m(w') = L_m(w_hat)` for all `m ≠ m0`. -/
theorem bad_burst_collapse_preserving_single_index {q : Nat} (l t : Nat) (w' : Word q)
    (ht : t + 2 ≤ l) (a m1 delta : Nat)
    (hdelta_pos : 0 < delta) (hdelta_le : delta ≤ t)
    (hm1_gap : l - 1 - d0 t ≤ m1) (hm1_delta : delta + 1 ≤ m1)
    (hab : a + m1 + delta ≤ w'.length)
    (hper : HasPeriod (slice w' a (a + m1 + delta)) delta)
    (hcol : collapse l t w' = collapse l t (shortenAt w' a (a + delta))) :
    ∃ m0, ∃ h1 : m0 < (patternLengths l t w').length,
      ∃ h2 : m0 < (patternLengths l t (shortenAt w' a (a + delta))).length,
      (patternLengths l t w')[m0]'h1 =
        (patternLengths l t (shortenAt w' a (a + delta)))[m0]'h2 + delta ∧
      ∀ m (hm1 : m < (patternLengths l t w').length)
        (hm2 : m < (patternLengths l t (shortenAt w' a (a + delta))).length),
        m ≠ m0 →
        (patternLengths l t w')[m]'hm1 =
          (patternLengths l t (shortenAt w' a (a + delta)))[m]'hm2 := by
  have hw2_len : (shortenAt w' a (a + delta)).length = w'.length - delta := by
    have := shortenAt_length w' a (a + delta) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  have hagree_left : ∀ x (hx1 : x < w'.length) (hx2 : x < (shortenAt w' a (a + delta)).length),
      x < a + m1 → w'[x]'hx1 = (shortenAt w' a (a + delta))[x]'hx2 := by
    intro x hx1 hx2 hxlt
    by_cases hxa : x < a
    · exact (shortenAt_getElem_lt w' a (a + delta) x (by omega) (by omega) hxa).symm
    · have hge : a ≤ x := by omega
      have hsh := shortenAt_getElem_ge w' a (a + delta) x (by omega) (by omega) hge (by omega)
      rw [hsh]
      have hper_eq := hper.2 (x - a) (by rw [slice_length w' a (a + m1 + delta) hab]; omega)
      rw [slice_getElem w' a (a + m1 + delta) (x - a) (by rw [slice_length w' a (a + m1 + delta) hab]; omega)] at hper_eq
      rw [slice_getElem w' a (a + m1 + delta) (x - a + delta) (by rw [slice_length w' a (a + m1 + delta) hab]; omega)] at hper_eq
      have he1 : a + (x - a) = x := by omega
      have he2 : a + (x - a + delta) = x + (a + delta - a) := by omega
      simpa [he1, he2] using hper_eq
  have hagree_right : ∀ x (hx2 : x < (shortenAt w' a (a + delta)).length),
      a ≤ x → (shortenAt w' a (a + delta))[x]'hx2 = w'[x + delta]'(by omega) := by
    intro x hx2 hxa
    have hsh := shortenAt_getElem_ge w' a (a + delta) x (by omega) (by omega) hxa (by omega)
    have hsub : x + (a + delta - a) = x + delta := by omega
    simpa [hsub] using hsh
  exact bad_burst_collapse_preserving_single_index_aux l t w' (shortenAt w' a (a + delta))
    ht a m1 delta hdelta_pos hdelta_le hm1_gap hm1_delta hab hw2_len hagree_left hagree_right hcol

end LRead
