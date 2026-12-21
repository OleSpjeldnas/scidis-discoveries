import LReadPrimeProduct

namespace LRead

open Classical

/-! # Case 3 Pair Counting, Case 3b l1-Norm Bound, and Prime/Greedy Averaging (Lemmas 8 & 10) -/

/-! ## Section 1: Case 3 Pair Counting (Lemma 8a) -/

/-- `(x, y)` is a Case 3 ordered pair if `x ≠ y` and there exists a channel output `R'`
    reachable from both `u ++ x ++ v` and `u ++ y ++ v` via trajectories with bad bursts. -/
def IsCase3Pair {q : Nat} (l t : Nat) (u v x y : Word q) : Prop :=
  x ≠ y ∧
  ∃ R' : List (Word q),
    InDelChannel l t (u ++ x ++ v) R' ∧
    InDelChannel l t (u ++ y ++ v) R' ∧
    TrajectoryHasBad l t u v x R' ∧
    TrajectoryHasBad l t u v y R'

/-- Elementary finite injection cardinality bound on lists. -/
private theorem nodup_map_of_inj_on {α β : Type} (f : α → β) :
    ∀ {L : List α}, L.Nodup → (∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: L, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj_on f hnd.2 (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hab : b = a := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
    subst hab
    exact hnd.1 hb

private theorem le_sum_of_mem_nat : ∀ {a : Nat} {L : List Nat}, a ∈ L → a ≤ L.sum
  | _, [], h => by simp at h
  | a, b :: bs, h => by
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h'
    · omega
    · have := le_sum_of_mem_nat h'; omega

private theorem sum_map_const {α : Type} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

private theorem sum_map_le_const_local {α : Type} (L : List α) (f : α → Nat) (c : Nat)
    (h : ∀ a ∈ L, f a ≤ c) :
    (L.map f).sum ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    omega

theorem length_le_of_inj_mem {α β : Type} {leftLengths : List α} {rightLengths : List β} (f : α → β)
    (hnd : leftLengths.Nodup) (hmem : ∀ a ∈ leftLengths, f a ∈ rightLengths)
    (hinj : ∀ a ∈ leftLengths, ∀ b ∈ leftLengths, f a = f b → a = b) :
    leftLengths.length ≤ rightLengths.length := by
  have hmap_nd : (leftLengths.map f).Nodup := nodup_map_of_inj_on f hnd hinj
  have hsub : ∀ b ∈ leftLengths.map f, b ∈ rightLengths := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact hmem a ha
  have hle : (leftLengths.map f).length ≤ rightLengths.length := hmap_nd.length_le_of_subset hsub
  simpa using hle

/-- Length of `buildGapsInterior`. -/
private theorem buildGapsInterior_length {q : Nat} (l : Nat) (w v : Word q) :
    ∀ (curr : Nat) (rest : List Nat),
      (buildGapsInterior l w v curr rest).length = rest.length + 1
  | _, [] => rfl
  | _, next :: rest => by
    simp only [buildGapsInterior, List.length_cons]
    rw [buildGapsInterior_length l w v next rest]

/-- Length of `buildGaps`. -/
theorem buildGaps_length {q : Nat} (l : Nat) (w u v : Word q) :
    ∀ (idxs : List Nat),
      (buildGaps l w u v idxs).length = idxs.length + 1
  | [] => rfl
  | i0 :: rest => by
    simp only [buildGaps, List.length_cons]
    exact congrArg (· + 1) (buildGapsInterior_length l w v i0 rest)

/-- `buildGapsInterior` determines `rest` from `curr` and its `.d` sequence. -/
private theorem buildGapsInterior_d_inj {q : Nat} (l : Nat) (w1 w2 v : Word q) :
    ∀ (curr : Nat) (r1 r2 : List Nat),
      (curr :: r1).Pairwise (· < ·) →
      (curr :: r2).Pairwise (· < ·) →
      (buildGapsInterior l w1 v curr r1).map GapStep.d =
        (buildGapsInterior l w2 v curr r2).map GapStep.d →
      r1 = r2
  | _, [], [], _, _, _ => rfl
  | curr, [], _ :: _, _, _, heq => by
    have hlen := congrArg List.length heq
    simp [buildGapsInterior, buildGapsInterior_length] at hlen
  | curr, _ :: _, [], _, _, heq => by
    have hlen := congrArg List.length heq
    simp [buildGapsInterior, buildGapsInterior_length] at hlen
  | curr, n1 :: r1, n2 :: r2, hpw1, hpw2, heq => by
    simp only [buildGapsInterior, List.map_cons, List.cons.injEq] at heq
    rcases heq with ⟨hd, htail⟩
    have hlt1 : curr < n1 := (List.pairwise_cons.mp hpw1).1 n1 List.mem_cons_self
    have hlt2 : curr < n2 := (List.pairwise_cons.mp hpw2).1 n2 List.mem_cons_self
    have hn : n1 = n2 := by omega
    subst hn
    congr 1
    exact buildGapsInterior_d_inj l w1 w2 v n1 r1 r2
      (List.pairwise_cons.mp hpw1).2 (List.pairwise_cons.mp hpw2).2 htail

/-- `buildGaps` determines `idxs` uniquely from its `.d` sequence. -/
theorem buildGaps_d_inj {q : Nat} (l : Nat) (w1 w2 u v : Word q) :
    ∀ (idxs1 idxs2 : List Nat),
      idxs1.Pairwise (· < ·) →
      idxs2.Pairwise (· < ·) →
      (buildGaps l w1 u v idxs1).map GapStep.d =
        (buildGaps l w2 u v idxs2).map GapStep.d →
      idxs1 = idxs2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, heq => by
    have hlen := congrArg List.length heq
    simp [buildGaps, buildGapsInterior_length] at hlen
  | _ :: _, [], _, _, heq => by
    have hlen := congrArg List.length heq
    simp [buildGaps, buildGapsInterior_length] at hlen
  | i1 :: r1, i2 :: r2, hpw1, hpw2, heq => by
    simp only [buildGaps, List.map_cons, List.cons.injEq] at heq
    rcases heq with ⟨hd, htail⟩
    subst hd
    congr 1
    exact buildGapsInterior_d_inj l w1 w2 v i1 r1 r2 hpw1 hpw2 htail

/-- `(buildGapsInterior ...).map GapStep.sigma = visibleGapsInterior ...` when `R'` matches `idxs`. -/
private theorem buildGapsInterior_sigma_eq {q : Nat} (l : Nat) (w v : Word q) :
    ∀ (curr : Nat) (rest : List Nat) (rCurr : Word q) (Rrest : List (Word q)),
      rCurr = (w.drop curr).take l →
      (hlen : rest.length = Rrest.length) →
      (∀ k (hk : k < rest.length), Rrest[k]'(by omega) = (w.drop rest[k]).take l) →
      (buildGapsInterior l w v curr rest).map GapStep.sigma =
        visibleGapsInterior l rCurr Rrest v
  | curr, [], rCurr, [], hrCurr, _, _ => by
    simp [buildGapsInterior, visibleGapsInterior, hrCurr]
  | _, [], _, _ :: _, _, hlen, _ => by simp at hlen
  | _, _ :: _, _, [], _, hlen, _ => by simp at hlen
  | curr, next :: rest, rCurr, rNext :: Rrest, hrCurr, hlen, hget => by
    simp only [buildGapsInterior, visibleGapsInterior, List.map_cons, List.cons.injEq]
    have hrNext : rNext = (w.drop next).take l := hget 0 (by simp)
    refine ⟨by rw [hrCurr, hrNext], ?_⟩
    apply buildGapsInterior_sigma_eq l w v next rest rNext Rrest hrNext (by simpa using hlen)
    intro k hk
    exact hget (k + 1) (by simpa using hk)

/-- `(buildGaps l w u v idxs).map GapStep.sigma = visibleGaps l u v R'`. -/
theorem buildGaps_sigma_eq_visibleGaps {q : Nat} (l : Nat) (w u v : Word q)
    (R' : List (Word q)) (idxs : List Nat) (hl : l ≤ w.length)
    (hsub : IsSublistAt R' (readVec l w) idxs) :
    (buildGaps l w u v idxs).map GapStep.sigma = visibleGaps l u v R' := by
  rcases hsub with ⟨hlen, _, hget⟩
  match idxs, R' with
  | [], [] => simp [buildGaps, visibleGaps]
  | [], _ :: _ => simp at hlen
  | _ :: _, [] => simp at hlen
  | i0 :: rest, r0 :: Rrest =>
    simp only [buildGaps, visibleGaps, List.map_cons, List.cons.injEq]
    have hr0 : r0 = (w.drop i0).take l := by
      rcases hget 0 (by simp) with ⟨_, h2, heq⟩
      simp only [List.getElem_cons_zero] at heq h2
      rw [heq, readVec_getElem l w i0 h2]
    refine ⟨by rw [hr0], ?_⟩
    apply buildGapsInterior_sigma_eq l w v i0 rest r0 Rrest hr0 (by simpa using hlen)
    intro k hk
    rcases hget (k + 1) (by simpa using hk) with ⟨_, h2, heq⟩
    simp only [List.getElem_cons_succ] at heq h2
    rw [heq, readVec_getElem l w rest[k] h2]

private theorem isSublistAt_readVec_bound {q : Nat} {l : Nat} {w : Word q}
    {R' : List (Word q)} {idxs : List Nat} (hl : l ≤ w.length)
    (hsub : IsSublistAt R' (readVec l w) idxs) :
    ∀ idx ∈ idxs, idx + l ≤ w.length := by
  intro idx hidx
  rcases List.getElem_of_mem hidx with ⟨k, hk, rfl⟩
  rcases hsub.2.2 k hk with ⟨_, h2, _⟩
  rw [readVec_length l w] at h2
  omega

private theorem count_pos_le_sum_sub_of_exists_gt :
    ∀ (ds : List Nat) (b : Nat), (∃ d ∈ ds, b < d) →
      (ds.filter (fun d => decide (0 < d))).length + b ≤ ds.sum
  | [], _, ⟨_, hmem, _⟩ => by simp at hmem
  | d :: ds, b, ⟨d0, hmem, hgt⟩ => by
    simp only [List.mem_cons] at hmem
    simp only [List.filter_cons, List.sum_cons]
    rcases hmem with rfl | hmem'
    · have hpos : decide (0 < d0) = true := decide_eq_true (by omega)
      simp only [hpos, ↓reduceIte, List.length_cons]
      have hrest : (ds.filter (fun x => decide (0 < x))).length ≤ ds.sum := by
        clear hgt hpos d0
        induction ds with
        | nil => simp
        | cons a as ih =>
          simp only [List.filter_cons, List.sum_cons]
          by_cases ha : 0 < a
          · simp [ha]; omega
          · simp [ha]; omega
      omega
    · have ih := count_pos_le_sum_sub_of_exists_gt ds b ⟨d0, hmem', hgt⟩
      by_cases hd : 0 < d
      · simp only [decide_eq_true hd, ↓reduceIte, List.length_cons]; omega
      · simp only [decide_eq_false hd, Bool.false_eq_true, ↓reduceIte]; omega

private theorem range_filter_pos_length (ds : List Nat) :
    ((List.range ds.length).filter (fun k => decide (0 < ds[k]!))).length =
      (ds.filter (fun d => decide (0 < d))).length := by
  induction ds with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_cons]
    have h0 : (a :: as)[0]! = a := rfl
    rw [h0]
    have hmap : ((List.range as.length).map (· + 1)).filter (fun k => decide (0 < (a :: as)[k]!)) =
        ((List.range as.length).filter (fun k => decide (0 < as[k]!))).map (· + 1) := by
      rw [List.filter_map]
      rfl
    by_cases ha : 0 < a
    · simp only [decide_eq_true ha, ↓reduceIte, List.length_cons, hmap, List.length_map, ih]
    · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte, hmap, List.length_map, ih]

/-- Covering uniqueness: if `w1, w2` have length `n + 2*l`, agree on prefix `u` of length `l`
    and suffix `v` of length `l`, and share `R'` at the same `idxs`, then `w1 = w2`. -/
theorem word_eq_of_same_sublistAt {q : Nat} (l t n : Nat) (ht : t + 2 ≤ l)
    (u v w1 w2 : Word q)
    (hw1 : w1.length = n + 2 * l) (hw2 : w2.length = n + 2 * l)
    (hu1 : w1.take l = u) (hu2 : w2.take l = u)
    (hv1 : w1.drop (n + l) = v) (hv2 : w2.drop (n + l) = v)
    (R' : List (Word q)) (idxs : List Nat)
    (hsub1 : IsSublistAt R' (readVec l w1) idxs)
    (hsub2 : IsSublistAt R' (readVec l w2) idxs)
    (hlen_t : idxs.length + t = n + l + 1) :
    w1 = w2 := by
  apply List.ext_getElem (by omega)
  intro pos hpos1 hpos2
  by_cases hlt_l : pos < l
  · have hopt : (w1.take l)[pos]? = (w2.take l)[pos]? := by rw [hu1, hu2]
    have h1 : (w1.take l)[pos]? = some w1[pos] := by
      rw [List.getElem?_eq_getElem (by rw [List.length_take]; omega), List.getElem_take]
    have h2 : (w2.take l)[pos]? = some w2[pos] := by
      rw [List.getElem?_eq_getElem (by rw [List.length_take]; omega), List.getElem_take]
    rw [h1, h2] at hopt
    exact Option.some.inj hopt
  · by_cases hge_nl : n + l ≤ pos
    · have hopt : (w1.drop (n + l))[pos - (n + l)]? = (w2.drop (n + l))[pos - (n + l)]? := by
        rw [hv1, hv2]
      have h1 : (w1.drop (n + l))[pos - (n + l)]? = some w1[pos] := by
        rw [List.getElem?_eq_getElem (by rw [List.length_drop]; omega), List.getElem_drop]
        congr 1; congr 1; omega
      have h2 : (w2.drop (n + l))[pos - (n + l)]? = some w2[pos] := by
        rw [List.getElem?_eq_getElem (by rw [List.length_drop]; omega), List.getElem_drop]
        congr 1; congr 1; omega
      rw [h1, h2] at hopt
      exact Option.some.inj hopt
    · have hpw : idxs.Pairwise (· < ·) := hsub1.2.1
      have hbd : ∀ idx ∈ idxs, idx + l ≤ w1.length := isSublistAt_readVec_bound (by omega) hsub1
      have hmono : ∀ i j (hi : i < idxs.length) (hj : j < idxs.length), i ≤ j →
          idxs[i] + (j - i) ≤ idxs[j] := by
        intro i j hi hj hij
        induction j with
        | zero =>
          have : i = 0 := by omega
          subst this; omega
        | succ j ih =>
          by_cases heq : i = j + 1
          · subst heq; omega
          · have hlt : idxs[j]'(by omega) < idxs[j + 1]'hj :=
              List.pairwise_iff_getElem.mp hpw j (j + 1) (by omega) hj (by omega)
            have hih := ih (by omega) (by omega)
            omega
      have hne : 0 < idxs.length := by omega
      have hi0_le : idxs[0]'hne ≤ t := by
        have hlast := hmono 0 (idxs.length - 1) hne (by omega) (by omega)
        have hlast_bd : idxs[idxs.length - 1]'(by omega) + l ≤ w1.length :=
          hbd _ (List.getElem_mem _)
        omega
      have hex : ∃ k, ∃ hk : k < idxs.length, idxs[k]'hk ≤ pos ∧ pos < idxs[k]'hk + l := by
        suffices ∀ k (hk : k < idxs.length), idxs[k]'hk ≤ pos →
            ∃ k', ∃ hk' : k' < idxs.length, idxs[k']'hk' ≤ pos ∧ pos < idxs[k']'hk' + l by
          exact this 0 hne (by omega)
        intro k
        induction hrem : idxs.length - 1 - k generalizing k with
        | zero =>
          intro hk hle
          have hfirst := hmono 0 k hne hk (by omega)
          have hbound : n + l ≤ idxs[k]'hk + t := by omega
          exact ⟨k, hk, hle, by omega⟩
        | succ r ih =>
          intro hk hle
          have hk1 : k + 1 < idxs.length := by omega
          by_cases hnext : idxs[k + 1]'hk1 ≤ pos
          · exact ih (k + 1) (by omega) hk1 hnext
          · have h1 := hmono 0 k hne hk (by omega)
            have h2 := hmono (k + 1) (idxs.length - 1) hk1 (by omega) (by omega)
            have hlast_bd : idxs[idxs.length - 1]'(by omega) + l ≤ w1.length :=
              hbd _ (List.getElem_mem _)
            have hgap : idxs[k + 1]'hk1 ≤ idxs[k]'hk + t + 1 := by omega
            exact ⟨k, hk, hle, by omega⟩
      rcases hex with ⟨k, hk, hle, hlt⟩
      rcases hsub1.2.2 k hk with ⟨hR1, h21, heq1⟩
      rcases hsub2.2.2 k hk with ⟨hR2, h22, heq2⟩
      have hrv1 := readVec_getElem l w1 (idxs[k]'hk) h21
      have hrv2 := readVec_getElem l w2 (idxs[k]'hk) h22
      have htake_eq : (w1.drop (idxs[k]'hk)).take l = (w2.drop (idxs[k]'hk)).take l := by
        rw [← hrv1, ← heq1, heq2, hrv2]
      have hidx_lt : pos - idxs[k]'hk < l := by omega
      have hg1 : ((w1.drop (idxs[k]'hk)).take l)[pos - idxs[k]'hk]'(by
          rw [List.length_take, List.length_drop]; omega) = w1[pos] := by
        simp only [List.getElem_take, List.getElem_drop]
        congr 1; omega
      have hg2 : ((w2.drop (idxs[k]'hk)).take l)[pos - idxs[k]'hk]'(by
          rw [List.length_take, List.length_drop]; omega) = w2[pos] := by
        simp only [List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [← hg1, ← hg2]
      simp only [htake_eq]

private theorem sublistAt_eq_map {α : Type} {l1 l2 : List α} {idxs : List Nat}
    (hsub : IsSublistAt l1 l2 idxs) :
    l1 = idxs.attach.map (fun ⟨idx, hmem⟩ =>
      have hlt : idx < l2.length := by
        rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
        exact (hsub.2.2 k hk).2.1
      l2[idx]'hlt) := by
  apply List.ext_getElem
  · simp [hsub.1]
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_attach]
    have hlen := hsub.1
    rcases hsub.2.2 k (by omega) with ⟨_, _, heq⟩
    exact heq

private def listsOfLen {α : Type} (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => A.flatMap fun a => (listsOfLen A k).map fun xs => a :: xs

private theorem listsOfLen_length {α : Type} (A : List α) :
    ∀ k, (listsOfLen A k).length = A.length ^ k
  | 0 => by simp [listsOfLen]
  | k + 1 => by
    simp only [listsOfLen, List.length_flatMap, List.length_map, listsOfLen_length A k,
      sum_map_const, Nat.pow_succ]
    exact Nat.mul_comm _ _

private theorem mem_listsOfLen {α : Type} (A : List α) :
    ∀ {k : Nat} {xs : List α},
      xs.length = k → (∀ a ∈ xs, a ∈ A) → xs ∈ listsOfLen A k
  | 0, [], _, _ => by simp [listsOfLen]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | k + 1, [], hlen, _ => by simp at hlen
  | k + 1, a :: xs, hlen, hmem => by
    simp only [listsOfLen, List.mem_flatMap, List.mem_map]
    refine ⟨a, hmem a List.mem_cons_self, xs, ?_, rfl⟩
    exact mem_listsOfLen A (by simpa using hlen) (fun b hb => hmem b (List.mem_cons_of_mem a hb))

private def listsOfLenLe {α : Type} (A : List α) (K : Nat) : List (List α) :=
  (List.range (K + 1)).flatMap (listsOfLen A)

private theorem listsOfLenLe_length_le {α : Type} (A : List α) (hA : 1 ≤ A.length) (K : Nat) :
    (listsOfLenLe A K).length ≤ (K + 1) * A.length ^ K := by
  unfold listsOfLenLe
  rw [List.length_flatMap]
  have hle : ∀ k ∈ List.range (K + 1), (listsOfLen A k).length ≤ A.length ^ K := by
    intro k hk
    rw [List.mem_range] at hk
    rw [listsOfLen_length]
    exact Nat.pow_le_pow_right hA (by omega)
  have hsum := sum_map_le_const_local (List.range (K + 1)) (fun k => (listsOfLen A k).length) (A.length ^ K) hle
  simpa [List.length_range] using hsum

private theorem mem_listsOfLenLe {α : Type} (A : List α) {K : Nat} {xs : List α}
    (hlen : xs.length ≤ K) (hmem : ∀ a ∈ xs, a ∈ A) :
    xs ∈ listsOfLenLe A K := by
  unfold listsOfLenLe
  rw [List.mem_flatMap]
  exact ⟨xs.length, List.mem_range.mpr (by omega), mem_listsOfLen A rfl hmem⟩

private def prodList {α β : Type} (A : List α) (B : List β) : List (α × β) :=
  A.flatMap fun a => B.map fun b => (a, b)

private theorem prodList_length {α β : Type} (A : List α) (B : List β) :
    (prodList A B).length = A.length * B.length := by
  unfold prodList
  rw [List.length_flatMap]
  simp [sum_map_const]

private theorem mem_prodList {α β : Type} {A : List α} {B : List β} {a : α} {b : β}
    (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ prodList A B := by
  unfold prodList
  rw [List.mem_flatMap]
  exact ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

private theorem sparse_eq_of_pairs_eq (m : Nat) (ds1 ds2 : List Nat)
    (h1 : ds1.length = m) (h2 : ds2.length = m)
    (hpairs : ((List.range m).filter (fun k => decide (0 < ds1[k]!))).map (fun k => (k, ds1[k]!)) =
              ((List.range m).filter (fun k => decide (0 < ds2[k]!))).map (fun k => (k, ds2[k]!))) :
    ds1 = ds2 := by
  apply List.ext_getElem (by omega)
  intro k hk1 hk2
  by_cases hpos1 : 0 < ds1[k]
  · have hmem1 : (k, ds1[k]) ∈
        ((List.range m).filter (fun j => decide (0 < ds1[j]!))).map (fun j => (j, ds1[j]!)) := by
      rw [List.mem_map]
      refine ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk1, hpos1]
      · simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk1]
    rw [hpairs, List.mem_map] at hmem1
    rcases hmem1 with ⟨j, hj, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hval⟩
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk2] at hval
    simpa using hval.symm
  · by_cases hpos2 : 0 < ds2[k]
    · have hmem2 : (k, ds2[k]) ∈
          ((List.range m).filter (fun j => decide (0 < ds2[j]!))).map (fun j => (j, ds2[j]!)) := by
        rw [List.mem_map]
        refine ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk2, hpos2]
        · simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
      rw [← hpairs, List.mem_map] at hmem2
      rcases hmem2 with ⟨j, hj, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hval⟩
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk1] at hval
      simp only [Option.getD_some] at hval
      omega
    · omega

private theorem ds_eq_of_vis_hidden_eq (m : Nat) (vg ds1 ds2 : List Nat)
    (hvg : vg.length = m) (h1 : ds1.length = m) (h2 : ds2.length = m)
    (hvis : ((List.range m).filter (fun k => decide (0 < vg[k]!))).map (fun k => ds1[k]!) =
            ((List.range m).filter (fun k => decide (0 < vg[k]!))).map (fun k => ds2[k]!))
    (hhid : ((List.range m).filter (fun k => decide (vg[k]! = 0) && decide (0 < ds1[k]!))).map
              (fun k => (k, ds1[k]!)) =
            ((List.range m).filter (fun k => decide (vg[k]! = 0) && decide (0 < ds2[k]!))).map
              (fun k => (k, ds2[k]!))) :
    ds1 = ds2 := by
  apply List.ext_getElem (by omega)
  intro k hk1 hk2
  have hk_vg : k < vg.length := by omega
  by_cases hvgk : 0 < vg[k]
  · have hmemV : k ∈ (List.range m).filter (fun j => decide (0 < vg[j]!)) := by
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr (by omega), ?_⟩
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk_vg, hvgk]
    rcases List.getElem_of_mem hmemV with ⟨idx, hidx, hgetV⟩
    have heq := congrArg (fun L => L[idx]?) hvis
    simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some,
      Option.some.injEq] at heq
    rw [hgetV] at heq
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
      List.getElem?_eq_getElem hk2, Option.getD_some] at heq
    exact heq
  · have hvg0 : vg[k]! = 0 := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk_vg]
      simp only [Option.getD_some]; omega
    by_cases hpos1 : 0 < ds1[k]
    · have hmem1 : (k, ds1[k]) ∈
          ((List.range m).filter (fun j => decide (vg[j]! = 0) && decide (0 < ds1[j]!))).map
            (fun j => (j, ds1[j]!)) := by
        rw [List.mem_map]
        refine ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · simp [hvg0, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk1, hpos1]
        · simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk1]
      rw [hhid, List.mem_map] at hmem1
      rcases hmem1 with ⟨j, _, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hval⟩
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk2] at hval
      simpa using hval.symm
    · by_cases hpos2 : 0 < ds2[k]
      · have hmem2 : (k, ds2[k]) ∈
            ((List.range m).filter (fun j => decide (vg[j]! = 0) && decide (0 < ds2[j]!))).map
              (fun j => (j, ds2[j]!)) := by
          rw [List.mem_map]
          refine ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, ?_⟩
          · simp [hvg0, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk2, hpos2]
          · simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
        rw [← hhid, List.mem_map] at hmem2
        rcases hmem2 with ⟨j, _, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, hval⟩
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk1] at hval
        simp only [Option.getD_some] at hval
        omega
      · omega

/-- **Lemma 8a (per-word degree bound)**. -/

private theorem buildGapsInterior_sum_d {q : Nat} (l : Nat) (w v : Word q) :
    ∀ (curr : Nat) (rest : List Nat),
      (curr :: rest).Pairwise (· < ·) →
      (∀ idx ∈ curr :: rest, idx + l ≤ w.length) →
      ((buildGapsInterior l w v curr rest).map GapStep.d).sum =
        (w.length - l) - curr - rest.length
  | curr, [], _, _ => by simp [buildGapsInterior]
  | curr, next :: rest, hpw, hbd => by
    have hlt : curr < next := (List.pairwise_cons.mp hpw).1 next List.mem_cons_self
    have hpw' : (next :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hbd' : ∀ idx ∈ next :: rest, idx + l ≤ w.length :=
      fun idx hi => hbd idx (List.mem_cons_of_mem _ hi)
    have hlen_le : next + rest.length ≤ w.length - l := by
      have : ∀ (a : Nat) (xs : List Nat), (a :: xs).Pairwise (· < ·) →
          (∀ idx ∈ a :: xs, idx ≤ w.length - l) → a + xs.length ≤ w.length - l := by
        intro a xs
        induction xs generalizing a with
        | nil => intro _ hb; have := hb a List.mem_cons_self; omega
        | cons b bs ih =>
          intro hp hb
          have hab : a < b := (List.pairwise_cons.mp hp).1 b List.mem_cons_self
          have hrec := ih b (List.pairwise_cons.mp hp).2 (fun x hx => hb x (List.mem_cons_of_mem _ hx))
          simp only [List.length_cons]; omega
      exact this next rest hpw' (fun idx hi => by have := hbd' idx hi; omega)
    have ih := buildGapsInterior_sum_d l w v next rest hpw' hbd'
    simp only [buildGapsInterior, List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]; omega

private theorem buildGaps_sum_d {q : Nat} (l : Nat) (w u v : Word q) :
    ∀ (idxs : List Nat),
      idxs.Pairwise (· < ·) →
      (∀ idx ∈ idxs, idx + l ≤ w.length) →
      l ≤ w.length →
      idxs ≠ [] →
      ((buildGaps l w u v idxs).map GapStep.d).sum = (w.length + 1 - l) - idxs.length
  | [], _, _, _, hne => absurd rfl hne
  | i0 :: rest, hpw, hbd, hl, _ => by
    have hi0_le : i0 + rest.length ≤ w.length - l := by
      have : ∀ (a : Nat) (xs : List Nat), (a :: xs).Pairwise (· < ·) →
          (∀ idx ∈ a :: xs, idx ≤ w.length - l) → a + xs.length ≤ w.length - l := by
        intro a xs
        induction xs generalizing a with
        | nil => intro _ hb; have := hb a List.mem_cons_self; omega
        | cons b bs ih =>
          intro hp hb
          have hab : a < b := (List.pairwise_cons.mp hp).1 b List.mem_cons_self
          have hrec := ih b (List.pairwise_cons.mp hp).2 (fun x hx => hb x (List.mem_cons_of_mem _ hx))
          simp only [List.length_cons]; omega
      exact this i0 rest hpw (fun idx hi => by have := hbd idx hi; omega)
    have hi0 := hbd i0 List.mem_cons_self
    have ih := buildGapsInterior_sum_d l w v i0 rest hpw hbd
    simp only [buildGaps, List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]; omega

private theorem drop_take_overlap_eq {q : Nat} (l : Nat) (w : Word q) (i j : Nat)
    (hij : i ≤ j) (hj : j + l ≤ w.length) :
    ((w.drop i).take l).drop (j - i) = ((w.drop j).take l).take (l - (j - i)) := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    simp only [List.getElem_drop, List.getElem_take]
    congr 1; omega

private theorem buildGapsInterior_sigma_le_d {q : Nat} (l : Nat) (w v : Word q)
    (hv : v = w.drop (w.length - l)) (hwl : l ≤ w.length) :
    ∀ (curr : Nat) (rest : List Nat),
      (curr :: rest).Pairwise (· < ·) →
      (∀ idx ∈ curr :: rest, idx + l ≤ w.length) →
      ∀ g ∈ buildGapsInterior l w v curr rest, g.sigma ≤ g.d
  | curr, [], _, hbd, g, hg => by
    simp only [buildGapsInterior, List.mem_singleton] at hg
    subst hg
    dsimp only
    have hcl : curr + l ≤ w.length := hbd curr List.mem_cons_self
    have hv_eq : v = (w.drop (w.length - l)).take l := by
      rw [hv, List.take_of_length_le (by simp; omega)]
    have hle : l - ((w.length - l) - curr) ≤ maxOverlap ((w.drop curr).take l) v := by
      rw [hv_eq]
      apply le_maxOverlap _ _ (l - ((w.length - l) - curr)) (by simp; omega) (by simp; omega)
      have hlen : ((w.drop curr).take l).length = l := by simp; omega
      rw [hlen]
      by_cases hd : (w.length - l) - curr ≤ l
      · rw [show l - (l - ((w.length - l) - curr)) = (w.length - l) - curr by omega]
        exact drop_take_overlap_eq l w curr (w.length - l) (by omega) (by omega)
      · rw [show l - ((w.length - l) - curr) = 0 by omega, Nat.sub_zero, List.take_zero,
          List.drop_eq_nil_of_le (by omega)]
    omega
  | curr, next :: rest, hpw, hbd, g, hg => by
    simp only [buildGapsInterior, List.mem_cons] at hg
    have hlt : curr < next := (List.pairwise_cons.mp hpw).1 next List.mem_cons_self
    have hpw' : (next :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hbd' : ∀ idx ∈ next :: rest, idx + l ≤ w.length :=
      fun idx hi => hbd idx (List.mem_cons_of_mem _ hi)
    rcases hg with rfl | hg'
    · dsimp only
      have hnl : next + l ≤ w.length := hbd' next List.mem_cons_self
      have hle : l - (next - curr) ≤ maxOverlapAux ((w.drop curr).take l) ((w.drop next).take l) (l - 1) := by
        apply le_maxOverlapAux _ _ (l - 1) (l - (next - curr)) (by omega)
        have hlen : ((w.drop curr).take l).length = l := by simp; omega
        rw [hlen]
        by_cases hd : next - curr ≤ l
        · rw [show l - (l - (next - curr)) = next - curr by omega]
          exact drop_take_overlap_eq l w curr next (by omega) hnl
        · rw [show l - (next - curr) = 0 by omega, Nat.sub_zero, List.take_zero,
            List.drop_eq_nil_of_le (by omega)]
      omega
    · exact buildGapsInterior_sigma_le_d l w v hv hwl next rest hpw' hbd' g hg'

private theorem buildGaps_sigma_le_d {q : Nat} (l : Nat) (w u v : Word q)
    (hu : u = w.take l) (hv : v = w.drop (w.length - l)) (hwl : l ≤ w.length) :
    ∀ (idxs : List Nat),
      idxs.Pairwise (· < ·) →
      (∀ idx ∈ idxs, idx + l ≤ w.length) →
      ∀ g ∈ buildGaps l w u v idxs, g.sigma ≤ g.d
  | [], _, _, g, hg => by
    simp only [buildGaps, List.mem_singleton] at hg
    subst hg
    dsimp only
    have hu_eq : u = (w.drop 0).take l := by simpa using hu
    have hv_eq : v = (w.drop (w.length - l)).take l := by
      rw [hv, List.take_of_length_le (by simp; omega)]
    have hle : l - (w.length - l) ≤ maxOverlap u v := by
      rw [hu_eq, hv_eq]
      apply le_maxOverlap _ _ (l - (w.length - l)) (by simp; omega) (by simp; omega)
      have hlen : ((w.drop 0).take l).length = l := by simp; omega
      rw [hlen]
      by_cases hd : w.length - l ≤ l
      · rw [show l - (l - (w.length - l)) = (w.length - l) - 0 by omega]
        exact drop_take_overlap_eq l w 0 (w.length - l) (by omega) (by omega)
      · rw [show l - (w.length - l) = 0 by omega, Nat.sub_zero, List.take_zero,
          List.drop_eq_nil_of_le (by omega)]
    omega
  | i0 :: rest, hpw, hbd, g, hg => by
    simp only [buildGaps, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · dsimp only
      have hi0l : i0 + l ≤ w.length := hbd i0 List.mem_cons_self
      have hu_eq : u = (w.drop 0).take l := by simpa using hu
      have hle : l - i0 ≤ maxOverlap u ((w.drop i0).take l) := by
        rw [hu_eq]
        apply le_maxOverlap _ _ (l - i0) (by simp; omega) (by simp; omega)
        have hlen : ((w.drop 0).take l).length = l := by simp; omega
        rw [hlen]
        by_cases hd : i0 ≤ l
        · rw [show l - (l - i0) = i0 - 0 by omega]
          exact drop_take_overlap_eq l w 0 i0 (by omega) hi0l
        · rw [show l - i0 = 0 by omega, Nat.sub_zero, List.take_zero,
            List.drop_eq_nil_of_le (by omega)]
      omega
    · exact buildGapsInterior_sigma_le_d l w v hv hwl i0 rest hpw hbd g hg'

theorem case3_degree_le {q : Nat} (l t n : Nat) (ht : t + 2 ≤ l) (ht1 : 1 ≤ t) (hn : t ≤ n)
    (u v x : Word q) (hu : u.length = l) (hv : v.length = l) (hx : x.length = n)
    (Y : List (Word q)) (hY_nd : Y.Nodup) (hY_len : ∀ y ∈ Y, y.length = n) :
    (Y.filter (fun y => decide (IsCase3Pair l t u v x y))).length ≤
      (t + 1) ^ (2 * t + 3) * (n + 2 * l) ^ t := by
  let Y3 := Y.filter (fun y => decide (IsCase3Pair l t u v x y))
  have hY3_nd : Y3.Nodup := hY_nd.filter _
  let posValList : List (Nat × Nat) := prodList (List.range (n + 2 * l)) (List.range (t + 1))
  let codeList : List (List (Nat × Nat) × Nat × List Nat) :=
    prodList (listsOfLenLe posValList t)
      (prodList (List.range (t + 1)) (listsOfLenLe (List.range (t + 1)) t))
  have hcode_len : codeList.length ≤ (t + 1) ^ (2 * t + 3) * (n + 2 * l) ^ t := by
    have hpv_len : posValList.length = (n + 2 * l) * (t + 1) := by
      simp [posValList, prodList_length]
    have hpv_pos : 1 ≤ posValList.length := by
      rw [hpv_len]
      have h1 : 1 ≤ n + 2 * l := by omega
      have h2 : 1 ≤ t + 1 := by omega
      exact Nat.mul_pos h1 h2
    have h1 := listsOfLenLe_length_le posValList hpv_pos t
    rw [hpv_len, Nat.mul_pow] at h1
    have h2 := listsOfLenLe_length_le (List.range (t + 1)) (by simp) t
    simp only [List.length_range] at h2
    simp only [codeList, prodList_length, List.length_range]
    calc
      (listsOfLenLe posValList t).length *
          ((t + 1) * (listsOfLenLe (List.range (t + 1)) t).length)
        ≤ ((t + 1) * ((n + 2 * l) ^ t * (t + 1) ^ t)) *
            ((t + 1) * ((t + 1) * (t + 1) ^ t)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ h2)
      _ = (t + 1) ^ (2 * t + 3) * (n + 2 * l) ^ t := by
          have hpow : (t + 1) ^ (2 * t + 3) =
              (t + 1) * (t + 1) ^ t * ((t + 1) * ((t + 1) * (t + 1) ^ t)) := by
            have e1 : 2 * t + 3 = 1 + t + (1 + (1 + t)) := by omega
            rw [e1]
            simp only [Nat.pow_add, Nat.pow_one]
          rw [hpow]
          ac_rfl
  let m : Nat := n + l + 1 - t
  have hm_eq : m + t = n + l + 1 := by omega
  have hm_le : m + 1 ≤ n + 2 * l := by omega
  let encode : Word q → List (Nat × Nat) × Nat × List Nat := fun y =>
    if h : IsCase3Pair l t u v x y then
      let R' := Classical.choose h.2
      let hR := Classical.choose_spec h.2
      let idxs_x := Classical.choose hR.2.2.1
      let idxs_y := Classical.choose hR.2.2.2
      let ds_x := (buildGaps l (u ++ x ++ v) u v idxs_x).map GapStep.d
      let ds_y := (buildGaps l (u ++ y ++ v) u v idxs_y).map GapStep.d
      let vg := visibleGaps l u v R'
      let active_x := ((List.range (m + 1)).filter (fun k => decide (0 < ds_x[k]!))).map
        (fun k => (k, ds_x[k]!))
      let hidden_y := ((List.range (m + 1)).filter (fun k =>
        decide (vg[k]! = 0) && decide (0 < ds_y[k]!))).map (fun k => (k, ds_y[k]!))
      let vis_vals_y := ((List.range (m + 1)).filter (fun k => decide (0 < vg[k]!))).map
        (fun k => ds_y[k]!)
      (active_x ++ hidden_y, active_x.length, vis_vals_y)
    else ([], 0, [])
  have hmem_code : ∀ y ∈ Y3, encode y ∈ codeList := by
    intro y hy
    have hyY : y ∈ Y := (List.mem_filter.mp hy).1
    have hcase : IsCase3Pair l t u v x y := of_decide_eq_true (List.mem_filter.mp hy).2
    have hy_len : y.length = n := hY_len y hyY
    simp only [encode, dif_pos hcase]
    let R' := Classical.choose hcase.2
    have hR := Classical.choose_spec hcase.2
    let idxs_x := Classical.choose hR.2.2.1
    have hix := Classical.choose_spec hR.2.2.1
    let idxs_y := Classical.choose hR.2.2.2
    have hiy := Classical.choose_spec hR.2.2.2
    let ds_x := (buildGaps l (u ++ x ++ v) u v idxs_x).map GapStep.d
    let ds_y := (buildGaps l (u ++ y ++ v) u v idxs_y).map GapStep.d
    let vg := visibleGaps l u v R'
    have hwx_len : (u ++ x ++ v).length = n + 2 * l := by simp [hu, hv, hx]; omega
    have hwy_len : (u ++ y ++ v).length = n + 2 * l := by simp [hu, hv, hy_len]; omega
    have hR_len : R'.length = m := by
      have h1 := hR.1.2
      rw [readVec_length l (u ++ x ++ v), hwx_len] at h1
      dsimp only [R', m] at h1 ⊢
      omega
    have hix_len : idxs_x.length = m := by rw [hix.1.1, hR_len]
    have hiy_len : idxs_y.length = m := by rw [hiy.1.1, hR_len]
    have hdsx_len : ds_x.length = m + 1 := by simp [ds_x, buildGaps_length, hix_len]
    have hdsy_len : ds_y.length = m + 1 := by simp [ds_y, buildGaps_length, hiy_len]
    have hdsx_sum : ds_x.sum = t := by
      have hs := buildGaps_sum_d l (u ++ x ++ v) u v idxs_x hix.1.2.1
        (isSublistAt_readVec_bound (by omega) hix.1) (by omega)
        (by intro h; rw [h] at hix_len; simp [m] at hix_len; omega)
      dsimp only [ds_x]
      rw [hs, hwx_len, hix_len]
      dsimp only [m]; omega
    have hdsy_sum : ds_y.sum = t := by
      have hs := buildGaps_sum_d l (u ++ y ++ v) u v idxs_y hiy.1.2.1
        (isSublistAt_readVec_bound (by omega) hiy.1) (by omega)
        (by intro h; rw [h] at hiy_len; simp [m] at hiy_len; omega)
      dsimp only [ds_y]
      rw [hs, hwy_len, hiy_len]
      dsimp only [m]; omega
    have hvg_eq : (buildGaps l (u ++ x ++ v) u v idxs_x).map GapStep.sigma = vg :=
      buildGaps_sigma_eq_visibleGaps l (u ++ x ++ v) u v R' idxs_x (by omega) hix.1
    have hvg_len : vg.length = m + 1 := by
      rw [← hvg_eq, List.length_map, buildGaps_length, hix_len]
    have hkx_le : ((List.range (m + 1)).filter (fun k => decide (0 < ds_x[k]!))).length ≤
        t - d0 t := by
      have hex_gt : ∃ d ∈ ds_x, d0 t < d := by
        rcases hix.2 with ⟨g, hg, hgt⟩
        exact ⟨g.d, List.mem_map.mpr ⟨g, hg, rfl⟩, hgt⟩
      have hcnt := count_pos_le_sum_sub_of_exists_gt ds_x (d0 t) hex_gt
      have hrf := range_filter_pos_length ds_x
      rw [hdsx_len] at hrf
      omega
    have hky_le : ((List.range (m + 1)).filter (fun k => decide (0 < ds_y[k]!))).length ≤
        t - d0 t := by
      have hex_gt : ∃ d ∈ ds_y, d0 t < d := by
        rcases hiy.2 with ⟨g, hg, hgt⟩
        exact ⟨g.d, List.mem_map.mpr ⟨g, hg, rfl⟩, hgt⟩
      have hcnt := count_pos_le_sum_sub_of_exists_gt ds_y (d0 t) hex_gt
      have hrf := range_filter_pos_length ds_y
      rw [hdsy_len] at hrf
      omega
    have hhy_le : ((List.range (m + 1)).filter (fun k =>
        decide (vg[k]! = 0) && decide (0 < ds_y[k]!))).length ≤ t - d0 t := by
      have hsub_f : ∀ (k : Nat), (decide (vg[k]! = 0) && decide (0 < ds_y[k]!)) = true →
          decide (0 < ds_y[k]!) = true := by
        intro k hk; simp only [Bool.and_eq_true] at hk; exact hk.2
      have hle_f : ((List.range (m + 1)).filter (fun k =>
          decide (vg[k]! = 0) && decide (0 < ds_y[k]!))).length ≤
          ((List.range (m + 1)).filter (fun k => decide (0 < ds_y[k]!))).length := by
        clear hky_le
        induction (List.range (m + 1)) with
        | nil => simp
        | cons a as ih =>
          simp only [List.filter_cons]
          by_cases h1 : (decide (vg[a]! = 0) && decide (0 < ds_y[a]!)) = true
          · rw [h1, hsub_f a h1]; simp only [↓reduceIte, List.length_cons]; omega
          · rw [Bool.eq_false_iff.mpr h1]
            by_cases h2 : decide (0 < ds_y[a]!) = true
            · rw [h2]; simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
            · rw [Bool.eq_false_iff.mpr h2]; simp only [↓reduceIte, Bool.false_eq_true]; omega
      omega
    have hsum_len : ((List.range (m + 1)).filter (fun k => decide (0 < ds_x[k]!))).length +
        ((List.range (m + 1)).filter (fun k =>
          decide (vg[k]! = 0) && decide (0 < ds_y[k]!))).length ≤ t := by
      have hd0 : t ≤ 2 * d0 t := by unfold d0; omega
      omega
    have hvg_le_dsx : ∀ k (hk : k < m + 1), vg[k]'(by omega) ≤ ds_x[k]'(by omega) := by
      intro k hk
      have hgs_len : (buildGaps l (u ++ x ++ v) u v idxs_x).length = m + 1 := by
        rw [buildGaps_length, hix_len]
      have h1 : vg[k]'(by omega) = ((buildGaps l (u ++ x ++ v) u v idxs_x)[k]'(by omega)).sigma := by
        have := congrArg (fun L => L[k]?) hvg_eq
        simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : k < (buildGaps l (u ++ x ++ v) u v idxs_x).length),
          List.getElem?_eq_getElem (by omega : k < vg.length), Option.map_some, Option.some.injEq] at this
        exact this.symm
      have h2 : ds_x[k]'(by omega) = ((buildGaps l (u ++ x ++ v) u v idxs_x)[k]'(by omega)).d := by
        simp [ds_x]
      rw [h1, h2]
      exact buildGaps_sigma_le_d l (u ++ x ++ v) u v
        (boundary_take_eq u x v hu).symm (boundary_drop_eq u x v hv).symm
        (by omega) idxs_x hix.1.2.1 (isSublistAt_readVec_bound (by omega) hix.1)
        _ (List.getElem_mem (by omega))
    have hV_le : ((List.range (m + 1)).filter (fun k => decide (0 < vg[k]!))).length ≤ t := by
      have hle_f : ((List.range (m + 1)).filter (fun k => decide (0 < vg[k]!))).length ≤
          ((List.range (m + 1)).filter (fun k => decide (0 < ds_x[k]!))).length := by
        have hsub : ∀ k ∈ List.range (m + 1), decide (0 < vg[k]!) = true →
            decide (0 < ds_x[k]!) = true := by
          intro k hk hpos
          rw [List.mem_range] at hk
          simp only [decide_eq_true_eq, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : k < vg.length),
            List.getElem?_eq_getElem (by omega : k < ds_x.length), Option.getD_some] at hpos ⊢
          have := hvg_le_dsx k hk
          omega
        clear hkx_le
        generalize hL : List.range (m + 1) = L at hsub ⊢
        clear hL
        induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.filter_cons]
          by_cases h1 : decide (0 < vg[a]!) = true
          · rw [h1, hsub a List.mem_cons_self h1]; simp only [↓reduceIte, List.length_cons]
            have := ih (fun b hb => hsub b (List.mem_cons_of_mem a hb)); omega
          · rw [Bool.eq_false_iff.mpr h1]
            have ih' := ih (fun b hb => hsub b (List.mem_cons_of_mem a hb))
            by_cases h2 : decide (0 < ds_x[a]!) = true
            · rw [h2]; simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega
            · rw [Bool.eq_false_iff.mpr h2]; simp only [↓reduceIte, Bool.false_eq_true]; omega
      omega
    have hdsx_le_t : ∀ k < m + 1, ds_x[k]! ≤ t := by
      intro k hk
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < ds_x.length)]
      simp only [Option.getD_some]
      have := le_sum_of_mem_nat (L := ds_x) (List.getElem_mem (by omega : k < ds_x.length))
      omega
    have hdsy_le_t : ∀ k < m + 1, ds_y[k]! ≤ t := by
      intro k hk
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < ds_y.length)]
      simp only [Option.getD_some]
      have := le_sum_of_mem_nat (L := ds_y) (List.getElem_mem (by omega : k < ds_y.length))
      omega
    apply mem_prodList
    · apply mem_listsOfLenLe
      · simp only [List.length_append, List.length_map]; exact hsum_len
      · intro p hp
        simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hp
        rcases hp with ⟨k, ⟨hk, _⟩, rfl⟩ | ⟨k, ⟨hk, _⟩, rfl⟩
        · exact mem_prodList (List.mem_range.mpr (by omega))
            (List.mem_range.mpr (Nat.lt_succ_of_le (hdsx_le_t k hk)))
        · exact mem_prodList (List.mem_range.mpr (by omega))
            (List.mem_range.mpr (Nat.lt_succ_of_le (hdsy_le_t k hk)))
    · apply mem_prodList
      · simp only [List.mem_range, List.length_map]; exact Nat.lt_succ_of_le (Nat.le_trans hkx_le (Nat.sub_le _ _))
      · apply mem_listsOfLenLe
        · simp only [List.length_map]; exact hV_le
        · intro d hd
          simp only [List.mem_map, List.mem_filter, List.mem_range] at hd
          rcases hd with ⟨k, ⟨hk, _⟩, rfl⟩
          exact List.mem_range.mpr (Nat.lt_succ_of_le (hdsy_le_t k hk))
  have hinj : ∀ y1 ∈ Y3, ∀ y2 ∈ Y3, encode y1 = encode y2 → y1 = y2 := by
    intro y1 hy1 y2 hy2 heq
    have hy1_len : y1.length = n := hY_len y1 (List.mem_filter.mp hy1).1
    have hy2_len : y2.length = n := hY_len y2 (List.mem_filter.mp hy2).1
    have hc1 : IsCase3Pair l t u v x y1 := of_decide_eq_true (List.mem_filter.mp hy1).2
    have hc2 : IsCase3Pair l t u v x y2 := of_decide_eq_true (List.mem_filter.mp hy2).2
    simp only [encode, dif_pos hc1, dif_pos hc2, Prod.mk.injEq] at heq
    rcases heq with ⟨happ, hlen_eq, hvis_eq⟩
    have hact_eq :
        ((List.range (m + 1)).filter (fun k => decide (0 < ((buildGaps l (u ++ x ++ v) u v (Classical.choose (Classical.choose_spec hc1.2).2.2.1)).map GapStep.d)[k]!))).map
          (fun k => (k, ((buildGaps l (u ++ x ++ v) u v (Classical.choose (Classical.choose_spec hc1.2).2.2.1)).map GapStep.d)[k]!)) =
        ((List.range (m + 1)).filter (fun k => decide (0 < ((buildGaps l (u ++ x ++ v) u v (Classical.choose (Classical.choose_spec hc2.2).2.2.1)).map GapStep.d)[k]!))).map
          (fun k => (k, ((buildGaps l (u ++ x ++ v) u v (Classical.choose (Classical.choose_spec hc2.2).2.2.1)).map GapStep.d)[k]!)) := by
      have := congrArg (List.take (((List.range (m + 1)).filter (fun k => decide (0 < ((buildGaps l (u ++ x ++ v) u v (Classical.choose (Classical.choose_spec hc1.2).2.2.1)).map GapStep.d)[k]!))).map
          (fun k => (k, ((buildGaps l (u ++ x ++ v) u v (Classical.choose (Classical.choose_spec hc1.2).2.2.1)).map GapStep.d)[k]!))).length) happ
      rw [List.take_left, hlen_eq, List.take_left] at this
      exact this
    have hhid_eq :
        ((List.range (m + 1)).filter (fun k =>
          decide ((visibleGaps l u v (Classical.choose hc1.2))[k]! = 0) &&
          decide (0 < ((buildGaps l (u ++ y1 ++ v) u v (Classical.choose (Classical.choose_spec hc1.2).2.2.2)).map GapStep.d)[k]!))).map
          (fun k => (k, ((buildGaps l (u ++ y1 ++ v) u v (Classical.choose (Classical.choose_spec hc1.2).2.2.2)).map GapStep.d)[k]!)) =
        ((List.range (m + 1)).filter (fun k =>
          decide ((visibleGaps l u v (Classical.choose hc2.2))[k]! = 0) &&
          decide (0 < ((buildGaps l (u ++ y2 ++ v) u v (Classical.choose (Classical.choose_spec hc2.2).2.2.2)).map GapStep.d)[k]!))).map
          (fun k => (k, ((buildGaps l (u ++ y2 ++ v) u v (Classical.choose (Classical.choose_spec hc2.2).2.2.2)).map GapStep.d)[k]!)) := by
      have := congrArg (List.drop (((List.range (m + 1)).filter (fun k => decide (0 < ((buildGaps l (u ++ x ++ v) u v (Classical.choose (Classical.choose_spec hc1.2).2.2.1)).map GapStep.d)[k]!))).map
          (fun k => (k, ((buildGaps l (u ++ x ++ v) u v (Classical.choose (Classical.choose_spec hc1.2).2.2.1)).map GapStep.d)[k]!))).length) happ
      rw [List.drop_left, hlen_eq, List.drop_left] at this
      exact this
    let R1 := Classical.choose hc1.2
    let R2 := Classical.choose hc2.2
    have hR1 := Classical.choose_spec hc1.2
    have hR2 := Classical.choose_spec hc2.2
    let ix1 := Classical.choose hR1.2.2.1
    let ix2 := Classical.choose hR2.2.2.1
    have hix1 := Classical.choose_spec hR1.2.2.1
    have hix2 := Classical.choose_spec hR2.2.2.1
    let iy1 := Classical.choose hR1.2.2.2
    let iy2 := Classical.choose hR2.2.2.2
    have hiy1 := Classical.choose_spec hR1.2.2.2
    have hiy2 := Classical.choose_spec hR2.2.2.2
    have hwx_len : (u ++ x ++ v).length = n + 2 * l := by simp [hu, hv, hx]; omega
    have hwy1_len : (u ++ y1 ++ v).length = n + 2 * l := by simp [hu, hv, hy1_len]; omega
    have hwy2_len : (u ++ y2 ++ v).length = n + 2 * l := by simp [hu, hv, hy2_len]; omega
    have hR1_len : R1.length = m := by
      have h1 := hR1.1.2; rw [readVec_length l (u ++ x ++ v), hwx_len] at h1; dsimp only [R1, m] at h1 ⊢; omega
    have hR2_len : R2.length = m := by
      have h2 := hR2.1.2; rw [readVec_length l (u ++ x ++ v), hwx_len] at h2; dsimp only [R2, m] at h2 ⊢; omega
    have hdsx_eq : (buildGaps l (u ++ x ++ v) u v ix1).map GapStep.d =
        (buildGaps l (u ++ x ++ v) u v ix2).map GapStep.d :=
      sparse_eq_of_pairs_eq (m + 1) _ _
        (by rw [List.length_map, buildGaps_length, hix1.1.1, hR1_len])
        (by rw [List.length_map, buildGaps_length, hix2.1.1, hR2_len]) hact_eq
    have hix_eq : ix1 = ix2 :=
      buildGaps_d_inj l (u ++ x ++ v) (u ++ x ++ v) u v ix1 ix2 hix1.1.2.1 hix2.1.2.1 hdsx_eq
    have hR_eq : R1 = R2 := by
      apply List.ext_getElem (by rw [hR1_len, hR2_len])
      intro k hk1 hk2
      have h1 := (hix1.1.2.2 k (by rw [hix1.1.1]; exact hk1)).2.2
      have h2 := (hix2.1.2.2 k (by rw [hix2.1.1]; exact hk2)).2.2
      rw [h1, h2]
      have hget : ∀ (a b : List Nat) (h : a = b) (ha : k < a.length) (hb : k < b.length), a[k]'ha = b[k]'hb := by rintro _ _ rfl _ _; rfl
      congr 1
      exact hget ix1 ix2 hix_eq _ _
    have hvg_len : (visibleGaps l u v R1).length = m + 1 := by
      rw [← buildGaps_sigma_eq_visibleGaps l (u ++ x ++ v) u v R1 ix1 (by omega) hix1.1,
        List.length_map, buildGaps_length, hix1.1.1, hR1_len]
    have hvg_eq12 : visibleGaps l u v (Classical.choose hc1.2) = visibleGaps l u v (Classical.choose hc2.2) :=
      congrArg (visibleGaps l u v) hR_eq
    rw [← hvg_eq12] at hvis_eq hhid_eq
    have hdsy_eq : (buildGaps l (u ++ y1 ++ v) u v iy1).map GapStep.d =
        (buildGaps l (u ++ y2 ++ v) u v iy2).map GapStep.d :=
      ds_eq_of_vis_hidden_eq (m + 1) (visibleGaps l u v R1) _ _ hvg_len
        (by rw [List.length_map, buildGaps_length, hiy1.1.1, hR1_len])
        (by rw [List.length_map, buildGaps_length, hiy2.1.1, hR2_len]) hvis_eq hhid_eq
    have hiy_eq : iy1 = iy2 :=
      buildGaps_d_inj l (u ++ y1 ++ v) (u ++ y2 ++ v) u v iy1 iy2 hiy1.1.2.1 hiy2.1.2.1 hdsy_eq
    have hw_eq : u ++ y1 ++ v = u ++ y2 ++ v := by
      apply word_eq_of_same_sublistAt l t n ht u v (u ++ y1 ++ v) (u ++ y2 ++ v)
        hwy1_len hwy2_len (boundary_take_eq u y1 v hu) (boundary_take_eq u y2 v hu)
        (by
          have h := boundary_drop_eq u y1 v hv
          rw [hwy1_len, show n + 2 * l - l = n + l by omega] at h; exact h)
        (by
          have h := boundary_drop_eq u y2 v hv
          rw [hwy2_len, show n + 2 * l - l = n + l by omega] at h; exact h)
        R1 iy1 hiy1.1 (by rw [hR_eq, hiy_eq]; exact hiy2.1) (by rw [hiy1.1.1, hR1_len]; exact hm_eq)
    have h1 : u ++ y1 = u ++ y2 := List.append_inj_left hw_eq (by simp [hu, hy1_len, hy2_len])
    exact List.append_inj_right h1 rfl
  exact Nat.le_trans (length_le_of_inj_mem encode hY3_nd hmem_code hinj) hcode_len

/-- List of all ordered Case 3 pairs `(x, y)` in `goodWords q l t n u v`. -/
noncomputable def case3Pairs (q l t n : Nat) (u v : Word q) : List (Word q × Word q) :=
  let G := goodWords q l t n u v
  G.flatMap fun x => (G.filter (fun y => decide (IsCase3Pair l t u v x y))).map fun y => (x, y)

/-- **Lemma 8a (total Case 3 ordered pair count)**. -/
theorem case3Pairs_length_le (q l t n : Nat) (ht : t + 2 ≤ l) (ht1 : 1 ≤ t) (hn : t ≤ n)
    (u v : Word q) (hu : u.length = l) (hv : v.length = l) :
    (case3Pairs q l t n u v).length ≤
      (goodWords q l t n u v).length * ((t + 1) ^ (2 * t + 3) * (n + 2 * l) ^ t) := by
  unfold case3Pairs
  let G := goodWords q l t n u v
  have hG_nd : G.Nodup := goodWords_nodup q l t n u v
  have hG_len : ∀ y ∈ G, y.length = n := fun y hy => ((mem_goodWords_iff).mp hy).1
  rw [List.length_flatMap]
  have hbound : ∀ x ∈ G,
      ((G.filter (fun y => decide (IsCase3Pair l t u v x y))).map fun y => (x, y)).length ≤
        (t + 1) ^ (2 * t + 3) * (n + 2 * l) ^ t := by
    intro x hx
    rw [List.length_map]
    exact case3_degree_le l t n ht ht1 hn u v x hu hv (hG_len x hx) G hG_nd hG_len
  exact sum_map_le_const_local G _ _ hbound

/-! ## Section 2: Case 3b l1-Norm Bound (Lemma 8b) -/

/-- Entrywise `l1` distance between two `Nat` lists of equal length. -/
def l1Norm (a b : List Nat) : Nat :=
  (List.zipWith (fun x y => if x ≤ y then y - x else x - y) a b).sum

private theorem l1Norm_symm : ∀ (a b : List Nat), l1Norm a b = l1Norm b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [l1Norm, List.zipWith_cons_cons, List.sum_cons]
    have ih := l1Norm_symm xs ys
    unfold l1Norm at ih
    rw [ih]
    by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ x <;> simp [h1, h2] <;> omega

private theorem l1Norm_triangle :
    ∀ (a b c : List Nat), a.length = b.length → b.length = c.length →
      l1Norm a c ≤ l1Norm a b + l1Norm b c
  | [], [], [], _, _ => by simp [l1Norm]
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [l1Norm, List.zipWith_cons_cons, List.sum_cons]
    have ih := l1Norm_triangle xs ys zs (by simpa using h1) (by simpa using h2)
    unfold l1Norm at ih
    split <;> split <;> split <;> omega
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | _, [], _ :: _, _, h2 => by simp at h2
  | _, _ :: _, [], _, h2 => by simp at h2

private theorem l1Norm_eq_sub_sum_of_ge :
    ∀ (a b : List Nat), a.length = b.length →
      (∀ k (hk1 : k < a.length) (hk2 : k < b.length), b[k]'hk2 ≤ a[k]'hk1) →
      l1Norm a b = (List.zipWith (· - ·) a b).sum
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hge => by
    simp only [l1Norm, List.zipWith_cons_cons, List.sum_cons]
    have hxy : y ≤ x := hge 0 (by simp) (by simp)
    have ih := l1Norm_eq_sub_sum_of_ge xs ys (by simpa using hlen) (fun k hk1 hk2 =>
      hge (k + 1) (by simpa using hk1) (by simpa using hk2))
    unfold l1Norm at ih
    rw [ih]
    by_cases h : x ≤ y <;> simp [h] <;> omega

/-- Every check-pattern length in a word satisfying `(C1)` is `< D1 n`. -/
theorem patternLength_lt_D1_of_C1 {q : Nat} (l t n : Nat) (u v x : Word q)
    (hC1 : SatisfiesC1 t n u v x) :
    ∀ len ∈ patternLengths l t (u ++ x ++ v), len < D1 n := by
  intro len hlen
  unfold patternLengths at hlen
  rcases List.mem_map.mp hlen with ⟨P, hP, rfl⟩
  have hP' : IsCheckPattern l t (u ++ x ++ v) P := (mem_checkPatterns_iff l t _ P).mp hP
  rcases hP' with ⟨hij, hjw, hp1, hpd0, _, hper, _, _, _⟩
  refine Classical.byContradiction fun hge => ?_
  have hD1_le : D1 n ≤ P.j - P.i := by
    unfold CheckPattern.len at hge; omega
  have hsub : HasPeriodicSubstring (u ++ x ++ v) P.p (D1 n) := by
    refine ⟨P.i, by omega, ?_⟩
    refine ⟨hp1, fun k hk => ?_⟩
    have hk' := hk; rw [slice_length _ _ _ (by omega)] at hk'
    have h1 : k + P.p < (slice (u ++ x ++ v) P.i P.j).length := by
      rw [slice_length _ _ _ hjw]; omega
    have hper_k := hper.2 k h1
    have hget1 : (slice (u ++ x ++ v) P.i (P.i + D1 n))[k]'(by rw [slice_length _ _ _ (by omega)]; omega) =
        (slice (u ++ x ++ v) P.i P.j)[k]'(by rw [slice_length _ _ _ hjw]; omega) := by
      simp [slice]
    have hget2 : (slice (u ++ x ++ v) P.i (P.i + D1 n))[k + P.p]'hk =
        (slice (u ++ x ++ v) P.i P.j)[k + P.p]'h1 := by
      simp [slice]
    rw [hget1, hget2]
    exact hper_k
  exact hC1 P.p hp1 hpd0 hsub

private theorem interval_len_le_of_pairwise_lt (L : List CheckPattern)
    (hpw : L.Pairwise (fun P1 P2 => P1.i < P2.i))
    (lo hi A B : Nat) (hhi : hi ≤ L.length)
    (hbd : ∀ m (hm : m < L.length), lo ≤ m → m < hi → A ≤ L[m].i ∧ L[m].i ≤ B) :
    hi - lo ≤ B - A + 1 := by
  by_cases hle : hi ≤ lo
  · omega
  · have hmono : ∀ a b (ha : a < L.length) (hb : b < L.length), a ≤ b →
        L[a].i + (b - a) ≤ L[b].i := by
      intro a b ha hb hab
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; omega
      | succ b ih =>
        by_cases heq : a = b + 1
        · subst heq; omega
        · have hlt : (L[b]'(by omega)).i < (L[b + 1]'hb).i :=
            List.pairwise_iff_getElem.mp hpw b (b + 1) (by omega) hb (by omega)
          have hih := ih (by omega) (by omega)
          omega
    have hlo_lt : lo < L.length := by omega
    have hhi1_lt : hi - 1 < L.length := by omega
    have h1 := hmono lo (hi - 1) hlo_lt hhi1_lt (by omega)
    have hbd_lo := hbd lo hlo_lt (by omega) (by omega)
    have hbd_hi := hbd (hi - 1) hhi1_lt (by omega) (by omega)
    omega

private theorem l1Norm_le_of_agree_outside (a b : List Nat) (M : Nat)
    (hlen : a.length = b.length)
    (ha : ∀ k (hk : k < a.length), a[k] ≤ M)
    (hb : ∀ k (hk : k < b.length), b[k] ≤ M)
    (mask : Nat → Bool)
    (hagree : ∀ k (hk1 : k < a.length) (hk2 : k < b.length), mask k = false → a[k]'hk1 = b[k]'hk2) :
    l1Norm a b ≤ ((List.range a.length).filter mask).length * M := by
  suffices ∀ (k : Nat) (a b : List Nat), a.length = b.length →
      (∀ j (hj : j < a.length), a[j] ≤ M) →
      (∀ j (hj : j < b.length), b[j] ≤ M) →
      (∀ j (hj1 : j < a.length) (hj2 : j < b.length), mask (k + j) = false → a[j]'hj1 = b[j]'hj2) →
      l1Norm a b ≤ ((List.range' k a.length).filter mask).length * M by
    simpa [List.range_eq_range'] using this 0 a b hlen ha hb (by simpa using hagree)
  intro k a b
  induction a generalizing k b with
  | nil =>
    intro hlen _ _ _
    cases b with
    | nil => simp [l1Norm]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro hlen ha' hb' hagree'
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [l1Norm, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
        List.range'_succ, List.filter_cons]
      have ih_res := ih (k + 1) ys (by simpa using hlen)
        (fun j hj => ha' (j + 1) (by simpa using hj))
        (fun j hj => hb' (j + 1) (by simpa using hj))
        (fun j hj1 hj2 hm => by
          have := hagree' (j + 1) (by simpa using hj1) (by simpa using hj2)
            (by rw [show k + (j + 1) = k + 1 + j by omega]; exact hm)
          simpa using this)
      unfold l1Norm at ih_res
      cases hmk : mask k
      · have hxy : x = y := by
          have := hagree' 0 (by simp) (by simp) (by simpa using hmk)
          simpa using this
        subst hxy
        simp only [Bool.false_eq_true, Nat.le_refl, ↓reduceIte, Nat.sub_self, Nat.zero_add]
        exact ih_res
      · simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hxM : x ≤ M := ha' 0 (by simp)
        have hyM : y ≤ M := hb' 0 (by simp)
        by_cases hxy : x ≤ y
        · simp only [hxy, ↓reduceIte]; omega
        · simp only [hxy, ↓reduceIte]; omega

private theorem prefix_diff_le_of_C2 {q : Nat} (l n : Nat) (z z_hat P1 U1 V1 S1 P2 U2 V2 S2 : Word q)
    (hz1 : z = P1 ++ U1 ++ S1) (hzh1 : z_hat = P1 ++ V1 ++ S1)
    (hz2 : z = P2 ++ U2 ++ S2) (hzh2 : z_hat = P2 ++ V2 ++ S2)
    (hne : z ≠ z_hat) (hPle : P1.length ≤ P2.length)
    (hU1 : U1.length ≤ 5 * l) (hV1 : V1.length ≤ 5 * l)
    (hC2 : ∀ s, 1 ≤ s → s ≤ 5 * l → ¬ HasPeriodicSubstring z s (D2 n)) :
    P2.length ≤ P1.length + 5 * l + D2 n := by
  have hagree_P2 : ∀ j (hj1 : j < z.length) (hj2 : j < z_hat.length), j < P2.length →
      z[j]'hj1 = z_hat[j]'hj2 := by
    intro j hj1 hj2 hj
    have h1 : z[j]'hj1 = P2[j]'hj := by
      simp [hz2, List.append_assoc, List.getElem_append_left hj]
    have h2 : z_hat[j]'hj2 = P2[j]'hj := by
      simp [hzh2, List.append_assoc, List.getElem_append_left hj]
    rw [h1, h2]
  by_cases hUV : U1.length = V1.length
  · have hne_UV : U1 ≠ V1 := by
      intro heq; apply hne; rw [hz1, hzh1, heq]
    have hex : ∃ j, ∃ hj1 : j < U1.length, ∃ hj2 : j < V1.length, U1[j]'hj1 ≠ V1[j]'hj2 := by
      refine Classical.byContradiction fun hall => ?_
      apply hne_UV
      apply List.ext_getElem hUV
      intro j hj1 hj2
      refine Classical.byContradiction fun hneq => ?_
      exact hall ⟨j, hj1, hj2, hneq⟩
    rcases hex with ⟨j, hj1, hj2, hneq⟩
    refine Classical.byContradiction fun hgt => ?_
    have hlt_P2 : P1.length + j < P2.length := by omega
    have h1 : z[P1.length + j]'(by rw [hz1]; simp; omega) = U1[j]'hj1 := by
      simp only [hz1, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      congr 1; omega
    have h2 : z_hat[P1.length + j]'(by rw [hzh1]; simp; omega) = V1[j]'hj2 := by
      simp only [hzh1, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      congr 1; omega
    have heq := hagree_P2 (P1.length + j) (by rw [hz1]; simp; omega) (by rw [hzh1]; simp; omega) hlt_P2
    rw [h1, h2] at heq
    exact hneq heq
  · by_cases hlt : U1.length < V1.length
    · let s := V1.length - U1.length
      have hs1 : 1 ≤ s := by omega
      have hs5 : s ≤ 5 * l := by omega
      refine Classical.byContradiction fun hgt => ?_
      have hsub : HasPeriodicSubstring z s (D2 n) := by
        refine ⟨P1.length + U1.length, by rw [hz2]; simp; omega, ?_⟩
        refine ⟨hs1, fun k hk => ?_⟩
        have hlen_z : P1.length + U1.length + D2 n ≤ z.length := by rw [hz2]; simp; omega
        rw [slice_length _ _ _ hlen_z] at hk
        have hk_lt : k + s < D2 n := by omega
        have hj_lt_P2 : P1.length + U1.length + k + s < P2.length := by omega
        have hj1_z : P1.length + U1.length + k < z.length := by omega
        have hj2_z : P1.length + U1.length + k + s < z.length := by omega
        have hj2_zh : P1.length + U1.length + k + s < z_hat.length := by
          rw [hzh2]; simp; omega
        have hlhs : (slice z (P1.length + U1.length) (P1.length + U1.length + D2 n))[k]'(by
            rw [slice_length _ _ _ hlen_z]; omega) = z[P1.length + U1.length + k]'hj1_z := by
          simp [slice]
        have hrhs : (slice z (P1.length + U1.length) (P1.length + U1.length + D2 n))[k + s]'(by
            rw [slice_length _ _ _ hlen_z]; omega) = z[P1.length + U1.length + k + s]'hj2_z := by
          simp [slice, Nat.add_assoc]
        rw [hlhs, hrhs, hagree_P2 (P1.length + U1.length + k + s) hj2_z hj2_zh hj_lt_P2]
        have hS1_len : k < S1.length := by
          have : z.length = P1.length + U1.length + S1.length := by rw [hz1]; simp [Nat.add_assoc]
          omega
        have h_z : z[P1.length + U1.length + k]'hj1_z = S1[k]'hS1_len := by
          simp only [hz1]
          rw [List.getElem_append_right (by simp)]
          congr 1; simp
        have h_zh : z_hat[P1.length + U1.length + k + s]'hj2_zh = S1[k]'hS1_len := by
          simp only [hzh1]
          rw [List.getElem_append_right (by simp; omega)]
          congr 1; simp; omega
        rw [h_z, h_zh]
      exact hC2 s hs1 hs5 hsub
    · let s := U1.length - V1.length
      have hs1 : 1 ≤ s := by omega
      have hs5 : s ≤ 5 * l := by omega
      refine Classical.byContradiction fun hgt => ?_
      have hsub : HasPeriodicSubstring z s (D2 n) := by
        refine ⟨P1.length + V1.length, by rw [hz2]; simp; omega, ?_⟩
        refine ⟨hs1, fun k hk => ?_⟩
        have hlen_z : P1.length + V1.length + D2 n ≤ z.length := by rw [hz2]; simp; omega
        rw [slice_length _ _ _ hlen_z] at hk
        have hk_lt : k + s < D2 n := by omega
        have hj_lt_P2 : P1.length + V1.length + k < P2.length := by omega
        have hj1_z : P1.length + V1.length + k < z.length := by omega
        have hj2_z : P1.length + V1.length + k + s < z.length := by omega
        have hj1_zh : P1.length + V1.length + k < z_hat.length := by
          rw [hzh2]; simp; omega
        have hlhs : (slice z (P1.length + V1.length) (P1.length + V1.length + D2 n))[k]'(by
            rw [slice_length _ _ _ hlen_z]; omega) = z[P1.length + V1.length + k]'hj1_z := by
          simp [slice]
        have hrhs : (slice z (P1.length + V1.length) (P1.length + V1.length + D2 n))[k + s]'(by
            rw [slice_length _ _ _ hlen_z]; omega) = z[P1.length + V1.length + k + s]'hj2_z := by
          simp [slice, Nat.add_assoc]
        rw [hlhs, hrhs, hagree_P2 (P1.length + V1.length + k) hj1_z hj1_zh hj_lt_P2]
        have hS1_len : k < S1.length := by
          have : z_hat.length = P1.length + V1.length + S1.length := by rw [hzh1]; simp [Nat.add_assoc]
          omega
        have h_zh : z_hat[P1.length + V1.length + k]'hj1_zh = S1[k]'hS1_len := by
          simp only [hzh1]
          rw [List.getElem_append_right (by simp)]
          congr 1; simp
        have h_z : z[P1.length + V1.length + k + s]'hj2_z = S1[k]'hS1_len := by
          simp only [hz1]
          rw [List.getElem_append_right (by simp; omega)]
          congr 1; simp; omega
        rw [h_zh, h_z]
      exact hC2 s hs1 hs5 hsub

/-- **Lemma 8b (Case 3b `l1`-norm bound)**. -/
theorem case3b_l1Norm_le {q : Nat} (l t n : Nat) (ht : t + 2 ≤ l)
    (u v x y : Word q) (hu : u.length = l) (hv : v.length = l)
    (hx : IsGoodWord l t n u v x) (hy : IsGoodWord l t n u v y)
    (hcase : IsCase3Pair l t u v x y)
    (hcol : collapse l t (u ++ x ++ v) = collapse l t (u ++ y ++ v)) :
    l1Norm (patternLengths l t (u ++ x ++ v)) (patternLengths l t (u ++ y ++ v)) ≤
      2 * t + (D2 n + 10 * l + 2) * D1 n := by
  rcases hcase with ⟨_, R', hchx, hchy, hbadx, hbady⟩
  rcases hasBad_implies_good_then_bad l t ht u v x hu hv R' hchx hbadx with
    ⟨wx', ax, mx, dx, sx, hgx, hdx_le, _, _, _, hax_le, _, hshort_x, hdrop_x⟩
  rcases hasBad_implies_good_then_bad l t ht u v y hu hv R' hchy hbady with
    ⟨wy', ay, my, dy, sy, hgy, hdy_le, _, _, _, hay_le, _, hshort_y, hdrop_y⟩
  have hinvx := good_trajectory_invariance l t ht hgx
  have hinvy := good_trajectory_invariance l t ht hgy
  let wx := u ++ x ++ v
  let wy := u ++ y ++ v
  let w_hat := bridgedReconstruct l u v R'
  let z := collapse l t wx
  have hz_wx' : collapse l t wx' = z := hinvx.1.symm
  have hz_wy' : collapse l t wy' = z := by rw [← hinvy.1, ← hcol]
  have hlen_x : (patternLengths l t wx).length = (patternLengths l t wx').length := hinvx.2.2.1
  have hlen_y : (patternLengths l t wy).length = (patternLengths l t wy').length := hinvy.2.2.1
  have hlen_xy' : (patternLengths l t wx').length = (patternLengths l t wy').length := by
    rw [← patternLengths_collapse_length l t wx' ht, hz_wx', ← hz_wy',
      patternLengths_collapse_length l t wy' ht]
  have hwhat_le_wx' : w_hat.length ≤ wx'.length := by
    dsimp only [w_hat]; rw [← hshort_x, shortenAt_length _ _ _ (by omega) (by omega)]; omega
  have hwhat_le_wy' : w_hat.length ≤ wy'.length := by
    dsimp only [w_hat]; rw [← hshort_y, shortenAt_length _ _ _ (by omega) (by omega)]; omega
  have hwx_ge_wx' : wx'.length ≤ wx.length := hinvx.2.2.2.2.1
  have hwy_ge_wy' : wy'.length ≤ wy.length := hinvy.2.2.2.2.1
  have hl1_x : l1Norm (patternLengths l t wx) (patternLengths l t wx') ≤ t := by
    rw [l1Norm_eq_sub_sum_of_ge _ _ hlen_x hinvx.2.2.2.2.2.1, hinvx.2.2.2.2.2.2]
    change (u ++ x ++ v).length - wx'.length ≤ t; dsimp only [wx, w_hat] at hwx_ge_wx' hwhat_le_wx'; omega
  have hl1_y : l1Norm (patternLengths l t wy) (patternLengths l t wy') ≤ t := by
    rw [l1Norm_eq_sub_sum_of_ge _ _ hlen_y hinvy.2.2.2.2.2.1, hinvy.2.2.2.2.2.2]
    change (u ++ y ++ v).length - wy'.length ≤ t; dsimp only [wy, w_hat] at hwy_ge_wy' hwhat_le_wy'; omega
  suffices hmid : l1Norm (patternLengths l t wx') (patternLengths l t wy') ≤
      (D2 n + 10 * l + 2) * D1 n by
    have ht1 := l1Norm_triangle (patternLengths l t wx) (patternLengths l t wx')
      (patternLengths l t wy') hlen_x hlen_xy'
    have ht2 := l1Norm_triangle (patternLengths l t wx) (patternLengths l t wy')
      (patternLengths l t wy) (by omega) hlen_y.symm
    rw [l1Norm_symm (patternLengths l t wy') (patternLengths l t wy)] at ht2
    change l1Norm (patternLengths l t wx) (patternLengths l t wy) ≤ 2 * t + (D2 n + 10 * l + 2) * D1 n
    omega
  have hLx'_bd : ∀ k (hk : k < (patternLengths l t wx').length),
      (patternLengths l t wx')[k]'hk ≤ D1 n := by
    intro k hk
    have hk_wx : k < (patternLengths l t wx).length := by omega
    have hle := hinvx.2.2.2.2.2.1 k hk_wx hk
    have hlt := patternLength_lt_D1_of_C1 l t n u v x hx.2.1 _ (List.getElem_mem hk_wx)
    dsimp only [wx] at hle hlt; omega
  have hLy'_bd : ∀ k (hk : k < (patternLengths l t wy').length),
      (patternLengths l t wy')[k]'hk ≤ D1 n := by
    intro k hk
    have hk_wy : k < (patternLengths l t wy).length := by omega
    have hle := hinvy.2.2.2.2.2.1 k hk_wy hk
    have hlt := patternLength_lt_D1_of_C1 l t n u v y hy.2.1 _ (List.getElem_mem hk_wy)
    dsimp only [wy] at hle hlt; omega
  rcases bad_burst_localized_collapse_ext l t wx' ht ax dx hdx_le (by omega) with
    ⟨Px, Ux, Vx, Sx, kPx, kM1x, kM2x, kSx, hz_x, hzh_x, hUx, hVx, hLpx, hLhx, hpref_x, hsuf_x,
      hcp_px, hcp_mx, hcp_sx⟩
  rcases bad_burst_localized_collapse_ext l t wy' ht ay dy hdy_le (by omega) with
    ⟨Py, Uy, Vy, Sy, kPy, kM1y, kM2y, kSy, hz_y, hzh_y, hUy, hVy, hLpy, hLhy, hpref_y, hsuf_y,
      hcp_py, hcp_my, hcp_sy⟩
  have hshort_x' : shortenAt wx' ax (ax + dx) = w_hat := hshort_x
  have hshort_y' : shortenAt wy' ay (ay + dy) = w_hat := hshort_y
  rw [hshort_x'] at hzh_x hLhx hpref_x hsuf_x
  rw [hshort_y'] at hzh_y hLhy hpref_y hsuf_y
  rw [hz_wx'] at hz_x hcp_px hcp_mx hcp_sx
  rw [hz_wy'] at hz_y hcp_py hcp_my hcp_sy
  let z_hat := collapse l t w_hat
  let cp := checkPatterns l t z
  have hcp_len : cp.length = (patternLengths l t wx').length := by
    have h1 := patternLengths_collapse_length l t wx' ht
    rw [hz_wx'] at h1
    simpa [cp, patternLengths] using h1
  have hcp_pw : cp.Pairwise (fun P1 P2 => P1.i < P2.i) := checkPatterns_pairwise_lt l t z ht
  by_cases hzeq : z = z_hat
  · have hlen_hat : (patternLengths l t w_hat).length = (patternLengths l t wx').length := by
      dsimp only [z_hat] at hzeq; rw [← patternLengths_collapse_length l t w_hat ht, ← hzeq, ← hz_wx',
        patternLengths_collapse_length l t wx' ht]
    have hm12x : kM1x = kM2x := by omega
    have hm12y : kM1y = kM2y := by omega
    let mask : Nat → Bool := fun k =>
      (decide (kPx ≤ k) && decide (k < kPx + kM1x)) ||
      (decide (kPy ≤ k) && decide (k < kPy + kM1y))
    have hagree : ∀ k (hk1 : k < (patternLengths l t wx').length)
        (hk2 : k < (patternLengths l t wy').length), mask k = false →
        (patternLengths l t wx')[k]'hk1 = (patternLengths l t wy')[k]'hk2 := by
      intro k hk1 hk2 hmk
      simp only [mask, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hmk
      have h1 : (patternLengths l t wx')[k]'hk1 = (patternLengths l t w_hat)[k]'(by omega) := by
        by_cases hlt : k < kPx
        · have := congrArg (fun L => L[k]?) hpref_x
          simp only [List.getElem?_take, hlt, ↓reduceIte, List.getElem?_eq_getElem hk1,
            List.getElem?_eq_getElem (by omega : k < (patternLengths l t w_hat).length),
            Option.some.injEq] at this
          exact this
        · have hge : kPx + kM1x ≤ k := by omega
          have := congrArg (fun L => L[k - (kPx + kM1x)]?) hsuf_x
          simp only [List.getElem?_drop, hm12x] at this
          rw [show kPx + kM2x + (k - (kPx + kM2x)) = k by omega,
            List.getElem?_eq_getElem hk1,
            List.getElem?_eq_getElem (by omega : k < (patternLengths l t w_hat).length),
            Option.some.injEq] at this
          exact this
      have h2 : (patternLengths l t wy')[k]'hk2 = (patternLengths l t w_hat)[k]'(by omega) := by
        by_cases hlt : k < kPy
        · have := congrArg (fun L => L[k]?) hpref_y
          simp only [List.getElem?_take, hlt, ↓reduceIte, List.getElem?_eq_getElem hk2,
            List.getElem?_eq_getElem (by omega : k < (patternLengths l t w_hat).length),
            Option.some.injEq] at this
          exact this
        · have hge : kPy + kM1y ≤ k := by omega
          have := congrArg (fun L => L[k - (kPy + kM1y)]?) hsuf_y
          simp only [List.getElem?_drop, hm12y] at this
          rw [show kPy + kM2y + (k - (kPy + kM2y)) = k by omega,
            List.getElem?_eq_getElem hk2,
            List.getElem?_eq_getElem (by omega : k < (patternLengths l t w_hat).length),
            Option.some.injEq] at this
          exact this
      rw [h1, h2]
    have hl1 := l1Norm_le_of_agree_outside _ _ (D1 n) hlen_xy' hLx'_bd hLy'_bd mask hagree
    have hkx_bd : kM1x ≤ 5 * l + 1 := by
      have h := interval_len_le_of_pairwise_lt cp hcp_pw kPx (kPx + kM1x) Px.length
        (Px.length + Ux.length) (by omega) hcp_mx
      omega
    have hky_bd : kM1y ≤ 5 * l + 1 := by
      have h := interval_len_le_of_pairwise_lt cp hcp_pw kPy (kPy + kM1y) Py.length
        (Py.length + Uy.length) (by omega) hcp_my
      omega
    have hmask_cnt : ((List.range (patternLengths l t wx').length).filter mask).length ≤
        kM1x + kM1y := by
      have hsub_len : ((List.range (patternLengths l t wx').length).filter mask).length ≤
          ((List.range' kPx kM1x) ++ (List.range' kPy kM1y)).length := by
        apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
        intro k hk
        simp only [List.mem_filter, List.mem_range, mask, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hk
        simp only [List.mem_append, List.mem_range'_1]
        omega
      simpa using hsub_len
    calc
      l1Norm (patternLengths l t wx') (patternLengths l t wy')
        ≤ ((List.range (patternLengths l t wx').length).filter mask).length * D1 n := hl1
      _ ≤ (D2 n + 10 * l + 2) * D1 n := Nat.mul_le_mul_right _ (by omega)
  · have hPdiff : (if Px.length ≤ Py.length then Py.length - Px.length else Px.length - Py.length) ≤
        5 * l + D2 n := by
      by_cases hle : Px.length ≤ Py.length
      · simp only [hle, ↓reduceIte]
        have h := prefix_diff_le_of_C2 l n z z_hat Px Ux Vx Sx Py Uy Vy Sy
          hz_x hzh_x hz_y hzh_y hzeq hle hUx hVx hx.2.2
        omega
      · simp only [hle, ↓reduceIte]
        have h := prefix_diff_le_of_C2 l n z z_hat Py Uy Vy Sy Px Ux Vx Sx
          hz_y hzh_y hz_x hzh_x hzeq (by omega) hUy hVy hx.2.2
        omega
    let lo := min kPx kPy
    let hi := max (kPx + kM1x) (kPy + kM1y)
    let mask : Nat → Bool := fun k => decide (lo ≤ k) && decide (k < hi)
    have hagree : ∀ k (hk1 : k < (patternLengths l t wx').length)
        (hk2 : k < (patternLengths l t wy').length), mask k = false →
        (patternLengths l t wx')[k]'hk1 = (patternLengths l t wy')[k]'hk2 := by
      intro k hk1 hk2 hmk
      simp only [mask, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hmk
      by_cases hlt : k < lo
      · have hlt_x : k < kPx := by omega
        have hlt_y : k < kPy := by omega
        have h1 := congrArg (fun L => L[k]?) hpref_x
        have h2 := congrArg (fun L => L[k]?) hpref_y
        simp only [List.getElem?_take, hlt_x, hlt_y, ↓reduceIte,
          List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at h1 h2
        have h12 : some ((patternLengths l t wx')[k]'hk1) =
            some ((patternLengths l t wy')[k]'hk2) := h1.trans h2.symm
        exact Option.some.inj h12
      · have hge : hi ≤ k := by omega
        have hge_x : kPx + kM1x ≤ k := by omega
        have hge_y : kPy + kM1y ≤ k := by omega
        have h1 := congrArg (fun L => L[k - (kPx + kM1x)]?) hsuf_x
        have h2 := congrArg (fun L => L[k - (kPy + kM1y)]?) hsuf_y
        simp only [List.getElem?_drop] at h1 h2
        rw [show kPx + kM1x + (k - (kPx + kM1x)) = k by omega,
          List.getElem?_eq_getElem hk1] at h1
        rw [show kPy + kM1y + (k - (kPy + kM1y)) = k by omega,
          List.getElem?_eq_getElem hk2] at h2
        have hidx_eq : kPx + kM2x + (k - (kPx + kM1x)) = kPy + kM2y + (k - (kPy + kM1y)) := by
          omega
        rw [hidx_eq] at h1
        have h12 : some ((patternLengths l t wx')[k]'hk1) =
            some ((patternLengths l t wy')[k]'hk2) := h1.trans h2.symm
        exact Option.some.inj h12
    have hl1 := l1Norm_le_of_agree_outside _ _ (D1 n) hlen_xy' hLx'_bd hLy'_bd mask hagree
    have hhi_lo : hi - lo ≤ D2 n + 10 * l + 1 := by
      have h := interval_len_le_of_pairwise_lt cp hcp_pw lo hi
        (min Px.length Py.length) (max (Px.length + Ux.length) (Py.length + Uy.length))
        (by omega) (by
          intro m hm hlo_m hm_hi
          constructor
          · by_cases hmx : kPx ≤ m
            · by_cases h2 : m < kPx + kM1x
              · have := (hcp_mx m hm hmx h2).1; dsimp only [cp]; omega
              · have := hcp_sx m hm (by omega); dsimp only [cp]; omega
            · have hmy : kPy ≤ m := by omega
              by_cases h2 : m < kPy + kM1y
              · have := (hcp_my m hm hmy h2).1; dsimp only [cp]; omega
              · have := hcp_sy m hm (by omega); dsimp only [cp]; omega
          · by_cases hmx : m < kPx + kM1x
            · by_cases h1 : m < kPx
              · have := hcp_px m hm h1; dsimp only [cp]; omega
              · have := (hcp_mx m hm (by omega) hmx).2; dsimp only [cp]; omega
            · have hmy : m < kPy + kM1y := by omega
              by_cases h1 : m < kPy
              · have := hcp_py m hm h1; dsimp only [cp]; omega
              · have := (hcp_my m hm (by omega) hmy).2; dsimp only [cp]; omega)
      by_cases hle : Px.length ≤ Py.length <;> simp [hle] at hPdiff <;> omega
    have hmask_cnt : ((List.range (patternLengths l t wx').length).filter mask).length ≤
        hi - lo := by
      have hsub_len : ((List.range (patternLengths l t wx').length).filter mask).length ≤
          (List.range' lo (hi - lo)).length := by
        apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
        intro k hk
        simp only [List.mem_filter, List.mem_range, mask, Bool.and_eq_true,
          decide_eq_true_eq] at hk
        simp only [List.mem_range'_1]
        omega
      simpa using hsub_len
    calc
      l1Norm (patternLengths l t wx') (patternLengths l t wy')
        ≤ ((List.range (patternLengths l t wx').length).filter mask).length * D1 n := hl1
      _ ≤ (D2 n + 10 * l + 2) * D1 n := Nat.mul_le_mul_right _ (by omega)

end LRead
