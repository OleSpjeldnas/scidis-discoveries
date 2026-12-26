import BWTEditBound.Reduction

/-!
# Section 4: The separation property

- **Lemma 4** (`separation_bound`): Given `ℒ ⊆ S.dom` whose `s_d` are all prefixes of one
  infinite word `Y`, and `H ≥ 1`, keeping only small (`d ≤ H`) and large (`d ≥ 4H`) lengths
  in key order produces at most 8 neighbour changes between small and large.
- **Filtering remark** (`separation_filter_mem`): If `d, e` are adjacent in `sortByKey ℳ`
  with `{d, e} ⊆ ℒ ⊆ ℳ`, `d ≤ H`, `e ≥ 4H`, then `(d, e)` is one of the changes for `(ℒ, H)`.
-/

namespace BWTEditBound

section BoolSwitches

/-- Count of maximal `true`-runs in a `List Bool`. -/
def trueRuns : List Bool → ℕ
  | [] => 0
  | [b] => if b then 1 else 0
  | a :: b :: t => (if a && !b then 1 else 0) + trueRuns (b :: t)

/-- Count of `Bool` switches in `l` is at most `2 * trueRuns l`. -/
lemma numSwitches_bool_le_two_trueRuns_aux : ∀ l : List Bool,
    numSwitches l ≤ 2 * trueRuns l ∧ (l.head? = some true → numSwitches l ≤ 2 * trueRuns l - 1)
  | [] => by simp [numSwitches, trueRuns]
  | [false] => by simp [numSwitches, trueRuns]
  | [true] => by simp [numSwitches, trueRuns]
  | false :: false :: t => by
    have ih := (numSwitches_bool_le_two_trueRuns_aux (false :: t)).1
    simp [numSwitches, trueRuns] at ih ⊢; omega
  | false :: true :: t => by
    have ih := (numSwitches_bool_le_two_trueRuns_aux (true :: t)).2 rfl
    have htr : ∀ u : List Bool, 1 ≤ trueRuns (true :: u) := by
      intro u; induction u with
      | nil => simp [trueRuns]
      | cons c rest ihr => cases c with
        | false => simp [trueRuns]
        | true => simpa [trueRuns] using ihr
    have htr_t := htr t; simp [numSwitches, trueRuns] at ih ⊢; omega
  | true :: false :: t => by
    have ih := (numSwitches_bool_le_two_trueRuns_aux (false :: t)).1
    simp [numSwitches, trueRuns] at ih ⊢; omega
  | true :: true :: t => by
    have ih := (numSwitches_bool_le_two_trueRuns_aux (true :: t)).2 rfl
    simp [numSwitches, trueRuns] at ih ⊢; omega

lemma numSwitches_bool_le_two_trueRuns (l : List Bool) : numSwitches l ≤ 2 * trueRuns l :=
  (numSwitches_bool_le_two_trueRuns_aux l).1

/-- If `l` is a list of `Bool`... -/
lemma numSwitches_le_two_mul_of_color {α : Type*} (isS : α → Bool) (k : ℕ)
    (l : List α) (col : α → Fin k)
    (hsep : ∀ i j m (hi : i < l.length) (hj : j < l.length) (hm : m < l.length),
      i < j → j < m → isS l[i] = true → isS l[j] = false → isS l[m] = true →
      col l[i] ≠ col l[m]) :
    numSwitches (l.map isS) ≤ 2 * k := by
  have htr : trueRuns (l.map isS) ≤ k := by
    -- Each true-run has a representative index where `true` ends (either last or followed by `false`).
    let ends : Finset ℕ := (Finset.range l.length).filter (fun i =>
      if h : i < l.length then
        isS l[i] = true ∧ (if h2 : i + 1 < l.length then isS l[i + 1] = false else True)
      else False)
    have hcard_eq : trueRuns (l.map isS) = ends.card := by
      have aux : ∀ (l' : List α),
          trueRuns (l'.map isS) = ((Finset.range l'.length).filter (fun i =>
            if h : i < l'.length then
              isS l'[i] = true ∧ (if h2 : i + 1 < l'.length then isS l'[i + 1] = false else True)
            else False)).card := by
        intro l'
        induction l' with
        | nil => simp [trueRuns]
        | cons a t ih =>
          cases t with
          | nil =>
            cases hb : isS a <;> simp [trueRuns, hb]
          | cons b rest =>
            let sTail := (Finset.range (b :: rest).length).filter (fun i =>
              if h : i < (b :: rest).length then
                isS (b :: rest)[i] = true ∧ (if h2 : i + 1 < (b :: rest).length then isS (b :: rest)[i + 1] = false else True)
              else False)
            have hshift : (Finset.range (a :: b :: rest).length).filter (fun i =>
                if h : i < (a :: b :: rest).length then
                  isS (a :: b :: rest)[i] = true ∧ (if h2 : i + 1 < (a :: b :: rest).length then isS (a :: b :: rest)[i + 1] = false else True)
                else False) =
                (if isS a = true ∧ isS b = false then {0} else ∅) ∪ sTail.image (· + 1) := by
              ext i
              cases i with
              | zero =>
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
                  Nat.add_eq_zero_iff, one_ne_zero, and_false, exists_false, or_false]
                by_cases hcond : isS a = true ∧ isS b = false <;> simp [hcond]
              | succ j =>
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image, sTail]
                constructor
                · intro ⟨hj, hc⟩
                  right; refine ⟨j, ?_, rfl⟩
                  have hj' : j < (b :: rest).length := by simp at hj ⊢; omega
                  refine ⟨hj', ?_⟩
                  have hlt : j + 1 < (a :: b :: rest).length := hj
                  rw [dite_eq_left hlt] at hc
                  rw [dite_eq_left hj']
                  refine ⟨hc.1, ?_⟩
                  by_cases h2 : j + 1 < (b :: rest).length
                  · have h2' : j + 2 < (a :: b :: rest).length := by simp at h2 ⊢; omega
                    have := hc.2
                    rw [dite_eq_left h2'] at this
                    rw [dite_eq_left h2]; exact this
                  · rw [dite_eq_right h2]; trivial
                · rintro (h0 | ⟨j', hj', heq⟩)
                  · split_ifs at h0 <;> simp at h0
                  · have hjj : j = j' := by omega
                    subst hjj
                    have hlt : j + 1 < (a :: b :: rest).length := by simp at hj' ⊢; omega
                    refine ⟨hlt, ?_⟩
                    rw [dite_eq_left hlt]
                    have hc := hj'.2
                    rw [dite_eq_left hj'.1] at hc
                    refine ⟨hc.1, ?_⟩
                    by_cases h2 : j + 1 < (b :: rest).length
                    · have h2' : j + 2 < (a :: b :: rest).length := by simp at h2 ⊢; omega
                      have := hc.2; rw [dite_eq_left h2] at this
                      rw [dite_eq_left h2']; exact this
                    · have h2' : ¬ j + 2 < (a :: b :: rest).length := by simp at h2 ⊢; omega
                      rw [dite_eq_right h2']; trivial
            rw [hshift, Finset.card_union_of_disjoint]
            · rw [Finset.card_image_of_injective _ (fun _ _ h => by omega)]
              have := ih
              simp only [List.map_cons, trueRuns] at this ⊢
              by_cases hcond : isS a = true ∧ isS b = false
              · rcases hcond with ⟨ha, hb⟩; simp [ha, hb, sTail] at this ⊢; omega
              · cases ha : isS a <;> cases hb : isS b <;> simp_all [sTail]
            · rw [Finset.disjoint_left]
              intro x hx hy
              simp only [Finset.mem_image] at hy
              rcases hy with ⟨j, _, rfl⟩
              split_ifs at hx <;> simp at hx
      exact aux l
    rw [hcard_eq]
    by_cases hk0 : k = 0
    · subst hk0
      have : ends = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hi' : i < l.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact (col l[i]).elim0
      simp [this]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    let f : ℕ → Fin k := fun i => if h : i < l.length then col l[i] else ⟨0, hkpos⟩
    have hinj : Set.InjOn f (ends : Set ℕ) := by
      -- handle k = 0 separately
      intro i hi j hj heq
      by_contra hne
      have hi' : i < l.length := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hj' : j < l.length := (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have hci := (Finset.mem_filter.mp hi).2; rw [dite_eq_left hi'] at hci
      have hcj := (Finset.mem_filter.mp hj).2; rw [dite_eq_left hj'] at hcj
      have hceq : col l[i] = col l[j] := by
        simpa [f, dite_eq_left hi', dite_eq_left hj'] using heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnext : i + 1 < l.length := by omega
        have hfalse : isS l[i + 1] = false := by
          have := hci.2; rw [dite_eq_left hnext] at this; exact this
        have hcol_ne : col l[i] ≠ col l[j] := by
          by_cases heq1 : i + 1 = j
          · have hfg : isS l[i + 1] = isS l[j] := by subst heq1; rfl
            rw [hfg, hcj.1] at hfalse; cases hfalse
          · exact hsep i (i + 1) j hi' hnext hj' (by omega) (by omega) hci.1 hfalse hcj.1
        exact hcol_ne hceq
      · have hnext : j + 1 < l.length := by omega
        have hfalse : isS l[j + 1] = false := by
          have := hcj.2; rw [dite_eq_left hnext] at this; exact this
        have hcol_ne : col l[j] ≠ col l[i] := by
          by_cases heq1 : j + 1 = i
          · have hfg : isS l[j + 1] = isS l[i] := by subst heq1; rfl
            rw [hfg, hci.1] at hfalse; cases hfalse
          · exact hsep j (j + 1) i hj' hnext hi' (by omega) (by omega) hcj.1 hfalse hci.1
        exact hcol_ne hceq.symm
    have hcard_le : (ends.image f).card ≤ Fintype.card (Fin k) := Finset.card_le_univ _
    rw [Finset.card_image_of_injOn hinj, Fintype.card_fin] at hcard_le
    exact hcard_le
  exact le_trans (numSwitches_bool_le_two_trueRuns _) (Nat.mul_le_mul_left 2 htr)

lemma numSwitches_const {α : Type*} [DecidableEq α] (c : α) :
    ∀ (l : List α), (∀ x ∈ l, x = c) → numSwitches l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, h => by
    have ha : a = c := h a (by simp)
    have hb : b = c := h b (by simp)
    have ht : ∀ x ∈ b :: t, x = c := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := numSwitches_const c (b :: t) ht
    rw [hb] at this
    simp [numSwitches, ha, hb, this]

end BoolSwitches

namespace Setup

variable {α : Type*} [LinearOrder α] (S : Setup α)

/-- Small lengths for parameter `H`. -/
def isSmall (H d : ℕ) : Prop := d ≤ H

/-- Large lengths for parameter `H`. -/
def isLarge (H d : ℕ) : Prop := 4 * H ≤ d

/-- Lengths kept in Lemma 4: small or large. -/
def keepSL (H d : ℕ) : Prop := isSmall H d ∨ isLarge H d

instance (H d : ℕ) : Decidable (isSmall H d) := inferInstanceAs (Decidable (d ≤ H))
instance (H d : ℕ) : Decidable (isLarge H d) := inferInstanceAs (Decidable (4 * H ≤ d))
instance (H d : ℕ) : Decidable (keepSL H d) := inferInstanceAs (Decidable (d ≤ H ∨ 4 * H ≤ d))

/-- A pair `(d, e)` is a small↔large change for parameter `H`. -/
def isSLChange (H : ℕ) (p : ℕ × ℕ) : Prop :=
  (isSmall H p.1 ∧ isLarge H p.2) ∨ (isLarge H p.1 ∧ isSmall H p.2)

instance (H : ℕ) (p : ℕ × ℕ) : Decidable (isSLChange H p) :=
  inferInstanceAs (Decidable ((isSmall H p.1 ∧ isLarge H p.2) ∨ (isLarge H p.1 ∧ isSmall H p.2)))

/-- The finset of adjacent small↔large changes in `S.sortByKey (ℒ.filter (keepSL H))`. -/
noncomputable def slChanges (H : ℕ) (ℒ : Finset ℕ) : Finset (ℕ × ℕ) :=
  (adjPairs (S.sortByKey (ℒ.filter (keepSL H)))).toFinset.filter (isSLChange H)

/-- Filtering remark for Lemma 4: if `d, e` are adjacent in `S.sortByKey ℳ`,
    `{d, e} ⊆ ℒ ⊆ ℳ`, `d ≤ H`, `e ≥ 4H`, then `(d, e) ∈ S.slChanges H ℒ`. -/
lemma separation_filter_mem {H : ℕ} {ℒ ℳ : Finset ℕ} {d e : ℕ}
    (hadj : (d, e) ∈ adjPairs (S.sortByKey ℳ))
    (hsub : ℒ ⊆ ℳ) (hd : d ∈ ℒ) (he : e ∈ ℒ)
    (hdS : isSmall H d) (heL : isLarge H e) :
    (d, e) ∈ S.slChanges H ℒ := by
  have hkeep : ∀ x ∈ ℒ, keepSL H x = true ↔ x ∈ ℒ.filter (keepSL H) := by
    intro x hx; simp [hx]
  have hfilt : S.sortByKey (ℒ.filter (keepSL H)) =
      (S.sortByKey ℳ).filter (fun x => decide (x ∈ ℒ ∧ keepSL H x)) := by
    rw [S.sortByKey_filter ℳ (fun x => x ∈ ℒ ∧ keepSL H x)]
    congr 1; ext x; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, hk⟩ => ⟨hsub hx, hx, hk⟩, fun ⟨_, hx, hk⟩ => ⟨hx, hk⟩⟩
  rw [slChanges, Finset.mem_filter, List.mem_toFinset]
  refine ⟨?_, Or.inl ⟨hdS, heL⟩⟩
  rw [hfilt]
  exact adjPairs_filter_of_mem (fun x => decide (x ∈ ℒ ∧ keepSL H x)) hadj
    (by simp [hd, keepSL, hdS]) (by simp [he, keepSL, heL])

/-- Helper: comparing two `ωWord`s that agree on `[0, idx)` and differ at `idx`. -/
private lemma ωWord_lt_of_diff {w₁ w₂ : ωWord α} {idx : ℕ}
    (hpre : ∀ i < idx, w₁.fn i = w₂.fn i) (hlt : w₁.fn idx < w₂.fn idx) :
    w₁ < w₂ :=
  ⟨idx, hpre, hlt⟩

/-- Helper: if `w₁` and `ρ` first differ at `i₁` (with `w₁ i₁ < ρ i₁`), and `w₂` and `ρ`
    agree on `[0, i₂)` with `i₁ < i₂`, then `w₁ < w₂`. -/
private lemma ωWord_lt_of_earlier_lt {w₁ w₂ ρ : ωWord α} {i₁ i₂ : ℕ}
    (h1_pre : ∀ j < i₁, w₁.fn j = ρ.fn j) (h1_lt : w₁.fn i₁ < ρ.fn i₁)
    (h2_pre : ∀ j < i₂, w₂.fn j = ρ.fn j) (hi : i₁ < i₂) :
    w₁ < w₂ :=
  ⟨i₁, fun j hj => (h1_pre j hj).trans (h2_pre j (lt_trans hj hi)).symm,
    by rw [h2_pre i₁ hi]; exact h1_lt⟩

/-- Helper: symmetric version when `ρ i₁ < w₁ i₁`. -/
private lemma ωWord_gt_of_earlier_gt {w₁ w₂ ρ : ωWord α} {i₁ i₂ : ℕ}
    (h1_pre : ∀ j < i₁, w₁.fn j = ρ.fn j) (h1_gt : ρ.fn i₁ < w₁.fn i₁)
    (h2_pre : ∀ j < i₂, w₂.fn j = ρ.fn j) (hi : i₁ < i₂) :
    w₂ < w₁ :=
  ⟨i₁, fun j hj => (h2_pre j (lt_trans hj hi)).trans (h1_pre j hj).symm,
    by rw [h2_pre i₁ hi]; exact h1_gt⟩

/-- Helper: periodic repetition of a prefix of `f` of positive period `p`. -/
private def repeatFun (f : ℕ → α) (p : ℕ) : ωWord α := ⟨fun i => f (i % p)⟩

omit [LinearOrder α] in
private lemma repeatFun_periodic (f : ℕ → α) {p : ℕ} (_hp : 0 < p) (i : ℕ) :
    (repeatFun f p).fn (i + p) = (repeatFun f p).fn i := by
  simp [repeatFun, Nat.add_mod_right]

omit [LinearOrder α] in
private lemma repeatFun_add_mul (f : ℕ → α) {p : ℕ} (hp : 0 < p) :
    ∀ k i, (repeatFun f p).fn (i + k * p) = (repeatFun f p).fn i
  | 0, i => by simp
  | k + 1, i => by
    calc (repeatFun f p).fn (i + (k + 1) * p)
        = (repeatFun f p).fn (i + k * p + p) := by congr 1; rw [Nat.add_mul, one_mul, ← Nat.add_assoc]
      _ = (repeatFun f p).fn (i + k * p) := repeatFun_periodic f hp _
      _ = (repeatFun f p).fn i := repeatFun_add_mul f hp k i

omit [LinearOrder α] in
private lemma repeatFun_shift_of_window (f : ℕ → α) {p : ℕ} (hp : 0 < p) {i₀ x : ℕ}
    (hw : ∀ j < p, (repeatFun f p).fn (i₀ + x + j) = (repeatFun f p).fn (i₀ + j)) :
    ∀ i, (repeatFun f p).fn (i + x) = (repeatFun f p).fn i := by
  intro i
  have hmod : (i + p - i₀ % p) % p < p := Nat.mod_lt _ hp
  set j := (i + p - i₀ % p) % p
  have h1 : (i₀ + j) % p = i % p := by
    have hi0_lt : i₀ % p < p := Nat.mod_lt _ hp
    have heq : i₀ % p + (i + p - i₀ % p) = i + p := by omega
    calc (i₀ + j) % p = (i₀ % p + (i + p - i₀ % p) % p) % p := by simp [j, Nat.add_mod]
      _ = (i₀ % p + (i + p - i₀ % p)) % p := by simp [Nat.add_mod, Nat.mod_mod_of_dvd]
      _ = (i + p) % p := by rw [heq]
      _ = i % p := Nat.add_mod_right i p
  have h2 : (i₀ + x + j) % p = (i + x) % p := by
    have heq1 : (i₀ + x + j) % p = ((i₀ + j) + x) % p := by congr 1; omega
    rw [heq1, Nat.add_mod, h1, ← Nat.add_mod]
  have := hw j hmod
  simp only [repeatFun] at this ⊢
  rw [← h2, ← h1]; exact this

/-- **Lemma 4 (Separation property)**: For `ℒ ⊆ S.dom` whose `s_d` are all prefixes of `Y`
    and `H ≥ 1`, there are at most 8 small↔large changes in key order. -/
theorem separation_bound {H : ℕ} (hH : 1 ≤ H) {ℒ : Finset ℕ} (hℒ : ℒ ⊆ S.dom)
    {Y : ωWord α} (hY : ∀ d ∈ ℒ, inCyl (S.s d) Y) :
    (S.slChanges H ℒ).card ≤ 8 := by
  classical
  set F := ℒ.filter (keepSL H) with hF_def
  set L := S.sortByKey F with hL_def
  have hL_nodup : L.Nodup := S.sortByKey_nodup F
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ F := fun x => S.sortByKey_mem
  have hL_pw : L.Pairwise S.keyLe := S.sortByKey_pairwise F
  have hF_sub : F ⊆ ℒ := Finset.filter_subset _ _
  have hF_keep : ∀ x ∈ F, isSmall H x ∨ isLarge H x := fun x hx => (Finset.mem_filter.mp hx).2
  have hdisj_SL : ∀ x, ¬ (isSmall H x ∧ isLarge H x) := fun x ⟨h1, h2⟩ => by
    dsimp [isSmall, isLarge] at h1 h2; omega
  -- Convert card of slChanges to numSwitches of L.map (fun x => decide (isSmall H x))
  let isS : ℕ → Bool := fun x => decide (isSmall H x)
  have hcard_eq : (S.slChanges H ℒ).card = numSwitches (L.map isS) := by
    rw [numSwitches_map_eq_adjPairs_count]
    have hnd : (adjPairs L).Nodup := adjPairs_nodup hL_nodup
    rw [slChanges, ← hF_def, ← hL_def]
    have hfilt_eq : (adjPairs L).filter (fun p => decide (isSLChange H p)) =
        (adjPairs L).filter (fun p => decide (isS p.1 ≠ isS p.2)) := by
      apply List.filter_congr
      intro p hp
      have hp1 : p.1 ∈ F := (hL_mem _).mp (mem_adjPairs_mem_left hp)
      have hp2 : p.2 ∈ F := (hL_mem _).mp (mem_adjPairs_mem_right hp)
      have hk1 := hF_keep p.1 hp1
      have hk2 := hF_keep p.2 hp2
      have hd1 := hdisj_SL p.1
      have hd2 := hdisj_SL p.2
      apply decide_eq_decide.mpr
      simp only [isSLChange, isS]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have : ¬ isSmall H p.2 := fun hs => hd2 ⟨hs, h2⟩
          simp [h1, this]
        · have : ¬ isSmall H p.1 := fun hs => hd1 ⟨hs, h1⟩
          simp [h2, this]
      · intro hne
        by_cases h1 : isSmall H p.1 <;> by_cases h2 : isSmall H p.2
        · simp [h1, h2] at hne
        · exact Or.inl ⟨h1, hk2.resolve_left h2⟩
        · exact Or.inr ⟨hk1.resolve_left h1, h2⟩
        · simp [h1, h2] at hne
    calc ((adjPairs L).toFinset.filter (isSLChange H)).card
        = ((adjPairs L).filter (fun p => decide (isSLChange H p))).toFinset.card := by
            congr 1; ext p; simp
      _ = ((adjPairs L).filter (fun p => decide (isSLChange H p))).length :=
            List.toFinset_card_of_nodup (hnd.filter _)
      _ = ((adjPairs L).filter (fun p => decide (isS p.1 ≠ isS p.2))).length := by
            rw [hfilt_eq]
  rw [hcard_eq]
  -- If no large or no small elements, numSwitches = 0
  set LargeF := F.filter (isLarge H)
  set SmallF := F.filter (isSmall H)
  by_cases hneL : LargeF.Nonempty
  swap
  · rw [numSwitches_const true]
    · omega
    · intro b hb; rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
      have hxF : x ∈ F := (hL_mem x).mp hx
      have hxS : isSmall H x := (hF_keep x hxF).resolve_right (fun hL =>
        hneL ⟨x, Finset.mem_filter.mpr ⟨hxF, hL⟩⟩)
      simp [isS, hxS]
  · -- LargeF is nonempty; take least large t
    let t := LargeF.min' hneL
    have ht_mem : t ∈ LargeF := Finset.min'_mem LargeF hneL
    have ht_F : t ∈ F := (Finset.mem_filter.mp ht_mem).1
    have ht_ℒ : t ∈ ℒ := hF_sub ht_F
    have ht_dom : t ∈ S.dom := hℒ ht_ℒ
    have ht_m : t ≤ S.m := le_of_lt (S.mem_dom_iff.mp ht_dom).2
    have ht_large : 4 * H ≤ t := (Finset.mem_filter.mp ht_mem).2
    have ht_min : ∀ e ∈ LargeF, t ≤ e := fun e he => Finset.min'_le LargeF e he
    let σ := S.s t
    have hσ_len : σ.length = t := S.s_length ht_m
    have hσ_Y : inCyl σ Y := hY t ht_ℒ
    -- Every large element has key in inCyl σ
    have hlarge_cyl : ∀ e ∈ LargeF, inCyl σ (S.k e) := by
      intro e he
      have he_ℒ : e ∈ ℒ := hF_sub (Finset.mem_filter.mp he).1
      have he_m : e ≤ S.m := le_of_lt (S.mem_dom_iff.mp (hℒ he_ℒ)).2
      have hte : t ≤ e := ht_min e he
      intro i hi
      have hit : i < t := by rwa [hσ_len] at hi
      have hie : i < (S.s e).length := by rw [S.s_length he_m]; omega
      simp only [k, prepend, hie, dite_true]
      have h1 := hY e he_ℒ i hie
      have h2 := hσ_Y i hi
      have hit2 : i < (S.s t).length := by have := hσ_len; dsimp [σ] at this; omega
      simp only [σ, S.s_getElem ht_m hit] at h2 ⊢
      exact h1.symm.trans h2
    -- Partition F into below, inside, above relative to inCyl σ
    let isIn : ℕ → Prop := fun x => inCyl σ (S.k x)
    let isBelow : ℕ → Prop := fun x => ¬ inCyl σ (S.k x) ∧ ∀ y, inCyl σ y → S.k x < y
    let isAbove : ℕ → Prop := fun x => ¬ inCyl σ (S.k x) ∧ ∀ y, inCyl σ y → y < S.k x
    have htri : ∀ x, isBelow x ∨ isIn x ∨ isAbove x := by
      intro x
      by_cases h : inCyl σ (S.k x)
      · exact Or.inr (Or.inl h)
      · rcases not_inCyl_lt_or_gt h with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr (Or.inr ⟨h, hgt⟩)
    let Lbelow := L.filter (fun x => decide (isBelow x))
    let Linside := L.filter (fun x => decide (isIn x))
    let Labove := L.filter (fun x => decide (isAbove x))
    have hL_split : L = Lbelow ++ Linside ++ Labove := by
      have h1 : S.sortByKey (F.filter isBelow) = Lbelow := (S.sortByKey_filter F isBelow).symm
      have h2 : S.sortByKey (F.filter isIn) = Linside := (S.sortByKey_filter F isIn).symm
      have h3 : S.sortByKey (F.filter isAbove) = Labove := (S.sortByKey_filter F isAbove).symm
      have hF1 : F = (F.filter isBelow ∪ F.filter isIn) ∪ F.filter isAbove := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          rcases htri x with hb | hi | ha
          · exact Or.inl (Or.inl ⟨hx, hb⟩)
          · exact Or.inl (Or.inr ⟨hx, hi⟩)
          · exact Or.inr ⟨hx, ha⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hs12 : S.sortByKey (F.filter isBelow ∪ F.filter isIn) = Lbelow ++ Linside := by
        have := S.sortByKey_append_of_lt (F := F.filter isBelow ∪ F.filter isIn) (p := isBelow) (by
          intro a ha b hb haB hbNB
          have hI : isIn b := by
            rcases Finset.mem_union.mp hb with hb1 | hb2
            · exact (hbNB (Finset.mem_filter.mp hb1).2).elim
            · exact (Finset.mem_filter.mp hb2).2
          exact haB.2 (S.k b) hI)
        rw [show (F.filter isBelow ∪ F.filter isIn).filter isBelow = F.filter isBelow by
              ext x; simp only [Finset.mem_filter, Finset.mem_union]; constructor
              · rintro ⟨⟨hF,_⟩ | ⟨hF,_⟩, hB⟩ <;> exact ⟨hF, hB⟩
              · rintro ⟨hF, hB⟩; exact ⟨Or.inl ⟨hF, hB⟩, hB⟩,
            show (F.filter isBelow ∪ F.filter isIn).filter (fun x => ¬ isBelow x) = F.filter isIn by
              ext x; simp only [Finset.mem_filter, Finset.mem_union]; constructor
              · rintro ⟨⟨_, hB⟩ | h, hn⟩
                · exact (hn hB).elim
                · exact h
              · rintro ⟨hF, hI⟩
                refine ⟨Or.inr ⟨hF, hI⟩, fun hB => hB.1 hI⟩] at this
        rw [h1, h2] at this; exact this
      have hs123 : S.sortByKey F = Lbelow ++ Linside ++ Labove := by
        have := S.sortByKey_append_of_lt (F := F) (p := fun x => isBelow x ∨ isIn x) (by
          intro a ha b hb haBI hbNBI
          have hA : isAbove b := by
            rcases htri b with hB | hI | hA
            · exact (hbNBI (Or.inl hB)).elim
            · exact (hbNBI (Or.inr hI)).elim
            · exact hA
          rcases haBI with hB | hI
          · have hk := hB.2 (S.k t) (hlarge_cyl t ht_mem)
            have hk2 := hA.2 (S.k t) (hlarge_cyl t ht_mem)
            exact lt_trans hk hk2
          · exact hA.2 (S.k a) hI)
        rw [show F.filter (fun x => isBelow x ∨ isIn x) = F.filter isBelow ∪ F.filter isIn by
              ext x; simp only [Finset.mem_filter, Finset.mem_union]; tauto,
            show F.filter (fun x => ¬ (isBelow x ∨ isIn x)) = F.filter isAbove by
              ext x; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hx, hn⟩; exact ⟨hx, (htri x).resolve_left (fun h => hn (Or.inl h)) |>.resolve_left (fun h => hn (Or.inr h))⟩
              · rintro ⟨hx, hA⟩; exact ⟨hx, fun h => by rcases h with hB | hI; exact absurd (lt_trans (hB.2 (S.k t) (hlarge_cyl t ht_mem)) (hA.2 (S.k t) (hlarge_cyl t ht_mem))) (lt_irrefl _); exact hA.1 hI⟩] at this
        rw [hs12, h3] at this; exact this
      exact hs123
    -- All elements of Lbelow and Labove are small
    have hbelow_small : ∀ b ∈ Lbelow.map isS, b = true := by
      intro b hb; rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
      have hxF : x ∈ F := (hL_mem x).mp (List.mem_filter.mp hx).1
      have hB : isBelow x := of_decide_eq_true (List.mem_filter.mp hx).2
      have hxS : isSmall H x := (hF_keep x hxF).resolve_right (fun hL =>
        hB.1 (hlarge_cyl x (Finset.mem_filter.mpr ⟨hxF, hL⟩)))
      simp [isS, hxS]
    have habove_small : ∀ b ∈ Labove.map isS, b = true := by
      intro b hb; rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
      have hxF : x ∈ F := (hL_mem x).mp (List.mem_filter.mp hx).1
      have hA : isAbove x := of_decide_eq_true (List.mem_filter.mp hx).2
      have hxS : isSmall H x := (hF_keep x hxF).resolve_right (fun hL =>
        hA.1 (hlarge_cyl x (Finset.mem_filter.mpr ⟨hxF, hL⟩)))
      simp [isS, hxS]
    -- Reduce to proving numSwitches (Linside.map isS) ≤ 6
    have hreduce : numSwitches (L.map isS) ≤ 2 + numSwitches (Linside.map isS) := by
      rw [hL_split, List.map_append, List.map_append]
      have h1 := numSwitches_append_le (Lbelow.map isS ++ Linside.map isS) (Labove.map isS)
      have h2 := numSwitches_append_le (Lbelow.map isS) (Linside.map isS)
      have hsB := numSwitches_const true (Lbelow.map isS) hbelow_small
      have hsA := numSwitches_const true (Labove.map isS) habove_small
      omega
    suffices hinside_bound : numSwitches (Linside.map isS) ≤ 6 by omega
    -- Properties of Linside
    have hIn_mem : ∀ x ∈ Linside, x ∈ F ∧ inCyl σ (S.k x) := fun x hx =>
      ⟨(hL_mem x).mp (List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩
    have hIn_pw : Linside.Pairwise S.keyLe := hL_pw.filter _
    have hIn_small_spec : ∀ d ∈ Linside, isSmall H d →
        ∀ i (hi : i < t), σ[i]'(by rw [hσ_len]; exact hi) = (S.k d).fn i := by
      intro d hd _ i hi
      have hi_len : i < σ.length := by rwa [hσ_len]
      have := (hIn_mem d hd).2 i hi_len
      exact this.symm
    -- Collect small elements inside
    let SmallIn := (F.filter (fun x => isSmall H x ∧ isIn x))
    by_cases hle1 : SmallIn.card ≤ 1
    · -- At most 1 small element inside → ≤ 2 switches
      have hcol : numSwitches (Linside.map isS) ≤ 2 * 1 := by
        apply numSwitches_le_two_mul_of_color isS 1 Linside (fun _ => ⟨0, by omega⟩)
        intro i j m hi hj hm hij hjm hsi hsj hsm
        have hxi : Linside[i] ∈ SmallIn := Finset.mem_filter.mpr
          ⟨(hIn_mem _ (List.getElem_mem hi)).1, of_decide_eq_true hsi, (hIn_mem _ (List.getElem_mem hi)).2⟩
        have hxm : Linside[m] ∈ SmallIn := Finset.mem_filter.mpr
          ⟨(hIn_mem _ (List.getElem_mem hm)).1, of_decide_eq_true hsm, (hIn_mem _ (List.getElem_mem hm)).2⟩
        have hne : Linside[i] ≠ Linside[m] := by
          intro heq
          have hnod : Linside.Nodup := hL_nodup.filter _
          have := (List.Nodup.getElem_inj_iff hnod).mp heq
          omega
        have : 2 ≤ SmallIn.card := by
          calc 2 = ({Linside[i], Linside[m]} : Finset ℕ).card := (Finset.card_pair hne).symm
            _ ≤ SmallIn.card := Finset.card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        omega
      omega
    · -- At least 2 small elements inside
      push Not at hle1
      have hne1 : SmallIn.Nonempty := Finset.card_pos.mp (by omega)
      let a := SmallIn.min' hne1
      have ha_mem : a ∈ SmallIn := Finset.min'_mem SmallIn hne1
      let SmallIn' := SmallIn.erase a
      have hne2 : SmallIn'.Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha_mem]; omega
      let b := SmallIn'.min' hne2
      have hb_mem' : b ∈ SmallIn' := Finset.min'_mem SmallIn' hne2
      have hb_mem : b ∈ SmallIn := Finset.mem_of_mem_erase hb_mem'
      have ha_lt_b : a < b := lt_of_le_of_ne (Finset.min'_le SmallIn b hb_mem) (Finset.ne_of_mem_erase hb_mem').symm
      set p := b - a with hp_def
      have hp_pos : 0 < p := by omega
      have hb_eq : b = a + p := by omega
      have ha_S : a ≤ H := (Finset.mem_filter.mp ha_mem).2.1
      have hb_S : b ≤ H := (Finset.mem_filter.mp hb_mem).2.1
      have ha_dom : a ∈ S.dom := hℒ (hF_sub (Finset.mem_filter.mp ha_mem).1)
      have hb_dom : b ∈ S.dom := hℒ (hF_sub (Finset.mem_filter.mp hb_mem).1)
      have ha_m : a ≤ S.m := le_of_lt (S.mem_dom_iff.mp ha_dom).2
      have hb_m : b ≤ S.m := le_of_lt (S.mem_dom_iff.mp hb_dom).2
      have ha_in : inCyl σ (S.k a) := (Finset.mem_filter.mp ha_mem).2.2
      have hb_in : inCyl σ (S.k b) := (Finset.mem_filter.mp hb_mem).2.2
      -- Key prefix relation for every small d inside: σ[d..t) = X[0..t-d)
      -- Key prefix relation for every small d inside: σ[i] = s_d[i] (i<d) and σ[d+j] = X[j] (d+j<t)
      have hσ_s : ∀ d (hd : d ∈ SmallIn), ∀ i (hi : i < d),
          σ[i]'(by rw [hσ_len]; have : d ≤ H := (Finset.mem_filter.mp hd).2.1; omega) =
          (S.s d)[i]'(by rw [S.s_length (le_of_lt (S.mem_dom_iff.mp (hℒ (hF_sub (Finset.mem_filter.mp hd).1))).2)]; exact hi) := by
        intro d hd i hi
        have hd_m : d ≤ S.m := le_of_lt (S.mem_dom_iff.mp (hℒ (hF_sub (Finset.mem_filter.mp hd).1))).2
        have hd_S : d ≤ H := (Finset.mem_filter.mp hd).2.1
        have hget := (Finset.mem_filter.mp hd).2.2 i (by rw [hσ_len]; omega)
        have hlen : i < (S.s d).length := by rw [S.s_length hd_m]; exact hi
        simpa only [k, prepend, dite_eq_left hlen] using hget.symm
      have hσ_X : ∀ d ∈ SmallIn, ∀ j (hdj : d + j < t),
          σ[d + j]'(by rw [hσ_len]; exact hdj) = S.X.fn j := by
        intro d hd j hdj
        have hd_m : d ≤ S.m := le_of_lt (S.mem_dom_iff.mp (hℒ (hF_sub (Finset.mem_filter.mp hd).1))).2
        have hget := (Finset.mem_filter.mp hd).2.2 (d + j) (by rw [hσ_len]; exact hdj)
        have hnlen : ¬ (d + j < (S.s d).length) := by rw [S.s_length hd_m]; omega
        have := hget.symm
        simp only [k, prepend, S.s_length hd_m] at this
        simpa [Nat.add_sub_cancel_left] using this
      -- Define A = (X[0:p])^∞
      let A : ωWord α := repeatFun S.X.fn p
      have hA_per : ∀ i, A.fn (i + p) = A.fn i := repeatFun_periodic S.X.fn hp_pos
      have hA_add_mul : ∀ k i, A.fn (i + k * p) = A.fn i := repeatFun_add_mul S.X.fn hp_pos
      -- X[0:t-a] has period p, hence equals A[0:t-a]
      have hX_per : ∀ j, j + p < t - a → S.X.fn (j + p) = S.X.fn j := by
        intro j hjp
        have h1 := hσ_X a ha_mem (j + p) (by omega)
        have h2 := hσ_X b hb_mem j (by omega)
        rw [← h1, ← h2]; congr 1; omega
      have hX_eq_A : ∀ j, j < t - a → S.X.fn j = A.fn j := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
          intro hj
          by_cases hjp : j < p
          · simp [A, repeatFun, Nat.mod_eq_of_lt hjp]
          · have h1 := hX_per (j - p) (by omega)
            have h2 := ih (j - p) (by omega) (by omega)
            have h3 := hA_per (j - p)
            have heq : j - p + p = j := by omega
            rw [heq] at h1 h3
            rw [h1, h2, ← h3]
      -- (4a) For every small d inside, shift (d - a) preserves A
      have h4a : ∀ d ∈ SmallIn, ∀ i, A.fn (i + (d - a)) = A.fn i := by
        intro d hd
        have ha_le_d : a ≤ d := Finset.min'_le SmallIn d hd
        have hd_S : d ≤ H := (Finset.mem_filter.mp hd).2.1
        apply repeatFun_shift_of_window S.X.fn hp_pos (i₀ := 0) (x := d - a)
        intro j hj
        have h1 : A.fn (j + (d - a)) = S.X.fn (j + (d - a)) := (hX_eq_A _ (by omega)).symm
        have h2 : S.X.fn (j + (d - a)) = σ[d + j]'(by rw [hσ_len]; omega) := by
          rw [← hσ_X a ha_mem (j + (d - a)) (by omega)]; congr 1; omega
        have h3 : σ[d + j]'(by rw [hσ_len]; omega) = S.X.fn j := hσ_X d hd j (by omega)
        have h4 : S.X.fn j = A.fn j := hX_eq_A j (by omega)
        simpa [Nat.add_comm] using h1.trans (h2.trans (h3.trans h4))
      -- (4b) The last p letters of σ are A[0:p]
      have h4b : ∀ j (hj : j < p), σ[t - p + j]'(by rw [hσ_len]; dsimp [p] at hj ⊢; omega) = A.fn j := by
        intro j hj
        have hp_def : p = b - a := rfl
        have hb_suf : (S.s b)[a + j]'(by rw [S.s_length hb_m]; omega) =
            σ[t - b + (a + j)]'(by rw [hσ_len]; omega) := by
          simp only [σ, S.s_getElem hb_m (by omega : a + j < b), S.s_getElem ht_m (by omega : t - b + (a + j) < t)]
          congr 1; omega
        have h1 : σ[t - p + j]'(by rw [hσ_len]; omega) = σ[a + j]'(by rw [hσ_len]; omega) := by
          have heq : t - p + j = t - b + (a + j) := by omega
          have hidx : σ[t - p + j]'(by rw [hσ_len]; omega) = σ[t - b + (a + j)]'(by rw [hσ_len]; omega) := by
            congr 1
          exact hidx.trans (hb_suf.symm.trans (hσ_s b hb_mem (a + j) (by omega)).symm)
        rw [h1, hσ_X a ha_mem j (by omega), hX_eq_A j (by omega)]
      -- Define ρ = prepend (S.s a) A
      let ρ : ωWord α := prepend (S.s a) A
      -- ρ = prepend (S.s d) A for every small d inside
      have hρ_eq_d : ∀ d ∈ SmallIn, ρ = prepend (S.s d) A := by
        intro d hd
        have ha_le_d : a ≤ d := Finset.min'_le SmallIn d hd
        have hd_S : d ≤ H := (Finset.mem_filter.mp hd).2.1
        have hd_m : d ≤ S.m := le_of_lt (S.mem_dom_iff.mp (hℒ (hF_sub (Finset.mem_filter.mp hd).1))).2
        ext i
        simp only [ρ, prepend, S.s_length ha_m, S.s_length hd_m]
        by_cases hi_d : i < d
        · rw [dite_eq_left hi_d, ← hσ_s d hd i hi_d]
          by_cases hi_a : i < a
          · rw [dite_eq_left hi_a, hσ_s a ha_mem i hi_a]
          · rw [dite_eq_right hi_a]
            have hxi := hσ_X a ha_mem (i - a) (by omega)
            have hidx : σ[a + (i - a)]'(by rw [hσ_len]; omega) = σ[i]'(by rw [hσ_len]; omega) := by
              congr 1; omega
            have := hidx.symm.trans hxi
            rw [this, hX_eq_A (i - a) (by omega)]
        · rw [dite_eq_right hi_d, dite_eq_right (by omega : ¬ i < a)]
          have h := h4a d hd (i - d)
          simpa [show i - d + (d - a) = i - a by omega] using h
      -- ρ starts with σ
      have hρ_σ : inCyl σ ρ := by
        intro i hi
        have hit : i < t := by rwa [hσ_len] at hi
        simp only [ρ, prepend, S.s_length ha_m]
        by_cases hi_a : i < a
        · rw [dite_eq_left hi_a, hσ_s a ha_mem i hi_a]
        · rw [dite_eq_right hi_a, ← hX_eq_A (i - a) (by omega), ← hσ_X a ha_mem (i - a) (by omega)]
          congr 1; omega
      -- Now split on X = A vs X ≠ A
      by_cases hXA : S.X = A
      · -- X = A: all small keys inside equal ρ, and all large lengths are > H ≥ d, so all small are consecutive
        have hcol : numSwitches (Linside.map isS) ≤ 2 * 1 := by
          apply numSwitches_le_two_mul_of_color isS 1 Linside (fun _ => ⟨0, by omega⟩)
          intro i j m hi hj hm hij hjm hsi hsj hsm
          have hxi : Linside[i] ∈ SmallIn := Finset.mem_filter.mpr
            ⟨(hIn_mem _ (List.getElem_mem hi)).1, of_decide_eq_true hsi, (hIn_mem _ (List.getElem_mem hi)).2⟩
          have hxm : Linside[m] ∈ SmallIn := Finset.mem_filter.mpr
            ⟨(hIn_mem _ (List.getElem_mem hm)).1, of_decide_eq_true hsm, (hIn_mem _ (List.getElem_mem hm)).2⟩
          have hxj_L : isLarge H Linside[j] := (hF_keep _ (hIn_mem _ (List.getElem_mem hj)).1).resolve_left (of_decide_eq_false hsj)
          have hki : S.k Linside[i] = ρ := by rw [k, hXA, ← hρ_eq_d _ hxi]
          have hkm : S.k Linside[m] = ρ := by rw [k, hXA, ← hρ_eq_d _ hxm]
          have h1 : S.keyLe Linside[i] Linside[j] := List.pairwise_iff_getElem.mp hIn_pw i j hi hj hij
          have h2 : S.keyLe Linside[j] Linside[m] := List.pairwise_iff_getElem.mp hIn_pw j m hj hm hjm
          have hkeq : S.k Linside[j] = ρ := by
            have hle1 : ρ ≤ S.k Linside[j] := by rw [← hki]; rcases h1 with h | ⟨h, _⟩; exact le_of_lt h; exact le_of_eq h
            have hle2 : S.k Linside[j] ≤ ρ := by rw [← hkm]; rcases h2 with h | ⟨h, _⟩; exact le_of_lt h; exact le_of_eq h
            exact le_antisymm hle2 hle1
          have hjm_le : Linside[j] ≤ Linside[m] := by
            rcases h2 with hlt | ⟨_, hle⟩
            · rw [hkeq, hkm] at hlt; exact (lt_irrefl _ hlt).elim
            · exact hle
          have hxm_S : Linside[m] ≤ H := (Finset.mem_filter.mp hxm).2.1
          unfold isLarge at hxj_L; omega
        omega
      · -- X ≠ A: let u be the least index where X.fn u ≠ A.fn u
        have hex_u : ∃ u, S.X.fn u ≠ A.fn u := by
          by_contra hall; push Not at hall; exact hXA (ωWord.ext hall)
        let u := Nat.find hex_u
        have hu_ne : S.X.fn u ≠ A.fn u := Nat.find_spec hex_u
        have hu_pre : ∀ j < u, S.X.fn j = A.fn j := fun j hj =>
          Classical.not_not.mp (Nat.find_min hex_u hj)
        -- For every small d inside, k_d first differs from ρ at index d + u with X u vs A u
        have hdiff_small : ∀ d ∈ SmallIn,
            (∀ j < d + u, (S.k d).fn j = ρ.fn j) ∧
            (S.k d).fn (d + u) = S.X.fn u ∧ ρ.fn (d + u) = A.fn u := by
          intro d hd
          have hd_m : d ≤ S.m := le_of_lt (S.mem_dom_iff.mp (hℒ (hF_sub (Finset.mem_filter.mp hd).1))).2
          rw [hρ_eq_d d hd]
          refine ⟨?_, ?_, ?_⟩
          · intro j hj
            simp only [k, prepend, S.s_length hd_m]
            by_cases hjd : j < d
            · rw [dite_eq_left hjd, dite_eq_left hjd]
            · rw [dite_eq_right hjd, dite_eq_right hjd]; exact hu_pre (j - d) (by omega)
          · simp only [k, prepend, S.s_length hd_m, show ¬ (d + u < d) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
          · simp only [prepend, S.s_length hd_m, show ¬ (d + u < d) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
        -- Type 1 large e: inCyl (S.s e) ρ → ρ = prepend (S.s e) A
        have htype1_ρ : ∀ e ∈ LargeF, inCyl (S.s e) ρ → ρ = prepend (S.s e) A := by
          intro e he hcyl
          have he_dom : e ∈ S.dom := hℒ (hF_sub (Finset.mem_filter.mp he).1)
          have he_m : e ≤ S.m := le_of_lt (S.mem_dom_iff.mp he_dom).2
          have hte : t ≤ e := ht_min e he
          have he_ge : 4 * H ≤ e := (Finset.mem_filter.mp he).2
          -- Shift e - p - a preserves A by (4b)
          have hshift_e : ∀ i, A.fn (i + (e - p - a)) = A.fn i := by
            apply repeatFun_shift_of_window S.X.fn hp_pos (i₀ := 0) (x := e - p - a)
            intro j hj
            have hidx_e : e - p + j < e := by omega
            have hp_def : p = b - a := rfl
            have h1 : A.fn (0 + (e - p - a) + j) = ρ.fn (e - p + j) := by
              simp only [ρ, prepend, S.s_length ha_m, show ¬ (e - p + j < a) by omega, ↓reduceDIte]
              congr 1; omega
            have h2 : ρ.fn (e - p + j) = (S.s e)[e - p + j]'(by rw [S.s_length he_m]; omega) := by
              exact hcyl (e - p + j) (by rw [S.s_length he_m]; omega)
            have h3 : (S.s e)[e - p + j]'(by rw [S.s_length he_m]; omega) =
                σ[t - p + j]'(by rw [hσ_len]; omega) := by
              simp only [σ, S.s_getElem he_m (by omega : e - p + j < e), S.s_getElem ht_m (by omega : t - p + j < t)]
              congr 1; omega
            rw [h1, h2, h3, h4b j hj]; simp [A]
          have hshift_ea : ∀ i, A.fn (i + (e - a)) = A.fn i := by
            intro i
            have := hshift_e (i + p)
            have h2 := hA_per i
            rw [show i + p + (e - p - a) = i + (e - a) by omega] at this
            exact this.trans h2
          ext i
          simp only [prepend, S.s_length he_m]
          by_cases hi : i < e
          · rw [dite_eq_left hi]; exact hcyl i (by rw [S.s_length he_m]; exact hi)
          · rw [dite_eq_right hi]
            simp only [ρ, prepend, S.s_length ha_m, show ¬ (i < a) by omega, ↓reduceDIte]
            simpa [show i - e + (e - a) = i - a by omega] using hshift_ea (i - e)
        -- Key comparison between any small d inside and any Type 1 large e
        have htype1_cmp : ∀ d ∈ SmallIn, ∀ e ∈ LargeF, inCyl (S.s e) ρ →
            (S.X.fn u < A.fn u → S.k d < S.k e) ∧ (A.fn u < S.X.fn u → S.k e < S.k d) := by
          intro d hd e he hcyl
          have he_m : e ≤ S.m := le_of_lt (S.mem_dom_iff.mp (hℒ (hF_sub (Finset.mem_filter.mp he).1))).2
          have hd_S : d ≤ H := (Finset.mem_filter.mp hd).2.1
          have he_L : 4 * H ≤ e := (Finset.mem_filter.mp he).2
          rcases hdiff_small d hd with ⟨hd_pre, hd_val, hρ_dval⟩
          have hρ_e := htype1_ρ e he hcyl
          have he_pre : ∀ j < e + u, (S.k e).fn j = ρ.fn j := by
            intro j hj; rw [hρ_e]
            simp only [k, prepend, S.s_length he_m]
            by_cases hje : j < e
            · rw [dite_eq_left hje, dite_eq_left hje]
            · rw [dite_eq_right hje, dite_eq_right hje]; exact hu_pre (j - e) (by omega)
          constructor
          · intro hlt
            exact ωWord_lt_of_earlier_lt hd_pre (by rw [hd_val, hρ_dval]; exact hlt) he_pre (by omega)
          · intro hgt
            exact ωWord_gt_of_earlier_gt hd_pre (by rw [hd_val, hρ_dval]; exact hgt) he_pre (by omega)
        -- Now handle Y = ρ (no Type 2 large lengths!) vs Y ≠ ρ
        by_cases hYρ : Y = ρ
        · -- No Type 2 large lengths at all! Color all smallIn with 0.
          have hcol : numSwitches (Linside.map isS) ≤ 2 * 1 := by
            apply numSwitches_le_two_mul_of_color isS 1 Linside (fun _ => ⟨0, by omega⟩)
            intro i j m hi hj hm hij hjm hsi hsj hsm
            have hxi : Linside[i] ∈ SmallIn := Finset.mem_filter.mpr
              ⟨(hIn_mem _ (List.getElem_mem hi)).1, of_decide_eq_true hsi, (hIn_mem _ (List.getElem_mem hi)).2⟩
            have hxm : Linside[m] ∈ SmallIn := Finset.mem_filter.mpr
              ⟨(hIn_mem _ (List.getElem_mem hm)).1, of_decide_eq_true hsm, (hIn_mem _ (List.getElem_mem hm)).2⟩
            have hxj_F := (hIn_mem _ (List.getElem_mem hj)).1
            have hxj_L : Linside[j] ∈ LargeF := Finset.mem_filter.mpr
              ⟨hxj_F, (hF_keep _ hxj_F).resolve_left (of_decide_eq_false hsj)⟩
            have hcyl : inCyl (S.s Linside[j]) ρ := by
              rw [← hYρ]; exact hY _ (hF_sub hxj_F)
            have hki_le : S.k Linside[i] ≤ S.k Linside[j] := by
              rcases List.pairwise_iff_getElem.mp hIn_pw i j hi hj hij with h | ⟨h, _⟩
              exact le_of_lt h; exact le_of_eq h
            have hkj_le : S.k Linside[j] ≤ S.k Linside[m] := by
              rcases List.pairwise_iff_getElem.mp hIn_pw j m hj hm hjm with h | ⟨h, _⟩
              exact le_of_lt h; exact le_of_eq h
            rcases lt_or_gt_of_ne hu_ne with hlt | hgt
            · exact absurd ((htype1_cmp _ hxm _ hxj_L hcyl).1 hlt) (not_lt.mpr hkj_le)
            · exact absurd ((htype1_cmp _ hxi _ hxj_L hcyl).2 hgt) (not_lt.mpr hki_le)
          omega
        · -- Y ≠ ρ: let v be the least index where Y.fn v ≠ ρ.fn v
          have hex_v : ∃ v, Y.fn v ≠ ρ.fn v := by
            by_contra hall; push Not at hall; exact hYρ (ωWord.ext hall)
          let v := Nat.find hex_v
          have hv_ne : Y.fn v ≠ ρ.fn v := Nat.find_spec hex_v
          have hv_pre : ∀ j < v, Y.fn j = ρ.fn j := fun j hj =>
            Classical.not_not.mp (Nat.find_min hex_v hj)
          -- Every Type 2 large e has k_e agreeing with ρ on [0, v) and having Y v at v
          have htype2_spec : ∀ e ∈ LargeF, ¬ inCyl (S.s e) ρ →
              (∀ j < v, (S.k e).fn j = ρ.fn j) ∧ (S.k e).fn v = Y.fn v := by
            intro e he hncyl
            have he_ℒ : e ∈ ℒ := hF_sub (Finset.mem_filter.mp he).1
            have he_m : e ≤ S.m := le_of_lt (S.mem_dom_iff.mp (hℒ he_ℒ)).2
            have hv_lt_e : v < e := by
              by_contra hge; push Not at hge
              apply hncyl
              intro j hj
              have hje : j < e := by rwa [S.s_length he_m] at hj
              have h1 := hY e he_ℒ j hj
              have h1' : (S.s e)[j]'hj = Y.fn j := h1.symm
              have h1 := h1'
              have h2 := hv_pre j (lt_of_lt_of_le hje hge)
              exact (h1.trans h2).symm
            have hke_Y : ∀ j < e, (S.k e).fn j = Y.fn j := by
              intro j hj
              have hj' : j < (S.s e).length := by rw [S.s_length he_m]; exact hj
              have h1 := hY e he_ℒ j hj'
              simp only [k, prepend, dite_eq_left hj'] at h1 ⊢
              exact h1.symm
            exact ⟨fun j hj => (hke_Y j (lt_trans hj hv_lt_e)).trans (hv_pre j hj), hke_Y v hv_lt_e⟩
          -- Color small elements by comparing d + u with v: 0 (<), 1 (=), 2 (>)
          let col : ℕ → Fin 3 := fun d =>
            if d + u < v then ⟨0, by omega⟩
            else if d + u = v then ⟨1, by omega⟩
            else ⟨2, by omega⟩
          have hcol : numSwitches (Linside.map isS) ≤ 2 * 3 := by
            apply numSwitches_le_two_mul_of_color isS 3 Linside col
            intro i j m hi hj hm hij hjm hsi hsj hsm heq
            have hxi : Linside[i] ∈ SmallIn := Finset.mem_filter.mpr
              ⟨(hIn_mem _ (List.getElem_mem hi)).1, of_decide_eq_true hsi, (hIn_mem _ (List.getElem_mem hi)).2⟩
            have hxm : Linside[m] ∈ SmallIn := Finset.mem_filter.mpr
              ⟨(hIn_mem _ (List.getElem_mem hm)).1, of_decide_eq_true hsm, (hIn_mem _ (List.getElem_mem hm)).2⟩
            have hxj_F := (hIn_mem _ (List.getElem_mem hj)).1
            have hxj_L : Linside[j] ∈ LargeF := Finset.mem_filter.mpr
              ⟨hxj_F, (hF_keep _ hxj_F).resolve_left (of_decide_eq_false hsj)⟩
            have hki_le : S.k Linside[i] ≤ S.k Linside[j] := by
              rcases List.pairwise_iff_getElem.mp hIn_pw i j hi hj hij with h | ⟨h, _⟩
              exact le_of_lt h; exact le_of_eq h
            have hkj_le : S.k Linside[j] ≤ S.k Linside[m] := by
              rcases List.pairwise_iff_getElem.mp hIn_pw j m hj hm hjm with h | ⟨h, _⟩
              exact le_of_lt h; exact le_of_eq h
            by_cases hcyl : inCyl (S.s Linside[j]) ρ
            · rcases lt_or_gt_of_ne hu_ne with hlt | hgt
              · exact absurd ((htype1_cmp _ hxm _ hxj_L hcyl).1 hlt) (not_lt.mpr hkj_le)
              · exact absurd ((htype1_cmp _ hxi _ hxj_L hcyl).2 hgt) (not_lt.mpr hki_le)
            · rcases htype2_spec _ hxj_L hcyl with ⟨h2_pre, h2_val⟩
              rcases hdiff_small _ hxi with ⟨hi_pre, hi_val, hρi⟩
              rcases hdiff_small _ hxm with ⟨hm_pre, hm_val, hρm⟩
              simp only [col] at heq
              have hval := congrArg Fin.val heq
              rcases lt_trichotomy (Linside[i] + u) v with h_i_lt | h_i_eq | h_i_gt
              · have h_m_lt : Linside[m] + u < v := by
                  rcases lt_trichotomy (Linside[m] + u) v with h | h | h
                  · exact h
                  · exfalso; simp [h_i_lt, h] at hval
                  · exfalso; simp [h_i_lt, show ¬ Linside[m] + u < v by omega, show Linside[m] + u ≠ v by omega] at hval
                rcases lt_or_gt_of_ne hu_ne with hlt | hgt
                · exact absurd (ωWord_lt_of_earlier_lt hm_pre (by rw [hm_val, hρm]; exact hlt) h2_pre h_m_lt) (not_lt.mpr hkj_le)
                · exact absurd (ωWord_gt_of_earlier_gt hi_pre (by rw [hi_val, hρi]; exact hgt) h2_pre h_i_lt) (not_lt.mpr hki_le)
              · have h_m_eq : Linside[m] + u = v := by
                  rcases lt_trichotomy (Linside[m] + u) v with h | h | h
                  · exfalso; simp [h_i_eq, h] at hval
                  · exact h
                  · exfalso; simp [h_i_eq, show ¬ Linside[m] + u < v by omega, show Linside[m] + u ≠ v by omega] at hval
                have hdeq : Linside[i] = Linside[m] := by omega
                have hnod : Linside.Nodup := hL_nodup.filter _
                have := (List.Nodup.getElem_inj_iff hnod).mp hdeq; omega
              · have h_m_gt : v < Linside[m] + u := by
                  rcases lt_trichotomy (Linside[m] + u) v with h | h | h
                  · exfalso; simp [show ¬ Linside[i] + u < v by omega, show Linside[i] + u ≠ v by omega, h] at hval
                  · exfalso; simp [show ¬ Linside[i] + u < v by omega, show Linside[i] + u ≠ v by omega, h] at hval
                  · exact h
                rcases lt_or_gt_of_ne hv_ne with hlt | hgt
                · exact absurd (ωWord_lt_of_earlier_lt h2_pre (by rw [h2_val]; exact hlt) hi_pre h_i_gt) (not_lt.mpr hki_le)
                · exact absurd (ωWord_gt_of_earlier_gt h2_pre (by rw [h2_val]; exact hgt) hm_pre h_m_gt) (not_lt.mpr hkj_le)
          exact hcol

end Setup

end BWTEditBound
