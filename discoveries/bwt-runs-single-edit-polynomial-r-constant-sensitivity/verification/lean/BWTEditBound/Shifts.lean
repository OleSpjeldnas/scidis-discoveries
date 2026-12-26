import BWTEditBound.Reduction

/-!
# Section 2: Uniqueness of shifts for moves and color links

- **Lemma 1** (`move_shift_unique`): For any `h ≥ 1`, at most one move `(d, e)` has `e - d = h`.
- **Lemma 2** (`colorLink_shift_unique`): For any `h ≥ 1`, at most one color link `(d, e)`
  has `e - d = h`.
-/

namespace BWTEditBound

namespace Setup

variable {α : Type*} [LinearOrder α] (S : Setup α)

/-- A move is a pair `d < e` of mismatches in the same old run `R` but distinct slots. -/
def isMove (d e : ℕ) : Prop :=
  d < e ∧ S.isMismatch d ∧ S.isMismatch e ∧
    S.runId (S.slot d) = S.runId (S.slot e) ∧ S.slot d ≠ S.slot e

lemma slotLink_isMove {d e : ℕ} (h : (d, e) ∈ S.slotLinks) : S.isMove d e := by
  have hm := (S.mem_slotLinks_run h).2
  rcases S.mem_runSlotLinks_props hm with ⟨hlt, hd, he, hRd, hRe, hne⟩
  exact ⟨hlt, hd, he, hRd.trans hRe.symm, hne⟩

/-- Basic consequence of a move: `s_e = s_d ++ s_{e - d}` and `k_e = prepend s_d (prepend s_{e - d} X)`. -/
lemma move_eq_2 {d e : ℕ} (hm : S.isMove d e) :
    S.s e = S.s d ++ S.s (e - d) := by
  rcases hm with ⟨hde, hd, he, hR, _⟩
  exact S.eq_2 hd.1 he.1 hde (S.eq_1a_Z hd) (hR ▸ S.eq_1a_Z he)

lemma move_k_eq {d e : ℕ} (hm : S.isMove d e) :
    S.k e = prepend (S.s d) (prepend (S.s (e - d)) S.X) := by
  simp only [k, S.move_eq_2 hm, prepend_append]

/-- Shifting an old row whose key is `prepend (s d') Y` by `t = d' - d ≥ 1` yields
    an old row with key `prepend (s d) Y` and color `c d`. -/
private lemma shift_old_row_s {d d' : ℕ} (hd : d ∈ S.dom) (hd' : d' ∈ S.dom)
    (hdd' : d < d') {Y : ωWord α} {l : Fin S.n}
    (hkey : S.oldKey l = prepend (S.s d') Y) :
    ∃ lstar : Fin S.n, S.oldKey lstar = prepend (S.s d) Y ∧ S.oldCol lstar = S.c d := by
  have hdm : d ≤ S.m := le_of_lt (S.mem_dom_iff.mp hd).2
  have hdm' : d' ≤ S.m := le_of_lt (S.mem_dom_iff.mp hd').2
  set t := d' - d with ht_def
  have ht_pos : 1 ≤ t := by omega
  rcases S.exists_old_row_shift l t with ⟨lstar, hkey_st, hcol_st⟩
  refine ⟨lstar, ?_, ?_⟩
  · ext i
    rw [hkey_st i, hkey]
    simp only [prepend, S.s_length hdm, S.s_length hdm']
    by_cases hi : i < d
    · have hi' : i + t < d' := by omega
      rw [dite_eq_left hi', dite_eq_left hi, S.s_getElem hdm' hi', S.s_getElem hdm hi]
      congr 1; omega
    · have hi' : ¬ i + t < d' := by omega
      rw [dite_eq_right hi', dite_eq_right hi]
      congr 1; omega
  · rw [hcol_st ht_pos, hkey]
    have hlt : t - 1 < d' := by omega
    simp only [prepend, S.s_length hdm', dite_eq_left hlt]
    exact (S.c_eq_s_getElem hd hd' hdd').symm

/-- Lemma 1: For any shift `h`, at most one move `(d, e)` has `e - d = h`. -/
theorem move_shift_unique {d₁ e₁ d₂ e₂ : ℕ}
    (hm₁ : S.isMove d₁ e₁) (hm₂ : S.isMove d₂ e₂)
    (hshift : e₁ - d₁ = e₂ - d₂) :
    d₁ = d₂ ∧ e₁ = e₂ := by
  have hno_lt : ∀ {d e d' e' : ℕ},
      S.isMove d e → S.isMove d' e' → e - d = e' - d' → d < d' → False := by
    intro d e d' e' hm hm' hs hdd'
    set h := e - d with hh_def
    have hs' : e' - d' = h := hs.symm
    have hke : S.k e = prepend (S.s d) (prepend (S.s h) S.X) := S.move_k_eq hm
    have hke' : S.k e' = prepend (S.s d') (prepend (S.s h) S.X) := by
      have := S.move_k_eq hm'; rw [hs'] at this; exact this
    have hXne : S.X ≠ prepend (S.s h) S.X := by
      intro heq
      apply hm.2.2.2.2
      exact S.slot_eq_of_k_eq hm.2.1.1 hm.2.2.1.1 (by rw [hke, ← heq]; rfl)
    rcases lt_or_gt_of_ne hXne with hltX | hgtX
    · -- Case 1: X < s_h X
      have hkd_lt_ke : S.k d < S.k e := by
        rw [hke]; exact (prepend_lt_prepend_iff _ _ _).mpr hltX
      have hkd'_lt_ke' : S.k d' < S.k e' := by
        rw [hke']; exact (prepend_lt_prepend_iff _ _ _).mpr hltX
      have hslot'_lt : S.slot d' < S.slot e' :=
        lt_of_le_of_ne (S.slot_mono hm'.2.1.1 hm'.2.2.1.1 (le_of_lt hkd'_lt_ke')) hm'.2.2.2.2
      have hY_ge : S.k d' ≤ S.oldKey (S.slot d') := S.slot_spec hm'.2.1.1
      have hY_lt : S.oldKey (S.slot d') < S.k e' :=
        S.oldKey_lt_k_of_lt_slot hm'.2.2.1.1 hslot'_lt
      rcases (inCyl_iff_exists_prepend (S.s d') (S.oldKey (S.slot d'))).mp (S.eq_1_0 hm'.2.1.1) with ⟨Y, hYeq⟩
      have hX_le_Y : S.X ≤ Y := by
        rw [hYeq] at hY_ge; exact (prepend_le_prepend_iff _ _ _).mp hY_ge
      have hY_lt_shX : Y < prepend (S.s h) S.X := by
        rw [hYeq, hke'] at hY_lt; exact (prepend_lt_prepend_iff _ _ _).mp hY_lt
      rcases S.shift_old_row_s hm.2.1.1 hm'.2.1.1 hdd' hYeq with ⟨lstar, hlkey, hlcol⟩
      have h1 : S.k d ≤ S.oldKey lstar := by
        rw [hlkey]; exact (prepend_le_prepend_iff _ _ _).mpr hX_le_Y
      have h2 : S.oldKey lstar ≤ S.Z (S.runId (S.slot d)) := by
        have hlt : S.oldKey lstar < S.k e := by
          rw [hlkey, hke]; exact (prepend_lt_prepend_iff _ _ _).mpr hY_lt_shX
        exact le_trans (le_of_lt hlt) (S.k_le_Z_of_runId hm.2.2.1.1 hm.2.2.2.1.symm)
      have hcol_eq : S.oldCol lstar = S.oldCol (S.slot d) := by
        rw [S.eq_1b hm.2.1 h1 h2, S.oldCol_eq_runColor]
      exact hm.2.1.2 (hlcol.symm.trans hcol_eq)
    · -- Case 2: s_h X < X
      have hke'_lt_kd' : S.k e' < S.k d' := by
        rw [hke']; exact (prepend_lt_prepend_iff _ _ _).mpr hgtX
      have hslot'_lt : S.slot e' < S.slot d' :=
        lt_of_le_of_ne (S.slot_mono hm'.2.2.1.1 hm'.2.1.1 (le_of_lt hke'_lt_kd')) hm'.2.2.2.2.symm
      have hY_ge : S.k e' ≤ S.oldKey (S.slot e') := S.slot_spec hm'.2.2.1.1
      have hY_lt : S.oldKey (S.slot e') < S.k d' :=
        S.oldKey_lt_k_of_lt_slot hm'.2.1.1 hslot'_lt
      rcases (inCyl_iff_exists_prepend (S.s e') (S.oldKey (S.slot e'))).mp (S.eq_1_0 hm'.2.2.1.1) with ⟨Y, hYeq⟩
      have hX_le_Y : S.X ≤ Y := by
        rw [hYeq] at hY_ge; exact (prepend_le_prepend_iff _ _ _).mp hY_ge
      have hshY_lt_X : prepend (S.s h) Y < S.X := by
        rw [hYeq] at hY_lt
        have hse' : S.s e' = S.s d' ++ S.s h := by
          have := S.move_eq_2 hm'; rw [hs'] at this; exact this
        rw [hse', prepend_append] at hY_lt
        exact (prepend_lt_prepend_iff _ _ _).mp hY_lt
      have hee' : e < e' := by have := hm.1; have := hm'.1; omega
      rcases S.shift_old_row_s hm.2.2.1.1 hm'.2.2.1.1 hee' hYeq with ⟨lstar, hlkey, hlcol⟩
      have h1 : S.k e ≤ S.oldKey lstar := by
        rw [hlkey]; exact (prepend_le_prepend_iff _ _ _).mpr hX_le_Y
      have h2 : S.oldKey lstar ≤ S.Z (S.runId (S.slot e)) := by
        have hlt : S.oldKey lstar < S.k d := by
          rw [hlkey, S.move_eq_2 hm, prepend_append]
          exact (prepend_lt_prepend_iff _ _ _).mpr hshY_lt_X
        exact le_trans (le_of_lt hlt) (S.k_le_Z_of_runId hm.2.1.1 hm.2.2.2.1)
      have hcol_eq : S.oldCol lstar = S.oldCol (S.slot e) := by
        rw [S.eq_1b hm.2.2.1 h1 h2, S.oldCol_eq_runColor]
      exact hm.2.2.1.2 (hlcol.symm.trans hcol_eq)
  rcases lt_trichotomy d₁ d₂ with h | rfl | h
  · exact (hno_lt hm₁ hm₂ hshift h).elim
  · exact ⟨rfl, by have := hm₁.1; have := hm₂.1; omega⟩
  · exact (hno_lt hm₂ hm₁ hshift.symm h).elim

/-- Lemma 2: For any shift `h`, at most one color link `(d, e)` has `e - d = h`. -/
theorem colorLink_shift_unique {d₁ e₁ d₂ e₂ : ℕ}
    (hc₁ : (d₁, e₁) ∈ S.colorLinks) (hc₂ : (d₂, e₂) ∈ S.colorLinks)
    (hshift : e₁ - d₁ = e₂ - d₂) :
    d₁ = d₂ ∧ e₁ = e₂ := by
  have hno_lt : ∀ {d e d' e' : ℕ},
      (d, e) ∈ S.colorLinks → (d', e') ∈ S.colorLinks →
      e - d = e' - d' → d < d' → False := by
    intro d e d' e' hc hc' hs hdd'
    rcases S.mem_colorLinks_props hc with ⟨hd, he, hde, _, hcol, _⟩
    rcases S.mem_colorLinks_props hc' with ⟨hd', he', hde', _, _, _⟩
    have heq2 : S.s e' = S.s d' ++ S.s (e' - d') := S.colorLink_eq_2 hc'
    have hdm' : d' ≤ S.m := le_of_lt (S.mem_dom_iff.mp hd').2
    have hee' : e < e' := by omega
    have hc_d : S.c d = (S.s d')[d' - d - 1]'(by rw [S.s_length hdm']; omega) :=
      S.c_eq_s_getElem hd hd' hdd'
    have hc_e : S.c e = (S.s e')[e' - e - 1]'(by rw [S.s_length (le_of_lt (S.mem_dom_iff.mp he').2)]; omega) :=
      S.c_eq_s_getElem he he' hee'
    have hidx : e' - e - 1 = d' - d - 1 := by omega
    have hget : (S.s e')[e' - e - 1]'(by rw [S.s_length (le_of_lt (S.mem_dom_iff.mp he').2)]; omega) =
        (S.s d')[d' - d - 1]'(by rw [S.s_length hdm']; omega) := by
      have hlt : d' - d - 1 < (S.s d').length := by rw [S.s_length hdm']; omega
      calc (S.s e')[e' - e - 1]'_
          = (S.s d' ++ S.s (e' - d'))[d' - d - 1]'(by rw [List.length_append]; omega) := by
              congr 1
        _ = (S.s d')[d' - d - 1]'hlt := List.getElem_append_left hlt
    exact hcol (hc_d.trans (hget.symm.trans hc_e.symm))
  rcases lt_trichotomy d₁ d₂ with h | rfl | h
  · exact (hno_lt hc₁ hc₂ hshift h).elim
  · have := (S.mem_colorLinks_props hc₁).2.2.1
    have := (S.mem_colorLinks_props hc₂).2.2.1
    exact ⟨rfl, by omega⟩
  · exact (hno_lt hc₂ hc₁ hshift.symm h).elim

end Setup

end BWTEditBound
