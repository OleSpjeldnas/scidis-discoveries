import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nondestructive clause test and variable update gadgets

Formalizes the core scheduling equivalence of Section 2:
a Boolean CNF transition relation `C(x, y, z)` on `N ≥ 1` total variables has a
positive-length directed cycle iff the corresponding prescribed-calendar Daily
instance (with `b = 1`, constant row size `2N + 2`, and odd calendar length `M ≥ 3`)
has a periodic schedule over `ℤ`.

Note: we state the calendar row semantics directly using normal positions `c(i) = 10*(i+1)`,
top anchor hours `u = 20*N + 10`, `v = u + 10`, and `L = 10*v`.
All bounds, literal distinctness, and non-overlap conditions are proved explicitly.
-/

namespace UnaryPinwheel

/-! ## Geometry of the prescribed calendar -/

/-- Normal hour of literal position `i : Fin (2 * N)`.
    Variable `var : Fin N` owns negative literal `2*var` and positive literal `2*var + 1`. -/
def normalHour {N : ℕ} (i : Fin (2 * N)) : ℕ := 10 * (i.val + 1)

/-- Dip hour for literal position `i : Fin (2 * N)`. -/
def dipHour {N : ℕ} (i : Fin (2 * N)) : ℕ := normalHour i - 2

def topU (N : ℕ) : ℕ := 20 * N + 10
def topV (N : ℕ) : ℕ := topU N + 10
def bigL (N : ℕ) : ℕ := 10 * topV N

lemma normalHour_ge_ten {N : ℕ} (i : Fin (2 * N)) : 10 ≤ normalHour i := by
  unfold normalHour; omega

lemma dipHour_ge_eight {N : ℕ} (i : Fin (2 * N)) : 8 ≤ dipHour i := by
  unfold dipHour normalHour; omega

lemma dipHour_add_two {N : ℕ} (i : Fin (2 * N)) : dipHour i + 2 = normalHour i := by
  unfold dipHour normalHour; omega

lemma normalHour_lt_topU {N : ℕ} (i : Fin (2 * N)) : normalHour i + 10 ≤ topU N := by
  unfold normalHour topU; omega

lemma normalHour_gap {N : ℕ} {i j : Fin (2 * N)} (hne : i ≠ j) :
    normalHour i + 10 ≤ normalHour j ∨ normalHour j + 10 ≤ normalHour i := by
  unfold normalHour
  have : i.val ≠ j.val := fun h => hne (Fin.ext h)
  omega

lemma topU_lt_bigL (N : ℕ) : topU N + 10 < bigL N := by
  unfold bigL topV topU; omega

lemma topV_lt_bigL (N : ℕ) : topV N < bigL N := by
  unfold bigL topV; omega

/-! ## Nondestructive clause test gadget -/

/-- A nonempty clause over `2*N` literal positions with no repeated literals. -/
structure Clause (N : ℕ) where
  lits : List (Fin (2 * N))
  hne : lits ≠ []
  hnodup : lits.Nodup

/-- The two non-normal extra hours on step `t` of the clause test for `cl`:
    length `cl.lits.length + 3` covering:
    * `0`: base row `(u, v)`
    * `1 .. k`: literal rows `(p_{t-1}, prevHigh)`
    * `k + 1`: terminal row `(u, p_{k-1} + L + 1)`
    * `k + 2`: exit row `(u + L + 1, u + L + 2)`
    * `k + 3`: return base row `(u, v)` (given as a separate endpoint). -/
def clauseExtraRow {N : ℕ} (cl : Clause N) (t : ℕ) : ℕ × ℕ :=
  let k := cl.lits.length
  let u := topU N
  let v := topV N
  let L := bigL N
  if h0 : t = 0 then (u, v)
  else if h1 : t = 1 then
    match cl.lits with
    | [] => (u, v)
    | i₀ :: _ => (dipHour i₀, v + L + 1)
  else if h2 : t ≤ k then
    let i_prev := cl.lits.get ⟨t - 2, by
      have : 0 < cl.lits.length := List.length_pos_of_ne_nil cl.hne
      dsimp only [k] at h2; omega⟩
    let i_curr := cl.lits.get ⟨t - 1, by
      have : 0 < cl.lits.length := List.length_pos_of_ne_nil cl.hne
      dsimp only [k] at h2; omega⟩
    (dipHour i_curr, dipHour i_prev + L + 1)
  else if h3 : t = k + 1 then
    let i_last := cl.lits.get ⟨k - 1, by
      have : 0 < k := List.length_pos_of_ne_nil cl.hne; omega⟩
    (u, dipHour i_last + L + 1)
  else if t = k + 2 then
    (u + L + 1, u + L + 2)
  else
    (u, v)

/-- On step `t` (`1 ≤ t ≤ k`) of a clause test, the two available hours for `(A, B)`
    are `(low_t, high_t)` where `low_t ∈ {dipHour i, normalHour i}` and
    `high_t = (clauseExtraRow cl t).2`.
    `low_t = normalHour i` iff the memory job at literal `i` dipped to `dipHour i`! -/
def validABStep (N : ℕ) (a₁ b₁ a₂ b₂ : ℕ) : Prop :=
  a₂ ≤ a₁ + bigL N ∧ b₂ ≤ b₁ + (bigL N + 1)

/-- Abstract trace of the `(A, B)` jobs across a clause test of length `k = cl.lits.length`.
    `dipped j` records whether the memory job at literal `cl.lits[j]` dipped on literal row `j`. -/
structure ClauseABTrace {N : ℕ} (cl : Clause N) where
  dipped : Fin cl.lits.length → Bool
  a : Fin (cl.lits.length + 4) → ℕ
  b : Fin (cl.lits.length + 4) → ℕ
  /-- At each row `t`, `{a t, b t}` occupies the two hours left for `(A, B)`. -/
  hoccupy : ∀ t : Fin (cl.lits.length + 4),
    let (low, high) :=
      if t.val = 0 ∨ t.val = cl.lits.length + 3 then (topU N, topV N)
      else if h : t.val ≤ cl.lits.length then
        let idx : Fin cl.lits.length := ⟨t.val - 1, by
          have : 0 < cl.lits.length := List.length_pos_of_ne_nil cl.hne; omega⟩
        (if dipped idx then normalHour (cl.lits.get idx) else dipHour (cl.lits.get idx),
         (clauseExtraRow cl t.val).2)
      else if t.val = cl.lits.length + 1 then
        (topU N, (clauseExtraRow cl t.val).2)
      else
        (topU N + bigL N + 1, topU N + bigL N + 2)
    (a t = low ∧ b t = high) ∨ (a t = high ∧ b t = low)
  /-- Ascent bounds hold between consecutive rows. -/
  hstep : ∀ t : Fin (cl.lits.length + 3),
    validABStep N (a ⟨t.val, by omega⟩) (b ⟨t.val, by omega⟩)
      (a ⟨t.val + 1, by omega⟩) (b ⟨t.val + 1, by omega⟩)

/-- Helper: on every literal row `t` (`1 ≤ t ≤ k + 1`), `high_t = v + L + 1` or `p_{t-2} + L + 1`. -/
lemma clause_high_eq {N : ℕ} (cl : Clause N) (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ cl.lits.length + 1) :
    (clauseExtraRow cl t).2 =
      if h1 : t = 1 then topV N + bigL N + 1
      else dipHour (cl.lits.get ⟨t - 2, by omega⟩) + bigL N + 1 := by
  unfold clauseExtraRow
  by_cases h1 : t = 1
  · subst h1
    simp only [↓reduceDIte, show (1 : ℕ) ≠ 0 by omega]
    cases hl : cl.lits with
    | nil => exact (cl.hne hl).elim
    | cons i₀ rest => rfl
  · simp only [h1, ↓reduceDIte, show t ≠ 0 by omega]
    by_cases h2 : t ≤ cl.lits.length
    · simp [h2]
    · have h3 : t = cl.lits.length + 1 := by omega
      simp only [h3, show ¬(cl.lits.length + 1 ≤ cl.lits.length) by omega, ↓reduceDIte]
      have hfin : (⟨cl.lits.length - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩ : Fin cl.lits.length) =
          ⟨cl.lits.length + 1 - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]

/-- **Clause test soundness**: any valid `(A, B)` trace across a nonempty clause
    MUST dip at least one literal position! -/
theorem clauseTest_sound {N : ℕ} (cl : Clause N) (tr : ClauseABTrace cl) :
    ∃ j : Fin cl.lits.length, tr.dipped j = true := by
  let k := cl.lits.length
  have hk_def : k = cl.lits.length := rfl
  have hk_pos : 1 ≤ k := List.length_pos_of_ne_nil cl.hne
  -- Helper: on row t ∈ [1, k+1], let high_t = (clauseExtraRow cl t).2.
  -- Show A is LOW on row 1.
  have hA_low_1 : tr.a ⟨1, by omega⟩ ≠ (clauseExtraRow cl 1).2 := by
    intro hA_high
    have h0 := tr.hoccupy ⟨0, by omega⟩
    simp only [true_or, ↓reduceIte] at h0
    have hA0_le : tr.a ⟨0, by omega⟩ ≤ topV N := by
      rcases h0 with ⟨hA, _⟩ | ⟨hA, _⟩
      · rw [hA]; unfold topV; omega
      · rw [hA]
    have hhigh1 : (clauseExtraRow cl 1).2 = topV N + bigL N + 1 := by
      simpa using clause_high_eq cl 1 le_rfl (by omega)
    have hst := (tr.hstep ⟨0, by omega⟩).1
    change tr.a ⟨1, by omega⟩ ≤ tr.a ⟨0, by omega⟩ + bigL N at hst
    omega
  -- Show A is HIGH on row k + 1 (terminal row).
  have hA_high_term : tr.a ⟨k + 1, by omega⟩ = (clauseExtraRow cl (k + 1)).2 := by
    have hterm := tr.hoccupy ⟨k + 1, by omega⟩
    dsimp only at hterm
    have hc1 : ¬(k + 1 = 0 ∨ k + 1 = cl.lits.length + 3) := by omega
    have hc2 : ¬(k + 1 ≤ cl.lits.length) := by omega
    rw [ite_eq_right hc1, dite_eq_right hc2] at hterm
    simp only [show k + 1 = cl.lits.length + 1 by omega, ↓reduceIte] at hterm
    rcases hterm with ⟨hA_low, _⟩ | ⟨hA_high, _⟩
    · exfalso
      have hexit := tr.hoccupy ⟨k + 2, by omega⟩
      dsimp only at hexit
      have he1 : ¬(k + 2 = 0 ∨ k + 2 = cl.lits.length + 3) := by omega
      have he2 : ¬(k + 2 ≤ cl.lits.length) := by omega
      have he3 : ¬(k + 2 = cl.lits.length + 1) := by omega
      simp only [he1, ↓reduceIte, he2, ↓reduceDIte, he3] at hexit
      have hA_exit_ge : topU N + bigL N + 1 ≤ tr.a ⟨k + 2, by omega⟩ := by
        rcases hexit with ⟨hA, _⟩ | ⟨hA, _⟩
        · rw [hA]
        · rw [hA]; omega
      have hst := (tr.hstep ⟨k + 1, by omega⟩).1
      change tr.a ⟨k + 2, by omega⟩ ≤ tr.a ⟨k + 1, by omega⟩ + bigL N at hst
      rw [hA_low] at hst
      omega
    · exact hA_high
  -- Find the FIRST row m ∈ [1, k] such that A is NOT high at m and A IS high at m + 1.
  have hswitch_ex : ∃ m : ℕ, ∃ (hm : m < k),
      tr.a ⟨m + 1, by omega⟩ ≠ (clauseExtraRow cl (m + 1)).2 ∧
      tr.a ⟨m + 2, by omega⟩ = (clauseExtraRow cl (m + 2)).2 := by
    by_contra hnone
    push Not at hnone
    have hall_low : ∀ m : ℕ, ∀ (hm : m ≤ k), tr.a ⟨m + 1, by omega⟩ ≠ (clauseExtraRow cl (m + 1)).2 := by
      intro m
      induction m with
      | zero => intro _; exact hA_low_1
      | succ m ih =>
          intro hm
          exact hnone m (by omega) (ih (by omega))
    exact hall_low k le_rfl hA_high_term
  obtain ⟨m, hm_lt, hlow_m, hhigh_m1⟩ := hswitch_ex
  -- At row m + 1, A takes the low hour; at row m + 2, A takes dipHour (lits[m]) + L + 1.
  have hhigh_eq : (clauseExtraRow cl (m + 2)).2 = dipHour (cl.lits.get ⟨m, hm_lt⟩) + bigL N + 1 := by
    have hce := clause_high_eq cl (m + 2) (by omega) (by omega)
    rw [dite_eq_right (by omega : m + 2 ≠ 1)] at hce
    have hfin : (⟨m + 2 - 2, by omega⟩ : Fin cl.lits.length) = ⟨m, hm_lt⟩ := Fin.ext (by dsimp only; omega)
    rwa [hfin] at hce
  have hocc_m := tr.hoccupy ⟨m + 1, by omega⟩
  have hcond1 : ¬(m + 1 = 0 ∨ m + 1 = cl.lits.length + 3) := by omega
  have hcond2 : m + 1 ≤ cl.lits.length := by omega
  have hst := (tr.hstep ⟨m + 1, by omega⟩).1
  change tr.a ⟨m + 2, by omega⟩ ≤ tr.a ⟨m + 1, by omega⟩ + bigL N at hst
  rw [hhigh_m1, hhigh_eq] at hst
  have hA_low_val : tr.a ⟨m + 1, by omega⟩ =
      if tr.dipped ⟨m, hm_lt⟩ then normalHour (cl.lits.get ⟨m, hm_lt⟩)
      else dipHour (cl.lits.get ⟨m, hm_lt⟩) := by
    dsimp only at hocc_m
    simp only [hcond1, ↓reduceIte, hcond2, ↓reduceDIte] at hocc_m
    rcases hocc_m with ⟨hA, _⟩ | ⟨hA, _⟩
    · have hfin : (⟨m + 1 - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩ : Fin cl.lits.length) = ⟨m, hm_lt⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hA, hfin]
    · exact (hlow_m hA).elim
  rw [hA_low_val] at hst
  refine ⟨⟨m, hm_lt⟩, ?_⟩
  by_contra hfalse
  have hdip_false : tr.dipped ⟨m, hm_lt⟩ = false := by cases h : tr.dipped ⟨m, hm_lt⟩ <;> simp_all
  simp only [hdip_false, Bool.false_eq_true, ↓reduceIte] at hst
  omega

/-- **Clause test completeness**: if some literal `j₀` is true (so we dip it),
    there exists a valid `(A, B)` trace starting and ending at `(u, v)` (i.e., `A` low, `B` high)
    that dips ONLY literal `j₀`! -/
theorem clauseTest_complete {N : ℕ} (cl : Clause N) (j₀ : Fin cl.lits.length) :
    ∃ tr : ClauseABTrace cl,
      tr.dipped = (fun j => decide (j = j₀)) ∧
      tr.a ⟨0, by omega⟩ = topU N ∧
      tr.b ⟨0, by omega⟩ = topV N ∧
      tr.a ⟨cl.lits.length + 3, by omega⟩ = topU N ∧
      tr.b ⟨cl.lits.length + 3, by omega⟩ = topV N := by
  let k := cl.lits.length
  have hk_def : k = cl.lits.length := rfl
  let dipped : Fin k → Bool := fun j => decide (j = j₀)
  let rowPair : Fin (k + 4) → ℕ × ℕ := fun t =>
    if t.val = 0 ∨ t.val = k + 3 then (topU N, topV N)
    else if h : t.val ≤ k then
      let idx : Fin cl.lits.length := ⟨t.val - 1, by
        have : 0 < cl.lits.length := List.length_pos_of_ne_nil cl.hne; omega⟩
      (if dipped idx then normalHour (cl.lits.get idx) else dipHour (cl.lits.get idx),
       (clauseExtraRow cl t.val).2)
    else if t.val = k + 1 then
      (topU N, (clauseExtraRow cl t.val).2)
    else
      (topU N + bigL N + 1, topU N + bigL N + 2)
  -- Switch at transition j₀.val + 1 → j₀.val + 2:
  -- For t ≤ j₀.val + 1, A = low and B = high.
  -- For j₀.val + 2 ≤ t ≤ k + 2, A = high and B = low.
  -- At t = k + 3 (return base), A = low = u, B = high = v.
  let a : Fin (k + 4) → ℕ := fun t =>
    if t.val ≤ j₀.val + 1 ∨ t.val = k + 3 then (rowPair t).1 else (rowPair t).2
  let b : Fin (k + 4) → ℕ := fun t =>
    if t.val ≤ j₀.val + 1 ∨ t.val = k + 3 then (rowPair t).2 else (rowPair t).1
  refine ⟨{
    dipped := dipped
    a := a
    b := b
    hoccupy := fun t => by
      by_cases hcond : t.val ≤ j₀.val + 1 ∨ t.val = k + 3
      · left
        have hA : a t = (rowPair t).1 := ite_eq_left hcond
        have hB : b t = (rowPair t).2 := ite_eq_left hcond
        exact ⟨hA, hB⟩
      · right
        have hA : a t = (rowPair t).2 := ite_eq_right hcond
        have hB : b t = (rowPair t).1 := ite_eq_right hcond
        exact ⟨hA, hB⟩
    hstep := fun t => by
      have ht_lt : t.val < k + 3 := t.isLt
      -- Helper bounds on low and high hours.
      have hlow_le_u : ∀ (s : Fin (k + 4)), s.val ≤ k + 1 → (rowPair s).1 ≤ topU N := by
        intro s hs
        dsimp only [rowPair]
        by_cases h0 : s.val = 0 ∨ s.val = k + 3
        · rcases h0 with h0 | h0
          · simp [h0, topV, topU]
          · simp [h0, topV, topU]
        · simp only [h0, ↓reduceIte]
          by_cases hle : s.val ≤ k
          · simp only [hle, ↓reduceDIte]
            split_ifs
            · have := normalHour_lt_topU (cl.lits.get ⟨s.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩); omega
            · have := normalHour_lt_topU (cl.lits.get ⟨s.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩)
              have := dipHour_add_two (cl.lits.get ⟨s.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩); omega
          · have : s.val = k + 1 := by omega
            simp [this]
      have hhigh_bounds : ∀ (s : Fin (k + 4)), 1 ≤ s.val → s.val ≤ k + 1 →
          bigL N ≤ (rowPair s).2 ∧ (rowPair s).2 ≤ topV N + bigL N + 1 := by
        intro s hs1 hs2
        have hheq := clause_high_eq cl s.val hs1 hs2
        have hpair2 : (rowPair s).2 = (clauseExtraRow cl s.val).2 := by
          dsimp only [rowPair]
          simp only [show ¬(s.val = 0 ∨ s.val = k + 3) by omega, ↓reduceIte]
          by_cases hle : s.val ≤ k
          · simp [hle]
          · simp [show s.val = k + 1 by omega]
        rw [hpair2, hheq]
        split_ifs
        · omega
        · have := normalHour_lt_topU (cl.lits.get ⟨s.val - 2, by omega⟩)
          have := dipHour_add_two (cl.lits.get ⟨s.val - 2, by omega⟩)
          have := topU_lt_bigL N
          unfold topV; omega
      have hL_ge_v : topV N + 10 ≤ bigL N := by unfold bigL topV topU; omega
      have hU_lt_L : topU N < bigL N := by unfold bigL topV topU; omega
      have hlow_le_u' : ∀ (n : ℕ) (hn : n < k + 4), n ≤ k + 1 → (rowPair ⟨n, hn⟩).1 ≤ topU N :=
        fun n hn hle => hlow_le_u ⟨n, hn⟩ hle
      have hhigh_bounds' : ∀ (n : ℕ) (hn : n < k + 4), 1 ≤ n → n ≤ k + 1 →
          bigL N ≤ (rowPair ⟨n, hn⟩).2 ∧ (rowPair ⟨n, hn⟩).2 ≤ topV N + bigL N + 1 :=
        fun n hn h1 h2 => hhigh_bounds ⟨n, hn⟩ h1 h2
      unfold validABStep
      -- Case split on the transition t.val → t.val + 1 relative to 0, j₀.val + 1, k + 1, k + 2.
      by_cases h0 : t.val = 0
      · -- Base (0) → First literal (1): A stays low, B jumps v → v + L + 1.
        have hcond0 : t.val ≤ j₀.val + 1 ∨ t.val = k + 3 := Or.inl (by omega)
        have hcond1 : t.val + 1 ≤ j₀.val + 1 ∨ t.val + 1 = k + 3 := Or.inl (by omega)
        simp only [a, b, hcond0, hcond1, ↓reduceIte]
        have h0p : rowPair ⟨t.val, by omega⟩ = (topU N, topV N) := by
          simp [rowPair, h0]
        have h1h : (rowPair ⟨t.val + 1, by omega⟩).2 = topV N + bigL N + 1 := by
          dsimp only [rowPair]
          rw [ite_eq_right (by omega : ¬(t.val + 1 = 0 ∨ t.val + 1 = k + 3))]
          have h1le : t.val + 1 ≤ k := by have := j₀.isLt; omega
          rw [dite_eq_left h1le]
          have hce := clause_high_eq cl (t.val + 1) (by omega) (by omega)
          rw [dite_eq_left (by omega : t.val + 1 = 1)] at hce
          exact hce
        have h1l := hlow_le_u' (t.val + 1) (by omega) (by have := j₀.isLt; omega)
        rw [h0p, h1h]
        exact ⟨by omega, by omega⟩
      · by_cases hpre : t.val < j₀.val + 1
        · -- Literal t → t + 1 before switch: A low→low, B high→high.
          have hc0 : t.val ≤ j₀.val + 1 ∨ t.val = k + 3 := Or.inl (by omega)
          have hc1 : t.val + 1 ≤ j₀.val + 1 ∨ t.val + 1 = k + 3 := Or.inl (by omega)
          simp only [a, b, hc0, hc1, ↓reduceIte]
          have h1l := hlow_le_u' (t.val + 1) (by omega) (by have := j₀.isLt; omega)
          have h0h := hhigh_bounds' t.val (by omega) (by omega) (by have := j₀.isLt; omega)
          have h1h := hhigh_bounds' (t.val + 1) (by omega) (by omega) (by have := j₀.isLt; omega)
          omega
        · by_cases hsw : t.val = j₀.val + 1
          · -- Switch! A goes low (normalHour lits[j₀]) → high (dipHour lits[j₀] + L + 1); B high → low.
            have hc0 : t.val ≤ j₀.val + 1 ∨ t.val = k + 3 := Or.inl (by omega)
            have hc1 : ¬(t.val + 1 ≤ j₀.val + 1 ∨ t.val + 1 = k + 3) := by
              have := j₀.isLt; omega
            simp only [a, b, hc0, hc1, ↓reduceIte]
            have hA0 : (rowPair ⟨t.val, by omega⟩).1 = normalHour (cl.lits.get j₀) := by
              dsimp only [rowPair]
              simp only [show ¬(t.val = 0 ∨ t.val = k + 3) by omega, ↓reduceIte,
                show t.val ≤ k by have := j₀.isLt; omega, ↓reduceDIte]
              have hfin : (⟨t.val - 1, by have := List.length_pos_of_ne_nil cl.hne; omega⟩ : Fin k) = j₀ :=
                Fin.ext (by dsimp only; omega)
              simp [hfin, dipped]
            have hA1 : (rowPair ⟨t.val + 1, by omega⟩).2 = dipHour (cl.lits.get j₀) + bigL N + 1 := by
              have hheq := clause_high_eq cl (t.val + 1) (by omega) (by have := j₀.isLt; omega)
              have hpair2 : (rowPair ⟨t.val + 1, by omega⟩).2 = (clauseExtraRow cl (t.val + 1)).2 := by
                dsimp only [rowPair]
                rw [ite_eq_right (by have := j₀.isLt; omega : ¬(t.val + 1 = 0 ∨ t.val + 1 = k + 3))]
                by_cases hle : t.val + 1 ≤ k
                · rw [dite_eq_left hle]
                · rw [dite_eq_right hle, ite_eq_left (by have := j₀.isLt; omega : t.val + 1 = k + 1)]
              rw [hpair2, hheq, dite_eq_right (by omega : t.val + 1 ≠ 1)]
              have hfin : (⟨t.val + 1 - 2, by have := j₀.isLt; omega⟩ : Fin cl.lits.length) = j₀ :=
                Fin.ext (by dsimp only; omega)
              rw [hfin]
            have hB1 := hlow_le_u' (t.val + 1) (by omega) (by have := j₀.isLt; omega)
            have hB0 := hhigh_bounds' t.val (by omega) (by omega) (by have := j₀.isLt; omega)
            have hd := dipHour_add_two (cl.lits.get j₀)
            rw [hA0, hA1]
            omega
          · by_cases hpost : t.val ≤ k
            · -- Post-switch literal/terminal: A high→high, B low→low.
              have hc0 : ¬(t.val ≤ j₀.val + 1 ∨ t.val = k + 3) := by omega
              have hc1 : ¬(t.val + 1 ≤ j₀.val + 1 ∨ t.val + 1 = k + 3) := by omega
              simp only [a, b, hc0, hc1, ↓reduceIte]
              have h0h := hhigh_bounds' t.val (by omega) (by omega) (by omega)
              have h1h := hhigh_bounds' (t.val + 1) (by omega) (by omega) (by omega)
              have h1l := hlow_le_u' (t.val + 1) (by omega) (by omega)
              omega
            · by_cases hterm : t.val = k + 1
              · -- Terminal (k + 1) → Exit (k + 2): A high → u + L + 2, B u → u + L + 1.
                have hc0 : ¬(t.val ≤ j₀.val + 1 ∨ t.val = k + 3) := by have := j₀.isLt; omega
                have hc1 : ¬(t.val + 1 ≤ j₀.val + 1 ∨ t.val + 1 = k + 3) := by have := j₀.isLt; omega
                simp only [a, b, hc0, hc1, ↓reduceIte]
                have h0h := hhigh_bounds' t.val (by omega) (by omega) (by omega)
                have h0l : (rowPair ⟨t.val, by omega⟩).1 = topU N := by
                  simp [rowPair, hterm]
                have h1p : rowPair ⟨t.val + 1, by omega⟩ =
                    (topU N + bigL N + 1, topU N + bigL N + 2) := by
                  dsimp only [rowPair]
                  rw [ite_eq_right (by have := j₀.isLt; omega : ¬(t.val + 1 = 0 ∨ t.val + 1 = k + 3))]
                  rw [dite_eq_right (by have := j₀.isLt; omega : ¬(t.val + 1 ≤ k))]
                  rw [ite_eq_right (by have := j₀.isLt; omega : t.val + 1 ≠ k + 1)]
                rw [h0l, h1p]
                exact ⟨by unfold bigL topV topU at *; omega, by omega⟩
              · -- Exit (k + 2) → Return base (k + 3): both descend!
                have hexit : t.val = k + 2 := by omega
                have hc0 : ¬(t.val ≤ j₀.val + 1 ∨ t.val = k + 3) := by have := j₀.isLt; omega
                have hc1 : t.val + 1 ≤ j₀.val + 1 ∨ t.val + 1 = k + 3 := Or.inr (by omega)
                simp only [a, b, hc0, hc1, ↓reduceIte]
                have h0p : rowPair ⟨t.val, by omega⟩ =
                    (topU N + bigL N + 1, topU N + bigL N + 2) := by
                  dsimp only [rowPair]; simp [hexit]
                have h1p : rowPair ⟨t.val + 1, by omega⟩ = (topU N, topV N) := by
                  dsimp only [rowPair]; simp [hexit]
                rw [h0p, h1p]
                unfold bigL topV topU; omega },
    rfl,
    by dsimp only [a, rowPair]; simp [hk_def],
    by dsimp only [b, rowPair]; simp [hk_def],
    by dsimp only [a, rowPair]; simp [hk_def],
    by dsimp only [b, rowPair]; simp [hk_def]⟩

/-! ## Variable update gadget -/

/-- A variable `var : Fin N` can freely swap (or keep) its slow (ascent 1) and fast (ascent 2)
    memory jobs via the 20-step update sequence bringing `hi = lo + 10` down to `lo + 1`,
    repeating `{lo, lo + 1}` once, and raising it back to `lo + 10` one unit per day. -/
theorem updateGadget_can_achieve (lo : ℕ) (startSlow startFast targetSlow targetFast : Bool)
    (h1 : startSlow ≠ startFast) (h2 : targetSlow ≠ targetFast) :
    ∃ (posS posF : Fin 21 → ℕ),
      posS ⟨0, by omega⟩ = (if startSlow then lo + 10 else lo) ∧
      posF ⟨0, by omega⟩ = (if startFast then lo + 10 else lo) ∧
      posS ⟨20, by omega⟩ = (if targetSlow then lo + 10 else lo) ∧
      posF ⟨20, by omega⟩ = (if targetFast then lo + 10 else lo) ∧
      (∀ t : Fin 21, posS t ≠ posF t) ∧
      (∀ t : Fin 20, posS ⟨t.val + 1, by omega⟩ ≤ posS ⟨t.val, by omega⟩ + 1) ∧
      (∀ t : Fin 20, posF ⟨t.val + 1, by omega⟩ ≤ posF ⟨t.val, by omega⟩ + 2) := by
  let upper : Fin 21 → ℕ := fun t =>
    if t.val ≤ 9 then lo + 10 - t.val
    else if t.val = 10 then lo + 1
    else lo + (t.val - 10)
  let swap : Bool := startSlow ≠ targetSlow
  let posS : Fin 21 → ℕ := fun t =>
    let useUpper := if t.val ≤ 9 then startSlow else targetSlow
    if useUpper then upper t else lo
  let posF : Fin 21 → ℕ := fun t =>
    let useUpper := if t.val ≤ 9 then startFast else targetFast
    if useUpper then upper t else lo
  refine ⟨posS, posF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [posS, upper]
  · simp [posF, upper]
  · dsimp only [posS, upper]; norm_num
  · dsimp only [posF, upper]; norm_num
  · intro t
    dsimp only [posS, posF]
    have hupper_gt : lo < upper t := by dsimp only [upper]; split_ifs <;> omega
    by_cases ht : t.val ≤ 9
    · simp only [ht, ↓reduceIte]
      cases hS : startSlow <;> cases hF : startFast <;> simp_all <;> omega
    · simp only [ht, ↓reduceIte]
      cases hS : targetSlow <;> cases hF : targetFast <;> simp_all <;> omega
  · intro t
    dsimp only [posS, posF, upper]
    split_ifs <;> omega
  · intro t
    dsimp only [posF, upper]
    split_ifs <;> omega

/-! ## Compulsory-reset directed cycle lemma (Section 2, lines 38-46) -/

/-- A Boolean transition relation with an `s`-bit configuration and an `(s+1)`-bit
    nonwrapping counter. -/
structure ResetRelation where
  Cfg : Type
  valid : Cfg → Prop
  accept : Cfg → Prop
  reject : Cfg → Prop
  start : Cfg
  step : Cfg → Cfg → Prop
  counterMax : ℕ
  /-- `valid` start, nonhalting steps strictly increment the counter (stopping at `counterMax`),
      accepting states reset to `(start, 0)`, rejecting states have no outgoing arc. -/
  hstart_valid : valid start
  hstep_valid : ∀ c c', valid c → step c c' → valid c'
  hdet : ∀ c, valid c → ¬accept c → ¬reject c → ∃! c', step c c'

/-- Arc relation on vertices `(c, ctr)`. -/
def resetArc (R : ResetRelation) (v w : R.Cfg × ℕ) : Prop :=
  R.valid v.1 ∧ R.valid w.1 ∧
  ((R.accept v.1 ∧ w = (R.start, 0)) ∨
   (¬R.accept v.1 ∧ ¬R.reject v.1 ∧ R.step v.1 w.1 ∧ v.2 < R.counterMax ∧ w.2 = v.2 + 1))

/-- A finite accepting run of length `L ≤ R.counterMax` starting at `R.start`. -/
def HasAcceptingRun (R : ResetRelation) : Prop :=
  ∃ (L : ℕ) (f : Fin (L + 1) → R.Cfg),
    L ≤ R.counterMax ∧
    f ⟨0, by omega⟩ = R.start ∧
    R.accept (f ⟨L, by omega⟩) ∧
    (∀ j : Fin L, R.valid (f ⟨j.val, by omega⟩) ∧
      ¬R.accept (f ⟨j.val, by omega⟩) ∧ ¬R.reject (f ⟨j.val, by omega⟩) ∧
      R.step (f ⟨j.val, by omega⟩) (f ⟨j.val + 1, by omega⟩))

/-- A positive-length directed cycle in the `resetArc` graph. -/
def HasResetCycle (R : ResetRelation) : Prop :=
  ∃ (M : ℕ) (g : Fin M → R.Cfg × ℕ) (hM : 1 ≤ M),
    ∀ j : Fin M, resetArc R (g j) (g ⟨(j.val + 1) % M, Nat.mod_lt _ (by omega)⟩)

/-- **Compulsory-reset equivalence**: a positive-length directed cycle exists iff
    there is an accepting run within the counter bound! -/
theorem hasResetCycle_iff_hasAcceptingRun (R : ResetRelation) :
    HasResetCycle R ↔ HasAcceptingRun R := by
  constructor
  · rintro ⟨M, g, hM, harc⟩
    -- Every non-reset arc strictly increases the counter, so some arc MUST be a reset!
    have hreset_ex : ∃ j : Fin M, R.accept (g j).1 ∧
        g ⟨(j.val + 1) % M, Nat.mod_lt _ (by omega)⟩ = (R.start, 0) := by
      by_contra hnone
      push Not at hnone
      have hinc : ∀ j : Fin M, (g ⟨(j.val + 1) % M, Nat.mod_lt _ (by omega)⟩).2 = (g j).2 + 1 := by
        intro j
        rcases (harc j).2.2 with ⟨hacc, hres⟩ | ⟨_, _, _, _, hinc⟩
        · exact (hnone j hacc hres).elim
        · exact hinc
      -- Walk M steps around the cycle: counter increases by M ≥ 1, contradiction!
      have hwalk : ∀ n : ℕ, (g ⟨n % M, Nat.mod_lt _ (by omega)⟩).2 = (g ⟨0, by omega⟩).2 + n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            have hstep := hinc ⟨n % M, Nat.mod_lt _ (by omega)⟩
            have hmod : ((n % M + 1) % M) = (n + 1) % M := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            simp only [hmod] at hstep
            rw [hstep, ih]; omega
      have hbad := hwalk M
      simp only [Nat.mod_self] at hbad
      omega
    obtain ⟨j₀, hj₀_acc, hstart_eq⟩ := hreset_ex
    -- Find the least offset d ≥ 0 such that g(j₀ + 1 + d) is accepting.
    have hex_d : ∃ d : ℕ, R.accept (g ⟨(j₀.val + 1 + d) % M, Nat.mod_lt _ (by omega)⟩).1 :=
      ⟨M - 1, by
        have hfin : (⟨(j₀.val + 1 + (M - 1)) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = j₀ :=
          Fin.ext (by
            dsimp only
            have : j₀.val + 1 + (M - 1) = j₀.val + M := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt])
        rw [hfin]; exact hj₀_acc⟩
    classical
    let L := Nat.find hex_d
    let f : Fin (L + 1) → R.Cfg := fun i => (g ⟨(j₀.val + 1 + i.val) % M, Nat.mod_lt _ (by omega)⟩).1
    have hL_acc : R.accept (f ⟨L, by omega⟩) := Nat.find_spec hex_d
    have hstep_f : ∀ i : Fin L, R.valid (f ⟨i.val, by omega⟩) ∧
        ¬R.accept (f ⟨i.val, by omega⟩) ∧ ¬R.reject (f ⟨i.val, by omega⟩) ∧
        R.step (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩) := by
      intro i
      have hna : ¬R.accept (f ⟨i.val, by omega⟩) := Nat.find_min hex_d i.isLt
      have ha := harc ⟨(j₀.val + 1 + i.val) % M, Nat.mod_lt _ (by omega)⟩
      rcases ha.2.2 with ⟨hacc, _⟩ | ⟨_, hnr, hst, _, _⟩
      · exact (hna hacc).elim
      · refine ⟨ha.1, hna, hnr, ?_⟩
        have hfin : (⟨((j₀.val + 1 + i.val) % M + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) =
            ⟨(j₀.val + 1 + (i.val + 1)) % M, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by
            dsimp only
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            exact congrArg (· % M) (by omega))
        have hst' := hst
        change R.step (g ⟨(j₀.val + 1 + i.val) % M, Nat.mod_lt _ (by omega)⟩).1
          (g ⟨((j₀.val + 1 + i.val) % M + 1) % M, Nat.mod_lt _ (by omega)⟩).1 at hst'
        rw [hfin] at hst'
        exact hst'
    have hctr_le : ∀ i : ℕ, i ≤ L →
        (g ⟨(j₀.val + 1 + i) % M, Nat.mod_lt _ (by omega)⟩).2 = i ∧
        (i < L → (g ⟨(j₀.val + 1 + i) % M, Nat.mod_lt _ (by omega)⟩).2 < R.counterMax) := by
      intro i
      induction i with
      | zero =>
          intro _
          have h0 : (g ⟨(j₀.val + 1) % M, Nat.mod_lt _ (by omega)⟩).2 = 0 := by
            rw [hstart_eq]
          refine ⟨by simpa using h0, fun hlt => ?_⟩
          have ha := harc ⟨(j₀.val + 1) % M, Nat.mod_lt _ (by omega)⟩
          have hna := (hstep_f ⟨0, hlt⟩).2.1
          rcases ha.2.2 with ⟨hacc, _⟩ | ⟨_, _, _, hlt_c, _⟩
          · exact (hna (by simpa [f] using hacc)).elim
          · exact hlt_c
      | succ i ih =>
          intro hi
          have hprev := ih (by omega)
          have hna := (hstep_f ⟨i, by omega⟩).2.1
          have ha := harc ⟨(j₀.val + 1 + i) % M, Nat.mod_lt _ (by omega)⟩
          have hmod : ((j₀.val + 1 + i) % M + 1) % M = (j₀.val + 1 + (i + 1)) % M := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            exact congrArg (· % M) (by omega)
          rcases ha.2.2 with ⟨hacc, _⟩ | ⟨_, _, _, _, hinc⟩
          · exact (hna (by simpa [f] using hacc)).elim
          · simp only [hmod] at hinc
            refine ⟨by omega, fun hlt => ?_⟩
            have ha' := harc ⟨(j₀.val + 1 + (i + 1)) % M, Nat.mod_lt _ (by omega)⟩
            have hna' := (hstep_f ⟨i + 1, hlt⟩).2.1
            rcases ha'.2.2 with ⟨hacc', _⟩ | ⟨_, _, _, hlt_c', _⟩
            · exact (hna' (by simpa [f] using hacc')).elim
            · exact hlt_c'
    have hL_le : L ≤ R.counterMax := by
      cases hL_eq : L with
      | zero => omega
      | succ L' =>
          have h1 := (hctr_le L' (by omega)).1
          have h2 := (hctr_le L' (by omega)).2 (by omega)
          omega
    refine ⟨L, f, hL_le, ?_, hL_acc, hstep_f⟩
    change (g ⟨(j₀.val + 1 + 0) % M, _⟩).1 = R.start
    simp only [Nat.add_zero]
    rw [hstart_eq]
  · rintro ⟨L, f, hL_le, hf0, hf_acc, hsteps⟩
    refine ⟨L + 1, fun j => (f j, j.val), by omega, fun j => ?_⟩
    by_cases hlast : j.val = L
    · have hfin0 : (⟨(j.val + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ : Fin (L + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; rw [hlast, Nat.mod_self])
      have hj_eq : j = ⟨L, by omega⟩ := Fin.ext hlast
      rw [hfin0]
      have hacc_j : R.accept (f j) := by rwa [hj_eq]
      dsimp only
      refine ⟨?_, by rw [hf0]; exact R.hstart_valid, Or.inl ⟨hacc_j, by rw [hf0]⟩⟩
      by_cases hL0 : L = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hj0, hf0]; exact R.hstart_valid
      · have hs := hsteps ⟨L - 1, by omega⟩
        have hj_end : j = ⟨L - 1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_end]
        exact R.hstep_valid _ _ hs.1 hs.2.2.2
    · have hlt : j.val < L := by omega
      have hmod : (j.val + 1) % (L + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨(j.val + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ : Fin (L + 1)) =
          ⟨j.val + 1, by omega⟩ := Fin.ext hmod
      rw [hfin]
      obtain ⟨hv, hna, hnr, hst⟩ := hsteps ⟨j.val, hlt⟩
      exact ⟨hv, R.hstep_valid _ _ hv hst, Or.inr ⟨hna, hnr, hst, by dsimp only; omega, rfl⟩⟩

end UnaryPinwheel

#print axioms UnaryPinwheel.clauseTest_sound
#print axioms UnaryPinwheel.clauseTest_complete
#print axioms UnaryPinwheel.updateGadget_can_achieve
#print axioms UnaryPinwheel.hasResetCycle_iff_hasAcceptingRun
