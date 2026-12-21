/-
  LReadCollapse.lean
  Pure-Std Lean 4 (v4.36.0) formalization of:
  - Check patterns, canonical collapse, and exact invertibility (Lemma 2)
  - Good-burst invariance and good-trajectory induction (Lemma 3)
-/
import LReadChannel
import LReadFineWilf

namespace LRead

/-! ## Section 1: Parameters `d0`, `LMin`, and Basic Arithmetic -/

/-- Threshold for good vs bad bursts: d0 = ceil(t/2) = (t + 1) / 2. -/
def d0 (t : Nat) : Nat := (t + 1) / 2

/-- Minimum check-pattern length for period p: L_min(p) = l - 1 - d0 + p. -/
def LMin (l t p : Nat) : Nat := l - 1 - d0 t + p

theorem two_mul_d0_le (t : Nat) : 2 * d0 t ≤ t + 1 := by
  unfold d0
  omega

theorem two_mul_d0_le_sub_one {l t : Nat} (ht : t + 2 ≤ l) : 2 * d0 t ≤ l - 1 := by
  unfold d0
  omega

theorem two_mul_d0_succ_gt (t : Nat) : t < 2 * (d0 t + 1) := by
  unfold d0
  omega

theorem LMin_mono {l t p1 p2 : Nat} (h : p1 ≤ p2) : LMin l t p1 ≤ LMin l t p2 := by
  unfold LMin
  omega

theorem LMin_ge_add {l t p p' : Nat} (ht : t + 2 ≤ l) (hp' : p' ≤ d0 t) :
    p + p' ≤ LMin l t p := by
  have h2 := two_mul_d0_le_sub_one ht
  unfold LMin
  omega

theorem LMin_sub_two_ge {l t p p' : Nat} (ht : t + 2 ≤ l) (hp' : p' ≤ d0 t) :
    p + p' - 2 ≤ LMin l t p - 2 := by
  have h := LMin_ge_add (l := l) (t := t) (p := p) ht hp'
  omega

theorem LMin_add_sub_one_lt_two_l {l t p : Nat} (ht : t + 2 ≤ l) (hp : p ≤ d0 t) :
    LMin l t p + p - 1 < 2 * l := by
  have h2 := two_mul_d0_le_sub_one ht
  unfold LMin
  omega

/-! ## Section 2: CheckPattern, IsCheckPattern, and Computable Enumeration -/

/-- A check pattern [i, j) with minimal period p. -/
structure CheckPattern where
  i : Nat
  j : Nat
  p : Nat
  deriving DecidableEq, Repr

def CheckPattern.len (P : CheckPattern) : Nat := P.j - P.i

def overlapLen (P1 P2 : CheckPattern) : Nat :=
  min P1.j P2.j - max P1.i P2.i

def IsLeftMaximal {q : Nat} (w : Word q) (i p : Nat) : Prop :=
  i = 0 ∨ ∀ (h1 : i - 1 < w.length) (h2 : i - 1 + p < w.length),
    w[i - 1]'h1 ≠ w[i - 1 + p]'h2

def IsRightMaximal {q : Nat} (w : Word q) (j p : Nat) : Prop :=
  j = w.length ∨ ∀ (h1 : j - p < w.length) (h2 : j < w.length),
    w[j - p]'h1 ≠ w[j]'h2

/-- P = [i, j) is an inclusion-maximal check pattern of w with minimal period p in 1..d0 t. -/
def IsCheckPattern {q : Nat} (l t : Nat) (w : Word q) (P : CheckPattern) : Prop :=
  P.i < P.j ∧ P.j ≤ w.length ∧
  1 ≤ P.p ∧ P.p ≤ d0 t ∧
  LMin l t P.p ≤ P.j - P.i ∧
  HasPeriod (slice w P.i P.j) P.p ∧
  (∀ p', 1 ≤ p' → p' < P.p → ¬ HasPeriod (slice w P.i P.j) p') ∧
  IsLeftMaximal w P.i P.p ∧
  IsRightMaximal w P.j P.p

theorem isCheckPattern_maximal {q : Nat} (l t : Nat) (w : Word q) (P : CheckPattern)
    (ht : t + 2 ≤ l) (hP : IsCheckPattern l t w P)
    (i' j' : Nat) (hi' : i' ≤ P.i) (hj' : P.j ≤ j') (hj'len : j' ≤ w.length)
    (hper : HasPeriod (slice w i' j') P.p) :
    i' = P.i ∧ j' = P.j := by
  rcases hP with ⟨hij, hjw, hp1, hpd0, hlen, _, _, hlm, hrm⟩
  have h2d0 := two_mul_d0_le_sub_one ht
  have hp_lt : P.p < P.j - P.i := by
    unfold LMin at hlen
    omega
  constructor
  · if hne : i' = P.i then
      exact hne
    else
      have hlt : i' < P.i := by omega
      rcases hlm with h0 | hne_elem
      · omega
      · have h1 : P.i - 1 < w.length := by omega
        have h2 : P.i - 1 + P.p < w.length := by omega
        have heq := hper.2 (P.i - 1 - i') (by rw [slice_length w i' j' hj'len]; omega)
        rw [slice_getElem, slice_getElem] at heq
        have hidx1 : i' + (P.i - 1 - i') = P.i - 1 := by omega
        have hidx2 : i' + (P.i - 1 - i' + P.p) = P.i - 1 + P.p := by omega
        simp only [hidx1, hidx2] at heq
        exact (hne_elem h1 h2 heq).elim
  · if hne : j' = P.j then
      exact hne
    else
      have hlt : P.j < j' := by omega
      rcases hrm with hlen_eq | hne_elem
      · omega
      · have h1 : P.j - P.p < w.length := by omega
        have h2 : P.j < w.length := by omega
        have heq := hper.2 (P.j - P.p - i') (by rw [slice_length w i' j' hj'len]; omega)
        rw [slice_getElem, slice_getElem] at heq
        have hidx1 : i' + (P.j - P.p - i') = P.j - P.p := by omega
        have hidx2 : i' + (P.j - P.p - i' + P.p) = P.j := by omega
        simp only [hidx1, hidx2] at heq
        exact (hne_elem h1 h2 heq).elim

def isLeftMaximalB {q : Nat} (w : Word q) (i p : Nat) : Bool :=
  decide (i = 0) ||
    if h : i - 1 < w.length ∧ i - 1 + p < w.length then
      decide (w[i - 1]'h.1 ≠ w[i - 1 + p]'h.2)
    else true

def isRightMaximalB {q : Nat} (w : Word q) (j p : Nat) : Bool :=
  decide (j = w.length) ||
    if h : j - p < w.length ∧ j < w.length then
      decide (w[j - p]'h.1 ≠ w[j]'h.2)
    else true

theorem isLeftMaximalB_eq_true_iff {q : Nat} (w : Word q) (i p : Nat) :
    isLeftMaximalB w i p = true ↔ IsLeftMaximal w i p := by
  unfold isLeftMaximalB IsLeftMaximal
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with rfl | h
    · exact Or.inl rfl
    · right
      intro h1 h2
      simp only [h1, h2, and_self, ↓reduceDIte, decide_eq_true_eq] at h
      exact h
  · intro h
    rcases h with rfl | h
    · exact Or.inl rfl
    · right
      by_cases hcond : i - 1 < w.length ∧ i - 1 + p < w.length
      · simp only [hcond.1, hcond.2, and_self, ↓reduceDIte, decide_eq_true_eq]
        exact h hcond.1 hcond.2
      · simp only [hcond, ↓reduceDIte]

theorem isRightMaximalB_eq_true_iff {q : Nat} (w : Word q) (j p : Nat) :
    isRightMaximalB w j p = true ↔ IsRightMaximal w j p := by
  unfold isRightMaximalB IsRightMaximal
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with rfl | h
    · exact Or.inl rfl
    · right
      intro h1 h2
      simp only [h1, h2, and_self, ↓reduceDIte, decide_eq_true_eq] at h
      exact h
  · intro h
    rcases h with rfl | h
    · exact Or.inl rfl
    · right
      by_cases hcond : j - p < w.length ∧ j < w.length
      · simp only [hcond.1, hcond.2, and_self, ↓reduceDIte, decide_eq_true_eq]
        exact h hcond.1 hcond.2
      · simp only [hcond, ↓reduceDIte]

def isCheckPatternB {q : Nat} (l t : Nat) (w : Word q) (P : CheckPattern) : Bool :=
  decide (P.i < P.j) &&
  decide (P.j ≤ w.length) &&
  decide (1 ≤ P.p) &&
  decide (P.p ≤ d0 t) &&
  decide (LMin l t P.p ≤ P.j - P.i) &&
  hasPeriodB (slice w P.i P.j) P.p &&
  (List.range P.p).all (fun p' =>
    if 1 ≤ p' then !hasPeriodB (slice w P.i P.j) p' else true) &&
  isLeftMaximalB w P.i P.p &&
  isRightMaximalB w P.j P.p

theorem isCheckPatternB_eq_true_iff {q : Nat} (l t : Nat) (w : Word q) (P : CheckPattern) :
    isCheckPatternB l t w P = true ↔ IsCheckPattern l t w P := by
  unfold isCheckPatternB IsCheckPattern
  simp only [Bool.and_eq_true, decide_eq_true_eq, hasPeriodB_eq_true_iff,
    isLeftMaximalB_eq_true_iff, isRightMaximalB_eq_true_iff, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9⟩
    intro p' hp1 hplt hper
    have h := h7 p' hplt
    simp only [hp1, ↓reduceIte, Bool.not_eq_true'] at h
    have htrue := (hasPeriodB_eq_true_iff (slice w P.i P.j) p').mpr hper
    rw [htrue] at h
    cases h
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ?_⟩, h8⟩, h9⟩
    intro p' hplt
    by_cases hp1 : 1 ≤ p'
    · simp only [hp1, ↓reduceIte, Bool.not_eq_true']
      cases hb : hasPeriodB (slice w P.i P.j) p'
      · rfl
      · exact absurd ((hasPeriodB_eq_true_iff _ _).mp hb) (h7 p' hp1 hplt)
    · simp [hp1]

/-- Ordered list of all check patterns of w (sorted by left endpoint i_1 < ... < i_M). -/
def checkPatterns {q : Nat} (l t : Nat) (w : Word q) : List CheckPattern :=
  (List.range w.length).flatMap fun i =>
    (List.range (w.length + 1)).flatMap fun j =>
      (List.range (d0 t + 1)).filterMap fun p =>
        if isCheckPatternB l t w ⟨i, j, p⟩ then some ⟨i, j, p⟩ else none

def patternLengths {q : Nat} (l t : Nat) (w : Word q) : List Nat :=
  (checkPatterns l t w).map CheckPattern.len

def patternPeriods {q : Nat} (l t : Nat) (w : Word q) : List Nat :=
  (checkPatterns l t w).map CheckPattern.p

theorem mem_checkPatterns_iff {q : Nat} (l t : Nat) (w : Word q) (P : CheckPattern) :
    P ∈ checkPatterns l t w ↔ IsCheckPattern l t w P := by
  unfold checkPatterns
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, _, j, _, p, _, hcond⟩
    split at hcond
    · rename_i htrue
      simp only [Option.some.injEq] at hcond
      subst hcond
      exact (isCheckPatternB_eq_true_iff l t w ⟨i, j, p⟩).mp htrue
    · cases hcond
  · intro hP
    rcases P with ⟨i, j, p⟩
    have htrue := (isCheckPatternB_eq_true_iff l t w ⟨i, j, p⟩).mpr hP
    rcases hP with ⟨hij, hjw, _, hpd0, _, _, _, _, _⟩
    simp only at hij hjw hpd0
    refine ⟨i, by omega, j, by omega, p, by omega, ?_⟩
    simp [htrue]

/-! ## Section 3: Periodicity Propagation, Merging, and Lemma 2(1)-(2) -/

/-- If s has period p, g | p, and a length-p subslice of s has period g, then all of s has period g. -/
theorem propagate_period {α : Type} (s : List α) (p g a : Nat)
    (hp : HasPeriod s p) (hg : 1 ≤ g) (hdvd : g ∣ p)
    (ha : a + p ≤ s.length)
    (hsub : HasPeriod (slice s a (a + p)) g) :
    HasPeriod s g := by
  have hp1 : 1 ≤ p := hp.1
  have hsub_len : (slice s a (a + p)).length = p := by
    rw [slice_length s a (a + p) ha]; omega
  -- Representative in [a, a + p) congruent to u mod p
  let d : Nat → Nat := fun u => (u + p - a % p) % p
  have hd_lt : ∀ u, d u < p := fun u => Nat.mod_lt _ hp1
  have hd_mod_p : ∀ u, (a + d u) % p = u % p := by
    intro u
    have hamp : a % p < p := Nat.mod_lt a hp1
    have h1 : (a + (u + p - a % p) % p) % p = (a + (u + p - a % p)) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : a + (u + p - a % p) = (a / p) * p + u + p := by
      have := Nat.div_add_mod a p
      rw [Nat.mul_comm] at this
      omega
    rw [h1, h2]
    have h3 : (a / p) * p + u + p = u + (a / p + 1) * p := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [h3, Nat.add_mul_mod_self_right]
  have hd_mod_g : ∀ u, (a + d u) % g = u % g := by
    intro u
    have h1 := Nat.mod_mod_of_dvd (a + d u) hdvd
    have h2 := Nat.mod_mod_of_dvd u hdvd
    rw [← h1, ← h2, hd_mod_p u]
  have hd_diff_mod_g : ∀ u, d u % g = d (u + g) % g := by
    intro u
    have h1 : (a + d u) % g = (a + d (u + g)) % g := by
      rw [hd_mod_g u, hd_mod_g (u + g), Nat.add_mod_right]
    have h2 : (a % g + d u % g) % g = (a % g + d (u + g) % g) % g := by
      simpa [Nat.add_mod] using h1
    have hlt1 : d u % g < g := Nat.mod_lt _ hg
    have hlt2 : d (u + g) % g < g := Nat.mod_lt _ hg
    have hlt3 : a % g < g := Nat.mod_lt _ hg
    by_cases hc1 : a % g + d u % g < g <;> by_cases hc2 : a % g + d (u + g) % g < g
    · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h2; omega
    · rw [Nat.mod_eq_of_lt hc1] at h2
      have hge2 : g ≤ a % g + d (u + g) % g := by omega
      have hlt2' : a % g + d (u + g) % g - g < g := by omega
      rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2'] at h2; omega
    · rw [Nat.mod_eq_of_lt hc2] at h2
      have hge1 : g ≤ a % g + d u % g := by omega
      have hlt1' : a % g + d u % g - g < g := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1'] at h2; omega
    · have hge1 : g ≤ a % g + d u % g := by omega
      have hge2 : g ≤ a % g + d (u + g) % g := by omega
      have hlt1' : a % g + d u % g - g < g := by omega
      have hlt2' : a % g + d (u + g) % g - g < g := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt1',
          Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hlt2'] at h2; omega
  refine ⟨hg, fun u hu => ?_⟩
  have hs1 : s[u]'(by omega) = s[a + d u]'(by have := hd_lt u; omega) :=
    hasPeriod_mod s p u (a + d u) hp (by omega) (by have := hd_lt u; omega) (hd_mod_p u).symm
  have hs2 : s[u + g]'hu = s[a + d (u + g)]'(by have := hd_lt (u + g); omega) :=
    hasPeriod_mod s p (u + g) (a + d (u + g)) hp hu (by have := hd_lt (u + g); omega)
      (hd_mod_p (u + g)).symm
  have hsub_eq : (slice s a (a + p))[d u]'(by rw [hsub_len]; exact hd_lt u) =
      (slice s a (a + p))[d (u + g)]'(by rw [hsub_len]; exact hd_lt (u + g)) :=
    hasPeriod_mod (slice s a (a + p)) g (d u) (d (u + g)) hsub
      (by rw [hsub_len]; exact hd_lt u) (by rw [hsub_len]; exact hd_lt (u + g))
      (hd_diff_mod_g u)
  rw [slice_getElem, slice_getElem] at hsub_eq
  rw [hs1, hs2, hsub_eq]

/-- Merging two overlapping slices with the same period g. -/
theorem merge_period {α : Type} (w : List α) (i1 j1 i2 j2 g : Nat)
    (hj1 : j1 ≤ w.length) (hj2 : j2 ≤ w.length)
    (h1 : HasPeriod (slice w i1 j1) g) (h2 : HasPeriod (slice w i2 j2) g)
    (hov : max i1 i2 + g ≤ min j1 j2) :
    HasPeriod (slice w (min i1 i2) (max j1 j2)) g := by
  refine ⟨h1.1, fun r hr => ?_⟩
  rw [slice_length w (min i1 i2) (max j1 j2) (by omega)] at hr
  rw [slice_getElem, slice_getElem]
  let x := min i1 i2 + r
  by_cases hx1 : i1 ≤ x ∧ x + g < j1
  · have h := h1.2 (x - i1) (by rw [slice_length w i1 j1 hj1]; omega)
    rw [slice_getElem, slice_getElem] at h
    have ha : i1 + (x - i1) = min i1 i2 + r := by omega
    have hb : i1 + (x - i1 + g) = min i1 i2 + (r + g) := by omega
    simpa [ha, hb] using h
  · have hx2 : i2 ≤ x ∧ x + g < j2 := by omega
    have h := h2.2 (x - i2) (by rw [slice_length w i2 j2 hj2]; omega)
    rw [slice_getElem, slice_getElem] at h
    have ha : i2 + (x - i2) = min i1 i2 + r := by omega
    have hb : i2 + (x - i2 + g) = min i1 i2 + (r + g) := by omega
    simpa [ha, hb] using h

/-- Lemma 2(1): Exact Fine-Wilf overlap bound for distinct check patterns. -/
theorem checkPattern_overlap_bound {q : Nat} (l t : Nat) (w : Word q)
    (ht : t + 2 ≤ l) (P1 P2 : CheckPattern)
    (hP1 : IsCheckPattern l t w P1) (hP2 : IsCheckPattern l t w P2)
    (hne : P1 ≠ P2) :
    overlapLen P1 P2 ≤ P1.p + P2.p - Nat.gcd P1.p P2.p - 1 := by
  if hle : overlapLen P1 P2 ≤ P1.p + P2.p - Nat.gcd P1.p P2.p - 1 then
    exact hle
  else
  exfalso
  have hov : P1.p + P2.p - Nat.gcd P1.p P2.p ≤ overlapLen P1 P2 := by omega
  let a := max P1.i P2.i
  let b := min P1.j P2.j
  let g := Nat.gcd P1.p P2.p
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left P2.p hP1.2.2.1
  have hg_dvd1 : g ∣ P1.p := Nat.gcd_dvd_left P1.p P2.p
  have hg_dvd2 : g ∣ P2.p := Nat.gcd_dvd_right P1.p P2.p
  have hg_le1 : g ≤ P1.p := Nat.le_of_dvd hP1.2.2.1 hg_dvd1
  have hg_le2 : g ≤ P2.p := Nat.le_of_dvd hP2.2.2.1 hg_dvd2
  have hba : P1.p + P2.p - g ≤ b - a := hov
  have hab : a < b := by omega
  have hb_le : b ≤ w.length := by have := hP1.2.1; omega
  have hS_len : (slice w a b).length = b - a := slice_length w a b hb_le
  have hS_p1 : HasPeriod (slice w a b) P1.p := by
    have heq : slice w a b = slice (slice w P1.i P1.j) (a - P1.i) (b - P1.i) := by
      rw [slice_slice w P1.i P1.j (a - P1.i) (b - P1.i) hP1.2.1 (by omega)]
      congr 1 <;> omega
    rw [heq]
    exact hasPeriod_slice _ _ _ _ hP1.2.2.2.2.2.1
  have hS_p2 : HasPeriod (slice w a b) P2.p := by
    have heq : slice w a b = slice (slice w P2.i P2.j) (a - P2.i) (b - P2.i) := by
      rw [slice_slice w P2.i P2.j (a - P2.i) (b - P2.i) hP2.2.1 (by omega)]
      congr 1 <;> omega
    rw [heq]
    exact hasPeriod_slice _ _ _ _ hP2.2.2.2.2.2.1
  have hS_g : HasPeriod (slice w a b) g :=
    fine_wilf (slice w a b) P1.p P2.p hS_p1 hS_p2 (by rw [hS_len]; exact hba)
  -- Propagate g to P1
  have hP1_g : HasPeriod (slice w P1.i P1.j) g := by
    apply propagate_period (slice w P1.i P1.j) P1.p g (a - P1.i)
      hP1.2.2.2.2.2.1 hg_pos hg_dvd1 (by rw [slice_length w P1.i P1.j hP1.2.1]; omega)
    have heq : slice (slice w P1.i P1.j) (a - P1.i) (a - P1.i + P1.p) =
        slice (slice w a b) 0 P1.p := by
      rw [slice_slice w P1.i P1.j _ _ hP1.2.1 (by omega),
          slice_slice w a b 0 P1.p hb_le (by omega)]
      congr 1 <;> omega
    rw [heq]
    exact hasPeriod_slice _ _ _ _ hS_g
  -- Propagate g to P2
  have hP2_g : HasPeriod (slice w P2.i P2.j) g := by
    apply propagate_period (slice w P2.i P2.j) P2.p g (a - P2.i)
      hP2.2.2.2.2.2.1 hg_pos hg_dvd2 (by rw [slice_length w P2.i P2.j hP2.2.1]; omega)
    have heq : slice (slice w P2.i P2.j) (a - P2.i) (a - P2.i + P2.p) =
        slice (slice w a b) 0 P2.p := by
      rw [slice_slice w P2.i P2.j _ _ hP2.2.1 (by omega),
          slice_slice w a b 0 P2.p hb_le (by omega)]
      congr 1 <;> omega
    rw [heq]
    exact hasPeriod_slice _ _ _ _ hS_g
  have hp1_eq : P1.p = g := by
    if h : P1.p = g then exact h
    else exact (hP1.2.2.2.2.2.2.1 g hg_pos (by omega) hP1_g).elim
  have hp2_eq : P2.p = g := by
    if h : P2.p = g then exact h
    else exact (hP2.2.2.2.2.2.2.1 g hg_pos (by omega) hP2_g).elim
  -- Merge P1 and P2 with period g
  have hmerge : HasPeriod (slice w (min P1.i P2.i) (max P1.j P2.j)) g :=
    merge_period w P1.i P1.j P2.i P2.j g hP1.2.1 hP2.2.1 hP1_g hP2_g (by omega)
  have hmax1 := isCheckPattern_maximal l t w P1 ht hP1 (min P1.i P2.i) (max P1.j P2.j)
    (Nat.min_le_left _ _) (Nat.le_max_left _ _) (by have := hP1.2.1; have := hP2.2.1; omega)
    (by rw [hp1_eq]; exact hmerge)
  have hmax2 := isCheckPattern_maximal l t w P2 ht hP2 (min P1.i P2.i) (max P1.j P2.j)
    (Nat.min_le_right _ _) (Nat.le_max_right _ _) (by have := hP1.2.1; have := hP2.2.1; omega)
    (by rw [hp2_eq]; exact hmerge)
  apply hne
  rcases P1 with ⟨i1, j1, p1⟩
  rcases P2 with ⟨i2, j2, p2⟩
  simp only at hmax1 hmax2 hp1_eq hp2_eq
  have hi : i1 = i2 := by omega
  have hj : j1 = j2 := by omega
  have hp : p1 = p2 := by omega
  subst hi; subst hj; subst hp; rfl

theorem checkPattern_overlap_le_sub_two {q : Nat} (l t : Nat) (w : Word q)
    (ht : t + 2 ≤ l) (P1 P2 : CheckPattern)
    (hP1 : IsCheckPattern l t w P1) (hP2 : IsCheckPattern l t w P2)
    (hne : P1 ≠ P2) :
    overlapLen P1 P2 ≤ P1.p + P2.p - 2 := by
  have h1 := checkPattern_overlap_bound l t w ht P1 P2 hP1 hP2 hne
  have hg : 1 ≤ Nat.gcd P1.p P2.p := Nat.gcd_pos_of_pos_left P2.p hP1.2.2.1
  omega

theorem checkPattern_overlap_le_LMin_sub_two {q : Nat} (l t : Nat) (w : Word q)
    (ht : t + 2 ≤ l) (P1 P2 : CheckPattern)
    (hP1 : IsCheckPattern l t w P1) (hP2 : IsCheckPattern l t w P2)
    (hne : P1 ≠ P2) :
    overlapLen P1 P2 ≤ LMin l t P1.p - 2 := by
  have h1 := checkPattern_overlap_le_sub_two l t w ht P1 P2 hP1 hP2 hne
  have h2 := LMin_sub_two_ge (l := l) (t := t) (p := P1.p) ht hP2.2.2.2.1
  omega

theorem checkPattern_eq_of_i_eq {q : Nat} (l t : Nat) (w : Word q)
    (ht : t + 2 ≤ l) (P1 P2 : CheckPattern)
    (hP1 : IsCheckPattern l t w P1) (hP2 : IsCheckPattern l t w P2)
    (hi : P1.i = P2.i) :
    P1 = P2 := by
  if heq : P1 = P2 then
    exact heq
  else
  exfalso
  have h1 := checkPattern_overlap_le_LMin_sub_two l t w ht P1 P2 hP1 hP2 heq
  have h2 := checkPattern_overlap_le_LMin_sub_two l t w ht P2 P1 hP2 hP1 (Ne.symm heq)
  unfold overlapLen at h1 h2
  have hlen1 := hP1.2.2.2.2.1
  have hlen2 := hP2.2.2.2.2.1
  have h2d0 := two_mul_d0_le_sub_one ht
  have hp1 := hP1.2.2.1
  have hp2 := hP2.2.2.1
  unfold LMin at h1 h2 hlen1 hlen2
  omega

/-- Lemma 2(2): Strict core disjointness with buffer >= 2. -/
theorem checkPattern_core_disjoint {q : Nat} (l t : Nat) (w : Word q)
    (ht : t + 2 ≤ l) (P1 P2 : CheckPattern)
    (hP1 : IsCheckPattern l t w P1) (hP2 : IsCheckPattern l t w P2)
    (hlt : P1.i < P2.i) :
    P1.j + 2 ≤ P2.i + LMin l t P2.p := by
  have hne : P1 ≠ P2 := fun h => by rw [h] at hlt; omega
  have hov := checkPattern_overlap_le_LMin_sub_two l t w ht P2 P1 hP2 hP1 (Ne.symm hne)
  unfold overlapLen at hov
  have hlen2 := hP2.2.2.2.2.1
  have h2d0 := two_mul_d0_le_sub_one ht
  have hp1 := hP1.2.2.1
  have hp2 := hP2.2.2.1
  have hpd0 := hP2.2.2.2.1
  have hL2 : 2 ≤ LMin l t P2.p := by unfold LMin; omega
  by_cases hj : P1.j ≤ P2.j
  · omega
  · -- If P2.j < P1.j then P2 is contained in P1, impossible
    have : min P2.j P1.j - max P2.i P1.i = P2.j - P2.i := by omega
    omega

/-- Symmetric buffer bound on the left side: P1.j - P2.i ≤ LMin l t P1.p - 2. -/
theorem checkPattern_core_disjoint_left {q : Nat} (l t : Nat) (w : Word q)
    (ht : t + 2 ≤ l) (P1 P2 : CheckPattern)
    (hP1 : IsCheckPattern l t w P1) (hP2 : IsCheckPattern l t w P2)
    (hlt : P1.i < P2.i) :
    P1.j + 2 ≤ P2.i + LMin l t P1.p := by
  have hne : P1 ≠ P2 := fun h => by rw [h] at hlt; omega
  have hov := checkPattern_overlap_le_LMin_sub_two l t w ht P1 P2 hP1 hP2 hne
  unfold overlapLen at hov
  have hlen2 := hP2.2.2.2.2.1
  have h2d0 := two_mul_d0_le_sub_one ht
  have hp1 := hP1.2.2.1
  have hpd0 := hP1.2.2.2.1
  have hL1 : 2 ≤ LMin l t P1.p := by unfold LMin; omega
  have hcore := checkPattern_core_disjoint l t w ht P1 P2 hP1 hP2 hlt
  omega

/-- Helper: pairwise monotonicity through flatMap on List.range. -/
private theorem pairwise_flatMap_range {α : Type} (n : Nat) (f : Nat → List α)
    (R : α → α → Prop)
    (hinner : ∀ i < n, (f i).Pairwise R)
    (hcross : ∀ i1 i2, i1 < i2 → i2 < n → ∀ x ∈ f i1, ∀ y ∈ f i2, R x y) :
    ((List.range n).flatMap f).Pairwise R := by
  have hpw_range : (List.range n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp [hab]
  have : ∀ (ls : List Nat), ls.Pairwise (· < ·) → (∀ i ∈ ls, i < n) →
      (ls.flatMap f).Pairwise R := by
    intro ls hpw hmem
    induction ls with
    | nil => simp
    | cons hd tl ih =>
      rw [List.flatMap_cons, List.pairwise_append]
      rw [List.pairwise_cons] at hpw
      refine ⟨hinner hd (hmem hd (by simp)), ih hpw.2 (fun i hi => hmem i (by simp [hi])), ?_⟩
      intro x hx y hy
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨i2, hi2_mem, hy_mem⟩
      exact hcross hd i2 (hpw.1 i2 hi2_mem) (hmem i2 (by simp [hi2_mem])) x hx y hy_mem
  exact this (List.range n) hpw_range (fun i hi => List.mem_range.mp hi)

/-- checkPatterns is strictly ordered by left endpoint P1.i < P2.i. -/
theorem checkPatterns_pairwise_lt {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    (checkPatterns l t w).Pairwise (fun P1 P2 => P1.i < P2.i) := by
  unfold checkPatterns
  apply pairwise_flatMap_range
  · intro i _
    -- For fixed i, at most one check pattern can have left endpoint i
    have huniq : ∀ P1 P2,
        P1 ∈ ((List.range (w.length + 1)).flatMap fun j =>
          (List.range (d0 t + 1)).filterMap fun p =>
            if isCheckPatternB l t w (CheckPattern.mk i j p) then some (CheckPattern.mk i j p) else none) →
        P2 ∈ ((List.range (w.length + 1)).flatMap fun j =>
          (List.range (d0 t + 1)).filterMap fun p =>
            if isCheckPatternB l t w (CheckPattern.mk i j p) then some (CheckPattern.mk i j p) else none) →
        P1 = P2 := by
      intro P1 P2 h1 h2
      rw [List.mem_flatMap] at h1 h2
      rcases h1 with ⟨j1, _, h1⟩
      rcases h2 with ⟨j2, _, h2⟩
      rw [List.mem_filterMap] at h1 h2
      rcases h1 with ⟨p1, _, h1⟩
      rcases h2 with ⟨p2, _, h2⟩
      split at h1
      · rename_i ht1
        split at h2
        · rename_i ht2
          simp only [Option.some.injEq] at h1 h2
          subst h1; subst h2
          exact checkPattern_eq_of_i_eq l t w ht ⟨i, j1, p1⟩ ⟨i, j2, p2⟩
            ((isCheckPatternB_eq_true_iff _ _ _ _).mp ht1)
            ((isCheckPatternB_eq_true_iff _ _ _ _).mp ht2) rfl
        · cases h2
      · cases h1
    have hnodup : ((List.range (w.length + 1)).flatMap fun j =>
        (List.range (d0 t + 1)).filterMap fun p =>
          if isCheckPatternB l t w (CheckPattern.mk i j p) then some (CheckPattern.mk i j p) else none).Nodup := by
      apply pairwise_flatMap_range
      · intro j _
        have hpw_r : (List.range (d0 t + 1)).Pairwise (· ≠ ·) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp; omega
        have : ∀ (ps : List Nat), ps.Pairwise (· ≠ ·) →
            (ps.filterMap fun p =>
              if isCheckPatternB l t w (CheckPattern.mk i j p) then some (CheckPattern.mk i j p) else none).Nodup := by
          intro ps hpw
          induction ps with
          | nil => simp
          | cons p ps ih =>
            rw [List.pairwise_cons] at hpw
            simp only [List.filterMap_cons]
            split
            · exact ih hpw.2
            · rename_i b hb
              rw [List.nodup_cons]
              refine ⟨?_, ih hpw.2⟩
              split at hb
              · simp only [Option.some.injEq] at hb
                subst hb
                intro hmem
                rw [List.mem_filterMap] at hmem
                rcases hmem with ⟨p', hp', hcond⟩
                split at hcond
                · simp only [Option.some.injEq, CheckPattern.mk.injEq] at hcond
                  exact hpw.1 p' hp' hcond.2.2.symm
                · cases hcond
              · cases hb
        exact this _ hpw_r
      · intro j1 j2 hlt _ x hx y hy
        rw [List.mem_filterMap] at hx hy
        rcases hx with ⟨p1, _, hx⟩
        rcases hy with ⟨p2, _, hy⟩
        split at hx
        · split at hy
          · simp only [Option.some.injEq] at hx hy
            subst hx; subst hy
            intro heq
            simp only [CheckPattern.mk.injEq] at heq
            omega
          · cases hy
        · cases hx
    cases hl : ((List.range (w.length + 1)).flatMap fun j =>
        (List.range (d0 t + 1)).filterMap fun p =>
          if isCheckPatternB l t w (CheckPattern.mk i j p) then some (CheckPattern.mk i j p) else none) with
    | nil => exact List.Pairwise.nil
    | cons a tl =>
      cases tl with
      | nil => simp
      | cons b tl' =>
        rw [hl, List.nodup_cons] at hnodup
        have hab := huniq a b (by rw [hl]; simp) (by rw [hl]; simp)
        subst hab
        exact absurd (by simp) hnodup.1
  · intro i1 i2 hlt _ x hx y hy
    rw [List.mem_flatMap] at hx hy
    rcases hx with ⟨j1, _, hx⟩
    rcases hy with ⟨j2, _, hy⟩
    rw [List.mem_filterMap] at hx hy
    rcases hx with ⟨p1, _, hx⟩
    rcases hy with ⟨p2, _, hy⟩
    split at hx
    · split at hy
      · simp only [Option.some.injEq] at hx hy
        subst hx; subst hy
        exact hlt
      · cases hy
    · cases hx

/-- Uniqueness of strictly left-endpoint-ordered lists of CheckPatterns with the same elements. -/
theorem checkPatterns_eq_of_pairwise_iff :
    ∀ (leftLengths rightLengths : List CheckPattern),
      leftLengths.Pairwise (fun P1 P2 => P1.i < P2.i) →
      rightLengths.Pairwise (fun P1 P2 => P1.i < P2.i) →
      (∀ P, P ∈ leftLengths ↔ P ∈ rightLengths) →
      leftLengths = rightLengths
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hiff => by
    have : b ∈ ([] : List CheckPattern) := (hiff b).mpr (by simp)
    simp at this
  | a :: _, [], _, _, hiff => by
    have : a ∈ ([] : List CheckPattern) := (hiff a).mp (by simp)
    simp at this
  | a :: t1, b :: t2, hpw1, hpw2, hiff => by
    rw [List.pairwise_cons] at hpw1 hpw2
    have ha_in : a ∈ b :: t2 := (hiff a).mp (by simp)
    have hb_in : b ∈ a :: t1 := (hiff b).mpr (by simp)
    have hab : a = b := by
      rcases List.mem_cons.mp ha_in with rfl | ha_t2
      · rfl
      · rcases List.mem_cons.mp hb_in with rfl | hb_t1
        · rfl
        · have h1 := hpw2.1 a ha_t2
          have h2 := hpw1.1 b hb_t1
          omega
    subst hab
    congr 1
    apply checkPatterns_eq_of_pairwise_iff t1 t2 hpw1.2 hpw2.2
    intro P
    constructor
    · intro hP
      have hne : P ≠ a := fun h => by subst h; have := hpw1.1 P hP; omega
      have hmem : P ∈ a :: t2 := (hiff P).mp (by simp [hP])
      rcases List.mem_cons.mp hmem with rfl | ht2
      · exact (hne rfl).elim
      · exact ht2
    · intro hP
      have hne : P ≠ a := fun h => by subst h; have := hpw2.1 P hP; omega
      have hmem : P ∈ a :: t1 := (hiff P).mpr (by simp [hP])
      rcases List.mem_cons.mp hmem with rfl | ht1
      · exact (hne rfl).elim
      · exact ht1

/-- The number of check patterns is at most w.length. -/
theorem checkPatterns_length_le {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    (checkPatterns l t w).length ≤ w.length := by
  have hpw := checkPatterns_pairwise_lt l t w ht
  have hbd : ∀ P ∈ checkPatterns l t w, P.i < w.length := by
    intro P hP
    have h := (mem_checkPatterns_iff l t w P).mp hP
    have h1 := h.1
    have h2 := h.2.1
    omega
  have haux : ∀ (ps : List CheckPattern) (lo : Nat),
      lo ≤ w.length →
      ps.Pairwise (fun P1 P2 => P1.i < P2.i) →
      (∀ P ∈ ps, lo ≤ P.i ∧ P.i < w.length) →
      ps.length + lo ≤ w.length := by
    intro ps
    induction ps with
    | nil =>
      intro lo hlo _ _
      simp [hlo]
    | cons a tl ih =>
      intro lo hlo hpw' hbd'
      rw [List.pairwise_cons] at hpw'
      have ha := hbd' a (by simp)
      have htl := ih (a.i + 1) (by omega) hpw'.2
        (fun P hP => ⟨hpw'.1 P hP, (hbd' P (by simp [hP])).2⟩)
      simp only [List.length_cons]
      omega
  have := haux (checkPatterns l t w) 0 (Nat.zero_le _) hpw (fun P hP => ⟨Nat.zero_le _, hbd P hP⟩)
  simpa using this

/-! ## Section 4: Master Shortening Lemma -/

/-- Delete the substring `w[a..b)` from `w`. -/
def shortenAt {q : Nat} (w : Word q) (a b : Nat) : Word q :=
  slice w 0 a ++ slice w b w.length

theorem shortenAt_length {q : Nat} (w : Word q) (a b : Nat)
    (hab : a ≤ b) (hb : b ≤ w.length) :
    (shortenAt w a b).length = w.length - (b - a) := by
  unfold shortenAt
  rw [List.length_append, slice_length w 0 a (by omega), slice_length w b w.length (Nat.le_refl _)]
  omega

theorem shortenAt_getElem_lt {q : Nat} (w : Word q) (a b k : Nat)
    (hab : a ≤ b) (hb : b ≤ w.length) (hk : k < a) :
    (shortenAt w a b)[k]'(by rw [shortenAt_length w a b hab hb]; omega) =
      w[k]'(by omega) := by
  unfold shortenAt
  have hlen1 : (slice w 0 a).length = a := by rw [slice_length w 0 a (by omega)]; omega
  rw [List.getElem_append_left (by omega)]
  rw [slice_getElem]
  congr 1; omega

theorem shortenAt_getElem_ge {q : Nat} (w : Word q) (a b k : Nat)
    (hab : a ≤ b) (hb : b ≤ w.length) (hka : a ≤ k) (hk : k < w.length - (b - a)) :
    (shortenAt w a b)[k]'(by rw [shortenAt_length w a b hab hb]; exact hk) =
      w[k + (b - a)]'(by omega) := by
  unfold shortenAt
  have hlen1 : (slice w 0 a).length = a := by rw [slice_length w 0 a (by omega)]; omega
  rw [List.getElem_append_right (by omega)]
  rw [slice_getElem]
  congr 1; omega

theorem shortenAt_slice_left {q : Nat} (w : Word q) (a b i' j' : Nat)
    (hab : a ≤ b) (hb : b ≤ w.length) (hj' : j' ≤ a) :
    slice (shortenAt w a b) i' j' = slice w i' j' := by
  have hlen := shortenAt_length w a b hab hb
  apply List.ext_getElem
  · rw [slice_length _ i' j' (by omega), slice_length w i' j' (by omega)]
  · intro k hk1 hk2
    rw [slice_length _ i' j' (by omega)] at hk1
    rw [slice_getElem, slice_getElem]
    exact shortenAt_getElem_lt w a b (i' + k) hab hb (by omega)

theorem shortenAt_slice_right {q : Nat} (w : Word q) (a b i' j' : Nat)
    (hab : a ≤ b) (hb : b ≤ w.length) (hi' : a ≤ i') (hj' : j' ≤ w.length - (b - a)) :
    slice (shortenAt w a b) i' j' = slice w (i' + (b - a)) (j' + (b - a)) := by
  have hlen := shortenAt_length w a b hab hb
  apply List.ext_getElem
  · rw [slice_length _ i' j' (by omega), slice_length w (i' + (b - a)) (j' + (b - a)) (by omega)]
    omega
  · intro k hk1 hk2
    rw [slice_length _ i' j' (by omega)] at hk1
    rw [slice_getElem, slice_getElem]
    have h := shortenAt_getElem_ge w a b (i' + k) hab hb (by omega) (by omega)
    rw [h]
    congr 1; omega

/-- Deleting any length-`d` block (with `p ∣ d`) inside a `p`-periodic interval `[i, j)`
    produces the exact same shortened word regardless of where inside `[i, j)` the cut is made. -/
theorem shortenAt_periodic_eq {q : Nat} (w : Word q) (i j p d a b : Nat)
    (hj : j ≤ w.length)
    (hper : HasPeriod (slice w i j) p) (hd : p ∣ d)
    (ha1 : i ≤ a) (ha2 : a + d ≤ j)
    (hb1 : i ≤ b) (hb2 : b + d ≤ j) :
    shortenAt w a (a + d) = shortenAt w b (b + d) := by
  rcases hd with ⟨m, rfl⟩
  have hlen_a : (shortenAt w a (a + p * m)).length = w.length - p * m := by
    have := shortenAt_length w a (a + p * m) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  have hlen_b : (shortenAt w b (b + p * m)).length = w.length - p * m := by
    have := shortenAt_length w b (b + p * m) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  apply List.ext_getElem (by rw [hlen_a, hlen_b])
  intro k hk1 hk2
  rw [hlen_a] at hk1
  by_cases hka : k < a
  · rw [shortenAt_getElem_lt w a (a + p * m) k (by omega) (by omega) hka]
    by_cases hkb : k < b
    · rw [shortenAt_getElem_lt w b (b + p * m) k (by omega) (by omega) hkb]
    · have hge := shortenAt_getElem_ge w b (b + p * m) k (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at hge
      rw [hge]
      -- b ≤ k < a, so i ≤ k and k + p * m < a + p * m ≤ j
      have hmul := hasPeriod_add_mul (slice w i j) p hper m (k - i) (by
        rw [slice_length w i j hj]
        have : m * p = p * m := Nat.mul_comm m p
        omega)
      rw [slice_getElem, slice_getElem] at hmul
      have hi1 : i + (k - i) = k := by omega
      have hi2 : i + (k - i + m * p) = k + p * m := by
        have : m * p = p * m := Nat.mul_comm m p
        omega
      simp only [hi1, hi2] at hmul
      exact hmul
  · have hge_a := shortenAt_getElem_ge w a (a + p * m) k (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at hge_a
    rw [hge_a]
    by_cases hkb : k < b
    · rw [shortenAt_getElem_lt w b (b + p * m) k (by omega) (by omega) hkb]
      -- a ≤ k < b, so i ≤ k and k + p * m < b + p * m ≤ j
      have hmul := hasPeriod_add_mul (slice w i j) p hper m (k - i) (by
        rw [slice_length w i j hj]
        have : m * p = p * m := Nat.mul_comm m p
        omega)
      rw [slice_getElem, slice_getElem] at hmul
      have hi1 : i + (k - i) = k := by omega
      have hi2 : i + (k - i + m * p) = k + p * m := by
        have : m * p = p * m := Nat.mul_comm m p
        omega
      simp only [hi1, hi2] at hmul
      exact hmul.symm
    · have hge_b := shortenAt_getElem_ge w b (b + p * m) k (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at hge_b
      rw [hge_b]

/-- Shift a check pattern's coordinates when `d` symbols are removed inside the pattern
    starting at `i0`. -/
def shiftPattern (i0 d : Nat) (P : CheckPattern) : CheckPattern :=
  if P.i < i0 then P
  else if P.i = i0 then ⟨P.i, P.j - d, P.p⟩
  else ⟨P.i - d, P.j - d, P.p⟩

/-- Helper: if a `p`-periodic word `u` has a prefix of length `≥ 2 * p` with period `g ≤ p`,
    then all of `u` has period `g`. -/
private theorem hasPeriod_of_prefix_dvd {α : Type} (u : List α) (p g : Nat)
    (hp : 1 ≤ p) (hper : HasPeriod u p) (hg_pos : 1 ≤ g) (hg_le : g ≤ p)
    (m : Nat) (hm : 2 * p ≤ m) (hmu : m ≤ u.length)
    (hpref : HasPeriod (slice u 0 m) g) :
    HasPeriod u g := by
  refine ⟨hg_pos, fun x hx => ?_⟩
  have hmod1 : u[x]'(by omega) = u[x % p]'(by
      have := Nat.mod_lt x (by omega : 0 < p); omega) :=
    hasPeriod_mod u p x (x % p) hper (by omega)
      (by have := Nat.mod_lt x (by omega : 0 < p); omega)
      (Nat.mod_mod x p).symm
  have hmod2 : u[x + g]'hx = u[x % p + g]'(by
      have := Nat.mod_lt x (by omega : 0 < p); omega) := by
    have hdiv := Nat.div_add_mod x p
    rw [Nat.mul_comm] at hdiv
    have hmul := hasPeriod_add_mul u p hper (x / p) (x % p + g) (by omega)
    have heq : x % p + g + x / p * p = x + g := by omega
    simpa [heq] using hmul.symm
  rw [hmod1, hmod2]
  have hlt : x % p + g < m := by
    have := Nat.mod_lt x (by omega : 0 < p)
    omega
  have hp_g := hpref.2 (x % p) (by rw [slice_length u 0 m hmu]; omega)
  rw [slice_getElem, slice_getElem] at hp_g
  simpa using hp_g

/-- Master Shortening Lemma: deleting `d` symbols (with `P0.p ∣ d`) inside a check pattern `P0`
    while keeping its remaining length `≥ LMin l t P0.p` preserves all check patterns in order,
    shrinking `P0` by `d` and shifting all patterns to its right by `-d`. -/
theorem checkPatterns_shortenAt {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (P0 : CheckPattern) (hP0 : P0 ∈ checkPatterns l t w)
    (a d : Nat) (hd : P0.p ∣ d) (hlen : LMin l t P0.p + d ≤ P0.j - P0.i)
    (ha1 : P0.i ≤ a) (ha2 : a + d ≤ P0.j) :
    checkPatterns l t (shortenAt w a (a + d)) =
      (checkPatterns l t w).map (shiftPattern P0.i d) := by
  have hP0_cp : IsCheckPattern l t w P0 := (mem_checkPatterns_iff l t w P0).mp hP0
  rcases hP0_cp with ⟨hP0_ij, hP0_jw, hP0_p1, hP0_pd0, hP0_len, hP0_per, hP0_min, hP0_lm, hP0_rm⟩
  let w' := shortenAt w a (a + d)
  have hw'_right : w' = shortenAt w (P0.j - d) P0.j := by
    have h1 := shortenAt_periodic_eq w P0.i P0.j P0.p d a (P0.j - d) hP0_jw hP0_per hd
      ha1 ha2 (by omega) (by omega)
    have hsub : P0.j - d + d = P0.j := by omega
    simpa [w', hsub] using h1
  have hw'_left : w' = shortenAt w P0.i (P0.i + d) :=
    shortenAt_periodic_eq w P0.i P0.j P0.p d a P0.i hP0_jw hP0_per hd
      ha1 ha2 (by omega) (by omega)
  have hw'_len : w'.length = w.length - d := by
    have := shortenAt_length w a (a + d) (by omega) (by omega)
    simpa [w', Nat.add_sub_cancel_left] using this
  have hP0'_cp : IsCheckPattern l t w' ⟨P0.i, P0.j - d, P0.p⟩ := by
    have hslice : slice w' P0.i (P0.j - d) = slice w P0.i (P0.j - d) := by
      rw [hw'_right]
      exact shortenAt_slice_left w (P0.j - d) P0.j P0.i (P0.j - d) (by omega) hP0_jw (by omega)
    have hper' : HasPeriod (slice w' P0.i (P0.j - d)) P0.p := by
      rw [hslice]
      have hsub : slice w P0.i (P0.j - d) = slice (slice w P0.i P0.j) 0 (P0.j - d - P0.i) := by
        rw [slice_slice w P0.i P0.j 0 (P0.j - d - P0.i) hP0_jw (by omega)]
        have : P0.i + (P0.j - d - P0.i) = P0.j - d := by omega
        simp [this]
      rw [hsub]
      exact hasPeriod_slice (slice w P0.i P0.j) P0.p 0 (P0.j - d - P0.i) hP0_per
    have hmin' : ∀ p', 1 ≤ p' → p' < P0.p → ¬ HasPeriod (slice w' P0.i (P0.j - d)) p' := by
      intro p' hp'1 hp'lt hper_p'
      have hfw_len : P0.p + p' - Nat.gcd P0.p p' ≤ (slice w' P0.i (P0.j - d)).length := by
        rw [slice_length w' P0.i (P0.j - d) (by omega)]
        have := LMin_ge_add (l := l) (t := t) (p := P0.p) (p' := p') ht (by omega)
        omega
      have hg_per : HasPeriod (slice w' P0.i (P0.j - d)) (Nat.gcd P0.p p') :=
        fine_wilf (slice w' P0.i (P0.j - d)) P0.p p' hper' hper_p' hfw_len
      have hg_pos : 1 ≤ Nat.gcd P0.p p' := Nat.gcd_pos_of_pos_left p' (by omega)
      have hg_le : Nat.gcd P0.p p' ≤ P0.p := Nat.gcd_le_left p' (by omega)
      have hg_le_p' : Nat.gcd P0.p p' ≤ p' := Nat.gcd_le_right P0.p (by omega)
      have h2p : 2 * P0.p ≤ P0.j - d - P0.i := by
        have := LMin_ge_add (l := l) (t := t) (p := P0.p) (p' := P0.p) ht hP0_pd0
        omega
      have hpref : HasPeriod (slice (slice w P0.i P0.j) 0 (P0.j - d - P0.i)) (Nat.gcd P0.p p') := by
        have hsub : slice (slice w P0.i P0.j) 0 (P0.j - d - P0.i) = slice w' P0.i (P0.j - d) := by
          rw [hslice, slice_slice w P0.i P0.j 0 (P0.j - d - P0.i) hP0_jw (by omega)]
          have : P0.i + (P0.j - d - P0.i) = P0.j - d := by omega
          simp [this]
        rw [hsub]
        exact hg_per
      have hg_full : HasPeriod (slice w P0.i P0.j) (Nat.gcd P0.p p') :=
        hasPeriod_of_prefix_dvd (slice w P0.i P0.j) P0.p (Nat.gcd P0.p p')
          hP0_p1 hP0_per hg_pos hg_le (P0.j - d - P0.i) h2p
          (by rw [slice_length w P0.i P0.j hP0_jw]; omega) hpref
      exact hP0_min (Nat.gcd P0.p p') hg_pos (by omega) hg_full
    have hLMin_P0 : P0.p + P0.p ≤ LMin l t P0.p :=
      LMin_ge_add (l := l) (t := t) (p := P0.p) (p' := P0.p) ht hP0_pd0
    have hlm' : IsLeftMaximal w' P0.i P0.p := by
      rcases hP0_lm with h0 | hne
      · exact Or.inl h0
      · right
        intro h1 h2
        have hlt1 : P0.i - 1 < P0.j - d := by omega
        have hlt2 : P0.i - 1 + P0.p < P0.j - d := by omega
        have heq1 : w'[P0.i - 1]'h1 = w[P0.i - 1]'(by omega) := by
          have h := shortenAt_getElem_lt w (P0.j - d) P0.j (P0.i - 1) (by omega) hP0_jw hlt1
          simpa [hw'_right] using h
        have heq2 : w'[P0.i - 1 + P0.p]'h2 = w[P0.i - 1 + P0.p]'(by omega) := by
          have h := shortenAt_getElem_lt w (P0.j - d) P0.j (P0.i - 1 + P0.p) (by omega) hP0_jw hlt2
          simpa [hw'_right] using h
        rw [heq1, heq2]
        exact hne (by omega) (by omega)
    have hrm' : IsRightMaximal w' (P0.j - d) P0.p := by
      rcases hP0_rm with hend | hne
      · left; omega
      · right
        intro h1 h2
        have hge1 : P0.i ≤ P0.j - d - P0.p := by omega
        have heq1 : w'[P0.j - d - P0.p]'h1 = w[P0.j - P0.p]'(by omega) := by
          have h := shortenAt_getElem_ge w P0.i (P0.i + d) (P0.j - d - P0.p)
            (by omega) (by omega) hge1 (by omega)
          simp only [Nat.add_sub_cancel_left] at h
          have hi : P0.j - d - P0.p + d = P0.j - P0.p := by omega
          simp only [hi] at h
          simpa [hw'_left] using h
        have heq2 : w'[P0.j - d]'h2 = w[P0.j]'(by omega) := by
          have h := shortenAt_getElem_ge w P0.i (P0.i + d) (P0.j - d)
            (by omega) (by omega) (by omega) (by omega)
          simp only [Nat.add_sub_cancel_left] at h
          have hi : P0.j - d + d = P0.j := by omega
          simp only [hi] at h
          simpa [hw'_left] using h
        rw [heq1, heq2]
        exact hne (by omega) (by omega)
    refine ⟨by dsimp; omega, by dsimp; omega, hP0_p1, hP0_pd0, by dsimp; omega, hper', hmin', hlm', hrm'⟩
  -- Helper: any pattern Q in w with Q.i < P0.i satisfies Q.j + 2 ≤ P0.j - d
  have hleft_gap : ∀ Q, IsCheckPattern l t w Q → Q.i < P0.i → Q.j + 2 ≤ P0.j - d := by
    intro Q hQ hlt
    have hdisj := checkPattern_core_disjoint l t w ht Q P0 hQ
      ((mem_checkPatterns_iff l t w P0).mp hP0) hlt
    omega
  -- Helper: any pattern Q in w with P0.i < Q.i satisfies P0.i + d + 2 ≤ Q.i
  have hright_gap : ∀ Q, IsCheckPattern l t w Q → P0.i < Q.i → P0.i + d + 2 ≤ Q.i := by
    intro Q hQ hlt
    have hdisj := checkPattern_core_disjoint_left l t w ht P0 Q
      ((mem_checkPatterns_iff l t w P0).mp hP0) hQ hlt
    omega
  -- Pairwise ordering of the mapped list
  have hpw_map : ((checkPatterns l t w).map (shiftPattern P0.i d)).Pairwise
      (fun P1 P2 => P1.i < P2.i) := by
    have hpw_w := checkPatterns_pairwise_lt l t w ht
    have hsub : ∀ ps : List CheckPattern,
        ps.Pairwise (fun P1 P2 => P1.i < P2.i) →
        (∀ P ∈ ps, IsCheckPattern l t w P) →
        (ps.map (shiftPattern P0.i d)).Pairwise (fun P1 P2 => P1.i < P2.i) := by
      intro ps hpw hmem
      induction ps with
      | nil => simp
      | cons x xs ih =>
        rw [List.pairwise_cons] at hpw
        simp only [List.map_cons, List.pairwise_cons, List.mem_map]
        refine ⟨?_, ih hpw.2 (fun P hP => hmem P (by simp [hP]))⟩
        intro y hy
        rcases hy with ⟨z, hz, rfl⟩
        have hxz : x.i < z.i := hpw.1 z hz
        have hzx_cp : IsCheckPattern l t w z := hmem z (by simp [hz])
        unfold shiftPattern
        by_cases hx1 : x.i < P0.i
        · simp only [hx1, ↓reduceIte]
          by_cases hz1 : z.i < P0.i
          · simp only [hz1, ↓reduceIte]; exact hxz
          · by_cases hz2 : z.i = P0.i
            · simp only [hz1, ↓reduceIte]; simp only [hz2, ↓reduceIte]; exact hx1
            · simp only [hz1, hz2, ↓reduceIte]
              have hrg := hright_gap z hzx_cp (by omega)
              omega
        · by_cases hx2 : x.i = P0.i
          · simp only [hx1, ↓reduceIte]; simp only [hx2, ↓reduceIte]
            have hz1 : ¬ (z.i < P0.i) := by omega
            have hz2 : ¬ (z.i = P0.i) := by omega
            simp only [hz1, hz2, ↓reduceIte]
            have hrg := hright_gap z hzx_cp (by omega)
            omega
          · simp only [hx1, hx2, ↓reduceIte]
            have hz1 : ¬ (z.i < P0.i) := by omega
            have hz2 : ¬ (z.i = P0.i) := by omega
            simp only [hz1, hz2, ↓reduceIte]
            have hrg1 := hright_gap x (hmem x (by simp)) (by omega)
            have hrg2 := hright_gap z hzx_cp (by omega)
            omega
    exact hsub _ hpw_w (fun P hP => (mem_checkPatterns_iff l t w P).mp hP)
  -- Apply uniqueness of sorted check pattern lists
  apply checkPatterns_eq_of_pairwise_iff
    (checkPatterns l t w') ((checkPatterns l t w).map (shiftPattern P0.i d))
    (checkPatterns_pairwise_lt l t w' ht) hpw_map
  intro Q
  rw [mem_checkPatterns_iff, List.mem_map]
  constructor
  · -- Backward: Q is a check pattern in w' → Q = shiftPattern P0.i d P for some P in w
    intro hQ
    rcases hQ with ⟨hQ_ij, hQ_jw, hQ_p1, hQ_pd0, hQ_len, hQ_per, hQ_min, hQ_lm, hQ_rm⟩
    have hQ_cp : IsCheckPattern l t w' Q :=
      ⟨hQ_ij, hQ_jw, hQ_p1, hQ_pd0, hQ_len, hQ_per, hQ_min, hQ_lm, hQ_rm⟩
    have hLMin_Q : Q.p + Q.p ≤ LMin l t Q.p :=
      LMin_ge_add (l := l) (t := t) (p := Q.p) (p' := Q.p) ht hQ_pd0
    by_cases hlt : Q.i < P0.i
    · -- Q lies strictly left of P0'
      have hdisj := checkPattern_core_disjoint l t w' ht Q ⟨P0.i, P0.j - d, P0.p⟩ hQ_cp hP0'_cp hlt
      dsimp only at hdisj
      have hQj_lt : Q.j + 2 ≤ P0.j - d := by omega
      have hslice : slice w Q.i Q.j = slice w' Q.i Q.j := by
        rw [hw'_right]
        exact (shortenAt_slice_left w (P0.j - d) P0.j Q.i Q.j (by omega) hP0_jw (by omega)).symm
      have hQ_w : IsCheckPattern l t w Q := by
        refine ⟨hQ_ij, by omega, hQ_p1, hQ_pd0, hQ_len, by rw [hslice]; exact hQ_per,
          by rw [hslice]; exact hQ_min, ?_, ?_⟩
        · rcases hQ_lm with h0 | hne
          · exact Or.inl h0
          · right
            intro h1 h2
            have heq1 := shortenAt_getElem_lt w (P0.j - d) P0.j (Q.i - 1) (by omega) hP0_jw (by omega)
            have heq2 := shortenAt_getElem_lt w (P0.j - d) P0.j (Q.i - 1 + Q.p) (by omega) hP0_jw (by omega)
            rw [← heq1, ← heq2]
            simpa [← hw'_right] using hne (by omega) (by omega)
        · rcases hQ_rm with hend | hne
          · omega
          · right
            intro h1 h2
            have heq1 := shortenAt_getElem_lt w (P0.j - d) P0.j (Q.j - Q.p) (by omega) hP0_jw (by omega)
            have heq2 := shortenAt_getElem_lt w (P0.j - d) P0.j Q.j (by omega) hP0_jw (by omega)
            rw [← heq1, ← heq2]
            simpa [← hw'_right] using hne (by omega) (by omega)
      refine ⟨Q, (mem_checkPatterns_iff l t w Q).mpr hQ_w, ?_⟩
      unfold shiftPattern
      simp [hlt]
    · by_cases heq : Q.i = P0.i
      · -- Q = P0'
        have hQeq : Q = ⟨P0.i, P0.j - d, P0.p⟩ :=
          checkPattern_eq_of_i_eq l t w' ht Q ⟨P0.i, P0.j - d, P0.p⟩ hQ_cp hP0'_cp heq
        refine ⟨P0, hP0, ?_⟩
        unfold shiftPattern
        simp [hQeq]
      · -- P0.i < Q.i: Q lies strictly right of P0'
        have hgt : P0.i < Q.i := by omega
        have hslice : slice w (Q.i + d) (Q.j + d) = slice w' Q.i Q.j := by
          rw [hw'_left]
          have h := shortenAt_slice_right w P0.i (P0.i + d) Q.i Q.j
            (by omega) (by omega) (by omega) (by omega)
          simpa [Nat.add_sub_cancel_left] using h.symm
        have hQ_w : IsCheckPattern l t w ⟨Q.i + d, Q.j + d, Q.p⟩ := by
          refine ⟨by dsimp; omega, by dsimp; omega, hQ_p1, hQ_pd0, by dsimp; omega,
            by dsimp; rw [hslice]; exact hQ_per,
            by dsimp; rw [hslice]; exact hQ_min, ?_, ?_⟩
          · dsimp only
            rcases hQ_lm with h0 | hne
            · omega
            · right
              intro h1 h2
              have heq1 := shortenAt_getElem_ge w P0.i (P0.i + d) (Q.i - 1)
                (by omega) (by omega) (by omega) (by omega)
              have heq2 := shortenAt_getElem_ge w P0.i (P0.i + d) (Q.i - 1 + Q.p)
                (by omega) (by omega) (by omega) (by omega)
              simp only [Nat.add_sub_cancel_left] at heq1 heq2
              have hi1 : Q.i - 1 + d = Q.i + d - 1 := by omega
              have hi2 : Q.i - 1 + Q.p + d = Q.i + d - 1 + Q.p := by omega
              simp only [hi1, hi2] at heq1 heq2
              rw [← heq1, ← heq2]
              simpa [← hw'_left] using hne (by omega) (by omega)
          · dsimp only
            rcases hQ_rm with hend | hne
            · left; omega
            · right
              intro h1 h2
              have heq1 := shortenAt_getElem_ge w P0.i (P0.i + d) (Q.j - Q.p)
                (by omega) (by omega) (by omega) (by omega)
              have heq2 := shortenAt_getElem_ge w P0.i (P0.i + d) Q.j
                (by omega) (by omega) (by omega) (by omega)
              simp only [Nat.add_sub_cancel_left] at heq1 heq2
              have hi1 : Q.j - Q.p + d = Q.j + d - Q.p := by omega
              simp only [hi1] at heq1
              rw [← heq1, ← heq2]
              simpa [← hw'_left] using hne (by omega) (by omega)
        refine ⟨⟨Q.i + d, Q.j + d, Q.p⟩, (mem_checkPatterns_iff l t w _).mpr hQ_w, ?_⟩
        unfold shiftPattern
        have h1 : ¬ (Q.i + d < P0.i) := by omega
        have h2 : ¬ (Q.i + d = P0.i) := by omega
        simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
  · -- Forward: P ∈ checkPatterns l t w → shiftPattern P0.i d P is a check pattern in w'
    rintro ⟨P, hP, rfl⟩
    have hP_cp := (mem_checkPatterns_iff l t w P).mp hP
    rcases hP_cp with ⟨hP_ij, hP_jw, hP_p1, hP_pd0, hP_len, hP_per, hP_min, hP_lm, hP_rm⟩
    have hP_full : IsCheckPattern l t w P :=
      ⟨hP_ij, hP_jw, hP_p1, hP_pd0, hP_len, hP_per, hP_min, hP_lm, hP_rm⟩
    have hLMin_P : P.p + P.p ≤ LMin l t P.p :=
      LMin_ge_add (l := l) (t := t) (p := P.p) (p' := P.p) ht hP_pd0
    unfold shiftPattern
    by_cases hlt : P.i < P0.i
    · simp only [hlt, ↓reduceIte]
      have hgap := hleft_gap P hP_full hlt
      have hslice : slice w' P.i P.j = slice w P.i P.j := by
        rw [hw'_right]
        exact shortenAt_slice_left w (P0.j - d) P0.j P.i P.j (by omega) hP0_jw (by omega)
      refine ⟨hP_ij, by omega, hP_p1, hP_pd0, hP_len, by rw [hslice]; exact hP_per,
        by rw [hslice]; exact hP_min, ?_, ?_⟩
      · rcases hP_lm with h0 | hne
        · exact Or.inl h0
        · right
          intro h1 h2
          have heq1 := shortenAt_getElem_lt w (P0.j - d) P0.j (P.i - 1) (by omega) hP0_jw (by omega)
          have heq2 := shortenAt_getElem_lt w (P0.j - d) P0.j (P.i - 1 + P.p) (by omega) hP0_jw (by omega)
          have h1' : w'[P.i - 1]'h1 = w[P.i - 1]'(by omega) := by simpa [hw'_right] using heq1
          have h2' : w'[P.i - 1 + P.p]'h2 = w[P.i - 1 + P.p]'(by omega) := by
            simpa [hw'_right] using heq2
          rw [h1', h2']
          exact hne (by omega) (by omega)
      · rcases hP_rm with hend | hne
        · omega
        · right
          intro h1 h2
          have heq1 := shortenAt_getElem_lt w (P0.j - d) P0.j (P.j - P.p) (by omega) hP0_jw (by omega)
          have heq2 := shortenAt_getElem_lt w (P0.j - d) P0.j P.j (by omega) hP0_jw (by omega)
          have h1' : w'[P.j - P.p]'h1 = w[P.j - P.p]'(by omega) := by simpa [hw'_right] using heq1
          have h2' : w'[P.j]'h2 = w[P.j]'(by omega) := by simpa [hw'_right] using heq2
          rw [h1', h2']
          exact hne (by omega) (by omega)
    · by_cases heq : P.i = P0.i
      · simp only [hlt, ↓reduceIte]; simp only [heq, ↓reduceIte]
        have hPeq := checkPattern_eq_of_i_eq l t w ht P P0 hP_full
          ((mem_checkPatterns_iff l t w P0).mp hP0) heq
        subst hPeq
        exact hP0'_cp
      · simp only [hlt, heq, ↓reduceIte]
        have hgap := hright_gap P hP_full (by omega)
        have hslice : slice w' (P.i - d) (P.j - d) = slice w P.i P.j := by
          rw [hw'_left]
          have h := shortenAt_slice_right w P0.i (P0.i + d) (P.i - d) (P.j - d)
            (by omega) (by omega) (by omega) (by omega)
          simp only [Nat.add_sub_cancel_left] at h
          have hi1 : P.i - d + d = P.i := by omega
          have hi2 : P.j - d + d = P.j := by omega
          simpa [hi1, hi2] using h
        refine ⟨by dsimp; omega, by dsimp; omega, hP_p1, hP_pd0, by dsimp; omega,
          by dsimp; rw [hslice]; exact hP_per,
          by dsimp; rw [hslice]; exact hP_min, ?_, ?_⟩
        · dsimp only
          rcases hP_lm with h0 | hne
          · omega
          · right
            intro h1 h2
            have heq1 := shortenAt_getElem_ge w P0.i (P0.i + d) (P.i - d - 1)
              (by omega) (by omega) (by omega) (by omega)
            have heq2 := shortenAt_getElem_ge w P0.i (P0.i + d) (P.i - d - 1 + P.p)
              (by omega) (by omega) (by omega) (by omega)
            simp only [Nat.add_sub_cancel_left] at heq1 heq2
            have hi1 : P.i - d - 1 + d = P.i - 1 := by omega
            have hi2 : P.i - d - 1 + P.p + d = P.i - 1 + P.p := by omega
            simp only [hi1, hi2] at heq1 heq2
            have h1' : w'[P.i - d - 1]'h1 = w[P.i - 1]'(by omega) := by simpa [hw'_left] using heq1
            have h2' : w'[P.i - d - 1 + P.p]'h2 = w[P.i - 1 + P.p]'(by omega) := by
              simpa [hw'_left] using heq2
            rw [h1', h2']
            exact hne (by omega) (by omega)
        · dsimp only
          rcases hP_rm with hend | hne
          · left; omega
          · right
            intro h1 h2
            have heq1 := shortenAt_getElem_ge w P0.i (P0.i + d) (P.j - d - P.p)
              (by omega) (by omega) (by omega) (by omega)
            have heq2 := shortenAt_getElem_ge w P0.i (P0.i + d) (P.j - d)
              (by omega) (by omega) (by omega) (by omega)
            simp only [Nat.add_sub_cancel_left] at heq1 heq2
            have hi1 : P.j - d - P.p + d = P.j - P.p := by omega
            have hi2 : P.j - d + d = P.j := by omega
            simp only [hi1, hi2] at heq1 heq2
            have h1' : w'[P.j - d - P.p]'h1 = w[P.j - P.p]'(by omega) := by
              simpa [hw'_left] using heq1
            have h2' : w'[P.j - d]'h2 = w[P.j]'(by omega) := by simpa [hw'_left] using heq2
            rw [h1', h2']
            exact hne (by omega) (by omega)

/-! ## Section 5: Canonical Collapse, Lemma 2(3), and Exact Invertibility -/

/-- Number of symbols deleted from a check pattern `P` during canonical collapse:
    `k * p` where `k = (P.len - LMin l t P.p) / P.p`. -/
def delCount (l t : Nat) (P : CheckPattern) : Nat :=
  ((P.len - LMin l t P.p) / P.p) * P.p

theorem delCount_dvd (l t : Nat) (P : CheckPattern) : P.p ∣ delCount l t P :=
  ⟨(P.len - LMin l t P.p) / P.p, by unfold delCount; exact Nat.mul_comm _ _⟩

theorem delCount_le (l t : Nat) (P : CheckPattern) (hlen : LMin l t P.p ≤ P.len) :
    LMin l t P.p + delCount l t P ≤ P.len := by
  unfold delCount
  have h := Nat.div_mul_le_self (P.len - LMin l t P.p) P.p
  omega

theorem len_sub_delCount (l t : Nat) (P : CheckPattern)
    (hlen : LMin l t P.p ≤ P.len) :
    P.len - delCount l t P = LMin l t P.p + (P.len - LMin l t P.p) % P.p := by
  unfold delCount
  have h := Nat.div_add_mod (P.len - LMin l t P.p) P.p
  rw [Nat.mul_comm] at h
  omega

theorem len_sub_delCount_lt_two_l (l t : Nat) (P : CheckPattern)
    (ht : t + 2 ≤ l) (hp1 : 1 ≤ P.p) (hpd0 : P.p ≤ d0 t)
    (hlen : LMin l t P.p ≤ P.len) :
    P.len - delCount l t P < 2 * l := by
  rw [len_sub_delCount l t P hlen]
  have hmod : (P.len - LMin l t P.p) % P.p < P.p := Nat.mod_lt _ (by omega)
  have hlt := LMin_add_sub_one_lt_two_l ht hpd0
  omega

theorem delCount_shrink (l t : Nat) (P : CheckPattern) (d : Nat)
    (hp1 : 1 ≤ P.p) (hd : P.p ∣ d) (hlen : LMin l t P.p + d ≤ P.len) :
    d + delCount l t ⟨P.i, P.j - d, P.p⟩ = delCount l t P := by
  rcases hd with ⟨k, rfl⟩
  unfold delCount CheckPattern.len
  dsimp only
  have hsub : P.j - P.p * k - P.i - LMin l t P.p + k * P.p = P.j - P.i - LMin l t P.p := by
    have : k * P.p = P.p * k := Nat.mul_comm k P.p
    unfold CheckPattern.len at hlen
    omega
  have hdiv := Nat.add_mul_div_right (P.j - P.p * k - P.i - LMin l t P.p) k (by omega : 0 < P.p)
  rw [hsub] at hdiv
  rw [hdiv, Nat.add_mul, Nat.mul_comm k P.p]
  omega

/-- Collapse a suffix of check patterns from right to left. -/
def collapseAux {q : Nat} (l t : Nat) (w : Word q) : List CheckPattern → Word q
  | [] => w
  | P :: ps =>
    let w' := collapseAux l t w ps
    shortenAt w' P.i (P.i + delCount l t P)

/-- Canonical collapse `w̄` of `w`: shortens every check pattern `P` by `delCount l t P`. -/
def collapse {q : Nat} (l t : Nat) (w : Word q) : Word q :=
  collapseAux l t w (checkPatterns l t w)

/-- Elementary `shortenAt` composition at the same position. -/
theorem shortenAt_shortenAt_same {q : Nat} (u : Word q) (a d1 d2 : Nat)
    (h : a + d1 + d2 ≤ u.length) :
    shortenAt (shortenAt u a (a + d1)) a (a + d2) = shortenAt u a (a + (d1 + d2)) := by
  have hlen1 : (shortenAt u a (a + d1)).length = u.length - d1 := by
    have := shortenAt_length u a (a + d1) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  have hlenL : (shortenAt (shortenAt u a (a + d1)) a (a + d2)).length = u.length - (d1 + d2) := by
    have := shortenAt_length (shortenAt u a (a + d1)) a (a + d2) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left, hlen1] at this
    omega
  have hlenR : (shortenAt u a (a + (d1 + d2))).length = u.length - (d1 + d2) := by
    have := shortenAt_length u a (a + (d1 + d2)) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  apply List.ext_getElem (by rw [hlenL, hlenR])
  intro k hk1 hk2
  rw [hlenL] at hk1
  by_cases hka : k < a
  · rw [shortenAt_getElem_lt _ a (a + d2) k (by omega) (by omega) hka]
    rw [shortenAt_getElem_lt u a (a + d1) k (by omega) (by omega) hka]
    rw [shortenAt_getElem_lt u a (a + (d1 + d2)) k (by omega) (by omega) hka]
  · have h1 := shortenAt_getElem_ge (shortenAt u a (a + d1)) a (a + d2) k
      (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at h1
    rw [h1]
    have h2 := shortenAt_getElem_ge u a (a + d1) (k + d2)
      (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at h2
    rw [h2]
    have h3 := shortenAt_getElem_ge u a (a + (d1 + d2)) k
      (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at h3
    rw [h3]
    congr 1; omega

/-- Elementary commutation of two disjoint `shortenAt` operations (`y + dy ≤ x`). -/
theorem shortenAt_shortenAt_comm {q : Nat} (u : Word q) (y dy x dx : Nat)
    (hyx : y + dy ≤ x) (hx : x + dx ≤ u.length) :
    shortenAt (shortenAt u y (y + dy)) (x - dy) (x - dy + dx) =
      shortenAt (shortenAt u x (x + dx)) y (y + dy) := by
  have hlen_y : (shortenAt u y (y + dy)).length = u.length - dy := by
    have := shortenAt_length u y (y + dy) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  have hlen_x : (shortenAt u x (x + dx)).length = u.length - dx := by
    have := shortenAt_length u x (x + dx) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  have hlenL : (shortenAt (shortenAt u y (y + dy)) (x - dy) (x - dy + dx)).length =
      u.length - dy - dx := by
    have := shortenAt_length (shortenAt u y (y + dy)) (x - dy) (x - dy + dx) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left, hlen_y] using this
  have hlenR : (shortenAt (shortenAt u x (x + dx)) y (y + dy)).length =
      u.length - dy - dx := by
    have := shortenAt_length (shortenAt u x (x + dx)) y (y + dy) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left, hlen_x] at this
    omega
  apply List.ext_getElem (by rw [hlenL, hlenR])
  intro k hk1 hk2
  rw [hlenL] at hk1
  by_cases hky : k < y
  · rw [shortenAt_getElem_lt _ (x - dy) (x - dy + dx) k (by omega) (by omega) (by omega)]
    rw [shortenAt_getElem_lt u y (y + dy) k (by omega) (by omega) hky]
    rw [shortenAt_getElem_lt _ y (y + dy) k (by omega) (by omega) hky]
    rw [shortenAt_getElem_lt u x (x + dx) k (by omega) (by omega) (by omega)]
  · by_cases hkx : k < x - dy
    · rw [shortenAt_getElem_lt _ (x - dy) (x - dy + dx) k (by omega) (by omega) hkx]
      have h1 := shortenAt_getElem_ge u y (y + dy) k (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at h1
      rw [h1]
      have h2 := shortenAt_getElem_ge (shortenAt u x (x + dx)) y (y + dy) k
        (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at h2
      rw [h2]
      rw [shortenAt_getElem_lt u x (x + dx) (k + dy) (by omega) (by omega) (by omega)]
    · have h1 := shortenAt_getElem_ge (shortenAt u y (y + dy)) (x - dy) (x - dy + dx) k
        (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at h1
      rw [h1]
      have h2 := shortenAt_getElem_ge u y (y + dy) (k + dx)
        (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at h2
      rw [h2]
      have h3 := shortenAt_getElem_ge (shortenAt u x (x + dx)) y (y + dy) k
        (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at h3
      rw [h3]
      have h4 := shortenAt_getElem_ge u x (x + dx) (k + dy)
        (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at h4
      rw [h4]
      congr 1; omega

/-- Explicit collapsed pattern list: accumulates the total deleted symbols `acc` from left to right. -/
def collapsedPatternsAux (l t : Nat) : Nat → List CheckPattern → List CheckPattern
  | _, [] => []
  | acc, P :: ps =>
    let d := delCount l t P
    ⟨P.i - acc, P.j - acc - d, P.p⟩ :: collapsedPatternsAux l t (acc + d) ps

private theorem shiftPattern_map_collapsedPatternsAux (l t : Nat) (P_i d : Nat) :
    ∀ (ps : List CheckPattern) (acc : Nat),
      (∀ Q ∈ collapsedPatternsAux l t acc ps, P_i < Q.i) →
      (collapsedPatternsAux l t acc ps).map (shiftPattern P_i d) =
        collapsedPatternsAux l t (acc + d) ps
  | [], _, _ => rfl
  | Q :: qs, acc, hlt => by
    simp only [collapsedPatternsAux, List.map_cons]
    have hQ : P_i < Q.i - acc :=
      hlt ⟨Q.i - acc, Q.j - acc - delCount l t Q, Q.p⟩ (by simp [collapsedPatternsAux])
    have hne1 : ¬ (Q.i - acc < P_i) := by omega
    have hne2 : ¬ (Q.i - acc = P_i) := by omega
    have hhead : shiftPattern P_i d ⟨Q.i - acc, Q.j - acc - delCount l t Q, Q.p⟩ =
        ⟨Q.i - (acc + d), Q.j - (acc + d) - delCount l t Q, Q.p⟩ := by
      unfold shiftPattern
      simp only [hne1, hne2, ↓reduceIte]
      congr 1 <;> omega
    rw [hhead]
    congr 1
    have hlt' : ∀ R ∈ collapsedPatternsAux l t (acc + delCount l t Q) qs, P_i < R.i := by
      intro R hR
      exact hlt R (by simp [collapsedPatternsAux, hR])
    have ih := shiftPattern_map_collapsedPatternsAux l t P_i d qs (acc + delCount l t Q) hlt'
    rw [ih]
    have hcomm : acc + delCount l t Q + d = acc + d + delCount l t Q := by omega
    rw [hcomm]

private theorem checkPatterns_collapseAux_eq {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    ∀ (pref suf : List CheckPattern),
      checkPatterns l t w = pref ++ suf →
      checkPatterns l t (collapseAux l t w suf) = pref ++ collapsedPatternsAux l t 0 suf := by
  intro pref suf
  induction suf generalizing pref with
  | nil =>
    intro hsplit
    simpa [collapseAux, collapsedPatternsAux] using hsplit
  | cons P ps ih =>
    intro hsplit
    have hsplit' : checkPatterns l t w = (pref ++ [P]) ++ ps := by
      simp [hsplit, List.append_assoc]
    have hps := ih (pref ++ [P]) hsplit'
    have hP_in_ps : P ∈ checkPatterns l t (collapseAux l t w ps) := by
      rw [hps]; simp
    have hP_cp := (mem_checkPatterns_iff l t _ P).mp hP_in_ps
    have hPi_lt : P.i < P.j := hP_cp.1
    have hdvd : P.p ∣ delCount l t P := delCount_dvd l t P
    have hlen : LMin l t P.p + delCount l t P ≤ P.j - P.i := delCount_le l t P hP_cp.2.2.2.2.1
    have hshort := checkPatterns_shortenAt l t (collapseAux l t w ps) ht P hP_in_ps
      P.i (delCount l t P) hdvd hlen (Nat.le_refl _) (by omega)
    have hpw := checkPatterns_pairwise_lt l t (collapseAux l t w ps) ht
    rw [hps] at hpw
    have hpw1 := List.pairwise_append.mp hpw
    have hpw_left := List.pairwise_append.mp hpw1.1
    have hpref_lt : ∀ Q ∈ pref, Q.i < P.i := fun Q hQ => hpw_left.2.2 Q hQ P (by simp)
    have hsuf_gt : ∀ Q ∈ collapsedPatternsAux l t 0 ps, P.i < Q.i :=
      fun Q hQ => hpw1.2.2 P (by simp) Q hQ
    simp only [collapseAux, hshort, hps, List.map_append, List.map_cons,
      List.append_assoc, List.cons_append, List.nil_append]
    have hmap_pref : pref.map (shiftPattern P.i (delCount l t P)) = pref := by
      rw [List.map_congr_left (g := id) (fun Q hQ => by
        unfold shiftPattern; simp [hpref_lt Q hQ])]
      exact List.map_id pref
    have hshift_P : shiftPattern P.i (delCount l t P) P =
        ⟨P.i - 0, P.j - 0 - delCount l t P, P.p⟩ := by
      unfold shiftPattern
      have h1 : ¬ (P.i < P.i) := Nat.lt_irrefl _
      simp only [h1, ↓reduceIte, Nat.sub_zero]
    rw [hmap_pref, hshift_P]
    rw [shiftPattern_map_collapsedPatternsAux l t P.i (delCount l t P) ps 0 hsuf_gt]
    simp [collapsedPatternsAux]

theorem checkPatterns_collapse {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    checkPatterns l t (collapse l t w) = collapsedPatternsAux l t 0 (checkPatterns l t w) := by
  unfold collapse
  simpa using checkPatterns_collapseAux_eq l t w ht [] (checkPatterns l t w) rfl

theorem collapsedPatternsAux_length (l t : Nat) :
    ∀ (acc : Nat) (ps : List CheckPattern),
      (collapsedPatternsAux l t acc ps).length = ps.length
  | _, [] => rfl
  | acc, P :: ps => by
    simp [collapsedPatternsAux, collapsedPatternsAux_length l t (acc + delCount l t P) ps]

/-- Lemma 2(3a): Canonical collapse preserves the number of check patterns `M(w̄) = M(w)`. -/
theorem checkPatterns_collapse_length {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    (checkPatterns l t (collapse l t w)).length = (checkPatterns l t w).length := by
  rw [checkPatterns_collapse l t w ht, collapsedPatternsAux_length]

theorem patternLengths_collapse_length {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    (patternLengths l t (collapse l t w)).length = (patternLengths l t w).length := by
  simp only [patternLengths, List.length_map, checkPatterns_collapse_length l t w ht]

private theorem collapsedPatternsAux_periods (l t : Nat) :
    ∀ (acc : Nat) (ps : List CheckPattern),
      (collapsedPatternsAux l t acc ps).map (·.p) = ps.map (·.p)
  | _, [] => rfl
  | acc, P :: ps => by
    simp [collapsedPatternsAux, collapsedPatternsAux_periods l t (acc + delCount l t P) ps]

/-- Lemma 2(3b): Canonical collapse preserves all minimal periods `p_m`. -/
theorem patternPeriods_collapse {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    patternPeriods l t (collapse l t w) = patternPeriods l t w := by
  simp only [patternPeriods, checkPatterns_collapse l t w ht, collapsedPatternsAux_periods]

private theorem mem_collapsedPatternsAux_len_le {q : Nat} (l t : Nat) (w : Word q) :
    ∀ (acc : Nat) (ps : List CheckPattern),
      (∀ P ∈ ps, P ∈ checkPatterns l t w) →
      ∀ Q ∈ collapsedPatternsAux l t acc ps,
        ∃ P ∈ checkPatterns l t w, Q.p = P.p ∧ Q.len ≤ P.len - delCount l t P := by
  intro acc ps
  induction ps generalizing acc with
  | nil => intro _ Q hQ; simp [collapsedPatternsAux] at hQ
  | cons P ps ih =>
    intro hmem Q hQ
    simp only [collapsedPatternsAux, List.mem_cons] at hQ
    rcases hQ with rfl | hQps
    · refine ⟨P, hmem P (by simp), rfl, ?_⟩
      unfold CheckPattern.len
      dsimp only
      omega
    · exact ih (acc + delCount l t P) (fun R hR => hmem R (by simp [hR])) Q hQps

/-- Lemma 2(3c): Every check pattern of the collapsed word `w̄` has length `< 2 * l`. -/
theorem patternLengths_collapse_lt_two_l {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    ∀ len ∈ patternLengths l t (collapse l t w), len < 2 * l := by
  intro len hlen
  simp only [patternLengths, List.mem_map] at hlen
  rcases hlen with ⟨Q, hQ, rfl⟩
  rw [checkPatterns_collapse l t w ht] at hQ
  rcases mem_collapsedPatternsAux_len_le l t w 0 (checkPatterns l t w) (fun _ h => h) Q hQ with
    ⟨P, hP, _, hQle⟩
  have hP_cp := (mem_checkPatterns_iff l t w P).mp hP
  have hlt := len_sub_delCount_lt_two_l l t P ht hP_cp.2.2.1 hP_cp.2.2.2.1 hP_cp.2.2.2.2.1
  omega

theorem collapseAux_append {q : Nat} (l t : Nat) (w : Word q) :
    ∀ (ps1 ps2 : List CheckPattern),
      collapseAux l t w (ps1 ++ ps2) = collapseAux l t (collapseAux l t w ps2) ps1
  | [], _ => rfl
  | P :: ps1, ps2 => by
    simp only [List.cons_append, collapseAux, collapseAux_append l t w ps1 ps2]

theorem shortenAt_self {q : Nat} (w : Word q) (a : Nat) (_ha : a ≤ w.length) :
    shortenAt w a a = w := by
  unfold shortenAt slice
  simp only [List.drop_zero, Nat.sub_zero]
  have htake : (w.drop a).take (w.length - a) = w.drop a := by
    rw [List.take_of_length_le]; simp
  rw [htake, List.take_append_drop]

private theorem collapseAux_of_delCount_zero {q : Nat} (l t : Nat) (w : Word q) :
    ∀ (ps : List CheckPattern),
      (∀ P ∈ ps, delCount l t P = 0 ∧ P.i ≤ w.length) →
      collapseAux l t w ps = w
  | [], _ => rfl
  | P :: ps, h => by
    have hps := collapseAux_of_delCount_zero l t w ps (fun Q hQ => h Q (by simp [hQ]))
    have hP := h P (by simp)
    simp only [collapseAux, hps, hP.1, Nat.add_zero]
    exact shortenAt_self w P.i hP.2

/-- Lemma 2(3d): Canonical collapse is idempotent: `collapse l t (collapse l t w) = collapse l t w`. -/
theorem collapse_idempotent {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    collapse l t (collapse l t w) = collapse l t w := by
  change collapseAux l t (collapse l t w) (checkPatterns l t (collapse l t w)) = collapse l t w
  apply collapseAux_of_delCount_zero
  intro Q hQ
  have hQ_cp := (mem_checkPatterns_iff l t (collapse l t w) Q).mp hQ
  have hQ_mem := hQ
  rw [checkPatterns_collapse l t w ht] at hQ_mem
  rcases mem_collapsedPatternsAux_len_le l t w 0 (checkPatterns l t w) (fun _ h => h) Q hQ_mem with
    ⟨P, hP, hQp, hQle⟩
  have hP_cp := (mem_checkPatterns_iff l t w P).mp hP
  have hPp1 := hP_cp.2.2.1
  have hQi_lt := hQ_cp.1
  have hQj_le := hQ_cp.2.1
  have hsub := len_sub_delCount l t P hP_cp.2.2.2.2.1
  have hmod : (P.len - LMin l t P.p) % P.p < P.p := Nat.mod_lt _ (by omega)
  have hQlt : Q.len - LMin l t Q.p < Q.p := by rw [hQp]; omega
  refine ⟨?_, by omega⟩
  unfold delCount
  rw [Nat.div_eq_of_lt hQlt]
  simp

/-- Deleting `d` symbols (a multiple of `p`) anywhere inside a `p`-periodic interval gives the same word
    as deleting `d` symbols at the left endpoint `P0.i`. -/
theorem shortenAt_eq_of_periodic {q : Nat} (w : Word q) (i j p a d : Nat)
    (_hp1 : 1 ≤ p) (hj : j ≤ w.length) (hper : HasPeriod (slice w i j) p)
    (hdvd : p ∣ d) (ha1 : i ≤ a) (ha2 : a + d ≤ j) :
    shortenAt w a (a + d) = shortenAt w i (i + d) := by
  have hlen1 : (shortenAt w a (a + d)).length = w.length - d := by
    have := shortenAt_length w a (a + d) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  have hlen2 : (shortenAt w i (i + d)).length = w.length - d := by
    have := shortenAt_length w i (i + d) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  apply List.ext_getElem (by rw [hlen1, hlen2])
  intro k hk1 hk2
  rw [hlen1] at hk1
  by_cases hki : k < i
  · rw [shortenAt_getElem_lt w a (a + d) k (by omega) (by omega) (by omega)]
    rw [shortenAt_getElem_lt w i (i + d) k (by omega) (by omega) hki]
  · by_cases hka : k < a
    · rw [shortenAt_getElem_lt w a (a + d) k (by omega) (by omega) hka]
      have hR := shortenAt_getElem_ge w i (i + d) k (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at hR
      rw [hR]
      rcases hdvd with ⟨m, rfl⟩
      have hcomm : m * p = p * m := Nat.mul_comm m p
      have hper' := hasPeriod_add_mul (slice w i j) p hper m (k - i) (by
        rw [slice_length w i j hj]; omega)
      rw [slice_getElem w i j (k - i) (by rw [slice_length w i j hj]; omega),
          slice_getElem w i j (k - i + m * p) (by rw [slice_length w i j hj]; omega)] at hper'
      have h1 : i + (k - i) = k := by omega
      have h2 : i + (k - i + m * p) = k + p * m := by omega
      simp only [h1, h2] at hper'
      exact hper'
    · have hL := shortenAt_getElem_ge w a (a + d) k (by omega) (by omega) (by omega) (by omega)
      have hR := shortenAt_getElem_ge w i (i + d) k (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at hL hR
      rw [hL, hR]

private theorem collapseAux_map_shiftPattern {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (P0 : CheckPattern) (d : Nat) (hdlen : LMin l t P0.p + d ≤ P0.j - P0.i) :
    ∀ (suf : List CheckPattern),
      (∃ pref, checkPatterns l t w = pref ++ suf ∧ P0 ∈ pref) →
      collapseAux l t (shortenAt w P0.i (P0.i + d)) (suf.map (shiftPattern P0.i d)) =
        shortenAt (collapseAux l t w suf) P0.i (P0.i + d) := by
  intro suf
  induction suf with
  | nil => intro _; rfl
  | cons Q qs ih =>
    rintro ⟨pref, hsplit, hP0⟩
    have hsplit' : checkPatterns l t w = (pref ++ [Q]) ++ qs := by
      simp [hsplit, List.append_assoc]
    have hih := ih ⟨pref ++ [Q], hsplit', List.mem_append_left _ hP0⟩
    simp only [List.map_cons, collapseAux, hih]
    have hcp_qs := checkPatterns_collapseAux_eq l t w ht (pref ++ [Q]) qs hsplit'
    have hP0_qs : P0 ∈ checkPatterns l t (collapseAux l t w qs) := by
      rw [hcp_qs]; exact List.mem_append_left _ (List.mem_append_left _ hP0)
    have hQ_qs : Q ∈ checkPatterns l t (collapseAux l t w qs) := by
      rw [hcp_qs]; exact List.mem_append_left _ (by simp)
    have hpw := checkPatterns_pairwise_lt l t (collapseAux l t w qs) ht
    rw [hcp_qs] at hpw
    have hP0_lt_Q : P0.i < Q.i := by
      have h1 := (List.pairwise_append.mp hpw).1
      exact (List.pairwise_append.mp h1).2.2 P0 hP0 Q (by simp)
    have hP0_cp := (mem_checkPatterns_iff l t _ P0).mp hP0_qs
    have hQ_cp := (mem_checkPatterns_iff l t _ Q).mp hQ_qs
    have hdisj := checkPattern_core_disjoint_left l t _ ht P0 Q hP0_cp hQ_cp hP0_lt_Q
    have hd_le_Q : P0.i + d ≤ Q.i := by omega
    have hQ_del_le : LMin l t Q.p + delCount l t Q ≤ Q.j - Q.i :=
      delCount_le l t Q hQ_cp.2.2.2.2.1
    have hQj_le : Q.j ≤ (collapseAux l t w qs).length := hQ_cp.2.1
    have hshiftQ : shiftPattern P0.i d Q = ⟨Q.i - d, Q.j - d, Q.p⟩ := by
      unfold shiftPattern
      have h1 : ¬ (Q.i < P0.i) := by omega
      have h2 : ¬ (Q.i = P0.i) := by omega
      simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
    have hdel_eq : delCount l t (shiftPattern P0.i d Q) = delCount l t Q := by
      rw [hshiftQ]
      unfold delCount CheckPattern.len
      dsimp only
      have hsub : Q.j - d - (Q.i - d) = Q.j - Q.i := by omega
      rw [hsub]
    rw [hdel_eq, hshiftQ]
    dsimp only
    have hQi_lt := hQ_cp.1
    exact shortenAt_shortenAt_comm (collapseAux l t w qs) P0.i d Q.i (delCount l t Q)
      hd_le_Q (by omega)

/-- Shortening a check pattern `P0` by a multiple `d` of `P0.p` while keeping length `≥ LMin l t P0.p`
    preserves the canonical collapse `collapse l t w`. -/
theorem collapse_shortenAt {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (P0 : CheckPattern) (hP0 : P0 ∈ checkPatterns l t w)
    (a d : Nat) (hdvd : P0.p ∣ d) (hdlen : LMin l t P0.p + d ≤ P0.j - P0.i)
    (ha1 : P0.i ≤ a) (ha2 : a + d ≤ P0.j) :
    collapse l t (shortenAt w a (a + d)) = collapse l t w := by
  have hP0_cp := (mem_checkPatterns_iff l t w P0).mp hP0
  rw [shortenAt_eq_of_periodic w P0.i P0.j P0.p a d hP0_cp.2.2.1 hP0_cp.2.1
    hP0_cp.2.2.2.2.2.1 hdvd ha1 ha2]
  rcases List.append_of_mem hP0 with ⟨pref, suf, hsplit⟩
  have hshort := checkPatterns_shortenAt l t w ht P0 hP0 P0.i d hdvd hdlen (Nat.le_refl _) (by omega)
  have hpw := checkPatterns_pairwise_lt l t w ht
  rw [hsplit] at hpw
  have hpref_lt : ∀ Q ∈ pref, Q.i < P0.i := by
    intro Q hQ
    exact (List.pairwise_append.mp hpw).2.2 Q hQ P0 (by simp)
  have hmap_pref : pref.map (shiftPattern P0.i d) = pref := by
    rw [List.map_congr_left (g := id) (fun Q hQ => by
      unfold shiftPattern; simp [hpref_lt Q hQ])]
    exact List.map_id pref
  have hshift_P0 : shiftPattern P0.i d P0 = ⟨P0.i, P0.j - d, P0.p⟩ := by
    unfold shiftPattern
    have h1 : ¬ (P0.i < P0.i) := Nat.lt_irrefl _
    simp only [h1, ↓reduceIte]
  unfold collapse
  rw [hshort, hsplit]
  simp only [List.map_append, List.map_cons, hmap_pref, hshift_P0]
  rw [collapseAux_append, collapseAux_append]
  congr 1
  simp only [collapseAux]
  rw [collapseAux_map_shiftPattern l t w ht P0 d hdlen suf ⟨pref ++ [P0], by simp [hsplit, List.append_assoc], by simp⟩]
  have hcp_suf := checkPatterns_collapseAux_eq l t w ht (pref ++ [P0]) suf
    (by simp [hsplit, List.append_assoc])
  have hP0_in_suf : P0 ∈ checkPatterns l t (collapseAux l t w suf) := by
    rw [hcp_suf]; simp
  have hP0_suf_cp := (mem_checkPatterns_iff l t _ P0).mp hP0_in_suf
  have hP0_suf_j : P0.j ≤ (collapseAux l t w suf).length := hP0_suf_cp.2.1
  have hdel_shrink : d + delCount l t ⟨P0.i, P0.j - d, P0.p⟩ = delCount l t P0 :=
    delCount_shrink l t P0 d hP0_cp.2.2.1 hdvd hdlen
  have hdel_le : LMin l t P0.p + delCount l t P0 ≤ P0.j - P0.i :=
    delCount_le l t P0 hP0_cp.2.2.2.2.1
  rw [shortenAt_shortenAt_same (collapseAux l t w suf) P0.i d (delCount l t ⟨P0.i, P0.j - d, P0.p⟩)
    (by omega)]
  rw [hdel_shrink]

/-! ### Exact Invertibility of `(collapse, patternLengths)` -/

/-- Repeat a list `k` times. -/
def repeatList {α : Type} : Nat → List α → List α
  | 0, _ => []
  | k + 1, s => s ++ repeatList k s

theorem repeatList_length {α : Type} (k : Nat) (s : List α) :
    (repeatList k s).length = k * s.length := by
  induction k with
  | zero => simp [repeatList]
  | succ k ih =>
    simp only [repeatList, List.length_append, ih, Nat.succ_mul]
    omega

theorem repeatList_getElem {α : Type} (k : Nat) (s : List α) (hs : 0 < s.length) (r : Nat)
    (hr : r < (repeatList k s).length) :
    (repeatList k s)[r] = s[r % s.length]'(Nat.mod_lt r hs) := by
  induction k generalizing r with
  | zero => simp [repeatList] at hr
  | succ k ih =>
    simp only [repeatList]
    by_cases hrs : r < s.length
    · rw [List.getElem_append_left hrs]
      congr 1
      exact (Nat.mod_eq_of_lt hrs).symm
    · rw [List.getElem_append_right (by omega)]
      have hr' : r - s.length < (repeatList k s).length := by
        rw [repeatList_length] at hr ⊢
        simp only [Nat.succ_mul] at hr
        omega
      rw [ih (r - s.length) hr']
      congr 1
      have hmod : (r - s.length + s.length) % s.length = (r - s.length) % s.length :=
        Nat.add_mod_right _ _
      have hadd : r - s.length + s.length = r := by omega
      rw [hadd] at hmod
      exact hmod.symm

/-- Insert a word `s` into `u` at position `i`. -/
def insertAt {α : Type} (u : List α) (i : Nat) (s : List α) : List α :=
  u.take i ++ s ++ u.drop i

theorem insertAt_shortenAt {q : Nat} (w : Word q) (i d : Nat) (hi : i + d ≤ w.length) :
    insertAt (shortenAt w i (i + d)) i (slice w i (i + d)) = w := by
  unfold insertAt shortenAt slice
  simp only [List.drop_zero, Nat.sub_zero]
  have htake_len : (w.take i).length = i := by simp [List.length_take]; omega
  have htail : (w.drop (i + d)).take (w.length - (i + d)) = w.drop (i + d) := by
    rw [List.take_of_length_le]; simp
  rw [htail]
  have hdrop_take : (w.take i).drop i = [] := List.drop_eq_nil_of_le (by omega)
  rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
  rw [List.drop_append_of_le_length (by omega), hdrop_take, List.nil_append]
  rw [List.append_assoc]
  have hmid : (w.drop i).take (i + d - i) ++ w.drop (i + d) = w.drop i := by
    rw [Nat.add_sub_cancel_left]
    have hdrop : w.drop (i + d) = (w.drop i).drop d := by
      rw [List.drop_drop]
    rw [hdrop, List.take_append_drop]
  rw [hmid, List.take_append_drop]

theorem insertAt_shortenAt_comm {q : Nat} (v : Word q) (y dy x : Nat) (s : Word q)
    (hyx : y + dy ≤ x) (hx : x ≤ v.length) :
    insertAt (shortenAt v y (y + dy)) (x - dy) s =
      shortenAt (insertAt v x s) y (y + dy) := by
  have hlen_sh : (shortenAt v y (y + dy)).length = v.length - dy := by
    have := shortenAt_length v y (y + dy) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  have hlen_ins : (insertAt v x s).length = v.length + s.length := by
    unfold insertAt
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  have hlenL : (insertAt (shortenAt v y (y + dy)) (x - dy) s).length = v.length - dy + s.length := by
    unfold insertAt
    simp only [List.length_append, List.length_take, List.length_drop, hlen_sh]
    omega
  have hlenR : (shortenAt (insertAt v x s) y (y + dy)).length = v.length - dy + s.length := by
    have := shortenAt_length (insertAt v x s) y (y + dy) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left, hlen_ins] at this
    omega
  unfold insertAt
  apply List.ext_getElem (by
    change (insertAt (shortenAt v y (y + dy)) (x - dy) s).length =
      (shortenAt (insertAt v x s) y (y + dy)).length
    rw [hlenL, hlenR])
  intro k hk1 hk2
  have hk1' : k < v.length - dy + s.length := by
    change k < (insertAt (shortenAt v y (y + dy)) (x - dy) s).length at hk1
    omega
  have htk : ((shortenAt v y (y + dy)).take (x - dy)).length = x - dy := by
    simp [List.length_take, hlen_sh]; omega
  have htkv : (v.take x).length = x := by simp [List.length_take]; omega
  by_cases hky : k < y
  · rw [List.getElem_append_left (by simp [List.length_append, htk]; omega)]
    rw [List.getElem_append_left (by omega)]
    rw [List.getElem_take]
    rw [shortenAt_getElem_lt v y (y + dy) k (by omega) (by omega) hky]
    rw [shortenAt_getElem_lt (v.take x ++ s ++ v.drop x) y (y + dy) k (by omega)
      (by simp [List.length_append, List.length_take, List.length_drop]; omega) hky]
    rw [List.getElem_append_left (by simp [List.length_append, htkv]; omega)]
    rw [List.getElem_append_left (by omega)]
    rw [List.getElem_take]
  · by_cases hkx : k < x - dy
    · rw [List.getElem_append_left (by simp [List.length_append, htk]; omega)]
      rw [List.getElem_append_left (by omega)]
      rw [List.getElem_take]
      have hsh1 := shortenAt_getElem_ge v y (y + dy) k (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left] at hsh1
      rw [hsh1]
      have hsh2 := shortenAt_getElem_ge (v.take x ++ s ++ v.drop x) y (y + dy) k (by omega)
        (by simp [List.length_append, List.length_take, List.length_drop]; omega) (by omega)
        (by simp [List.length_append, List.length_take, List.length_drop]; omega)
      simp only [Nat.add_sub_cancel_left] at hsh2
      rw [hsh2]
      rw [List.getElem_append_left (by simp [List.length_append, htkv]; omega)]
      rw [List.getElem_append_left (by omega)]
      rw [List.getElem_take]
    · by_cases hks : k < x - dy + s.length
      · rw [List.getElem_append_left (by simp [List.length_append, htk]; omega)]
        rw [List.getElem_append_right (by omega)]
        have hsh2 := shortenAt_getElem_ge (v.take x ++ s ++ v.drop x) y (y + dy) k (by omega)
          (by simp [List.length_append, List.length_take, List.length_drop]; omega) (by omega)
          (by simp [List.length_append, List.length_take, List.length_drop]; omega)
        simp only [Nat.add_sub_cancel_left] at hsh2
        rw [hsh2]
        rw [List.getElem_append_left (by simp [List.length_append, htkv]; omega)]
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      · rw [List.getElem_append_right (by simp [List.length_append, htk]; omega)]
        rw [List.getElem_drop]
        have hsh1 := shortenAt_getElem_ge v y (y + dy)
          (x - dy + (k - ((shortenAt v y (y + dy)).take (x - dy) ++ s).length))
          (by omega) (by omega) (by simp [List.length_append, htk]; omega)
          (by simp [List.length_append, htk]; omega)
        simp only [Nat.add_sub_cancel_left] at hsh1
        rw [hsh1]
        have hsh2 := shortenAt_getElem_ge (v.take x ++ s ++ v.drop x) y (y + dy) k (by omega)
          (by simp [List.length_append, List.length_take, List.length_drop]; omega) (by omega)
          (by simp [List.length_append, List.length_take, List.length_drop]; omega)
        simp only [Nat.add_sub_cancel_left] at hsh2
        rw [hsh2]
        rw [List.getElem_append_right (by simp [List.length_append, htkv]; omega)]
        rw [List.getElem_drop]
        congr 1; simp [List.length_append, htk, htkv]; omega

/-- Expand a collapsed word `wbar` using the target length list `Ls`, reading each period block
    directly from `wbar` and inserting from right to left. -/
def expandAux {q : Nat} (wbar : Word q) : List (CheckPattern × Nat) → Word q
  | [] => wbar
  | (Pbar, L) :: rest =>
    let u := expandAux wbar rest
    let d := L - Pbar.len
    let block := slice wbar Pbar.i (Pbar.i + Pbar.p)
    insertAt u Pbar.i (repeatList (d / Pbar.p) block)

def expand {q : Nat} (l t : Nat) (wbar : Word q) (Ls : List Nat) : Word q :=
  expandAux wbar ((checkPatterns l t wbar).zip Ls)

private theorem shortenAt_getElem_lt_right {q : Nat} (u : Word q) (i j p d r : Nat)
    (_hp1 : 1 ≤ p) (hj : j ≤ u.length) (hper : HasPeriod (slice u i j) p)
    (hdvd : p ∣ d) (hid : i + d ≤ j) (hr : r < j - d) :
    (shortenAt u i (i + d))[r]'(by
      have := shortenAt_length u i (i + d) (by omega) (by omega)
      omega) = u[r]'(by omega) := by
  by_cases hri : r < i
  · exact shortenAt_getElem_lt u i (i + d) r (by omega) (by omega) hri
  · have hge := shortenAt_getElem_ge u i (i + d) r (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at hge
    rw [hge]
    rcases hdvd with ⟨m, rfl⟩
    have hcomm : m * p = p * m := Nat.mul_comm m p
    have hper' := hasPeriod_add_mul (slice u i j) p hper m (r - i) (by
      rw [slice_length u i j hj]; omega)
    rw [slice_getElem u i j (r - i) (by rw [slice_length u i j hj]; omega),
        slice_getElem u i j (r - i + m * p) (by rw [slice_length u i j hj]; omega)] at hper'
    have h1 : i + (r - i) = r := by omega
    have h2 : i + (r - i + m * p) = r + p * m := by omega
    simp only [h1, h2] at hper'
    exact hper'.symm

private theorem collapsedPatternsAux_append (l t : Nat) :
    ∀ (acc : Nat) (ps1 ps2 : List CheckPattern),
      collapsedPatternsAux l t acc (ps1 ++ ps2) =
        collapsedPatternsAux l t acc ps1 ++
        collapsedPatternsAux l t (acc + (ps1.map (delCount l t)).sum) ps2
  | acc, [], ps2 => by simp [collapsedPatternsAux]
  | acc, P :: ps1, ps2 => by
    simp only [List.cons_append, collapsedPatternsAux, List.map_cons, List.sum_cons]
    rw [collapsedPatternsAux_append l t (acc + delCount l t P) ps1 ps2]
    have hadd : acc + delCount l t P + (ps1.map (delCount l t)).sum =
        acc + (delCount l t P + (ps1.map (delCount l t)).sum) := by omega
    rw [hadd]

private theorem collapseAux_length_of_split {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    ∀ (pref suf : List CheckPattern),
      checkPatterns l t w = pref ++ suf →
      (collapseAux l t w suf).length = w.length - (suf.map (delCount l t)).sum ∧
      (suf.map (delCount l t)).sum ≤ w.length := by
  intro pref suf
  induction suf generalizing pref with
  | nil => intro _; simp [collapseAux]
  | cons P ps ih =>
    intro hsplit
    have hsplit' : checkPatterns l t w = (pref ++ [P]) ++ ps := by
      simp [hsplit, List.append_assoc]
    rcases ih (pref ++ [P]) hsplit' with ⟨hlen_ps, hsum_ps⟩
    have hcp_ps := checkPatterns_collapseAux_eq l t w ht (pref ++ [P]) ps hsplit'
    have hP_ps : P ∈ checkPatterns l t (collapseAux l t w ps) := by rw [hcp_ps]; simp
    have hP_cp := (mem_checkPatterns_iff l t _ P).mp hP_ps
    have hPi_lt : P.i < P.j := hP_cp.1
    have hPj_le : P.j ≤ (collapseAux l t w ps).length := hP_cp.2.1
    have hdel_le : LMin l t P.p + delCount l t P ≤ P.j - P.i := delCount_le l t P hP_cp.2.2.2.2.1
    have hlen := shortenAt_length (collapseAux l t w ps) P.i (P.i + delCount l t P)
      (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at hlen
    simp only [collapseAux, List.map_cons, List.sum_cons, hlen, hlen_ps]
    omega

private theorem pref_core_le_sub_acc {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (pref1 rs suf : List CheckPattern) (R P : CheckPattern)
    (hsplit : checkPatterns l t w = pref1 ++ R :: rs ++ P :: suf) :
    R.i + delCount l t R ≤ P.i - (rs.map (delCount l t)).sum ∧
    (rs.map (delCount l t)).sum ≤ P.i := by
  have hsplit' : checkPatterns l t w = (pref1 ++ [R]) ++ (rs ++ P :: suf) := by
    simp [hsplit, List.append_assoc]
  have hcp := checkPatterns_collapseAux_eq l t w ht (pref1 ++ [R]) (rs ++ P :: suf) hsplit'
  rw [collapsedPatternsAux_append] at hcp
  simp only [Nat.zero_add, collapsedPatternsAux] at hcp
  let w' := collapseAux l t w (rs ++ P :: suf)
  let P' : CheckPattern := ⟨P.i - (rs.map (delCount l t)).sum,
    P.j - (rs.map (delCount l t)).sum - delCount l t P, P.p⟩
  have hR_in : R ∈ checkPatterns l t w' := by rw [hcp]; simp
  have hP'_in : P' ∈ checkPatterns l t w' := by rw [hcp]; simp [P']
  have hpw := checkPatterns_pairwise_lt l t w' ht
  rw [hcp] at hpw
  have hR_lt_P' : R.i < P'.i := by
    have h1 := List.pairwise_append.mp hpw
    exact h1.2.2 R (by simp) P' (by simp [P'])
  have hR_cp := (mem_checkPatterns_iff l t w' R).mp hR_in
  have hP'_cp := (mem_checkPatterns_iff l t w' P').mp hP'_in
  have hdisj := checkPattern_core_disjoint_left l t w' ht R P' hR_cp hP'_cp hR_lt_P'
  have hdel_le : LMin l t R.p + delCount l t R ≤ R.j - R.i := delCount_le l t R hR_cp.2.2.2.2.1
  have hRi_lt : R.i < R.j := hR_cp.1
  have hP'_i : P'.i = P.i - (rs.map (delCount l t)).sum := rfl
  rw [hP'_i] at hR_lt_P' hdisj
  omega

private theorem pref_sum_le_i {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (pref suf : List CheckPattern) (P : CheckPattern)
    (hsplit : checkPatterns l t w = pref ++ P :: suf) :
    (pref.map (delCount l t)).sum ≤ P.i := by
  cases pref with
  | nil => simp
  | cons R rs =>
    have h := pref_core_le_sub_acc l t w ht [] rs suf R P (by simpa using hsplit)
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem collapseAux_getElem_lt_left {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (P : CheckPattern) :
    ∀ (pref suf : List CheckPattern)
      (hsplit : checkPatterns l t w = pref ++ suf)
      (hP : P ∈ pref) (r : Nat) (hr : r < P.i + P.p),
        (collapseAux l t w suf)[r]'(by
          have hcp := checkPatterns_collapseAux_eq l t w ht pref suf hsplit
          have hP' : P ∈ checkPatterns l t (collapseAux l t w suf) := by
            rw [hcp]; exact List.mem_append_left _ hP
          have hP_cp := (mem_checkPatterns_iff l t _ P).mp hP'
          have hL := LMin_ge_add (l := l) (t := t) (p := P.p) (p' := P.p) ht hP_cp.2.2.2.1
          have := hP_cp.1; have := hP_cp.2.1; have := hP_cp.2.2.1; have := hP_cp.2.2.2.2.1
          omega) =
        w[r]'(by
          have hP' : P ∈ checkPatterns l t w := by
            rw [hsplit]; exact List.mem_append_left _ hP
          have hP_cp := (mem_checkPatterns_iff l t w P).mp hP'
          have hL := LMin_ge_add (l := l) (t := t) (p := P.p) (p' := P.p) ht hP_cp.2.2.2.1
          have := hP_cp.1; have := hP_cp.2.1; have := hP_cp.2.2.1; have := hP_cp.2.2.2.2.1
          omega) := by
  intro pref suf
  induction suf generalizing pref with
  | nil => intro _ _ r hr; rfl
  | cons Q qs ih =>
    intro hsplit hP r hr
    have hsplit' : checkPatterns l t w = (pref ++ [Q]) ++ qs := by
      simp [hsplit, List.append_assoc]
    have hcp_qs := checkPatterns_collapseAux_eq l t w ht (pref ++ [Q]) qs hsplit'
    have hP_qs : P ∈ checkPatterns l t (collapseAux l t w qs) := by
      rw [hcp_qs]; exact List.mem_append_left _ (List.mem_append_left _ hP)
    have hQ_qs : Q ∈ checkPatterns l t (collapseAux l t w qs) := by
      rw [hcp_qs]; exact List.mem_append_left _ (by simp)
    have hpw := checkPatterns_pairwise_lt l t (collapseAux l t w qs) ht
    rw [hcp_qs] at hpw
    have hP_lt_Q : P.i < Q.i := by
      have h1 := (List.pairwise_append.mp hpw).1
      exact (List.pairwise_append.mp h1).2.2 P hP Q (by simp)
    have hP_cp := (mem_checkPatterns_iff l t _ P).mp hP_qs
    have hQ_cp := (mem_checkPatterns_iff l t _ Q).mp hQ_qs
    have hQ_del : LMin l t Q.p + delCount l t Q ≤ Q.j - Q.i := delCount_le l t Q hQ_cp.2.2.2.2.1
    have hLQ := LMin_ge_add (l := l) (t := t) (p := Q.p) (p' := P.p) ht hP_cp.2.2.2.1
    have hQi_lt : Q.i < Q.j := hQ_cp.1
    have hlt_right : r < Q.j - delCount l t Q := by omega
    simp only [collapseAux]
    rw [shortenAt_getElem_lt_right (collapseAux l t w qs) Q.i Q.j Q.p (delCount l t Q) r
      hQ_cp.2.2.1 hQ_cp.2.1 hQ_cp.2.2.2.2.2.1 (delCount_dvd l t Q) (by omega) hlt_right]
    exact ih (pref ++ [Q]) hsplit' (List.mem_append_left _ hP) r hr

private theorem slice_collapseAux_right_eq {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (pref suf : List CheckPattern) (P : CheckPattern)
    (hsplit : checkPatterns l t w = pref ++ P :: suf) :
    slice (collapseAux l t w (P :: suf)) P.i (P.i + P.p) = slice w P.i (P.i + P.p) := by
  have hsplit' : checkPatterns l t w = (pref ++ [P]) ++ suf := by
    simp [hsplit, List.append_assoc]
  have hcp_suf := checkPatterns_collapseAux_eq l t w ht (pref ++ [P]) suf hsplit'
  have hP_suf : P ∈ checkPatterns l t (collapseAux l t w suf) := by rw [hcp_suf]; simp
  have hP_cp := (mem_checkPatterns_iff l t _ P).mp hP_suf
  have hPi_lt : P.i < P.j := hP_cp.1
  have hPj_le : P.j ≤ (collapseAux l t w suf).length := hP_cp.2.1
  have hdel_le : LMin l t P.p + delCount l t P ≤ P.j - P.i := delCount_le l t P hP_cp.2.2.2.2.1
  have hLP := LMin_ge_add (l := l) (t := t) (p := P.p) (p' := P.p) ht hP_cp.2.2.2.1
  have hP_w : P ∈ checkPatterns l t w := by rw [hsplit]; simp
  have hP_w_cp := (mem_checkPatterns_iff l t w P).mp hP_w
  have hPj_w : P.j ≤ w.length := hP_w_cp.2.1
  have hlen_u : (collapseAux l t w (P :: suf)).length =
      (collapseAux l t w suf).length - delCount l t P := by
    simp only [collapseAux]
    have := shortenAt_length (collapseAux l t w suf) P.i (P.i + delCount l t P)
      (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using this
  apply List.ext_getElem
  · rw [slice_length _ P.i (P.i + P.p) (by omega), slice_length w P.i (P.i + P.p) (by omega)]
  · intro k hk1 hk2
    rw [slice_length _ P.i (P.i + P.p) (by omega)] at hk1
    rw [slice_getElem _ P.i (P.i + P.p) k (by rw [slice_length _ P.i (P.i + P.p) (by omega)]; omega),
        slice_getElem w P.i (P.i + P.p) k (by rw [slice_length w P.i (P.i + P.p) (by omega)]; omega)]
    simp only [collapseAux]
    rw [shortenAt_getElem_lt_right (collapseAux l t w suf) P.i P.j P.p (delCount l t P) (P.i + k)
      hP_cp.2.2.1 hP_cp.2.1 hP_cp.2.2.2.2.2.1 (delCount_dvd l t P) (by omega) (by omega)]
    exact collapseAux_getElem_lt_left l t w ht P (pref ++ [P]) suf hsplit' (by simp) (P.i + k) (by omega)

private theorem slice_collapseAux_pref_eq {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (P : CheckPattern) (suf : List CheckPattern) (z : Word q) (hz : P.i + P.p ≤ z.length) :
    ∀ (pref1 pref : List CheckPattern),
      checkPatterns l t w = pref1 ++ pref ++ P :: suf →
      slice (collapseAux l t z pref)
        (P.i - (pref.map (delCount l t)).sum)
        (P.i - (pref.map (delCount l t)).sum + P.p) =
      slice z P.i (P.i + P.p) ∧
      (collapseAux l t z pref).length = z.length - (pref.map (delCount l t)).sum := by
  intro pref1 pref
  induction pref generalizing pref1 with
  | nil => intro _; simp [collapseAux]
  | cons R rs ih =>
    intro hsplit
    have hsplit_ih : checkPatterns l t w = (pref1 ++ [R]) ++ rs ++ P :: suf := by
      simp [hsplit, List.append_assoc]
    rcases ih (pref1 ++ [R]) hsplit_ih with ⟨hslice_rs, hlen_rs⟩
    have hcore := pref_core_le_sub_acc l t w ht pref1 rs suf R P hsplit
    have hlen_sh : (shortenAt (collapseAux l t z rs) R.i (R.i + delCount l t R)).length =
        z.length - (delCount l t R + (rs.map (delCount l t)).sum) := by
      have := shortenAt_length (collapseAux l t z rs) R.i (R.i + delCount l t R)
        (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left, hlen_rs] at this
      omega
    refine ⟨?_, by simpa [collapseAux, List.map_cons, List.sum_cons] using hlen_sh⟩
    simp only [collapseAux, List.map_cons, List.sum_cons]
    have hsh := shortenAt_slice_right (collapseAux l t z rs) R.i (R.i + delCount l t R)
      (P.i - (delCount l t R + (rs.map (delCount l t)).sum))
      (P.i - (delCount l t R + (rs.map (delCount l t)).sum) + P.p)
      (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at hsh
    have hi1 : P.i - (delCount l t R + (rs.map (delCount l t)).sum) + delCount l t R =
        P.i - (rs.map (delCount l t)).sum := by omega
    have hi2 : P.i - (delCount l t R + (rs.map (delCount l t)).sum) + P.p + delCount l t R =
        P.i - (rs.map (delCount l t)).sum + P.p := by omega
    rw [hi1, hi2] at hsh
    rw [hsh, hslice_rs]

private theorem slice_collapse_eq {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (pref suf : List CheckPattern) (P : CheckPattern)
    (hsplit : checkPatterns l t w = pref ++ P :: suf) :
    slice (collapse l t w)
      (P.i - (pref.map (delCount l t)).sum)
      (P.i - (pref.map (delCount l t)).sum + P.p) =
    slice w P.i (P.i + P.p) := by
  have hP_w : P ∈ checkPatterns l t w := by rw [hsplit]; simp
  have hP_cp := (mem_checkPatterns_iff l t w P).mp hP_w
  have hLP := LMin_ge_add (l := l) (t := t) (p := P.p) (p' := P.p) ht hP_cp.2.2.2.1
  have hcp_Psuf := checkPatterns_collapseAux_eq l t w ht pref (P :: suf) hsplit
  have hP_Psuf : ⟨P.i, P.j - delCount l t P, P.p⟩ ∈ checkPatterns l t (collapseAux l t w (P :: suf)) := by
    rw [hcp_Psuf]
    simp [collapsedPatternsAux]
  have hP_Psuf_cp := (mem_checkPatterns_iff l t _ _).mp hP_Psuf
  have h1_le : P.j - delCount l t P ≤ (collapseAux l t w (P :: suf)).length := hP_Psuf_cp.2.1
  have h2_le : LMin l t P.p ≤ P.j - delCount l t P - P.i := hP_Psuf_cp.2.2.2.2.1
  have hPp1 := hP_cp.2.2.1
  have hz_len : P.i + P.p ≤ (collapseAux l t w (P :: suf)).length := by omega
  have h1 := (slice_collapseAux_pref_eq l t w ht P suf (collapseAux l t w (P :: suf)) hz_len
    [] pref (by simpa using hsplit)).1
  have h2 := slice_collapseAux_right_eq l t w ht pref suf P hsplit
  unfold collapse
  rw [hsplit, collapseAux_append, h1, h2]

private theorem insertAt_collapseAux {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (P : CheckPattern) (suf : List CheckPattern) (u s : Word q) (hu : P.i ≤ u.length) :
    ∀ (pref1 pref : List CheckPattern),
      checkPatterns l t w = pref1 ++ pref ++ P :: suf →
      insertAt (collapseAux l t u pref) (P.i - (pref.map (delCount l t)).sum) s =
        collapseAux l t (insertAt u P.i s) pref ∧
      (collapseAux l t u pref).length = u.length - (pref.map (delCount l t)).sum := by
  intro pref1 pref
  induction pref generalizing pref1 with
  | nil => intro _; simp [collapseAux]
  | cons R rs ih =>
    intro hsplit
    have hsplit_ih : checkPatterns l t w = (pref1 ++ [R]) ++ rs ++ P :: suf := by
      simp [hsplit, List.append_assoc]
    rcases ih (pref1 ++ [R]) hsplit_ih with ⟨hins_rs, hlen_rs⟩
    have hcore := pref_core_le_sub_acc l t w ht pref1 rs suf R P hsplit
    have hlen_sh : (shortenAt (collapseAux l t u rs) R.i (R.i + delCount l t R)).length =
        u.length - (delCount l t R + (rs.map (delCount l t)).sum) := by
      have := shortenAt_length (collapseAux l t u rs) R.i (R.i + delCount l t R)
        (by omega) (by omega)
      simp only [Nat.add_sub_cancel_left, hlen_rs] at this
      omega
    refine ⟨?_, by simpa [collapseAux, List.map_cons, List.sum_cons] using hlen_sh⟩
    simp only [collapseAux, List.map_cons, List.sum_cons]
    have hsub : P.i - (delCount l t R + (rs.map (delCount l t)).sum) =
        P.i - (rs.map (delCount l t)).sum - delCount l t R := by omega
    rw [hsub]
    rw [insertAt_shortenAt_comm (collapseAux l t u rs) R.i (delCount l t R)
      (P.i - (rs.map (delCount l t)).sum) s (by omega) (by omega)]
    rw [hins_rs]

private theorem repeatList_slice_eq {q : Nat} (w : Word q) (i j p k : Nat)
    (hp1 : 1 ≤ p) (hj : j ≤ w.length) (hper : HasPeriod (slice w i j) p)
    (hk : i + k * p ≤ j) (hpj : i + p ≤ j) :
    repeatList k (slice w i (i + p)) = slice w i (i + k * p) := by
  have hsl_p : (slice w i (i + p)).length = p := by
    rw [slice_length w i (i + p) (by omega)]; omega
  have hsl_kp : (slice w i (i + k * p)).length = k * p := by
    rw [slice_length w i (i + k * p) (by omega)]; omega
  apply List.ext_getElem
  · rw [repeatList_length, hsl_p, hsl_kp]
  · intro r hr1 hr2
    rw [repeatList_getElem k (slice w i (i + p)) (by omega) r hr1]
    rw [hsl_kp] at hr2
    rw [slice_getElem w i (i + k * p) r (by rw [hsl_kp]; exact hr2)]
    rw [slice_getElem w i (i + p) (r % (slice w i (i + p)).length)
      (by rw [hsl_p]; exact Nat.mod_lt r (by omega))]
    have hmod_lt : r % p < p := Nat.mod_lt r (by omega)
    have hmod := hasPeriod_mod (slice w i j) p (r % p) r hper
      (by rw [slice_length w i j hj]; omega)
      (by rw [slice_length w i j hj]; omega)
      (Nat.mod_mod r p)
    rw [slice_getElem w i j (r % p) (by rw [slice_length w i j hj]; omega),
        slice_getElem w i j r (by rw [slice_length w i j hj]; omega)] at hmod
    have hidx : i + r % (slice w i (i + p)).length = i + r % p := by rw [hsl_p]
    simp only [hidx]
    exact hmod

private theorem expandAux_collapseAux {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    ∀ (pref suf : List CheckPattern),
      checkPatterns l t w = pref ++ suf →
      expandAux (collapse l t w)
        ((collapsedPatternsAux l t (pref.map (delCount l t)).sum suf).zip
          (suf.map CheckPattern.len)) =
      collapseAux l t w pref := by
  intro pref suf
  induction suf generalizing pref with
  | nil =>
    intro hsplit
    simp only [collapsedPatternsAux, List.map_nil, List.zip_nil_left, expandAux]
    unfold collapse
    rw [hsplit, List.append_nil]
  | cons P qs ih =>
    intro hsplit
    have hsplit' : checkPatterns l t w = (pref ++ [P]) ++ qs := by
      simp [hsplit, List.append_assoc]
    have hsum' : ((pref ++ [P]).map (delCount l t)).sum =
        (pref.map (delCount l t)).sum + delCount l t P := by
      simp [List.map_append, List.sum_append]
    have hih := ih (pref ++ [P]) hsplit'
    rw [hsum'] at hih
    simp only [collapsedPatternsAux, List.map_cons, List.zip_cons_cons, expandAux, hih]
    have hP_w : P ∈ checkPatterns l t w := by rw [hsplit]; simp
    have hP_cp := (mem_checkPatterns_iff l t w P).mp hP_w
    have hPi_lt : P.i < P.j := hP_cp.1
    have hPj_le : P.j ≤ w.length := hP_cp.2.1
    have hacc_le : (pref.map (delCount l t)).sum ≤ P.i :=
      pref_sum_le_i l t w ht pref qs P hsplit
    have hdel_le : LMin l t P.p + delCount l t P ≤ P.j - P.i :=
      delCount_le l t P hP_cp.2.2.2.2.1
    have hLP := LMin_ge_add (l := l) (t := t) (p := P.p) (p' := P.p) ht hP_cp.2.2.2.1
    -- Simplify `P.len - Pbar.len` to `delCount l t P`
    have hd_eq : P.len - (CheckPattern.mk (P.i - (pref.map (delCount l t)).sum)
        (P.j - (pref.map (delCount l t)).sum - delCount l t P) P.p).len = delCount l t P := by
      unfold CheckPattern.len
      dsimp only
      omega
    -- Simplify `slice (collapse l t w) (P.i - acc) (P.i - acc + P.p)` to `slice w P.i (P.i + P.p)`
    have hblock : slice (collapse l t w)
        (P.i - (pref.map (delCount l t)).sum)
        (P.i - (pref.map (delCount l t)).sum + P.p) = slice w P.i (P.i + P.p) :=
      slice_collapse_eq l t w ht pref qs P hsplit
    -- Simplify `repeatList (delCount l t P / P.p) (slice w P.i (P.i + P.p))` to `slice w P.i (P.i + delCount l t P)`
    have hPp1 := hP_cp.2.2.1
    have hmul : (delCount l t P / P.p) * P.p = delCount l t P := by
      unfold delCount
      rw [Nat.mul_div_cancel _ (by omega : 0 < P.p)]
    have hrep : repeatList (delCount l t P / P.p) (slice w P.i (P.i + P.p)) =
        slice w P.i (P.i + delCount l t P) := by
      have h := repeatList_slice_eq w P.i P.j P.p (delCount l t P / P.p)
        hP_cp.2.2.1 hP_cp.2.1 hP_cp.2.2.2.2.2.1 (by omega) (by omega)
      rw [hmul] at h
      exact h
    rw [hd_eq, hblock, hrep]
    -- Rewrite `collapseAux l t w (pref ++ [P])` as `collapseAux l t (shortenAt w P.i (P.i + delCount l t P)) pref`
    rw [collapseAux_append]
    simp only [collapseAux]
    have hu_len : P.i ≤ (shortenAt w P.i (P.i + delCount l t P)).length := by
      have := shortenAt_length w P.i (P.i + delCount l t P) (by omega) (by omega)
      omega
    have hins := (insertAt_collapseAux l t w ht P qs (shortenAt w P.i (P.i + delCount l t P))
      (slice w P.i (P.i + delCount l t P)) hu_len [] pref (by simpa using hsplit)).1
    rw [hins, insertAt_shortenAt w P.i (delCount l t P) (by omega)]

/-- Lemma 2(3e): Exact reconstruction of `w` from `(collapse l t w, patternLengths l t w)`. -/
theorem expand_collapse {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    expand l t (collapse l t w) (patternLengths l t w) = w := by
  unfold expand patternLengths
  rw [checkPatterns_collapse l t w ht]
  simpa [collapseAux] using expandAux_collapseAux l t w ht [] (checkPatterns l t w) rfl

/-- Lemma 2(3): Exact invertibility of `(collapse, patternLengths)`. -/
theorem collapse_injective {q : Nat} (l t : Nat) (ht : t + 2 ≤ l)
    (w1 w2 : Word q)
    (hcol : collapse l t w1 = collapse l t w2)
    (hlen : patternLengths l t w1 = patternLengths l t w2) :
    w1 = w2 := by
  have h1 := expand_collapse l t w1 ht
  have h2 := expand_collapse l t w2 ht
  rw [hcol, hlen] at h1
  rw [← h1, h2]

/-! ## Section 6: Length Bounds & Lemma 3 (Good-Burst Invariance) -/

private theorem pairwise_lt_length_le :
    ∀ (ps : List CheckPattern) (lb ub : Nat),
      ps.Pairwise (fun P Q => P.i < Q.i) →
      (∀ P ∈ ps, lb ≤ P.i ∧ P.i < ub) →
      ps.length ≤ ub - lb
  | [], _, _, _, _ => by simp
  | P :: qs, lb, ub, hpw, hmem => by
    have hP := hmem P (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hqs := pairwise_lt_length_le qs (P.i + 1) ub hpw_cons.2 (fun Q hQ =>
      ⟨by have := hpw_cons.1 Q hQ; omega, (hmem Q (by simp [hQ])).2⟩)
    simp only [List.length_cons]
    omega

/-- Number of check patterns is at most `w.length`. -/
theorem checkPatterns_length_le_word_length {q : Nat} (l t : Nat) (w : Word q)
    (ht : t + 2 ≤ l) :
    (checkPatterns l t w).length ≤ w.length := by
  have h := pairwise_lt_length_le (checkPatterns l t w) 0 w.length
    (checkPatterns_pairwise_lt l t w ht) (fun P hP => by
      have hP_cp := (mem_checkPatterns_iff l t w P).mp hP
      exact ⟨Nat.zero_le _, by have := hP_cp.1; have := hP_cp.2.1; omega⟩)
  simpa using h

theorem patternLengths_length_le_word_length {q : Nat} (l t : Nat) (w : Word q)
    (ht : t + 2 ≤ l) :
    (patternLengths l t w).length ≤ w.length := by
  unfold patternLengths
  rw [List.length_map]
  exact checkPatterns_length_le_word_length l t w ht

/-- Total symbols deleted during canonical collapse plus collapsed length equals `w.length`. -/
theorem collapse_length_add_delSum {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l) :
    (collapse l t w).length + ((checkPatterns l t w).map (delCount l t)).sum = w.length := by
  have h := collapseAux_length_of_split l t w ht [] (checkPatterns l t w) rfl
  unfold collapse
  have hle : ((checkPatterns l t w).map (delCount l t)).sum ≤ w.length := by
    have haux : ∀ (pref suf : List CheckPattern),
        checkPatterns l t w = pref ++ suf →
        (suf.map (delCount l t)).sum ≤ w.length := by
      intro pref suf
      induction suf generalizing pref with
      | nil => intro _; simp
      | cons P qs ih =>
        intro hsplit
        have hsplit' : checkPatterns l t w = (pref ++ [P]) ++ qs := by
          simp [hsplit, List.append_assoc]
        have hqs_len := collapseAux_length_of_split l t w ht (pref ++ [P]) qs hsplit'
        have hcp_qs := checkPatterns_collapseAux_eq l t w ht (pref ++ [P]) qs hsplit'
        have hP_qs : P ∈ checkPatterns l t (collapseAux l t w qs) := by rw [hcp_qs]; simp
        have hP_cp := (mem_checkPatterns_iff l t _ P).mp hP_qs
        have hdel := delCount_le l t P hP_cp.2.2.2.2.1
        unfold CheckPattern.len at hdel
        have hPj := hP_cp.2.1
        have hPi := hP_cp.1
        have hih := ih (pref ++ [P]) hsplit'
        simp only [List.map_cons, List.sum_cons]
        omega
    exact haux [] (checkPatterns l t w) rfl
  omega

/-- Existence of a minimal positive period ≤ d for any word with period d ≥ 1. -/
private theorem exists_min_period {q : Nat} (s : Word q) :
    ∀ (n : Nat), (∃ d, 1 ≤ d ∧ d ≤ n ∧ HasPeriod s d) →
      ∃ p, 1 ≤ p ∧ p ≤ n ∧ HasPeriod s p ∧ ∀ p', 1 ≤ p' → p' < p → ¬ HasPeriod s p'
  | 0, ⟨d, hd1, hd0, _⟩ => by omega
  | n + 1, ⟨d, hd1, hdn, hper⟩ => by
    by_cases hlt : ∃ d', 1 ≤ d' ∧ d' ≤ n ∧ HasPeriod s d'
    · rcases exists_min_period s n hlt with ⟨p, hp1, hpn, hpper, hpmin⟩
      exact ⟨p, hp1, by omega, hpper, hpmin⟩
    · refine ⟨n + 1, by omega, Nat.le_refl _, ?_, ?_⟩
      · have hdeq : d = n + 1 := by
          if heq : d = n + 1 then exact heq
          else exact (hlt ⟨d, hd1, by omega, hper⟩).elim
        rwa [← hdeq]
      · intro p' hp'1 hp'lt hp'per
        exact hlt ⟨p', hp'1, by omega, hp'per⟩

private def extendLeftAux {q : Nat} (w : Word q) (p b : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 =>
    if h1 : a + p < b then
      if h2 : a + p < w.length then
        if _h3 : w[a]'(by omega) = w[a + p]'h2 then
          extendLeftAux w p b a
        else a + 1
      else a + 1
    else a + 1

private theorem extendLeftAux_spec {q : Nat} (w : Word q) (p b : Nat)
    (hp1 : 1 ≤ p) (hb : b ≤ w.length) :
    ∀ (a : Nat), a + p ≤ b → HasPeriod (slice w a b) p →
      extendLeftAux w p b a ≤ a ∧
      HasPeriod (slice w (extendLeftAux w p b a) b) p ∧
      IsLeftMaximal w (extendLeftAux w p b a) p
  | 0, _, hper => ⟨Nat.le_refl 0, hper, Or.inl rfl⟩
  | a + 1, hap, hper => by
    unfold extendLeftAux
    have h1 : a + p < b := by omega
    have h2 : a + p < w.length := by omega
    simp only [h1, h2, ↓reduceDIte]
    split
    · rename_i h3
      have hper' : HasPeriod (slice w a b) p := by
        refine ⟨hp1, fun r hr => ?_⟩
        rw [slice_length w a b hb] at hr
        rw [slice_getElem w a b r (by rw [slice_length w a b hb]; omega),
            slice_getElem w a b (r + p) (by rw [slice_length w a b hb]; omega)]
        cases r with
        | zero => simpa using h3
        | succ r' =>
          have h2' := hper.2 r' (by rw [slice_length w (a + 1) b hb]; omega)
          rw [slice_getElem w (a + 1) b r' (by rw [slice_length w (a + 1) b hb]; omega),
              slice_getElem w (a + 1) b (r' + p) (by rw [slice_length w (a + 1) b hb]; omega)] at h2'
          have hi1 : a + 1 + r' = a + (r' + 1) := by omega
          have hi2 : a + 1 + (r' + p) = a + (r' + 1 + p) := by omega
          simpa only [hi1, hi2] using h2'
      rcases extendLeftAux_spec w p b hp1 hb a (by omega) hper' with ⟨hle, hper_res, hlm⟩
      exact ⟨by omega, hper_res, hlm⟩
    · rename_i h3
      refine ⟨Nat.le_refl _, hper, Or.inr ?_⟩
      intro _ _ heq
      exact h3 (by simpa using heq)

private def extendRightAux {q : Nat} (w : Word q) (p i : Nat) : Nat → Nat → Nat
  | 0, b => b
  | fuel + 1, b =>
    if h1 : b < w.length then
      if h2 : i + p ≤ b then
        if _h3 : w[b - p]'(by omega) = w[b]'h1 then
          extendRightAux w p i fuel (b + 1)
        else b
      else b
    else b

private theorem extendRightAux_spec {q : Nat} (w : Word q) (p i : Nat) (hp1 : 1 ≤ p) :
    ∀ (fuel b : Nat), fuel = w.length - b → i + p ≤ b → b ≤ w.length →
      HasPeriod (slice w i b) p →
      b ≤ extendRightAux w p i fuel b ∧
      extendRightAux w p i fuel b ≤ w.length ∧
      HasPeriod (slice w i (extendRightAux w p i fuel b)) p ∧
      IsRightMaximal w (extendRightAux w p i fuel b) p
  | 0, b, hfuel, _, hb, hper =>
    ⟨Nat.le_refl b, hb, hper, Or.inl (by simp [extendRightAux]; omega)⟩
  | fuel + 1, b, hfuel, hib, hb, hper => by
    unfold extendRightAux
    have h1 : b < w.length := by omega
    simp only [h1, hib, ↓reduceDIte]
    split
    · rename_i h3
      have hper' : HasPeriod (slice w i (b + 1)) p := by
        refine ⟨hp1, fun r hr => ?_⟩
        rw [slice_length w i (b + 1) (by omega)] at hr
        rw [slice_getElem w i (b + 1) r (by rw [slice_length w i (b + 1) (by omega)]; omega),
            slice_getElem w i (b + 1) (r + p) (by rw [slice_length w i (b + 1) (by omega)]; omega)]
        by_cases hlt : i + (r + p) < b
        · have h2' := hper.2 r (by rw [slice_length w i b hb]; omega)
          rw [slice_getElem w i b r (by rw [slice_length w i b hb]; omega),
              slice_getElem w i b (r + p) (by rw [slice_length w i b hb]; omega)] at h2'
          exact h2'
        · have hidx1 : i + r = b - p := by omega
          have hidx2 : i + (r + p) = b := by omega
          simp only [hidx1, hidx2]
          exact h3
      rcases extendRightAux_spec w p i hp1 fuel (b + 1) (by omega) (by omega) (by omega) hper' with
        ⟨hle, hbw, hper_res, hrm⟩
      exact ⟨by omega, hbw, hper_res, hrm⟩
    · rename_i h3
      refine ⟨Nat.le_refl b, hb, hper, Or.inr ?_⟩
      intro _ _ heq
      exact h3 heq

/-- Every periodic substring of period `delta ∈ [1, d0 t]` and length `m + delta` with
    `m ≥ LMin l t delta` extends to a check pattern `P0 ∈ checkPatterns l t w` whose
    minimal period divides `delta` and whose length is at least `LMin l t P0.p + delta`. -/
theorem extend_to_checkPattern {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (a m delta : Nat) (hd1 : 1 ≤ delta) (hd0 : delta ≤ d0 t)
    (hm : LMin l t delta ≤ m) (hab : a + m + delta ≤ w.length)
    (hper : HasPeriod (slice w a (a + m + delta)) delta) :
    ∃ P0 ∈ checkPatterns l t w,
      P0.i ≤ a ∧ a + m + delta ≤ P0.j ∧ P0.p ∣ delta ∧
      LMin l t P0.p + delta ≤ P0.j - P0.i := by
  rcases exists_min_period (slice w a (a + m + delta)) delta
      ⟨delta, hd1, Nat.le_refl _, hper⟩ with ⟨p, hp1, hpd, hpper, hpmin⟩
  have hLdelta : delta + p ≤ LMin l t delta := LMin_ge_add ht (by omega)
  have hgcd_per : HasPeriod (slice w a (a + m + delta)) (Nat.gcd p delta) :=
    fine_wilf (slice w a (a + m + delta)) p delta hpper hper (by
      rw [slice_length w a (a + m + delta) hab]; omega)
  have hgcd_pos : 1 ≤ Nat.gcd p delta := Nat.gcd_pos_of_pos_left delta hp1
  have hgcd_le : Nat.gcd p delta ≤ p := Nat.le_of_dvd hp1 (Nat.gcd_dvd_left p delta)
  have hgcd_eq : Nat.gcd p delta = p := by
    if heq : Nat.gcd p delta = p then exact heq
    else exact (hpmin (Nat.gcd p delta) hgcd_pos (by omega) hgcd_per).elim
  have hdvd : p ∣ delta := by
    rw [← hgcd_eq]
    exact Nat.gcd_dvd_right p delta
  let i := extendLeftAux w p (a + m + delta) a
  rcases extendLeftAux_spec w p (a + m + delta) hp1 hab a (by omega) hpper with
    ⟨hia, hper_left, hlm⟩
  let j := extendRightAux w p i (w.length - (a + m + delta)) (a + m + delta)
  rcases extendRightAux_spec w p i hp1 (w.length - (a + m + delta)) (a + m + delta)
      rfl (by omega) hab hper_left with ⟨hbj, hjw, hper_ij, hrm⟩
  have hLmin_mono : LMin l t p ≤ LMin l t delta := LMin_mono hpd
  have hmin_ij : ∀ p', 1 ≤ p' → p' < p → ¬ HasPeriod (slice w i j) p' := by
    intro p' hp'1 hp'lt hp'per
    have hsub : slice w a (a + m + delta) = slice (slice w i j) (a - i) (a + m + delta - i) := by
      rw [slice_slice w i j (a - i) (a + m + delta - i) hjw (by omega)]
      congr 1 <;> omega
    have hper_sub : HasPeriod (slice w a (a + m + delta)) p' := by
      rw [hsub]
      exact hasPeriod_slice _ _ _ _ hp'per
    exact hpmin p' hp'1 hp'lt hper_sub
  have hP0_cp : IsCheckPattern l t w ⟨i, j, p⟩ := by
    unfold IsCheckPattern
    dsimp only
    exact ⟨by omega, hjw, hp1, by omega, by omega, hper_ij, hmin_ij, hlm, hrm⟩
  refine ⟨⟨i, j, p⟩, (mem_checkPatterns_iff l t w ⟨i, j, p⟩).mpr hP0_cp, ?_⟩
  dsimp only
  exact ⟨hia, hbj, hdvd, by omega⟩

/-- Lemma 3 (Single Good Burst): replacing a periodic substring of length `m + delta` and
    period `delta ∈ [1, d0 t]` with `m ≥ LMin l t delta` by its length-`m` prefix preserves
    `collapse` and `patternPeriods`, preserves the number of check patterns, and decreases
    `patternLengths` by `delta` at a single index `idx` (leaving all other indices unchanged). -/
theorem good_burst_single {q : Nat} (l t : Nat) (w : Word q) (ht : t + 2 ≤ l)
    (a m delta : Nat) (hd1 : 1 ≤ delta) (hd0 : delta ≤ d0 t)
    (hm : LMin l t delta ≤ m) (hab : a + m + delta ≤ w.length)
    (hper : HasPeriod (slice w a (a + m + delta)) delta) :
    let w' := shortenAt w a (a + delta)
    collapse l t w' = collapse l t w ∧
    patternPeriods l t w' = patternPeriods l t w ∧
    (patternLengths l t w').length = (patternLengths l t w).length ∧
    ∃ idx, ∃ (h1 : idx < (patternLengths l t w).length)
      (h2 : idx < (patternLengths l t w').length),
      (patternLengths l t w)[idx]'h1 = (patternLengths l t w')[idx]'h2 + delta ∧
      (∀ k (hk1 : k < (patternLengths l t w).length)
        (hk2 : k < (patternLengths l t w').length),
        k ≠ idx → (patternLengths l t w)[k]'hk1 = (patternLengths l t w')[k]'hk2) := by
  intro w'
  rcases extend_to_checkPattern l t w ht a m delta hd1 hd0 hm hab hper with
    ⟨P0, hP0, hP0i, hP0j, hdvd, hdlen⟩
  have hcol : collapse l t w' = collapse l t w :=
    collapse_shortenAt l t w ht P0 hP0 a delta hdvd hdlen hP0i (by omega)
  have hcp_eq : checkPatterns l t w' = (checkPatterns l t w).map (shiftPattern P0.i delta) :=
    checkPatterns_shortenAt l t w ht P0 hP0 a delta hdvd hdlen hP0i (by omega)
  have hper_eq : patternPeriods l t w' = patternPeriods l t w := by
    unfold patternPeriods
    rw [hcp_eq, List.map_map]
    apply List.map_congr_left
    intro Q _
    simp only [Function.comp_apply, shiftPattern]
    split
    · rfl
    · split <;> rfl
  have hlen_eq : (patternLengths l t w').length = (patternLengths l t w).length := by
    unfold patternLengths
    rw [hcp_eq, List.length_map, List.length_map, List.length_map]
  refine ⟨hcol, hper_eq, hlen_eq, ?_⟩
  rcases List.append_of_mem hP0 with ⟨pref, suf, hsplit⟩
  have hpw := checkPatterns_pairwise_lt l t w ht
  rw [hsplit] at hpw
  have hlen_w : (patternLengths l t w).length = (checkPatterns l t w).length := by
    unfold patternLengths; exact List.length_map _
  have hidx_lt : pref.length < (patternLengths l t w).length := by
    rw [hlen_w, hsplit, List.length_append, List.length_cons]; omega
  refine ⟨pref.length, hidx_lt, by omega, ?_, ?_⟩
  · have hget_w : (patternLengths l t w)[pref.length]'hidx_lt = P0.len := by
      simp only [patternLengths, List.getElem_map]
      congr 1
      simp only [hsplit]
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    have hget_w' : (patternLengths l t w')[pref.length]'(by omega) =
        (shiftPattern P0.i delta P0).len := by
      simp only [patternLengths, hcp_eq, List.getElem_map]
      congr 2
      simp only [hsplit]
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    rw [hget_w, hget_w']
    unfold shiftPattern CheckPattern.len
    simp only [Nat.lt_irrefl, ↓reduceIte]
    omega
  · intro k hk1 hk2 hne
    have hget_w : (patternLengths l t w)[k]'hk1 =
        ((checkPatterns l t w)[k]'(by rwa [hlen_w] at hk1)).len := by
      simp only [patternLengths, List.getElem_map]
    have hget_w' : (patternLengths l t w')[k]'hk2 =
        (shiftPattern P0.i delta ((checkPatterns l t w)[k]'(by rwa [hlen_w] at hk1))).len := by
      simp only [patternLengths, hcp_eq, List.getElem_map]
    rw [hget_w, hget_w']
    let Q := (checkPatterns l t w)[k]'(by rwa [hlen_w] at hk1)
    have hQ_ne : Q.i ≠ P0.i := by
      have hpw_all := List.pairwise_iff_getElem.mp (checkPatterns_pairwise_lt l t w ht)
      have hP0_idx : (checkPatterns l t w)[pref.length]'(by rw [hlen_w] at hidx_lt; exact hidx_lt) = P0 := by
        simp only [hsplit]
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp
      by_cases hlt : k < pref.length
      · have h := hpw_all k pref.length (by rwa [hlen_w] at hk1) (by rw [hlen_w] at hidx_lt; exact hidx_lt) hlt
        rw [hP0_idx] at h
        exact Nat.ne_of_lt h
      · have hgt : pref.length < k := by omega
        have h := hpw_all pref.length k (by rw [hlen_w] at hidx_lt; exact hidx_lt) (by rwa [hlen_w] at hk1) hgt
        rw [hP0_idx] at h
        exact Nat.ne_of_gt h
    change Q.len = (shiftPattern P0.i delta Q).len
    unfold shiftPattern CheckPattern.len
    by_cases hlt : Q.i < P0.i
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, hQ_ne, ↓reduceIte]
      have hQ_mem : Q ∈ checkPatterns l t w := List.getElem_mem _
      have hQ_cp := (mem_checkPatterns_iff l t w Q).mp hQ_mem
      have hP0_cp := (mem_checkPatterns_iff l t w P0).mp hP0
      have hdisj := checkPattern_core_disjoint_left l t w ht P0 Q hP0_cp hQ_cp (by omega)
      have hQi_lt := hQ_cp.1
      omega

/-- Single good-burst transition step: either a no-op (`Delta = 0`) or shortening a periodic
    substring of period `delta ∈ [1, d0 t]` and length `m + delta` (`m ≥ LMin l t delta`) by `delta`. -/
def GoodBurstStep {q : Nat} (l t : Nat) (w w' : Word q) : Prop :=
  w' = w ∨
  ∃ a m delta, 1 ≤ delta ∧ delta ≤ d0 t ∧ LMin l t delta ≤ m ∧
    a + m + delta ≤ w.length ∧
    HasPeriod (slice w a (a + m + delta)) delta ∧
    w' = shortenAt w a (a + delta)

/-- Reflexive-transitive closure of `GoodBurstStep`: a good trajectory `w →* w_hat`. -/
inductive GoodTrajectory {q : Nat} (l t : Nat) : Word q → Word q → Prop
  | refl (w : Word q) : GoodTrajectory l t w w
  | step {w1 w2 w3 : Word q} :
      GoodBurstStep l t w1 w2 → GoodTrajectory l t w2 w3 → GoodTrajectory l t w1 w3

private theorem zipWith_sub_self_sum :
    ∀ (xs : List Nat), (List.zipWith (· - ·) xs xs).sum = 0
  | [] => rfl
  | x :: xs => by
    simp only [List.zipWith_cons_cons, List.sum_cons, Nat.sub_self, Nat.zero_add]
    exact zipWith_sub_self_sum xs

private theorem zipWith_sub_sum_add :
    ∀ (xs ys zs : List Nat),
      xs.length = ys.length → ys.length = zs.length →
      (∀ k (hk1 : k < xs.length) (hk2 : k < ys.length) (hk3 : k < zs.length),
        zs[k]'hk3 ≤ ys[k]'hk2 ∧ ys[k]'hk2 ≤ xs[k]'hk1) →
      (List.zipWith (· - ·) xs zs).sum =
        (List.zipWith (· - ·) xs ys).sum + (List.zipWith (· - ·) ys zs).sum
  | [], [], [], _, _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2, hle => by
    have h0 := hle 0 (by simp) (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hih := zipWith_sub_sum_add xs ys zs (by simpa using h1) (by simpa using h2)
      (fun k hk1 hk2 hk3 => hle (k + 1) (by simpa using hk1) (by simpa using hk2) (by simpa using hk3))
    simp only [List.zipWith_cons_cons, List.sum_cons]
    omega

private theorem zipWith_sub_sum_single :
    ∀ (xs ys : List Nat) (idx d : Nat),
      xs.length = ys.length →
      (h1 : idx < xs.length) → (h2 : idx < ys.length) →
      xs[idx]'h1 = ys[idx]'h2 + d →
      (∀ k (hk1 : k < xs.length) (hk2 : k < ys.length), k ≠ idx → xs[k]'hk1 = ys[k]'hk2) →
      (List.zipWith (· - ·) xs ys).sum = d
  | [], [], _, _, _, h1, _, _, _ => by simp at h1
  | x :: xs, y :: ys, 0, d, hlen, h1, h2, heq, hother => by
    simp only [List.getElem_cons_zero] at heq
    have htail : xs = ys := by
      apply List.ext_getElem (by simpa using hlen)
      intro k hk1 hk2
      exact hother (k + 1) (by simpa using hk1) (by simpa using hk2) (by omega)
    rw [htail]
    simp only [List.zipWith_cons_cons, List.sum_cons, zipWith_sub_self_sum]
    omega
  | x :: xs, y :: ys, idx + 1, d, hlen, h1, h2, heq, hother => by
    have h0 : x = y := hother 0 (by simp) (by simp) (by omega)
    have hih := zipWith_sub_sum_single xs ys idx d (by simpa using hlen)
      (by simpa using h1) (by simpa using h2) heq
      (fun k hk1 hk2 hne => hother (k + 1) (by simpa using hk1) (by simpa using hk2) (by omega))
    simp only [List.zipWith_cons_cons, List.sum_cons, h0, Nat.sub_self, Nat.zero_add, hih]

/-- Lemma 3 (Good-Trajectory Invariance): by induction over all bursts of a good trajectory
    `w →* w_hat`, `collapse` and `patternPeriods` are preserved, `patternLengths` have equal
    length `M ≤ w.length`, `L_m(w_hat) ≤ L_m(w)` pointwise, and
    `∑_m (L_m(w) - L_m(w_hat)) = w.length - w_hat.length`. -/
theorem good_trajectory_invariance {q : Nat} (l t : Nat) (ht : t + 2 ≤ l)
    {w w_hat : Word q} (htraj : GoodTrajectory l t w w_hat) :
    collapse l t w = collapse l t w_hat ∧
    patternPeriods l t w = patternPeriods l t w_hat ∧
    (patternLengths l t w).length = (patternLengths l t w_hat).length ∧
    (patternLengths l t w).length ≤ w.length ∧
    w_hat.length ≤ w.length ∧
    (∀ m (hm1 : m < (patternLengths l t w).length)
      (hm2 : m < (patternLengths l t w_hat).length),
      (patternLengths l t w_hat)[m]'hm2 ≤ (patternLengths l t w)[m]'hm1) ∧
    (List.zipWith (· - ·) (patternLengths l t w) (patternLengths l t w_hat)).sum =
      w.length - w_hat.length := by
  match htraj with
  | .refl w =>
    refine ⟨rfl, rfl, rfl, patternLengths_length_le_word_length l t w ht, Nat.le_refl _,
      fun m hm1 hm2 => Nat.le_refl _, ?_⟩
    rw [zipWith_sub_self_sum, Nat.sub_self]
  | @GoodTrajectory.step _ _ _ w1 w2 w3 hstep hrest =>
    have ih := good_trajectory_invariance l t ht hrest
    rcases ih with ⟨hcol_ih, hper_ih, hlen_ih, _, hwlen_ih, hpt_ih, hsum_ih⟩
    rcases hstep with heq | ⟨a, m, delta, hd1, hd0, hm, hab, hper, heq⟩
    · subst heq
      exact ⟨hcol_ih, hper_ih, hlen_ih, patternLengths_length_le_word_length l t _ ht,
        hwlen_ih, hpt_ih, hsum_ih⟩
    · subst heq
      rcases good_burst_single l t w1 ht a m delta hd1 hd0 hm hab hper with
        ⟨hcol1, hper1, hlen1, idx, hi1, hi2, hidx_eq, hother⟩
      have hsh_len : (shortenAt w1 a (a + delta)).length = w1.length - delta := by
        have := shortenAt_length w1 a (a + delta) (by omega) (by omega)
        simpa [Nat.add_sub_cancel_left] using this
      have hpt1 : ∀ k (hk1 : k < (patternLengths l t w1).length)
          (hk2 : k < (patternLengths l t (shortenAt w1 a (a + delta))).length),
          (patternLengths l t (shortenAt w1 a (a + delta)))[k]'hk2 ≤
            (patternLengths l t w1)[k]'hk1 := by
        intro k hk1 hk2
        by_cases hkeq : k = idx
        · subst hkeq; omega
        · have := hother k hk1 hk2 hkeq; omega
      have hsum1 : (List.zipWith (· - ·) (patternLengths l t w1)
          (patternLengths l t (shortenAt w1 a (a + delta)))).sum = delta :=
        zipWith_sub_sum_single _ _ idx delta hlen1.symm hi1 hi2 hidx_eq hother
      have hsum_tot := zipWith_sub_sum_add
        (patternLengths l t w1)
        (patternLengths l t (shortenAt w1 a (a + delta)))
        (patternLengths l t w3)
        hlen1.symm hlen_ih
        (fun k hk1 hk2 hk3 => ⟨hpt_ih k hk2 hk3, hpt1 k hk1 hk2⟩)
      refine ⟨hcol1.symm.trans hcol_ih, hper1.symm.trans hper_ih,
        hlen1.symm.trans hlen_ih, patternLengths_length_le_word_length l t w1 ht,
        by omega, fun k hk1 hk3 => Nat.le_trans (hpt_ih k (by omega) hk3) (hpt1 k hk1 (by omega)),
        by omega⟩

end LRead
