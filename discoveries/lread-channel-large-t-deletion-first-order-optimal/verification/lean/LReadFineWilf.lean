/-
  LReadFineWilf.lean
  Pure-Std Lean 4 (v4.36.0) formalization of interval slices, periodicity,
  minimal period, and the Fine-Wilf periodicity lemma.
-/

namespace LRead

/- Half-open slice w[i..j) := (w.drop i).take (j - i) -/
def slice {α : Type} (w : List α) (i j : Nat) : List α :=
  (w.drop i).take (j - i)

theorem slice_length {α : Type} (w : List α) (i j : Nat) (hj : j ≤ w.length) :
    (slice w i j).length = j - i := by
  unfold slice
  simp only [List.length_take, List.length_drop]
  omega

theorem slice_getElem {α : Type} (w : List α) (i j r : Nat)
    (hr : r < (slice w i j).length) :
    (slice w i j)[r] = w[i + r]'(by
      unfold slice at hr
      simp only [List.length_take, List.length_drop] at hr
      omega) := by
  simp only [slice, List.getElem_take, List.getElem_drop]

theorem slice_eq_nil_of_ge {α : Type} (w : List α) (i j : Nat) (h : j ≤ i) :
    slice w i j = [] := by
  unfold slice
  have : j - i = 0 := by omega
  simp [this]

theorem slice_zero_length {α : Type} (w : List α) :
    slice w 0 w.length = w := by
  simp [slice]

theorem slice_append_slice {α : Type} (w : List α) (i m j : Nat)
    (him : i ≤ m) (hmj : m ≤ j) (hj : j ≤ w.length) :
    slice w i m ++ slice w m j = slice w i j := by
  apply List.ext_getElem
  · rw [List.length_append, slice_length w i m (by omega), slice_length w m j hj,
      slice_length w i j hj]
    omega
  · intro r h1 h2
    have hlen1 : (slice w i m).length = m - i := slice_length w i m (by omega)
    rw [List.getElem_append]
    split
    · rename_i hlt
      rw [slice_getElem, slice_getElem]
    · rename_i hge
      rw [slice_getElem, slice_getElem]
      congr 1
      omega

theorem slice_slice {α : Type} (w : List α) (i j a b : Nat)
    (hj : j ≤ w.length) (hb : i + b ≤ j) :
    slice (slice w i j) a b = slice w (i + a) (i + b) := by
  apply List.ext_getElem
  · rw [slice_length _ a b (by rw [slice_length w i j hj]; omega),
      slice_length w (i + a) (i + b) (by omega)]
    omega
  · intro r h1 h2
    rw [slice_getElem, slice_getElem, slice_getElem]
    congr 1
    omega

/- Periodicity on a list -/
def HasPeriod {α : Type} (s : List α) (p : Nat) : Prop :=
  1 ≤ p ∧ ∀ i (hi : i + p < s.length), s[i]'(by omega) = s[i + p]'hi

def hasPeriodB {α : Type} [DecidableEq α] (s : List α) (p : Nat) : Bool :=
  decide (1 ≤ p) &&
    (List.range s.length).all (fun i =>
      if h : i + p < s.length then decide (s[i]'(by omega) = s[i + p]'h) else true)

theorem hasPeriodB_eq_true_iff {α : Type} [DecidableEq α] (s : List α) (p : Nat) :
    hasPeriodB s p = true ↔ HasPeriod s p := by
  unfold hasPeriodB HasPeriod
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · intro ⟨hp, hall⟩
    refine ⟨hp, fun i hi => ?_⟩
    have h := hall i (by omega)
    simp only [hi, ↓reduceDIte, decide_eq_true_eq] at h
    exact h
  · intro ⟨hp, hall⟩
    refine ⟨hp, fun i hi => ?_⟩
    by_cases h : i + p < s.length
    · simp only [h, ↓reduceDIte, decide_eq_true_eq]
      exact hall i h
    · simp [h]

instance instDecidableHasPeriod {α : Type} [DecidableEq α] (s : List α) (p : Nat) :
    Decidable (HasPeriod s p) :=
  decidable_of_iff (hasPeriodB s p = true) (hasPeriodB_eq_true_iff s p)

theorem hasPeriod_length {α : Type} (s : List α) (hs : 1 ≤ s.length) :
    HasPeriod s s.length := by
  exact ⟨hs, fun i hi => by omega⟩

theorem hasPeriod_drop {α : Type} (s : List α) (p k : Nat) (hp : HasPeriod s p) :
    HasPeriod (s.drop k) p := by
  refine ⟨hp.1, fun i hi => ?_⟩
  simp only [List.length_drop] at hi
  simp only [List.getElem_drop]
  have := hp.2 (k + i) (by omega)
  simpa [Nat.add_assoc] using this

theorem hasPeriod_take {α : Type} (s : List α) (p k : Nat) (hp : HasPeriod s p) :
    HasPeriod (s.take k) p := by
  refine ⟨hp.1, fun i hi => ?_⟩
  simp only [List.length_take] at hi
  simp only [List.getElem_take]
  exact hp.2 i (by omega)

theorem hasPeriod_slice {α : Type} (s : List α) (p i j : Nat) (hp : HasPeriod s p) :
    HasPeriod (slice s i j) p :=
  hasPeriod_take (s.drop i) p (j - i) (hasPeriod_drop s p i hp)

theorem hasPeriod_add_mul {α : Type} (s : List α) (p : Nat) (hp : HasPeriod s p) :
    ∀ k i (hi : i + k * p < s.length), s[i]'(by omega) = s[i + k * p]'hi := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp
  | succ k ih =>
    intro i hi
    have h1 : i + k * p < s.length := by
      have : (k + 1) * p = k * p + p := Nat.succ_mul k p
      omega
    have h2 : (i + k * p) + p < s.length := by
      have : (k + 1) * p = k * p + p := Nat.succ_mul k p
      omega
    calc s[i]'(by omega)
        = s[i + k * p]'h1 := ih i h1
      _ = s[(i + k * p) + p]'h2 := hp.2 (i + k * p) h2
      _ = s[i + (k + 1) * p]'hi := by
          congr 1
          rw [Nat.succ_mul, Nat.add_assoc]

theorem hasPeriod_mul {α : Type} (s : List α) (p k : Nat) (hp : HasPeriod s p) (hk : 1 ≤ k) :
    HasPeriod s (k * p) := by
  refine ⟨Nat.mul_pos hk hp.1, fun i hi => hasPeriod_add_mul s p hp k i hi⟩

theorem hasPeriod_mod {α : Type} (s : List α) (p i j : Nat)
    (hp : HasPeriod s p) (hi : i < s.length) (hj : j < s.length)
    (hmod : i % p = j % p) :
    s[i]'hi = s[j]'hj := by
  have hp0 : 0 < p := hp.1
  have hi_eq : i = i % p + (i / p) * p := by
    have := Nat.div_add_mod i p
    rw [Nat.mul_comm] at this
    omega
  have hj_eq : j = j % p + (j / p) * p := by
    have := Nat.div_add_mod j p
    rw [Nat.mul_comm] at this
    omega
  have hr : i % p < s.length := by
    have : i % p ≤ i := Nat.mod_le i p
    omega
  have h1 : s[i % p]'hr = s[i]'hi := by
    have := hasPeriod_add_mul s p hp (i / p) (i % p) (by omega)
    simpa [← hi_eq] using this
  have h2 : s[j % p]'(by omega) = s[j]'hj := by
    have := hasPeriod_add_mul s p hp (j / p) (j % p) (by omega)
    simpa [← hj_eq] using this
  calc s[i]'hi = s[i % p]'hr := h1.symm
    _ = s[j % p]'(by omega) := by congr 1
    _ = s[j]'hj := h2

/- Minimal period -/
def findMinPeriod {α : Type} [DecidableEq α] (s : List α) (p fuel : Nat) : Nat :=
  match fuel with
  | 0 => p
  | fuel + 1 =>
    if hasPeriodB s p then p else findMinPeriod s (p + 1) fuel

def minPeriod {α : Type} [DecidableEq α] (s : List α) : Nat :=
  if s.length = 0 then 1 else findMinPeriod s 1 s.length

private theorem findMinPeriod_ge {α : Type} [DecidableEq α] (s : List α) (p fuel : Nat) :
    p ≤ findMinPeriod s p fuel := by
  induction fuel generalizing p with
  | zero => exact Nat.le_refl p
  | succ fuel ih =>
    unfold findMinPeriod
    split
    · exact Nat.le_refl p
    · have := ih (p + 1)
      omega

private theorem findMinPeriod_hasPeriod {α : Type} [DecidableEq α] (s : List α) (p fuel : Nat)
    (hex : ∃ q, p ≤ q ∧ q ≤ p + fuel ∧ HasPeriod s q) :
    HasPeriod s (findMinPeriod s p fuel) := by
  induction fuel generalizing p with
  | zero =>
    rcases hex with ⟨q, h1, h2, hq⟩
    have : q = p := by omega
    subst this
    exact hq
  | succ fuel ih =>
    unfold findMinPeriod
    split
    · rename_i h
      exact (hasPeriodB_eq_true_iff s p).mp h
    · rename_i h
      apply ih (p + 1)
      rcases hex with ⟨q, h1, h2, hq⟩
      have hne : q ≠ p := by
        intro heq
        subst heq
        exact h ((hasPeriodB_eq_true_iff s q).mpr hq)
      exact ⟨q, by omega, by omega, hq⟩

private theorem findMinPeriod_le {α : Type} [DecidableEq α] (s : List α) (p fuel q : Nat)
    (hpq : p ≤ q) (hq : HasPeriod s q) :
    findMinPeriod s p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hpq
  | succ fuel ih =>
    unfold findMinPeriod
    split
    · exact hpq
    · rename_i h
      have hne : q ≠ p := by
        intro heq
        subst heq
        exact h ((hasPeriodB_eq_true_iff s q).mpr hq)
      exact ih (p + 1) (by omega)

theorem minPeriod_pos {α : Type} [DecidableEq α] (s : List α) :
    1 ≤ minPeriod s := by
  unfold minPeriod
  split
  · omega
  · exact findMinPeriod_ge s 1 s.length

theorem minPeriod_hasPeriod {α : Type} [DecidableEq α] (s : List α) (hs : 1 ≤ s.length) :
    HasPeriod s (minPeriod s) := by
  unfold minPeriod
  have hne : s.length ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  apply findMinPeriod_hasPeriod
  exact ⟨s.length, hs, by omega, hasPeriod_length s hs⟩

theorem minPeriod_le {α : Type} [DecidableEq α] (s : List α) (p : Nat) (hp : HasPeriod s p) :
    minPeriod s ≤ p := by
  unfold minPeriod
  split
  · exact hp.1
  · exact findMinPeriod_le s 1 s.length p hp.1 hp

/- Helper for gcd(p, q - p) = gcd(p, q) when p ≤ q -/
private theorem gcd_sub_right (p q : Nat) (h : p ≤ q) :
    Nat.gcd p (q - p) = Nat.gcd p q := by
  have h1 : Nat.gcd p (q - p + p) = Nat.gcd p (q - p) := Nat.gcd_add_self_right p (q - p)
  have h2 : q - p + p = q := by omega
  rw [h2] at h1
  exact h1.symm

/- Strong induction helper for Fine-Wilf -/
private theorem fine_wilf_aux {α : Type} :
    ∀ n (s : List α) (p q : Nat),
      p + q ≤ n →
      HasPeriod s p →
      HasPeriod s q →
      p + q - Nat.gcd p q ≤ s.length →
      HasPeriod s (Nat.gcd p q) := by
  intro n
  induction n with
  | zero =>
    intro s p q hle hp _ _
    have := hp.1
    omega
  | succ n ih =>
    have hstep : ∀ (s : List α) (p q : Nat),
        p < q → p + q ≤ n + 1 →
        HasPeriod s p → HasPeriod s q →
        p + q - Nat.gcd p q ≤ s.length →
        HasPeriod s (Nat.gcd p q) := by
      intro s p q hlt hle hp hq hlen
      have hp1 : 1 ≤ p := hp.1
      have hg_eq : Nat.gcd p (q - p) = Nat.gcd p q := gcd_sub_right p q (by omega)
      have hg_pos : 1 ≤ Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp1
      have hgp : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
      have hgq : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
      have hgsub : Nat.gcd p q ∣ (q - p) := Nat.dvd_sub hgq hgp
      have hgle_sub : Nat.gcd p q ≤ q - p := Nat.le_of_dvd (by omega) hgsub
      have h2p : 2 * p ≤ s.length := by omega
      have hs0_len : (s.drop p).length = s.length - p := List.length_drop
      have hs0_p : HasPeriod (s.drop p) p := hasPeriod_drop s p p hp
      have hs0_qp : HasPeriod (s.drop p) (q - p) := by
        refine ⟨by omega, fun i hi => ?_⟩
        simp only [List.length_drop] at hi
        simp only [List.getElem_drop]
        have h1 : s[i]'(by omega) = s[i + p]'(by omega) := hp.2 i (by omega)
        have h2 : s[i]'(by omega) = s[i + q]'(by omega) := hq.2 i (by omega)
        calc s[p + i]'(by omega)
            = s[i + p]'(by omega) := by congr 1; omega
          _ = s[i]'(by omega) := h1.symm
          _ = s[i + q]'(by omega) := h2
          _ = s[p + (i + (q - p))]'(by omega) := by congr 1; omega
      have hs0_g : HasPeriod (s.drop p) (Nat.gcd p q) := by
        have := ih (s.drop p) p (q - p) (by omega) hs0_p hs0_qp (by rw [hs0_len, hg_eq]; omega)
        rwa [hg_eq] at this
      refine ⟨hg_pos, fun i hi => ?_⟩
      by_cases hip : p ≤ i
      · have hstep2 := hs0_g.2 (i - p) (by rw [hs0_len]; omega)
        simp only [List.getElem_drop] at hstep2
        calc s[i]'(by omega)
            = s[p + (i - p)]'(by omega) := by congr 1; omega
          _ = s[p + (i - p + Nat.gcd p q)]'(by omega) := hstep2
          _ = s[i + Nat.gcd p q]'hi := by congr 1; omega
      · have hi_lt : i < p := by omega
        have hi_s0 : i < (s.drop p).length := by rw [hs0_len]; omega
        have hsi : s[i]'(by omega) = (s.drop p)[i]'hi_s0 := by
          simp only [List.getElem_drop]
          have := hp.2 i (by omega)
          simpa [Nat.add_comm] using this
        by_cases higp : i + Nat.gcd p q < p
        · have hig_s0 : i + Nat.gcd p q < (s.drop p).length := by rw [hs0_len]; omega
          have hsig : s[i + Nat.gcd p q]'hi = (s.drop p)[i + Nat.gcd p q]'hig_s0 := by
            simp only [List.getElem_drop]
            have := hp.2 (i + Nat.gcd p q) (by omega)
            simpa [Nat.add_comm] using this
          rw [hsi, hsig]
          exact hs0_g.2 i hig_s0
        · have hge : p ≤ i + Nat.gcd p q := by omega
          have hj_s0 : i + Nat.gcd p q - p < (s.drop p).length := by rw [hs0_len]; omega
          have hsig : s[i + Nat.gcd p q]'hi = (s.drop p)[i + Nat.gcd p q - p]'hj_s0 := by
            simp only [List.getElem_drop]
            congr 1
            omega
          rw [hsi, hsig]
          apply hasPeriod_mod (s.drop p) (Nat.gcd p q) i (i + Nat.gcd p q - p) hs0_g hi_s0 hj_s0
          rcases hgp with ⟨k, hk⟩
          rw [Nat.mul_comm] at hk
          have hk_pos : 1 ≤ k := by
            cases k with
            | zero => simp at hk; omega
            | succ k0 => omega
          have hrel : i = (i + Nat.gcd p q - p) + (k - 1) * Nat.gcd p q := by
            have : (k - 1) * Nat.gcd p q + Nat.gcd p q = k * Nat.gcd p q := by
              rw [← Nat.succ_mul]
              congr 1
              omega
            omega
          calc i % Nat.gcd p q
              = ((i + Nat.gcd p q - p) + (k - 1) * Nat.gcd p q) % Nat.gcd p q := by rw [← hrel]
            _ = (i + Nat.gcd p q - p) % Nat.gcd p q := Nat.add_mul_mod_self_right _ _ _
    intro s p q hle hp hq hlen
    by_cases heq : p = q
    · subst heq
      simpa [Nat.gcd_self] using hp
    · by_cases hlt : p < q
      · exact hstep s p q hlt hle hp hq hlen
      · have hcomm := hstep s q p (by omega) (by omega) hq hp (by rw [Nat.gcd_comm]; omega)
        rwa [Nat.gcd_comm] at hcomm

theorem fine_wilf {α : Type} (s : List α) (p q : Nat)
    (hp : HasPeriod s p) (hq : HasPeriod s q)
    (hlen : p + q - Nat.gcd p q ≤ s.length) :
    HasPeriod s (Nat.gcd p q) :=
  fine_wilf_aux (p + q) s p q (Nat.le_refl _) hp hq hlen

end LRead
