import BWTEditBound.Shifts
import BWTEditBound.Periodicity
import Mathlib.Data.Nat.Log

/-!
# Section 3: Short links

- **Lemma 3** (`group_colorLinks_le`, `group_smallJump_slotLinks_le`):
  Each group `(D, j)` contains at most 5 short color links and at most 2 short slot links
  with `2 * π(e) ≤ B * π(d)`.
- **Consequences (3)** (`short_colorLinks_le`, `activeSlots_le`):
  `#shortColorLinks ≤ 5 * G` and `S ≤ r * (1 + 3 * L) + 2 * G`.
-/

namespace BWTEditBound

/-- Long link predicate: `e ≥ 4 * B * d`. -/
def isLongLink (B : ℕ) (p : ℕ × ℕ) : Prop := 4 * B * p.1 ≤ p.2

/-- Short link predicate: `e < 4 * B * d`. -/
def isShortLink (B : ℕ) (p : ℕ × ℕ) : Prop := p.2 < 4 * B * p.1

instance (B : ℕ) (p : ℕ × ℕ) : Decidable (isLongLink B p) :=
  inferInstanceAs (Decidable (4 * B * p.1 ≤ p.2))

instance (B : ℕ) (p : ℕ × ℕ) : Decidable (isShortLink B p) :=
  inferInstanceAs (Decidable (p.2 < 4 * B * p.1))

/-- Membership in group `(D, j)` with `D = 2^k`. -/
def inGroup (B k j : ℕ) (p : ℕ × ℕ) : Prop :=
  2 ^ k ≤ p.1 ∧ p.1 < 2 * 2 ^ k ∧
    j * 2 ^ k ≤ B * (p.2 - p.1) ∧ B * (p.2 - p.1) < (j + 1) * 2 ^ k

instance (B k j : ℕ) (p : ℕ × ℕ) : Decidable (inGroup B k j p) :=
  inferInstanceAs (Decidable (2 ^ k ≤ p.1 ∧ p.1 < 2 * 2 ^ k ∧
    j * 2 ^ k ≤ B * (p.2 - p.1) ∧ B * (p.2 - p.1) < (j + 1) * 2 ^ k))

/-- The finite index set of all groups `(k, j)`. -/
def groupSet (B n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (1 + Nat.log 2 n)).product (Finset.range (8 * B ^ 2))

lemma groupSet_card (B n : ℕ) :
    (groupSet B n).card = 8 * B ^ 2 * (1 + Nat.log 2 n) := by
  simp [groupSet, Finset.card_product, mul_comm]

lemma mem_groupSet_of_short {B n : ℕ} (hB : 1 ≤ B) {p : ℕ × ℕ}
    (h1 : 1 ≤ p.1) (h2 : p.1 < p.2) (h3 : p.2 < n) (hs : isShortLink B p) :
    ∃ kj ∈ groupSet B n, inGroup B kj.1 kj.2 p := by
  set k := Nat.log 2 p.1
  set D := 2 ^ k
  have hD_pos : 0 < D := by positivity
  have hk_le : D ≤ p.1 := Nat.pow_log_le_self 2 (by omega)
  have hk_lt : p.1 < 2 * D := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.1
    simpa [k, D, pow_succ, mul_comm] using this
  have hk_bound : k < 1 + Nat.log 2 n := by
    have := Nat.log_mono_right (b := 2) (show p.1 ≤ n by omega)
    omega
  set j := B * (p.2 - p.1) / D
  have hj_lo : j * D ≤ B * (p.2 - p.1) := by
    simpa [mul_comm] using Nat.div_mul_le_self (B * (p.2 - p.1)) D
  have hj_hi : B * (p.2 - p.1) < (j + 1) * D := by
    have hmod := Nat.mod_lt (B * (p.2 - p.1)) hD_pos
    have hdiv := Nat.div_add_mod (B * (p.2 - p.1)) D
    calc B * (p.2 - p.1) = D * j + B * (p.2 - p.1) % D := hdiv.symm
      _ < D * j + D := Nat.add_lt_add_left hmod _
      _ = (j + 1) * D := by ring
  have hj_bound : j < 8 * B ^ 2 := by
    have hp2_lt : p.2 < 8 * B * D := by
      calc p.2 < 4 * B * p.1 := hs
        _ ≤ 4 * B * (2 * D) := Nat.mul_le_mul_left _ (le_of_lt hk_lt)
        _ = 8 * B * D := by ring
    have hmul : B * (p.2 - p.1) < 8 * B ^ 2 * D := by
      calc B * (p.2 - p.1) ≤ B * p.2 := Nat.mul_le_mul_left B (Nat.sub_le _ _)
        _ < B * (8 * B * D) := Nat.mul_lt_mul_of_pos_left hp2_lt (by omega)
        _ = 8 * B ^ 2 * D := by ring
    by_contra hge
    push Not at hge
    have : 8 * B ^ 2 * D ≤ j * D := Nat.mul_le_mul_right D hge
    omega
  refine ⟨(k, j), ?_, hk_le, hk_lt, hj_lo, hj_hi⟩
  simp [groupSet, hk_bound, hj_bound]

/-- Repeat a word `i` times. -/
def listPow {α : Type*} (w : List α) : ℕ → List α
  | 0 => []
  | i + 1 => listPow w i ++ w

lemma listPow_length {α : Type*} (w : List α) : ∀ i, (listPow w i).length = i * w.length
  | 0 => by simp [listPow]
  | i + 1 => by simp [listPow, listPow_length w i, Nat.add_mul, one_mul]

lemma listPow_succ_left {α : Type*} (w : List α) : ∀ i, listPow w (i + 1) = w ++ listPow w i
  | 0 => by simp [listPow]
  | i + 1 => by
    calc listPow w (i + 2) = listPow w (i + 1) ++ w := rfl
      _ = (w ++ listPow w i) ++ w := by rw [listPow_succ_left w i]
      _ = w ++ (listPow w i ++ w) := List.append_assoc _ _ _
      _ = w ++ listPow w (i + 1) := rfl

lemma prepend_listPow_mono_le {α : Type*} [LinearOrder α] (P : List α) (X : ωWord α)
    (h : X ≤ prepend P X) : ∀ {i j : ℕ}, i ≤ j → prepend (listPow P i) X ≤ prepend (listPow P j) X := by
  have step : ∀ k, prepend (listPow P k) X ≤ prepend (listPow P (k + 1)) X := by
    intro k
    simp only [listPow, prepend_append]
    exact (prepend_le_prepend_iff _ _ _).mpr h
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (step _)

lemma prepend_listPow_mono_ge {α : Type*} [LinearOrder α] (P : List α) (X : ωWord α)
    (h : prepend P X ≤ X) : ∀ {i j : ℕ}, i ≤ j → prepend (listPow P j) X ≤ prepend (listPow P i) X := by
  have step : ∀ k, prepend (listPow P (k + 1)) X ≤ prepend (listPow P k) X := by
    intro k
    simp only [listPow, prepend_append]
    exact (prepend_le_prepend_iff _ _ _).mpr h
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (step _) ih

lemma hasPeriod_reverse_iff {α : Type*} {w : List α} {p : ℕ} :
    HasPeriod w.reverse p ↔ HasPeriod w p := by
  have aux : ∀ u : List α, HasPeriod u p → HasPeriod u.reverse p := by
    intro u hu
    refine ⟨hu.1, fun i hi => ?_⟩
    simp only [List.length_reverse] at hi
    simp only [List.getElem_reverse]
    have h1 : u.length - 1 - (i + p) + p = u.length - 1 - i := by omega
    have hlt : u.length - 1 - (i + p) + p < u.length := by omega
    have heq := hu.2 (u.length - 1 - (i + p)) hlt
    simpa [h1] using heq.symm
  constructor
  · intro h; simpa using aux w.reverse h
  · exact aux w

lemma hasPeriod_of_suffix_period {α : Type*} {w : List α} {p q : ℕ}
    (hq : HasPeriod w q) (hp_suf : HasPeriod (w.drop (w.length - q)) p)
    (hq_le : q ≤ w.length) (hdvd : p ∣ q) : HasPeriod w p := by
  have hrev_q : HasPeriod w.reverse q := hasPeriod_reverse_iff.mpr hq
  have htake_eq : w.reverse.take q = (w.drop (w.length - q)).reverse := by
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, List.length_reverse]; omega
    · intro i h1 h2
      simp only [List.length_take, List.length_reverse] at h1
      simp only [List.getElem_take, List.getElem_reverse, List.getElem_drop, List.length_drop]
      congr 1; omega
  have hrev_p : HasPeriod (w.reverse.take q) p := by
    rw [htake_eq]; exact hasPeriod_reverse_iff.mpr hp_suf
  exact hasPeriod_reverse_iff.mp (HasPeriod_of_dvd_period hrev_p hrev_q (by simpa using hq_le) hdvd)

lemma hasPeriod_suffix_of_hasPeriod {α : Type*} {w₁ w₂ : List α} {p : ℕ}
    (hsuf : w₁ <:+ w₂) (hp : HasPeriod w₂ p) : HasPeriod w₁ p := by
  rcases hsuf with ⟨t, rfl⟩
  refine ⟨hp.1, fun i hi => ?_⟩
  have h1 : t.length + i + p < (t ++ w₁).length := by simp at hi ⊢; omega
  have h2 := hp.2 (t.length + i) h1
  have ha : t.length + i + p = t.length + (i + p) := by omega
  have h3 : (t ++ w₁)[t.length + i + p]'h1 = w₁[i + p]'hi := by
    simp [ha, List.getElem_append_right]
  have h4 : (t ++ w₁)[t.length + i]'(by omega) = w₁[i]'(by omega) := by
    simp [List.getElem_append_right]
  rw [← h3, ← h4]; exact h2

namespace Setup

variable {α : Type*} [LinearOrder α] (S : Setup α)

/-- Least period `π(d)` of `s_d` (for `1 ≤ d ≤ m`). -/
noncomputable def pi (d : ℕ) : ℕ :=
  if h : 1 ≤ d ∧ d ≤ S.m then leastPeriod (S.s d) (by rw [S.s_length h.2]; omega) else 1

lemma pi_pos (d : ℕ) : 0 < S.pi d := by
  unfold pi
  split_ifs with h
  · exact leastPeriod_pos _ _
  · norm_num

lemma pi_le {d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ S.m) : S.pi d ≤ d := by
  unfold pi
  rw [dite_eq_left ⟨hd1, hdm⟩]
  simpa [S.s_length hdm] using leastPeriod_le_length (S.s d) (by rw [S.s_length hdm]; omega)

lemma pi_hasPeriod {d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ S.m) : HasPeriod (S.s d) (S.pi d) := by
  unfold pi
  rw [dite_eq_left ⟨hd1, hdm⟩]
  exact leastPeriod_spec _ _

lemma pi_le_of_hasPeriod {d p : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ S.m) (hp : HasPeriod (S.s d) p) :
    S.pi d ≤ p := by
  unfold pi
  rw [dite_eq_left ⟨hd1, hdm⟩]
  exact leastPeriod_le _ hp

lemma pi_dvd_of_hasPeriod {d q : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ S.m)
    (hq : HasPeriod (S.s d) q) (hlen : S.pi d + q ≤ d) : S.pi d ∣ q := by
  unfold pi
  rw [dite_eq_left ⟨hd1, hdm⟩]
  exact leastPeriod_dvd_of_hasPeriod _ hq (by rw [S.s_length hdm]; unfold pi at hlen; rwa [dite_eq_left ⟨hd1, hdm⟩] at hlen)

lemma pi_mono {d e : ℕ} (hd1 : 1 ≤ d) (hde : d ≤ e) (hem : e ≤ S.m) : S.pi d ≤ S.pi e := by
  exact S.pi_le_of_hasPeriod hd1 (le_trans hde hem)
    (hasPeriod_suffix_of_hasPeriod (S.s_suffix_of_le hde hem) (S.pi_hasPeriod (by omega) hem))

/-- `S.U` has period `p` on the half-open slice `[l, r) ⊆ [0, m)`. -/
def uPerOn (p l r : ℕ) : Prop :=
  0 < p ∧ ∃ hrm : r ≤ S.m, ∀ i (hl : l ≤ i) (hr : i + p < r), S.U[i + p]'(by unfold Setup.m at hrm; omega) = S.U[i]'(by unfold Setup.m at hrm; omega)

lemma uPerOn_getElem_add_mul {p l r : ℕ} (hp : S.uPerOn p l r) :
    ∀ k i (hl : l ≤ i) (hr : i + k * p < r), S.U[i + k * p]'(by have := hp.2.1; unfold Setup.m at *; omega) = S.U[i]'(by have := hp.2.1; unfold Setup.m at *; omega)
  | 0, i, _, _ => by simp
  | k + 1, i, hl, hr => by
    have hrm := hp.2.1
    have h1 : i + k * p + p < r := by rw [Nat.add_mul, one_mul, ← Nat.add_assoc] at hr; exact hr
    calc S.U[i + (k + 1) * p]'(by unfold Setup.m at *; omega)
        = S.U[i + k * p + p]'(by unfold Setup.m at *; omega) := by congr 1; ring
      _ = S.U[i + k * p]'(by unfold Setup.m at *; omega) := hp.2.2 (i + k * p) (by omega) h1
      _ = S.U[i]'(by unfold Setup.m at *; omega) := uPerOn_getElem_add_mul hp k i hl (by have := hp.1; omega)

lemma uPerOn_getElem_eq_of_mod_eq {p l r i j : ℕ} (hp : S.uPerOn p l r)
    (hi_l : l ≤ i) (hi_r : i < r) (hj_l : l ≤ j) (hj_r : j < r)
    (hmod : i % p = j % p) :
    S.U[i]'(by have := hp.2.1; unfold Setup.m at *; omega) = S.U[j]'(by have := hp.2.1; unfold Setup.m at *; omega) := by
  have hrm := hp.2.1
  by_cases hle : j ≤ i
  · have hdvd : p ∣ i - j := (Nat.modEq_iff_dvd' hle).mp hmod.symm
    rcases hdvd with ⟨k, hk⟩
    have hi_eq : i = j + k * p := by rw [mul_comm, ← hk]; omega
    have h := S.uPerOn_getElem_add_mul hp k j hj_l (by omega)
    simpa [hi_eq] using h
  · push Not at hle
    have hdvd : p ∣ j - i := (Nat.modEq_iff_dvd' (le_of_lt hle)).mp hmod
    rcases hdvd with ⟨k, hk⟩
    have hj_eq : j = i + k * p := by rw [mul_comm, ← hk]; omega
    have h := S.uPerOn_getElem_add_mul hp k i hi_l (by omega)
    simpa [hj_eq] using h.symm

lemma uPerOn_union {p l₁ r₁ l₂ r₂ : ℕ}
    (h1 : S.uPerOn p l₁ r₁) (h2 : S.uPerOn p l₂ r₂)
    (hov : max l₁ l₂ + p ≤ min r₁ r₂) :
    S.uPerOn p (min l₁ l₂) (max r₁ r₂) := by
  have hp := h1.1
  have hrm : max r₁ r₂ ≤ S.m := max_le h1.2.1 h2.2.1
  refine ⟨hp, hrm, fun i hl hr => ?_⟩
  set a := max l₁ l₂
  set t := a + (i + p - a % p) % p
  have ht_mod : t % p = i % p := by
    have ham : a % p < p := Nat.mod_lt _ hp
    calc t % p = (a % p + (i + p - a % p) % p) % p := by simp [t, Nat.add_mod]
      _ = (a % p + (i + p - a % p)) % p := by simp [Nat.add_mod, Nat.mod_mod_of_dvd]
      _ = (i + p) % p := by congr 1; omega
      _ = i % p := Nat.add_mod_right i p
  have ht_lo : a ≤ t := Nat.le_add_right _ _
  have ht_hi : t < min r₁ r₂ := by
    have := Nat.mod_lt (i + p - a % p) hp
    omega
  have ht_l1 : l₁ ≤ t := le_trans (le_max_left _ _) ht_lo
  have ht_r1 : t < r₁ := lt_of_lt_of_le ht_hi (min_le_left _ _)
  have ht_l2 : l₂ ≤ t := le_trans (le_max_right _ _) ht_lo
  have ht_r2 : t < r₂ := lt_of_lt_of_le ht_hi (min_le_right _ _)
  have htm : t < S.m := by omega
  have hUi : S.U[i]'(by unfold Setup.m at *; omega) = S.U[t]'htm := by
    by_cases hc : i < r₁
    · by_cases hcl : l₁ ≤ i
      · exact S.uPerOn_getElem_eq_of_mod_eq h1 hcl hc ht_l1 ht_r1 ht_mod.symm
      · have hl2i : l₂ ≤ i := by omega
        have hr2i : i < r₂ := by omega
        exact S.uPerOn_getElem_eq_of_mod_eq h2 hl2i hr2i ht_l2 ht_r2 ht_mod.symm
    · have hr2i : i < r₂ := by omega
      have hl2i : l₂ ≤ i := by omega
      exact S.uPerOn_getElem_eq_of_mod_eq h2 hl2i hr2i ht_l2 ht_r2 ht_mod.symm
  have hUip : S.U[i + p]'(by unfold Setup.m at *; omega) = S.U[t]'htm := by
    have hm : (i + p) % p = t % p := by rw [Nat.add_mod_right, ht_mod]
    by_cases hc : i + p < r₁
    · by_cases hcl : l₁ ≤ i + p
      · exact S.uPerOn_getElem_eq_of_mod_eq h1 hcl hc ht_l1 ht_r1 hm
      · have hl2i : l₂ ≤ i + p := by omega
        have hr2i : i + p < r₂ := by omega
        exact S.uPerOn_getElem_eq_of_mod_eq h2 hl2i hr2i ht_l2 ht_r2 hm
    · have hr2i : i + p < r₂ := by omega
      have hl2i : l₂ ≤ i + p := by omega
      exact S.uPerOn_getElem_eq_of_mod_eq h2 hl2i hr2i ht_l2 ht_r2 hm
  exact hUip.trans hUi.symm

lemma uPerOn_iff_hasPeriod_s {d p : ℕ} (hd : d ≤ S.m) :
    S.uPerOn p (S.m - d) S.m ↔ HasPeriod (S.s d) p := by
  constructor
  · intro h
    refine ⟨h.1, fun i hi => ?_⟩
    rw [S.s_length hd] at hi
    rw [S.s_getElem hd hi, S.s_getElem hd (by omega)]
    have heq : S.m - d + (i + p) = (S.m - d + i) + p := by omega
    simpa [heq] using h.2.2 (S.m - d + i) (by omega) (by omega)
  · intro h
    refine ⟨h.1, le_rfl, fun i hl hr => ?_⟩
    have hi1 : i + p - (S.m - d) < d := by omega
    have hi2 : i - (S.m - d) < d := by omega
    have h1 := h.2 (i - (S.m - d)) (by rw [S.s_length hd]; omega)
    rw [S.s_getElem hd (by omega), S.s_getElem hd hi2] at h1
    have ha : S.m - d + (i - (S.m - d) + p) = i + p := by omega
    have hb : S.m - d + (i - (S.m - d)) = i := by omega
    simpa [ha, hb] using h1

lemma uPerOn_mono {p l₁ r₁ l₂ r₂ : ℕ} (h : S.uPerOn p l₁ r₁)
    (hl : l₁ ≤ l₂) (hr : r₂ ≤ r₁) : S.uPerOn p l₂ r₂ :=
  ⟨h.1, le_trans hr h.2.1, fun i hli hri => h.2.2 i (le_trans hl hli) (lt_of_lt_of_le hri hr)⟩

lemma uPerOn_shift_of_eq_2 {d e p : ℕ} (hd : d ≤ S.m) (he : e ≤ S.m) (hde : d ≤ e)
    (heq : S.s e = S.s d ++ S.s (e - d)) (hp : S.uPerOn p (S.m - d) S.m) :
    S.uPerOn p (S.m - e) (S.m - (e - d)) := by
  set h := e - d
  refine ⟨hp.1, by omega, fun i hl hr => ?_⟩
  have hget : ∀ j (hj1 : S.m - e ≤ j) (hj2 : j < S.m - h),
      S.U[j]'(by unfold Setup.m at *; omega) = S.U[j + h]'(by unfold Setup.m at *; omega) := by
    intro j hj1 hj2
    have ht : j - (S.m - e) < d := by omega
    have h1 : (S.s e)[j - (S.m - e)]'(by rw [S.s_length he]; omega) =
        (S.s d)[j - (S.m - e)]'(by rw [S.s_length hd]; omega) := by
      have := @List.getElem_append_left _ (j - (S.m - e)) (S.s d) (S.s h) (by rw [S.s_length hd]; exact ht) (by rw [← heq, S.s_length he]; omega)
      simpa [heq] using this
    rw [S.s_getElem he (by omega), S.s_getElem hd ht] at h1
    have ha : S.m - e + (j - (S.m - e)) = j := by omega
    have hb : S.m - d + (j - (S.m - e)) = j + h := by omega
    simpa [ha, hb] using h1
  rw [hget (i + p) (by omega) hr, hget i hl (by have := hp.1; omega)]
  simpa [show i + p + h = i + h + p by omega] using hp.2.2 (i + h) (by omega) (by omega)

/-- Largest `F ∈ [h, m]` such that `S.U` has period `p` on `[m - F, m - h)`. -/
noncomputable def leftExt (p h : ℕ) : ℕ := by
  classical
  let A := (Finset.range (S.m + 1)).filter (fun F => h ≤ F ∧ S.uPerOn p (S.m - F) (S.m - h))
  exact if hne : A.Nonempty then A.max' hne else h

lemma leftExt_spec {p h : ℕ} (hp : 0 < p) (hh : h ≤ S.m) :
    h ≤ S.leftExt p h ∧ S.leftExt p h ≤ S.m ∧
      S.uPerOn p (S.m - S.leftExt p h) (S.m - h) := by
  classical
  let A := (Finset.range (S.m + 1)).filter (fun F => h ≤ F ∧ S.uPerOn p (S.m - F) (S.m - h))
  have hne : A.Nonempty := ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl,
    ⟨hp, by omega, fun i hl hr => by omega⟩⟩⟩
  change h ≤ (if hne' : A.Nonempty then A.max' hne' else h) ∧
    (if hne' : A.Nonempty then A.max' hne' else h) ≤ S.m ∧
    S.uPerOn p (S.m - (if hne' : A.Nonempty then A.max' hne' else h)) (S.m - h)
  rw [dite_eq_left hne]
  have hmem := Finset.mem_filter.mp (Finset.max'_mem A hne)
  have hlt := Finset.mem_range.mp hmem.1
  exact ⟨hmem.2.1, by omega, hmem.2.2⟩

lemma le_leftExt {p h F : ℕ} (hFh : h ≤ F) (hFm : F ≤ S.m)
    (hper : S.uPerOn p (S.m - F) (S.m - h)) : F ≤ S.leftExt p h := by
  classical
  let A := (Finset.range (S.m + 1)).filter (fun F => h ≤ F ∧ S.uPerOn p (S.m - F) (S.m - h))
  have hmem : F ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hFh, hper⟩
  have hne : A.Nonempty := ⟨F, hmem⟩
  change F ≤ if hne' : A.Nonempty then A.max' hne' else h
  rw [dite_eq_left hne]
  exact Finset.le_max' A F hmem

/-- Largest `b ∈ [0, m]` such that `s_b` has period `p`. -/
noncomputable def b0 (p : ℕ) : ℕ := by
  classical
  let A := (Finset.range (S.m + 1)).filter (fun b => S.uPerOn p (S.m - b) S.m)
  exact if hne : A.Nonempty then A.max' hne else 0

lemma b0_spec {p : ℕ} (hp : 0 < p) :
    S.b0 p ≤ S.m ∧ S.uPerOn p (S.m - S.b0 p) S.m := by
  classical
  let A := (Finset.range (S.m + 1)).filter (fun b => S.uPerOn p (S.m - b) S.m)
  have hne : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    ⟨hp, le_rfl, fun i hl hr => by omega⟩⟩⟩
  change (if hne' : A.Nonempty then A.max' hne' else 0) ≤ S.m ∧
    S.uPerOn p (S.m - (if hne' : A.Nonempty then A.max' hne' else 0)) S.m
  rw [dite_eq_left hne]
  have hmem := Finset.mem_filter.mp (Finset.max'_mem A hne)
  have hlt := Finset.mem_range.mp hmem.1
  exact ⟨by omega, hmem.2⟩

lemma le_b0 {p b : ℕ} (hbm : b ≤ S.m) (hper : S.uPerOn p (S.m - b) S.m) : b ≤ S.b0 p := by
  classical
  let A := (Finset.range (S.m + 1)).filter (fun b => S.uPerOn p (S.m - b) S.m)
  have hmem : b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hper⟩
  have hne : A.Nonempty := ⟨b, hmem⟩
  change b ≤ if hne' : A.Nonempty then A.max' hne' else 0
  rw [dite_eq_left hne]
  exact Finset.le_max' A b hmem

/-- Common left-end and backward-agreement lemma for any group `(B, k, j)` with at least two
    distinct shifts satisfying (2). -/
lemma group_common_ends {B k j : ℕ} (hB : 4 ≤ B) (L : Finset (ℕ × ℕ))
    (hL_in : ∀ x ∈ L, inGroup B k j x ∧ x.1 ∈ S.dom ∧ x.2 ∈ S.dom ∧ x.1 < x.2 ∧
      S.s x.2 = S.s x.1 ++ S.s (x.2 - x.1))
    (htwo : ∃ x₁ ∈ L, ∃ x₂ ∈ L, x₁.2 - x₁.1 ≠ x₂.2 - x₂.1) :
    let D := 2 ^ k
    let p := S.pi D
    let b := S.b0 p
    1 ≤ D ∧ D ≤ S.m ∧ B * p < D ∧ 4 * p < D ∧ D ≤ b ∧
    HasPeriod (S.s b) p ∧
    ∃ F, D ≤ F ∧ F ≤ S.m ∧
      ∀ x ∈ L, b ≠ F - (x.2 - x.1) →
        x.1 ≤ b ∧ x.2 ≤ F ∧ (S.c x.1 ≠ S.c x.2 → x.1 = b ∨ x.2 = F) := by
  intro D p b
  have hD_pos : 1 ≤ D := Nat.one_le_pow k 2 (by norm_num)
  rcases htwo with ⟨x₁, hx₁, x₂, hx₂, hsh_ne⟩
  have hp1 := hL_in x₁ hx₁
  have hp2 := hL_in x₂ hx₂
  have hDm : D ≤ S.m := by
    have := (S.mem_dom_iff.mp hp1.2.1).2; have := hp1.1.1; omega
  -- Step 1: local period B * p < D
  have hp_small : B * p < D := by
    have aux : ∀ {y₁ y₂ : ℕ × ℕ},
        y₁ ∈ L → y₂ ∈ L → y₁.2 - y₁.1 < y₂.2 - y₂.1 → B * p < D := by
      intro y₁ y₂ hy₁ hy₂ hlt
      have hy1 := hL_in y₁ hy₁
      have hy2 := hL_in y₂ hy₂
      set h₁ := y₁.2 - y₁.1
      set h₂ := y₂.2 - y₂.1
      set q := h₂ - h₁
      have hq_pos : 0 < q := by omega
      have hBq_lt : B * q < D := by
        have ha1 : j * D ≤ B * h₁ := hy1.1.2.2.1
        have ha2 : B * h₂ < (j + 1) * D := hy2.1.2.2.2
        have hdist : B * q = B * h₂ - B * h₁ := Nat.mul_sub_left_distrib B h₂ h₁
        have hmul_le : B * h₁ ≤ B * h₂ := Nat.mul_le_mul_left B (le_of_lt hlt)
        have hjd : (j + 1) * D = j * D + D := by ring
        omega
      have hcopy : ∀ {y : ℕ × ℕ} (hy : y ∈ L) i (hi : i < D),
          S.U[S.m - (y.2 - y.1) - D + i]'(by
            have := (hL_in y hy).1.1
            have := (hL_in y hy).2.2.2.1
            have := (S.mem_dom_iff.mp (hL_in y hy).2.2.1).2; unfold Setup.m at *; omega) =
          (S.s D)[i]'(by rw [S.s_length hDm]; exact hi) := by
        intro y hy i hi
        have hp_y := hL_in y hy
        have hd_m : y.1 ≤ S.m := le_of_lt (S.mem_dom_iff.mp hp_y.2.1).2
        have he_m : y.2 ≤ S.m := le_of_lt (S.mem_dom_iff.mp hp_y.2.2.1).2
        have hD_le_d : D ≤ y.1 := hp_y.1.1
        have idx_lt : y.1 - D + i < y.1 := by omega
        have h1 : (S.s y.2)[y.1 - D + i]'(by rw [S.s_length he_m]; have := hp_y.2.2.2.1; omega) =
            (S.s y.1)[y.1 - D + i]'(by rw [S.s_length hd_m]; exact idx_lt) := by
          have := @List.getElem_append_left _ (y.1 - D + i) (S.s y.1) (S.s (y.2 - y.1)) (by rw [S.s_length hd_m]; exact idx_lt) (by rw [← hp_y.2.2.2.2, S.s_length he_m]; have := hp_y.2.2.2.1; omega)
          simpa [hp_y.2.2.2.2] using this
        rw [S.s_getElem he_m (by have := hp_y.2.2.2.1; omega), S.s_getElem hd_m idx_lt] at h1
        rw [S.s_getElem hDm hi]
        have hL1 : S.m - y.2 + (y.1 - D + i) = S.m - (y.2 - y.1) - D + i := by
          have := hp_y.2.2.2.1; omega
        have hL2 : S.m - y.1 + (y.1 - D + i) = S.m - D + i := by omega
        simpa [hL1, hL2] using h1
      have hsD_per_q : HasPeriod (S.s D) q := by
        refine ⟨hq_pos, fun i hi => ?_⟩
        rw [S.s_length hDm] at hi
        have h1 := hcopy hy₁ i (by omega)
        have h2 := hcopy hy₂ (i + q) hi
        have heq_idx : S.m - h₁ - D + i = S.m - h₂ - D + (i + q) := by
          have := hy1.2.2.2.1; have := hy2.2.2.2.1
          have := hy1.1.1; have := hy2.1.1
          have := (S.mem_dom_iff.mp hy1.2.2.1).2; have := (S.mem_dom_iff.mp hy2.2.2.1).2
          omega
        have hUeq : S.U[S.m - h₁ - D + i]'(by
            have := hy1.1.1; have := (S.mem_dom_iff.mp hy1.2.2.1).2; unfold Setup.m at *; omega) =
          S.U[S.m - h₂ - D + (i + q)]'(by
            have := hy2.1.1; have := (S.mem_dom_iff.mp hy2.2.2.1).2; unfold Setup.m at *; omega) := by
          congr 1
        exact h2.symm.trans (hUeq.symm.trans h1)
      have hple : p ≤ q := S.pi_le_of_hasPeriod hD_pos hDm hsD_per_q
      exact lt_of_le_of_lt (Nat.mul_le_mul_left B hple) hBq_lt
    rcases lt_or_gt_of_ne hsh_ne with hlt | hgt
    · exact aux hx₁ hx₂ hlt
    · exact aux hx₂ hx₁ hgt
  have h4p_lt : 4 * p < D := lt_of_le_of_lt (Nat.mul_le_mul_right p hB) hp_small
  have hp_pos : 0 < p := S.pi_pos D
  -- Step 2: Common left end F
  have hcopy_per : ∀ {y : ℕ × ℕ}, y ∈ L →
      S.uPerOn p (S.m - (y.2 - y.1) - D) (S.m - (y.2 - y.1)) := by
    intro y hy
    have hpy := hL_in y hy
    have hD_le_d : D ≤ y.1 := hpy.1.1
    have hd_m : y.1 ≤ S.m := le_of_lt (S.mem_dom_iff.mp hpy.2.1).2
    have he_m : y.2 ≤ S.m := le_of_lt (S.mem_dom_iff.mp hpy.2.2.1).2
    have hlt_de : y.1 < y.2 := hpy.2.2.2.1
    have hper_sD : HasPeriod (S.s D) p := S.pi_hasPeriod hD_pos hDm
    have hcp : ∀ t (ht : t < D), S.U[S.m - (y.2 - y.1) - D + t]'(by unfold Setup.m at *; omega) = (S.s D)[t]'(by rw [S.s_length hDm]; exact ht) := by
      intro t ht
      have idx_lt : y.1 - D + t < y.1 := by omega
      have h1 : (S.s y.2)[y.1 - D + t]'(by rw [S.s_length he_m]; omega) = (S.s y.1)[y.1 - D + t]'(by rw [S.s_length hd_m]; exact idx_lt) := by
        simp only [hpy.2.2.2.2]
        exact List.getElem_append_left (by rw [S.s_length hd_m]; exact idx_lt)
      rw [S.s_getElem he_m (by omega), S.s_getElem hd_m idx_lt] at h1
      rw [S.s_getElem hDm ht]
      have hL1 : S.m - y.2 + (y.1 - D + t) = S.m - (y.2 - y.1) - D + t := by omega
      have hR1 : S.m - y.1 + (y.1 - D + t) = S.m - D + t := by omega
      simpa [hL1, hR1] using h1
    refine ⟨hp_pos, by omega, fun i hl hr => ?_⟩
    set t := i - (S.m - (y.2 - y.1) - D)
    have ht_lt : t + p < D := by omega
    have ha1 : S.m - (y.2 - y.1) - D + (t + p) = i + p := by omega
    have ha2 : S.m - (y.2 - y.1) - D + t = i := by omega
    calc S.U[i + p]'(by unfold Setup.m at *; omega)
        = S.U[S.m - (y.2 - y.1) - D + (t + p)]'(by unfold Setup.m at *; omega) := by congr 1; omega
      _ = (S.s D)[t + p]'(by rw [S.s_length hDm]; exact ht_lt) := hcp (t + p) ht_lt
      _ = (S.s D)[t]'(by rw [S.s_length hDm]; omega) := hper_sD.2 t (by rw [S.s_length hDm]; exact ht_lt)
      _ = S.U[S.m - (y.2 - y.1) - D + t]'(by unfold Setup.m at *; omega) := (hcp t (by omega)).symm
      _ = S.U[i]'(by unfold Setup.m at *; omega) := by congr 1
  have hleft_ge : ∀ {y₁ y₂ : ℕ × ℕ}, y₁ ∈ L → y₂ ∈ L →
      S.leftExt p (y₁.2 - y₁.1) ≤ S.leftExt p (y₂.2 - y₂.1) := by
    intro y₁ y₂ hy₁ hy₂
    have hp1' := hL_in y₁ hy₁
    have hp2' := hL_in y₂ hy₂
    set h₁ := y₁.2 - y₁.1
    set h₂ := y₂.2 - y₂.1
    have hh1m : h₁ ≤ S.m := by have := (S.mem_dom_iff.mp hp1'.2.2.1).2; omega
    have hh2m : h₂ ≤ S.m := by have := (S.mem_dom_iff.mp hp2'.2.2.1).2; omega
    have hdiff : B * (max h₁ h₂ - min h₁ h₂) < D := by
      have ha1 := hp1'.1.2.2.1; have hb1 := hp1'.1.2.2.2
      have ha2 := hp2'.1.2.2.1; have hb2 := hp2'.1.2.2.2
      have hdist : B * (max h₁ h₂ - min h₁ h₂) = B * max h₁ h₂ - B * min h₁ h₂ :=
        Nat.mul_sub_left_distrib B _ _
      have hjd : (j + 1) * D = j * D + D := by ring
      have ha1' : j * D ≤ B * h₁ := ha1
      have hb1' : B * h₁ < (j + 1) * D := hb1
      have ha2' : j * D ≤ B * h₂ := ha2
      have hb2' : B * h₂ < (j + 1) * D := hb2
      by_cases hle : h₁ ≤ h₂
      · rw [max_eq_right hle, min_eq_left hle] at hdist ⊢
        have hml : B * h₁ ≤ B * h₂ := Nat.mul_le_mul_left B hle; omega
      · push Not at hle; rw [max_eq_left (le_of_lt hle), min_eq_right (le_of_lt hle)] at hdist ⊢
        have hml : B * h₂ ≤ B * h₁ := Nat.mul_le_mul_left B (le_of_lt hle); omega
    have hd_lt : 4 * (max h₁ h₂ - min h₁ h₂) < D :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hB) hdiff
    have hD1 : h₁ + D ≤ S.m := by
      have := hp1'.1.1; have := (S.mem_dom_iff.mp hp1'.2.2.1).2; omega
    have hD2 : h₂ + D ≤ S.m := by
      have := hp2'.1.1; have := (S.mem_dom_iff.mp hp2'.2.2.1).2; omega
    have hF1 := S.leftExt_spec hp_pos hh1m
    have hF1_ge : h₁ + D ≤ S.leftExt p h₁ := S.le_leftExt (by omega) hD1
      (by simpa [show S.m - (h₁ + D) = S.m - h₁ - D by omega] using hcopy_per hy₁)
    have hcopy2 := hcopy_per hy₂
    -- Overlap of [m - F1, m - h1) and [m - h2 - D, m - h2)
    by_cases hle : h₁ ≤ h₂
    · have hF1_le_F2 : S.leftExt p h₁ ≤ S.leftExt p h₂ := by
        have hunion := S.uPerOn_union hF1.2.2 hcopy2 (by omega)
        have hmin_eq : min (S.m - S.leftExt p h₁) (S.m - h₂ - D) = S.m - max (S.leftExt p h₁) (h₂ + D) := by omega
        have hmax_eq : max (S.m - h₁) (S.m - h₂) = S.m - h₁ := by omega
        rw [hmin_eq, hmax_eq] at hunion
        have hsub := S.uPerOn_mono hunion (by omega : S.m - max (S.leftExt p h₁) (h₂ + D) ≤ S.m - max (S.leftExt p h₁) (h₂ + D))
          (by omega : S.m - h₂ ≤ S.m - h₁)
        have hle_m : max (S.leftExt p h₁) (h₂ + D) ≤ S.m := max_le hF1.2.1 hD2
        exact le_trans (le_max_left _ _) (S.le_leftExt (by omega) hle_m hsub)
      exact hF1_le_F2
    · push Not at hle
      have hunion := S.uPerOn_union hF1.2.2 hcopy2 (by omega)
      have hmin_eq : min (S.m - S.leftExt p h₁) (S.m - h₂ - D) = S.m - max (S.leftExt p h₁) (h₂ + D) := by omega
      have hmax_eq : max (S.m - h₁) (S.m - h₂) = S.m - h₂ := by omega
      rw [hmin_eq, hmax_eq] at hunion
      have hle_m : max (S.leftExt p h₁) (h₂ + D) ≤ S.m := max_le hF1.2.1 hD2
      exact le_trans (le_max_left _ _) (S.le_leftExt (by omega) hle_m hunion)
  set F := S.leftExt p (x₁.2 - x₁.1)
  have hF_eq : ∀ y ∈ L, S.leftExt p (y.2 - y.1) = F := fun y hy =>
    le_antisymm (hleft_ge hy hx₁) (hleft_ge hx₁ hy)
  have hD_le_b : D ≤ b := S.le_b0 hDm ((S.uPerOn_iff_hasPeriod_s hDm).mpr (S.pi_hasPeriod hD_pos hDm))
  have hb_spec := S.b0_spec hp_pos
  have hs_b_per : HasPeriod (S.s b) p := (S.uPerOn_iff_hasPeriod_s hb_spec.1).mp hb_spec.2
  have hF_spec : D ≤ F ∧ F ≤ S.m := by
    have hh1m : x₁.2 - x₁.1 ≤ S.m := by have := (S.mem_dom_iff.mp hp1.2.2.1).2; omega
    have hD1 : x₁.2 - x₁.1 + D ≤ S.m := by
      have := hp1.1.1; have := (S.mem_dom_iff.mp hp1.2.2.1).2; omega
    have hF1_ge : x₁.2 - x₁.1 + D ≤ F := S.le_leftExt (by omega) hD1
      (by simpa [show S.m - (x₁.2 - x₁.1 + D) = S.m - (x₁.2 - x₁.1) - D by omega] using hcopy_per hx₁)
    exact ⟨by omega, (S.leftExt_spec hp_pos hh1m).2.1⟩
  refine ⟨hD_pos, hDm, hp_small, h4p_lt, hD_le_b, hs_b_per, F, hF_spec.1, hF_spec.2, ?_⟩
  intro y hy hne
  have hpy := hL_in y hy
  set h := y.2 - y.1
  have hhm : h ≤ S.m := by have := (S.mem_dom_iff.mp hpy.2.2.1).2; omega
  have hF_y : S.uPerOn p (S.m - F) (S.m - h) := by
    have := (S.leftExt_spec hp_pos hhm).2.2
    rwa [hF_eq y hy] at this
  have hD_le_Fh : D ≤ F - h := by
    have hD1 : h + D ≤ S.m := by
      have := hpy.1.1; have := (S.mem_dom_iff.mp hpy.2.2.1).2; omega
    have := S.le_leftExt (p := p) (h := h) (F := h + D) (by omega) hD1
      (by simpa [show S.m - (h + D) = S.m - h - D by omega] using hcopy_per hy)
    rw [hF_eq y hy] at this; omega
  set g := min b (F - h)
  have hD_le_g : D ≤ g := le_min hD_le_b hD_le_Fh
  -- Backward agreement on the last g letters
  have hagree : ∀ t (ht1 : 1 ≤ t) (htg : t ≤ g),
      S.U[S.m - t]'(by unfold Setup.m at *; omega) = S.U[S.m - h - t]'(by unfold Setup.m at *; omega) := by
    intro t ht1 htg
    have hlast_eq : ∀ j (hj : j < D),
        S.U[S.m - D + j]'(by unfold Setup.m at *; omega) = S.U[S.m - h - D + j]'(by unfold Setup.m at *; omega) := by
      intro j hj
      have hD_le_d : D ≤ y.1 := hpy.1.1
      have hd_m : y.1 ≤ S.m := le_of_lt (S.mem_dom_iff.mp hpy.2.1).2
      have he_m : y.2 ≤ S.m := le_of_lt (S.mem_dom_iff.mp hpy.2.2.1).2
      have idx_lt : y.1 - D + j < y.1 := by omega
      have h1 : (S.s y.2)[y.1 - D + j]'(by rw [S.s_length he_m]; have := hpy.2.2.2.1; omega) =
          (S.s y.1)[y.1 - D + j]'(by rw [S.s_length hd_m]; exact idx_lt) := by
        simp only [hpy.2.2.2.2]
        exact List.getElem_append_left (by rw [S.s_length hd_m]; exact idx_lt)
      rw [S.s_getElem he_m (by have := hpy.2.2.2.1; omega), S.s_getElem hd_m idx_lt] at h1
      have hL1 : S.m - y.2 + (y.1 - D + j) = S.m - h - D + j := by have := hpy.2.2.2.1; omega
      have hL2 : S.m - y.1 + (y.1 - D + j) = S.m - D + j := by omega
      simpa [hL1, hL2] using h1.symm
    set j := (S.m - t) % p
    -- Find representative in [S.m - D, S.m) congruent to S.m - t mod p
    set r := S.m - D + (S.m - t + p - (S.m - D) % p) % p
    have hr_lo : S.m - D ≤ r := Nat.le_add_right _ _
    have hr_hi : r < S.m := by have := Nat.mod_lt (S.m - t + p - (S.m - D) % p) hp_pos; omega
    have hr_mod : r % p = (S.m - t) % p := by
      have ham : (S.m - D) % p < p := Nat.mod_lt _ hp_pos
      calc r % p = ((S.m - D) % p + (S.m - t + p - (S.m - D) % p) % p) % p := by simp [r, Nat.add_mod]
        _ = ((S.m - D) % p + (S.m - t + p - (S.m - D) % p)) % p := by simp [Nat.add_mod, Nat.mod_mod_of_dvd]
        _ = (S.m - t + p) % p := by congr 1; omega
        _ = (S.m - t) % p := Nat.add_mod_right _ _
    set rh := r - h
    have hrh_mod : rh % p = (S.m - h - t) % p := by
      have hr_ge_h : h ≤ r := by omega
      have h1 : r - h + h = r := by omega
      have h2 : (S.m - h - t) + h = S.m - t := by omega
      have : (rh + h) % p = ((S.m - h - t) + h) % p := by rw [show rh + h = r by omega, h2, hr_mod]
      exact Nat.ModEq.add_right_cancel' h this
    have hA : S.U[S.m - t]'(by unfold Setup.m at *; omega) = S.U[r]'(by unfold Setup.m at *; omega) :=
      S.uPerOn_getElem_eq_of_mod_eq hb_spec.2 (by omega) (by omega) (by omega) hr_hi hr_mod.symm
    have hB' : S.U[r]'(by unfold Setup.m at *; omega) = S.U[rh]'(by unfold Setup.m at *; omega) := by
      calc S.U[r]'(by unfold Setup.m at *; omega)
          = S.U[S.m - D + (r - (S.m - D))]'(by unfold Setup.m at *; omega) := by congr 1; omega
        _ = S.U[S.m - h - D + (r - (S.m - D))]'(by unfold Setup.m at *; omega) := hlast_eq (r - (S.m - D)) (by omega)
        _ = S.U[rh]'(by unfold Setup.m at *; omega) := by congr 1; omega
    have hC : S.U[rh]'(by unfold Setup.m at *; omega) = S.U[S.m - h - t]'(by unfold Setup.m at *; omega) :=
      S.uPerOn_getElem_eq_of_mod_eq hF_y (by omega) (by omega) (by omega) (by omega) hrh_mod
    exact hA.trans (hB'.trans hC)
  -- Cannot have g < y.1
  have hy1_le_g : y.1 ≤ g := by
    by_contra hgt
    push Not at hgt
    have hg1_le_y1 : g + 1 ≤ y.1 := by omega
    have hg1_le_m_h : h + g + 1 ≤ S.m := by
      have := (S.mem_dom_iff.mp hpy.2.2.1).2; have := hpy.2.2.2.1; omega
    -- From (2), U[m - (g+1)] = U[m - h - (g+1)]
    have heq_next : S.U[S.m - (g + 1)]'(by unfold Setup.m at *; omega) = S.U[S.m - h - (g + 1)]'(by unfold Setup.m at *; omega) := by
      have hd_m : y.1 ≤ S.m := le_of_lt (S.mem_dom_iff.mp hpy.2.1).2
      have he_m : y.2 ≤ S.m := le_of_lt (S.mem_dom_iff.mp hpy.2.2.1).2
      have idx_lt : y.1 - (g + 1) < y.1 := by omega
      have h1 : (S.s y.2)[y.1 - (g + 1)]'(by rw [S.s_length he_m]; have := hpy.2.2.2.1; omega) =
          (S.s y.1)[y.1 - (g + 1)]'(by rw [S.s_length hd_m]; exact idx_lt) := by
        simp only [hpy.2.2.2.2]
        exact List.getElem_append_left (by rw [S.s_length hd_m]; exact idx_lt)
      rw [S.s_getElem he_m (by have := hpy.2.2.2.1; omega), S.s_getElem hd_m idx_lt] at h1
      have hL1 : S.m - y.2 + (y.1 - (g + 1)) = S.m - h - (g + 1) := by have := hpy.2.2.2.1; omega
      have hL2 : S.m - y.1 + (y.1 - (g + 1)) = S.m - (g + 1) := by omega
      simpa [hL1, hL2] using h1.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt_b
    · -- g = b < F - h: contradicts maximality of b0
      have hg_eq : g = b := min_eq_left (le_of_lt hlt)
      have hb1_le_m : b + 1 ≤ S.m := by omega
      have hper_b1 : S.uPerOn p (S.m - (b + 1)) S.m := by
        refine ⟨hp_pos, le_rfl, fun i hl hr => ?_⟩
        by_cases hi : i = S.m - (b + 1)
        · subst hi
          have h1 : S.U[S.m - (b + 1) + p]'(by unfold Setup.m at *; omega) = S.U[S.m - h - (b + 1) + p]'(by unfold Setup.m at *; omega) := by
            have := hagree (b + 1 - p) (by omega) (by omega)
            have ha : S.m - (b + 1 - p) = S.m - (b + 1) + p := by omega
            have hb : S.m - h - (b + 1 - p) = S.m - h - (b + 1) + p := by omega
            simpa [ha, hb] using this
          have h2 : S.U[S.m - h - (b + 1) + p]'(by unfold Setup.m at *; omega) = S.U[S.m - h - (b + 1)]'(by unfold Setup.m at *; omega) :=
            hF_y.2.2 (S.m - h - (b + 1)) (by omega) (by omega)
          have heq_next' : S.U[S.m - h - (b + 1)]'(by unfold Setup.m at *; omega) = S.U[S.m - (b + 1)]'(by unfold Setup.m at *; omega) := by simpa [hg_eq] using heq_next.symm
          exact h1.trans (h2.trans heq_next')
        · exact hb_spec.2.2.2 i (by omega) hr
      have := S.le_b0 hb1_le_m hper_b1
      omega
    · -- g = F - h < b: contradicts maximality of leftExt
      have hg_eq : g = F - h := min_eq_right (le_of_lt hgt_b)
      have hF1_le_m : F + 1 ≤ S.m := by omega
      have hper_F1 : S.uPerOn p (S.m - (F + 1)) (S.m - h) := by
        refine ⟨hp_pos, by omega, fun i hl hr => ?_⟩
        by_cases hi : i = S.m - (F + 1)
        · subst hi
          have h1 : S.U[S.m - (F + 1) + p]'(by unfold Setup.m at *; omega) = S.U[S.m - (g + 1) + p]'(by unfold Setup.m at *; omega) := by
            have := hagree (g + 1 - p) (by omega) (by omega)
            have ha : S.m - (g + 1 - p) = S.m - (g + 1) + p := by omega
            have hb : S.m - h - (g + 1 - p) = S.m - (F + 1) + p := by omega
            simpa [ha, hb] using this.symm
          have h2 : S.U[S.m - (g + 1) + p]'(by unfold Setup.m at *; omega) = S.U[S.m - (g + 1)]'(by unfold Setup.m at *; omega) :=
            hb_spec.2.2.2 (S.m - (g + 1)) (by omega) (by omega)
          have h3 : S.U[S.m - (g + 1)]'(by unfold Setup.m at *; omega) = S.U[S.m - (F + 1)]'(by unfold Setup.m at *; omega) := by
            have : S.m - h - (g + 1) = S.m - (F + 1) := by omega
            simpa [this] using heq_next
          exact h1.trans (h2.trans h3)
        · exact hF_y.2.2 i (by omega) hr
      have := S.le_leftExt (p := p) (h := h) (F := F + 1) (by omega) hF1_le_m hper_F1
      rw [hF_eq y hy] at this; omega
  have hy1_le_b : y.1 ≤ b := le_trans hy1_le_g (min_le_left _ _)
  have hy2_le_F : y.2 ≤ F := by have := le_trans hy1_le_g (min_le_right _ _); have := hpy.2.2.2.1; omega
  refine ⟨hy1_le_b, hy2_le_F, fun hcol => ?_⟩
  by_contra hneither
  push Not at hneither
  have hlt_g : y.1 + 1 ≤ g := by omega
  have hce : S.c y.1 = S.c y.2 := by
    rw [S.c_eq_getElem hpy.2.1, S.c_eq_getElem hpy.2.2.1]
    have := hagree (y.1 + 1) (by omega) hlt_g
    have ha : S.m - (y.1 + 1) = S.m - y.1 - 1 := by omega
    have hb : S.m - h - (y.1 + 1) = S.m - y.2 - 1 := by have := hpy.2.2.2.1; omega
    simpa [ha, hb] using this
  exact hcol hce

/-- **Lemma 3 (color links)**: Each group `(B, k, j)` contains at most 5 color links. -/
theorem group_colorLinks_le {B k j : ℕ} (hB : 4 ≤ B) :
    (S.colorLinks.filter (inGroup B k j)).card ≤ 5 := by
  classical
  set L := S.colorLinks.filter (inGroup B k j)
  by_cases h1 : L.card ≤ 1
  · omega
  · have htwo_pair : ∃ x₁ ∈ L, ∃ x₂ ∈ L, x₁ ≠ x₂ := Finset.one_lt_card.mp (by omega)
    rcases htwo_pair with ⟨x₁, hx₁, x₂, hx₂, hne⟩
    have hsh_ne : x₁.2 - x₁.1 ≠ x₂.2 - x₂.1 := by
      intro heq
      have ⟨hd, he⟩ := S.colorLink_shift_unique (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1 heq
      exact hne (Prod.ext hd he)
    have hL_in : ∀ x ∈ L, inGroup B k j x ∧ x.1 ∈ S.dom ∧ x.2 ∈ S.dom ∧ x.1 < x.2 ∧
        S.s x.2 = S.s x.1 ++ S.s (x.2 - x.1) := by
      intro x hx
      have hc := (Finset.mem_filter.mp hx).1
      have hg := (Finset.mem_filter.mp hx).2
      have hp := S.mem_colorLinks_props hc
      exact ⟨hg, hp.1, hp.2.1, hp.2.2.1, S.colorLink_eq_2 hc⟩
    rcases S.group_common_ends hB L hL_in ⟨x₁, hx₁, x₂, hx₂, hsh_ne⟩ with
      ⟨hD_pos, _, _, _, hD_le_b, _, F, _, _, hprop⟩
    set b := S.b0 (S.pi (2 ^ k))
    set exc := L.filter (fun x => b = F - (x.2 - x.1))
    set endB := L.filter (fun x => x.1 = b)
    set endF := L.filter (fun x => x.2 = F)
    have hcov : L ⊆ exc ∪ (endB ∪ endF) := by
      intro x hx
      by_cases hexc : b = F - (x.2 - x.1)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hexc⟩)
      · have hcol := (S.mem_colorLinks_props (Finset.mem_filter.mp hx).1).2.2.2.2.1
        rcases (hprop x hx hexc).2.2 hcol with hb | hF
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hb⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hF⟩))
    have hexc_le : exc.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro y₁ hy₁ y₂ hy₂
      have h1' := (Finset.mem_filter.mp hy₁).2
      have h2' := (Finset.mem_filter.mp hy₂).2
      have hsh : y₁.2 - y₁.1 = y₂.2 - y₂.1 := by omega
      have ⟨hd, he⟩ := S.colorLink_shift_unique
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).1
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).1 hsh
      exact Prod.ext hd he
    have hendB_le : endB.card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) (S.colorLinks_endpoint_card_le_two b)
      intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
        Or.inl (Finset.mem_filter.mp hx).2⟩
    have hendF_le : endF.card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) (S.colorLinks_endpoint_card_le_two F)
      intro x hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
        Or.inr (Finset.mem_filter.mp hx).2⟩
    calc L.card ≤ (exc ∪ (endB ∪ endF)).card := Finset.card_le_card hcov
      _ ≤ exc.card + (endB ∪ endF).card := Finset.card_union_le _ _
      _ ≤ exc.card + (endB.card + endF.card) := by have := Finset.card_union_le endB endF; omega
      _ ≤ 1 + (2 + 2) := by omega

/-- **Lemma 3 (small-jump slot links)**: Each group `(B, k, j)` contains at most 2 slot links
    with `2 * π(e) ≤ B * π(d)`. -/
theorem group_smallJump_slotLinks_le {B k j : ℕ} (hB : 4 ≤ B) :
    (S.slotLinks.filter (fun x => inGroup B k j x ∧ 2 * S.pi x.2 ≤ B * S.pi x.1)).card ≤ 2 := by
  classical
  set L := S.slotLinks.filter (fun x => inGroup B k j x ∧ 2 * S.pi x.2 ≤ B * S.pi x.1)
  by_cases h1 : L.card ≤ 1
  · omega
  · rcases Finset.one_lt_card.mp (by omega : 1 < L.card) with ⟨x₁, hx₁, x₂, hx₂, hne⟩
    have hsh_ne : x₁.2 - x₁.1 ≠ x₂.2 - x₂.1 := by
      intro heq
      have ⟨hd, he⟩ := S.move_shift_unique
        (S.slotLink_isMove (Finset.mem_filter.mp hx₁).1)
        (S.slotLink_isMove (Finset.mem_filter.mp hx₂).1) heq
      exact hne (Prod.ext hd he)
    have hL_in : ∀ x ∈ L, inGroup B k j x ∧ x.1 ∈ S.dom ∧ x.2 ∈ S.dom ∧ x.1 < x.2 ∧
        S.s x.2 = S.s x.1 ++ S.s (x.2 - x.1) := by
      intro x hx
      have hsm := (Finset.mem_filter.mp hx).1
      have hg := (Finset.mem_filter.mp hx).2.1
      have hm := S.slotLink_isMove hsm
      exact ⟨hg, hm.2.1.1, hm.2.2.1.1, hm.1, S.move_eq_2 hm⟩
    rcases S.group_common_ends hB L hL_in ⟨x₁, hx₁, x₂, hx₂, hsh_ne⟩ with
      ⟨hD_pos, hDm, hBp_lt, h4p_lt, hD_le_b, hsb_per, F, _, _, hprop⟩
    set D := 2 ^ k
    set p := S.pi D
    set b := S.b0 p
    have hp_pos : 0 < p := S.pi_pos D
    set exc := L.filter (fun x => b = F - (x.2 - x.1))
    set nonexc := L.filter (fun x => b ≠ F - (x.2 - x.1))
    have hexc_le : exc.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro y₁ hy₁ y₂ hy₂
      have h1' := (Finset.mem_filter.mp hy₁).2
      have h2' := (Finset.mem_filter.mp hy₂).2
      have hsh : y₁.2 - y₁.1 = y₂.2 - y₂.1 := by omega
      have ⟨hd, he⟩ := S.move_shift_unique
        (S.slotLink_isMove (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).1)
        (S.slotLink_isMove (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).1) hsh
      exact Prod.ext hd he
    -- Every nonexceptional link produces a move of shift p inside [d, e]
    have hmove : ∀ x ∈ nonexc, ∃ u, x.1 ≤ u ∧ u + p ≤ x.2 ∧ S.isMove u (u + p) ∧ S.runId (S.slot u) = S.runId (S.slot x.1) := by
      intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      have hne_b := (Finset.mem_filter.mp hx).2
      have hsm := (Finset.mem_filter.mp hxL).1
      have hg := (Finset.mem_filter.mp hxL).2.1
      have hjump := (Finset.mem_filter.mp hxL).2.2
      have hm := S.slotLink_isMove hsm
      set d := x.1; set e := x.2; set h := e - d
      have hd_dom : d ∈ S.dom := hm.2.1.1
      have he_dom : e ∈ S.dom := hm.2.2.1.1
      have hd_m : d ≤ S.m := le_of_lt (S.mem_dom_iff.mp hd_dom).2
      have he_m : e ≤ S.m := le_of_lt (S.mem_dom_iff.mp he_dom).2
      have hde : d < e := hm.1
      have hDd : D ≤ d := hg.1
      have hd_le_b : d ≤ b := (hprop x hxL hne_b).1
      have hbm : b ≤ S.m := (S.b0_spec hp_pos).1
      have hsd_per_p : HasPeriod (S.s d) p :=
        hasPeriod_suffix_of_hasPeriod (S.s_suffix_of_le hd_le_b hbm) hsb_per
      have hpid_eq : S.pi d = p :=
        le_antisymm (S.pi_le_of_hasPeriod (by omega) hd_m hsd_per_p)
          (S.pi_mono hD_pos hDd hd_m)
      set q := S.pi e
      have h2q_lt_D : 2 * q < D := by rw [hpid_eq] at hjump; omega
      have hse_per_q : HasPeriod (S.s e) q := S.pi_hasPeriod (by omega) he_m
      have hsD_per_q : HasPeriod (S.s D) q :=
        hasPeriod_suffix_of_hasPeriod (S.s_suffix_of_le (by omega) he_m) hse_per_q
      have hp_dvd_q : p ∣ q :=
        S.pi_dvd_of_hasPeriod hD_pos hDm hsD_per_q (by omega)
      have hq_le_D : q ≤ D := by omega
      have hq_le_e : q ≤ e := by omega
      have hdrop_eq : (S.s e).drop ((S.s e).length - q) = S.s q := by
        rw [S.s_length he_m]
        unfold Setup.s
        rw [List.drop_drop]
        congr 1; omega
      have hsq_per_p : HasPeriod (S.s q) p :=
        hasPeriod_suffix_of_hasPeriod (S.s_suffix_of_le hq_le_D hDm) (S.pi_hasPeriod hD_pos hDm)
      have hse_per_p : HasPeriod (S.s e) p :=
        hasPeriod_of_suffix_period hse_per_q (by rwa [hdrop_eq]) (by rw [S.s_length he_m]; exact hq_le_e) hp_dvd_q
      -- Period h from border s_d of s_e
      have hse_eq2 : S.s e = S.s d ++ S.s h := S.move_eq_2 hm
      have hse_per_h : HasPeriod (S.s e) h := by
        have hsplit : S.s e = (S.s e).take h ++ S.s d := by
          have hd_drop : (S.s e).drop h = S.s d := by
            unfold Setup.s; rw [List.drop_drop]; congr 1; omega
          simpa [hd_drop] using (List.take_append_drop h (S.s e)).symm
        have hpref : S.s d <+: S.s e := ⟨S.s h, hse_eq2.symm⟩
        have htlen : 0 < ((S.s e).take h).length := by rw [List.length_take, S.s_length he_m]; omega
        have := HasPeriod_of_append_prefix hsplit htlen hpref
        rwa [List.length_take, S.s_length he_m, min_eq_left (by omega)] at this
      have hgcd_per : HasPeriod (S.s D) (Nat.gcd p h) :=
        hasPeriod_suffix_of_hasPeriod (S.s_suffix_of_le (by omega) he_m)
          (HasPeriod_gcd hse_per_p hse_per_h (by rw [S.s_length he_m]; omega))
      have hp_dvd_h : p ∣ h := by
        have hle := S.pi_le_of_hasPeriod hD_pos hDm hgcd_per
        have hge : Nat.gcd p h ≤ p := Nat.gcd_le_left h hp_pos
        have heq : Nat.gcd p h = p := le_antisymm hge hle
        rw [← heq]; exact Nat.gcd_dvd_right p h
      rcases hp_dvd_h with ⟨K, hK_eq⟩
      have hK_pos : 1 ≤ K := by
        by_contra hc; push Not at hc; interval_cases K; simp at hK_eq; omega
      have hK_mul : K * p = h := by rw [mul_comm, ← hK_eq]
      -- Define P = (s_e.drop d).take p
      set P := ((S.s e).drop d).take p
      have hP_len : P.length = p := by
        have hp_le_h : p ≤ h := by rw [← hK_mul]; exact Nat.le_mul_of_pos_left p hK_pos
        simp only [P, List.length_take, List.length_drop, S.s_length he_m]; omega
      have hs_take : ∀ i, i ≤ K → S.s (d + i * p) = (S.s e).take (d + i * p) := by
        intro i hi
        have hlen_i : d + i * p ≤ e := by have := Nat.mul_le_mul_right p hi; omega
        apply List.ext_getElem
        · simp [S.s_length (show d + i * p ≤ S.m by omega), List.length_take, S.s_length he_m, hlen_i]
        · intro t h1 h2
          rw [S.s_length (by omega)] at h1
          rw [List.getElem_take, S.s_getElem (by omega) h1, S.s_getElem he_m (by omega)]
          have hdiff : S.m - (d + i * p) + t = S.m - e + (t + (K - i) * p) := by
            have := Nat.mul_sub_right_distrib K i p; omega
          have := HasPeriod_getElem_add_mul hse_per_p (K - i) t (by rw [S.s_length he_m]; have := Nat.mul_sub_right_distrib K i p; omega)
          rw [S.s_getElem he_m (by have := Nat.mul_sub_right_distrib K i p; omega), S.s_getElem he_m (by omega)] at this
          simpa [hdiff] using this
      have hs_pow : ∀ i, i ≤ K → S.s (d + i * p) = S.s d ++ listPow P i := by
        intro i
        induction i with
        | zero =>
          intro _
          simp [listPow]
        | succ i ih =>
          intro hi
          have hstep : (S.s e).take (d + (i + 1) * p) = (S.s e).take (d + i * p) ++ P := by
            have h1 : d + (i + 1) * p = (d + i * p) + p := by ring
            have hlen_i : d + i * p ≤ e := by have := Nat.mul_le_mul_right p (Nat.le_of_succ_le hi); omega
            have hlen_i1 : d + (i + 1) * p ≤ e := by have := Nat.mul_le_mul_right p hi; omega
            rw [h1]
            apply List.ext_getElem
            · simp [List.length_take, List.length_append, hP_len, S.s_length he_m, hlen_i, hlen_i1]; omega
            · intro t ht1 ht2
              simp only [List.length_take, S.s_length he_m] at ht1
              rw [List.getElem_take]
              by_cases ht : t < d + i * p
              · rw [List.getElem_append_left (by simp [List.length_take, S.s_length he_m, hlen_i]; exact ht), List.getElem_take]
              · rw [List.getElem_append_right (by simp [List.length_take, S.s_length he_m, hlen_i]; omega)]
                simp only [P, List.getElem_take, List.getElem_drop, List.length_take, S.s_length he_m, min_eq_left hlen_i]
                have hidx : t - (d + i * p) < p := by omega
                have ht_eq : t = d + (t - (d + i * p)) + i * p := by omega
                have := HasPeriod_getElem_add_mul hse_per_p i (d + (t - (d + i * p))) (by rw [S.s_length he_m]; have := Nat.mul_le_mul_right p hi; omega)
                simpa [← ht_eq] using this
          rw [hs_take (i + 1) hi, hstep, ← hs_take i (Nat.le_of_succ_le hi), ih (Nat.le_of_succ_le hi), listPow, List.append_assoc]
      have hk_pow : ∀ i, i ≤ K → S.k (d + i * p) = prepend (S.s d) (prepend (listPow P i) S.X) := by
        intro i hi; simp [Setup.k, hs_pow i hi, prepend_append]
      have hdom_i : ∀ i, i ≤ K → d + i * p ∈ S.dom := by
        intro i hi
        have hlen_i : d + i * p ≤ e := by have := Nat.mul_le_mul_right p hi; omega
        exact S.mem_dom_iff.mpr ⟨by have := (S.mem_dom_iff.mp hd_dom).1; omega, by have := (S.mem_dom_iff.mp he_dom).2; omega⟩
      have hslot_run : ∀ i, i ≤ K → S.runId (S.slot (d + i * p)) = S.runId (S.slot d) := by
        intro i hi
        have h0 : S.k d = prepend (S.s d) (prepend (listPow P 0) S.X) := by simpa using hk_pow 0 (Nat.zero_le K)
        have hK : S.k e = prepend (S.s d) (prepend (listPow P K) S.X) := by
          have := hk_pow K le_rfl; rwa [show d + K * p = e by omega] at this
        have hmid : (S.k d ≤ S.k (d + i * p) ∧ S.k (d + i * p) ≤ S.k e) ∨
                    (S.k e ≤ S.k (d + i * p) ∧ S.k (d + i * p) ≤ S.k d) := by
          rcases le_total S.X (prepend P S.X) with hle | hge
          · left; constructor
            · rw [h0, hk_pow i hi]; exact (prepend_le_prepend_iff _ _ _).mpr (prepend_listPow_mono_le P S.X hle (Nat.zero_le i))
            · rw [hk_pow i hi, hK]; exact (prepend_le_prepend_iff _ _ _).mpr (prepend_listPow_mono_le P S.X hle hi)
          · right; constructor
            · rw [hK, hk_pow i hi]; exact (prepend_le_prepend_iff _ _ _).mpr (prepend_listPow_mono_ge P S.X hge hi)
            · rw [hk_pow i hi, h0]; exact (prepend_le_prepend_iff _ _ _).mpr (prepend_listPow_mono_ge P S.X hge (Nat.zero_le i))
        rcases hmid with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have h1 := S.runId_mono (S.slot_mono hd_dom (hdom_i i hi) ha)
          have h2 := S.runId_mono (S.slot_mono (hdom_i i hi) he_dom hb)
          have hrun_de : S.runId (S.slot d) = S.runId (S.slot e) := hm.2.2.2.1
          omega
        · have h1 := S.runId_mono (S.slot_mono he_dom (hdom_i i hi) ha)
          have h2 := S.runId_mono (S.slot_mono (hdom_i i hi) hd_dom hb)
          have hrun_de : S.runId (S.slot d) = S.runId (S.slot e) := hm.2.2.2.1
          omega
      have hmismatch_i : ∀ i, i ≤ K → S.isMismatch (d + i * p) := by
        intro i hi
        by_cases hlast : i = K
        · rw [hlast, show d + K * p = e by omega]; exact hm.2.2.1
        · have hi_lt : i < K := lt_of_le_of_ne hi hlast
          refine ⟨hdom_i i hi, ?_⟩
          have hci : S.c (d + i * p) = S.c d := by
            have h1 := S.c_eq_s_getElem (hdom_i i hi) he_dom (by have := Nat.mul_lt_mul_of_pos_right hi_lt hp_pos; omega)
            have h2 := S.c_eq_s_getElem hd_dom he_dom hde
            rw [h1, h2]
            apply HasPeriod_getElem_eq_of_mod_eq hse_per_p
            have hKi_le : 1 ≤ K - i := by omega
            have ha1 : e - (d + i * p) - 1 = (K - i - 1) * p + (p - 1) := by
              have h1 : (K - i) * p = K * p - i * p := Nat.sub_mul K i p
              have h2 : (K - i - 1) * p = (K - i) * p - p := by simpa using Nat.sub_mul (K - i) 1 p
              have h3 : p ≤ (K - i) * p := Nat.le_mul_of_pos_left p hKi_le
              have h4 : e - (d + i * p) = (K - i) * p := by omega
              omega
            have ha2 : e - d - 1 = (K - 1) * p + (p - 1) := by
              have h2 : (K - 1) * p = K * p - p := by simpa using Nat.sub_mul K 1 p
              have h3 : p ≤ K * p := Nat.le_mul_of_pos_left p (by omega)
              omega
            rw [ha1, ha2, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right]
          have hcol_eq : S.oldCol (S.slot (d + i * p)) = S.oldCol (S.slot d) :=
            S.oldCol_eq_of_runId_eq (hslot_run i hi)
          rw [hci, hcol_eq]; exact hm.2.1.2
      have hex_step : ∃ i < K, S.slot (d + i * p) ≠ S.slot (d + (i + 1) * p) := by
        by_contra hall
        push Not at hall
        have hconst : ∀ i, i ≤ K → S.slot (d + i * p) = S.slot d := by
          intro i; induction i with
          | zero => intro _; simp
          | succ i ih => intro hi; exact (hall i (by omega)).symm.trans (ih (by omega))
        have := hconst K le_rfl
        rw [show d + K * p = e by omega] at this
        exact hm.2.2.2.2 this.symm
      rcases hex_step with ⟨i, hi_lt, hslot_ne⟩
      refine ⟨d + i * p, Nat.le_add_right d (i * p), ?_, ?_, hslot_run i (le_of_lt hi_lt)⟩
      · have hmul : (i + 1) * p ≤ K * p := Nat.mul_le_mul_right p (show i + 1 ≤ K by omega)
        have hring : (i + 1) * p = i * p + p := by ring
        omega
      have heq_next : d + i * p + p = d + (i + 1) * p := by ring
      rw [heq_next]
      refine ⟨by omega, hmismatch_i i (le_of_lt hi_lt), hmismatch_i (i + 1) (by omega), ?_, hslot_ne⟩
      rw [hslot_run i (le_of_lt hi_lt), hslot_run (i + 1) (by omega)]
    have hnonexc_le : nonexc.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro y₁ hy₁ y₂ hy₂
      by_contra hne_y
      rcases hmove y₁ hy₁ with ⟨u₁, h1l, h1r, hm₁, hr₁⟩
      rcases hmove y₂ hy₂ with ⟨u₂, h2l, h2r, hm₂, hr₂⟩
      have ⟨hu_eq, _⟩ := S.move_shift_unique hm₁ hm₂ (by omega)
      subst hu_eq
      have hR1 := S.mem_slotLinks_run (Finset.mem_filter.mp (Finset.mem_filter.mp hy₁).1).1
      have hR2 := S.mem_slotLinks_run (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂).1).1
      have hrun_eq : S.runId (S.slot y₁.1) = S.runId (S.slot y₂.1) := hr₁.symm.trans hr₂
      have hdisj := S.slotLink_disjoint_interiors hR1.2 (hrun_eq ▸ hR2.2) hne_y
      omega
    have hcov : L ⊆ exc ∪ nonexc := by
      intro x hx
      by_cases h : b = F - (x.2 - x.1)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    calc L.card ≤ (exc ∪ nonexc).card := Finset.card_le_card hcov
      _ ≤ exc.card + nonexc.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := by omega


/-! ### Consequences (3): global bounds on short color links and active slots -/

private lemma adjPairs_growth_pow_le {B : ℕ} (f : ℕ → ℕ) (hmono : ∀ x y, x ≤ y → f x ≤ f y)
    {M : ℕ} : ∀ (x₀ : ℕ) (xs : List ℕ), (x₀ :: xs).Pairwise (· < ·) →
      (∀ x ∈ x₀ :: xs, f x ≤ M) →
      B ^ ((adjPairs (x₀ :: xs)).filter (fun p => decide (B * f p.1 ≤ f p.2))).length * f x₀ ≤ M
  | x₀, [], _, hM => by simpa [adjPairs] using hM x₀ (by simp)
  | x₀, x₁ :: ys, hpw, hM => by
    rw [List.pairwise_cons] at hpw
    have hM1 : ∀ x ∈ x₁ :: ys, f x ≤ M := fun x hx => hM x (List.mem_cons_of_mem _ hx)
    have ih := adjPairs_growth_pow_le (B := B) f hmono x₁ ys hpw.2 hM1
    have hx01 : x₀ < x₁ := hpw.1 x₁ List.mem_cons_self
    simp only [adjPairs, List.filter_cons]
    by_cases hstep : B * f x₀ ≤ f x₁
    · simp only [hstep, decide_true, List.length_cons, pow_succ]
      calc B ^ _ * B * f x₀ = B ^ _ * (B * f x₀) := by ring
        _ ≤ B ^ _ * f x₁ := Nat.mul_le_mul_left _ hstep
        _ ≤ M := ih
    · simp only [hstep, decide_false]
      exact le_trans (Nat.mul_le_mul_left _ (hmono x₀ x₁ (le_of_lt hx01))) ih

private lemma adjPairs_growth_card_le {B K : ℕ} (hB : 2 ≤ B) (f : ℕ → ℕ)
    (hmono : ∀ x y, x ≤ y → f x ≤ f y)
    (l : List ℕ) (hpw : l.Pairwise (· < ·))
    (hbound : ∀ x ∈ l, 1 ≤ f x ∧ f x < B ^ K) :
    ((adjPairs l).toFinset.filter (fun p => B * f p.1 ≤ f p.2)).card ≤ K := by
  cases l with
  | nil => simp [adjPairs]
  | cons x₀ xs =>
    have hnd : (x₀ :: xs).Nodup := hpw.imp (fun h => ne_of_lt h)
    have hcard_le : ((adjPairs (x₀ :: xs)).toFinset.filter (fun p => B * f p.1 ≤ f p.2)).card ≤
        ((adjPairs (x₀ :: xs)).filter (fun p => decide (B * f p.1 ≤ f p.2))).length := by
      have hsub : (adjPairs (x₀ :: xs)).toFinset.filter (fun p => B * f p.1 ≤ f p.2) =
          ((adjPairs (x₀ :: xs)).filter (fun p => decide (B * f p.1 ≤ f p.2))).toFinset := by
        ext q; simp [List.mem_filter]
      rw [hsub]; exact List.toFinset_card_le _
    have hM : ∀ x ∈ x₀ :: xs, f x ≤ B ^ K - 1 := fun x hx => by
      have := (hbound x hx).2; omega
    have hpow := adjPairs_growth_pow_le (B := B) f hmono x₀ xs hpw hM
    have h1 : 1 ≤ f x₀ := (hbound x₀ List.mem_cons_self).1
    have hlt : B ^ ((adjPairs (x₀ :: xs)).filter (fun p => decide (B * f p.1 ≤ f p.2))).length < B ^ K := by
      have hBK : 0 < B ^ K := by positivity
      have hmul : B ^ ((adjPairs (x₀ :: xs)).filter (fun p => decide (B * f p.1 ≤ f p.2))).length * 1 ≤
          B ^ ((adjPairs (x₀ :: xs)).filter (fun p => decide (B * f p.1 ≤ f p.2))).length * f x₀ :=
        Nat.mul_le_mul_left _ h1
      omega
    have hlen_lt : ((adjPairs (x₀ :: xs)).filter (fun p => decide (B * f p.1 ≤ f p.2))).length < K := by
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_right (by omega : 1 ≤ B) hge; omega
    omega

/-- Consequence (3a): total number of short color links is at most `5 * G`. -/
theorem short_colorLinks_le {B : ℕ} (hB : 4 ≤ B) :
    (S.colorLinks.filter (isShortLink B)).card ≤ 5 * (8 * B ^ 2 * (1 + Nat.log 2 S.n)) := by
  have hcov : S.colorLinks.filter (isShortLink B) ⊆
      (groupSet B S.n).biUnion (fun kj => S.colorLinks.filter (fun p => inGroup B kj.1 kj.2 p)) := by
    intro p hp
    have hc := (Finset.mem_filter.mp hp).1
    have hs := (Finset.mem_filter.mp hp).2
    have hpr := S.mem_colorLinks_props hc
    have h1 : 1 ≤ p.1 := (S.mem_dom_iff.mp hpr.1).1
    have h3 : p.2 < S.n := S.dom_lt_n hpr.2.1
    rcases mem_groupSet_of_short (by omega) h1 hpr.2.2.1 h3 hs with ⟨kj, hkj, hg⟩
    exact Finset.mem_biUnion.mpr ⟨kj, hkj, Finset.mem_filter.mpr ⟨hc, hg⟩⟩
  calc (S.colorLinks.filter (isShortLink B)).card
      ≤ ((groupSet B S.n).biUnion (fun kj => S.colorLinks.filter (fun p => inGroup B kj.1 kj.2 p))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ kj ∈ groupSet B S.n, (S.colorLinks.filter (fun p => inGroup B kj.1 kj.2 p)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _kj ∈ groupSet B S.n, 5 :=
        Finset.sum_le_sum fun kj _ => S.group_colorLinks_le (k := kj.1) (j := kj.2) hB
    _ = (groupSet B S.n).card * 5 := by simp
    _ = 5 * (8 * B ^ 2 * (1 + Nat.log 2 S.n)) := by rw [groupSet_card, mul_comm]

/-- Consequence (3b): number of active slots is at most `r * (1 + 3 * L) + 2 * G`. -/
theorem activeSlots_le {B : ℕ} (hB : 4 ≤ B) :
    S.activeSlots.card ≤ S.r * (1 + 3 * (1 + Nat.log B S.n)) + 2 * (8 * B ^ 2 * (1 + Nat.log 2 S.n)) := by
  set L := 1 + Nat.log B S.n
  have hn_lt : S.n < B ^ L := by simpa [L, add_comm] using Nat.lt_pow_succ_log_self (by omega : 1 < B) S.n
  set longSL := S.slotLinks.filter (isLongLink B)
  set bigJumpSL := S.slotLinks.filter (fun p => isShortLink B p ∧ B * S.pi p.1 < 2 * S.pi p.2)
  set smallJumpSL := S.slotLinks.filter (fun p => isShortLink B p ∧ 2 * S.pi p.2 ≤ B * S.pi p.1)
  have hcov : S.slotLinks ⊆ longSL ∪ bigJumpSL ∪ smallJumpSL := by
    intro p hp
    by_cases hL : isLongLink B p
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hL⟩))
    · have hS : isShortLink B p := by unfold isLongLink at hL; unfold isShortLink; omega
      by_cases hJ : B * S.pi p.1 < 2 * S.pi p.2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hS, hJ⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hS, by omega⟩)
  -- Long slot links: ≤ L per run
  have hlong_run : ∀ R, ((S.runSlotLinks R).filter (isLongLink B)).card ≤ L := by
    intro R
    have hsub : (S.runSlotLinks R).filter (isLongLink B) ⊆
        (adjPairs (S.repList R)).toFinset.filter (fun p => B * p.1 ≤ p.2) := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, by have := (Finset.mem_filter.mp hp).2; unfold isLongLink at this; nlinarith⟩
    calc ((S.runSlotLinks R).filter (isLongLink B)).card
        ≤ ((adjPairs (S.repList R)).toFinset.filter (fun p => B * p.1 ≤ p.2)).card := Finset.card_le_card hsub
      _ ≤ L := adjPairs_growth_card_le (by omega) id (fun _ _ h => h) (S.repList R) (S.repList_pairwise_lt R) (by
          intro x hx
          rcases S.mem_repList_iff.mp hx with ⟨l, hl, rfl⟩
          have hd := (S.minMismatch_spec (Finset.mem_filter.mp hl).1).1.1
          exact ⟨(S.mem_dom_iff.mp hd).1, lt_trans (S.dom_lt_n hd) hn_lt⟩)
  have hlong_le : longSL.card ≤ S.r * L := by
    have hsub : longSL ⊆ (Finset.range S.r).biUnion (fun R => (S.runSlotLinks R).filter (isLongLink B)) := by
      intro p hp
      have hR := S.mem_slotLinks_run (Finset.mem_filter.mp hp).1
      exact Finset.mem_biUnion.mpr ⟨S.runId (S.slot p.1), Finset.mem_range.mpr hR.1,
        Finset.mem_filter.mpr ⟨hR.2, (Finset.mem_filter.mp hp).2⟩⟩
    calc longSL.card
        ≤ ∑ R ∈ Finset.range S.r, ((S.runSlotLinks R).filter (isLongLink B)).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ ≤ ∑ _R ∈ Finset.range S.r, L := Finset.sum_le_sum fun R _ => hlong_run R
      _ = S.r * L := by simp
  -- Big-jump slot links: B * π(d) < 2 * π(e) and 4 ≤ B implies B * π(d)^2 ≤ π(e)^2, so ≤ 2 * L per run
  have hbig_run : ∀ R, ((S.runSlotLinks R).filter (fun p => isShortLink B p ∧ B * S.pi p.1 < 2 * S.pi p.2)).card ≤ 2 * L := by
    intro R
    have hsub : (S.runSlotLinks R).filter (fun p => isShortLink B p ∧ B * S.pi p.1 < 2 * S.pi p.2) ⊆
        (adjPairs (S.repList R)).toFinset.filter (fun p => B * (S.pi p.1) ^ 2 ≤ (S.pi p.2) ^ 2) := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, ?_⟩
      have hJ : B * S.pi p.1 < 2 * S.pi p.2 := (Finset.mem_filter.mp hp).2.2
      have hsq : B * B * (S.pi p.1) ^ 2 ≤ 4 * (S.pi p.2) ^ 2 := by nlinarith [Nat.pow_le_pow_left (le_of_lt hJ) 2]
      nlinarith
    -- Restrict repList elements to S.dom where 1 ≤ pi x ≤ x < n
    have hrep_ok : ∀ x ∈ S.repList R, 1 ≤ (S.pi x) ^ 2 ∧ (S.pi x) ^ 2 < B ^ (2 * L) := by
      intro x hx
      rcases S.mem_repList_iff.mp hx with ⟨l, hl, rfl⟩
      have hd := (S.minMismatch_spec (Finset.mem_filter.mp hl).1).1.1
      have hx1 : 1 ≤ S.minMismatch l := (S.mem_dom_iff.mp hd).1
      have hxm : S.minMismatch l ≤ S.m := le_of_lt (S.mem_dom_iff.mp hd).2
      have hpi1 : 1 ≤ S.pi (S.minMismatch l) := S.pi_pos _
      have hpix : S.pi (S.minMismatch l) ≤ S.minMismatch l := S.pi_le hx1 hxm
      have hxn : S.minMismatch l < S.n := S.dom_lt_n hd
      refine ⟨by nlinarith, ?_⟩
      calc (S.pi (S.minMismatch l)) ^ 2 ≤ (S.minMismatch l) ^ 2 := by nlinarith
        _ < S.n ^ 2 := by nlinarith
        _ < (B ^ L) ^ 2 := by nlinarith
        _ = B ^ (2 * L) := by rw [← pow_mul, mul_comm]
    -- Use monotonicity on elements in dom directly via a local check
    have hcard_le : ((adjPairs (S.repList R)).toFinset.filter (fun p => B * (S.pi p.1) ^ 2 ≤ (S.pi p.2) ^ 2)).card ≤ 2 * L := by
      have hdom_all : ∀ x ∈ S.repList R, 1 ≤ x ∧ x ≤ S.m := by
        intro x hx
        rcases S.mem_repList_iff.mp hx with ⟨l, hl, rfl⟩
        have hd := (S.minMismatch_spec (Finset.mem_filter.mp hl).1).1.1
        exact ⟨(S.mem_dom_iff.mp hd).1, le_of_lt (S.mem_dom_iff.mp hd).2⟩
      let f : ℕ → ℕ := fun x => (S.pi (min x S.m)) ^ 2
      have hf_eq : ∀ x ∈ S.repList R, f x = (S.pi x) ^ 2 := fun x hx => by
        simp [f, min_eq_left (hdom_all x hx).2]
      have hf_mono : ∀ x y, x ≤ y → f x ≤ f y := by
        intro x y hxy
        have hmin_le : min x S.m ≤ min y S.m := min_le_min_right S.m hxy
        by_cases hx0 : min x S.m = 0
        · have : S.pi 0 = 1 := by simp [pi]
          change (S.pi (min x S.m)) ^ 2 ≤ (S.pi (min y S.m)) ^ 2
          rw [hx0, this]
          exact Nat.pow_le_pow_left (S.pi_pos _) 2
        · have hle := S.pi_mono (by omega) hmin_le (min_le_right y S.m)
          exact Nat.pow_le_pow_left hle 2
      have hsub2 : (adjPairs (S.repList R)).toFinset.filter (fun p => B * (S.pi p.1) ^ 2 ≤ (S.pi p.2) ^ 2) ⊆
          (adjPairs (S.repList R)).toFinset.filter (fun p => B * f p.1 ≤ f p.2) := by
        intro p hp
        have hmem := (Finset.mem_filter.mp hp).1
        have h1 := mem_adjPairs_mem_left (List.mem_toFinset.mp hmem)
        have h2 := mem_adjPairs_mem_right (List.mem_toFinset.mp hmem)
        exact Finset.mem_filter.mpr ⟨hmem, by rw [hf_eq p.1 h1, hf_eq p.2 h2]; exact (Finset.mem_filter.mp hp).2⟩
      exact le_trans (Finset.card_le_card hsub2)
        (adjPairs_growth_card_le (by omega) f hf_mono (S.repList R) (S.repList_pairwise_lt R)
          (fun x hx => by rw [hf_eq x hx]; exact hrep_ok x hx))
    exact le_trans (Finset.card_le_card hsub) hcard_le
  have hbig_le : bigJumpSL.card ≤ S.r * (2 * L) := by
    have hsub : bigJumpSL ⊆ (Finset.range S.r).biUnion (fun R => (S.runSlotLinks R).filter (fun p => isShortLink B p ∧ B * S.pi p.1 < 2 * S.pi p.2)) := by
      intro p hp
      have hR := S.mem_slotLinks_run (Finset.mem_filter.mp hp).1
      exact Finset.mem_biUnion.mpr ⟨S.runId (S.slot p.1), Finset.mem_range.mpr hR.1,
        Finset.mem_filter.mpr ⟨hR.2, (Finset.mem_filter.mp hp).2⟩⟩
    calc bigJumpSL.card
        ≤ ∑ R ∈ Finset.range S.r, ((S.runSlotLinks R).filter (fun p => isShortLink B p ∧ B * S.pi p.1 < 2 * S.pi p.2)).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ ≤ ∑ _R ∈ Finset.range S.r, (2 * L) := Finset.sum_le_sum fun R _ => hbig_run R
      _ = S.r * (2 * L) := by simp
  -- Small-jump short slot links: ≤ 2 per group
  have hsmall_le : smallJumpSL.card ≤ 2 * (8 * B ^ 2 * (1 + Nat.log 2 S.n)) := by
    have hsub : smallJumpSL ⊆ (groupSet B S.n).biUnion (fun kj => S.slotLinks.filter (fun p => inGroup B kj.1 kj.2 p ∧ 2 * S.pi p.2 ≤ B * S.pi p.1)) := by
      intro p hp
      have hsm := (Finset.mem_filter.mp hp).1
      have hs := (Finset.mem_filter.mp hp).2.1
      have hjump := (Finset.mem_filter.mp hp).2.2
      have hm := S.slotLink_isMove hsm
      have h1 : 1 ≤ p.1 := (S.mem_dom_iff.mp hm.2.1.1).1
      have h3 : p.2 < S.n := S.dom_lt_n hm.2.2.1.1
      rcases mem_groupSet_of_short (by omega) h1 hm.1 h3 hs with ⟨kj, hkj, hg⟩
      exact Finset.mem_biUnion.mpr ⟨kj, hkj, Finset.mem_filter.mpr ⟨hsm, hg, hjump⟩⟩
    calc smallJumpSL.card
        ≤ ∑ kj ∈ groupSet B S.n, (S.slotLinks.filter (fun p => inGroup B kj.1 kj.2 p ∧ 2 * S.pi p.2 ≤ B * S.pi p.1)).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ ≤ ∑ _kj ∈ groupSet B S.n, 2 := Finset.sum_le_sum fun kj _ => S.group_smallJump_slotLinks_le (k := kj.1) (j := kj.2) hB
      _ = (groupSet B S.n).card * 2 := by simp
      _ = 2 * (8 * B ^ 2 * (1 + Nat.log 2 S.n)) := by rw [groupSet_card, mul_comm]
  have hsl_card : S.slotLinks.card ≤ longSL.card + bigJumpSL.card + smallJumpSL.card := by
    calc S.slotLinks.card ≤ (longSL ∪ bigJumpSL ∪ smallJumpSL).card := Finset.card_le_card hcov
      _ ≤ (longSL ∪ bigJumpSL).card + smallJumpSL.card := Finset.card_union_le _ _
      _ ≤ longSL.card + bigJumpSL.card + smallJumpSL.card := by have := Finset.card_union_le longSL bigJumpSL; omega
  have hc1 := S.counting_1_prime
  have hring : S.r + S.r * L + S.r * (2 * L) = S.r * (1 + 3 * L) := by ring
  omega

end Setup
end BWTEditBound
