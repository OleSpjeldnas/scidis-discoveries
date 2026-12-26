import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

namespace BWTEditBound

section FinitePeriods

variable {α : Type*}

/-- `p` is a period of the finite word `w`. -/
def HasPeriod (w : List α) (p : ℕ) : Prop :=
  0 < p ∧ ∀ i (h : i + p < w.length), w[i + p] = w[i]

lemma HasPeriod_of_le_length {w : List α} {p : ℕ} (hp : 0 < p) (hle : w.length ≤ p) :
    HasPeriod w p :=
  ⟨hp, fun _ h => by omega⟩

lemma HasPeriod_self {w : List α} (hw : 0 < w.length) : HasPeriod w w.length :=
  HasPeriod_of_le_length hw le_rfl

lemma HasPeriod_prefix {w₁ w₂ : List α} {p : ℕ} (hpref : w₁ <+: w₂) (hp : HasPeriod w₂ p) :
    HasPeriod w₁ p := by
  rcases hpref with ⟨t, rfl⟩
  refine ⟨hp.1, fun i hi => ?_⟩
  have h1 : i + p < (w₁ ++ t).length := by simp at hi ⊢; omega
  have h2 : i < w₁.length := by omega
  have := hp.2 i h1
  rw [List.getElem_append_left hi, List.getElem_append_left h2] at this
  exact this

lemma HasPeriod_take {w : List α} {k p : ℕ} (hp : HasPeriod w p) :
    HasPeriod (w.take k) p :=
  HasPeriod_prefix (List.take_prefix k w) hp

lemma HasPeriod_drop {w : List α} {k p : ℕ} (hp : HasPeriod w p) :
    HasPeriod (w.drop k) p := by
  refine ⟨hp.1, fun i hi => ?_⟩
  simp only [List.length_drop] at hi
  simp only [List.getElem_drop]
  have h1 : k + i + p < w.length := by omega
  simpa [Nat.add_assoc] using hp.2 (k + i) h1

lemma HasPeriod_add {w : List α} {p q : ℕ} (hp : HasPeriod w p) (hq : HasPeriod w q) :
    HasPeriod w (p + q) := by
  refine ⟨Nat.add_pos_left hp.1 q, fun i hi => ?_⟩
  have h1 : i + p + q < w.length := by omega
  have h2 : i + p < w.length := by omega
  calc
    w[i + (p + q)] = w[i + p + q] := by congr 1; omega
    _ = w[i + p] := hq.2 (i + p) h1
    _ = w[i] := hp.2 i h2

lemma HasPeriod_mul {w : List α} {p : ℕ} (hp : HasPeriod w p) :
    ∀ {k : ℕ}, 0 < k → HasPeriod w (k * p)
  | 0, hk => by omega
  | 1, _ => by simpa using hp
  | k + 2, _ => by
    have ih := HasPeriod_mul hp (Nat.succ_pos k)
    have h := HasPeriod_add ih hp
    have heq : (k + 1) * p + p = (k + 2) * p := by ring
    rwa [heq] at h

lemma HasPeriod_getElem_add_mul {w : List α} {p : ℕ} (hp : HasPeriod w p) :
    ∀ (k i : ℕ) (h : i + k * p < w.length), w[i + k * p] = w[i]
  | 0, i, h => by simp
  | k + 1, i, h => by
    have h1 : i + k * p + p < w.length := by
      have : i + (k + 1) * p = i + k * p + p := by ring
      omega
    have h2 : i + k * p < w.length := by omega
    calc
      w[i + (k + 1) * p] = w[i + k * p + p] := by congr 1; ring
      _ = w[i + k * p] := hp.2 (i + k * p) h1
      _ = w[i] := HasPeriod_getElem_add_mul hp k i h2

lemma HasPeriod_getElem_mod {w : List α} {p : ℕ} (hp : HasPeriod w p)
    {i : ℕ} (hi : i < w.length) :
    w[i] = w[i % p]'(lt_of_le_of_lt (Nat.mod_le i p) hi) := by
  have hdiv : i % p + i / p * p = i := by
    have := Nat.div_add_mod i p
    linarith
  have h' : i % p + i / p * p < w.length := by omega
  have hres := HasPeriod_getElem_add_mul hp (i / p) (i % p) h'
  simpa [hdiv] using hres

lemma HasPeriod_getElem_eq_of_mod_eq {w : List α} {p : ℕ} (hp : HasPeriod w p)
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (hmod : i % p = j % p) :
    w[i] = w[j] := by
  rw [HasPeriod_getElem_mod hp hi, HasPeriod_getElem_mod hp hj]
  congr 1

lemma HasPeriod_sub_of_lt {w : List α} {p q : ℕ}
    (hp : HasPeriod w p) (hq : HasPeriod w q)
    (hlt : p < q) (hlen : p + q ≤ w.length) :
    HasPeriod w (q - p) := by
  refine ⟨by omega, fun i hi => ?_⟩
  by_cases h : i < p
  · have hq_lt : i + q < w.length := by omega
    have h1 : w[i + (q - p) + p] = w[i + (q - p)] := hp.2 (i + (q - p)) (by omega)
    have h2 : w[i + q] = w[i] := hq.2 i hq_lt
    calc
      w[i + (q - p)] = w[i + (q - p) + p] := h1.symm
      _ = w[i + q] := by congr 1; omega
      _ = w[i] := h2
  · have h1 : w[i - p + p] = w[i - p] := hp.2 (i - p) (by omega)
    have h2 : w[i - p + q] = w[i - p] := hq.2 (i - p) (by omega)
    calc
      w[i + (q - p)] = w[i - p + q] := by congr 1; omega
      _ = w[i - p] := h2
      _ = w[i - p + p] := h1.symm
      _ = w[i] := by congr 1; omega

/-- Fine–Wilf theorem (version `p + q ≤ w.length`). -/
theorem HasPeriod_gcd {w : List α} :
    ∀ {p q : ℕ}, HasPeriod w p → HasPeriod w q → p + q ≤ w.length →
    HasPeriod w (Nat.gcd p q) := by
  suffices h : ∀ s p q, p + q = s → HasPeriod w p → HasPeriod w q → p + q ≤ w.length →
      HasPeriod w (Nat.gcd p q) by
    intro p q hp hq hlen
    exact h (p + q) p q rfl hp hq hlen
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p q hs hp hq hlen
    rcases lt_trichotomy p q with hlt | heq | hgt
    · have hsub := HasPeriod_sub_of_lt hp hq hlt hlen
      have hlt_s : p + (q - p) < s := by have := hp.1; omega
      have hgcd : Nat.gcd p (q - p) = Nat.gcd p q := Nat.gcd_sub_self_right (le_of_lt hlt)
      rw [← hgcd]
      exact ih (p + (q - p)) hlt_s p (q - p) rfl hp hsub (by omega)
    · subst heq
      simpa using hp
    · have hsub := HasPeriod_sub_of_lt hq hp hgt (by omega)
      have hlt_s : q + (p - q) < s := by have := hq.1; omega
      have hgcd : Nat.gcd q (p - q) = Nat.gcd p q := by
        rw [Nat.gcd_comm p q]
        exact Nat.gcd_sub_self_right (le_of_lt hgt)
      rw [← hgcd]
      exact ih (q + (p - q)) hlt_s q (p - q) rfl hq hsub (by omega)

/-- Least period of a nonempty finite word. -/
noncomputable def leastPeriod (w : List α) (hw : 0 < w.length) : ℕ := by
  classical
  exact Nat.find (⟨w.length, HasPeriod_self hw⟩ : ∃ p, HasPeriod w p)

lemma leastPeriod_spec (w : List α) (hw : 0 < w.length) :
    HasPeriod w (leastPeriod w hw) := by
  classical
  exact Nat.find_spec (⟨w.length, HasPeriod_self hw⟩ : ∃ p, HasPeriod w p)

lemma leastPeriod_pos (w : List α) (hw : 0 < w.length) :
    0 < leastPeriod w hw :=
  (leastPeriod_spec w hw).1

lemma leastPeriod_le {w : List α} (hw : 0 < w.length) {p : ℕ} (hp : HasPeriod w p) :
    leastPeriod w hw ≤ p := by
  classical
  exact Nat.find_min' (⟨w.length, HasPeriod_self hw⟩ : ∃ q, HasPeriod w q) hp

lemma leastPeriod_le_length (w : List α) (hw : 0 < w.length) :
    leastPeriod w hw ≤ w.length :=
  leastPeriod_le hw (HasPeriod_self hw)

lemma leastPeriod_mono {w₁ w₂ : List α} (h₁ : 0 < w₁.length) (h₂ : 0 < w₂.length)
    (hpref : w₁ <+: w₂) :
    leastPeriod w₁ h₁ ≤ leastPeriod w₂ h₂ :=
  leastPeriod_le h₁ (HasPeriod_prefix hpref (leastPeriod_spec w₂ h₂))

lemma leastPeriod_dvd_of_hasPeriod {w : List α} (hw : 0 < w.length) {q : ℕ}
    (hq : HasPeriod w q) (hlen : leastPeriod w hw + q ≤ w.length) :
    leastPeriod w hw ∣ q := by
  have hgcd := HasPeriod_gcd (leastPeriod_spec w hw) hq hlen
  have hle : leastPeriod w hw ≤ Nat.gcd (leastPeriod w hw) q := leastPeriod_le hw hgcd
  have hge : Nat.gcd (leastPeriod w hw) q ≤ leastPeriod w hw :=
    Nat.gcd_le_left q (leastPeriod_pos w hw)
  have heq : Nat.gcd (leastPeriod w hw) q = leastPeriod w hw := le_antisymm hge hle
  rw [← heq]
  exact Nat.gcd_dvd_right _ _

/-- If `w = u ++ v` and `v <+: w` with `0 < u.length`, then `w` has period `u.length`. -/
lemma HasPeriod_of_append_prefix {w u v : List α}
    (huv : w = u ++ v) (hu_pos : 0 < u.length) (hv_pref : v <+: w) :
    HasPeriod w u.length := by
  subst huv
  rcases hv_pref with ⟨t, ht⟩
  refine ⟨hu_pos, fun i hi => ?_⟩
  simp only [List.length_append] at hi
  rw [List.getElem_append_right (by omega)]
  have hvi : i < v.length := by omega
  have h1 := congrArg (fun l => l[i]?) ht
  rw [List.getElem?_append_left hvi] at h1
  rw [List.getElem?_eq_getElem hvi, List.getElem?_eq_getElem (by simp; omega)] at h1
  have := Option.some.inj h1
  simpa [Nat.add_sub_cancel] using this

/-- If `w.take d` has period `p`, `w` has period `d`, `d ≤ w.length`, and `p ∣ d`,
    then `w` has period `p`. -/
lemma HasPeriod_of_dvd_period {w : List α} {p d : ℕ}
    (hp : HasPeriod (w.take d) p) (hd : HasPeriod w d)
    (hd_le : d ≤ w.length) (hdvd : p ∣ d) :
    HasPeriod w p := by
  refine ⟨hp.1, fun i hi => ?_⟩
  have htake_len : (w.take d).length = d := by rw [List.length_take]; omega
  have hmod1 : (i + p) % d < d := Nat.mod_lt _ hd.1
  have hmod2 : i % d < d := Nat.mod_lt _ hd.1
  have hi_lt : i < w.length := by have := hp.1; omega
  have h1 : w[i + p]'hi = (w.take d)[(i + p) % d]'(by rw [htake_len]; exact hmod1) := by
    rw [HasPeriod_getElem_mod hd hi]
    simp [List.getElem_take]
  have h2 : w[i]'hi_lt = (w.take d)[i % d]'(by rw [htake_len]; exact hmod2) := by
    rw [HasPeriod_getElem_mod hd hi_lt]
    simp [List.getElem_take]
  rw [h1, h2]
  apply HasPeriod_getElem_eq_of_mod_eq hp (by rw [htake_len]; exact hmod1)
    (by rw [htake_len]; exact hmod2)
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]

end FinitePeriods

section InfinitePeriods

variable {α : Type*}

/-- `p` is a period of the infinite word `w : ℕ → α`. -/
def InfHasPeriod (w : ℕ → α) (p : ℕ) : Prop :=
  0 < p ∧ ∀ i, w (i + p) = w i

lemma InfHasPeriod_add_mul {w : ℕ → α} {p : ℕ} (hp : InfHasPeriod w p) :
    ∀ k i, w (i + k * p) = w i
  | 0, i => by simp
  | k + 1, i => by
    calc
      w (i + (k + 1) * p) = w (i + k * p + p) := by congr 1; ring
      _ = w (i + k * p) := hp.2 (i + k * p)
      _ = w i := InfHasPeriod_add_mul hp k i

lemma InfHasPeriod_mod {w : ℕ → α} {p : ℕ} (hp : InfHasPeriod w p) (i : ℕ) :
    w i = w (i % p) := by
  have hdiv : i % p + i / p * p = i := by
    have := Nat.div_add_mod i p; linarith
  have := InfHasPeriod_add_mul hp (i / p) (i % p)
  simpa [hdiv] using this

lemma InfHasPeriod_gcd {w : ℕ → α} {p q : ℕ}
    (hp : InfHasPeriod w p) (hq : InfHasPeriod w q) :
    InfHasPeriod w (Nat.gcd p q) := by
  suffices h : ∀ s p q, p + q = s → InfHasPeriod w p → InfHasPeriod w q →
      InfHasPeriod w (Nat.gcd p q) by
    exact h (p + q) p q rfl hp hq
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p q hs hp hq
    rcases lt_trichotomy p q with hlt | heq | hgt
    · have hsub : InfHasPeriod w (q - p) := by
        refine ⟨by omega, fun i => ?_⟩
        have h1 := hp.2 (i + (q - p))
        have h2 := hq.2 i
        calc
          w (i + (q - p)) = w (i + (q - p) + p) := h1.symm
          _ = w (i + q) := by congr 1; omega
          _ = w i := h2
      have hgcd : Nat.gcd p (q - p) = Nat.gcd p q := Nat.gcd_sub_self_right (le_of_lt hlt)
      rw [← hgcd]
      exact ih (p + (q - p)) (by have := hp.1; omega) p (q - p) rfl hp hsub
    · subst heq; simpa using hp
    · have hsub : InfHasPeriod w (p - q) := by
        refine ⟨by omega, fun i => ?_⟩
        have h1 := hq.2 (i + (p - q))
        have h2 := hp.2 i
        calc
          w (i + (p - q)) = w (i + (p - q) + q) := h1.symm
          _ = w (i + p) := by congr 1; omega
          _ = w i := h2
      have hgcd : Nat.gcd q (p - q) = Nat.gcd p q := by
        rw [Nat.gcd_comm p q]
        exact Nat.gcd_sub_self_right (le_of_lt hgt)
      rw [← hgcd]
      exact ih (q + (p - q)) (by have := hq.1; omega) q (p - q) rfl hq hsub

lemma HasPeriod_of_inf {w : ℕ → α} {p : ℕ} (hp : InfHasPeriod w p)
    {u : List α} (hu : ∀ i (hi : i < u.length), u[i] = w i) :
    HasPeriod u p := by
  refine ⟨hp.1, fun i hi => ?_⟩
  rw [hu (i + p) hi, hu i (by omega), hp.2 i]

lemma infLeastPeriod_dvd {w : ℕ → α} {p : ℕ} (hp : InfHasPeriod w p)
    (hmin : ∀ r, InfHasPeriod w r → p ≤ r) {d : ℕ} (hd : InfHasPeriod w d) :
    p ∣ d := by
  have hgcd := InfHasPeriod_gcd hp hd
  have hle := hmin _ hgcd
  have hge := Nat.gcd_le_left d hp.1
  have heq : Nat.gcd p d = p := le_antisymm hge hle
  rw [← heq]
  exact Nat.gcd_dvd_right p d

end InfinitePeriods

end BWTEditBound
