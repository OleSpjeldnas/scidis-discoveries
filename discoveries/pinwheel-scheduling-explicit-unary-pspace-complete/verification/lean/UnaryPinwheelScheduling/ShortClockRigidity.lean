import UnaryPinwheelScheduling.FiniteSaturation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Short clock forcing and rigidity over ℤ

This file establishes the exact equivalence between an ordinary saturated Daily scheduling instance
(with `0 ≤ d_i ≤ w - 1`) and its polynomially stretched explicit pinwheel instance
over `ℤ`.

Key properties proved without periodicity assumptions
on the pinwheel schedule:
* Interval-counting framework on `ℤ` (`countPred`).
* Clock lower bound `L - w` for every `L = w * 2^m`, yielding sliding capacity `≤ w`
  payloads in every `T`-slot interval (and `< w` with an extra clock visit).
* Clean cuts and application of `UnaryPinwheel.finite_saturation` to get BOTH
  fullness of `Day(u, 0)` and exact count `1` in every `b_i`-day window ending at `u`.
* Rigidity of every clock through level `r`: every `c_h`-window has exact count `1`,
  `S(t) = e ↔ S(t + c_h) = e`, and `e` occupies a unique residue class mod `c_h`.
* Existence of a universal clean cut `u` such that `u + z * T` is clean for all `z : ℤ`.
* Phase recovery on `ℤ` (including negative days) and rank monotonicity, extracting
  a valid `OrdinaryDailySchedule`.
* Completeness: embedding any `OrdinaryDailySchedule` into a bi-infinite pinwheel
  schedule using blocks `n ≡ 2^{h-1} mod 2^h` for level-`h` clocks.
* Parameter existence and polynomial bounds for `H` and `T`.
-/

namespace UnaryPinwheel

/-! ## Pinwheel scheduling predicate on ℤ -/

/-- Exact bi-infinite pinwheel scheduling predicate. -/
def PinwheelSchedule {Agent : Type*} (deadlines : Agent → ℕ) (S : ℤ → Agent) : Prop :=
  ∀ (e : Agent) (t : ℤ), ∃ t' : ℤ, t ≤ t' ∧ t' < t + deadlines e ∧ S t' = e

/-- Equivalent natural-offset formulation. -/
def PinwheelScheduleOffset {Agent : Type*} (deadlines : Agent → ℕ) (S : ℤ → Agent) : Prop :=
  ∀ (e : Agent) (t : ℤ), ∃ a : ℕ, a < deadlines e ∧ S (t + a) = e

lemma pinwheelSchedule_iff_offset {Agent : Type*} (deadlines : Agent → ℕ) (S : ℤ → Agent) :
    PinwheelSchedule deadlines S ↔ PinwheelScheduleOffset deadlines S := by
  constructor
  · intro h e t
    obtain ⟨t', hle, hlt, hS⟩ := h e t
    refine ⟨(t' - t).toNat, ?_, ?_⟩
    · omega
    · have : t + ↑(t' - t).toNat = t' := by omega
      rwa [this]
  · intro h e t
    obtain ⟨a, ha, hS⟩ := h e t
    exact ⟨t + a, by omega, by omega, hS⟩

/-! ## Interval counting over ℤ -/

section IntervalCounting

/-- Count the number of integers in `[start, start + len)` satisfying `P`. -/
def countPred (P : ℤ → Prop) [DecidablePred P] (start : ℤ) (len : ℕ) : ℕ :=
  ∑ a ∈ Finset.range len, if P (start + a) then 1 else 0

lemma countPred_zero (P : ℤ → Prop) [DecidablePred P] (start : ℤ) :
    countPred P start 0 = 0 := by
  simp [countPred]

lemma countPred_one (P : ℤ → Prop) [DecidablePred P] (start : ℤ) :
    countPred P start 1 = if P start then 1 else 0 := by
  unfold countPred
  rw [Finset.sum_range_one]
  simp

lemma countPred_add (P : ℤ → Prop) [DecidablePred P] (start : ℤ) (l₁ l₂ : ℕ) :
    countPred P start (l₁ + l₂) = countPred P start l₁ + countPred P (start + l₁) l₂ := by
  unfold countPred
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have : start + ↑(l₁ + a) = start + ↑l₁ + ↑a := by push_cast; ring
  rw [this]

lemma countPred_succ (P : ℤ → Prop) [DecidablePred P] (start : ℤ) (len : ℕ) :
    countPred P start (len + 1) = countPred P start len + if P (start + len) then 1 else 0 := by
  rw [countPred_add, countPred_one]

lemma countPred_succ' (P : ℤ → Prop) [DecidablePred P] (start : ℤ) (len : ℕ) :
    countPred P start (len + 1) = (if P start then 1 else 0) + countPred P (start + 1) len := by
  rw [show len + 1 = 1 + len by omega, countPred_add, countPred_one]
  simp

lemma countPred_mul (P : ℤ → Prop) [DecidablePred P] (start : ℤ) (m c : ℕ) :
    countPred P start (m * c) = ∑ j ∈ Finset.range m, countPred P (start + j * c) c := by
  induction m with
  | zero => simp [countPred_zero]
  | succ m ih =>
      rw [Nat.succ_mul, countPred_add, ih, Finset.sum_range_succ]
      congr 1

lemma countPred_congr {P Q : ℤ → Prop} [DecidablePred P] [DecidablePred Q]
    {start : ℤ} {len : ℕ} (h : ∀ a < len, P (start + a) ↔ Q (start + a)) :
    countPred P start len = countPred Q start len := by
  unfold countPred
  refine Finset.sum_congr rfl fun a ha => ?_
  simp [h a (Finset.mem_range.mp ha)]

lemma countPred_mono {P Q : ℤ → Prop} [DecidablePred P] [DecidablePred Q]
    {start : ℤ} {len : ℕ} (h : ∀ a < len, P (start + a) → Q (start + a)) :
    countPred P start len ≤ countPred Q start len := by
  unfold countPred
  refine Finset.sum_le_sum fun a ha => ?_
  by_cases hP : P (start + a)
  · simp [hP, h a (Finset.mem_range.mp ha) hP]
  · simp [hP]

lemma countPred_eq_card_filter (P : ℤ → Prop) [DecidablePred P] (start : ℤ) (len : ℕ) :
    countPred P start len = ((Finset.range len).filter (fun a : ℕ => P (start + a))).card := by
  unfold countPred
  rw [Finset.card_filter]

lemma countPred_le_len (P : ℤ → Prop) [DecidablePred P] (start : ℤ) (len : ℕ) :
    countPred P start len ≤ len := by
  rw [countPred_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma countPred_add_disjoint {P Q : ℤ → Prop} [DecidablePred P] [DecidablePred Q]
    (start : ℤ) (len : ℕ) (hdisj : ∀ t : ℤ, ¬(P t ∧ Q t)) :
    countPred (fun t => P t ∨ Q t) start len = countPred P start len + countPred Q start len := by
  unfold countPred
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hP : P (start + a) <;> by_cases hQ : Q (start + a)
  · exact (hdisj _ ⟨hP, hQ⟩).elim
  · simp [hP, hQ]
  · simp [hP, hQ]
  · simp [hP, hQ]

lemma countPred_true (start : ℤ) (len : ℕ) :
    countPred (fun _ => True) start len = len := by
  simp [countPred]

lemma countPred_eq_zero_iff (P : ℤ → Prop) [DecidablePred P] (start : ℤ) (len : ℕ) :
    countPred P start len = 0 ↔ ∀ a < len, ¬P (start + a) := by
  unfold countPred
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h a ha
    have := h a (Finset.mem_range.mpr ha)
    by_cases hP : P (start + a)
    · simp [hP] at this
    · exact hP
  · intro h a ha
    simp [h a (Finset.mem_range.mp ha)]

lemma countPred_pos_iff (P : ℤ → Prop) [DecidablePred P] (start : ℤ) (len : ℕ) :
    1 ≤ countPred P start len ↔ ∃ a < len, P (start + a) := by
  have := countPred_eq_zero_iff P start len
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have := this.mpr hne
    omega
  · rintro ⟨a, ha, hP⟩
    by_contra hne
    have h0 : countPred P start len = 0 := by omega
    exact this.mp h0 a ha hP

lemma countPred_sum_eq_sum_count {ι : Type*} [Fintype ι]
    (P : ι → ℤ → Prop) [∀ i, DecidablePred (P i)] (start : ℤ) (len : ℕ) :
    ∑ i : ι, countPred (P i) start len =
      ∑ a ∈ Finset.range len, ∑ i : ι, if P i (start + a) then 1 else 0 := by
  simp only [countPred]
  exact Finset.sum_comm

lemma sum_countPred_eq_len_of_unique {ι : Type*} [Fintype ι]
    (P : ι → ℤ → Prop) [∀ i, DecidablePred (P i)] (start : ℤ) (len : ℕ)
    (huniq : ∀ t : ℤ, ∃! i : ι, P i t) :
    ∑ i : ι, countPred (P i) start len = len := by
  rw [countPred_sum_eq_sum_count]
  calc
    ∑ a ∈ Finset.range len, ∑ i : ι, (if P i (start + a) then 1 else 0)
        = ∑ a ∈ Finset.range len, 1 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            obtain ⟨i₀, hi₀, honly⟩ := huniq (start + a)
            rw [Finset.sum_eq_single i₀]
            · simp [hi₀]
            · intro i _ hne
              simp [show ¬P i (start + a) from fun hi => hne (honly i hi)]
            · intro h; exact (h (Finset.mem_univ i₀)).elim
    _ = len := by simp

lemma countPred_eq_sum_fin {ι : Type*} [Fintype ι]
    (P : ι → ℤ → Prop) [∀ i, DecidablePred (P i)] (start : ℤ) (len : ℕ)
    (hdisj : ∀ t i j, P i t → P j t → i = j) :
    countPred (fun t => ∃ i : ι, P i t) start len = ∑ i : ι, countPred (P i) start len := by
  rw [countPred_sum_eq_sum_count]
  unfold countPred
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hex : ∃ i : ι, P i (start + a)
  · obtain ⟨i₀, hi₀⟩ := hex
    simp only [show ∃ i : ι, P i (start + a) from ⟨i₀, hi₀⟩, ↓reduceIte]
    symm
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hne
      simp [show ¬P i (start + a) from fun hi => hne (hdisj _ i i₀ hi hi₀)]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  · simp only [hex, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [show ¬P i (start + a) from fun hi => hex ⟨i, hi⟩]

lemma countPred_eq_sum_fin_any {ι : Type*} [Fintype ι]
    (P : ι → ℤ → Prop) [∀ i, DecidablePred (P i)]
    (Q : ℤ → Prop) [DecidablePred Q] (start : ℤ) (len : ℕ)
    (hiff : ∀ t, Q t ↔ ∃ i : ι, P i t)
    (hdisj : ∀ t i j, P i t → P j t → i = j) :
    countPred Q start len = ∑ i : ι, countPred (P i) start len := by
  have h1 := countPred_congr (P := Q) (Q := fun t => ∃ i : ι, P i t)
    (fun a _ => hiff (start + a)) (start := start) (len := len)
  rw [h1]
  exact countPred_eq_sum_fin P start len hdisj

lemma countPred_eq_one_iff {P : ℤ → Prop} [DecidablePred P] {start : ℤ} {len : ℕ} :
    countPred P start len = 1 ↔ ∃! a : ℕ, a < len ∧ P (start + a) := by
  rw [countPred_eq_card_filter, Finset.card_eq_one]
  constructor
  · rintro ⟨a₀, h⟩
    refine ⟨a₀, ?_, ?_⟩
    · have : a₀ ∈ (Finset.range len).filter (fun a : ℕ => P (start + a)) := by
        rw [h]; exact Finset.mem_singleton_self a₀
      exact (Finset.mem_filter.mp this) |> fun ⟨h1, h2⟩ => ⟨Finset.mem_range.mp h1, h2⟩
    · intro a ⟨h1, h2⟩
      have : a ∈ ({a₀} : Finset ℕ) := by
        rw [← h]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, h2⟩
      exact Finset.mem_singleton.mp this
  · rintro ⟨a₀, ⟨h1, h2⟩, huniq⟩
    refine ⟨a₀, Finset.ext fun a => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun ha => huniq a ha, fun ha => ha ▸ ⟨h1, h2⟩⟩

lemma periodic_step_of_countPred_eq_one {P : ℤ → Prop} [DecidablePred P] {c : ℕ}
    (_hc : 1 ≤ c) (h : ∀ t : ℤ, countPred P t c = 1) (t : ℤ) :
    P (t + c) ↔ P t := by
  have h1 : countPred P t (c + 1) = countPred P t c + if P (t + c) then 1 else 0 :=
    countPred_succ P t c
  have h2 : countPred P t (c + 1) = (if P t then 1 else 0) + countPred P (t + 1) c :=
    countPred_succ' P t c
  rw [h t] at h1
  rw [h (t + 1)] at h2
  by_cases hP1 : P (t + c) <;> by_cases hP2 : P t
  · exact iff_of_true hP1 hP2
  · simp [hP1, hP2] at h1 h2; omega
  · simp [hP1, hP2] at h1 h2; omega
  · exact iff_of_false hP1 hP2

lemma periodic_int_of_step {P : ℤ → Prop} {c : ℤ}
    (hstep : ∀ t : ℤ, P (t + c) ↔ P t) (t k : ℤ) :
    P (t + k * c) ↔ P t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have : t + (↑n + 1) * c = (t + ↑n * c) + c := by ring
      rw [this, hstep, ih]
  | pred n ih =>
      have hback : ∀ s : ℤ, P (s - c) ↔ P s := fun s => by
        have := hstep (s - c)
        rw [sub_add_cancel] at this
        exact this.symm
      have : t + (-↑n - 1) * c = (t + (-↑n) * c) - c := by ring
      rw [this, hback, ih]

lemma unique_mod_of_countPred_eq_one {P : ℤ → Prop} [DecidablePred P] {c : ℕ}
    (hc : 1 ≤ c) (h : ∀ t : ℤ, countPred P t c = 1) :
    ∃! r : ℤ, 0 ≤ r ∧ r < c ∧ ∀ t : ℤ, P t ↔ t % (c : ℤ) = r := by
  obtain ⟨a₀, ⟨ha₀_lt, ha₀_P⟩, ha₀_uniq⟩ := countPred_eq_one_iff.mp (h 0)
  have hstep := periodic_step_of_countPred_eq_one hc h
  have hper := periodic_int_of_step hstep
  have hchar : ∀ t : ℤ, P t ↔ t % (c : ℤ) = (a₀ : ℤ) := by
    intro t
    have hc_pos : (0 : ℤ) < c := by omega
    have hdiv : t = t % (c : ℤ) + (t / (c : ℤ)) * (c : ℤ) := by
      have := Int.emod_add_mul_ediv t (c : ℤ)
      linarith
    have hmod_lo : 0 ≤ t % (c : ℤ) := Int.emod_nonneg t (by omega)
    have hmod_hi : t % (c : ℤ) < c := Int.emod_lt_of_pos t hc_pos
    constructor
    · intro hP
      have hP' : P (t % (c : ℤ)) := by
        have := (hper (t % (c : ℤ)) (t / (c : ℤ))).mp (by rwa [← hdiv])
        exact this
      have hnat : (t % (c : ℤ)).toNat < c ∧ P (0 + ↑(t % (c : ℤ)).toNat) := by
        constructor
        · omega
        · have : (0 : ℤ) + ↑(t % (c : ℤ)).toNat = t % (c : ℤ) := by omega
          rwa [this]
      have heq := ha₀_uniq _ hnat
      omega
    · intro heq
      have hP' : P (t % (c : ℤ)) := by rw [heq]; simpa using ha₀_P
      rw [hdiv, hper]
      exact hP'
  refine ⟨(a₀ : ℤ), ⟨by omega, by omega, hchar⟩, ?_⟩
  rintro r' ⟨hr'_lo, hr'_hi, hr'_char⟩
  have h1 : P (a₀ : ℤ) := by simpa using ha₀_P
  have h2 : (a₀ : ℤ) % (c : ℤ) = r' := (hr'_char (a₀ : ℤ)).mp h1
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h2
  exact h2.symm

lemma countPred_ge_one_of_offset {Agent : Type*} [DecidableEq Agent]
    {deadlines : Agent → ℕ} {S : ℤ → Agent}
    (hS : PinwheelScheduleOffset deadlines S) (e : Agent) (start : ℤ) (len : ℕ)
    (hlen : deadlines e ≤ len) :
    1 ≤ countPred (fun t => S t = e) start len := by
  obtain ⟨a, ha, hSa⟩ := hS e start
  exact (countPred_pos_iff _ start len).mpr ⟨a, lt_of_lt_of_le ha hlen, hSa⟩

lemma countPred_ge_mul_of_offset {Agent : Type*} [DecidableEq Agent]
    {deadlines : Agent → ℕ} {S : ℤ → Agent}
    (hS : PinwheelScheduleOffset deadlines S) (e : Agent) (start : ℤ) (m : ℕ) :
    m ≤ countPred (fun t => S t = e) start (m * deadlines e) := by
  rw [countPred_mul]
  calc
    m = ∑ _j ∈ Finset.range m, (1 : ℕ) := by simp
    _ ≤ ∑ j ∈ Finset.range m, countPred (fun t => S t = e) (start + j * deadlines e) (deadlines e) :=
          Finset.sum_le_sum fun j _ => countPred_ge_one_of_offset hS e _ _ le_rfl

lemma countPred_ge_two_of_two_hits {P : ℤ → Prop} [DecidablePred P]
    {s s' : ℤ} {c : ℕ} (h1 : s < s') (h2 : s' < s + c) (hP1 : P s) (hP2 : P s') :
    2 ≤ countPred P s c := by
  rw [countPred_eq_card_filter]
  let a₁ : ℕ := 0
  let a₂ : ℕ := (s' - s).toNat
  have hmem₁ : a₁ ∈ (Finset.range c).filter (fun a : ℕ => P (s + a)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    simpa [a₁] using hP1
  have hmem₂ : a₂ ∈ (Finset.range c).filter (fun a : ℕ => P (s + a)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have : s + ↑a₂ = s' := by omega
    rwa [this]
  have hne : a₁ ≠ a₂ := by omega
  have hsub : ({a₁, a₂} : Finset ℕ) ⊆ (Finset.range c).filter (fun a : ℕ => P (s + a)) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc
    2 = ({a₁, a₂} : Finset ℕ).card := by simp [hne]
    _ ≤ ((Finset.range c).filter (fun a : ℕ => P (s + a))).card := Finset.card_le_card hsub

end IntervalCounting

/-! ## Ordinary Daily instances and schedules -/

/-- An ordinary saturated Daily scheduling instance with explicit job list indexed by `Fin m`. -/
structure OrdinaryDaily where
  w : ℕ
  hw : 1 ≤ w
  m : ℕ
  b : Fin m → ℕ
  d : Fin m → ℕ
  hb : ∀ i, 1 ≤ b i
  hd : ∀ i, d i < w
  hsat : ∑ i : Fin m, (1 : ℚ) / (b i : ℚ) = (w : ℚ)

/-- A bi-infinite schedule for an ordinary Daily instance. -/
structure OrdinaryDailySchedule (inst : OrdinaryDaily) where
  phase : Fin inst.m → ℤ
  hphase_lo : ∀ i, 0 ≤ phase i
  hphase_hi : ∀ i, phase i < inst.b i
  hour : Fin inst.m → ℤ → Fin inst.w
  hdistinct : ∀ (z : ℤ) (i j : Fin inst.m),
    z % inst.b i = phase i → z % inst.b j = phase j →
    hour i z = hour j z → i = j
  hascent : ∀ (i : Fin inst.m) (z : ℤ),
    z % inst.b i = phase i →
    (hour i (z + inst.b i)).val ≤ (hour i z).val + inst.d i

/-- Every day of an `OrdinaryDailySchedule` is completely filled (by saturation). -/
lemma ordinaryDailySchedule_due_count_eq_w (inst : OrdinaryDaily)
    (sched : OrdinaryDailySchedule inst) (z : ℤ) :
    ∑ i : Fin inst.m, (if z % inst.b i = sched.phase i then (1 : ℕ) else 0) = inst.w := by
  let J : ℕ := ∏ i : Fin inst.m, inst.b i
  have hJ_pos : 1 ≤ J := Nat.pos_of_ne_zero fun h0 => by
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
    have := inst.hb i; omega
  have hbdvd : ∀ i : Fin inst.m, inst.b i ∣ J :=
    fun i => Finset.dvd_prod_of_mem inst.b (Finset.mem_univ i)
  -- For each i, exactly J / b_i days in [z, z + J) have z' % b_i = phase i.
  have hcount_i : ∀ i : Fin inst.m,
      countPred (fun t : ℤ => t % (inst.b i : ℤ) = sched.phase i) z J = J / inst.b i := by
    intro i
    obtain ⟨q, hq⟩ := hbdvd i
    have hq_eq : J / inst.b i = q := by
      rw [hq, Nat.mul_div_cancel_left q (inst.hb i)]
    rw [hq_eq, hq, mul_comm (inst.b i) q, countPred_mul]
    calc
      ∑ j ∈ Finset.range q, countPred (fun t : ℤ => t % (inst.b i : ℤ) = sched.phase i)
          (z + j * inst.b i) (inst.b i)
          = ∑ _j ∈ Finset.range q, 1 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [countPred_eq_one_iff]
              let s := z + j * inst.b i
              have hb_pos : (0 : ℤ) < inst.b i := by have := inst.hb i; omega
              let r := (sched.phase i - s) % (inst.b i : ℤ)
              have hr_lo : 0 ≤ r := Int.emod_nonneg _ (by omega)
              have hr_hi : r < inst.b i := Int.emod_lt_of_pos _ hb_pos
              refine ⟨r.toNat, ⟨by omega, ?_⟩, ?_⟩
              · change (s + ↑r.toNat) % (inst.b i : ℤ) = sched.phase i
                have hreq : s + ↑r.toNat = s + r := by omega
                rw [hreq]
                have hmod : (s + (sched.phase i - s) % (inst.b i : ℤ)) % (inst.b i : ℤ) =
                    sched.phase i % (inst.b i : ℤ) := by
                  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
                  simp
                rw [hmod, Int.emod_eq_of_lt (sched.hphase_lo i) (sched.hphase_hi i)]
              · intro a ⟨ha_lt, ha_P⟩
                change (s + ↑a) % (inst.b i : ℤ) = sched.phase i at ha_P
                have h1 : (s + ↑a - s) % (inst.b i : ℤ) = (sched.phase i - s) % (inst.b i : ℤ) := by
                  rw [Int.sub_emod (s + ↑a) s, ha_P]
                  conv_rhs => rw [Int.sub_emod (sched.phase i) s]
                  rw [Int.emod_eq_of_lt (sched.hphase_lo i) (sched.hphase_hi i)]
                have h2 : (s + ↑a - s) % (inst.b i : ℤ) = ↑a := by
                  have : s + ↑a - s = ↑a := by ring
                  rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
                rw [h2] at h1
                omega
      _ = q := by simp
  -- On every day t, at most w jobs are due because hours are distinct.
  have hday_le : ∀ t : ℤ,
      ∑ i : Fin inst.m, (if t % (inst.b i : ℤ) = sched.phase i then (1 : ℕ) else 0) ≤ inst.w := by
    intro t
    let due := Finset.univ.filter (fun i : Fin inst.m => t % (inst.b i : ℤ) = sched.phase i)
    have hcard_eq : ∑ i : Fin inst.m, (if t % (inst.b i : ℤ) = sched.phase i then (1 : ℕ) else 0) =
        due.card := by
      rw [← Finset.card_filter]
    rw [hcard_eq]
    have hinj : Set.InjOn (fun i => sched.hour i t) due := by
      intro i hi j hj hij
      exact sched.hdistinct t i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hij
    calc
      due.card = (due.image (fun i => sched.hour i t)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin inst.w)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = inst.w := by simp
  -- Sum over [z, z + J) equals J * w by saturation.
  have hsum_eq : ∑ a ∈ Finset.range J,
      ∑ i : Fin inst.m, (if (z + a) % (inst.b i : ℤ) = sched.phase i then (1 : ℕ) else 0) =
      J * inst.w := by
    have hcomm := countPred_sum_eq_sum_count
      (fun (i : Fin inst.m) (t : ℤ) => t % (inst.b i : ℤ) = sched.phase i) z J
    rw [← hcomm]
    have hsum_rat : (∑ i : Fin inst.m, countPred (fun t : ℤ => t % (inst.b i : ℤ) = sched.phase i) z J : ℚ) =
        (J * inst.w : ℚ) := by
      calc
        ∑ i : Fin inst.m, (countPred (fun t : ℤ => t % (inst.b i : ℤ) = sched.phase i) z J : ℚ)
            = ∑ i : Fin inst.m, ((J / inst.b i : ℕ) : ℚ) := by
                refine Finset.sum_congr rfl fun i _ => by exact_mod_cast (hcount_i i)
        _ = ∑ i : Fin inst.m, (J : ℚ) / (inst.b i : ℚ) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                obtain ⟨q, hq⟩ := hbdvd i
                have hb_ne : (inst.b i : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (inst.hb i))
                rw [hq, Nat.mul_div_cancel_left q (inst.hb i)]
                push_cast
                rw [mul_div_cancel_left₀ _ hb_ne]
        _ = (J : ℚ) * ∑ i : Fin inst.m, (1 : ℚ) / (inst.b i : ℚ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = (J * inst.w : ℚ) := by rw [inst.hsat]
    exact_mod_cast hsum_rat
  -- Slack is nonnegative and sums to zero, so day z (a = 0) is exact.
  have hzero : ∑ a ∈ Finset.range J,
      (inst.w - ∑ i : Fin inst.m,
        if (z + a) % (inst.b i : ℤ) = sched.phase i then (1 : ℕ) else 0) = 0 := by
    have hsplit : ∑ a ∈ Finset.range J,
          (inst.w - ∑ i : Fin inst.m,
            if (z + a) % (inst.b i : ℤ) = sched.phase i then (1 : ℕ) else 0) +
        ∑ a ∈ Finset.range J,
          ∑ i : Fin inst.m, (if (z + a) % (inst.b i : ℤ) = sched.phase i then (1 : ℕ) else 0) =
        ∑ _a ∈ Finset.range J, inst.w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (hday_le (z + a))
    have hconst : ∑ _a ∈ Finset.range J, inst.w = J * inst.w := by simp
    omega
  have h0 := (Finset.sum_eq_zero_iff.mp hzero) 0 (Finset.mem_range.mpr hJ_pos)
  have hle0 := hday_le z
  simp only [Nat.cast_zero, add_zero] at h0
  omega

/-- Every hour on every day of an `OrdinaryDailySchedule` is occupied by a unique due job. -/
lemma ordinaryDailySchedule_full (inst : OrdinaryDaily)
    (sched : OrdinaryDailySchedule inst) (z : ℤ) (r : Fin inst.w) :
    ∃! i : Fin inst.m, z % inst.b i = sched.phase i ∧ sched.hour i z = r := by
  let due := Finset.univ.filter (fun i : Fin inst.m => z % (inst.b i : ℤ) = sched.phase i)
  have hcard : due.card = inst.w := by
    have := ordinaryDailySchedule_due_count_eq_w inst sched z
    rwa [← Finset.card_filter] at this
  have hinj : Set.InjOn (fun i => sched.hour i z) due := by
    intro i hi j hj hij
    exact sched.hdistinct z i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hij
  have himg : due.image (fun i => sched.hour i z) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin]
  have hr_mem : r ∈ due.image (fun i => sched.hour i z) := by
    rw [himg]; exact Finset.mem_univ r
  obtain ⟨i₀, hi₀, hhour⟩ := Finset.mem_image.mp hr_mem
  refine ⟨i₀, ⟨(Finset.mem_filter.mp hi₀).2, hhour⟩, ?_⟩
  rintro j ⟨hj_due, hj_hour⟩
  exact sched.hdistinct z j i₀ hj_due (Finset.mem_filter.mp hi₀).2 (hj_hour.trans hhour.symm)

/-! ## Stretched pinwheel construction -/

/-- Agent type for the stretched pinwheel instance: `m` payloads and `w` clocks at each
    of the `k` levels `1, ..., k`. -/
inductive StretchedAgent (m w k : ℕ) : Type
  | payload (i : Fin m) : StretchedAgent m w k
  | clock (h : Fin k) (slot : Fin w) : StretchedAgent m w k
  deriving DecidableEq

/-- Explicit equivalence showing `StretchedAgent` is finite. -/
def stretchedAgentEquiv (m w k : ℕ) :
    StretchedAgent m w k ≃ Fin m ⊕ (Fin k × Fin w) where
  toFun
    | .payload i => Sum.inl i
    | .clock h s => Sum.inr (h, s)
  invFun
    | Sum.inl i => .payload i
    | Sum.inr (h, s) => .clock h s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | ⟨h, s⟩ <;> rfl

instance (m w k : ℕ) : Fintype (StretchedAgent m w k) :=
  Fintype.ofEquiv _ (stretchedAgentEquiv m w k).symm

/-- Period parameter `B = 1 + ∑ i, (b i - 1)`. -/
def dailyB (inst : OrdinaryDaily) : ℕ :=
  1 + ∑ i : Fin inst.m, (inst.b i - 1)

/-- Maximum ascent parameter `D = max_i d_i` (0 if `m = 0`). -/
def dailyD (inst : OrdinaryDaily) : ℕ :=
  Finset.univ.sup inst.d

lemma dailyD_lt_w (inst : OrdinaryDaily) : dailyD inst < inst.w := by
  unfold dailyD
  have hw := inst.hw
  refine Finset.sup_lt_iff (by omega : 0 < inst.w) |>.mpr fun i _ => inst.hd i

lemma d_le_dailyD (inst : OrdinaryDaily) (i : Fin inst.m) : inst.d i ≤ dailyD inst :=
  Finset.le_sup (f := inst.d) (Finset.mem_univ i)

/-- Deadlines for the stretched pinwheel instance with day length `T = w * 2^k`. -/
def stretchedDeadline (inst : OrdinaryDaily) (k : ℕ) :
    StretchedAgent inst.m inst.w k → ℕ
  | .payload i => (inst.w * 2 ^ k) * inst.b i + inst.d i
  | .clock h _ => inst.w * 2 ^ (h.val + 1)

/-- Valid stretching parameters `(D, r, k)`. -/
structure StretchParams (inst : OrdinaryDaily) where
  D : ℕ
  r : ℕ
  k : ℕ
  hd_le : ∀ i, inst.d i ≤ D
  hD_lt_w : D < inst.w
  hr_pos : 1 ≤ r
  hr_le_k : r ≤ k
  hH_gt : inst.w * D < inst.w * 2 ^ r
  hTH_gt : 1 + dailyB inst * inst.w * D < 2 ^ (k - r)

namespace StretchParams

variable {inst : OrdinaryDaily} (p : StretchParams inst)

def H (p : StretchParams inst) : ℕ := inst.w * 2 ^ p.r
def T (p : StretchParams inst) : ℕ := inst.w * 2 ^ p.k
def B (_p : StretchParams inst) : ℕ := dailyB inst

lemma H_pos : 1 ≤ p.H := Nat.mul_pos inst.hw (Nat.two_pow_pos p.r)
lemma T_pos : 1 ≤ p.T := Nat.mul_pos inst.hw (Nat.two_pow_pos p.k)
lemma B_pos : 1 ≤ p.B := by unfold B dailyB; omega

lemma T_eq_mul_H : p.T = 2 ^ (p.k - p.r) * p.H := by
  unfold T H
  rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel p.hr_le_k]

lemma H_dvd_T : p.H ∣ p.T := ⟨2 ^ (p.k - p.r), by rw [p.T_eq_mul_H, mul_comm]⟩

lemma clock_dvd_level {h m : ℕ} (hhm : h ≤ m) :
    inst.w * 2 ^ h ∣ inst.w * 2 ^ m :=
  ⟨2 ^ (m - h), by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hhm]⟩

lemma clock_div_level {h m : ℕ} (hhm : h ≤ m) :
    (inst.w * 2 ^ m) / (inst.w * 2 ^ h) = 2 ^ (m - h) := by
  have heq : inst.w * 2 ^ m = 2 ^ (m - h) * (inst.w * 2 ^ h) := by
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hhm]
  rw [heq, Nat.mul_div_cancel _ (Nat.mul_pos inst.hw (Nat.two_pow_pos h))]

lemma BwD_lt_T_div_H : p.B * inst.w * p.D < p.T / p.H := by
  have hdiv : p.T / p.H = 2 ^ (p.k - p.r) := by
    rw [p.T_eq_mul_H, Nat.mul_div_cancel _ p.H_pos]
  have := p.hTH_gt
  unfold B; omega

lemma clock_pos (h : Fin p.k) : 1 ≤ inst.w * 2 ^ (h.val + 1) :=
  Nat.mul_pos inst.hw (Nat.two_pow_pos (h.val + 1))

end StretchParams

lemma exists_lt_two_pow (bound : ℕ) : ∃ e, bound < 2 ^ e := by
  refine ⟨bound + 1, ?_⟩
  induction bound with
  | zero => omega
  | succ n ih =>
      have h1 : 1 ≤ 2 ^ (n + 1) := Nat.two_pow_pos (n + 1)
      have hpow : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ]; ring
      omega

/-- Smallest exponent `e` such that `bound < 2^e`. -/
noncomputable def nextPow2Exp (bound : ℕ) : ℕ :=
  Nat.find (exists_lt_two_pow bound)

lemma lt_two_pow_nextPow2Exp (bound : ℕ) : bound < 2 ^ nextPow2Exp bound :=
  Nat.find_spec (exists_lt_two_pow bound)

lemma two_pow_nextPow2Exp_le (bound : ℕ) : 2 ^ nextPow2Exp bound ≤ 2 * max 1 bound := by
  by_cases h0 : nextPow2Exp bound = 0
  · rw [h0]; simp; omega
  · have hpred : ¬(bound < 2 ^ (nextPow2Exp bound - 1)) :=
      Nat.find_min (exists_lt_two_pow bound) (by omega : nextPow2Exp bound - 1 < nextPow2Exp bound)
    have hle : 2 ^ (nextPow2Exp bound - 1) ≤ bound := by omega
    have hpow : 2 ^ nextPow2Exp bound = 2 * 2 ^ (nextPow2Exp bound - 1) := by
      conv_lhs => rw [show nextPow2Exp bound = (nextPow2Exp bound - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    omega

/-- Explicit existence of polynomial stretching parameters as in Section 7. -/
noncomputable def defaultStretchParams (inst : OrdinaryDaily) : StretchParams inst :=
  let D := dailyD inst
  let r := max 1 (nextPow2Exp D)
  let B := dailyB inst
  let dr := nextPow2Exp (1 + B * inst.w * D)
  { D := D
    r := r
    k := r + dr
    hd_le := d_le_dailyD inst
    hD_lt_w := dailyD_lt_w inst
    hr_pos := le_max_left _ _
    hr_le_k := Nat.le_add_right r dr
    hH_gt := by
      have h1 : D < 2 ^ nextPow2Exp D := lt_two_pow_nextPow2Exp D
      have h2 : 2 ^ nextPow2Exp D ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) inst.hw
    hTH_gt := by
      rw [Nat.add_sub_cancel_left]
      exact lt_two_pow_nextPow2Exp _ }

lemma defaultStretchParams_bounds (inst : OrdinaryDaily) :
    let p := defaultStretchParams inst
    p.H ≤ 2 * inst.w * max 1 p.D ∧ p.T ≤ 2 * p.H * (1 + p.B * inst.w * p.D) := by
  dsimp only [defaultStretchParams, StretchParams.H, StretchParams.T, StretchParams.B]
  constructor
  · by_cases hD0 : dailyD inst = 0
    · simp only [hD0]
      have hspec : nextPow2Exp 0 = 0 :=
        Nat.le_antisymm (Nat.find_min' (exists_lt_two_pow 0) (by omega)) (Nat.zero_le _)
      rw [hspec]; simp; omega
    · have hr_pos' : 1 ≤ nextPow2Exp (dailyD inst) := by
        by_contra h0
        have heq : nextPow2Exp (dailyD inst) = 0 := by omega
        have hlt := lt_two_pow_nextPow2Exp (dailyD inst)
        rw [heq] at hlt; omega
      have hmax : max 1 (nextPow2Exp (dailyD inst)) = nextPow2Exp (dailyD inst) :=
        max_eq_right hr_pos'
      rw [hmax]
      have hle := two_pow_nextPow2Exp_le (dailyD inst)
      calc inst.w * 2 ^ nextPow2Exp (dailyD inst)
          ≤ inst.w * (2 * max 1 (dailyD inst)) := Nat.mul_le_mul_left _ hle
        _ = 2 * inst.w * max 1 (dailyD inst) := by ring
  · have hle := two_pow_nextPow2Exp_le (1 + dailyB inst * inst.w * dailyD inst)
    have hmax : max 1 (1 + dailyB inst * inst.w * dailyD inst) =
        1 + dailyB inst * inst.w * dailyD inst := max_eq_right (by omega)
    rw [hmax] at hle
    rw [pow_add]
    calc inst.w * (2 ^ max 1 (nextPow2Exp (dailyD inst)) *
            2 ^ nextPow2Exp (1 + dailyB inst * inst.w * dailyD inst))
        = (inst.w * 2 ^ max 1 (nextPow2Exp (dailyD inst))) *
            2 ^ nextPow2Exp (1 + dailyB inst * inst.w * dailyD inst) := by ring
      _ ≤ (inst.w * 2 ^ max 1 (nextPow2Exp (dailyD inst))) *
            (2 * (1 + dailyB inst * inst.w * dailyD inst)) := Nat.mul_le_mul_left _ hle
      _ = 2 * (inst.w * 2 ^ max 1 (nextPow2Exp (dailyD inst))) *
            (1 + dailyB inst * inst.w * dailyD inst) := by ring

/-! ## Soundness: Pinwheel schedule → Ordinary Daily schedule -/

section Soundness

/-- Predicate: `S t` is a clock of level `1 ≤ h.val + 1 ≤ m`. -/
def isClockUpTo {m₀ w k : ℕ} (m : ℕ) (t : ℤ) (S : ℤ → StretchedAgent m₀ w k) : Prop :=
  match S t with
  | .payload _ => False
  | .clock h _ => h.val < m

/-- Predicate: `S t` is a payload. -/
def isPayload {m₀ w k : ℕ} (t : ℤ) (S : ℤ → StretchedAgent m₀ w k) : Prop :=
  match S t with
  | .payload _ => True
  | .clock _ _ => False

instance {m₀ w k : ℕ} (m : ℕ) (S : ℤ → StretchedAgent m₀ w k) :
    DecidablePred (fun t => isClockUpTo m t S) := fun t => by
  unfold isClockUpTo; dsimp only; cases S t <;> infer_instance

instance {m₀ w k : ℕ} (S : ℤ → StretchedAgent m₀ w k) :
    DecidablePred (fun t => isPayload t S) := fun t => by
  unfold isPayload; dsimp only; cases S t <;> infer_instance

variable {inst : OrdinaryDaily} (p : StretchParams inst)
variable {S : ℤ → StretchedAgent inst.m inst.w p.k}

lemma isClockUpTo_iff_exists (m : ℕ) (hm : m ≤ p.k) (t : ℤ) :
    isClockUpTo m t S ↔ ∃ (h : Fin m) (s : Fin inst.w), S t = .clock ⟨h.val, lt_of_lt_of_le h.isLt hm⟩ s := by
  unfold isClockUpTo
  cases hSt : S t with
  | payload i =>
      constructor
      · exact False.elim
      · rintro ⟨h, s, hs⟩; cases hs
  | clock h s =>
      constructor
      · intro hlt; exact ⟨⟨h.val, hlt⟩, s, rfl⟩
      · rintro ⟨h', s', hs'⟩; cases hs'; exact h'.isLt

lemma isClockUpTo_succ_iff (m : ℕ) (hm : m < p.k) (t : ℤ) :
    isClockUpTo (m + 1) t S ↔
      isClockUpTo m t S ∨ ∃ s : Fin inst.w, S t = .clock ⟨m, hm⟩ s := by
  unfold isClockUpTo
  cases hSt : S t with
  | payload i => simp
  | clock h s =>
      constructor
      · intro hlt
        by_cases heq : h.val = m
        · right; exact ⟨s, by congr 1; exact Fin.ext heq⟩
        · left; omega
      · rintro (hlt | ⟨s', hs'⟩)
        · omega
        · cases hs'; dsimp only; omega

/-- Lower bound: in any interval of length `w * 2^m` (`m ≤ k`), at least `w * 2^m - w`
    slots are occupied by clocks of level `≤ m`. -/
lemma clockUpTo_lower_bound (hS : PinwheelScheduleOffset (stretchedDeadline inst p.k) S)
    (m : ℕ) (hm : m ≤ p.k) (start : ℤ) :
    inst.w * 2 ^ m - inst.w ≤ countPred (fun t => isClockUpTo m t S) start (inst.w * 2 ^ m) := by
  induction m generalizing start with
  | zero => simp
  | succ m ih =>
      have hm_lt : m < p.k := by omega
      have hlen : inst.w * 2 ^ (m + 1) = inst.w * 2 ^ m + inst.w * 2 ^ m := by
        rw [pow_succ]; ring
      have hdisj : ∀ t : ℤ,
          ¬(isClockUpTo m t S ∧ ∃ s : Fin inst.w, S t = .clock ⟨m, hm_lt⟩ s) := by
        intro t ⟨h1, s, hs⟩
        unfold isClockUpTo at h1
        rw [hs] at h1
        dsimp only at h1; omega
      have hsplit : countPred (fun t => isClockUpTo (m + 1) t S) start (inst.w * 2 ^ (m + 1)) =
          countPred (fun t => isClockUpTo m t S) start (inst.w * 2 ^ (m + 1)) +
          countPred (fun t => ∃ s : Fin inst.w, S t = .clock ⟨m, hm_lt⟩ s) start (inst.w * 2 ^ (m + 1)) := by
        rw [← countPred_add_disjoint start _ hdisj]
        exact countPred_congr fun a _ => isClockUpTo_succ_iff p m hm_lt _
      rw [hsplit, hlen, countPred_add]
      have h1 := ih (by omega) start
      have h2 := ih (by omega) (start + ↑(inst.w * 2 ^ m))
      have hnew : inst.w ≤ countPred (fun t => ∃ s : Fin inst.w, S t = .clock ⟨m, hm_lt⟩ s)
          start (inst.w * 2 ^ m + inst.w * 2 ^ m) := by
        have hsum_eq := countPred_eq_sum_fin_any (fun (s : Fin inst.w) t => S t = .clock ⟨m, hm_lt⟩ s)
          (fun t => ∃ s : Fin inst.w, S t = .clock ⟨m, hm_lt⟩ s) start
          (inst.w * 2 ^ m + inst.w * 2 ^ m)
          (fun _ => Iff.rfl)
          (fun t s₁ s₂ e₁ e₂ => by have := e₁.symm.trans e₂; cases this; rfl)
        rw [hsum_eq]
        calc
          inst.w = ∑ _s : Fin inst.w, (1 : ℕ) := by simp
          _ ≤ ∑ s : Fin inst.w, countPred (fun t => S t = .clock ⟨m, hm_lt⟩ s)
                start (inst.w * 2 ^ m + inst.w * 2 ^ m) := by
                refine Finset.sum_le_sum fun s _ => ?_
                have hdl : stretchedDeadline inst p.k (.clock ⟨m, hm_lt⟩ s) =
                    inst.w * 2 ^ m + inst.w * 2 ^ m := by
                  simp [stretchedDeadline, pow_succ]; ring
                exact countPred_ge_one_of_offset hS _ _ _ (by omega)
      have hw_le : inst.w ≤ inst.w * 2 ^ m :=
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)
      omega

/-- Sum of counts of all individual clocks of level `≤ m` on any interval of length `w * 2^m`. -/
lemma sum_clocks_upTo_eq (m : ℕ) (hm : m ≤ p.k) (start : ℤ) (len : ℕ) :
    ∑ h : Fin m, ∑ s : Fin inst.w,
        countPred (fun t => S t = .clock ⟨h.val, lt_of_lt_of_le h.isLt hm⟩ s) start len =
      countPred (fun t => isClockUpTo m t S) start len := by
  have h1 : countPred (fun t => isClockUpTo m t S) start len =
      countPred (fun t => ∃ q : Fin m × Fin inst.w,
        S t = .clock ⟨q.1.val, lt_of_lt_of_le q.1.isLt hm⟩ q.2) start len :=
    countPred_congr fun a _ => by
      rw [isClockUpTo_iff_exists p m hm]
      exact ⟨fun ⟨h, s, hs⟩ => ⟨(h, s), hs⟩, fun ⟨⟨h, s⟩, hs⟩ => ⟨h, s, hs⟩⟩
  rw [h1]
  have hsum_eq := countPred_eq_sum_fin
    (fun (q : Fin m × Fin inst.w) t => S t = .clock ⟨q.1.val, lt_of_lt_of_le q.1.isLt hm⟩ q.2)
    start len
    (fun t q₁ q₂ e₁ e₂ => by
      have heq : StretchedAgent.clock ⟨q₁.1.val, lt_of_lt_of_le q₁.1.isLt hm⟩ q₁.2 =
          StretchedAgent.clock ⟨q₂.1.val, lt_of_lt_of_le q₂.1.isLt hm⟩ q₂.2 := e₁.symm.trans e₂
      injection heq with h1 h2
      have hval : q₁.1.val = q₂.1.val := by
        have := congrArg (fun x : Fin p.k => x.val) h1
        exact this
      exact Prod.ext (Fin.ext hval) h2)
  rw [hsum_eq, Fintype.sum_prod_type]

/-- Sum of minimum clock counts over levels `1..m` in length `w * 2^m` is `w * 2^m - w`. -/
lemma sum_clock_lower_eq (m : ℕ) :
    ∑ h : Fin m, inst.w * 2 ^ (m - (h.val + 1)) = inst.w * 2 ^ m - inst.w := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hlast : inst.w * 2 ^ (m + 1 - (m + 1)) = inst.w := by simp
      have hrest : ∑ i : Fin m, inst.w * 2 ^ (m + 1 - (i.val + 1)) =
          2 * ∑ i : Fin m, inst.w * 2 ^ (m - (i.val + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : m + 1 - (i.val + 1) = (m - (i.val + 1)) + 1 := by omega
        rw [hsub, pow_succ]; ring
      change (∑ i : Fin m, inst.w * 2 ^ (m + 1 - (i.val + 1))) +
          inst.w * 2 ^ (m + 1 - (m + 1)) = inst.w * 2 ^ (m + 1) - inst.w
      rw [hrest, hlast, ih]
      have hw_le : inst.w ≤ inst.w * 2 ^ m := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)
      have hpow : inst.w * 2 ^ (m + 1) = 2 * (inst.w * 2 ^ m) := by rw [pow_succ]; ring
      omega

/-- Sliding capacity: every `T`-slot interval has at most `w` payloads. -/
lemma payload_count_le_w (hS : PinwheelScheduleOffset (stretchedDeadline inst p.k) S)
    (start : ℤ) :
    countPred (fun t => isPayload t S) start p.T ≤ inst.w := by
  have hcl := clockUpTo_lower_bound p hS p.k le_rfl start
  have hdisj : ∀ t : ℤ, ¬(isPayload t S ∧ isClockUpTo p.k t S) := by
    intro t ⟨hp, hc⟩
    unfold isPayload at hp; unfold isClockUpTo at hc
    cases hSt : S t <;> rw [hSt] at hp hc <;> simp_all
  have htot : countPred (fun t => isPayload t S ∨ isClockUpTo p.k t S) start p.T = p.T := by
    have hiff : ∀ a < p.T, (isPayload (start + a) S ∨ isClockUpTo p.k (start + a) S) ↔ True := by
      intro a _
      unfold isPayload isClockUpTo
      cases hSt : S (start + a) with
      | payload _ => simp
      | clock h _ => simp [h.isLt]
    rw [countPred_congr (Q := fun _ => True) hiff, countPred_true]
  rw [countPred_add_disjoint start p.T hdisj] at htot
  have hw_le : inst.w ≤ p.T := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos p.k)
  change countPred (fun t => isPayload t S) start (inst.w * 2 ^ p.k) ≤ inst.w
  change countPred (fun t => isPayload t S) start (inst.w * 2 ^ p.k) +
      countPred (fun t => isClockUpTo p.k t S) start (inst.w * 2 ^ p.k) = inst.w * 2 ^ p.k at htot
  omega

/-- Strict sliding capacity: if one clock of level `≤ k` appears strictly more often
    than its lower bound `T / c` in `[start, start + T)`, then that interval contains
    strictly fewer than `w` payloads. -/
lemma payload_count_lt_w_of_extra_clock
    (hS : PinwheelScheduleOffset (stretchedDeadline inst p.k) S)
    (start : ℤ) (h₀ : Fin p.k) (s₀ : Fin inst.w)
    (hextra : 2 ^ (p.k - (h₀.val + 1)) + 1 ≤
      countPred (fun t => S t = .clock h₀ s₀) start p.T) :
    countPred (fun t => isPayload t S) start p.T < inst.w := by
  have hlb : ∀ (h : Fin p.k) (s : Fin inst.w),
      2 ^ (p.k - (h.val + 1)) ≤ countPred (fun t => S t = .clock h s) start p.T := by
    intro h s
    have heq : p.T = 2 ^ (p.k - (h.val + 1)) * stretchedDeadline inst p.k (.clock h s) := by
      simp only [StretchParams.T, stretchedDeadline]
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel h.isLt]
    rw [heq]
    exact countPred_ge_mul_of_offset hS (.clock h s) start _
  have hsum_gt : p.T - inst.w + 1 ≤ countPred (fun t => isClockUpTo p.k t S) start p.T := by
    rw [← sum_clocks_upTo_eq p p.k le_rfl start p.T]
    have hge_inner : ∀ h : Fin p.k,
        inst.w * 2 ^ (p.k - (h.val + 1)) + (if h = h₀ then 1 else 0) ≤
          ∑ s : Fin inst.w, countPred (fun t => S t = .clock h s) start p.T := by
      intro h
      by_cases hh : h = h₀
      · subst hh
        simp only [↓reduceIte]
        have := Finset.sum_le_sum (s := Finset.univ.erase s₀) (fun (s : Fin inst.w) _ => hlb h s)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
        have hconst : ∑ _s ∈ Finset.univ.erase s₀, 2 ^ (p.k - (h.val + 1)) =
            (inst.w - 1) * 2 ^ (p.k - (h.val + 1)) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ s₀)]
        have hlo : (inst.w - 1) * 2 ^ (p.k - (h.val + 1)) ≤
            ∑ s ∈ Finset.univ.erase s₀, countPred (fun t => S t = .clock h s) start p.T := by
          calc (inst.w - 1) * 2 ^ (p.k - (h.val + 1))
              = ∑ _s ∈ Finset.univ.erase s₀, 2 ^ (p.k - (h.val + 1)) := hconst.symm
            _ ≤ _ := this
        have hw1 : inst.w * 2 ^ (p.k - (h.val + 1)) =
            2 ^ (p.k - (h.val + 1)) + (inst.w - 1) * 2 ^ (p.k - (h.val + 1)) := by
          have := inst.hw
          calc inst.w * 2 ^ (p.k - (h.val + 1))
              = (1 + (inst.w - 1)) * 2 ^ (p.k - (h.val + 1)) := by congr 1; omega
            _ = 2 ^ (p.k - (h.val + 1)) + (inst.w - 1) * 2 ^ (p.k - (h.val + 1)) := by ring
        omega
      · simp only [hh, ↓reduceIte, add_zero]
        calc inst.w * 2 ^ (p.k - (h.val + 1))
            = ∑ _s : Fin inst.w, 2 ^ (p.k - (h.val + 1)) := by simp
          _ ≤ _ := Finset.sum_le_sum fun s _ => hlb h s
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p.k))) fun h _ => hge_inner h
    rw [Finset.sum_add_distrib, sum_clock_lower_eq] at hsum
    have hite : ∑ h : Fin p.k, (if h = h₀ then (1 : ℕ) else 0) = 1 := by simp
    rw [hite] at hsum
    exact hsum
  have hdisj : ∀ t : ℤ, ¬(isPayload t S ∧ isClockUpTo p.k t S) := by
    intro t ⟨hp, hc⟩
    unfold isPayload at hp; unfold isClockUpTo at hc
    cases hSt : S t <;> rw [hSt] at hp hc <;> simp_all
  have htot : countPred (fun t => isPayload t S ∨ isClockUpTo p.k t S) start p.T = p.T := by
    have hiff : ∀ a < p.T, (isPayload (start + a) S ∨ isClockUpTo p.k (start + a) S) ↔ True := by
      intro a _
      unfold isPayload isClockUpTo
      cases hSt : S (start + a) with
      | payload _ => simp
      | clock h _ => simp [h.isLt]
    rw [countPred_congr (Q := fun _ => True) hiff, countPred_true]
  rw [countPred_add_disjoint start p.T hdisj] at htot
  have hw_le : inst.w ≤ p.T := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos p.k)
  omega

/-- Clean cut predicate: tails of length `D` of days `-1` through `-B`
    contain no payload. -/
def isCleanCut (u : ℤ) (S : ℤ → StretchedAgent inst.m inst.w p.k) : Prop :=
  ∀ (a : ℕ), a < p.B → ∀ (q : ℕ), 1 ≤ q → q ≤ p.D → ¬isPayload (u - a * p.T - q) S

/-- Number of appearances of payload `i` on day `z` relative to cut `u`. -/
def dayPayloadCount (u : ℤ) (S : ℤ → StretchedAgent inst.m inst.w p.k)
    (i : Fin inst.m) (z : ℤ) : ℕ :=
  countPred (fun t => S t = .payload i) (u + z * p.T) p.T

/-- At any clean cut `u`, finite saturation yields BOTH:
    (1) Day 0 has exactly `w` payloads, and
    (2) Every payload `i` appears exactly once in the `b_i` days `[-(b_i-1), 0]`. -/
lemma cleanCut_saturation (hS : PinwheelScheduleOffset (stretchedDeadline inst p.k) S)
    {u : ℤ} (hclean : isCleanCut p u S) :
    (∑ i : Fin inst.m, dayPayloadCount p u S i 0 = inst.w) ∧
    (∀ i : Fin inst.m, ∑ a : Fin (inst.b i), dayPayloadCount p u S i (-(a.val : ℤ)) = 1) := by
  let Y : Fin inst.m → ℕ → ℕ := fun i l => dayPayloadCount p u S i (-(l : ℤ))
  have hcap : ∀ l < 1 + ∑ i : Fin inst.m, (inst.b i - 1), ∑ i : Fin inst.m, Y i l ≤ inst.w := by
    intro l _
    change ∑ i : Fin inst.m, countPred (fun t => S t = .payload i) (u + -(l : ℤ) * p.T) p.T ≤ inst.w
    have hsum_eq := countPred_eq_sum_fin_any
      (fun (i : Fin inst.m) t => S t = .payload i)
      (fun t => isPayload t S) (u + -(l : ℤ) * p.T) p.T
      (fun t => by unfold isPayload; cases hSt : S t <;> simp)
      (fun t i j e₁ e₂ => by cases e₁.symm.trans e₂; rfl)
    calc ∑ i : Fin inst.m, countPred (fun t => S t = .payload i) (u + -(l : ℤ) * p.T) p.T
        = countPred (fun t => isPayload t S) (u + -(l : ℤ) * p.T) p.T := hsum_eq.symm
      _ ≤ inst.w := payload_count_le_w p hS _
  have hwin : ∀ (i : Fin inst.m) (j : ℕ), j + inst.b i ≤ 1 + ∑ h : Fin inst.m, (inst.b h - 1) →
      1 ≤ ∑ a : Fin (inst.b i), Y i (j + a.val) := by
    intro i j hj
    let v : ℤ := u - ((j + inst.b i - 1 : ℕ) : ℤ) * p.T
    have hsum_eq : ∑ a : Fin (inst.b i), Y i (j + a.val) =
        countPred (fun t => S t = .payload i) v (inst.b i * p.T) := by
      rw [countPred_mul, Fin.sum_univ_eq_sum_range (fun a => Y i (j + a)) (inst.b i)]
      symm
      calc ∑ a ∈ Finset.range (inst.b i),
              countPred (fun t => S t = .payload i) (v + a * p.T) p.T
          = ∑ a ∈ Finset.range (inst.b i),
              countPred (fun t => S t = .payload i)
                (u + -((j + (inst.b i - 1 - a) : ℕ) : ℤ) * p.T) p.T := by
              refine Finset.sum_congr rfl fun a ha => ?_
              have hlt : a < inst.b i := Finset.mem_range.mp ha
              have hbi : 1 ≤ inst.b i := inst.hb i
              congr 1; dsimp only [v]
              have hsub1 : ((j + inst.b i - 1 : ℕ) : ℤ) = (j : ℤ) + inst.b i - 1 := by omega
              have hsub2 : ((j + (inst.b i - 1 - a) : ℕ) : ℤ) = (j : ℤ) + inst.b i - 1 - a := by omega
              rw [hsub1, hsub2]; ring
        _ = ∑ a ∈ Finset.range (inst.b i), Y i (j + a) := by
              rw [← Finset.sum_range_reflect (fun a => Y i (j + a)) (inst.b i)]
              rfl
    rw [hsum_eq]
    obtain ⟨off, hoff_lt, hoff_hit⟩ := hS (.payload i) (v - inst.d i)
    have hdl : stretchedDeadline inst p.k (.payload i) = p.T * inst.b i + inst.d i := rfl
    rw [hdl] at hoff_lt
    -- The hit cannot lie in the clean tail `[v - d_i, v)`.
    have hge_d : inst.d i ≤ off := by
      by_contra hlt
      let q : ℕ := inst.d i - off
      have hq1 : 1 ≤ q := by omega
      have hqD : q ≤ p.D := (Nat.sub_le _ _).trans (p.hd_le i)
      have hjb_lt : j + inst.b i - 1 < p.B := by
        unfold StretchParams.B dailyB; have := inst.hb i; omega
      have hnot := hclean (j + inst.b i - 1) hjb_lt q hq1 hqD
      have hpos : u - ↑(j + inst.b i - 1) * ↑p.T - ↑q = v - ↑(inst.d i) + ↑off := by
        dsimp only [v, q]; omega
      rw [hpos] at hnot
      exact hnot (by unfold isPayload; rw [hoff_hit]; trivial)
    refine (countPred_pos_iff _ _ _).mpr ⟨off - inst.d i, ?_, ?_⟩
    · have : p.T * inst.b i = inst.b i * p.T := mul_comm _ _
      omega
    · have : v + ↑(off - inst.d i) = v - ↑(inst.d i) + ↑off := by omega
      rwa [this]
  have hres := finite_saturation inst.b inst.hb inst.w inst.hsat Y hcap hwin
  exact ⟨hres.1, fun i => hres.2 i⟩

/-- Rigidity of every clock through level `r`: every `c_h`-window contains exactly one hit. -/
lemma clock_rigidity_count_eq_one
    (hS : PinwheelScheduleOffset (stretchedDeadline inst p.k) S)
    (h₀ : Fin p.k) (hh₀ : h₀.val < p.r) (s₀ : Fin inst.w) (s : ℤ) :
    countPred (fun t => S t = .clock h₀ s₀) s (inst.w * 2 ^ (h₀.val + 1)) = 1 := by
  set c := inst.w * 2 ^ (h₀.val + 1) with hc_def
  have hdl : stretchedDeadline inst p.k (.clock h₀ s₀) = c := rfl
  have hge1 : 1 ≤ countPred (fun t => S t = .clock h₀ s₀) s c :=
    countPred_ge_one_of_offset hS (.clock h₀ s₀) s c (by omega)
  by_contra hne1
  have hge2 : 2 ≤ countPred (fun t => S t = .clock h₀ s₀) s c := by omega
  -- Extract two distinct hits t₁ < t₂ in [s, s + c).
  have hcard : 2 ≤ ((Finset.range c).filter (fun a : ℕ => S (s + a) = .clock h₀ s₀)).card := by
    have heq := countPred_eq_card_filter (fun t => S t = .clock h₀ s₀) s c
    rw [← heq]; exact hge2
  obtain ⟨a₁, ha₁, a₂, ha₂, hane⟩ := Finset.one_lt_card.mp (by omega : 1 < ((Finset.range c).filter (fun a : ℕ => S (s + a) = .clock h₀ s₀)).card)
  wlog hlt : a₁ < a₂ generalizing a₁ a₂
  · exact this a₂ ha₂ a₁ ha₁ hane.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hane.symm)
  have ht₁ : S (s + a₁) = .clock h₀ s₀ := (Finset.mem_filter.mp ha₁).2
  have ht₂ : S (s + a₂) = .clock h₀ s₀ := (Finset.mem_filter.mp ha₂).2
  have ha₂_lt : a₂ < c := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
  set t₀ : ℤ := s + a₁
  have htwo : 2 ≤ countPred (fun t => S t = .clock h₀ s₀) t₀ c :=
    countPred_ge_two_of_two_hits (by omega : t₀ < s + a₂) (by omega : s + a₂ < t₀ + c) ht₁ ht₂
  -- m = T / c cuts u_j = t₀ - j * c all fail cleanliness.
  set m : ℕ := p.T / c with hm_def
  have hc_pos : 1 ≤ c := Nat.mul_pos inst.hw (Nat.two_pow_pos _)
  have hc_le_H : c ≤ p.H := by
    unfold StretchParams.H
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hm_eq : m = 2 ^ (p.k - (h₀.val + 1)) := by
    exact StretchParams.clock_div_level (inst := inst) (by omega)
  have hT_eq_mc : p.T = m * c := by
    rw [hm_eq, hc_def, StretchParams.T, mul_left_comm, ← pow_add, Nat.sub_add_cancel h₀.isLt]
  have hTH_le_m : p.T / p.H ≤ m := by
    rw [hm_eq]
    have hdiv : p.T / p.H = 2 ^ (p.k - p.r) := StretchParams.clock_div_level (inst := inst) p.hr_le_k
    rw [hdiv]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hbad : ∀ j ∈ Finset.range m, ¬isCleanCut p (t₀ - j * c) S := by
    intro j hj hclean
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hextra : m + 1 ≤ countPred (fun t => S t = .clock h₀ s₀) (t₀ - j * c) p.T := by
      rw [hT_eq_mc, countPred_mul]
      have hge_each : ∀ i ∈ Finset.range m,
          1 ≤ countPred (fun t => S t = .clock h₀ s₀) (t₀ - j * c + i * c) c :=
        fun i _ => countPred_ge_one_of_offset hS (.clock h₀ s₀) _ c (by omega)
      have hblock_j : 2 ≤ countPred (fun t => S t = .clock h₀ s₀) (t₀ - j * c + j * c) c := by
        simpa using htwo
      rw [← Finset.add_sum_erase _ _ hj]
      have herase := Finset.sum_le_sum (s := (Finset.range m).erase j) (fun i hi =>
        hge_each i (Finset.mem_of_mem_erase hi))
      have hcard_er : ∑ _i ∈ (Finset.range m).erase j, (1 : ℕ) = m - 1 := by
        simp [Finset.card_erase_of_mem hj]
      rw [hcard_er] at herase
      omega
    have hlt_w := payload_count_lt_w_of_extra_clock p hS (t₀ - j * c) h₀ s₀ (by rwa [← hm_eq])
    have heq_w := (cleanCut_saturation p hS hclean).1
    have hsum_eq : ∑ i : Fin inst.m, dayPayloadCount p (t₀ - j * c) S i 0 =
        countPred (fun t => isPayload t S) (t₀ - j * c) p.T := by
      unfold dayPayloadCount
      simp only [zero_mul, add_zero]
      have h := countPred_eq_sum_fin_any (fun (i : Fin inst.m) t => S t = .payload i)
        (fun t => isPayload t S) (t₀ - j * c) p.T
        (fun t => by unfold isPayload; cases hSt : S t <;> simp)
        (fun t i j e₁ e₂ => by cases e₁.symm.trans e₂; rfl)
      exact h.symm
    rw [hsum_eq] at heq_w
    omega
  -- Union bound over (a, q) ∈ [0, B) × [1, D] gives at most B * D * w bad indices.
  have hbad_mem : ∀ j ∈ Finset.range m,
      ∃ x ∈ (Finset.range p.B) ×ˢ (Finset.Icc 1 p.D),
        isPayload (t₀ - j * c - x.1 * p.T - x.2) S := by
    intro j hj
    have hnc := hbad j hj
    unfold isCleanCut at hnc
    push Not at hnc
    obtain ⟨a, ha, q, hq1, hqD, hp⟩ := hnc
    exact ⟨(a, q), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_Icc.mpr ⟨hq1, hqD⟩⟩, hp⟩
  have hcard_bad_one : ∀ x ∈ (Finset.range p.B) ×ˢ (Finset.Icc 1 p.D),
      ((Finset.range m).filter (fun j : ℕ => isPayload (t₀ - j * c - x.1 * p.T - x.2) S)).card ≤ inst.w := by
    rintro ⟨a, q⟩ _
    let base : ℤ := t₀ - (m - 1 : ℕ) * c - a * p.T - q
    have hcap := payload_count_le_w p hS base
    rw [countPred_eq_card_filter] at hcap
    refine le_trans ?_ hcap
    let f : ℕ → ℕ := fun j => (m - 1 - j) * c
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro j hj
      obtain ⟨hj_lt, hp⟩ := Finset.mem_filter.mp hj
      have hj_lt' : j < m := Finset.mem_range.mp hj_lt
      have hm_pos : 1 ≤ m := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · rw [hT_eq_mc]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hc_pos
      · have hpos : base + ↑(f j) = t₀ - ↑j * ↑c - ↑a * ↑p.T - ↑q := by
          dsimp only [base, f]
          push_cast
          have hsub1 : (↑(m - 1 - j) : ℤ) = ↑m - 1 - ↑j := by omega
          have hsub2 : (↑(m - 1) : ℤ) = ↑m - 1 := by omega
          rw [hsub1, hsub2]; ring
        rwa [hpos]
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < m := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2 : j₂ < m := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      have hsub : m - 1 - j₁ = m - 1 - j₂ := Nat.eq_of_mul_eq_mul_right hc_pos heq
      omega
  have hcover : Finset.range m ⊆
      ((Finset.range p.B) ×ˢ (Finset.Icc 1 p.D)).biUnion
        (fun x => (Finset.range m).filter (fun j : ℕ => isPayload (t₀ - j * c - x.1 * p.T - x.2) S)) := by
    intro j hj
    obtain ⟨x, hx, hp⟩ := hbad_mem j hj
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hj, hp⟩⟩
  have htotal_le : m ≤ p.B * p.D * inst.w := by
    calc m = (Finset.range m).card := by simp
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ ∑ x ∈ (Finset.range p.B) ×ˢ (Finset.Icc 1 p.D),
            ((Finset.range m).filter (fun j : ℕ => isPayload (t₀ - j * c - x.1 * p.T - x.2) S)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ (Finset.range p.B) ×ˢ (Finset.Icc 1 p.D), inst.w :=
            Finset.sum_le_sum hcard_bad_one
      _ = ((Finset.range p.B) ×ˢ (Finset.Icc 1 p.D)).card * inst.w := by simp
      _ = p.B * p.D * inst.w := by simp [Finset.card_product]
  have hBwD_lt_m : p.B * inst.w * p.D < m := lt_of_lt_of_le p.BwD_lt_T_div_H hTH_le_m
  have : p.B * p.D * inst.w = p.B * inst.w * p.D := by ring
  omega

/-- Every clock through level `r` is `H`-periodic. -/
lemma clock_H_periodic (hS : PinwheelScheduleOffset (stretchedDeadline inst p.k) S)
    (h₀ : Fin p.k) (hh₀ : h₀.val < p.r) (s₀ : Fin inst.w) (t : ℤ) :
    S (t + p.H) = .clock h₀ s₀ ↔ S t = .clock h₀ s₀ := by
  have hc_pos : 1 ≤ inst.w * 2 ^ (h₀.val + 1) := p.clock_pos h₀
  have hstep := periodic_step_of_countPred_eq_one hc_pos
    (clock_rigidity_count_eq_one p hS h₀ hh₀ s₀)
  have hper := periodic_int_of_step (P := fun t => S t = .clock h₀ s₀) hstep t (2 ^ (p.r - (h₀.val + 1)) : ℤ)
  have hmul : (2 ^ (p.r - (h₀.val + 1)) : ℤ) * ((inst.w * 2 ^ (h₀.val + 1) : ℕ) : ℤ) = (p.H : ℤ) := by
    have : 2 ^ (p.r - (h₀.val + 1)) * (inst.w * 2 ^ (h₀.val + 1)) = p.H := by
      unfold StretchParams.H
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (by omega : h₀.val + 1 ≤ p.r)]
    exact_mod_cast this
  rwa [hmul] at hper

/-- Existence of a universal clean cut `u` such that `u + z * T` is clean for ALL `z : ℤ`. -/
lemma exists_universal_clean_cut
    (hS : PinwheelScheduleOffset (stretchedDeadline inst p.k) S) :
    ∃ u : ℤ, ∀ z : ℤ, isCleanCut p (u + z * p.T) S := by
  let R : ℤ → Prop := fun t => ¬isClockUpTo p.r t S
  have hR_per : ∀ t : ℤ, R (t + p.H) ↔ R t := by
    intro t
    refine not_congr ?_
    rw [isClockUpTo_iff_exists p p.r p.hr_le_k, isClockUpTo_iff_exists p p.r p.hr_le_k]
    constructor
    · rintro ⟨h, s, hs⟩
      exact ⟨h, s, (clock_H_periodic p hS ⟨h.val, lt_of_lt_of_le h.isLt p.hr_le_k⟩ h.isLt s t).mp hs⟩
    · rintro ⟨h, s, hs⟩
      exact ⟨h, s, (clock_H_periodic p hS ⟨h.val, lt_of_lt_of_le h.isLt p.hr_le_k⟩ h.isLt s t).mpr hs⟩
  have hR_count : ∀ start : ℤ, countPred R start p.H = inst.w := by
    intro start
    have hclock_eq : countPred (fun t => isClockUpTo p.r t S) start p.H = p.H - inst.w := by
      rw [← sum_clocks_upTo_eq p p.r p.hr_le_k start p.H]
      have hterm : ∀ (h : Fin p.r) (s : Fin inst.w),
          countPred (fun t => S t = .clock ⟨h.val, lt_of_lt_of_le h.isLt p.hr_le_k⟩ s) start p.H =
            2 ^ (p.r - (h.val + 1)) := by
        intro h s
        have hHeq : p.H = 2 ^ (p.r - (h.val + 1)) * (inst.w * 2 ^ (h.val + 1)) := by
          unfold StretchParams.H
          rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel h.isLt]
        rw [hHeq, countPred_mul]
        have heach := fun j => clock_rigidity_count_eq_one p hS
          ⟨h.val, lt_of_lt_of_le h.isLt p.hr_le_k⟩ h.isLt s (start + j * (inst.w * 2 ^ (h.val + 1)))
        simp [heach]
      calc ∑ h : Fin p.r, ∑ s : Fin inst.w,
              countPred (fun t => S t = .clock ⟨h.val, lt_of_lt_of_le h.isLt p.hr_le_k⟩ s) start p.H
          = ∑ h : Fin p.r, ∑ _s : Fin inst.w, 2 ^ (p.r - (h.val + 1)) := by
              refine Finset.sum_congr rfl fun h _ =>
                Finset.sum_congr rfl fun s _ => hterm h s
        _ = ∑ h : Fin p.r, inst.w * 2 ^ (p.r - (h.val + 1)) := by
              refine Finset.sum_congr rfl fun h _ => by simp
        _ = p.H - inst.w := sum_clock_lower_eq p.r
    have hdisj : ∀ t : ℤ, ¬(R t ∧ isClockUpTo p.r t S) := fun t ⟨h1, h2⟩ => h1 h2
    have htot : countPred (fun t => R t ∨ isClockUpTo p.r t S) start p.H = p.H := by
      have hiff : ∀ a < p.H, (R (start + a) ∨ isClockUpTo p.r (start + a) S) ↔ True :=
        fun a _ => iff_of_true (Classical.em (isClockUpTo p.r (start + a) S)).symm trivial
      rw [countPred_congr (Q := fun _ => True) hiff, countPred_true]
    rw [countPred_add_disjoint start p.H hdisj, hclock_eq] at htot
    have hw_le : inst.w ≤ p.H := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos p.r)
    omega
  -- Among u ∈ [0, H), at most w * D < H fail R(u - q) for some 1 ≤ q ≤ D.
  let badSet := (Finset.Icc 1 p.D).biUnion (fun q => (Finset.range p.H).filter (fun u : ℕ => R (u - q)))
  have hbad_card : badSet.card ≤ p.D * inst.w := by
    calc badSet.card
        ≤ ∑ q ∈ Finset.Icc 1 p.D, ((Finset.range p.H).filter (fun u : ℕ => R (u - q))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Finset.Icc 1 p.D, inst.w := by
            refine Finset.sum_le_sum fun q _ => ?_
            have h := hR_count (-(q : ℤ))
            rw [countPred_eq_card_filter] at h
            have heq : (Finset.range p.H).filter (fun u : ℕ => R (u - q)) =
                (Finset.range p.H).filter (fun u : ℕ => R (-(q : ℤ) + u)) := by
              refine Finset.filter_congr fun u _ => ?_
              have : (u : ℤ) - q = -(q : ℤ) + u := by ring
              rw [this]
            rw [heq, h]
      _ = p.D * inst.w := by simp
  have hlt : badSet.card < (Finset.range p.H).card := by
    have := p.hH_gt
    unfold StretchParams.H
    simp only [Finset.card_range]
    have : p.D * inst.w = inst.w * p.D := mul_comm _ _
    omega
  have hne : ((Finset.range p.H) \ badSet).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.range p.H ⊆ badSet := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨u, hu⟩ := hne
  have hu_lt : u < p.H := Finset.mem_range.mp (Finset.mem_sdiff.mp hu).1
  have hu_good : ∀ q : ℕ, 1 ≤ q → q ≤ p.D → ¬R (u - q) := by
    intro q hq1 hqD hR
    apply (Finset.mem_sdiff.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqD⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, hR⟩⟩
  refine ⟨u, fun z a _ q hq1 hqD hpay => ?_⟩
  obtain ⟨kT, hkT⟩ := p.H_dvd_T
  have hshift : ((u : ℤ) + z * p.T - a * p.T - q) = ((u : ℤ) - q) + ((z - a) * kT) * p.H := by
    have hT' : (p.T : ℤ) = (p.H : ℤ) * (kT : ℤ) := by exact_mod_cast hkT
    rw [hT']; ring
  have hR_neg : ¬R ((u : ℤ) + z * p.T - a * p.T - q) := by
    rw [hshift, periodic_int_of_step hR_per]
    exact hu_good q hq1 hqD
  have hcl : isClockUpTo p.r ((u : ℤ) + z * p.T - a * p.T - q) S := by
    exact Classical.not_not.mp hR_neg
  unfold isPayload at hpay; unfold isClockUpTo at hcl
  cases hSt : S ((u : ℤ) + z * p.T - a * p.T - q) <;> rw [hSt] at hpay hcl <;> simp_all

/-- Extract an `OrdinaryDailySchedule` from any feasible stretched pinwheel schedule. -/
theorem soundness_daily_of_pinwheel
    (hS : PinwheelScheduleOffset (stretchedDeadline inst p.k) S) :
    Nonempty (OrdinaryDailySchedule inst) := by
  obtain ⟨u, huniv⟩ := exists_universal_clean_cut p hS
  have hsat_z : ∀ z : ℤ,
      (∑ i : Fin inst.m, dayPayloadCount p u S i z = inst.w) ∧
      (∀ i : Fin inst.m, ∑ a : Fin (inst.b i), dayPayloadCount p u S i (z - a.val) = 1) := by
    intro z
    have := cleanCut_saturation p hS (huniv z)
    have hshift : ∀ (i : Fin inst.m) (t : ℤ),
        dayPayloadCount p (u + z * p.T) S i t = dayPayloadCount p u S i (z + t) := by
      intro i t
      unfold dayPayloadCount
      congr 1; ring
    refine ⟨?_, fun i => ?_⟩
    · simpa [hshift] using this.1
    · simpa [hshift, sub_eq_add_neg] using this.2 i
  -- For each payload i, its day count N_i(z) is in {0, 1} and has exact period b_i.
  have hcount_eq_one : ∀ (i : Fin inst.m) (z : ℤ),
      countPred (fun t : ℤ => dayPayloadCount p u S i t = 1) z (inst.b i) = 1 := by
    intro i z
    have h1 : (∀ i : Fin inst.m, ∑ a : Fin (inst.b i), dayPayloadCount p u S i (z + a.val) = 1) := by
      intro i; exact (by
        have hwin := (hsat_z (z + inst.b i - 1)).2 i
        rw [Fin.sum_univ_eq_sum_range (fun a => dayPayloadCount p u S i (z + a)) (inst.b i)]
        rw [Fin.sum_univ_eq_sum_range (fun a => dayPayloadCount p u S i (z + inst.b i - 1 - a)) (inst.b i)] at hwin
        rw [← Finset.sum_range_reflect (fun a => dayPayloadCount p u S i (z + a)) (inst.b i)]
        rw [← hwin]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hlt : a < inst.b i := Finset.mem_range.mp ha
        congr 1; omega)
    have hsum_eq := h1 i
    have hpos_ex : ∃ a₀ : Fin (inst.b i), 1 ≤ dayPayloadCount p u S i (z + a₀.val) := by
      by_contra hnone
      push Not at hnone
      have hz : ∑ a : Fin (inst.b i), dayPayloadCount p u S i (z + a.val) = 0 :=
        Finset.sum_eq_zero fun a _ => by have := hnone a; omega
      omega
    obtain ⟨a₀, ha₀_ge⟩ := hpos_ex
    have ha₀_eq : dayPayloadCount p u S i (z + a₀.val) = 1 := by
      have hle : dayPayloadCount p u S i (z + a₀.val) ≤
          ∑ a : Fin (inst.b i), dayPayloadCount p u S i (z + a.val) :=
        Finset.single_le_sum (f := fun a : Fin (inst.b i) => dayPayloadCount p u S i (z + a.val))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a₀)
      omega
    have hrest_zero : ∀ a : Fin (inst.b i), a ≠ a₀ → dayPayloadCount p u S i (z + a.val) = 0 := by
      intro a hne
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun x : Fin (inst.b i) => dayPayloadCount p u S i (z + x.val)) (Finset.mem_univ a₀)).symm
      rw [hsum_eq, ha₀_eq] at hsplit
      have hsum0 : ∑ x ∈ Finset.univ.erase a₀, dayPayloadCount p u S i (z + x.val) = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hsum0) a (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩)
    rw [countPred_eq_one_iff]
    refine ⟨a₀.val, ⟨a₀.isLt, ha₀_eq⟩, ?_⟩
    intro a ⟨ha_lt, ha_eq⟩
    by_contra hne
    have h0 := hrest_zero ⟨a, ha_lt⟩ (fun heq => hne (congrArg Fin.val heq))
    dsimp only at h0
    omega
  -- Extract unique phase in [0, b_i) for each i.
  have hphase_ex : ∀ i : Fin inst.m,
      ∃ r : ℤ, 0 ≤ r ∧ r < inst.b i ∧
        ∀ z : ℤ, dayPayloadCount p u S i z = 1 ↔ z % (inst.b i : ℤ) = r := by
    intro i
    obtain ⟨r, ⟨hr0, hr1, hr⟩, _⟩ := unique_mod_of_countPred_eq_one (inst.hb i) (hcount_eq_one i)
    exact ⟨r, hr0, hr1, hr⟩
  choose phase hphase_lo hphase_hi hphase_iff using hphase_ex
  -- For each day z, let Pset z be the Finset of w payload offsets in [0, T).
  let Pset : ℤ → Finset ℕ := fun z => (Finset.range p.T).filter (fun a : ℕ => isPayload (u + z * p.T + a) S)
  have hPset_card : ∀ z : ℤ, (Pset z).card = inst.w := by
    intro z
    have hcard_eq : (Pset z).card = countPred (fun t => isPayload t S) (u + z * p.T) p.T :=
      (countPred_eq_card_filter (fun t => isPayload t S) (u + z * p.T) p.T).symm
    rw [hcard_eq]
    have hsum := (hsat_z z).1
    unfold dayPayloadCount at hsum
    have h := countPred_eq_sum_fin_any (fun (i : Fin inst.m) t => S t = .payload i)
      (fun t => isPayload t S) (u + z * p.T) p.T
      (fun t => by unfold isPayload; cases hSt : S t <;> simp)
      (fun t i j e₁ e₂ => by cases e₁.symm.trans e₂; rfl)
    rw [← h] at hsum
    exact hsum
  -- Rank function: P z r is the r-th smallest payload offset on day z.
  let P : ℤ → Fin inst.w → ℕ := fun z r =>
    ((Pset z).orderEmbOfFin (hPset_card z) r)
  have hP_lt_T : ∀ z r, P z r < p.T := fun z r =>
    Finset.mem_range.mp (Finset.mem_filter.mp ((Pset z).orderEmbOfFin_mem (hPset_card z) r)).1
  have hP_mem : ∀ z r, isPayload (u + z * p.T + P z r) S := fun z r =>
    (Finset.mem_filter.mp ((Pset z).orderEmbOfFin_mem (hPset_card z) r)).2
  have hP_lt_T_sub_D : ∀ z r, P z r + p.D < p.T := by
    intro z r
    by_contra hge
    have hlt := hP_lt_T z r
    let q : ℕ := p.T - P z r
    have hq1 : 1 ≤ q := by omega
    have hqD : q ≤ p.D := by omega
    have hnot := huniv (z + 1) 0 p.B_pos q hq1 hqD
    have hpos : u + (z + 1) * ↑p.T - ↑(0 : ℕ) * ↑p.T - ↑q = u + z * ↑p.T + ↑(P z r) := by
      dsimp only [q]
      have hsub : (↑(p.T - P z r) : ℤ) = (p.T : ℤ) - (P z r : ℤ) := by omega
      rw [hsub]; push_cast; ring
    rw [hpos] at hnot
    exact hnot (hP_mem z r)
  have hP_strictMono : ∀ z, StrictMono (P z) := fun z =>
    ((Pset z).orderEmbOfFin (hPset_card z)).strictMono
  have hP_spacing : ∀ z (r₁ r₂ : Fin inst.w), r₁.val ≤ r₂.val →
      P z r₁ + (r₂.val - r₁.val) ≤ P z r₂ := by
    intro z r₁ r₂ hle
    have hmono := hP_strictMono z
    -- By induction on d = r₂ - r₁
    have haux : ∀ d : ℕ, (hd : r₁.val + d < inst.w) → P z r₁ + d ≤ P z ⟨r₁.val + d, hd⟩ := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 : P z ⟨r₁.val + d, by omega⟩ < P z ⟨r₁.val + (d + 1), hd⟩ :=
            hmono (by show r₁.val + d < r₁.val + (d + 1); omega)
          omega
    have haux' := haux (r₂.val - r₁.val) (by omega)
    have hfin : (⟨r₁.val + (r₂.val - r₁.val), by omega⟩ : Fin inst.w) = r₂ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin] at haux'
    exact haux'
  -- Rank monotonicity: P z r ≤ P (z + 1) r.
  have hP_mono_day : ∀ (z : ℤ) (r : Fin inst.w), P z r ≤ P (z + 1) r := by
    intro z r
    by_contra hlt
    have hlt' : P (z + 1) r < P z r := by omega
    let start : ℤ := u + z * p.T + P z r
    have hcap := payload_count_le_w p hS start
    rw [countPred_eq_card_filter] at hcap
    -- Collect (w - r) payloads on day z (ranks ≥ r) and (r + 1) payloads on day z+1 (ranks ≤ r).
    let A₁ : Finset ℕ := (Finset.univ.filter (fun r' : Fin inst.w => r.val ≤ r'.val)).image
      (fun r' => P z r' - P z r)
    let A₂ : Finset ℕ := (Finset.univ.filter (fun r' : Fin inst.w => r'.val ≤ r.val)).image
      (fun r' => p.T + P (z + 1) r' - P z r)
    let F := (Finset.range p.T).filter (fun a : ℕ => isPayload (start + a) S)
    have hA₁_sub : A₁ ⊆ F := by
      intro x hx
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hx
      have hge : r.val ≤ r'.val := (Finset.mem_filter.mp hr').2
      have hple : P z r ≤ P z r' := (hP_strictMono z).monotone hge
      have hplt := hP_lt_T z r'
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hpos : start + ↑(P z r' - P z r) = u + z * p.T + P z r' := by
        dsimp only [start]; have hsub : (↑(P z r' - P z r) : ℤ) = P z r' - P z r := by omega
        rw [hsub]; ring
      rw [hpos]; exact hP_mem z r'
    have hA₂_sub : A₂ ⊆ F := by
      intro x hx
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hx
      have hle : r'.val ≤ r.val := (Finset.mem_filter.mp hr').2
      have hple : P (z + 1) r' ≤ P (z + 1) r := (hP_strictMono (z + 1)).monotone hle
      have hplt_r := hP_lt_T z r
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hpos : start + ↑(p.T + P (z + 1) r' - P z r) = u + (z + 1) * p.T + P (z + 1) r' := by
        dsimp only [start]
        have hsub : (↑(p.T + P (z + 1) r' - P z r) : ℤ) = p.T + P (z + 1) r' - P z r := by
          have := hP_lt_T z r; omega
        rw [hsub]; ring
      rw [hpos]; exact hP_mem (z + 1) r'
    have hdisj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hx₂
      have hlt1 := hP_lt_T z r₁
      have hlt2 := hP_lt_T z r
      omega
    have hcard₁ : A₁.card = inst.w - r.val := by
      rw [Finset.card_image_of_injOn]
      · have hfilt : (Finset.univ.filter (fun r' : Fin inst.w => r.val ≤ r'.val)).card =
            inst.w - r.val := by
          have : (Finset.univ.filter (fun r' : Fin inst.w => r.val ≤ r'.val)).image Fin.val =
              Finset.Ico r.val inst.w := by
            ext k; simp [Finset.mem_Ico]
            exact ⟨fun ⟨r', hr', hk⟩ => ⟨hk ▸ hr', hk ▸ r'.isLt⟩, fun ⟨h1, h2⟩ => ⟨⟨k, h2⟩, h1, rfl⟩⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Nat.card_Ico]
        exact hfilt
      · intro r₁ hr₁ r₂ hr₂ heq
        dsimp only at heq
        have h1 : P z r ≤ P z r₁ := (hP_strictMono z).monotone (Finset.mem_filter.mp hr₁).2
        have h2 : P z r ≤ P z r₂ := (hP_strictMono z).monotone (Finset.mem_filter.mp hr₂).2
        exact (hP_strictMono z).injective (by omega)
    have hcard₂ : A₂.card = r.val + 1 := by
      rw [Finset.card_image_of_injOn]
      · have : (Finset.univ.filter (fun r' : Fin inst.w => r'.val ≤ r.val)).image Fin.val =
            Finset.range (r.val + 1) := by
          ext k; simp [Finset.mem_range]
          exact ⟨fun ⟨r', hr', hk⟩ => by omega, fun hk => ⟨⟨k, by omega⟩, by omega, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
      · intro r₁ _ r₂ _ heq
        dsimp only at heq
        have hlt_r := hP_lt_T z r
        exact (hP_strictMono (z + 1)).injective (by omega)
    have htot : inst.w + 1 ≤ F.card := by
      calc inst.w + 1 = (inst.w - r.val) + (r.val + 1) := by have := r.isLt; omega
        _ = A₁.card + A₂.card := by rw [hcard₁, hcard₂]
        _ = (A₁ ∪ A₂).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ F.card := Finset.card_le_card (Finset.union_subset hA₁_sub hA₂_sub)
    have hF_le : F.card ≤ inst.w := by
      have heq := countPred_eq_card_filter (fun t => isPayload t S) start p.T
      change F.card ≤ inst.w
      exact le_trans (le_of_eq heq.symm) (by
        have := payload_count_le_w p hS start; exact this)
    omega
  have hP_mono_add : ∀ (z : ℤ) (n : ℕ) (r : Fin inst.w), P z r ≤ P (z + n) r := by
    intro z n r
    induction n with
    | zero => simp
    | succ n ih =>
        have h := hP_mono_day (z + n) r
        have heq : z + ↑(n + 1) = z + ↑n + 1 := by push_cast; ring
        rw [heq]; exact ih.trans h
  -- Assign hour i z = the unique rank of payload i on day z if due, else ⟨0, hw⟩.
  have hrank_ex : ∀ (i : Fin inst.m) (z : ℤ), z % (inst.b i : ℤ) = phase i →
      ∃! r : Fin inst.w, S (u + z * p.T + P z r) = .payload i := by
    intro i z hdue
    have h1 : dayPayloadCount p u S i z = 1 := (hphase_iff i z).mpr hdue
    obtain ⟨a₀, ⟨ha₀_lt, ha₀_hit⟩, ha₀_uniq⟩ := countPred_eq_one_iff.mp h1
    have hmem : a₀ ∈ Pset z :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha₀_lt, by unfold isPayload; rw [ha₀_hit]; trivial⟩
    have hrng : a₀ ∈ Set.range ((Pset z).orderEmbOfFin (hPset_card z)) := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨r₀, hr₀⟩ := hrng
    refine ⟨r₀, by change S (u + z * p.T + (Pset z).orderEmbOfFin (hPset_card z) r₀) = _; rwa [hr₀], ?_⟩
    intro r hr
    have hPeq : P z r = a₀ := ha₀_uniq (P z r) ⟨hP_lt_T z r, hr⟩
    exact (hP_strictMono z).injective (by rw [hPeq]; exact hr₀.symm)
  let hour : Fin inst.m → ℤ → Fin inst.w := fun i z =>
    if h : z % (inst.b i : ℤ) = phase i then Classical.choose (hrank_ex i z h)
    else ⟨0, inst.hw⟩
  have hhour_spec : ∀ (i : Fin inst.m) (z : ℤ) (hdue : z % (inst.b i : ℤ) = phase i),
      S (u + z * p.T + P z (hour i z)) = .payload i := by
    intro i z hdue
    simp only [hour, hdue, ↓reduceDIte]
    exact (Classical.choose_spec (hrank_ex i z hdue)).1
  refine ⟨{
    phase := phase
    hphase_lo := hphase_lo
    hphase_hi := hphase_hi
    hour := hour
    hdistinct := fun z i j hi hj heq => by
      have h1 := hhour_spec i z hi
      have h2 := hhour_spec j z hj
      rw [heq] at h1
      have := h1.symm.trans h2
      cases this; rfl
    hascent := fun i z hdue => by
      set r := hour i z
      set s := hour i (z + inst.b i)
      have hdue' : (z + inst.b i) % (inst.b i : ℤ) = phase i := by
        rw [Int.add_emod_right]; exact hdue
      have hhit₁ : S (u + z * p.T + P z r) = .payload i := hhour_spec i z hdue
      have hhit₂ : S (u + (z + inst.b i) * p.T + P (z + inst.b i) s) = .payload i :=
        hhour_spec i (z + inst.b i) hdue'
      -- Apply the payload deadline window starting one slot after the first visit.
      obtain ⟨off, hoff_lt, hoff_hit⟩ := hS (.payload i) (u + z * p.T + P z r + 1)
      have hdl : stretchedDeadline inst p.k (.payload i) = p.T * inst.b i + inst.d i := rfl
      rw [hdl] at hoff_lt
      -- Show the hit lies on day z + b_i (cannot lie on days z..z+b_i-1 by uniqueness).
      set t' : ℤ := u + z * p.T + P z r + 1 + off
      -- Decompose t' - u by Euclidean division by T.
      have hT_pos : (0 : ℤ) < p.T := by have := p.T_pos; omega
      set z' : ℤ := (t' - u) / p.T
      set a' : ℤ := (t' - u) % p.T
      have ha'_lo : 0 ≤ a' := Int.emod_nonneg _ (by omega)
      have ha'_hi : a' < p.T := Int.emod_lt_of_pos _ hT_pos
      have ht'_eq : t' = u + z' * p.T + a' := by
        have := Int.emod_add_mul_ediv (t' - u) (p.T : ℤ)
        linarith
      have hdue_z' : z' % (inst.b i : ℤ) = phase i := by
        rw [← hphase_iff i z']
        have hpos : 1 ≤ dayPayloadCount p u S i z' := by
          unfold dayPayloadCount
          refine (countPred_pos_iff _ _ _).mpr ⟨a'.toNat, by omega, ?_⟩
          have : u + z' * p.T + ↑a'.toNat = t' := by omega
          rwa [this]
        have hle1 : dayPayloadCount p u S i z' ≤ 1 := by
          have := (hsat_z z').2 i
          have h0 : dayPayloadCount p u S i z' ≤
              ∑ a : Fin (inst.b i), dayPayloadCount p u S i (z' - a.val) := by
            have := Finset.single_le_sum
              (f := fun a : Fin (inst.b i) => dayPayloadCount p u S i (z' - a.val))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, inst.hb i⟩)
            simpa using this
          omega
        omega
      -- z' satisfies z < z' ≤ z + b_i, so z' = z + b_i by phase congruence!
      have hz'_gt : z < z' := by
        by_contra hle
        have hz'_eq : z' = z := by
          have : z * p.T ≤ t' - u := by
            have := hP_lt_T z r; dsimp only [t']; omega
          have hge : z ≤ z' := Int.le_ediv_of_mul_le hT_pos (by linarith)
          omega
        have ha'_gt : P z r < a'.toNat := by
          have : t' - u = z * p.T + P z r + 1 + off := by dsimp only [t']; ring
          have hmod : a' = P z r + 1 + off := by rw [hz'_eq] at ht'_eq; linarith
          omega
        have hmem_a : a'.toNat ∈ Pset z :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by unfold isPayload; have : u + z * p.T + ↑a'.toNat = t' := by rw [← hz'_eq]; omega
               rw [this, hoff_hit]; trivial⟩
        have h1 : dayPayloadCount p u S i z = 1 := (hphase_iff i z).mpr hdue
        have huniq := (countPred_eq_one_iff.mp h1).choose_spec
        have hP_eq : P z r = a'.toNat := by
          have e1 := huniq.2 (P z r) ⟨hP_lt_T z r, hhit₁⟩
          have e2 := huniq.2 a'.toNat ⟨by omega, by
            have : u + z * p.T + ↑a'.toNat = t' := by rw [← hz'_eq]; omega
            rwa [this]⟩
          rw [e1, e2]
        omega
      have hz'_le : z' ≤ z + inst.b i := by
        by_contra hgt
        have hge : z + inst.b i + 1 ≤ z' := by omega
        have h1 : (z + inst.b i + 1) * p.T ≤ t' - u :=
          (Int.mul_le_mul_of_nonneg_right hge (by omega)).trans (by linarith)
        have h2 : t' - u < (z + inst.b i) * p.T + P z r + 1 + inst.d i := by
          dsimp only [t']; linarith
        have h3 : P z r + 1 + inst.d i ≤ p.T := by
          have hd := p.hd_le i
          have hP := hP_lt_T_sub_D z r
          omega
        linarith
      have hz'_eq : z' = z + inst.b i := by
        have hdvd : (inst.b i : ℤ) ∣ z' - z := by
          have : z' % (inst.b i : ℤ) = z % (inst.b i : ℤ) := by rw [hdue_z', hdue]
          exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, this, sub_self, Int.zero_emod])
        obtain ⟨q, hq⟩ := hdvd
        have hpos_q : 0 < q := by nlinarith [inst.hb i]
        have hle_q : q ≤ 1 := by nlinarith [inst.hb i]
        have hq1 : q = 1 := by omega
        rw [hq1, mul_one] at hq
        linarith
      -- Therefore a' = P (z + b_i) s, so P (z + b_i) s ≤ P z r + d_i.
      have ha'_eq : a'.toNat = P (z + inst.b i) s := by
        have h1 := (countPred_eq_one_iff.mp ((hphase_iff i (z + inst.b i)).mpr hdue')).choose_spec
        have e1 := h1.2 (P (z + inst.b i) s) ⟨hP_lt_T _ s, hhit₂⟩
        have e2 := h1.2 a'.toNat ⟨by omega, by
          have : u + (z + inst.b i) * p.T + ↑a'.toNat = t' := by rw [← hz'_eq]; omega
          rwa [this]⟩
        rw [e2, e1]
      have hP_le : P (z + inst.b i) s ≤ P z r + inst.d i := by
        have hdiff_z : (p.T * inst.b i : ℤ) + P (z + inst.b i) s = P z r + 1 + off := by
          have : t' - u = (z + inst.b i) * p.T + a' := by rw [← hz'_eq]; linarith
          have ha'_z : a' = (P (z + inst.b i) s : ℤ) := by omega
          rw [ha'_z] at this; dsimp only [t'] at this; linarith
        have hdiff : p.T * inst.b i + P (z + inst.b i) s = P z r + 1 + off := by exact_mod_cast hdiff_z
        omega
      by_cases hsr : s.val ≤ r.val
      · omega
      · have h1 := hP_mono_add z (inst.b i) r
        have h2 := hP_spacing (z + inst.b i) r s (by omega)
        omega }⟩

end Soundness

/-! ## Completeness: Ordinary Daily schedule → Pinwheel schedule -/

section Completeness

/-- For any positive integer `n`, return the unique `(h, q)` with `n = 2^h * (2*q + 1)`. -/
def twoAdicValNat (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then 1 + twoAdicValNat (n / 2)
  else 0
termination_by n

lemma twoAdicValNat_of_odd {n : ℕ} (h : n % 2 = 1) : twoAdicValNat n = 0 := by
  unfold twoAdicValNat
  have hne : n ≠ 0 := by omega
  simp [hne, h]

lemma twoAdicValNat_mul_two {n : ℕ} (h : n ≠ 0) :
    twoAdicValNat (2 * n) = 1 + twoAdicValNat n := by
  conv_lhs => unfold twoAdicValNat
  have hne : 2 * n ≠ 0 := by omega
  have hev : (2 * n) % 2 = 0 := by omega
  simp [hne, hev]

lemma twoAdicValNat_pow_two_mul_odd (h q : ℕ) :
    twoAdicValNat (2 ^ h * (2 * q + 1)) = h := by
  induction h with
  | zero =>
      simp only [pow_zero, one_mul]
      exact twoAdicValNat_of_odd (by omega)
  | succ h ih =>
      rw [pow_succ, mul_right_comm, mul_comm _ 2, twoAdicValNat_mul_two]
      · rw [ih]; omega
      · positivity

/-- Signed 2-adic valuation of an integer `n` (returning `0` on `n = 0`). -/
def twoAdicValInt (n : ℤ) : ℕ := twoAdicValNat n.natAbs

lemma twoAdicValInt_mod_eq (n : ℤ) (h : ℕ) :
    n % (2 ^ (h + 1) : ℤ) = (2 ^ h : ℤ) ↔ (n ≠ 0 ∧ twoAdicValInt n = h) := by
  constructor
  · intro hmod
    have hne : n ≠ 0 := by
      intro h0; rw [h0] at hmod; simp at hmod; have : (0 : ℤ) < 2 ^ h := by positivity
      omega
    have hdvd : (2 ^ h : ℤ) ∣ n := by
      have hdiv_eq : n = n % (2 ^ (h + 1) : ℤ) + (2 ^ (h + 1) : ℤ) * (n / (2 ^ (h + 1) : ℤ)) :=
        (Int.emod_add_mul_ediv n _).symm
      rw [hmod] at hdiv_eq
      refine ⟨1 + 2 * (n / (2 ^ (h + 1) : ℤ)), ?_⟩
      calc n = 2 ^ h + 2 ^ (h + 1) * (n / 2 ^ (h + 1)) := hdiv_eq
        _ = 2 ^ h * (1 + 2 * (n / 2 ^ (h + 1))) := by rw [pow_succ]; ring
    obtain ⟨m, hm⟩ := hdvd
    have hm_odd : m % 2 = 1 := by
      have hpos : (0 : ℤ) < 2 ^ h := by positivity
      have heq_mul : ((2 ^ h : ℤ) * m) % ((2 ^ h : ℤ) * 2) = (2 ^ h : ℤ) * (m % 2) := by
        have hdecomp : (2 ^ h : ℤ) * m = (2 ^ h : ℤ) * (m % 2) + ((2 ^ h : ℤ) * 2) * (m / 2) := by
          conv_lhs => rw [← Int.emod_add_mul_ediv m 2]
          ring
        rw [hdecomp, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by have : 0 ≤ m % 2 := Int.emod_nonneg m (by omega); nlinarith)
          (by have : m % 2 < 2 := Int.emod_lt_of_pos m (by omega); nlinarith)
      have hpow : (2 ^ (h + 1) : ℤ) = (2 ^ h : ℤ) * 2 := by rw [pow_succ]
      rw [← hpow, ← hm, hmod] at heq_mul
      have h1 : (2 ^ h : ℤ) * (m % 2) = (2 ^ h : ℤ) * 1 := by linarith
      have h1 := Int.eq_of_mul_eq_mul_left (by omega : (2 ^ h : ℤ) ≠ 0) h1
      exact h1
    have habs : n.natAbs = 2 ^ h * m.natAbs := by
      rw [hm, Int.natAbs_mul, show ((2 ^ h : ℤ).natAbs) = 2 ^ h by exact_mod_cast Int.natAbs_natCast (2 ^ h)]
    have hmod_nat : m.natAbs % 2 = 1 := by omega
    refine ⟨hne, ?_⟩
    unfold twoAdicValInt
    rw [habs, show m.natAbs = 2 * (m.natAbs / 2) + 1 by omega, twoAdicValNat_pow_two_mul_odd]
  · rintro ⟨hne, hv⟩
    have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hne
    -- Factor n.natAbs = 2^h * (2*q + 1)
    have hfac : ∀ k : ℕ, 0 < k → ∃ q : ℕ, k = 2 ^ twoAdicValNat k * (2 * q + 1) := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | _ k ih =>
          by_cases hev : k % 2 = 0
          · obtain ⟨q, hq⟩ := ih (k / 2) (by omega) (by omega)
            refine ⟨q, ?_⟩
            have h1 : twoAdicValNat k = 1 + twoAdicValNat (k / 2) := by
              conv_lhs => rw [show k = 2 * (k / 2) by omega]
              exact twoAdicValNat_mul_two (by omega)
            rw [h1, pow_add, pow_one, mul_assoc, ← hq]
            omega
          · refine ⟨k / 2, ?_⟩
            rw [twoAdicValNat_of_odd (by omega)]; simp; omega
    obtain ⟨q, hq⟩ := hfac n.natAbs hpos
    change twoAdicValNat n.natAbs = h at hv
    rw [hv] at hq
    rcases Int.natAbs_eq n with hn | hn
    · rw [hn, hq]
      push_cast
      have hrewrite : (2 ^ h * (2 * q + 1) : ℤ) = (2 ^ h : ℤ) + (2 ^ (h + 1) : ℤ) * (q : ℤ) := by
        rw [pow_succ]; ring
      rw [hrewrite, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by rw [pow_succ]; have hp : (0 : ℤ) < 2 ^ h := by positivity
                                                  linarith)
    · rw [hn, hq]
      push_cast
      have hrewrite : -(2 ^ h * (2 * q + 1) : ℤ) = (2 ^ h : ℤ) + (2 ^ (h + 1) : ℤ) * (-(q + 1)) := by
        rw [pow_succ]; ring
      rw [hrewrite, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by rw [pow_succ]; have hp : (0 : ℤ) < 2 ^ h := by positivity
                                                  linarith)

/-- Given an `OrdinaryDailySchedule`, construct an explicit bi-infinite pinwheel schedule
    on `StretchedAgent`: block `n` at slot `s ∈ [0, w)` holds
    * the unique due payload with hour `s` on day `n / 2^k`, when `2^k ∣ n`,
    * clock `(h, s)` for the unique level `h ∈ {0, ..., k-1}` with `n ≡ 2^h mod 2^(h+1)`. -/
theorem completeness_pinwheel_of_daily
    {inst : OrdinaryDaily} (p : StretchParams inst)
    (sched : OrdinaryDailySchedule inst) :
    ∃ S : ℤ → StretchedAgent inst.m inst.w p.k,
      PinwheelSchedule (stretchedDeadline inst p.k) S := by
  have hw_pos : (0 : ℤ) < inst.w := by have := inst.hw; omega
  let S : ℤ → StretchedAgent inst.m inst.w p.k := fun t =>
    let n : ℤ := t / inst.w
    let s : Fin inst.w := ⟨(t % inst.w).toNat, by
      have h0 : 0 ≤ t % inst.w := Int.emod_nonneg t (by omega)
      have h1 : t % inst.w < inst.w := Int.emod_lt_of_pos t hw_pos
      omega⟩
    if hmod : n % (2 ^ p.k : ℤ) = 0 then
      let z : ℤ := n / (2 ^ p.k : ℤ)
      .payload (Classical.choose (ordinaryDailySchedule_full inst sched z s))
    else
      let v : ℕ := twoAdicValInt n
      .clock ⟨v, by
        by_contra hge
        have hdvd : (2 ^ p.k : ℤ) ∣ n := by
          have hne : n ≠ 0 := by intro h0; rw [h0] at hmod; simp at hmod
          have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hne
          have hfac : ∀ m : ℕ, 0 < m → ∃ q : ℕ, m = 2 ^ twoAdicValNat m * (2 * q + 1) := by
            intro m hm
            induction m using Nat.strong_induction_on with
            | _ m ih =>
                by_cases hev : m % 2 = 0
                · obtain ⟨q, hq⟩ := ih (m / 2) (by omega) (by omega)
                  refine ⟨q, ?_⟩
                  have h1 : twoAdicValNat m = 1 + twoAdicValNat (m / 2) := by
                    conv_lhs => rw [show m = 2 * (m / 2) by omega]
                    exact twoAdicValNat_mul_two (by omega)
                  rw [h1, pow_add, pow_one, mul_assoc, ← hq]; omega
                · refine ⟨m / 2, ?_⟩
                  rw [twoAdicValNat_of_odd (by omega)]; simp; omega
          obtain ⟨q, hq⟩ := hfac n.natAbs hpos
          have hdvd_nat : 2 ^ p.k ∣ n.natAbs := by
            rw [hq]
            exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : p.k ≤ v)) _
          exact Int.natCast_dvd.mpr hdvd_nat
        exact hmod (Int.emod_eq_zero_of_dvd hdvd)⟩ s
  refine ⟨S, fun e t => ?_⟩
  cases e with
  | clock h s =>
      -- We need t' ∈ [t, t + w * 2^(h+1)) with block n ≡ 2^h mod 2^(h+1) and slot s.
      set c : ℤ := (2 ^ (h.val + 1) : ℤ)
      set target_n_base : ℤ := t / inst.w
      -- Pick the first block n' ≥ t/w (or t/w + 1 if slot is passed) with n' ≡ 2^h mod c.
      set start_n : ℤ := if t % inst.w ≤ s.val then target_n_base else target_n_base + 1
      set off_n : ℤ := ((2 ^ h.val : ℤ) - start_n) % c
      set n' : ℤ := start_n + off_n
      set t' : ℤ := n' * inst.w + s.val
      have hc_pos : (0 : ℤ) < c := by positivity
      have hoff_lo : 0 ≤ off_n := Int.emod_nonneg _ (by omega)
      have hoff_hi : off_n < c := Int.emod_lt_of_pos _ hc_pos
      have hn'_mod : n' % c = (2 ^ h.val : ℤ) := by
        dsimp only [n', off_n]
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        simp only [add_sub_cancel]
        exact Int.emod_eq_of_lt (by positivity) (by
          dsimp only [c]; rw [pow_succ]; have hp : (0 : ℤ) < 2 ^ h.val := by positivity
          linarith)
      have hn'_not0 : n' % (2 ^ p.k : ℤ) ≠ 0 := by
        intro h0
        have hdvd : c ∣ (2 ^ p.k : ℤ) := by
          dsimp only [c]
          have : 2 ^ (h.val + 1) ∣ 2 ^ p.k := Nat.pow_dvd_pow 2 h.isLt
          exact_mod_cast this
        have h1 : n' % c = 0 := Int.emod_eq_zero_of_dvd (hdvd.trans (Int.dvd_of_emod_eq_zero h0))
        rw [hn'_mod] at h1
        have hpos : (0 : ℤ) < 2 ^ h.val := by positivity
        omega
      have hv_eq : twoAdicValInt n' = h.val :=
        ((twoAdicValInt_mod_eq n' h.val).mp hn'_mod).2
      have hdiv_t' : t' / inst.w = n' := by
        dsimp only [t']
        rw [Int.mul_add_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast s.isLt), add_zero]
      have hmod_t' : t' % inst.w = s.val := by
        dsimp only [t']
        rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast s.isLt)]
      have ht_lo : t ≤ t' := by
        have ht_decomp : t = target_n_base * inst.w + t % inst.w := by
          have := Int.emod_add_mul_ediv t (inst.w : ℤ); dsimp only [target_n_base]; linarith
        by_cases hle : t % inst.w ≤ s.val
        · have : start_n = target_n_base := ite_eq_left hle
          dsimp only [t', n']; rw [this]; nlinarith
        · have : start_n = target_n_base + 1 := ite_eq_right hle
          have hlt_w : t % inst.w < inst.w := Int.emod_lt_of_pos t hw_pos
          dsimp only [t', n']; rw [this]; nlinarith
      have ht_hi : t' < t + (inst.w * 2 ^ (h.val + 1) : ℕ) := by
        have ht_decomp : t = target_n_base * inst.w + t % inst.w := by
          have := Int.emod_add_mul_ediv t (inst.w : ℤ); dsimp only [target_n_base]; linarith
        have hmod_lo : 0 ≤ t % inst.w := Int.emod_nonneg t (by omega)
        have hcast : ((inst.w * 2 ^ (h.val + 1) : ℕ) : ℤ) = inst.w * c := by
          dsimp only [c]; push_cast; ring
        rw [hcast]
        by_cases hle : t % inst.w ≤ s.val
        · have : start_n = target_n_base := ite_eq_left hle
          dsimp only [t', n']; rw [this]; nlinarith [s.isLt]
        · have : start_n = target_n_base + 1 := ite_eq_right hle
          dsimp only [t', n']; rw [this]; nlinarith [s.isLt]
      refine ⟨t', ht_lo, ht_hi, ?_⟩
      change (if h : t' / inst.w % (2 ^ p.k : ℤ) = 0 then _ else _) = StretchedAgent.clock h s
      simp only [hdiv_t', hn'_not0, ↓reduceDIte]
      congr 1
      · exact Fin.ext hv_eq
      · exact Fin.ext (by simp [hmod_t'])
  | payload i =>
      -- Let z₀ be the last day ≤ (t / T) where i was due? Better: pick the FIRST day z ≥ z_start
      -- where i is due, and t' = z * T + hour i z * 1. Wait: z * T + (hour i z).val!
      set T_int : ℤ := (p.T : ℤ)
      have hT_pos : (0 : ℤ) < T_int := by have := p.T_pos; omega
      set z₀ : ℤ := t / T_int
      set r₀ : ℤ := t % T_int
      -- If r₀ ≤ (hour i z₀).val and z₀ is due, take z₀; else take the next due day z₁ > z₀.
      set b_int : ℤ := (inst.b i : ℤ)
      have hb_pos : (0 : ℤ) < b_int := by have := inst.hb i; omega
      -- Compute the first due day strictly before/at z₀: z_prev.
      let due_at (z : ℤ) : Prop := z % b_int = sched.phase i
      -- If z₀ is due and r₀ ≤ hour i z₀, use z₀.
      by_cases hnow : due_at z₀ ∧ r₀ ≤ (sched.hour i z₀).val
      · set t' : ℤ := z₀ * T_int + (sched.hour i z₀).val
        refine ⟨t', ?_, ?_, ?_⟩
        · have := Int.emod_add_mul_ediv t T_int; dsimp only [z₀, r₀, t']; linarith
        · have hmod_lo : 0 ≤ r₀ := Int.emod_nonneg t (by omega)
          have := Int.emod_add_mul_ediv t T_int
          have hdl : ((p.T * inst.b i + inst.d i : ℕ) : ℤ) = T_int * b_int + inst.d i := by
            dsimp only [T_int, b_int]; push_cast; ring
          rw [show stretchedDeadline inst p.k (.payload i) = p.T * inst.b i + inst.d i from rfl, hdl]
          have hhour_lt : (sched.hour i z₀).val < inst.w := (sched.hour i z₀).isLt
          have hw_le_T : (inst.w : ℤ) ≤ T_int := by
            dsimp only [T_int, StretchParams.T]
            exact_mod_cast (Nat.le_mul_of_pos_right inst.w (Nat.two_pow_pos p.k))
          nlinarith [inst.hb i]
        · have hdiv_w : t' / inst.w = z₀ * (2 ^ p.k : ℤ) := by
            have hTeq : T_int = (2 ^ p.k : ℤ) * inst.w := by dsimp only [T_int, StretchParams.T]; push_cast; ring
            dsimp only [t']; rw [hTeq, ← mul_assoc, Int.mul_add_ediv_right _ _ (by omega),
              Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast (sched.hour i z₀).isLt), add_zero]
          have hmod_w : t' % inst.w = (sched.hour i z₀).val := by
            have hTeq : T_int = (2 ^ p.k : ℤ) * inst.w := by dsimp only [T_int, StretchParams.T]; push_cast; ring
            dsimp only [t']; rw [hTeq, ← mul_assoc, Int.mul_add_emod_self_right,
              Int.emod_eq_of_lt (by omega) (by exact_mod_cast (sched.hour i z₀).isLt)]
          have hz_mod : (z₀ * (2 ^ p.k : ℤ)) % (2 ^ p.k : ℤ) = 0 := Int.mul_emod_left _ _
          have hz_div : (z₀ * (2 ^ p.k : ℤ)) / (2 ^ p.k : ℤ) = z₀ :=
            Int.mul_ediv_cancel _ (by positivity)
          change (if h : t' / inst.w % (2 ^ p.k : ℤ) = 0 then _ else _) = StretchedAgent.payload i
          simp only [hdiv_w, hz_mod, ↓reduceDIte, hz_div]
          congr 1
          have huniq := (Classical.choose_spec (ordinaryDailySchedule_full inst sched z₀
            ⟨(t' % inst.w).toNat, by omega⟩)).2
          symm
          exact huniq i ⟨hnow.1, by simp [hmod_w]⟩
      · -- Pick the next due day z₁ > z₀.
        set z_next : ℤ := z₀ + 1 + (sched.phase i - (z₀ + 1)) % b_int
        have hdue_next : due_at z_next := by
          dsimp only [due_at, z_next]
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
          simp only [add_sub_cancel]
          exact Int.emod_eq_of_lt (sched.hphase_lo i) (sched.hphase_hi i)
        have hoff_lo : 0 ≤ (sched.phase i - (z₀ + 1)) % b_int := Int.emod_nonneg _ (by omega)
        have hoff_hi : (sched.phase i - (z₀ + 1)) % b_int < b_int := Int.emod_lt_of_pos _ hb_pos
        set t' : ℤ := z_next * T_int + (sched.hour i z_next).val
        have ht_lo : t ≤ t' := by
          have := Int.emod_add_mul_ediv t T_int
          have hlt_T : r₀ < T_int := Int.emod_lt_of_pos t hT_pos
          dsimp only [t', z_next] at *; nlinarith
        have ht_hi : t' < t + ((p.T * inst.b i + inst.d i : ℕ) : ℤ) := by
          have hdecomp : t = z₀ * T_int + r₀ := by
            have := Int.emod_add_mul_ediv t T_int; dsimp only [z₀, r₀]; linarith
          have hdl : ((p.T * inst.b i + inst.d i : ℕ) : ℤ) = T_int * b_int + inst.d i := by
            dsimp only [T_int, b_int]; push_cast; ring
          rw [hdl]
          have hmod_lo : 0 ≤ r₀ := Int.emod_nonneg t (by omega)
          by_cases hcase : due_at z₀
          · -- Then z_next = z₀ + b_i, and r₀ > (hour i z₀).val.
            have hr_gt : (sched.hour i z₀).val < r₀ := by
              by_contra hle; exact hnow ⟨hcase, by omega⟩
            have hz_eq : z_next = z₀ + b_int := by
              dsimp only [z_next]
              have hmod : (sched.phase i - (z₀ + 1)) % b_int = b_int - 1 := by
                have h1 : (sched.phase i - z₀) % b_int = 0 := by
                  rw [Int.sub_emod, hcase, Int.emod_eq_of_lt (sched.hphase_lo i) (sched.hphase_hi i),
                    sub_self, Int.zero_emod]
                have h2 : sched.phase i - (z₀ + 1) = (sched.phase i - z₀) + (b_int - 1) - b_int := by ring
                rw [h2, Int.sub_emod_right, Int.add_emod, h1, zero_add, Int.emod_emod]
                exact Int.emod_eq_of_lt (by omega) (by omega)
              omega
            have hasc := sched.hascent i z₀ hcase
            dsimp only [t']; rw [hz_eq, hdecomp]; nlinarith
          · -- Then z_next ≤ z₀ + b_i - 1, so t' - t ≤ (b_i - 1) * T + (w - 1) < b_i * T.
            have hz_le : z_next ≤ z₀ + b_int - 1 := by
              dsimp only [z_next]
              have hne : (sched.phase i - (z₀ + 1)) % b_int ≠ b_int - 1 := by
                intro heq
                apply hcase
                dsimp only [due_at]
                have h1 : (sched.phase i - z₀) % b_int = 0 := by
                  have h2 : sched.phase i - z₀ = (sched.phase i - (z₀ + 1)) + 1 := by ring
                  rw [h2, Int.add_emod, heq]
                  by_cases hb1 : b_int = 1
                  · rw [hb1]; simp
                  · rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < b_int)]
                    simp [Int.emod_self]
                have hdvd : b_int ∣ (sched.phase i - z₀) := Int.dvd_of_emod_eq_zero h1
                have h3 : z₀ % b_int = sched.phase i % b_int := by
                  obtain ⟨q, hq⟩ := hdvd
                  have : sched.phase i = z₀ + b_int * q := by linarith
                  rw [this, Int.add_mul_emod_self_left]
                rw [h3, Int.emod_eq_of_lt (sched.hphase_lo i) (sched.hphase_hi i)]
              omega
            have hhour_lt : (sched.hour i z_next).val < inst.w := (sched.hour i z_next).isLt
            have hw_le_T : (inst.w : ℤ) ≤ T_int := by
              dsimp only [T_int, StretchParams.T]
              exact_mod_cast (Nat.le_mul_of_pos_right inst.w (Nat.two_pow_pos p.k))
            dsimp only [t']; rw [hdecomp]; nlinarith
        refine ⟨t', ht_lo, ht_hi, ?_⟩
        have hdiv_w : t' / inst.w = z_next * (2 ^ p.k : ℤ) := by
          have hTeq : T_int = (2 ^ p.k : ℤ) * inst.w := by dsimp only [T_int, StretchParams.T]; push_cast; ring
          dsimp only [t']; rw [hTeq, ← mul_assoc, Int.mul_add_ediv_right _ _ (by omega),
            Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast (sched.hour i z_next).isLt), add_zero]
        have hmod_w : t' % inst.w = (sched.hour i z_next).val := by
          have hTeq : T_int = (2 ^ p.k : ℤ) * inst.w := by dsimp only [T_int, StretchParams.T]; push_cast; ring
          dsimp only [t']; rw [hTeq, ← mul_assoc, Int.mul_add_emod_self_right,
            Int.emod_eq_of_lt (by omega) (by exact_mod_cast (sched.hour i z_next).isLt)]
        have hz_mod : (z_next * (2 ^ p.k : ℤ)) % (2 ^ p.k : ℤ) = 0 := Int.mul_emod_left _ _
        have hz_div : (z_next * (2 ^ p.k : ℤ)) / (2 ^ p.k : ℤ) = z_next :=
          Int.mul_ediv_cancel _ (by positivity)
        change (if h : t' / inst.w % (2 ^ p.k : ℤ) = 0 then _ else _) = StretchedAgent.payload i
        simp only [hdiv_w, hz_mod, ↓reduceDIte, hz_div]
        congr 1
        have huniq := (Classical.choose_spec (ordinaryDailySchedule_full inst sched z_next
          ⟨(t' % inst.w).toNat, by omega⟩)).2
        symm
        exact huniq i ⟨hdue_next, by simp [hmod_w]⟩

end Completeness

/-! ## Main equivalence theorem for Section 7 -/

/-- Exact bi-infinite equivalence between an ordinary saturated Daily instance and its
    polynomially stretched explicit pinwheel instance over `ℤ`. -/
theorem daily_iff_stretched_pinwheel (inst : OrdinaryDaily) (p : StretchParams inst) :
    Nonempty (OrdinaryDailySchedule inst) ↔
    ∃ S : ℤ → StretchedAgent inst.m inst.w p.k,
      PinwheelSchedule (stretchedDeadline inst p.k) S := by
  constructor
  · rintro ⟨sched⟩
    exact completeness_pinwheel_of_daily p sched
  · rintro ⟨S, hS⟩
    exact soundness_daily_of_pinwheel p ((pinwheelSchedule_iff_offset _ _).mp hS)

end UnaryPinwheel

#print axioms UnaryPinwheel.daily_iff_stretched_pinwheel
#print axioms UnaryPinwheel.defaultStretchParams_bounds
#print axioms UnaryPinwheel.ordinaryDailySchedule_full
