import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CubeRootScheduling.Upper

open scoped BigOperators

noncomputable section

/-- A single constant-rate time slice of a continuous-time preemptive schedule. -/
structure Piece (n : ℕ) where
  duration : ℝ
  duration_pos : 0 < duration
  rate : Fin n → ℝ
  rate_nonneg : ∀ j, 0 ≤ rate j
  rate_sum_le : ∑ j, rate j ≤ 1

/-- A continuous-time preemptive schedule is a finite list of constant-rate pieces. -/
abbrev Schedule (n : ℕ) := List (Piece n)

lemma Piece.rate_le_one {n : ℕ} (P : Piece n) (j : Fin n) : P.rate j ≤ 1 := by
  calc
    P.rate j ≤ ∑ i : Fin n, P.rate i :=
      Finset.single_le_sum (fun i _ => P.rate_nonneg i) (Finset.mem_univ j)
    _ ≤ 1 := P.rate_sum_le

/-- Total wall-clock duration of a schedule. -/
def totalDuration {n : ℕ} : Schedule n → ℝ
  | [] => 0
  | P :: rest => P.duration + totalDuration rest

@[simp] lemma totalDuration_nil {n : ℕ} : totalDuration ([] : Schedule n) = 0 := rfl

@[simp] lemma totalDuration_cons {n : ℕ} (P : Piece n) (rest : Schedule n) :
    totalDuration (P :: rest) = P.duration + totalDuration rest := rfl

lemma totalDuration_nonneg {n : ℕ} (S : Schedule n) : 0 ≤ totalDuration S := by
  induction S with
  | nil => simp
  | cons P rest ih =>
    simp only [totalDuration_cons]
    linarith [P.duration_pos]

lemma totalDuration_append {n : ℕ} (S₁ S₂ : Schedule n) :
    totalDuration (S₁ ++ S₂) = totalDuration S₁ + totalDuration S₂ := by
  induction S₁ with
  | nil => simp
  | cons P rest ih =>
    simp only [List.cons_append, totalDuration_cons, ih]
    ring

/-- Total work performed on job `j` over the entire schedule. -/
def totalWork {n : ℕ} : Schedule n → Fin n → ℝ
  | [], _ => 0
  | P :: rest, j => P.duration * P.rate j + totalWork rest j

@[simp] lemma totalWork_nil {n : ℕ} (j : Fin n) : totalWork ([] : Schedule n) j = 0 := rfl

@[simp] lemma totalWork_cons {n : ℕ} (P : Piece n) (rest : Schedule n) (j : Fin n) :
    totalWork (P :: rest) j = P.duration * P.rate j + totalWork rest j := rfl

lemma totalWork_nonneg {n : ℕ} (S : Schedule n) (j : Fin n) : 0 ≤ totalWork S j := by
  induction S with
  | nil => simp
  | cons P rest ih =>
    simp only [totalWork_cons]
    have h1 : 0 ≤ P.duration * P.rate j := mul_nonneg (le_of_lt P.duration_pos) (P.rate_nonneg j)
    linarith

lemma totalWork_append {n : ℕ} (S₁ S₂ : Schedule n) (j : Fin n) :
    totalWork (S₁ ++ S₂) j = totalWork S₁ j + totalWork S₂ j := by
  induction S₁ with
  | nil => simp
  | cons P rest ih =>
    simp only [List.cons_append, totalWork_cons, ih]
    ring

/-- Instantaneous processing rate assigned to each job at time `t`. -/
def rateAt {n : ℕ} : Schedule n → ℝ → Fin n → ℝ
  | [], _ => fun _ => 0
  | P :: rest, t =>
    if t < 0 then fun _ => 0
    else if t < P.duration then P.rate
    else rateAt rest (t - P.duration)

@[simp] lemma rateAt_nil {n : ℕ} (t : ℝ) : rateAt ([] : Schedule n) t = fun _ => 0 := rfl

lemma rateAt_of_neg {n : ℕ} (S : Schedule n) {t : ℝ} (ht : t < 0) :
    rateAt S t = fun _ => 0 := by
  cases S with
  | nil => rfl
  | cons P rest => simp [rateAt, ht]

lemma rateAt_of_ge_totalDuration {n : ℕ} (S : Schedule n) {t : ℝ} (ht : totalDuration S ≤ t) :
    rateAt S t = fun _ => 0 := by
  induction S generalizing t with
  | nil => rfl
  | cons P rest ih =>
    simp only [totalDuration_cons] at ht
    have htd : 0 ≤ totalDuration rest := totalDuration_nonneg rest
    have ht0 : ¬ t < 0 := by linarith [P.duration_pos]
    have htP : ¬ t < P.duration := by linarith
    simp only [rateAt, ht0, htP, ↓reduceIte]
    exact ih (by linarith)

lemma rateAt_nonneg {n : ℕ} (S : Schedule n) (t : ℝ) (j : Fin n) : 0 ≤ rateAt S t j := by
  induction S generalizing t with
  | nil => simp
  | cons P rest ih =>
    unfold rateAt
    split_ifs
    · exact le_rfl
    · exact P.rate_nonneg j
    · exact ih (t - P.duration)

lemma rateAt_sum_le_one {n : ℕ} (S : Schedule n) (t : ℝ) :
    ∑ j : Fin n, rateAt S t j ≤ 1 := by
  induction S generalizing t with
  | nil => simp
  | cons P rest ih =>
    unfold rateAt
    split_ifs
    · simp
    · exact P.rate_sum_le
    · exact ih (t - P.duration)

lemma rateAt_append_left {n : ℕ} (S₁ S₂ : Schedule n) {t : ℝ} (ht : t < totalDuration S₁) :
    rateAt (S₁ ++ S₂) t = rateAt S₁ t := by
  induction S₁ generalizing t with
  | nil =>
    simp only [totalDuration_nil] at ht
    simp [rateAt_of_neg _ ht]
  | cons P rest ih =>
    simp only [totalDuration_cons] at ht
    simp only [List.cons_append, rateAt]
    split_ifs with h1 h2
    · rfl
    · rfl
    · exact ih (by linarith)

lemma rateAt_append_right {n : ℕ} (S₁ S₂ : Schedule n) {t : ℝ} (ht : totalDuration S₁ ≤ t) :
    rateAt (S₁ ++ S₂) t = rateAt S₂ (t - totalDuration S₁) := by
  induction S₁ generalizing t with
  | nil => simp
  | cons P rest ih =>
    simp only [totalDuration_cons] at ht
    have htd : 0 ≤ totalDuration rest := totalDuration_nonneg rest
    have ht0 : ¬ t < 0 := by linarith [P.duration_pos]
    have htP : ¬ t < P.duration := by linarith
    simp only [List.cons_append, rateAt, ht0, htP, ↓reduceIte]
    rw [ih (by linarith), totalDuration_cons]
    congr 1
    ring

/-- Exact cumulative work performed on job `j` over `[0, t]`. -/
def elapsedAt {n : ℕ} : Schedule n → Fin n → ℝ → ℝ
  | [], _, _ => 0
  | P :: rest, j, t =>
    if t ≤ 0 then 0
    else if t ≤ P.duration then t * P.rate j
    else P.duration * P.rate j + elapsedAt rest j (t - P.duration)

@[simp] lemma elapsedAt_nil {n : ℕ} (j : Fin n) (t : ℝ) :
    elapsedAt ([] : Schedule n) j t = 0 := rfl

lemma elapsedAt_of_nonpos {n : ℕ} (S : Schedule n) (j : Fin n) {t : ℝ} (ht : t ≤ 0) :
    elapsedAt S j t = 0 := by
  cases S with
  | nil => rfl
  | cons P rest => simp [elapsedAt, ht]

@[simp] lemma elapsedAt_zero {n : ℕ} (S : Schedule n) (j : Fin n) :
    elapsedAt S j 0 = 0 :=
  elapsedAt_of_nonpos S j le_rfl

lemma elapsedAt_nonneg {n : ℕ} (S : Schedule n) (j : Fin n) (t : ℝ) :
    0 ≤ elapsedAt S j t := by
  induction S generalizing t with
  | nil => simp
  | cons P rest ih =>
    unfold elapsedAt
    split_ifs with h1 h2
    · exact le_rfl
    · exact mul_nonneg (by linarith) (P.rate_nonneg j)
    · have hP : 0 ≤ P.duration * P.rate j :=
        mul_nonneg (le_of_lt P.duration_pos) (P.rate_nonneg j)
      linarith [ih (t - P.duration)]

lemma elapsedAt_mono {n : ℕ} (S : Schedule n) (j : Fin n) {s t : ℝ} (hst : s ≤ t) :
    elapsedAt S j s ≤ elapsedAt S j t := by
  induction S generalizing s t with
  | nil => simp
  | cons P rest ih =>
    unfold elapsedAt
    by_cases hs0 : s ≤ 0
    · simp only [hs0, ↓reduceIte]
      split_ifs with ht0 htP
      · exact le_rfl
      · exact mul_nonneg (by linarith) (P.rate_nonneg j)
      · have hP : 0 ≤ P.duration * P.rate j :=
          mul_nonneg (le_of_lt P.duration_pos) (P.rate_nonneg j)
        linarith [elapsedAt_nonneg rest j (t - P.duration)]
    · have ht0 : ¬ t ≤ 0 := by linarith
      simp only [hs0, ht0, ↓reduceIte]
      by_cases hsP : s ≤ P.duration
      · simp only [hsP, ↓reduceIte]
        by_cases htP : t ≤ P.duration
        · simp only [htP, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right hst (P.rate_nonneg j)
        · simp only [htP, ↓reduceIte]
          have h1 : s * P.rate j ≤ P.duration * P.rate j :=
            mul_le_mul_of_nonneg_right hsP (P.rate_nonneg j)
          linarith [elapsedAt_nonneg rest j (t - P.duration)]
      · have htP : ¬ t ≤ P.duration := by linarith
        simp only [hsP, htP, ↓reduceIte]
        linarith [ih (s := s - P.duration) (t := t - P.duration) (by linarith)]

lemma elapsedAt_sub_le {n : ℕ} (S : Schedule n) (j : Fin n) {s t : ℝ} (hst : s ≤ t) :
    elapsedAt S j t - elapsedAt S j s ≤ t - s := by
  induction S generalizing s t with
  | nil => simp; linarith
  | cons P rest ih =>
    have hr0 : 0 ≤ P.rate j := P.rate_nonneg j
    have hr1 : P.rate j ≤ 1 := P.rate_le_one j
    unfold elapsedAt
    split_ifs with ht0 htP hs0 hsP
    · linarith
    · linarith
    · linarith
    · have h1 : t * P.rate j ≤ t * 1 := mul_le_mul_of_nonneg_left hr1 (by linarith)
      linarith
    · have h1 : (t - s) * P.rate j ≤ (t - s) * 1 := mul_le_mul_of_nonneg_left hr1 (by linarith)
      linarith
    · linarith
    · have hrest := ih (s := 0) (t := t - P.duration) (by linarith)
      rw [elapsedAt_zero] at hrest
      have h1 : P.duration * P.rate j ≤ P.duration * 1 :=
        mul_le_mul_of_nonneg_left hr1 (le_of_lt P.duration_pos)
      linarith
    · have hrest := ih (s := 0) (t := t - P.duration) (by linarith)
      rw [elapsedAt_zero] at hrest
      have h1 : (P.duration - s) * P.rate j ≤ (P.duration - s) * 1 :=
        mul_le_mul_of_nonneg_left hr1 (by linarith)
      linarith
    · have hrest := ih (s := s - P.duration) (t := t - P.duration) (by linarith)
      linarith

lemma elapsedAt_lipschitz {n : ℕ} (S : Schedule n) (j : Fin n) :
    LipschitzWith 1 (elapsedAt S j) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr (elapsedAt_mono S j hst)), abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith [elapsedAt_sub_le S j hst]
  · rw [abs_of_nonneg (sub_nonneg.mpr (elapsedAt_mono S j hts)), abs_of_nonneg (sub_nonneg.mpr hts)]
    exact elapsedAt_sub_le S j hts

lemma elapsedAt_continuous {n : ℕ} (S : Schedule n) (j : Fin n) :
    Continuous (elapsedAt S j) :=
  (elapsedAt_lipschitz S j).continuous

lemma elapsedAt_of_ge_totalDuration {n : ℕ} (S : Schedule n) (j : Fin n) {t : ℝ}
    (ht : totalDuration S ≤ t) :
    elapsedAt S j t = totalWork S j := by
  induction S generalizing t with
  | nil => simp
  | cons P rest ih =>
    simp only [totalDuration_cons, totalWork_cons] at ht ⊢
    have htd : 0 ≤ totalDuration rest := totalDuration_nonneg rest
    have ht0 : ¬ t ≤ 0 := by linarith [P.duration_pos]
    by_cases hP : t ≤ P.duration
    · have htd0 : totalDuration rest = 0 := by linarith
      have htP : t = P.duration := by linarith
      have hr0 : elapsedAt rest j 0 = totalWork rest j := ih (by linarith)
      rw [elapsedAt_zero] at hr0
      simp only [elapsedAt, ht0, hP, ↓reduceIte]
      rw [htP, ← hr0, add_zero]
    · simp only [elapsedAt, ht0, hP, ↓reduceIte]
      rw [ih (by linarith)]

lemma elapsedAt_totalDuration {n : ℕ} (S : Schedule n) (j : Fin n) :
    elapsedAt S j (totalDuration S) = totalWork S j :=
  elapsedAt_of_ge_totalDuration S j le_rfl

lemma elapsedAt_le_totalWork {n : ℕ} (S : Schedule n) (j : Fin n) (t : ℝ) :
    elapsedAt S j t ≤ totalWork S j := by
  rcases le_total t (totalDuration S) with h | h
  · calc elapsedAt S j t ≤ elapsedAt S j (totalDuration S) := elapsedAt_mono S j h
      _ = totalWork S j := elapsedAt_totalDuration S j
  · rw [elapsedAt_of_ge_totalDuration S j h]

lemma elapsedAt_append_left {n : ℕ} (S₁ S₂ : Schedule n) (j : Fin n) {t : ℝ}
    (ht : t ≤ totalDuration S₁) :
    elapsedAt (S₁ ++ S₂) j t = elapsedAt S₁ j t := by
  induction S₁ generalizing t with
  | nil =>
    simp only [totalDuration_nil] at ht
    simp [elapsedAt_of_nonpos _ _ ht]
  | cons P rest ih =>
    simp only [totalDuration_cons] at ht
    simp only [List.cons_append, elapsedAt]
    split_ifs with h1 h2
    · rfl
    · rfl
    · rw [ih (by linarith)]

lemma elapsedAt_append_right {n : ℕ} (S₁ S₂ : Schedule n) (j : Fin n) {t : ℝ}
    (ht : totalDuration S₁ ≤ t) :
    elapsedAt (S₁ ++ S₂) j t = totalWork S₁ j + elapsedAt S₂ j (t - totalDuration S₁) := by
  induction S₁ generalizing t with
  | nil => simp
  | cons P rest ih =>
    simp only [totalDuration_cons, totalWork_cons] at ht ⊢
    have htd : 0 ≤ totalDuration rest := totalDuration_nonneg rest
    have ht0 : ¬ t ≤ 0 := by linarith [P.duration_pos]
    by_cases hP : t ≤ P.duration
    · have htd0 : totalDuration rest = 0 := by linarith
      have htP : t = P.duration := by linarith
      have hr0 : elapsedAt rest j 0 = totalWork rest j :=
        elapsedAt_of_ge_totalDuration rest j (by linarith)
      rw [elapsedAt_zero] at hr0
      simp only [List.cons_append, elapsedAt, ht0, hP, ↓reduceIte]
      have hsub : t - (P.duration + totalDuration rest) = 0 := by linarith
      rw [hsub, htP, elapsedAt_zero, ← hr0, add_zero, add_zero]
    · simp only [List.cons_append, elapsedAt, ht0, hP, ↓reduceIte]
      rw [ih (by linarith)]
      ring_nf

lemma sum_elapsedAt_le {n : ℕ} (S : Schedule n) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j : Fin n, elapsedAt S j t ≤ t := by
  induction S generalizing t with
  | nil => simpa
  | cons P rest ih =>
    by_cases ht0 : t ≤ 0
    · have : t = 0 := le_antisymm ht0 ht
      subst this; simp
    · by_cases htP : t ≤ P.duration
      · simp only [elapsedAt, ht0, htP, ↓reduceIte]
        rw [← Finset.mul_sum]
        calc t * ∑ j : Fin n, P.rate j ≤ t * 1 :=
              mul_le_mul_of_nonneg_left P.rate_sum_le ht
          _ = t := mul_one t
      · simp only [elapsedAt, ht0, htP, ↓reduceIte]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : P.duration * ∑ j : Fin n, P.rate j ≤ P.duration := by
          calc P.duration * ∑ j : Fin n, P.rate j ≤ P.duration * 1 :=
                mul_le_mul_of_nonneg_left P.rate_sum_le (le_of_lt P.duration_pos)
            _ = P.duration := mul_one P.duration
        have h2 : ∑ j : Fin n, elapsedAt rest j (t - P.duration) ≤ t - P.duration :=
          ih (by linarith)
        linarith

/-- A schedule completes all jobs `p` if every job receives at least `p j` total work. -/
def CompletesAll {n : ℕ} (S : Schedule n) (p : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, p j ≤ totalWork S j

/-- Exact completion time of job `j` under schedule `S` and true sizes `p`. -/
noncomputable def completionTime {n : ℕ} (S : Schedule n) (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ p j ≤ elapsedAt S j t}

lemma completionTime_nonneg {n : ℕ} (S : Schedule n) (p : Fin n → ℝ) (j : Fin n) :
    0 ≤ completionTime S p j := by
  unfold completionTime
  by_cases hne : ({t : ℝ | 0 ≤ t ∧ p j ≤ elapsedAt S j t}).Nonempty
  · exact Real.sInf_nonneg (fun t ht => ht.1)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

lemma completionTime_le_of_elapsedAt_ge {n : ℕ} (S : Schedule n) (p : Fin n → ℝ) (j : Fin n)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : p j ≤ elapsedAt S j t) :
    completionTime S p j ≤ t := by
  apply csInf_le
  · exact ⟨0, fun x hx => hx.1⟩
  · exact ⟨ht0, ht⟩

lemma completionTime_le_totalDuration {n : ℕ} (S : Schedule n) (p : Fin n → ℝ) (j : Fin n)
    (hcomp : p j ≤ totalWork S j) :
    completionTime S p j ≤ totalDuration S :=
  completionTime_le_of_elapsedAt_ge S p j (totalDuration_nonneg S)
    (by rwa [elapsedAt_totalDuration])

lemma elapsedAt_completionTime_ge {n : ℕ} (S : Schedule n) (p : Fin n → ℝ) (j : Fin n)
    (hcomp : p j ≤ totalWork S j) :
    p j ≤ elapsedAt S j (completionTime S p j) := by
  let A : Set ℝ := {t : ℝ | 0 ≤ t ∧ p j ≤ elapsedAt S j t}
  have hne : A.Nonempty := ⟨totalDuration S, totalDuration_nonneg S, by rwa [elapsedAt_totalDuration]⟩
  have hbdd : BddBelow A := ⟨0, fun x hx => hx.1⟩
  have hclosed : IsClosed A := by
    have h1 : IsClosed {t : ℝ | 0 ≤ t} := isClosed_Ici
    have h2 : IsClosed {t : ℝ | p j ≤ elapsedAt S j t} :=
      isClosed_le continuous_const (elapsedAt_continuous S j)
    exact h1.inter h2
  exact (hclosed.csInf_mem hne hbdd).2

lemma elapsedAt_lt_of_lt_completionTime {n : ℕ} (S : Schedule n) (p : Fin n → ℝ) (j : Fin n)
    (hp : 0 < p j) {t : ℝ} (ht : t < completionTime S p j) :
    elapsedAt S j t < p j := by
  by_cases ht0 : t ≤ 0
  · rw [elapsedAt_of_nonpos S j ht0]; exact hp
  · by_contra hge
    push Not at hge
    have hle := completionTime_le_of_elapsedAt_ge S p j (by linarith) hge
    linarith

lemma completionTime_pos {n : ℕ} (S : Schedule n) (p : Fin n → ℝ) (j : Fin n)
    (hp : 0 < p j) (hcomp : p j ≤ totalWork S j) :
    0 < completionTime S p j := by
  have hge := elapsedAt_completionTime_ge S p j hcomp
  have h0 := completionTime_nonneg S p j
  rcases h0.eq_or_lt with h | h
  · rw [← h, elapsedAt_zero] at hge; linarith
  · exact h

lemma elapsedAt_completionTime {n : ℕ} (S : Schedule n) (p : Fin n → ℝ) (j : Fin n)
    (hp : 0 ≤ p j) (hcomp : p j ≤ totalWork S j) :
    elapsedAt S j (completionTime S p j) = p j := by
  apply le_antisymm _ (elapsedAt_completionTime_ge S p j hcomp)
  rcases hp.eq_or_lt with hp0 | hp_pos
  · rw [← hp0]
    have hle : completionTime S p j ≤ 0 :=
      completionTime_le_of_elapsedAt_ge S p j le_rfl (by simp [← hp0])
    have h0 : completionTime S p j = 0 := le_antisymm hle (completionTime_nonneg S p j)
    rw [h0, elapsedAt_zero]
  · by_contra hgt
    push Not at hgt
    set c := completionTime S p j
    have hc_pos : 0 < c := completionTime_pos S p j hp_pos hcomp
    set δ := min (c / 2) ((elapsedAt S j c - p j) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hlt : c - δ < c := by linarith
    have he_lt : elapsedAt S j (c - δ) < p j :=
      elapsedAt_lt_of_lt_completionTime S p j hp_pos hlt
    have hlip : elapsedAt S j c - elapsedAt S j (c - δ) ≤ c - (c - δ) :=
      elapsedAt_sub_le S j (by linarith)
    have hδ_le : δ ≤ (elapsedAt S j c - p j) / 2 := min_le_right _ _
    linarith

lemma lt_completionTime_of_elapsedAt_lt {n : ℕ} (S : Schedule n) (p : Fin n → ℝ) (j : Fin n)
    (hcomp : p j ≤ totalWork S j) {t : ℝ} (ht : elapsedAt S j t < p j) :
    t < completionTime S p j := by
  by_contra hge
  push Not at hge
  have h1 : elapsedAt S j (completionTime S p j) ≤ elapsedAt S j t := elapsedAt_mono S j hge
  have h2 : p j ≤ elapsedAt S j (completionTime S p j) := elapsedAt_completionTime_ge S p j hcomp
  linarith

lemma completionTime_append_of_le {n : ℕ} (S₁ S₂ : Schedule n) (p : Fin n → ℝ) (j : Fin n)
    (hp : 0 < p j) (hcomp : p j ≤ totalWork S₁ j) :
    completionTime (S₁ ++ S₂) p j = completionTime S₁ p j := by
  have hc1_le : completionTime S₁ p j ≤ totalDuration S₁ :=
    completionTime_le_totalDuration S₁ p j hcomp
  have hc1_nn : 0 ≤ completionTime S₁ p j := completionTime_nonneg S₁ p j
  have hcomp12 : p j ≤ totalWork (S₁ ++ S₂) j := by
    rw [totalWork_append]; linarith [totalWork_nonneg S₂ j]
  apply le_antisymm
  · apply completionTime_le_of_elapsedAt_ge _ _ _ hc1_nn
    rw [elapsedAt_append_left S₁ S₂ j hc1_le]
    exact elapsedAt_completionTime_ge S₁ p j hcomp
  · by_contra hlt
    push Not at hlt
    have hc12_le : completionTime (S₁ ++ S₂) p j ≤ totalDuration S₁ := le_trans (le_of_lt hlt) hc1_le
    have he := elapsedAt_completionTime_ge (S₁ ++ S₂) p j hcomp12
    rw [elapsedAt_append_left S₁ S₂ j hc12_le] at he
    have he_lt := elapsedAt_lt_of_lt_completionTime S₁ p j hp hlt
    linarith

lemma completionTime_append_of_gt {n : ℕ} (S₁ S₂ : Schedule n) (p : Fin n → ℝ) (j : Fin n)
    (hgt : totalWork S₁ j < p j) (hcomp : p j ≤ totalWork (S₁ ++ S₂) j) :
    completionTime (S₁ ++ S₂) p j =
      totalDuration S₁ + completionTime S₂ (fun i => p i - totalWork S₁ i) j := by
  have hcomp2 : p j - totalWork S₁ j ≤ totalWork S₂ j := by
    rw [totalWork_append] at hcomp; linarith
  have hp2 : 0 < p j - totalWork S₁ j := by linarith
  have hc2_nn : 0 ≤ completionTime S₂ (fun i => p i - totalWork S₁ i) j :=
    completionTime_nonneg S₂ _ j
  have htd1 : 0 ≤ totalDuration S₁ := totalDuration_nonneg S₁
  apply le_antisymm
  · apply completionTime_le_of_elapsedAt_ge _ _ _ (by linarith)
    rw [elapsedAt_append_right S₁ S₂ j (by linarith)]
    have hsub : totalDuration S₁ + completionTime S₂ (fun i => p i - totalWork S₁ i) j -
        totalDuration S₁ = completionTime S₂ (fun i => p i - totalWork S₁ i) j := by ring
    rw [hsub]
    have hge := elapsedAt_completionTime_ge S₂ (fun i => p i - totalWork S₁ i) j hcomp2
    linarith
  · have hc12_gt : totalDuration S₁ < completionTime (S₁ ++ S₂) p j := by
      apply lt_completionTime_of_elapsedAt_lt _ _ _ hcomp
      rw [elapsedAt_append_left S₁ S₂ j le_rfl, elapsedAt_totalDuration]
      exact hgt
    have he := elapsedAt_completionTime_ge (S₁ ++ S₂) p j hcomp
    rw [elapsedAt_append_right S₁ S₂ j (le_of_lt hc12_gt)] at he
    have hc2_le : completionTime S₂ (fun i => p i - totalWork S₁ i) j ≤
        completionTime (S₁ ++ S₂) p j - totalDuration S₁ :=
      completionTime_le_of_elapsedAt_ge S₂ _ j (by linarith) (by linarith)
    linarith

/-- Total completion time (sum of completion times of all jobs). -/
noncomputable def totalCompletionTime {n : ℕ} (S : Schedule n) (p : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, completionTime S p j

/-- Non-clairvoyant causality condition for a deterministic schedule-producing algorithm. -/
def IsCausalAt {n : ℕ} (_y : Fin n → ℝ) (alg : (Fin n → ℝ) → Schedule n) : Prop :=
  ∀ (p p' : Fin n → ℝ), (∀ j, 0 < p j) → (∀ j, 0 < p' j) →
    ∀ t : ℝ, 0 ≤ t →
      (∀ j, (completionTime (alg p) p j ≤ t → p' j = p j) ∧
            (t < completionTime (alg p) p j → elapsedAt (alg p) j t < p' j)) →
      ∀ s : ℝ, 0 ≤ s → s < t → ∀ j, rateAt (alg p) s j = rateAt (alg p') s j

/-- A causal randomized non-clairvoyant scheduler against an oblivious adversary. -/
structure CausalRandomizedScheduler where
  Ω : (n : ℕ) → (Fin n → ℝ) → Type
  fintypeΩ : ∀ n y, Fintype (Ω n y)
  nonemptyΩ : ∀ n y, Nonempty (Ω n y)
  run : ∀ n (y : Fin n → ℝ), Ω n y → (Fin n → ℝ) → Schedule n
  completes : ∀ n y ω p, (∀ j, 0 < y j) → (∀ j, 0 < p j) → CompletesAll (run n y ω p) p
  causal : ∀ n y ω, (∀ j, 0 < y j) → IsCausalAt y (run n y ω)

attribute [instance] CausalRandomizedScheduler.fintypeΩ
attribute [instance] CausalRandomizedScheduler.nonemptyΩ

/-- Expected total completion time of a randomized scheduler on predictions `y` and true sizes `p`. -/
noncomputable def expectedCost (A : CausalRandomizedScheduler) (n : ℕ) (y p : Fin n → ℝ) : ℝ :=
  (∑ ω : A.Ω n y, totalCompletionTime (A.run n y ω p) p) / (Fintype.card (A.Ω n y) : ℝ)

/-! ### Permutation / Reindexing helpers -/

/-- Reindex a piece from sorted coordinates `i` back to original coordinates `σ i`. -/
def Piece.reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Piece n) : Piece n where
  duration := P.duration
  duration_pos := P.duration_pos
  rate := fun j => P.rate (σ.symm j)
  rate_nonneg := fun j => P.rate_nonneg (σ.symm j)
  rate_sum_le := by
    simpa [Equiv.sum_comp σ.symm] using P.rate_sum_le

/-- Reindex a schedule from sorted coordinates `i` back to original coordinates `σ i`. -/
def reindexSchedule {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Schedule n) : Schedule n :=
  S.map (Piece.reindex σ)

@[simp] lemma totalDuration_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Schedule n) :
    totalDuration (reindexSchedule σ S) = totalDuration S := by
  induction S with
  | nil => rfl
  | cons P rest ih =>
    change P.duration + totalDuration (reindexSchedule σ rest) = P.duration + totalDuration rest
    rw [ih]

@[simp] lemma totalWork_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Schedule n) (j : Fin n) :
    totalWork (reindexSchedule σ S) j = totalWork S (σ.symm j) := by
  induction S with
  | nil => rfl
  | cons P rest ih =>
    change P.duration * P.rate (σ.symm j) + totalWork (reindexSchedule σ rest) j =
      P.duration * P.rate (σ.symm j) + totalWork rest (σ.symm j)
    rw [ih]

@[simp] lemma rateAt_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Schedule n) (t : ℝ) (j : Fin n) :
    rateAt (reindexSchedule σ S) t j = rateAt S t (σ.symm j) := by
  induction S generalizing t with
  | nil => rfl
  | cons P rest ih =>
    simp only [reindexSchedule, List.map_cons, rateAt, Piece.reindex]
    split_ifs
    · rfl
    · rfl
    · exact ih (t - P.duration)

@[simp] lemma elapsedAt_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Schedule n) (j : Fin n)
    (t : ℝ) :
    elapsedAt (reindexSchedule σ S) j t = elapsedAt S (σ.symm j) t := by
  induction S generalizing t with
  | nil => rfl
  | cons P rest ih =>
    simp only [reindexSchedule, List.map_cons, elapsedAt, Piece.reindex]
    split_ifs
    · rfl
    · rfl
    · exact congrArg (P.duration * P.rate (σ.symm j) + ·) (ih (t - P.duration))

lemma completesAll_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Schedule n) (p : Fin n → ℝ)
    (hcomp : CompletesAll S (p ∘ σ)) :
    CompletesAll (reindexSchedule σ S) p := by
  intro j
  rw [totalWork_reindex]
  simpa using hcomp (σ.symm j)

lemma completionTime_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Schedule n) (p : Fin n → ℝ)
    (j : Fin n) :
    completionTime (reindexSchedule σ S) p j = completionTime S (p ∘ σ) (σ.symm j) := by
  unfold completionTime
  congr 1
  ext t
  simp

lemma totalCompletionTime_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Schedule n) (p : Fin n → ℝ) :
    totalCompletionTime (reindexSchedule σ S) p = totalCompletionTime S (p ∘ σ) := by
  unfold totalCompletionTime
  simp_rw [completionTime_reindex]
  exact Equiv.sum_comp σ.symm (fun i => completionTime S (p ∘ σ) i)

lemma isCausalAt_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ)
    (alg : (Fin n → ℝ) → Schedule n)
    (hc : IsCausalAt (y ∘ σ) alg) :
    IsCausalAt y (fun p => reindexSchedule σ (alg (p ∘ σ))) := by
  intro p p' hp hp' t ht hagree s hs0 hst j
  rw [rateAt_reindex, rateAt_reindex]
  apply hc (p ∘ σ) (p' ∘ σ) (fun i => hp (σ i)) (fun i => hp' (σ i)) t ht _ s hs0 hst (σ.symm j)
  intro i
  have hi := hagree (σ i)
  rw [completionTime_reindex, elapsedAt_reindex, Equiv.symm_apply_apply] at hi
  exact hi

end

end CubeRootScheduling.Upper
