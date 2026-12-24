import WseptFixedMachines.BasicLemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lemma HSB: Heterogeneous Adaptive Self-Blocking

For every `m ≥ 2`, every finite instance `I : Instance n`, every `t > 0`, and every admissible
adaptive, randomized, idling, non-anticipatory, censored-observation policy `π : Policy m n`:

  `cH m * t ^ 2 * (min (I.Q t) 1) ^ (m + 1) ≤ (OPT m n hm I.eqRatio).toReal`,

where `cH m := 1 / (2 * (8 * m) ^ m)`.

Proof method (direct backward induction — completely eliminates constructing a continuous-time
Poisson point process while preserving the exact constant `cH m`):
- Case `∃ j, q_j(t) > δ := Q̂ / (4m)`: immediate from start/size independence (`OPT ≥ own ≥ μ_j^2 ≥ t^2 q_j^2`).
- Case `∀ j, q_j(t) ≤ δ`: consider the `m` disjoint intervals `I_a = [2aδ, (2a+1)δ]` (`a ∈ Fin m`)
  separated by gaps of length `δ ≥ max_j q_j`. By backward induction on `n - r` over `startState r`
  (using `measure_prod_pi_inter_coord`, `overlap_unique`, `lenIn_add_overlap`, and
  `1 - q ≤ exp(-q) ≤ exp(-α)`), the probability that every interval `I_a` is overlapped by some
  long job (`P_{J_r} > t`) is at least `(1 - exp(-δ))^m ≥ (δ/2)^m = (Q̂/(8m))^m`.
  Note `q_j = 0` segments automatically have `overlap = 0` (no special case needed!).
  On this event, `m` distinct long jobs finish strictly after `t` and all finish their hazard
  segment before `2mδ = Q̂/2`. Hence the remaining jobs have hazard `≥ Q̂/2`, weight `≥ t Q̂/2`,
  and start time `≥ t` (either the `m`-th long job starts `≥ t`, or all `m` machines are occupied
  by these `m` long jobs through time `t`).
-/

namespace WseptFixedMachines

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The HSB constant `c_H(m) = 1 / (2 * (8m)^m)`. -/
noncomputable def cH (m : ℕ) : ℝ := 1 / (2 * (8 * (m : ℝ)) ^ m)

lemma cH_pos {m : ℕ} (hm : 0 < m) : 0 < cH m := by
  unfold cH; positivity

/-! ## Elementary interval-overlap and exponential inequalities -/

/-- Overlap length of segment `[h, h + q)` with interval `[2aδ, (2a+1)δ]`. -/
def overlap (δ : ℝ) (a : ℕ) (h q : ℝ) : ℝ :=
  max 0 (min (h + q) ((2 * (a : ℝ) + 1) * δ) - max h (2 * (a : ℝ) * δ))

/-- Remaining length of interval `[2aδ, (2a+1)δ] ∩ [h, Q]`. -/
def lenIn (Q δ : ℝ) (a : ℕ) (h : ℝ) : ℝ :=
  max 0 (min Q ((2 * (a : ℝ) + 1) * δ) - max h (2 * (a : ℝ) * δ))

/-- Backward-induction survival target product. -/
noncomputable def target {m : ℕ} (Q δ : ℝ) (U : Finset (Fin m)) (h : ℝ) : ℝ :=
  ∏ a ∈ U, (1 - Real.exp (-lenIn Q δ a.1 h))

lemma overlap_nonneg (δ : ℝ) (a : ℕ) (h q : ℝ) : 0 ≤ overlap δ a h q := le_max_left _ _

lemma lenIn_nonneg (Q δ : ℝ) (a : ℕ) (h : ℝ) : 0 ≤ lenIn Q δ a h := le_max_left _ _

lemma overlap_le_q {δ : ℝ} {a : ℕ} {h q : ℝ} (hq : 0 ≤ q) : overlap δ a h q ≤ q := by
  unfold overlap
  refine max_le hq ?_
  have h1 : min (h + q) ((2 * (a : ℝ) + 1) * δ) ≤ h + q := min_le_left _ _
  have h2 : h ≤ max h (2 * (a : ℝ) * δ) := le_max_left _ _
  linarith

lemma overlap_zero_of_q_zero (δ : ℝ) (a : ℕ) (h : ℝ) : overlap δ a h 0 = 0 :=
  le_antisymm (overlap_le_q le_rfl) (overlap_nonneg δ a h 0)

lemma overlap_pos_imp_lt_hi {δ : ℝ} {a : ℕ} {h q : ℝ} (hp : 0 < overlap δ a h q) :
    h < (2 * (a : ℝ) + 1) * δ := by
  unfold overlap at hp
  have hlt : 0 < min (h + q) ((2 * (a : ℝ) + 1) * δ) - max h (2 * (a : ℝ) * δ) := by
    by_contra hc; rw [not_lt] at hc; linarith [max_eq_left hc]
  have h1 : max h (2 * (a : ℝ) * δ) < min (h + q) ((2 * (a : ℝ) + 1) * δ) := by linarith
  exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h1 (min_le_right _ _))

lemma overlap_unique {δ : ℝ} {a b : ℕ} {h q : ℝ} (hq : q ≤ δ)
    (ha : 0 < overlap δ a h q) (hb : 0 < overlap δ b h q) : a = b := by
  have hstep : ∀ {x y : ℕ}, x < y → 0 < overlap δ x h q → 0 < overlap δ y h q → False := by
    intro x y hxy hx hy
    unfold overlap at hx hy
    have h1 : max h (2 * (x : ℝ) * δ) < min (h + q) ((2 * (x : ℝ) + 1) * δ) := by
      by_contra hc; rw [not_lt] at hc
      have : max 0 (min (h + q) ((2 * (x : ℝ) + 1) * δ) - max h (2 * (x : ℝ) * δ)) = 0 :=
        max_eq_left (by linarith)
      rw [this] at hx; exact lt_irrefl 0 hx
    have h2 : max h (2 * (y : ℝ) * δ) < min (h + q) ((2 * (y : ℝ) + 1) * δ) := by
      by_contra hc; rw [not_lt] at hc
      have : max 0 (min (h + q) ((2 * (y : ℝ) + 1) * δ) - max h (2 * (y : ℝ) * δ)) = 0 :=
        max_eq_left (by linarith)
      rw [this] at hy; exact lt_irrefl 0 hy
    have hx_lt : h < (2 * (x : ℝ) + 1) * δ :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h1 (min_le_right _ _))
    have hy_gt : 2 * (y : ℝ) * δ < h + q :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h2 (min_le_left _ _))
    have hxy' : (x : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hxy
    have hδ : 0 < δ := by
      have : 0 < min (h + q) ((2 * (x : ℝ) + 1) * δ) - max h (2 * (x : ℝ) * δ) := by linarith
      have : 2 * (x : ℝ) * δ < (2 * (x : ℝ) + 1) * δ :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h1 (min_le_right _ _))
      linarith
    nlinarith
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd (hstep hlt ha hb) id
  · exact heq
  · exact absurd (hstep hgt hb ha) id

lemma lenIn_eq_of_overlap_zero {Q δ : ℝ} {a : ℕ} {h q : ℝ} (hq : 0 ≤ q) (hQ : h + q ≤ Q)
    (hz : overlap δ a h q = 0) : lenIn Q δ a (h + q) = lenIn Q δ a h := by
  unfold overlap at hz; unfold lenIn
  have hle : min (h + q) ((2 * (a : ℝ) + 1) * δ) ≤ max h (2 * (a : ℝ) * δ) := by
    have := le_max_right (0 : ℝ) (min (h + q) ((2 * (a : ℝ) + 1) * δ) - max h (2 * (a : ℝ) * δ))
    linarith
  by_cases hcase : h + q ≤ (2 * (a : ℝ) + 1) * δ
  · have h1 : h + q ≤ max h (2 * (a : ℝ) * δ) := by rwa [min_eq_left hcase] at hle
    have h2 : max (h + q) (2 * (a : ℝ) * δ) = max h (2 * (a : ℝ) * δ) := by
      apply le_antisymm (max_le h1 (le_max_right _ _)) (max_le (le_trans (by linarith) (le_max_left _ _)) (le_max_right _ _))
    rw [h2]
  · push_neg at hcase
    have h1 : (2 * (a : ℝ) + 1) * δ ≤ max h (2 * (a : ℝ) * δ) := by
      rwa [min_eq_right hcase.le] at hle
    have h2 : min Q ((2 * (a : ℝ) + 1) * δ) - max (h + q) (2 * (a : ℝ) * δ) ≤ 0 := by
      have : min Q ((2 * (a : ℝ) + 1) * δ) ≤ (2 * (a : ℝ) + 1) * δ := min_le_right _ _
      have : max h (2 * (a : ℝ) * δ) ≤ max (h + q) (2 * (a : ℝ) * δ) :=
        max_le_max_right _ (by linarith)
      linarith
    have h3 : min Q ((2 * (a : ℝ) + 1) * δ) - max h (2 * (a : ℝ) * δ) ≤ 0 := by
      linarith [min_le_right Q ((2 * (a : ℝ) + 1) * δ)]
    rw [max_eq_left h2, max_eq_left h3]

lemma lenIn_add_overlap {Q δ : ℝ} {a : ℕ} {h q : ℝ} (hq : 0 ≤ q) (hQ : h + q ≤ Q) :
    lenIn Q δ a h = overlap δ a h q + lenIn Q δ a (h + q) := by
  by_cases hz : overlap δ a h q = 0
  · rw [hz, zero_add, lenIn_eq_of_overlap_zero hq hQ hz]
  · have hp : 0 < overlap δ a h q := lt_of_le_of_ne (overlap_nonneg δ a h q) (Ne.symm hz)
    unfold overlap at hp ⊢; unfold lenIn
    set lo := 2 * (a : ℝ) * δ
    set hi := (2 * (a : ℝ) + 1) * δ
    have hlt : max h lo < min (h + q) hi := by
      by_contra hc; rw [not_lt] at hc
      have : max 0 (min (h + q) hi - max h lo) = 0 := max_eq_left (by linarith)
      linarith
    rw [max_eq_right (by linarith : 0 ≤ min (h + q) hi - max h lo)]
    by_cases hhi : h + q ≤ hi
    · have hlt' : max h lo < h + q := by rwa [min_eq_left hhi] at hlt
      rw [min_eq_left hhi, max_eq_left (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hlt'))]
      by_cases hQhi : h + q ≤ min Q hi
      · rw [max_eq_right (by linarith : 0 ≤ min Q hi - (h + q)),
            max_eq_right (by linarith : 0 ≤ min Q hi - max h lo)]
        ring
      · push_neg at hQhi
        -- Impossible since h + q ≤ Q and h + q ≤ hi!
        exact absurd (le_min hQ hhi) (not_le.mpr hQhi)
    · push_neg at hhi
      have hminQ : min Q hi = hi := min_eq_right (le_trans hhi.le hQ)
      rw [min_eq_right hhi.le, hminQ,
          max_eq_left (by linarith [le_max_left (h + q) lo] : hi - max (h + q) lo ≤ 0),
          max_eq_right (by linarith [min_le_right (h + q) hi] : 0 ≤ hi - max h lo),
          add_zero]

lemma lenIn_init {m : ℕ} {Q δ : ℝ} {a : Fin m} (hδ : 0 ≤ δ) (hQ : 2 * (m : ℝ) * δ ≤ Q) :
    lenIn Q δ a.1 0 = δ := by
  unfold lenIn
  have ha1 : (a.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast a.2
  have hlo : 0 ≤ 2 * (a.1 : ℝ) * δ := by positivity
  have hhi : (2 * (a.1 : ℝ) + 1) * δ ≤ Q := by nlinarith
  rw [min_eq_right hhi, max_eq_right hlo, max_eq_right (by linarith)]
  ring

lemma target_nonneg {m : ℕ} (Q δ : ℝ) (U : Finset (Fin m)) (h : ℝ) :
    0 ≤ target Q δ U h := by
  refine Finset.prod_nonneg fun a _ => ?_
  have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (lenIn_nonneg Q δ a.1 h))
  linarith

lemma target_le_one {m : ℕ} (Q δ : ℝ) (U : Finset (Fin m)) (h : ℝ) :
    target Q δ U h ≤ 1 := by
  unfold target
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0 : 0 ≤ 1 - Real.exp (-lenIn Q δ a.1 h) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (lenIn_nonneg Q δ a.1 h))]
    have h1 : 1 - Real.exp (-lenIn Q δ a.1 h) ≤ 1 := by
      linarith [Real.exp_pos (-lenIn Q δ a.1 h)]
    have hsnn : 0 ≤ ∏ x ∈ s, (1 - Real.exp (-lenIn Q δ x.1 h)) :=
      Finset.prod_nonneg fun x _ => by
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (lenIn_nonneg Q δ x.1 h))]
    exact mul_le_one₀ h1 hsnn ih

lemma target_step_ineq {q α L : ℝ} (hq1 : q ≤ 1) (hα : α ≤ q) (hL : 0 ≤ L) :
    1 - Real.exp (-(α + L)) ≤ q + (1 - q) * (1 - Real.exp (-L)) := by
  have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have h2 : Real.exp (-q) ≤ Real.exp (-α) := Real.exp_le_exp.mpr (by linarith)
  have h3 : (1 - q) * Real.exp (-L) ≤ Real.exp (-α) * Real.exp (-L) :=
    mul_le_mul_of_nonneg_right (le_trans h1 h2) (Real.exp_pos _).le
  rw [← Real.exp_add] at h3
  have heq : -α + -L = -(α + L) := by ring
  rw [heq] at h3
  linarith

lemma one_sub_exp_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos : 0 < 1 + x := by linarith
  have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hpos h1
  have h3 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
  linarith

/-! ## Backward induction for adaptive interval hitting -/

section HSBInduction

variable {m n : ℕ}

/-- The event that all `n` jobs start in `exec` and every interval `a ∈ U` is overlapped by
some job started at decision index `s ∈ [r, n)` whose realized processing time exceeds `t`. -/
def hsbGood (hm : 0 < m) (I : Instance n) (π : Policy m n) (t δ : ℝ)
    (r : ℕ) (U : Finset (Fin m)) : Set (π.Ξ × (Fin n → ℝ≥0)) :=
  {x | (∀ j : Fin n, π.startTime hm x j < ⊤) ∧
    ∀ a ∈ U, ∃ (s : Fin n) (S : Finset (Fin n)) (j : Fin n), r ≤ s.1 ∧
      (∃ s₀, State.startState hm (π.decide x.1) x.2 s.1 = some s₀ ∧ s₀.startedSet = S) ∧
      (∃ s₀ s' τ' i, State.startState hm (π.decide x.1) x.2 s.1 = some s₀ ∧
        State.findNextStart (π.decide x.1) (n + 1) s₀ = some (s', τ', j, i)) ∧
      0 < overlap δ a.1 (∑ k ∈ S, I.tailProb k t) (I.tailProb j t) ∧
      t < (x.2 j : ℝ)}

lemma measurableSet_allStarted (hm : 0 < m) (π : Policy m n) :
    MeasurableSet {x : π.Ξ × (Fin n → ℝ≥0) | ∀ j : Fin n, π.startTime hm x j < ⊤} := by
  have eq : {x : π.Ξ × (Fin n → ℝ≥0) | ∀ j : Fin n, π.startTime hm x j < ⊤} =
      ⋂ j : Fin n, {x | π.startTime hm x j < ⊤} := by ext x; simp
  rw [eq]; exact MeasurableSet.iInter fun j => measurableSet_lt (π.measurable_startTime hm j) measurable_const

lemma measurableSet_hsbGood (hm : 0 < m) (I : Instance n) (π : Policy m n) (t δ : ℝ)
    (r : ℕ) (U : Finset (Fin m)) :
    MeasurableSet (hsbGood hm I π t δ r U) := by
  have heq_set : hsbGood hm I π t δ r U =
      {x : π.Ξ × (Fin n → ℝ≥0) | ∀ j : Fin n, π.startTime hm x j < ⊤} ∩
      {x : π.Ξ × (Fin n → ℝ≥0) | ∀ a ∈ U, ∃ (s : Fin n) (S : Finset (Fin n)) (j : Fin n),
        r ≤ s.1 ∧
        (∃ s₀, State.startState hm (π.decide x.1) x.2 s.1 = some s₀ ∧ s₀.startedSet = S) ∧
        (∃ s₀ s' τ' i, State.startState hm (π.decide x.1) x.2 s.1 = some s₀ ∧
          State.findNextStart (π.decide x.1) (n + 1) s₀ = some (s', τ', j, i)) ∧
        0 < overlap δ a.1 (∑ k ∈ S, I.tailProb k t) (I.tailProb j t) ∧
        t < (x.2 j : ℝ)} := rfl
  rw [heq_set]
  refine (measurableSet_allStarted hm π).inter ?_
  have eq : {x : π.Ξ × (Fin n → ℝ≥0) | ∀ a ∈ U, ∃ (s : Fin n) (S : Finset (Fin n)) (j : Fin n),
      r ≤ s.1 ∧
      (∃ s₀, State.startState hm (π.decide x.1) x.2 s.1 = some s₀ ∧ s₀.startedSet = S) ∧
      (∃ s₀ s' τ' i, State.startState hm (π.decide x.1) x.2 s.1 = some s₀ ∧
        State.findNextStart (π.decide x.1) (n + 1) s₀ = some (s', τ', j, i)) ∧
      0 < overlap δ a.1 (∑ k ∈ S, I.tailProb k t) (I.tailProb j t) ∧
      t < (x.2 j : ℝ)} =
      ⋂ a ∈ U, ⋃ s : Fin n, ⋃ S : Finset (Fin n), ⋃ j : Fin n,
        if r ≤ s.1 ∧ 0 < overlap δ a.1 (∑ k ∈ S, I.tailProb k t) (I.tailProb j t) then
          ({x | ∃ s₀, State.startState hm (π.decide x.1) x.2 s.1 = some s₀ ∧ s₀.startedSet = S} ∩
           {x | ∃ s₀ s' τ' i, State.startState hm (π.decide x.1) x.2 s.1 = some s₀ ∧
             State.findNextStart (π.decide x.1) (n + 1) s₀ = some (s', τ', j, i)}) ∩
          {x | t < (x.2 j : ℝ)}
        else ∅ := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
    refine forall₂_congr fun a _ => exists_congr fun s => exists_congr fun S => exists_congr fun j => ?_
    split_ifs with h
    · exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h2, h3⟩, h5⟩,
             fun ⟨⟨h2, h3⟩, h5⟩ => ⟨h.1, h2, h3, h.2, h5⟩⟩
    · simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, _, _, h4, _⟩; exact h ⟨h1, h4⟩
  rw [eq]
  refine Finset.measurableSet_biInter U fun a _ => MeasurableSet.iUnion fun s =>
    MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun j => ?_
  split_ifs
  · exact ((π.measurable_startState_startedSet hm s.1 S).inter
      (π.measurable_nextStartJob hm s.1 j)).inter
      (measurableSet_lt measurable_const (NNReal.continuous_coe.measurable.comp ((measurable_pi_apply j).comp measurable_snd)))
  · exact MeasurableSet.empty

/-- Backward induction: conditional probability of hitting all remaining intervals in `U` from
any non-anticipatory event `A` sitting at `startState r` with `startedSet = S` is at least
`target (I.Q t) δ U (∑ k ∈ S, q_k)`. -/
lemma hsb_hit_prob_aux (hm : 0 < m) (I : Instance n) (π : Policy m n) (t δ : ℝ)
    (hqle : ∀ j : Fin n, I.tailProb j t ≤ δ) (hδ1 : δ ≤ 1)
    (hfull : (π.meas I) {x | ∀ j : Fin n, π.startTime hm x j < ⊤} = 1) :
    ∀ (k : ℕ) (r : ℕ) (hr : r + k = n) (S : Finset (Fin n)) (hSc : S.card = r)
      (U : Finset (Fin m)) (A : Set (π.Ξ × (Fin n → ℝ≥0)))
      (hAm : MeasurableSet A) (hAd : SetDependsOn S A)
      (hAS : A ⊆ {x | ∃ s₀, State.startState hm (π.decide x.1) x.2 r = some s₀ ∧ s₀.startedSet = S}),
      ENNReal.ofReal (target (I.Q t) δ U (∑ j ∈ S, I.tailProb j t)) * (π.meas I) A ≤
        (π.meas I) (A ∩ hsbGood hm I π t δ r U) := by
  intro k; induction k with
  | zero =>
    intro r hr S hSc U A hAm hAd hAS
    have hrn : r = n := by omega
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hSc, hrn, Fintype.card_fin])
    have hhQ : ∑ j ∈ S, I.tailProb j t = I.Q t := by rw [hSuniv]; rfl
    by_cases hU : U = ∅
    · subst hU
      have htar : target (I.Q t) δ (∅ : Finset (Fin m)) (∑ j ∈ S, I.tailProb j t) = 1 := by simp [target]
      rw [htar, ENNReal.ofReal_one, one_mul]
      have hsub : A ∩ {x | ∀ j : Fin n, π.startTime hm x j < ⊤} ⊆ A ∩ hsbGood hm I π t δ r (∅ : Finset (Fin m)) :=
        fun x ⟨h1, h2⟩ => ⟨h1, h2, by simp⟩
      have heq : (π.meas I) (A ∩ {x | ∀ j : Fin n, π.startTime hm x j < ⊤}) = (π.meas I) A := by
        have hcompl : (π.meas I) {x | ∀ j : Fin n, π.startTime hm x j < ⊤}ᶜ = 0 := by
          rw [measure_compl (measurableSet_allStarted hm π) (measure_ne_top _ _), measure_univ, hfull, tsub_self]
        exact le_antisymm (measure_mono Set.inter_subset_left) <| by
          calc (π.meas I) A ≤ (π.meas I) ((A ∩ {x | ∀ j, π.startTime hm x j < ⊤}) ∪
                {x | ∀ j, π.startTime hm x j < ⊤}ᶜ) := measure_mono fun x hx =>
                  (em (∀ j, π.startTime hm x j < ⊤)).elim (fun h => Or.inl ⟨hx, h⟩) Or.inr
            _ ≤ _ + _ := measure_union_le _ _
            _ = _ := by rw [hcompl, add_zero]
      rw [← heq]; exact measure_mono hsub
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hU
      have hlen0 : lenIn (I.Q t) δ a.1 (I.Q t) = 0 := by
        unfold lenIn
        refine max_eq_left ?_
        have h1 : min (I.Q t) ((2 * (a.1 : ℝ) + 1) * δ) ≤ I.Q t := min_le_left _ _
        have h2 : I.Q t ≤ max (I.Q t) (2 * (a.1 : ℝ) * δ) := le_max_left _ _
        linarith
      have htar0 : target (I.Q t) δ U (∑ j ∈ S, I.tailProb j t) = 0 := by
        rw [hhQ]; unfold target
        exact Finset.prod_eq_zero ha (by rw [hlen0]; simp)
      rw [htar0, ENNReal.ofReal_zero, zero_mul]; exact zero_le
  | succ k ih =>
    intro r hr S hSc U A hAm hAd hAS
    set h := ∑ j ∈ S, I.tailProb j t
    set allS : Set (π.Ξ × (Fin n → ℝ≥0)) := {x | ∀ j : Fin n, π.startTime hm x j < ⊤}
    have hallSm : MeasurableSet allS := measurableSet_allStarted hm π
    have hallSc : (π.meas I) allSᶜ = 0 := by
      rw [measure_compl hallSm (measure_ne_top _ _), measure_univ, hfull, tsub_self]
    have hinter_eq : ∀ E : Set (π.Ξ × (Fin n → ℝ≥0)), (π.meas I) (E ∩ allS) = (π.meas I) E := fun E =>
      le_antisymm (measure_mono Set.inter_subset_left) <| by
        calc (π.meas I) E ≤ (π.meas I) ((E ∩ allS) ∪ allSᶜ) :=
              measure_mono fun x hx => (em (x ∈ allS)).elim (fun h => Or.inl ⟨hx, h⟩) Or.inr
          _ ≤ (π.meas I) (E ∩ allS) + (π.meas I) allSᶜ := measure_union_le _ _
          _ = (π.meas I) (E ∩ allS) := by rw [hallSc, add_zero]
    let Aj : Fin n → Set (π.Ξ × (Fin n → ℝ≥0)) := fun j =>
      A ∩ {x | ∃ s₀ s' τ' i, State.startState hm (π.decide x.1) x.2 r = some s₀ ∧
        State.findNextStart (π.decide x.1) (n + 1) s₀ = some (s', τ', j, i)}
    have hAjm : ∀ j, MeasurableSet (Aj j) := fun j => hAm.inter (π.measurable_nextStartJob hm r j)
    have hAjd : ∀ j, SetDependsOn S (Aj j) := by
      intro j ξ p₁ p₂ hag
      have hdir : ∀ q₁ q₂, AgreeOn S q₁ q₂ → (ξ, q₁) ∈ Aj j → (ξ, q₂) ∈ Aj j := by
        intro q₁ q₂ hq ⟨hA1, s₀, s', τ', i, hs₀, hfn⟩
        obtain ⟨s₁, hs₁, hset⟩ := hAS hA1
        rw [hs₀] at hs₁; cases hs₁
        have hs₀' := State.startState_nonanticipatory hm (π.decide ξ) hs₀ (by rwa [hset])
        exact ⟨(hAd ξ q₁ q₂ hq).mp hA1, s₀, s', τ', i, hs₀', hfn⟩
      exact ⟨hdir p₁ p₂ hag, hdir p₂ p₁ fun l hl => (hag l hl).symm⟩
    have hdisj : Set.PairwiseDisjoint (↑Sᶜ : Set (Fin n)) Aj := by
      intro j₁ _ j₂ _ hne; rw [Function.onFun, Set.disjoint_left]
      intro x ⟨_, s1, s1', τ1, i1, hs1, hf1⟩ ⟨_, s2, s2', τ2, i2, hs2, hf2⟩
      rw [hs1] at hs2; cases hs2; rw [hf1] at hf2; cases hf2; exact hne rfl
    have hcover : A ∩ allS ⊆ ⋃ j ∈ Sᶜ, Aj j := by
      intro x ⟨hA, hall⟩
      obtain ⟨s₀, hs₀, hset⟩ := hAS hA
      have hsome := State.startState_isSome_of_all_started hm (π.decide x.1) x.2 hall (r + 1) (by omega)
      obtain ⟨s₁, hs₁⟩ := hsome
      simp only [State.startState, hs₀] at hs₁
      cases hfn : State.findNextStart (π.decide x.1) (n + 1) s₀ with
      | none => simp [hfn] at hs₁
      | some q =>
        rcases q with ⟨s', τ', j, i⟩
        have hv₀ := (State.startState_spec hm (π.decide x.1) x.2 hs₀).1
        have hnot := (State.findNextStart_spec hv₀ hfn).2.2.2.2.2.2.2.2.2.2.2.1
        have hrk' := (State.findNextStart_spec hv₀ hfn).2.2.2.1
        have hjnot : j ∈ Sᶜ := by
          rw [Finset.mem_compl, ← hset, State.mem_startedSet_iff, not_not]
          rw [State.isStarted, decide_eq_false_iff_not, not_not] at hnot
          rwa [hrk'] at hnot
        exact Set.mem_biUnion hjnot ⟨hA, s₀, s', τ', i, hs₀, hfn⟩
    have hstep : ∀ j ∈ Sᶜ,
        ENNReal.ofReal (target (I.Q t) δ U h) * (π.meas I) (Aj j) ≤
          (π.meas I) (Aj j ∩ hsbGood hm I π t δ r U) := by
      intro j hjc
      have hjnot : j ∉ S := Finset.mem_compl.mp hjc
      set q := I.tailProb j t
      have hq0 : 0 ≤ q := I.tailProb_nonneg j t
      have hqδ : q ≤ δ := hqle j
      have hq1 : q ≤ 1 := le_trans hqδ hδ1
      have hsum_ins : ∑ l ∈ insert j S, I.tailProb l t = h + q := by
        rw [Finset.sum_insert hjnot, add_comm]
      have hQ_ge : h + q ≤ I.Q t := by
        rw [← hsum_ins]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => I.tailProb_nonneg l t
      let Bpos : Set ℝ≥0 := {p | t < (p : ℝ)}
      let Bneg : Set ℝ≥0 := {p | (p : ℝ) ≤ t}
      have hBpm : MeasurableSet Bpos := measurableSet_lt measurable_const NNReal.continuous_coe.measurable
      have hBnm : MeasurableSet Bneg := measurableSet_le NNReal.continuous_coe.measurable measurable_const
      let Apos := Aj j ∩ {x | x.2 j ∈ Bpos}
      let Aneg := Aj j ∩ {x | x.2 j ∈ Bneg}
      have hApos_m : MeasurableSet Apos :=
        (hAjm j).inter (hBpm.preimage ((measurable_pi_apply j).comp measurable_snd))
      have hAneg_m : MeasurableSet Aneg :=
        (hAjm j).inter (hBnm.preimage ((measurable_pi_apply j).comp measurable_snd))
      have hApos_d : SetDependsOn (insert j S) Apos :=
        ((hAjd j).mono (Finset.subset_insert j S)).inter
          fun ξ p₁ p₂ hag => by simp [hag j (Finset.mem_insert_self j S)]
      have hAneg_d : SetDependsOn (insert j S) Aneg :=
        ((hAjd j).mono (Finset.subset_insert j S)).inter
          fun ξ p₁ p₂ hag => by simp [hag j (Finset.mem_insert_self j S)]
      have hAsub_next : ∀ E ⊆ Aj j, E ⊆ {x | ∃ s₁, State.startState hm (π.decide x.1) x.2 (r + 1) = some s₁ ∧
          s₁.startedSet = insert j S} := by
        intro E hE x hx
        obtain ⟨hA, s₀, s', τ', i, hs₀, hfn⟩ := hE hx
        obtain ⟨s₂, hs₂, hset⟩ := hAS hA
        rw [hs₀] at hs₂; cases hs₂
        have hv₀ := (State.startState_spec hm (π.decide x.1) x.2 hs₀).1
        have hspec := State.findNextStart_spec hv₀ hfn
        refine ⟨s'.startJob x.2 τ' j i, by simp [State.startState, hs₀, hfn], ?_⟩
        rw [State.startJob_startedSet _ _ _ _ _ hspec.2.2.2.2.2.2.2.2.2.2.2.2.2, hspec.2.1, hset]
      have hmpos : (π.meas I) Apos = (π.meas I) (Aj j) * ENNReal.ofReal q := by
        have := measure_prod_pi_inter_coord π.ν I.law hjnot (hAjm j) (hAjd j) hBpm
        have hqeq : I.law j Bpos = ENNReal.ofReal q := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        rw [hqeq] at this; exact this
      have hmneg : (π.meas I) Aneg = (π.meas I) (Aj j) * ENNReal.ofReal (1 - q) := by
        have := measure_prod_pi_inter_coord π.ν I.law hjnot (hAjm j) (hAjd j) hBnm
        have hcompl : Bneg = Bposᶜ := by ext p; simp [Bpos, Bneg]
        have hqeq : I.law j Bneg = ENNReal.ofReal (1 - q) := by
          rw [hcompl, measure_compl hBpm (measure_ne_top _ _), measure_univ,
            ENNReal.ofReal_sub 1 hq0, ENNReal.ofReal_one]
          congr 1; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        rw [hqeq] at this; exact this
      have hcard_ins : (insert j S).card = r + 1 := by rw [Finset.card_insert_of_notMem hjnot, hSc]
      have hgood_mono : ∀ U', hsbGood hm I π t δ (r + 1) U' ⊆ hsbGood hm I π t δ r U' := by
        intro U' x ⟨hall, hg⟩; exact ⟨hall, fun a ha => by
          obtain ⟨s, S', j', hs, h1, h2, h3, h4⟩ := hg a ha
          exact ⟨s, S', j', by omega, h1, h2, h3, h4⟩⟩
      have hdisj_pn : Disjoint (Apos ∩ hsbGood hm I π t δ r U) (Aneg ∩ hsbGood hm I π t δ r U) := by
        rw [Set.disjoint_left]; intro x ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
        exact absurd (show (x.2 j : ℝ) ≤ t from h2) (not_le.mpr (show t < (x.2 j : ℝ) from h1))
      have hsub_union : (Apos ∩ hsbGood hm I π t δ r U) ∪ (Aneg ∩ hsbGood hm I π t δ r U) ⊆
          Aj j ∩ hsbGood hm I π t δ r U :=
        Set.union_subset (Set.inter_subset_inter_left _ Set.inter_subset_left)
          (Set.inter_subset_inter_left _ Set.inter_subset_left)
      by_cases hex : ∃ a₀ ∈ U, 0 < overlap δ a₀.1 h q
      · obtain ⟨a₀, ha₀U, ha₀pos⟩ := hex
        let U' := U.erase a₀
        have hlen_other : ∀ a ∈ U', lenIn (I.Q t) δ a.1 (h + q) = lenIn (I.Q t) δ a.1 h := by
          intro a ha
          have hne : a.1 ≠ a₀.1 := fun heq => (Finset.mem_erase.mp ha).1 (Fin.ext heq)
          have hz : overlap δ a.1 h q = 0 := by
            by_contra hc
            exact hne (overlap_unique hqδ (lt_of_le_of_ne (overlap_nonneg _ _ _ _) (Ne.symm hc)) ha₀pos)
          exact lenIn_eq_of_overlap_zero hq0 hQ_ge hz
        have htar_other : target (I.Q t) δ U' (h + q) = target (I.Q t) δ U' h :=
          Finset.prod_congr rfl fun a ha => by rw [hlen_other a ha]
        have htar_split : ∀ x, target (I.Q t) δ U x =
            (1 - Real.exp (-lenIn (I.Q t) δ a₀.1 x)) * target (I.Q t) δ U' x := fun x =>
          (Finset.mul_prod_erase U _ ha₀U).symm
        have hpos_sub : Apos ∩ hsbGood hm I π t δ (r + 1) U' ⊆ Apos ∩ hsbGood hm I π t δ r U := by
          intro x ⟨hxA, hall, hrest⟩
          refine ⟨hxA, hall, fun a ha => ?_⟩
          by_cases haa : a = a₀
          · subst haa
            obtain ⟨hA1, s₀, s', τ', i, hs₀, hfn⟩ := hxA.1
            obtain ⟨s₁, hs₁, hset⟩ := hAS hA1
            rw [hs₀] at hs₁; cases hs₁
            exact ⟨⟨r, by omega⟩, S, j, le_rfl, ⟨s₀, hs₀, hset⟩, ⟨s₀, s', τ', i, hs₀, hfn⟩,
              ha₀pos, hxA.2⟩
          · obtain ⟨s, S', j', hs, h1, h2, h3, h4⟩ := hrest a (Finset.mem_erase.mpr ⟨haa, ha⟩)
            exact ⟨s, S', j', by omega, h1, h2, h3, h4⟩
        have ih_pos := ih (r + 1) (by omega) (insert j S) hcard_ins U' Apos hApos_m hApos_d
          (hAsub_next Apos Set.inter_subset_left)
        have ih_neg := ih (r + 1) (by omega) (insert j S) hcard_ins U Aneg hAneg_m hAneg_d
          (hAsub_next Aneg Set.inter_subset_left)
        rw [hsum_ins] at ih_pos ih_neg
        have hineq_real : target (I.Q t) δ U h ≤
            target (I.Q t) δ U' (h + q) * q + target (I.Q t) δ U (h + q) * (1 - q) := by
          rw [htar_split h, htar_split (h + q), htar_other]
          have hL := lenIn_add_overlap (Q := I.Q t) (δ := δ) (a := a₀.1) hq0 hQ_ge
          have hs := target_step_ineq hq1 (overlap_le_q (δ := δ) (a := a₀.1) (h := h) hq0)
            (lenIn_nonneg (I.Q t) δ a₀.1 (h + q))
          rw [← hL] at hs
          have htu := target_nonneg (I.Q t) δ U' h
          nlinarith
        calc ENNReal.ofReal (target (I.Q t) δ U h) * (π.meas I) (Aj j)
            ≤ ENNReal.ofReal (target (I.Q t) δ U' (h + q) * q +
                target (I.Q t) δ U (h + q) * (1 - q)) * (π.meas I) (Aj j) :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hineq_real) zero_le
          _ = ENNReal.ofReal (target (I.Q t) δ U' (h + q)) * (π.meas I) Apos +
                ENNReal.ofReal (target (I.Q t) δ U (h + q)) * (π.meas I) Aneg := by
              rw [ENNReal.ofReal_add (mul_nonneg (target_nonneg _ _ _ _) hq0)
                    (mul_nonneg (target_nonneg _ _ _ _) (by linarith)),
                ENNReal.ofReal_mul (target_nonneg _ _ _ _),
                ENNReal.ofReal_mul (target_nonneg _ _ _ _),
                add_mul, hmpos, hmneg]
              ring
          _ ≤ (π.meas I) (Apos ∩ hsbGood hm I π t δ (r + 1) U') +
                (π.meas I) (Aneg ∩ hsbGood hm I π t δ (r + 1) U) := add_le_add ih_pos ih_neg
          _ ≤ (π.meas I) (Apos ∩ hsbGood hm I π t δ r U) +
                (π.meas I) (Aneg ∩ hsbGood hm I π t δ r U) :=
              add_le_add (measure_mono hpos_sub) (measure_mono (Set.inter_subset_inter_right _ (hgood_mono U)))
          _ = (π.meas I) ((Apos ∩ hsbGood hm I π t δ r U) ∪ (Aneg ∩ hsbGood hm I π t δ r U)) :=
              (measure_union hdisj_pn (hAneg_m.inter (measurableSet_hsbGood hm I π t δ r U))).symm
          _ ≤ (π.meas I) (Aj j ∩ hsbGood hm I π t δ r U) := measure_mono hsub_union
      · push_neg at hex
        have htar_eq : target (I.Q t) δ U (h + q) = target (I.Q t) δ U h :=
          Finset.prod_congr rfl fun a ha => by
            rw [lenIn_eq_of_overlap_zero hq0 hQ_ge (le_antisymm (hex a ha) (overlap_nonneg _ _ _ _))]
        have ih_pos := ih (r + 1) (by omega) (insert j S) hcard_ins U Apos hApos_m hApos_d
          (hAsub_next Apos Set.inter_subset_left)
        have ih_neg := ih (r + 1) (by omega) (insert j S) hcard_ins U Aneg hAneg_m hAneg_d
          (hAsub_next Aneg Set.inter_subset_left)
        rw [hsum_ins, htar_eq] at ih_pos ih_neg
        have hsum_m : (π.meas I) Apos + (π.meas I) Aneg = (π.meas I) (Aj j) := by
          rw [hmpos, hmneg, ← mul_add, ← ENNReal.ofReal_add hq0 (by linarith)]
          simp
        calc ENNReal.ofReal (target (I.Q t) δ U h) * (π.meas I) (Aj j)
            = ENNReal.ofReal (target (I.Q t) δ U h) * (π.meas I) Apos +
                ENNReal.ofReal (target (I.Q t) δ U h) * (π.meas I) Aneg := by
              rw [← mul_add, hsum_m]
          _ ≤ (π.meas I) (Apos ∩ hsbGood hm I π t δ (r + 1) U) +
                (π.meas I) (Aneg ∩ hsbGood hm I π t δ (r + 1) U) := add_le_add ih_pos ih_neg
          _ ≤ (π.meas I) (Apos ∩ hsbGood hm I π t δ r U) +
                (π.meas I) (Aneg ∩ hsbGood hm I π t δ r U) :=
              add_le_add (measure_mono (Set.inter_subset_inter_right _ (hgood_mono U)))
                (measure_mono (Set.inter_subset_inter_right _ (hgood_mono U)))
          _ = (π.meas I) ((Apos ∩ hsbGood hm I π t δ r U) ∪ (Aneg ∩ hsbGood hm I π t δ r U)) :=
              (measure_union hdisj_pn (hAneg_m.inter (measurableSet_hsbGood hm I π t δ r U))).symm
          _ ≤ (π.meas I) (Aj j ∩ hsbGood hm I π t δ r U) := measure_mono hsub_union
    -- Sum over j ∈ Sᶜ
    have hdisj_g : Set.PairwiseDisjoint (↑Sᶜ : Set (Fin n)) fun j => Aj j ∩ hsbGood hm I π t δ r U :=
      hdisj.mono fun _ => Set.inter_subset_left
    calc ENNReal.ofReal (target (I.Q t) δ U h) * (π.meas I) A
        = ENNReal.ofReal (target (I.Q t) δ U h) * (π.meas I) (A ∩ allS) := by rw [hinter_eq]
      _ ≤ ENNReal.ofReal (target (I.Q t) δ U h) * (π.meas I) (⋃ j ∈ Sᶜ, Aj j) :=
          mul_le_mul_of_nonneg_left (measure_mono hcover) zero_le
      _ = ∑ j ∈ Sᶜ, ENNReal.ofReal (target (I.Q t) δ U h) * (π.meas I) (Aj j) := by
          rw [measure_biUnion_finset hdisj (fun j _ => hAjm j), Finset.mul_sum]
      _ ≤ ∑ j ∈ Sᶜ, (π.meas I) (Aj j ∩ hsbGood hm I π t δ r U) := Finset.sum_le_sum hstep
      _ = (π.meas I) (⋃ j ∈ Sᶜ, Aj j ∩ hsbGood hm I π t δ r U) :=
          (measure_biUnion_finset hdisj_g fun j _ => (hAjm j).inter (measurableSet_hsbGood hm I π t δ r U)).symm
      _ ≤ (π.meas I) (A ∩ hsbGood hm I π t δ r U) :=
          measure_mono fun x hx => by
            obtain ⟨j, _, h1, h2⟩ := Set.mem_iUnion₂.mp hx; exact ⟨h1.1, h2⟩

/-- Main HSB hitting probability bound at `r = 0`, `S = ∅`, `U = univ`. -/
lemma hsb_hit_prob (hm : 0 < m) (I : Instance n) (π : Policy m n) (t : ℝ)
    (hfull : (π.meas I) {x | ∀ j : Fin n, π.startTime hm x j < ⊤} = 1)
    (hqle : ∀ j : Fin n, I.tailProb j t ≤ min (I.Q t) 1 / (4 * (m : ℝ))) :
    ENNReal.ofReal ((min (I.Q t) 1 / (8 * (m : ℝ))) ^ m) ≤
      (π.meas I) (hsbGood hm I π t (min (I.Q t) 1 / (4 * (m : ℝ))) 0 Finset.univ) := by
  set Qhat := min (I.Q t) 1
  set δ := Qhat / (4 * (m : ℝ))
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hQhat0 : 0 ≤ Qhat := le_min (I.Q_nonneg t) zero_le_one
  have hQhat1 : Qhat ≤ 1 := min_le_right _ _
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    change Qhat / (4 * (m : ℝ)) ≤ 1; rw [div_le_one (by positivity)]; linarith
  have h2mδ : 2 * (m : ℝ) * δ ≤ I.Q t := by
    have : 2 * (m : ℝ) * δ = Qhat / 2 := by change 2 * (m : ℝ) * (Qhat / (4 * (m : ℝ))) = _; field_simp; ring
    rw [this]; linarith [min_le_left (I.Q t) 1]
  have haux := hsb_hit_prob_aux hm I π t δ hqle hδ1 hfull n 0 (by omega) ∅ (by simp) Finset.univ
    Set.univ MeasurableSet.univ SetDependsOn.univ
    (fun x _ => ⟨State.init hm, rfl, by simp [State.startedSet, State.init]⟩)
  simp only [Finset.sum_empty, measure_univ, mul_one, Set.univ_inter] at haux
  have htar : (Qhat / (8 * (m : ℝ))) ^ m ≤ target (I.Q t) δ (Finset.univ : Finset (Fin m)) 0 := by
    unfold target
    have hprod : ∏ a : Fin m, (1 - Real.exp (-lenIn (I.Q t) δ a.1 0)) =
        (1 - Real.exp (-δ)) ^ m := by
      simp [lenIn_init hδ0 h2mδ]
    rw [hprod]
    have hbase : Qhat / (8 * (m : ℝ)) ≤ 1 - Real.exp (-δ) := by
      have : Qhat / (8 * (m : ℝ)) = δ / 2 := by change Qhat / (8 * (m : ℝ)) = Qhat / (4 * (m : ℝ)) / 2; ring
      rw [this]; exact one_sub_exp_ge_half hδ0 hδ1
    exact pow_le_pow_left₀ (by positivity) hbase m
  exact le_trans (ENNReal.ofReal_le_ofReal htar) haux

/-- Deterministic self-blocking lower bound on the event `hsbGood 0 univ`. -/
lemma hsb_blocking_pathwise (hm : 0 < m) (I : Instance n) (π : Policy m n)
    {t : ℝ} (ht : 0 < t)
    (hqle : ∀ j : Fin n, I.tailProb j t ≤ min (I.Q t) 1 / (4 * (m : ℝ)))
    {x : π.Ξ × (Fin n → ℝ≥0)}
    (hx : x ∈ hsbGood hm I π t (min (I.Q t) 1 / (4 * (m : ℝ))) 0 Finset.univ) :
    ENNReal.ofReal (t ^ 2 * min (I.Q t) 1 / 2) ≤
      ∑ j : Fin n, (I.eqRatio.w j : ℝ≥0∞) * π.completionTime hm x j := by
  set Qhat := min (I.Q t) 1
  set δ := Qhat / (4 * (m : ℝ))
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hQhat0 : 0 ≤ Qhat := le_min (I.Q_nonneg t) zero_le_one
  have hδ0 : 0 ≤ δ := by positivity
  obtain ⟨hall, hhit⟩ := hx
  choose sIdx Sset jJob _ hsSome hfnSome hov hlong using fun a : Fin m => hhit a (Finset.mem_univ a)
  have hvexec := Valid.exec hm (π.decide x.1) x.2
  -- Step 1: exact rank and start/mach of jJob a
  have hinfo : ∀ a : Fin m,
      ((State.exec hm (π.decide x.1) x.2).rank (jJob a) : ℕ) = (sIdx a).1 + 1 := fun a => by
    obtain ⟨s₀, hs₀, _⟩ := hsSome a
    obtain ⟨s₁, s', τ', i, hs₁, hfn⟩ := hfnSome a
    rw [hs₀] at hs₁; cases hs₁
    obtain ⟨hv₀, hcnt₀, _, _, f₀, hf₀, heq₀⟩ := State.startState_spec hm (π.decide x.1) x.2 hs₀
    obtain ⟨hv', _, hcnt', _, _, _, _, _, htle, hτne, hτlt, hnot, hfree, hcnt⟩ :=
      State.findNextStart_spec hv₀ hfn
    have hrun := State.findNextStart_run_eq (decideFn := π.decide x.1) hv₀
      (State.card_running_lt s₀) hf₀
    rw [hfn] at hrun; obtain ⟨f', _, heq'⟩ := hrun
    have hvnew := hv'.startJob htle hτne hτlt hnot hfree hcnt
    have hnr : (s'.startJob x.2 τ' (jJob a) i).rank (jJob a) = ⟨(sIdx a).1 + 1, by omega⟩ := by
      change Function.update s'.rank (jJob a) _ (jJob a) = _
      rw [Function.update_self]; apply Fin.ext; simp [hcnt', hcnt₀]
    have hne0 : (s'.startJob x.2 τ' (jJob a) i).rank (jJob a) ≠ 0 := by
      rw [hnr]; intro h; have := congrArg Fin.val h; simp at this
    have hpres := State.run_preserves_started (decideFn := π.decide x.1) hvnew (f := f') (jJob a) hne0
    rw [heq₀, heq', hpres.1, hnr]
  have hrank_a : ∀ a : Fin m, ((State.exec hm (π.decide x.1) x.2).rank (jJob a) : ℕ) = (sIdx a).1 + 1 := hinfo
  -- Step 2: the m jobs jJob a are pairwise distinct (because overlap_unique makes sIdx a injective!)
  have hs_inj : Function.Injective sIdx := by
    intro a b hab
    obtain ⟨s1, hs1, hset1⟩ := hsSome a
    obtain ⟨s2, hs2, hset2⟩ := hsSome b
    obtain ⟨s1', s1'', τ1, i1, hs1', hf1⟩ := hfnSome a
    obtain ⟨s2', s2'', τ2, i2, hs2', hf2⟩ := hfnSome b
    rw [hab] at hs1 hs1'
    rw [hs1] at hs2 hs1' hs2'; cases hs2; cases hs1'; cases hs2'
    rw [hf1] at hf2; simp only [Option.some.injEq, Prod.mk.injEq] at hf2
    obtain ⟨_, _, hjeq, _⟩ := hf2
    have hSeq : Sset a = Sset b := hset1.symm.trans hset2
    have hova := hov a
    have hovb := hov b
    rw [hSeq, hjeq] at hova
    exact Fin.ext (overlap_unique (hqle (jJob b)) hova hovb)
  have hj_inj : Function.Injective jJob := fun a b hab =>
    hs_inj (Fin.ext (by have := congrArg (fun k => ((State.exec hm (π.decide x.1) x.2).rank k : ℕ)) hab
                        rw [hrank_a a, hrank_a b] at this; omega))
  -- Step 3: pick a* maximizing sIdx a; let r* = (sIdx a*).1
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_max_image Finset.univ (fun a => (sIdx a).1) hne_m
  set rStar := (sIdx aStar).1
  have hH_lt : (∑ k ∈ Sset aStar, I.tailProb k t) + I.tailProb (jJob aStar) t < Qhat / 2 := by
    have h1 := overlap_pos_imp_lt_hi (hov aStar)
    have h2 := hqle (jJob aStar)
    have h3 : (aStar.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast aStar.2
    have h4 : 2 * (m : ℝ) * δ = Qhat / 2 := by
      change 2 * (m : ℝ) * (Qhat / (4 * (m : ℝ))) = Qhat / 2; field_simp; ring
    nlinarith
  -- Step 4: define the late job set `L := {k | r* + 1 < rank k}`
  let L : Finset (Fin n) := Finset.univ.filter fun k => rStar + 1 < ((π.exec hm x).rank k : ℕ)
  -- The complement `Lᶜ` is `insert (jJob aStar) (Sset aStar)`!
  have hLc : Lᶜ = insert (jJob aStar) (Sset aStar) := by
    obtain ⟨s₀, hs₀, hset⟩ := hsSome aStar
    obtain ⟨s₁, s', τ', i, hs₁, hfn⟩ := hfnSome aStar
    rw [hs₀] at hs₁; cases hs₁
    obtain ⟨hv₀, hcnt₀, _, _, _⟩ := State.startState_spec hm (π.decide x.1) x.2 hs₀
    have hspec := State.findNextStart_spec hv₀ hfn
    ext k
    simp only [Finset.mem_compl, L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      Finset.mem_insert]
    constructor
    · intro hle
      change ((State.exec hm (π.decide x.1) x.2).rank k : ℕ) ≤ rStar + 1 at hle
      by_cases heq : ((State.exec hm (π.decide x.1) x.2).rank k : ℕ) = rStar + 1
      · left; exact hvexec.rank_inj k (jJob aStar)
          (fun h0 => by rw [h0] at heq; simp at heq)
          (Fin.ext (by rw [heq, hrank_a aStar]))
      · right
        have hlt : ((State.exec hm (π.decide x.1) x.2).rank k : ℕ) ≤ rStar := by omega
        have hk_pos : 0 < ((State.exec hm (π.decide x.1) x.2).rank k : ℕ) := by
          have := (hvexec.start_eq_top_iff k).not.mp (hall k).ne
          exact Nat.pos_of_ne_zero fun h0 => this (Fin.ext h0)
        obtain ⟨k₀, hk₀⟩ := hv₀.rank_surj ((State.exec hm (π.decide x.1) x.2).rank k : ℕ) hk_pos (by rw [hcnt₀]; exact hlt)
        have hk₀_mem : k₀ ∈ s₀.startedSet := (State.mem_startedSet_iff s₀ k₀).mpr fun h0 => by
          rw [h0] at hk₀; simp at hk₀; omega
        have hpres := State.startState_exec_preserves hm (π.decide x.1) x.2 hs₀ hk₀_mem
        have : k₀ = k := hvexec.rank_inj k₀ k
          (by rw [hpres.1]; exact (State.mem_startedSet_iff s₀ k₀).mp hk₀_mem)
          (Fin.ext (by rw [hpres.1, hk₀]))
        rw [← this, ← hset]; exact hk₀_mem
    · rintro (rfl | hkS)
      · change ((State.exec hm (π.decide x.1) x.2).rank (jJob aStar) : ℕ) ≤ rStar + 1
        rw [hrank_a aStar]
      · rw [← hset] at hkS
        have hpres := State.startState_exec_preserves hm (π.decide x.1) x.2 hs₀ hkS
        have := hv₀.rank_le k
        change ((State.exec hm (π.decide x.1) x.2).rank k : ℕ) ≤ rStar + 1
        rw [hpres.1]; omega
  have hjnotS : jJob aStar ∉ Sset aStar := by
    obtain ⟨s₀, hs₀, hset⟩ := hsSome aStar
    obtain ⟨s₁, s', τ', i, hs₁, hfn⟩ := hfnSome aStar
    rw [hs₀] at hs₁; cases hs₁
    have hspec := State.findNextStart_spec (State.startState_spec hm (π.decide x.1) x.2 hs₀).1 hfn
    rw [← hset, State.mem_startedSet_iff, not_not]
    have hnot := hspec.2.2.2.2.2.2.2.2.2.2.2.1
    rw [State.isStarted, decide_eq_false_iff_not, not_not] at hnot
    rwa [hspec.2.2.2.1] at hnot
  -- Hazard and weight of late jobs `L`
  have hhaz_L : Qhat / 2 ≤ ∑ k ∈ L, I.tailProb k t := by
    have hsplit : ∑ k ∈ L, I.tailProb k t + ∑ k ∈ Lᶜ, I.tailProb k t = I.Q t :=
      Finset.sum_add_sum_compl L _
    have hLc_sum : ∑ k ∈ Lᶜ, I.tailProb k t =
        (∑ k ∈ Sset aStar, I.tailProb k t) + I.tailProb (jJob aStar) t := by
      rw [hLc, Finset.sum_insert hjnotS, add_comm]
    linarith [min_le_left (I.Q t) 1]
  -- Mean lower bound: μ_j ≥ t * q_j(t)
  have hmean_ge : ∀ k : Fin n, ENNReal.ofReal (t * I.tailProb k t) ≤ I.meanE k := by
    intro k
    have hB : MeasurableSet {p : ℝ≥0 | t < (p : ℝ)} :=
      measurableSet_lt measurable_const NNReal.continuous_coe.measurable
    calc ENNReal.ofReal (t * I.tailProb k t)
        = ENNReal.ofReal t * I.law k {p : ℝ≥0 | t < (p : ℝ)} := by
          rw [ENNReal.ofReal_mul ht.le]; congr 1
          exact ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ = ∫⁻ p in {p : ℝ≥0 | t < (p : ℝ)}, ENNReal.ofReal t ∂(I.law k) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ p in {p : ℝ≥0 | t < (p : ℝ)}, (p : ℝ≥0∞) ∂(I.law k) :=
          setLIntegral_mono' hB fun p hp => by
            calc ENNReal.ofReal t ≤ ENNReal.ofReal (p : ℝ) := ENNReal.ofReal_le_ofReal (le_of_lt hp)
              _ = (p : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ I.meanE k := setLIntegral_le_lintegral _ _
  -- Step 5: every late job k ∈ L starts at time ≥ t!
  have hstart_ge : ∀ k ∈ L, ENNReal.ofReal t ≤ π.startTime hm x k := by
    intro k hk
    dsimp only [Policy.exec, Policy.startTime] at hk ⊢
    have hkr : rStar + 1 < ((State.exec hm (π.decide x.1) x.2).rank k : ℕ) := (Finset.mem_filter.mp hk).2
    by_cases hst : ENNReal.ofReal t ≤ (State.exec hm (π.decide x.1) x.2).start (jJob aStar)
    · exact le_trans hst (hvexec.start_mono (jJob aStar) k
        (fun h0 => by have := congrArg Fin.val h0; rw [hrank_a aStar] at this; simp at this)
        (by change ((State.exec hm (π.decide x.1) x.2).rank (jJob aStar)).1 ≤ _; rw [hrank_a aStar]; omega))
    · push Not at hst
      have hmach_inj : Function.Injective (fun a : Fin m => (State.exec hm (π.decide x.1) x.2).mach (jJob a)) := by
        intro a b hab
        by_contra hne
        have hrne : (State.exec hm (π.decide x.1) x.2).rank (jJob a) ≠
            (State.exec hm (π.decide x.1) x.2).rank (jJob b) := fun h =>
          hne (hj_inj (hvexec.rank_inj _ _ (fun h0 => by
            have := congrArg Fin.val h0; rw [hrank_a a] at this; simp at this) h))
        have hlt_pair : ∀ u v : Fin m,
            (State.exec hm (π.decide x.1) x.2).rank (jJob u) <
              (State.exec hm (π.decide x.1) x.2).rank (jJob v) →
            (State.exec hm (π.decide x.1) x.2).mach (jJob u) =
              (State.exec hm (π.decide x.1) x.2).mach (jJob v) → False := by
          intro u v huv hmv
          have hfin := hvexec.mach_disj (jJob u) (jJob v) (fun h => ne_of_lt huv (by rw [h]))
            (fun h0 => by have := congrArg Fin.val h0; rw [hrank_a u] at this; simp at this)
            (fun h0 => by have := congrArg Fin.val h0; rw [hrank_a v] at this; simp at this)
            hmv huv
          have hsv : (State.exec hm (π.decide x.1) x.2).start (jJob v) < ENNReal.ofReal t :=
            lt_of_le_of_lt (hvexec.start_mono (jJob v) (jJob aStar)
              (fun h0 => by have := congrArg Fin.val h0; rw [hrank_a v] at this; simp at this)
              (by change ((State.exec hm (π.decide x.1) x.2).rank (jJob v)).1 ≤ _
                  rw [hrank_a v, hrank_a aStar]; exact Nat.succ_le_succ (haStar v (Finset.mem_univ v)))) hst
          have hfu : ENNReal.ofReal t < (State.exec hm (π.decide x.1) x.2).finish (jJob u) := by
            rw [hvexec.finish_eq]
            calc ENNReal.ofReal t < ENNReal.ofReal ((x.2 (jJob u) : ℝ)) :=
                  (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr (hlong u)
              _ = (x.2 (jJob u) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
              _ ≤ _ := le_add_self
          exact not_lt_of_ge hfin (lt_trans hsv hfu)
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · exact hlt_pair a b hlt hab
        · exact hlt_pair b a hgt hab.symm
      obtain ⟨a₀, ha₀m⟩ := Finite.surjective_of_injective hmach_inj ((State.exec hm (π.decide x.1) x.2).mach k)
      have hfin := hvexec.mach_disj (jJob a₀) k
        (fun h => by have := congrArg (fun z => ((State.exec hm (π.decide x.1) x.2).rank z : ℕ)) h
                     rw [hrank_a a₀] at this; have := haStar a₀ (Finset.mem_univ a₀); omega)
        (fun h0 => by have := congrArg Fin.val h0; rw [hrank_a a₀] at this; simp at this)
        (fun h0 => by have := congrArg Fin.val h0; simp only [Fin.val_zero] at this; omega)
        ha₀m
        (by change ((State.exec hm (π.decide x.1) x.2).rank (jJob a₀)).1 < _
            rw [hrank_a a₀]; have := haStar a₀ (Finset.mem_univ a₀); omega)
      have hfa₀ : ENNReal.ofReal t ≤ (State.exec hm (π.decide x.1) x.2).finish (jJob a₀) := by
        rw [hvexec.finish_eq]
        calc ENNReal.ofReal t ≤ ENNReal.ofReal ((x.2 (jJob a₀) : ℝ)) := ENNReal.ofReal_le_ofReal (hlong a₀).le
          _ = (x.2 (jJob a₀) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
          _ ≤ _ := le_add_self
      exact le_trans hfa₀ hfin
  -- Step 6: sum over k ∈ L
  calc ENNReal.ofReal (t ^ 2 * Qhat / 2)
      = ENNReal.ofReal (t * (Qhat / 2)) * ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (t * ∑ k ∈ L, I.tailProb k t) * ENNReal.ofReal t :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hhaz_L ht.le)) zero_le
    _ = (∑ k ∈ L, ENNReal.ofReal (t * I.tailProb k t)) * ENNReal.ofReal t := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg ht.le (I.tailProb_nonneg k t)]
    _ = ∑ k ∈ L, ENNReal.ofReal (t * I.tailProb k t) * ENNReal.ofReal t := Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ L, I.meanE k * π.startTime hm x k :=
        Finset.sum_le_sum fun k hk => mul_le_mul' (hmean_ge k) (hstart_ge k hk)
    _ ≤ ∑ k ∈ L, (I.eqRatio.w k : ℝ≥0∞) * π.completionTime hm x k :=
        Finset.sum_le_sum fun k _ => by
          rw [I.eqRatio_w_coe, Policy.completionTime_eq]
          exact mul_le_mul_of_nonneg_left le_self_add zero_le
    _ ≤ ∑ k : Fin n, (I.eqRatio.w k : ℝ≥0∞) * π.completionTime hm x k :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end HSBInduction

/-- **Lemma HSB (heterogeneous adaptive self-blocking)** for any policy `π : Policy m n`. -/
theorem hsb_cost_bound {m n : ℕ} (hm : 2 ≤ m) (I : Instance n) (π : Policy m n)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (cH m * t ^ 2 * (min (I.Q t) 1) ^ (m + 1)) ≤
      π.cost (by omega : 0 < m) I.eqRatio := by
  have hm0 : 0 < m := by omega
  set Qhat := min (I.Q t) 1
  set δ := Qhat / (4 * (m : ℝ))
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hQhat0 : 0 ≤ Qhat := le_min (I.Q_nonneg t) zero_le_one
  have hQhat1 : Qhat ≤ 1 := min_le_right _ _
  by_cases hfin : π.cost hm0 I.eqRatio = ⊤
  · rw [hfin]; exact le_top
  · by_cases hbig : ∃ j : Fin n, δ < I.tailProb j t
    · -- Case 1: some single job has large hazard q_j > δ. Use start/size independence (OPT ≥ own ≥ μ_j^2 ≥ t^2 δ^2).
      obtain ⟨j, hj⟩ := hbig
      have hμ_ge : t * δ ≤ I.mean j := by
        have hB : MeasurableSet {p : ℝ≥0 | t < (p : ℝ)} :=
          measurableSet_lt measurable_const NNReal.continuous_coe.measurable
        have h1 : ENNReal.ofReal (t * I.tailProb j t) ≤ I.meanE j := by
          calc ENNReal.ofReal (t * I.tailProb j t)
              = ENNReal.ofReal t * I.law j {p : ℝ≥0 | t < (p : ℝ)} := by
                rw [ENNReal.ofReal_mul ht.le]; congr 1
                exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm |> fun h => h.symm
            _ = ∫⁻ p in {p : ℝ≥0 | t < (p : ℝ)}, ENNReal.ofReal t ∂(I.law j) :=
                (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ p in {p : ℝ≥0 | t < (p : ℝ)}, (p : ℝ≥0∞) ∂(I.law j) :=
                setLIntegral_mono' hB fun p hp => by
                  calc ENNReal.ofReal t ≤ ENNReal.ofReal (p : ℝ) := ENNReal.ofReal_le_ofReal (le_of_lt hp)
                    _ = (p : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
            _ ≤ I.meanE j := setLIntegral_le_lintegral _ _
        have h2 : t * I.tailProb j t ≤ I.mean j := by
          calc t * I.tailProb j t = (ENNReal.ofReal (t * I.tailProb j t)).toReal :=
                (ENNReal.toReal_ofReal (mul_nonneg ht.le (I.tailProb_nonneg j t))).symm
            _ ≤ (I.meanE j).toReal := ENNReal.toReal_mono (I.mean_lt_top j).ne h1
        exact le_trans (mul_le_mul_of_nonneg_left hj.le ht.le) h2
      have hpow_le : Qhat ^ (m + 1) ≤ Qhat ^ 2 := by
        obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
        calc Qhat ^ (d + 2 + 1) = Qhat ^ 2 * Qhat ^ (d + 1) := by ring
          _ ≤ Qhat ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hQhat0 hQhat1) (sq_nonneg _)
          _ = Qhat ^ 2 := mul_one _
      have hconst_le : cH m ≤ 1 / (16 * (m : ℝ) ^ 2) := by
        unfold cH
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h8m : (1 : ℝ) ≤ 8 * (m : ℝ) := by linarith
        have hp : (8 * (m : ℝ)) ^ 2 ≤ (8 * (m : ℝ)) ^ m := pow_le_pow_right₀ h8m hm
        nlinarith
      have hreal : cH m * t ^ 2 * Qhat ^ (m + 1) ≤ (I.mean j) ^ 2 := by
        calc cH m * t ^ 2 * Qhat ^ (m + 1)
            ≤ (1 / (16 * (m : ℝ) ^ 2)) * t ^ 2 * Qhat ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hconst_le (sq_nonneg t))
                hpow_le (pow_nonneg hQhat0 _) (by positivity)
          _ = (t * δ) ^ 2 := by change _ = (t * (Qhat / (4 * (m : ℝ)))) ^ 2; field_simp; ring
          _ ≤ (I.mean j) ^ 2 := pow_le_pow_left₀ (by positivity) hμ_ge 2
      calc ENNReal.ofReal (cH m * t ^ 2 * Qhat ^ (m + 1))
          ≤ ENNReal.ofReal ((I.mean j) ^ 2) := ENNReal.ofReal_le_ofReal hreal
        _ = (I.eqRatio.w j : ℝ≥0∞) * I.eqRatio.meanE j := by
            rw [I.eqRatio_w_coe, sq, ENNReal.ofReal_mul (I.mean_nonneg j), I.ofReal_mean]; rfl
        _ ≤ I.eqRatio.ownE :=
          Finset.single_le_sum (f := fun k => (I.eqRatio.w k : ℝ≥0∞) * I.eqRatio.meanE k)
            (fun _ _ => zero_le) (Finset.mem_univ j)
        _ ≤ π.cost hm0 I.eqRatio := l1_own_le_cost hm0 I.eqRatio π
    · -- Case 2: all hazards q_j ≤ δ. Apply direct backward induction!
      push_neg at hbig
      have hae := ae_all_started_of_cost_lt_top hm0 I π (lt_top_iff_ne_top.mpr hfin)
      have hfull : (π.meas I) {x | ∀ j : Fin n, π.startTime hm0 x j < ⊤} = 1 := by
        rw [← prob_compl_eq_zero_iff (measurableSet_allStarted hm0 π)]
        exact ae_iff.mp hae
      have hhit := hsb_hit_prob hm0 I π t hfull hbig
      let G := hsbGood hm0 I π t δ 0 Finset.univ
      have hGm : MeasurableSet G := measurableSet_hsbGood hm0 I π t δ 0 Finset.univ
      have hmeas_eq : π.meas I = π.meas I.eqRatio := rfl
      calc ENNReal.ofReal (cH m * t ^ 2 * Qhat ^ (m + 1))
          = ENNReal.ofReal (t ^ 2 * Qhat / 2) * ENNReal.ofReal ((Qhat / (8 * (m : ℝ))) ^ m) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            unfold cH; rw [div_pow, mul_pow]
            have : (m : ℝ) ^ m ≠ 0 := by positivity
            have : (8 : ℝ) ^ m ≠ 0 := by positivity
            rw [pow_succ]; field_simp; ring
        _ ≤ ENNReal.ofReal (t ^ 2 * Qhat / 2) * (π.meas I.eqRatio) G :=
            mul_le_mul_of_nonneg_left (by rwa [← hmeas_eq]) zero_le
        _ = ∫⁻ _ in G, ENNReal.ofReal (t ^ 2 * Qhat / 2) ∂(π.meas I.eqRatio) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in G, (∑ j : Fin n, (I.eqRatio.w j : ℝ≥0∞) * π.completionTime hm0 x j)
              ∂(π.meas I.eqRatio) :=
            setLIntegral_mono' hGm fun x hx => hsb_blocking_pathwise hm0 I π ht hbig hx
        _ ≤ π.cost hm0 I.eqRatio := setLIntegral_le_lintegral _ _

/-- **Lemma HSB** taking the infimum over all admissible policies. -/
theorem hsb_OPT_bound {m n : ℕ} (hm : 2 ≤ m) (I : Instance n) {t : ℝ} (ht : 0 < t) :
    cH m * t ^ 2 * (min (I.Q t) 1) ^ (m + 1) ≤
      (OPT m n (by omega : 0 < m) I.eqRatio).toReal := by
  have hm0 : 0 < m := by omega
  have h1 : ENNReal.ofReal (cH m * t ^ 2 * (min (I.Q t) 1) ^ (m + 1)) ≤ OPT m n hm0 I.eqRatio :=
    le_iInf fun π => hsb_cost_bound hm I π ht
  have hnn : 0 ≤ cH m * t ^ 2 * (min (I.Q t) 1) ^ (m + 1) := by
    have := cH_pos hm0; have := le_min (I.Q_nonneg t) zero_le_one; positivity
  calc cH m * t ^ 2 * (min (I.Q t) 1) ^ (m + 1)
      = (ENNReal.ofReal (cH m * t ^ 2 * (min (I.Q t) 1) ^ (m + 1))).toReal :=
        (ENNReal.toReal_ofReal hnn).symm
    _ ≤ (OPT m n hm0 I.eqRatio).toReal :=
        ENNReal.toReal_mono (OPT_lt_top hm0 I.eqRatio).ne h1

/-- HSB in the exact shape required by `WseptExponent.main` and `WseptAssembly.upper_assembly`:
for all `u ≥ t*`, `u > 0`, `cH m * u^2 * Q(u)^(m+1) ≤ OPT`. -/
theorem hsb_for_exponent {m n : ℕ} (hm : 2 ≤ m) (I : Instance n)
    (hQle1 : ∀ u, I.tstar ≤ u → I.Q u ≤ 1)
    {u : ℝ} (htu : I.tstar ≤ u) (hu : 0 < u) :
    cH m * u ^ 2 * (I.Q u) ^ (m + 1) ≤ (OPT m n (by omega : 0 < m) I.eqRatio).toReal := by
  have h := hsb_OPT_bound hm I hu
  rwa [min_eq_left (hQle1 u htu)] at h

end WseptFixedMachines
