import Switch.SchemeDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Pathwise facts about the selection rule (Sections 3.3, 3.4, deterministic part of Lemma 3.5) -/

open scoped BigOperators

namespace Switch

namespace SelAux

variable {n : ℕ} {lam : Fin n → Fin n → ℝ}

/-- Cast of an integer matrix. -/
abbrev toR (G : QMat n) : Fin n → Fin n → ℝ := fun i j => (G i j : ℝ)

/-- Matrix supported inside the cells of a partition. -/
def Ins (part : Port n → ℕ) (M : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, part (.inl i) ≠ part (.inr j) → M i j = 0

theorem degR_toR (G : QMat n) (v : Port n) : degR (toR G) v = (deg G v : ℝ) := by
  cases v <;> simp [degR, deg, toR]

theorem deg_add (A B : QMat n) (v : Port n) : deg (A + B) v = deg A v + deg B v := by
  cases v <;> simp [deg, Finset.sum_add_distrib]

theorem mem_cell {part : Port n → ℕ} {c : ℕ} {v : Port n} : v ∈ cell part c ↔ part v = c := by
  simp [cell]

theorem rect_nonneg {Q : Fin n → Fin n → ℝ} (h : ∀ i j, 0 ≤ Q i j) (C S : Finset (Port n)) :
    0 ≤ rect Q C S := by
  unfold rect
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact h i j
  · exact le_rfl

theorem rect_mono {Q R : Fin n → Fin n → ℝ} (h : ∀ i j, Q i j ≤ R i j) (C S : Finset (Port n)) :
    rect Q C S ≤ rect R C S := by
  unfold rect
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact h i j
  · exact le_rfl

theorem rect_sub (Q R : Fin n → Fin n → ℝ) (C S : Finset (Port n)) :
    rect (fun i j => Q i j - R i j) C S = rect Q C S - rect R C S := by
  unfold rect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Degrees over `S` at inputs minus outputs equal the difference of the two rectangles. -/
theorem degree_diff {part : Port n → ℕ} {M : Fin n → Fin n → ℝ} (hM : Ins part M) (c : ℕ)
    {S : Finset (Port n)} (hS : S ⊆ cell part c) :
    (∑ i, if Sum.inl i ∈ S then degR M (.inl i) else 0) -
      (∑ j, if Sum.inr j ∈ S then degR M (.inr j) else 0) =
    rect M (cell part c) S - rect M (cell part c) (cell part c \ S) := by
  have h1 : (∑ i, if Sum.inl i ∈ S then degR M (.inl i) else 0) =
      ∑ i, ∑ j, if (Sum.inl i : Port n) ∈ S then M i j else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [degR]
  have h2 : (∑ j, if Sum.inr j ∈ S then degR M (.inr j) else 0) =
      ∑ i, ∑ j, if (Sum.inr j : Port n) ∈ S then M i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [degR]
  rw [h1, h2]
  unfold rect
  rw [Finset.sdiff_sdiff_eq_self hS, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hp : part (.inl i) = part (.inr j)
  · have hi : (Sum.inl i : Port n) ∈ S → part (.inl i) = c := fun h => mem_cell.1 (hS h)
    have hj : (Sum.inr j : Port n) ∈ S → part (.inr j) = c := fun h => mem_cell.1 (hS h)
    by_cases h3 : (Sum.inl i : Port n) ∈ S <;> by_cases h4 : (Sum.inr j : Port n) ∈ S
    · simp [h3, h4]
    · have : part (.inr j) = c := hp ▸ hi h3
      simp [h3, h4, mem_cell, this]
    · have : part (.inl i) = c := hp.trans (hj h4)
      simp [h3, h4, mem_cell, this]
    · simp [h3, h4]
  · simp [hM i j hp]

theorem rect_inl {part : Port n → ℕ} {M : Fin n → Fin n → ℝ} (hM : Ins part M) (i : Fin n) :
    rect M (cell part (part (.inl i))) {.inl i} = degR M (.inl i) := by
  unfold rect degR
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hp : part (.inl i) = part (.inr j)
    · simp [mem_cell, hp]
    · simp [hM i j hp]
  · intro b _ hb
    simp [hb]
  · simp

theorem rect_inl' (M : Fin n → Fin n → ℝ) (C : Finset (Port n)) (i : Fin n) (h : .inl i ∈ C) :
    rect M C (C \ {.inl i}) = 0 := by
  unfold rect
  rw [Finset.sdiff_sdiff_eq_self (by simpa using h)]
  simp

theorem rect_inr {part : Port n → ℕ} {M : Fin n → Fin n → ℝ} (hM : Ins part M) (j : Fin n) :
    rect M (cell part (part (.inr j))) (cell part (part (.inr j)) \ {.inr j}) = degR M (.inr j) := by
  unfold rect degR
  rw [Finset.sdiff_sdiff_eq_self (by simp [mem_cell])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · by_cases hp : part (.inl i) = part (.inr j)
    · simp [mem_cell, hp]
    · simp [hM i j hp]
  · intro b _ hb
    simp [hb]
  · simp

theorem rect_inr' (M : Fin n → Fin n → ℝ) (C : Finset (Port n)) (j : Fin n) :
    rect M C {.inr j} = 0 := by
  unfold rect
  simp

theorem Q_ins (D : ClassData lam) : Ins D.part D.Q := by
  intro i j h
  have : ¬ D.mask i j = true := fun hm => h (D.inside i j hm)
  simp [masked, this]

theorem Q_nonneg (hl : Adm lam) (D : ClassData lam) (i j : Fin n) : 0 ≤ D.Q i j := by
  simp only [masked]
  split_ifs
  · exact hl.nonneg i j
  · exact le_rfl

theorem degQ_nonneg (hl : Adm lam) (D : ClassData lam) (v : Port n) : 0 ≤ degR D.Q v := by
  cases v
  · exact Finset.sum_nonneg fun j _ => Q_nonneg hl D _ j
  · exact Finset.sum_nonneg fun i _ => Q_nonneg hl D i _

theorem ins_toR (D : ClassData lam) {G : QMat n} (h : ∀ i u, D.mask i u = false → G i u = 0) :
    Ins D.part (toR G) := by
  intro i j hp
  have : D.mask i j = false := by
    by_contra hm
    exact hp (D.inside i j (by simpa using hm))
  simp [toR, h i j this]

/-- The cut bound at a single port. -/
theorem good_deg (D : ClassData lam) {l d : ℝ} {G : QMat n} (hG : Good D l d G)
    (hs : ∀ i u, D.mask i u = false → G i u = 0) (v : Port n) :
    |(deg G v : ℝ) - l * degR D.Q v| ≤ d / 10 * degR D.Q v := by
  have hI := ins_toR D hs
  rw [← degR_toR]
  cases v with
  | inl i =>
    have hm : (Sum.inl i : Port n) ∈ cell D.part (D.part (.inl i)) := by simp [mem_cell]
    have := hG (D.part (.inl i)) {.inl i} (by simpa using hm)
    unfold cutw at this
    rw [rect_inl' _ _ _ hm, rect_inl (Q_ins D)] at this
    rw [show rect (fun i j => (G i j : ℝ)) (cell D.part (D.part (.inl i))) {.inl i} = _ from
      rect_inl hI i] at this
    simpa using this
  | inr j =>
    have hm : (Sum.inr j : Port n) ∈ cell D.part (D.part (.inr j)) := by simp [mem_cell]
    have := hG (D.part (.inr j)) (cell D.part (D.part (.inr j)) \ {.inr j}) Finset.sdiff_subset
    unfold cutw at this
    rw [Finset.sdiff_sdiff_eq_self (by simpa using hm), rect_inr' _ _ _, rect_inr (Q_ins D)] at this
    rw [show rect (fun i j => (G i j : ℝ)) (cell D.part (D.part (.inr j)))
      (cell D.part (D.part (.inr j)) \ {.inr j}) = _ from rect_inr hI j] at this
    simpa using this

theorem cutw_compl (Q : Fin n → Fin n → ℝ) {C S : Finset (Port n)} (h : S ⊆ C) :
    cutw Q C (C \ S) = cutw Q C S := by
  unfold cutw
  rw [Finset.sdiff_sdiff_eq_self h, add_comm]

/-- The computation of Lemma 3.5. -/
theorem flow_core (hF : FlowStatement) (hl : Adm lam) (D : ClassData lam) (E U P M : QMat n)
    (f : Port n → ℕ) (a a' d : ℝ) (hd : 0 ≤ d) (hu : 2 * d ≤ a - a')
    (sE : ∀ i u, D.mask i u = false → E i u = 0) (sP : ∀ i u, D.mask i u = false → P i u = 0)
    (sM : ∀ i u, D.mask i u = false → M i u = 0)
    (hPU : ∀ i u, P i u ≤ U i u) (hPE : ∀ i u, P i u ≤ E i u)
    (gE : Good D a d E) (gU : Good D a' d U) (gM : Good D (a - d) d M)
    (hf : ∀ v, deg P v + f v = deg M v) :
    ∃ x : QMat n, (∀ i j, x i j ≤ E i j - P i j) ∧ ∀ v, deg x v = f v := by
  have hfR : ∀ v, (f v : ℝ) = degR (toR M) v - degR (toR P) v := by
    intro v
    rw [degR_toR, degR_toR, ← hf v]
    push_cast; ring
  have key : ∀ c, ∀ S ⊆ cell D.part c,
      (∑ i, if Sum.inl i ∈ S then (f (.inl i) : ℝ) else 0) -
        (∑ j, if Sum.inr j ∈ S then (f (.inr j) : ℝ) else 0) =
      (rect (toR M) (cell D.part c) S - rect (toR M) (cell D.part c) (cell D.part c \ S)) -
      (rect (toR P) (cell D.part c) S - rect (toR P) (cell D.part c) (cell D.part c \ S)) := by
    intro c S hS
    rw [← degree_diff (ins_toR D sM) c hS, ← degree_diff (ins_toR D sP) c hS]
    have e1 : ∀ i : Fin n, (if (Sum.inl i : Port n) ∈ S then (f (.inl i) : ℝ) else 0) =
        (if Sum.inl i ∈ S then degR (toR M) (.inl i) else 0) -
        (if Sum.inl i ∈ S then degR (toR P) (.inl i) else 0) := by
      intro i; split_ifs
      · exact hfR _
      · simp
    have e2 : ∀ i : Fin n, (if (Sum.inr i : Port n) ∈ S then (f (.inr i) : ℝ) else 0) =
        (if Sum.inr i ∈ S then degR (toR M) (.inr i) else 0) -
        (if Sum.inr i ∈ S then degR (toR P) (.inr i) else 0) := by
      intro i; split_ifs
      · exact hfR _
      · simp
    simp only [e1, e2, Finset.sum_sub_distrib]
    ring
  refine hF n D.part (fun i j => E i j - P i j) f ?_ ?_ ?_
  · intro i j hp
    have : D.mask i j = false := by
      by_contra hm
      exact hp (D.inside i j (by simpa using hm))
    simp [sE i j this]
  · intro c
    have h := key c (cell D.part c) subset_rfl
    have z1 : ∀ R : Fin n → Fin n → ℝ, rect R (cell D.part c) (cell D.part c) = 0 := by
      intro R; simp [rect]
    have z2 : ∀ R : Fin n → Fin n → ℝ,
        rect R (cell D.part c) (cell D.part c \ cell D.part c) = 0 := by
      intro R; simp [rect]
    rw [z1, z1, z2, z2] at h
    simp only [mem_cell] at h
    have h' : (∑ i, if D.part (.inl i) = c then (f (.inl i) : ℝ) else 0) =
        ∑ j, if D.part (.inr j) = c then (f (.inr j) : ℝ) else 0 := by linarith
    exact_mod_cast h'
  · intro c S hS
    have h := key c S hS
    have hS' : cell D.part c \ S ⊆ cell D.part c := Finset.sdiff_subset
    have q1 := rect_nonneg (Q_nonneg hl D) (cell D.part c) S
    have q2 := rect_nonneg (Q_nonneg hl D) (cell D.part c) (cell D.part c \ S)
    have b1 := (abs_le.1 (gE c S hS)).1
    have b2 := (abs_le.1 (gU c _ hS')).2
    have b3 := (abs_le.1 (gM c S hS)).2
    have b4 := (abs_le.1 (gM c _ hS')).1
    rw [cutw_compl _ hS] at b2 b4
    have b5 : rect (toR P) (cell D.part c) (cell D.part c \ S) ≤
        rect (toR U) (cell D.part c) (cell D.part c \ S) :=
      rect_mono (fun i j => by exact_mod_cast hPU i j) _ _
    have hG : ((∑ i, ∑ j, if Sum.inl i ∈ S ∧ Sum.inr j ∈ cell D.part c \ S then E i j - P i j
        else 0 : ℕ) : ℝ) = rect (toR E) (cell D.part c) S - rect (toR P) (cell D.part c) S := by
      rw [← rect_sub]
      unfold rect
      push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [Nat.cast_sub (hPE i j)]
      · rfl
    have hgoal : (∑ i, if Sum.inl i ∈ S then (f (.inl i) : ℝ) else 0) ≤
        (∑ j, if Sum.inr j ∈ S then (f (.inr j) : ℝ) else 0) +
        ((∑ i, ∑ j, if Sum.inl i ∈ S ∧ Sum.inr j ∈ cell D.part c \ S then E i j - P i j
          else 0 : ℕ) : ℝ) := by
      rw [hG]
      unfold cutw at b1 b2 b3 b4
      generalize rect D.Q (cell D.part c) S = x at *
      generalize rect D.Q (cell D.part c) (cell D.part c \ S) = y at *
      have m1 : 0 ≤ d * x := mul_nonneg hd q1
      have m2 : 0 ≤ (a - a' - 2 * d) * y := mul_nonneg (by linarith) q2
      have m3 : 0 ≤ d * y := mul_nonneg hd q2
      nlinarith
    exact_mod_cast hgoal

/-! ### Slots -/

variable {La κ : ℝ} {τ : ℕ}

theorem t_succ (L : Levels La κ τ) (j : ℕ) : L.t (j + 1) = 2 * L.t j := by
  simp only [Levels.t, ← add_assoc, pow_succ]; ring

theorem t_sub (L : Levels La κ τ) {i j : ℕ} (h : i ≤ j) : L.t j = 2 ^ (j - i) * L.t i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Levels.t, Nat.add_sub_cancel_left, pow_add]; ring

theorem marks_le (L : Levels La κ τ) (j : ℕ) :
    ∑ i ∈ Finset.Ico (j + 1) L.m, L.c i ≤ 2 ^ L.h * τ := by
  have h1 : ∑ i ∈ Finset.Ico (j + 1) L.m, L.c i ≤ ∑ i ∈ Finset.Ico 1 L.m, L.c i :=
    Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)
  have := L.marks_fit
  omega

theorem e_succ (L : Levels La κ τ) {j : ℕ} (h : j + 1 < L.m) : L.e (j + 1) = L.e j + L.c (j + 1) := by
  have h1 := marks_le L j
  have h2 : ∑ i ∈ Finset.Ico (j + 1) L.m, L.c i =
      L.c (j + 1) + ∑ i ∈ Finset.Ico (j + 1 + 1) L.m, L.c i := Finset.sum_eq_sum_Ico_succ_bot h _
  unfold Levels.e
  omega

theorem a_succ (L : Levels La κ τ) {j : ℕ} (h : j + 1 < L.m) :
    L.a (j + 1) = 2 * L.a j + 2 ^ (j + 1) * L.c (j + 1) := by
  unfold Levels.a
  rw [e_succ L h, pow_succ]; ring

theorem el'_eq (L : Levels La κ τ) (j s : ℕ) :
    L.el' (j + 1) s = L.el j s ∪ L.el j (s + L.t j) := by
  change (Finset.Ico s (s + L.t (j + 1))).filter (fun r => r % (2 ^ L.h * τ) < L.e j) = _
  unfold Levels.el
  rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega), t_succ, two_mul,
    add_assoc]

theorem el_disj (L : Levels La κ τ) (j s : ℕ) : Disjoint (L.el j s) (L.el j (s + L.t j)) := by
  unfold Levels.el
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

theorem el'_sub (L : Levels La κ τ) {j : ℕ} (h : j + 1 < L.m) (s : ℕ) :
    L.el' (j + 1) s ⊆ L.el (j + 1) s := by
  intro r hr
  simp only [Levels.el', Levels.el, Finset.mem_filter] at hr ⊢
  have := e_succ L h
  exact ⟨hr.1, by omega⟩

theorem countOn_supp (mask : Fin n → Fin n → Bool) (T : Finset ℕ) (ω : Om n) (i u : Fin n)
    (h : mask i u = false) : countOn mask T ω i u = 0 := by
  simp [countOn, maskN, h]

theorem countOn_mono (mask : Fin n → Fin n → Bool) {T T' : Finset ℕ} (h : T ⊆ T') (ω : Om n)
    (i u : Fin n) : countOn mask T ω i u ≤ countOn mask T' ω i u := by
  unfold countOn maskN
  split_ifs
  · exact Finset.sum_le_sum_of_subset h
  · exact le_rfl

theorem countOn_union (mask : Fin n → Fin n → Bool) {T T' : Finset ℕ} (h : Disjoint T T') (ω : Om n)
    (i u : Fin n) : countOn mask (T ∪ T') ω i u = countOn mask T ω i u + countOn mask T' ω i u := by
  unfold countOn maskN
  split_ifs
  · exact Finset.sum_union h
  · rfl

theorem countOn_el_congr (L : Levels La κ τ) (mask : Fin n → Fin n → Bool) (j s : ℕ) {ω ω' : Om n}
    (h : AgreeOn s (s + L.t j) ω ω') : countOn mask (L.el j s) ω = countOn mask (L.el j s) ω' := by
  funext i u
  unfold countOn maskN
  split_ifs
  · refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Levels.el, Finset.mem_filter, Finset.mem_Ico] at hr
    rw [h r hr.1.1 hr.1.2 i u]
  · rfl

/-! ### The selection -/

variable {D : ClassData lam} {L : Levels La D.kap τ}

theorem pick_le (G : QMat n) (f : Port n → ℕ) (i u : Fin n) : Targets.pick G f i u ≤ G i u := by
  unfold Targets.pick
  split_ifs with h
  · exact h.choose_spec.1 i u
  · simp

theorem pick_deg {G : QMat n} {f : Port n → ℕ}
    (h : ∃ x : QMat n, (∀ i j, x i j ≤ G i j) ∧ ∀ v, deg x v = f v) (v : Port n) :
    deg (Targets.pick G f) v = f v := by
  unfold Targets.pick
  rw [dite_eq_left h]
  exact h.choose_spec.2 v

theorem pick_neg {G : QMat n} {f : Port n → ℕ}
    (h : ¬ ∃ x : QMat n, (∀ i j, x i j ≤ G i j) ∧ ∀ v, deg x v = f v) : Targets.pick G f = 0 := by
  unfold Targets.pick
  rw [dite_eq_right h]

theorem F_abs (N : Targets D L) {j : ℕ} (h : j < L.m) (v : Port n) :
    |(N.F j v : ℝ) - ((L.a j : ℝ) - L.Dl j) * degR D.Q v| ≤ L.Dl j / 10 * degR D.Q v :=
  good_deg D (N.good j h) (N.supp j) v

theorem F_lo (N : Targets D L) {j : ℕ} (h : j < L.m) (v : Port n) :
    ((L.a j : ℝ) - 1.1 * L.Dl j) * degR D.Q v ≤ N.F j v := by
  have := (abs_le.1 (F_abs N h v)).1
  linarith

theorem F_hi (N : Targets D L) {j : ℕ} (h : j < L.m) (v : Port n) :
    (N.F j v : ℝ) ≤ ((L.a j : ℝ) - 0.9 * L.Dl j) * degR D.Q v := by
  have := (abs_le.1 (F_abs N h v)).2
  linarith

theorem F_step (hl : Adm lam) (N : Targets D L) {j : ℕ} (h : j + 1 < L.m) (v : Port n) :
    2 * N.F j v + N.f (j + 1) v = N.F (j + 1) v := by
  have h1 := F_hi N (show j < L.m by omega) v
  have h2 := F_lo N h v
  have h3 : (2 * L.Dl (j + 1) : ℝ) ≤ 2 ^ (j + 1) * L.c (j + 1) := by
    exact_mod_cast L.c_lo (j + 1) (by omega) h
  have h4 : (L.a (j + 1) : ℝ) = 2 * L.a j + 2 ^ (j + 1) * L.c (j + 1) := by
    exact_mod_cast a_succ L h
  have q := degQ_nonneg hl D v
  have h5 : (2 * N.F j v : ℝ) ≤ N.F (j + 1) v := by
    have : 0 ≤ ((L.a (j + 1) : ℝ) - 1.1 * L.Dl (j + 1) - 2 * ((L.a j : ℝ) - 0.9 * L.Dl j)) *
        degR D.Q v := by
      apply mul_nonneg _ q
      have := (Nat.cast_nonneg (L.Dl j) : (0:ℝ) ≤ _)
      have := (Nat.cast_nonneg (L.Dl (j + 1)) : (0:ℝ) ≤ _)
      linarith
    linarith
  have h6 : 2 * N.F j v ≤ N.F (j + 1) v := by exact_mod_cast h5
  simp only [Targets.f]
  omega

theorem f_zero (hl : Adm lam) (N : Targets D L) (v : Port n) :
    (N.f 0 v : ℝ) ≤ (2 ^ L.h * τ : ℕ) * degR D.Q v := by
  have h1 := F_hi N (show 0 < L.m from L.hm) v
  have q := degQ_nonneg hl D v
  have h2 : (L.a 0 : ℝ) ≤ (2 ^ L.h * τ : ℕ) := by
    exact_mod_cast (show L.a 0 ≤ 2 ^ L.h * τ by simp [Levels.a, Levels.e])
  have h3 : (0:ℝ) ≤ L.Dl 0 := Nat.cast_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) q)

theorem f_succ (hl : Adm lam) (N : Targets D L) {j : ℕ} (h : j + 1 < L.m) (v : Port n) :
    (N.f (j + 1) v : ℝ) ≤ 5 * L.Dl (j + 1) * degR D.Q v := by
  have h1 := F_lo N (show j < L.m by omega) v
  have h2 := F_hi N h v
  have h0 : (2 * N.F j v + N.f (j + 1) v : ℝ) = N.F (j + 1) v := by exact_mod_cast F_step hl N h v
  have h3 : (2 ^ (j + 1) * L.c (j + 1) : ℝ) ≤ 3 * L.Dl (j + 1) := by
    exact_mod_cast L.c_hi (j + 1) (by omega) h
  have h4 : (L.a (j + 1) : ℝ) = 2 * L.a j + 2 ^ (j + 1) * L.c (j + 1) := by
    exact_mod_cast a_succ L h
  have h5 : (L.Dl j : ℝ) ≤ L.Dl (j + 1) := by exact_mod_cast L.Dl_mono j h
  have q := degQ_nonneg hl D v
  have h6 : 0 ≤ (5 * L.Dl (j + 1) - ((L.a (j + 1) : ℝ) - 0.9 * L.Dl (j + 1) -
      2 * ((L.a j : ℝ) - 1.1 * L.Dl j))) * degR D.Q v := by
    apply mul_nonneg _ q
    have := (Nat.cast_nonneg (L.Dl (j + 1)) : (0:ℝ) ≤ _)
    linarith
  linarith

theorem low_le (N : Targets D L) (j s : ℕ) (ω : Om n) (i u : Fin n) :
    N.low j s ω i u ≤ (N.sel j s ω).1 i u := by
  cases j with
  | zero => simp [Targets.low]
  | succ j => simp [Targets.low, Targets.sel]

theorem low_le_count (N : Targets D L) {j : ℕ} {ω : Om n}
    (ih : ∀ s i u, (N.sel j s ω).1 i u ≤ countOn D.mask (L.el j s) ω i u) (s : ℕ) (i u : Fin n) :
    N.low (j + 1) s ω i u ≤ countOn D.mask (L.el' (j + 1) s) ω i u := by
  rw [el'_eq, countOn_union _ (el_disj L j s)]
  exact Nat.add_le_add (ih s i u) (ih (s + L.t j) i u)

theorem sel_le (N : Targets D L) (ω : Om n) : ∀ j, j < L.m → ∀ s i u,
    (N.sel j s ω).1 i u ≤ countOn D.mask (L.el j s) ω i u := by
  intro j
  induction j with
  | zero => intro _ s i u; exact pick_le _ _ i u
  | succ j ih =>
    intro h s i u
    have h1 := (low_le_count N (ih (by omega)) s i u).trans
      (countOn_mono D.mask (el'_sub L h s) ω i u)
    simp only [Targets.low] at h1
    simp only [Targets.sel]
    split_ifs
    · have h2 := pick_le (fun i u => countOn D.mask (L.el (j + 1) s) ω i u -
        ((N.sel j s ω).1 + (N.sel j (s + L.t j) ω).1) i u) (N.f (j + 1)) i u
      rw [Pi.add_apply, Pi.add_apply]
      omega
    · simpa using h1

theorem xs_ok (N : Targets D L) (j s : ℕ) (ω : Om n) (h : (N.sel j s ω).2) (v : Port n) :
    deg (N.xs j s ω) v = N.f j v := by
  cases j with
  | zero =>
    have : N.xs 0 s ω = Targets.pick (countOn D.mask (L.el 0 s) ω) (N.f 0) := by
      funext i u; simp [Targets.xs, Targets.low, Targets.sel]
    rw [this]
    exact pick_deg h v
  | succ j =>
    have h' := h
    simp only [Targets.sel] at h'
    have : N.xs (j + 1) s ω = Targets.pick (fun i u => countOn D.mask (L.el (j + 1) s) ω i u -
        ((N.sel j s ω).1 + (N.sel j (s + L.t j) ω).1) i u) (N.f (j + 1)) := by
      funext i u
      simp only [Targets.xs, Targets.low, Targets.sel]
      rw [ite_eq_left h']
      simp
    rw [this]
    exact pick_deg h'.2.2 v

theorem xs_fail (N : Targets D L) (j s : ℕ) (ω : Om n) (h : ¬ (N.sel j s ω).2) :
    N.xs j s ω = 0 := by
  cases j with
  | zero =>
    funext i u
    simp only [Targets.xs, Targets.low, Targets.sel]
    rw [pick_neg h]
    simp
  | succ j =>
    simp only [Targets.sel] at h
    funext i u
    simp only [Targets.xs, Targets.low, Targets.sel]
    rw [ite_eq_right h]
    simp

theorem causal (N : Targets D L) (ω ω' : Om n) : ∀ j s, AgreeOn s (s + L.t j) ω ω' →
    N.sel j s ω = N.sel j s ω' := by
  intro j
  induction j with
  | zero =>
    intro s h
    simp only [Targets.sel]
    rw [countOn_el_congr L D.mask 0 s h]
  | succ j ih =>
    intro s h
    have ht := t_succ L j
    have h1 := ih s (fun r a b => h r a (by omega))
    have h2 := ih (s + L.t j) (fun r a b => h r (by omega) (by omega))
    simp only [Targets.sel]
    rw [countOn_el_congr L D.mask (j + 1) s h, h1, h2]

theorem deg_sel (hl : Adm lam) (N : Targets D L) (ω : Om n) : ∀ j, j < L.m → ∀ s,
    (N.sel j s ω).2 → ∀ v, deg (N.sel j s ω).1 v = N.F j v := by
  intro j
  induction j with
  | zero => intro _ s h v; exact pick_deg h v
  | succ j ih =>
    intro hj s h v
    have h' := h
    simp only [Targets.sel] at h' ⊢
    rw [ite_eq_left h', deg_add, deg_add, ih (by omega) s h'.1 v, ih (by omega) _ h'.2.1 v,
      pick_deg h'.2.2 v, ← F_step hl N hj v]
    ring

theorem sel_supp (N : Targets D L) (ω : Om n) {j : ℕ} (hj : j < L.m) (s : ℕ) (i u : Fin n)
    (h : D.mask i u = false) : (N.sel j s ω).1 i u = 0 := by
  have h1 := sel_le N ω j hj s i u
  rw [countOn_supp _ _ _ _ _ h] at h1
  omega

theorem succeeds (hF : FlowStatement) (hl : Adm lam) (N : Targets D L) (ω : Om n) :
    ∀ j, j < L.m → ∀ s, (∀ i, i ≤ j → ∀ b', b' < 2 ^ (j - i) → N.GoodAt i (s + b' * L.t i) ω) →
      (N.sel j s ω).2 := by
  intro j
  induction j with
  | zero =>
    intro hj s h
    obtain ⟨gE, gU⟩ := h 0 le_rfl 0 (by simp)
    simp only [Nat.zero_mul, Nat.add_zero] at gE gU
    have hz : (2 * L.Dl 0 : ℝ) ≤ L.a 0 := by
      have := L.Dl_zero
      exact_mod_cast (show 2 * L.Dl 0 ≤ L.a 0 by simpa [Levels.a, Levels.e] using this)
    have hU : countOn D.mask (L.el' 0 s) ω = 0 := by
      funext i u; simp [countOn, maskN, Levels.el']
    have := flow_core hF hl D (countOn D.mask (L.el 0 s) ω) (countOn D.mask (L.el' 0 s) ω) 0 (N.N 0)
      (N.f 0) (L.a 0) (L.a' 0) (L.Dl 0) (Nat.cast_nonneg _) (by simpa [Levels.a'] using hz)
      (countOn_supp _ _ _) (by simp) (N.supp 0) (by simp) (by simp) gE gU (N.good 0 hj)
      (fun v => by cases v <;> simp [deg, Targets.f, Targets.F])
    simpa [Targets.sel] using this
  | succ j ih =>
    intro hj s h
    have hj' : j < L.m := by omega
    have pw : ∀ i, i ≤ j → 2 ^ (j + 1 - i) = 2 ^ (j - i) + 2 ^ (j - i) := by
      intro i hi
      rw [show j + 1 - i = (j - i) + 1 by omega, pow_succ]; ring
    have hA : (N.sel j s ω).2 := by
      refine ih hj' s fun i hi b' hb' => h i (by omega) b' ?_
      have := pw i hi
      omega
    have hB : (N.sel j (s + L.t j) ω).2 := by
      refine ih hj' _ fun i hi b' hb' => ?_
      have h1 := h i (by omega) (2 ^ (j - i) + b') (by have := pw i hi; omega)
      rwa [add_mul, ← t_sub L hi, ← add_assoc] at h1
    obtain ⟨gE, gU⟩ := h (j + 1) le_rfl 0 (by simp)
    simp only [Nat.zero_mul, Nat.add_zero] at gE gU
    have hPU := low_le_count N (sel_le N ω j hj') s
    have hu : (2 * L.Dl (j + 1) : ℝ) ≤ (L.a (j + 1) : ℝ) - (L.a' (j + 1) : ℝ) := by
      have h3 : (2 * L.Dl (j + 1) : ℝ) ≤ 2 ^ (j + 1) * L.c (j + 1) := by
        exact_mod_cast L.c_lo (j + 1) (by omega) hj
      have h4 : (L.a (j + 1) : ℝ) = 2 * L.a j + 2 ^ (j + 1) * L.c (j + 1) := by
        exact_mod_cast a_succ L hj
      have h5 : (L.a' (j + 1) : ℝ) = 2 * L.a j := by simp [Levels.a']
      linarith
    have := flow_core hF hl D (countOn D.mask (L.el (j + 1) s) ω)
      (countOn D.mask (L.el' (j + 1) s) ω) (N.low (j + 1) s ω) (N.N (j + 1))
      (N.f (j + 1)) (L.a (j + 1)) (L.a' (j + 1)) (L.Dl (j + 1)) (Nat.cast_nonneg _) hu
      (countOn_supp _ _ _)
      (fun i u hm => by
        simp [Targets.low, sel_supp N ω hj' _ i u hm])
      (N.supp (j + 1)) hPU
      (fun i u => (hPU i u).trans (countOn_mono D.mask (el'_sub L hj s) ω i u)) gE gU
      (N.good (j + 1) hj)
      (fun v => by
        simp only [Targets.low]
        rw [deg_add, deg_sel hl N ω j hj' s hA v, deg_sel hl N ω j hj' _ hB v, ← two_mul]
        exact F_step hl N hj v)
    exact ⟨hA, hB, this⟩

end SelAux

open SelAux in
/-- Pathwise facts about the selection rule. -/
theorem selFacts (hF : FlowStatement) : SelFactsStatement := by
  intro n _ lam hl D La τ _ L N
  exact
    { F_lo := fun j h v => F_lo N h v
      F_hi := fun j h v => F_hi N h v
      F_step := fun j h v => F_step hl N h v
      f_zero := f_zero hl N
      f_succ := by
        intro j h1 h v
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
        exact f_succ hl N h v
      low_le := low_le N
      sel_le := fun j h b ω i u => sel_le N ω j h _ i u
      xs_ok := xs_ok N
      xs_fail := xs_fail N
      causal := fun j s ω ω' h => causal N ω ω' j s h
      succeeds := fun j h b ω hg => succeeds hF hl N ω j h _ hg }

end Switch
