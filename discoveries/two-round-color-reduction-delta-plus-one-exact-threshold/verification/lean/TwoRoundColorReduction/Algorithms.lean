import TwoRoundColorReduction.Model

/-!
# Explicit Two-Round LOCAL Algorithms at `m*(Δ)`

Constructs:
1. `algoDeltaPlus3 Δ : TwoRoundAlgo Δ (Δ + 3)` for every `Δ` (in particular `Δ ≥ 6`).
2. `algoDeltaPlus4 Δ hΔ : TwoRoundAlgo Δ (Δ + 4)` for `Δ = 4` and `Δ = 5`.
3. `exists_algo_at_mStar`: for every `Δ ≥ 4`, there exists a `TwoRoundAlgo Δ (mStar Δ)`.
-/

namespace TwoRoundColorReduction

/-- Pick the first element of `Fin (Δ + 1)` where `forbidden` is `false`, defaulting to `0`. -/
def pickFree (Δ : Nat) (forbidden : Fin (Δ + 1) → Bool) : Fin (Δ + 1) :=
  match (List.finRange (Δ + 1)).find? (fun a => !forbidden a) with
  | some a => a
  | none => ⟨0, Nat.zero_lt_succ Δ⟩

/-- If there exists `a` with `forbidden a = false`, then `pickFree` returns one such element. -/
theorem pickFree_spec {Δ : Nat} {forbidden : Fin (Δ + 1) → Bool}
    (h : ∃ a : Fin (Δ + 1), forbidden a = false) :
    forbidden (pickFree Δ forbidden) = false := by
  unfold pickFree
  cases hfind : (List.finRange (Δ + 1)).find? (fun a => !forbidden a) with
  | some a =>
    have ha := List.find?_some hfind
    simp only [Bool.not_eq_true'] at ha
    exact ha
  | none =>
    rcases h with ⟨a, ha⟩
    have hnone := List.find?_eq_none.mp hfind a (List.mem_finRange a)
    simp [ha] at hnone

/-- `pickFree` is extensional in the `forbidden` predicate. -/
theorem pickFree_congr {Δ : Nat} {f g : Fin (Δ + 1) → Bool} (h : ∀ a, f a = g a) :
    pickFree Δ f = pickFree Δ g := by
  unfold pickFree
  have hfun : (fun a => !f a) = (fun a => !g a) := funext (fun a => by rw [h a])
  rw [hfun]

/-- Helper: if `Ball2Iso` holds between `v₁` and `v₂`, then for any `u₁` adjacent to `v₁`,
    `u₂ = iso.toFun u₁` has the exact same set of neighbor input colors as `u₁`. -/
theorem ball2Iso_nbr_color_exists {n Δ m : Nat}
    {G₁ G₂ : Graph n Δ} {c₁ c₂ : Fin n → Fin m} {v₁ v₂ : Fin n}
    (iso : Ball2Iso G₁ c₁ v₁ G₂ c₂ v₂)
    (u₁ : Fin n) (hu₁ : G₁.adj v₁ u₁ = true) (col : Fin m) :
    ((List.finRange n).any (fun w => G₁.adj u₁ w && decide (c₁ w = col))) =
    ((List.finRange n).any (fun w => G₂.adj (iso.toFun ⟨u₁, Or.inr (Or.inl hu₁)⟩).val w && decide (c₂ w = col))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨w₁, hadj, hcol⟩
    have hw₁ : inBall2 G₁ v₁ w₁ := Or.inr (Or.inr ⟨u₁, hu₁, hadj⟩)
    refine ⟨(iso.toFun ⟨w₁, hw₁⟩).val, ?_, ?_⟩
    · rw [iso.map_adj ⟨u₁, Or.inr (Or.inl hu₁)⟩ ⟨w₁, hw₁⟩]
      exact hadj
    · rw [iso.map_color ⟨w₁, hw₁⟩]
      exact hcol
  · rintro ⟨w₂, hadj, hcol⟩
    have hu₂_adj : G₂.adj v₂ (iso.toFun ⟨u₁, Or.inr (Or.inl hu₁)⟩).val = true := by
      have h := iso.map_adj ⟨v₁, Or.inl rfl⟩ ⟨u₁, Or.inr (Or.inl hu₁)⟩
      rw [iso.map_root] at h
      rw [h]; exact hu₁
    have hw₂ : inBall2 G₂ v₂ w₂ :=
      Or.inr (Or.inr ⟨(iso.toFun ⟨u₁, Or.inr (Or.inl hu₁)⟩).val, hu₂_adj, hadj⟩)
    refine ⟨(iso.invFun ⟨w₂, hw₂⟩).val, ?_, ?_⟩
    · have h := iso.inv_adj (iso.toFun ⟨u₁, Or.inr (Or.inl hu₁)⟩) ⟨w₂, hw₂⟩
      rw [iso.left_inv] at h
      rw [h]; exact hadj
    · rw [iso.inv_color ⟨w₂, hw₂⟩]
      exact hcol

/-- Helper: `Ball2Iso` preserves the set of input colors of direct neighbors of `v₁` and `v₂`. -/
theorem ball2Iso_root_nbr_color_exists {n Δ m : Nat}
    {G₁ G₂ : Graph n Δ} {c₁ c₂ : Fin n → Fin m} {v₁ v₂ : Fin n}
    (iso : Ball2Iso G₁ c₁ v₁ G₂ c₂ v₂) (col : Fin m) :
    ((List.finRange n).any (fun u => G₁.adj v₁ u && decide (c₁ u = col))) =
    ((List.finRange n).any (fun u => G₂.adj v₂ u && decide (c₂ u = col))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u₁, hadj, hcol⟩
    refine ⟨(iso.toFun ⟨u₁, Or.inr (Or.inl hadj)⟩).val, ?_, ?_⟩
    · have h := iso.map_adj ⟨v₁, Or.inl rfl⟩ ⟨u₁, Or.inr (Or.inl hadj)⟩
      rw [iso.map_root] at h
      rw [h]; exact hadj
    · rw [iso.map_color]; exact hcol
  · rintro ⟨u₂, hadj, hcol⟩
    refine ⟨(iso.invFun ⟨u₂, Or.inr (Or.inl hadj)⟩).val, ?_, ?_⟩
    · have h := iso.inv_adj ⟨v₂, Or.inl rfl⟩ ⟨u₂, Or.inr (Or.inl hadj)⟩
      rw [iso.inv_root] at h
      rw [h]; exact hadj
    · rw [iso.inv_color]; exact hcol

/-- Helper: counting colors forbidden by a per-neighbor map `f : Fin n → Option (Fin (Δ + 1))`
    is at most `Δ`, hence a free color in `Fin (Δ + 1)` always exists. -/
theorem exists_free_from_nbr_opt {n Δ : Nat} (G : Graph n Δ) (v : Fin n)
    (f : Fin n → Option (Fin (Δ + 1))) :
    ∃ a : Fin (Δ + 1),
      ((List.finRange n).any (fun u => G.adj v u && decide (f u = some a))) = false := by
  let p : Fin n → Bool := fun u => G.adj v u && (f u).isSome
  let g : Fin n → Fin (Δ + 1) := fun u => match f u with | some a => a | none => ⟨0, Nat.zero_lt_succ Δ⟩
  have hle : countFin (Δ + 1) (fun a => (List.finRange n).any (fun u => G.adj v u && decide (f u = some a))) ≤ Δ := by
    have hpred : ∀ a : Fin (Δ + 1),
        ((List.finRange n).any (fun u => G.adj v u && decide (f u = some a))) =
        ((List.finRange n).any (fun u => p u && decide (g u = a))) := by
      intro a
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, p, g]
      constructor
      · rintro ⟨u, hadj, hfu⟩
        exact ⟨u, ⟨hadj, by simp [hfu]⟩, by simp [hfu]⟩
      · rintro ⟨u, ⟨hadj, hsome⟩, hga⟩
        cases hfu : f u with
        | none => simp [hfu] at hsome
        | some b =>
          simp only [hfu] at hga
          exact ⟨u, hadj, by rw [hfu, hga]⟩
    have hcount_eq :
        countFin (Δ + 1) (fun a => (List.finRange n).any (fun u => G.adj v u && decide (f u = some a))) =
        countFin (Δ + 1) (fun a => (List.finRange n).any (fun u => p u && decide (g u = a))) := by
      unfold countFin
      exact List.countP_congr (fun a _ => by rw [hpred a])
    rw [hcount_eq]
    calc countFin (Δ + 1) (fun a => (List.finRange n).any (fun u => p u && decide (g u = a)))
        ≤ countFin n p := countFin_image_le p g
      _ ≤ countFin n (fun u => G.adj v u) := by
          unfold countFin
          apply List.countP_mono_left
          intro u _ hpu
          simp only [p, Bool.and_eq_true] at hpu
          exact hpu.1
      _ ≤ Δ := G.deg_le v
  exact exists_false_of_countFin_lt (Nat.lt_succ_of_le hle)

/-! ## Section 1: Two-Round `(Δ + 3)`-to-`(Δ + 1)` Algorithm (all `Δ`) -/

/-- Round-1 state for `(Δ + 3)`-to-`(Δ + 1)`: base colors stay, `Δ + 1` commits, `Δ + 2` waits. -/
def r1DeltaPlus3 {n Δ : Nat} (G : Graph n Δ) (c : Fin n → Fin (Δ + 3)) (v : Fin n) :
    Option (Fin (Δ + 1)) :=
  if h : (c v).val < Δ + 1 then
    some ⟨(c v).val, h⟩
  else if (c v).val = Δ + 1 then
    some (pickFree Δ (fun a =>
      (List.finRange n).any (fun u => G.adj v u && decide ((c u).val = a.val))))
  else
    none

/-- Round-2 output for `(Δ + 3)`-to-`(Δ + 1)`: waiting `Δ + 2` nodes pick a free color. -/
def r2DeltaPlus3 {n Δ : Nat} (G : Graph n Δ) (c : Fin n → Fin (Δ + 3)) (v : Fin n) :
    Fin (Δ + 1) :=
  match r1DeltaPlus3 G c v with
  | some a => a
  | none =>
    pickFree Δ (fun a =>
      (List.finRange n).any (fun u => G.adj v u && decide (r1DeltaPlus3 G c u = some a)))

theorem r1DeltaPlus3_local {n Δ : Nat}
    {G₁ G₂ : Graph n Δ} {c₁ c₂ : Fin n → Fin (Δ + 3)} {v₁ v₂ : Fin n}
    (iso : Ball2Iso G₁ c₁ v₁ G₂ c₂ v₂)
    (u₁ : Fin n) (hu₁ : inBall1 G₁ v₁ u₁) :
    let u₂ := (iso.toFun ⟨u₁, match hu₁ with | Or.inl h => Or.inl h | Or.inr h => Or.inr (Or.inl h)⟩).val
    r1DeltaPlus3 G₁ c₁ u₁ = r1DeltaPlus3 G₂ c₂ u₂ := by
  intro u₂
  have hcol : c₂ u₂ = c₁ u₁ := iso.map_color _
  unfold r1DeltaPlus3
  rw [hcol]
  split
  · rfl
  · split
    · congr 1
      apply pickFree_congr
      intro a
      let col : Fin (Δ + 3) := ⟨a.val, by omega⟩
      have hcast : ∀ (c : Fin n → Fin (Δ + 3)) (w : Fin n),
          decide ((c w).val = a.val) = decide (c w = col) := by
        intro c w
        apply Bool.eq_iff_iff.mpr
        simp [col, Fin.ext_iff]
      simp only [hcast]
      cases hu₁ with
      | inl hroot =>
        subst hroot
        have hu₂_eq : u₂ = v₂ := iso.map_root
        rw [hu₂_eq]
        exact ball2Iso_root_nbr_color_exists iso col
      | inr hadj =>
        exact ball2Iso_nbr_color_exists iso u₁ hadj col
    · rfl

/-- Explicit two-round `(Δ + 3)`-to-`(Δ + 1)` algorithm valid for every `Δ`. -/
def algoDeltaPlus3 (Δ : Nat) : TwoRoundAlgo Δ (Δ + 3) where
  run G c v := r2DeltaPlus3 G c.val v
  proper := fun {n} G c u v huv => by
    have hneq : c.val u ≠ c.val v := c.property u v huv
    have hvu : G.adj v u = true := by rw [G.symm]; exact huv
    -- Helper: if `c.val x = Δ + 1`, then `r1DeltaPlus3` avoids every neighbor's base color.
    have hr1_avoids : ∀ x y, G.adj x y = true → (c.val x).val = Δ + 1 →
        ∀ hy : (c.val y).val < Δ + 1,
          r1DeltaPlus3 G c.val x ≠ some ⟨(c.val y).val, hy⟩ := by
      intro x y hxy hx hy
      unfold r1DeltaPlus3
      simp only [hx, ↓reduceIte]
      let f : Fin n → Option (Fin (Δ + 1)) := fun w =>
        if hw : (c.val w).val < Δ + 1 then some ⟨(c.val w).val, hw⟩ else none
      have hex := exists_free_from_nbr_opt G x f
      have hex' : ∃ a : Fin (Δ + 1),
          ((List.finRange n).any (fun w => G.adj x w && decide ((c.val w).val = a.val))) = false := by
        rcases hex with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have hEq :
            ((List.finRange n).any (fun w => G.adj x w && decide ((c.val w).val = a.val))) =
            ((List.finRange n).any (fun w => G.adj x w && decide (f w = some a))) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, f]
          constructor
          · rintro ⟨w, hxw, hcw⟩
            have hlt : (c.val w).val < Δ + 1 := by omega
            exact ⟨w, hxw, by simp [hcw]⟩
          · rintro ⟨w, hxw, hfw⟩
            split at hfw
            · injection hfw with hfw'
              exact ⟨w, hxw, congrArg Fin.val hfw'⟩
            · contradiction
        rw [hEq]; exact ha
      have hpf := pickFree_spec hex'
      intro heq
      simp only [Nat.lt_irrefl, ↓reduceDIte, Option.some.injEq] at heq
      rw [heq] at hpf
      have htrue : ((List.finRange n).any (fun w => G.adj x w && decide ((c.val w).val = (c.val y).val))) = true := by
        rw [List.any_eq_true]
        exact ⟨y, List.mem_finRange y, by simp [hxy]⟩
      rw [htrue] at hpf
      contradiction
    -- Helper: if `r1DeltaPlus3 G c.val x = none` and `r1DeltaPlus3 G c.val y = some a`, then `r2 x ≠ a`.
    have hr2_avoids : ∀ x y a, G.adj x y = true →
        r1DeltaPlus3 G c.val x = none → r1DeltaPlus3 G c.val y = some a →
        r2DeltaPlus3 G c.val x ≠ a := by
      intro x y a hxy hx hy
      unfold r2DeltaPlus3
      rw [hx]
      simp only
      have hex := exists_free_from_nbr_opt G x (r1DeltaPlus3 G c.val)
      have hpf := pickFree_spec hex
      intro heq
      rw [heq] at hpf
      have htrue : ((List.finRange n).any (fun w => G.adj x w && decide (r1DeltaPlus3 G c.val w = some a))) = true := by
        rw [List.any_eq_true]
        exact ⟨y, List.mem_finRange y, by simp [hxy, hy]⟩
      rw [htrue] at hpf
      contradiction
    -- Case split on `r1DeltaPlus3 u` and `r1DeltaPlus3 v`.
    cases hru : r1DeltaPlus3 G c.val u with
    | none =>
      have hcu : (c.val u).val = Δ + 2 := by
        unfold r1DeltaPlus3 at hru
        split at hru
        · contradiction
        · split at hru
          · contradiction
          · omega
      cases hrv : r1DeltaPlus3 G c.val v with
      | none =>
        have hcv : (c.val v).val = Δ + 2 := by
          unfold r1DeltaPlus3 at hrv
          split at hrv
          · contradiction
          · split at hrv
            · contradiction
            · omega
        exact False.elim (hneq (Fin.ext (by omega)))
      | some av =>
        have hr2v : r2DeltaPlus3 G c.val v = av := by unfold r2DeltaPlus3; rw [hrv]
        rw [hr2v]
        exact hr2_avoids u v av huv hru hrv
    | some au =>
      cases hrv : r1DeltaPlus3 G c.val v with
      | none =>
        have hr2u : r2DeltaPlus3 G c.val u = au := by unfold r2DeltaPlus3; rw [hru]
        rw [hr2u]
        exact Ne.symm (hr2_avoids v u au hvu hrv hru)
      | some av =>
        have hr2u : r2DeltaPlus3 G c.val u = au := by unfold r2DeltaPlus3; rw [hru]
        have hr2v : r2DeltaPlus3 G c.val v = av := by unfold r2DeltaPlus3; rw [hrv]
        rw [hr2u, hr2v]
        by_cases hcu : (c.val u).val < Δ + 1
        · by_cases hcv : (c.val v).val < Δ + 1
          · unfold r1DeltaPlus3 at hru hrv
            simp only [hcu, hcv, ↓reduceDIte, Option.some.injEq] at hru hrv
            intro heq
            apply hneq
            apply Fin.ext
            have := congrArg Fin.val (hru.trans (heq.trans hrv.symm))
            exact this
          · have hcv1 : (c.val v).val = Δ + 1 := by
              unfold r1DeltaPlus3 at hrv
              simp only [hcv, ↓reduceDIte] at hrv
              split at hrv
              · assumption
              · contradiction
            intro heq
            have hru' : au = ⟨(c.val u).val, hcu⟩ := by
              unfold r1DeltaPlus3 at hru
              simp only [hcu, ↓reduceDIte, Option.some.injEq] at hru
              exact hru.symm
            rw [← heq, hru'] at hrv
            exact hr1_avoids v u hvu hcv1 hcu hrv
        · have hcu1 : (c.val u).val = Δ + 1 := by
            unfold r1DeltaPlus3 at hru
            simp only [hcu, ↓reduceDIte] at hru
            split at hru
            · assumption
            · contradiction
          by_cases hcv : (c.val v).val < Δ + 1
          · intro heq
            have hrv' : av = ⟨(c.val v).val, hcv⟩ := by
              unfold r1DeltaPlus3 at hrv
              simp only [hcv, ↓reduceDIte, Option.some.injEq] at hrv
              exact hrv.symm
            rw [heq, hrv'] at hru
            exact hr1_avoids u v huv hcu1 hcv hru
          · have hcv1 : (c.val v).val = Δ + 1 := by
              unfold r1DeltaPlus3 at hrv
              simp only [hcv, ↓reduceDIte] at hrv
              split at hrv
              · assumption
              · contradiction
            exact False.elim (hneq (Fin.ext (by omega)))
  local2 := fun {n} G₁ G₂ c₁ c₂ v₁ v₂ iso => by
    unfold r2DeltaPlus3
    have hr1root : r1DeltaPlus3 G₁ c₁.val v₁ = r1DeltaPlus3 G₂ c₂.val v₂ := by
      have h := r1DeltaPlus3_local iso v₁ (Or.inl rfl)
      simpa [iso.map_root] using h
    rw [hr1root]
    cases r1DeltaPlus3 G₂ c₂.val v₂ with
    | some a => rfl
    | none =>
      apply pickFree_congr
      intro a
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨u₁, hadj, hru₁⟩
        refine ⟨(iso.toFun ⟨u₁, Or.inr (Or.inl hadj)⟩).val, ?_, ?_⟩
        · have h := iso.map_adj ⟨v₁, Or.inl rfl⟩ ⟨u₁, Or.inr (Or.inl hadj)⟩
          rw [iso.map_root] at h
          rw [h]; exact hadj
        · rw [← r1DeltaPlus3_local iso u₁ (Or.inr hadj)]
          exact hru₁
      · rintro ⟨u₂, hadj, hru₂⟩
        let u₁ := (iso.invFun ⟨u₂, Or.inr (Or.inl hadj)⟩).val
        have hu₁_adj : G₁.adj v₁ u₁ = true := by
          have h := iso.inv_adj ⟨v₂, Or.inl rfl⟩ ⟨u₂, Or.inr (Or.inl hadj)⟩
          rw [iso.inv_root] at h
          rw [h]; exact hadj
        refine ⟨u₁, hu₁_adj, ?_⟩
        have hloc := r1DeltaPlus3_local iso u₁ (Or.inr hu₁_adj)
        have hsub : (⟨u₁, Or.inr (Or.inl hu₁_adj)⟩ : { x : Fin n // inBall2 G₁ v₁ x }) =
            iso.invFun ⟨u₂, Or.inr (Or.inl hadj)⟩ := Subtype.ext rfl
        have hto : (iso.toFun ⟨u₁, Or.inr (Or.inl hu₁_adj)⟩).val = u₂ := by
          rw [hsub, iso.right_inv]
        rw [hto] at hloc
        rw [hloc]; exact hru₂

/-! ## Section 2: Unified Two-Round `(Δ + 4)`-to-`(Δ + 1)` Algorithm for `Δ ∈ {4, 5}` -/

/-- Partition of `Fin (Δ + 1)` into three parts `P₀ = {0,1}`, `P₁ = {2,3}`, `P₂ = {4[,5]}` for `Δ ∈ {4,5}`. -/
def partOf (Δ : Nat) (a : Fin (Δ + 1)) : Nat := a.val / 2

/-- For an extra color `bᵢ` (`i ∈ {0,1,2}`), Round 1 commits to the first free color in `Pᵢ`, if any. -/
def r1DeltaPlus4 {n Δ : Nat} (G : Graph n Δ) (c : Fin n → Fin (Δ + 4)) (v : Fin n) :
    Option (Fin (Δ + 1)) :=
  if h : (c v).val < Δ + 1 then
    some ⟨(c v).val, h⟩
  else
    let i := (c v).val - (Δ + 1)
    (List.finRange (Δ + 1)).find? (fun a =>
      decide (partOf Δ a = i) &&
      !((List.finRange n).any (fun u => G.adj v u && decide ((c u).val = a.val))))

/-- The unique color (if in range `< Δ + 1`) that an uncommitted `bᵢ`-node reserves against an
    uncommitted `bⱼ`-neighbor (`i ≠ j`), splitting the third part `P_{3 - i - j}` by parity. -/
def splitForbid (Δ : Nat) (i j : Nat) : Option (Fin (Δ + 1)) :=
  let ell := 3 - i - j
  let col := 2 * ell + (if i < j then 1 else 0)
  if h : col < Δ + 1 then some ⟨col, h⟩ else none

/-- For an uncommitted `bᵢ`-node `v`, each neighbor `u` forbids at most one color in Round 2. -/
def nbrForbid4 {n Δ : Nat} (G : Graph n Δ) (c : Fin n → Fin (Δ + 4)) (v u : Fin n) :
    Option (Fin (Δ + 1)) :=
  match r1DeltaPlus4 G c u with
  | some a => some a
  | none => splitForbid Δ ((c v).val - (Δ + 1)) ((c u).val - (Δ + 1))

/-- Round-2 output for `(Δ + 4)`-to-`(Δ + 1)` when `Δ ∈ {4, 5}`. -/
def r2DeltaPlus4 {n Δ : Nat} (G : Graph n Δ) (c : Fin n → Fin (Δ + 4)) (v : Fin n) :
    Fin (Δ + 1) :=
  match r1DeltaPlus4 G c v with
  | some a => a
  | none =>
    pickFree Δ (fun a =>
      (List.finRange n).any (fun u => G.adj v u && decide (nbrForbid4 G c v u = some a)))

theorem r1DeltaPlus4_local {n Δ : Nat}
    {G₁ G₂ : Graph n Δ} {c₁ c₂ : Fin n → Fin (Δ + 4)} {v₁ v₂ : Fin n}
    (iso : Ball2Iso G₁ c₁ v₁ G₂ c₂ v₂)
    (u₁ : Fin n) (hu₁ : inBall1 G₁ v₁ u₁) :
    let u₂ := (iso.toFun ⟨u₁, match hu₁ with | Or.inl h => Or.inl h | Or.inr h => Or.inr (Or.inl h)⟩).val
    r1DeltaPlus4 G₁ c₁ u₁ = r1DeltaPlus4 G₂ c₂ u₂ := by
  intro u₂
  have hcol : c₂ u₂ = c₁ u₁ := iso.map_color _
  unfold r1DeltaPlus4
  rw [hcol]
  split
  · rfl
  · congr 1
    have hfun :
        (fun a : Fin (Δ + 1) =>
          decide (partOf Δ a = (c₁ u₁).val - (Δ + 1)) &&
          !(List.finRange n).any (fun u => G₁.adj u₁ u && decide ((c₁ u).val = a.val))) =
        (fun a : Fin (Δ + 1) =>
          decide (partOf Δ a = (c₁ u₁).val - (Δ + 1)) &&
          !(List.finRange n).any (fun u => G₂.adj u₂ u && decide ((c₂ u).val = a.val))) := by
      funext a
      congr 2
      let col : Fin (Δ + 4) := ⟨a.val, by omega⟩
      have hcast : ∀ (c : Fin n → Fin (Δ + 4)) (w : Fin n),
          decide ((c w).val = a.val) = decide (c w = col) := by
        intro c w
        apply Bool.eq_iff_iff.mpr
        simp [col, Fin.ext_iff]
      simp only [hcast]
      cases hu₁ with
      | inl hroot =>
        subst hroot
        have hu₂_eq : u₂ = v₂ := iso.map_root
        rw [hu₂_eq]
        exact ball2Iso_root_nbr_color_exists iso col
      | inr hadj =>
        exact ball2Iso_nbr_color_exists iso u₁ hadj col
    exact congrArg (fun p => List.find? p (List.finRange (Δ + 1))) hfun

/-- Explicit two-round `(Δ + 4)`-to-`(Δ + 1)` algorithm valid for `Δ = 4` and `Δ = 5`. -/
def algoDeltaPlus4 (Δ : Nat) (hΔ : Δ = 4 ∨ Δ = 5) : TwoRoundAlgo Δ (Δ + 4) where
  run G c v := r2DeltaPlus4 G c.val v
  proper := fun {n} G c u v huv => by
    have hneq : c.val u ≠ c.val v := c.property u v huv
    have hvu : G.adj v u = true := by rw [G.symm]; exact huv
    -- Helper 1: if `r1 x = some a` and `c x ≥ Δ + 1`, then `partOf a = c x - (Δ + 1)` and no neighbor has `c w = a`.
    have hr1_extra : ∀ x a, ¬ (c.val x).val < Δ + 1 → r1DeltaPlus4 G c.val x = some a →
        partOf Δ a = (c.val x).val - (Δ + 1) ∧
        ∀ w, G.adj x w = true → (c.val w).val ≠ a.val := by
      intro x a hx hrx
      unfold r1DeltaPlus4 at hrx
      simp only [hx, ↓reduceDIte] at hrx
      have hfound := List.find?_some hrx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                 List.any_eq_false, List.mem_finRange] at hfound
      refine ⟨hfound.1, fun w hxw hcw => ?_⟩
      have := hfound.2 w
      simp [hxw, hcw] at this
    -- Helper 2: if `r1 x = none`, then `c x ≥ Δ + 1` and for every `a` with `partOf a = c x - (Δ + 1)`,
    -- some neighbor `w` of `x` has `c w = a` (and hence `r1 w = some a`).
    have hr1_none : ∀ x, r1DeltaPlus4 G c.val x = none →
        ¬ (c.val x).val < Δ + 1 ∧
        ∀ a : Fin (Δ + 1), partOf Δ a = (c.val x).val - (Δ + 1) →
          ∃ w, G.adj x w = true ∧ r1DeltaPlus4 G c.val w = some a := by
      intro x hrx
      unfold r1DeltaPlus4 at hrx
      by_cases hx : (c.val x).val < Δ + 1
      · simp [hx] at hrx
      · simp only [hx, ↓reduceDIte] at hrx
        refine ⟨hx, fun a ha => ?_⟩
        have hnone := List.find?_eq_none.mp hrx a (List.mem_finRange a)
        simp only [ha, decide_true, Bool.true_and, Bool.not_eq_true'] at hnone
        have hnone' : ((List.finRange n).any (fun u => G.adj x u && decide ((c.val u).val = a.val))) = true := by
          cases h : (List.finRange n).any (fun u => G.adj x u && decide ((c.val u).val = a.val)) with
          | true => rfl
          | false => exact False.elim (hnone h)
        rw [List.any_eq_true] at hnone'
        rcases hnone' with ⟨w, _, hbw⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbw
        refine ⟨w, hbw.1, ?_⟩
        unfold r1DeltaPlus4
        have hlt : (c.val w).val < Δ + 1 := by omega
        simp only [hlt, ↓reduceDIte, Option.some.injEq]
        exact Fin.ext hbw.2
    -- Helper 3: if `r1 x = none`, then `r2 x` avoids `nbrForbid4 G c.val x w` for every neighbor `w`.
    have hr2_avoids : ∀ x w a, G.adj x w = true →
        r1DeltaPlus4 G c.val x = none → nbrForbid4 G c.val x w = some a →
        r2DeltaPlus4 G c.val x ≠ a := by
      intro x w a hxw hx hfw
      unfold r2DeltaPlus4
      rw [hx]
      simp only
      have hex := exists_free_from_nbr_opt G x (nbrForbid4 G c.val x)
      have hpf := pickFree_spec hex
      intro heq
      rw [heq] at hpf
      have htrue : ((List.finRange n).any (fun z => G.adj x z && decide (nbrForbid4 G c.val x z = some a))) = true := by
        rw [List.any_eq_true]
        exact ⟨w, List.mem_finRange w, by simp [hxw, hfw]⟩
      rw [htrue] at hpf
      contradiction
    -- Case split on `r1 u` and `r1 v`.
    cases hru : r1DeltaPlus4 G c.val u with
    | some au =>
      cases hrv : r1DeltaPlus4 G c.val v with
      | some av =>
        have hr2u : r2DeltaPlus4 G c.val u = au := by unfold r2DeltaPlus4; rw [hru]
        have hr2v : r2DeltaPlus4 G c.val v = av := by unfold r2DeltaPlus4; rw [hrv]
        rw [hr2u, hr2v]
        by_cases hcu : (c.val u).val < Δ + 1
        · by_cases hcv : (c.val v).val < Δ + 1
          · unfold r1DeltaPlus4 at hru hrv
            simp only [hcu, hcv, ↓reduceDIte, Option.some.injEq] at hru hrv
            intro heq
            have hval : (c.val u).val = (c.val v).val :=
              congrArg (fun x : Fin (Δ + 1) => x.val) (hru.trans (heq.trans hrv.symm))
            exact hneq (Fin.ext hval)
          · have ⟨_, hav⟩ := hr1_extra v av hcv hrv
            unfold r1DeltaPlus4 at hru
            simp only [hcu, ↓reduceDIte, Option.some.injEq] at hru
            intro heq
            exact hav u hvu (by rw [← heq, ← hru])
        · by_cases hcv : (c.val v).val < Δ + 1
          · have ⟨_, hau⟩ := hr1_extra u au hcu hru
            unfold r1DeltaPlus4 at hrv
            simp only [hcv, ↓reduceDIte, Option.some.injEq] at hrv
            intro heq
            exact hau v huv (by rw [heq, ← hrv])
          · have ⟨hpu, _⟩ := hr1_extra u au hcu hru
            have ⟨hpv, _⟩ := hr1_extra v av hcv hrv
            intro heq
            rw [heq] at hpu
            apply hneq
            apply Fin.ext
            omega
      | none =>
        have hr2u : r2DeltaPlus4 G c.val u = au := by unfold r2DeltaPlus4; rw [hru]
        rw [hr2u]
        have hfw : nbrForbid4 G c.val v u = some au := by unfold nbrForbid4; rw [hru]
        exact Ne.symm (hr2_avoids v u au hvu hrv hfw)
    | none =>
      cases hrv : r1DeltaPlus4 G c.val v with
      | some av =>
        have hr2v : r2DeltaPlus4 G c.val v = av := by unfold r2DeltaPlus4; rw [hrv]
        rw [hr2v]
        have hfw : nbrForbid4 G c.val u v = some av := by unfold nbrForbid4; rw [hrv]
        exact hr2_avoids u v av huv hru hfw
      | none =>
        -- Both `u` and `v` are uncommitted extra colors `i ≠ j` in `{0, 1, 2}`.
        have ⟨hcu, hpu_all⟩ := hr1_none u hru
        have ⟨hcv, hpv_all⟩ := hr1_none v hrv
        intro heq
        let a := r2DeltaPlus4 G c.val u
        have ha_v : r2DeltaPlus4 G c.val v = a := heq.symm
        let i := (c.val u).val - (Δ + 1)
        let j := (c.val v).val - (Δ + 1)
        have hi_lt : i < 3 := by omega
        have hj_lt : j < 3 := by omega
        have hij : i ≠ j := by
          intro h
          exact hneq (Fin.ext (by omega))
        have hpa_lt : partOf Δ a < 3 := by
          unfold partOf; omega
        -- `partOf Δ a ≠ i` because `u` has a committed neighbor of every color in `Pᵢ`.
        have hpa_ne_i : partOf Δ a ≠ i := by
          intro hp
          rcases hpu_all a hp with ⟨w, huw, hrw⟩
          have hfw : nbrForbid4 G c.val u w = some a := by unfold nbrForbid4; rw [hrw]
          exact hr2_avoids u w a huw hru hfw rfl
        -- `partOf Δ a ≠ j` because `v` has a committed neighbor of every color in `Pⱼ`.
        have hpa_ne_j : partOf Δ a ≠ j := by
          intro hp
          rcases hpv_all a hp with ⟨w, hvw, hrw⟩
          have hfw : nbrForbid4 G c.val v w = some a := by unfold nbrForbid4; rw [hrw]
          exact hr2_avoids v w a hvw hrv hfw ha_v
        -- Therefore `partOf Δ a = 3 - i - j`.
        have hpa_ell : partOf Δ a = 3 - i - j := by omega
        -- Split on `a.val % 2` and `i < j`: either `u` forbids `a` via `v`, or `v` forbids `a` via `u`.
        by_cases hlt : i < j
        · by_cases hmod : a.val % 2 = 1
          · have hcol : 2 * (3 - i - j) + (if i < j then 1 else 0) = a.val := by
              unfold partOf at hpa_ell; simp [hlt]; omega
            have hfw : nbrForbid4 G c.val u v = some a := by
              unfold nbrForbid4 splitForbid
              rw [hrv]
              have hlt' : 2 * (3 - i - j) + (if i < j then 1 else 0) < Δ + 1 := by omega
              simp only [i, j, hlt', ↓reduceDIte, Option.some.injEq]
              exact Fin.ext hcol
            exact hr2_avoids u v a huv hru hfw rfl
          · have hnotlt : ¬ j < i := by omega
            have hcol : 2 * (3 - j - i) + (if j < i then 1 else 0) = a.val := by
              unfold partOf at hpa_ell; simp [hnotlt]; omega
            have hfw : nbrForbid4 G c.val v u = some a := by
              unfold nbrForbid4 splitForbid
              rw [hru]
              have hlt' : 2 * (3 - j - i) + (if j < i then 1 else 0) < Δ + 1 := by omega
              simp only [i, j, hlt', ↓reduceDIte, Option.some.injEq]
              exact Fin.ext hcol
            exact hr2_avoids v u a hvu hrv hfw ha_v
        · have hjlt : j < i := by omega
          by_cases hmod : a.val % 2 = 0
          · have hcol : 2 * (3 - i - j) + (if i < j then 1 else 0) = a.val := by
              unfold partOf at hpa_ell; simp [hlt]; omega
            have hfw : nbrForbid4 G c.val u v = some a := by
              unfold nbrForbid4 splitForbid
              rw [hrv]
              have hlt' : 2 * (3 - i - j) + (if i < j then 1 else 0) < Δ + 1 := by omega
              simp only [i, j, hlt', ↓reduceDIte, Option.some.injEq]
              exact Fin.ext hcol
            exact hr2_avoids u v a huv hru hfw rfl
          · have hcol : 2 * (3 - j - i) + (if j < i then 1 else 0) = a.val := by
              unfold partOf at hpa_ell; simp [hjlt]; omega
            have hfw : nbrForbid4 G c.val v u = some a := by
              unfold nbrForbid4 splitForbid
              rw [hru]
              have hlt' : 2 * (3 - j - i) + (if j < i then 1 else 0) < Δ + 1 := by omega
              simp only [i, j, hlt', ↓reduceDIte, Option.some.injEq]
              exact Fin.ext hcol
            exact hr2_avoids v u a hvu hrv hfw ha_v
  local2 := fun {n} G₁ G₂ c₁ c₂ v₁ v₂ iso => by
    unfold r2DeltaPlus4
    have hr1root : r1DeltaPlus4 G₁ c₁.val v₁ = r1DeltaPlus4 G₂ c₂.val v₂ := by
      have h := r1DeltaPlus4_local iso v₁ (Or.inl rfl)
      simpa [iso.map_root] using h
    have hcv : c₂.val v₂ = c₁.val v₁ := by
      have h := iso.map_color ⟨v₁, Or.inl rfl⟩
      simpa [iso.map_root] using h
    rw [hr1root]
    cases r1DeltaPlus4 G₂ c₂.val v₂ with
    | some a => rfl
    | none =>
      apply pickFree_congr
      intro a
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨u₁, hadj, hfu₁⟩
        let u₂ := (iso.toFun ⟨u₁, Or.inr (Or.inl hadj)⟩).val
        refine ⟨u₂, ?_, ?_⟩
        · have h := iso.map_adj ⟨v₁, Or.inl rfl⟩ ⟨u₁, Or.inr (Or.inl hadj)⟩
          rw [iso.map_root] at h
          rw [h]; exact hadj
        · unfold nbrForbid4 at hfu₁ ⊢
          rw [← r1DeltaPlus4_local iso u₁ (Or.inr hadj)]
          have hcu : c₂.val u₂ = c₁.val u₁ := iso.map_color ⟨u₁, Or.inr (Or.inl hadj)⟩
          rw [hcv, hcu]
          exact hfu₁
      · rintro ⟨u₂, hadj, hfu₂⟩
        let u₁ := (iso.invFun ⟨u₂, Or.inr (Or.inl hadj)⟩).val
        have hu₁_adj : G₁.adj v₁ u₁ = true := by
          have h := iso.inv_adj ⟨v₂, Or.inl rfl⟩ ⟨u₂, Or.inr (Or.inl hadj)⟩
          rw [iso.inv_root] at h
          rw [h]; exact hadj
        refine ⟨u₁, hu₁_adj, ?_⟩
        have hloc := r1DeltaPlus4_local iso u₁ (Or.inr hu₁_adj)
        have hsub : (⟨u₁, Or.inr (Or.inl hu₁_adj)⟩ : { x : Fin n // inBall2 G₁ v₁ x }) =
            iso.invFun ⟨u₂, Or.inr (Or.inl hadj)⟩ := Subtype.ext rfl
        have hto : (iso.toFun ⟨u₁, Or.inr (Or.inl hu₁_adj)⟩).val = u₂ := by
          rw [hsub, iso.right_inv]
        rw [hto] at hloc
        have hcu : c₁.val u₁ = c₂.val u₂ := iso.inv_color ⟨u₂, Or.inr (Or.inl hadj)⟩
        unfold nbrForbid4 at hfu₂ ⊢
        rw [hloc, hcu, ← hcv]
        exact hfu₂

/-- Existence of a valid two-round LOCAL algorithm at `m*(Δ)` for every `Δ ≥ 4`. -/
theorem exists_algo_at_mStar (Δ : Nat) (_hΔ : Δ ≥ 4) :
    Nonempty (TwoRoundAlgo Δ (mStar Δ)) := by
  unfold mStar
  by_cases h4 : Δ = 4
  · subst h4
    exact ⟨algoDeltaPlus4 4 (Or.inl rfl)⟩
  · by_cases h5 : Δ = 5
    · subst h5
      exact ⟨algoDeltaPlus4 5 (Or.inr rfl)⟩
    · simp only [h4, h5, ↓reduceIte]
      exact ⟨algoDeltaPlus3 Δ⟩

end TwoRoundColorReduction
