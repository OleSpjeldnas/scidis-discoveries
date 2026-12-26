import HUFTransversalCNOT.TannerPeierls

namespace HUFTransversalCNOT

open Classical

/-! ### Section 1: Encoded S1 Rotated Surface Code Geometry (arXiv:2602.20238 Eqs. (S2)–(S10))
    and Arbitrary Non-Local Depth-D Transversal-CNOT Matchings -/

/-- A matching of disjoint inter-block transversal CNOT gates on `m` code blocks
    (arbitrary long-range pairings; zero R³ locality assumed). -/
structure TransversalMatching (m : Nat) where
  /-- If block `b` is the target of a CNOT `a → b`, `ctrlOf b = some a`; else `none`. -/
  ctrlOf : Fin m → Option (Fin m)
  /-- If block `a` is the control of a CNOT `a → b`, `tgtOf a = some b`; else `none`. -/
  tgtOf : Fin m → Option (Fin m)
  /-- `ctrlOf` and `tgtOf` are mutual inverses. -/
  ctrl_tgt_iff : ∀ a b : Fin m, ctrlOf b = some a ↔ tgtOf a = some b
  /-- No self-CNOTs. -/
  no_self : ∀ a : Fin m, ctrlOf a ≠ some a
  /-- Disjointness: no block is both a control and a target in the same layer. -/
  disjoint : ∀ a : Fin m, ctrlOf a = none ∨ tgtOf a = none

/-- Backward lightcone `backwardCone layers j ℓ` at layer boundary `ℓ ∈ {0, ..., D}`:
    the subset of blocks carrying `Z_{L, j}` after propagating backward from layer `D` to layer `ℓ`.
    Specifically, `S(D) = {j}`, and `S(ℓ)` is obtained from `S(ℓ+1)` by toggling `a` whenever
    `(a → b)` is in `layers ℓ` and `b ∈ S(ℓ+1)`. -/
def backwardCone {D m : Nat} (layers : Fin D → TransversalMatching m) (j : Fin m) :
    Nat → Fin m → Bool
  | k, b =>
    if h : k < D then
      let next := backwardCone layers j (k + 1)
      match (layers ⟨k, h⟩).tgtOf b with
      | some tgt => xor (next b) (next tgt)
      | none => next b
    else
      b == j
termination_by k => D - k

/-- Union of `backwardCone layers j ℓ` over `ℓ = k, ..., D`: has size at most `2^(D - k)`. -/
def backwardConeUnion {D m : Nat} (layers : Fin D → TransversalMatching m) (j : Fin m) :
    Nat → Fin m → Bool
  | k, b =>
    if h : k < D then
      backwardCone layers j k b || backwardConeUnion layers j (k + 1) b
    else
      b == j
termination_by k => D - k

theorem backwardCone_subset_union {D m : Nat} (layers : Fin D → TransversalMatching m) (j : Fin m)
    (k : Nat) (b : Fin m) (h : backwardCone layers j k b = true) :
    backwardConeUnion layers j k b = true := by
  unfold backwardConeUnion
  split
  · simp [h]
  · unfold backwardCone at h
    split at h
    · contradiction
    · exact h

theorem backwardConeUnion_mono {D m : Nat} (layers : Fin D → TransversalMatching m) (j : Fin m)
    (k : Nat) (hk : k < D) (b : Fin m) (h : backwardConeUnion layers j (k + 1) b = true) :
    backwardConeUnion layers j k b = true := by
  unfold backwardConeUnion
  rw [dite_eq_left hk]; simp [h]

theorem backwardConeUnion_card_le {D m : Nat} (layers : Fin D → TransversalMatching m) (j : Fin m) :
    ∀ k ≤ D, ((List.finRange m).filter (backwardConeUnion layers j k)).length ≤ 2 ^ (D - k) := by
  intro k hk
  -- Induction on s = D - k
  obtain ⟨s, hs⟩ : ∃ s, D - k = s := ⟨D - k, rfl⟩
  induction s generalizing k with
  | zero =>
    have hkeq : k = D := by omega
    subst k
    have h1 : (List.finRange m).filter (backwardConeUnion layers j D) =
        (List.finRange m).filter (fun b => b == j) := by
      apply List.filter_congr; intro b _
      unfold backwardConeUnion; rw [dif_neg (by omega)]
    rw [h1]
    have hle : ((List.finRange m).filter (fun b => b == j)).length ≤ 1 := by
      have hsub : ∀ b ∈ (List.finRange m).filter (fun b => b == j), b ∈ [j] := by
        intro b hb
        have := (List.mem_filter.mp hb).2
        simp at this; simp [this]
      exact length_subset_le _ [j] ((List.nodup_finRange m).filter _) hsub
    simpa using hle
  | succ s' ih =>
    have hklt : k < D := by omega
    have hih := ih (k + 1) (by omega) (by omega)
    -- Every b ∈ backwardConeUnion k is EITHER in backwardConeUnion (k+1) OR has tgtOf b = some t with t ∈ backwardConeUnion (k+1)!
    let U1 := (List.finRange m).filter (backwardConeUnion layers j (k + 1))
    let U2 := U1.filterMap (fun t => (layers ⟨k, hklt⟩).ctrlOf t)
    have hsub : ∀ b ∈ (List.finRange m).filter (backwardConeUnion layers j k), b ∈ U1 ++ U2 := by
      intro b hb
      have hbk : backwardConeUnion layers j k b = true := (List.mem_filter.mp hb).2
      unfold backwardConeUnion at hbk
      rw [dif_pos hklt] at hbk
      rcases Bool.or_eq_true _ _ |>.mp hbk with hcone | hunion
      · unfold backwardCone at hcone
        rw [dif_pos hklt] at hcone
        cases htgt : (layers ⟨k, hklt⟩).tgtOf b with
        | none =>
          rw [htgt] at hcone
          exact List.mem_append_left _ (by simp [U1, List.mem_finRange, backwardCone_subset_union layers j (k + 1) b hcone])
        | some t =>
          rw [htgt] at hcone
          dsimp only at hcone
          cases hnb : backwardCone layers j (k + 1) b
          · rw [hnb, Bool.false_xor] at hcone
            have htU1 : t ∈ U1 := by simp [U1, List.mem_finRange, backwardCone_subset_union layers j (k + 1) t hcone]
            have hctrl : (layers ⟨k, hklt⟩).ctrlOf t = some b := ((layers ⟨k, hklt⟩).ctrl_tgt_iff b t).mpr htgt
            exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨t, htU1, hctrl⟩)
          · exact List.mem_append_left _ (by simp [U1, List.mem_finRange, backwardCone_subset_union layers j (k + 1) b hnb])
      · exact List.mem_append_left _ (by simp [U1, List.mem_finRange, hunion])
    have hlen1 := length_subset_le _ (U1 ++ U2) ((List.nodup_finRange m).filter _) hsub
    have hlen_U2 : U2.length ≤ U1.length := List.length_filterMap_le _ U1
    have hpow : 2 ^ (D - k) = 2 ^ (D - (k + 1)) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    have hU1_le : U1.length ≤ 2 ^ (D - (k + 1)) := hih
    rw [List.length_append] at hlen1
    omega

/-- Encoded S1 Z-stabilizer faces (Eqs. (S2), (S5) of arXiv:2602.20238) indexed by integer doubled
    coordinates `(rx2, ry2)` where data qubit `(x, y)` sits at `(2*x, 2*y)`:
    - Bulk Z: `(2*x + 1, 2*y + 1)` for `0 ≤ x, y ≤ d - 2`, `(x + y) % 2 = 0`
    - Bottom boundary Z (`y = 0`): `(4*i + 3, -1)` for `0 ≤ i < (d - 1) / 2`
    - Top boundary Z (`y = d - 1`): `(4*i + 1, 2*d - 1)` for `0 ≤ i < (d - 1) / 2`.
    To stay in `Nat`, we shift `ry2` by `+1`, so `ry2s = ry2 + 1 ∈ [0, 2*d]`, and `rx2 ∈ [1, 2*d - 3]`. -/
structure ZFaceCoord (d : Nat) where
  rx2 : Nat
  ry2s : Nat
  deriving DecidableEq

/-- All encoded S1 Z-faces for odd `d ≥ 3`:
    bulk `(2*x+1, 2*y+2)` (`(x+y)%2=0`), bottom `(4*i+3, 0)`, top `(4*i+1, 2*d)`. -/
def allZFaces (d : Nat) : List (ZFaceCoord d) :=
  let bulk := ((List.range (d - 1)).flatMap (fun x =>
    (List.range (d - 1)).filterMap (fun y =>
      if (x + y) % 2 == 0 then some ⟨2 * x + 1, 2 * y + 2⟩ else none)))
  let bot := (List.range ((d - 1) / 2)).map (fun i => ⟨4 * i + 3, 0⟩)
  let top := (List.range ((d - 1) / 2)).map (fun i => ⟨4 * i + 1, 2 * d⟩)
  ((bulk ++ bot) ++ top)

/-- All encoded S1 X-faces for odd `d ≥ 3` (shifted by `+1` in both coords so `rx2s, ry2s ∈ [0, 2*d]`):
    bulk `(2*x+2, 2*y+2)` (`(x+y)%2=1`), left `(0, 4*i+2)`, right `(2*d, 4*i+4)`. -/
structure XFaceCoord (d : Nat) where
  rx2s : Nat
  ry2s : Nat
  deriving DecidableEq

def allXFaces (d : Nat) : List (XFaceCoord d) :=
  let bulk := ((List.range (d - 1)).flatMap (fun x =>
    (List.range (d - 1)).filterMap (fun y =>
      if (x + y) % 2 == 1 then some ⟨2 * x + 2, 2 * y + 2⟩ else none)))
  let left := (List.range ((d - 1) / 2)).map (fun i => ⟨0, 4 * i + 2⟩)
  let right := (List.range ((d - 1) / 2)).map (fun i => ⟨2 * d, 4 * i + 4⟩)
  ((bulk ++ left) ++ right)

/-- Encoded S1 CNOT data-qubit neighbor of Z-face `f` in layer `l ∈ Fin 4` (Eqs. (S6)–(S9)):
    Layer 0 = LT `(-1, +1)`, Layer 1 = RT `(+1, +1)`, Layer 2 = LB `(-1, -1)`, Layer 3 = RB `(+1, -1)`.
    Since `ry2s = ry2 + 1`, data qubit `(qx, qy)` has `(2*qx, 2*qy + 1)`. -/
def s1ZDataNb (d : Nat) (f : ZFaceCoord d) (l : Fin 4) : Option (Fin d × Fin d) :=
  let (qx2_opt, qy2s_opt) : Option Nat × Option Nat :=
    match l.val with
    | 0 => (if 1 ≤ f.rx2 then some (f.rx2 - 1) else none, some (f.ry2s + 1)) -- LT (-1, +1)
    | 1 => (some (f.rx2 + 1), some (f.ry2s + 1))                              -- RT (+1, +1)
    | 2 => (if 1 ≤ f.rx2 then some (f.rx2 - 1) else none, if 1 ≤ f.ry2s then some (f.ry2s - 1) else none) -- LB (-1, -1)
    | _ => (some (f.rx2 + 1), if 1 ≤ f.ry2s then some (f.ry2s - 1) else none) -- RB (+1, -1)
  match qx2_opt, qy2s_opt with
  | some qx2, some qy2s =>
    if h : qx2 % 2 = 0 ∧ 1 ≤ qy2s ∧ (qy2s - 1) % 2 = 0 ∧ qx2 / 2 < d ∧ (qy2s - 1) / 2 < d then
      some (⟨qx2 / 2, h.2.2.2.1⟩, ⟨(qy2s - 1) / 2, h.2.2.2.2⟩)
    else none
  | _, _ => none

/-- Encoded S1 CNOT data-qubit neighbor of X-face `f` in layer `l ∈ Fin 4` (Eqs. (S6)–(S9)):
    Layer 0 = LT `(-1, +1)`, Layer 1 = LB `(-1, -1)`, Layer 2 = RT `(+1, +1)`, Layer 3 = RB `(+1, -1)`.
    Since `rx2s = rx2 + 1, ry2s = ry2 + 1`, data qubit `(qx, qy)` has `(2*qx + 1, 2*qy + 1)`. -/
def s1XDataNb (d : Nat) (f : XFaceCoord d) (l : Fin 4) : Option (Fin d × Fin d) :=
  let (qx2s_opt, qy2s_opt) : Option Nat × Option Nat :=
    match l.val with
    | 0 => (if 1 ≤ f.rx2s then some (f.rx2s - 1) else none, some (f.ry2s + 1)) -- LT (-1, +1)
    | 1 => (if 1 ≤ f.rx2s then some (f.rx2s - 1) else none, if 1 ≤ f.ry2s then some (f.ry2s - 1) else none) -- LB (-1, -1)
    | 2 => (some (f.rx2s + 1), some (f.ry2s + 1))                              -- RT (+1, +1)
    | _ => (some (f.rx2s + 1), if 1 ≤ f.ry2s then some (f.ry2s - 1) else none) -- RB (+1, -1)
  match qx2s_opt, qy2s_opt with
  | some qx2s, some qy2s =>
    if h : 1 ≤ qx2s ∧ (qx2s - 1) % 2 = 0 ∧ 1 ≤ qy2s ∧ (qy2s - 1) % 2 = 0 ∧
           (qx2s - 1) / 2 < d ∧ (qy2s - 1) / 2 < d then
      some (⟨(qx2s - 1) / 2, h.2.2.2.2.1⟩, ⟨(qy2s - 1) / 2, h.2.2.2.2.2⟩)
    else none
  | _, _ => none

/-- Key geometric identity: the Z-faces in `allZFaces d` with `rx2 = 2 * x0 + 1` partition the
    two columns `{x0, x0 + 1}` cleanly! Specifically, for every `x0 < d - 1` and every data qubit
    `(qx, qy)`, `(qx, qy)` belongs to an ODD number of Z-faces with `rx2 = 2 * x0 + 1` iff
    `qx = x0 ∨ qx = x0 + 1`! -/
theorem s1_zfaces_column_partition (d : Nat) (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (x0 : Nat) (hx0 : x0 + 1 < d) (q : Fin d × Fin d) :
    parityBool ((allZFaces d).map (fun f =>
      decide (f.rx2 = 2 * x0 + 1) && (List.finRange 4).any (fun l => s1ZDataNb d f l == some q))) =
    (decide (q.1.val = x0) || decide (q.1.val = x0 + 1)) := by
  have hnb_iff : ∀ (f : ZFaceCoord d), f.rx2 = 2 * x0 + 1 →
      ((List.finRange 4).any (fun l => s1ZDataNb d f l == some q) = true ↔
        (q.1.val = x0 ∨ q.1.val = x0 + 1) ∧
        (2 * q.2.val = f.ry2s ∨ 2 * q.2.val + 2 = f.ry2s)) := by
    intro f hfx
    simp only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]
    constructor
    · rintro ⟨l, hl⟩
      cases q with | mk qx qy =>
      dsimp only
      have hl4 : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 := by omega
      rcases hl4 with h0 | h1 | h2 | h3
      · simp only [s1ZDataNb, h0, hfx] at hl
        have hge1 : 1 ≤ 2 * x0 + 1 := by omega
        simp only [hge1, ite_true] at hl
        split at hl
        · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hl; omega
        · cases hl
      · simp only [s1ZDataNb, h1, hfx] at hl
        split at hl
        · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hl; omega
        · cases hl
      · simp only [s1ZDataNb, h2, hfx] at hl
        have hge1 : 1 ≤ 2 * x0 + 1 := by omega
        simp only [hge1, ite_true] at hl
        by_cases hge2 : 1 ≤ f.ry2s
        · simp only [hge2, ite_true] at hl
          split at hl
          · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hl; omega
          · cases hl
        · simp only [hge2, ite_false] at hl; cases hl
      · simp only [s1ZDataNb, h3, hfx] at hl
        by_cases hge2 : 1 ≤ f.ry2s
        · simp only [hge2, ite_true] at hl
          split at hl
          · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hl; omega
          · cases hl
        · simp only [hge2, ite_false] at hl; cases hl
    · rintro ⟨hqx, hqy⟩
      cases q with | mk qx qy =>
      dsimp only at hqx hqy
      rcases hqx with hqx0 | hqx1 <;> rcases hqy with hqy0 | hqy1
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [s1ZDataNb, hfx]
        have h1 : 1 ≤ 2 * x0 + 1 := by omega
        simp only [h1, ite_true]
        have hc : (2 * x0 + 1 - 1) % 2 = 0 ∧ 1 ≤ f.ry2s + 1 ∧ (f.ry2s + 1 - 1) % 2 = 0 ∧
            (2 * x0 + 1 - 1) / 2 < d ∧ (f.ry2s + 1 - 1) / 2 < d := by omega
        rw [dite_eq_left hc]; congr 1; apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
      · refine ⟨⟨2, by omega⟩, ?_⟩
        simp only [s1ZDataNb, hfx]
        have h1 : 1 ≤ 2 * x0 + 1 := by omega
        have h2 : 1 ≤ f.ry2s := by omega
        simp only [h1, h2, ite_true]
        have hc : (2 * x0 + 1 - 1) % 2 = 0 ∧ 1 ≤ f.ry2s - 1 ∧ (f.ry2s - 1 - 1) % 2 = 0 ∧
            (2 * x0 + 1 - 1) / 2 < d ∧ (f.ry2s - 1 - 1) / 2 < d := by omega
        rw [dite_eq_left hc]; congr 1; apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
      · refine ⟨⟨1, by omega⟩, ?_⟩
        simp only [s1ZDataNb, hfx]
        have hc : (2 * x0 + 1 + 1) % 2 = 0 ∧ 1 ≤ f.ry2s + 1 ∧ (f.ry2s + 1 - 1) % 2 = 0 ∧
            (2 * x0 + 1 + 1) / 2 < d ∧ (f.ry2s + 1 - 1) / 2 < d := by omega
        rw [dite_eq_left hc]; congr 1; apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
      · refine ⟨⟨3, by omega⟩, ?_⟩
        simp only [s1ZDataNb, hfx]
        have h2 : 1 ≤ f.ry2s := by omega
        simp only [h2, ite_true]
        have hc : (2 * x0 + 1 + 1) % 2 = 0 ∧ 1 ≤ f.ry2s - 1 ∧ (f.ry2s - 1 - 1) % 2 = 0 ∧
            (2 * x0 + 1 + 1) / 2 < d ∧ (f.ry2s - 1 - 1) / 2 < d := by omega
        rw [dite_eq_left hc]; congr 1; apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  -- Helper: parityBool of a list where at most 1 element satisfies p
  let pred (f : ZFaceCoord d) : Bool :=
    decide (f.rx2 = 2 * x0 + 1) && (List.finRange 4).any (fun l => s1ZDataNb d f l == some q)
  by_cases hcol : q.1.val = x0 ∨ q.1.val = x0 + 1
  · -- Right-hand side is true; show EXACTLY ONE f ∈ allZFaces d satisfies pred f = true!
    have hrhs : (decide (q.1.val = x0) || decide (q.1.val = x0 + 1)) = true := by
      rcases hcol with h | h <;> simp [h]
    rw [hrhs]
    -- The unique face fStar covering q in column (x0, x0+1):
    let ryStar : Nat := if (x0 + q.2.val) % 2 == 0 then 2 * q.2.val + 2 else 2 * q.2.val
    let fStar : ZFaceCoord d := ⟨2 * x0 + 1, ryStar⟩
    have hfStar_mem : fStar ∈ allZFaces d := by
      simp only [allZFaces, List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_range, List.mem_map]
      by_cases heven : (x0 + q.2.val) % 2 = 0
      · have hry : ryStar = 2 * q.2.val + 2 := by simp [ryStar, heven]
        by_cases htop : q.2.val + 1 < d
        · left; left
          refine ⟨x0, by omega, q.2.val, by omega, ?_⟩
          simp [heven, fStar, hry]
        · right
          have hqend : q.2.val = d - 1 := by omega
          have hx0_even : x0 % 2 = 0 := by omega
          refine ⟨x0 / 2, by omega, ?_⟩
          simp only [fStar, hry, ZFaceCoord.mk.injEq]; omega
      · have hry : ryStar = 2 * q.2.val := by
          have : ((x0 + q.2.val) % 2 == 0) = false := beq_false_of_ne heven
          simp [ryStar, this]
        by_cases hbot : q.2.val = 0
        · left; right
          have hx0_odd : x0 % 2 = 1 := by rw [hbot, Nat.add_zero] at heven; omega
          refine ⟨(x0 - 1) / 2, by omega, ?_⟩
          simp only [fStar, hry, hbot, ZFaceCoord.mk.injEq]; exact ⟨by omega, trivial⟩
        · left; left
          have hq2_lt : q.2.val < d := q.2.isLt
          refine ⟨x0, by omega, q.2.val - 1, by omega, ?_⟩
          have hpar : (x0 + (q.2.val - 1)) % 2 = 0 := by omega
          simp only [hpar, beq_self_eq_true, ite_true, Option.some.injEq, fStar, hry, ZFaceCoord.mk.injEq]
          exact ⟨trivial, by omega⟩
    have hfStar_pred : pred fStar = true := by
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨rfl, (hnb_iff fStar rfl).mpr ⟨hcol, ?_⟩⟩
      by_cases heven : (x0 + q.2.val) % 2 = 0
      · right; simp [fStar, ryStar, heven]
      · left; have : ((x0 + q.2.val) % 2 == 0) = false := beq_false_of_ne heven; simp [fStar, ryStar, this]
    have huniq : ∀ f ∈ allZFaces d, pred f = true → f = fStar := by
      intro f hf hp
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨hfx, hnb⟩ := hp
      obtain ⟨_, hqy⟩ := (hnb_iff f hfx).mp hnb
      -- From f ∈ allZFaces d, check (x0 + f.ry2s / 2) parity!
      have hpar_f : f.ry2s % 2 = 0 ∧ (f.ry2s = 0 → x0 % 2 = 1) ∧ (f.ry2s = 2 * d → x0 % 2 = 0) ∧
          (2 ≤ f.ry2s → f.ry2s ≤ 2 * d - 2 → (x0 + (f.ry2s - 2) / 2) % 2 = 0) := by
        simp only [allZFaces, List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_range, List.mem_map] at hf
        rcases hf with (⟨x, hx, y, hy, hif⟩ | ⟨i, hi, heq⟩) | ⟨i, hi, heq⟩
        · split at hif
          · rename_i hp0
            simp only [Option.some.injEq] at hif
            subst hif; simp only [ZFaceCoord.mk.injEq] at hfx ⊢
            have : (x + y) % 2 = 0 := by simpa using hp0
            omega
          · cases hif
        · rw [← heq] at hfx; dsimp only at hfx; rw [← heq]; dsimp only; refine ⟨by omega, fun _ => by omega, fun h => by omega, fun h1 _ => by omega⟩
        · rw [← heq] at hfx; dsimp only at hfx; rw [← heq]; dsimp only; refine ⟨by omega, fun h => by omega, fun _ => by omega, fun _ h2 => by omega⟩
      cases f with | mk fx fy =>
      simp only at hfx hqy hpar_f
      have hfy_eq : fy = ryStar := by
        have hq2_lt : q.2.val < d := q.2.isLt
        by_cases heven : (x0 + q.2.val) % 2 = 0
        · have hry : ryStar = 2 * q.2.val + 2 := by simp [ryStar, heven]
          rw [hry]
          rcases hqy with h1 | h2
          · exfalso
            by_cases hq0 : q.2.val = 0
            · have := hpar_f.2.1 (by omega); omega
            · have := hpar_f.2.2.2 (by omega) (by omega); omega
          · omega
        · have hry : ryStar = 2 * q.2.val := by
            have : ((x0 + q.2.val) % 2 == 0) = false := beq_false_of_ne heven
            simp [ryStar, this]
          rw [hry]
          rcases hqy with h1 | h2
          · omega
          · exfalso
            by_cases hqend : q.2.val + 1 = d
            · have := hpar_f.2.2.1 (by omega); omega
            · have := hpar_f.2.2.2 (by omega) (by omega); omega
      simp only [fStar, ZFaceCoord.mk.injEq]
      exact ⟨hfx, hfy_eq⟩
    -- allZFaces d is Nodup!
    have hnd : (allZFaces d).Nodup := by
      unfold allZFaces
      have hnd_bulk : ((List.range (d - 1)).flatMap (fun x =>
          (List.range (d - 1)).filterMap (fun y =>
            if (x + y) % 2 == 0 then some (ZFaceCoord.mk (d := d) (2 * x + 1) (2 * y + 2)) else none))).Nodup := by
        have hgen : ∀ (xs : List Nat), xs.Nodup →
            (xs.flatMap (fun x => (List.range (d - 1)).filterMap (fun y =>
              if (x + y) % 2 == 0 then some (ZFaceCoord.mk (d := d) (2 * x + 1) (2 * y + 2)) else none))).Nodup := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons a tl ih =>
            rw [List.nodup_cons] at hxs
            rw [List.flatMap_cons, List.nodup_append]
            refine ⟨?_, ih hxs.2, ?_⟩
            · have hinj : ∀ (ys : List Nat), ys.Nodup →
                  (ys.filterMap (fun y => if (a + y) % 2 == 0 then some (ZFaceCoord.mk (d := d) (2 * a + 1) (2 * y + 2)) else none)).Nodup := by
                intro ys hys
                induction ys with
                | nil => simp
                | cons y yt ihy =>
                  rw [List.nodup_cons] at hys
                  simp only [List.filterMap_cons]
                  split
                  · exact ihy hys.2
                  · rename_i f heqf
                    rw [List.nodup_cons]
                    refine ⟨?_, ihy hys.2⟩
                    intro hmem
                    rw [List.mem_filterMap] at hmem
                    obtain ⟨y', hy', hif⟩ := hmem
                    split at heqf
                    · simp only [Option.some.injEq] at heqf
                      subst heqf
                      split at hif
                      · simp only [Option.some.injEq, ZFaceCoord.mk.injEq] at hif
                        have : y' = y := by omega
                        exact hys.1 (this ▸ hy')
                      · cases hif
                    · cases heqf
              exact hinj (List.range (d - 1)) List.nodup_range
            · intro f hf1 f2 hf2 heq
              subst heq
              rw [List.mem_filterMap] at hf1
              rw [List.mem_flatMap] at hf2
              obtain ⟨y1, _, h1⟩ := hf1
              obtain ⟨x2, hx2, hf2'⟩ := hf2
              rw [List.mem_filterMap] at hf2'
              obtain ⟨y2, _, h2⟩ := hf2'
              split at h1
              · simp at h1
                split at h2
                · simp at h2
                  subst h1; simp only [ZFaceCoord.mk.injEq] at h2
                  have : x2 = a := by omega
                  exact hxs.1 (this ▸ hx2)
                · cases h2
              · cases h1
        exact hgen (List.range (d - 1)) List.nodup_range
      have hnd_bot : ((List.range ((d - 1) / 2)).map (fun i => ZFaceCoord.mk (d := d) (4 * i + 3) 0)).Nodup := by
        have hgen : ∀ (xs : List Nat), xs.Nodup → (xs.map (fun i => ZFaceCoord.mk (d := d) (4 * i + 3) 0)).Nodup := by
          intro xs hxs; induction xs with
          | nil => simp
          | cons a tl ih =>
            rw [List.nodup_cons] at hxs
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hxs.2⟩
            intro hm; rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
            simp only [ZFaceCoord.mk.injEq] at heq
            have : b = a := by omega
            exact hxs.1 (this ▸ hb)
        exact hgen _ List.nodup_range
      have hnd_top : ((List.range ((d - 1) / 2)).map (fun i => ZFaceCoord.mk (d := d) (4 * i + 1) (2 * d))).Nodup := by
        have hgen : ∀ (xs : List Nat), xs.Nodup → (xs.map (fun i => ZFaceCoord.mk (d := d) (4 * i + 1) (2 * d))).Nodup := by
          intro xs hxs; induction xs with
          | nil => simp
          | cons a tl ih =>
            rw [List.nodup_cons] at hxs
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hxs.2⟩
            intro hm; rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
            simp only [ZFaceCoord.mk.injEq] at heq
            have : b = a := by omega
            exact hxs.1 (this ▸ hb)
        exact hgen _ List.nodup_range
      rw [List.nodup_append]
      refine ⟨?_, hnd_top, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd_bulk, hnd_bot, ?_⟩
        intro f hf1 f2 hf2 heq
        subst heq
        rw [List.mem_flatMap] at hf1; obtain ⟨x, _, hf1'⟩ := hf1
        rw [List.mem_filterMap] at hf1'; obtain ⟨y, _, h1⟩ := hf1'
        rw [List.mem_map] at hf2; obtain ⟨i, _, h2⟩ := hf2
        split at h1
        · simp at h1; subst h1; simp only [ZFaceCoord.mk.injEq] at h2; omega
        · cases h1
      · intro f hf1 f2 hf2 heq
        subst heq
        rw [List.mem_map] at hf2; obtain ⟨i, _, h2⟩ := hf2
        rw [List.mem_append] at hf1
        rcases hf1 with hf1a | hf1b
        · rw [List.mem_flatMap] at hf1a; obtain ⟨x, _, hf1'⟩ := hf1a
          rw [List.mem_filterMap] at hf1'; obtain ⟨y, hy, h1⟩ := hf1'
          rw [List.mem_range] at hy
          split at h1
          · simp at h1; subst h1; simp only [ZFaceCoord.mk.injEq] at h2; omega
          · cases h1
        · rw [List.mem_map] at hf1b; obtain ⟨j, _, h1⟩ := hf1b
          subst h1; simp only [ZFaceCoord.mk.injEq] at h2; omega
    -- Parity of a Nodup list with unique true element fStar is true!
    have hpar_uniq : ∀ (xs : List (ZFaceCoord d)), xs.Nodup → fStar ∈ xs →
        (∀ f ∈ xs, pred f = true → f = fStar) → parityBool (xs.map pred) = true := by
      intro xs hxs hmem hu
      induction xs with
      | nil => cases hmem
      | cons a tl ih =>
        rw [List.nodup_cons] at hxs
        rw [List.map_cons, parityBool_cons]
        rcases List.mem_cons.mp hmem with rfl | htl
        · have hall_f : ∀ x ∈ tl.map pred, x = false := by
            intro x hx; rcases List.mem_map.mp hx with ⟨f, hf, rfl⟩
            cases hp : pred f
            · rfl
            · exact False.elim (hxs.1 ((hu f (by simp [hf]) hp) ▸ hf))
          rw [hfStar_pred, parityBool_all_false _ hall_f]; rfl
        · have ha_f : pred a = false := by
            cases hp : pred a
            · rfl
            · exact False.elim (hxs.1 ((hu a (by simp) hp) ▸ htl))
          rw [ha_f, Bool.false_xor]
          exact ih hxs.2 htl (fun f hf => hu f (by simp [hf]))
    exact hpar_uniq (allZFaces d) hnd hfStar_mem huniq
  · -- Right-hand side is false; every f ∈ allZFaces d has pred f = false!
    have hrhs : (decide (q.1.val = x0) || decide (q.1.val = x0 + 1)) = false := by
      have h1 : q.1.val ≠ x0 := fun h => hcol (Or.inl h)
      have h2 : q.1.val ≠ x0 + 1 := fun h => hcol (Or.inr h)
      simp [h1, h2]
    rw [hrhs]
    apply parityBool_all_false
    intro x hx
    rcases List.mem_map.mp hx with ⟨f, _, rfl⟩
    cases hp : pred f
    · exact hp
    · exfalso
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hcol ((hnb_iff f hp.1).mp hp.2).1

/-! ## Section 2: Encoded S1 Transversal-CNOT Circuit, X-Propagator, Linearity & Column Telescoping -/

/-- Single-qubit Pauli operator. -/
inductive Pauli1 where
  | I | X | Y | Z
  deriving DecidableEq

/-- X-component of a single-qubit Pauli (`X` or `Y` flips Z-measurements). -/
def Pauli1.xBit : Pauli1 → Bool
  | .X | .Y => true
  | .I | .Z => false

/-- Non-triviality of a single-qubit Pauli fault. -/
def Pauli1.isFault : Pauli1 → Bool
  | .I => false
  | _  => true

/-- Two-qubit Pauli operator (for 1-qubit locations, `.2` is unused / `.I`). -/
abbrev Pauli2 := Pauli1 × Pauli1

def Pauli2.isFault (p : Pauli2) : Bool := p.1.isFault || p.2.isFault

/-- Helper: XOR of a `Bool`-valued function over `List.finRange n`. -/
def xorFin {n : Nat} (f : Fin n → Bool) : Bool :=
  parityBool ((List.finRange n).map f)

theorem xorFin_xor {n : Nat} (f g : Fin n → Bool) :
    xorFin (fun i => xor (f i) (g i)) = xor (xorFin f) (xorFin g) := by
  unfold xorFin
  have hgen : ∀ (xs : List (Fin n)),
      parityBool (xs.map (fun i => xor (f i) (g i))) =
      xor (parityBool (xs.map f)) (parityBool (xs.map g)) := by
    intro xs; induction xs with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, parityBool_cons, ih]
      cases f a <;> cases g a <;> cases parityBool (tl.map f) <;> cases parityBool (tl.map g) <;> rfl
  exact hgen (List.finRange n)

theorem xorFin_false {n : Nat} : xorFin (fun (_ : Fin n) => false) = false := by
  unfold xorFin
  apply parityBool_all_false
  intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl

theorem xorFin_and_const {n : Nat} (c : Bool) (f : Fin n → Bool) :
    xorFin (fun i => c && f i) = (c && xorFin f) := by
  cases c
  · simpa using (xorFin_false (n := n))
  · simp [xorFin]

theorem xorFin_single {n : Nat} (i0 : Fin n) (val : Bool) :
    xorFin (fun i => if i == i0 then val else false) = val := by
  unfold xorFin
  have hgen : ∀ (xs : List (Fin n)), xs.Nodup →
      parityBool (xs.map (fun i => if i == i0 then val else false)) =
      if i0 ∈ xs then val else false := by
    intro xs hnd
    induction xs with
    | nil => simp [parityBool]
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, parityBool_cons, ih hnd.2]
      by_cases ha : a = i0
      · have hnot : a ∉ tl := hnd.1
        rw [ha] at hnot ⊢
        simp [hnot]
      · have hbeq : (a == i0) = false := beq_false_of_ne ha
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.false_xor, List.mem_cons]
        have hne : i0 ≠ a := Ne.symm ha
        simp [hne]
  rw [hgen (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

theorem xorFin_comm {n1 n2 : Nat} (f : Fin n1 → Fin n2 → Bool) :
    xorFin (fun i => xorFin (fun j => f i j)) = xorFin (fun j => xorFin (fun i => f i j)) := by
  unfold xorFin
  have hgen : ∀ (xs : List (Fin n1)),
      parityBool (xs.map (fun i => parityBool ((List.finRange n2).map (fun j => f i j)))) =
      parityBool ((List.finRange n2).map (fun j => parityBool (xs.map (fun i => f i j)))) := by
    intro xs
    induction xs with
    | nil =>
      simp only [List.map_nil, parityBool]
      symm
      apply parityBool_all_false
      intro x hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
    | cons a tl ih =>
      simp only [List.map_cons, parityBool_cons, ih]
      have h2 := xorFin_xor (fun j => f a j) (fun j => parityBool (tl.map (fun i => f i j)))
      simpa [xorFin] using h2.symm
  exact hgen (List.finRange n1)

theorem xorFin_eq_true_exists {n : Nat} (f : Fin n → Bool) (h : xorFin f = true) :
    ∃ i : Fin n, f i = true := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x ∈ (List.finRange n).map f, x = false := by
    intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    cases hi : f i
    · rfl
    · exact False.elim (hno ⟨i, hi⟩)
  have hf := parityBool_all_false _ hall
  rw [xorFin] at h; rw [h] at hf; cases hf

/-- Exact F₂ backward-propagation cone parity `cone(k, b)` for target block `j` at depth `D`:
    `cone(D, b) = (b == j)`, and `cone(k, b) = cone(k+1, b) ^^ cone(k+1, targ_k(b))`. -/
def coneParity {D m : Nat} (layers : Fin D → TransversalMatching m) (j : Fin m) :
    Nat → Fin m → Bool
  | k, b =>
    if h : k < D then
      let next := coneParity layers j (k + 1)
      let t_bit := match (layers ⟨k, h⟩).tgtOf b with
        | some t => next t
        | none => false
      xor (next b) t_bit
    else b == j
termination_by k => D - k

theorem coneParity_eq_backwardCone {D m : Nat} (layers : Fin D → TransversalMatching m)
    (j : Fin m) : ∀ k ≤ D, ∀ b : Fin m,
    coneParity layers j k b = backwardCone layers j k b := by
  intro k hk
  obtain ⟨s, hs⟩ : ∃ s, D - k = s := ⟨D - k, rfl⟩
  induction s generalizing k with
  | zero =>
    have hkeq : k = D := by omega
    subst k; intro b
    unfold coneParity backwardCone
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ s ih =>
    have hlt : k < D := by omega
    intro b
    unfold coneParity backwardCone
    rw [dite_eq_left hlt, dite_eq_left hlt]
    cases ht : (layers ⟨k, hlt⟩).tgtOf b with
    | none => simp [ih (k + 1) (by omega) (by omega)]
    | some t => simp [ih (k + 1) (by omega) (by omega)]

theorem coneParity_sub_backwardConeUnion {D m : Nat} (layers : Fin D → TransversalMatching m)
    (j : Fin m) (k : Nat) (hk : k ≤ D) (b : Fin m)
    (h : coneParity layers j k b = true) : backwardConeUnion layers j k b = true := by
  rw [coneParity_eq_backwardCone layers j k hk b] at h
  exact backwardCone_subset_union layers j k b h

theorem coneParity_le_zero {D m : Nat} (layers : Fin D → TransversalMatching m) (j : Fin m)
    (k : Nat) (hk : k ≤ D) (b : Fin m) (h : coneParity layers j k b = true) :
    backwardConeUnion layers j 0 b = true := by
  have hgen : ∀ k' ≤ D, backwardConeUnion layers j k' b = true → backwardConeUnion layers j 0 b = true := by
    intro k'
    induction k' with
    | zero => intro _ h0; exact h0
    | succ n ih =>
      intro hn hsu
      exact ih (by omega) (backwardConeUnion_mono layers j n (by omega) b hsu)
  exact hgen k hk (coneParity_sub_backwardConeUnion layers j k hk b h)

/-- F₂ adjoint identity for a single transversal CNOT matching `M`:
    `⊕_b (c(b) ^^ c(targ(b))) ∧ g(b) = ⊕_b c(b) ∧ (g(b) ^^ g(ctrl(b)))`. -/
theorem matching_adjoint_xor {m : Nat} (M : TransversalMatching m) (c g : Fin m → Bool) :
    xorFin (fun b => (xor (c b) (match M.tgtOf b with | some t => c t | none => false)) && g b) =
    xorFin (fun b => c b && (xor (g b) (match M.ctrlOf b with | some c0 => g c0 | none => false))) := by
  have hL : (fun b => (xor (c b) (match M.tgtOf b with | some t => c t | none => false)) && g b) =
      (fun b => xor (c b && g b) ((match M.tgtOf b with | some t => c t | none => false) && g b)) := by
    funext b; cases c b <;> cases g b <;> cases (match M.tgtOf b with | some t => c t | none => false) <;> rfl
  have hR : (fun b => c b && (xor (g b) (match M.ctrlOf b with | some c0 => g c0 | none => false))) =
      (fun b => xor (c b && g b) (c b && (match M.ctrlOf b with | some c0 => g c0 | none => false))) := by
    funext b; cases c b <;> cases g b <;> cases (match M.ctrlOf b with | some c0 => g c0 | none => false) <;> rfl
  rw [hL, hR, xorFin_xor, xorFin_xor]
  congr 1
  have h1 : ∀ b1 : Fin m,
      ((match M.tgtOf b1 with | some t => c t | none => false) && g b1) =
      xorFin (fun b2 => if M.tgtOf b1 == some b2 then (c b2 && g b1) else false) := by
    intro b1
    cases ht : M.tgtOf b1 with
    | none =>
      simp only [Bool.false_and]
      symm
      have : (fun b2 => if (none : Option (Fin m)) == some b2 then c b2 && g b1 else false) = (fun _ => false) := by
        funext b2; rfl
      rw [this]; exact xorFin_false
    | some t =>
      have : (fun b2 => if (some t == some b2) then c b2 && g b1 else false) =
          (fun b2 => if b2 == t then c t && g b1 else false) := by
        funext b2
        by_cases hbt : b2 = t
        · subst hbt; simp
        · have h1 : (some t == some b2) = false := beq_false_of_ne (fun h => hbt (Option.some.inj h).symm)
          have h2 : (b2 == t) = false := beq_false_of_ne hbt
          simp [h1, h2]
      rw [this, xorFin_single]
  have h2 : ∀ b2 : Fin m,
      (c b2 && (match M.ctrlOf b2 with | some c0 => g c0 | none => false)) =
      xorFin (fun b1 => if M.ctrlOf b2 == some b1 then (c b2 && g b1) else false) := by
    intro b2
    cases hc : M.ctrlOf b2 with
    | none =>
      simp only [Bool.and_false]
      symm
      have : (fun b1 => if (none : Option (Fin m)) == some b1 then c b2 && g b1 else false) = (fun _ => false) := by
        funext b1; rfl
      rw [this]; exact xorFin_false
    | some c0 =>
      have : (fun b1 => if (some c0 == some b1) then c b2 && g b1 else false) =
          (fun b1 => if b1 == c0 then c b2 && g c0 else false) := by
        funext b1
        by_cases hbc : b1 = c0
        · subst hbc; simp
        · have h1 : (some c0 == some b1) = false := beq_false_of_ne (fun h => hbc (Option.some.inj h).symm)
          have h2 : (b1 == c0) = false := beq_false_of_ne hbc
          simp [h1, h2]
      rw [this, xorFin_single]
  have hEq : (fun b1 => (match M.tgtOf b1 with | some t => c t | none => false) && g b1) =
      (fun b1 => xorFin (fun b2 => if M.tgtOf b1 == some b2 then (c b2 && g b1) else false)) := funext h1
  have hEq2 : (fun b2 => c b2 && (match M.ctrlOf b2 with | some c0 => g c0 | none => false)) =
      (fun b2 => xorFin (fun b1 => if M.ctrlOf b2 == some b1 then (c b2 && g b1) else false)) := funext h2
  rw [hEq, hEq2, xorFin_comm]
  congr 1; funext b2; congr 1; funext b1
  have hiff : (M.tgtOf b1 == some b2) = (M.ctrlOf b2 == some b1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact (M.ctrl_tgt_iff b1 b2).symm
  rw [hiff]

/-- Abstract Z-detector definition from `meas_z` and `readout` for `t : Fin (D * r + 1)`. -/
def s1Detector {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (meas_z : Fin (D * r) → Fin m → Fin (allZFaces d).length → Bool)
    (readout : Fin m → Fin d × Fin d → Bool)
    (t : Fin (D * r + 1)) (b : Fin m) (fi : Fin (allZFaces d).length) : Bool :=
  if ht : t.val < D * r then
    let cur := meas_z ⟨t.val, ht⟩ b fi
    if h0 : t.val = 0 then cur
    else
      let prev := meas_z ⟨t.val - 1, by omega⟩ b fi
      if hmod : t.val % r = 0 then
        let k := t.val / r
        if hk : k < D then
          let ctrlBit := match (layers ⟨k, hk⟩).ctrlOf b with
            | some c => meas_z ⟨t.val - 1, by omega⟩ c fi
            | none => false
          xor (xor cur prev) ctrlBit
        else xor cur prev
      else xor cur prev
  else
    -- Final readout round `t = D * r`
    let f := (allZFaces d)[fi.val]
    let rdBit := xorFin (fun l : Fin 4 =>
      match s1ZDataNb d f l with
      | some q => readout b q
      | none => false)
    if hDr : 0 < D * r then
      xor rdBit (meas_z ⟨D * r - 1, by omega⟩ b fi)
    else rdBit

/-- Column-`x0` Z-logical observable on block `j`: `⊕_{y < d} readout(j, (x0, y))`. -/
def s1ColLogZ {m d : Nat} (readout : Fin m → Fin d × Fin d → Bool)
    (j : Fin m) (x0 : Fin d) : Bool :=
  xorFin (fun y : Fin d => readout j (x0, y))

/-- Layer index `k(t)` for time `t : Fin (D * r + 1)` in the column-telescoping identity. -/
def detLayerIdx (D r t : Nat) : Nat :=
  if t < D * r then t / r + 1 else D

/-- **Exact Column-Telescoping Identity (`s1_column_telescoping`)**:
    Unconditionally for ANY `meas_z` and `readout`, ANY `D ≥ 1, r ≥ 1`, odd `d ≥ 3`,
    target block `j : Fin m`, and column `x0` (`x0 + 1 < d`),
    `logZ(j, x0) ^^ logZ(j, x0 + 1)` equals the XOR over all `t`, all `b` in the backward cone,
    and all Z-faces `f` in column `2*x0 + 1` of `s1Detector(t, b, f)`! -/
theorem s1_column_telescoping {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (layers : Fin D → TransversalMatching m)
    (meas_z : Fin (D * r) → Fin m → Fin (allZFaces d).length → Bool)
    (readout : Fin m → Fin d × Fin d → Bool)
    (j : Fin m) (x0 : Nat) (hx0 : x0 + 1 < d) :
    xor (s1ColLogZ readout j ⟨x0, by omega⟩) (s1ColLogZ readout j ⟨x0 + 1, hx0⟩) =
    xorFin (fun t : Fin (D * r + 1) =>
      xorFin (fun b : Fin m =>
        xorFin (fun fi : Fin (allZFaces d).length =>
          decide (((allZFaces d)[fi.val]).rx2 = 2 * x0 + 1) &&
          coneParity layers j (detLayerIdx D r t.val) b &&
          s1Detector layers meas_z readout t b fi))) := by
  have hDr_pos : 0 < D * r := Nat.mul_pos (by omega) (by omega)
  -- Step 1: Fix any face `fi`, prove the time-block telescoping identity:
  -- `⊕_{t, b} cone(k(t), b) ∧ det(t, b, fi) = rdBit(j, fi)`.
  have htele : ∀ fi : Fin (allZFaces d).length,
      xorFin (fun t : Fin (D * r + 1) =>
        xorFin (fun b : Fin m =>
          coneParity layers j (detLayerIdx D r t.val) b &&
          s1Detector layers meas_z readout t b fi)) =
      xorFin (fun l : Fin 4 =>
        match s1ZDataNb d ((allZFaces d)[fi.val]) l with
        | some q => readout j q
        | none => false) := by
    intro fi
    let S (t : Nat) : Bool :=
      if ht : t < D * r then
        xorFin (fun b : Fin m => coneParity layers j (t / r + 1) b && meas_z ⟨t, ht⟩ b fi)
      else false
    -- Show that for every `t < D * r`, the `t`-th summand equals `S t ^^ (if t = 0 then false else S (t - 1))`.
    have hstep : ∀ t : Fin (D * r),
        xorFin (fun b : Fin m =>
          coneParity layers j (detLayerIdx D r t.val) b &&
          s1Detector layers meas_z readout ⟨t.val, by omega⟩ b fi) =
        xor (S t.val) (if t.val = 0 then false else S (t.val - 1)) := by
      intro t
      have ht : t.val < D * r := t.isLt
      have hk : detLayerIdx D r t.val = t.val / r + 1 := by simp [detLayerIdx, ht]
      by_cases h0 : t.val = 0
      · simp only [h0, ↓reduceIte, Bool.xor_false]
        dsimp only [S]
        rw [dite_eq_left hDr_pos]
        congr 1; funext b; congr 1
        · simp only [detLayerIdx, hDr_pos, ↓reduceIte]
        · dsimp only [s1Detector]
          simp only [hDr_pos, ↓reduceDIte]
      · simp only [h0, ↓reduceIte]
        have ht1 : t.val - 1 < D * r := by omega
        by_cases hmod : t.val % r = 0
        · have hklt : t.val / r < D :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr ht
          have hdiv_prev : (t.val - 1) / r + 1 = t.val / r := by
            have hq : t.val = r * (t.val / r) := by
              have := Nat.div_add_mod t.val r; omega
            have hqpos : 1 ≤ t.val / r := by
              have hne : t.val / r ≠ 0 := by
                intro hz; rw [hz, Nat.mul_zero] at hq; omega
              exact Nat.pos_of_ne_zero hne
            have hsub : t.val - 1 = r * (t.val / r - 1) + (r - 1) := by
              have : r * (t.val / r) = r * (t.val / r - 1) + r := by
                rw [← Nat.mul_succ]; congr 1; omega
              omega
            rw [hsub, Nat.mul_add_div (by omega : 0 < r), Nat.div_eq_of_lt (by omega : r - 1 < r)]
            omega
          have hdet_eq : ∀ b : Fin m,
              (coneParity layers j (detLayerIdx D r t.val) b &&
               s1Detector layers meas_z readout ⟨t.val, by omega⟩ b fi) =
              xor (coneParity layers j (t.val / r + 1) b && meas_z ⟨t.val, ht⟩ b fi)
                  (coneParity layers j (t.val / r + 1) b &&
                    xor (meas_z ⟨t.val - 1, ht1⟩ b fi)
                        (match (layers ⟨t.val / r, hklt⟩).ctrlOf b with
                         | some c => meas_z ⟨t.val - 1, ht1⟩ c fi
                         | none => false)) := by
            intro b
            rw [hk]
            dsimp only [s1Detector]
            simp only [ht, h0, hmod, hklt, ↓reduceDIte]
            cases coneParity layers j (t.val / r + 1) b <;>
              cases meas_z ⟨t.val, ht⟩ b fi <;>
              cases meas_z ⟨t.val - 1, ht1⟩ b fi <;>
              cases (match (layers ⟨t.val / r, hklt⟩).ctrlOf b with | some c => meas_z ⟨t.val - 1, ht1⟩ c fi | none => false) <;> rfl
          have hfun := funext hdet_eq
          rw [hfun, xorFin_xor]
          congr 1
          · simp [S, ht]
          · rw [← matching_adjoint_xor (layers ⟨t.val / r, hklt⟩)
              (coneParity layers j (t.val / r + 1)) (fun b => meas_z ⟨t.val - 1, ht1⟩ b fi)]
            simp only [S, dite_eq_left ht1, hdiv_prev]
            congr 1; funext b; congr 1
            have hcp : coneParity layers j (t.val / r) b =
                xor (coneParity layers j (t.val / r + 1) b)
                    (match (layers ⟨t.val / r, hklt⟩).tgtOf b with | some t_1 => coneParity layers j (t.val / r + 1) t_1 | none => false) := by
              rw [coneParity.eq_def]; simp only [hklt, ↓reduceDIte]
            exact hcp.symm
        · -- `t.val % r ≠ 0`: `(t.val - 1) / r = t.val / r`
          have hdiv_eq : (t.val - 1) / r = t.val / r := by
            have h1 := Nat.div_add_mod t.val r
            have hrem : 1 ≤ t.val % r := by omega
            have hlt_r : t.val % r < r := Nat.mod_lt t.val (by omega : 0 < r)
            have hsub : t.val - 1 = r * (t.val / r) + (t.val % r - 1) := by omega
            rw [hsub, Nat.mul_add_div (by omega : 0 < r),
                Nat.div_eq_of_lt (by omega : t.val % r - 1 < r)]
            omega
          have hdet_eq : ∀ b : Fin m,
              (coneParity layers j (detLayerIdx D r t.val) b &&
               s1Detector layers meas_z readout ⟨t.val, by omega⟩ b fi) =
              xor (coneParity layers j (t.val / r + 1) b && meas_z ⟨t.val, ht⟩ b fi)
                  (coneParity layers j (t.val / r + 1) b && meas_z ⟨t.val - 1, ht1⟩ b fi) := by
            intro b
            rw [hk]
            dsimp only [s1Detector]
            simp only [ht, h0, hmod, ↓reduceDIte]
            cases coneParity layers j (t.val / r + 1) b <;>
              cases meas_z ⟨t.val, ht⟩ b fi <;>
              cases meas_z ⟨t.val - 1, ht1⟩ b fi <;> rfl
          rw [funext hdet_eq, xorFin_xor]
          simp [S, ht, ht1, hdiv_eq]
    -- Show that the `t = D * r` summand equals `rdBit(j, fi) ^^ S (D * r - 1)`.
    have hlast :
        xorFin (fun b : Fin m =>
          coneParity layers j (detLayerIdx D r (D * r)) b &&
          s1Detector layers meas_z readout ⟨D * r, by omega⟩ b fi) =
        xor (xorFin (fun l : Fin 4 =>
              match s1ZDataNb d ((allZFaces d)[fi.val]) l with
              | some q => readout j q
              | none => false))
            (S (D * r - 1)) := by
      have hk_last : detLayerIdx D r (D * r) = D := by simp [detLayerIdx]
      have hdiv_last : (D * r - 1) / r + 1 = D := by
        have hsub : D * r - 1 = r * (D - 1) + (r - 1) := by
          have : D * r = r * (D - 1) + r := by
            rw [Nat.mul_comm D r, ← Nat.mul_succ]; congr 1; omega
          omega
        rw [hsub, Nat.mul_add_div (by omega : 0 < r), Nat.div_eq_of_lt (by omega : r - 1 < r)]
        omega
      have hconeD : ∀ b : Fin m, coneParity layers j D b = (b == j) := by
        intro b; unfold coneParity; rw [dite_eq_right (by omega)]
      have hdet_eq : ∀ b : Fin m,
          (coneParity layers j (detLayerIdx D r (D * r)) b &&
           s1Detector layers meas_z readout ⟨D * r, by omega⟩ b fi) =
          xor ((b == j) && xorFin (fun l : Fin 4 =>
                match s1ZDataNb d ((allZFaces d)[fi.val]) l with
                | some q => readout b q
                | none => false))
              (coneParity layers j D b && meas_z ⟨D * r - 1, by omega⟩ b fi) := by
        intro b
        rw [hk_last, hconeD]
        dsimp only [s1Detector]
        simp only [Nat.lt_irrefl, hDr_pos, ↓reduceDIte]
        cases (b == j) <;> cases xorFin (fun l : Fin 4 => match s1ZDataNb d ((allZFaces d)[fi.val]) l with | some q => readout b q | none => false) <;>
          cases meas_z ⟨D * r - 1, by omega⟩ b fi <;> rfl
      rw [funext hdet_eq, xorFin_xor]
      congr 1
      · have hsimp : (fun b : Fin m => (b == j) && xorFin (fun l : Fin 4 =>
              match s1ZDataNb d ((allZFaces d)[fi.val]) l with
              | some q => readout b q
              | none => false)) =
            (fun b : Fin m => if b == j then xorFin (fun l : Fin 4 =>
              match s1ZDataNb d ((allZFaces d)[fi.val]) l with
              | some q => readout j q
              | none => false) else false) := by
          funext b
          by_cases hbj : b = j
          · subst hbj; simp
          · have : (b == j) = false := beq_false_of_ne hbj
            simp [this]
        rw [hsimp, xorFin_single]
      · simp only [S, dite_eq_left (by omega : D * r - 1 < D * r), hdiv_last]
    -- Telescope `⊕_{t = 0..D*r-1} (S t ^^ prev)` = `S (D * r - 1)`!
    have htele_sum : ∀ n : Nat, (hn : 1 ≤ n) → (hnle : n ≤ D * r) →
        parityBool ((List.range n).map (fun t =>
          if ht : t < D * r then
            xorFin (fun b : Fin m =>
              coneParity layers j (detLayerIdx D r t) b &&
              s1Detector layers meas_z readout ⟨t, by omega⟩ b fi)
          else false)) = S (n - 1) := by
      intro n hn hnle
      induction n with
      | zero => omega
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, parityBool_append, parityBool_cons]
        have hnil : parityBool [] = false := rfl
        rw [hnil, Bool.xor_false, dite_eq_left (by omega : k < D * r)]
        rw [hstep ⟨k, by omega⟩]
        cases k with
        | zero => simp [parityBool]
        | succ k' =>
          have ih' := ih (by omega) (by omega)
          rw [ih']
          have hne : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
          simp only [Nat.add_sub_cancel, hne, ↓reduceIte]
          cases S k' <;> cases S (k' + 1) <;> rfl
    -- Split `List.finRange (D * r + 1)` into `0..D*r-1` and `D*r`!
    have hfin_eq : ∀ (g : Fin (D * r + 1) → Bool),
        xorFin g = xor (parityBool ((List.range (D * r)).map (fun t =>
          if ht : t < D * r then g ⟨t, by omega⟩ else false))) (g ⟨D * r, by omega⟩) := by
      intro g
      unfold xorFin
      have hmap :
          (List.finRange (D * r + 1)).map g = (List.range (D * r + 1)).map (fun t => if ht : t < D * r + 1 then g ⟨t, ht⟩ else false) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
          have hi : i < D * r + 1 := by simp at h1; exact h1
          simp only [hi, ↓reduceDIte]
          rfl
      rw [hmap, List.range_succ, List.map_append, List.map_singleton,
          parityBool_append, parityBool_cons]
      have hnil : parityBool [] = false := rfl
      rw [hnil, Bool.xor_false]
      simp only [Nat.lt_succ_self, ↓reduceDIte]
      congr 1
      congr 1
      apply List.map_congr_left
      intro t ht
      rw [List.mem_range] at ht
      have ht' : t < D * r + 1 := by omega
      simp only [ht', ht, ↓reduceDIte]
    rw [hfin_eq]
    have h1 := htele_sum (D * r) hDr_pos (Nat.le_refl _)
    rw [h1, hlast]
    cases S (D * r - 1) <;> cases xorFin (fun l : Fin 4 =>
      match s1ZDataNb d ((allZFaces d)[fi.val]) l with | some q => readout j q | none => false) <;> rfl
  -- Step 2: Move `fi` to the outside, apply `htele`, and apply `s1_zfaces_column_partition`!
  have hrhs_swap :
      xorFin (fun t : Fin (D * r + 1) =>
        xorFin (fun b : Fin m =>
          xorFin (fun fi : Fin (allZFaces d).length =>
            decide (((allZFaces d)[fi.val]).rx2 = 2 * x0 + 1) &&
            coneParity layers j (detLayerIdx D r t.val) b &&
            s1Detector layers meas_z readout t b fi))) =
      xorFin (fun fi : Fin (allZFaces d).length =>
        decide (((allZFaces d)[fi.val]).rx2 = 2 * x0 + 1) &&
        xorFin (fun l : Fin 4 =>
          match s1ZDataNb d ((allZFaces d)[fi.val]) l with
          | some q => readout j q
          | none => false)) := by
    have h1 : ∀ t : Fin (D * r + 1),
        xorFin (fun b : Fin m =>
          xorFin (fun fi : Fin (allZFaces d).length =>
            decide (((allZFaces d)[fi.val]).rx2 = 2 * x0 + 1) &&
            coneParity layers j (detLayerIdx D r t.val) b &&
            s1Detector layers meas_z readout t b fi)) =
        xorFin (fun fi : Fin (allZFaces d).length =>
          xorFin (fun b : Fin m =>
            decide (((allZFaces d)[fi.val]).rx2 = 2 * x0 + 1) &&
            coneParity layers j (detLayerIdx D r t.val) b &&
            s1Detector layers meas_z readout t b fi)) := fun t => xorFin_comm _
    rw [funext h1, xorFin_comm]
    congr 1; funext fi
    have h2 : (fun t : Fin (D * r + 1) =>
        xorFin (fun b : Fin m =>
          decide (((allZFaces d)[fi.val]).rx2 = 2 * x0 + 1) &&
          coneParity layers j (detLayerIdx D r t.val) b &&
          s1Detector layers meas_z readout t b fi)) =
        (fun t : Fin (D * r + 1) =>
          decide (((allZFaces d)[fi.val]).rx2 = 2 * x0 + 1) &&
          xorFin (fun b : Fin m =>
            coneParity layers j (detLayerIdx D r t.val) b &&
            s1Detector layers meas_z readout t b fi)) := by
      funext t
      rw [← xorFin_and_const]
      congr 1; funext b; exact Bool.and_assoc _ _ _
    rw [h2, xorFin_and_const, htele fi]
  rw [hrhs_swap]
  -- Step 3: Expand `rdBit(j, f)` as `⊕_{qx, qy} (q ∈ nb(f)) && readout(j, (qx, qy))` and apply `s1_zfaces_column_partition`!
  have hnb_expand : ∀ fi : Fin (allZFaces d).length,
      xorFin (fun l : Fin 4 =>
        match s1ZDataNb d ((allZFaces d)[fi.val]) l with
        | some q => readout j q
        | none => false) =
      xorFin (fun qx : Fin d => xorFin (fun qy : Fin d =>
        ((List.finRange 4).any (fun l => s1ZDataNb d ((allZFaces d)[fi.val]) l == some (qx, qy))) &&
        readout j (qx, qy))) := by
    intro fi
    let f := (allZFaces d)[fi.val]
    -- The 4 neighbors `s1ZDataNb d f l` are pairwise distinct when `some`, so `any` = `xorFin`!
    have hdisj : ∀ (l1 l2 : Fin 4) (q : Fin d × Fin d),
        s1ZDataNb d f l1 = some q → s1ZDataNb d f l2 = some q → l1 = l2 := by
      intro l1 l2 q h1 h2
      have hcoord : ∀ (l : Fin 4), s1ZDataNb d f l = some q →
          (l.val = 0 → 2 * q.1.val + 1 = f.rx2 ∧ 2 * q.2.val = f.ry2s) ∧
          (l.val = 1 → 2 * q.1.val = f.rx2 + 1 ∧ 2 * q.2.val = f.ry2s) ∧
          (l.val = 2 → 2 * q.1.val + 1 = f.rx2 ∧ 2 * q.2.val + 2 = f.ry2s) ∧
          (l.val = 3 → 2 * q.1.val = f.rx2 + 1 ∧ 2 * q.2.val + 2 = f.ry2s) := by
        intro l hl
        rcases l with ⟨v, hv⟩
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hv_eq <;> subst hv_eq
        · dsimp only [s1ZDataNb] at hl
          by_cases h1 : 1 ≤ f.rx2
          · simp only [h1, ↓reduceIte] at hl
            split at hl
            · rename_i hcond
              have hq := Option.some.inj hl
              have hx : q.1.val = (f.rx2 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.1.val) hq.symm
              have hy : q.2.val = (f.ry2s + 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.2.val) hq.symm
              omega
            · cases hl
          · simp only [h1, ↓reduceIte] at hl; cases hl
        · dsimp only [s1ZDataNb] at hl
          simp only at hl
          split at hl
          · rename_i hcond
            have hq := Option.some.inj hl
            have hx : q.1.val = (f.rx2 + 1) / 2 := congrArg (fun p : Fin d × Fin d => p.1.val) hq.symm
            have hy : q.2.val = (f.ry2s + 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.2.val) hq.symm
            omega
          · cases hl
        · dsimp only [s1ZDataNb] at hl
          by_cases h1 : 1 ≤ f.rx2
          · by_cases h2 : 1 ≤ f.ry2s
            · simp only [h1, h2, ↓reduceIte] at hl
              split at hl
              · rename_i hcond
                have hq := Option.some.inj hl
                have hx : q.1.val = (f.rx2 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.1.val) hq.symm
                have hy : q.2.val = (f.ry2s - 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.2.val) hq.symm
                omega
              · cases hl
            · simp only [h1, h2, ↓reduceIte] at hl; cases hl
          · simp only [h1, ↓reduceIte] at hl; cases hl
        · dsimp only [s1ZDataNb] at hl
          by_cases h2 : 1 ≤ f.ry2s
          · simp only [h2, ↓reduceIte] at hl
            split at hl
            · rename_i hcond
              have hq := Option.some.inj hl
              have hx : q.1.val = (f.rx2 + 1) / 2 := congrArg (fun p : Fin d × Fin d => p.1.val) hq.symm
              have hy : q.2.val = (f.ry2s - 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.2.val) hq.symm
              omega
            · cases hl
          · simp only [h2, ↓reduceIte] at hl; cases hl
      have c1 := hcoord l1 h1
      have c2 := hcoord l2 h2
      apply Fin.ext
      rcases l1 with ⟨v1, hv1⟩; rcases l2 with ⟨v2, hv2⟩
      simp only at c1 c2 ⊢
      have : v1 = 0 ∨ v1 = 1 ∨ v1 = 2 ∨ v1 = 3 := by omega
      have : v2 = 0 ∨ v2 = 1 ∨ v2 = 2 ∨ v2 = 3 := by omega
      omega
    have hany_xor : ∀ qx qy : Fin d,
        ((List.finRange 4).any (fun l => s1ZDataNb d f l == some (qx, qy))) =
        xorFin (fun l : Fin 4 => s1ZDataNb d f l == some (qx, qy)) := by
      intro qx qy
      by_cases hex : ∃ l0 : Fin 4, s1ZDataNb d f l0 = some (qx, qy)
      · obtain ⟨l0, hl0⟩ := hex
        have hlhs : (List.finRange 4).any (fun l => s1ZDataNb d f l == some (qx, qy)) = true :=
          List.any_eq_true.mpr ⟨l0, List.mem_finRange l0, beq_iff_eq.mpr hl0⟩
        rw [hlhs]
        have huniq : (fun l : Fin 4 => s1ZDataNb d f l == some (qx, qy)) =
            (fun l : Fin 4 => if l == l0 then true else false) := by
          funext l
          by_cases hll : l = l0
          · subst hll; simp [hl0]
          · have h1 : (l == l0) = false := beq_false_of_ne hll
            have h2 : (s1ZDataNb d f l == some (qx, qy)) = false := by
              apply beq_false_of_ne; intro heq; exact hll (hdisj l l0 (qx, qy) heq hl0)
            simp [h1, h2]
        rw [huniq, xorFin_single]
      · have hlhs : (List.finRange 4).any (fun l => s1ZDataNb d f l == some (qx, qy)) = false := by
          cases h : (List.finRange 4).any (fun l => s1ZDataNb d f l == some (qx, qy))
          · rfl
          · obtain ⟨l0, _, hl0⟩ := List.any_eq_true.mp h
            exact False.elim (hex ⟨l0, beq_iff_eq.mp hl0⟩)
        rw [hlhs]
        have hall : (fun l : Fin 4 => s1ZDataNb d f l == some (qx, qy)) = (fun _ => false) := by
          funext l; apply beq_false_of_ne; intro heq; exact hex ⟨l, heq⟩
        rw [hall, xorFin_false]
    have hstep1 : ∀ qx qy : Fin d,
        (((List.finRange 4).any (fun l => s1ZDataNb d f l == some (qx, qy))) && readout j (qx, qy)) =
        xorFin (fun l : Fin 4 => (s1ZDataNb d f l == some (qx, qy)) && readout j (qx, qy)) := by
      intro qx qy
      rw [hany_xor qx qy, Bool.and_comm, ← xorFin_and_const]
      congr 1; funext l; exact Bool.and_comm _ _
    have hinner : ∀ qx : Fin d,
        xorFin (fun qy : Fin d =>
          ((List.finRange 4).any (fun l => s1ZDataNb d f l == some (qx, qy))) && readout j (qx, qy)) =
        xorFin (fun l : Fin 4 => xorFin (fun qy : Fin d =>
          (s1ZDataNb d f l == some (qx, qy)) && readout j (qx, qy))) := by
      intro qx
      rw [funext (hstep1 qx), xorFin_comm]
    rw [funext hinner, xorFin_comm]
    congr 1; funext l
    cases hl : s1ZDataNb d f l with
    | none =>
      symm
      have hnone : ∀ qx : Fin d, xorFin (fun qy : Fin d => ((none : Option (Fin d × Fin d)) == some (qx, qy)) && readout j (qx, qy)) = false := by
        intro qx
        have hfun : (fun qy : Fin d => ((none : Option (Fin d × Fin d)) == some (qx, qy)) && readout j (qx, qy)) = (fun _ => false) := by
          funext qy; rfl
        rw [hfun]; exact xorFin_false
      rw [funext hnone]; exact xorFin_false
    | some q =>
      symm
      have hinner_q : ∀ qx : Fin d,
          xorFin (fun qy : Fin d => (some q == some (qx, qy)) && readout j (qx, qy)) =
          if qx == q.1 then readout j q else false := by
        intro qx
        by_cases hqx : qx = q.1
        · subst hqx
          have hfun : (fun qy : Fin d => (some q == some (q.1, qy)) && readout j (q.1, qy)) =
              (fun qy : Fin d => if qy == q.2 then readout j q else false) := by
            funext qy
            by_cases hqy : qy = q.2
            · subst hqy; simp
            · have h1 : (some q == some (q.1, qy)) = false :=
                beq_false_of_ne (fun h => hqy (congrArg Prod.snd (Option.some.inj h)).symm)
              have h2 : (qy == q.2) = false := beq_false_of_ne hqy
              simp [h1, h2]
          rw [hfun, xorFin_single]; simp
        · have h1 : (qx == q.1) = false := beq_false_of_ne hqx
          simp only [h1, Bool.false_eq_true, ↓reduceIte]
          have hfun : (fun qy : Fin d => (some q == some (qx, qy)) && readout j (qx, qy)) = (fun _ => false) := by
            funext qy
            have : (some q == some (qx, qy)) = false :=
              beq_false_of_ne (fun h => hqx (congrArg Prod.fst (Option.some.inj h)).symm)
            simp [this]
          rw [hfun, xorFin_false]
      rw [funext hinner_q, xorFin_single]
  -- Now swap `fi` inside `(qx, qy)` and apply `s1_zfaces_column_partition`!
  have hrhs_final :
      xorFin (fun fi : Fin (allZFaces d).length =>
        decide (((allZFaces d)[fi.val]).rx2 = 2 * x0 + 1) &&
        xorFin (fun l : Fin 4 =>
          match s1ZDataNb d ((allZFaces d)[fi.val]) l with
          | some q => readout j q
          | none => false)) =
      xorFin (fun qx : Fin d => xorFin (fun qy : Fin d =>
        (decide (qx.val = x0) || decide (qx.val = x0 + 1)) && readout j (qx, qy))) := by
    have h1 : (fun fi : Fin (allZFaces d).length =>
        decide (((allZFaces d)[fi.val]).rx2 = 2 * x0 + 1) &&
        xorFin (fun l : Fin 4 =>
          match s1ZDataNb d ((allZFaces d)[fi.val]) l with
          | some q => readout j q
          | none => false)) =
      (fun fi : Fin (allZFaces d).length =>
        xorFin (fun qx : Fin d => xorFin (fun qy : Fin d =>
          decide (((allZFaces d)[fi.val]).rx2 = 2 * x0 + 1) &&
          ((List.finRange 4).any (fun l => s1ZDataNb d ((allZFaces d)[fi.val]) l == some (qx, qy))) &&
          readout j (qx, qy)))) := by
      funext fi
      rw [hnb_expand fi, ← xorFin_and_const]
      congr 1; funext qx
      rw [← xorFin_and_const]
      congr 1; funext qy
      exact (Bool.and_assoc _ _ _).symm
    rw [h1, xorFin_comm]
    congr 1; funext qx
    rw [xorFin_comm]
    congr 1; funext qy
    have hcomm : (fun fi : Fin (allZFaces d).length =>
        readout j (qx, qy) && (decide (((allZFaces d)[fi.val]).rx2 = 2 * x0 + 1) &&
          ((List.finRange 4).any (fun l => s1ZDataNb d ((allZFaces d)[fi.val]) l == some (qx, qy))))) =
      (fun fi : Fin (allZFaces d).length =>
        decide (((allZFaces d)[fi.val]).rx2 = 2 * x0 + 1) &&
        ((List.finRange 4).any (fun l => s1ZDataNb d ((allZFaces d)[fi.val]) l == some (qx, qy))) &&
        readout j (qx, qy)) := by
      funext fi; exact Bool.and_comm _ _
    rw [← hcomm, xorFin_and_const, Bool.and_comm]
    congr 1
    -- Convert `xorFin` over `Fin (allZFaces d).length` to `parityBool ((allZFaces d).map ...)`!
    have hfin_list : ∀ (g : ZFaceCoord d → Bool),
        xorFin (fun fi : Fin (allZFaces d).length => g ((allZFaces d)[fi.val])) =
        parityBool ((allZFaces d).map g) := by
      intro g; unfold xorFin; congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    rw [hfin_list (fun f => decide (f.rx2 = 2 * x0 + 1) && (List.finRange 4).any (fun l => s1ZDataNb d f l == some (qx, qy)))]
    exact s1_zfaces_column_partition d hd hodd x0 hx0 (qx, qy)
  rw [hrhs_final]
  -- Finally, `⊕_{qx} (qx = x0 || qx = x0 + 1) ∧ s1ColLogZ j qx = s1ColLogZ j x0 ^^ s1ColLogZ j (x0 + 1)`!
  have hcol_split : ∀ qx : Fin d,
      xorFin (fun qy : Fin d => (decide (qx.val = x0) || decide (qx.val = x0 + 1)) && readout j (qx, qy)) =
      xor (if qx == ⟨x0, by omega⟩ then s1ColLogZ readout j ⟨x0, by omega⟩ else false)
          (if qx == ⟨x0 + 1, hx0⟩ then s1ColLogZ readout j ⟨x0 + 1, hx0⟩ else false) := by
    intro qx
    rw [xorFin_and_const]
    by_cases h1 : qx.val = x0
    · have heq : qx = ⟨x0, by omega⟩ := Fin.ext h1
      rw [heq]
      have hne : (⟨x0, by omega⟩ : Fin d) ≠ ⟨x0 + 1, hx0⟩ := by
        intro h; have hv := congrArg Fin.val h; simp only at hv; omega
      simp [s1ColLogZ, beq_false_of_ne hne]
    · by_cases h2 : qx.val = x0 + 1
      · have heq : qx = ⟨x0 + 1, hx0⟩ := Fin.ext h2
        rw [heq]
        have hne : (⟨x0 + 1, hx0⟩ : Fin d) ≠ ⟨x0, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; simp only at hv; omega
        simp [s1ColLogZ, beq_false_of_ne hne]
      · have hne1 : qx ≠ ⟨x0, by omega⟩ := fun h => h1 (congrArg Fin.val h)
        have hne2 : qx ≠ ⟨x0 + 1, hx0⟩ := fun h => h2 (congrArg Fin.val h)
        simp [h1, h2, beq_false_of_ne hne1, beq_false_of_ne hne2]
  rw [funext hcol_split, xorFin_xor, xorFin_single, xorFin_single]

/-! ## Section 3: Physical S1 Transversal-CNOT Circuit Simulator & Universal Locality Bounds -/

/-- All physical gate/reset/idle/measurement fault locations in the depth-`D`, `r`-round
    encoded McEwen–Bacon–Gidney S1 transversal-CNOT circuit on `m` rotated `[[d², 1, d]]` blocks. -/
inductive S1TCNotLoc (D r m d : Nat) where
  | dataInit    (b : Fin m) (q : Fin d × Fin d)
  | transCNOT   (k : Fin D) (b : Fin m) (q : Fin d × Fin d)
  | zAncReset   (t : Fin (D * r)) (b : Fin m) (fi : Fin (allZFaces d).length)
  | xAncReset   (t : Fin (D * r)) (b : Fin m) (fxi : Fin (allXFaces d).length)
  | zCNOT       (t : Fin (D * r)) (s : Fin 4) (b : Fin m) (fi : Fin (allZFaces d).length)
  | xCNOT       (t : Fin (D * r)) (s : Fin 4) (b : Fin m) (fxi : Fin (allXFaces d).length)
  | dataIdle      (t : Fin (D * r)) (s : Fin 4) (b : Fin m) (q : Fin d × Fin d)
  | zAncMeas      (t : Fin (D * r)) (b : Fin m) (fi : Fin (allZFaces d).length)
  | dataReadout   (b : Fin m) (q : Fin d × Fin d)
  | dataIdleReset (t : Fin (D * r)) (b : Fin m) (q : Fin d × Fin d)
  | dataIdleMeas  (t : Fin (D * r)) (b : Fin m) (q : Fin d × Fin d)
  deriving DecidableEq

/-- Whether data qubit `q` is unoccupied (idle) during S1 CNOT step `s ∈ Fin 4`. -/
def isDataIdleStep (d : Nat) (s : Fin 4) (q : Fin d × Fin d) : Bool :=
  !((allZFaces d).any (fun f => s1ZDataNb d f s == some q) ||
    (allXFaces d).any (fun f => s1XDataNb d f s == some q))

/-- X-injection pair `(x1, x2)` extracted from a Pauli2 fault at a location. -/
abbrev XBit2 := Bool × Bool

def Pauli2.xBits (p : Pauli2) : XBit2 := (p.1.xBit, p.2.xBit)

def xBit2Xor (a b : XBit2) : XBit2 := (xor a.1 b.1, xor a.2 b.2)

/-- One encoded S1 CNOT layer `s ∈ Fin 4` on block `b` at round `t`. -/
def s1CNOTLayer {D r m d : Nat} (xf : S1TCNotLoc D r m d → XBit2)
    (t : Fin (D * r)) (b : Fin m) (s : Fin 4)
    (st : (Fin d × Fin d → Bool) × (Fin (allZFaces d).length → Bool) × (Fin (allXFaces d).length → Bool)) :
    (Fin d × Fin d → Bool) × (Fin (allZFaces d).length → Bool) × (Fin (allXFaces d).length → Bool) :=
  let (dt, za, xa) := st
  let za1 : Fin (allZFaces d).length → Bool := fun fi =>
    let f := (allZFaces d)[fi.val]
    let cnotBit := match s1ZDataNb d f s with | some q => dt q | none => false
    xor (xor (za fi) cnotBit) (xf (.zCNOT t s b fi)).2
  let dt1 : Fin d × Fin d → Bool := fun q =>
    let xCnotBit := xorFin (fun fxi : Fin (allXFaces d).length =>
      if s1XDataNb d ((allXFaces d)[fxi.val]) s == some q then
        xor (xa fxi) (xf (.xCNOT t s b fxi)).2
      else false)
    let zCnotFault := xorFin (fun fi : Fin (allZFaces d).length =>
      if s1ZDataNb d ((allZFaces d)[fi.val]) s == some q then
        (xf (.zCNOT t s b fi)).1
      else false)
    let idleFault := if isDataIdleStep d s q then (xf (.dataIdle t s b q)).1 else false
    xor (xor (xor (dt q) xCnotBit) zCnotFault) idleFault
  let xa1 : Fin (allXFaces d).length → Bool := fun fxi =>
    xor (xa fxi) (xf (.xCNOT t s b fxi)).1
  (dt1, za1, xa1)

/-- One encoded S1 syndrome-extraction round `t` on block `b`, taking initial `data` bits
    and returning `(data_after, meas_z_at_t)`.
    Follows Eqs. (S2)–(S10) of `arXiv:2602.20238`:
    ancilla reset + data idle during reset -> 4 CNOT layers `s = 0, 1, 2, 3` (`s1ZDataNb`, `s1XDataNb`,
    with `dataIdle` only on unoccupied data qubits and `zCNOT`/`xCNOT` covering ancilla idles when
    `s1ZDataNb`/`s1XDataNb = none`) -> Z-measurement + data idle during measurement. -/
def s1RoundStep {D r m d : Nat} (xf : S1TCNotLoc D r m d → XBit2)
    (t : Fin (D * r)) (b : Fin m) (data0 : Fin d × Fin d → Bool) :
    (Fin d × Fin d → Bool) × (Fin (allZFaces d).length → Bool) :=
  let d0 : Fin d × Fin d → Bool := fun q => xor (data0 q) (xf (.dataIdleReset t b q)).1
  let z0 : Fin (allZFaces d).length → Bool := fun fi => (xf (.zAncReset t b fi)).1
  let x0 : Fin (allXFaces d).length → Bool := fun fxi => (xf (.xAncReset t b fxi)).1
  let st1 := s1CNOTLayer xf t b ⟨0, by omega⟩ (d0, z0, x0)
  let st2 := s1CNOTLayer xf t b ⟨1, by omega⟩ st1
  let st3 := s1CNOTLayer xf t b ⟨2, by omega⟩ st2
  let st4 := s1CNOTLayer xf t b ⟨3, by omega⟩ st3
  (fun q => xor (st4.1 q) (xf (.dataIdleMeas t b q)).1,
   fun fi => xor (st4.2.1 fi) (xf (.zAncMeas t b fi)).1)

/-- Apply transversal CNOT matching `M = layers k` on `data` and inject post-gate `transCNOT` faults. -/
def transLayerStep {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf : S1TCNotLoc D r m d → XBit2) (k : Fin D)
    (data : Fin m → Fin d × Fin d → Bool) : Fin m → Fin d × Fin d → Bool :=
  fun b q =>
    let ideal := match (layers k).ctrlOf b with
      | some c => xor (data b q) (data c q)
      | none => data b q
    let fault := match (layers k).ctrlOf b with
      | some c => (xf (.transCNOT k c q)).2
      | none => (xf (.transCNOT k b q)).1
    xor ideal fault

/-- Full forward X-propagator for the depth-`D`, `r`-round encoded S1 transversal-CNOT circuit.
    Returns `(dataAfter t, measZ t)` for each `t : Nat` by recursion on `t`. -/
def s1CircuitState {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf : S1TCNotLoc D r m d → XBit2) :
    Nat → (Fin m → Fin d × Fin d → Bool) × (Nat → Fin m → Fin (allZFaces d).length → Bool)
  | 0 => (fun b q => (xf (.dataInit b q)).1, fun _ _ _ => false)
  | t + 1 =>
    let (dataPrev, measPrev) := s1CircuitState layers xf t
    if ht : t < D * r then
      let dataIn :=
        if hmod : t % r = 0 then
          if hk : t / r < D then transLayerStep layers xf ⟨t / r, hk⟩ dataPrev
          else dataPrev
        else dataPrev
      let dataNext : Fin m → Fin d × Fin d → Bool := fun b =>
        (s1RoundStep xf ⟨t, ht⟩ b (dataIn b)).1
      let measNext : Nat → Fin m → Fin (allZFaces d).length → Bool := fun t' b fi =>
        if t' = t then (s1RoundStep xf ⟨t, ht⟩ b (dataIn b)).2 fi else measPrev t' b fi
      (dataNext, measNext)
    else (dataPrev, measPrev)

/-- Measured Z-ancilla outcomes from `s1CircuitState`. -/
def s1SimMeasZ {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf : S1TCNotLoc D r m d → XBit2) :
    Fin (D * r) → Fin m → Fin (allZFaces d).length → Bool :=
  fun t b fi => (s1CircuitState layers xf (D * r)).2 t.val b fi

/-- Final transversal Z-basis data readout from `s1CircuitState`. -/
def s1SimReadout {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf : S1TCNotLoc D r m d → XBit2) :
    Fin m → Fin d × Fin d → Bool :=
  fun b q => xor ((s1CircuitState layers xf (D * r)).1 b q) (xf (.dataReadout b q)).1

/-- Detector output of the encoded S1 transversal-CNOT circuit on X-fault assignment `xf`. -/
def s1SimDet {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf : S1TCNotLoc D r m d → XBit2) :
    Fin (D * r + 1) → Fin m → Fin (allZFaces d).length → Bool :=
  s1Detector layers (s1SimMeasZ layers xf) (s1SimReadout layers xf)

/-- Logical Z observable on column `x0` of block `j` for X-fault assignment `xf`. -/
def s1SimLogZ {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf : S1TCNotLoc D r m d → XBit2) (j : Fin m) (x0 : Fin d) : Bool :=
  s1ColLogZ (s1SimReadout layers xf) j x0

/-- Zero X-fault assignment. -/
def zeroXF {D r m d : Nat} : S1TCNotLoc D r m d → XBit2 := fun _ => (false, false)

/-- Pointwise XOR of two X-fault assignments. -/
def xorXF {D r m d : Nat} (xf1 xf2 : S1TCNotLoc D r m d → XBit2) : S1TCNotLoc D r m d → XBit2 :=
  fun loc => xBit2Xor (xf1 loc) (xf2 loc)

theorem xor_four_comm (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem s1CNOTLayer_xor {D r m d : Nat} (xf1 xf2 : S1TCNotLoc D r m d → XBit2)
    (t : Fin (D * r)) (b : Fin m) (s : Fin 4)
    (st1 st2 : (Fin d × Fin d → Bool) × (Fin (allZFaces d).length → Bool) × (Fin (allXFaces d).length → Bool)) :
    s1CNOTLayer (xorXF xf1 xf2) t b s
      (fun q => xor (st1.1 q) (st2.1 q), fun fi => xor (st1.2.1 fi) (st2.2.1 fi), fun fxi => xor (st1.2.2 fxi) (st2.2.2 fxi)) =
    (fun q => xor ((s1CNOTLayer xf1 t b s st1).1 q) ((s1CNOTLayer xf2 t b s st2).1 q),
     fun fi => xor ((s1CNOTLayer xf1 t b s st1).2.1 fi) ((s1CNOTLayer xf2 t b s st2).2.1 fi),
     fun fxi => xor ((s1CNOTLayer xf1 t b s st1).2.2 fxi) ((s1CNOTLayer xf2 t b s st2).2.2 fxi)) := by
  rcases st1 with ⟨dt1, za1, xa1⟩
  rcases st2 with ⟨dt2, za2, xa2⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext q
    have hx : xorFin (fun fxi : Fin (allXFaces d).length =>
        if s1XDataNb d ((allXFaces d)[fxi.val]) s == some q then
          xor (xor (xa1 fxi) (xa2 fxi)) (xor (xf1 (.xCNOT t s b fxi)).2 (xf2 (.xCNOT t s b fxi)).2)
        else false) =
      xor (xorFin (fun fxi : Fin (allXFaces d).length =>
            if s1XDataNb d ((allXFaces d)[fxi.val]) s == some q then xor (xa1 fxi) (xf1 (.xCNOT t s b fxi)).2 else false))
          (xorFin (fun fxi : Fin (allXFaces d).length =>
            if s1XDataNb d ((allXFaces d)[fxi.val]) s == some q then xor (xa2 fxi) (xf2 (.xCNOT t s b fxi)).2 else false)) := by
      rw [← xorFin_xor]; congr 1; funext fxi
      split
      · exact xor_four_comm _ _ _ _
      · rfl
    have hz : xorFin (fun fi : Fin (allZFaces d).length =>
        if s1ZDataNb d ((allZFaces d)[fi.val]) s == some q then
          xor (xf1 (.zCNOT t s b fi)).1 (xf2 (.zCNOT t s b fi)).1
        else false) =
      xor (xorFin (fun fi : Fin (allZFaces d).length =>
            if s1ZDataNb d ((allZFaces d)[fi.val]) s == some q then (xf1 (.zCNOT t s b fi)).1 else false))
          (xorFin (fun fi : Fin (allZFaces d).length =>
            if s1ZDataNb d ((allZFaces d)[fi.val]) s == some q then (xf2 (.zCNOT t s b fi)).1 else false)) := by
      rw [← xorFin_xor]; congr 1; funext fi
      split <;> rfl
    dsimp only [s1CNOTLayer, xorXF, xBit2Xor]
    rw [hx, hz]
    generalize dt1 q = a1; generalize dt2 q = a2
    generalize xorFin (fun fxi : Fin (allXFaces d).length => if s1XDataNb d ((allXFaces d)[fxi.val]) s == some q then xor (xa1 fxi) (xf1 (.xCNOT t s b fxi)).2 else false) = b1
    generalize xorFin (fun fxi : Fin (allXFaces d).length => if s1XDataNb d ((allXFaces d)[fxi.val]) s == some q then xor (xa2 fxi) (xf2 (.xCNOT t s b fxi)).2 else false) = b2
    generalize xorFin (fun fi : Fin (allZFaces d).length => if s1ZDataNb d ((allZFaces d)[fi.val]) s == some q then (xf1 (.zCNOT t s b fi)).1 else false) = c1
    generalize xorFin (fun fi : Fin (allZFaces d).length => if s1ZDataNb d ((allZFaces d)[fi.val]) s == some q then (xf2 (.zCNOT t s b fi)).1 else false) = c2
    cases isDataIdleStep d s q <;>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;>
      cases (xf1 (.dataIdle t s b q)).1 <;> cases (xf2 (.dataIdle t s b q)).1 <;> rfl
  · funext fi
    dsimp only [s1CNOTLayer, xorXF, xBit2Xor]
    cases s1ZDataNb d ((allZFaces d)[fi.val]) s with
    | none =>
      dsimp only
      cases za1 fi <;> cases za2 fi <;> cases (xf1 (.zCNOT t s b fi)).2 <;> cases (xf2 (.zCNOT t s b fi)).2 <;> rfl
    | some q =>
      dsimp only
      cases za1 fi <;> cases za2 fi <;> cases dt1 q <;> cases dt2 q <;>
        cases (xf1 (.zCNOT t s b fi)).2 <;> cases (xf2 (.zCNOT t s b fi)).2 <;> rfl
  · funext fxi
    dsimp only [s1CNOTLayer, xorXF, xBit2Xor]
    exact xor_four_comm _ _ _ _

theorem s1RoundStep_xor {D r m d : Nat} (xf1 xf2 : S1TCNotLoc D r m d → XBit2)
    (t : Fin (D * r)) (b : Fin m) (d1 d2 : Fin d × Fin d → Bool) :
    (s1RoundStep (xorXF xf1 xf2) t b (fun q => xor (d1 q) (d2 q))).1 =
      (fun q => xor ((s1RoundStep xf1 t b d1).1 q) ((s1RoundStep xf2 t b d2).1 q)) ∧
    (s1RoundStep (xorXF xf1 xf2) t b (fun q => xor (d1 q) (d2 q))).2 =
      (fun fi => xor ((s1RoundStep xf1 t b d1).2 fi) ((s1RoundStep xf2 t b d2).2 fi)) := by
  dsimp only [s1RoundStep, xorXF, xBit2Xor]
  have hd0 : (fun q => xor (xor (d1 q) (d2 q)) (xor (xf1 (.dataIdleReset t b q)).1 (xf2 (.dataIdleReset t b q)).1)) =
      (fun q => xor (xor (d1 q) (xf1 (.dataIdleReset t b q)).1) (xor (d2 q) (xf2 (.dataIdleReset t b q)).1)) := by
    funext q; exact xor_four_comm _ _ _ _
  rw [hd0]
  have h1 := s1CNOTLayer_xor xf1 xf2 t b ⟨0, by omega⟩
    (fun q => xor (d1 q) (xf1 (.dataIdleReset t b q)).1, fun fi => (xf1 (.zAncReset t b fi)).1, fun fxi => (xf1 (.xAncReset t b fxi)).1)
    (fun q => xor (d2 q) (xf2 (.dataIdleReset t b q)).1, fun fi => (xf2 (.zAncReset t b fi)).1, fun fxi => (xf2 (.xAncReset t b fxi)).1)
  rw [h1, s1CNOTLayer_xor, s1CNOTLayer_xor, s1CNOTLayer_xor]
  constructor
  · funext q; exact xor_four_comm _ _ _ _
  · funext fi; exact xor_four_comm _ _ _ _

theorem transLayerStep_xor {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf1 xf2 : S1TCNotLoc D r m d → XBit2) (k : Fin D)
    (d1 d2 : Fin m → Fin d × Fin d → Bool) :
    transLayerStep layers (xorXF xf1 xf2) k (fun b q => xor (d1 b q) (d2 b q)) =
    fun b q => xor (transLayerStep layers xf1 k d1 b q) (transLayerStep layers xf2 k d2 b q) := by
  funext b q
  simp only [transLayerStep, xorXF, xBit2Xor]
  cases (layers k).ctrlOf b with
  | none =>
    dsimp only
    cases d1 b q <;> cases d2 b q <;> cases (xf1 (.transCNOT k b q)).1 <;> cases (xf2 (.transCNOT k b q)).1 <;> rfl
  | some c =>
    dsimp only
    cases d1 b q <;> cases d2 b q <;> cases d1 c q <;> cases d2 c q <;>
      cases (xf1 (.transCNOT k c q)).2 <;> cases (xf2 (.transCNOT k c q)).2 <;> rfl

theorem s1CircuitState_xor {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf1 xf2 : S1TCNotLoc D r m d → XBit2) : ∀ t : Nat,
    (s1CircuitState layers (xorXF xf1 xf2) t).1 =
      (fun b q => xor ((s1CircuitState layers xf1 t).1 b q) ((s1CircuitState layers xf2 t).1 b q)) ∧
    (s1CircuitState layers (xorXF xf1 xf2) t).2 =
      (fun t' b fi => xor ((s1CircuitState layers xf1 t).2 t' b fi) ((s1CircuitState layers xf2 t).2 t' b fi)) := by
  intro t
  induction t with
  | zero =>
    constructor
    · funext b q; rfl
    · funext t' b fi; rfl
  | succ t ih =>
    rcases ih with ⟨ih1, ih2⟩
    dsimp only [s1CircuitState]
    split
    · rename_i ht
      have hdin : (if hmod : t % r = 0 then if hk : t / r < D then transLayerStep layers (xorXF xf1 xf2) ⟨t / r, hk⟩ (s1CircuitState layers (xorXF xf1 xf2) t).1 else (s1CircuitState layers (xorXF xf1 xf2) t).1 else (s1CircuitState layers (xorXF xf1 xf2) t).1) =
          (fun b q => xor
            ((if hmod : t % r = 0 then if hk : t / r < D then transLayerStep layers xf1 ⟨t / r, hk⟩ (s1CircuitState layers xf1 t).1 else (s1CircuitState layers xf1 t).1 else (s1CircuitState layers xf1 t).1) b q)
            ((if hmod : t % r = 0 then if hk : t / r < D then transLayerStep layers xf2 ⟨t / r, hk⟩ (s1CircuitState layers xf2 t).1 else (s1CircuitState layers xf2 t).1 else (s1CircuitState layers xf2 t).1) b q)) := by
        rw [ih1]
        by_cases hmod : t % r = 0
        · by_cases hk : t / r < D
          · simp only [hmod, hk, ↓reduceDIte]
            exact transLayerStep_xor layers xf1 xf2 ⟨t / r, hk⟩ _ _
          · simp only [hmod, hk, ↓reduceDIte]
        · simp only [hmod, ↓reduceDIte]
      constructor
      · funext b
        have hstep := s1RoundStep_xor xf1 xf2 ⟨t, ht⟩ b
          ((if hmod : t % r = 0 then if hk : t / r < D then transLayerStep layers xf1 ⟨t / r, hk⟩ (s1CircuitState layers xf1 t).1 else (s1CircuitState layers xf1 t).1 else (s1CircuitState layers xf1 t).1) b)
          ((if hmod : t % r = 0 then if hk : t / r < D then transLayerStep layers xf2 ⟨t / r, hk⟩ (s1CircuitState layers xf2 t).1 else (s1CircuitState layers xf2 t).1 else (s1CircuitState layers xf2 t).1) b)
        rw [hdin]; exact hstep.1
      · funext t' b fi
        by_cases hteq : t' = t
        · simp only [hteq, ↓reduceIte]
          have hstep := s1RoundStep_xor xf1 xf2 ⟨t, ht⟩ b
            ((if hmod : t % r = 0 then if hk : t / r < D then transLayerStep layers xf1 ⟨t / r, hk⟩ (s1CircuitState layers xf1 t).1 else (s1CircuitState layers xf1 t).1 else (s1CircuitState layers xf1 t).1) b)
            ((if hmod : t % r = 0 then if hk : t / r < D then transLayerStep layers xf2 ⟨t / r, hk⟩ (s1CircuitState layers xf2 t).1 else (s1CircuitState layers xf2 t).1 else (s1CircuitState layers xf2 t).1) b)
          rw [hdin, hstep.2]
        · simp only [hteq, ↓reduceIte, ih2]
    · exact ⟨ih1, ih2⟩

theorem s1SimDet_xor {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf1 xf2 : S1TCNotLoc D r m d → XBit2) (t : Fin (D * r + 1)) (b : Fin m) (fi : Fin (allZFaces d).length) :
    s1SimDet layers (xorXF xf1 xf2) t b fi =
    xor (s1SimDet layers xf1 t b fi) (s1SimDet layers xf2 t b fi) := by
  have hst := s1CircuitState_xor layers xf1 xf2 (D * r)
  have hm : ∀ (t0 : Fin (D * r)) (b0 : Fin m),
      s1SimMeasZ layers (xorXF xf1 xf2) t0 b0 fi =
      xor (s1SimMeasZ layers xf1 t0 b0 fi) (s1SimMeasZ layers xf2 t0 b0 fi) := by
    intro t0 b0; unfold s1SimMeasZ; rw [hst.2]
  have hr : ∀ (b0 : Fin m) (q0 : Fin d × Fin d),
      s1SimReadout layers (xorXF xf1 xf2) b0 q0 =
      xor (s1SimReadout layers xf1 b0 q0) (s1SimReadout layers xf2 b0 q0) := by
    intro b0 q0; unfold s1SimReadout; rw [hst.1]; simp only [xorXF, xBit2Xor]
    cases (s1CircuitState layers xf1 (D * r)).1 b0 q0 <;> cases (s1CircuitState layers xf2 (D * r)).1 b0 q0 <;>
      cases (xf1 (.dataReadout b0 q0)).1 <;> cases (xf2 (.dataReadout b0 q0)).1 <;> rfl
  dsimp only [s1SimDet, s1Detector]
  by_cases ht : t.val < D * r
  · simp only [ht, ↓reduceDIte]
    by_cases h0 : t.val = 0
    · simp only [h0, ↓reduceDIte]; exact hm _ b
    · simp only [h0, ↓reduceDIte]
      by_cases hmod : t.val % r = 0
      · simp only [hmod, ↓reduceDIte]
        by_cases hk : t.val / r < D
        · simp only [hk, ↓reduceDIte]
          rw [hm, hm]
          cases (layers ⟨t.val / r, hk⟩).ctrlOf b with
          | none =>
            dsimp only
            rw [Bool.xor_false, Bool.xor_false, Bool.xor_false]
            exact xor_four_comm _ _ _ _
          | some c =>
            dsimp only
            rw [hm]
            generalize s1SimMeasZ layers xf1 ⟨t.val, ht⟩ b fi = a1
            generalize s1SimMeasZ layers xf2 ⟨t.val, ht⟩ b fi = a2
            generalize s1SimMeasZ layers xf1 ⟨t.val - 1, by omega⟩ b fi = b1
            generalize s1SimMeasZ layers xf2 ⟨t.val - 1, by omega⟩ b fi = b2
            generalize s1SimMeasZ layers xf1 ⟨t.val - 1, by omega⟩ c fi = c1
            generalize s1SimMeasZ layers xf2 ⟨t.val - 1, by omega⟩ c fi = c2
            cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
        · simp only [hk, ↓reduceDIte]
          rw [hm, hm]; exact xor_four_comm _ _ _ _
      · simp only [hmod, ↓reduceDIte]
        rw [hm, hm]; exact xor_four_comm _ _ _ _
  · simp only [ht, ↓reduceDIte]
    have hrd : xorFin (fun l : Fin 4 => match s1ZDataNb d ((allZFaces d)[fi.val]) l with | some q => s1SimReadout layers (xorXF xf1 xf2) b q | none => false) =
        xor (xorFin (fun l : Fin 4 => match s1ZDataNb d ((allZFaces d)[fi.val]) l with | some q => s1SimReadout layers xf1 b q | none => false))
            (xorFin (fun l : Fin 4 => match s1ZDataNb d ((allZFaces d)[fi.val]) l with | some q => s1SimReadout layers xf2 b q | none => false)) := by
      rw [← xorFin_xor]; congr 1; funext l
      cases s1ZDataNb d ((allZFaces d)[fi.val]) l with
      | none => rfl
      | some q => exact hr b q
    by_cases hDr : 0 < D * r
    · simp only [hDr, ↓reduceDIte]
      rw [hrd, hm]; exact xor_four_comm _ _ _ _
    · simp only [hDr, ↓reduceDIte]; exact hrd

theorem s1SimLogZ_xor {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf1 xf2 : S1TCNotLoc D r m d → XBit2) (j : Fin m) (x0 : Fin d) :
    s1SimLogZ layers (xorXF xf1 xf2) j x0 =
    xor (s1SimLogZ layers xf1 j x0) (s1SimLogZ layers xf2 j x0) := by
  have hst := s1CircuitState_xor layers xf1 xf2 (D * r)
  unfold s1SimLogZ s1ColLogZ
  rw [← xorFin_xor]; congr 1; funext y
  unfold s1SimReadout; rw [hst.1]; simp only [xorXF, xBit2Xor]
  cases (s1CircuitState layers xf1 (D * r)).1 j (x0, y) <;> cases (s1CircuitState layers xf2 (D * r)).1 j (x0, y) <;>
    cases (xf1 (.dataReadout j (x0, y))).1 <;> cases (xf2 (.dataReadout j (x0, y))).1 <;> rfl

theorem s1SimDet_zero {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (t : Fin (D * r + 1)) (b : Fin m) (fi : Fin (allZFaces d).length) :
    s1SimDet layers zeroXF t b fi = false := by
  have h := s1SimDet_xor layers zeroXF zeroXF t b fi
  have hz : xorXF (D := D) (r := r) (m := m) (d := d) zeroXF zeroXF = zeroXF := by
    funext loc; rfl
  rw [hz] at h
  cases hx : s1SimDet layers zeroXF t b fi
  · rfl
  · rw [hx] at h; cases h

theorem s1SimLogZ_zero {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (j : Fin m) (x0 : Fin d) :
    s1SimLogZ layers (zeroXF (D := D) (r := r) (m := m) (d := d)) j x0 = false := by
  have h := s1SimLogZ_xor (r := r) layers zeroXF zeroXF j x0
  have hz : xorXF (D := D) (r := r) (m := m) (d := d) zeroXF zeroXF = zeroXF := by
    funext loc; rfl
  rw [hz] at h
  cases hx : s1SimLogZ layers (zeroXF (D := D) (r := r) (m := m) (d := d)) j x0
  · rfl
  · rw [hx] at h; cases h

/-! ## Section 3b: Single-Location Support Bounds (Time, Block, Spatial Box) -/

/-- Single-location X-fault assignment. -/
def singleXF {D r m d : Nat} (loc : S1TCNotLoc D r m d) (pat : XBit2) :
    S1TCNotLoc D r m d → XBit2 :=
  fun l => if l == loc then pat else (false, false)

/-- Round index `t0 ∈ [0, D*r]` associated with each physical fault location. -/
def locRound {D r m d : Nat} : S1TCNotLoc D r m d → Nat
  | .dataInit _ _        => 0
  | .transCNOT k _ _     => k.val * r
  | .zAncReset t _ _     => t.val
  | .xAncReset t _ _     => t.val
  | .zCNOT t _ _ _       => t.val
  | .xCNOT t _ _ _       => t.val
  | .dataIdle t _ _ _    => t.val
  | .zAncMeas t _ _      => t.val
  | .dataReadout _ _     => D * r
  | .dataIdleReset t _ _ => t.val
  | .dataIdleMeas t _ _  => t.val

/-- Primary block index `b0 : Fin m` associated with each physical fault location. -/
def locBlock {D r m d : Nat} : S1TCNotLoc D r m d → Fin m
  | .dataInit b _        => b
  | .transCNOT _ b _     => b
  | .zAncReset _ b _     => b
  | .xAncReset _ b _     => b
  | .zCNOT _ _ b _       => b
  | .xCNOT _ _ b _       => b
  | .dataIdle _ _ b _    => b
  | .zAncMeas _ b _      => b
  | .dataReadout b _     => b
  | .dataIdleReset _ b _ => b
  | .dataIdleMeas _ b _  => b

/-- Spatial box origin `xMin` associated with each physical fault location. -/
def locXMin {D r m d : Nat} : S1TCNotLoc D r m d → Nat
  | .dataInit _ q        => q.1.val
  | .transCNOT _ _ q     => q.1.val
  | .zAncReset _ _ fi    => (((allZFaces d)[fi.val]).rx2 - 1) / 2
  | .xAncReset _ _ fxi   => if 2 ≤ ((allXFaces d)[fxi.val]).rx2s then (((allXFaces d)[fxi.val]).rx2s - 2) / 2 else 0
  | .zCNOT _ _ _ fi      => (((allZFaces d)[fi.val]).rx2 - 1) / 2
  | .xCNOT _ _ _ fxi     => if 2 ≤ ((allXFaces d)[fxi.val]).rx2s then (((allXFaces d)[fxi.val]).rx2s - 2) / 2 else 0
  | .dataIdle _ _ _ q    => q.1.val
  | .zAncMeas _ _ fi     => (((allZFaces d)[fi.val]).rx2 - 1) / 2
  | .dataReadout _ q     => q.1.val
  | .dataIdleReset _ _ q => q.1.val
  | .dataIdleMeas _ _ q  => q.1.val

/-- Spatial box origin `yMin` associated with each physical fault location. -/
def locYMin {D r m d : Nat} : S1TCNotLoc D r m d → Nat
  | .dataInit _ q        => q.2.val
  | .transCNOT _ _ q     => q.2.val
  | .zAncReset _ _ fi    => if 2 ≤ ((allZFaces d)[fi.val]).ry2s then (((allZFaces d)[fi.val]).ry2s - 2) / 2 else 0
  | .xAncReset _ _ fxi   => if 2 ≤ ((allXFaces d)[fxi.val]).ry2s then (((allXFaces d)[fxi.val]).ry2s - 2) / 2 else 0
  | .zCNOT _ _ _ fi      => if 2 ≤ ((allZFaces d)[fi.val]).ry2s then (((allZFaces d)[fi.val]).ry2s - 2) / 2 else 0
  | .xCNOT _ _ _ fxi     => if 2 ≤ ((allXFaces d)[fxi.val]).ry2s then (((allXFaces d)[fxi.val]).ry2s - 2) / 2 else 0
  | .dataIdle _ _ _ q    => q.2.val
  | .zAncMeas _ _ fi     => if 2 ≤ ((allZFaces d)[fi.val]).ry2s then (((allZFaces d)[fi.val]).ry2s - 2) / 2 else 0
  | .dataReadout _ q     => q.2.val
  | .dataIdleReset _ _ q => q.2.val
  | .dataIdleMeas _ _ q  => q.2.val

/-- Predicate: `xf` has no S1 faults during round `t` on block `b`. -/
def noS1FaultsAt {D r m d : Nat} (xf : S1TCNotLoc D r m d → XBit2) (t : Fin (D * r)) (b : Fin m) : Prop :=
  (∀ fi, xf (.zAncReset t b fi) = (false, false)) ∧
  (∀ fxi, xf (.xAncReset t b fxi) = (false, false)) ∧
  (∀ s fi, xf (.zCNOT t s b fi) = (false, false)) ∧
  (∀ s fxi, xf (.xCNOT t s b fxi) = (false, false)) ∧
  (∀ s q, xf (.dataIdle t s b q) = (false, false)) ∧
  (∀ fi, xf (.zAncMeas t b fi) = (false, false)) ∧
  (∀ q, xf (.dataIdleReset t b q) = (false, false)) ∧
  (∀ q, xf (.dataIdleMeas t b q) = (false, false))

/-- Ideal Z-stabilizer parity of `data0` on Z-face `fi`. -/
def zStabOf {d : Nat} (data0 : Fin d × Fin d → Bool) (fi : Fin (allZFaces d).length) : Bool :=
  xorFin (fun l : Fin 4 =>
    match s1ZDataNb d ((allZFaces d)[fi.val]) l with
    | some q => data0 q
    | none => false)

theorem s1RoundStep_noiseless {D r m d : Nat} (xf : S1TCNotLoc D r m d → XBit2)
    (t : Fin (D * r)) (b : Fin m) (data0 : Fin d × Fin d → Bool)
    (hno : noS1FaultsAt xf t b) :
    (s1RoundStep xf t b data0).1 = data0 ∧
    (s1RoundStep xf t b data0).2 = zStabOf data0 := by
  rcases hno with ⟨hzr, hxr, hzc, hxc, hid, hzm, hidr, hidm⟩
  have hlayer : ∀ (s : Fin 4) (za : Fin (allZFaces d).length → Bool),
      s1CNOTLayer xf t b s (data0, za, fun _ => false) =
      (data0,
       fun fi => xor (za fi) (match s1ZDataNb d ((allZFaces d)[fi.val]) s with | some q => data0 q | none => false),
       fun _ => false) := by
    intro s za
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext q
      dsimp only [s1CNOTLayer]
      have hx0 : xorFin (fun fxi : Fin (allXFaces d).length =>
          if s1XDataNb d ((allXFaces d)[fxi.val]) s == some q then xor false (xf (.xCNOT t s b fxi)).2 else false) = false := by
        have : (fun fxi : Fin (allXFaces d).length =>
            if s1XDataNb d ((allXFaces d)[fxi.val]) s == some q then xor false (xf (.xCNOT t s b fxi)).2 else false) = (fun _ => false) := by
          funext fxi; rw [hxc s fxi]; split <;> rfl
        rw [this]; exact xorFin_false
      have hz0 : xorFin (fun fi : Fin (allZFaces d).length =>
          if s1ZDataNb d ((allZFaces d)[fi.val]) s == some q then (xf (.zCNOT t s b fi)).1 else false) = false := by
        have : (fun fi : Fin (allZFaces d).length =>
            if s1ZDataNb d ((allZFaces d)[fi.val]) s == some q then (xf (.zCNOT t s b fi)).1 else false) = (fun _ => false) := by
          funext fi; rw [hzc s fi]; split <;> rfl
        rw [this]; exact xorFin_false
      rw [hx0, hz0, hid s q]
      simp
    · funext fi; dsimp only [s1CNOTLayer]; rw [hzc s fi]; simp
    · funext fxi; dsimp only [s1CNOTLayer]; rw [hxc s fxi]; rfl
  dsimp only [s1RoundStep]
  have hd0' : (fun q => xor (data0 q) (xf (.dataIdleReset t b q)).1) = data0 := by
    funext q; rw [hidr q]; simp
  have hzr' : (fun fi => (xf (.zAncReset t b fi)).1) = (fun _ => false) := by funext fi; rw [hzr fi]
  have hxr' : (fun fxi => (xf (.xAncReset t b fxi)).1) = (fun _ => false) := by funext fxi; rw [hxr fxi]
  rw [hd0', hzr', hxr']
  rw [hlayer ⟨0, by omega⟩, hlayer ⟨1, by omega⟩, hlayer ⟨2, by omega⟩, hlayer ⟨3, by omega⟩]
  constructor
  · funext q; dsimp only; rw [hidm q]; simp
  · funext fi
    dsimp only
    rw [hzm fi, Bool.xor_false, Bool.false_xor]
    unfold zStabOf xorFin
    have h4 : List.finRange 4 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := rfl
    rw [h4]
    simp only [List.map_cons, List.map_nil, parityBool_cons]
    have hnil : parityBool [] = false := rfl
    rw [hnil, Bool.xor_false]
    generalize (match s1ZDataNb d (allZFaces d)[↑fi] ⟨0, by omega⟩ with | some q => data0 q | none => false) = a0
    generalize (match s1ZDataNb d (allZFaces d)[↑fi] ⟨1, by omega⟩ with | some q => data0 q | none => false) = a1
    generalize (match s1ZDataNb d (allZFaces d)[↑fi] ⟨2, by omega⟩ with | some q => data0 q | none => false) = a2
    generalize (match s1ZDataNb d (allZFaces d)[↑fi] ⟨3, by omega⟩ with | some q => data0 q | none => false) = a3
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl

theorem s1CircuitState_meas_eq {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf : S1TCNotLoc D r m d → XBit2) (t : Nat) :
    ∀ T : Nat, t + 1 ≤ T →
      (s1CircuitState layers xf T).2 t = (s1CircuitState layers xf (t + 1)).2 t := by
  intro T hT
  induction T with
  | zero => omega
  | succ T' ih =>
    by_cases hEq : T' = t
    · subst hEq; rfl
    · have hle : t + 1 ≤ T' := by omega
      dsimp only [s1CircuitState]
      split
      · funext b fi
        have hne : t ≠ T' := fun h => hEq h.symm
        simp only [hne, ↓reduceIte]
        exact congrFun (congrFun (ih hle) b) fi
      · exact ih hle

theorem s1CircuitState_meas_of_lt {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf : S1TCNotLoc D r m d → XBit2) (t : Nat) :
    ∀ T : Nat, T ≤ t → (s1CircuitState layers xf T).2 t = fun _ _ => false := by
  intro T hT
  induction T with
  | zero => rfl
  | succ T' ih =>
    dsimp only [s1CircuitState]
    split
    · funext b fi
      have hne : t ≠ T' := by omega
      simp only [hne, ↓reduceIte]
      exact congrFun (congrFun (ih (by omega)) b) fi
    · exact ih (by omega)

theorem s1CircuitState_zero_before {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (xf : S1TCNotLoc D r m d → XBit2) (t0 : Nat)
    (hinit : ∀ b q, xf (.dataInit b q) = (false, false))
    (htrans : ∀ k b q, k.val * r < t0 → xf (.transCNOT k b q) = (false, false))
    (hs1 : ∀ t : Fin (D * r), t.val < t0 → ∀ b, noS1FaultsAt xf t b) :
    ∀ t ≤ t0,
      (s1CircuitState layers xf t).1 = (fun _ _ => false) ∧
      (∀ t' < t, (s1CircuitState layers xf t).2 t' = fun _ _ => false) := by
  intro t ht
  induction t with
  | zero =>
    constructor
    · funext b q; dsimp only [s1CircuitState]; rw [hinit b q]
    · intro t' ht'; omega
  | succ t' ih =>
    have ht'_lt : t' < t0 := by omega
    rcases ih (by omega) with ⟨ih1, ih2⟩
    dsimp only [s1CircuitState]
    split
    · rename_i hlt
      have hdin : (if hmod : t' % r = 0 then if hk : t' / r < D then transLayerStep layers xf ⟨t' / r, hk⟩ (s1CircuitState layers xf t').1 else (s1CircuitState layers xf t').1 else (s1CircuitState layers xf t').1) = (fun _ _ => false) := by
        rw [ih1]
        by_cases hmod : t' % r = 0
        · by_cases hk : t' / r < D
          · simp only [hmod, hk, ↓reduceDIte]
            funext b q; dsimp only [transLayerStep]
            have hkr : (t' / r) * r = t' := by
              have := Nat.div_add_mod t' r; rw [hmod] at this; rw [Nat.mul_comm]; omega
            have hkr_lt : (⟨t' / r, hk⟩ : Fin D).val * r < t0 := by simp only; omega
            cases (layers ⟨t' / r, hk⟩).ctrlOf b with
            | none => dsimp only; rw [htrans ⟨t' / r, hk⟩ b q hkr_lt]; rfl
            | some c => dsimp only; rw [htrans ⟨t' / r, hk⟩ c q hkr_lt]; rfl
          · simp only [hmod, hk, ↓reduceDIte]
        · simp only [hmod, ↓reduceDIte]
      have hstep : ∀ b, s1RoundStep xf ⟨t', hlt⟩ b (fun _ => false) = (fun _ => false, fun _ => false) := by
        intro b
        have hn := s1RoundStep_noiseless xf ⟨t', hlt⟩ b (fun _ => false) (hs1 ⟨t', hlt⟩ ht'_lt b)
        refine Prod.ext hn.1 ?_
        rw [hn.2]; funext fi; unfold zStabOf; dsimp only
        have hzero : (fun l : Fin 4 => match s1ZDataNb d (allZFaces d)[fi.val] l with | some _ => false | none => false) = (fun _ => false) := by
          funext l; cases s1ZDataNb d (allZFaces d)[fi.val] l <;> rfl
        rw [hzero]; exact xorFin_false
      constructor
      · funext b q; dsimp only; rw [hdin, hstep b]
      · intro t'' ht''
        by_cases heq : t'' = t'
        · subst heq; funext b fi; dsimp only; simp only [↓reduceIte]; rw [hdin, hstep b]
        · funext b fi; dsimp only; simp only [heq, ↓reduceIte]
          exact congrFun (congrFun (ih2 t'' (by omega)) b) fi
    · refine ⟨ih1, fun t'' ht'' => ?_⟩
      by_cases hlt' : t'' < t'
      · exact ih2 t'' hlt'
      · exact s1CircuitState_meas_of_lt layers xf t'' t' (by omega)

/-- If `loc` has `locRound loc = t0`, then for `xf = singleXF loc pat`, `s1SimDet` is `false`
    at all times `t` with `t.val ≠ t0 ∧ t.val ≠ t0 + 1`! -/
theorem single_det_time {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m)
    (loc : S1TCNotLoc D r m d) (pat : XBit2)
    (t : Fin (D * r + 1)) (b : Fin m) (fi : Fin (allZFaces d).length)
    (hdet : s1SimDet layers (singleXF loc pat) t b fi = true) :
    t.val = locRound loc ∨ t.val = locRound loc + 1 := by
  let xf := singleXF loc pat
  change s1SimDet layers xf t b fi = true at hdet
  have ht_bound : t.val < D * r + 1 := t.isLt
  have hno_s1 : ∀ (t1 : Fin (D * r)) (b1 : Fin m), t1.val ≠ locRound loc → noS1FaultsAt xf t1 b1 := by
    intro t1 b1 hne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro fi'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; exact hne rfl)]; rfl
    · intro fxi'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; exact hne rfl)]; rfl
    · intro s fi'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; exact hne rfl)]; rfl
    · intro s fxi'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; exact hne rfl)]; rfl
    · intro s q'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; exact hne rfl)]; rfl
    · intro fi'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; exact hne rfl)]; rfl
    · intro q'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; exact hne rfl)]; rfl
    · intro q'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; exact hne rfl)]; rfl
  have hno_trans : ∀ (k : Fin D) (b1 : Fin m) (q1 : Fin d × Fin d),
      k.val * r ≠ locRound loc → xf (.transCNOT k b1 q1) = (false, false) := by
    intro k b1 q1 hne
    dsimp only [xf, singleXF]
    have hloc_ne : S1TCNotLoc.transCNOT k b1 q1 ≠ loc := by intro heq; subst heq; exact hne rfl
    simp [beq_false_of_ne hloc_ne]
  have hno_init : locRound loc ≠ 0 → ∀ b1 q1, xf (.dataInit b1 q1) = (false, false) := by
    intro hne b1 q1
    dsimp only [xf, singleXF]
    have hloc_ne : S1TCNotLoc.dataInit b1 q1 ≠ loc := by intro heq; subst heq; exact hne rfl
    simp [beq_false_of_ne hloc_ne]
  have hno_readout : locRound loc ≠ D * r → ∀ b1 q1, xf (.dataReadout b1 q1) = (false, false) := by
    intro hne b1 q1
    dsimp only [xf, singleXF]
    have hloc_ne : S1TCNotLoc.dataReadout b1 q1 ≠ loc := by intro heq; subst heq; exact hne rfl
    simp [beq_false_of_ne hloc_ne]
  by_cases hlt : t.val < locRound loc
  · exfalso
    have hz := s1CircuitState_zero_before layers xf (locRound loc)
      (hno_init (by omega))
      (fun k b1 q1 hk => hno_trans k b1 q1 (by omega))
      (fun t1 ht1 b1 => hno_s1 t1 b1 (by omega))
    have hm_zero : ∀ t1 : Fin (D * r), t1.val < locRound loc → ∀ b1, s1SimMeasZ layers xf t1 b1 fi = false := by
      intro t1 ht1 b1
      unfold s1SimMeasZ
      rw [s1CircuitState_meas_eq layers xf t1.val (D * r) (by omega)]
      exact congrFun (congrFun ((hz (t1.val + 1) (by omega)).2 t1.val (by omega)) b1) fi
    have ht_lt : t.val < D * r := by
      cases loc <;> simp only [locRound] at hlt
      · omega
      · rename_i k _ _
        have : k.val + 1 ≤ D := k.isLt
        have : k.val * r < D * r := Nat.mul_lt_mul_of_pos_right k.isLt (by omega)
        omega
      all_goals omega
    dsimp only [s1SimDet, s1Detector] at hdet
    simp only [ht_lt, ↓reduceDIte] at hdet
    by_cases h0 : t.val = 0
    · simp only [h0, ↓reduceDIte] at hdet
      have hlt0 : (⟨0, by omega⟩ : Fin (D * r)).val < locRound loc := by simp only; omega
      rw [hm_zero ⟨0, by omega⟩ hlt0 b] at hdet; cases hdet
    · simp only [h0, ↓reduceDIte] at hdet
      have ht1_lt : t.val - 1 < D * r := by omega
      have hlt1 : (⟨t.val - 1, ht1_lt⟩ : Fin (D * r)).val < locRound loc := by simp only; omega
      rw [hm_zero ⟨t.val, ht_lt⟩ hlt b, hm_zero ⟨t.val - 1, ht1_lt⟩ hlt1 b] at hdet
      by_cases hmod : t.val % r = 0
      · simp only [hmod, ↓reduceDIte] at hdet
        by_cases hk : t.val / r < D
        · simp only [hk, ↓reduceDIte] at hdet
          cases hctrl : (layers ⟨t.val / r, hk⟩).ctrlOf b with
          | none => rw [hctrl] at hdet; simp at hdet
          | some c => rw [hctrl] at hdet; dsimp only at hdet; rw [hm_zero ⟨t.val - 1, ht1_lt⟩ hlt1 c] at hdet; simp at hdet
        · simp only [hk, ↓reduceDIte] at hdet; simp at hdet
      · simp only [hmod, ↓reduceDIte] at hdet; simp at hdet
  · by_cases hgt : locRound loc + 1 < t.val
    · exfalso
      -- Both `t.val - 1` and `t.val` (if `< D * r`) are strictly greater than `locRound loc`!
      have hmeas_stab : ∀ (t1 : Fin (D * r)), locRound loc < t1.val → ∀ b1,
          s1SimMeasZ layers xf t1 b1 fi = zStabOf ((s1CircuitState layers xf (t1.val + 1)).1 b1) fi := by
        intro t1 ht1 b1
        have ht1_isLt : t1.val < D * r := t1.isLt
        unfold s1SimMeasZ
        rw [s1CircuitState_meas_eq layers xf t1.val (D * r) (by omega)]
        dsimp only [s1CircuitState]
        simp only [ht1_isLt, ↓reduceDIte, ↓reduceIte]
        let dataIn :=
          if hmod : t1.val % r = 0 then
            if hk : t1.val / r < D then transLayerStep layers xf ⟨t1.val / r, hk⟩ (s1CircuitState layers xf t1.val).1
            else (s1CircuitState layers xf t1.val).1
          else (s1CircuitState layers xf t1.val).1
        have hn := s1RoundStep_noiseless xf t1 b1 (dataIn b1) (hno_s1 t1 b1 (by omega))
        change (s1RoundStep xf t1 b1 (dataIn b1)).2 fi = zStabOf ((s1RoundStep xf t1 b1 (dataIn b1)).1) fi
        rw [hn.1, hn.2]
      by_cases ht_lt : t.val < D * r
      · have h0 : t.val ≠ 0 := by omega
        have ht1_lt : t.val - 1 < D * r := by omega
        have hprev_stab : ∀ b1, s1SimMeasZ layers xf ⟨t.val - 1, ht1_lt⟩ b1 fi =
            zStabOf ((s1CircuitState layers xf t.val).1 b1) fi := by
          intro b1
          have hgt1 : locRound loc < (⟨t.val - 1, ht1_lt⟩ : Fin (D * r)).val := by simp only; omega
          have h1 := hmeas_stab ⟨t.val - 1, ht1_lt⟩ hgt1 b1
          have hadd : t.val - 1 + 1 = t.val := by omega
          simpa [hadd] using h1
        have hcur_stab : s1SimMeasZ layers xf ⟨t.val, ht_lt⟩ b fi =
            zStabOf ((s1CircuitState layers xf (t.val + 1)).1 b) fi := by
          have hgt0 : locRound loc < (⟨t.val, ht_lt⟩ : Fin (D * r)).val := by simp only; omega
          exact hmeas_stab ⟨t.val, ht_lt⟩ hgt0 b
        have hdata_t : (s1CircuitState layers xf (t.val + 1)).1 b =
            (if hmod : t.val % r = 0 then
               if hk : t.val / r < D then transLayerStep layers xf ⟨t.val / r, hk⟩ (s1CircuitState layers xf t.val).1
               else (s1CircuitState layers xf t.val).1
             else (s1CircuitState layers xf t.val).1) b := by
          dsimp only [s1CircuitState]
          simp only [ht_lt, ↓reduceDIte]
          have hne0 : (⟨t.val, ht_lt⟩ : Fin (D * r)).val ≠ locRound loc := by simp only; omega
          exact (s1RoundStep_noiseless xf ⟨t.val, ht_lt⟩ b _ (hno_s1 ⟨t.val, ht_lt⟩ b hne0)).1
        dsimp only [s1SimDet, s1Detector] at hdet
        simp only [ht_lt, h0, ↓reduceDIte] at hdet
        by_cases hmod : t.val % r = 0
        · have hk : t.val / r < D := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr ht_lt
          simp only [hmod, hk, ↓reduceDIte] at hdet
          rw [hcur_stab, hdata_t] at hdet
          simp only [hmod, hk, ↓reduceDIte] at hdet
          have hkr : (t.val / r) * r = t.val := by
            have := Nat.div_add_mod t.val r; rw [hmod] at this; rw [Nat.mul_comm]; omega
          have htrans_b : transLayerStep layers xf ⟨t.val / r, hk⟩ (s1CircuitState layers xf t.val).1 b =
              match (layers ⟨t.val / r, hk⟩).ctrlOf b with
              | some c => fun q => xor ((s1CircuitState layers xf t.val).1 b q) ((s1CircuitState layers xf t.val).1 c q)
              | none => (s1CircuitState layers xf t.val).1 b := by
            funext q; dsimp only [transLayerStep]
            have hkr_ne : (⟨t.val / r, hk⟩ : Fin D).val * r ≠ locRound loc := by simp only; omega
            cases (layers ⟨t.val / r, hk⟩).ctrlOf b with
            | none => dsimp only; rw [hno_trans ⟨t.val / r, hk⟩ b q hkr_ne]; simp
            | some c => dsimp only; rw [hno_trans ⟨t.val / r, hk⟩ c q hkr_ne]; simp
          rw [htrans_b, hprev_stab b] at hdet
          cases hc : (layers ⟨t.val / r, hk⟩).ctrlOf b with
          | none =>
            rw [hc] at hdet; simp at hdet
          | some c =>
            rw [hc] at hdet; dsimp only at hdet; rw [hprev_stab c] at hdet
            have hzxor : zStabOf (fun q => xor ((s1CircuitState layers xf t.val).1 b q) ((s1CircuitState layers xf t.val).1 c q)) fi =
                xor (zStabOf ((s1CircuitState layers xf t.val).1 b) fi) (zStabOf ((s1CircuitState layers xf t.val).1 c) fi) := by
              unfold zStabOf; rw [← xorFin_xor]; congr 1; funext l
              cases s1ZDataNb d (allZFaces d)[↑fi] l <;> rfl
            rw [hzxor] at hdet
            generalize zStabOf ((s1CircuitState layers xf t.val).1 b) fi = a1 at hdet
            generalize zStabOf ((s1CircuitState layers xf t.val).1 c) fi = a2 at hdet
            cases a1 <;> cases a2 <;> simp at hdet
        · simp only [hmod, ↓reduceDIte] at hdet
          rw [hcur_stab, hdata_t] at hdet
          simp only [hmod, ↓reduceDIte] at hdet
          rw [hprev_stab b] at hdet
          simp at hdet
      · -- `t.val = D * r`, and `locRound loc + 1 < D * r`
        have ht_eq : t.val = D * r := by omega
        have hDr_pos : 0 < D * r := Nat.mul_pos (by omega) (by omega)
        dsimp only [s1SimDet, s1Detector] at hdet
        simp only [ht_lt, hDr_pos, ↓reduceDIte] at hdet
        have hrd : ∀ q, s1SimReadout layers xf b q = (s1CircuitState layers xf (D * r)).1 b q := by
          intro q; unfold s1SimReadout; rw [hno_readout (by omega) b q]; simp
        have hlast_stab : s1SimMeasZ layers xf ⟨D * r - 1, by omega⟩ b fi =
            zStabOf ((s1CircuitState layers xf (D * r)).1 b) fi := by
          have hgt_last : locRound loc < (⟨D * r - 1, by omega⟩ : Fin (D * r)).val := by simp only; omega
          have h1 := hmeas_stab ⟨D * r - 1, by omega⟩ hgt_last b
          have hadd : D * r - 1 + 1 = D * r := by omega
          simpa [hadd] using h1
        have hrd_stab : xorFin (fun l : Fin 4 => match s1ZDataNb d (allZFaces d)[fi.val] l with | some q => s1SimReadout layers xf b q | none => false) =
            zStabOf ((s1CircuitState layers xf (D * r)).1 b) fi := by
          unfold zStabOf; congr 1; funext l
          cases s1ZDataNb d (allZFaces d)[fi.val] l with
          | none => rfl
          | some q => exact hrd q
        rw [hrd_stab, hlast_stab] at hdet
        simp at hdet
    · omega

/-- Helper: `b` is either `b0` or the target of `b0` at layer `t / r` (when `t < D * r` and `t % r = 0`). -/
def isBlockOrPartner {D m : Nat} (layers : Fin D → TransversalMatching m) (r t : Nat) (b0 b : Fin m) : Prop :=
  b = b0 ∨ (∃ hk : t / r < D, t < D * r ∧ t % r = 0 ∧ (layers ⟨t / r, hk⟩).ctrlOf b = some b0)

theorem single_det_block {D r m d : Nat} (hD : 1 ≤ D) (hr : 1 ≤ r)
    (layers : Fin D → TransversalMatching m)
    (loc : S1TCNotLoc D r m d) (pat : XBit2)
    (t : Fin (D * r + 1)) (b : Fin m) (fi : Fin (allZFaces d).length)
    (hdet : s1SimDet layers (singleXF loc pat) t b fi = true) :
    isBlockOrPartner layers r t.val (locBlock loc) b := by
  let xf := singleXF loc pat
  change s1SimDet layers xf t b fi = true at hdet
  have htime := single_det_time hD hr layers loc pat t b fi hdet
  have hDr_pos : 0 < D * r := Nat.mul_pos (by omega) (by omega)
  have hno_s1_neq : ∀ (t1 : Fin (D * r)) (b1 : Fin m),
      (t1.val ≠ locRound loc ∨ b1 ≠ locBlock loc) → noS1FaultsAt xf t1 b1 := by
    intro t1 b1 hne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro fi'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; rcases hne with h1 | h2; exact h1 rfl; exact h2 rfl)]; rfl
    · intro fxi'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; rcases hne with h1 | h2; exact h1 rfl; exact h2 rfl)]; rfl
    · intro s fi'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; rcases hne with h1 | h2; exact h1 rfl; exact h2 rfl)]; rfl
    · intro s fxi'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; rcases hne with h1 | h2; exact h1 rfl; exact h2 rfl)]; rfl
    · intro s q'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; rcases hne with h1 | h2; exact h1 rfl; exact h2 rfl)]; rfl
    · intro fi'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; rcases hne with h1 | h2; exact h1 rfl; exact h2 rfl)]; rfl
    · intro q'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; rcases hne with h1 | h2; exact h1 rfl; exact h2 rfl)]; rfl
    · intro q'; dsimp only [xf, singleXF]; rw [beq_false_of_ne (fun h => by subst h; rcases hne with h1 | h2; exact h1 rfl; exact h2 rfl)]; rfl
  have hno_trans_neq : ∀ (k : Fin D) (b1 : Fin m) (q1 : Fin d × Fin d),
      (k.val * r ≠ locRound loc ∨ b1 ≠ locBlock loc) → xf (.transCNOT k b1 q1) = (false, false) := by
    intro k b1 q1 hne; dsimp only [xf, singleXF]
    rw [beq_false_of_ne (fun h => by subst h; rcases hne with h1 | h2; exact h1 rfl; exact h2 rfl)]; rfl
  have hno_init_neq : ∀ (b1 : Fin m) (q1 : Fin d × Fin d),
      (locRound loc ≠ 0 ∨ b1 ≠ locBlock loc) → xf (.dataInit b1 q1) = (false, false) := by
    intro b1 q1 hne; dsimp only [xf, singleXF]
    rw [beq_false_of_ne (fun h => by subst h; rcases hne with h1 | h2; exact h1 rfl; exact h2 rfl)]; rfl
  have hno_readout_neq : ∀ (b1 : Fin m) (q1 : Fin d × Fin d),
      (locRound loc ≠ D * r ∨ b1 ≠ locBlock loc) → xf (.dataReadout b1 q1) = (false, false) := by
    intro b1 q1 hne; dsimp only [xf, singleXF]
    rw [beq_false_of_ne (fun h => by subst h; rcases hne with h1 | h2; exact h1 rfl; exact h2 rfl)]; rfl
  have hzStab_zero : zStabOf (d := d) (fun _ => false) fi = false := by
    unfold zStabOf
    have : (fun l : Fin 4 => match s1ZDataNb d (allZFaces d)[fi.val] l with | some _ => false | none => false) = (fun _ => false) := by
      funext l; cases s1ZDataNb d (allZFaces d)[fi.val] l <;> rfl
    rw [this]; exact xorFin_false
  have hstep_zero_b : ∀ (t1 : Fin (D * r)) (b1 : Fin m),
      noS1FaultsAt xf t1 b1 →
      (s1RoundStep xf t1 b1 (fun _ => false)).1 = (fun _ => false) ∧
      (s1RoundStep xf t1 b1 (fun _ => false)).2 fi = false := by
    intro t1 b1 hno
    have hn := s1RoundStep_noiseless xf t1 b1 (fun _ => false) hno
    exact ⟨hn.1, by rw [hn.2, hzStab_zero]⟩
  -- For any `loc`, show that if `¬ isBlockOrPartner layers r t.val (locBlock loc) b`, then `hdet` is impossible!
  apply Classical.byContradiction
  intro hnot
  have hb_ne : b ≠ locBlock loc := fun h => hnot (Or.inl h)
  have hctrl_ne : ∀ (hk : t.val / r < D), t.val < D * r → t.val % r = 0 →
      (layers ⟨t.val / r, hk⟩).ctrlOf b ≠ some (locBlock loc) :=
    fun hk hlt hmod hc => hnot (Or.inr ⟨hk, hlt, hmod, hc⟩)
  have hs1_aux : ∀ (t0' : Fin (D * r)) (b0' : Fin m),
      (t.val = t0'.val ∨ t.val = t0'.val + 1) →
      b ≠ b0' →
      (∀ (hk : t.val / r < D), t.val < D * r → t.val % r = 0 → (layers ⟨t.val / r, hk⟩).ctrlOf b ≠ some b0') →
      (∀ t1 b1, (t1.val ≠ t0'.val ∨ b1 ≠ b0') → noS1FaultsAt xf t1 b1) →
      (∀ b1 q1, xf (.dataInit b1 q1) = (false, false)) →
      (∀ k b1 q1, xf (.transCNOT k b1 q1) = (false, false)) →
      (∀ b1 q1, xf (.dataReadout b1 q1) = (false, false)) → False := by
    intro t0' b0' htm hbne hctrlne hnos1 hall_init hall_trans hall_read
    have hz := s1CircuitState_zero_before layers xf t0'.val hall_init
      (fun k b1 q1 _ => hall_trans k b1 q1)
      (fun t1 ht1 b1 => hnos1 t1 b1 (Or.inl (by omega))) t0'.val (Nat.le_refl _)
    have hstate_t0_succ : ∀ b1, b1 ≠ b0' →
        (s1CircuitState layers xf (t0'.val + 1)).1 b1 = (fun _ => false) ∧
        s1SimMeasZ layers xf t0' b1 fi = false := by
      intro b1 hb1
      have hdin_z : (if hmod : t0'.val % r = 0 then if hk : t0'.val / r < D then transLayerStep layers xf ⟨t0'.val / r, hk⟩ (s1CircuitState layers xf t0'.val).1 else (s1CircuitState layers xf t0'.val).1 else (s1CircuitState layers xf t0'.val).1) = (fun _ _ => false) := by
        rw [hz.1]
        by_cases hmod : t0'.val % r = 0
        · by_cases hk : t0'.val / r < D
          · simp only [hmod, hk, ↓reduceDIte]; funext b2 q2; dsimp only [transLayerStep]
            cases (layers ⟨t0'.val / r, hk⟩).ctrlOf b2 <;> dsimp only <;> rw [hall_trans] <;> rfl
          · simp only [hmod, hk, ↓reduceDIte]
        · simp only [hmod, ↓reduceDIte]
      have hs0 := hstep_zero_b t0' b1 (hnos1 t0' b1 (Or.inr hb1))
      constructor
      · rw [s1CircuitState.eq_def]; simp only [t0'.isLt, ↓reduceDIte]; rw [hdin_z]; exact hs0.1
      · unfold s1SimMeasZ; rw [s1CircuitState_meas_eq layers xf t0'.val (D * r) (by omega)]
        rw [s1CircuitState.eq_def]; simp only [t0'.isLt, ↓reduceDIte, ↓reduceIte]; rw [hdin_z]; exact hs0.2
    rcases htm with ht_eq | ht_eq
    · dsimp only [s1SimDet, s1Detector] at hdet
      simp only [ht_eq, t0'.isLt, ↓reduceDIte] at hdet
      rw [(hstate_t0_succ b hbne).2] at hdet
      by_cases h0 : t0'.val = 0
      · simp only [h0, ↓reduceDIte] at hdet; cases hdet
      · simp only [h0, ↓reduceDIte] at hdet
        have hm_prev : ∀ b1, s1SimMeasZ layers xf ⟨t0'.val - 1, by omega⟩ b1 fi = false := by
          intro b1; unfold s1SimMeasZ
          rw [s1CircuitState_meas_eq layers xf (t0'.val - 1) (D * r) (by omega)]
          have hadd : t0'.val - 1 + 1 = t0'.val := by omega
          rw [hadd]; exact congrFun (congrFun (hz.2 (t0'.val - 1) (by omega)) b1) fi
        rw [hm_prev b] at hdet
        by_cases hmod : t0'.val % r = 0
        · by_cases hk : t0'.val / r < D
          · simp only [hmod, hk, ↓reduceDIte] at hdet
            cases hc : (layers ⟨t0'.val / r, hk⟩).ctrlOf b with
            | none => rw [hc] at hdet; simp at hdet
            | some c => rw [hc] at hdet; dsimp only at hdet; rw [hm_prev c] at hdet; simp at hdet
          · simp only [hmod, hk, ↓reduceDIte] at hdet; simp at hdet
        · simp only [hmod, ↓reduceDIte] at hdet; simp at hdet
    · by_cases h1lt : t0'.val + 1 < D * r
      · dsimp only [s1SimDet, s1Detector] at hdet
        have hnz : t0'.val + 1 ≠ 0 := by omega
        simp only [ht_eq, h1lt, hnz, ↓reduceDIte] at hdet
        have hfin_prev : (⟨t0'.val + 1 - 1, by omega⟩ : Fin (D * r)) = t0' := Fin.ext (by simp only; omega)
        rw [hfin_prev, (hstate_t0_succ b hbne).2] at hdet
        have hcur0 : s1SimMeasZ layers xf ⟨t0'.val + 1, h1lt⟩ b fi = false := by
          unfold s1SimMeasZ; rw [s1CircuitState_meas_eq layers xf (t0'.val + 1) (D * r) (by omega)]
          have hstep1 : (s1CircuitState layers xf (t0'.val + 1 + 1)).2 (t0'.val + 1) b fi =
              (s1RoundStep xf ⟨t0'.val + 1, h1lt⟩ b
                ((if hmod : (t0'.val + 1) % r = 0 then if hk : (t0'.val + 1) / r < D then transLayerStep layers xf ⟨(t0'.val + 1) / r, hk⟩ (s1CircuitState layers xf (t0'.val + 1)).1 else (s1CircuitState layers xf (t0'.val + 1)).1 else (s1CircuitState layers xf (t0'.val + 1)).1) b)).2 fi := by
            rw [s1CircuitState.eq_def]; simp only [h1lt, ↓reduceDIte, ↓reduceIte]
          rw [hstep1]
          have hdin_b : (if hmod : (t0'.val + 1) % r = 0 then if hk : (t0'.val + 1) / r < D then transLayerStep layers xf ⟨(t0'.val + 1) / r, hk⟩ (s1CircuitState layers xf (t0'.val + 1)).1 else (s1CircuitState layers xf (t0'.val + 1)).1 else (s1CircuitState layers xf (t0'.val + 1)).1) b = (fun _ => false) := by
            by_cases hmod : (t0'.val + 1) % r = 0
            · have hk : (t0'.val + 1) / r < D := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr h1lt
              simp only [hmod, hk, ↓reduceDIte]
              funext q; dsimp only [transLayerStep]
              have hctrl1 : (layers ⟨(t0'.val + 1) / r, hk⟩).ctrlOf b ≠ some b0' := by
                have := hctrlne (by rw [ht_eq]; exact hk) (by omega) (by rw [ht_eq]; exact hmod)
                simpa [ht_eq] using this
              cases hc : (layers ⟨(t0'.val + 1) / r, hk⟩).ctrlOf b with
              | none => dsimp only; rw [(hstate_t0_succ b hbne).1, hall_trans]; rfl
              | some c =>
                dsimp only
                have hc_ne : c ≠ b0' := fun h => hctrl1 (h ▸ hc)
                rw [(hstate_t0_succ b hbne).1, (hstate_t0_succ c hc_ne).1, hall_trans]; rfl
            · simp only [hmod, ↓reduceDIte]; exact (hstate_t0_succ b hbne).1
          rw [hdin_b]
          exact (hstep_zero_b ⟨t0'.val + 1, h1lt⟩ b (hnos1 ⟨t0'.val + 1, h1lt⟩ b (Or.inl (by simp only; omega)))).2
        rw [hcur0] at hdet
        by_cases hmod : (t0'.val + 1) % r = 0
        · have hk : (t0'.val + 1) / r < D := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr h1lt
          simp only [hmod, hk, ↓reduceDIte] at hdet
          have hctrl1 : (layers ⟨(t0'.val + 1) / r, hk⟩).ctrlOf b ≠ some b0' := by
            have := hctrlne (by rw [ht_eq]; exact hk) (by omega) (by rw [ht_eq]; exact hmod)
            simpa [ht_eq] using this
          cases hc : (layers ⟨(t0'.val + 1) / r, hk⟩).ctrlOf b with
          | none => rw [hc] at hdet; simp at hdet
          | some c =>
            rw [hc] at hdet; dsimp only at hdet
            have hc_ne : c ≠ b0' := fun h => hctrl1 (h ▸ hc)
            rw [(hstate_t0_succ c hc_ne).2] at hdet; simp at hdet
        · simp only [hmod, ↓reduceDIte] at hdet; simp at hdet
      · have hEqDr : t0'.val + 1 = D * r := by omega
        dsimp only [s1SimDet, s1Detector] at hdet
        simp only [ht_eq, hEqDr, Nat.lt_irrefl, hDr_pos, ↓reduceDIte] at hdet
        have hrd0 : ∀ q, s1SimReadout layers xf b q = false := by
          intro q; unfold s1SimReadout; rw [← hEqDr, (hstate_t0_succ b hbne).1, hall_read]; rfl
        have hrd_stab : xorFin (fun l : Fin 4 => match s1ZDataNb d (allZFaces d)[fi.val] l with | some q => s1SimReadout layers xf b q | none => false) = false := by
          have : (fun l : Fin 4 => match s1ZDataNb d (allZFaces d)[fi.val] l with | some q => s1SimReadout layers xf b q | none => false) = (fun _ => false) := by
            funext l; cases s1ZDataNb d (allZFaces d)[fi.val] l with | none => rfl | some q => exact hrd0 q
          rw [this]; exact xorFin_false
        have hlast : s1SimMeasZ layers xf ⟨D * r - 1, by omega⟩ b fi = false := by
          have hfin : (⟨D * r - 1, by omega⟩ : Fin (D * r)) = t0' := Fin.ext (by simp only; omega)
          rw [hfin]; exact (hstate_t0_succ b hbne).2
        rw [hrd_stab, hlast] at hdet; cases hdet
  -- Case 1: `loc = dataReadout b0 q0`
  cases loc with
  | dataReadout b0 q0 =>
    simp only [locRound, locBlock] at htime hb_ne hno_init_neq hno_trans_neq hno_s1_neq hno_readout_neq
    have ht_eq : t.val = D * r := by have := t.isLt; omega
    have hz := s1CircuitState_zero_before layers xf (D * r)
      (fun b1 q1 => hno_init_neq b1 q1 (Or.inl (by omega)))
      (fun k b1 q1 hk => hno_trans_neq k b1 q1 (Or.inl (by omega)))
      (fun t1 ht1 b1 => hno_s1_neq t1 b1 (Or.inl (by omega))) (D * r) (Nat.le_refl _)
    dsimp only [s1SimDet, s1Detector] at hdet
    simp only [ht_eq, Nat.lt_irrefl, hDr_pos, ↓reduceDIte] at hdet
    have hm0 : s1SimMeasZ layers xf ⟨D * r - 1, by omega⟩ b fi = false := by
      unfold s1SimMeasZ; exact congrFun (congrFun (hz.2 (D * r - 1) (by omega)) b) fi
    have hrd0 : ∀ q, s1SimReadout layers xf b q = false := by
      intro q; unfold s1SimReadout; rw [hz.1, hno_readout_neq b q (Or.inr hb_ne)]; rfl
    have hrd_stab : xorFin (fun l : Fin 4 => match s1ZDataNb d (allZFaces d)[fi.val] l with | some q => s1SimReadout layers xf b q | none => false) = false := by
      have : (fun l : Fin 4 => match s1ZDataNb d (allZFaces d)[fi.val] l with | some q => s1SimReadout layers xf b q | none => false) = (fun _ => false) := by
        funext l; cases s1ZDataNb d (allZFaces d)[fi.val] l with | none => rfl | some q => exact hrd0 q
      rw [this]; exact xorFin_false
    rw [hrd_stab, hm0] at hdet; cases hdet
  | dataInit b0 q0 =>
    simp only [locRound, locBlock] at htime hb_ne hctrl_ne hno_trans_neq hno_s1_neq hno_readout_neq
    -- `noS1FaultsAt` holds for ALL `t1, b1`, and `transCNOT` is zero for ALL `k, b1, q1`!
    have hall_s1 : ∀ (t1 : Fin (D * r)) (b1 : Fin m), noS1FaultsAt xf t1 b1 :=
      fun _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have hall_trans : ∀ k b1 q1, xf (.transCNOT k b1 q1) = (false, false) := fun _ _ _ => rfl
    have hall_read : ∀ b1 q1, xf (.dataReadout b1 q1) = (false, false) := fun _ _ => rfl
    rcases htime with ht0 | ht1
    · -- `t.val = 0`
      dsimp only [s1SimDet, s1Detector] at hdet
      simp only [ht0, hDr_pos, ↓reduceDIte] at hdet
      unfold s1SimMeasZ at hdet
      rw [s1CircuitState_meas_eq layers xf 0 (D * r) (by omega)] at hdet
      dsimp only [s1CircuitState] at hdet
      have hD0 : 0 < D := by omega
      simp only [hDr_pos, Nat.zero_mod, Nat.zero_div, hD0, ↓reduceDIte, ↓reduceIte] at hdet
      have hdin_b : transLayerStep layers xf ⟨0, hD⟩ (fun b1 q1 => (xf (.dataInit b1 q1)).1) b = fun _ => false := by
        funext q; dsimp only [transLayerStep]
        have hinit_b : xf (.dataInit b q) = (false, false) := hno_init_neq b q (Or.inr hb_ne)
        have hctrl0 : (layers ⟨0, hD⟩).ctrlOf b ≠ some b0 := by
          have := hctrl_ne (by simp only [ht0, Nat.zero_div]; exact hD) (by omega) (by simp [ht0])
          simpa [ht0] using this
        cases hc : (layers ⟨0, hD⟩).ctrlOf b with
        | none => dsimp only; rw [hinit_b, hall_trans]; rfl
        | some c =>
          dsimp only
          have hc_ne : c ≠ b0 := fun h => hctrl0 (h ▸ hc)
          have hinit_c : xf (.dataInit c q) = (false, false) := hno_init_neq c q (Or.inr hc_ne)
          rw [hinit_b, hinit_c, hall_trans]; rfl
      rw [hdin_b, (hstep_zero_b ⟨0, hDr_pos⟩ b (hall_s1 ⟨0, hDr_pos⟩ b)).2] at hdet
      cases hdet
    · -- `t.val = 1`: impossible since round 0 had NO S1 faults!
      have hmeas_stab : ∀ (t1 : Fin (D * r)) (b1 : Fin m),
          s1SimMeasZ layers xf t1 b1 fi = zStabOf ((s1CircuitState layers xf (t1.val + 1)).1 b1) fi := by
        intro t1 b1
        unfold s1SimMeasZ; rw [s1CircuitState_meas_eq layers xf t1.val (D * r) (by omega)]
        dsimp only [s1CircuitState]; simp only [t1.isLt, ↓reduceDIte, ↓reduceIte]
        let dataIn :=
          if hmod : t1.val % r = 0 then
            if hk : t1.val / r < D then transLayerStep layers xf ⟨t1.val / r, hk⟩ (s1CircuitState layers xf t1.val).1
            else (s1CircuitState layers xf t1.val).1
          else (s1CircuitState layers xf t1.val).1
        have hn := s1RoundStep_noiseless xf t1 b1 (dataIn b1) (hall_s1 t1 b1)
        change (s1RoundStep xf t1 b1 (dataIn b1)).2 fi = zStabOf ((s1RoundStep xf t1 b1 (dataIn b1)).1) fi
        rw [hn.1, hn.2]
      by_cases h1lt : 1 < D * r
      · dsimp only [s1SimDet, s1Detector] at hdet
        simp only [ht1, h1lt, Nat.one_ne_zero, ↓reduceDIte] at hdet
        rw [hmeas_stab ⟨1, h1lt⟩ b, hmeas_stab ⟨0, hDr_pos⟩ b] at hdet
        have hdata1 : (s1CircuitState layers xf 2).1 b =
            (if hmod : 1 % r = 0 then
               if hk : 1 / r < D then transLayerStep layers xf ⟨1 / r, hk⟩ (s1CircuitState layers xf 1).1
               else (s1CircuitState layers xf 1).1
             else (s1CircuitState layers xf 1).1) b := by
          dsimp only [s1CircuitState]; simp only [h1lt, ↓reduceDIte]
          exact (s1RoundStep_noiseless xf ⟨1, h1lt⟩ b _ (hall_s1 ⟨1, h1lt⟩ b)).1
        rw [hdata1] at hdet
        by_cases hmod : 1 % r = 0
        · have hk : 1 / r < D := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr h1lt
          simp only [hmod, hk, ↓reduceDIte] at hdet
          cases hc : (layers ⟨1 / r, hk⟩).ctrlOf b with
          | none =>
            have htb : transLayerStep layers xf ⟨1 / r, hk⟩ (s1CircuitState layers xf 1).1 b = (s1CircuitState layers xf 1).1 b := by
              funext q; dsimp only [transLayerStep]; rw [hc]; dsimp only; rw [hall_trans]; simp
            rw [htb, hc] at hdet; simp at hdet
          | some c =>
            have htb : transLayerStep layers xf ⟨1 / r, hk⟩ (s1CircuitState layers xf 1).1 b =
                fun q => xor ((s1CircuitState layers xf 1).1 b q) ((s1CircuitState layers xf 1).1 c q) := by
              funext q; dsimp only [transLayerStep]; rw [hc]; dsimp only; rw [hall_trans]; simp
            rw [htb, hc] at hdet; dsimp only at hdet; rw [hmeas_stab ⟨0, hDr_pos⟩ c] at hdet
            have hzxor : zStabOf (fun q => xor ((s1CircuitState layers xf 1).1 b q) ((s1CircuitState layers xf 1).1 c q)) fi =
                xor (zStabOf ((s1CircuitState layers xf 1).1 b) fi) (zStabOf ((s1CircuitState layers xf 1).1 c) fi) := by
              unfold zStabOf; rw [← xorFin_xor]; congr 1; funext l; cases s1ZDataNb d (allZFaces d)[fi.val] l <;> rfl
            rw [hzxor] at hdet
            generalize zStabOf ((s1CircuitState layers xf 1).1 b) fi = a1 at hdet
            generalize zStabOf ((s1CircuitState layers xf 1).1 c) fi = a2 at hdet
            cases a1 <;> cases a2 <;> simp at hdet
        · simp only [hmod, ↓reduceDIte] at hdet; simp at hdet
      · -- `1 = D * r`
        have hDr1 : D * r = 1 := by omega
        dsimp only [s1SimDet, s1Detector] at hdet
        simp only [ht1, hDr1, Nat.lt_irrefl, Nat.zero_lt_one, ↓reduceDIte] at hdet
        have hrd : ∀ q, s1SimReadout layers xf b q = (s1CircuitState layers xf 1).1 b q := by
          intro q; unfold s1SimReadout; rw [hDr1, hall_read]; simp
        have hrd_stab : xorFin (fun l : Fin 4 => match s1ZDataNb d (allZFaces d)[fi.val] l with | some q => s1SimReadout layers xf b q | none => false) =
            zStabOf ((s1CircuitState layers xf 1).1 b) fi := by
          unfold zStabOf; congr 1; funext l; cases s1ZDataNb d (allZFaces d)[fi.val] l with | none => rfl | some q => exact hrd q
        have hlast' : s1SimMeasZ layers xf ⟨1 - 1, by omega⟩ b fi = zStabOf ((s1CircuitState layers xf 1).1 b) fi := by
          have h1 := hmeas_stab ⟨1 - 1, by omega⟩ b
          simpa using h1
        rw [hrd_stab, hlast'] at hdet; simp at hdet
  | transCNOT k0 b0 q0 =>
    simp only [locRound, locBlock] at htime hb_ne hctrl_ne hno_init_neq hno_trans_neq hno_s1_neq hno_readout_neq
    have hk0r_lt : k0.val * r < D * r := Nat.mul_lt_mul_of_pos_right k0.isLt (by omega)
    have hall_s1 : ∀ (t1 : Fin (D * r)) (b1 : Fin m), noS1FaultsAt xf t1 b1 :=
      fun _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have hall_init : ∀ b1 q1, xf (.dataInit b1 q1) = (false, false) := fun _ _ => rfl
    have hall_read : ∀ b1 q1, xf (.dataReadout b1 q1) = (false, false) := fun _ _ => rfl
    rcases htime with ht0 | ht1
    · -- `t.val = k0.val * r`
      have hz := s1CircuitState_zero_before layers xf (k0.val * r) hall_init
        (fun k b1 q1 hk => hno_trans_neq k b1 q1 (Or.inl (by omega)))
        (fun t1 _ b1 => hall_s1 t1 b1) (k0.val * r) (Nat.le_refl _)
      have hmod0 : (k0.val * r) % r = 0 := Nat.mul_mod_left k0.val r
      have hdiv0 : (k0.val * r) / r = k0.val := Nat.mul_div_cancel k0.val (by omega)
      have hdin_b : transLayerStep layers xf k0 (s1CircuitState layers xf (k0.val * r)).1 b = fun _ => false := by
        funext q; dsimp only [transLayerStep]; rw [hz.1]
        have hctrl0 : (layers k0).ctrlOf b ≠ some b0 := by
          have hk' : t.val / r < D := by rw [ht0, hdiv0]; exact k0.isLt
          have hc := hctrl_ne hk' (by omega) (by rw [ht0]; exact hmod0)
          have hfin : (⟨t.val / r, hk'⟩ : Fin D) = k0 := Fin.ext (by simp only; rw [ht0, hdiv0])
          rwa [hfin] at hc
        cases hc : (layers k0).ctrlOf b with
        | none => dsimp only; rw [hno_trans_neq k0 b q (Or.inr hb_ne)]; rfl
        | some c =>
          dsimp only
          have hc_ne : c ≠ b0 := fun h => hctrl0 (h ▸ hc)
          rw [hno_trans_neq k0 c q (Or.inr hc_ne)]; rfl
      have hcur0 : s1SimMeasZ layers xf ⟨k0.val * r, hk0r_lt⟩ b fi = false := by
        unfold s1SimMeasZ; rw [s1CircuitState_meas_eq layers xf (k0.val * r) (D * r) (by omega)]
        dsimp only [s1CircuitState]
        simp only [hk0r_lt, hmod0, hdiv0, k0.isLt, ↓reduceDIte, ↓reduceIte]
        rw [hdin_b, (hstep_zero_b ⟨k0.val * r, hk0r_lt⟩ b (hall_s1 _ b)).2]
      dsimp only [s1SimDet, s1Detector] at hdet
      simp only [ht0, hk0r_lt, ↓reduceDIte] at hdet
      rw [hcur0] at hdet
      by_cases hk0z : k0.val * r = 0
      · simp only [hk0z, ↓reduceDIte] at hdet; cases hdet
      · simp only [hk0z, ↓reduceDIte] at hdet
        have hm_prev : ∀ b1, s1SimMeasZ layers xf ⟨k0.val * r - 1, by omega⟩ b1 fi = false := by
          intro b1; unfold s1SimMeasZ
          rw [s1CircuitState_meas_eq layers xf (k0.val * r - 1) (D * r) (by omega)]
          have hadd : k0.val * r - 1 + 1 = k0.val * r := by omega
          rw [hadd]; exact congrFun (congrFun (hz.2 (k0.val * r - 1) (by omega)) b1) fi
        rw [hm_prev b] at hdet
        simp only [hmod0, hdiv0, k0.isLt, ↓reduceDIte] at hdet
        cases hc : (layers k0).ctrlOf b with
        | none => rw [hc] at hdet; simp at hdet
        | some c => rw [hc] at hdet; dsimp only at hdet; rw [hm_prev c] at hdet; simp at hdet
    · -- `t.val = k0.val * r + 1`: impossible since round `k0.val * r` had NO S1 faults!
      have hmeas_stab : ∀ (t1 : Fin (D * r)) (b1 : Fin m),
          s1SimMeasZ layers xf t1 b1 fi = zStabOf ((s1CircuitState layers xf (t1.val + 1)).1 b1) fi := by
        intro t1 b1
        unfold s1SimMeasZ; rw [s1CircuitState_meas_eq layers xf t1.val (D * r) (by omega)]
        dsimp only [s1CircuitState]; simp only [t1.isLt, ↓reduceDIte, ↓reduceIte]
        let dataIn :=
          if hmod : t1.val % r = 0 then
            if hk : t1.val / r < D then transLayerStep layers xf ⟨t1.val / r, hk⟩ (s1CircuitState layers xf t1.val).1
            else (s1CircuitState layers xf t1.val).1
          else (s1CircuitState layers xf t1.val).1
        have hn := s1RoundStep_noiseless xf t1 b1 (dataIn b1) (hall_s1 t1 b1)
        change (s1RoundStep xf t1 b1 (dataIn b1)).2 fi = zStabOf ((s1RoundStep xf t1 b1 (dataIn b1)).1) fi
        rw [hn.1, hn.2]
      by_cases ht_lt : k0.val * r + 1 < D * r
      · dsimp only [s1SimDet, s1Detector] at hdet
        have hnz : k0.val * r + 1 ≠ 0 := by omega
        simp only [ht1, ht_lt, hnz, ↓reduceDIte] at hdet
        rw [hmeas_stab ⟨k0.val * r + 1, ht_lt⟩ b] at hdet
        have hfin_k0 : (⟨k0.val * r + 1 - 1, by omega⟩ : Fin (D * r)) = ⟨k0.val * r, hk0r_lt⟩ := Fin.ext (by simp only; omega)
        rw [hfin_k0, hmeas_stab ⟨k0.val * r, hk0r_lt⟩ b] at hdet
        have hdata1 : (s1CircuitState layers xf (k0.val * r + 1 + 1)).1 b =
            (if hmod : (k0.val * r + 1) % r = 0 then
               if hk : (k0.val * r + 1) / r < D then transLayerStep layers xf ⟨(k0.val * r + 1) / r, hk⟩ (s1CircuitState layers xf (k0.val * r + 1)).1
               else (s1CircuitState layers xf (k0.val * r + 1)).1
             else (s1CircuitState layers xf (k0.val * r + 1)).1) b := by
          dsimp only [s1CircuitState]; simp only [ht_lt, ↓reduceDIte]
          exact (s1RoundStep_noiseless xf ⟨k0.val * r + 1, ht_lt⟩ b _ (hall_s1 _ b)).1
        rw [hdata1] at hdet
        by_cases hmod : (k0.val * r + 1) % r = 0
        · have hk : (k0.val * r + 1) / r < D := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr ht_lt
          simp only [hmod, hk, ↓reduceDIte] at hdet
          have hkr_ne : ((k0.val * r + 1) / r) * r ≠ k0.val * r := by
            have := Nat.div_add_mod (k0.val * r + 1) r; rw [hmod] at this; rw [Nat.mul_comm]; omega
          have hnt : ∀ b1 q1, xf (.transCNOT ⟨(k0.val * r + 1) / r, hk⟩ b1 q1) = (false, false) :=
            fun b1 q1 => hno_trans_neq ⟨(k0.val * r + 1) / r, hk⟩ b1 q1 (Or.inl (by simp only; exact hkr_ne))
          cases hc : (layers ⟨(k0.val * r + 1) / r, hk⟩).ctrlOf b with
          | none =>
            have htb : transLayerStep layers xf ⟨(k0.val * r + 1) / r, hk⟩ (s1CircuitState layers xf (k0.val * r + 1)).1 b =
                (s1CircuitState layers xf (k0.val * r + 1)).1 b := by
              funext q; dsimp only [transLayerStep]; rw [hc]; dsimp only; rw [hnt]; simp
            rw [htb, hc] at hdet; simp at hdet
          | some c =>
            have htb : transLayerStep layers xf ⟨(k0.val * r + 1) / r, hk⟩ (s1CircuitState layers xf (k0.val * r + 1)).1 b =
                fun q => xor ((s1CircuitState layers xf (k0.val * r + 1)).1 b q) ((s1CircuitState layers xf (k0.val * r + 1)).1 c q) := by
              funext q; dsimp only [transLayerStep]; rw [hc]; dsimp only; rw [hnt]; simp
            rw [htb, hc] at hdet; dsimp only at hdet; rw [hmeas_stab ⟨k0.val * r, hk0r_lt⟩ c] at hdet
            have hzxor : zStabOf (fun q => xor ((s1CircuitState layers xf (k0.val * r + 1)).1 b q) ((s1CircuitState layers xf (k0.val * r + 1)).1 c q)) fi =
                xor (zStabOf ((s1CircuitState layers xf (k0.val * r + 1)).1 b) fi) (zStabOf ((s1CircuitState layers xf (k0.val * r + 1)).1 c) fi) := by
              unfold zStabOf; rw [← xorFin_xor]; congr 1; funext l; cases s1ZDataNb d (allZFaces d)[fi.val] l <;> rfl
            rw [hzxor] at hdet
            generalize zStabOf ((s1CircuitState layers xf (k0.val * r + 1)).1 b) fi = a1 at hdet
            generalize zStabOf ((s1CircuitState layers xf (k0.val * r + 1)).1 c) fi = a2 at hdet
            cases a1 <;> cases a2 <;> simp at hdet
        · simp only [hmod, ↓reduceDIte] at hdet; simp at hdet
      · have hEqDr : k0.val * r + 1 = D * r := by omega
        dsimp only [s1SimDet, s1Detector] at hdet
        simp only [ht1, hEqDr, Nat.lt_irrefl, hDr_pos, ↓reduceDIte] at hdet
        have hrd : ∀ q, s1SimReadout layers xf b q = (s1CircuitState layers xf (D * r)).1 b q := by
          intro q; unfold s1SimReadout; rw [hall_read]; simp
        have hrd_stab : xorFin (fun l : Fin 4 => match s1ZDataNb d (allZFaces d)[fi.val] l with | some q => s1SimReadout layers xf b q | none => false) =
            zStabOf ((s1CircuitState layers xf (D * r)).1 b) fi := by
          unfold zStabOf; congr 1; funext l; cases s1ZDataNb d (allZFaces d)[fi.val] l with | none => rfl | some q => exact hrd q
        have hlast : s1SimMeasZ layers xf ⟨D * r - 1, by omega⟩ b fi = zStabOf ((s1CircuitState layers xf (D * r)).1 b) fi := by
          have := hmeas_stab ⟨D * r - 1, by omega⟩ b
          have hadd : D * r - 1 + 1 = D * r := by omega
          simpa [hadd] using this
        rw [hrd_stab, hlast] at hdet; simp at hdet
  | zAncReset t0 b0 _ | xAncReset t0 b0 _ | zCNOT t0 _ b0 _ | xCNOT t0 _ b0 _ | dataIdle t0 _ b0 _ | zAncMeas t0 b0 _ | dataIdleReset t0 b0 _ | dataIdleMeas t0 b0 _ =>
    all_goals exact hs1_aux t0 b0 htime hb_ne hctrl_ne hno_s1_neq (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)

/-- Spatial box predicates for data qubits and Z-faces. -/
def inDataBox {d : Nat} (xMin yMin : Nat) (q : Fin d × Fin d) : Prop :=
  xMin ≤ q.1.val ∧ q.1.val ≤ xMin + 1 ∧ yMin ≤ q.2.val ∧ q.2.val ≤ yMin + 1

def inZFaceBox {d : Nat} (xMin yMin : Nat) (f : ZFaceCoord d) : Prop :=
  2 * xMin ≤ f.rx2 + 1 ∧ f.rx2 ≤ 2 * xMin + 3 ∧ 2 * yMin ≤ f.ry2s ∧ f.ry2s ≤ 2 * yMin + 4

theorem s1ZDataNb_bounds {d : Nat} (f : ZFaceCoord d) (s : Fin 4) (q : Fin d × Fin d)
    (h : s1ZDataNb d f s = some q) :
    (2 * q.1.val + 1 = f.rx2 ∨ 2 * q.1.val = f.rx2 + 1) ∧
    (2 * q.2.val = f.ry2s ∨ 2 * q.2.val + 2 = f.ry2s) := by
  rcases s with ⟨v, hv⟩
  have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv4 with rfl | rfl | rfl | rfl
  · dsimp only [s1ZDataNb] at h
    by_cases h1 : 1 ≤ f.rx2
    · simp only [h1, ↓reduceIte] at h
      split at h
      · rename_i hcond; have hq := Option.some.inj h
        have hx : q.1.val = (f.rx2 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.1.val) hq.symm
        have hy : q.2.val = (f.ry2s + 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.2.val) hq.symm
        omega
      · cases h
    · simp only [h1, ↓reduceIte] at h; cases h
  · dsimp only [s1ZDataNb] at h; simp only at h
    split at h
    · rename_i hcond; have hq := Option.some.inj h
      have hx : q.1.val = (f.rx2 + 1) / 2 := congrArg (fun p : Fin d × Fin d => p.1.val) hq.symm
      have hy : q.2.val = (f.ry2s + 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.2.val) hq.symm
      omega
    · cases h
  · dsimp only [s1ZDataNb] at h
    by_cases h1 : 1 ≤ f.rx2
    · by_cases h2 : 1 ≤ f.ry2s
      · simp only [h1, h2, ↓reduceIte] at h
        split at h
        · rename_i hcond; have hq := Option.some.inj h
          have hx : q.1.val = (f.rx2 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.1.val) hq.symm
          have hy : q.2.val = (f.ry2s - 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.2.val) hq.symm
          omega
        · cases h
      · simp only [h1, h2, ↓reduceIte] at h; cases h
    · simp only [h1, ↓reduceIte] at h; cases h
  · dsimp only [s1ZDataNb] at h
    by_cases h2 : 1 ≤ f.ry2s
    · simp only [h2, ↓reduceIte] at h
      split at h
      · rename_i hcond; have hq := Option.some.inj h
        have hx : q.1.val = (f.rx2 + 1) / 2 := congrArg (fun p : Fin d × Fin d => p.1.val) hq.symm
        have hy : q.2.val = (f.ry2s - 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.2.val) hq.symm
        omega
      · cases h
    · simp only [h2, ↓reduceIte] at h; cases h

theorem s1XDataNb_bounds {d : Nat} (fX : XFaceCoord d) (s : Fin 4) (q : Fin d × Fin d)
    (h : s1XDataNb d fX s = some q) :
    (2 * q.1.val + 2 = fX.rx2s ∨ 2 * q.1.val = fX.rx2s) ∧
    (2 * q.2.val = fX.ry2s ∨ 2 * q.2.val + 2 = fX.ry2s) := by
  rcases s with ⟨v, hv⟩
  have hv4 : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv4 with rfl | rfl | rfl | rfl
  · dsimp only [s1XDataNb] at h
    by_cases h1 : 1 ≤ fX.rx2s
    · simp only [h1, ↓reduceIte] at h
      split at h
      · rename_i hcond; have hq := Option.some.inj h
        have hx : q.1.val = (fX.rx2s - 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.1.val) hq.symm
        have hy : q.2.val = (fX.ry2s + 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.2.val) hq.symm
        omega
      · cases h
    · simp only [h1, ↓reduceIte] at h; cases h
  · dsimp only [s1XDataNb] at h
    by_cases h1 : 1 ≤ fX.rx2s
    · by_cases h2 : 1 ≤ fX.ry2s
      · simp only [h1, h2, ↓reduceIte] at h
        split at h
        · rename_i hcond; have hq := Option.some.inj h
          have hx : q.1.val = (fX.rx2s - 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.1.val) hq.symm
          have hy : q.2.val = (fX.ry2s - 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.2.val) hq.symm
          omega
        · cases h
      · simp only [h1, h2, ↓reduceIte] at h; cases h
    · simp only [h1, ↓reduceIte] at h; cases h
  · dsimp only [s1XDataNb] at h; simp only at h
    split at h
    · rename_i hcond; have hq := Option.some.inj h
      have hx : q.1.val = (fX.rx2s + 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.1.val) hq.symm
      have hy : q.2.val = (fX.ry2s + 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.2.val) hq.symm
      omega
    · cases h
  · dsimp only [s1XDataNb] at h
    by_cases h2 : 1 ≤ fX.ry2s
    · simp only [h2, ↓reduceIte] at h
      split at h
      · rename_i hcond; have hq := Option.some.inj h
        have hx : q.1.val = (fX.rx2s + 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.1.val) hq.symm
        have hy : q.2.val = (fX.ry2s - 1 - 1) / 2 := congrArg (fun p : Fin d × Fin d => p.2.val) hq.symm
        omega
      · cases h
    · simp only [h2, ↓reduceIte] at h; cases h

theorem allZFaces_parity {d : Nat} (fi : Fin (allZFaces d).length) :
    ((allZFaces d)[fi.val]).rx2 % 2 = 1 ∧ ((allZFaces d)[fi.val]).ry2s % 2 = 0 := by
  generalize hf : (allZFaces d)[fi.val] = f
  have hmem : f ∈ allZFaces d := hf ▸ List.getElem_mem fi.isLt
  unfold allZFaces at hmem
  simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_map] at hmem
  rcases hmem with (⟨x, _, y, _, hif⟩ | ⟨i, _, hbot⟩) | ⟨i, _, htop⟩
  · split at hif
    · have heq := Option.some.inj hif; rw [← heq]; dsimp only; omega
    · cases hif
  · rw [← hbot]; dsimp only; omega
  · rw [← htop]; dsimp only; omega

theorem allXFaces_parity {d : Nat} (fxi : Fin (allXFaces d).length) :
    ((allXFaces d)[fxi.val]).rx2s % 2 = 0 ∧ ((allXFaces d)[fxi.val]).ry2s % 2 = 0 := by
  generalize hf : (allXFaces d)[fxi.val] = f
  have hmem : f ∈ allXFaces d := hf ▸ List.getElem_mem fxi.isLt
  unfold allXFaces at hmem
  simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_map] at hmem
  rcases hmem with (⟨x, _, y, _, hif⟩ | ⟨i, _, hleft⟩) | ⟨i, _, hright⟩
  · split at hif
    · have heq := Option.some.inj hif; rw [← heq]; dsimp only; omega
    · cases hif
  · rw [← hleft]; dsimp only; omega
  · rw [← hright]; dsimp only; omega

/-- Universal spatial-box preservation theorem: if `xf` only injects faults inside `(xMin, yMin)`'s
    2×2 data box and 3×3 Z-face box, then `data`, `readout`, `measZ`, and `s1SimDet` stay inside! -/
theorem single_det_box {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (loc : S1TCNotLoc D r m d) (pat : XBit2) :
    (∀ b q, s1SimReadout layers (singleXF loc pat) b q = true → inDataBox (locXMin loc) (locYMin loc) q) ∧
    (∀ t b fi, s1SimDet layers (singleXF loc pat) t b fi = true →
      inZFaceBox (locXMin loc) (locYMin loc) ((allZFaces d)[fi.val])) := by
  let xMin := locXMin loc
  let yMin := locYMin loc
  let xf := singleXF loc pat
  -- Verify `xf` satisfies box containment for every constructor of `S1TCNotLoc`:
  have hinit_box : ∀ b q, (xf (.dataInit b q)).1 = true → inDataBox xMin yMin q := by
    intro b q h; dsimp only [xf, singleXF] at h
    by_cases heq : S1TCNotLoc.dataInit b q = loc
    · subst heq; simp only [inDataBox, xMin, yMin, locXMin, locYMin]; omega
    · rw [beq_false_of_ne heq] at h; cases h
  have htrans_box : ∀ k b q, ((xf (.transCNOT k b q)).1 = true ∨ (xf (.transCNOT k b q)).2 = true) → inDataBox xMin yMin q := by
    intro k b q h; dsimp only [xf, singleXF] at h
    by_cases heq : S1TCNotLoc.transCNOT k b q = loc
    · subst heq; simp only [inDataBox, xMin, yMin, locXMin, locYMin]; omega
    · rw [beq_false_of_ne heq] at h; rcases h with h | h <;> cases h
  have hidle_box : ∀ t s b q, (xf (.dataIdle t s b q)).1 = true → inDataBox xMin yMin q := by
    intro t s b q h; dsimp only [xf, singleXF] at h
    by_cases heq : S1TCNotLoc.dataIdle t s b q = loc
    · subst heq; simp only [inDataBox, xMin, yMin, locXMin, locYMin]; omega
    · rw [beq_false_of_ne heq] at h; cases h
  have hidr_box : ∀ t b q, (xf (.dataIdleReset t b q)).1 = true → inDataBox xMin yMin q := by
    intro t b q h; dsimp only [xf, singleXF] at h
    by_cases heq : S1TCNotLoc.dataIdleReset t b q = loc
    · subst heq; simp only [inDataBox, xMin, yMin, locXMin, locYMin]; omega
    · rw [beq_false_of_ne heq] at h; cases h
  have hidm_box : ∀ t b q, (xf (.dataIdleMeas t b q)).1 = true → inDataBox xMin yMin q := by
    intro t b q h; dsimp only [xf, singleXF] at h
    by_cases heq : S1TCNotLoc.dataIdleMeas t b q = loc
    · subst heq; simp only [inDataBox, xMin, yMin, locXMin, locYMin]; omega
    · rw [beq_false_of_ne heq] at h; cases h
  have hread_box : ∀ b q, (xf (.dataReadout b q)).1 = true → inDataBox xMin yMin q := by
    intro b q h; dsimp only [xf, singleXF] at h
    by_cases heq : S1TCNotLoc.dataReadout b q = loc
    · subst heq; simp only [inDataBox, xMin, yMin, locXMin, locYMin]; omega
    · rw [beq_false_of_ne heq] at h; cases h
  have hzface_self : ∀ (fi : Fin (allZFaces d).length),
      inZFaceBox ((((allZFaces d)[fi.val]).rx2 - 1) / 2)
                 (if 2 ≤ ((allZFaces d)[fi.val]).ry2s then (((allZFaces d)[fi.val]).ry2s - 2) / 2 else 0)
                 ((allZFaces d)[fi.val]) := by
    intro fi
    have hpar := allZFaces_parity fi
    unfold inZFaceBox; split <;> omega
  have hzface_nb : ∀ (fi : Fin (allZFaces d).length) (s : Fin 4) (q : Fin d × Fin d),
      s1ZDataNb d ((allZFaces d)[fi.val]) s = some q →
      inDataBox ((((allZFaces d)[fi.val]).rx2 - 1) / 2)
                (if 2 ≤ ((allZFaces d)[fi.val]).ry2s then (((allZFaces d)[fi.val]).ry2s - 2) / 2 else 0) q := by
    intro fi s q hnb
    have hpar := allZFaces_parity fi
    have hb := s1ZDataNb_bounds ((allZFaces d)[fi.val]) s q hnb
    unfold inDataBox; split <;> omega
  have hxface_nb : ∀ (fxi : Fin (allXFaces d).length) (s : Fin 4) (q : Fin d × Fin d),
      s1XDataNb d ((allXFaces d)[fxi.val]) s = some q →
      inDataBox (if 2 ≤ ((allXFaces d)[fxi.val]).rx2s then (((allXFaces d)[fxi.val]).rx2s - 2) / 2 else 0)
                (if 2 ≤ ((allXFaces d)[fxi.val]).ry2s then (((allXFaces d)[fxi.val]).ry2s - 2) / 2 else 0) q := by
    intro fxi s q hnb
    have hpar := allXFaces_parity fxi
    have hb := s1XDataNb_bounds ((allXFaces d)[fxi.val]) s q hnb
    unfold inDataBox; split <;> split <;> omega
  have hzr_box : ∀ t b fi, (xf (.zAncReset t b fi)).1 = true → inZFaceBox xMin yMin ((allZFaces d)[fi.val]) := by
    intro t b fi h; dsimp only [xf, singleXF] at h
    by_cases heq : S1TCNotLoc.zAncReset t b fi = loc
    · subst heq; exact hzface_self fi
    · rw [beq_false_of_ne heq] at h; cases h
  have hzm_box : ∀ t b fi, (xf (.zAncMeas t b fi)).1 = true → inZFaceBox xMin yMin ((allZFaces d)[fi.val]) := by
    intro t b fi h; dsimp only [xf, singleXF] at h
    by_cases heq : S1TCNotLoc.zAncMeas t b fi = loc
    · subst heq; exact hzface_self fi
    · rw [beq_false_of_ne heq] at h; cases h
  have hzc_box : ∀ t s b fi, ((xf (.zCNOT t s b fi)).1 = true ∨ (xf (.zCNOT t s b fi)).2 = true) →
      inZFaceBox xMin yMin ((allZFaces d)[fi.val]) ∧
      (∀ q, s1ZDataNb d ((allZFaces d)[fi.val]) s = some q → inDataBox xMin yMin q) := by
    intro t s b fi h; dsimp only [xf, singleXF] at h
    by_cases heq : S1TCNotLoc.zCNOT t s b fi = loc
    · subst heq; exact ⟨hzface_self fi, fun q hnb => hzface_nb fi s q hnb⟩
    · rw [beq_false_of_ne heq] at h; rcases h with h | h <;> cases h
  have hxr_box : ∀ t b fxi, (xf (.xAncReset t b fxi)).1 = true →
      ∀ s q, s1XDataNb d ((allXFaces d)[fxi.val]) s = some q → inDataBox xMin yMin q := by
    intro t b fxi h; dsimp only [xf, singleXF] at h
    by_cases heq : S1TCNotLoc.xAncReset t b fxi = loc
    · subst heq; exact fun s q hnb => hxface_nb fxi s q hnb
    · rw [beq_false_of_ne heq] at h; cases h
  have hxc_box : ∀ t s b fxi, ((xf (.xCNOT t s b fxi)).1 = true ∨ (xf (.xCNOT t s b fxi)).2 = true) →
      ∀ s' q, s1XDataNb d ((allXFaces d)[fxi.val]) s' = some q → inDataBox xMin yMin q := by
    intro t s b fxi h; dsimp only [xf, singleXF] at h
    by_cases heq : S1TCNotLoc.xCNOT t s b fxi = loc
    · subst heq; exact fun s' q hnb => hxface_nb fxi s' q hnb
    · rw [beq_false_of_ne heq] at h; rcases h with h | h <;> cases h
  -- Preserve box through one CNOT layer `s1CNOTLayer`
  have hlayer_box : ∀ (t : Fin (D * r)) (b : Fin m) (s : Fin 4)
      (st : (Fin d × Fin d → Bool) × (Fin (allZFaces d).length → Bool) × (Fin (allXFaces d).length → Bool)),
      (∀ q, st.1 q = true → inDataBox xMin yMin q) →
      (∀ fi, st.2.1 fi = true → inZFaceBox xMin yMin ((allZFaces d)[fi.val])) →
      (∀ fxi, st.2.2 fxi = true → ∀ s' q, s1XDataNb d ((allXFaces d)[fxi.val]) s' = some q → inDataBox xMin yMin q) →
      (∀ q, (s1CNOTLayer xf t b s st).1 q = true → inDataBox xMin yMin q) ∧
      (∀ fi, (s1CNOTLayer xf t b s st).2.1 fi = true → inZFaceBox xMin yMin ((allZFaces d)[fi.val])) ∧
      (∀ fxi, (s1CNOTLayer xf t b s st).2.2 fxi = true → ∀ s' q, s1XDataNb d ((allXFaces d)[fxi.val]) s' = some q → inDataBox xMin yMin q) := by
    intro t b s ⟨dt, za, xa⟩ hdt hza hxa
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      dsimp only [s1CNOTLayer] at hq
      by_cases h1 : dt q = true
      · exact hdt q h1
      · by_cases h2 : (if isDataIdleStep d s q then (xf (.dataIdle t s b q)).1 else false) = true
        · split at h2
          · exact hidle_box t s b q h2
          · cases h2
        · have h1f : dt q = false := by cases h' : dt q <;> simp_all
          have h2f : (if isDataIdleStep d s q then (xf (.dataIdle t s b q)).1 else false) = false := by
            cases h' : (if isDataIdleStep d s q then (xf (.dataIdle t s b q)).1 else false) <;> simp_all
          rw [h1f, h2f, Bool.false_xor, Bool.xor_false] at hq
          by_cases h3 : xorFin (fun fxi : Fin (allXFaces d).length =>
              if s1XDataNb d ((allXFaces d)[fxi.val]) s == some q then xor (xa fxi) (xf (.xCNOT t s b fxi)).2 else false) = true
          · obtain ⟨fxi, hfxi⟩ := xorFin_eq_true_exists _ h3
            split at hfxi
            · rename_i hnb
              have hnb' : s1XDataNb d ((allXFaces d)[fxi.val]) s = some q := beq_iff_eq.mp hnb
              cases hxa_b : xa fxi
              · rw [hxa_b, Bool.false_xor] at hfxi
                exact hxc_box t s b fxi (Or.inr hfxi) s q hnb'
              · exact hxa fxi hxa_b s q hnb'
            · cases hfxi
          · have h3f : xorFin (fun fxi : Fin (allXFaces d).length =>
                if s1XDataNb d ((allXFaces d)[fxi.val]) s == some q then xor (xa fxi) (xf (.xCNOT t s b fxi)).2 else false) = false := by
              cases h' : xorFin (fun fxi : Fin (allXFaces d).length =>
                if s1XDataNb d ((allXFaces d)[fxi.val]) s == some q then xor (xa fxi) (xf (.xCNOT t s b fxi)).2 else false) <;> simp_all
            rw [h3f, Bool.false_xor] at hq
            obtain ⟨fi, hfi⟩ := xorFin_eq_true_exists _ hq
            split at hfi
            · rename_i hnb
              exact (hzc_box t s b fi (Or.inl hfi)).2 q (beq_iff_eq.mp hnb)
            · cases hfi
    · intro fi hfi
      dsimp only [s1CNOTLayer] at hfi
      by_cases h1 : za fi = true
      · exact hza fi h1
      · by_cases h2 : (xf (.zCNOT t s b fi)).2 = true
        · exact (hzc_box t s b fi (Or.inr h2)).1
        · have h1f : za fi = false := by cases h' : za fi <;> simp_all
          have h2f : (xf (.zCNOT t s b fi)).2 = false := by cases h' : (xf (.zCNOT t s b fi)).2 <;> simp_all
          rw [h1f, h2f, Bool.false_xor, Bool.xor_false] at hfi
          cases hnb : s1ZDataNb d ((allZFaces d)[fi.val]) s with
          | none => rw [hnb] at hfi; cases hfi
          | some q =>
            rw [hnb] at hfi
            have hqb := hdt q hfi
            have hzb := s1ZDataNb_bounds ((allZFaces d)[fi.val]) s q hnb
            unfold inDataBox at hqb; unfold inZFaceBox; omega
    · intro fxi hfxi
      dsimp only [s1CNOTLayer] at hfxi
      cases h1 : xa fxi
      · rw [h1, Bool.false_xor] at hfxi; exact hxc_box t s b fxi (Or.inl hfxi)
      · exact hxa fxi h1
  -- Preserve box through `s1RoundStep` and `s1CircuitState`
  have hround_box : ∀ (t : Fin (D * r)) (b : Fin m) (data0 : Fin d × Fin d → Bool),
      (∀ q, data0 q = true → inDataBox xMin yMin q) →
      (∀ q, (s1RoundStep xf t b data0).1 q = true → inDataBox xMin yMin q) ∧
      (∀ fi, (s1RoundStep xf t b data0).2 fi = true → inZFaceBox xMin yMin ((allZFaces d)[fi.val])) := by
    intro t b data0 h0
    have hd0_box : ∀ q, xor (data0 q) (xf (.dataIdleReset t b q)).1 = true → inDataBox xMin yMin q := by
      intro q hq
      cases h1 : data0 q
      · rw [h1, Bool.false_xor] at hq; exact hidr_box t b q hq
      · exact h0 q h1
    have s0 := hlayer_box t b ⟨0, by omega⟩
      (fun q => xor (data0 q) (xf (.dataIdleReset t b q)).1, fun fi => (xf (.zAncReset t b fi)).1, fun fxi => (xf (.xAncReset t b fxi)).1)
      hd0_box (hzr_box t b) (hxr_box t b)
    have s1 := hlayer_box t b ⟨1, by omega⟩ _ s0.1 s0.2.1 s0.2.2
    have s2 := hlayer_box t b ⟨2, by omega⟩ _ s1.1 s1.2.1 s1.2.2
    have s3 := hlayer_box t b ⟨3, by omega⟩ _ s2.1 s2.2.1 s2.2.2
    refine ⟨fun q hq => ?_, fun fi hfi => ?_⟩
    · dsimp only [s1RoundStep] at hq
      cases hm : (xf (.dataIdleMeas t b q)).1
      · rw [hm, Bool.xor_false] at hq; exact s3.1 q hq
      · exact hidm_box t b q hm
    · dsimp only [s1RoundStep] at hfi
      cases hm : (xf (.zAncMeas t b fi)).1
      · rw [hm, Bool.xor_false] at hfi; exact s3.2.1 fi hfi
      · exact hzm_box t b fi hm
  have hstate_box : ∀ T : Nat,
      (∀ b q, (s1CircuitState layers xf T).1 b q = true → inDataBox xMin yMin q) ∧
      (∀ t' b fi, (s1CircuitState layers xf T).2 t' b fi = true → inZFaceBox xMin yMin ((allZFaces d)[fi.val])) := by
    intro T
    induction T with
    | zero => exact ⟨hinit_box, fun _ _ _ h => by cases h⟩
    | succ T' ih =>
      dsimp only [s1CircuitState]
      split
      · rename_i hT
        have hdin_box : ∀ b q,
            (if hmod : T' % r = 0 then if hk : T' / r < D then transLayerStep layers xf ⟨T' / r, hk⟩ (s1CircuitState layers xf T').1 else (s1CircuitState layers xf T').1 else (s1CircuitState layers xf T').1) b q = true →
            inDataBox xMin yMin q := by
          intro b q hq
          by_cases hmod : T' % r = 0
          · by_cases hk : T' / r < D
            · simp only [hmod, hk, ↓reduceDIte] at hq
              dsimp only [transLayerStep] at hq
              cases hc : (layers ⟨T' / r, hk⟩).ctrlOf b with
              | none =>
                rw [hc] at hq; dsimp only at hq
                cases h1 : (s1CircuitState layers xf T').1 b q
                · rw [h1, Bool.false_xor] at hq; exact htrans_box ⟨T' / r, hk⟩ b q (Or.inl hq)
                · exact ih.1 b q h1
              | some c =>
                rw [hc] at hq; dsimp only at hq
                cases h1 : (s1CircuitState layers xf T').1 b q
                · cases h2 : (s1CircuitState layers xf T').1 c q
                  · rw [h1, h2] at hq; simp at hq; exact htrans_box ⟨T' / r, hk⟩ c q (Or.inr hq)
                  · exact ih.1 c q h2
                · exact ih.1 b q h1
            · simp only [hmod, hk, ↓reduceDIte] at hq; exact ih.1 b q hq
          · simp only [hmod, ↓reduceDIte] at hq; exact ih.1 b q hq
        constructor
        · intro b q hq; exact (hround_box ⟨T', hT⟩ b _ (hdin_box b)).1 q hq
        · intro t' b fi hfi
          by_cases hteq : t' = T'
          · simp only [hteq, ↓reduceIte] at hfi; exact (hround_box ⟨T', hT⟩ b _ (hdin_box b)).2 fi hfi
          · simp only [hteq, ↓reduceIte] at hfi; exact ih.2 t' b fi hfi
      · exact ih
  have hro_box : ∀ b q, s1SimReadout layers xf b q = true → inDataBox xMin yMin q := by
    intro b q hq; unfold s1SimReadout at hq
    cases h1 : (s1CircuitState layers xf (D * r)).1 b q
    · rw [h1, Bool.false_xor] at hq; exact hread_box b q hq
    · exact (hstate_box (D * r)).1 b q h1
  refine ⟨hro_box, fun t b fi hdet => ?_⟩
  have hm_box : ∀ (t0 : Fin (D * r)) (b0 : Fin m), s1SimMeasZ layers xf t0 b0 fi = true →
      inZFaceBox xMin yMin ((allZFaces d)[fi.val]) :=
    fun t0 b0 hm => (hstate_box (D * r)).2 t0.val b0 fi hm
  dsimp only [s1SimDet, s1Detector] at hdet
  split at hdet
  · split at hdet
    · exact hm_box _ b hdet
    · split at hdet
      · split at hdet
        · cases h1 : s1SimMeasZ layers xf _ b fi
          · cases h2 : s1SimMeasZ layers xf _ b fi
            · rw [h1, h2] at hdet; simp at hdet
              cases hc : (layers _).ctrlOf b with
              | none => rw [hc] at hdet; cases hdet
              | some c => rw [hc] at hdet; exact hm_box _ c hdet
            · exact hm_box _ b h2
          · exact hm_box _ b h1
        · cases h1 : s1SimMeasZ layers xf _ b fi
          · rw [h1, Bool.false_xor] at hdet; exact hm_box _ b hdet
          · exact hm_box _ b h1
      · cases h1 : s1SimMeasZ layers xf _ b fi
        · rw [h1, Bool.false_xor] at hdet; exact hm_box _ b hdet
        · exact hm_box _ b h1
  · have hrd_box_f : xorFin (fun l : Fin 4 => match s1ZDataNb d (allZFaces d)[fi.val] l with | some q => s1SimReadout layers xf b q | none => false) = true →
        inZFaceBox xMin yMin ((allZFaces d)[fi.val]) := by
      intro hrf
      obtain ⟨l, hl⟩ := xorFin_eq_true_exists _ hrf
      cases hnb : s1ZDataNb d (allZFaces d)[fi.val] l with
      | none => rw [hnb] at hl; cases hl
      | some q =>
        rw [hnb] at hl
        have hqb := hro_box b q hl
        have hzb := s1ZDataNb_bounds (allZFaces d)[fi.val] l q hnb
        unfold inDataBox at hqb; unfold inZFaceBox; omega
    split at hdet
    · cases h1 : s1SimMeasZ layers xf _ b fi
      · rw [h1, Bool.xor_false] at hdet; exact hrd_box_f hdet
      · exact hm_box _ b h1
    · exact hrd_box_f hdet

/-! ## Section 4: CSS Z-Detector Hypergraph, Degree/Weight Bounds, and Logical Failure Reduction -/

/-- Enumeration of all physical fault locations `S1TCNotLoc D r m d`. -/
def allS1Locs (D r m d : Nat) : List (S1TCNotLoc D r m d) :=
  let qs : List (Fin d × Fin d) := (List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))
  let l1 := (List.finRange m).flatMap (fun b => qs.map (fun q => S1TCNotLoc.dataInit b q))
  let l2 := (List.finRange D).flatMap (fun k => (List.finRange m).flatMap (fun b => qs.map (fun q => S1TCNotLoc.transCNOT k b q)))
  let l3 := (List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => (List.finRange (allZFaces d).length).map (fun fi => S1TCNotLoc.zAncReset t b fi)))
  let l4 := (List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => (List.finRange (allXFaces d).length).map (fun fxi => S1TCNotLoc.xAncReset t b fxi)))
  let l5 := (List.finRange (D * r)).flatMap (fun t => (List.finRange 4).flatMap (fun s => (List.finRange m).flatMap (fun b => (List.finRange (allZFaces d).length).map (fun fi => S1TCNotLoc.zCNOT t s b fi))))
  let l6 := (List.finRange (D * r)).flatMap (fun t => (List.finRange 4).flatMap (fun s => (List.finRange m).flatMap (fun b => (List.finRange (allXFaces d).length).map (fun fxi => S1TCNotLoc.xCNOT t s b fxi))))
  let l7 := (List.finRange (D * r)).flatMap (fun t => (List.finRange 4).flatMap (fun s => (List.finRange m).flatMap (fun b => qs.map (fun q => S1TCNotLoc.dataIdle t s b q))))
  let l8 := (List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => (List.finRange (allZFaces d).length).map (fun fi => S1TCNotLoc.zAncMeas t b fi)))
  let l9 := (List.finRange m).flatMap (fun b => qs.map (fun q => S1TCNotLoc.dataReadout b q))
  let l10 := (List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => qs.map (fun q => S1TCNotLoc.dataIdleReset t b q)))
  let l11 := (List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => qs.map (fun q => S1TCNotLoc.dataIdleMeas t b q)))
  ((((((((((l1 ++ l2) ++ l3) ++ l4) ++ l5) ++ l6) ++ l7) ++ l8) ++ l9) ++ l10) ++ l11)

theorem mem_allS1Locs {D r m d : Nat} (loc : S1TCNotLoc D r m d) : loc ∈ allS1Locs D r m d := by
  have hq_mem : ∀ q : Fin d × Fin d, q ∈ (List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y))) := by
    intro ⟨x, y⟩; simp [List.mem_flatMap, List.mem_map, List.mem_finRange]
  unfold allS1Locs
  cases loc <;> simp [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, hq_mem]

/-- Helper: `Nodup` for `flatMap` over disjoint injective families. -/
theorem nodup_flatMap_disj {α β : Type} (l : List α) (f : α → List β)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ b ∈ f a1, b ∉ f a2) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ih hl.2 (fun x hx => hf x (by simp [hx])) (fun a1 h1 a2 h2 hne => hdisj a1 (by simp [h1]) a2 (by simp [h2]) hne), ?_⟩
    intro b hb1 b2 hb2 heq
    subst heq
    rw [List.mem_flatMap] at hb2
    obtain ⟨a2, ha2, hba2⟩ := hb2
    have hne : a ≠ a2 := fun h => hl.1 (h ▸ ha2)
    exact hdisj a (by simp) a2 (by simp [ha2]) hne b hb1 hba2

theorem nodup_map_inj {α β : Type} (l : List α) (f : α → β) (hl : l.Nodup)
    (hinj : ∀ a1 a2, f a1 = f a2 → a1 = a2) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hm; rcases List.mem_map.mp hm with ⟨a2, ha2, heq⟩
    exact hl.1 ((hinj a2 a heq) ▸ ha2)

/-- Constructor tag `0..8` for disjointness of `allS1Locs`. -/
def locTag {D r m d : Nat} : S1TCNotLoc D r m d → Nat
  | .dataInit _ _        => 0
  | .transCNOT _ _ _     => 1
  | .zAncReset _ _ _     => 2
  | .xAncReset _ _ _     => 3
  | .zCNOT _ _ _ _       => 4
  | .xCNOT _ _ _ _       => 5
  | .dataIdle _ _ _ _    => 6
  | .zAncMeas _ _ _      => 7
  | .dataReadout _ _     => 8
  | .dataIdleReset _ _ _ => 9
  | .dataIdleMeas _ _ _  => 10

theorem nodup_append_of_tag {α : Type} (tag : α → Nat) (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hdisj : ∀ a ∈ l1, ∀ b ∈ l2, tag a ≠ tag b) : (l1 ++ l2).Nodup := by
  rw [List.nodup_append]
  exact ⟨h1, h2, fun a ha b hb heq => hdisj a ha b hb (congrArg tag heq)⟩

theorem nodup_allS1Locs (D r m d : Nat) : (allS1Locs D r m d).Nodup := by
  have hqs : ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange d)
    · intro x _; exact nodup_map_inj _ _ (List.nodup_finRange d) (fun _ _ h => (Prod.mk.inj h).2)
    · intro x1 _ x2 _ hne p hp1 hp2
      simp only [List.mem_map] at hp1 hp2
      obtain ⟨y1, _, rfl⟩ := hp1; obtain ⟨y2, _, h2⟩ := hp2
      exact hne (Prod.mk.inj h2).1.symm
  unfold allS1Locs
  have hnd1 : ((List.finRange m).flatMap (fun b => ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).map (fun q => S1TCNotLoc.dataInit (D := D) (r := r) b q))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange m)
    · intro b _; exact nodup_map_inj _ _ hqs (fun _ _ h => by cases h; rfl)
    · intro b1 _ b2 _ hne _ h1 h2; simp only [List.mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; cases h2; exact hne rfl
  have hnd2 : ((List.finRange D).flatMap (fun k => (List.finRange m).flatMap (fun b => ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).map (fun q => S1TCNotLoc.transCNOT (r := r) k b q)))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange D)
    · intro k _; apply nodup_flatMap_disj _ _ (List.nodup_finRange m)
      · intro b _; exact nodup_map_inj _ _ hqs (fun _ _ h => by cases h; rfl)
      · intro b1 _ b2 _ hne _ h1 h2; simp only [List.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; cases h2; exact hne rfl
    · intro k1 _ k2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h2⟩ := h2; cases h2; exact hne rfl
  have hnd3 : ((List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => (List.finRange (allZFaces d).length).map (fun fi => S1TCNotLoc.zAncReset t b fi)))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange _)
    · intro t _; apply nodup_flatMap_disj _ _ (List.nodup_finRange m)
      · intro b _; exact nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h => by cases h; rfl)
      · intro b1 _ b2 _ hne _ h1 h2; simp only [List.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; cases h2; exact hne rfl
    · intro t1 _ t2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h2⟩ := h2; cases h2; exact hne rfl
  have hnd4 : ((List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => (List.finRange (allXFaces d).length).map (fun fxi => S1TCNotLoc.xAncReset t b fxi)))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange _)
    · intro t _; apply nodup_flatMap_disj _ _ (List.nodup_finRange m)
      · intro b _; exact nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h => by cases h; rfl)
      · intro b1 _ b2 _ hne _ h1 h2; simp only [List.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; cases h2; exact hne rfl
    · intro t1 _ t2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h2⟩ := h2; cases h2; exact hne rfl
  have hnd5 : ((List.finRange (D * r)).flatMap (fun t => (List.finRange 4).flatMap (fun s => (List.finRange m).flatMap (fun b => (List.finRange (allZFaces d).length).map (fun fi => S1TCNotLoc.zCNOT t s b fi))))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange _)
    · intro t _; apply nodup_flatMap_disj _ _ (List.nodup_finRange 4)
      · intro s _; apply nodup_flatMap_disj _ _ (List.nodup_finRange m)
        · intro b _; exact nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h => by cases h; rfl)
        · intro b1 _ b2 _ hne _ h1 h2; simp only [List.mem_map] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; cases h2; exact hne rfl
      · intro s1 _ s2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
        obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h2⟩ := h2; cases h2; exact hne rfl
    · intro t1 _ t2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, h2⟩ := h2; cases h2; exact hne rfl
  have hnd6 : ((List.finRange (D * r)).flatMap (fun t => (List.finRange 4).flatMap (fun s => (List.finRange m).flatMap (fun b => (List.finRange (allXFaces d).length).map (fun fxi => S1TCNotLoc.xCNOT t s b fxi))))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange _)
    · intro t _; apply nodup_flatMap_disj _ _ (List.nodup_finRange 4)
      · intro s _; apply nodup_flatMap_disj _ _ (List.nodup_finRange m)
        · intro b _; exact nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h => by cases h; rfl)
        · intro b1 _ b2 _ hne _ h1 h2; simp only [List.mem_map] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; cases h2; exact hne rfl
      · intro s1 _ s2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
        obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h2⟩ := h2; cases h2; exact hne rfl
    · intro t1 _ t2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, h2⟩ := h2; cases h2; exact hne rfl
  have hnd7 : ((List.finRange (D * r)).flatMap (fun t => (List.finRange 4).flatMap (fun s => (List.finRange m).flatMap (fun b => ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).map (fun q => S1TCNotLoc.dataIdle t s b q))))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange _)
    · intro t _; apply nodup_flatMap_disj _ _ (List.nodup_finRange 4)
      · intro s _; apply nodup_flatMap_disj _ _ (List.nodup_finRange m)
        · intro b _; exact nodup_map_inj _ _ hqs (fun _ _ h => by cases h; rfl)
        · intro b1 _ b2 _ hne _ h1 h2; simp only [List.mem_map] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; cases h2; exact hne rfl
      · intro s1 _ s2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
        obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h2⟩ := h2; cases h2; exact hne rfl
    · intro t1 _ t2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, h2⟩ := h2; cases h2; exact hne rfl
  have hnd8 : ((List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => (List.finRange (allZFaces d).length).map (fun fi => S1TCNotLoc.zAncMeas t b fi)))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange _)
    · intro t _; apply nodup_flatMap_disj _ _ (List.nodup_finRange m)
      · intro b _; exact nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h => by cases h; rfl)
      · intro b1 _ b2 _ hne _ h1 h2; simp only [List.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; cases h2; exact hne rfl
    · intro t1 _ t2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h2⟩ := h2; cases h2; exact hne rfl
  have hnd9 : ((List.finRange m).flatMap (fun b => ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).map (fun q => S1TCNotLoc.dataReadout (D := D) (r := r) b q))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange m)
    · intro b _; exact nodup_map_inj _ _ hqs (fun _ _ h => by cases h; rfl)
    · intro b1 _ b2 _ hne _ h1 h2; simp only [List.mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; cases h2; exact hne rfl
  have hnd10 : ((List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).map (fun q => S1TCNotLoc.dataIdleReset t b q)))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange _)
    · intro t _; apply nodup_flatMap_disj _ _ (List.nodup_finRange m)
      · intro b _; exact nodup_map_inj _ _ hqs (fun _ _ h => by cases h; rfl)
      · intro b1 _ b2 _ hne _ h1 h2; simp only [List.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; cases h2; exact hne rfl
    · intro t1 _ t2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h2⟩ := h2; cases h2; exact hne rfl
  have hnd11 : ((List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).map (fun q => S1TCNotLoc.dataIdleMeas t b q)))).Nodup := by
    apply nodup_flatMap_disj _ _ (List.nodup_finRange _)
    · intro t _; apply nodup_flatMap_disj _ _ (List.nodup_finRange m)
      · intro b _; exact nodup_map_inj _ _ hqs (fun _ _ h => by cases h; rfl)
      · intro b1 _ b2 _ hne _ h1 h2; simp only [List.mem_map] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; cases h2; exact hne rfl
    · intro t1 _ t2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
      obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h2⟩ := h2; cases h2; exact hne rfl
  -- Combine with `nodup_append_of_tag` (left-associated `l1 ++ l2 ++ ... ++ l11`)
  have ht1 : ∀ a ∈ (List.finRange m).flatMap (fun b => ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).map (fun q => S1TCNotLoc.dataInit (D := D) (r := r) b q)), locTag a < 1 := by
    intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha; obtain ⟨_, _, _, _, rfl⟩ := ha; simp [locTag]
  have ht2 : ∀ a ∈ (List.finRange D).flatMap (fun k => (List.finRange m).flatMap (fun b => ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).map (fun q => S1TCNotLoc.transCNOT (r := r) k b q))), locTag a = 1 := by
    intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha; obtain ⟨_, _, _, _, _, _, rfl⟩ := ha; rfl
  have ht3 : ∀ a ∈ (List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => (List.finRange (allZFaces d).length).map (fun fi => S1TCNotLoc.zAncReset t b fi))), locTag a = 2 := by
    intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha; obtain ⟨_, _, _, _, _, _, rfl⟩ := ha; rfl
  have ht4 : ∀ a ∈ (List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => (List.finRange (allXFaces d).length).map (fun fxi => S1TCNotLoc.xAncReset t b fxi))), locTag a = 3 := by
    intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha; obtain ⟨_, _, _, _, _, _, rfl⟩ := ha; rfl
  have ht5 : ∀ a ∈ (List.finRange (D * r)).flatMap (fun t => (List.finRange 4).flatMap (fun s => (List.finRange m).flatMap (fun b => (List.finRange (allZFaces d).length).map (fun fi => S1TCNotLoc.zCNOT t s b fi)))), locTag a = 4 := by
    intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha; obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := ha; rfl
  have ht6 : ∀ a ∈ (List.finRange (D * r)).flatMap (fun t => (List.finRange 4).flatMap (fun s => (List.finRange m).flatMap (fun b => (List.finRange (allXFaces d).length).map (fun fxi => S1TCNotLoc.xCNOT t s b fxi)))), locTag a = 5 := by
    intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha; obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := ha; rfl
  have ht7 : ∀ a ∈ (List.finRange (D * r)).flatMap (fun t => (List.finRange 4).flatMap (fun s => (List.finRange m).flatMap (fun b => ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).map (fun q => S1TCNotLoc.dataIdle t s b q)))), locTag a = 6 := by
    intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha; obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := ha; rfl
  have ht8 : ∀ a ∈ (List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => (List.finRange (allZFaces d).length).map (fun fi => S1TCNotLoc.zAncMeas t b fi))), locTag a = 7 := by
    intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha; obtain ⟨_, _, _, _, _, _, rfl⟩ := ha; rfl
  have ht9 : ∀ a ∈ (List.finRange m).flatMap (fun b => ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).map (fun q => S1TCNotLoc.dataReadout (D := D) (r := r) b q)), locTag a = 8 := by
    intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha; obtain ⟨_, _, _, _, rfl⟩ := ha; rfl
  have ht10 : ∀ a ∈ (List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).map (fun q => S1TCNotLoc.dataIdleReset t b q))), locTag a = 9 := by
    intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha; obtain ⟨_, _, _, _, _, _, rfl⟩ := ha; rfl
  have ht11 : ∀ a ∈ (List.finRange (D * r)).flatMap (fun t => (List.finRange m).flatMap (fun b => ((List.finRange d).flatMap (fun x => (List.finRange d).map (fun y => (x, y)))).map (fun q => S1TCNotLoc.dataIdleMeas t b q))), locTag a = 10 := by
    intro a ha; simp only [List.mem_flatMap, List.mem_map] at ha; obtain ⟨_, _, _, _, _, _, rfl⟩ := ha; rfl
  have htag_lt : ∀ (k : Nat) (l1 l2 : List (S1TCNotLoc D r m d)),
      (∀ a ∈ l1, locTag a < k) → (∀ b ∈ l2, locTag b = k) →
      l1.Nodup → l2.Nodup → (l1 ++ l2).Nodup ∧ ∀ a ∈ l1 ++ l2, locTag a < k + 1 := by
    intro k l1 l2 h1 h2 hn1 hn2
    refine ⟨nodup_append_of_tag locTag l1 l2 hn1 hn2 (fun a ha b hb => by have := h1 a ha; have := h2 b hb; omega), ?_⟩
    intro a ha; rcases List.mem_append.mp ha with ha1 | ha2
    · have := h1 a ha1; omega
    · have := h2 a ha2; omega
  have c12 := htag_lt 1 _ _ ht1 ht2 hnd1 hnd2
  have c13 := htag_lt 2 _ _ c12.2 ht3 c12.1 hnd3
  have c14 := htag_lt 3 _ _ c13.2 ht4 c13.1 hnd4
  have c15 := htag_lt 4 _ _ c14.2 ht5 c14.1 hnd5
  have c16 := htag_lt 5 _ _ c15.2 ht6 c15.1 hnd6
  have c17 := htag_lt 6 _ _ c16.2 ht7 c16.1 hnd7
  have c18 := htag_lt 7 _ _ c17.2 ht8 c17.1 hnd8
  have c19 := htag_lt 8 _ _ c18.2 ht9 c18.1 hnd9
  have c110 := htag_lt 9 _ _ c19.2 ht10 c19.1 hnd10
  exact (htag_lt 10 _ _ c110.2 ht11 c110.1 hnd11).1

/-- Interior detector coordinate `(t, b, fi)`. -/
abbrev IntDet (D r m d : Nat) := Fin (D * r + 1) × Fin m × Fin (allZFaces d).length

def allIntDets (D r m d : Nat) : List (IntDet D r m d) :=
  (List.finRange (D * r + 1)).flatMap (fun t =>
    (List.finRange m).flatMap (fun b =>
      (List.finRange (allZFaces d).length).map (fun fi => (t, b, fi))))

theorem mem_allIntDets {D r m d : Nat} (v : IntDet D r m d) : v ∈ allIntDets D r m d := by
  rcases v with ⟨t, b, fi⟩
  simp [allIntDets, List.mem_flatMap, List.mem_map, List.mem_finRange]

theorem nodup_allIntDets (D r m d : Nat) : (allIntDets D r m d).Nodup := by
  unfold allIntDets
  apply nodup_flatMap_disj _ _ (List.nodup_finRange _)
  · intro t _; apply nodup_flatMap_disj _ _ (List.nodup_finRange m)
    · intro b _; exact nodup_map_inj _ _ (List.nodup_finRange _) (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
    · intro b1 _ b2 _ hne _ h1 h2; simp only [List.mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hne (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
  · intro t1 _ t2 _ hne _ h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h2⟩ := h2; exact hne (Prod.mk.inj h2).1.symm

/-- Number of interior detectors `N_int = (allIntDets D r m d).length`.
    Vertices `Fin (2 * N_int)` have `0..N_int - 1` as interior detectors and `N_int..2*N_int - 1`
    as virtual boundary vertices `bdry(v)`. -/
abbrev s1NumInt (D r m d : Nat) : Nat := (allIntDets D r m d).length
abbrev s1NumVerts (D r m d : Nat) : Nat := 2 * s1NumInt D r m d

/-- Boundary predicate `B : Fin (2 * N_int) → Bool`: `true` iff `N_int ≤ v.val`. -/
def s1Bdry (D r m d : Nat) : Fin (s1NumVerts D r m d) → Bool :=
  fun v => decide (s1NumInt D r m d ≤ v.val)

/-- The 3 non-trivial 2-qubit X-fault patterns. -/
def nonTrivXPatterns : List XBit2 := [(true, false), (false, true), (true, true)]

/-- Elementary fault mechanism: `(locIdx, pat)` where `locIdx : Fin (allS1Locs D r m d).length`
    and `pat ∈ nonTrivXPatterns` with at least one fired interior detector. -/
def allElemMechs {D r m d : Nat} (layers : Fin D → TransversalMatching m) :
    List (Fin (allS1Locs D r m d).length × XBit2) :=
  ((List.finRange (allS1Locs D r m d).length).flatMap (fun li =>
    nonTrivXPatterns.map (fun pat => (li, pat)))).filter (fun mp =>
      let loc := (allS1Locs D r m d)[mp.1.val]
      (List.finRange (s1NumInt D r m d)).any (fun vi =>
        let (t, b, fi) := (allIntDets D r m d)[vi.val]
        s1SimDet layers (singleXF loc mp.2) t b fi))

/-- Interior detector vertices fired by elementary mechanism `(loc, pat)`. -/
def mechIntVerts {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (loc : S1TCNotLoc D r m d) (pat : XBit2) : List (Fin (s1NumVerts D r m d)) :=
  ((List.finRange (s1NumInt D r m d)).filter (fun vi =>
    let (t, b, fi) := (allIntDets D r m d)[vi.val]
    s1SimDet layers (singleXF loc pat) t b fi)).map (fun vi => ⟨vi.val, by
      show vi.val < 2 * s1NumInt D r m d; have := vi.isLt; omega⟩)

/-- Full vertex list of an elementary mechanism: if weight 1, attach virtual boundary vertex `bdry(v)`. -/
def mechVerts {D r m d : Nat} (layers : Fin D → TransversalMatching m)
    (loc : S1TCNotLoc D r m d) (pat : XBit2) : List (Fin (s1NumVerts D r m d)) :=
  match h : mechIntVerts layers loc pat with
  | [v] => [v, ⟨v.val + s1NumInt D r m d, by
      have hv : v.val < s1NumInt D r m d := by
        have hmem : v ∈ mechIntVerts layers loc pat := by rw [h]; simp
        unfold mechIntVerts at hmem; simp only [List.mem_map] at hmem
        obtain ⟨vi, _, hveq⟩ := hmem
        rw [← hveq]; exact vi.isLt
      show v.val + s1NumInt D r m d < 2 * s1NumInt D r m d; omega⟩]
  | vs => vs

end HUFTransversalCNOT
