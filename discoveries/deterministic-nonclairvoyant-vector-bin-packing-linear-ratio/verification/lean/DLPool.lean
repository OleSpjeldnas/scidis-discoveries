import DLDefs
import DLRat
import DLList

/-! # Static Pool Lemma: Soft-Count Product Potential (pure `Rat`)

A pool with budget `K` has `B = 16 K` slots. Light vectors (`x ≥ 0`, `‖x‖₁ ≤ 1/64`) are placed
online. Row `(j, u)` (`j : Fin d`, `u ∈ [6, d + 6]`, `q = 2^u`) receives entry `z = q x_j` iff
`q x_j ≤ 1` and (`u = d + 6` or `2 q x_j > 1`). Weights
`W_rb = ∏_{(x, s) ∈ hist} (1 + z [s = b]) / (1 + 2 z / B)`, row potentials
`P_r = ∏_b (1 + W_rb / q) / (1 + 1 / q)`, `Φ = ∑_r P_r ≤ D = d (d + 1)`.
The placement rule `choosePool` takes the FIRST slot whose touched-row weights are `≤ q^3` and
whose post-placement potential does not exceed `Φ`. As long as cumulative coordinate totals stay
`≤ K` (and `K ≥ d`), such a slot always exists and every slot's cumulative load stays `≤ 1` in every
coordinate (`poolInv_slotLoad_le_one`).
-/

namespace DVBP

/-! ## Definitions -/

/-- Dyadic scale `q = 2^u` as a rational. -/
def qOf (u : Nat) : Rat := ((2 ^ u : Nat) : Rat)

/-- Rows `(j, u)` with `j : Fin d`, `u ∈ [6, d + 6]`. -/
def rows (d : Nat) : List (Fin d × Nat) :=
  (List.finRange d).flatMap (fun j => (List.range' 6 (d + 1)).map (fun u => (j, u)))

/-- Scaled entry of vector `x` in row `r = (j, u)`. -/
def zr (d : Nat) (r : Fin d × Nat) (x : Fin d → Rat) : Rat :=
  if qOf r.2 * x r.1 ≤ 1 ∧ (r.2 = d + 6 ∨ 1 < 2 * (qOf r.2 * x r.1)) then qOf r.2 * x r.1 else 0

/-- One-step weight multiplier. -/
def wFactor (B : Nat) (z : Rat) (hit : Bool) : Rat :=
  (1 + (if hit then z else 0)) / (1 + 2 * z / (B : Rat))

/-- Weight of slot `b` in row `r` after history `hs` of placements `(vector, slot)`. -/
def Wt (d B : Nat) (r : Fin d × Nat) (b : Nat) (hs : List ((Fin d → Rat) × Nat)) : Rat :=
  listProd hs (fun p => wFactor B (zr d r p.1) (p.2 == b))

/-- Soft-count row potential. -/
def rowPot (d B : Nat) (r : Fin d × Nat) (hs : List ((Fin d → Rat) × Nat)) : Rat :=
  listProd (List.range B) (fun b => (1 + Wt d B r b hs / qOf r.2) / (1 + 1 / qOf r.2))

/-- Total potential. -/
def Phi (d B : Nat) (hs : List ((Fin d → Rat) × Nat)) : Rat :=
  listSum (rows d) (fun r => rowPot d B r hs)

/-- Slot `b` is eligible for `x`: every row touched by `x` has weight `≤ q^3` in `b`. -/
def eligible (d B : Nat) (hs : List ((Fin d → Rat) × Nat)) (x : Fin d → Rat) (b : Nat) : Bool :=
  (rows d).all (fun r => decide (zr d r x ≤ 0) || decide (Wt d B r b hs ≤ qOf r.2 ^ 3))

/-- Placement rule: first eligible slot whose post-placement potential is `≤ Φ`. -/
def choosePool (d K : Nat) (hs : List ((Fin d → Rat) × Nat)) (x : Fin d → Rat) : Nat :=
  ((List.range (16 * K)).find? (fun b => eligible d (16 * K) hs x b &&
    decide (Phi d (16 * K) (hs ++ [(x, b)]) ≤ Phi d (16 * K) hs))).getD 0

/-- Cumulative load of coordinate `j` in slot `b`. -/
def slotLoad {d : Nat} (hs : List ((Fin d → Rat) × Nat)) (b : Nat) (j : Fin d) : Rat :=
  listSum hs (fun p => if p.2 == b then p.1 j else 0)

/-- Cumulative pool total of coordinate `j`. -/
def cumLoad {d : Nat} (hs : List ((Fin d → Rat) × Nat)) (j : Fin d) : Rat :=
  listSum hs (fun p => p.1 j)

/-- Light vector: nonnegative with `‖x‖₁ ≤ 1/64`. -/
def LightVec (d : Nat) (x : Fin d → Rat) : Prop :=
  (∀ j, 0 ≤ x j) ∧ finSum d x ≤ 1 / 64

/-- Pool invariant for budget `K` (`B = 16 K` slots). -/
def PoolInv (d K : Nat) (hs : List ((Fin d → Rat) × Nat)) : Prop :=
  Phi d (16 * K) hs ≤ ((d * (d + 1) : Nat) : Rat) ∧
  (∀ r ∈ rows d, ∀ b, Wt d (16 * K) r b hs ≤ 2 * qOf r.2 ^ 3) ∧
  (∀ j, cumLoad hs j ≤ (K : Rat)) ∧
  (∀ p ∈ hs, ∀ j, 0 ≤ p.1 j)

/-! ## Basic facts -/

theorem qOf_pos (u : Nat) : 0 < qOf u := by
  unfold qOf; exact natCast_lt' (Nat.two_pow_pos u)
theorem qOf_succ (u : Nat) : qOf (u + 1) = 2 * qOf u := by
  unfold qOf; rw [Nat.pow_succ]; have : ((2 ^ u * 2 : Nat) : Rat) = ((2 ^ u : Nat) : Rat) * 2 := by grind
  rw [this]; grind
theorem qOf_ge_64 {u : Nat} (hu : 6 ≤ u) : 64 ≤ qOf u := by
  unfold qOf; have := Nat.pow_le_pow_right (by decide : 0 < 2) hu
  have := natCast_le' this; have h64 : ((2 ^ 6 : Nat) : Rat) = 64 := by decide
  grind

theorem listSum_flatMap' {α β : Type} (xs : List α) (g : α → List β) (f : β → Rat) :
    listSum (xs.flatMap g) f = listSum xs (fun x => listSum (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.flatMap_cons, listSum_append, listSum_cons, ih]

theorem listSum_rows (d : Nat) (f : Fin d × Nat → Rat) :
    listSum (rows d) f = listSum (List.finRange d) (fun j => listSum (List.range' 6 (d + 1)) (fun u => f (j, u))) := by
  unfold rows; rw [listSum_flatMap']; apply listSum_congr'; intro j _; rw [listSum_map]

theorem mem_rows {d : Nat} {r : Fin d × Nat} (hr : r ∈ rows d) : 6 ≤ r.2 ∧ r.2 ≤ d + 6 := by
  unfold rows at hr; rcases List.mem_flatMap.mp hr with ⟨j, _, hj⟩
  rcases List.mem_map.mp hj with ⟨u, hu, rfl⟩; rw [List.mem_range'_1] at hu; simp; omega

theorem length_flatMap_const' {α β : Type} (xs : List α) (g : α → List β) (c : Nat)
    (h : ∀ x, (g x).length = c) : (xs.flatMap g).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp only [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; grind
theorem rows_length (d : Nat) : (rows d).length = d * (d + 1) := by
  unfold rows; rw [length_flatMap_const' _ _ (d + 1) (fun j => by simp), List.length_finRange]

theorem zr_nonneg {d : Nat} (r : Fin d × Nat) (x : Fin d → Rat) (hx : ∀ j, 0 ≤ x j) : 0 ≤ zr d r x := by
  unfold zr; split
  · exact Rat.mul_nonneg (Rat.le_of_lt (qOf_pos _)) (hx r.1)
  · exact Rat.le_refl
theorem zr_le_one {d : Nat} (r : Fin d × Nat) (x : Fin d → Rat) : zr d r x ≤ 1 := by
  unfold zr; split
  · rename_i h; exact h.1
  · decide

/-- Telescoping count of the unique row: `∑_u [c u ∧ (u = top ∨ ¬ c (u+1))] y = [c a] y`. -/
theorem telescope_rows (c : Nat → Prop) [DecidablePred c] (hmono : ∀ u, c (u + 1) → c u) (y : Rat) :
    ∀ (n a : Nat), listSum (List.range' a (n + 1)) (fun u => if c u ∧ (u = a + n ∨ ¬ c (u + 1)) then y else 0) =
      if c a then y else 0 := by
  intro n
  induction n with
  | zero => intro a; simp [List.range'_succ]; grind
  | succ k ih =>
    intro a
    rw [List.range'_succ, listSum_cons]
    have hrest := ih (a + 1)
    have heq : listSum (List.range' (a + 1) (k + 1)) (fun u => if c u ∧ (u = a + (k + 1) ∨ ¬ c (u + 1)) then y else 0) =
        listSum (List.range' (a + 1) (k + 1)) (fun u => if c u ∧ (u = a + 1 + k ∨ ¬ c (u + 1)) then y else 0) := by
      apply listSum_congr'; intro u _; have : a + (k + 1) = a + 1 + k := by omega
      rw [this]
    rw [heq, hrest]
    by_cases hca : c a <;> by_cases hca1 : c (a + 1)
    · simp [hca, hca1]; grind
    · simp [hca, hca1]; grind
    · exact absurd (hmono a hca1) hca
    · simp [hca, hca1]; grind

/-- Every light coordinate is split into exactly one row: `∑_u z_{(j,u)}(x) / 2^u = x_j`. -/
theorem listSum_zr_div (d : Nat) (j : Fin d) (x : Fin d → Rat) (hx0 : 0 ≤ x j) (hx1 : x j ≤ 1 / 64) :
    listSum (List.range' 6 (d + 1)) (fun u => zr d (j, u) x / qOf u) = x j := by
  let c : Nat → Prop := fun u => qOf u * x j ≤ 1
  have hmono : ∀ u, c (u + 1) → c u := by
    intro u h; simp only [c, qOf_succ] at h ⊢
    have := Rat.mul_nonneg (Rat.le_of_lt (qOf_pos u)) hx0; grind
  have htel := telescope_rows c hmono (x j) d 6
  have hc6 : c 6 := by
    simp only [c]; have : qOf 6 = 64 := by decide
    rw [this]; grind
  rw [ite_eq_left_iff.mpr (fun h => absurd hc6 h)] at htel; rw [← htel]
  apply listSum_congr'; intro u _
  simp only [zr, c]
  have hq := qOf_pos u
  have hsucc : (¬ qOf (u + 1) * x j ≤ 1) ↔ 1 < 2 * (qOf u * x j) := by rw [qOf_succ]; constructor <;> intro h <;> grind
  by_cases h1 : qOf u * x j ≤ 1
  · by_cases h2 : u = 6 + d
    · have h2' : u = d + 6 := by omega
      simp [h1, h2, h2']; grind
    · have h2' : u ≠ d + 6 := by omega
      simp only [h1, h2, h2', false_or, true_and]
      by_cases h3 : 1 < 2 * (qOf u * x j)
      · have : ¬ qOf (u + 1) * x j ≤ 1 := hsucc.mpr h3
        simp [h3, this]; grind
      · have : qOf (u + 1) * x j ≤ 1 := by
          rcases Classical.em (qOf (u + 1) * x j ≤ 1) with hc | hc
          · exact hc
          · exact absurd (hsucc.mp hc) h3
        simp [h3, this]; grind
  · simp [h1]; grind

theorem listSum_ite_eq_single' (xs : List Nat) (c : Nat) (y : Rat) (hc : c ∈ xs) (hnd : xs.Nodup) :
    listSum xs (fun u => if u = c then y else 0) = y := by
  induction xs with
  | nil => cases hc
  | cons x rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hrest⟩
    simp only [listSum_cons]
    by_cases hxc : x = c
    · subst hxc
      rw [listSum_congr' rest (g := fun _ => 0) (fun b hb => by have : b ≠ x := fun h => hx (h ▸ hb); simp [this]),
        listSum_zero']; simp; grind
    · have hcr : c ∈ rest := by cases hc with | head => exact absurd rfl hxc | tail _ h => exact h
      rw [ih hcr hrest]; simp [hxc]; grind

theorem touched_row_le {d : Nat} (r : Fin d × Nat) (x : Fin d → Rat) (hx : 0 ≤ x r.1) :
    (if 0 < zr d r x then 1 / qOf r.2 else 0) ≤ 2 * (zr d r x / qOf r.2) + (if r.2 = d + 6 then 1 / qOf (d + 6) else 0) := by
  have hq := qOf_pos r.2
  have hz0 : 0 ≤ zr d r x := by
    unfold zr; split
    · exact Rat.mul_nonneg (Rat.le_of_lt hq) hx
    · exact Rat.le_refl
  have hzq : 0 ≤ zr d r x / qOf r.2 := div_nonneg' hz0 hq
  have hinv : 0 ≤ 1 / qOf (d + 6) := Rat.le_of_lt (inv_pos' (qOf_pos (d + 6)))
  have hinvq : 0 ≤ 1 / qOf r.2 := Rat.le_of_lt (inv_pos' hq)
  by_cases hpos : 0 < zr d r x
  · rw [if_pos hpos]
    unfold zr at hpos ⊢
    split
    · rename_i hc
      rcases hc.2 with htop | hlarge
      · rw [if_pos htop]; have e : qOf r.2 = qOf (d + 6) := by rw [htop]
        have := div_nonneg' (Rat.mul_nonneg (Rat.le_of_lt hq) hx) hq; rw [← e]; grind
      · have : 1 / qOf r.2 < 2 * (qOf r.2 * x r.1 / qOf r.2) := by
          have e : qOf r.2 * x r.1 / qOf r.2 = x r.1 := by grind
          rw [e, div_lt_iff' hq]; grind
        split <;> grind
    · rename_i hc; simp [hc] at hpos
  · rw [if_neg hpos]; split <;> grind

theorem touched_inv_sum_le {d : Nat} (x : Fin d → Rat) (hx : LightVec d x) :
    listSum (rows d) (fun r => if 0 < zr d r x then 1 / qOf r.2 else 0) ≤ 3 / 64 := by
  rw [listSum_rows]
  have hinner : ∀ j : Fin d, listSum (List.range' 6 (d + 1)) (fun u => if 0 < zr d (j, u) x then 1 / qOf u else 0) ≤
      2 * x j + 1 / qOf (d + 6) := by
    intro j
    refine Rat.le_trans (listSum_le_listSum (g := fun u => 2 * (zr d (j, u) x / qOf u) + (if u = d + 6 then 1 / qOf (d + 6) else 0))
      (fun u _ => touched_row_le (j, u) x (hx.1 j))) ?_
    rw [listSum_add, listSum_const_mul, listSum_zr_div d j x (hx.1 j)]
    · rw [listSum_ite_eq_single' _ (d + 6) _ (by rw [List.mem_range'_1]; omega) (List.nodup_range')]; exact Rat.le_refl
    · have := fin_le_finSum_of_nonneg (j := j) hx.1; have := hx.2; grind
  refine Rat.le_trans (listSum_le_listSum (fun j _ => hinner j)) ?_
  rw [listSum_add, listSum_const_mul, listSum_const']
  have hfs : listSum (List.finRange d) x = finSum d x := rfl
  rw [hfs, List.length_finRange]
  have hd : (d : Rat) * (1 / qOf (d + 6)) ≤ 1 / 64 := by
    have hlt : d < 2 ^ d := Nat.lt_two_pow_self
    have hq : qOf (d + 6) = ((2 ^ d : Nat) : Rat) * 64 := by
      unfold qOf; rw [Nat.pow_add]; have : ((2 ^ d * 2 ^ 6 : Nat) : Rat) = ((2 ^ d : Nat) : Rat) * ((2 ^ 6 : Nat) : Rat) := by grind
      rw [this]; grind
    have hpos : (0 : Rat) < ((2 ^ d : Nat) : Rat) * 64 := by have := natCast_lt' (Nat.two_pow_pos d); grind
    have hdle : (d : Rat) ≤ ((2 ^ d : Nat) : Rat) := natCast_le' (Nat.le_of_lt hlt)
    rw [hq]
    have e : (d : Rat) * (1 / (((2 ^ d : Nat) : Rat) * 64)) = (d : Rat) / (((2 ^ d : Nat) : Rat) * 64) := by grind
    rw [e, div_le_iff' hpos]; grind
  have := hx.2; grind

/-! ## One-step factorisation and averaging over a common eligible set -/

theorem wFactor_true (B : Nat) (z : Rat) : wFactor B z true = (1 + z) / (1 + 2 * z / (B : Rat)) := by
  simp [wFactor]
theorem wFactor_false (B : Nat) (z : Rat) : wFactor B z false = 1 / (1 + 2 * z / (B : Rat)) := by
  simp [wFactor]; grind
theorem fac_hit (w a q z : Rat) (ha : 0 < a) (hq : 0 < q) (hw : 0 ≤ w) :
    1 + w * ((1 + z) / a) / q = (1 + w / (a * q)) * (1 + z * (w / (a * q + w))) := by
  have : 0 < a * q := Rat.mul_pos ha hq
  have : 0 < a * q + w := by grind
  grind
theorem fac_miss (w a q : Rat) (ha : 0 < a) (hq : 0 < q) :
    1 + w * (1 / a) / q = (1 + w / (a * q)) * (1 + 0) := by
  have : 0 < a * q := Rat.mul_pos ha hq
  grind
theorem fac_base (w a q : Rat) (ha : 0 < a) (hq : 0 < q) (hw : 0 ≤ w) :
    1 + w / q = (1 + w / (a * q)) * (1 + (a - 1) * (w / (a * q + w))) := by
  have : 0 < a * q := Rat.mul_pos ha hq
  have : 0 < a * q + w := by grind
  grind

theorem row_average (B : Nat) (hB : 0 < B) (q z : Rat) (hq : 0 < q) (hz : 0 ≤ z) (w : Nat → Rat)
    (hw : ∀ b, 0 ≤ w b) (E : List Nat) (hEnd : E.Nodup) (hEsub : ∀ c ∈ E, c < B)
    (hE2 : (B : Rat) ≤ 2 * (E.length : Rat)) :
    listSum E (fun c => listProd (List.range B) (fun b => 1 + w b * wFactor B z (c == b) / q)) ≤
      (E.length : Rat) * listProd (List.range B) (fun b => 1 + w b / q) := by
  have hBr : (0 : Rat) < (B : Rat) := natCast_lt' hB
  have h2zB : 0 ≤ 2 * z / (B : Rat) := div_nonneg' (by grind) hBr
  have ha : 0 < 1 + 2 * z / (B : Rat) := by grind
  have haq : 0 < (1 + 2 * z / (B : Rat)) * q := Rat.mul_pos ha hq
  let A : Nat → Rat := fun b => 1 + w b / ((1 + 2 * z / (B : Rat)) * q)
  let t : Nat → Rat := fun b => w b / ((1 + 2 * z / (B : Rat)) * q + w b)
  have hA : ∀ b, 0 ≤ A b := fun b => by have := div_nonneg' (hw b) haq; simp only [A]; grind
  have ht : ∀ b, 0 ≤ t b := fun b => by
    have := hw b; have : 0 < (1 + 2 * z / (B : Rat)) * q + w b := by grind
    exact div_nonneg' (hw b) this
  have hfac1 : ∀ c b, 1 + w b * wFactor B z (c == b) / q = A b * (1 + if b == c then z * t c else 0) := by
    intro c b
    have hpos : 0 < (1 + 2 * z / (B : Rat)) * q + w b := by have := hw b; grind
    by_cases hbc : b = c
    · subst hbc; simp only [beq_self_eq_true, ↓reduceIte, wFactor_true, A, t]
      exact fac_hit (w b) _ q z ha hq (hw b)
    · have h1 : (c == b) = false := by simp; omega
      have h2 : (b == c) = false := by simp; omega
      simp only [h1, h2, wFactor_false, A, Bool.false_eq_true, ↓reduceIte]
      exact fac_miss (w b) _ q ha hq
  have hfac2 : ∀ b, 1 + w b / q = A b * (1 + (2 * z / (B : Rat)) * t b) := by
    intro b; have := fac_base (w b) _ q ha hq (hw b)
    simp only [A, t]; rw [this]; grind
  have hL : ∀ c ∈ E, listProd (List.range B) (fun b => 1 + w b * wFactor B z (c == b) / q) =
      listProd (List.range B) A * (1 + z * t c) := by
    intro c hc
    rw [listProd_congr' _ (fun b _ => hfac1 c b), listProd_mul',
      listProd_one_add_ite_eq' _ c _ (List.mem_range.mpr (hEsub c hc)) List.nodup_range]
  have hR : listProd (List.range B) (fun b => 1 + w b / q) =
      listProd (List.range B) A * listProd (List.range B) (fun b => 1 + (2 * z / (B : Rat)) * t b) := by
    rw [listProd_congr' _ (fun b _ => hfac2 b), listProd_mul']
  rw [listSum_congr' E hL, hR, listSum_const_mul]
  have hPA : 0 ≤ listProd (List.range B) A := listProd_nonneg (fun b _ => hA b)
  have hlin := one_add_listSum_le_listProd (List.range B) (fun b => (2 * z / (B : Rat)) * t b)
    (fun b _ => Rat.mul_nonneg h2zB (ht b))
  rw [listSum_const_mul] at hlin
  have hSE : listSum E t ≤ listSum (List.range B) t :=
    listSum_le_of_nodup_subset' E (List.range B) t hEnd (fun c hc => List.mem_range.mpr (hEsub c hc)) (fun b _ => ht b)
  have hS0 : 0 ≤ listSum (List.range B) t := listSum_nonneg (fun b _ => ht b)
  have hsum : listSum E (fun c => 1 + z * t c) = (E.length : Rat) + z * listSum E t := by
    rw [listSum_add, listSum_const', listSum_const_mul]; grind
  rw [hsum]
  have key : (E.length : Rat) + z * listSum E t ≤
      (E.length : Rat) * (1 + (2 * z / (B : Rat)) * listSum (List.range B) t) := by
    have h1 : z * listSum E t ≤ z * listSum (List.range B) t := Rat.mul_le_mul_of_nonneg_left hSE hz
    have hzS := Rat.mul_nonneg hz hS0
    have e : (E.length : Rat) * ((2 * z / (B : Rat)) * listSum (List.range B) t) =
        (z * listSum (List.range B) t) * (2 * (E.length : Rat) / (B : Rat)) := by grind
    have h2 : 1 ≤ 2 * (E.length : Rat) / (B : Rat) := (le_div_iff' hBr).mpr (by grind)
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 hzS
    grind
  have hm := Rat.mul_le_mul_of_nonneg_left key hPA
  have hm2 := Rat.mul_le_mul_of_nonneg_left hlin (Rat.mul_nonneg (natCast_nonneg' E.length) hPA)
  grind

/-! ## Potential bookkeeping -/

theorem Wt_append (d B : Nat) (r : Fin d × Nat) (b c : Nat) (hs : List ((Fin d → Rat) × Nat)) (x : Fin d → Rat) :
    Wt d B r b (hs ++ [(x, c)]) = Wt d B r b hs * wFactor B (zr d r x) (c == b) := by
  unfold Wt; rw [listProd_append]; simp

theorem wFactor_pos (B : Nat) (hB : 0 < B) (z : Rat) (hz : 0 ≤ z) (hit : Bool) : 0 < wFactor B z hit := by
  have hBr : (0 : Rat) < (B : Rat) := natCast_lt' hB
  have h2 : 0 ≤ 2 * z / (B : Rat) := div_nonneg' (by grind) hBr
  unfold wFactor; apply div_pos' _ (by grind); split <;> grind

theorem wFactor_false_le_one (B : Nat) (hB : 0 < B) (z : Rat) (hz : 0 ≤ z) : wFactor B z false ≤ 1 := by
  have hBr : (0 : Rat) < (B : Rat) := natCast_lt' hB
  have h2 : 0 ≤ 2 * z / (B : Rat) := div_nonneg' (by grind) hBr
  rw [wFactor_false, div_le_iff' (by grind)]; grind

theorem wFactor_true_le_two (B : Nat) (hB : 0 < B) (z : Rat) (hz : 0 ≤ z) (hz1 : z ≤ 1) : wFactor B z true ≤ 2 := by
  have hBr : (0 : Rat) < (B : Rat) := natCast_lt' hB
  have h2 : 0 ≤ 2 * z / (B : Rat) := div_nonneg' (by grind) hBr
  rw [wFactor_true, div_le_iff' (by grind)]; grind

theorem Wt_pos (d B : Nat) (hB : 0 < B) (r : Fin d × Nat) (b : Nat) (hs : List ((Fin d → Rat) × Nat))
    (hnn : ∀ p ∈ hs, ∀ j, 0 ≤ p.1 j) : 0 < Wt d B r b hs := by
  unfold Wt; exact listProd_pos (fun p hp => wFactor_pos B hB _ (zr_nonneg r p.1 (hnn p hp)) _)

theorem rowPot_eq (d B : Nat) (r : Fin d × Nat) (hs : List ((Fin d → Rat) × Nat)) :
    rowPot d B r hs = listProd (List.range B) (fun b => 1 + Wt d B r b hs / qOf r.2) * (1 / (1 + 1 / qOf r.2)) ^ B := by
  unfold rowPot
  have hq := qOf_pos r.2
  have hq1 : 0 < 1 + 1 / qOf r.2 := by have := inv_pos' hq; grind
  rw [listProd_congr' _ (g := fun b => (1 + Wt d B r b hs / qOf r.2) * (1 / (1 + 1 / qOf r.2))) (fun b _ => by grind),
    listProd_mul', listProd_const', List.length_range]

theorem rowPot_nonneg (d B : Nat) (hB : 0 < B) (r : Fin d × Nat) (hs : List ((Fin d → Rat) × Nat))
    (hnn : ∀ p ∈ hs, ∀ j, 0 ≤ p.1 j) : 0 ≤ rowPot d B r hs := by
  unfold rowPot; apply listProd_nonneg; intro b _
  have hq := qOf_pos r.2
  have hq1 : 0 < 1 + 1 / qOf r.2 := by have := inv_pos' hq; grind
  have := div_nonneg' (Rat.le_of_lt (Wt_pos d B hB r b hs hnn)) hq
  exact div_nonneg' (by grind) hq1

theorem rowPot_le_Phi (d B : Nat) (hB : 0 < B) (r : Fin d × Nat) (hr : r ∈ rows d) (hs : List ((Fin d → Rat) × Nat))
    (hnn : ∀ p ∈ hs, ∀ j, 0 ≤ p.1 j) : rowPot d B r hs ≤ Phi d B hs :=
  mem_le_listSum_of_nonneg hr (fun r' _ => rowPot_nonneg d B hB r' hs hnn)

theorem Phi_nil (d B : Nat) : Phi d B [] = ((d * (d + 1) : Nat) : Rat) := by
  unfold Phi
  rw [listSum_congr' _ (g := fun _ => 1)]
  · rw [listSum_const', rows_length]; grind
  · intro r _; unfold rowPot
    rw [listProd_congr' _ (g := fun _ => 1)]
    · rw [listProd_const', one_pow']
    · intro b _; have hq := qOf_pos r.2; have hq1 : 0 < 1 + 1 / qOf r.2 := by have := inv_pos' hq; grind
      simp only [Wt, listProd_nil]; grind

/-- Averaging over a common eligible set: `∑_{c ∈ E} Φ(hs ++ [(x, c)]) ≤ |E| Φ(hs)`. -/
theorem Phi_average (d B : Nat) (hB : 0 < B) (hs : List ((Fin d → Rat) × Nat)) (x : Fin d → Rat)
    (hnn : ∀ p ∈ hs, ∀ j, 0 ≤ p.1 j) (hx : ∀ j, 0 ≤ x j)
    (E : List Nat) (hEnd : E.Nodup) (hEsub : ∀ c ∈ E, c < B) (hE2 : (B : Rat) ≤ 2 * (E.length : Rat)) :
    listSum E (fun c => Phi d B (hs ++ [(x, c)])) ≤ (E.length : Rat) * Phi d B hs := by
  unfold Phi; rw [listSum_comm', ← listSum_const_mul]
  apply listSum_le_listSum; intro r _
  have hq := qOf_pos r.2
  have hq1 : 0 < 1 + 1 / qOf r.2 := by have := inv_pos' hq; grind
  have hN : 0 ≤ (1 / (1 + 1 / qOf r.2)) ^ B := rpow_nonneg' (Rat.le_of_lt (inv_pos' hq1)) B
  simp only [rowPot_eq]
  have hrew : ∀ c, listProd (List.range B) (fun b => 1 + Wt d B r b (hs ++ [(x, c)]) / qOf r.2) =
      listProd (List.range B) (fun b => 1 + Wt d B r b hs * wFactor B (zr d r x) (c == b) / qOf r.2) := by
    intro c; apply listProd_congr'; intro b _; rw [Wt_append]
  simp only [hrew]
  rw [listSum_mul_const']
  have hav := row_average B hB (qOf r.2) (zr d r x) hq (zr_nonneg r x hx) (fun b => Wt d B r b hs)
    (fun b => Rat.le_of_lt (Wt_pos d B hB r b hs hnn)) E hEnd hEsub hE2
  have := Rat.mul_le_mul_of_nonneg_right hav hN; grind

/-! ## Few slots carry heavy weight in any row -/

theorem listProd_replicate' (n : Nat) (a : Rat) (f : Rat → Rat) : listProd (List.replicate n a) f = f a ^ n := by
  rw [listProd_congr' _ (g := fun _ => f a) (fun y hy => by rw [List.eq_of_mem_replicate hy]), listProd_const',
    List.length_replicate]

theorem one_add_inv_pow_le_three (u : Nat) : (1 + 1 / qOf u) ^ (2 ^ u) ≤ 3 := by
  have hq := qOf_pos u
  have h := prod_one_add_le_pow_three (List.replicate (2 ^ u) (1 / qOf u)) 1
    (fun y hy => by rw [List.eq_of_mem_replicate hy]; exact Rat.le_of_lt (inv_pos' hq))
    (by
      rw [listSum_congr' _ (g := fun _ => 1 / qOf u) (fun y hy => by rw [List.eq_of_mem_replicate hy]; rfl),
        listSum_const', List.length_replicate]
      have : ((2 ^ u : Nat) : Rat) = qOf u := rfl
      rw [this]; grind)
  rw [listProd_replicate'] at h; grind

theorem aux_four (g : Nat) : 9 * ((g + 1) * (g + 1)) ≤ 32 * 4 ^ g := by
  induction g with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; grind
theorem count_nat (q h d : Nat) (hq : 64 ≤ q) (hh : 1 ≤ h) (hd1 : 1 ≤ d) (hd : 8 * d ≤ q * h) :
    9 ^ h * (d * (d + 1)) < (1 + q * q) ^ h := by
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  have h36 : 36 ^ g ≤ (q * q) ^ g := Nat.pow_le_pow_left (by have := Nat.mul_le_mul hq hq; omega) g
  have hmp : 36 ^ g = 9 ^ g * 4 ^ g := by rw [show (36 : Nat) = 9 * 4 by rfl, Nat.mul_pow]
  have ha := aux_four g
  have h1 : 9 ^ g * (9 * ((g + 1) * (g + 1))) ≤ 32 * (q * q) ^ g := by
    have := Nat.mul_le_mul_left (9 ^ g) ha; grind
  have h2 : 9 ^ (g + 1) * ((g + 1) * (g + 1)) * (q * q) ≤ 32 * (q * q) ^ (g + 1) := by
    rw [Nat.pow_succ, Nat.pow_succ]; have := Nat.mul_le_mul_right (q * q) h1; grind
  have h3 : 64 * (d * d) ≤ (q * (g + 1)) * (q * (g + 1)) := by have := Nat.mul_le_mul hd hd; grind
  have h4 : 32 * (d * (d + 1)) ≤ 64 * (d * d) := by have := Nat.le_mul_self d; grind
  have h5 : 9 ^ (g + 1) * (32 * (d * (d + 1))) ≤ 32 * (q * q) ^ (g + 1) := by
    have := Nat.mul_le_mul_left (9 ^ (g + 1)) (Nat.le_trans h4 h3); grind
  have h6 : 9 ^ (g + 1) * (d * (d + 1)) ≤ (q * q) ^ (g + 1) := by grind
  have h7 : (q * q) ^ (g + 1) < (1 + q * q) ^ (g + 1) := Nat.pow_lt_pow_left (by omega) (by omega)
  omega


/-- In every row, at most `B / (2q)` slots carry weight above `q^3`. -/
theorem heavy_count (d K : Nat) (hd : 1 ≤ d) (hK : d ≤ K) (r : Fin d × Nat) (hr : r ∈ rows d)
    (hs : List ((Fin d → Rat) × Nat)) (hnn : ∀ p ∈ hs, ∀ j, 0 ≤ p.1 j)
    (hPhi : Phi d (16 * K) hs ≤ ((d * (d + 1) : Nat) : Rat)) :
    2 * 2 ^ r.2 * ((List.range (16 * K)).filter (fun b => decide (qOf r.2 ^ 3 < Wt d (16 * K) r b hs))).length ≤ 16 * K := by
  generalize hh : ((List.range (16 * K)).filter (fun b => decide (qOf r.2 ^ 3 < Wt d (16 * K) r b hs))).length = h
  have hu := (mem_rows hr).1
  have hB : 0 < 16 * K := by omega
  rcases Nat.eq_zero_or_pos h with h0 | hpos; · subst h0; omega
  rcases Nat.lt_or_ge (2 * 2 ^ r.2 * h) (16 * K + 1) with hlt | hge; · omega
  exfalso
  have hq := qOf_pos r.2
  have hq64 : 64 ≤ 2 ^ r.2 := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hu; simpa using this
  -- lower bound on the product
  have hlow : (1 + qOf r.2 ^ 2) ^ h ≤ listProd (List.range (16 * K)) (fun b => 1 + Wt d (16 * K) r b hs / qOf r.2) := by
    rw [← hh]
    apply pow_filter_le_listProd'
    · have := rpow_nonneg' (Rat.le_of_lt hq) 2; grind
    · intro b _; have := div_nonneg' (Rat.le_of_lt (Wt_pos d (16 * K) hB r b hs hnn)) hq; grind
    · intro b _ hb
      have hb' : qOf r.2 ^ 3 < Wt d (16 * K) r b hs := by simpa using hb
      have : qOf r.2 ^ 2 < Wt d (16 * K) r b hs / qOf r.2 := by
        rw [lt_div_iff' hq]; have : qOf r.2 ^ 3 = qOf r.2 ^ 2 * qOf r.2 := Rat.pow_succ _ _
        grind
      grind
  -- upper bound on the product
  have hq1 : 0 < 1 + 1 / qOf r.2 := by have := inv_pos' hq; grind
  have hpot := rowPot_le_Phi d (16 * K) hB r hr hs hnn
  rw [rowPot_eq] at hpot
  have hcancel : (1 / (1 + 1 / qOf r.2)) ^ (16 * K) * (1 + 1 / qOf r.2) ^ (16 * K) = 1 := by
    have : ∀ n : Nat, (1 / (1 + 1 / qOf r.2)) ^ n * (1 + 1 / qOf r.2) ^ n = 1 := by
      intro n; induction n with
      | zero => simp [Rat.pow_zero]
      | succ k ih => rw [Rat.pow_succ, Rat.pow_succ]; have e : (1 / (1 + 1 / qOf r.2)) * (1 + 1 / qOf r.2) = 1 := by grind
                     grind
    exact this _
  have hP0 : 0 ≤ listProd (List.range (16 * K)) (fun b => 1 + Wt d (16 * K) r b hs / qOf r.2) :=
    Rat.le_trans (rpow_nonneg' (by have := rpow_nonneg' (Rat.le_of_lt hq) 2; grind) h) hlow
  have hup : listProd (List.range (16 * K)) (fun b => 1 + Wt d (16 * K) r b hs / qOf r.2) ≤
      ((d * (d + 1) : Nat) : Rat) * (1 + 1 / qOf r.2) ^ (16 * K) := by
    have hpow := rpow_nonneg' (Rat.le_of_lt hq1) (16 * K)
    have := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hpot hPhi) hpow
    grind
  -- (1 + 1/q)^B ≤ 9^h
  have hgeom : (1 + 1 / qOf r.2) ^ (16 * K) ≤ (9 : Rat) ^ h := by
    have hb1 : (1 : Rat) ≤ 1 + 1 / qOf r.2 := by have := inv_pos' hq; grind
    have h1 : (1 + 1 / qOf r.2) ^ (16 * K) ≤ (1 + 1 / qOf r.2) ^ (2 ^ r.2 * (2 * h)) :=
      rpow_le_rpow_right' hb1 (by have : 2 * 2 ^ r.2 * h = 2 ^ r.2 * (2 * h) := by grind
                                  omega)
    have e1 : (1 + 1 / qOf r.2) ^ (2 ^ r.2 * (2 * h)) = ((1 + 1 / qOf r.2) ^ (2 ^ r.2)) ^ (2 * h) := rpow_mul' _ _ _
    have h2 := rpow_le_rpow_left' (Rat.le_trans (by decide) (one_le_rpow' hb1 (2 ^ r.2)))
      (one_add_inv_pow_le_three r.2) (2 * h)
    have e2 : (3 : Rat) ^ (2 * h) = ((3 : Rat) ^ 2) ^ h := rpow_mul' _ _ _
    have e3 : (3 : Rat) ^ 2 = 9 := by decide
    rw [e1] at h1; rw [e2, e3] at h2; exact Rat.le_trans h1 h2
  have hcount := count_nat (2 ^ r.2) h d hq64 hpos hd (by have : 2 * 2 ^ r.2 * h = 2 * (2 ^ r.2 * h) := by grind
                                                          omega)
  have hcast : (9 : Rat) ^ h * ((d * (d + 1) : Nat) : Rat) < (1 + qOf r.2 ^ 2) ^ h := by
    have hc := natCast_lt' hcount
    have e1 : ((9 ^ h * (d * (d + 1)) : Nat) : Rat) = ((9 ^ h : Nat) : Rat) * ((d * (d + 1) : Nat) : Rat) := by grind
    have e2 : (((1 + 2 ^ r.2 * 2 ^ r.2) ^ h : Nat) : Rat) = (((1 + 2 ^ r.2 * 2 ^ r.2 : Nat) : Rat)) ^ h := natCast_pow' _ _
    have e3 : ((9 ^ h : Nat) : Rat) = ((9 : Nat) : Rat) ^ h := natCast_pow' _ _
    have e4 : ((1 + 2 ^ r.2 * 2 ^ r.2 : Nat) : Rat) = 1 + qOf r.2 ^ 2 := by
      unfold qOf; rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; grind
    rw [e1, e2, e3, e4] at hc; exact hc
  have hD0 : 0 ≤ ((d * (d + 1) : Nat) : Rat) := natCast_nonneg' _
  have := Rat.mul_le_mul_of_nonneg_left hgeom hD0
  grind

/-! ## At least half of the slots are eligible -/

theorem not_eligible_witness {d B : Nat} {hs : List ((Fin d → Rat) × Nat)} {x : Fin d → Rat} {b : Nat}
    (h : eligible d B hs x b = false) :
    ∃ r ∈ rows d, 0 < zr d r x ∧ qOf r.2 ^ 3 < Wt d B r b hs := by
  unfold eligible at h
  rw [List.all_eq_false] at h
  obtain ⟨r, hr, hn⟩ := h
  refine ⟨r, hr, ?_, ?_⟩
  · rcases Classical.em (0 < zr d r x) with h1 | h1
    · exact h1
    · exfalso; apply hn; simp; left; grind
  · rcases Classical.em (qOf r.2 ^ 3 < Wt d B r b hs) with h1 | h1
    · exact h1
    · exfalso; apply hn; simp; right; grind

theorem eligible_count (d K : Nat) (hd : 1 ≤ d) (hK : d ≤ K)
    (hs : List ((Fin d → Rat) × Nat)) (hnn : ∀ p ∈ hs, ∀ j, 0 ≤ p.1 j)
    (hPhi : Phi d (16 * K) hs ≤ ((d * (d + 1) : Nat) : Rat)) (x : Fin d → Rat) (hx : LightVec d x) :
    ((16 * K : Nat) : Rat) ≤ 2 * (((List.range (16 * K)).filter (eligible d (16 * K) hs x)).length : Rat) := by
  have hBr : (0 : Rat) ≤ ((16 * K : Nat) : Rat) := natCast_nonneg' _
  -- split the slots into eligible and ineligible
  have hsplit : (((List.range (16 * K)).filter (eligible d (16 * K) hs x)).length : Rat) +
      (((List.range (16 * K)).filter (fun b => !eligible d (16 * K) hs x b)).length : Rat) = ((16 * K : Nat) : Rat) := by
    rw [← listSum_ite_count', ← listSum_ite_count', ← listSum_add]
    rw [listSum_congr' _ (g := fun _ => 1) (fun b _ => by cases eligible d (16 * K) hs x b <;> simp <;> grind),
      listSum_const', List.length_range]; grind
  -- ineligible slots are covered by heavy slots of touched rows
  let ind : Fin d × Nat → Nat → Rat := fun r b => if 0 < zr d r x ∧ qOf r.2 ^ 3 < Wt d (16 * K) r b hs then 1 else 0
  have hind0 : ∀ r b, 0 ≤ ind r b := fun r b => by simp only [ind]; split <;> decide
  have hN : (((List.range (16 * K)).filter (fun b => !eligible d (16 * K) hs x b)).length : Rat) ≤
      listSum (List.range (16 * K)) (fun b => listSum (rows d) (fun r => ind r b)) := by
    rw [← listSum_ite_count']
    apply listSum_le_listSum; intro b _
    cases he : eligible d (16 * K) hs x b
    · obtain ⟨r, hr, h1, h2⟩ := not_eligible_witness he
      have := mem_le_listSum_of_nonneg (f := fun r => ind r b) hr (fun r' _ => hind0 r' b)
      simp only [ind, h1, h2, and_self, ↓reduceIte] at this; simp; exact this
    · simp; exact listSum_nonneg (fun r _ => hind0 r b)
  rw [listSum_comm'] at hN
  have hrow : ∀ r ∈ rows d, listSum (List.range (16 * K)) (fun b => ind r b) ≤
      (if 0 < zr d r x then 1 / qOf r.2 else 0) * (((16 * K : Nat) : Rat) / 2) := by
    intro r hr
    have hq := qOf_pos r.2
    by_cases hz : 0 < zr d r x
    · rw [if_pos hz]
      rw [listSum_congr' _ (g := fun b => if decide (qOf r.2 ^ 3 < Wt d (16 * K) r b hs) then 1 else 0)
        (fun b _ => by simp only [ind, hz, true_and]; by_cases hw : qOf r.2 ^ 3 < Wt d (16 * K) r b hs <;> simp [hw]),
        listSum_ite_count']
      have hc := natCast_le' (heavy_count d K hd hK r hr hs hnn hPhi)
      generalize ((List.range (16 * K)).filter (fun b => decide (qOf r.2 ^ 3 < Wt d (16 * K) r b hs))).length = h at hc ⊢
      have e : ((2 * 2 ^ r.2 * h : Nat) : Rat) = 2 * qOf r.2 * (h : Rat) := by unfold qOf; grind
      rw [e] at hc
      have e2 : 1 / qOf r.2 * (((16 * K : Nat) : Rat) / 2) = ((16 * K : Nat) : Rat) / (2 * qOf r.2) := by grind
      rw [e2, le_div_iff' (by grind)]; grind
    · rw [if_neg hz]
      rw [listSum_congr' _ (g := fun _ => 0) (fun b _ => by simp only [ind, hz, false_and, ↓reduceIte]), listSum_zero']
      grind
  have hsum := listSum_le_listSum hrow
  rw [listSum_mul_const'] at hsum
  have htouch := touched_inv_sum_le x hx
  have hT0 : 0 ≤ listSum (rows d) (fun r => if 0 < zr d r x then 1 / qOf r.2 else 0) :=
    listSum_nonneg (fun r _ => by have := inv_pos' (qOf_pos r.2); split <;> grind)
  have := Rat.mul_le_mul_of_nonneg_right htouch (by grind : (0 : Rat) ≤ ((16 * K : Nat) : Rat) / 2)
  grind

/-! ## Placement specification and invariant preservation -/

theorem choosePool_spec (d K : Nat) (hd : 1 ≤ d) (hK : d ≤ K)
    (hs : List ((Fin d → Rat) × Nat)) (hnn : ∀ p ∈ hs, ∀ j, 0 ≤ p.1 j)
    (hPhi : Phi d (16 * K) hs ≤ ((d * (d + 1) : Nat) : Rat)) (x : Fin d → Rat) (hx : LightVec d x) :
    choosePool d K hs x < 16 * K ∧ eligible d (16 * K) hs x (choosePool d K hs x) = true ∧
      Phi d (16 * K) (hs ++ [(x, choosePool d K hs x)]) ≤ Phi d (16 * K) hs := by
  let E := (List.range (16 * K)).filter (eligible d (16 * K) hs x)
  have hcnt := eligible_count d K hd hK hs hnn hPhi x hx
  have hBpos : (0 : Rat) < ((16 * K : Nat) : Rat) := by
    have := natCast_lt' (show 0 < 16 * K by omega); simpa using this
  have hEne : E ≠ [] := by
    intro h; have : E.length = 0 := by rw [h]; rfl
    simp only [E] at this; rw [this] at hcnt; grind
  have hEnd : E.Nodup := List.Pairwise.filter _ List.nodup_range
  have hEsub : ∀ c ∈ E, c < 16 * K := fun c hc => List.mem_range.mp (List.mem_filter.mp hc).1
  have hav := Phi_average d (16 * K) (by omega) hs x hnn hx.1 E hEnd hEsub hcnt
  obtain ⟨c, hcE, hcle⟩ := exists_le_of_listSum_le' E _ _ hEne hav
  have hsome : ((List.range (16 * K)).find? (fun b => eligible d (16 * K) hs x b &&
      decide (Phi d (16 * K) (hs ++ [(x, b)]) ≤ Phi d (16 * K) hs))).isSome = true := by
    rw [List.find?_isSome]
    refine ⟨c, List.mem_range.mpr (hEsub c hcE), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(List.mem_filter.mp hcE).2, hcle⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
  have hbm := List.mem_of_find?_eq_some hb
  have hbp := List.find?_some hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbp
  have hcp : choosePool d K hs x = b := by unfold choosePool; rw [hb]; rfl
  rw [hcp]
  exact ⟨List.mem_range.mp hbm, hbp.1, hbp.2⟩

theorem eligible_Wt_le {d B : Nat} {hs : List ((Fin d → Rat) × Nat)} {x : Fin d → Rat} {b : Nat}
    (he : eligible d B hs x b = true) (r : Fin d × Nat) (hr : r ∈ rows d) (hz : 0 < zr d r x) :
    Wt d B r b hs ≤ qOf r.2 ^ 3 := by
  unfold eligible at he; rw [List.all_eq_true] at he
  have := he r hr; simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · exfalso; grind
  · exact h

/-- One placement preserves the pool invariant, provided the cumulative budget is respected. -/
theorem poolInv_step (d K : Nat) (hd : 1 ≤ d) (hK : d ≤ K)
    (hs : List ((Fin d → Rat) × Nat)) (hinv : PoolInv d K hs) (x : Fin d → Rat) (hx : LightVec d x)
    (hbud : ∀ j, cumLoad hs j + x j ≤ (K : Rat)) :
    PoolInv d K (hs ++ [(x, choosePool d K hs x)]) := by
  obtain ⟨hPhi, hW, hcum, hnn⟩ := hinv
  obtain ⟨_, helig, hPhi'⟩ := choosePool_spec d K hd hK hs hnn hPhi x hx
  have hB : 0 < 16 * K := by omega
  refine ⟨Rat.le_trans hPhi' hPhi, ?_, ?_, ?_⟩
  · intro r hr b
    rw [Wt_append]
    have hW0 := Wt_pos d (16 * K) hB r b hs hnn
    have hz0 := zr_nonneg r x hx.1
    have hq3 : 0 ≤ qOf r.2 ^ 3 := rpow_nonneg' (Rat.le_of_lt (qOf_pos _)) 3
    by_cases hcb : choosePool d K hs x = b
    · have hcb' : (choosePool d K hs x == b) = true := by simp [hcb]
      rw [hcb']
      by_cases hz : 0 < zr d r x
      · have h1 := eligible_Wt_le helig r hr hz
        rw [hcb] at h1
        have h2 := wFactor_true_le_two (16 * K) hB _ hz0 (zr_le_one r x)
        have := mul_le_mul_both' h1 h2 (Rat.le_of_lt hW0) (Rat.le_of_lt (wFactor_pos _ hB _ hz0 true))
        grind
      · have hz' : zr d r x = 0 := by grind
        have e : wFactor (16 * K) (zr d r x) true = 1 := by rw [hz', wFactor_true]; grind
        rw [e]; have := hW r hr b; grind
    · have hcb' : (choosePool d K hs x == b) = false := by simp [hcb]
      rw [hcb']
      have h2 := wFactor_false_le_one (16 * K) hB _ hz0
      have := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt hW0)
      have := hW r hr b; grind
  · intro j; unfold cumLoad; rw [listSum_append]; have := hbud j; simp only [listSum_cons, listSum_nil]
    unfold cumLoad at this; grind
  · intro p hp j; rcases List.mem_append.mp hp with h | h
    · exact hnn p h j
    · simp at h; rw [h]; exact hx.1 j

theorem poolInv_nil (d K : Nat) : PoolInv d K [] := by
  refine ⟨by rw [Phi_nil]; exact Rat.le_refl, ?_, ?_, ?_⟩
  · intro r _ b; simp only [Wt, listProd_nil]
    have h1 : (1 : Rat) ≤ qOf r.2 := by unfold qOf; exact natCast_le' Nat.one_le_two_pow
    have := one_le_rpow' h1 3; grind
  · intro j; simp only [cumLoad, listSum_nil]; exact natCast_nonneg' K
  · intro p hp; cases hp


/-! ## Capacity: every slot stays feasible -/

theorem nat_floor' (S : Rat) (hS : 0 ≤ S) : ∃ n : Nat, (n : Rat) ≤ S ∧ S < (n : Rat) + 1 := by
  have h1 := Rat.floor_le S
  have h2 := Rat.lt_floor_add_one S
  have hz : 0 ≤ S.floor := by
    rcases Int.lt_or_le S.floor 0 with h | h
    · exfalso
      have : S.floor + 1 ≤ 0 := by omega
      have := (Rat.intCast_le_intCast).mpr this
      grind
    · exact h
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hz
  rw [hk] at h1 h2
  have e : (((k : Int) : Rat)) = (k : Rat) := by rfl
  have e2 : (((k : Int) + 1 : Int) : Rat) = (k : Rat) + 1 := by rw [Rat.intCast_add, e]; rfl
  refine ⟨k, ?_, ?_⟩
  · rw [e] at h1; exact h1
  · rw [e2] at h2; exact h2

/-- Chain lower bound: entries in `[0,1]` with sum `n + f` (`f ∈ [0,1]`) have `∏ (1 + z) ≥ 2^n (1 + f)`. -/
theorem chain_lower {α : Type} (xs : List α) (z : α → Rat) (hz0 : ∀ a ∈ xs, 0 ≤ z a) (hz1 : ∀ a ∈ xs, z a ≤ 1) :
    ∀ (n : Nat) (f : Rat), 0 ≤ f → f ≤ 1 → listSum xs z = (n : Rat) + f →
      (2 : Rat) ^ n * (1 + f) ≤ listProd xs (fun a => 1 + z a) := by
  induction xs with
  | nil =>
    intro n f hf0 _ hs
    simp only [listSum_nil] at hs
    have hn0 : n = 0 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact h
      · have := natCast_le' (show 1 ≤ n by omega); grind
    subst hn0
    have hf : f = 0 := by grind
    subst hf; simp only [listProd_nil, Rat.pow_zero]; grind
  | cons a rest ih =>
    intro n f hf0 hf1 hs
    have ha0 := hz0 a List.mem_cons_self
    have ha1 := hz1 a List.mem_cons_self
    have ih' := ih (fun y hy => hz0 y (List.mem_cons_of_mem a hy)) (fun y hy => hz1 y (List.mem_cons_of_mem a hy))
    have hrest0 : 0 ≤ listSum rest z := listSum_nonneg (fun y hy => hz0 y (List.mem_cons_of_mem a hy))
    simp only [listSum_cons] at hs
    simp only [listProd_cons]
    have h2pos : ∀ m : Nat, 0 < (2 : Rat) ^ m := fun m => rpow_pos' (by decide) m
    rcases Classical.em (z a ≤ f) with hle | hlt
    · have hr := ih' n (f - z a) (by grind) (by grind) (by grind)
      have key : 1 + f ≤ (1 + z a) * (1 + (f - z a)) := by
        have := Rat.mul_nonneg ha0 (show 0 ≤ f - z a by grind); grind
      have h1 := Rat.mul_le_mul_of_nonneg_left key (Rat.le_of_lt (h2pos n))
      have h2 := Rat.mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 + z a by grind)
      grind
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; exfalso; have : ((0 : Nat) : Rat) = 0 := rfl; grind
        · exact ⟨n - 1, by omega⟩
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
      have hr := ih' k (1 + f - z a) (by grind) (by grind) (by grind)
      have key : 2 * (1 + f) ≤ (1 + z a) * (1 + (1 + f - z a)) := by
        have := Rat.mul_nonneg (show 0 ≤ z a - f by grind) (show 0 ≤ 1 - z a by grind); grind
      have h1 := Rat.mul_le_mul_of_nonneg_left key (Rat.le_of_lt (h2pos k))
      have h2 := Rat.mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 + z a by grind)
      rw [Rat.pow_succ]; grind

theorem listProd_map' {α β : Type} (xs : List α) (g : α → β) (f : β → Rat) :
    listProd (xs.map g) f = listProd xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, listProd_cons, ih]

theorem prod_one_add_le_four_pow {α : Type} (xs : List α) (y : α → Rat) (hy : ∀ a ∈ xs, 0 ≤ y a) (k : Nat)
    (hk : listSum xs y ≤ (k : Rat)) : listProd xs (fun a => 1 + y a) ≤ (2 : Rat) ^ (2 * k) := by
  have h := prod_one_add_le_two_pow_even (xs.map y) k
    (fun v hv => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv; exact hy a ha)
    (by rw [listSum_map]; exact hk)
  rw [listProd_map', natCast_pow'] at h; exact h

theorem wFactor_mul (B : Nat) (hB : 0 < B) (z : Rat) (hz : 0 ≤ z) (hit : Bool) :
    wFactor B z hit * (1 + 2 * z / (B : Rat)) = 1 + (if hit then z else 0) := by
  have hBr : (0 : Rat) < (B : Rat) := natCast_lt' hB
  have h2 : 0 ≤ 2 * z / (B : Rat) := div_nonneg' (by grind) hBr
  unfold wFactor; grind

theorem qOf_cube (u : Nat) : qOf u ^ 3 = (2 : Rat) ^ (3 * u) := by
  unfold qOf; rw [natCast_pow', Nat.mul_comm, rpow_mul']; rfl

/-- Per-row hit bound from the weight cap `W ≤ 2 q^3`. -/
theorem row_hits_le (d B : Nat) (hB : 0 < B) (r : Fin d × Nat) (b : Nat) (hs : List ((Fin d → Rat) × Nat))
    (hnn : ∀ p ∈ hs, ∀ j, 0 ≤ p.1 j) (hW : Wt d B r b hs ≤ 2 * qOf r.2 ^ 3) :
    listSum hs (fun p => if p.2 == b then zr d r p.1 else 0) ≤
      3 * (r.2 : Rat) + 3 + 4 * listSum hs (fun p => zr d r p.1) / (B : Rat) := by
  have hBr : (0 : Rat) < (B : Rat) := natCast_lt' hB
  let H : (Fin d → Rat) × Nat → Rat := fun p => if p.2 == b then zr d r p.1 else 0
  let Y : (Fin d → Rat) × Nat → Rat := fun p => 2 * zr d r p.1 / (B : Rat)
  have hH0 : ∀ p ∈ hs, 0 ≤ H p := fun p hp => by
    simp only [H]; split
    · exact zr_nonneg r p.1 (hnn p hp)
    · exact Rat.le_refl
  have hH1 : ∀ p ∈ hs, H p ≤ 1 := fun p _ => by
    simp only [H]; split
    · exact zr_le_one r p.1
    · decide
  have hY0 : ∀ p ∈ hs, 0 ≤ Y p := fun p hp => div_nonneg' (by have := zr_nonneg r p.1 (hnn p hp); grind) hBr
  -- W · ∏ (1 + Y) = ∏ (1 + H)
  have hprod : Wt d B r b hs * listProd hs (fun p => 1 + Y p) = listProd hs (fun p => 1 + H p) := by
    unfold Wt; rw [← listProd_mul']; apply listProd_congr'; intro p hp
    exact wFactor_mul B hB _ (zr_nonneg r p.1 (hnn p hp)) _
  -- choose k ≥ ∑ Y
  have hYs : listSum hs Y = 2 * listSum hs (fun p => zr d r p.1) / (B : Rat) := by
    simp only [Y]
    rw [listSum_congr' _ (g := fun p => (2 / (B : Rat)) * zr d r p.1) (fun p _ => by grind), listSum_const_mul]; grind
  obtain ⟨k, hk1, hk2⟩ := nat_floor' (listSum hs Y) (listSum_nonneg hY0)
  have hkc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
  have hY4 := prod_one_add_le_four_pow hs Y hY0 (k + 1) (by rw [hkc]; grind)
  -- floor decomposition of S = ∑ H
  obtain ⟨n, hn1, hn2⟩ := nat_floor' (listSum hs H) (listSum_nonneg hH0)
  have hch := chain_lower hs H hH0 hH1 n (listSum hs H - n) (by grind) (by grind) (by grind)
  have hW0 := Rat.le_of_lt (Wt_pos d B hB r b hs hnn)
  have hP0 : 0 ≤ listProd hs (fun p => 1 + Y p) := listProd_nonneg (fun p hp => by have := hY0 p hp; grind)
  have hup : listProd hs (fun p => 1 + H p) ≤ (2 : Rat) ^ (1 + 3 * r.2 + 2 * (k + 1)) := by
    rw [← hprod, rpow_add', rpow_add', Rat.pow_succ, Rat.pow_zero, ← qOf_cube]
    have := mul_le_mul_both' hW hY4 hW0 hP0; grind
  -- conclude S ≤ N
  let N := 1 + 3 * r.2 + 2 * (k + 1)
  have hSN : listSum hs H ≤ (N : Rat) := by
    rcases Nat.lt_or_ge n N with hlt | hge
    · have := natCast_le' (show n + 1 ≤ N by omega)
      have : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
      grind
    · have hpow : (2 : Rat) ^ N ≤ (2 : Rat) ^ n := rpow_le_rpow_right' (by decide) hge
      have hpos := rpow_pos' (show (0 : Rat) < 2 by decide) n
      have hc2 : (2 : Rat) ^ n * (1 + (listSum hs H - n)) ≤ (2 : Rat) ^ n := Rat.le_trans hch (Rat.le_trans hup hpow)
      have hf0 : listSum hs H - n ≤ 0 := by
        rcases Classical.em (listSum hs H - n ≤ 0) with h | h
        · exact h
        · exfalso; have := Rat.mul_pos hpos (show 0 < listSum hs H - n by grind); grind
      have hnN : n ≤ N := by
        rcases Nat.lt_or_ge N n with h | h
        · exfalso
          have h1 : (2 : Rat) ^ (N + 1) ≤ (2 : Rat) ^ n := rpow_le_rpow_right' (by decide) h
          have hposN := rpow_pos' (show (0 : Rat) < 2 by decide) N
          rw [Rat.pow_succ] at h1
          have h2 : (2 : Rat) ^ n ≤ (2 : Rat) ^ N := by
            have := Rat.mul_le_mul_of_nonneg_left (show (1 : Rat) ≤ 1 + (listSum hs H - n) by grind) (Rat.le_of_lt hpos)
            grind
          grind
        · exact h
      have := natCast_le' hnN; grind
  have hNle : (N : Rat) ≤ 3 * (r.2 : Rat) + 3 + 4 * listSum hs (fun p => zr d r p.1) / (B : Rat) := by
    have e : (N : Rat) = 1 + 3 * (r.2 : Rat) + 2 * ((k : Rat) + 1) := by simp only [N]; grind
    rw [e]
    have e2 : 4 * listSum hs (fun p => zr d r p.1) / (B : Rat) = 2 * (2 * listSum hs (fun p => zr d r p.1) / (B : Rat)) := by grind
    rw [e2, ← hYs]; grind
  exact Rat.le_trans hSN hNle

theorem tail_step (a q : Rat) (hq : 0 < q) :
    (3 * a + 3) / q + (6 * (a + 1) + 12) / (2 * q) = (6 * a + 12) / q := by grind

theorem tail_identity : ∀ (n a : Nat), listSum (List.range' a n) (fun u => (3 * (u : Rat) + 3) / qOf u) +
    (6 * ((a + n : Nat) : Rat) + 12) / qOf (a + n) = (6 * (a : Rat) + 12) / qOf a := by
  intro n
  induction n with
  | zero => intro a; simp only [List.range'_zero, listSum_nil, Nat.add_zero]; grind
  | succ k ih =>
    intro a
    rw [List.range'_succ, listSum_cons]
    have h := ih (a + 1)
    have e : a + 1 + k = a + (k + 1) := by omega
    rw [e] at h
    have hq := qOf_pos a
    have hs := qOf_succ a
    have hc : ((a + 1 : Nat) : Rat) = (a : Rat) + 1 := by grind
    rw [hc] at h
    have : (3 * (a : Rat) + 3) / qOf a + (6 * ((a : Rat) + 1) + 12) / qOf (a + 1) = (6 * (a : Rat) + 12) / qOf a := by
      rw [hs]; exact tail_step _ _ hq
    grind

theorem tail_sum_le (d : Nat) : listSum (List.range' 6 (d + 1)) (fun u => (3 * (u : Rat) + 3) / qOf u) ≤ 3 / 4 := by
  have h := tail_identity (d + 1) 6
  have h6 : qOf 6 = 64 := by decide
  rw [h6] at h
  have hq := qOf_pos (6 + (d + 1))
  have : 0 ≤ (6 * ((6 + (d + 1) : Nat) : Rat) + 12) / qOf (6 + (d + 1)) :=
    div_nonneg' (by have := natCast_nonneg' (6 + (d + 1)); grind) hq
  have e : ((6 : Nat) : Rat) = 6 := rfl
  grind

/-- **Static pool capacity.** Under the pool invariant, every slot's cumulative load is `≤ 1`. -/
theorem slotLoad_le_one (d K : Nat) (hd : 1 ≤ d) (hK : d ≤ K)
    (hs : List ((Fin d → Rat) × Nat)) (hinv : PoolInv d K hs) (hlight : ∀ p ∈ hs, LightVec d p.1)
    (b : Nat) (j : Fin d) : slotLoad hs b j ≤ 1 := by
  obtain ⟨_, hW, hcum, hnn⟩ := hinv
  have hB : 0 < 16 * K := by omega
  have hBr : (0 : Rat) < ((16 * K : Nat) : Rat) := by
    have := natCast_lt' (show 0 < 16 * K by omega); simpa using this
  have hxj : ∀ p ∈ hs, p.1 j ≤ 1 / 64 := fun p hp =>
    Rat.le_trans (fin_le_finSum_of_nonneg (j := j) (hlight p hp).1) (hlight p hp).2
  let U := List.range' 6 (d + 1)
  have hrowmem : ∀ u ∈ U, ((j, u) : Fin d × Nat) ∈ rows d := by
    intro u hu; unfold rows; apply List.mem_flatMap.mpr
    exact ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨u, hu, rfl⟩⟩
  -- expand each coordinate along its rows
  have hexp : slotLoad hs b j = listSum U (fun u => (1 / qOf u) *
      listSum hs (fun p => if p.2 == b then zr d (j, u) p.1 else 0)) := by
    unfold slotLoad
    rw [listSum_congr' hs (g := fun p => listSum U (fun u => (1 / qOf u) * (if p.2 == b then zr d (j, u) p.1 else 0)))]
    · rw [listSum_comm']; apply listSum_congr'; intro u _; rw [listSum_const_mul]
    · intro p hp
      by_cases hpb : (p.2 == b) = true
      · simp only [hpb, ↓reduceIte]
        rw [← listSum_zr_div d j p.1 (hnn p hp j) (hxj p hp)]
        apply listSum_congr'; intro u _; grind
      · have hpb' : (p.2 == b) = false := by simpa using hpb
        simp only [hpb', Bool.false_eq_true, ↓reduceIte]
        rw [listSum_congr' U (g := fun _ => 0) (fun u _ => by grind), listSum_zero']
  rw [hexp]
  -- bound each row
  have hrow : ∀ u ∈ U, (1 / qOf u) * listSum hs (fun p => if p.2 == b then zr d (j, u) p.1 else 0) ≤
      (3 * (u : Rat) + 3) / qOf u + (4 / ((16 * K : Nat) : Rat)) * (listSum hs (fun p => zr d (j, u) p.1) / qOf u) := by
    intro u hu
    have h := row_hits_le d (16 * K) hB (j, u) b hs hnn (hW (j, u) (hrowmem u hu) b)
    have hq := qOf_pos u
    have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (inv_pos' hq))
    grind
  refine Rat.le_trans (listSum_le_listSum hrow) ?_
  rw [listSum_add, listSum_const_mul]
  have htail := tail_sum_le d
  have hZ : listSum U (fun u => listSum hs (fun p => zr d (j, u) p.1) / qOf u) = cumLoad hs j := by
    unfold cumLoad
    rw [listSum_congr' U (g := fun u => listSum hs (fun p => zr d (j, u) p.1 / qOf u))
      (fun u _ => by
        have hq := qOf_pos u
        have e : listSum hs (fun p => zr d (j, u) p.1) / qOf u = listSum hs (fun p => zr d (j, u) p.1) * (1 / qOf u) := by grind
        rw [e, ← listSum_mul_const']; apply listSum_congr'; intro p _; grind)]
    rw [← listSum_comm']; apply listSum_congr'; intro p hp
    exact listSum_zr_div d j p.1 (hnn p hp j) (hxj p hp)
  rw [hZ]
  have hc := hcum j
  have hK4 : (4 / ((16 * K : Nat) : Rat)) * cumLoad hs j ≤ 1 / 4 := by
    have e : ((16 * K : Nat) : Rat) = 16 * (K : Rat) := by grind
    rw [e] at hBr ⊢
    have hc0 : 0 ≤ cumLoad hs j := listSum_nonneg (fun p hp => hnn p hp j)
    have : (4 / (16 * (K : Rat))) * cumLoad hs j = cumLoad hs j / (4 * (K : Rat)) := by grind
    rw [this, div_le_iff' (by grind)]; grind
  grind

end DVBP
