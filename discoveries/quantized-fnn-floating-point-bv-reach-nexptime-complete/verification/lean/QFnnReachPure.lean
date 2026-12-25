import QFnnReachBits

/-!
# Pure combinatorics on mantissa-position predicates

`GoodP` is the position-level meaning of the output specification `phi2F` (each atom replaced
by its mantissa-position semantics, shift pairs by `SPsem`). We show
* `good_solvable`: `GoodP → tiling exists` (mask derivations U_H, U_P, R, then read off τ);
* `complete_good`: a tiling yields position predicates `Pw` satisfying `GoodP`.
-/

namespace QFnnReach

/-- BV xor `(a & ~b) | (~a & b)` on one bit. -/
def bx (a b : Bool) : Bool := a && !b || !a && b

/-- Meaning of a shift pair: `y` vanishes on `(p-d, p]` and `y[i] = a[i+d]`. -/
def SPsem (p d : Nat) (y a : Nat → Bool) : Prop :=
  (∀ j, 1 ≤ j → j ≤ p → p - d < j → y j = false) ∧
  (∀ i, 1 ≤ i → i + d ≤ p → y i = a (i + d))

def GoodP (p W N T : Nat) (H V : Nat → Nat → Bool) (init : List Nat) (F : Nat → Nat → Bool) :
    Prop :=
  (SPsem p 1 (F 2) (F 1) ∧ ∀ j, 1 ≤ j → j ≤ p → bx (F 1 j) (F 2 j) = decide (j = W)) ∧
  (SPsem p 1 (F 4) (F 3) ∧
    ∀ j, 1 ≤ j → j ≤ p → bx (F 3 j) (F 4 j) = bx (decide (j = N)) (decide (j = p))) ∧
  ((SPsem p W (F 6) (F 5) ∧ (∀ j, 1 ≤ j → j ≤ p → F 5 j = (F 6 j || decide (j = N))) ∧
      ∀ j, 1 ≤ j → j ≤ p → (F 5 j && F 3 j) = false)) ∧
  (∀ j, 1 ≤ j → j ≤ p → (∃ s, s < T ∧ F (7 + 3 * s) j = true) ∨ F 3 j = true) ∧
  (∀ t, t < T → (∀ j, 1 ≤ j → j ≤ p → (F (7 + 3 * t) j && F 3 j) = false) ∧
      SPsem p 1 (F (8 + 3 * t)) (F (7 + 3 * t)) ∧ SPsem p W (F (9 + 3 * t)) (F (7 + 3 * t))) ∧
  (∀ t, t < T → ∀ s, s < T →
      (t ≠ s → ∀ j, 1 ≤ j → j ≤ p → (F (7 + 3 * t) j && F (7 + 3 * s) j) = false) ∧
      (H t s = false → ∀ j, 1 ≤ j → j ≤ p →
          (F (7 + 3 * t) j && F (8 + 3 * s) j && !F 5 j) = false) ∧
      (V t s = false → ∀ j, 1 ≤ j → j ≤ p → (F (7 + 3 * t) j && F (9 + 3 * s) j) = false)) ∧
  (∀ c, c < init.length → ∀ j, 1 ≤ j → j ≤ p →
      (F (7 + 3 * init.getD c 0) j && decide (j = c + 1)) = decide (j = c + 1))

/-- Tiling solvability with side length `W`. -/
def SolvW (W T : Nat) (H V : Nat → Nat → Bool) (init : List Nat) : Prop :=
  ∃ τ : Nat → Nat → Nat, (∀ r c, r < W → c < W → τ r c < T) ∧
    (∀ c (h : c < init.length), τ 0 c = init[c]) ∧
    (∀ r c, r < W → c + 1 < W → H (τ r c) (τ r (c + 1)) = true) ∧
    (∀ r c, r + 1 < W → c < W → V (τ r c) (τ (r + 1) c) = true)

theorem dd {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : decide P = decide Q :=
  decide_eq_decide.mpr h

/-! ## Arithmetic helpers -/

theorem down_ind (p W : Nat) (hW : 1 ≤ W) (P : Nat → Prop)
    (hstep : ∀ j, 1 ≤ j → j ≤ p → (j + W ≤ p → P (j + W)) → P j) :
    ∀ j, 1 ≤ j → j ≤ p → P j := by
  have key : ∀ k j, p - j ≤ k → 1 ≤ j → j ≤ p → P j := by
    intro k
    induction k with
    | zero => intro j hk h1 h2; exact hstep j h1 h2 (fun h => by omega)
    | succ k ih =>
      intro j hk h1 h2
      exact hstep j h1 h2 (fun h => ih (j + W) (by omega) (by omega) h)
  intro j h1 h2
  exact key (p - j) j (Nat.le_refl _) h1 h2

theorem divmod_eq {W q c : Nat} (hW : 0 < W) (hc : c < W) :
    (W * q + c) / W = q ∧ (W * q + c) % W = c := by
  constructor
  · rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hc, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

theorem pred_divmod {W j : Nat} (hW : 0 < W) (hj : j % W ≠ 0) :
    (j - 1) / W = j / W ∧ (j - 1) % W = j % W - 1 := by
  have h := Nat.div_add_mod j W
  have hlt := Nat.mod_lt j hW
  have : j - 1 = W * (j / W) + (j % W - 1) := by omega
  rw [this]
  exact divmod_eq hW (by omega)

theorem add_divmod {W j : Nat} (hW : 0 < W) :
    (j + W) / W = j / W + 1 ∧ (j + W) % W = j % W := by
  have h := Nat.div_add_mod j W
  have hlt := Nat.mod_lt j hW
  have : j + W = W * (j / W + 1) + j % W := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this]
  exact divmod_eq hW hlt

theorem div_lt_of_lt_sq {W x : Nat} (hW : 0 < W) (h : x < W * W) : x / W < W :=
  (Nat.div_lt_iff_lt_mul hW).mpr h

theorem rowEnd {W N j : Nat} (hW : 1 ≤ W) (hN : N = W * W) (hj : j ≤ N) :
    ((j + W ≤ N ∧ j % W = 0) ∨ j = N) ↔ j % W = 0 := by
  constructor
  · rintro (⟨_, h⟩ | h)
    · exact h
    · subst h; rw [hN]; exact Nat.mul_mod_right W W
  · intro h
    by_cases hjN : j = N
    · exact Or.inr hjN
    left
    refine ⟨?_, h⟩
    have hd := Nat.div_add_mod j W
    rw [h, Nat.add_zero] at hd
    have hq : j / W < W := div_lt_of_lt_sq (by omega) (by rw [← hN]; omega)
    have := Nat.mul_le_mul_left W (show j / W + 1 ≤ W by omega)
    rw [Nat.mul_add, Nat.mul_one, hd, ← hN] at this
    exact this

/-! ## Mask derivations -/

theorem bx_solve {a b c : Bool} (h : bx a b = c) : a = bx c b := by
  subst h; cases a <;> cases b <;> rfl

theorem mask_UH {p W : Nat} {f g : Nat → Bool} (hWp : W < p) (sp : SPsem p 1 g f)
    (x : ∀ j, 1 ≤ j → j ≤ p → bx (f j) (g j) = decide (j = W)) :
    ∀ j, 1 ≤ j → j ≤ p → f j = decide (j ≤ W) := by
  apply down_ind p 1 (Nat.le_refl 1)
  intro j h1 h2 ih
  have hx := x j h1 h2
  by_cases hj : j + 1 ≤ p
  · rw [sp.2 j h1 hj, ih hj] at hx
    rw [bx_solve hx, Bool.eq_iff_iff]; simp [bx]; omega
  · rw [sp.1 j h1 h2 (by omega)] at hx
    rw [bx_solve hx, Bool.eq_iff_iff]; simp [bx]; omega

theorem mask_UP {p N : Nat} {f g : Nat → Bool} (hNp : N < p) (sp : SPsem p 1 g f)
    (x : ∀ j, 1 ≤ j → j ≤ p → bx (f j) (g j) = bx (decide (j = N)) (decide (j = p))) :
    ∀ j, 1 ≤ j → j ≤ p → f j = decide (N < j) := by
  apply down_ind p 1 (Nat.le_refl 1)
  intro j h1 h2 ih
  have hx := x j h1 h2
  by_cases hj : j + 1 ≤ p
  · rw [sp.2 j h1 hj, ih hj] at hx
    rw [bx_solve hx, Bool.eq_iff_iff]; simp [bx]; omega
  · rw [sp.1 j h1 h2 (by omega)] at hx
    rw [bx_solve hx, Bool.eq_iff_iff]; simp [bx]; omega

theorem mask_R {p W N : Nat} {f g : Nat → Bool} (hW : 1 ≤ W) (hN : N = W * W) (hp : p = N + W)
    (sp : SPsem p W g f) (hor : ∀ j, 1 ≤ j → j ≤ p → f j = (g j || decide (j = N)))
    (hlow : ∀ j, 1 ≤ j → j ≤ p → (f j && decide (N < j)) = false) :
    ∀ j, 1 ≤ j → j ≤ p → f j = decide (j ≤ N ∧ j % W = 0) := by
  apply down_ind p W hW
  intro j h1 h2 ih
  by_cases hjN : N < j
  · have := hlow j h1 h2
    simp [hjN] at this
    rw [this]
    simp
    omega
  · have hjW : j + W ≤ p := by omega
    rw [hor j h1 h2, sp.2 j h1 hjW, ih hjW, Nat.add_mod_right]
    have key := rowEnd hW hN (by omega : j ≤ N)
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨by omega, key.mp h⟩
    · intro h; exact key.mpr h.2

/-! ## Soundness: reading off a tiling -/

def findIdx (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if f 0 then 0 else findIdx (fun t => f (t + 1)) n + 1

theorem findIdx_spec : ∀ (n : Nat) (f : Nat → Bool), (∃ t, t < n ∧ f t = true) →
    findIdx f n < n ∧ f (findIdx f n) = true
  | 0, _, ⟨_, ht, _⟩ => absurd ht (Nat.not_lt_zero _)
  | n + 1, f, ⟨t, ht, hf⟩ => by
    simp only [findIdx]
    cases h0 : f 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hex : ∃ t, t < n ∧ f (t + 1) = true := by
        cases t with
        | zero => rw [h0] at hf; contradiction
        | succ t => exact ⟨t, by omega, hf⟩
      have := findIdx_spec n (fun t => f (t + 1)) hex
      exact ⟨by omega, this.2⟩
    · simp [h0]

theorem cell_le {W r c : Nat} (hr : r < W) (hc : c < W) : W * r + c + 1 ≤ W * W := by
  have := Nat.mul_le_mul_left W (show r + 1 ≤ W by omega)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem good_solvable {p W N T : Nat} {H V : Nat → Nat → Bool} {init : List Nat}
    {F : Nat → Nat → Bool} (hW : 1 ≤ W) (hN : N = W * W) (hp : p = N + W)
    (hm : init.length ≤ W) (hT : ∀ t ∈ init, t < T)
    (g : GoodP p W N T H V init F) : SolvW W T H V init := by
  obtain ⟨⟨sp1, x1⟩, ⟨sp2, x2⟩, ⟨sp3, ror, rlow⟩, cov, tb, pr, ini⟩ := g
  have hNW : W ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left W hW
  have mUH := mask_UH (by omega) sp1 x1
  have mUP := mask_UP (by omega) sp2 x2
  have mR := mask_R hW hN hp sp3 ror (fun j h1 h2 => by rw [← mUP j h1 h2]; exact rlow j h1 h2)
  have _ := mUH
  let τ := fun r c => findIdx (fun t => F (7 + 3 * t) (W * r + c + 1)) T
  have hex : ∀ r c, r < W → c < W → τ r c < T ∧ F (7 + 3 * τ r c) (W * r + c + 1) = true := by
    intro r c hr hc
    have hj := cell_le hr hc
    apply findIdx_spec
    rcases cov (W * r + c + 1) (by omega) (by omega) with h | h
    · exact h
    · rw [mUP _ (by omega) (by omega)] at h
      simp at h
      omega
  have huniq : ∀ r c t, r < W → c < W → t < T → F (7 + 3 * t) (W * r + c + 1) = true →
      τ r c = t := by
    intro r c t hr hc ht hF
    obtain ⟨h1, h2⟩ := hex r c hr hc
    have hj := cell_le hr hc
    by_cases h : τ r c = t
    · exact h
    · have := (pr t ht (τ r c) h1).1 (fun e => h e.symm) (W * r + c + 1) (by omega) (by omega)
      rw [hF, h2] at this
      simp at this
  refine ⟨τ, fun r c hr hc => (hex r c hr hc).1, ?_, ?_, ?_⟩
  · intro c hc
    have hcW : c < W := by omega
    have hg : init.getD c 0 = init[c] := by simp [List.getD_eq_getElem?_getD, hc]
    have hlt : init[c] < T := hT _ (List.getElem_mem hc)
    apply huniq 0 c _ (by omega) hcW hlt
    have := ini c hc (c + 1) (by omega) (by omega)
    rw [hg] at this
    simp at this
    rw [Nat.mul_zero, Nat.zero_add]
    exact this
  · intro r c hr hc
    obtain ⟨ha, hFa⟩ := hex r c hr (by omega)
    obtain ⟨hb, hFb⟩ := hex r (c + 1) hr hc
    have hj := cell_le hr hc
    cases hH : H (τ r c) (τ r (c + 1))
    · exfalso
      have := (pr _ ha _ hb).2.1 hH (W * r + c + 1) (by omega) (by omega)
      have e1 : F (8 + 3 * τ r (c + 1)) (W * r + c + 1) = true := by
        rw [(tb _ hb).2.1.2 _ (by omega) (by omega),
          show W * r + c + 1 + 1 = W * r + (c + 1) + 1 by omega]
        exact hFb
      have e2 : F 5 (W * r + c + 1) = false := by
        rw [mR _ (by omega) (by omega), show W * r + c + 1 = W * r + (c + 1) by omega,
          (divmod_eq (q := r) (by omega) hc).2]
        simp
      rw [hFa, e1, e2] at this
      simp at this
    · rfl
  · intro r c hr hc
    obtain ⟨ha, hFa⟩ := hex r c (by omega) hc
    obtain ⟨hb, hFb⟩ := hex (r + 1) c hr hc
    have hj := cell_le hr hc
    rw [Nat.mul_add, Nat.mul_one] at hj
    cases hV : V (τ r c) (τ (r + 1) c)
    · exfalso
      have := (pr _ ha _ hb).2.2 hV (W * r + c + 1) (by omega) (by omega)
      have hp' : W * r + c + 1 + W ≤ p := by omega
      have e1 : F (9 + 3 * τ (r + 1) c) (W * r + c + 1) = true := by
        rw [(tb _ hb).2.2.2 _ (by omega) hp',
          show W * r + c + 1 + W = W * (r + 1) + c + 1 by rw [Nat.mul_add, Nat.mul_one]; omega]
        exact hFb
      rw [hFa, e1] at this
      simp at this
    · rfl

/-! ## Completeness: position predicates of the intended witness -/

/-- Tile `t` sits at mantissa position `j = rW + c + 1`. -/
def tileP (W N : Nat) (τ : Nat → Nat → Nat) (t j : Nat) : Bool :=
  decide (1 ≤ j ∧ j ≤ N ∧ τ ((j - 1) / W) ((j - 1) % W) = t)

/-- Intended mantissa content of every input (`false` for `J` and the `X_a`). -/
def P0 (p W N T : Nat) (τ : Nat → Nat → Nat) (v j : Nat) : Bool :=
  if v = 1 then decide (j ≤ W)
  else if v = 2 then decide (j < W)
  else if v = 3 then decide (N < j)
  else if v = 4 then decide (N ≤ j ∧ j < p)
  else if v = 5 then decide (j ≤ N ∧ j % W = 0)
  else if v = 6 then decide (j + W ≤ N ∧ j % W = 0)
  else if 7 ≤ v ∧ v < 7 + 3 * T then
    (if (v - 7) % 3 = 0 then tileP W N τ ((v - 7) / 3) j
     else if (v - 7) % 3 = 1 then decide (j < p) && tileP W N τ ((v - 7) / 3) (j + 1)
     else decide (j + W ≤ p) && tileP W N τ ((v - 7) / 3) (j + W))
  else false

def Pw (p W N T : Nat) (τ : Nat → Nat → Nat) (v j : Nat) : Bool :=
  decide (1 ≤ j ∧ j ≤ p) && P0 p W N T τ v j

section
variable {p W N T : Nat} {τ : Nat → Nat → Nat} {j : Nat}

theorem pw {v : Nat} (h1 : 1 ≤ j) (h2 : j ≤ p) : Pw p W N T τ v j = P0 p W N T τ v j := by
  simp [Pw, h1, h2]

theorem P0_1 : P0 p W N T τ 1 j = decide (j ≤ W) := by simp [P0]
theorem P0_2 : P0 p W N T τ 2 j = decide (j < W) := by simp [P0]
theorem P0_3 : P0 p W N T τ 3 j = decide (N < j) := by simp [P0]
theorem P0_4 : P0 p W N T τ 4 j = decide (N ≤ j ∧ j < p) := by simp [P0]
theorem P0_5 : P0 p W N T τ 5 j = decide (j ≤ N ∧ j % W = 0) := by simp [P0]
theorem P0_6 : P0 p W N T τ 6 j = decide (j + W ≤ N ∧ j % W = 0) := by simp [P0]

theorem P0_T {t : Nat} (ht : t < T) : P0 p W N T τ (7 + 3 * t) j = tileP W N τ t j := by
  unfold P0
  rw [ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega),
    ifN (by omega), ifP (by omega), ifP (by omega), show (7 + 3 * t - 7) / 3 = t by omega]

theorem P0_Th {t : Nat} (ht : t < T) :
    P0 p W N T τ (8 + 3 * t) j = (decide (j < p) && tileP W N τ t (j + 1)) := by
  unfold P0
  rw [ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega),
    ifN (by omega), ifP (by omega), ifN (by omega), ifP (by omega),
    show (8 + 3 * t - 7) / 3 = t by omega]

theorem P0_Tv {t : Nat} (ht : t < T) :
    P0 p W N T τ (9 + 3 * t) j = (decide (j + W ≤ p) && tileP W N τ t (j + W)) := by
  unfold P0
  rw [ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega),
    ifN (by omega), ifP (by omega), ifN (by omega), ifN (by omega),
    show (9 + 3 * t - 7) / 3 = t by omega]

theorem P0_out {v : Nat} (hv : v = 0 ∨ 7 + 3 * T ≤ v) : P0 p W N T τ v j = false := by
  unfold P0
  rw [ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega), ifN (by omega),
    ifN (by omega), ifN (by omega)]

end

theorem complete_good {p W N T : Nat} {H V : Nat → Nat → Bool} {init : List Nat}
    {τ : Nat → Nat → Nat}
    (hW : 1 ≤ W) (hN : N = W * W) (hp : p = N + W) (hm : init.length ≤ W)
    (hτ : ∀ r c, r < W → c < W → τ r c < T)
    (hinit : ∀ c (h : c < init.length), τ 0 c = init[c])
    (hH : ∀ r c, r < W → c + 1 < W → H (τ r c) (τ r (c + 1)) = true)
    (hV : ∀ r c, r + 1 < W → c < W → V (τ r c) (τ (r + 1) c) = true) :
    GoodP p W N T H V init (Pw p W N T τ) := by
  have hNW : W ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left W hW
  have hW0 : 0 < W := by omega
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro j h1 h2 h3; rw [pw h1 h2, P0_2]; simp; omega
  · intro i h1 h2; rw [pw h1 (by omega), pw (by omega) h2, P0_2, P0_1]; exact dd (by omega)
  · intro j h1 h2; rw [pw h1 h2, pw h1 h2, P0_1, P0_2, Bool.eq_iff_iff]; simp [bx]; omega
  · intro j h1 h2 h3; rw [pw h1 h2, P0_4]; simp; omega
  · intro i h1 h2; rw [pw h1 (by omega), pw (by omega) h2, P0_4, P0_3]; exact dd (by omega)
  · intro j h1 h2; rw [pw h1 h2, pw h1 h2, P0_3, P0_4, Bool.eq_iff_iff]; simp [bx]; omega
  · intro j h1 h2 h3; rw [pw h1 h2, P0_6]; simp; omega
  · intro i h1 h2
    rw [pw h1 (by omega), pw (by omega) h2, P0_6, P0_5, Nat.add_mod_right]
  · intro j h1 h2
    rw [pw h1 h2, pw h1 h2, P0_5, P0_6]
    by_cases hjN : j ≤ N
    · have key := rowEnd hW hN hjN
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · intro h; exact key.mpr h.2
      · intro h; exact ⟨hjN, key.mp h⟩
    · rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · intro h; exact absurd h.1 hjN
      · intro h
        rcases h with h | h
        · exact absurd (by omega : j ≤ N) hjN
        · exact absurd (by omega : j ≤ N) hjN
  · intro j h1 h2; rw [pw h1 h2, pw h1 h2, P0_5, P0_3]; simp; omega
  · intro j h1 h2
    by_cases hjN : j ≤ N
    · left
      have hq : (j - 1) / W < W := div_lt_of_lt_sq hW0 (by rw [← hN]; omega)
      have hr : (j - 1) % W < W := Nat.mod_lt _ hW0
      refine ⟨τ ((j - 1) / W) ((j - 1) % W), hτ _ _ hq hr, ?_⟩
      rw [pw h1 h2, P0_T (hτ _ _ hq hr)]
      simp [tileP, h1, hjN]
    · right; rw [pw h1 h2, P0_3]; simp; omega
  · intro t ht
    refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro j h1 h2; rw [pw h1 h2, pw h1 h2, P0_T ht, P0_3]; simp [tileP]; omega
    · intro j h1 h2 h3; rw [pw h1 h2, P0_Th ht]; simp; omega
    · intro i h1 h2
      rw [pw h1 (by omega), pw (by omega) h2, P0_Th ht, P0_T ht]
      simp [show i < p by omega]
    · intro j h1 h2 h3; rw [pw h1 h2, P0_Tv ht]; simp; omega
    · intro i h1 h2
      rw [pw h1 (by omega), pw (by omega) h2, P0_Tv ht, P0_T ht]
      simp [h2]
  · intro t ht s hs
    refine ⟨?_, ?_, ?_⟩
    · intro hts j h1 h2
      rw [pw h1 h2, pw h1 h2, P0_T ht, P0_T hs]
      simp only [tileP, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hc : 1 ≤ j ∧ j ≤ N ∧ τ ((j - 1) / W) ((j - 1) % W) = t
      · right; intro h; exact hts (hc.2.2.symm.trans h.2.2)
      · left; exact hc
    · intro hHf j h1 h2
      rw [pw h1 h2, pw h1 h2, pw h1 h2, P0_T ht, P0_Th hs, P0_5]
      cases hA : tileP W N τ t j
      · simp
      cases hB : tileP W N τ s (j + 1)
      · simp
      simp only [tileP, decide_eq_true_eq] at hA hB
      by_cases hm0 : j % W = 0
      · -- position `j` is a row end, so `!R[j] = false`
        simp [hA.2.1, hm0]
      · exfalso
        obtain ⟨hq, hr⟩ := pred_divmod hW0 hm0
        have hj1 : j + 1 - 1 = j := by omega
        rw [hj1] at hB
        rw [hq, hr] at hA
        have hmlt := Nat.mod_lt j hW0
        have hjW : j / W < W := div_lt_of_lt_sq hW0 (by rw [← hN]; omega)
        have := hH (j / W) (j % W - 1) hjW (by omega)
        rw [hA.2.2, show j % W - 1 + 1 = j % W by omega, hB.2.2, hHf] at this
        contradiction
    · intro hVf j h1 h2
      rw [pw h1 h2, pw h1 h2, P0_T ht, P0_Tv hs]
      cases hA : tileP W N τ t j
      · simp
      cases hB : tileP W N τ s (j + W)
      · simp
      exfalso
      simp only [tileP, decide_eq_true_eq] at hA hB
      have hjW : j + W - 1 = (j - 1) + W := by omega
      rw [hjW, (add_divmod hW0).1, (add_divmod hW0).2] at hB
      have hq : (j - 1) / W + 1 < W := by
        have := div_lt_of_lt_sq hW0 (show j - 1 + W < W * W by rw [← hN]; omega)
        rw [(add_divmod hW0).1] at this; exact this
      have := hV ((j - 1) / W) ((j - 1) % W) hq (Nat.mod_lt _ hW0)
      rw [hA.2.2, hB.2.2, hVf] at this
      contradiction
  · intro c hc j h1 h2
    have hcW : c < W := by omega
    have hg : init.getD c 0 = init[c] := by simp [List.getD_eq_getElem?_getD, hc]
    have hlt : init[c] < T := by
      rw [← hinit c hc]; exact hτ 0 c (by omega) hcW
    rw [pw h1 h2, hg, P0_T hlt]
    by_cases hj : j = c + 1
    · subst hj
      have h0 := divmod_eq (q := 0) hW0 hcW
      rw [Nat.mul_zero, Nat.zero_add] at h0
      simp [tileP, show c + 1 - 1 = c by omega, h0.1, h0.2, hinit c hc]
      omega
    · simp [hj]

end QFnnReach
