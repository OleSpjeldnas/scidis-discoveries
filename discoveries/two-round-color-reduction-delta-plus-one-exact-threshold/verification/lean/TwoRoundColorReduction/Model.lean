/-!
# Model of Deterministic Two-Round Anonymous LOCAL Color Reduction

Defines:
- `mStar Δ`: the exact closed-form threshold
    `m*(4) = 8`, `m*(5) = 9`, `m*(Δ) = Δ + 3` for `Δ ≥ 6`.
- `Graph n Δ`: finite simple graphs on `Fin n` with maximum degree `≤ Δ`.
- `ProperColoring G m`: proper `m`-colorings `Fin n → Fin m`.
- `Ball2Iso G₁ c₁ v₁ G₂ c₂ v₂`: color-preserving graph isomorphism between the
  closed radius-2 neighborhoods of `v₁` in `(G₁, c₁)` and `v₂` in `(G₂, c₂)`.
- `TwoRoundAlgo Δ m'`: a deterministic two-round anonymous LOCAL algorithm
  (nodes know `n`, `Δ`, their own degree, and their colored radius-2 ball, with
  no unique identifiers) computing a proper `(Δ + 1)`-coloring on every graph
  of maximum degree `≤ Δ` and every proper input `m'`-coloring.
-/

namespace TwoRoundColorReduction

/-- The exact largest input palette `m*(Δ)` for `Δ ≥ 4`. -/
def mStar (Δ : Nat) : Nat :=
  if Δ = 4 then 8
  else if Δ = 5 then 9
  else Δ + 3

/-- Helper: count elements of `Fin n` satisfying a Boolean predicate. -/
def countFin (n : Nat) (p : Fin n → Bool) : Nat :=
  (List.finRange n).countP p

/-- Helper: `countFin` is bounded by `n`. -/
theorem countFin_le (n : Nat) (p : Fin n → Bool) : countFin n p ≤ n := by
  unfold countFin
  calc (List.finRange n).countP p
      ≤ (List.finRange n).length := List.countP_le_length
    _ = n := List.length_finRange

/-- Helper: if `p x = true`, then `countFin n p ≥ 1`. -/
theorem countFin_pos_of_mem {n : Nat} {p : Fin n → Bool} {x : Fin n} (hx : p x = true) :
    0 < countFin n p := by
  unfold countFin
  exact List.countP_pos_iff.mpr ⟨x, List.mem_finRange x, hx⟩

/-- Helper: pigeonhole on `Fin m`: if `countFin m p < m`, there exists `c : Fin m` with `p c = false`. -/
theorem exists_false_of_countFin_lt {m : Nat} {p : Fin m → Bool} (h : countFin m p < m) :
    ∃ c : Fin m, p c = false := by
  apply Classical.byContradiction
  intro hall
  have htrue : ∀ c : Fin m, p c = true := by
    intro c
    cases hpc : p c with
    | true => rfl
    | false => exact False.elim (hall ⟨c, hpc⟩)
  have heq : countFin m p = m := by
    unfold countFin
    rw [List.countP_eq_length.mpr (fun c _ => htrue c), List.length_finRange]
  omega

/-- Helper: if `countFin n p ≤ k` and `f : Fin n → Fin m` is any map, then the number of
    `c : Fin m` hit by some `x` with `p x = true` is at most `countFin n p`. -/
theorem countFin_image_le {n m : Nat} (p : Fin n → Bool) (f : Fin n → Fin m) :
    countFin m (fun c => (List.finRange n).any (fun x => p x && decide (f x = c))) ≤ countFin n p := by
  unfold countFin
  have hgen : ∀ (l : List (Fin n)),
      (List.finRange m).countP (fun c => l.any (fun x => p x && decide (f x = c))) ≤ l.countP p := by
    intro l
    induction l with
    | nil =>
      simp
    | cons a t ih =>
      simp only [List.any_cons, List.countP_cons]
      cases hpa : p a with
      | false =>
        simpa [hpa] using ih
      | true =>
        simp only [Bool.true_and]
        have hstep : ∀ (cs : List (Fin m)), cs.Nodup →
            cs.countP (fun c => decide (f a = c) || t.any (fun x => p x && decide (f x = c))) ≤
            cs.countP (fun c => t.any (fun x => p x && decide (f x = c))) + 1 := by
          intro cs hnd
          induction cs with
          | nil => simp
          | cons c rest ihc =>
            rw [List.nodup_cons] at hnd
            simp only [List.countP_cons]
            by_cases hfa : f a = c
            · subst hfa
              have hnot : ∀ c' ∈ rest, decide (f a = c') = false := by
                intro c' hc'
                simp only [decide_eq_false_iff_not]
                intro heq
                exact hnd.1 (heq ▸ hc')
              have hrest : rest.countP (fun c' => decide (f a = c') || t.any (fun x => p x && decide (f x = c'))) =
                  rest.countP (fun c' => t.any (fun x => p x && decide (f x = c'))) := by
                apply List.countP_congr
                intro c' hc'
                simp [hnot c' hc']
              rw [hrest]
              cases t.any (fun x => p x && decide (f x = f a)) <;> simp <;> omega
            · have hdec : decide (f a = c) = false := decide_eq_false hfa
              simp only [hdec, Bool.false_or]
              have := ihc hnd.2
              cases t.any (fun x => p x && decide (f x = c)) <;> simp <;> omega
        have h1 := hstep (List.finRange m) (List.nodup_finRange m)
        simp only [↓reduceIte]
        omega
  exact hgen (List.finRange n)

/-- A finite simple graph on `Fin n` with maximum degree at most `Δ`. -/
structure Graph (n Δ : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ v, adj v v = false
  deg_le : ∀ v, countFin n (fun u => adj v u) ≤ Δ

/-- A proper `m`-coloring of `G`. -/
def ProperColoring {n Δ : Nat} (G : Graph n Δ) (m : Nat) : Type :=
  { c : Fin n → Fin m // ∀ u v, G.adj u v = true → c u ≠ c v }

/-- Distance `≤ 1` from `v` in `G`. -/
def inBall1 {n Δ : Nat} (G : Graph n Δ) (v x : Fin n) : Prop :=
  x = v ∨ G.adj v x = true

/-- Distance `≤ 2` from `v` in `G`. -/
def inBall2 {n Δ : Nat} (G : Graph n Δ) (v x : Fin n) : Prop :=
  x = v ∨ G.adj v x = true ∨ ∃ u : Fin n, G.adj v u = true ∧ G.adj u x = true

/-- A color- and degree-preserving graph isomorphism between the closed radius-2 balls of `v₁` in
    `(G₁, c₁)` and `v₂` in `(G₂, c₂)`. Preserving `map_deg` captures the full information available
    in two rounds when every node initially knows its own ambient degree (including distance-2
    vertices whose external neighbors lie outside the radius-2 ball). -/
structure Ball2Iso {n Δ m : Nat}
    (G₁ : Graph n Δ) (c₁ : Fin n → Fin m) (v₁ : Fin n)
    (G₂ : Graph n Δ) (c₂ : Fin n → Fin m) (v₂ : Fin n) where
  toFun : { x : Fin n // inBall2 G₁ v₁ x } → { y : Fin n // inBall2 G₂ v₂ y }
  invFun : { y : Fin n // inBall2 G₂ v₂ y } → { x : Fin n // inBall2 G₁ v₁ x }
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_root : (toFun ⟨v₁, Or.inl rfl⟩).val = v₂
  map_adj : ∀ x y, G₂.adj (toFun x).val (toFun y).val = G₁.adj x.val y.val
  map_color : ∀ x, c₂ (toFun x).val = c₁ x.val
  map_deg : ∀ x, countFin n (fun u => G₂.adj (toFun x).val u) = countFin n (fun u => G₁.adj x.val u)

/-- Helper: `Ball2Iso` preserves `adj` on the inverse as well. -/
theorem Ball2Iso.inv_adj {n Δ m : Nat}
    {G₁ : Graph n Δ} {c₁ : Fin n → Fin m} {v₁ : Fin n}
    {G₂ : Graph n Δ} {c₂ : Fin n → Fin m} {v₂ : Fin n}
    (iso : Ball2Iso G₁ c₁ v₁ G₂ c₂ v₂)
    (x y : { y : Fin n // inBall2 G₂ v₂ y }) :
    G₁.adj (iso.invFun x).val (iso.invFun y).val = G₂.adj x.val y.val := by
  have h := iso.map_adj (iso.invFun x) (iso.invFun y)
  rw [iso.right_inv, iso.right_inv] at h
  exact h.symm

/-- Helper: `Ball2Iso` maps `v₂` back to `v₁`. -/
theorem Ball2Iso.inv_root {n Δ m : Nat}
    {G₁ : Graph n Δ} {c₁ : Fin n → Fin m} {v₁ : Fin n}
    {G₂ : Graph n Δ} {c₂ : Fin n → Fin m} {v₂ : Fin n}
    (iso : Ball2Iso G₁ c₁ v₁ G₂ c₂ v₂) :
    (iso.invFun ⟨v₂, Or.inl rfl⟩).val = v₁ := by
  have h1 : iso.toFun ⟨v₁, Or.inl rfl⟩ = ⟨v₂, Or.inl rfl⟩ := Subtype.ext iso.map_root
  have h2 := congrArg iso.invFun h1
  rw [iso.left_inv] at h2
  exact congrArg Subtype.val h2.symm

/-- Helper: `Ball2Iso` preserves colors on the inverse as well. -/
theorem Ball2Iso.inv_color {n Δ m : Nat}
    {G₁ : Graph n Δ} {c₁ : Fin n → Fin m} {v₁ : Fin n}
    {G₂ : Graph n Δ} {c₂ : Fin n → Fin m} {v₂ : Fin n}
    (iso : Ball2Iso G₁ c₁ v₁ G₂ c₂ v₂)
    (y : { y : Fin n // inBall2 G₂ v₂ y }) :
    c₁ (iso.invFun y).val = c₂ y.val := by
  have h := iso.map_color (iso.invFun y)
  rw [iso.right_inv] at h
  exact h.symm

/-- A deterministic two-round anonymous LOCAL algorithm reducing `m'` colors to `Δ + 1` colors
    on all finite graphs of maximum degree at most `Δ`. -/
structure TwoRoundAlgo (Δ m' : Nat) where
  run : ∀ {n : Nat} (G : Graph n Δ), ProperColoring G m' → Fin n → Fin (Δ + 1)
  proper : ∀ {n : Nat} (G : Graph n Δ) (c : ProperColoring G m') (u v : Fin n),
    G.adj u v = true → run G c u ≠ run G c v
  local2 : ∀ {n : Nat} (G₁ G₂ : Graph n Δ) (c₁ : ProperColoring G₁ m') (c₂ : ProperColoring G₂ m')
    (v₁ v₂ : Fin n), Ball2Iso G₁ c₁.val v₁ G₂ c₂.val v₂ → run G₁ c₁ v₁ = run G₂ c₂ v₂

end TwoRoundColorReduction
