import TwoRoundColorReduction.Model

/-!
# Extraction of an Unnormalized Π_{1.5} Solution via the Depth-4 Edge-Rooted Tree `T_Δ`

For any `Δ ≥ 2` and `m' ≥ 2`, we construct the finite depth-4 edge-rooted tree `T_Δ`
on `2 + 2*(Δ - 1) + 2*(Δ - 1)^2 + 2*(Δ - 1)^3` vertices of maximum degree `Δ`.
Both endpoints of the central edge have closed radius-2 balls isomorphic to the
exact `Δ`-regular depth-2 rooted tree, and every vertex inside the closed radius-2
ball of either root has ambient degree identically `Δ` in `T_Δ`. Applying any
`TwoRoundAlgo Δ m'` to proper colorings of `T_Δ` yields an unnormalized `Pi15Sol Δ m'`.
-/

namespace TwoRoundColorReduction

/-- A set of output colors in `Fin (Δ + 1)`. -/
abbrev ColorSet (Δ : Nat) := Fin (Δ + 1) → Prop

/-- A collection of sets of output colors. -/
abbrev Coll (Δ : Nat) := ColorSet Δ → Prop

/-- An unnormalized Π_{1.5} solution for `m'` input colors and `Δ + 1` output colors. -/
structure Pi15Sol (Δ m' : Nat) where
  o : Fin m' → Fin m' → Coll Δ → Prop
  edge_compat : ∀ b c : Fin m', b ≠ c → ∀ C D : Coll Δ,
    o b c C → o c b D → ∃ U V : ColorSet Δ, C U ∧ D V ∧ ∀ a : Fin (Δ + 1), ¬ (U a ∧ V a)
  node_valid : ∀ (b : Fin m') (nbrs : Fin Δ → Fin m'), (∀ j : Fin Δ, nbrs j ≠ b) →
    ∃ C : Fin Δ → Coll Δ, (∀ j : Fin Δ, o b (nbrs j) (C j)) ∧
      ∀ U : Fin Δ → ColorSet Δ, (∀ j : Fin Δ, C j (U j)) →
        ∃ a : Fin (Δ + 1), ∀ j : Fin Δ, U j a

section TreeGraph

/-- Helper: if every `x` with `p x = true` lies in the image of `f : Fin k → Fin n`,
    then `countFin n p ≤ k`. -/
theorem countFin_le_of_surj {n k : Nat} (p : Fin n → Bool) (f : Fin k → Fin n)
    (hcov : ∀ x : Fin n, p x = true → ∃ i : Fin k, f i = x) :
    countFin n p ≤ k := by
  have h1 : countFin n p ≤ countFin n (fun x => (List.finRange k).any (fun i => decide (f i = x))) := by
    unfold countFin
    have hmono : ∀ (l : List (Fin n)),
        l.countP p ≤ l.countP (fun x => (List.finRange k).any (fun i => decide (f i = x))) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.countP_cons]
        cases hpa : p a with
        | false =>
          cases (List.finRange k).any (fun i => decide (f i = a)) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        | true =>
          obtain ⟨i, hi⟩ := hcov a hpa
          have hany : (List.finRange k).any (fun j => decide (f j = a)) = true := by
            rw [List.any_eq_true]
            exact ⟨i, List.mem_finRange i, by simp [hi]⟩
          simp only [↓reduceIte, hany]
          omega
    exact hmono (List.finRange n)
  have h2 := countFin_image_le (n := k) (m := n) (fun _ => true) f
  simp only [Bool.true_and] at h2
  have h3 : countFin k (fun _ => true) = k := by
    unfold countFin
    rw [List.countP_eq_length.mpr (fun _ _ => rfl), List.length_finRange]
  omega

/-- Helper: if `f : Fin k → Fin n` has a left inverse `inv` and `p (f i) = true` for all `i`,
    then `k ≤ countFin n p`. -/
theorem countFin_ge_of_left_inv {n k : Nat} (p : Fin n → Bool)
    (f : Fin k → Fin n) (inv : Fin n → Fin k)
    (hinv : ∀ i : Fin k, inv (f i) = i)
    (hp : ∀ i : Fin k, p (f i) = true) :
    k ≤ countFin n p := by
  have h1 := countFin_image_le p inv
  have hall : countFin k (fun i => (List.finRange n).any (fun x => p x && decide (inv x = i))) = k := by
    unfold countFin
    rw [List.countP_eq_length.mpr, List.length_finRange]
    intro i _
    rw [List.any_eq_true]
    exact ⟨f i, List.mem_finRange (f i), by simp [hp i, hinv i]⟩
  omega

/-- Vertices of the depth-4 edge-rooted tree with branching factor `d = Δ - 1`.
    Every `root`, `child`, and `grand` has ambient degree exactly `Δ`, while `ggrand` are degree-1 leaves. -/
inductive TreeNode (d : Nat) where
  | root (s : Bool)
  | child (s : Bool) (r : Fin d)
  | grand (s : Bool) (r t : Fin d)
  | ggrand (s : Bool) (r t w : Fin d)
  deriving DecidableEq

/-- Number of vertices in `T_Δ` with `d = Δ - 1`. -/
def treeSize (d : Nat) : Nat := 2 + 2 * d + 2 * (d * d) + 2 * (d * d * d)

/-- Encode a `TreeNode d` as `Fin (treeSize d)`. -/
def treeToFin {d : Nat} : TreeNode d → Fin (treeSize d)
  | .root s => ⟨if s then 1 else 0, by unfold treeSize; cases s <;> simp <;> omega⟩
  | .child s r => ⟨2 + (if s then d else 0) + r.val, by
      unfold treeSize; have := r.isLt; cases s <;> simp <;> omega⟩
  | .grand s r t => ⟨2 + 2 * d + (if s then d * d else 0) + r.val * d + t.val, by
      unfold treeSize
      have hr := r.isLt
      have ht := t.isLt
      have hmul : r.val * d + t.val < d * d := by
        have h1 : (r.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d hr
        have h2 : (r.val + 1) * d = r.val * d + d := Nat.succ_mul r.val d
        omega
      cases s <;> simp <;> omega⟩
  | .ggrand s r t w =>
      ⟨2 + 2 * d + 2 * (d * d) + (if s then d * d * d else 0) + (r.val * d + t.val) * d + w.val, by
        unfold treeSize
        have hr := r.isLt
        have ht := t.isLt
        have hw := w.isLt
        have hmul1 : r.val * d + t.val < d * d := by
          have h1 : (r.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d hr
          have h2 : (r.val + 1) * d = r.val * d + d := Nat.succ_mul r.val d
          omega
        have hmul2 : (r.val * d + t.val) * d + w.val < d * d * d := by
          have h1 : (r.val * d + t.val + 1) * d ≤ (d * d) * d := Nat.mul_le_mul_right d hmul1
          have h2 : (r.val * d + t.val + 1) * d = (r.val * d + t.val) * d + d := Nat.succ_mul _ d
          omega
        cases s <;> simp <;> omega⟩

/-- Decode `Fin (treeSize d)` back to `TreeNode d` (requires `d > 0`). -/
def treeOfFin {d : Nat} (hd : 0 < d) (k : Fin (treeSize d)) : TreeNode d :=
  if h0 : k.val < 2 then
    .root (k.val == 1)
  else if h1 : k.val < 2 + 2 * d then
    let j := k.val - 2
    if hj : j < d then
      .child false ⟨j, hj⟩
    else
      .child true ⟨j - d, by omega⟩
  else if h2 : k.val < 2 + 2 * d + 2 * (d * d) then
    let j := k.val - (2 + 2 * d)
    if hj : j < d * d then
      .grand false ⟨j / d, Nat.div_lt_of_lt_mul hj⟩ ⟨j % d, Nat.mod_lt j hd⟩
    else
      let j' := j - d * d
      have hj' : j' < d * d := by omega
      .grand true ⟨j' / d, Nat.div_lt_of_lt_mul hj'⟩ ⟨j' % d, Nat.mod_lt j' hd⟩
  else
    let j := k.val - (2 + 2 * d + 2 * (d * d))
    if hj : j < d * d * d then
      let q := j / d
      have hq : q < d * d := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_assoc] using hj)
      .ggrand false ⟨q / d, Nat.div_lt_of_lt_mul hq⟩ ⟨q % d, Nat.mod_lt q hd⟩ ⟨j % d, Nat.mod_lt j hd⟩
    else
      let j' := j - d * d * d
      have hj' : j' < d * d * d := by
        have hk := k.isLt
        unfold treeSize at hk
        omega
      let q := j' / d
      have hq : q < d * d := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_assoc] using hj')
      .ggrand true ⟨q / d, Nat.div_lt_of_lt_mul hq⟩ ⟨q % d, Nat.mod_lt q hd⟩ ⟨j' % d, Nat.mod_lt j' hd⟩

theorem treeOfFin_toFin {d : Nat} (hd : 0 < d) (v : TreeNode d) :
    treeOfFin hd (treeToFin v) = v := by
  cases v with
  | root s =>
    cases s <;> simp [treeOfFin, treeToFin]
  | child s r =>
    have hr := r.isLt
    cases s
    · simp only [treeOfFin, treeToFin, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h1 : ¬ (2 + r.val < 2) := by omega
      have h2 : 2 + r.val < 2 + 2 * d := by omega
      have hsub : 2 + r.val - 2 = r.val := by omega
      simp only [h1, h2, ↓reduceDIte, hsub, hr]
    · simp only [treeOfFin, treeToFin, ↓reduceIte]
      have h1 : ¬ (2 + d + r.val < 2) := by omega
      have h2 : 2 + d + r.val < 2 + 2 * d := by omega
      have hsub : 2 + d + r.val - 2 = d + r.val := by omega
      have h3 : ¬ (d + r.val < d) := by omega
      have hsub2 : d + r.val - d = r.val := by omega
      simp only [h1, h2, ↓reduceDIte, hsub, h3, hsub2]
  | grand s r t =>
    have hr := r.isLt
    have ht := t.isLt
    have hmul : r.val * d + t.val < d * d := by
      have h1 : (r.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d hr
      have h2 : (r.val + 1) * d = r.val * d + d := Nat.succ_mul r.val d
      omega
    have hdiv : (r.val * d + t.val) / d = r.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt ht, Nat.add_zero]
    have hmod : (r.val * d + t.val) % d = t.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    cases s
    · simp only [treeOfFin, treeToFin, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h1 : ¬ (2 + 2 * d + r.val * d + t.val < 2) := by omega
      have h2 : ¬ (2 + 2 * d + r.val * d + t.val < 2 + 2 * d) := by omega
      have h3 : 2 + 2 * d + r.val * d + t.val < 2 + 2 * d + 2 * (d * d) := by omega
      have hsub : 2 + 2 * d + r.val * d + t.val - (2 + 2 * d) = r.val * d + t.val := by omega
      simp only [h1, h2, h3, ↓reduceDIte, hsub, hmul]
      congr 1 <;> exact Fin.ext (by assumption)
    · simp only [treeOfFin, treeToFin, ↓reduceIte]
      have h1 : ¬ (2 + 2 * d + d * d + r.val * d + t.val < 2) := by omega
      have h2 : ¬ (2 + 2 * d + d * d + r.val * d + t.val < 2 + 2 * d) := by omega
      have h3 : 2 + 2 * d + d * d + r.val * d + t.val < 2 + 2 * d + 2 * (d * d) := by omega
      have hsub1 : 2 + 2 * d + d * d + r.val * d + t.val - (2 + 2 * d) = d * d + (r.val * d + t.val) := by omega
      have h4 : ¬ (d * d + (r.val * d + t.val) < d * d) := by omega
      have hsub2 : d * d + (r.val * d + t.val) - d * d = r.val * d + t.val := by omega
      simp only [h1, h2, h3, ↓reduceDIte, hsub1, h4, hsub2]
      congr 1 <;> exact Fin.ext (by assumption)
  | ggrand s r t w =>
    have hr := r.isLt
    have ht := t.isLt
    have hw := w.isLt
    have hmul1 : r.val * d + t.val < d * d := by
      have h1 : (r.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d hr
      have h2 : (r.val + 1) * d = r.val * d + d := Nat.succ_mul r.val d
      omega
    have hmul2 : (r.val * d + t.val) * d + w.val < d * d * d := by
      have h1 : (r.val * d + t.val + 1) * d ≤ (d * d) * d := Nat.mul_le_mul_right d hmul1
      have h2 : (r.val * d + t.val + 1) * d = (r.val * d + t.val) * d + d := Nat.succ_mul _ d
      omega
    have hdivw : ((r.val * d + t.val) * d + w.val) / d = r.val * d + t.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hw, Nat.add_zero]
    have hmodw : ((r.val * d + t.val) * d + w.val) % d = w.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
    have hdivr : (r.val * d + t.val) / d = r.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt ht, Nat.add_zero]
    have hmodt : (r.val * d + t.val) % d = t.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    cases s
    · simp only [treeOfFin, treeToFin, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h1 : ¬ (2 + 2 * d + 2 * (d * d) + (r.val * d + t.val) * d + w.val < 2) := by omega
      have h2 : ¬ (2 + 2 * d + 2 * (d * d) + (r.val * d + t.val) * d + w.val < 2 + 2 * d) := by omega
      have h3 : ¬ (2 + 2 * d + 2 * (d * d) + (r.val * d + t.val) * d + w.val < 2 + 2 * d + 2 * (d * d)) := by omega
      have hsub : 2 + 2 * d + 2 * (d * d) + (r.val * d + t.val) * d + w.val - (2 + 2 * d + 2 * (d * d)) =
          (r.val * d + t.val) * d + w.val := by omega
      simp only [h1, h2, h3, ↓reduceDIte, hsub, hmul2]
      congr 1
      · exact Fin.ext (by simp only [hdivw, hdivr])
      · exact Fin.ext (by simp only [hdivw, hmodt])
      · exact Fin.ext (by simp only [hmodw])
    · simp only [treeOfFin, treeToFin, ↓reduceIte]
      have h1 : ¬ (2 + 2 * d + 2 * (d * d) + d * d * d + (r.val * d + t.val) * d + w.val < 2) := by omega
      have h2 : ¬ (2 + 2 * d + 2 * (d * d) + d * d * d + (r.val * d + t.val) * d + w.val < 2 + 2 * d) := by omega
      have h3 : ¬ (2 + 2 * d + 2 * (d * d) + d * d * d + (r.val * d + t.val) * d + w.val < 2 + 2 * d + 2 * (d * d)) := by omega
      have hsub1 : 2 + 2 * d + 2 * (d * d) + d * d * d + (r.val * d + t.val) * d + w.val - (2 + 2 * d + 2 * (d * d)) =
          d * d * d + ((r.val * d + t.val) * d + w.val) := by omega
      have h4 : ¬ (d * d * d + ((r.val * d + t.val) * d + w.val) < d * d * d) := by omega
      have hsub2 : d * d * d + ((r.val * d + t.val) * d + w.val) - d * d * d = (r.val * d + t.val) * d + w.val := by omega
      simp only [h1, h2, h3, ↓reduceDIte, hsub1, h4, hsub2]
      congr 1
      · exact Fin.ext (by simp only [hdivw, hdivr])
      · exact Fin.ext (by simp only [hdivw, hmodt])
      · exact Fin.ext (by simp only [hmodw])

theorem treeToFin_ofFin {d : Nat} (hd : 0 < d) (k : Fin (treeSize d)) :
    treeToFin (treeOfFin hd k) = k := by
  apply Fin.ext
  unfold treeOfFin
  by_cases h0 : k.val < 2
  · simp only [h0, ↓reduceDIte]
    cases hk : k.val with
    | zero => simp [treeToFin]
    | succ n =>
      have : n = 0 := by omega
      subst this
      simp [treeToFin]
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : k.val < 2 + 2 * d
    · simp only [h1, ↓reduceDIte]
      by_cases hj : k.val - 2 < d
      · simp only [hj, ↓reduceDIte, treeToFin, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      · simp only [hj, ↓reduceDIte, treeToFin, ↓reduceIte]; omega
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : k.val < 2 + 2 * d + 2 * (d * d)
      · simp only [h2, ↓reduceDIte]
        by_cases hj : k.val - (2 + 2 * d) < d * d
        · simp only [hj, ↓reduceDIte, treeToFin, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hdm := Nat.div_add_mod (k.val - (2 + 2 * d)) d
          rw [Nat.mul_comm] at hdm
          omega
        · simp only [hj, ↓reduceDIte, treeToFin, ↓reduceIte]
          have hdm := Nat.div_add_mod (k.val - (2 + 2 * d) - d * d) d
          rw [Nat.mul_comm] at hdm
          omega
      · simp only [h2, ↓reduceDIte]
        by_cases hj : k.val - (2 + 2 * d + 2 * (d * d)) < d * d * d
        · simp only [hj, ↓reduceDIte, treeToFin, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hdm1 := Nat.div_add_mod ((k.val - (2 + 2 * d + 2 * (d * d))) / d) d
          have hdm2 := Nat.div_add_mod (k.val - (2 + 2 * d + 2 * (d * d))) d
          rw [Nat.mul_comm] at hdm1 hdm2
          rw [hdm1]
          omega
        · simp only [hj, ↓reduceDIte, treeToFin, ↓reduceIte]
          have hdm1 := Nat.div_add_mod ((k.val - (2 + 2 * d + 2 * (d * d)) - d * d * d) / d) d
          have hdm2 := Nat.div_add_mod (k.val - (2 + 2 * d + 2 * (d * d)) - d * d * d) d
          rw [Nat.mul_comm] at hdm1 hdm2
          rw [hdm1]
          omega

/-- Adjacency on `TreeNode d`. -/
def treeAdjNode {d : Nat} : TreeNode d → TreeNode d → Bool
  | .root s, .root s' => decide (s ≠ s')
  | .root s, .child s' _ => decide (s = s')
  | .child s' _, .root s => decide (s = s')
  | .child s r, .grand s' r' _ => decide (s = s' ∧ r = r')
  | .grand s' r' _, .child s r => decide (s = s' ∧ r = r')
  | .grand s r t, .ggrand s' r' t' _ => decide (s = s' ∧ r = r' ∧ t = t')
  | .ggrand s' r' t' _, .grand s r t => decide (s = s' ∧ r = r' ∧ t = t')
  | _, _ => false

theorem treeAdjNode_symm {d : Nat} (u v : TreeNode d) :
    treeAdjNode u v = treeAdjNode v u := by
  cases u <;> cases v <;> simp [treeAdjNode, eq_comm]

theorem treeAdjNode_irrefl {d : Nat} (v : TreeNode d) :
    treeAdjNode v v = false := by
  cases v <;> simp [treeAdjNode]

/-- The depth-4 edge-rooted tree `T_Δ` as a `Graph (treeSize (Δ - 1)) Δ`. -/
def treeGraph (Δ : Nat) (hΔ : 2 ≤ Δ) : Graph (treeSize (Δ - 1)) Δ where
  adj u v :=
    let hd : 0 < Δ - 1 := by omega
    treeAdjNode (treeOfFin hd u) (treeOfFin hd v)
  symm u v := treeAdjNode_symm _ _
  irrefl v := treeAdjNode_irrefl _
  deg_le v := by
    let d := Δ - 1
    have hd : 0 < d := by omega
    have hd1 : d + 1 = Δ := by omega
    cases hv : treeOfFin hd v with
    | root s =>
      let f : Fin Δ → Fin (treeSize d) := fun i =>
        if hi : i.val = 0 then treeToFin (.root (!s))
        else treeToFin (.child s ⟨i.val - 1, by omega⟩)
      apply countFin_le_of_surj _ f
      intro x hx
      simp only [hv] at hx
      cases hx' : treeOfFin hd x with
      | root s' =>
        simp only [hx', treeAdjNode, decide_eq_true_eq] at hx
        have hs' : s' = !s := by cases s <;> cases s' <;> simp_all
        subst hs'
        refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [f, ↓reduceDIte]
        rw [← hx', treeToFin_ofFin]
      | child s' r =>
        simp only [hx', treeAdjNode, decide_eq_true_eq] at hx
        subst hx
        refine ⟨⟨r.val + 1, by omega⟩, ?_⟩
        have hne : r.val + 1 ≠ 0 := by omega
        simp only [f, hne, ↓reduceDIte, Nat.add_sub_cancel]
        rw [← hx', treeToFin_ofFin]
      | grand _ _ _ => simp [hx', treeAdjNode] at hx
      | ggrand _ _ _ _ => simp [hx', treeAdjNode] at hx
    | child s r =>
      let f : Fin Δ → Fin (treeSize d) := fun i =>
        if hi : i.val = 0 then treeToFin (.root s)
        else treeToFin (.grand s r ⟨i.val - 1, by omega⟩)
      apply countFin_le_of_surj _ f
      intro x hx
      simp only [hv] at hx
      cases hx' : treeOfFin hd x with
      | root s' =>
        simp only [hx', treeAdjNode, decide_eq_true_eq] at hx
        subst hx
        refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [f, ↓reduceDIte]
        rw [← hx', treeToFin_ofFin]
      | child _ _ => simp [hx', treeAdjNode] at hx
      | grand s' r' t =>
        simp only [hx', treeAdjNode, decide_eq_true_eq] at hx
        rcases hx with ⟨rfl, rfl⟩
        refine ⟨⟨t.val + 1, by omega⟩, ?_⟩
        have hne : t.val + 1 ≠ 0 := by omega
        simp only [f, hne, ↓reduceDIte, Nat.add_sub_cancel]
        rw [← hx', treeToFin_ofFin]
      | ggrand _ _ _ _ => simp [hx', treeAdjNode] at hx
    | grand s r t =>
      let f : Fin Δ → Fin (treeSize d) := fun i =>
        if hi : i.val = 0 then treeToFin (.child s r)
        else treeToFin (.ggrand s r t ⟨i.val - 1, by omega⟩)
      apply countFin_le_of_surj _ f
      intro x hx
      simp only [hv] at hx
      cases hx' : treeOfFin hd x with
      | root _ => simp [hx', treeAdjNode] at hx
      | child s' r' =>
        simp only [hx', treeAdjNode, decide_eq_true_eq] at hx
        rcases hx with ⟨rfl, rfl⟩
        refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [f, ↓reduceDIte]
        rw [← hx', treeToFin_ofFin]
      | grand _ _ _ => simp [hx', treeAdjNode] at hx
      | ggrand s' r' t' w =>
        simp only [hx', treeAdjNode, decide_eq_true_eq] at hx
        rcases hx with ⟨rfl, rfl, rfl⟩
        refine ⟨⟨w.val + 1, by omega⟩, ?_⟩
        have hne : w.val + 1 ≠ 0 := by omega
        simp only [f, hne, ↓reduceDIte, Nat.add_sub_cancel]
        rw [← hx', treeToFin_ofFin]
    | ggrand s r t w =>
      let f : Fin Δ → Fin (treeSize d) := fun _ => treeToFin (.grand s r t)
      apply countFin_le_of_surj _ f
      intro x hx
      simp only [hv] at hx
      cases hx' : treeOfFin hd x with
      | root _ => simp [hx', treeAdjNode] at hx
      | child _ _ => simp [hx', treeAdjNode] at hx
      | grand s' r' t' =>
        simp only [hx', treeAdjNode, decide_eq_true_eq] at hx
        rcases hx with ⟨rfl, rfl, rfl⟩
        refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [f]
        rw [← hx', treeToFin_ofFin]
      | ggrand _ _ _ _ => simp [hx', treeAdjNode] at hx

/-- Every non-`ggrand` vertex of `treeGraph Δ hΔ` has ambient degree exactly `Δ`. -/
theorem treeGraph_deg_eq_Delta {Δ : Nat} (hΔ : 2 ≤ Δ) {v : Fin (treeSize (Δ - 1))}
    (hv : ∀ s r t w, treeOfFin (by omega : 0 < Δ - 1) v ≠ .ggrand s r t w) :
    countFin (treeSize (Δ - 1)) (fun u => (treeGraph Δ hΔ).adj v u) = Δ := by
  let d := Δ - 1
  have hd : 0 < d := by omega
  have hle := (treeGraph Δ hΔ).deg_le v
  have hge : Δ ≤ countFin (treeSize d) (fun u => (treeGraph Δ hΔ).adj v u) := by
    cases hv' : treeOfFin hd v with
    | root s =>
      let f : Fin Δ → Fin (treeSize d) := fun i =>
        if hi : i.val = 0 then treeToFin (.root (!s))
        else treeToFin (.child s ⟨i.val - 1, by omega⟩)
      let inv : Fin (treeSize d) → Fin Δ := fun y =>
        match treeOfFin hd y with
        | .child _ r => ⟨r.val + 1, by omega⟩
        | _ => ⟨0, by omega⟩
      apply countFin_ge_of_left_inv _ f inv
      · intro i
        by_cases hi : i.val = 0
        · apply Fin.ext; simp [f, inv, hi, treeOfFin_toFin]
        · apply Fin.ext; simp only [f, inv, hi, ↓reduceDIte, treeOfFin_toFin]; omega
      · intro i
        change treeAdjNode (treeOfFin hd v) (treeOfFin hd (f i)) = true
        rw [hv']
        by_cases hi : i.val = 0
        · simp [f, hi, treeOfFin_toFin, treeAdjNode]
        · simp [f, hi, treeOfFin_toFin, treeAdjNode]
    | child s r =>
      let f : Fin Δ → Fin (treeSize d) := fun i =>
        if hi : i.val = 0 then treeToFin (.root s)
        else treeToFin (.grand s r ⟨i.val - 1, by omega⟩)
      let inv : Fin (treeSize d) → Fin Δ := fun y =>
        match treeOfFin hd y with
        | .grand _ _ t => ⟨t.val + 1, by omega⟩
        | _ => ⟨0, by omega⟩
      apply countFin_ge_of_left_inv _ f inv
      · intro i
        by_cases hi : i.val = 0
        · apply Fin.ext; simp [f, inv, hi, treeOfFin_toFin]
        · apply Fin.ext; simp only [f, inv, hi, ↓reduceDIte, treeOfFin_toFin]; omega
      · intro i
        change treeAdjNode (treeOfFin hd v) (treeOfFin hd (f i)) = true
        rw [hv']
        by_cases hi : i.val = 0
        · simp [f, hi, treeOfFin_toFin, treeAdjNode]
        · simp [f, hi, treeOfFin_toFin, treeAdjNode]
    | grand s r t =>
      let f : Fin Δ → Fin (treeSize d) := fun i =>
        if hi : i.val = 0 then treeToFin (.child s r)
        else treeToFin (.ggrand s r t ⟨i.val - 1, by omega⟩)
      let inv : Fin (treeSize d) → Fin Δ := fun y =>
        match treeOfFin hd y with
        | .ggrand _ _ _ w => ⟨w.val + 1, by omega⟩
        | _ => ⟨0, by omega⟩
      apply countFin_ge_of_left_inv _ f inv
      · intro i
        by_cases hi : i.val = 0
        · apply Fin.ext; simp [f, inv, hi, treeOfFin_toFin]
        · apply Fin.ext; simp only [f, inv, hi, ↓reduceDIte, treeOfFin_toFin]; omega
      · intro i
        change treeAdjNode (treeOfFin hd v) (treeOfFin hd (f i)) = true
        rw [hv']
        by_cases hi : i.val = 0
        · simp [f, hi, treeOfFin_toFin, treeAdjNode]
        · simp [f, hi, treeOfFin_toFin, treeAdjNode]
    | ggrand s r t w =>
      exact False.elim (hv s r t w hv')
  exact Nat.le_antisymm hle hge

/-- Helper: pick a color different from `x` when `m' ≥ 2`. -/
def diffColor {m' : Nat} (hm' : 2 ≤ m') (x : Fin m') : { z : Fin m' // z ≠ x } :=
  if h : x.val = 0 then
    ⟨⟨1, by omega⟩, fun heq => by have := congrArg Fin.val heq; simp only at this; omega⟩
  else
    ⟨⟨0, by omega⟩, fun heq => by have := congrArg Fin.val heq; simp only at this; omega⟩

/-- Build a proper `m'`-coloring of `T_Δ` from its six component maps (coloring `ggrand` leaves properly via `diffColor`). -/
def mkTreeColoring {Δ m' : Nat} (hΔ : 2 ≤ Δ) (hm' : 2 ≤ m')
    (b c : Fin m') (hbc : b ≠ c)
    (x' : Fin (Δ - 1) → Fin m') (hx' : ∀ r, x' r ≠ b)
    (y' : Fin (Δ - 1) → Fin m') (hy' : ∀ r, y' r ≠ c)
    (P : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hP : ∀ r t, P r t ≠ x' r)
    (Q : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hQ : ∀ r t, Q r t ≠ y' r) :
    ProperColoring (treeGraph Δ hΔ) m' := by
  let hd : 0 < Δ - 1 := by omega
  refine ⟨fun k => match treeOfFin hd k with
    | .root false => b
    | .root true => c
    | .child false r => x' r
    | .child true r => y' r
    | .grand false r t => P r t
    | .grand true r t => Q r t
    | .ggrand false r t _ => (diffColor hm' (P r t)).val
    | .ggrand true r t _ => (diffColor hm' (Q r t)).val, ?_⟩
  intro u v huv
  change treeAdjNode (treeOfFin hd u) (treeOfFin hd v) = true at huv
  cases hu : treeOfFin hd u with
  | root su =>
    cases hv : treeOfFin hd v with
    | root sv =>
      simp only [hu, hv, treeAdjNode, decide_eq_true_eq] at huv ⊢
      cases su <;> cases sv <;> simp_all [Ne.symm]
    | child sv rv =>
      simp only [hu, hv, treeAdjNode, decide_eq_true_eq] at huv ⊢
      subst huv; cases su <;> simp [Ne.symm, hx', hy']
    | grand _ _ _ => simp [hu, hv, treeAdjNode] at huv
    | ggrand _ _ _ _ => simp [hu, hv, treeAdjNode] at huv
  | child su ru =>
    cases hv : treeOfFin hd v with
    | root sv =>
      simp only [hu, hv, treeAdjNode, decide_eq_true_eq] at huv ⊢
      subst huv; cases sv <;> simp [hx', hy']
    | child _ _ => simp [hu, hv, treeAdjNode] at huv
    | grand sv rv tv =>
      simp only [hu, hv, treeAdjNode, decide_eq_true_eq] at huv ⊢
      rcases huv with ⟨rfl, rfl⟩; cases su <;> simp [Ne.symm, hP, hQ]
    | ggrand _ _ _ _ => simp [hu, hv, treeAdjNode] at huv
  | grand su ru tu =>
    cases hv : treeOfFin hd v with
    | root _ => simp [hu, hv, treeAdjNode] at huv
    | child sv rv =>
      simp only [hu, hv, treeAdjNode, decide_eq_true_eq] at huv ⊢
      rcases huv with ⟨rfl, rfl⟩; cases sv <;> simp [hP, hQ]
    | grand _ _ _ => simp [hu, hv, treeAdjNode] at huv
    | ggrand sv rv tv _ =>
      simp only [hu, hv, treeAdjNode, decide_eq_true_eq] at huv ⊢
      rcases huv with ⟨rfl, rfl, rfl⟩
      cases su
      · exact (diffColor hm' (P ru tu)).property.symm
      · exact (diffColor hm' (Q ru tu)).property.symm
  | ggrand su ru tu _ =>
    cases hv : treeOfFin hd v with
    | root _ => simp [hu, hv, treeAdjNode] at huv
    | child _ _ => simp [hu, hv, treeAdjNode] at huv
    | grand sv rv tv =>
      simp only [hu, hv, treeAdjNode, decide_eq_true_eq] at huv ⊢
      rcases huv with ⟨rfl, rfl, rfl⟩
      cases sv
      · exact (diffColor hm' (P rv tv)).property
      · exact (diffColor hm' (Q rv tv)).property
    | ggrand _ _ _ _ => simp [hu, hv, treeAdjNode] at huv

/-- Any `x` in `inBall2 (treeGraph Δ hΔ) (treeToFin (.root s₀))` is NOT `.ggrand _ _ _ _`. -/
theorem not_ggrand_of_inBall2 {Δ : Nat} (hΔ : 2 ≤ Δ) (s₀ : Bool) {x : Fin (treeSize (Δ - 1))}
    (hx : inBall2 (treeGraph Δ hΔ) (treeToFin (.root s₀)) x) :
    ∀ s r t w, treeOfFin (by omega : 0 < Δ - 1) x ≠ .ggrand s r t w := by
  intro s r t w heq
  let hd : 0 < Δ - 1 := by omega
  rcases hx with rfl | hadj | ⟨u, hu1, hu2⟩
  · rw [treeOfFin_toFin] at heq; cases heq
  · change treeAdjNode (treeOfFin hd (treeToFin (.root s₀))) (treeOfFin hd x) = true at hadj
    rw [treeOfFin_toFin, heq] at hadj
    simp [treeAdjNode] at hadj
  · change treeAdjNode (treeOfFin hd (treeToFin (.root s₀))) (treeOfFin hd u) = true at hu1
    change treeAdjNode (treeOfFin hd u) (treeOfFin hd x) = true at hu2
    rw [treeOfFin_toFin] at hu1
    rw [heq] at hu2
    cases hu' : treeOfFin hd u with
    | root _ => simp [hu', treeAdjNode] at hu2
    | child _ _ => simp [hu', treeAdjNode] at hu2
    | grand _ _ _ => simp [hu', treeAdjNode] at hu1
    | ggrand _ _ _ _ => simp [hu', treeAdjNode] at hu1

/-- Every vertex in `inBall2` of either root of `treeGraph Δ hΔ` has ambient degree exactly `Δ`. -/
theorem treeGraph_deg_inBall2 {Δ : Nat} (hΔ : 2 ≤ Δ) (s₀ : Bool) {x : Fin (treeSize (Δ - 1))}
    (hx : inBall2 (treeGraph Δ hΔ) (treeToFin (.root s₀)) x) :
    countFin (treeSize (Δ - 1)) (fun u => (treeGraph Δ hΔ).adj x u) = Δ :=
  treeGraph_deg_eq_Delta hΔ (not_ggrand_of_inBall2 hΔ s₀ hx)

/-- Any `x` in `inBall2 (treeGraph Δ hΔ) (treeToFin (.root false))` is NOT `.grand true _ _`. -/
theorem not_grand_true_of_inBall2 {Δ : Nat} (hΔ : 2 ≤ Δ) {x : Fin (treeSize (Δ - 1))}
    (hx : inBall2 (treeGraph Δ hΔ) (treeToFin (.root false)) x) :
    ∀ r t, treeOfFin (by omega : 0 < Δ - 1) x ≠ .grand true r t := by
  intro r t heq
  let hd : 0 < Δ - 1 := by omega
  rcases hx with rfl | hadj | ⟨u, hu1, hu2⟩
  · rw [treeOfFin_toFin] at heq; cases heq
  · change treeAdjNode (treeOfFin hd (treeToFin (.root false))) (treeOfFin hd x) = true at hadj
    rw [treeOfFin_toFin, heq] at hadj
    simp [treeAdjNode] at hadj
  · change treeAdjNode (treeOfFin hd (treeToFin (.root false))) (treeOfFin hd u) = true at hu1
    change treeAdjNode (treeOfFin hd u) (treeOfFin hd x) = true at hu2
    rw [treeOfFin_toFin] at hu1
    rw [heq] at hu2
    cases hu' : treeOfFin hd u with
    | root s => simp [hu', treeAdjNode] at hu2
    | child s' r' =>
      simp [hu', treeAdjNode] at hu1 hu2
      rw [hu1] at hu2
      simp at hu2
    | grand _ _ _ => simp [hu', treeAdjNode] at hu1
    | ggrand _ _ _ _ => simp [hu', treeAdjNode] at hu1

/-- Characterization: every non-`grand true`, non-`ggrand` vertex is in `inBall2` of `root false`. -/
theorem inBall2_root_false {Δ : Nat} (hΔ : 2 ≤ Δ) (v : TreeNode (Δ - 1))
    (hv : ∀ r t, v ≠ .grand true r t)
    (hvg : ∀ s r t w, v ≠ .ggrand s r t w) :
    inBall2 (treeGraph Δ hΔ) (treeToFin (.root false)) (treeToFin v) := by
  let hd : 0 < Δ - 1 := by omega
  cases v with
  | root s =>
    cases s
    · exact Or.inl rfl
    · right; left
      change treeAdjNode (treeOfFin hd (treeToFin (.root false))) (treeOfFin hd (treeToFin (.root true))) = true
      rw [treeOfFin_toFin, treeOfFin_toFin]; simp [treeAdjNode]
  | child s r =>
    cases s
    · right; left
      change treeAdjNode (treeOfFin hd (treeToFin (.root false))) (treeOfFin hd (treeToFin (.child false r))) = true
      rw [treeOfFin_toFin, treeOfFin_toFin]; simp [treeAdjNode]
    · right; right
      refine ⟨treeToFin (.root true), ?_, ?_⟩
      · change treeAdjNode (treeOfFin hd (treeToFin (.root false))) (treeOfFin hd (treeToFin (.root true))) = true
        rw [treeOfFin_toFin, treeOfFin_toFin]; simp [treeAdjNode]
      · change treeAdjNode (treeOfFin hd (treeToFin (.root true))) (treeOfFin hd (treeToFin (.child true r))) = true
        rw [treeOfFin_toFin, treeOfFin_toFin]; simp [treeAdjNode]
  | grand s r t =>
    cases s
    · right; right
      refine ⟨treeToFin (.child false r), ?_, ?_⟩
      · change treeAdjNode (treeOfFin hd (treeToFin (.root false))) (treeOfFin hd (treeToFin (.child false r))) = true
        rw [treeOfFin_toFin, treeOfFin_toFin]; simp [treeAdjNode]
      · change treeAdjNode (treeOfFin hd (treeToFin (.child false r))) (treeOfFin hd (treeToFin (.grand false r t))) = true
        rw [treeOfFin_toFin, treeOfFin_toFin]; simp [treeAdjNode]
    · exact False.elim (hv r t rfl)
  | ggrand s r t w =>
    exact False.elim (hvg s r t w rfl)

/-- Evaluate `A` at `root false` on the 2-ball `(b, c, x', y', P)` (independent of `Q`). -/
def evalTreeBall {Δ m' : Nat} (hΔ : 2 ≤ Δ) (hm' : 2 ≤ m') (A : TwoRoundAlgo Δ m')
    (b c : Fin m') (hbc : b ≠ c)
    (x' : Fin (Δ - 1) → Fin m') (hx' : ∀ r, x' r ≠ b)
    (y' : Fin (Δ - 1) → Fin m') (hy' : ∀ r, y' r ≠ c)
    (P : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hP : ∀ r t, P r t ≠ x' r) :
    Fin (Δ + 1) :=
  A.run (treeGraph Δ hΔ)
    (mkTreeColoring hΔ hm' b c hbc x' hx' y' hy' P hP
      (fun r _ => (diffColor hm' (y' r)).val) (fun r _ => (diffColor hm' (y' r)).property))
    (treeToFin (.root false))

/-- `A.run` at `root false` is independent of `Q`. -/
theorem evalTreeBall_eq_root_false {Δ m' : Nat} (hΔ : 2 ≤ Δ) (hm' : 2 ≤ m') (A : TwoRoundAlgo Δ m')
    (b c : Fin m') (hbc : b ≠ c)
    (x' : Fin (Δ - 1) → Fin m') (hx' : ∀ r, x' r ≠ b)
    (y' : Fin (Δ - 1) → Fin m') (hy' : ∀ r, y' r ≠ c)
    (P : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hP : ∀ r t, P r t ≠ x' r)
    (Q : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hQ : ∀ r t, Q r t ≠ y' r) :
    A.run (treeGraph Δ hΔ) (mkTreeColoring hΔ hm' b c hbc x' hx' y' hy' P hP Q hQ) (treeToFin (.root false)) =
    evalTreeBall hΔ hm' A b c hbc x' hx' y' hy' P hP := by
  apply A.local2
  refine ⟨id, id, fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl, ?_, fun _ => rfl⟩
  intro x
  have hnot := not_grand_true_of_inBall2 hΔ x.property
  have hnotg := not_ggrand_of_inBall2 hΔ false x.property
  let hd : 0 < Δ - 1 := by omega
  change (match treeOfFin hd x.val with
    | .root false => b | .root true => c
    | .child false r => x' r | .child true r => y' r
    | .grand false r t => P r t | .grand true r _ => (diffColor hm' (y' r)).val
    | .ggrand false r t _ => (diffColor hm' (P r t)).val
    | .ggrand true r _ _ => (diffColor hm' (diffColor hm' (y' r)).val).val) =
    (match treeOfFin hd x.val with
    | .root false => b | .root true => c
    | .child false r => x' r | .child true r => y' r
    | .grand false r t => P r t | .grand true r t => Q r t
    | .ggrand false r t _ => (diffColor hm' (P r t)).val
    | .ggrand true r t _ => (diffColor hm' (Q r t)).val)
  cases hx' : treeOfFin hd x.val with
  | root s => cases s <;> rfl
  | child s r => cases s <;> rfl
  | grand s r t =>
    cases s
    · rfl
    · exact False.elim (hnot r t hx')
  | ggrand s r t w =>
    exact False.elim (hnotg s r t w hx')

/-- Side-swap involution on `TreeNode d`. -/
def swapSide {d : Nat} : TreeNode d → TreeNode d
  | .root s => .root (!s)
  | .child s r => .child (!s) r
  | .grand s r t => .grand (!s) r t
  | .ggrand s r t w => .ggrand (!s) r t w

theorem swapSide_inv {d : Nat} (v : TreeNode d) : swapSide (swapSide v) = v := by
  cases v <;> simp [swapSide]

theorem treeAdjNode_swapSide {d : Nat} (u v : TreeNode d) :
    treeAdjNode (swapSide u) (swapSide v) = treeAdjNode u v := by
  cases u <;> cases v <;> simp [swapSide, treeAdjNode]

/-- `A.run` at `root true` equals `evalTreeBall` with swapped sides. -/
theorem evalTreeBall_eq_root_true {Δ m' : Nat} (hΔ : 2 ≤ Δ) (hm' : 2 ≤ m') (A : TwoRoundAlgo Δ m')
    (b c : Fin m') (hbc : b ≠ c)
    (x' : Fin (Δ - 1) → Fin m') (hx' : ∀ r, x' r ≠ b)
    (y' : Fin (Δ - 1) → Fin m') (hy' : ∀ r, y' r ≠ c)
    (P : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hP : ∀ r t, P r t ≠ x' r)
    (Q : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hQ : ∀ r t, Q r t ≠ y' r) :
    A.run (treeGraph Δ hΔ) (mkTreeColoring hΔ hm' b c hbc x' hx' y' hy' P hP Q hQ) (treeToFin (.root true)) =
    evalTreeBall hΔ hm' A c b hbc.symm y' hy' x' hx' Q hQ := by
  let hd : 0 < Δ - 1 := by omega
  let G := treeGraph Δ hΔ
  let col₁ := mkTreeColoring hΔ hm' b c hbc x' hx' y' hy' P hP Q hQ
  let col₂ := mkTreeColoring hΔ hm' c b hbc.symm y' hy' x' hx' Q hQ P hP
  have h1 : A.run G col₁ (treeToFin (.root true)) = A.run G col₂ (treeToFin (.root false)) := by
    apply A.local2
    let fFin : Fin (treeSize (Δ - 1)) → Fin (treeSize (Δ - 1)) :=
      fun k => treeToFin (swapSide (treeOfFin hd k))
    have hfFin_inv : ∀ k, fFin (fFin k) = k := by
      intro k
      simp only [fFin, treeOfFin_toFin, swapSide_inv, treeToFin_ofFin]
    have hfFin_adj : ∀ u v, G.adj (fFin u) (fFin v) = G.adj u v := by
      intro u v
      change treeAdjNode (treeOfFin hd (fFin u)) (treeOfFin hd (fFin v)) =
        treeAdjNode (treeOfFin hd u) (treeOfFin hd v)
      simp only [fFin, treeOfFin_toFin, treeAdjNode_swapSide]
    have hfFin_root1 : fFin (treeToFin (.root true)) = treeToFin (.root false) := by
      simp [fFin, treeOfFin_toFin, swapSide]
    have hfFin_root2 : fFin (treeToFin (.root false)) = treeToFin (.root true) := by
      simp [fFin, treeOfFin_toFin, swapSide]
    have hball1 : ∀ x, inBall2 G (treeToFin (.root true)) x → inBall2 G (treeToFin (.root false)) (fFin x) := by
      intro x hx
      rcases hx with rfl | h | ⟨u, hu1, hu2⟩
      · exact Or.inl hfFin_root1
      · right; left; rw [← hfFin_root1, hfFin_adj]; exact h
      · right; right; exact ⟨fFin u, by rw [← hfFin_root1, hfFin_adj]; exact hu1, by rw [hfFin_adj]; exact hu2⟩
    have hball2 : ∀ y, inBall2 G (treeToFin (.root false)) y → inBall2 G (treeToFin (.root true)) (fFin y) := by
      intro y hy
      rcases hy with rfl | h | ⟨u, hu1, hu2⟩
      · exact Or.inl hfFin_root2
      · right; left; rw [← hfFin_root2, hfFin_adj]; exact h
      · right; right; exact ⟨fFin u, by rw [← hfFin_root2, hfFin_adj]; exact hu1, by rw [hfFin_adj]; exact hu2⟩
    refine ⟨fun x => ⟨fFin x.val, hball1 x.val x.property⟩,
            fun y => ⟨fFin y.val, hball2 y.val y.property⟩,
            fun x => Subtype.ext (hfFin_inv x.val),
            fun y => Subtype.ext (hfFin_inv y.val),
            hfFin_root1,
            fun x y => hfFin_adj x.val y.val,
            ?_,
            fun x => by
              rw [treeGraph_deg_inBall2 hΔ false (hball1 x.val x.property),
                  treeGraph_deg_inBall2 hΔ true x.property]⟩
    intro x
    change (match treeOfFin hd (fFin x.val) with
      | .root false => c | .root true => b
      | .child false r => y' r | .child true r => x' r
      | .grand false r t => Q r t | .grand true r t => P r t
      | .ggrand false r t _ => (diffColor hm' (Q r t)).val
      | .ggrand true r t _ => (diffColor hm' (P r t)).val) =
      (match treeOfFin hd x.val with
      | .root false => b | .root true => c
      | .child false r => x' r | .child true r => y' r
      | .grand false r t => P r t | .grand true r t => Q r t
      | .ggrand false r t _ => (diffColor hm' (P r t)).val
      | .ggrand true r t _ => (diffColor hm' (Q r t)).val)
    simp only [fFin, treeOfFin_toFin]
    cases treeOfFin hd x.val with
    | root s => cases s <;> rfl
    | child s r => cases s <;> rfl
    | grand s r t => cases s <;> rfl
    | ggrand s r t w => cases s <;> rfl
  rw [h1]
  exact evalTreeBall_eq_root_false hΔ hm' A c b hbc.symm y' hy' x' hx' Q hQ P hP

/-- Port-swap involution on `TreeNode d` swapping port `0` (`root true`) with port `r₀ + 1` (`child false r₀`),
    leaving `grand true _ _` and `ggrand _ _ _ _` untouched (outside `inBall2 (root false)`). -/
def swapPortNode {d : Nat} (r₀ : Fin d) : TreeNode d → TreeNode d
  | .root false => .root false
  | .root true => .child false r₀
  | .child false r => if r = r₀ then .root true else .child false r
  | .child true t => .grand false r₀ t
  | .grand false r t => if r = r₀ then .child true t else .grand false r t
  | .grand true r t => .grand true r t
  | .ggrand s r t w => .ggrand s r t w

theorem swapPortNode_inv {d : Nat} (r₀ : Fin d) (v : TreeNode d) :
    swapPortNode r₀ (swapPortNode r₀ v) = v := by
  cases v with
  | root s => cases s <;> simp [swapPortNode]
  | child s r =>
    cases s
    · by_cases h : r = r₀ <;> simp [swapPortNode, h]
    · simp [swapPortNode]
  | grand s r t =>
    cases s
    · by_cases h : r = r₀ <;> simp [swapPortNode, h]
    · simp [swapPortNode]
  | ggrand s r t w => simp [swapPortNode]

theorem swapPortNode_not_grand_true {d : Nat} (r₀ : Fin d) (v : TreeNode d)
    (hv : ∀ r t, v ≠ .grand true r t) :
    ∀ r t, swapPortNode r₀ v ≠ .grand true r t := by
  cases v with
  | root s => cases s <;> intro r t h <;> cases h
  | child s r =>
    cases s
    · by_cases hr : r = r₀ <;> intro r' t' h <;> simp [swapPortNode, hr] at h
    · intro r' t' h; cases h
  | grand s r t =>
    cases s
    · by_cases hr : r = r₀ <;> intro r' t' h <;> simp [swapPortNode, hr] at h
    · exact False.elim (hv r t rfl)
  | ggrand s r t w => intro r' t' h; cases h

theorem swapPortNode_not_ggrand {d : Nat} (r₀ : Fin d) (v : TreeNode d)
    (hv : ∀ s r t w, v ≠ .ggrand s r t w) :
    ∀ s r t w, swapPortNode r₀ v ≠ .ggrand s r t w := by
  cases v with
  | root s => cases s <;> intro s' r t w h <;> cases h
  | child s r =>
    cases s
    · by_cases hr : r = r₀ <;> intro s' r' t' w' h <;> simp [swapPortNode, hr] at h
    · intro s' r' t' w' h; cases h
  | grand s r t =>
    cases s
    · by_cases hr : r = r₀ <;> intro s' r' t' w' h <;> simp [swapPortNode, hr] at h
    · intro s' r' t' w' h; cases h
  | ggrand s r t w => exact False.elim (hv s r t w rfl)

theorem treeAdjNode_swapPortNode {d : Nat} (r₀ : Fin d) (u v : TreeNode d)
    (hu : ∀ r t, u ≠ .grand true r t) (hv : ∀ r t, v ≠ .grand true r t)
    (hug : ∀ s r t w, u ≠ .ggrand s r t w) (hvg : ∀ s r t w, v ≠ .ggrand s r t w) :
    treeAdjNode (swapPortNode r₀ u) (swapPortNode r₀ v) = treeAdjNode u v := by
  cases u with
  | root su =>
    cases su
    · cases v with
      | root sv => cases sv <;> simp [swapPortNode, treeAdjNode]
      | child sv rv =>
        cases sv
        · by_cases h : rv = r₀ <;> simp [swapPortNode, treeAdjNode, h]
        · simp [swapPortNode, treeAdjNode]
      | grand sv rv tv =>
        cases sv
        · by_cases h : rv = r₀ <;> simp [swapPortNode, treeAdjNode, h]
        · exact False.elim (hv rv tv rfl)
      | ggrand sv rv tv wv => exact False.elim (hvg sv rv tv wv rfl)
    · cases v with
      | root sv => cases sv <;> simp [swapPortNode, treeAdjNode]
      | child sv rv =>
        cases sv
        · by_cases h : rv = r₀ <;> simp [swapPortNode, treeAdjNode, h]
        · simp [swapPortNode, treeAdjNode]
      | grand sv rv tv =>
        cases sv
        · by_cases h : rv = r₀ <;> simp [swapPortNode, treeAdjNode, h, Ne.symm]
        · exact False.elim (hv rv tv rfl)
      | ggrand sv rv tv wv => exact False.elim (hvg sv rv tv wv rfl)
  | child su ru =>
    cases su
    · cases v with
      | root sv =>
        cases sv
        · by_cases h : ru = r₀ <;> simp [swapPortNode, treeAdjNode, h]
        · by_cases h : ru = r₀ <;> simp [swapPortNode, treeAdjNode, h]
      | child sv rv =>
        cases sv
        · by_cases h1 : ru = r₀ <;> by_cases h2 : rv = r₀ <;> simp [swapPortNode, treeAdjNode, h1, h2]
        · by_cases h1 : ru = r₀ <;> simp [swapPortNode, treeAdjNode, h1]
      | grand sv rv tv =>
        cases sv
        · by_cases h1 : ru = r₀ <;> by_cases h2 : rv = r₀ <;> simp [swapPortNode, treeAdjNode, h1, h2, Ne.symm]
        · exact False.elim (hv rv tv rfl)
      | ggrand sv rv tv wv => exact False.elim (hvg sv rv tv wv rfl)
    · cases v with
      | root sv => cases sv <;> simp [swapPortNode, treeAdjNode]
      | child sv rv =>
        cases sv
        · by_cases h2 : rv = r₀ <;> simp [swapPortNode, treeAdjNode, h2]
        · simp [swapPortNode, treeAdjNode]
      | grand sv rv tv =>
        cases sv
        · by_cases h2 : rv = r₀ <;> simp [swapPortNode, treeAdjNode, h2]
        · exact False.elim (hv rv tv rfl)
      | ggrand sv rv tv wv => exact False.elim (hvg sv rv tv wv rfl)
  | grand su ru tu =>
    cases su
    · cases v with
      | root sv =>
        cases sv
        · by_cases h1 : ru = r₀ <;> simp [swapPortNode, treeAdjNode, h1]
        · by_cases h1 : ru = r₀ <;> simp [swapPortNode, treeAdjNode, h1, Ne.symm]
      | child sv rv =>
        cases sv
        · by_cases h1 : ru = r₀ <;> by_cases h2 : rv = r₀ <;> simp [swapPortNode, treeAdjNode, h1, h2, Ne.symm]
        · by_cases h1 : ru = r₀ <;> simp [swapPortNode, treeAdjNode, h1]
      | grand sv rv tv =>
        cases sv
        · by_cases h1 : ru = r₀ <;> by_cases h2 : rv = r₀ <;> simp [swapPortNode, treeAdjNode, h1, h2]
        · exact False.elim (hv rv tv rfl)
      | ggrand sv rv tv wv => exact False.elim (hvg sv rv tv wv rfl)
    · exact False.elim (hu ru tu rfl)
  | ggrand su ru tu wu => exact False.elim (hug su ru tu wu rfl)

/-- Swapping port `0` with port `r₀ + 1` leaves `evalTreeBall` invariant. -/
theorem evalTreeBall_swapPort {Δ m' : Nat} (hΔ : 2 ≤ Δ) (hm' : 2 ≤ m') (A : TwoRoundAlgo Δ m')
    (b c : Fin m') (hbc : b ≠ c)
    (x' : Fin (Δ - 1) → Fin m') (hx' : ∀ r, x' r ≠ b)
    (y' : Fin (Δ - 1) → Fin m') (hy' : ∀ r, y' r ≠ c)
    (P : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hP : ∀ r t, P r t ≠ x' r)
    (r₀ : Fin (Δ - 1)) :
    evalTreeBall hΔ hm' A b c hbc x' hx' y' hy' P hP =
    evalTreeBall hΔ hm' A b (x' r₀) (hx' r₀).symm
      (fun r => if r = r₀ then c else x' r)
      (fun r => by by_cases h : r = r₀ <;> simp [h, hbc.symm, hx'])
      (fun t => P r₀ t)
      (fun t => hP r₀ t)
      (fun r t => if r = r₀ then y' t else P r t)
      (fun r t => by by_cases h : r = r₀ <;> simp [h, hy', hP]) := by
  let hd : 0 < Δ - 1 := by omega
  let G := treeGraph Δ hΔ
  unfold evalTreeBall
  apply A.local2
  let fFin : Fin (treeSize (Δ - 1)) → Fin (treeSize (Δ - 1)) :=
    fun k => treeToFin (swapPortNode r₀ (treeOfFin hd k))
  have hf_inv : ∀ k, fFin (fFin k) = k := by
    intro k
    simp only [fFin, treeOfFin_toFin, swapPortNode_inv, treeToFin_ofFin]
  have hf_ball : ∀ x, inBall2 G (treeToFin (.root false)) x →
      inBall2 G (treeToFin (.root false)) (fFin x) := by
    intro x hx
    exact inBall2_root_false hΔ _
      (swapPortNode_not_grand_true r₀ _ (not_grand_true_of_inBall2 hΔ hx))
      (swapPortNode_not_ggrand r₀ _ (not_ggrand_of_inBall2 hΔ false hx))
  refine ⟨fun x => ⟨fFin x.val, hf_ball x.val x.property⟩,
          fun y => ⟨fFin y.val, hf_ball y.val y.property⟩,
          fun x => Subtype.ext (hf_inv x.val),
          fun y => Subtype.ext (hf_inv y.val),
          by simp [fFin, treeOfFin_toFin, swapPortNode],
          ?_, ?_,
          fun x => by
            rw [treeGraph_deg_inBall2 hΔ false (hf_ball x.val x.property),
                treeGraph_deg_inBall2 hΔ false x.property]⟩
  · intro x y
    change treeAdjNode (treeOfFin hd (fFin x.val)) (treeOfFin hd (fFin y.val)) =
      treeAdjNode (treeOfFin hd x.val) (treeOfFin hd y.val)
    simp only [fFin, treeOfFin_toFin]
    exact treeAdjNode_swapPortNode r₀ _ _
      (not_grand_true_of_inBall2 hΔ x.property)
      (not_grand_true_of_inBall2 hΔ y.property)
      (not_ggrand_of_inBall2 hΔ false x.property)
      (not_ggrand_of_inBall2 hΔ false y.property)
  · intro x
    have hnot := not_grand_true_of_inBall2 hΔ x.property
    have hnotg := not_ggrand_of_inBall2 hΔ false x.property
    change (match treeOfFin hd (fFin x.val) with
      | .root false => b
      | .root true => x' r₀
      | .child false r => if r = r₀ then c else x' r
      | .child true t => P r₀ t
      | .grand false r t => if r = r₀ then y' t else P r t
      | .grand true r _ => (diffColor hm' (P r₀ r)).val
      | .ggrand false r t _ => (diffColor hm' (if r = r₀ then y' t else P r t)).val
      | .ggrand true r _ _ => (diffColor hm' (diffColor hm' (P r₀ r)).val).val) =
      (match treeOfFin hd x.val with
      | .root false => b
      | .root true => c
      | .child false r => x' r
      | .child true r => y' r
      | .grand false r t => P r t
      | .grand true r _ => (diffColor hm' (y' r)).val
      | .ggrand false r t _ => (diffColor hm' (P r t)).val
      | .ggrand true r _ _ => (diffColor hm' (diffColor hm' (y' r)).val).val)
    simp only [fFin, treeOfFin_toFin]
    cases hx' : treeOfFin hd x.val with
    | root s =>
      cases s <;> simp [swapPortNode]
    | child s r =>
      cases s
      · by_cases hr : r = r₀ <;> simp [swapPortNode, hr]
      · simp [swapPortNode]
    | grand s r t =>
      cases s
      · by_cases hr : r = r₀ <;> simp [swapPortNode, hr]
      · exact False.elim (hnot r t hx')
    | ggrand s r t w =>
      exact False.elim (hnotg s r t w hx')

/-- Extract an unnormalized `Pi15Sol Δ m'` from any `TwoRoundAlgo Δ m'` (`Δ ≥ 2`, `m' ≥ 2`). -/
def extractPi15 {Δ m' : Nat} (hΔ : 2 ≤ Δ) (hm' : 2 ≤ m') (A : TwoRoundAlgo Δ m') :
    Pi15Sol Δ m' where
  o b c C :=
    ∃ (hbc : b ≠ c) (x' : Fin (Δ - 1) → Fin m') (hx' : ∀ r, x' r ≠ b),
      C = fun U => ∃ (y' : Fin (Δ - 1) → Fin m') (hy' : ∀ r, y' r ≠ c),
        U = fun a => ∃ (P : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hP : ∀ r t, P r t ≠ x' r),
          evalTreeBall hΔ hm' A b c hbc x' hx' y' hy' P hP = a
  edge_compat := by
    intro b c hbc C D ⟨_, x', hx', hC⟩ ⟨_, y', hy', hD⟩
    refine ⟨fun a => ∃ (P : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hP : ∀ r t, P r t ≠ x' r),
              evalTreeBall hΔ hm' A b c hbc x' hx' y' hy' P hP = a,
            fun a => ∃ (Q : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hQ : ∀ r t, Q r t ≠ y' r),
              evalTreeBall hΔ hm' A c b hbc.symm y' hy' x' hx' Q hQ = a,
            ?_, ?_, ?_⟩
    · rw [hC]; exact ⟨y', hy', rfl⟩
    · rw [hD]; exact ⟨x', hx', rfl⟩
    · intro a ⟨⟨P, hP, haP⟩, ⟨Q, hQ, haQ⟩⟩
      let col := mkTreeColoring hΔ hm' b c hbc x' hx' y' hy' P hP Q hQ
      have h1 := evalTreeBall_eq_root_false hΔ hm' A b c hbc x' hx' y' hy' P hP Q hQ
      have h2 := evalTreeBall_eq_root_true hΔ hm' A b c hbc x' hx' y' hy' P hP Q hQ
      have hadj : (treeGraph Δ hΔ).adj (treeToFin (.root false)) (treeToFin (.root true)) = true := by
        let hd : 0 < Δ - 1 := by omega
        change treeAdjNode (treeOfFin hd (treeToFin (.root false))) (treeOfFin hd (treeToFin (.root true))) = true
        rw [treeOfFin_toFin, treeOfFin_toFin]; simp [treeAdjNode]
      have hne := A.proper (treeGraph Δ hΔ) col (treeToFin (.root false)) (treeToFin (.root true)) hadj
      rw [h1, h2, haP, haQ] at hne
      exact hne rfl
  node_valid := by
    intro b nbrs hnbrs
    let j0 : Fin Δ := ⟨0, by omega⟩
    let others : Fin Δ → Fin (Δ - 1) → Fin m' := fun j r =>
      if h : j.val = 0 then nbrs ⟨r.val + 1, by omega⟩
      else if r.val + 1 = j.val then nbrs j0
      else nbrs ⟨r.val + 1, by omega⟩
    have hothers : ∀ j r, others j r ≠ b := by
      intro j r
      simp only [others]
      by_cases h1 : j.val = 0
      · simp only [h1, ↓reduceDIte]; exact hnbrs _
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : r.val + 1 = j.val
        · simp only [h2, ↓reduceIte]; exact hnbrs _
        · simp only [h2, ↓reduceIte]; exact hnbrs _
    refine ⟨fun j => fun U =>
        ∃ (y' : Fin (Δ - 1) → Fin m') (hy' : ∀ t, y' t ≠ nbrs j),
          U = fun a => ∃ (P : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hP : ∀ r t, P r t ≠ others j r),
            evalTreeBall hΔ hm' A b (nbrs j) (hnbrs j).symm (others j) (hothers j) y' hy' P hP = a,
      ?_, ?_⟩
    · intro j
      exact ⟨(hnbrs j).symm, others j, hothers j, rfl⟩
    · intro U hU
      -- Extract `y' j` for each `j : Fin Δ` using `Classical.choice`
      have hy_ex : ∀ j : Fin Δ, ∃ (y' : Fin (Δ - 1) → Fin m') (hy' : ∀ t, y' t ≠ nbrs j),
          U j = fun a => ∃ (P : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hP : ∀ r t, P r t ≠ others j r),
            evalTreeBall hΔ hm' A b (nbrs j) (hnbrs j).symm (others j) (hothers j) y' hy' P hP = a := hU
      let Y : (j : Fin Δ) → { y' : Fin (Δ - 1) → Fin m' // ∀ t, y' t ≠ nbrs j } := fun j =>
        let h := Classical.choose (hy_ex j)
        let h2 := Classical.choose_spec (hy_ex j)
        ⟨h, Classical.choose h2⟩
      have hU_eq : ∀ j : Fin Δ, U j = fun a =>
          ∃ (P : Fin (Δ - 1) → Fin (Δ - 1) → Fin m') (hP : ∀ r t, P r t ≠ others j r),
            evalTreeBall hΔ hm' A b (nbrs j) (hnbrs j).symm (others j) (hothers j)
              (Y j).val (Y j).property P hP = a := by
        intro j
        exact Classical.choose_spec (Classical.choose_spec (hy_ex j))
      let P0 : Fin (Δ - 1) → Fin (Δ - 1) → Fin m' := fun r t => (Y ⟨r.val + 1, by omega⟩).val t
      have hP0 : ∀ r t, P0 r t ≠ others j0 r := by
        intro r t
        simp only [P0, others, j0, ↓reduceDIte]
        exact (Y ⟨r.val + 1, by omega⟩).property t
      let a := evalTreeBall hΔ hm' A b (nbrs j0) (hnbrs j0).symm (others j0) (hothers j0)
        (Y j0).val (Y j0).property P0 hP0
      refine ⟨a, ?_⟩
      intro j
      rw [hU_eq j]
      by_cases hj : j.val = 0
      · have hjeq : j = j0 := Fin.ext hj
        subst hjeq
        exact ⟨P0, hP0, rfl⟩
      · let r₀ : Fin (Δ - 1) := ⟨j.val - 1, by omega⟩
        have hj_eq : (⟨r₀.val + 1, by omega⟩ : Fin Δ) = j := Fin.ext (by simp [r₀]; omega)
        let Pj : Fin (Δ - 1) → Fin (Δ - 1) → Fin m' := fun r t =>
          if r = r₀ then (Y j0).val t else P0 r t
        have hPj : ∀ r t, Pj r t ≠ others j r := by
          intro r t
          by_cases hr : r = r₀
          · subst hr
            have hr1 : r₀.val + 1 = j.val := by simp [r₀]; omega
            simp only [Pj, ↓reduceIte, others, hj, ↓reduceDIte, hr1]
            exact (Y j0).property t
          · have hr1 : r.val + 1 ≠ j.val := by
              intro heq; apply hr; apply Fin.ext; simp [r₀]; omega
            simp only [Pj, hr, ↓reduceIte, others, hj, ↓reduceDIte, hr1, P0]
            exact (Y ⟨r.val + 1, by omega⟩).property t
        refine ⟨Pj, hPj, ?_⟩
        have hswap := evalTreeBall_swapPort hΔ hm' A b (nbrs j0) (hnbrs j0).symm
          (others j0) (hothers j0) (Y j0).val (Y j0).property P0 hP0 r₀
        -- Match the swapped arguments with `j`
        have h1 : others j0 r₀ = nbrs j := by
          simp only [others, j0, ↓reduceDIte]
          exact congrArg nbrs hj_eq
        have h2 : (fun r => if r = r₀ then nbrs j0 else others j0 r) = others j := by
          funext r
          by_cases hr : r = r₀
          · subst hr
            have hr1 : r₀.val + 1 = j.val := by simp [r₀]; omega
            simp [others, hj, hr1]
          · have hr1 : r.val + 1 ≠ j.val := by
              intro heq; apply hr; apply Fin.ext; simp [r₀]; omega
            simp [others, j0, hj, hr, hr1]
        have h3 : (fun t => P0 r₀ t) = (Y j).val := by
          funext t
          exact congrArg (fun idx => (Y idx).val t) hj_eq
        -- Transport along equalities `h1`, `h2`, `h3`
        have htr :
            evalTreeBall hΔ hm' A b (nbrs j) (hnbrs j).symm (others j) (hothers j)
              (Y j).val (Y j).property Pj hPj =
            evalTreeBall hΔ hm' A b (others j0 r₀) (hothers j0 r₀).symm
              (fun r => if r = r₀ then nbrs j0 else others j0 r)
              (fun r => by by_cases h : r = r₀ <;> simp [h, (hnbrs j0), hothers])
              (fun t => P0 r₀ t)
              (fun t => hP0 r₀ t)
              (fun r t => if r = r₀ then (Y j0).val t else P0 r t)
              (fun r t => by by_cases h : r = r₀ <;> simp [h, (Y j0).property, hP0]) := by
          -- Both sides evaluate `A.run` on identical `ProperColoring`s (same underlying `Fin n → Fin m'`)
          unfold evalTreeBall
          congr 1
          apply Subtype.ext
          funext k
          simp only [mkTreeColoring]
          cases treeOfFin (by omega : 0 < Δ - 1) k with
          | root s => cases s <;> simp [h1]
          | child s r =>
            cases s
            · exact congrFun h2.symm r
            · exact congrFun h3.symm r
          | grand s r t =>
            cases s
            · rfl
            · exact congrArg (fun c => (diffColor hm' c).val) (congrFun h3.symm r)
          | ggrand s r t _ =>
            cases s
            · rfl
            · exact congrArg (fun c => (diffColor hm' (diffColor hm' c).val).val) (congrFun h3.symm r)
        rw [htr, ← hswap]

end TreeGraph

end TwoRoundColorReduction
