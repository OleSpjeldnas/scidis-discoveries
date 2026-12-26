import Switch.Statements

/-! # Definitions and interfaces for the batching scheme of one class -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Switch

/-- Numerical parameters. `t_j = 2^(h+j) τ`; margins `Dl j`; `c j` reserved slots per 0-block for level `j`. -/
structure Levels (La κ : ℝ) (τ : ℕ) where
  h : ℕ
  m : ℕ
  hm : 1 ≤ m
  Dl : ℕ → ℕ
  c : ℕ → ℕ
  marks_fit : 2 * ∑ i ∈ Finset.Ico 1 m, c i ≤ 2 ^ h * τ
  c_lo : ∀ j, 1 ≤ j → j < m → 2 * Dl j ≤ 2 ^ j * c j
  c_hi : ∀ j, 1 ≤ j → j < m → 2 ^ j * c j ≤ 3 * Dl j
  Dl_mono : ∀ j, j + 1 < m → Dl j ≤ Dl (j + 1)
  Dl_zero : 2 * Dl 0 ≤ 2 ^ h * τ - ∑ i ∈ Finset.Ico 1 m, c i
  Dl_le : ∀ j, j < m → Dl j ≤ 2 ^ j * (2 ^ h * τ - ∑ i ∈ Finset.Ico (j + 1) m, c i)
  Dl_sq : ∀ j, j < m → 5000 * ((2 ^ (h + j) * τ : ℕ) : ℝ) * (La + (m - j : ℝ)) / κ ≤ (Dl j : ℝ) ^ 2
  Dl_small : ∀ j, j < m → (Dl j : ℝ) ≤ 2 ^ (h + m) / 100
  Dl_sum : ∑ j ∈ Finset.range m, (Dl j : ℝ) ≤ 6 * 2 ^ (h + m) / 100
  tau_le : τ ≤ 2 ^ m
  gap : ∀ j, j < m → 2 ^ j * ∑ i ∈ Finset.Ico (j + 1) m, c i ≤ 15 * Dl j
  var : ((2 ^ (h + m) * τ : ℕ) : ℝ) ≤ κ * (2 ^ (h + m) / 1000) ^ 2
  size : (2:ℝ) ^ (h + m) ≤ 10 ^ 9 * La * τ / κ

def LevelsStatement : Prop :=
  ∀ (La κ : ℝ) (τ : ℕ), 1 ≤ La → 0 < κ → κ ≤ 1 → 8 ≤ τ → Nonempty (Levels La κ τ)

namespace Levels
variable {La κ : ℝ} {τ : ℕ} (L : Levels La κ τ)

/-- Block length at level `j`. -/
def t (j : ℕ) : ℕ := 2 ^ (L.h + j) * τ
/-- In every 0-block the slots with offset `< e j` are the ones eligible at level `j`. -/
def e (j : ℕ) : ℕ := 2 ^ L.h * τ - ∑ i ∈ Finset.Ico (j + 1) L.m, L.c i
/-- Number of eligible slots of a `j`-block. -/
def a (j : ℕ) : ℕ := 2 ^ j * L.e j
/-- Number of slots of a `j`-block already eligible at level `j-1` (none for `j = 0`). -/
def a' : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * L.a j
/-- Eligible slots of the `j`-block starting at slot `s`. -/
def el (j s : ℕ) : Finset ℕ := (Finset.Ico s (s + L.t j)).filter (fun r => r % (2 ^ L.h * τ) < L.e j)
/-- Slots of that block already eligible at level `j-1`. -/
def el' : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | j + 1, s => (Finset.Ico s (s + L.t (j + 1))).filter (fun r => r % (2 ^ L.h * τ) < L.e j)
end Levels

variable {n : ℕ} {lam : Fin n → Fin n → ℝ}

/-- Deterministic target matrices: `N j ≈ (a_j - Δ_j) Q` on all cuts. -/
structure Targets (D : ClassData lam) {La : ℝ} {τ : ℕ} (L : Levels La D.kap τ) where
  N : ℕ → QMat n
  supp : ∀ j i u, D.mask i u = false → N j i u = 0
  good : ∀ j, j < L.m → Good D ((L.a j : ℝ) - L.Dl j) (L.Dl j) (N j)

namespace Targets
variable {D : ClassData lam} {La : ℝ} {τ : ℕ} {L : Levels La D.kap τ} (N : Targets D L)

/-- `F_j(v)`: packets selected at `v` at levels `≤ j` in a `j`-block when nothing fails. -/
def F (j : ℕ) (v : Port n) : ℕ := deg (N.N j) v
/-- `f_j(v)`: degree of a level-`j` selection. -/
def f : ℕ → Port n → ℕ
  | 0, v => N.F 0 v
  | j + 1, v => N.F (j + 1) v - 2 * N.F j v

open Classical in
/-- A submatrix of `G` with degrees exactly `f`, if there is one. -/
noncomputable def pick (G : QMat n) (f : Port n → ℕ) : QMat n :=
  if h : ∃ x : QMat n, (∀ i j, x i j ≤ G i j) ∧ ∀ v, deg x v = f v then h.choose else 0

/-- `sel j s ω = (T, ok)`: `T` = packets selected at levels `≤ j` in the `j`-block starting at `s`;
`ok` = every selection in it succeeded. -/
noncomputable def sel (N : Targets D L) : ℕ → ℕ → Om n → QMat n × Prop
  | 0, s, ω =>
    let G := countOn D.mask (L.el 0 s) ω
    (pick G (N.f 0), ∃ x : QMat n, (∀ i j, x i j ≤ G i j) ∧ ∀ v, deg x v = N.f 0 v)
  | j + 1, s, ω =>
    let A := sel N j s ω
    let B := sel N j (s + L.t j) ω
    let P := A.1 + B.1
    let G : QMat n := fun i u => countOn D.mask (L.el (j + 1) s) ω i u - P i u
    let ok : Prop := A.2 ∧ B.2 ∧ ∃ x : QMat n, (∀ i j, x i j ≤ G i j) ∧ ∀ v, deg x v = N.f (j + 1) v
    (P + (by classical exact if ok then pick G (N.f (j + 1)) else 0), ok)

/-- Packets selected at lower levels in the `j`-block starting at `s`. -/
noncomputable def low (N : Targets D L) : ℕ → ℕ → Om n → QMat n
  | 0, _, _ => 0
  | j + 1, s, ω => (sel N j s ω).1 + (sel N j (s + L.t j) ω).1

/-- The level-`j` selection of the `j`-block starting at `s`. -/
noncomputable def xs (N : Targets D L) (j s : ℕ) (ω : Om n) : QMat n :=
  fun i u => (sel N j s ω).1 i u - low N j s ω i u

/-- Both cut events needed at level `i` in the `i`-block starting at `s`. -/
def GoodAt (_N : Targets D L) (i s : ℕ) (ω : Om n) : Prop :=
  Good D (L.a i : ℝ) (L.Dl i) (countOn D.mask (L.el i s) ω) ∧
  Good D (L.a' i : ℝ) (L.Dl i) (countOn D.mask (L.el' i s) ω)
end Targets

/-- Existence of target matrices (from cut concentration). -/
def TargetsStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ lam : Fin n → Fin n → ℝ, Adm lam → ∀ (D : ClassData lam) (τ : ℕ)
    (L : Levels (Lam n) D.kap τ), Nonempty (Targets D L)

/-- Pathwise facts about the selection rule. `s` is always a multiple of the block length. -/
structure SelFacts {D : ClassData lam} {La : ℝ} {τ : ℕ} {L : Levels La D.kap τ} (N : Targets D L) : Prop where
  /-- degree bounds for the targets -/
  F_lo : ∀ j, j < L.m → ∀ v, ((L.a j : ℝ) - 1.1 * L.Dl j) * degR D.Q v ≤ N.F j v
  F_hi : ∀ j, j < L.m → ∀ v, (N.F j v : ℝ) ≤ ((L.a j : ℝ) - 0.9 * L.Dl j) * degR D.Q v
  F_step : ∀ j, j + 1 < L.m → ∀ v, 2 * N.F j v + N.f (j + 1) v = N.F (j + 1) v
  f_zero : ∀ v, (N.f 0 v : ℝ) ≤ (2 ^ L.h * τ : ℕ) * degR D.Q v
  f_succ : ∀ j, 1 ≤ j → j < L.m → ∀ v, (N.f j v : ℝ) ≤ 5 * L.Dl j * degR D.Q v
  /-- the selection -/
  low_le : ∀ j s ω i u, N.low j s ω i u ≤ (N.sel j s ω).1 i u
  sel_le : ∀ j, j < L.m → ∀ b ω i u, (N.sel j (b * L.t j) ω).1 i u ≤ countOn D.mask (L.el j (b * L.t j)) ω i u
  xs_ok : ∀ j s ω, (N.sel j s ω).2 → ∀ v, deg (N.xs j s ω) v = N.f j v
  xs_fail : ∀ j s ω, ¬ (N.sel j s ω).2 → N.xs j s ω = 0
  causal : ∀ j s ω ω', AgreeOn s (s + L.t j) ω ω' → N.sel j s ω = N.sel j s ω'
  /-- a selection succeeds if all cut events inside its block hold -/
  succeeds : ∀ j, j < L.m → ∀ b ω,
    (∀ i, i ≤ j → ∀ b', b' < 2 ^ (j - i) → N.GoodAt i (b * L.t j + b' * L.t i) ω) →
    (N.sel j (b * L.t j) ω).2

def SelFactsStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ lam : Fin n → Fin n → ℝ, Adm lam → ∀ (D : ClassData lam) (La : ℝ) (τ : ℕ), 1 ≤ τ →
    ∀ (L : Levels La D.kap τ) (N : Targets D L), SelFacts N

end Switch
