import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Perm

open scoped BigOperators
open MvPolynomial

namespace WeightedGraphDegree

/-- Action of a permutation on a square real (or complex) array by simultaneous
    row and column permutation: `act X σ (i, j) = X (σ i, σ j)`. -/
def act {α : Type*} {n : ℕ} (X : Fin n × Fin n → α) (σ : Equiv.Perm (Fin n)) :
    Fin n × Fin n → α :=
  fun p => X (σ p.1, σ p.2)

@[simp]
lemma act_one {α : Type*} {n : ℕ} (X : Fin n × Fin n → α) : act X 1 = X := rfl

lemma act_mul {α : Type*} {n : ℕ} (X : Fin n × Fin n → α)
    (σ π : Equiv.Perm (Fin n)) :
    act (act X σ) π = act X (σ * π) := by
  ext ⟨i, j⟩
  rfl

/-- Symmetry predicate on square arrays. -/
def IsSymm {α : Type*} {n : ℕ} (X : Fin n × Fin n → α) : Prop :=
  ∀ i j : Fin n, X (i, j) = X (j, i)

lemma IsSymm.act {α : Type*} {n : ℕ} {X : Fin n × Fin n → α}
    (hX : IsSymm X) (σ : Equiv.Perm (Fin n)) : IsSymm (WeightedGraphDegree.act X σ) :=
  fun i j => hX (σ i) (σ j)

/-- Two arrays are non-conjugate under simultaneous permutation. -/
def NonConjugate {n : ℕ} (A₀ A₁ : Fin n × Fin n → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), A₀ ≠ act A₁ σ

/-- Polynomial invariance on ALL real arrays (stronger than on symmetric arrays). -/
def IsInvariant {n : ℕ} (P : MvPolynomial (Fin n × Fin n) ℝ) : Prop :=
  ∀ (X : Fin n × Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
    eval (act X σ) P = eval X P

/-- Polynomial invariance on symmetric real arrays. -/
def IsSymmInvariant {n : ℕ} (P : MvPolynomial (Fin n × Fin n) ℝ) : Prop :=
  ∀ (X : Fin n × Fin n → ℝ), IsSymm X → ∀ σ : Equiv.Perm (Fin n),
    eval (act X σ) P = eval X P

lemma IsInvariant.toSymm {n : ℕ} {P : MvPolynomial (Fin n × Fin n) ℝ}
    (h : IsInvariant P) : IsSymmInvariant P :=
  fun X _ σ => h X σ

/-- `Sep n d` states that for every non-conjugate pair of real symmetric `n × n`
    matrices there exists a permutation-invariant real polynomial (invariant on all
    real arrays) of total degree ≤ `d` separating them. -/
def Sep (n d : ℕ) : Prop :=
  ∀ A₀ A₁ : Fin n × Fin n → ℝ,
    IsSymm A₀ → IsSymm A₁ → NonConjugate A₀ A₁ →
    ∃ P : MvPolynomial (Fin n × Fin n) ℝ,
      IsInvariant P ∧ P.totalDegree ≤ d ∧ eval A₀ P ≠ eval A₁ P

/-- State space `Ω = Bool × Perm (Fin n)`. -/
abbrev State (n : ℕ) := Bool × Equiv.Perm (Fin n)

/-- Array represented by state `s = (b, π)`: `A_b^π`. -/
def matY {n : ℕ} (A₀ A₁ : Fin n × Fin n → ℝ) (s : State n) : Fin n × Fin n → ℝ :=
  act (if s.1 then A₁ else A₀) s.2

lemma matY_isSymm {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    (h₀ : IsSymm A₀) (h₁ : IsSymm A₁) (s : State n) :
    IsSymm (matY A₀ A₁ s) := by
  unfold matY
  cases s.1 <;> simpa using (by assumption : IsSymm _).act s.2

/-- Support of row `i` over state set `S`, keeping input bit `b`. -/
def Ui {n : ℕ} (S : Finset (State n)) (i : Fin n) : Finset (Bool × Fin n) :=
  S.image (fun s => (s.1, s.2 i))

def si {n : ℕ} (S : Finset (State n)) (i : Fin n) : ℕ :=
  (Ui S i).card

def phi {n : ℕ} (S : Finset (State n)) : ℕ :=
  ∑ i : Fin n, si S i

lemma Ui_mono {n : ℕ} {T S : Finset (State n)} (hTS : T ⊆ S) (i : Fin n) :
    Ui T i ⊆ Ui S i :=
  Finset.image_subset_image hTS

lemma si_mono {n : ℕ} {T S : Finset (State n)} (hTS : T ⊆ S) (i : Fin n) :
    si T i ≤ si S i :=
  Finset.card_le_card (Ui_mono hTS i)

lemma phi_mono {n : ℕ} {T S : Finset (State n)} (hTS : T ⊆ S) :
    phi T ≤ phi S :=
  Finset.sum_le_sum (fun i _ => si_mono hTS i)

lemma si_pos_of_nonempty {n : ℕ} {S : Finset (State n)} (hS : S.Nonempty) (i : Fin n) :
    0 < si S i := by
  unfold si Ui
  exact Finset.card_pos.mpr (hS.image _)

lemma si_le_two_mul {n : ℕ} (S : Finset (State n)) (i : Fin n) :
    si S i ≤ 2 * n := by
  calc si S i = (Ui S i).card := rfl
    _ ≤ Fintype.card (Bool × Fin n) := Finset.card_le_univ _
    _ = 2 * n := by simp

lemma phi_le {n : ℕ} (S : Finset (State n)) :
    phi S ≤ 2 * n ^ 2 := by
  calc phi S = ∑ i : Fin n, si S i := rfl
    _ ≤ ∑ _i : Fin n, 2 * n := Finset.sum_le_sum (fun i _ => si_le_two_mul S i)
    _ = n * (2 * n) := by simp
    _ = 2 * n ^ 2 := by ring

/-- Set of values attained by coordinate `(i, j)` over `S`. -/
noncomputable def Vij {n : ℕ} (A₀ A₁ : Fin n × Fin n → ℝ)
    (S : Finset (State n)) (i j : Fin n) : Finset ℝ :=
  by
    classical
    exact S.image (fun s => matY A₀ A₁ s (i, j))

lemma mem_Vij {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    {S : Finset (State n)} {i j : Fin n} {x : ℝ} :
    x ∈ Vij A₀ A₁ S i j ↔ ∃ s ∈ S, matY A₀ A₁ s (i, j) = x := by
  classical
  simp [Vij]

lemma Vij_mono {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    {T S : Finset (State n)} (hTS : T ⊆ S) (i j : Fin n) :
    Vij A₀ A₁ T i j ⊆ Vij A₀ A₁ S i j := by
  classical
  exact Finset.image_subset_image hTS

lemma Vij_symm {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    (h₀ : IsSymm A₀) (h₁ : IsSymm A₁)
    (S : Finset (State n)) (i j : Fin n) :
    Vij A₀ A₁ S i j = Vij A₀ A₁ S j i := by
  classical
  ext x
  simp only [mem_Vij]
  constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, matY_isSymm h₀ h₁ s _ _⟩

/-- Position `i` is active on `S` if some coordinate `(i, j)` takes at least 2 values on `S`. -/
def IsActive {n : ℕ} (A₀ A₁ : Fin n × Fin n → ℝ)
    (S : Finset (State n)) (i : Fin n) : Prop :=
  ∃ j : Fin n, 2 ≤ (Vij A₀ A₁ S i j).card

lemma IsActive.mono {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    {T S : Finset (State n)} (hTS : T ⊆ S) {i : Fin n}
    (h : IsActive A₀ A₁ T i) : IsActive A₀ A₁ S i := by
  rcases h with ⟨j, hj⟩
  exact ⟨j, hj.trans (Finset.card_le_card (Vij_mono hTS i j))⟩

lemma active_of_varying_right {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    (h₀ : IsSymm A₀) (h₁ : IsSymm A₁)
    {S : Finset (State n)} {i j : Fin n}
    (h : 2 ≤ (Vij A₀ A₁ S i j).card) : IsActive A₀ A₁ S j := by
  refine ⟨i, ?_⟩
  rwa [Vij_symm h₀ h₁ S j i]

/-- Row `i` is constant on `S`. -/
def RowConst {n : ℕ} (A₀ A₁ : Fin n × Fin n → ℝ)
    (S : Finset (State n)) (i : Fin n) : Prop :=
  ∀ j : Fin n, (Vij A₀ A₁ S i j).card ≤ 1

lemma not_isActive_iff_rowConst {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    {S : Finset (State n)} {i : Fin n} :
    ¬ IsActive A₀ A₁ S i ↔ RowConst A₀ A₁ S i := by
  unfold IsActive RowConst
  push Not
  constructor <;> intro h j <;> have := h j <;> omega

lemma rowConst_mono {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    {T S : Finset (State n)} (hTS : T ⊆ S) {i : Fin n}
    (h : RowConst A₀ A₁ S i) : RowConst A₀ A₁ T i :=
  fun j => (Finset.card_le_card (Vij_mono hTS i j)).trans (h j)

/-- `F` isolates `T` inside `S`: evaluates to 1 on `T` and 0 on `S \ T`. -/
def Isolates {n : ℕ} (A₀ A₁ : Fin n × Fin n → ℝ)
    (S T : Finset (State n)) (F : MvPolynomial (Fin n × Fin n) ℝ) : Prop :=
  ∀ s ∈ S, eval (matY A₀ A₁ s) F = if s ∈ T then 1 else 0

lemma isolates_refl {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ} (S : Finset (State n)) :
    Isolates A₀ A₁ S S 1 := by
  intro s hs
  simp [hs]

lemma isolates_mul {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    {S T E : Finset (State n)} {F G : MvPolynomial (Fin n × Fin n) ℝ}
    (hET : E ⊆ T)
    (hF : Isolates A₀ A₁ S T F) (hG : Isolates A₀ A₁ T E G) :
    Isolates A₀ A₁ S E (F * G) := by
  intro s hs
  rw [map_mul, hF s hs]
  by_cases hsT : s ∈ T
  · simp [hsT, hG s hsT]
  · have hsE : s ∉ E := fun h => hsT (hET h)
    simp [hsT, hsE]

/-- Fibre of states in `S` with value `x` at coordinate `(i, j)`. -/
noncomputable def fibre {n : ℕ} (A₀ A₁ : Fin n × Fin n → ℝ)
    (S : Finset (State n)) (i j : Fin n) (x : ℝ) : Finset (State n) :=
  by
    classical
    exact S.filter (fun s => matY A₀ A₁ s (i, j) = x)

lemma mem_fibre {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    {S : Finset (State n)} {i j : Fin n} {x : ℝ} {s : State n} :
    s ∈ fibre A₀ A₁ S i j x ↔ s ∈ S ∧ matY A₀ A₁ s (i, j) = x := by
  classical
  simp [fibre]

lemma fibre_subset {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    (S : Finset (State n)) (i j : Fin n) (x : ℝ) :
    fibre A₀ A₁ S i j x ⊆ S := by
  classical
  exact Finset.filter_subset _ _

lemma fibre_nonempty {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    {S : Finset (State n)} {i j : Fin n} {x : ℝ}
    (hx : x ∈ Vij A₀ A₁ S i j) :
    (fibre A₀ A₁ S i j x).Nonempty := by
  rcases mem_Vij.mp hx with ⟨s, hs, hval⟩
  exact ⟨s, mem_fibre.mpr ⟨hs, hval⟩⟩

lemma fibre_card_lt {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    {S : Finset (State n)} {i j : Fin n} {x : ℝ}
    (hr : 2 ≤ (Vij A₀ A₁ S i j).card) :
    (fibre A₀ A₁ S i j x).card < S.card := by
  classical
  have hne : ((Vij A₀ A₁ S i j).erase x).Nonempty :=
    Finset.card_pos.mp (by
      have h1 := Finset.pred_card_le_card_erase (s := Vij A₀ A₁ S i j) (a := x)
      omega)
  rcases hne with ⟨y, hy⟩
  rcases Finset.mem_erase.mp hy with ⟨hyx, hyV⟩
  rcases mem_Vij.mp hyV with ⟨s, hs, hval⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fibre_subset S i j x, ?_⟩)
  intro heq
  have : s ∈ fibre A₀ A₁ S i j x := heq.symm ▸ hs
  exact hyx (hval.symm.trans (mem_fibre.mp this).2)

/-- Univariate Lagrange indicator polynomial on `V` isolating value `x` at coordinate `(i, j)`. -/
noncomputable def filterPoly {n : ℕ} (V : Finset ℝ) (i j : Fin n) (x : ℝ) :
    MvPolynomial (Fin n × Fin n) ℝ :=
  ∏ y ∈ V.erase x, C ((x - y)⁻¹) * (X (i, j) - C y)

lemma totalDegree_prod_le {σ : Type*} {R : Type*} [CommSemiring R]
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ y ∈ s, f y).totalDegree ≤ ∑ y ∈ s, (f y).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

lemma totalDegree_filterPoly_le {n : ℕ} {V : Finset ℝ} (i j : Fin n) {x : ℝ}
    (hx : x ∈ V) :
    (filterPoly V i j x).totalDegree ≤ V.card - 1 := by
  unfold filterPoly
  calc (∏ y ∈ V.erase x, C ((x - y)⁻¹) * (X (i, j) - C y)).totalDegree
      ≤ ∑ y ∈ V.erase x, (C ((x - y)⁻¹) * (X (i, j) - C y)).totalDegree :=
        totalDegree_prod_le _ _
    _ ≤ ∑ _y ∈ V.erase x, 1 := by
        refine Finset.sum_le_sum (fun y _ => ?_)
        calc (C ((x - y)⁻¹) * (X (i, j) - C y)).totalDegree
            ≤ (C ((x - y)⁻¹)).totalDegree + (X (i, j) - C y).totalDegree := totalDegree_mul _ _
          _ = (X (i, j) - C y).totalDegree := by simp
          _ ≤ max (X (i, j) : MvPolynomial (Fin n × Fin n) ℝ).totalDegree
                  (C y : MvPolynomial (Fin n × Fin n) ℝ).totalDegree := totalDegree_sub _ _
          _ ≤ 1 := by simp [totalDegree_X]
    _ = (V.erase x).card := by simp
    _ = V.card - 1 := Finset.card_erase_of_mem hx

lemma isolates_filterPoly {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    (S : Finset (State n)) (i j : Fin n) {x : ℝ} :
    Isolates A₀ A₁ S (fibre A₀ A₁ S i j x) (filterPoly (Vij A₀ A₁ S i j) i j x) := by
  classical
  intro s hs
  unfold filterPoly
  rw [map_prod]
  by_cases hval : matY A₀ A₁ s (i, j) = x
  · have hmem : s ∈ fibre A₀ A₁ S i j x := mem_fibre.mpr ⟨hs, hval⟩
    simp only [hmem, ↓reduceIte]
    refine Finset.prod_eq_one (fun y hy => ?_)
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm
    simp [hval, hxy]
  · have hmem : s ∉ fibre A₀ A₁ S i j x := fun h => hval (mem_fibre.mp h).2
    simp only [hmem, ↓reduceIte]
    refine Finset.prod_eq_zero (i := matY A₀ A₁ s (i, j)) ?_ ?_
    · exact Finset.mem_erase.mpr ⟨hval, mem_Vij.mpr ⟨s, hs, rfl⟩⟩
    · simp

/-- Existence of a small-filter choice with natural-number power cost bound. -/
lemma small_filter_step {n : ℕ} {A₀ A₁ : Fin n × Fin n → ℝ}
    {S : Finset (State n)} {i j : Fin n}
    (hr_lo : 2 ≤ (Vij A₀ A₁ S i j).card)
    (hr_hi : (Vij A₀ A₁ S i j).card ≤ 4 * n) :
    let r := (Vij A₀ A₁ S i j).card
    ∃ T F,
      T ⊆ S ∧ T.Nonempty ∧ T.card < S.card ∧
      Isolates A₀ A₁ S T F ∧
      F.totalDegree ≤ r - 1 ∧
      (2 * n) ^ (r - 1) * T.card ^ (4 * n) ≤ S.card ^ (4 * n) := by
  classical
  set V := Vij A₀ A₁ S i j with hV_def
  set r := V.card with hr_def
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hxV, hxmin⟩ := Finset.exists_min_image V (fun y => (fibre A₀ A₁ S i j y).card) hVne
  set T := fibre A₀ A₁ S i j x with hT_def
  have hpart : ∑ y ∈ V, (fibre A₀ A₁ S i j y).card = S.card := by
    have := Finset.card_eq_sum_card_fiberwise
      (s := S) (t := V) (f := fun s => matY A₀ A₁ s (i, j))
      (fun s hs => mem_Vij.mpr ⟨s, hs, rfl⟩)
    simpa only [fibre] using this.symm
  have hrT : r * T.card ≤ S.card := by
    calc r * T.card = ∑ _y ∈ V, T.card := by simp [hr_def]
      _ ≤ ∑ y ∈ V, (fibre A₀ A₁ S i j y).card := Finset.sum_le_sum (fun y hy => hxmin y hy)
      _ = S.card := hpart
  have hpow : (2 * n) ^ (r - 1) ≤ r ^ (4 * n) := by
    have hrm1_pos : 0 < r - 1 := by omega
    set k := (4 * n) / (r - 1) with hk_def
    have hk_pos : 1 ≤ k := Nat.div_pos (by omega) hrm1_pos
    have hlt : 4 * n < (k + 1) * (r - 1) := by
      have hdiv := Nat.lt_div_mul_add (a := 4 * n) (b := r - 1) hrm1_pos
      calc 4 * n < k * (r - 1) + (r - 1) := by simpa [hk_def] using hdiv
        _ = (k + 1) * (r - 1) := by ring
    have h2n_le : 2 * n ≤ k * (r - 1) := by
      have : (k + 1) * (r - 1) ≤ 2 * (k * (r - 1)) := by nlinarith
      omega
    have hbernoulli : 1 + k * (r - 1) ≤ r ^ k := by
      have hr1 : 1 ≤ r := by omega
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have : (1 + m * (r - 1)) * r ≤ r ^ m * r := Nat.mul_le_mul_right r ih
        have hstep : 1 + (m + 1) * (r - 1) ≤ (1 + m * (r - 1)) * r := by
          set d := r - 1 with hd_def
          have hr_eq : r = 1 + d := by omega
          rw [hr_eq]
          have : (1 + m * d) * (1 + d) = (1 + m * d) + (1 + m * d) * d := by ring
          rw [this, show 1 + (m + 1) * d = (1 + m * d) + d by ring]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_left d (by omega)) _
        exact hstep.trans this
    have h2n_rk : 2 * n ≤ r ^ k := by omega
    have hkm : k * (r - 1) ≤ 4 * n := Nat.div_mul_le_self (4 * n) (r - 1)
    calc (2 * n) ^ (r - 1)
        ≤ (r ^ k) ^ (r - 1) := Nat.pow_le_pow_left h2n_rk (r - 1)
      _ = r ^ (k * (r - 1)) := by rw [← pow_mul]
      _ ≤ r ^ (4 * n) := Nat.pow_le_pow_right (by omega) hkm
  have hmain : (2 * n) ^ (r - 1) * T.card ^ (4 * n) ≤ S.card ^ (4 * n) := by
    calc (2 * n) ^ (r - 1) * T.card ^ (4 * n)
        ≤ r ^ (4 * n) * T.card ^ (4 * n) := Nat.mul_le_mul_right _ hpow
      _ = (r * T.card) ^ (4 * n) := by rw [mul_pow]
      _ ≤ S.card ^ (4 * n) := Nat.pow_le_pow_left hrT (4 * n)
  exact ⟨T, filterPoly V i j x,
    fibre_subset S i j x,
    fibre_nonempty hxV,
    fibre_card_lt hr_lo,
    isolates_filterPoly S i j,
    totalDegree_filterPoly_le i j hxV,
    hmain⟩

end WeightedGraphDegree
