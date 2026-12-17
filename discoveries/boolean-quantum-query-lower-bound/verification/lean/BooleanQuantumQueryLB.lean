import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Bounded-Error Quantum Query Complexity Lower Bound `n/2 + Ω(√n)` for Total Boolean Functions

For every `n ≥ 10`, there is a total Boolean function `f : (Fin n → Bool) → Bool`
whose quantum query complexity at worst-case error `1 / 12000` is at least
`n / 2 + √n / 4`. The same bound holds for every feasible query count.

## Proof overview
1. **Quantum query model & degree-`T` SOS representation**: Every `T`-query algorithm's
   acceptance probability `a(x)` is a nonnegative real linear combination of squares of
   real-valued functions in `V_T = span{χ_S : |S| ≤ T}`.
2. **Nonsymmetric two-valued SOS dual**: If the high-degree Fourier projection restricted
   to `S₁ ⊆ {0,1}^n` has minimum eigenvalue at least `γ ∈ (0, 1)`, then setting
   `λ(x) = 1 - γ` on `S₀ = S₁ᶜ` and `λ(x) = -γ` on `S₁` yields `∑_x λ(x) p(x)² ≥ 0`
   for all `p ∈ V_T`, hence `ε ≥ γ |S₁| / 2^n` for `f = 1_{S₁}`.
3. **Spielman–Srivastava restricted invertibility**: Applied to the Parseval frame
   `v_x = (2^{-n/2} χ_S(x))_{|S|>T}` of `I_d`, yielding `S₁` of size `r = ⌊d/4⌋`
   with minimum eigenvalue `γ ≥ d / (4 · 2^n)`.
4. **Elementary Paley–Zygmund fourth-moment tail bound**: For all `n ≥ 1` and
   `T ≤ n/2 + (1/4)√n`, `d / 2^n ≥ 1/24`.
5. Combining (1)–(4) for `n ≥ 10` gives `ε ≥ 1/11520 > 1/12000`.
-/

open scoped BigOperators Matrix ComplexOrder
open Finset Matrix

namespace BooleanQuantumQueryLB

/-! ## Section 1: Quantum Query Model -/

/-- Basis index `|i, b, w⟩` of the quantum query Hilbert space, with query index
`i : Fin n`, phase/target bit `b : Bool`, and finite workspace `w : Fin W`. -/
abbrev BasisIdx (n W : ℕ) := Fin n × Bool × Fin W

/-- The standard bit oracle `O_x |i, b, w⟩ = |i, b ⊕ x_i, w⟩`. -/
def bitOracle {n W : ℕ} (x : Fin n → Bool) (ψ : BasisIdx n W → ℂ) : BasisIdx n W → ℂ :=
  fun ⟨i, b, w⟩ => ψ (i, xor b (x i), w)

/-- A `T`-query quantum algorithm on `n` input bits: `T + 1` input-independent unitaries
interleaved with `T` calls to `bitOracle x`, starting from a unit vector `init`, followed
by a two-outcome POVM `{E, I - E}`. -/
structure QuantumQueryAlg (n T : ℕ) where
  W : ℕ
  init : BasisIdx n W → ℂ
  init_norm : ∑ s : BasisIdx n W, ‖init s‖ ^ 2 = 1
  U : Fin (T + 1) → Matrix (BasisIdx n W) (BasisIdx n W) ℂ
  U_unitary : ∀ t, (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1
  E : Matrix (BasisIdx n W) (BasisIdx n W) ℂ
  E_psd : E.PosSemidef
  one_sub_E_psd : (1 - E).PosSemidef

/-- State of the algorithm after `k` oracle queries (`0 ≤ k ≤ T`). -/
def applySteps {n W T : ℕ}
    (U : Fin (T + 1) → Matrix (BasisIdx n W) (BasisIdx n W) ℂ)
    (init : BasisIdx n W → ℂ) (x : Fin n → Bool) :
    (k : ℕ) → k ≤ T → (BasisIdx n W → ℂ)
  | 0, _ => (U ⟨0, Nat.zero_lt_succ T⟩).mulVec init
  | k + 1, hk =>
      (U ⟨k + 1, Nat.succ_lt_succ hk⟩).mulVec
        (bitOracle x (applySteps U init x k (Nat.le_of_succ_le hk)))

/-- Final state `U_T O_x ... U_1 O_x U_0 |init⟩`. -/
def finalState {n T : ℕ} (alg : QuantumQueryAlg n T) (x : Fin n → Bool) :
    BasisIdx n alg.W → ℂ :=
  applySteps alg.U alg.init x T le_rfl

/-- Acceptance probability `⟨ψ_x | E | ψ_x⟩` on input `x`. -/
noncomputable def acceptProb {n T : ℕ} (alg : QuantumQueryAlg n T) (x : Fin n → Bool) : ℝ :=
  (star (finalState alg x) ⬝ᵥ alg.E.mulVec (finalState alg x)).re

/-- `f` is computable with error at most `ε` using `T` quantum queries. -/
def ComputesWithQueries (n : ℕ) (f : (Fin n → Bool) → Bool) (T : ℕ) (ε : ℝ) : Prop :=
  ∃ alg : QuantumQueryAlg n T, ∀ x : Fin n → Bool,
    if f x then 1 - ε ≤ acceptProb alg x else acceptProb alg x ≤ ε

/-- Minimum number of quantum queries needed to compute `f` with worst-case error `≤ ε`. -/
noncomputable def Q_eps (n : ℕ) (f : (Fin n → Bool) → Bool) (ε : ℝ) : ℕ :=
  sInf {T : ℕ | ComputesWithQueries n f T ε}

/-! ### Existence of a trivial `n`-query algorithm (proving `Q_eps` is a genuine minimum) -/

private def permMatrix {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Matrix α α ℂ :=
  Matrix.of fun a b => if a = σ b then 1 else 0

private lemma permMatrix_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (v : α → ℂ) (a : α) :
    (permMatrix σ).mulVec v a = v (σ.symm a) := by
  simp only [Matrix.mulVec, dotProduct, permMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm a)]
  · simp
  · intro b _ hb
    have hne : a ≠ σ b := by
      intro h
      apply hb
      rw [h, Equiv.symm_apply_apply]
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma permMatrix_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    (permMatrix σ)ᴴ * permMatrix σ = 1 ∧ permMatrix σ * (permMatrix σ)ᴴ = 1 := by
  constructor
  · ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · by_cases h : a = b
      · subst h; simp
      · have hne : σ a ≠ σ b := fun h' => h (σ.injective h')
        simp [h, hne]
    · intro c _ hc
      have : ¬ (c = σ a) := hc
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm a)]
    · by_cases h : a = b
      · subst h; simp
      · have hne : b ≠ σ (σ.symm a) := by simpa using Ne.symm h
        simp [h, Ne.symm h]
    · intro c _ hc
      have hne : a ≠ σ c := by
        intro h; apply hc; rw [h, Equiv.symm_apply_apply]
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

private def swapBitPerm (n : ℕ) [NeZero n] (k : Fin n) (δ : Fin n) :
    Equiv.Perm (Fin n × Bool × (Fin n → Bool)) where
  toFun := fun ⟨i, b, y⟩ => (i + δ, y k, Function.update y k b)
  invFun := fun ⟨i, b, y⟩ => (i - δ, y k, Function.update y k b)
  left_inv := by
    rintro ⟨i, b, y⟩
    simp only [Prod.mk.injEq, Function.update_self, Function.update_idem]
    refine ⟨add_sub_cancel_right i δ, trivial, ?_⟩
    ext j
    by_cases h : j = k
    · subst h; simp
    · simp [Function.update_of_ne h]
  right_inv := by
    rintro ⟨i, b, y⟩
    simp only [Prod.mk.injEq, Function.update_self, Function.update_idem]
    refine ⟨sub_add_cancel i δ, trivial, ?_⟩
    ext j
    by_cases h : j = k
    · subst h; simp
    · simp [Function.update_of_ne h]

/-- Every total Boolean function on `n ≥ 1` bits is computable with zero error in `n` queries. -/
lemma exists_alg_n_queries {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ComputesWithQueries n f n ε := by
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let W := Fintype.card (Fin n → Bool)
  let eW : (Fin n → Bool) ≃ Fin W := Fintype.equivFin (Fin n → Bool)
  let eB : (Fin n × Bool × (Fin n → Bool)) ≃ BasisIdx n W :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) eW)
  let zeroIdx : Fin n := ⟨0, hn⟩
  let oneIdx : Fin n := ⟨1 % n, Nat.mod_lt 1 hn⟩
  let initVec : BasisIdx n W → ℂ :=
    fun s => if s = eB (zeroIdx, false, fun _ => false) then 1 else 0
  let stepPerm : Fin (n + 1) → Equiv.Perm (BasisIdx n W) := fun t =>
    if ht0 : t.val = 0 then Equiv.refl _
    else if htn : t.val < n then
      let k : Fin n := ⟨t.val - 1, by omega⟩
      eB.symm.trans ((swapBitPerm n k oneIdx).trans eB)
    else
      let k : Fin n := ⟨n - 1, by omega⟩
      eB.symm.trans ((swapBitPerm n k zeroIdx).trans eB)
  let U : Fin (n + 1) → Matrix (BasisIdx n W) (BasisIdx n W) ℂ :=
    fun t => permMatrix (stepPerm t)
  let E : Matrix (BasisIdx n W) (BasisIdx n W) ℂ :=
    Matrix.diagonal fun s => if f (eW.symm s.2.2) then (1 : ℂ) else 0
  have hE_psd : E.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro s
    split_ifs <;> norm_num
  have h1E_psd : (1 - E).PosSemidef := by
    have h1 : (1 : Matrix (BasisIdx n W) (BasisIdx n W) ℂ) - E =
        Matrix.diagonal fun s => if f (eW.symm s.2.2) then (0 : ℂ) else 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [E]; split_ifs <;> norm_num
      · simp [E, hab]
    rw [h1, Matrix.posSemidef_diagonal_iff]
    intro s
    split_ifs <;> norm_num
  have hinit : ∑ s : BasisIdx n W, ‖initVec s‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (eB (zeroIdx, false, fun _ => false))]
    · simp [initVec]
    · intro b _ hb; simp [initVec, hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let alg : QuantumQueryAlg n n :=
    { W := W
      init := initVec
      init_norm := hinit
      U := U
      U_unitary := fun t => permMatrix_unitary (stepPerm t)
      E := E
      E_psd := hE_psd
      one_sub_E_psd := h1E_psd }
  refine ⟨alg, fun x => ?_⟩
  -- Helper: state after `k` queries (`k ≤ n`)
  let prefixX (k : ℕ) : Fin n → Bool := fun j => if j.val < k then x j else false
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      applySteps U initVec x k hk =
        fun s => if s = eB (if hkn : k < n then ⟨k, hkn⟩ else ⟨n - 1, by omega⟩,
                             false, prefixX k) then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      ext s
      simp only [applySteps, U, permMatrix_mulVec, stepPerm, ↓reduceDIte, Equiv.refl_symm,
        Equiv.refl_apply, initVec, hn, zeroIdx, prefixX, Nat.not_lt_zero, ↓reduceIte]
      rfl
    | succ k ih =>
      intro hk
      have hk_lt : k < n := by omega
      have hprev := ih (Nat.le_of_succ_le hk)
      ext s
      simp only [applySteps, U, permMatrix_mulVec, bitOracle]
      rw [hprev]
      -- Simplify `stepPerm ⟨k + 1, _⟩`
      have hne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [stepPerm, hne0, ↓reduceDIte]
      have hbo_eq : ∀ (t : BasisIdx n W) (a : Fin n) (c : Fin n → Bool),
          ((t.1, xor t.2.1 (x t.1), t.2.2) = eB (a, false, c)) ↔ (t = eB (a, x a, c)) := by
        rintro ⟨t1, t2, t3⟩ a c
        simp only [eB, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, h2, h3⟩
          refine ⟨rfl, ?_, h3⟩
          cases t2 <;> cases hx : x t1 <;> simp_all
        · rintro ⟨rfl, rfl, h3⟩
          exact ⟨rfl, by simp, h3⟩
      by_cases hkn : k + 1 < n
      · simp only [hkn, ↓reduceDIte, hk_lt, ↓reduceDIte]
        -- Evaluate the bitOracle condition
        let t := (eB.symm.trans ((swapBitPerm n ⟨k, hk_lt⟩ oneIdx).trans eB)).symm s
        change (if (t.1, xor t.2.1 (x t.1), t.2.2) =
            eB (⟨k, hk_lt⟩, false, prefixX k) then (1 : ℂ) else 0) =
          if s = eB (⟨k + 1, hkn⟩, false, prefixX (k + 1)) then 1 else 0
        have hcond : ((t.1, xor t.2.1 (x t.1), t.2.2) = eB (⟨k, hk_lt⟩, false, prefixX k)) ↔
            (s = eB (⟨k + 1, hkn⟩, false, prefixX (k + 1))) := by
          rw [hbo_eq t ⟨k, hk_lt⟩ (prefixX k)]
          change ((eB.symm.trans ((swapBitPerm n ⟨k, hk_lt⟩ oneIdx).trans eB)).symm s =
              eB (⟨k, hk_lt⟩, x ⟨k, hk_lt⟩, prefixX k)) ↔ _
          rw [Equiv.symm_apply_eq]
          simp only [Equiv.trans_apply, Equiv.symm_apply_apply, swapBitPerm, Equiv.coe_fn_mk]
          have hadd : (⟨k, hk_lt⟩ : Fin n) + oneIdx = ⟨k + 1, hkn⟩ := by
            ext
            simp only [Fin.val_add, oneIdx]
            have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1mod, Nat.mod_eq_of_lt hkn]
          have hpk : prefixX k ⟨k, hk_lt⟩ = false := by simp [prefixX]
          have hupd : Function.update (prefixX k) ⟨k, hk_lt⟩ (x ⟨k, hk_lt⟩) =
              prefixX (k + 1) := by
            ext j
            by_cases hj : j = ⟨k, hk_lt⟩
            · subst hj; simp [prefixX]
            · simp only [Function.update_of_ne hj, prefixX]
              have hval : j.val ≠ k := fun h => hj (Fin.ext h)
              by_cases hlt : j.val < k
              · have hlt' : j.val < k + 1 := by omega
                simp [hlt, hlt']
              · have hlt' : ¬ j.val < k + 1 := by omega
                simp [hlt, hlt']
          rw [hadd, hpk, hupd]
        by_cases h : s = eB (⟨k + 1, hkn⟩, false, prefixX (k + 1))
        · simp [hcond.mpr h, h]
        · simp [mt hcond.mp h, h]
      · simp only [hkn, ↓reduceDIte, hk_lt, ↓reduceDIte]
        have hk_eq : k = n - 1 := by omega
        let t := (eB.symm.trans ((swapBitPerm n ⟨n - 1, by omega⟩ zeroIdx).trans eB)).symm s
        change (if (t.1, xor t.2.1 (x t.1), t.2.2) =
            eB (⟨k, hk_lt⟩, false, prefixX k) then (1 : ℂ) else 0) =
          if s = eB (⟨n - 1, by omega⟩, false, prefixX (k + 1)) then 1 else 0
        have hcond : ((t.1, xor t.2.1 (x t.1), t.2.2) = eB (⟨k, hk_lt⟩, false, prefixX k)) ↔
            (s = eB (⟨n - 1, by omega⟩, false, prefixX (k + 1))) := by
          rw [hbo_eq t ⟨k, hk_lt⟩ (prefixX k)]
          change ((eB.symm.trans ((swapBitPerm n ⟨n - 1, by omega⟩ zeroIdx).trans eB)).symm s =
              eB (⟨k, hk_lt⟩, x ⟨k, hk_lt⟩, prefixX k)) ↔ _
          rw [Equiv.symm_apply_eq]
          simp only [Equiv.trans_apply, Equiv.symm_apply_apply, swapBitPerm, Equiv.coe_fn_mk]
          have hfin : (⟨k, hk_lt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hk_eq
          have hadd : (⟨k, hk_lt⟩ : Fin n) + zeroIdx = ⟨n - 1, by omega⟩ := by
            ext
            simp only [Fin.val_add, zeroIdx, hk_eq, Nat.add_zero]
            exact Nat.mod_eq_of_lt (by omega)
          have hpk : prefixX k ⟨n - 1, by omega⟩ = false := by simp [prefixX, hk_eq]
          have hupd : Function.update (prefixX k) ⟨n - 1, by omega⟩ (x ⟨k, hk_lt⟩) =
              prefixX (k + 1) := by
            ext j
            by_cases hj : j = ⟨n - 1, by omega⟩
            · subst hj; rw [hfin]; simp [prefixX, hk_eq]
            · simp only [Function.update_of_ne hj, prefixX]
              have hval : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
              have hlt : j.val < k := by omega
              have hlt' : j.val < k + 1 := by omega
              simp [hlt, hlt']
          rw [hadd, hpk, hupd]
        by_cases h : s = eB (⟨n - 1, by omega⟩, false, prefixX (k + 1))
        · simp [hcond.mpr h, h]
        · simp [mt hcond.mp h, h]
  have hfinal : finalState alg x =
      fun s => if s = eB (⟨n - 1, by omega⟩, false, x) then 1 else 0 := by
    change applySteps U initVec x n le_rfl = _
    rw [hstep n le_rfl]
    have hpx : prefixX n = x := by
      ext j; simp [prefixX, j.isLt]
    simp [hpx]
  have hacc : acceptProb alg x = if f x then 1 else 0 := by
    change (star (finalState alg x) ⬝ᵥ E.mulVec (finalState alg x)).re = _
    rw [hfinal]
    simp only [dotProduct, E, Matrix.mulVec_diagonal]
    rw [Finset.sum_eq_single (eB (⟨n - 1, by omega⟩, false, x))]
    · simp only [↓reduceIte, Pi.star_apply, star_one, one_mul, mul_one]
      have : eW.symm (eB (⟨n - 1, by omega⟩, false, x)).2.2 = x := by
        simp [eB]
      rw [this]
      split_ifs <;> simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hacc]
  split_ifs <;> linarith

/-! ## Section 2: Walsh–Fourier Basis & Degree-`T` SOS Representation -/

/-- Walsh–Fourier character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

lemma chi_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi S x = 1 := by
  simp only [chi, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> norm_num

lemma chi_mul {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  simp only [chi]
  have h1 : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have h2 : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hd2 : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S
  have hd3 : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have hp1 : (∏ i ∈ S, if x i then (-1 : ℝ) else 1) =
      (∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) * (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) := by
    conv_lhs => rw [h1]
    exact Finset.prod_union hd1
  have hp2 : (∏ i ∈ T, if x i then (-1 : ℝ) else 1) =
      (∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) * (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) := by
    conv_lhs => rw [h2]
    exact Finset.prod_union hd2
  rw [hp1, hp2]
  have hsq : (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) *
      (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) = 1 := chi_sq (S ∩ T) x
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  rw [hsd, Finset.prod_union hd3]
  calc (∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) *
        (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) *
        ((∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) *
        (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1))
      = (∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) *
        (∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) *
        ((∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) *
        (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1)) := by ring
    _ = (∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) *
        (∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) := by rw [hsq, mul_one]

lemma sum_chi {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, chi S x = if S = ∅ then (2 ^ n : ℝ) else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, chi, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hS, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => Function.update x i₀ (!x i₀)
        invFun := fun x => Function.update x i₀ (!x i₀)
        left_inv := fun x => by
          ext j; by_cases h : j = i₀ <;> simp [h]
        right_inv := fun x => by
          ext j; by_cases h : j = i₀ <;> simp [h] }
    have hflip : ∀ x, chi S (flip x) = -chi S x := by
      intro x
      simp only [chi]
      rw [← Finset.mul_prod_erase _ _ hi₀, ← Finset.mul_prod_erase _ _ hi₀]
      have hprod : ∏ i ∈ S.erase i₀, (if flip x i then (-1 : ℝ) else 1) =
          ∏ i ∈ S.erase i₀, (if x i then (-1 : ℝ) else 1) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simp [flip, Function.update_of_ne hne]
      rw [hprod]
      have hhead : (if flip x i₀ then (-1 : ℝ) else 1) = -(if x i₀ then (-1 : ℝ) else 1) := by
        change (if Function.update x i₀ (!x i₀) i₀ then (-1 : ℝ) else 1) = _
        rw [Function.update_self]
        cases x i₀ <;> norm_num
      rw [hhead, neg_mul]
    have hsum : ∑ x : Fin n → Bool, chi S x = ∑ x : Fin n → Bool, chi S (flip x) :=
      (Equiv.sum_comp flip (fun x => chi S x)).symm
    have hneg : ∑ x : Fin n → Bool, chi S (flip x) = -∑ x : Fin n → Bool, chi S x := by
      simp_rw [hflip, Finset.sum_neg_distrib]
    linarith

lemma sum_chi_mul {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, chi S x * chi T x = if S = T then (2 ^ n : ℝ) else 0 := by
  simp_rw [chi_mul, sum_chi]
  simp [← Finset.bot_eq_empty, symmDiff_eq_bot]

lemma sum_chi_eq_point {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 ^ n : ℝ) else 0 := by
  have hfact : ∑ S : Finset (Fin n), chi S x * chi S y =
      ∏ i : Fin n, (1 + (if x i then (-1 : ℝ) else 1) * (if y i then (-1 : ℝ) else 1)) := by
    simp only [chi, ← Finset.prod_mul_distrib]
    rw [Finset.prod_one_add, Finset.powerset_univ]
  rw [hfact]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have : ∀ i : Fin n, 1 + (if x i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1) = 2 := by
      intro i; cases x i <;> norm_num
    simp_rw [this]
    simp [Finset.prod_const, Fintype.card_fin]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    cases hx : x i₀ <;> cases hy : y i₀ <;> simp_all

/-- Parseval's identity on `{0, 1}^n` (unnormalized). -/
lemma parseval {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), (∑ x : Fin n → Bool, g x * chi S x) ^ 2 =
      (2 ^ n : ℝ) * ∑ x : Fin n → Bool, (g x) ^ 2 := by
  have h1 : ∀ S : Finset (Fin n),
      (∑ x, g x * chi S x) ^ 2 =
        ∑ x, ∑ y, g x * g y * (chi S x * chi S y) := by
    intro S
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  trans ∑ x, ∑ y, g x * g y * (∑ S : Finset (Fin n), chi S x * chi S y)
  · apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.mul_sum]
  · simp_rw [sum_chi_eq_point]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single x]
    · simp [sq]; ring
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Fourier inversion on `{0, 1}^n`. -/
lemma fourier_inversion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    ∑ S : Finset (Fin n), (∑ y, g y * chi S y) * chi S x = (2 ^ n : ℝ) * g x := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  trans ∑ y, g y * (∑ S : Finset (Fin n), chi S y * chi S x)
  · apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _; ring
  · simp_rw [sum_chi_eq_point]
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hy; simp [hy]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Degree-`≤ T` real-valued functions on `{0, 1}^n`. -/
def V_T (n T : ℕ) : Submodule ℝ ((Fin n → Bool) → ℝ) :=
  Submodule.span ℝ (chi '' {S : Finset (Fin n) | S.card ≤ T})

lemma V_T_mono {n T₁ T₂ : ℕ} (h : T₁ ≤ T₂) : V_T n T₁ ≤ V_T n T₂ := by
  apply Submodule.span_mono
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨S, le_trans hS h, rfl⟩

lemma const_mem_V_T {n T : ℕ} (c : ℝ) : (fun _ : Fin n → Bool => c) ∈ V_T n T := by
  have h0 : chi (∅ : Finset (Fin n)) ∈ V_T n T :=
    Submodule.subset_span ⟨∅, Nat.zero_le T, rfl⟩
  have heq : (fun _ : Fin n → Bool => c) = c • chi (∅ : Finset (Fin n)) := by
    ext x; simp [chi]
  rw [heq]
  exact Submodule.smul_mem _ c h0

lemma mul_indicator_mem_V_T {n k : ℕ} {g : (Fin n → Bool) → ℝ} (hg : g ∈ V_T n k)
    (i : Fin n) (val : Bool) :
    (fun x => (if x i = val then (1 : ℝ) else 0) * g x) ∈ V_T n (k + 1) := by
  have hind : ∀ x : Fin n → Bool,
      (if x i = val then (1 : ℝ) else 0) =
        (1 / 2 : ℝ) + (if val then (-1 / 2 : ℝ) else (1 / 2 : ℝ)) * chi {i} x := by
    intro x
    simp only [chi, Finset.prod_singleton]
    cases x i <;> cases val <;> norm_num
  have hmul_chi : ∀ h ∈ V_T n k, (fun x => chi {i} x * h x) ∈ V_T n (k + 1) := by
    intro h hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨S, hS, rfl⟩
      have heq : (fun x => chi {i} x * chi S x) = chi (symmDiff {i} S) := by
        ext x; exact chi_mul {i} S x
      rw [heq]
      apply Submodule.subset_span
      refine ⟨symmDiff {i} S, ?_, rfl⟩
      have hcard : (symmDiff {i} S).card ≤ ({i} : Finset (Fin n)).card + S.card := by
        rw [Finset.symmDiff_def]
        exact le_trans (Finset.card_union_le _ _)
          (add_le_add (Finset.card_le_card Finset.sdiff_subset)
                      (Finset.card_le_card Finset.sdiff_subset))
      simp only [Finset.card_singleton] at hcard
      have hS' : S.card ≤ k := hS
      show (symmDiff {i} S).card ≤ k + 1
      omega
    · simp only [Pi.zero_apply, mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      have heq : (fun x => chi {i} x * (a + b) x) =
          (fun x => chi {i} x * a x) + (fun x => chi {i} x * b x) := by
        ext x; simp [mul_add]
      rw [heq]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      have heq : (fun x => chi {i} x * (c • a) x) = c • (fun x => chi {i} x * a x) := by
        ext x; simp; ring
      rw [heq]; exact Submodule.smul_mem _ c ha
  have heq : (fun x => (if x i = val then (1 : ℝ) else 0) * g x) =
      (1 / 2 : ℝ) • g +
      (if val then (-1 / 2 : ℝ) else (1 / 2 : ℝ)) • (fun x => chi {i} x * g x) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hind x]; ring
  rw [heq]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (V_T_mono (Nat.le_succ k) hg))
    (Submodule.smul_mem _ _ (hmul_chi g hg))

lemma applySteps_mem_V_T {n W T : ℕ}
    (U : Fin (T + 1) → Matrix (BasisIdx n W) (BasisIdx n W) ℂ)
    (init : BasisIdx n W → ℂ) :
    ∀ (k : ℕ) (hk : k ≤ T) (s : BasisIdx n W),
      (fun x => (applySteps U init x k hk s).re) ∈ V_T n k ∧
      (fun x => (applySteps U init x k hk s).im) ∈ V_T n k := by
  intro k
  induction k with
  | zero =>
    intro hk s
    simp only [applySteps]
    exact ⟨const_mem_V_T _, const_mem_V_T _⟩
  | succ k ih =>
    intro hk s
    have hprev := ih (Nat.le_of_succ_le hk)
    have horacle : ∀ t : BasisIdx n W,
        (fun x => (bitOracle x (applySteps U init x k (Nat.le_of_succ_le hk)) t).re) ∈ V_T n (k + 1) ∧
        (fun x => (bitOracle x (applySteps U init x k (Nat.le_of_succ_le hk)) t).im) ∈ V_T n (k + 1) := by
      rintro ⟨i, b, w⟩
      have hre : (fun x => (bitOracle x (applySteps U init x k (Nat.le_of_succ_le hk)) (i, b, w)).re) =
          (fun x => (if x i = true then (1 : ℝ) else 0) *
              (applySteps U init x k (Nat.le_of_succ_le hk) (i, !b, w)).re) +
          (fun x => (if x i = false then (1 : ℝ) else 0) *
              (applySteps U init x k (Nat.le_of_succ_le hk) (i, b, w)).re) := by
        ext x
        simp only [bitOracle, Pi.add_apply]
        cases x i <;> simp
      have him : (fun x => (bitOracle x (applySteps U init x k (Nat.le_of_succ_le hk)) (i, b, w)).im) =
          (fun x => (if x i = true then (1 : ℝ) else 0) *
              (applySteps U init x k (Nat.le_of_succ_le hk) (i, !b, w)).im) +
          (fun x => (if x i = false then (1 : ℝ) else 0) *
              (applySteps U init x k (Nat.le_of_succ_le hk) (i, b, w)).im) := by
        ext x
        simp only [bitOracle, Pi.add_apply]
        cases x i <;> simp
      rw [hre, him]
      exact ⟨Submodule.add_mem _
              (mul_indicator_mem_V_T (hprev (i, !b, w)).1 i true)
              (mul_indicator_mem_V_T (hprev (i, b, w)).1 i false),
            Submodule.add_mem _
              (mul_indicator_mem_V_T (hprev (i, !b, w)).2 i true)
              (mul_indicator_mem_V_T (hprev (i, b, w)).2 i false)⟩
    -- Apply input-independent matrix `U ⟨k+1, _⟩`
    let M := U ⟨k + 1, Nat.succ_lt_succ hk⟩
    have hre : (fun x => (applySteps U init x (k + 1) hk s).re) =
        ∑ t : BasisIdx n W,
          ((M s t).re • (fun x => (bitOracle x (applySteps U init x k (Nat.le_of_succ_le hk)) t).re) -
           (M s t).im • (fun x => (bitOracle x (applySteps U init x k (Nat.le_of_succ_le hk)) t).im)) := by
      ext x
      simp only [applySteps, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
        Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, M]
    have him : (fun x => (applySteps U init x (k + 1) hk s).im) =
        ∑ t : BasisIdx n W,
          ((M s t).re • (fun x => (bitOracle x (applySteps U init x k (Nat.le_of_succ_le hk)) t).im) +
           (M s t).im • (fun x => (bitOracle x (applySteps U init x k (Nat.le_of_succ_le hk)) t).re)) := by
      ext x
      simp only [applySteps, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im,
        Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M]
    rw [hre, him]
    exact ⟨Submodule.sum_mem _ fun t _ => Submodule.sub_mem _
              (Submodule.smul_mem _ _ (horacle t).1) (Submodule.smul_mem _ _ (horacle t).2),
           Submodule.sum_mem _ fun t _ => Submodule.add_mem _
              (Submodule.smul_mem _ _ (horacle t).2) (Submodule.smul_mem _ _ (horacle t).1)⟩

private lemma star_dotProduct_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (ψ z : ι → ℂ) :
    star ψ ⬝ᵥ M.mulVec z = star (Mᴴ.mulVec ψ) ⬝ᵥ z := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
    Matrix.conjTranspose_apply, star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

private lemma psd_quad_form_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℂ} (hH : E.IsHermitian) (ψ : ι → ℂ) :
    (star ψ ⬝ᵥ E.mulVec ψ).re =
      ∑ ν : ι, hH.eigenvalues ν *
        ((((hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ.mulVec ψ ν).re) ^ 2 +
         (((hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ.mulVec ψ ν).im) ^ 2) := by
  let U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let ev := hH.eigenvalues
  have hspec : E = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
    have h := hH.spectral_theorem
    simpa [U, ev, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using h
  let y := Uᴴ.mulVec ψ
  have hquad : star ψ ⬝ᵥ E.mulVec ψ =
      ∑ ν, (ev ν : ℂ) * (star (y ν) * y ν) := by
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change star ψ ⬝ᵥ U.mulVec ((Matrix.diagonal (RCLike.ofReal ∘ ev)).mulVec y) = _
    rw [star_dotProduct_mulVec U ψ ((Matrix.diagonal (RCLike.ofReal ∘ ev)).mulVec y)]
    change star y ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ ev)).mulVec y = _
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    apply Finset.sum_congr rfl
    intro ν _; ring
  rw [hquad, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro ν _
  have hstar : (star (y ν) * y ν : ℂ) = (((y ν).re ^ 2 + (y ν).im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
      ring
    · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
      ring
  rw [hstar]
  norm_cast

/-- Any signed weight `λ` that is nonnegative on squares of functions in `V_T n T₀`
is also nonnegative on `acceptProb alg` for every `T`-query algorithm with `T ≤ T₀`. -/
lemma sos_dual_acceptProb {n T T₀ : ℕ} (hT : T ≤ T₀) (alg : QuantumQueryAlg n T)
    (lam : (Fin n → Bool) → ℝ)
    (hlam : ∀ p ∈ V_T n T₀, 0 ≤ ∑ x : Fin n → Bool, lam x * (p x) ^ 2) :
    0 ≤ ∑ x : Fin n → Bool, lam x * acceptProb alg x := by
  have hH : alg.E.IsHermitian := alg.E_psd.isHermitian
  let U := (hH.eigenvectorUnitary : Matrix (BasisIdx n alg.W) (BasisIdx n alg.W) ℂ)
  let ev := hH.eigenvalues
  have hacc : ∀ x : Fin n → Bool,
      acceptProb alg x =
        ∑ ν : BasisIdx n alg.W,
          ev ν * (((Uᴴ.mulVec (finalState alg x) ν).re) ^ 2 +
                  ((Uᴴ.mulVec (finalState alg x) ν).im) ^ 2) :=
    fun x => psd_quad_form_re hH (finalState alg x)
  simp_rw [hacc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro ν _
  have hev_nn : 0 ≤ ev ν := alg.E_psd.eigenvalues_nonneg ν
  have hmem : (fun x => (Uᴴ.mulVec (finalState alg x) ν).re) ∈ V_T n T₀ ∧
      (fun x => (Uᴴ.mulVec (finalState alg x) ν).im) ∈ V_T n T₀ := by
    have hst : ∀ s, (fun x => (finalState alg x s).re) ∈ V_T n T₀ ∧
        (fun x => (finalState alg x s).im) ∈ V_T n T₀ := fun s =>
      ⟨V_T_mono hT (applySteps_mem_V_T alg.U alg.init T le_rfl s).1,
       V_T_mono hT (applySteps_mem_V_T alg.U alg.init T le_rfl s).2⟩
    have hre : (fun x => (Uᴴ.mulVec (finalState alg x) ν).re) =
        ∑ s, ((Uᴴ ν s).re • (fun x => (finalState alg x s).re) -
              (Uᴴ ν s).im • (fun x => (finalState alg x s).im)) := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
        Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have him : (fun x => (Uᴴ.mulVec (finalState alg x) ν).im) =
        ∑ s, ((Uᴴ ν s).re • (fun x => (finalState alg x s).im) +
              (Uᴴ ν s).im • (fun x => (finalState alg x s).re)) := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im,
        Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hre, him]
    exact ⟨Submodule.sum_mem _ fun s _ => Submodule.sub_mem _
              (Submodule.smul_mem _ _ (hst s).1) (Submodule.smul_mem _ _ (hst s).2),
           Submodule.sum_mem _ fun s _ => Submodule.add_mem _
              (Submodule.smul_mem _ _ (hst s).2) (Submodule.smul_mem _ _ (hst s).1)⟩
  have hsum_eq : ∑ x, lam x * (ev ν * (((Uᴴ.mulVec (finalState alg x) ν).re) ^ 2 +
      ((Uᴴ.mulVec (finalState alg x) ν).im) ^ 2)) =
      ev ν * ((∑ x, lam x * ((Uᴴ.mulVec (finalState alg x) ν).re) ^ 2) +
              (∑ x, lam x * ((Uᴴ.mulVec (finalState alg x) ν).im) ^ 2)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _; ring
  rw [hsum_eq]
  exact mul_nonneg hev_nn (add_nonneg (hlam _ hmem.1) (hlam _ hmem.2))

/-! ## Section 3: Nonsymmetric Two-Valued SOS Dual -/

/-- High-degree subsets `|S| > T`. -/
def HighDeg (n T : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => T < S.card)

/-- Low-degree subsets `|S| ≤ T`. -/
def LowDeg (n T : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => S.card ≤ T)

lemma fourier_coeff_zero_of_mem_V_T {n T : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : p ∈ V_T n T) {S : Finset (Fin n)} (hS : T < S.card) :
    ∑ x : Fin n → Bool, p x * chi S x = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨S', hS', rfl⟩
    rw [sum_chi_mul]
    have hS'' : S'.card ≤ T := hS'
    have hne : S' ≠ S := fun h => by subst h; omega
    simp [hne]
  · simp
  · intro a b _ _ ha hb
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  · intro c a _ ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha, mul_zero]

/-- If the high-degree Fourier quadratic form restricted to `S₁` has minimum eigenvalue `≥ γ`,
then every `p ∈ V_T n T` satisfies `∑_{x ∈ S₁} p(x)² ≤ (1 - γ) ∑_x p(x)²`. -/
lemma energy_bound_of_highDeg_lb {n T : ℕ} (S₁ : Finset (Fin n → Bool)) {γ : ℝ}
    (hγ1 : γ ≤ 1)
    (hQ : ∀ c : (Fin n → Bool) → ℝ, (∀ x, x ∉ S₁ → c x = 0) →
      γ * (2 ^ n : ℝ) * ∑ x ∈ S₁, (c x) ^ 2 ≤
        ∑ S ∈ HighDeg n T, (∑ x ∈ S₁, c x * chi S x) ^ 2)
    {p : (Fin n → Bool) → ℝ} (hp : p ∈ V_T n T) :
    ∑ x ∈ S₁, (p x) ^ 2 ≤ (1 - γ) * ∑ x : Fin n → Bool, (p x) ^ 2 := by
  set E₁ := ∑ x ∈ S₁, (p x) ^ 2
  set E := ∑ x : Fin n → Bool, (p x) ^ 2
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun x _ => sq_nonneg (p x)
  have hE₁_nn : 0 ≤ E₁ := Finset.sum_nonneg fun x _ => sq_nonneg (p x)
  by_cases hE₁_zero : E₁ = 0
  · rw [hE₁_zero]; exact mul_nonneg (by linarith) hE_nn
  have hE₁_pos : 0 < E₁ := lt_of_le_of_ne hE₁_nn (Ne.symm hE₁_zero)
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let c : (Fin n → Bool) → ℝ := fun x => if x ∈ S₁ then p x else 0
  have hc_supp : ∀ x, x ∉ S₁ → c x = 0 := fun x hx => by simp [c, hx]
  -- Parseval on `c` split into `LowDeg` and `HighDeg`
  have hsplit : ∀ g : Finset (Fin n) → ℝ,
      ∑ S : Finset (Fin n), g S = ∑ S ∈ LowDeg n T, g S + ∑ S ∈ HighDeg n T, g S := by
    intro g
    have hu : LowDeg n T ∪ HighDeg n T = Finset.univ := by
      ext S; simp only [LowDeg, HighDeg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; omega
    have hd : Disjoint (LowDeg n T) (HighDeg n T) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [LowDeg, HighDeg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    rw [← hu, Finset.sum_union hd]
  have hc_sum_sq : ∑ x : Fin n → Bool, (c x) ^ 2 = E₁ := by
    calc ∑ x, (c x) ^ 2 = ∑ x ∈ S₁, (c x) ^ 2 := by
            rw [← Finset.sum_subset (Finset.subset_univ S₁)]
            intro x _ hx; simp [c, hx]
      _ = E₁ := Finset.sum_congr rfl fun x hx => by simp [c, hx]
  have hc_chi : ∀ S, ∑ x : Fin n → Bool, c x * chi S x = ∑ x ∈ S₁, c x * chi S x := by
    intro S
    rw [← Finset.sum_subset (Finset.subset_univ S₁)]
    intro x _ hx; simp [c, hx]
  have hLow_c : ∑ S ∈ LowDeg n T, (∑ x ∈ S₁, c x * chi S x) ^ 2 ≤
      (1 - γ) * (2 ^ n : ℝ) * E₁ := by
    have hp_c := parseval c
    rw [hc_sum_sq, hsplit] at hp_c
    simp_rw [hc_chi] at hp_c
    have hQ_c := hQ c hc_supp
    have hcsq : ∑ x ∈ S₁, (c x) ^ 2 = E₁ :=
      Finset.sum_congr rfl fun x hx => by simp [c, hx]
    rw [hcsq] at hQ_c
    linarith
  -- Parseval on `p` (supported on `LowDeg`)
  have hLow_p : ∑ S ∈ LowDeg n T, (∑ x, p x * chi S x) ^ 2 = (2 ^ n : ℝ) * E := by
    have hp_p := parseval p
    rw [hsplit] at hp_p
    have hHigh_zero : ∑ S ∈ HighDeg n T, (∑ x, p x * chi S x) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro S hS
      simp only [HighDeg, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [fourier_coeff_zero_of_mem_V_T hp hS]; ring
    linarith
  -- Express `2^n * E₁` via Fourier inner product
  have hinner : (2 ^ n : ℝ) * E₁ =
      ∑ S ∈ LowDeg n T, (∑ x ∈ S₁, c x * chi S x) * (∑ y, p y * chi S y) := by
    have h1 : (2 ^ n : ℝ) * E₁ = ∑ x, c x * ((2 ^ n : ℝ) * p x) := by
      calc (2 ^ n : ℝ) * E₁ = ∑ x ∈ S₁, (2 ^ n : ℝ) * (p x) ^ 2 := by rw [Finset.mul_sum]
        _ = ∑ x ∈ S₁, c x * ((2 ^ n : ℝ) * p x) :=
            Finset.sum_congr rfl fun x hx => by simp [c, hx]; ring
        _ = ∑ x, c x * ((2 ^ n : ℝ) * p x) := by
            rw [← Finset.sum_subset (Finset.subset_univ S₁)]
            intro x _ hx; simp [c, hx]
    rw [h1]
    have h2 : ∑ x, c x * ((2 ^ n : ℝ) * p x) =
        ∑ x, ∑ S, c x * ((∑ y, p y * chi S y) * chi S x) :=
      Finset.sum_congr rfl fun x _ => by rw [← fourier_inversion p, Finset.mul_sum]
    rw [h2]
    rw [Finset.sum_comm]
    rw [hsplit]
    have hHigh_zero : ∑ S ∈ HighDeg n T,
        ∑ x, c x * ((∑ y, p y * chi S y) * chi S x) = 0 := by
      apply Finset.sum_eq_zero
      intro S hS
      simp only [HighDeg, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [fourier_coeff_zero_of_mem_V_T hp hS]
      simp
    rw [hHigh_zero, add_zero]
    apply Finset.sum_congr rfl
    intro S _
    rw [← hc_chi S]
    calc ∑ x, c x * ((∑ y, p y * chi S y) * chi S x)
        = ∑ x, (c x * chi S x) * (∑ y, p y * chi S y) :=
            Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x, c x * chi S x) * (∑ y, p y * chi S y) := (Finset.sum_mul _ _ _).symm
  -- Cauchy–Schwarz
  have hCS : ((2 ^ n : ℝ) * E₁) ^ 2 ≤
      (∑ S ∈ LowDeg n T, (∑ x ∈ S₁, c x * chi S x) ^ 2) *
      (∑ S ∈ LowDeg n T, (∑ y, p y * chi S y) ^ 2) := by
    rw [hinner]
    exact Finset.sum_mul_sq_le_sq_mul_sq (LowDeg n T) _ _
  have hprod : ((2 ^ n : ℝ) * E₁) ^ 2 ≤
      ((1 - γ) * (2 ^ n : ℝ) * E₁) * ((2 ^ n : ℝ) * E) := by
    calc ((2 ^ n : ℝ) * E₁) ^ 2
        ≤ (∑ S ∈ LowDeg n T, (∑ x ∈ S₁, c x * chi S x) ^ 2) *
            ((2 ^ n : ℝ) * E) := by rw [← hLow_p]; exact hCS
      _ ≤ ((1 - γ) * (2 ^ n : ℝ) * E₁) * ((2 ^ n : ℝ) * E) :=
            mul_le_mul_of_nonneg_right hLow_c (mul_nonneg (le_of_lt h2n_pos) hE_nn)
  have hfac : 0 < (2 ^ n : ℝ) ^ 2 * E₁ := by positivity
  nlinarith

/-- Two-valued SOS lower bound on query error `ε` for `f = 1_{S₁}`. -/
lemma error_lb_of_highDeg_lb {n T T₀ : ℕ} (hT : T ≤ T₀)
    (S₁ : Finset (Fin n → Bool)) {γ ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε0 : 0 ≤ ε)
    (hQ : ∀ c : (Fin n → Bool) → ℝ, (∀ x, x ∉ S₁ → c x = 0) →
      γ * (2 ^ n : ℝ) * ∑ x ∈ S₁, (c x) ^ 2 ≤
        ∑ S ∈ HighDeg n T₀, (∑ x ∈ S₁, c x * chi S x) ^ 2)
    (halg : ComputesWithQueries n (fun x => decide (x ∈ S₁)) T ε) :
    γ * (S₁.card : ℝ) ≤ ε * (2 ^ n : ℝ) := by
  obtain ⟨alg, hcomp⟩ := halg
  let lam : (Fin n → Bool) → ℝ := fun x => if x ∈ S₁ then -γ else 1 - γ
  have hlam : ∀ p ∈ V_T n T₀, 0 ≤ ∑ x : Fin n → Bool, lam x * (p x) ^ 2 := by
    intro p hp
    have hb := energy_bound_of_highDeg_lb S₁ hγ1 hQ hp
    have hsum : ∑ x : Fin n → Bool, lam x * (p x) ^ 2 =
        (1 - γ) * ∑ x : Fin n → Bool, (p x) ^ 2 - ∑ x ∈ S₁, (p x) ^ 2 := by
      have hdecomp : ∑ x : Fin n → Bool, lam x * (p x) ^ 2 =
          ∑ x ∈ S₁, (-γ) * (p x) ^ 2 + ∑ x ∈ S₁ᶜ, (1 - γ) * (p x) ^ 2 := by
        rw [← Finset.sum_add_sum_compl S₁]
        congr 1
        · exact Finset.sum_congr rfl fun x hx => by simp [lam, hx]
        · exact Finset.sum_congr rfl fun x hx => by
            simp only [Finset.mem_compl] at hx; simp [lam, hx]
      have htot : ∑ x : Fin n → Bool, (p x) ^ 2 =
          ∑ x ∈ S₁, (p x) ^ 2 + ∑ x ∈ S₁ᶜ, (p x) ^ 2 :=
        (Finset.sum_add_sum_compl S₁ _).symm
      rw [hdecomp, htot, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    linarith
  have hsos := sos_dual_acceptProb hT alg lam hlam
  -- Upper bound `∑ x, lam x * acceptProb alg x`
  have hup : ∑ x : Fin n → Bool, lam x * acceptProb alg x ≤
      (1 - γ) * ε * ((S₁ᶜ).card : ℝ) - γ * (1 - ε) * (S₁.card : ℝ) := by
    rw [← Finset.sum_add_sum_compl S₁]
    have h1 : ∑ x ∈ S₁, lam x * acceptProb alg x ≤ -(γ * (1 - ε) * (S₁.card : ℝ)) := by
      calc ∑ x ∈ S₁, lam x * acceptProb alg x
          = ∑ x ∈ S₁, (-γ) * acceptProb alg x :=
              Finset.sum_congr rfl fun x hx => by simp [lam, hx]
        _ ≤ ∑ x ∈ S₁, (-γ) * (1 - ε) := by
              apply Finset.sum_le_sum
              intro x hx
              have hx' := hcomp x
              simp only [decide_eq_true_eq, hx, ↓reduceIte] at hx'
              nlinarith
        _ = -(γ * (1 - ε) * (S₁.card : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ x ∈ S₁ᶜ, lam x * acceptProb alg x ≤ (1 - γ) * ε * ((S₁ᶜ).card : ℝ) := by
      calc ∑ x ∈ S₁ᶜ, lam x * acceptProb alg x
          = ∑ x ∈ S₁ᶜ, (1 - γ) * acceptProb alg x :=
              Finset.sum_congr rfl fun x hx => by
                simp only [Finset.mem_compl] at hx; simp [lam, hx]
        _ ≤ ∑ x ∈ S₁ᶜ, (1 - γ) * ε := by
              apply Finset.sum_le_sum
              intro x hx
              simp only [Finset.mem_compl] at hx
              have hx' := hcomp x
              simp only [decide_eq_true_eq, hx, ↓reduceIte] at hx'
              nlinarith
        _ = (1 - γ) * ε * ((S₁ᶜ).card : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hcard : (S₁.card : ℝ) + ((S₁ᶜ).card : ℝ) = (2 ^ n : ℝ) := by
    have hnat : S₁.card + S₁ᶜ.card = Fintype.card (Fin n → Bool) :=
      Finset.card_add_card_compl S₁
    have h2n : Fintype.card (Fin n → Bool) = 2 ^ n := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [h2n] at hnat
    exact_mod_cast hnat
  have hε_nn : 0 ≤ ε := hε0
  have hcomb : γ * (S₁.card : ℝ) ≤ ε * ((1 - γ) * ((S₁ᶜ).card : ℝ) + γ * (S₁.card : ℝ)) := by
    linarith
  have hle_2n : (1 - γ) * ((S₁ᶜ).card : ℝ) + γ * (S₁.card : ℝ) ≤ (2 ^ n : ℝ) := by
    have h1 : (1 - γ) * ((S₁ᶜ).card : ℝ) ≤ 1 * ((S₁ᶜ).card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : γ * (S₁.card : ℝ) ≤ 1 * (S₁.card : ℝ) :=
      mul_le_mul_of_nonneg_right hγ1 (Nat.cast_nonneg _)
    linarith
  calc γ * (S₁.card : ℝ)
      ≤ ε * ((1 - γ) * ((S₁ᶜ).card : ℝ) + γ * (S₁.card : ℝ)) := hcomb
    _ ≤ ε * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_left hle_2n hε_nn

/-! ## Section 4: Spielman–Srivastava Restricted Invertibility (for `L = I_d`) -/

section SpielmanSrivastava

variable {D X : Type*} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

private lemma vecMulVec_isHermitian (v : D → ℝ) : (Matrix.vecMulVec v v).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma sum_vecMulVec_isHermitian (S : Finset X) (v : X → D → ℝ) :
    (∑ x ∈ S, Matrix.vecMulVec (v x) (v x)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    star_trivial, mul_comm]

private lemma sum_vecMulVec_posSemidef (S : Finset X) (v : X → D → ℝ) :
    (∑ x ∈ S, Matrix.vecMulVec (v x) (v x)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨sum_vecMulVec_isHermitian S v, fun z => ?_⟩
  simp only [star_trivial, Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_nonneg
  intro x _
  have h : z ⬝ᵥ (Matrix.vecMulVec (v x) (v x)).mulVec z = (z ⬝ᵥ v x) ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h]; exact sq_nonneg _

private lemma eigU_mul_self {A : Matrix D D ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ * (hA.eigenvectorUnitary : Matrix D D ℝ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma eigU_self_mul {A : Matrix D D ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix D D ℝ) * (hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

private lemma eig_spectral {A : Matrix D D ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix D D ℝ) * Matrix.diagonal hA.eigenvalues *
        (hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ := by
  have h := hA.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_id,
    Matrix.star_eq_conjTranspose, Matrix.mul_assoc] at h
  simpa [Matrix.mul_assoc] using h

private lemma real_dotProduct_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (v z : ι → ℝ) :
    v ⬝ᵥ M.mulVec z = (Mᴴ.mulVec v) ⬝ᵥ z := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, star_trivial,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

/-- Trace of `M * (v vᵀ)` equals `v ⬝ᵥ M.mulVec v`. -/
private lemma trace_mul_vecMulVec (M : Matrix D D ℝ) (v : D → ℝ) :
    (M * Matrix.vecMulVec v v).trace = v ⬝ᵥ M.mulVec v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

/-- For a symmetric matrix `A`, `A - b I` has explicit spectral inverse when `ev j ≠ b` for all `j`. -/
private noncomputable def shiftInv {A : Matrix D D ℝ} (hA : A.IsHermitian) (b : ℝ) :
    Matrix D D ℝ :=
  let U := (hA.eigenvectorUnitary : Matrix D D ℝ)
  U * Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹) * Uᴴ

private lemma shiftInv_isHermitian {A : Matrix D D ℝ} (hA : A.IsHermitian) (b : ℝ) :
    (shiftInv hA b).IsHermitian := by
  simp only [shiftInv, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2

private lemma shiftInv_mul_self {A : Matrix D D ℝ} (hA : A.IsHermitian) {b : ℝ}
    (hb : ∀ j, hA.eigenvalues j ≠ b) :
    (A - b • (1 : Matrix D D ℝ)) * shiftInv hA b = 1 := by
  let U := (hA.eigenvectorUnitary : Matrix D D ℝ)
  have hU1 : Uᴴ * U = 1 := eigU_mul_self hA
  have hU2 : U * Uᴴ = 1 := eigU_self_mul hA
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := eig_spectral hA
  have hAb : A - b • (1 : Matrix D D ℝ) =
      U * Matrix.diagonal (fun j => hA.eigenvalues j - b) * Uᴴ := by
    conv_lhs => rw [hspec]
    have h1 : b • (1 : Matrix D D ℝ) = U * Matrix.diagonal (fun _ => b) * Uᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.smul_eq_diagonal_mul, Matrix.mul_smul, hU2]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hAb, shiftInv]
  calc (U * Matrix.diagonal (fun j => hA.eigenvalues j - b) * Uᴴ) *
        (U * Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹) * Uᴴ)
      = U * (Matrix.diagonal (fun j => hA.eigenvalues j - b) * (Uᴴ * U) *
          Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹)) * Uᴴ := by
            simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun j => hA.eigenvalues j - b) *
          Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹)) * Uᴴ := by
            rw [hU1, Matrix.mul_one]
    _ = U * 1 * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              simp [mul_inv_cancel₀ (sub_ne_zero.mpr (hb i))]
            · simp [hij]
    _ = 1 := by rw [Matrix.mul_one, hU2]

private lemma shiftInv_trace {A : Matrix D D ℝ} (hA : A.IsHermitian) (b : ℝ) :
    (shiftInv hA b).trace = ∑ j : D, (hA.eigenvalues j - b)⁻¹ := by
  let U := (hA.eigenvectorUnitary : Matrix D D ℝ)
  have hU1 : Uᴴ * U = 1 := eigU_mul_self hA
  simp only [shiftInv]
  rw [Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal]

private lemma shiftInv_sq_trace {A : Matrix D D ℝ} (hA : A.IsHermitian) (b : ℝ) :
    (shiftInv hA b * shiftInv hA b).trace = ∑ j : D, ((hA.eigenvalues j - b) ^ 2)⁻¹ := by
  let U := (hA.eigenvectorUnitary : Matrix D D ℝ)
  have hU1 : Uᴴ * U = 1 := eigU_mul_self hA
  have hsq : shiftInv hA b * shiftInv hA b =
      U * Matrix.diagonal (fun j => ((hA.eigenvalues j - b) ^ 2)⁻¹) * Uᴴ := by
    simp only [shiftInv]
    calc (U * Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹) * Uᴴ) *
          (U * Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹) * Uᴴ)
        = U * (Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹) * (Uᴴ * U) *
            Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹)) * Uᴴ := by
              simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹) *
            Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹)) * Uᴴ := by
              rw [hU1, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun j => ((hA.eigenvalues j - b) ^ 2)⁻¹) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp [sq]
              · simp [hij]
  rw [hsq, Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal]

private lemma shiftInv_quad_form {A : Matrix D D ℝ} (hA : A.IsHermitian) (b : ℝ) (v : D → ℝ) :
    v ⬝ᵥ (shiftInv hA b).mulVec v =
      ∑ j : D, (hA.eigenvalues j - b)⁻¹ * (((hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ.mulVec v) j) ^ 2 := by
  let U := (hA.eigenvectorUnitary : Matrix D D ℝ)
  let y := Uᴴ.mulVec v
  simp only [shiftInv]
  calc v ⬝ᵥ (U * Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹) * Uᴴ).mulVec v
      = v ⬝ᵥ U.mulVec ((Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹)).mulVec y) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = y ⬝ᵥ (Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹)).mulVec y :=
          real_dotProduct_mulVec U v _
    _ = ∑ j, (hA.eigenvalues j - b)⁻¹ * (y j) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          apply Finset.sum_congr rfl; intro j _; ring

private lemma shiftInv_sq_quad_form {A : Matrix D D ℝ} (hA : A.IsHermitian) (b : ℝ) (v : D → ℝ) :
    v ⬝ᵥ (shiftInv hA b * shiftInv hA b).mulVec v =
      ∑ j : D, ((hA.eigenvalues j - b) ^ 2)⁻¹ *
        (((hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ.mulVec v) j) ^ 2 := by
  let U := (hA.eigenvectorUnitary : Matrix D D ℝ)
  have hU1 : Uᴴ * U = 1 := eigU_mul_self hA
  have hsq : shiftInv hA b * shiftInv hA b =
      U * Matrix.diagonal (fun j => ((hA.eigenvalues j - b) ^ 2)⁻¹) * Uᴴ := by
    simp only [shiftInv]
    calc (U * Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹) * Uᴴ) *
          (U * Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹) * Uᴴ)
        = U * (Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹) * (Uᴴ * U) *
            Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹)) * Uᴴ := by
              simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹) *
            Matrix.diagonal (fun j => (hA.eigenvalues j - b)⁻¹)) * Uᴴ := by
              rw [hU1, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun j => ((hA.eigenvalues j - b) ^ 2)⁻¹) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp [sq]
              · simp [hij]
  rw [hsq]
  let y := Uᴴ.mulVec v
  calc v ⬝ᵥ (U * Matrix.diagonal (fun j => ((hA.eigenvalues j - b) ^ 2)⁻¹) * Uᴴ).mulVec v
      = v ⬝ᵥ U.mulVec ((Matrix.diagonal (fun j => ((hA.eigenvalues j - b) ^ 2)⁻¹)).mulVec y) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = y ⬝ᵥ (Matrix.diagonal (fun j => ((hA.eigenvalues j - b) ^ 2)⁻¹)).mulVec y :=
          real_dotProduct_mulVec U v _
    _ = ∑ j, ((hA.eigenvalues j - b) ^ 2)⁻¹ * (y j) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          apply Finset.sum_congr rfl; intro j _; ring

/-- Eigenvector columns of `hA.eigenvectorUnitary` are orthonormal and satisfy
`A.mulVec u_j = ev_j • u_j`. -/
private lemma hermitian_quad_form {A : Matrix D D ℝ} (hA : A.IsHermitian) (w : D → ℝ) :
    w ⬝ᵥ A.mulVec w =
      ∑ j : D, hA.eigenvalues j * (((hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ.mulVec w) j) ^ 2 := by
  let U := (hA.eigenvectorUnitary : Matrix D D ℝ)
  let y := Uᴴ.mulVec w
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := eig_spectral hA
  conv_lhs => rw [hspec]
  calc w ⬝ᵥ (U * Matrix.diagonal hA.eigenvalues * Uᴴ).mulVec w
      = w ⬝ᵥ U.mulVec ((Matrix.diagonal hA.eigenvalues).mulVec y) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = y ⬝ᵥ (Matrix.diagonal hA.eigenvalues).mulVec y :=
          real_dotProduct_mulVec U w _
    _ = ∑ j, hA.eigenvalues j * (y j) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          apply Finset.sum_congr rfl; intro j _; ring

private lemma unitary_norm_sq {A : Matrix D D ℝ} (hA : A.IsHermitian) (w : D → ℝ) :
    w ⬝ᵥ w = ∑ j : D, (((hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ.mulVec w) j) ^ 2 := by
  let U := (hA.eigenvectorUnitary : Matrix D D ℝ)
  have hU2 : U * Uᴴ = 1 := eigU_self_mul hA
  calc w ⬝ᵥ w = w ⬝ᵥ (U * Uᴴ).mulVec w := by rw [hU2, Matrix.one_mulVec]
    _ = (Uᴴ.mulVec w) ⬝ᵥ (Uᴴ.mulVec w) := by
          rw [← Matrix.mulVec_mulVec]; exact real_dotProduct_mulVec U w _
    _ = ∑ j, ((Uᴴ.mulVec w) j) ^ 2 := by
          simp only [dotProduct, sq]

/-- Spielman–Srivastava Lemma 3: rank-1 update preserves the spectral invariant and potential. -/
private lemma ss_rank1_step {S : Finset X} {v : X → D → ℝ} {x : X}
    {b b' : ℝ} (hb'_pos : 0 < b') (hb'_lt : b' < b)
    (hx_not_mem : x ∉ S)
    (hA : (∑ y ∈ S, Matrix.vecMulVec (v y) (v y)).IsHermitian)
    (hk_card : (Finset.univ.filter fun j : D => b < hA.eigenvalues j).card = S.card)
    (hev_dich : ∀ j : D, hA.eigenvalues j = 0 ∨ b < hA.eigenvalues j)
    (hneg : 1 + v x ⬝ᵥ (shiftInv hA b').mulVec (v x) < 0)
    (hpot : (v x ⬝ᵥ (shiftInv hA b' * shiftInv hA b').mulVec (v x)) /
              (-(1 + v x ⬝ᵥ (shiftInv hA b').mulVec (v x))) ≤
            (∑ j : D, (hA.eigenvalues j - b)⁻¹) - (∑ j : D, (hA.eigenvalues j - b')⁻¹)) :
    let A' := ∑ y ∈ insert x S, Matrix.vecMulVec (v y) (v y)
    let hA' := sum_vecMulVec_isHermitian (insert x S) v
    (Finset.univ.filter fun j : D => b' < hA'.eigenvalues j).card = (insert x S).card ∧
    (∀ j : D, hA'.eigenvalues j = 0 ∨ b' < hA'.eigenvalues j) ∧
    (∑ j : D, (hA'.eigenvalues j - b')⁻¹) ≤ ∑ j : D, (hA.eigenvalues j - b)⁻¹ := by
  intro A' hA'
  set A := ∑ y ∈ S, Matrix.vecMulVec (v y) (v y)
  have hA'_eq : A' = A + Matrix.vecMulVec (v x) (v x) := by
    simp [A', A, Finset.sum_insert hx_not_mem, add_comm]
  have hb'_ne : ∀ j : D, hA.eigenvalues j ≠ b' := by
    intro j
    rcases hev_dich j with h0 | hgt <;> linarith
  -- Step 1: Show `|(ev' > b')| ≥ S.card + 1` via a `(S.card + 1)`-dimensional positive subspace `W`
  let U := (hA.eigenvectorUnitary : Matrix D D ℝ)
  let U' := (hA'.eigenvectorUnitary : Matrix D D ℝ)
  let posIdx : Finset D := Finset.univ.filter fun j : D => b < hA.eigenvalues j
  let u_col : D → (D → ℝ) := fun j => fun i => U i j
  let w₀ : D → ℝ := (shiftInv hA b').mulVec (v x)
  let Vpos : Submodule ℝ (D → ℝ) := Submodule.span ℝ (u_col '' (posIdx : Set D))
  let W : Submodule ℝ (D → ℝ) := Vpos ⊔ Submodule.span ℝ {w₀}
  let Vneg' : Submodule ℝ (D → ℝ) :=
    Submodule.span ℝ ((fun j i => U' i j) '' (Finset.univ.filter fun j : D => hA'.eigenvalues j ≤ b' : Set D))
  -- Orthonormality of `u_col`: `Uᴴ.mulVec (u_col j) = Pi.single j 1`
  have hU_col : ∀ j : D, Uᴴ.mulVec (u_col j) = Pi.single j 1 := by
    intro j
    have hU1 : Uᴴ * U = 1 := eigU_mul_self hA
    ext k
    have := congrFun (congrFun hU1 k) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, u_col, Matrix.one_apply,
      Pi.single_apply, eq_comm] using this
  have hU'_col : ∀ j : D, U'ᴴ.mulVec (fun i => U' i j) = Pi.single j 1 := by
    intro j
    have hU1 : U'ᴴ * U' = 1 := eigU_mul_self hA'
    ext k
    have := congrFun (congrFun hU1 k) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Pi.single_apply, eq_comm] using this
  -- Every `u ∈ Vpos` has `(Uᴴ.mulVec u) j = 0` for `j ∉ posIdx`
  have hVpos_supp : ∀ u ∈ Vpos, ∀ j : D, j ∉ posIdx → (Uᴴ.mulVec u) j = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, hk, rfl⟩ j hj
      rw [hU_col k, Pi.single_apply]
      have hne : j ≠ k := fun h => hj (h ▸ hk)
      simp [hne]
    · intro j _; simp
    · intro a b _ _ ha hb j hj
      rw [Matrix.mulVec_add, Pi.add_apply, ha j hj, hb j hj, add_zero]
    · intro c a _ ha j hj
      rw [Matrix.mulVec_smul, Pi.smul_apply, ha j hj, smul_zero]
  -- `w₀ ∉ Vpos` because `v x` has a nonzero `0`-eigenspace component
  have hw0_not_mem : w₀ ∉ Vpos := by
    intro hw0
    have h0 : ∀ j : D, j ∉ posIdx → (Uᴴ.mulVec w₀) j = 0 := hVpos_supp w₀ hw0
    -- Compute `Uᴴ.mulVec w₀`
    have hUw0 : ∀ j : D, (Uᴴ.mulVec w₀) j = (hA.eigenvalues j - b')⁻¹ * (Uᴴ.mulVec (v x)) j := by
      intro j
      have hU1 : Uᴴ * U = 1 := eigU_mul_self hA
      simp only [w₀, shiftInv, Matrix.mulVec_mulVec]
      have : Uᴴ * (U * Matrix.diagonal (fun k => (hA.eigenvalues k - b')⁻¹) * Uᴴ) =
          Matrix.diagonal (fun k => (hA.eigenvalues k - b')⁻¹) * Uᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
      rw [this, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    have hquad_nn : 0 ≤ v x ⬝ᵥ (shiftInv hA b').mulVec (v x) := by
      rw [shiftInv_quad_form]
      apply Finset.sum_nonneg
      intro j _
      by_cases hj : j ∈ posIdx
      · simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have : 0 < hA.eigenvalues j - b' := by linarith
        positivity
      · have hj0 := h0 j hj
        rw [hUw0 j] at hj0
        have hne : (hA.eigenvalues j - b')⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (hb'_ne j))
        have hv0 : ((hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ.mulVec (v x)) j = 0 :=
          (mul_eq_zero.mp hj0).resolve_left hne
        rw [hv0]; simp
    linarith
  -- Dimension of `Vpos` is `posIdx.card = S.card`
  have hli_U : LinearIndependent ℝ u_col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h0 := congrFun (congrArg Uᴴ.mulVec hg) j
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hU_col, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec_zero, Pi.zero_apply] at h0
    exact h0
  have hdim_Vpos : Module.finrank ℝ Vpos = S.card := by
    have hli_sub : LinearIndependent ℝ (fun j : posIdx => u_col j.1) :=
      hli_U.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun j : posIdx => u_col j.1) = u_col '' (posIdx : Set D) := by
      ext z; simp
    have hV : Vpos = Submodule.span ℝ (Set.range fun j : posIdx => u_col j.1) := by
      simp [Vpos, hrange]
    rw [hV, finrank_span_eq_card hli_sub, Fintype.card_coe, hk_card]
  have hdim_W : Module.finrank ℝ W = S.card + 1 := by
    have hdisj : Disjoint Vpos (Submodule.span ℝ {w₀}) := by
      rw [Submodule.disjoint_span_singleton]
      intro h
      exact (hw0_not_mem h).elim
    have hw0_ne : w₀ ≠ 0 := fun h => hw0_not_mem (h ▸ Submodule.zero_mem Vpos)
    have hdim_s : Module.finrank ℝ (Submodule.span ℝ {w₀}) = 1 :=
      finrank_span_singleton hw0_ne
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq Vpos (Submodule.span ℝ {w₀})
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hdim_Vpos, hdim_s] at hadd
    exact hadd
  -- On `W`, `w ⬝ᵥ (A' - b' I) w > 0` for all `w ≠ 0`
  have hW_pos : ∀ w ∈ W, w ≠ 0 → 0 < w ⬝ᵥ (A' - b' • (1 : Matrix D D ℝ)).mulVec w := by
    intro w hw hw_ne
    rw [Submodule.mem_sup] at hw
    obtain ⟨u, hu, z, hz, rfl⟩ := hw
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨t, rfl⟩ := hz
    set q := v x ⬝ᵥ w₀
    set s := u ⬝ᵥ v x
    have hq_lt : q < -1 := by linarith
    have hMw0 : (A - b' • (1 : Matrix D D ℝ)).mulVec w₀ = v x := by
      simp only [w₀, Matrix.mulVec_mulVec, shiftInv_mul_self hA hb'_ne, Matrix.one_mulVec]
    have hAb_sym : (A - b' • (1 : Matrix D D ℝ)).IsHermitian := by
      ext i j
      have hij : A j i = A i j := by
        have := congrFun (congrFun hA.eq i) j
        simpa [Matrix.conjTranspose_apply] using this
      simp [Matrix.conjTranspose_apply, Matrix.one_apply, hij, eq_comm]
    have hu_w0 : u ⬝ᵥ (A - b' • (1 : Matrix D D ℝ)).mulVec w₀ = s := by rw [hMw0]
    have hw0_u : w₀ ⬝ᵥ (A - b' • (1 : Matrix D D ℝ)).mulVec u = s := by
      rw [Matrix.dotProduct_mulVec]
      have : (A - b' • (1 : Matrix D D ℝ))ᵀ = A - b' • (1 : Matrix D D ℝ) := by
        simpa [Matrix.IsHermitian] using hAb_sym
      have h1 : w₀ ᵥ* (A - b' • (1 : Matrix D D ℝ)) = (A - b' • (1 : Matrix D D ℝ)).mulVec w₀ := by
        rw [← Matrix.mulVec_transpose, this]
      rw [h1, hMw0, dotProduct_comm]
    have hquad_expand :
        (u + t • w₀) ⬝ᵥ (A' - b' • (1 : Matrix D D ℝ)).mulVec (u + t • w₀) =
          u ⬝ᵥ (A - b' • (1 : Matrix D D ℝ)).mulVec u +
          (-1 / q) * s ^ 2 + q * (1 + q) * (t + s / q) ^ 2 := by
      have hA'b : A' - b' • (1 : Matrix D D ℝ) =
          (A - b' • (1 : Matrix D D ℝ)) + Matrix.vecMulVec (v x) (v x) := by
        rw [hA'_eq]; abel
      rw [hA'b, Matrix.add_mulVec, dotProduct_add]
      have hvv : (u + t • w₀) ⬝ᵥ (Matrix.vecMulVec (v x) (v x)).mulVec (u + t • w₀) =
          (s + t * q) ^ 2 := by
        have h1 : ∀ z : D → ℝ,
            z ⬝ᵥ (Matrix.vecMulVec (v x) (v x)).mulVec z = (z ⬝ᵥ v x) ^ 2 := by
          intro z
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, sq,
            Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _; ring
        rw [h1, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm w₀ (v x)]
      have hlin : (u + t • w₀) ⬝ᵥ (A - b' • (1 : Matrix D D ℝ)).mulVec (u + t • w₀) =
          u ⬝ᵥ (A - b' • (1 : Matrix D D ℝ)).mulVec u + 2 * t * s + t ^ 2 * q := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, hu_w0, hw0_u, hMw0,
          dotProduct_comm w₀ (v x)]
        ring
      rw [hlin, hvv]
      have hq_ne : q ≠ 0 := by linarith
      field_simp [hq_ne]
      ring
    rw [hquad_expand]
    have hu_nn : 0 ≤ u ⬝ᵥ (A - b' • (1 : Matrix D D ℝ)).mulVec u := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hermitian_quad_form hA, unitary_norm_sq hA,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_nonneg
      intro j _
      by_cases hj : j ∈ posIdx
      · simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have : 0 ≤ (hA.eigenvalues j - b') * ((Uᴴ.mulVec u) j) ^ 2 := by
          have : 0 < hA.eigenvalues j - b' := by linarith
          positivity
        linarith
      · rw [hVpos_supp u hu j hj]; simp
    have hq1_pos : 0 < q * (1 + q) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have hterm2 : 0 ≤ (-1 / q) * s ^ 2 := by
      have : 0 < -1 / q := div_pos_of_neg_of_neg (by norm_num) (by linarith)
      positivity
    have hterm3 : 0 ≤ q * (1 + q) * (t + s / q) ^ 2 := by positivity
    by_contra hle
    push Not at hle
    have hu_zero : u ⬝ᵥ (A - b' • (1 : Matrix D D ℝ)).mulVec u = 0 := by linarith
    have ht_zero : q * (1 + q) * (t + s / q) ^ 2 = 0 := by linarith
    have hu_eq0 : u = 0 := by
      have hsum0 : ∑ j : D, (hA.eigenvalues j - b') * ((Uᴴ.mulVec u) j) ^ 2 = 0 := by
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, hermitian_quad_form hA, unitary_norm_sq hA,
          Finset.mul_sum, ← Finset.sum_sub_distrib] at hu_zero
        convert hu_zero using 2 with j
        ring
      have hall : ∀ j : D, (Uᴴ.mulVec u) j = 0 := by
        intro j
        by_cases hj : j ∈ posIdx
        · have hterm_nn : ∀ k ∈ (Finset.univ : Finset D),
              0 ≤ (hA.eigenvalues k - b') * ((Uᴴ.mulVec u) k) ^ 2 := by
            intro k _
            by_cases hk : k ∈ posIdx
            · simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              have : 0 < hA.eigenvalues k - b' := by linarith
              positivity
            · rw [hVpos_supp u hu k hk]; simp
          have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 j (Finset.mem_univ j)
          simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hpos : 0 < hA.eigenvalues j - b' := by linarith
          have hsq0 : ((Uᴴ.mulVec u) j) ^ 2 = 0 := (mul_eq_zero.mp hj0).resolve_left (ne_of_gt hpos)
          exact sq_eq_zero_iff.mp hsq0
        · exact hVpos_supp u hu j hj
      have hU2 : U * Uᴴ = 1 := eigU_self_mul hA
      calc u = (U * Uᴴ).mulVec u := by rw [hU2, Matrix.one_mulVec]
        _ = U.mulVec (Uᴴ.mulVec u) := by rw [← Matrix.mulVec_mulVec]
        _ = U.mulVec 0 := by congr 1; ext j; exact hall j
        _ = 0 := Matrix.mulVec_zero U
    have hs0 : s = 0 := by simp [s, hu_eq0]
    have ht0 : t = 0 := by
      have hsq0 : (t + s / q) ^ 2 = 0 := (mul_eq_zero.mp ht_zero).resolve_left (ne_of_gt hq1_pos)
      have := sq_eq_zero_iff.mp hsq0
      simpa [hs0] using this
    exact hw_ne (by simp [hu_eq0, ht0])
  -- On `Vneg'`, `w ⬝ᵥ (A' - b' I) w ≤ 0`
  have hVneg'_le : ∀ w ∈ Vneg', w ⬝ᵥ (A' - b' • (1 : Matrix D D ℝ)).mulVec w ≤ 0 := by
    intro w hw
    have hsupp : ∀ j : D, b' < hA'.eigenvalues j → (U'ᴴ.mulVec w) j = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨k, hk, rfl⟩ j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [hU'_col k, Pi.single_apply]
        have hne : j ≠ k := fun h => by subst h; linarith
        simp [hne]
      · intro j _; simp
      · intro a b _ _ ha hb j hj
        rw [Matrix.mulVec_add, Pi.add_apply, ha j hj, hb j hj, add_zero]
      · intro c a _ ha j hj
        rw [Matrix.mulVec_smul, Pi.smul_apply, ha j hj, smul_zero]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hermitian_quad_form hA', unitary_norm_sq hA',
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : b' < hA'.eigenvalues j
    · rw [hsupp j hj]; simp
    · push Not at hj
      have : (hA'.eigenvalues j - b') * ((U'ᴴ.mulVec w) j) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      linarith
  -- Disjointness `W ⊓ Vneg' = ⊥` gives `S.card + 1 ≤ |(ev' > b')|`
  have hdisj' : Disjoint W Vneg' := by
    rw [Submodule.disjoint_def]
    intro w hw1 hw2
    by_contra hne
    linarith [hW_pos w hw1 hne, hVneg'_le w hw2]
  have hli_U' : LinearIndependent ℝ (fun j i => U' i j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h0 := congrFun (congrArg U'ᴴ.mulVec hg) j
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hU'_col, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec_zero, Pi.zero_apply] at h0
    exact h0
  let negIdx' : Finset D := Finset.univ.filter fun j : D => hA'.eigenvalues j ≤ b'
  let posIdx' : Finset D := Finset.univ.filter fun j : D => b' < hA'.eigenvalues j
  have hdim_Vneg' : Module.finrank ℝ Vneg' = negIdx'.card := by
    have hli_sub : LinearIndependent ℝ (fun j : negIdx' => (fun i => U' i j.1)) :=
      hli_U'.comp Subtype.val Subtype.val_injective
    have hrange : Set.range (fun j : negIdx' => (fun i => U' i j.1)) =
        (fun j i => U' i j) '' (negIdx' : Set D) := by ext z; simp
    have hV : Vneg' = Submodule.span ℝ (Set.range fun j : negIdx' => (fun i => U' i j.1)) := by
      simp [Vneg', negIdx', hrange]
    rw [hV, finrank_span_eq_card hli_sub, Fintype.card_coe]
  have hcard_ge : (insert x S).card ≤ posIdx'.card := by
    have hsum_le : Module.finrank ℝ W + Module.finrank ℝ Vneg' ≤ Module.finrank ℝ (D → ℝ) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq W Vneg'
      rw [disjoint_iff.mp hdisj', finrank_bot, add_zero] at h
      rw [← h]
      exact Submodule.finrank_le _
    rw [hdim_W, hdim_Vneg', Module.finrank_pi] at hsum_le
    have hpart : posIdx'.card + negIdx'.card = Fintype.card D := by
      have hu : posIdx' ∪ negIdx' = Finset.univ := by
        ext j; simp only [posIdx', negIdx', Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]; exact lt_or_ge b' _
      have hd : Disjoint posIdx' negIdx' := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [posIdx', negIdx', Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        linarith
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
    rw [Finset.card_insert_of_notMem hx_not_mem]
    omega
  -- Step 2: Upper bound `|(ev' > 0)| ≤ (insert x S).card` because every positive eigenvector lies in `span{v_y : y ∈ insert x S}`
  let nzIdx' : Finset D := Finset.univ.filter fun j : D => 0 < hA'.eigenvalues j
  have hcard_le : nzIdx'.card ≤ (insert x S).card := by
    let Vspan : Submodule ℝ (D → ℝ) := Submodule.span ℝ (v '' (insert x S : Set X))
    let Vnz' : Submodule ℝ (D → ℝ) :=
      Submodule.span ℝ ((fun j i => U' i j) '' (nzIdx' : Set D))
    have hsub : Vnz' ≤ Vspan := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      simp only [Finset.mem_coe, nzIdx', Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have heig : A'.mulVec (fun i => U' i j) = hA'.eigenvalues j • (fun i => U' i j) := by
        have hspec : A' = U' * Matrix.diagonal hA'.eigenvalues * U'ᴴ := eig_spectral hA'
        conv_lhs => rw [hspec]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU'_col j]
        ext i
        simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_comm]
      have hcol : (fun i => U' i j) =
          (hA'.eigenvalues j)⁻¹ • A'.mulVec (fun i => U' i j) := by
        rw [heig, inv_smul_smul₀ (ne_of_gt hj)]
      dsimp only
      rw [hcol]
      apply Submodule.smul_mem
      have hmul : A'.mulVec (fun i => U' i j) =
          ∑ y ∈ insert x S, (v y ⬝ᵥ (fun i => U' i j)) • v y := by
        simp only [A', Matrix.sum_mulVec]
        apply Finset.sum_congr rfl
        intro y _
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hmul]
      exact Submodule.sum_mem _ fun y hy =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, by simpa using hy, rfl⟩)
    have hdim_Vnz' : Module.finrank ℝ Vnz' = nzIdx'.card := by
      have hli_sub : LinearIndependent ℝ (fun j : nzIdx' => (fun i => U' i j.1)) :=
        hli_U'.comp Subtype.val Subtype.val_injective
      have hrange : Set.range (fun j : nzIdx' => (fun i => U' i j.1)) =
          (fun j i => U' i j) '' (nzIdx' : Set D) := by ext z; simp
      have hV : Vnz' = Submodule.span ℝ (Set.range fun j : nzIdx' => (fun i => U' i j.1)) := by
        simp [Vnz', nzIdx', hrange]
      rw [hV, finrank_span_eq_card hli_sub, Fintype.card_coe]
    have hdim_Vspan : Module.finrank ℝ Vspan ≤ (insert x S).card := by
      let S' : Finset X := insert x S
      have hV : Vspan = Submodule.span ℝ (S'.image v : Set (D → ℝ)) := by
        simp [Vspan, S', Finset.coe_image]
      rw [hV]
      calc Module.finrank ℝ (Submodule.span ℝ (S'.image v : Set (D → ℝ)))
          ≤ (Set.toFinset (S'.image v : Set (D → ℝ))).card := finrank_span_le_card _
        _ = (S'.image v).card := by simp
        _ ≤ S'.card := Finset.card_image_le
    calc nzIdx'.card = Module.finrank ℝ Vnz' := hdim_Vnz'.symm
      _ ≤ Module.finrank ℝ Vspan := Submodule.finrank_mono hsub
      _ ≤ (insert x S).card := hdim_Vspan
  -- Combine `posIdx' ⊆ nzIdx'` with `card(insert x S) ≤ card(posIdx') ≤ card(nzIdx') ≤ card(insert x S)`
  have hpos_sub_nz : posIdx' ⊆ nzIdx' := by
    intro j hj
    simp only [posIdx', nzIdx', Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    linarith
  have hpos_eq_nz : posIdx' = nzIdx' :=
    Finset.eq_of_subset_of_card_le hpos_sub_nz (le_trans hcard_le hcard_ge)
  have hcard_eq : posIdx'.card = (insert x S).card :=
    le_antisymm (hpos_eq_nz ▸ hcard_le) hcard_ge
  have hev'_dich : ∀ j : D, hA'.eigenvalues j = 0 ∨ b' < hA'.eigenvalues j := by
    intro j
    have hnn : 0 ≤ hA'.eigenvalues j :=
      (sum_vecMulVec_posSemidef (insert x S) v).eigenvalues_nonneg j
    by_cases h0 : hA'.eigenvalues j = 0
    · exact Or.inl h0
    · right
      have hj_nz : j ∈ nzIdx' := by
        simp only [nzIdx', Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_ne hnn (Ne.symm h0)
      rw [← hpos_eq_nz] at hj_nz
      simpa [posIdx'] using hj_nz
  -- Step 3: Sherman–Morrison formula for `(A' - b' I)⁻¹` and potential bound
  have hb'_ne' : ∀ j : D, hA'.eigenvalues j ≠ b' := by
    intro j
    rcases hev'_dich j with h0 | hgt <;> linarith
  set α := 1 + v x ⬝ᵥ w₀
  have hα_ne : α ≠ 0 := ne_of_lt hneg
  let M₁ := shiftInv hA b'
  let smInv : Matrix D D ℝ := M₁ - α⁻¹ • Matrix.vecMulVec w₀ w₀
  have hsm_right : (A' - b' • (1 : Matrix D D ℝ)) * smInv = 1 := by
    have hA'b : A' - b' • (1 : Matrix D D ℝ) =
        (A - b' • (1 : Matrix D D ℝ)) + Matrix.vecMulVec (v x) (v x) := by
      rw [hA'_eq]; abel
    have hM1 : (A - b' • (1 : Matrix D D ℝ)) * M₁ = 1 := shiftInv_mul_self hA hb'_ne
    have hM1_w0 : (A - b' • (1 : Matrix D D ℝ)) * Matrix.vecMulVec w₀ w₀ =
        Matrix.vecMulVec (v x) w₀ := by
      ext i j
      have hMw0 : (A - b' • (1 : Matrix D D ℝ)).mulVec w₀ = v x := by
        simp only [w₀, Matrix.mulVec_mulVec]
        rw [show shiftInv hA b' = M₁ from rfl, hM1, Matrix.one_mulVec]
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      calc ∑ k, (A - b' • (1 : Matrix D D ℝ)) i k * (w₀ k * w₀ j)
          = (∑ k, (A - b' • (1 : Matrix D D ℝ)) i k * w₀ k) * w₀ j := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
        _ = ((A - b' • (1 : Matrix D D ℝ)).mulVec w₀ i) * w₀ j := rfl
        _ = v x i * w₀ j := by rw [hMw0]
    have hvv_M1 : Matrix.vecMulVec (v x) (v x) * M₁ = Matrix.vecMulVec (v x) w₀ := by
      ext i j
      have hM1_sym : M₁ᵀ = M₁ := by simpa [Matrix.IsHermitian] using shiftInv_isHermitian hA b'
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      calc ∑ k, v x i * v x k * M₁ k j
          = v x i * ∑ k, M₁ j k * v x k := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
              have : M₁ k j = M₁ j k := by simpa [Matrix.transpose_apply] using congrFun (congrFun hM1_sym j) k
              rw [this]; ring
        _ = v x i * w₀ j := rfl
    have hvv_w0 : Matrix.vecMulVec (v x) (v x) * Matrix.vecMulVec w₀ w₀ =
        (v x ⬝ᵥ w₀) • Matrix.vecMulVec (v x) w₀ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        dotProduct]
      calc ∑ k, v x i * v x k * (w₀ k * w₀ j)
          = ∑ k, v x k * w₀ k * (v x i * w₀ j) := by
              apply Finset.sum_congr rfl; intro k _; ring
        _ = (∑ k, v x k * w₀ k) * (v x i * w₀ j) := (Finset.sum_mul _ _ _).symm
        _ = (∑ k, v x k * w₀ k) * (v x i * w₀ j) := rfl
    dsimp only [smInv]
    rw [hA'b, Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul,
      Matrix.mul_smul, hM1, hvv_M1, hM1_w0, hvv_w0]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    have hcancel : (1 : ℝ) - α⁻¹ - α⁻¹ * (v x ⬝ᵥ w₀) = 0 := by
      have : 1 + v x ⬝ᵥ w₀ = α := rfl
      field_simp [hα_ne]; linarith
    have hzero : v x i * w₀ j - (α⁻¹ * (v x i * w₀ j) + α⁻¹ * ((v x ⬝ᵥ w₀) * (v x i * w₀ j))) =
        (1 - α⁻¹ - α⁻¹ * (v x ⬝ᵥ w₀)) * (v x i * w₀ j) := by ring
    rw [hcancel, zero_mul] at hzero
    linarith
  have hsm_eq : shiftInv hA' b' = smInv := by
    have h1 := shiftInv_mul_self hA' hb'_ne'
    have hleft : shiftInv hA' b' * (A' - b' • (1 : Matrix D D ℝ)) = 1 :=
      mul_eq_one_comm.mp h1
    calc shiftInv hA' b' = shiftInv hA' b' * 1 := (Matrix.mul_one _).symm
      _ = shiftInv hA' b' * ((A' - b' • (1 : Matrix D D ℝ)) * smInv) := by rw [hsm_right]
      _ = (shiftInv hA' b' * (A' - b' • (1 : Matrix D D ℝ))) * smInv := (Matrix.mul_assoc _ _ _).symm
      _ = smInv := by rw [hleft, Matrix.one_mul]
  have htr_w0 : (Matrix.vecMulVec w₀ w₀).trace = v x ⬝ᵥ (M₁ * M₁).mulVec (v x) := by
    have hM1_H : M₁ᴴ = M₁ := shiftInv_isHermitian hA b'
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply]
    change w₀ ⬝ᵥ w₀ = v x ⬝ᵥ (M₁ * M₁).mulVec (v x)
    rw [← Matrix.mulVec_mulVec, real_dotProduct_mulVec, hM1_H, dotProduct_comm]
  have htr : ∑ j : D, (hA'.eigenvalues j - b')⁻¹ =
      (∑ j : D, (hA.eigenvalues j - b')⁻¹) +
        (v x ⬝ᵥ (M₁ * M₁).mulVec (v x)) / (-α) := by
    rw [← shiftInv_trace hA' b', hsm_eq]
    dsimp only [smInv]
    rw [Matrix.trace_sub, Matrix.trace_smul,
      shiftInv_trace hA b', htr_w0, smul_eq_mul]
    field_simp [hα_ne]
    ring
  refine ⟨hcard_eq, hev'_dich, ?_⟩
  linarith

/-- Spielman–Srivastava restricted invertibility specialized to `L = I_d`:
if `∑_{x : X} v_x v_xᵀ = I_d` and `d = |D|`, `m = |X| > 0`, `r = d / 4`, then there exists
`S₁ ⊆ X` of cardinality `r` such that `∑_{x ∈ S₁} v_x v_xᵀ` has `r` nonzero eigenvalues
all `≥ d / (4 m)`. -/
lemma spielman_srivastava_parseval
    (v : X → D → ℝ)
    (hParseval : ∑ x : X, Matrix.vecMulVec (v x) (v x) = 1)
    (hm : 0 < Fintype.card X) (hd : 4 ≤ Fintype.card D) :
    ∃ S₁ : Finset X, S₁.card = Fintype.card D / 4 ∧
      ∀ c : X → ℝ, (∀ x, x ∉ S₁ → c x = 0) →
        ((Fintype.card D : ℝ) / (4 * (Fintype.card X : ℝ))) * ∑ x ∈ S₁, (c x) ^ 2 ≤
          ∑ j : D, (∑ x ∈ S₁, c x * v x j) ^ 2 := by
  set d := Fintype.card D
  set m := Fintype.card X
  set r := d / 4
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set η : ℝ := 1 / (m : ℝ)
  set b₀ : ℝ := (d : ℝ) / (2 * (m : ℝ))
  have hη_pos : 0 < η := by positivity
  -- Inductive construction of `S` of size `k ≤ r`
  have hind : ∀ k : ℕ, k ≤ r →
      ∃ S : Finset X, S.card = k ∧
        let hA := sum_vecMulVec_isHermitian S v
        let b := b₀ - (k : ℝ) * η
        (Finset.univ.filter fun j : D => b < hA.eigenvalues j).card = k ∧
        (∀ j : D, hA.eigenvalues j = 0 ∨ b < hA.eigenvalues j) ∧
        (∑ j : D, (hA.eigenvalues j - b)⁻¹) ≤ -((m : ℝ) + 1 / η) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, Finset.card_empty, ?_⟩
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      have hA0 : (∑ y ∈ (∅ : Finset X), Matrix.vecMulVec (v y) (v y)) = 0 := Finset.sum_empty
      have hev0 : ∀ j : D, (sum_vecMulVec_isHermitian ∅ v).eigenvalues j = 0 := by
        intro j
        have hspec := (sum_vecMulVec_isHermitian ∅ v).spectral_theorem
        -- `A = 0` so all eigenvalues are 0
        have hq := hermitian_quad_form (sum_vecMulVec_isHermitian ∅ v)
          (fun i => (sum_vecMulVec_isHermitian ∅ v).eigenvectorUnitary i j)
        have hU1 : ((sum_vecMulVec_isHermitian ∅ v).eigenvectorUnitary : Matrix D D ℝ)ᴴ *
            ((sum_vecMulVec_isHermitian ∅ v).eigenvectorUnitary : Matrix D D ℝ) = 1 :=
          eigU_mul_self (sum_vecMulVec_isHermitian ∅ v)
        have hcol : ((sum_vecMulVec_isHermitian ∅ v).eigenvectorUnitary : Matrix D D ℝ)ᴴ.mulVec
            (fun i => (sum_vecMulVec_isHermitian ∅ v).eigenvectorUnitary i j) = Pi.single j 1 := by
          ext l
          have := congrFun (congrFun hU1 l) j
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
            Pi.single_apply, eq_comm] using this
        rw [hcol] at hq
        simp only [hA0, Matrix.zero_mulVec, dotProduct_zero, Pi.single_apply, ite_pow, one_pow,
          zero_pow (by norm_num : 2 ≠ 0), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at hq
        exact hq.symm
      have hb0_pos : 0 < b₀ := by positivity
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; rw [hev0 j]; linarith
      · intro j; left; exact hev0 j
      · simp_rw [hev0, zero_sub, inv_neg]
        simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcalc : -((d : ℝ) * b₀⁻¹) = -((m : ℝ) + 1 / η) := by
          simp only [b₀, η]; field_simp [ne_of_gt hm_pos, ne_of_gt hd_pos]; ring
        linarith
    | succ k ih =>
      intro hk_le
      obtain ⟨S, hS_card, hk_ev_card, hev_dich, hpot_k⟩ := ih (Nat.le_of_succ_le hk_le)
      set A := ∑ y ∈ S, Matrix.vecMulVec (v y) (v y)
      set hA := sum_vecMulVec_isHermitian S v
      set b := b₀ - (k : ℝ) * η
      set b' := b₀ - ((k + 1 : ℕ) : ℝ) * η
      have hb'_eq : b' = b - η := by simp only [b, b', Nat.cast_add, Nat.cast_one]; ring
      have hb'_pos : 0 < b' := by
        have hkr : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) / 4 := by
          have : k + 1 ≤ d / 4 := hk_le
          have h4 : 4 * (d / 4) ≤ d := Nat.mul_div_le d 4
          have h4' : (4 * (k + 1) : ℕ) ≤ d := by omega
          have h4r : (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h4'
          linarith
        simp only [b', b₀, η]
        have : (d : ℝ) / (2 * (m : ℝ)) - ((k + 1 : ℕ) : ℝ) * (1 / (m : ℝ)) ≥
            (d : ℝ) / (4 * (m : ℝ)) := by
          have := div_le_div_of_nonneg_right hkr (le_of_lt hm_pos)
          ring_nf at this ⊢; linarith
        have : (0 : ℝ) < (d : ℝ) / (4 * (m : ℝ)) := by positivity
        linarith
      have hb'_lt : b' < b := by linarith
      set Φb := ∑ j : D, (hA.eigenvalues j - b)⁻¹
      set Φb' := ∑ j : D, (hA.eigenvalues j - b')⁻¹
      set Δ := Φb - Φb'
      -- Split `D` into `posIdx` (`ev > b`) and `zeroIdx` (`ev = 0`)
      let posIdx : Finset D := Finset.univ.filter fun j : D => b < hA.eigenvalues j
      let zeroIdx : Finset D := Finset.univ.filter fun j : D => hA.eigenvalues j = 0
      have hu : posIdx ∪ zeroIdx = Finset.univ := by
        ext j; simp only [posIdx, zeroIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rcases hev_dich j with h0 | hgt
        · exact Or.inr h0
        · exact Or.inl hgt
      have hdisj : Disjoint posIdx zeroIdx := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [posIdx, zeroIdx, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        linarith
      have hzero_card : zeroIdx.card = d - k := by
        have htot : posIdx.card + zeroIdx.card = d := by
          rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ]
        have hpos_card : posIdx.card = k := hk_ev_card
        omega
      -- Compute `Δ = Δ_+ + Δ_0` and prove `Tr((A - b' I)⁻²) ≤ Δ * (-m - Φb')`
      set Δpos := ∑ j ∈ posIdx, ((hA.eigenvalues j - b)⁻¹ - (hA.eigenvalues j - b')⁻¹)
      set Δzero := ∑ j ∈ zeroIdx, ((hA.eigenvalues j - b)⁻¹ - (hA.eigenvalues j - b')⁻¹)
      have hΔ_split : Δ = Δpos + Δzero := by
        simp only [Δ, Φb, Φb', ← Finset.sum_sub_distrib, Δpos, Δzero]
        rw [← Finset.sum_union hdisj, hu]
      have hΔpos_nn : 0 ≤ Δpos := by
        apply Finset.sum_nonneg
        intro j hj
        simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have h1 : 0 < hA.eigenvalues j - b := by linarith
        have h2 : hA.eigenvalues j - b ≤ hA.eigenvalues j - b' := by linarith
        have := inv_anti₀ h1 h2
        linarith
      have hΔzero_eq : Δzero = ((d - k : ℕ) : ℝ) * η / (b * b') := by
        have hterm : ∀ j ∈ zeroIdx,
            (hA.eigenvalues j - b)⁻¹ - (hA.eigenvalues j - b')⁻¹ = η / (b * b') := by
          intro j hj
          simp only [zeroIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [hj, zero_sub, zero_sub]
          have hb_ne : b ≠ 0 := ne_of_gt (lt_trans hb'_pos hb'_lt)
          have hb'_ne : b' ≠ 0 := ne_of_gt hb'_pos
          field_simp [hb_ne, hb'_ne]
          linarith
        simp only [Δzero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hzero_card, nsmul_eq_mul, mul_div_assoc]
      have hdk_pos : (0 : ℝ) < ((d - k : ℕ) : ℝ) := by
        have : k < d := by omega
        exact Nat.cast_pos.mpr (by omega)
      have hΔzero_pos : 0 < Δzero := by
        rw [hΔzero_eq]
        have hb_pos : 0 < b := lt_trans hb'_pos hb'_lt
        positivity
      have hΔ_pos : 0 < Δ := by linarith
      have htr_pos : ∑ j ∈ posIdx, ((hA.eigenvalues j - b') ^ 2)⁻¹ ≤ Δpos / η := by
        rw [le_div_iff₀ hη_pos, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have h1 : 0 < hA.eigenvalues j - b := by linarith
        have h2 : 0 < hA.eigenvalues j - b' := by linarith
        have hdiff : (hA.eigenvalues j - b)⁻¹ - (hA.eigenvalues j - b')⁻¹ =
            η / ((hA.eigenvalues j - b) * (hA.eigenvalues j - b')) := by
          field_simp [ne_of_gt h1, ne_of_gt h2]; linarith
        rw [hdiff]
        have hle : (hA.eigenvalues j - b) * (hA.eigenvalues j - b') ≤
            (hA.eigenvalues j - b') ^ 2 := by nlinarith
        have hinv := inv_anti₀ (mul_pos h1 h2) hle
        calc ((hA.eigenvalues j - b') ^ 2)⁻¹ * η
            ≤ ((hA.eigenvalues j - b) * (hA.eigenvalues j - b'))⁻¹ * η :=
                mul_le_mul_of_nonneg_right hinv (le_of_lt hη_pos)
          _ = η / ((hA.eigenvalues j - b) * (hA.eigenvalues j - b')) := by
                rw [div_eq_inv_mul]
      have htr_zero : ∑ j ∈ zeroIdx, ((hA.eigenvalues j - b') ^ 2)⁻¹ ≤
          Δzero / η + Δzero ^ 2 := by
        have hlhs : ∑ j ∈ zeroIdx, ((hA.eigenvalues j - b') ^ 2)⁻¹ =
            ((d - k : ℕ) : ℝ) / b' ^ 2 := by
          have hterm : ∀ j ∈ zeroIdx, ((hA.eigenvalues j - b') ^ 2)⁻¹ = 1 / b' ^ 2 := by
            intro j hj
            simp only [zeroIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [hj, zero_sub, neg_sq, one_div]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hzero_card, nsmul_eq_mul,
            mul_one_div]
        rw [hlhs, hΔzero_eq]
        have hb_le : b ≤ η * ((d - k : ℕ) : ℝ) := by
          have hkd : k ≤ d := by omega
          have hcast : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub hkd
          rw [hcast]
          simp only [b, b₀, η]
          have h2 : (d : ℝ) / (2 * (m : ℝ)) = (1 / 2 : ℝ) * ((d : ℝ) / (m : ℝ)) := by ring
          have hnn : (0 : ℝ) ≤ (d : ℝ) / (m : ℝ) := by positivity
          have h1 : (d : ℝ) / (2 * (m : ℝ)) ≤ (d : ℝ) / (m : ℝ) := by linarith
          have hk_eq : (k : ℝ) * (1 / (m : ℝ)) = (k : ℝ) / (m : ℝ) := by ring
          have hrhs : 1 / (m : ℝ) * ((d : ℝ) - (k : ℝ)) = (d : ℝ) / (m : ℝ) - (k : ℝ) / (m : ℝ) := by ring
          linarith
        have hb_pos : 0 < b := lt_trans hb'_pos hb'_lt
        have hb_ne : b ≠ 0 := ne_of_gt hb_pos
        have hb'_ne : b' ≠ 0 := ne_of_gt hb'_pos
        have hη_ne : η ≠ 0 := ne_of_gt hη_pos
        have hkey : b ≤ b' + ((d - k : ℕ) : ℝ) * η ^ 2 / b := by
          have : η ≤ ((d - k : ℕ) : ℝ) * η ^ 2 / b := by
            rw [le_div_iff₀ hb_pos]
            nlinarith
          linarith
        have hscale := mul_le_mul_of_nonneg_left hkey
          (show 0 ≤ ((d - k : ℕ) : ℝ) / (b * b' ^ 2) by positivity)
        have h1 : ((d - k : ℕ) : ℝ) / (b * b' ^ 2) * b = ((d - k : ℕ) : ℝ) / b' ^ 2 := by
          field_simp [hb_ne, hb'_ne]
        have h2 : ((d - k : ℕ) : ℝ) / (b * b' ^ 2) * (b' + ((d - k : ℕ) : ℝ) * η ^ 2 / b) =
            ((d - k : ℕ) : ℝ) * η / (b * b') / η + (((d - k : ℕ) : ℝ) * η / (b * b')) ^ 2 := by
          field_simp [hb_ne, hb'_ne, hη_ne]
        linarith
      have htr_M2 : (shiftInv hA b' * shiftInv hA b').trace ≤ Δ * (-(m : ℝ) - Φb') := by
        rw [shiftInv_sq_trace hA b']
        have hsplit_M2 : ∑ j : D, ((hA.eigenvalues j - b') ^ 2)⁻¹ =
            ∑ j ∈ posIdx, ((hA.eigenvalues j - b') ^ 2)⁻¹ +
            ∑ j ∈ zeroIdx, ((hA.eigenvalues j - b') ^ 2)⁻¹ := by
          rw [← Finset.sum_union hdisj, hu]
        have h1 : ∑ j : D, ((hA.eigenvalues j - b') ^ 2)⁻¹ ≤ Δ / η + Δ ^ 2 := by
          have hdz_le : Δzero ^ 2 ≤ Δ ^ 2 := by
            nlinarith [hΔ_split, hΔpos_nn, hΔzero_pos]
          rw [hΔ_split] at hdz_le
          rw [hsplit_M2, hΔ_split, add_div]
          linarith
        have h2 : 1 / η + Δ ≤ -(m : ℝ) - Φb' := by linarith [hpot_k]
        calc ∑ j : D, ((hA.eigenvalues j - b') ^ 2)⁻¹
            ≤ Δ * (1 / η + Δ) := by
                have : Δ * (1 / η + Δ) = Δ / η + Δ ^ 2 := by ring
                linarith
          _ ≤ Δ * (-(m : ℝ) - Φb') := mul_le_mul_of_nonneg_left h2 (le_of_lt hΔ_pos)
      -- Averaging over `x : X` using `∑ x, v_x v_xᵀ = 1`
      have hsum_ineq :
          ∑ x : X, (v x ⬝ᵥ (shiftInv hA b' * shiftInv hA b').mulVec (v x) -
              Δ * (-1 - v x ⬝ᵥ (shiftInv hA b').mulVec (v x))) ≤ 0 := by
        have hsum1 : ∑ x : X, v x ⬝ᵥ (shiftInv hA b' * shiftInv hA b').mulVec (v x) =
            (shiftInv hA b' * shiftInv hA b').trace := by
          simp_rw [← trace_mul_vecMulVec]
          rw [← Matrix.trace_sum, ← Matrix.mul_sum, hParseval, Matrix.mul_one]
        have hsum2 : ∑ x : X, v x ⬝ᵥ (shiftInv hA b').mulVec (v x) = Φb' := by
          simp_rw [← trace_mul_vecMulVec]
          rw [← Matrix.trace_sum, ← Matrix.mul_sum, hParseval, Matrix.mul_one,
            shiftInv_trace hA b']
        rw [Finset.sum_sub_distrib, hsum1, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum2]
        have : Δ * ((m : ℝ) * (-1) - Φb') = Δ * (-(m : ℝ) - Φb') := by ring
        linarith
      -- There exists `x : X` where the summand is `≤ 0`
      have hex : ∃ x : X,
          v x ⬝ᵥ (shiftInv hA b' * shiftInv hA b').mulVec (v x) ≤
            Δ * (-1 - v x ⬝ᵥ (shiftInv hA b').mulVec (v x)) := by
        by_contra hall
        push Not at hall
        have hpos : 0 < ∑ x : X,
            (v x ⬝ᵥ (shiftInv hA b' * shiftInv hA b').mulVec (v x) -
              Δ * (-1 - v x ⬝ᵥ (shiftInv hA b').mulVec (v x))) := by
          apply Finset.sum_pos
          · intro x _; linarith [hall x]
          · exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hm)
        linarith
      obtain ⟨x, hx⟩ := hex
      -- `v x ≠ 0` (else `0 ≤ -Δ < 0`)
      have hvx_ne : v x ≠ 0 := by
        intro h0
        simp [h0] at hx
        linarith
      -- `v x ⬝ᵥ M₂ (v x) > 0`
      have hM2_pos : 0 < v x ⬝ᵥ (shiftInv hA b' * shiftInv hA b').mulVec (v x) := by
        rw [shiftInv_sq_quad_form hA b' (v x)]
        have hU_nz : ((hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ.mulVec (v x)) ≠ 0 := by
          intro h0
          have hnorm := unitary_norm_sq hA (v x)
          simp only [h0, Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero] at hnorm
          have : ∀ i, (v x i) ^ 2 = 0 := by
            intro i
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v x j))).mp
              (by simpa [dotProduct, sq] using hnorm) i (Finset.mem_univ i)
            exact this
          exact hvx_ne (funext fun i => sq_eq_zero_iff.mp (this i))
        obtain ⟨j₀, hj₀⟩ : ∃ j₀, ((hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ.mulVec (v x)) j₀ ≠ 0 := by
          by_contra h; push Not at h; exact hU_nz (funext h)
        apply Finset.sum_pos'
        · intro j _; positivity
        · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
          have hne : hA.eigenvalues j₀ - b' ≠ 0 := by
            rcases hev_dich j₀ with h0 | hgt <;> linarith
          have hsq_pos : 0 < (hA.eigenvalues j₀ - b') ^ 2 := sq_pos_of_ne_zero hne
          have hy_pos : 0 < (((hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ.mulVec (v x)) j₀) ^ 2 :=
            sq_pos_of_ne_zero hj₀
          positivity
      -- Hence `1 + v x ⬝ᵥ M₁ (v x) < 0`
      have hneg : 1 + v x ⬝ᵥ (shiftInv hA b').mulVec (v x) < 0 := by
        have hpos : 0 < -1 - v x ⬝ᵥ (shiftInv hA b').mulVec (v x) := by
          by_contra hle; push Not at hle
          have : Δ * (-1 - v x ⬝ᵥ (shiftInv hA b').mulVec (v x)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hΔ_pos) hle
          linarith
        linarith
      -- And `x ∉ S` automatically
      have hx_not_mem : x ∉ S := by
        intro hxS
        -- Every `0`-eigenvector of `A` is orthogonal to `v x`
        have horth : ∀ j : D, hA.eigenvalues j = 0 →
            ((hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ.mulVec (v x)) j = 0 := by
          intro j hj0
          let u : D → ℝ := fun i => (hA.eigenvectorUnitary : Matrix D D ℝ) i j
          have hu_A : u ⬝ᵥ A.mulVec u = 0 := by
            rw [hermitian_quad_form hA]
            have hU1 : ((hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ : Matrix D D ℝ) *
                (hA.eigenvectorUnitary : Matrix D D ℝ) = 1 := eigU_mul_self hA
            have hcol : (hA.eigenvectorUnitary : Matrix D D ℝ)ᴴ.mulVec u = Pi.single j 1 := by
              ext l
              have := congrFun (congrFun hU1 l) j
              simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, u, Matrix.one_apply,
                Pi.single_apply, eq_comm] using this
            rw [hcol]
            simp [Pi.single_apply, hj0]
          have hsum_sq : u ⬝ᵥ A.mulVec u = ∑ y ∈ S, (u ⬝ᵥ v y) ^ 2 := by
            simp only [A, Matrix.sum_mulVec, dotProduct_sum]
            apply Finset.sum_congr rfl
            intro y _
            simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
              Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro l _; ring
          rw [hsum_sq] at hu_A
          have hux0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (u ⬝ᵥ v y))).mp hu_A x hxS
          have hdot0 : u ⬝ᵥ v x = 0 := sq_eq_zero_iff.mp hux0
          simpa [u, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using hdot0
        have hM1_nn : 0 ≤ v x ⬝ᵥ (shiftInv hA b').mulVec (v x) := by
          rw [shiftInv_quad_form hA b' (v x)]
          apply Finset.sum_nonneg
          intro j _
          rcases hev_dich j with hj0 | hgt
          · rw [horth j hj0]; simp
          · have : 0 < hA.eigenvalues j - b' := by linarith
            positivity
        linarith
      -- Apply Lemma 3 (`ss_rank1_step`)
      have hpot_div : (v x ⬝ᵥ (shiftInv hA b' * shiftInv hA b').mulVec (v x)) /
            (-(1 + v x ⬝ᵥ (shiftInv hA b').mulVec (v x))) ≤ Δ := by
        rw [div_le_iff₀ (by linarith : 0 < -(1 + v x ⬝ᵥ (shiftInv hA b').mulVec (v x)))]
        linarith
      have hstep := ss_rank1_step hb'_pos hb'_lt hx_not_mem hA
        (by simpa [hS_card] using hk_ev_card) hev_dich hneg hpot_div
      refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hx_not_mem, hS_card], ?_, ?_, ?_⟩
      · simpa [Finset.card_insert_of_notMem hx_not_mem, hS_card] using hstep.1
      · exact hstep.2.1
      · exact le_trans hstep.2.2 hpot_k
  -- Extract `S₁` at `k = r`
  obtain ⟨S₁, hS₁_card, hr_ev_card, hev_dich, _⟩ := hind r le_rfl
  refine ⟨S₁, hS₁_card, fun c hc_supp => ?_⟩
  set A := ∑ y ∈ S₁, Matrix.vecMulVec (v y) (v y)
  set hA := sum_vecMulVec_isHermitian S₁ v
  set b_r := b₀ - (r : ℝ) * η
  have hγ_le_br : (d : ℝ) / (4 * (m : ℝ)) ≤ b_r := by
    have h4r : (4 : ℝ) * (r : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.mul_div_le d 4
    simp only [b_r, b₀, η]
    have := div_le_div_of_nonneg_right h4r (le_of_lt hm_pos)
    ring_nf at this ⊢; linarith
  have hγ_pos : 0 < (d : ℝ) / (4 * (m : ℝ)) := by positivity
  have hbr_pos : 0 < b_r := lt_of_lt_of_le hγ_pos hγ_le_br
  -- Connect `A = V_{S₁} V_{S₁}ᵀ` having `r` eigenvalues `> b_r` to the Gram matrix lower bound
  let posIdx : Finset D := Finset.univ.filter fun j : D => b_r < hA.eigenvalues j
  have hpos_card : posIdx.card = r := hr_ev_card
  let ePos : Fin r ≃ posIdx := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hpos_card)).symm
  let eS₁ : Fin r ≃ S₁ := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hS₁_card)).symm
  let U := (hA.eigenvectorUnitary : Matrix D D ℝ)
  -- Define `r × r` matrix `M i k = (Uᴴ.mulVec (v (eS₁ k))) (ePos i)`
  let M : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun i k => (Uᴴ.mulVec (v (eS₁ k).1)) (ePos i).1
  let Dinv : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal fun i => (hA.eigenvalues (ePos i).1)⁻¹
  -- Every `0`-eigenvector of `A` is orthogonal to `v y` for `y ∈ S₁`
  have horth : ∀ y ∈ S₁, ∀ j : D, j ∉ posIdx → (Uᴴ.mulVec (v y)) j = 0 := by
    intro y hy j hj
    have hj0 : hA.eigenvalues j = 0 := by
      rcases hev_dich j with h0 | hgt
      · exact h0
      · exact (hj (by simp [posIdx, hgt])).elim
    let u : D → ℝ := fun i => U i j
    have hu_A : u ⬝ᵥ A.mulVec u = 0 := by
      rw [hermitian_quad_form hA]
      have hU1 : Uᴴ * U = 1 := eigU_mul_self hA
      have hcol : Uᴴ.mulVec u = Pi.single j 1 := by
        ext l
        have := congrFun (congrFun hU1 l) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, u, Matrix.one_apply,
          Pi.single_apply, eq_comm] using this
      rw [hcol]; simp [Pi.single_apply, hj0]
    have hsum_sq : u ⬝ᵥ A.mulVec u = ∑ z ∈ S₁, (u ⬝ᵥ v z) ^ 2 := by
      simp only [A, Matrix.sum_mulVec, dotProduct_sum]
      apply Finset.sum_congr rfl; intro z _
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
        Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro l _; ring
    rw [hsum_sq] at hu_A
    have huy0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => sq_nonneg (u ⬝ᵥ v z))).mp hu_A y hy
    simpa [u, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using sq_eq_zero_iff.mp huy0
  -- `M * Mᵀ = diag(ev_i)`
  have hMMt : M * Mᵀ = Matrix.diagonal (fun i : Fin r => hA.eigenvalues (ePos i).1) := by
    have hU1 : Uᴴ * U = 1 := eigU_mul_self hA
    have hspec : Uᴴ * A * U = Matrix.diagonal hA.eigenvalues := by
      have h' : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := eig_spectral hA
      rw [h']
      calc Uᴴ * (U * Matrix.diagonal hA.eigenvalues * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal hA.eigenvalues * (Uᴴ * U) := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal hA.eigenvalues := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.diagonal_apply]
    have hsum : ∑ k : Fin r, (Uᴴ.mulVec (v (eS₁ k).1)) (ePos i).1 *
        (Uᴴ.mulVec (v (eS₁ k).1)) (ePos j).1 =
        (Uᴴ * A * U) (ePos i).1 (ePos j).1 := by
      have hrew : ∑ k : Fin r, (Uᴴ.mulVec (v (eS₁ k).1)) (ePos i).1 *
          (Uᴴ.mulVec (v (eS₁ k).1)) (ePos j).1 =
          ∑ y ∈ S₁, (Uᴴ.mulVec (v y)) (ePos i).1 * (Uᴴ.mulVec (v y)) (ePos j).1 := by
        rw [← Finset.sum_coe_sort S₁]
        exact Equiv.sum_comp eS₁ (fun y : S₁ => (Uᴴ.mulVec (v y.1)) (ePos i).1 *
          (Uᴴ.mulVec (v y.1)) (ePos j).1)
      rw [hrew]
      simp only [A, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      apply Finset.sum_congr rfl
      intro y _
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Matrix.conjTranspose_apply, star_trivial, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _; ring
    rw [hsum, hspec, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (ePos i).1 ≠ (ePos j).1 := fun h => hij (ePos.injective (Subtype.ext h))
      simp [hij, hne]
  -- `M * (Mᵀ * Dinv) = 1`, hence `(Mᵀ * Dinv) * M = 1`
  have hMN : M * (Mᵀ * Dinv) = 1 := by
    rw [← Matrix.mul_assoc, hMMt]
    dsimp only [Dinv]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos : 0 < hA.eigenvalues (ePos i).1 := by
        have hi := (ePos i).2
        simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        linarith
      simp [mul_inv_cancel₀ (ne_of_gt hpos)]
    · simp [hij]
  have hNM : (Mᵀ * Dinv) * M = 1 := mul_eq_one_comm.mp hMN
  -- Now let `c' : Fin r → ℝ := fun k => c (eS₁ k).1` and `z := M.mulVec c'`
  let c' : Fin r → ℝ := fun k => c (eS₁ k).1
  let z : Fin r → ℝ := M.mulVec c'
  have hc'_norm : c' ⬝ᵥ c' ≤ b_r⁻¹ * (z ⬝ᵥ z) := by
    have h1 : c' = (Mᵀ * Dinv).mulVec z := by
      simp only [z, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    have h2 : c' ⬝ᵥ c' = (Dinv.mulVec z) ⬝ᵥ z := by
      calc c' ⬝ᵥ c' = ((Mᵀ * Dinv).mulVec z) ⬝ᵥ c' := by rw [← h1]
        _ = (Mᵀ.mulVec (Dinv.mulVec z)) ⬝ᵥ c' := by rw [← Matrix.mulVec_mulVec]
        _ = (Dinv.mulVec z) ⬝ᵥ M.mulVec c' := by
              rw [dotProduct_comm, real_dotProduct_mulVec Mᵀ c' (Dinv.mulVec z),
                Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
                dotProduct_comm]
        _ = (Dinv.mulVec z) ⬝ᵥ z := rfl
    rw [h2]
    simp only [dotProduct, Dinv, Matrix.mulVec_diagonal, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := (ePos i).2
    simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hinv : (hA.eigenvalues (ePos i).1)⁻¹ ≤ b_r⁻¹ := inv_anti₀ hbr_pos (le_of_lt hi)
    have : (hA.eigenvalues (ePos i).1)⁻¹ * z i * z i = (hA.eigenvalues (ePos i).1)⁻¹ * (z i) ^ 2 := by ring
    have : b_r⁻¹ * (z i * z i) = b_r⁻¹ * (z i) ^ 2 := by ring
    nlinarith [sq_nonneg (z i)]
  -- Identify `c' ⬝ᵥ c' = ∑ x ∈ S₁, (c x)²` and `z ⬝ᵥ z = ∑ j : D, (∑ x ∈ S₁, c x * v x j)²`
  have hc'_eq : c' ⬝ᵥ c' = ∑ x ∈ S₁, (c x) ^ 2 := by
    simp only [dotProduct, c', ← sq]
    rw [← Finset.sum_coe_sort S₁]
    exact Equiv.sum_comp eS₁ (fun y : S₁ => (c y.1) ^ 2)
  have hz_eq : z ⬝ᵥ z = ∑ j : D, (∑ x ∈ S₁, c x * v x j) ^ 2 := by
    let w : D → ℝ := fun j => ∑ x ∈ S₁, c x * v x j
    have hw_eq : w = ∑ x ∈ S₁, c x • v x := by
      ext j; simp [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hUw : ∀ j : D, (Uᴴ.mulVec w) j = ∑ x ∈ S₁, c x * (Uᴴ.mulVec (v x)) j := by
      intro j
      rw [hw_eq, Matrix.mulVec_sum]
      simp [Matrix.mulVec_smul, Finset.sum_apply]
    have hUw_zero : ∀ j : D, j ∉ posIdx → (Uᴴ.mulVec w) j = 0 := by
      intro j hj
      rw [hUw j]
      apply Finset.sum_eq_zero
      intro x hx
      rw [horth x hx j hj, mul_zero]
    have hz_i : ∀ i : Fin r, z i = (Uᴴ.mulVec w) (ePos i).1 := by
      intro i
      rw [hUw (ePos i).1, ← Finset.sum_coe_sort S₁]
      have hcomp := Equiv.sum_comp eS₁ (fun y : S₁ => c y.1 * (Uᴴ.mulVec (v y.1)) (ePos i).1)
      rw [← hcomp]
      change ∑ k : Fin r, (Uᴴ.mulVec (v (eS₁ k).1)) (ePos i).1 * c (eS₁ k).1 = _
      apply Finset.sum_congr rfl; intro k _; ring
    calc z ⬝ᵥ z = ∑ i : Fin r, ((Uᴴ.mulVec w) (ePos i).1) ^ 2 := by
            simp only [dotProduct, sq, hz_i]
      _ = ∑ j ∈ posIdx, ((Uᴴ.mulVec w) j) ^ 2 := by
            rw [← Finset.sum_coe_sort posIdx]
            exact Equiv.sum_comp ePos (fun j : posIdx => ((Uᴴ.mulVec w) j.1) ^ 2)
      _ = ∑ j : D, ((Uᴴ.mulVec w) j) ^ 2 :=
            Finset.sum_subset (Finset.subset_univ posIdx) fun j _ hj => by rw [hUw_zero j hj]; ring
      _ = w ⬝ᵥ w := (unitary_norm_sq hA w).symm
      _ = ∑ j : D, (∑ x ∈ S₁, c x * v x j) ^ 2 := by simp [dotProduct, w, sq]
  rw [hc'_eq, hz_eq] at hc'_norm
  have hbr_mul : b_r * ∑ x ∈ S₁, (c x) ^ 2 ≤ ∑ j : D, (∑ x ∈ S₁, c x * v x j) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hc'_norm (le_of_lt hbr_pos)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hbr_pos), one_mul] at this
  exact le_trans (mul_le_mul_of_nonneg_right hγ_le_br
    (Finset.sum_nonneg fun x _ => sq_nonneg (c x))) hbr_mul

end SpielmanSrivastava

/-! ## Section 5: Elementary Paley–Zygmund Fourth-Moment Binomial Tail Bound -/

/-- Centered Rademacher coordinate `ξ_i(x) = ±1/2`. -/
private noncomputable def rademacher {n : ℕ} (i : Fin n) (x : Fin n → Bool) : ℝ :=
  if x i then (1 / 2 : ℝ) else (-1 / 2 : ℝ)

private lemma rademacher_eq_chi {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    rademacher i x = (-1 / 2 : ℝ) * chi {i} x := by
  simp only [rademacher, chi, Finset.prod_singleton]
  cases x i <;> norm_num

/-- Centered Hamming weight `Z(x) = |x| - n/2`. -/
private noncomputable def centeredWt {n : ℕ} (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, rademacher i x

private lemma centeredWt_eq_hamming {n : ℕ} (x : Fin n → Bool) :
    centeredWt x = ((Finset.univ.filter fun i : Fin n => x i = true).card : ℝ) - (n : ℝ) / 2 := by
  simp only [centeredWt, rademacher]
  have h1 : ∀ i : Fin n,
      (if x i then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) =
        (if x i = true then (1 : ℝ) else 0) - (1 / 2 : ℝ) := by
    intro i; cases x i <;> norm_num
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_centeredWt_sq {n : ℕ} :
    ∑ x : Fin n → Bool, (centeredWt x) ^ 2 = (n : ℝ) * (2 ^ n : ℝ) / 4 := by
  have h1 : ∀ x : Fin n → Bool,
      (centeredWt x) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, rademacher i x * rademacher j x := by
    intro x
    simp only [centeredWt, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  trans ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin n → Bool, rademacher i x * rademacher j x
  · apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
  · have hpair : ∀ i j : Fin n,
        ∑ x : Fin n → Bool, rademacher i x * rademacher j x =
          if i = j then (2 ^ n : ℝ) / 4 else 0 := by
      intro i j
      simp_rw [rademacher_eq_chi]
      have : ∀ x : Fin n → Bool,
          (-1 / 2 : ℝ) * chi {i} x * ((-1 / 2 : ℝ) * chi {j} x) =
            (1 / 4 : ℝ) * (chi {i} x * chi {j} x) := by intro x; ring
      simp_rw [this, ← Finset.mul_sum, sum_chi_mul]
      by_cases hij : i = j
      · subst hij; simp; ring
      · have hne : ({i} : Finset (Fin n)) ≠ {j} := by
          intro h; exact hij (Finset.singleton_injective h)
        simp [hij, hne]
    simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private lemma sum_centeredWt_four_le {n : ℕ} :
    ∑ x : Fin n → Bool, (centeredWt x) ^ 4 ≤ 3 * (n : ℝ) ^ 2 * (2 ^ n : ℝ) / 16 := by
  have h1 : ∀ x : Fin n → Bool,
      (centeredWt x) ^ 4 =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          rademacher i x * rademacher j x * rademacher k x * rademacher l x := by
    intro x
    have : (centeredWt x) ^ 4 =
        centeredWt x * centeredWt x * centeredWt x * centeredWt x := by ring
    rw [this]
    simp only [centeredWt, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _; ring
  simp_rw [h1]
  -- Swap `x` sum inside the 4-fold sum
  have hswap :
      ∑ x : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          rademacher i x * rademacher j x * rademacher k x * rademacher l x =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ x : Fin n → Bool,
          rademacher i x * rademacher j x * rademacher k x * rademacher l x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
  rw [hswap]
  -- Bound each inner sum by `(if (i=j ∧ k=l) ∨ (i=k ∧ j=l) ∨ (i=l ∧ j=k) then 2^n/16 else 0)`
  have hquad : ∀ i j k l : Fin n,
      ∑ x : Fin n → Bool, rademacher i x * rademacher j x * rademacher k x * rademacher l x ≤
        ((if i = j ∧ k = l then (1 : ℝ) else 0) +
         (if i = k ∧ j = l then (1 : ℝ) else 0) +
         (if i = l ∧ j = k then (1 : ℝ) else 0)) * ((2 ^ n : ℝ) / 16) := by
    intro i j k l
    have hrew : ∀ x : Fin n → Bool,
        rademacher i x * rademacher j x * rademacher k x * rademacher l x =
          (1 / 16 : ℝ) * chi (symmDiff (symmDiff {i} {j}) (symmDiff {k} {l})) x := by
      intro x
      simp only [rademacher_eq_chi]
      have hchi : chi {i} x * chi {j} x * chi {k} x * chi {l} x =
          chi (symmDiff (symmDiff {i} {j}) (symmDiff {k} {l})) x := by
        rw [chi_mul, chi_mul, chi_mul, symmDiff_assoc]
      calc (-1 / 2 : ℝ) * chi {i} x * ((-1 / 2 : ℝ) * chi {j} x) *
            ((-1 / 2 : ℝ) * chi {k} x) * ((-1 / 2 : ℝ) * chi {l} x)
          = (1 / 16 : ℝ) * (chi {i} x * chi {j} x * chi {k} x * chi {l} x) := by ring
        _ = (1 / 16 : ℝ) * chi (symmDiff (symmDiff {i} {j}) (symmDiff {k} {l})) x := by rw [hchi]
    simp_rw [hrew, ← Finset.mul_sum, sum_chi]
    by_cases hemp : symmDiff (symmDiff ({i} : Finset (Fin n)) {j}) (symmDiff {k} {l}) = ∅
    · simp only [hemp, ↓reduceIte]
      have hpair : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
        have hmem_iff : ∀ a : Fin n,
            a ∉ symmDiff (symmDiff ({i} : Finset (Fin n)) {j}) (symmDiff {k} {l}) := by
          intro a; rw [hemp]; exact Finset.notMem_empty a
        by_cases hij : i = j
        · subst hij
          rw [← Finset.bot_eq_empty] at hemp
          simp only [symmDiff_self, bot_symmDiff, symmDiff_eq_bot] at hemp
          exact Or.inl ⟨rfl, Finset.singleton_injective hemp⟩
        · by_cases hik : i = k
          · subst hik
            have : j = l := by
              by_contra hjl
              have hmem : j ∈ symmDiff (symmDiff ({i} : Finset (Fin n)) {j}) (symmDiff {i} {l}) := by
                simp only [Finset.mem_symmDiff, Finset.mem_singleton]
                tauto
              exact hmem_iff j hmem
            exact Or.inr (Or.inl ⟨rfl, this⟩)
          · by_cases hil : i = l
            · subst hil
              have : j = k := by
                by_contra hjk
                have hmem : j ∈ symmDiff (symmDiff ({i} : Finset (Fin n)) {j}) (symmDiff {k} {i}) := by
                  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
                  tauto
                exact hmem_iff j hmem
              exact Or.inr (Or.inr ⟨rfl, this⟩)
            · exfalso
              have hmem : i ∈ symmDiff (symmDiff ({i} : Finset (Fin n)) {j}) (symmDiff {k} {l}) := by
                simp only [Finset.mem_symmDiff, Finset.mem_singleton]
                tauto
              exact hmem_iff i hmem
      have h1le : (1 : ℝ) ≤
          (if i = j ∧ k = l then (1 : ℝ) else 0) +
          (if i = k ∧ j = l then (1 : ℝ) else 0) +
          (if i = l ∧ j = k then (1 : ℝ) else 0) := by
        rcases hpair with h | h | h <;> simp [h] <;> split_ifs <;> norm_num
      have h2n_nn : (0 : ℝ) ≤ (2 ^ n : ℝ) / 16 := by positivity
      calc (1 / 16 : ℝ) * (2 ^ n : ℝ) = 1 * ((2 ^ n : ℝ) / 16) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1le h2n_nn
    · simp only [hemp, ↓reduceIte, mul_zero]
      have hnn : (0 : ℝ) ≤
          (if i = j ∧ k = l then (1 : ℝ) else 0) +
          (if i = k ∧ j = l then (1 : ℝ) else 0) +
          (if i = l ∧ j = k then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      positivity
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ x : Fin n → Bool, rademacher i x * rademacher j x * rademacher k x * rademacher l x
      ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          ((if i = j ∧ k = l then (1 : ℝ) else 0) +
           (if i = k ∧ j = l then (1 : ℝ) else 0) +
           (if i = l ∧ j = k then (1 : ℝ) else 0)) * ((2 ^ n : ℝ) / 16) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hquad i j k l
    _ = 3 * (n : ℝ) ^ 2 * (2 ^ n : ℝ) / 16 := by
        simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hc1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (if i = j ∧ k = l then (1 : ℝ) else 0) = (n : ℝ) ^ 2 := by
          have : ∀ i j k l : Fin n,
              (if i = j ∧ k = l then (1 : ℝ) else 0) =
                (if i = j then (1 : ℝ) else 0) * (if k = l then (1 : ℝ) else 0) := by
            intro i j k l; by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2]
          simp only [this, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          ring
        have hc2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (if i = k ∧ j = l then (1 : ℝ) else 0) = (n : ℝ) ^ 2 := by
          have : ∀ i j k l : Fin n,
              (if i = k ∧ j = l then (1 : ℝ) else 0) =
                (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) := by
            intro i j k l; by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]
          simp_rw [this]
          have hinner : ∀ i j k : Fin n,
              ∑ l : Fin n, (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) =
                if i = k then (1 : ℝ) else 0 := by
            intro i j k
            rw [← Finset.mul_sum, Finset.sum_ite_eq]; simp
          simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          ring
        have hc3 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (if i = l ∧ j = k then (1 : ℝ) else 0) = (n : ℝ) ^ 2 := by
          have : ∀ i j k l : Fin n,
              (if i = l ∧ j = k then (1 : ℝ) else 0) =
                (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) := by
            intro i j k l; by_cases h1 : i = l <;> by_cases h2 : j = k <;> simp [h1, h2]
          simp_rw [this]
          have hinner : ∀ i j k : Fin n,
              ∑ l : Fin n, (if i = l then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) =
                if j = k then (1 : ℝ) else 0 := by
            intro i j k
            rw [← Finset.sum_mul, Finset.sum_ite_eq]; simp
          simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          ring
        rw [hc1, hc2, hc3]; ring

/-- Elementary Paley–Zygmund lower bound: for all `n ≥ 1` and `T ≤ n / 2 + (1 / 4) √n`,
the number of subsets of `Fin n` of size `> T` is at least `2^n / 24`. -/
lemma highDeg_card_lb {n T : ℕ} (hn : 1 ≤ n)
    (hT : (T : ℝ) ≤ (n : ℝ) / 2 + (1 / 4 : ℝ) * Real.sqrt (n : ℝ)) :
    (2 ^ n : ℝ) ≤ 24 * ((HighDeg n T).card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let A : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x => (n : ℝ) / 8 < (centeredWt x) ^ 2
  -- Step 1: Paley–Zygmund on `Y = (centeredWt x)^2`
  have hsum_A : (n : ℝ) * (2 ^ n : ℝ) / 8 ≤ ∑ x ∈ A, (centeredWt x) ^ 2 := by
    have hsplit : ∑ x : Fin n → Bool, (centeredWt x) ^ 2 =
        ∑ x ∈ A, (centeredWt x) ^ 2 + ∑ x ∈ Aᶜ, (centeredWt x) ^ 2 :=
      (Finset.sum_add_sum_compl A _).symm
    have hcompl : ∑ x ∈ Aᶜ, (centeredWt x) ^ 2 ≤ (n : ℝ) * (2 ^ n : ℝ) / 8 := by
      calc ∑ x ∈ Aᶜ, (centeredWt x) ^ 2
          ≤ ∑ _x ∈ Aᶜ, ((n : ℝ) / 8) := by
              apply Finset.sum_le_sum
              intro x hx
              simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                not_lt] at hx
              exact hx
        _ = ((Aᶜ).card : ℝ) * ((n : ℝ) / 8) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ n : ℝ) * ((n : ℝ) / 8) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hle : (Aᶜ).card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
              have h2n : Fintype.card (Fin n → Bool) = 2 ^ n := by
                simp [Fintype.card_pi, Fintype.card_bool]
              rw [h2n] at hle
              exact_mod_cast hle
        _ = (n : ℝ) * (2 ^ n : ℝ) / 8 := by ring
    linarith [sum_centeredWt_sq (n := n)]
  have hCS : (∑ x ∈ A, (centeredWt x) ^ 2) ^ 2 ≤
      (A.card : ℝ) * ∑ x ∈ A, (centeredWt x) ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun x => (centeredWt x) ^ 2)
    have h4 : ∀ x : Fin n → Bool, ((centeredWt x) ^ 2) ^ 2 = (centeredWt x) ^ 4 := fun x => by ring
    simpa [h4] using h
  have h4_le : ∑ x ∈ A, (centeredWt x) ^ 4 ≤ 3 * (n : ℝ) ^ 2 * (2 ^ n : ℝ) / 16 := by
    calc ∑ x ∈ A, (centeredWt x) ^ 4
        ≤ ∑ x : Fin n → Bool, (centeredWt x) ^ 4 :=
            Finset.sum_le_univ_sum_of_nonneg fun x => by positivity
      _ ≤ 3 * (n : ℝ) ^ 2 * (2 ^ n : ℝ) / 16 := sum_centeredWt_four_le
  have hA_card : (2 ^ n : ℝ) ≤ 12 * (A.card : ℝ) := by
    have hsq : ((n : ℝ) * (2 ^ n : ℝ) / 8) ^ 2 ≤
        (A.card : ℝ) * (3 * (n : ℝ) ^ 2 * (2 ^ n : ℝ) / 16) := by
      calc ((n : ℝ) * (2 ^ n : ℝ) / 8) ^ 2
          ≤ (∑ x ∈ A, (centeredWt x) ^ 2) ^ 2 := by
              have hnn : (0 : ℝ) ≤ (n : ℝ) * (2 ^ n : ℝ) / 8 := by positivity
              nlinarith
        _ ≤ (A.card : ℝ) * ∑ x ∈ A, (centeredWt x) ^ 4 := hCS
        _ ≤ (A.card : ℝ) * (3 * (n : ℝ) ^ 2 * (2 ^ n : ℝ) / 16) :=
              mul_le_mul_of_nonneg_left h4_le (Nat.cast_nonneg _)
    have hfac : 0 < (n : ℝ) ^ 2 * (2 ^ n : ℝ) := by positivity
    nlinarith
  -- Step 2: Symmetry `x ↦ !x` splits `A` into `Apos` and `Aneg` of equal cardinality
  let Apos : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x => Real.sqrt ((n : ℝ) / 8) < centeredWt x
  let Aneg : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x => centeredWt x < -Real.sqrt ((n : ℝ) / 8)
  have hA_sub : A ⊆ Apos ∪ Aneg := by
    intro x hx
    simp only [A, Apos, Aneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hsq : (Real.sqrt ((n : ℝ) / 8)) ^ 2 < (centeredWt x) ^ 2 := by
      rwa [Real.sq_sqrt (by positivity)]
    have habs : Real.sqrt ((n : ℝ) / 8) < |centeredWt x| := by
      nlinarith [sq_abs (centeredWt x), Real.sqrt_nonneg ((n : ℝ) / 8), abs_nonneg (centeredWt x)]
    rcases lt_or_ge (centeredWt x) 0 with hlt | hge
    · right; rw [abs_of_neg hlt] at habs; linarith
    · left; rw [abs_of_nonneg hge] at habs; linarith
  have hsymm : Apos.card = Aneg.card := by
    apply Finset.card_bij (fun x _ => fun i => !x i)
    · intro x hx
      simp only [Apos, Aneg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hneg : centeredWt (fun i => !x i) = -centeredWt x := by
        simp only [centeredWt, rademacher, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _
        rcases Bool.eq_false_or_eq_true (x i) with h | h <;> simp [h] <;> norm_num
      linarith
    · intro x₁ _ x₂ _ h
      ext i
      have hi := congrFun h i
      cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
    · intro y hy
      refine ⟨fun i => !y i, ?_, by ext i; simp⟩
      simp only [Apos, Aneg, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hneg : centeredWt (fun i => !y i) = -centeredWt y := by
        simp only [centeredWt, rademacher, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _
        rcases Bool.eq_false_or_eq_true (y i) with h | h <;> simp [h] <;> norm_num
      linarith
  have hApos_card : (2 ^ n : ℝ) ≤ 24 * (Apos.card : ℝ) := by
    have hle : A.card ≤ Apos.card + Aneg.card :=
      le_trans (Finset.card_le_card hA_sub) (Finset.card_union_le _ _)
    rw [← hsymm] at hle
    have hle2 : A.card ≤ 2 * Apos.card := by omega
    have hler : (A.card : ℝ) ≤ 2 * (Apos.card : ℝ) := by exact_mod_cast hle2
    linarith
  -- Step 3: Inject `Apos` into `HighDeg n T` via `x ↦ {i | x i = true}`
  have hApos_le_high : Apos.card ≤ (HighDeg n T).card := by
    apply Finset.card_le_card_of_injOn (fun x => Finset.univ.filter fun i : Fin n => x i = true)
    · intro x hx
      simp only [Finset.mem_coe, Apos, HighDeg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hwt := centeredWt_eq_hamming x
      have hsqrt_gt : (1 / 4 : ℝ) * Real.sqrt (n : ℝ) < Real.sqrt ((n : ℝ) / 8) := by
        have h1 : ((1 / 4 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 < (Real.sqrt ((n : ℝ) / 8)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos), Real.sq_sqrt (by positivity)]
          linarith
        nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg ((n : ℝ) / 8)]
      have hgt : (T : ℝ) < ((Finset.univ.filter fun i : Fin n => x i = true).card : ℝ) := by
        linarith
      exact_mod_cast hgt
    · intro x₁ _ x₂ _ h
      ext i
      have hmem : (i ∈ Finset.univ.filter fun j : Fin n => x₁ j = true) ↔
          (i ∈ Finset.univ.filter fun j : Fin n => x₂ j = true) := by simp [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
  have hler : (Apos.card : ℝ) ≤ ((HighDeg n T).card : ℝ) := by exact_mod_cast hApos_le_high
  linarith

/-! ## Section 6: Main Theorem -/

/-- For every `n ≥ 10`, a total Boolean function requires at least `n / 2 + √n / 4`
queries at worst-case error `1 / 12000`. The same bound applies to every feasible query count. -/
theorem main (n : ℕ) (hn : 10 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      (∀ T : ℕ, ComputesWithQueries n f T (1 / 12000) →
        (n : ℝ) / 2 + (1 / 4 : ℝ) * Real.sqrt (n : ℝ) ≤ (T : ℝ)) ∧
      (n : ℝ) / 2 + (1 / 4 : ℝ) * Real.sqrt (n : ℝ) ≤ (Q_eps n f (1 / 12000) : ℝ) := by
  set T₀ := Nat.floor ((n : ℝ) / 2 + (1 / 4 : ℝ) * Real.sqrt (n : ℝ))
  have hT₀_le : (T₀ : ℝ) ≤ (n : ℝ) / 2 + (1 / 4 : ℝ) * Real.sqrt (n : ℝ) :=
    Nat.floor_le (by positivity)
  have htail : (2 ^ n : ℝ) ≤ 24 * ((HighDeg n T₀).card : ℝ) :=
    highDeg_card_lb (by omega) hT₀_le
  -- Set up Parseval frame `v_x ∈ ℝ^{HighDeg n T₀}`
  let D := {S : Finset (Fin n) // S ∈ HighDeg n T₀}
  have hd_eq : Fintype.card D = (HighDeg n T₀).card := Fintype.card_coe (HighDeg n T₀)
  have hm_eq : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have h2n_ge : (1024 : ℕ) ≤ 2 ^ n := by
    calc (1024 : ℕ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hd_ge : 43 ≤ Fintype.card D := by
    have h2nr : (1024 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast h2n_ge
    have h43 : (42 : ℝ) < ((HighDeg n T₀).card : ℝ) := by linarith
    have h43n : 42 < (HighDeg n T₀).card := by exact_mod_cast h43
    omega
  let v : (Fin n → Bool) → (D → ℝ) :=
    fun x S => chi S.1 x / Real.sqrt (2 ^ n : ℝ)
  have hParseval : ∑ x : Fin n → Bool, Matrix.vecMulVec (v x) (v x) = 1 := by
    ext S₁ S₂
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply, v]
    have hterm : ∀ x : Fin n → Bool,
        chi S₁.1 x / Real.sqrt (2 ^ n : ℝ) * (chi S₂.1 x / Real.sqrt (2 ^ n : ℝ)) =
          (chi S₁.1 x * chi S₂.1 x) / (2 ^ n : ℝ) := by
      intro x
      rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
    simp_rw [hterm, ← Finset.sum_div, sum_chi_mul]
    have h2n_ne : (2 ^ n : ℝ) ≠ 0 := by positivity
    by_cases h : S₁ = S₂
    · subst h; simp [div_self h2n_ne]
    · have hne : S₁.1 ≠ S₂.1 := fun h' => h (Subtype.ext h')
      simp [h, hne]
  have hm_pos : 0 < Fintype.card (Fin n → Bool) := by rw [hm_eq]; positivity
  obtain ⟨S₁, hS₁_card, hSS⟩ := spielman_srivastava_parseval v hParseval hm_pos (by omega)
  let f : (Fin n → Bool) → Bool := fun x => decide (x ∈ S₁)
  -- Convert `hSS` to the unnormalized HighDeg lower bound with `γ = d / (4 · 2^n)`
  set γ : ℝ := (Fintype.card D : ℝ) / (4 * (2 ^ n : ℝ))
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ ≤ 1 := by
    have hd_le_2n : Fintype.card D ≤ 2 ^ n := by
      rw [hd_eq]
      calc (HighDeg n T₀).card ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ _
        _ = 2 ^ n := by simp
    have hd_le_r : (Fintype.card D : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hd_le_2n
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    simp only [γ]
    rw [div_le_one (by positivity)]
    linarith
  have hQ : ∀ c : (Fin n → Bool) → ℝ, (∀ x, x ∉ S₁ → c x = 0) →
      γ * (2 ^ n : ℝ) * ∑ x ∈ S₁, (c x) ^ 2 ≤
        ∑ S ∈ HighDeg n T₀, (∑ x ∈ S₁, c x * chi S x) ^ 2 := by
    intro c hc
    have h1 := hSS c hc
    rw [hm_eq] at h1
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hrhs : ∑ S : D, (∑ x ∈ S₁, c x * v x S) ^ 2 =
        (∑ S ∈ HighDeg n T₀, (∑ x ∈ S₁, c x * chi S x) ^ 2) / (2 ^ n : ℝ) := by
      have hsub : ∀ S : D, (∑ x ∈ S₁, c x * v x S) ^ 2 =
          (∑ x ∈ S₁, c x * chi S.1 x) ^ 2 / (2 ^ n : ℝ) := by
        intro S
        simp only [v, ← mul_div_assoc, ← Finset.sum_div, div_pow, Real.sq_sqrt (le_of_lt h2n_pos)]
      simp_rw [hsub, ← Finset.sum_div]
      congr 1
      exact Finset.sum_coe_sort (HighDeg n T₀) (fun S => (∑ x ∈ S₁, c x * chi S x) ^ 2)
    rw [hrhs] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt h2n_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt h2n_pos)] at hmul
    simpa [γ, mul_assoc, mul_comm, mul_left_comm] using hmul
  -- Prove the lower bound for every `T`
  have hlb : ∀ T : ℕ, ComputesWithQueries n f T (1 / 12000) →
      (n : ℝ) / 2 + (1 / 4 : ℝ) * Real.sqrt (n : ℝ) ≤ (T : ℝ) := by
    intro T hT
    by_contra hlt
    push Not at hlt
    have hT_le : T ≤ T₀ := by
      exact Nat.le_floor (le_of_lt hlt)
    have herr := error_lb_of_highDeg_lb hT_le S₁ hγ0 hγ1 (by norm_num : (0 : ℝ) ≤ 1 / 12000) hQ hT
    -- `γ ≥ 1/96` and `S₁.card = d / 4 ≥ d / 5 ≥ 2^n / 120`
    have hd_r : (2 ^ n : ℝ) ≤ 24 * (Fintype.card D : ℝ) := by rwa [hd_eq]
    have h5r : Fintype.card D ≤ 5 * S₁.card := by
      rw [hS₁_card]
      omega
    have h5r_r : (Fintype.card D : ℝ) ≤ 5 * (S₁.card : ℝ) := by exact_mod_cast h5r
    have h120 : (2 ^ n : ℝ) ≤ 120 * (S₁.card : ℝ) := by linarith
    have h96 : (1 : ℝ) ≤ 96 * γ := by
      simp only [γ]
      have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      rw [mul_div_assoc', one_le_div (by positivity)]
      linarith
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hS1_nn : (0 : ℝ) ≤ (S₁.card : ℝ) := Nat.cast_nonneg _
    have hprod : (2 ^ n : ℝ) ≤ 11520 * (γ * (S₁.card : ℝ)) := by
      calc (2 ^ n : ℝ) ≤ 1 * (120 * (S₁.card : ℝ)) := by linarith
        _ ≤ (96 * γ) * (120 * (S₁.card : ℝ)) :=
              mul_le_mul_of_nonneg_right h96 (by positivity)
        _ = 11520 * (γ * (S₁.card : ℝ)) := by ring
    linarith
  refine ⟨f, hlb, ?_⟩
  have hne : {T : ℕ | ComputesWithQueries n f T (1 / 12000)}.Nonempty :=
    ⟨n, exists_alg_n_queries (by omega) f (by norm_num)⟩
  exact hlb (Q_eps n f (1 / 12000)) (Nat.sInf_mem hne)

end BooleanQuantumQueryLB
