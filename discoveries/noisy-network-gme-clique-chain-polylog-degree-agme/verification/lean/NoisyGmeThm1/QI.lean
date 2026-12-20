import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite-dimensional quantum information, LOCC ⊆ Separable, and Lemma 3.1

This module develops:
1. Density matrices (`IsDensity`), pure state projectors (`ketBra`), bipartite tensor products
   (`tensor`), arbitrary finite multipartite tensor products (`piTensor`, `piTensorRect`), and
   `Equiv`-reindexing (`reindexLin`).
2. Separable trace-preserving operations (`IsSepTP`) and finite-round adaptive LOCC (`IsLOCC`),
   with a direct structural-induction proof `IsLOCC.toSepTP : IsLOCC Φ → IsSepTP Φ`.
3. Lifting LOCC channels onto active subsystems (`IsLOCC.liftProd`).
4. Biseparability (`Biseparable`, defined as the closure of the convex hull of product states
   across nontrivial bipartitions — the strongest standard definition) and genuine multipartite
   entanglement (`GME`).
5. **Lemma 3.1** (average pair-fidelity witness): any biseparable `N`-partite state (`N ≥ 2`)
   satisfies `avgPairFid Λ ρ ≤ 1 - 1 / N` for any family of pair LOCC channels `Λ`.
-/

open scoped Matrix ComplexOrder BigOperators Kronecker MatrixOrder
open Matrix

namespace NoisyGmeThm1

/-! ## 1. Basic matrix primitives -/

section Basics

variable {α β γ δ : Type*}

/-- Pure-state rank-one operator `|v⟩⟨v|`. -/
def ketBra (v : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => v i * star (v j)

@[simp]
lemma ketBra_apply (v : α → ℂ) (i j : α) : ketBra v i j = v i * star (v j) := rfl

lemma ketBra_conjTranspose (v : α → ℂ) : (ketBra v)ᴴ = ketBra v := by
  ext i j
  simp [ketBra, mul_comm]

lemma ketBra_isHermitian (v : α → ℂ) : (ketBra v).IsHermitian :=
  ketBra_conjTranspose v

lemma ketBra_posSemidef [Fintype α] (v : α → ℂ) : (ketBra v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨ketBra_isHermitian v, fun x => ?_⟩
  have hval : star x ⬝ᵥ (ketBra v).mulVec x =
      star (∑ i, star (v i) * x i) * (∑ i, star (v i) * x i) := by
    simp only [dotProduct, mulVec, ketBra_apply, Finset.mul_sum, star_sum, star_mul',
      star_star, Finset.sum_mul, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hval]
  exact star_mul_self_nonneg _

lemma ketBra_trace [Fintype α] (v : α → ℂ) : (ketBra v).trace = ∑ i, v i * star (v i) := by
  simp [Matrix.trace, ketBra]

lemma ketBra_mul_vec [Fintype α] [Fintype β] (A : Matrix β α ℂ) (v : α → ℂ) :
    A * ketBra v * Aᴴ = ketBra (A.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, conjTranspose_apply, mulVec, dotProduct,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma trace_mul_ketBra [Fintype α] (ρ : Matrix α α ℂ) (v : α → ℂ) :
    (ρ * ketBra v).trace = star v ⬝ᵥ ρ.mulVec v := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, ketBra_apply, dotProduct, mulVec,
    Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma trace_mul_ketBra_re_nonneg [Fintype α] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    (v : α → ℂ) : 0 ≤ (ρ * ketBra v).trace.re := by
  rw [trace_mul_ketBra]
  exact (Complex.le_def.mp (hρ.dotProduct_mulVec_nonneg v)).1

lemma posSemidef_trace_mul_nonneg [Fintype α] [DecidableEq α] {A B : Matrix α α ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  let U := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let ev := hA.isHermitian.eigenvalues
  have hspec : A = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  rw [hspec, show U * diagonal (fun i => (ev i : ℂ)) * Uᴴ * B =
      (U * diagonal (fun i => (ev i : ℂ))) * (Uᴴ * B) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  set C := Uᴴ * B * U
  have hC : C.PosSemidef := by
    simpa [C] using hB.mul_mul_conjTranspose_same Uᴴ
  have htr : (diagonal (fun i => (ev i : ℂ)) * C).trace =
      ∑ i : α, (ev i : ℂ) * C i i := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [show Uᴴ * B * (U * diagonal (fun i => (ev i : ℂ))) = C * diagonal (fun i => (ev i : ℂ)) by
    simp only [C, Matrix.mul_assoc], Matrix.trace_mul_comm, htr]
  refine Finset.sum_nonneg fun i _ => ?_
  have hev : 0 ≤ ev i := hA.eigenvalues_nonneg i
  have hdiag : 0 ≤ C i i := by
    have := hC.dotProduct_mulVec_nonneg (Pi.single i 1)
    simpa [dotProduct, mulVec, Pi.single_apply] using this
  rw [Complex.le_def] at hdiag ⊢
  refine ⟨by simp [Complex.mul_re, hdiag.2.symm]; exact mul_nonneg hev hdiag.1,
          by simp [Complex.mul_im, hdiag.2.symm]⟩

lemma trace_mul_ketBra_re_le_trace [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (hρ : ρ.PosSemidef) {v : α → ℂ} (hv : ∑ i, (v i * star (v i)).re ≤ 1) :
    (ρ * ketBra v).trace.re ≤ ρ.trace.re := by
  have h1 : ((1 - ketBra v) : Matrix α α ℂ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_one.sub (ketBra_isHermitian v), fun x => ?_⟩
    rw [sub_mulVec, one_mulVec, dotProduct_sub]
    have hcs : (star x ⬝ᵥ (ketBra v).mulVec x).re ≤ (star x ⬝ᵥ x).re := by
      have hLHS : star x ⬝ᵥ (ketBra v).mulVec x =
          star (∑ i, star (v i) * x i) * (∑ i, star (v i) * x i) := by
        simp only [dotProduct, mulVec, ketBra_apply, Finset.mul_sum, star_sum, star_mul',
          star_star, Finset.sum_mul, Pi.star_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      have hre1 : (star x ⬝ᵥ (ketBra v).mulVec x).re = ‖∑ i, star (v i) * x i‖ ^ 2 := by
        rw [hLHS, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hre2 : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
        simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
      have hvn : ∑ i, ‖v i‖ ^ 2 ≤ 1 := by
        convert hv using 2 with i
        rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre1, hre2]
      calc ‖∑ i, star (v i) * x i‖ ^ 2
          ≤ (∑ i, ‖star (v i) * x i‖) ^ 2 := by
            gcongr; exact norm_sum_le _ _
        _ = (∑ i, ‖v i‖ * ‖x i‖) ^ 2 := by simp
        _ ≤ (∑ i, ‖v i‖ ^ 2) * (∑ i, ‖x i‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖x i‖)
        _ ≤ 1 * (∑ i, ‖x i‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hvn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = ∑ i, ‖x i‖ ^ 2 := one_mul _
    rw [Complex.le_def]
    refine ⟨by simp [Complex.sub_re]; linarith, ?_⟩
    have hH1 : (star x ⬝ᵥ x).im = 0 := by
      have := (Matrix.PosSemidef.one (n := α) (R := ℂ)).dotProduct_mulVec_nonneg x
      rw [one_mulVec] at this
      exact (Complex.le_def.mp this).2.symm
    have hH2 : (star x ⬝ᵥ (ketBra v).mulVec x).im = 0 :=
      (Complex.le_def.mp ((ketBra_posSemidef v).dotProduct_mulVec_nonneg x)).2.symm
    simp [Complex.sub_im, hH1, hH2]
  have htr : 0 ≤ (ρ * (1 - ketBra v)).trace.re :=
    (Complex.le_def.mp (posSemidef_trace_mul_nonneg hρ h1)).1
  rw [mul_sub, mul_one, trace_sub, Complex.sub_re] at htr
  linarith

/-- Density matrix: positive semidefinite with unit trace. -/
def IsDensity [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

lemma IsDensity.posSemidef [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (h : IsDensity ρ) : ρ.PosSemidef := h.1

lemma IsDensity.trace_eq_one [Fintype α] [DecidableEq α] {ρ : Matrix α α ℂ}
    (h : IsDensity ρ) : ρ.trace = 1 := h.2

/-- Reindexing a matrix along an equivalence `e : α ≃ β` as a `ℂ`-linear map. -/
def reindexLin (e : α ≃ β) : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun A := Matrix.reindex e e A
  map_add' A B := by ext i j; simp [Matrix.reindex_apply]
  map_smul' c A := by ext i j; simp [Matrix.reindex_apply]

@[simp]
lemma reindexLin_apply (e : α ≃ β) (A : Matrix α α ℂ) (i j : β) :
    reindexLin e A i j = A (e.symm i) (e.symm j) := rfl

lemma reindexLin_id (A : Matrix α α ℂ) : reindexLin (Equiv.refl α) A = A := by
  ext i j; rfl

lemma reindexLin_comp (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (reindexLin e₂).comp (reindexLin e₁) = reindexLin (e₁.trans e₂) := by
  ext A i j; rfl

lemma reindexLin_mul [Fintype α] [Fintype β] (e : α ≃ β) (A B : Matrix α α ℂ) :
    reindexLin e (A * B) = reindexLin e A * reindexLin e B := by
  ext i j
  simp only [reindexLin_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp (fun k => A (e.symm i) k * B k (e.symm j))).symm

lemma reindexLin_conjTranspose (e : α ≃ β) (A : Matrix α α ℂ) :
    (reindexLin e A)ᴴ = reindexLin e Aᴴ := by
  ext i j; rfl

lemma reindexLin_one [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    reindexLin e (1 : Matrix α α ℂ) = 1 := by
  ext i j
  simp [reindexLin_apply, Matrix.one_apply, e.symm.injective.eq_iff]

lemma reindexLin_trace [Fintype α] [Fintype β] (e : α ≃ β) (A : Matrix α α ℂ) :
    (reindexLin e A).trace = A.trace := by
  simp only [Matrix.trace, diag_apply, reindexLin_apply]
  exact e.symm.sum_comp (fun k => A k k)

lemma reindexLin_posSemidef [Fintype α] [Fintype β] (e : α ≃ β) {A : Matrix α α ℂ}
    (hA : A.PosSemidef) : (reindexLin e A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, reindexLin_conjTranspose, hA.1.eq], fun x => ?_⟩
  have heq : star x ⬝ᵥ (reindexLin e A).mulVec x =
      star (x ∘ e) ⬝ᵥ A.mulVec (x ∘ e) := by
    simp only [dotProduct, mulVec, reindexLin_apply, Function.comp_apply, Pi.star_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← e.sum_comp]
    simp
  rw [heq]
  exact hA.dotProduct_mulVec_nonneg (x ∘ e)

lemma reindexLin_isDensity [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {ρ : Matrix α α ℂ} (hρ : IsDensity ρ) : IsDensity (reindexLin e ρ) :=
  ⟨reindexLin_posSemidef e hρ.1, by rw [reindexLin_trace, hρ.2]⟩

/-- Bipartite matrix tensor product (Kronecker product). -/
def tensor (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) : Matrix (α × γ) (β × δ) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

@[simp]
lemma tensor_apply (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) (p : α × γ) (q : β × δ) :
    tensor A B p q = A p.1 q.1 * B p.2 q.2 := rfl

lemma tensor_mul {ε ζ : Type*} [Fintype β] [Fintype δ]
    (A₁ : Matrix α β ℂ) (B₁ : Matrix γ δ ℂ)
    (A₂ : Matrix β ε ℂ) (B₂ : Matrix δ ζ ℂ) :
    tensor A₁ B₁ * tensor A₂ B₂ = tensor (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨a, c⟩ ⟨e, z⟩
  simp only [Matrix.mul_apply, tensor_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  ring

lemma tensor_conjTranspose (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    (tensor A B)ᴴ = tensor Aᴴ Bᴴ := by
  ext ⟨b, d⟩ ⟨a, c⟩
  simp [tensor]

lemma tensor_one [DecidableEq α] [DecidableEq γ] :
    tensor (1 : Matrix α α ℂ) (1 : Matrix γ γ ℂ) = 1 := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  by_cases ha : a₁ = a₂ <;> by_cases hc : c₁ = c₂ <;> simp [tensor, Matrix.one_apply, ha, hc]

lemma tensor_trace [Fintype α] [Fintype γ] (A : Matrix α α ℂ) (B : Matrix γ γ ℂ) :
    (tensor A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, diag_apply, tensor_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma tensor_add_left (A₁ A₂ : Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    tensor (A₁ + A₂) B = tensor A₁ B + tensor A₂ B := by
  ext p q; simp [add_mul]

lemma tensor_add_right (A : Matrix α β ℂ) (B₁ B₂ : Matrix γ δ ℂ) :
    tensor A (B₁ + B₂) = tensor A B₁ + tensor A B₂ := by
  ext p q; simp [mul_add]

lemma tensor_smul_left (c : ℂ) (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    tensor (c • A) B = c • tensor A B := by
  ext p q; simp [mul_assoc]

lemma tensor_smul_right (c : ℂ) (A : Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    tensor A (c • B) = c • tensor A B := by
  ext p q; simp [mul_left_comm]

lemma tensor_sum_left {ι : Type*} (s : Finset ι) (A : ι → Matrix α β ℂ) (B : Matrix γ δ ℂ) :
    tensor (∑ i ∈ s, A i) B = ∑ i ∈ s, tensor (A i) B := by
  ext p q; simp [Finset.sum_mul]

lemma tensor_sum_right {ι : Type*} (s : Finset ι) (A : Matrix α β ℂ) (B : ι → Matrix γ δ ℂ) :
    tensor A (∑ i ∈ s, B i) = ∑ i ∈ s, tensor A (B i) := by
  ext p q; simp [Finset.mul_sum]

lemma tensor_posSemidef [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    {A : Matrix α α ℂ} {B : Matrix γ γ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (tensor A B).PosSemidef := by
  change (A ⊗ₖ B).PosSemidef
  exact Matrix.PosSemidef.kronecker hA hB

lemma tensor_isDensity [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
    {A : Matrix α α ℂ} {B : Matrix γ γ ℂ}
    (hA : IsDensity A) (hB : IsDensity B) : IsDensity (tensor A B) :=
  ⟨tensor_posSemidef hA.1 hB.1, by rw [tensor_trace, hA.2, hB.2, mul_one]⟩

/-- Multipartite rectangular tensor product `⊗_{i : ι} K i`. -/
def piTensorRect {ι : Type*} [Fintype ι] {H₁ H₂ : ι → Type*}
    (K : ∀ i, Matrix (H₁ i) (H₂ i) ℂ) :
    Matrix (∀ i, H₁ i) (∀ i, H₂ i) ℂ :=
  Matrix.of fun x y => ∏ i, K i (x i) (y i)

/-- Multipartite square tensor product `⊗_{i : ι} A i`. -/
abbrev piTensor {ι : Type*} [Fintype ι] {H : ι → Type*}
    (A : ∀ i, Matrix (H i) (H i) ℂ) :
    Matrix (∀ i, H i) (∀ i, H i) ℂ :=
  piTensorRect A

@[simp]
lemma piTensorRect_apply {ι : Type*} [Fintype ι] {H₁ H₂ : ι → Type*}
    (K : ∀ i, Matrix (H₁ i) (H₂ i) ℂ) (x : ∀ i, H₁ i) (y : ∀ i, H₂ i) :
    piTensorRect K x y = ∏ i, K i (x i) (y i) := rfl

lemma piTensorRect_conjTranspose {ι : Type*} [Fintype ι] {H₁ H₂ : ι → Type*}
    (K : ∀ i, Matrix (H₁ i) (H₂ i) ℂ) :
    (piTensorRect K)ᴴ = piTensorRect (fun i => (K i)ᴴ) := by
  ext x y
  simp [piTensorRect]

lemma piTensorRect_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {H₁ H₂ H₃ : ι → Type*}
    [∀ i, Fintype (H₂ i)]
    (K : ∀ i, Matrix (H₁ i) (H₂ i) ℂ) (L : ∀ i, Matrix (H₂ i) (H₃ i) ℂ) :
    piTensorRect K * piTensorRect L = piTensorRect (fun i => K i * L i) := by
  ext x z
  simp only [Matrix.mul_apply, piTensorRect_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => K i (x i) y * L i y (z i))).symm

lemma piTensor_one {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*}
    [∀ i, DecidableEq (H i)] :
    piTensor (fun i => (1 : Matrix (H i) (H i) ℂ)) = 1 := by
  ext x y
  simp only [piTensorRect_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    have ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma piTensor_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*}
    [∀ i, Fintype (H i)] (A : ∀ i, Matrix (H i) (H i) ℂ) :
    (piTensor A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, diag_apply, piTensorRect_apply]
  exact (Fintype.prod_sum (fun i y => A i y y)).symm

lemma piTensor_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*}
    [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    {A : ∀ i, Matrix (H i) (H i) ℂ} (hA : ∀ i, (A i).PosSemidef) :
    (piTensor A).PosSemidef := by
  classical
  have hgen : ∀ (s : Finset ι), (piTensor (fun i : {i // i ∈ s} => A i.1)).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : piTensor (fun i : {i // i ∈ (∅ : Finset ι)} => A i.1) = 1 := by
        ext x y
        have hxy : x = y := funext fun i => (Finset.notMem_empty i.1 i.2).elim
        subst hxy
        simp [piTensorRect_apply, Matrix.one_apply]
      rw [h1]
      exact Matrix.PosSemidef.one
    | @insert a s ha ih =>
      let e : (∀ i : {i // i ∈ insert a s}, H i.1) ≃
          H a × (∀ i : {i // i ∈ s}, H i.1) :=
        { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
              fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i =>
            if h : i.1 = a then cast (by rw [h]) p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun f => funext fun ⟨i, hi⟩ => by
            by_cases h : i = a
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨x, g⟩ => Prod.ext (by simp) (funext fun i => by
            have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
            simp [hne]) }
      have heq : piTensor (fun i : {i // i ∈ insert a s} => A i.1) =
          reindexLin e.symm (tensor (A a) (piTensor (fun i : {i // i ∈ s} => A i.1))) := by
        ext x y
        simp only [piTensorRect_apply, reindexLin_apply, Equiv.symm_symm, tensor_apply]
        let e' : {i // i ∈ insert a s} ≃ Option {i // i ∈ s} :=
          { toFun := fun i =>
              if h : i.1 = a then none
              else some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
            invFun := fun o =>
              match o with
              | none => ⟨a, Finset.mem_insert_self a s⟩
              | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
            left_inv := fun ⟨i, hi⟩ => by
              by_cases h : i = a
              · subst h; simp
              · simp [h]
            right_inv := fun o => by
              cases o with
              | none => simp
              | some i =>
                have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
                simp [hne] }
        rw [← e'.symm.prod_comp, Fintype.prod_option]
        rfl
      rw [heq]
      exact reindexLin_posSemidef e.symm (tensor_posSemidef (hA a) ih)
  let eAll : (∀ i, H i) ≃ (∀ i : {i // i ∈ (Finset.univ : Finset ι)}, H i.1) :=
    { toFun := fun f i => f i.1
      invFun := fun g i => g ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have heq : piTensor A = reindexLin eAll.symm
      (piTensor (fun i : {i // i ∈ (Finset.univ : Finset ι)} => A i.1)) := by
    ext x y
    simp only [piTensorRect_apply, reindexLin_apply, Equiv.symm_symm, eAll]
    exact (Finset.prod_coe_sort Finset.univ (fun i => A i (x i) (y i))).symm
  rw [heq]
  exact reindexLin_posSemidef eAll.symm (hgen Finset.univ)

lemma piTensor_isDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ι → Type*}
    [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    {A : ∀ i, Matrix (H i) (H i) ℂ} (hA : ∀ i, IsDensity (A i)) :
    IsDensity (piTensor A) :=
  ⟨piTensor_posSemidef (fun i => (hA i).1), by
    rw [piTensor_trace]
    simp [fun i => (hA i).2]⟩

/-- Splitting a multipartite rectangular tensor product along a predicate `p : ι → Prop`. -/
lemma piTensorRect_split {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    {H₁ H₂ : ι → Type*} (K : ∀ i, Matrix (H₁ i) (H₂ i) ℂ)
    (x : ∀ i, H₁ i) (y : ∀ i, H₂ i) :
    piTensorRect K x y =
      tensor (piTensorRect (fun i : {i // p i} => K i.1))
             (piTensorRect (fun i : {i // ¬ p i} => K i.1))
             (Equiv.piEquivPiSubtypeProd p H₁ x)
             (Equiv.piEquivPiSubtypeProd p H₂ y) := by
  simp only [piTensorRect_apply, tensor_apply, Equiv.piEquivPiSubtypeProd_apply]
  exact (Fintype.prod_subtype_mul_prod_subtype p (fun i => K i (x i) (y i))).symm

/-- Reindexing a multipartite tensor product along fiber equivalences. -/
lemma piTensor_reindex_fiber {ι : Type*} [Fintype ι]
    {H₁ H₂ : ι → Type*} (e : ∀ i, H₁ i ≃ H₂ i) (A : ∀ i, Matrix (H₁ i) (H₁ i) ℂ) :
    reindexLin (Equiv.piCongrRight e) (piTensor A) =
      piTensor (fun i => reindexLin (e i) (A i)) := by
  ext x y
  simp [reindexLin_apply, piTensorRect_apply, Equiv.piCongrRight]

/-- Updating a single factor of a type family. -/
def updType {V : Type} [DecidableEq V] (H : V → Type) (v₀ : V) (T : Type) (v : V) : Type :=
  if v = v₀ then T else H v

instance updTypeFintype {V : Type} [DecidableEq V] (H : V → Type) (v₀ : V) (T : Type)
    [∀ v, Fintype (H v)] [Fintype T] (v : V) : Fintype (updType H v₀ T v) := by
  unfold updType; split_ifs <;> infer_instance

instance updTypeDecidableEq {V : Type} [DecidableEq V] (H : V → Type) (v₀ : V) (T : Type)
    [∀ v, DecidableEq (H v)] [DecidableEq T] (v : V) : DecidableEq (updType H v₀ T v) := by
  unfold updType; split_ifs <;> infer_instance

/-- Cast helper from `updType H v₀ T v` to `T` when `v = v₀`. -/
def updGetT {V : Type} [DecidableEq V] {H : V → Type} {v₀ : V} {T : Type} {v : V}
    (h : v = v₀) (x : updType H v₀ T v) : T :=
  cast (by simp [updType, h]) x

/-- Cast helper from `updType H v₀ T v` to `H v` when `v ≠ v₀`. -/
def updGetH {V : Type} [DecidableEq V] {H : V → Type} {v₀ : V} {T : Type} {v : V}
    (h : v ≠ v₀) (x : updType H v₀ T v) : H v :=
  cast (by simp [updType, h]) x

/-- Local Kraus tuple acting by `M` at party `v₀` and by `1` at all other parties. -/
def localKrausTuple {V : Type} [DecidableEq V] {H : V → Type}
    [∀ v, DecidableEq (H v)] (v₀ : V) {T : Type}
    (M : Matrix T (H v₀) ℂ) (v : V) : Matrix (updType H v₀ T v) (H v) ℂ :=
  Matrix.of fun x y =>
    if h : v = v₀ then
      M (updGetT h x) (cast (by rw [h]) y)
    else
      if updGetH h x = y then 1 else 0

lemma localKrausTuple_sum_conj_mul {V : Type} [Fintype V] [DecidableEq V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    (v₀ : V) {T κ : Type} [Fintype T] [DecidableEq T] [Fintype κ]
    (M : κ → Matrix T (H v₀) ℂ) (hTP : ∑ k : κ, (M k)ᴴ * M k = 1) :
    ∑ k : κ, (piTensorRect (localKrausTuple v₀ (M k)))ᴴ *
      piTensorRect (localKrausTuple v₀ (M k)) = 1 := by
  have hmul : ∀ k : κ,
      (piTensorRect (localKrausTuple v₀ (M k)))ᴴ * piTensorRect (localKrausTuple v₀ (M k)) =
      piTensor (fun v => (localKrausTuple v₀ (M k) v)ᴴ * localKrausTuple v₀ (M k) v) := by
    intro k
    rw [piTensorRect_conjTranspose, piTensorRect_mul]
  simp_rw [hmul]
  have hcoord : ∀ (k : κ) (v : V),
      (localKrausTuple v₀ (M k) v)ᴴ * localKrausTuple v₀ (M k) v =
      if h : v = v₀ then
        Matrix.of fun y₁ y₂ => ((M k)ᴴ * M k) (cast (by rw [h]) y₁) (cast (by rw [h]) y₂)
      else 1 := by
    intro k v
    by_cases h : v = v₀
    · subst h
      ext y₁ y₂
      rw [dif_pos rfl]
      let e : updType H v T v ≃ T := Equiv.cast (by simp [updType])
      simp only [Matrix.mul_apply, conjTranspose_apply, localKrausTuple, of_apply,
        dif_pos rfl, cast_eq]
      exact e.sum_comp (fun t => star (M k t y₁) * M k t y₂)
    · ext y₁ y₂
      rw [dif_neg h]
      let e : updType H v₀ T v ≃ H v := Equiv.cast (by simp [updType, h])
      simp only [Matrix.mul_apply, conjTranspose_apply, localKrausTuple, of_apply,
        dite_eq_right h, Matrix.one_apply]
      rw [← e.symm.sum_comp]
      have hsimp : ∀ x : H v, updGetH h (e.symm x) = x := fun x => by
        change cast _ (cast _ x) = x; rw [cast_cast, cast_eq]
      simp_rw [hsimp]
      rw [Finset.sum_eq_single y₁]
      · simp [eq_comm]
      · intro x _ hx; simp [hx]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
  simp_rw [hcoord]
  ext x y
  simp only [Matrix.sum_apply, piTensorRect_apply]
  have hprod_eq : ∀ k : κ,
      (∏ v : V, (if h : v = v₀ then
          Matrix.of fun y₁ y₂ => ((M k)ᴴ * M k) (cast (by rw [h]) y₁) (cast (by rw [h]) y₂)
        else (1 : Matrix (H v) (H v) ℂ)) (x v) (y v)) =
      ((M k)ᴴ * M k) (x v₀) (y v₀) *
      ∏ v ∈ Finset.univ.erase v₀, (1 : Matrix (H v) (H v) ℂ) (x v) (y v) := by
    intro k
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun v hv => ?_
      simp [Finset.ne_of_mem_erase hv]
  simp_rw [hprod_eq, ← Finset.sum_mul]
  have hsum : ∑ k : κ, ((M k)ᴴ * M k) (x v₀) (y v₀) =
      (1 : Matrix (H v₀) (H v₀) ℂ) (x v₀) (y v₀) := by
    simpa [Matrix.sum_apply] using congr_fun (congr_fun hTP (x v₀)) (y v₀)
  rw [hsum]
  have hprod1 : (1 : Matrix (H v₀) (H v₀) ℂ) (x v₀) (y v₀) *
      ∏ v ∈ Finset.univ.erase v₀, (1 : Matrix (H v) (H v) ℂ) (x v) (y v) =
      ∏ v : V, (1 : Matrix (H v) (H v) ℂ) (x v) (y v) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
  rw [hprod1]
  simpa [piTensorRect_apply] using congr_fun (congr_fun (piTensor_one (ι := V) (H := H)) x) y

/-- Apply a local operator `M` at party `v₀` as a `ℂ`-linear map on density matrices. -/
def localConjLin {V : Type} [Fintype V] [DecidableEq V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    (v₀ : V) {T : Type} [Fintype T] [DecidableEq T]
    (M : Matrix T (H v₀) ℂ) :
    Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ]
      Matrix (∀ v, updType H v₀ T v) (∀ v, updType H v₀ T v) ℂ where
  toFun ρ := piTensorRect (localKrausTuple v₀ M) * ρ * (piTensorRect (localKrausTuple v₀ M))ᴴ
  map_add' ρ σ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Local quantum instrument at `v₀` followed by broadcasting outcome `k : κ` and running `next k`. -/
def loccBind {V : Type} [Fintype V] [DecidableEq V] {H H' : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    (v₀ : V) {κ T : Type} [Fintype κ] [Fintype T] [DecidableEq T]
    (M : κ → Matrix T (H v₀) ℂ)
    (next : κ → (Matrix (∀ v, updType H v₀ T v) (∀ v, updType H v₀ T v) ℂ →ₗ[ℂ]
      Matrix (∀ v, H' v) (∀ v, H' v) ℂ)) :
    Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ] Matrix (∀ v, H' v) (∀ v, H' v) ℂ :=
  ∑ k : κ, (next k).comp (localConjLin v₀ (M k))

/-- Local CPTP channel at party `v₀` (no classical broadcast needed). -/
def localCPTP {V : Type} [Fintype V] [DecidableEq V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    (v₀ : V) {κ T : Type} [Fintype κ] [Fintype T] [DecidableEq T]
    (M : κ → Matrix T (H v₀) ℂ) :
    Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ]
      Matrix (∀ v, updType H v₀ T v) (∀ v, updType H v₀ T v) ℂ :=
  loccBind v₀ M (fun _ => LinearMap.id)

/-! ## 2. Separable TP operations and finite-round LOCC -/

/-- Trace-preserving separable operation: Kraus operators are pure tensor products across `V`. -/
def IsSepTP {V : Type} [Fintype V] [DecidableEq V] {H H' : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    [∀ v, Fintype (H' v)] [∀ v, DecidableEq (H' v)]
    (Φ : Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ] Matrix (∀ v, H' v) (∀ v, H' v) ℂ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (K : α → ∀ v, Matrix (H' v) (H v) ℂ),
    (∀ ρ, Φ ρ = ∑ a : α, piTensorRect (K a) * ρ * (piTensorRect (K a))ᴴ) ∧
    (∑ a : α, (piTensorRect (K a))ᴴ * piTensorRect (K a) = 1)

lemma IsSepTP.trace_preserving {V : Type} [Fintype V] [DecidableEq V] {H H' : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    [∀ v, Fintype (H' v)] [∀ v, DecidableEq (H' v)]
    {Φ : Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ] Matrix (∀ v, H' v) (∀ v, H' v) ℂ}
    (hΦ : IsSepTP Φ) (ρ : Matrix (∀ v, H v) (∀ v, H v) ℂ) :
    (Φ ρ).trace = ρ.trace := by
  rcases hΦ with ⟨α, _, K, hrep, hTP⟩
  rw [hrep ρ, trace_sum]
  calc ∑ a : α, (piTensorRect (K a) * ρ * (piTensorRect (K a))ᴴ).trace
      = ∑ a : α, ((piTensorRect (K a))ᴴ * piTensorRect (K a) * ρ).trace := by
        refine Finset.sum_congr rfl fun a _ => by rw [Matrix.trace_mul_cycle]
    _ = ((∑ a : α, (piTensorRect (K a))ᴴ * piTensorRect (K a)) * ρ).trace := by
        rw [Finset.sum_mul, trace_sum]
    _ = ρ.trace := by rw [hTP, one_mul]

lemma IsSepTP.posSemidef {V : Type} [Fintype V] [DecidableEq V] {H H' : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    [∀ v, Fintype (H' v)] [∀ v, DecidableEq (H' v)]
    {Φ : Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ] Matrix (∀ v, H' v) (∀ v, H' v) ℂ}
    (hΦ : IsSepTP Φ) {ρ : Matrix (∀ v, H v) (∀ v, H v) ℂ} (hρ : ρ.PosSemidef) :
    (Φ ρ).PosSemidef := by
  rcases hΦ with ⟨α, _, K, hrep, _⟩
  rw [hrep ρ]
  exact Finset.sum_induction _ (fun M : Matrix (∀ v, H' v) (∀ v, H' v) ℂ => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero (fun a _ => hρ.mul_mul_conjTranspose_same (piTensorRect (K a)))

lemma IsSepTP.isDensity {V : Type} [Fintype V] [DecidableEq V] {H H' : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    [∀ v, Fintype (H' v)] [∀ v, DecidableEq (H' v)]
    {Φ : Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ] Matrix (∀ v, H' v) (∀ v, H' v) ℂ}
    (hΦ : IsSepTP Φ) {ρ : Matrix (∀ v, H v) (∀ v, H v) ℂ} (hρ : IsDensity ρ) :
    IsDensity (Φ ρ) :=
  ⟨hΦ.posSemidef hρ.1, by rw [hΦ.trace_preserving, hρ.2]⟩

/-- Finite-round adaptive LOCC channels on multipartite parties `V`. -/
inductive IsLOCC {V : Type} [Fintype V] [DecidableEq V] :
    ∀ {H H' : V → Type} [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
      [∀ v, Fintype (H' v)] [∀ v, DecidableEq (H' v)],
      (Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ] Matrix (∀ v, H' v) (∀ v, H' v) ℂ) → Prop
  | id {H : V → Type} [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)] :
      IsLOCC (LinearMap.id : Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ]
        Matrix (∀ v, H v) (∀ v, H v) ℂ)
  | reindex {H H' : V → Type} [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
      [∀ v, Fintype (H' v)] [∀ v, DecidableEq (H' v)]
      (e : ∀ v, H v ≃ H' v) :
      IsLOCC (reindexLin (Equiv.piCongrRight e))
  | comp {H₁ H₂ H₃ : V → Type}
      [∀ v, Fintype (H₁ v)] [∀ v, DecidableEq (H₁ v)]
      [∀ v, Fintype (H₂ v)] [∀ v, DecidableEq (H₂ v)]
      [∀ v, Fintype (H₃ v)] [∀ v, DecidableEq (H₃ v)]
      {Φ : Matrix (∀ v, H₁ v) (∀ v, H₁ v) ℂ →ₗ[ℂ] Matrix (∀ v, H₂ v) (∀ v, H₂ v) ℂ}
      {Ψ : Matrix (∀ v, H₂ v) (∀ v, H₂ v) ℂ →ₗ[ℂ] Matrix (∀ v, H₃ v) (∀ v, H₃ v) ℂ} :
      IsLOCC Φ → IsLOCC Ψ → IsLOCC (Ψ.comp Φ)
  | measBroadcast {H H' : V → Type}
      [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
      [∀ v, Fintype (H' v)] [∀ v, DecidableEq (H' v)]
      (v₀ : V) {κ T : Type} [Fintype κ] [Fintype T] [DecidableEq T]
      (M : κ → Matrix T (H v₀) ℂ)
      (hTP : ∑ k : κ, (M k)ᴴ * M k = 1)
      (next : κ → (Matrix (∀ v, updType H v₀ T v) (∀ v, updType H v₀ T v) ℂ →ₗ[ℂ]
        Matrix (∀ v, H' v) (∀ v, H' v) ℂ))
      (hnext : ∀ k : κ, IsLOCC (next k)) :
      IsLOCC (loccBind v₀ M next)

/-- Every finite-round LOCC channel is a trace-preserving separable operation
(structural induction; no external theorem required). -/
theorem IsLOCC.toSepTP {V : Type} [Fintype V] [DecidableEq V]
    {H H' : V → Type} [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    [∀ v, Fintype (H' v)] [∀ v, DecidableEq (H' v)]
    {Φ : Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ] Matrix (∀ v, H' v) (∀ v, H' v) ℂ}
    (hΦ : IsLOCC Φ) : IsSepTP Φ := by
  induction hΦ with
  | @id H =>
    refine ⟨Unit, inferInstance, fun _ _ => 1, ?_, ?_⟩
    · intro ρ; simp [piTensor_one]
    · simp [piTensor_one]
  | @reindex H H' _ _ _ _ e =>
    let K : ∀ v, Matrix (H' v) (H v) ℂ :=
      fun v => Matrix.of fun y x => if y = e v x then 1 else 0
    have hK : ∀ ρ, reindexLin (Equiv.piCongrRight e) ρ =
        piTensorRect K * ρ * (piTensorRect K)ᴴ := by
      intro ρ
      ext y₁ y₂
      simp only [reindexLin_apply, Matrix.mul_apply, piTensorRect_apply, conjTranspose_apply, K,
        of_apply]
      have hterm : ∀ x₁ : ∀ v, H v,
          (∏ v, if y₁ v = e v (x₁ v) then (1 : ℂ) else 0) =
            if x₁ = (Equiv.piCongrRight e).symm y₁ then 1 else 0 := by
        intro x₁
        by_cases hx : x₁ = (Equiv.piCongrRight e).symm y₁
        · subst hx; simp
        · rw [ite_eq_right hx]
          have ⟨v, hv⟩ : ∃ v, y₁ v ≠ e v (x₁ v) := by
            by_contra hall; push Not at hall
            exact hx (funext fun v => by simp [Equiv.piCongrRight, hall v])
          exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)
      have hterm' : ∀ x₂ : ∀ v, H v,
          star (∏ v, if y₂ v = e v (x₂ v) then (1 : ℂ) else 0) =
            if x₂ = (Equiv.piCongrRight e).symm y₂ then 1 else 0 := by
        intro x₂
        by_cases hx : x₂ = (Equiv.piCongrRight e).symm y₂
        · subst hx; simp
        · rw [ite_eq_right hx]
          have ⟨v, hv⟩ : ∃ v, y₂ v ≠ e v (x₂ v) := by
            by_contra hall; push Not at hall
            exact hx (funext fun v => by simp [Equiv.piCongrRight, hall v])
          rw [Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv), star_zero]
      rw [Finset.sum_eq_single ((Equiv.piCongrRight e).symm y₂)]
      · rw [hterm' ((Equiv.piCongrRight e).symm y₂), ite_eq_left rfl, mul_one,
          Finset.sum_eq_single ((Equiv.piCongrRight e).symm y₁)]
        · rw [hterm ((Equiv.piCongrRight e).symm y₁), ite_eq_left rfl, one_mul]
        · intro x₁ _ hx₁; rw [hterm x₁, ite_eq_right hx₁, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x₂ _ hx₂; rw [hterm' x₂, ite_eq_right hx₂, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    refine ⟨Unit, inferInstance, fun _ => K, fun ρ => by simp [hK ρ], ?_⟩
    simp only [Fintype.univ_punit, Finset.sum_singleton, piTensorRect_conjTranspose]
    rw [piTensorRect_mul]
    have h1 : ∀ v, (K v)ᴴ * K v = 1 := by
      intro v; ext x₁ x₂
      simp [K, Matrix.mul_apply, Matrix.one_apply, (e v).injective.eq_iff, eq_comm]
    simp_rw [h1]
    exact piTensor_one
  | @comp H₁ H₂ H₃ _ _ _ _ _ _ Φ Ψ _ _ ihΦ ihΨ =>
    rcases ihΦ with ⟨α, _, K, hKrep, hKTP⟩
    rcases ihΨ with ⟨β, _, L, hLrep, hLTP⟩
    refine ⟨β × α, inferInstance, fun p v => L p.1 v * K p.2 v, ?_, ?_⟩
    · intro ρ
      simp only [LinearMap.comp_apply, hLrep, hKrep, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← piTensorRect_mul (L b) (K a), conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    · simp_rw [Fintype.sum_prod_type]
      calc ∑ b : β, ∑ a : α, (piTensorRect (fun v => L b v * K a v))ᴴ *
              piTensorRect (fun v => L b v * K a v)
          = ∑ b : β, ∑ a : α, (piTensorRect (K a))ᴴ * (piTensorRect (L b))ᴴ *
              (piTensorRect (L b) * piTensorRect (K a)) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            rw [← piTensorRect_mul (L b) (K a), conjTranspose_mul]
        _ = ∑ a : α, (piTensorRect (K a))ᴴ *
              (∑ b : β, (piTensorRect (L b))ᴴ * piTensorRect (L b)) * piTensorRect (K a) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [Matrix.mul_assoc]
        _ = ∑ a : α, (piTensorRect (K a))ᴴ * piTensorRect (K a) := by
            simp [hLTP]
        _ = 1 := hKTP
  | @measBroadcast H H' _ _ _ _ v₀ κ T _ _ _ M hTP next _ ih =>
    choose α hfin L hLrep hLTP using ih
    let _ : ∀ k : κ, Fintype (α k) := hfin
    refine ⟨Σ k : κ, α k, inferInstance,
      fun p v => L p.1 p.2 v * localKrausTuple v₀ (M p.1) v, ?_, ?_⟩
    · intro ρ
      simp only [loccBind, LinearMap.sum_apply, LinearMap.comp_apply, localConjLin,
        LinearMap.coe_mk, AddHom.coe_mk, hLrep, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
      rw [← piTensorRect_mul (L k a) (localKrausTuple v₀ (M k)), conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    · rw [Fintype.sum_sigma]
      calc ∑ k : κ, ∑ a : α k,
            (piTensorRect (fun v => L k a v * localKrausTuple v₀ (M k) v))ᴴ *
              piTensorRect (fun v => L k a v * localKrausTuple v₀ (M k) v)
          = ∑ k : κ, ∑ a : α k,
            (piTensorRect (localKrausTuple v₀ (M k)))ᴴ * (piTensorRect (L k a))ᴴ *
              (piTensorRect (L k a) * piTensorRect (localKrausTuple v₀ (M k))) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
            rw [← piTensorRect_mul (L k a) (localKrausTuple v₀ (M k)), conjTranspose_mul]
        _ = ∑ k : κ, (piTensorRect (localKrausTuple v₀ (M k)))ᴴ *
              (∑ a : α k, (piTensorRect (L k a))ᴴ * piTensorRect (L k a)) *
              piTensorRect (localKrausTuple v₀ (M k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Matrix.mul_assoc]
        _ = ∑ k : κ, (piTensorRect (localKrausTuple v₀ (M k)))ᴴ *
              piTensorRect (localKrausTuple v₀ (M k)) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hLTP k, Matrix.mul_one]
        _ = 1 := localKrausTuple_sum_conj_mul v₀ M hTP

lemma IsLOCC.localCPTP_isLOCC {V : Type} [Fintype V] [DecidableEq V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    (v₀ : V) {κ T : Type} [Fintype κ] [Fintype T] [DecidableEq T]
    (M : κ → Matrix T (H v₀) ℂ) (hTP : ∑ k : κ, (M k)ᴴ * M k = 1) :
    IsLOCC (localCPTP v₀ M) :=
  IsLOCC.measBroadcast v₀ M hTP (fun _ => LinearMap.id) (fun _ => IsLOCC.id)

lemma IsLOCC.trace_preserving {V : Type} [Fintype V] [DecidableEq V]
    {H H' : V → Type} [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    [∀ v, Fintype (H' v)] [∀ v, DecidableEq (H' v)]
    {Φ : Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ] Matrix (∀ v, H' v) (∀ v, H' v) ℂ}
    (hΦ : IsLOCC Φ) (ρ : Matrix (∀ v, H v) (∀ v, H v) ℂ) :
    (Φ ρ).trace = ρ.trace :=
  hΦ.toSepTP.trace_preserving ρ

lemma IsLOCC.posSemidef {V : Type} [Fintype V] [DecidableEq V]
    {H H' : V → Type} [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    [∀ v, Fintype (H' v)] [∀ v, DecidableEq (H' v)]
    {Φ : Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ] Matrix (∀ v, H' v) (∀ v, H' v) ℂ}
    (hΦ : IsLOCC Φ) {ρ : Matrix (∀ v, H v) (∀ v, H v) ℂ} (hρ : ρ.PosSemidef) :
    (Φ ρ).PosSemidef :=
  hΦ.toSepTP.posSemidef hρ

lemma IsLOCC.isDensity {V : Type} [Fintype V] [DecidableEq V]
    {H H' : V → Type} [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    [∀ v, Fintype (H' v)] [∀ v, DecidableEq (H' v)]
    {Φ : Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ] Matrix (∀ v, H' v) (∀ v, H' v) ℂ}
    (hΦ : IsLOCC Φ) {ρ : Matrix (∀ v, H v) (∀ v, H v) ℂ} (hρ : IsDensity ρ) :
    IsDensity (Φ ρ) :=
  hΦ.toSepTP.isDensity hρ

/-! ## 3. Lifting LOCC onto a subsystem (passive ancilla/reference B) -/

/-- Equivalence splitting `∀ v, A v × B v` into `(∀ v, A v) × (∀ v, B v)`. -/
def piProdEquiv {V : Type} (A B : V → Type) :
    (∀ v, A v × B v) ≃ (∀ v, A v) × (∀ v, B v) :=
  Equiv.arrowProdEquivProdArrow (α := V) _ _

/-- Lift a linear channel `Φ` on `A` to `Φ ⊗ id_B` on `fun v => A v × B v`. -/
def liftProd {V : Type} [Fintype V] [DecidableEq V]
    {A A' B : V → Type}
    [∀ v, Fintype (A v)] [∀ v, Fintype (A' v)] [∀ v, Fintype (B v)]
    (Φ : Matrix (∀ v, A v) (∀ v, A v) ℂ →ₗ[ℂ] Matrix (∀ v, A' v) (∀ v, A' v) ℂ) :
    Matrix (∀ v, A v × B v) (∀ v, A v × B v) ℂ →ₗ[ℂ]
      Matrix (∀ v, A' v × B v) (∀ v, A' v × B v) ℂ where
  toFun ρ :=
    let σ := reindexLin (piProdEquiv A B) ρ
    reindexLin (piProdEquiv A' B).symm <|
      Matrix.of fun (a₁, b₁) (a₂, b₂) =>
        Φ (Matrix.of fun x₁ x₂ => σ (x₁, b₁) (x₂, b₂)) a₁ a₂
  map_add' ρ₁ ρ₂ := by
    ext p q
    have h : (Matrix.of fun (x₁ x₂ : ∀ v, A v) =>
        (ρ₁ + ρ₂) (fun v => (x₁ v, (p v).2)) (fun v => (x₂ v, (q v).2))) =
        (Matrix.of fun (x₁ x₂ : ∀ v, A v) => ρ₁ (fun v => (x₁ v, (p v).2)) (fun v => (x₂ v, (q v).2))) +
        (Matrix.of fun (x₁ x₂ : ∀ v, A v) => ρ₂ (fun v => (x₁ v, (p v).2)) (fun v => (x₂ v, (q v).2))) := rfl
    change Φ (Matrix.of fun (x₁ x₂ : ∀ v, A v) =>
        (ρ₁ + ρ₂) (fun v => (x₁ v, (p v).2)) (fun v => (x₂ v, (q v).2))) _ _ = _
    rw [h, map_add]; rfl
  map_smul' c ρ := by
    ext p q
    have h : (Matrix.of fun (x₁ x₂ : ∀ v, A v) =>
        (c • ρ) (fun v => (x₁ v, (p v).2)) (fun v => (x₂ v, (q v).2))) =
        c • (Matrix.of fun (x₁ x₂ : ∀ v, A v) => ρ (fun v => (x₁ v, (p v).2)) (fun v => (x₂ v, (q v).2))) := rfl
    change Φ (Matrix.of fun (x₁ x₂ : ∀ v, A v) =>
        (c • ρ) (fun v => (x₁ v, (p v).2)) (fun v => (x₂ v, (q v).2))) _ _ = _
    rw [h, map_smul]; rfl

lemma liftProd_apply {V : Type} [Fintype V] [DecidableEq V]
    {A A' B : V → Type}
    [∀ v, Fintype (A v)] [∀ v, Fintype (A' v)] [∀ v, Fintype (B v)]
    (Φ : Matrix (∀ v, A v) (∀ v, A v) ℂ →ₗ[ℂ] Matrix (∀ v, A' v) (∀ v, A' v) ℂ)
    (ρ : Matrix (∀ v, A v × B v) (∀ v, A v × B v) ℂ)
    (p q : ∀ v, A' v × B v) :
    liftProd Φ ρ p q =
      Φ (Matrix.of fun (x₁ x₂ : ∀ v, A v) =>
          ρ (fun v => (x₁ v, (p v).2)) (fun v => (x₂ v, (q v).2)))
        (fun v => (p v).1) (fun v => (q v).1) := rfl

lemma liftProd_id {V : Type} [Fintype V] [DecidableEq V]
    {A B : V → Type} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)] :
    liftProd (B := B) (LinearMap.id : Matrix (∀ v, A v) (∀ v, A v) ℂ →ₗ[ℂ] _) =
      LinearMap.id := by
  ext ρ p q; rfl

lemma liftProd_reindex {V : Type} [Fintype V] [DecidableEq V]
    {A A' B : V → Type}
    [∀ v, Fintype (A v)] [∀ v, Fintype (A' v)] [∀ v, Fintype (B v)]
    (e : ∀ v, A v ≃ A' v) :
    liftProd (B := B) (reindexLin (Equiv.piCongrRight e)) =
      reindexLin (Equiv.piCongrRight fun v => (e v).prodCongr (Equiv.refl (B v))) := by
  ext ρ p q
  rfl

lemma liftProd_comp {V : Type} [Fintype V] [DecidableEq V]
    {A₁ A₂ A₃ B : V → Type}
    [∀ v, Fintype (A₁ v)] [∀ v, Fintype (A₂ v)] [∀ v, Fintype (A₃ v)] [∀ v, Fintype (B v)]
    (Φ : Matrix (∀ v, A₁ v) (∀ v, A₁ v) ℂ →ₗ[ℂ] Matrix (∀ v, A₂ v) (∀ v, A₂ v) ℂ)
    (Ψ : Matrix (∀ v, A₂ v) (∀ v, A₂ v) ℂ →ₗ[ℂ] Matrix (∀ v, A₃ v) (∀ v, A₃ v) ℂ) :
    liftProd (B := B) (Ψ.comp Φ) = (liftProd (B := B) Ψ).comp (liftProd (B := B) Φ) := by
  ext ρ p q
  rfl

lemma liftProd_sum {V : Type} [Fintype V] [DecidableEq V]
    {A A' B : V → Type} {κ : Type*} [Fintype κ]
    [∀ v, Fintype (A v)] [∀ v, Fintype (A' v)] [∀ v, Fintype (B v)]
    (Φ : κ → (Matrix (∀ v, A v) (∀ v, A v) ℂ →ₗ[ℂ] Matrix (∀ v, A' v) (∀ v, A' v) ℂ)) :
    liftProd (B := B) (∑ k : κ, Φ k) = ∑ k : κ, liftProd (B := B) (Φ k) := by
  ext ρ p q
  simp [liftProd_apply, LinearMap.sum_apply, Matrix.sum_apply]

lemma liftProd_tensor {V : Type} [Fintype V] [DecidableEq V]
    {A A' B : V → Type}
    [∀ v, Fintype (A v)] [∀ v, Fintype (A' v)] [∀ v, Fintype (B v)]
    (Φ : Matrix (∀ v, A v) (∀ v, A v) ℂ →ₗ[ℂ] Matrix (∀ v, A' v) (∀ v, A' v) ℂ)
    (ρA : Matrix (∀ v, A v) (∀ v, A v) ℂ) (ρB : Matrix (∀ v, B v) (∀ v, B v) ℂ) :
    liftProd Φ (reindexLin (piProdEquiv A B).symm (tensor ρA ρB)) =
      reindexLin (piProdEquiv A' B).symm (tensor (Φ ρA) ρB) := by
  ext p q
  simp only [liftProd_apply, reindexLin_apply, Equiv.symm_symm, tensor_apply, piProdEquiv,
    Equiv.arrowProdEquivProdArrow_apply]
  have hslice : (Matrix.of fun x₁ x₂ =>
      ρA x₁ x₂ * ρB (fun v => (p v).2) (fun v => (q v).2)) =
      ρB (fun v => (p v).2) (fun v => (q v).2) • ρA := by
    ext x₁ x₂; simp [mul_comm]
  rw [hslice, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Equivalence between `updType (fun v => A v × B v) v₀ (T × B v₀) v` and
`updType A v₀ T v × B v`. -/
def updProdEquiv {V : Type} [DecidableEq V] (A B : V → Type) (v₀ : V) (T : Type) (v : V) :
    updType (fun v => A v × B v) v₀ (T × B v₀) v ≃ updType A v₀ T v × B v := by
  by_cases h : v = v₀
  · subst h
    refine {
      toFun := fun x =>
        let p : T × B v := cast (by simp [updType]) x
        (cast (by simp [updType]) p.1, p.2)
      invFun := fun p =>
        cast (by simp [updType]) (updGetT rfl p.1, p.2)
      left_inv := fun x => by
        have hx : updType (fun v => A v × B v) v (T × B v) v = (T × B v) := by simp [updType]
        exact cast_eq_iff_heq.mpr (by
          simp [updGetT])
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ (by simp)
        exact cast_eq_iff_heq.mpr (by simp [updGetT]) }
  · refine {
      toFun := fun x =>
        let p : A v × B v := cast (by simp [updType, h]) x
        (cast (by simp [updType, h]) p.1, p.2)
      invFun := fun p =>
        cast (by simp [updType, h]) (updGetH h p.1, p.2)
      left_inv := fun x => by
        exact cast_eq_iff_heq.mpr (by simp [updGetH])
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ (by simp)
        exact cast_eq_iff_heq.mpr (by simp [updGetH]) }

lemma liftProd_localConjLin {V : Type} [Fintype V] [DecidableEq V]
    {A B : V → Type} [∀ v, Fintype (A v)] [∀ v, DecidableEq (A v)]
    [∀ v, Fintype (B v)] [∀ v, DecidableEq (B v)]
    (v₀ : V) {T : Type} [Fintype T] [DecidableEq T]
    (M : Matrix T (A v₀) ℂ) :
    liftProd (B := B) (localConjLin v₀ M) =
      (reindexLin (Equiv.piCongrRight (updProdEquiv A B v₀ T))).comp
        (localConjLin (H := fun v => A v × B v) v₀ (tensor M (1 : Matrix (B v₀) (B v₀) ℂ))) := by
  ext ρ p q
  simp only [LinearMap.comp_apply, liftProd_apply, localConjLin, LinearMap.coe_mk, AddHom.coe_mk,
    reindexLin_apply, Matrix.mul_apply, piTensorRect_apply, conjTranspose_apply, of_apply]
  have hprod_eq : ∀ (r : ∀ v, updType A v₀ T v × B v) (f : ∀ v, A v × B v),
      (∏ v, localKrausTuple (H := fun v => A v × B v) v₀
        (tensor M (1 : Matrix (B v₀) (B v₀) ℂ)) v
        ((updProdEquiv A B v₀ T v).symm (r v)) (f v)) =
      if (fun v => (f v).2) = (fun v => (r v).2) then
        ∏ v, localKrausTuple v₀ M v (r v).1 (f v).1
      else 0 := by
    intro r f
    by_cases hb : (fun v => (f v).2) = (fun v => (r v).2)
    · rw [if_pos hb]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hbv : (f v).2 = (r v).2 := congr_fun hb v
      by_cases h : v = v₀
      · subst h
        simp [localKrausTuple, updProdEquiv, updGetT, tensor_apply, Matrix.one_apply, hbv]
      · simp only [localKrausTuple, updProdEquiv, updGetH, of_apply, dite_eq_right h,
          Prod.ext_iff, hbv, Equiv.coe_fn_symm_mk]
        have hcc : (cast (by simp [updType, h]) (cast (show (A v × B v) = updType (fun v => A v × B v) v₀ (T × B v₀) v by simp [updType, h])
            (cast (show updType A v₀ T v = A v by simp [updType, h]) (r v).1, (r v).2)) : A v × B v).1 =
            (cast (show updType A v₀ T v = A v by simp [updType, h]) (r v).1 : A v) := by
          rw [cast_cast, cast_eq]
        rw [hcc]
        exact if_congr (by simp [cast_eq]) rfl rfl
    · rw [ite_eq_right hb]
      have ⟨v, hv⟩ : ∃ v, (f v).2 ≠ (r v).2 := by
        by_contra hall; push Not at hall; exact hb (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      by_cases h : v = v₀
      · subst h
        simp [localKrausTuple, updProdEquiv, updGetT, tensor_apply, Matrix.one_apply, hv.symm]
      · simp [localKrausTuple, updProdEquiv, updGetH, h, Prod.ext_iff, hv.symm]
  have hprod_eq' : ∀ (r : ∀ v, updType A v₀ T v × B v) (g : ∀ v, A v × B v),
      star (∏ v, localKrausTuple (H := fun v => A v × B v) v₀
        (tensor M (1 : Matrix (B v₀) (B v₀) ℂ)) v
        ((updProdEquiv A B v₀ T v).symm (r v)) (g v)) =
      if (fun v => (g v).2) = (fun v => (r v).2) then
        star (∏ v, localKrausTuple v₀ M v (r v).1 (g v).1)
      else 0 := by
    intro r g
    rw [hprod_eq r g]
    split_ifs <;> simp
  have hsym : ∀ (r : ∀ v, updType A v₀ T v × B v) (v : V),
      ((Equiv.piCongrRight (updProdEquiv A B v₀ T)).symm r) v =
      (updProdEquiv A B v₀ T v).symm (r v) := fun _ _ => rfl
  symm
  calc ∑ g : ∀ v, A v × B v,
        (∑ f : ∀ v, A v × B v,
          (∏ v, localKrausTuple (H := fun v => A v × B v) v₀ (tensor M 1) v
            ((Equiv.piCongrRight (updProdEquiv A B v₀ T)).symm p v) (f v)) * ρ f g) *
        star (∏ v, localKrausTuple (H := fun v => A v × B v) v₀ (tensor M 1) v
          ((Equiv.piCongrRight (updProdEquiv A B v₀ T)).symm q v) (g v))
      = ∑ g : ∀ v, A v × B v,
        (∑ f : ∀ v, A v × B v,
          (if (fun v => (f v).2) = (fun v => (p v).2) then
            ∏ v, localKrausTuple v₀ M v (p v).1 (f v).1 else 0) * ρ f g) *
        (if (fun v => (g v).2) = (fun v => (q v).2) then
          star (∏ v, localKrausTuple v₀ M v (q v).1 (g v).1) else 0) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [show star (∏ v, localKrausTuple v₀ (tensor M 1) v
            ((Equiv.piCongrRight (updProdEquiv A B v₀ T)).symm q v) (g v)) = _ from
          by simp_rw [hsym q]; exact hprod_eq' q g]
        congr 1; refine Finset.sum_congr rfl fun f _ => ?_
        congr 1; simp_rw [hsym p]; exact hprod_eq p f
    _ = _ := by
      rw [← (piProdEquiv A B).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single (fun v => (q v).2)]
      · refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [← (piProdEquiv A B).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [piProdEquiv, Equiv.arrowProdEquivProdArrow_symm_apply]
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (fun v => (p v).2)]
        · simp only [↓reduceIte, one_mul]
          congr 1
        · intro b₁ _ hb₁; simp [hb₁]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b₂ _ hb₂
        simp [piProdEquiv, Equiv.arrowProdEquivProdArrow_symm_apply, hb₂]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- Lifting an LOCC channel onto active subsystem `A` with passive subsystem `B` yields an LOCC
channel. -/
theorem IsLOCC.liftProd {V : Type} [Fintype V] [DecidableEq V]
    {A A' B : V → Type}
    [∀ v, Fintype (A v)] [∀ v, DecidableEq (A v)]
    [∀ v, Fintype (A' v)] [∀ v, DecidableEq (A' v)]
    [∀ v, Fintype (B v)] [∀ v, DecidableEq (B v)]
    {Φ : Matrix (∀ v, A v) (∀ v, A v) ℂ →ₗ[ℂ] Matrix (∀ v, A' v) (∀ v, A' v) ℂ}
    (hΦ : IsLOCC Φ) : IsLOCC (NoisyGmeThm1.liftProd (B := B) Φ) := by
  induction hΦ with
  | id =>
    rw [liftProd_id]; exact IsLOCC.id
  | reindex e =>
    rw [liftProd_reindex]; exact IsLOCC.reindex _
  | comp _ _ ih₁ ih₂ =>
    rw [liftProd_comp]; exact IsLOCC.comp ih₁ ih₂
  | @measBroadcast H H' _ _ _ _ v₀ κ T _ _ _ M hTP next _ ih =>
    have heq : NoisyGmeThm1.liftProd (B := B) (loccBind v₀ M next) =
        loccBind (H := fun v => H v × B v) v₀
          (fun k => tensor (M k) (1 : Matrix (B v₀) (B v₀) ℂ))
          (fun k => (NoisyGmeThm1.liftProd (B := B) (next k)).comp
            (reindexLin (Equiv.piCongrRight (updProdEquiv H B v₀ T)))) := by
      unfold loccBind
      rw [liftProd_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [liftProd_comp, liftProd_localConjLin, LinearMap.comp_assoc]
    rw [heq]
    refine IsLOCC.measBroadcast v₀ _ ?_ _ (fun k => IsLOCC.comp (IsLOCC.reindex _) (ih k))
    calc ∑ k : κ, (tensor (M k) (1 : Matrix (B v₀) (B v₀) ℂ))ᴴ *
            tensor (M k) (1 : Matrix (B v₀) (B v₀) ℂ)
        = ∑ k : κ, tensor ((M k)ᴴ * M k) 1 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [tensor_conjTranspose, conjTranspose_one, tensor_mul, mul_one]
      _ = tensor (∑ k : κ, (M k)ᴴ * M k) 1 := (tensor_sum_left _ _ _).symm
      _ = 1 := by rw [hTP, tensor_one]

/-- Reindexing input and output spaces of an LOCC channel preserves `IsLOCC`. -/
lemma IsLOCC.congrEquiv {V : Type} [Fintype V] [DecidableEq V]
    {A A' B B' : V → Type}
    [∀ v, Fintype (A v)] [∀ v, DecidableEq (A v)]
    [∀ v, Fintype (A' v)] [∀ v, DecidableEq (A' v)]
    [∀ v, Fintype (B v)] [∀ v, DecidableEq (B v)]
    [∀ v, Fintype (B' v)] [∀ v, DecidableEq (B' v)]
    (e₁ : ∀ v, B v ≃ A v) (e₂ : ∀ v, A' v ≃ B' v)
    {Φ : Matrix (∀ v, A v) (∀ v, A v) ℂ →ₗ[ℂ] Matrix (∀ v, A' v) (∀ v, A' v) ℂ}
    (hΦ : IsLOCC Φ) :
    IsLOCC ((reindexLin (Equiv.piCongrRight e₂)).comp
      (Φ.comp (reindexLin (Equiv.piCongrRight e₁)))) :=
  IsLOCC.comp (IsLOCC.comp (IsLOCC.reindex e₁) hΦ) (IsLOCC.reindex e₂)

/-! ## 4. Biseparability, GME, and Lemma 3.1 (average pair-fidelity witness) -/

/-- Bell state vector `|Φ₂⟩ = (|00⟩ + |11⟩) / √2`. -/
noncomputable def phi2Vec : Fin 2 × Fin 2 → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0

/-- Maximally entangled two-qubit projector `φ⁺₂ = |Φ₂⟩⟨Φ₂|`. -/
noncomputable def phi2Proj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ketBra phi2Vec

/-- Two-qubit Bell fidelity `F(τ) = ⟨Φ₂|τ|Φ₂⟩ = Re Tr(τ φ⁺₂)`. -/
noncomputable def bellFid (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  (τ * phi2Proj).trace.re

/-- `bellFid` as an `ℝ`-linear map. -/
noncomputable def bellFidLinear : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℝ] ℝ where
  toFun := bellFid
  map_add' τ₁ τ₂ := by simp [bellFid, add_mul, trace_add]
  map_smul' c τ := by
    have hsm : (c • τ) * phi2Proj = c • (τ * phi2Proj) := by
      ext i j
      simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc]
    change ((c • τ) * phi2Proj).trace.re = c * (τ * phi2Proj).trace.re
    rw [hsm]
    simp [Matrix.trace, Complex.real_smul, Complex.re_sum, Finset.mul_sum]

lemma phi2Vec_norm_sq : ∑ i : Fin 2 × Fin 2, (phi2Vec i * star (phi2Vec i)).re = 1 := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hre : ∀ c : ℝ, ((c : ℂ) * star (c : ℂ)).re = c * c := by
    intro c
    simp [Complex.star_def, Complex.conj_ofReal]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, phi2Vec, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, mul_zero, Complex.zero_re, add_zero, zero_add]
  rw [show ((Real.sqrt 2 : ℂ)⁻¹) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl, hre, hsq]
  norm_num

lemma bellFid_nonneg {τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hτ : τ.PosSemidef) :
    0 ≤ bellFid τ :=
  trace_mul_ketBra_re_nonneg hτ phi2Vec

lemma bellFid_le_one {τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hτ : IsDensity τ) :
    bellFid τ ≤ 1 := by
  have h := trace_mul_ketBra_re_le_trace hτ.1 (le_of_eq phi2Vec_norm_sq)
  rw [hτ.2, Complex.one_re] at h
  exact h

/-- Key Cauchy–Schwarz/AM-GM bound for unnormalized PSD `2×2` matrices:
`F(P ⊗ Q) ≤ (1/2) Tr(P) Tr(Q)`. -/
lemma bellFid_tensor_le_half {P Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    bellFid (tensor P Q) ≤ (1 / 2 : ℝ) * P.trace.re * Q.trace.re := by
  have hpsd_entry : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, M.PosSemidef →
      0 ≤ (M 0 0).re ∧ 0 ≤ (M 1 1).re ∧
      M 1 0 = star (M 0 1) ∧
      ‖M 0 1‖ ^ 2 ≤ (M 0 0).re * (M 1 1).re := by
    intro M hM
    have h00 : 0 ≤ (M 0 0).re := by
      have := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg ![1, 0])).1
      simpa [dotProduct, mulVec, Fin.sum_univ_two] using this
    have h11 : 0 ≤ (M 1 1).re := by
      have := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg ![0, 1])).1
      simpa [dotProduct, mulVec, Fin.sum_univ_two] using this
    have hsym : M 1 0 = star (M 0 1) := by
      have := congr_fun (congr_fun hM.1.eq 1) 0
      simpa [conjTranspose_apply] using this.symm
    have h00im : (M 0 0).im = 0 := by
      have := congr_arg Complex.im (congr_fun (congr_fun hM.1.eq 0) 0)
      simp [conjTranspose_apply] at this; linarith
    have h11im : (M 1 1).im = 0 := by
      have := congr_arg Complex.im (congr_fun (congr_fun hM.1.eq 1) 1)
      simp [conjTranspose_apply] at this; linarith
    have hdet : ‖M 0 1‖ ^ 2 ≤ (M 0 0).re * (M 1 1).re := by
      by_cases h0 : (M 0 0).re = 0
      · have h01z : M 0 1 = 0 := by
          by_contra hne
          have hbad : ∀ t : ℝ, 0 ≤ t * (2 * -(‖M 0 1‖ ^ 2)) + (M 1 1).re := by
            intro t
            have hv := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg
              ![((t : ℂ) * -(M 0 1)), 1])).1
            simp only [dotProduct, mulVec, Fin.sum_univ_two, hsym, Matrix.cons_val_zero,
              Matrix.cons_val_one, Pi.star_apply] at hv
            have hM00 : M 0 0 = 0 := Complex.ext h0 h00im
            have hM11 : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext rfl h11im
            rw [hM00, hM11] at hv
            have hre : (star ((t : ℂ) * -(M 0 1)) * (0 * ((t : ℂ) * -(M 0 1)) + M 0 1 * 1) +
                star (1 : ℂ) * (star (M 0 1) * ((t : ℂ) * -(M 0 1)) + ((M 1 1).re : ℂ) * 1)).re =
                t * (2 * -(‖M 0 1‖ ^ 2)) + (M 1 1).re := by
              have hns : starRingEnd ℂ (M 0 1) * M 0 1 = (‖M 0 1‖ ^ 2 : ℂ) := by
                rw [Complex.conj_mul']
              have hcalc : star ((t : ℂ) * -(M 0 1)) * (0 * ((t : ℂ) * -(M 0 1)) + M 0 1 * 1) +
                  star (1 : ℂ) * (star (M 0 1) * ((t : ℂ) * -(M 0 1)) + ((M 1 1).re : ℂ) * 1) =
                  ((t * (2 * -(‖M 0 1‖ ^ 2)) + (M 1 1).re : ℝ) : ℂ) := by
                simp only [zero_mul, zero_add, mul_one, star_one, one_mul, star_mul',
                  Complex.star_def, Complex.conj_ofReal, star_neg]
                push_cast
                linear_combination -2 * (t : ℂ) * hns
              rw [hcalc, Complex.ofReal_re]
            have hv' : (0 : ℝ) ≤ (star ((t : ℂ) * -(M 0 1)) * (0 * ((t : ℂ) * -(M 0 1)) + M 0 1 * 1) +
                star (1 : ℂ) * (star (M 0 1) * ((t : ℂ) * -(M 0 1)) + ((M 1 1).re : ℂ) * 1)).re := by
              simpa [Complex.zero_re] using hv
            linarith
          have hpos : 0 < ‖M 0 1‖ ^ 2 := by positivity
          have := hbad (((M 1 1).re + 1) / (2 * ‖M 0 1‖ ^ 2))
          have hcalc : ((M 1 1).re + 1) / (2 * ‖M 0 1‖ ^ 2) * (2 * -(‖M 0 1‖ ^ 2)) +
              (M 1 1).re = -1 := by
            field_simp; ring
          linarith
        simp [h01z, h0]
      · have hpos : 0 < (M 0 0).re := lt_of_le_of_ne h00 (Ne.symm h0)
        have hv := (Complex.le_def.mp (hM.dotProduct_mulVec_nonneg
          ![-(M 0 1), ((M 0 0).re : ℂ)])).1
        simp only [dotProduct, mulVec, Fin.sum_univ_two, hsym, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.star_apply, Complex.zero_re] at hv
        have hM00 : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext rfl h00im
        have hM11 : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext rfl h11im
        have hcalc : star (-(M 0 1)) * (M 0 0 * -(M 0 1) + M 0 1 * ((M 0 0).re : ℂ)) +
            star ((M 0 0).re : ℂ) * (star (M 0 1) * -(M 0 1) + M 1 1 * ((M 0 0).re : ℂ)) =
            (((M 0 0).re * ((M 0 0).re * (M 1 1).re - ‖M 0 1‖ ^ 2) : ℝ) : ℂ) := by
          rw [hM00, hM11]
          have hns : starRingEnd ℂ (M 0 1) * M 0 1 = (‖M 0 1‖ ^ 2 : ℂ) := by
            rw [Complex.conj_mul']
          simp only [Complex.star_def, Complex.conj_ofReal]
          push_cast
          linear_combination -((M 0 0).re : ℂ) * hns
        have hre : (star (-(M 0 1)) * (M 0 0 * -(M 0 1) + M 0 1 * ((M 0 0).re : ℂ)) +
            star ((M 0 0).re : ℂ) * (star (M 0 1) * -(M 0 1) + M 1 1 * ((M 0 0).re : ℂ))).re =
            (M 0 0).re * ((M 0 0).re * (M 1 1).re - ‖M 0 1‖ ^ 2) := by
          rw [hcalc, Complex.ofReal_re]
        rw [show (star (-(M 0 1)) * (M 0 0 * -(M 0 1) + M 0 1 * ((M 0 0).re : ℂ)) +
            star ((M 0 0).re : ℂ) * (star (M 0 1) * -(M 0 1) + M 1 1 * ((M 0 0).re : ℂ))).re =
            (M 0 0).re * ((M 0 0).re * (M 1 1).re - ‖M 0 1‖ ^ 2) from hre] at hv
        nlinarith
    exact ⟨h00, h11, hsym, hdet⟩
  obtain ⟨hP0, hP1, hPs, hPd⟩ := hpsd_entry hP
  obtain ⟨hQ0, hQ1, hQs, hQd⟩ := hpsd_entry hQ
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hfid : bellFid (tensor P Q) =
      (1 / 2 : ℝ) * ((P 0 0).re * (Q 0 0).re + (P 1 1).re * (Q 1 1).re +
        2 * (P 0 1 * Q 0 1).re) := by
    have hP00i : (P 0 0).im = 0 := by
      have := congr_arg Complex.im (congr_fun (congr_fun hP.1.eq 0) 0)
      simp [conjTranspose_apply] at this; linarith
    have hP11i : (P 1 1).im = 0 := by
      have := congr_arg Complex.im (congr_fun (congr_fun hP.1.eq 1) 1)
      simp [conjTranspose_apply] at this; linarith
    have hQ00i : (Q 0 0).im = 0 := by
      have := congr_arg Complex.im (congr_fun (congr_fun hQ.1.eq 0) 0)
      simp [conjTranspose_apply] at this; linarith
    have hQ11i : (Q 1 1).im = 0 := by
      have := congr_arg Complex.im (congr_fun (congr_fun hQ.1.eq 1) 1)
      simp [conjTranspose_apply] at this; linarith
    simp only [bellFid, phi2Proj, Matrix.trace, diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, tensor_apply, ketBra_apply, phi2Vec,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add,
      Complex.star_def, hPs, hQs]
    have h2inv : ((Real.sqrt 2 : ℂ)⁻¹) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h2inv]
    simp only [Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, hP00i, hP11i, hQ00i, hQ11i]
    have hsq' : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by rw [sq]; exact hsq
    ring_nf; rw [hsq']; ring
  have hcross : (P 0 1 * Q 0 1).re ≤ ‖P 0 1‖ * ‖Q 0 1‖ :=
    calc (P 0 1 * Q 0 1).re ≤ ‖P 0 1 * Q 0 1‖ := Complex.re_le_norm _
      _ = ‖P 0 1‖ * ‖Q 0 1‖ := norm_mul _ _
  have hamgm : 2 * ‖P 0 1‖ * ‖Q 0 1‖ ≤ (P 0 0).re * (Q 1 1).re + (P 1 1).re * (Q 0 0).re := by
    have h1 : (2 * ‖P 0 1‖ * ‖Q 0 1‖) ^ 2 ≤
        ((P 0 0).re * (Q 1 1).re + (P 1 1).re * (Q 0 0).re) ^ 2 := by
      nlinarith [mul_le_mul hPd hQd (sq_nonneg _) (mul_nonneg hP0 hP1),
        sq_nonneg ((P 0 0).re * (Q 1 1).re - (P 1 1).re * (Q 0 0).re)]
    nlinarith [mul_nonneg (norm_nonneg (P 0 1)) (norm_nonneg (Q 0 1)),
      add_nonneg (mul_nonneg hP0 hQ1) (mul_nonneg hP1 hQ0)]
  rw [hfid]
  simp only [Matrix.trace, diag_apply, Fin.sum_univ_two, Complex.add_re]
  linarith

/-- Hilbert space for an output two-qubit pair held by party `i` (first qubit) and `j` (second). -/
def pairSpace {V : Type} [DecidableEq V] (i j : V) (v : V) : Type :=
  if v = i ∨ v = j then Fin 2 else Unit

instance pairSpaceFintype {V : Type} [DecidableEq V] (i j v : V) :
    Fintype (pairSpace i j v) := by
  unfold pairSpace; split_ifs <;> infer_instance

instance pairSpaceDecidableEq {V : Type} [DecidableEq V] (i j v : V) :
    DecidableEq (pairSpace i j v) := by
  unfold pairSpace; split_ifs <;> infer_instance

/-- Canonical equivalence `(∀ v, pairSpace i j v) ≃ Fin 2 × Fin 2` for `i ≠ j`. -/
def pairSpaceEquiv {V : Type} [DecidableEq V] {i j : V} (hij : i ≠ j) :
    (∀ v, pairSpace i j v) ≃ Fin 2 × Fin 2 where
  toFun f := (cast (by simp [pairSpace]) (f i), cast (by simp [pairSpace]) (f j))
  invFun p v :=
    if hi : v = i then cast (by simp [pairSpace, hi]) p.1
    else if hj : v = j then cast (by simp [pairSpace, hj]) p.2
    else cast (by simp [pairSpace, hi, hj]) ()
  left_inv f := funext fun v => by
    by_cases hi : v = i
    · subst hi; simp
    · by_cases hj : v = j
      · subst hj; simp [hi]
      · simp only [dif_neg hi, dif_neg hj]
        have : Subsingleton (pairSpace i j v) := by simp [pairSpace, hi, hj]; infer_instance
        exact Subsingleton.elim _ _
  right_inv p := by ext <;> simp [hij.symm]

/-- Extract the two-qubit state held by `(i, j)` from a `pairSpace i j` state. -/
def pairOut {V : Type} [DecidableEq V] {i j : V} (hij : i ≠ j) :
    Matrix (∀ v, pairSpace i j v) (∀ v, pairSpace i j v) ℂ →ₗ[ℂ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  reindexLin (pairSpaceEquiv hij)

/-- Product state across a bipartition `M | Mᶜ`. -/
def IsProductAcross {V : Type} [Fintype V] [DecidableEq V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    (M : Finset V) (ρ : Matrix (∀ v, H v) (∀ v, H v) ℂ) : Prop :=
  ∃ (ω₁ : Matrix (∀ v : {v // v ∈ M}, H v.1) (∀ v : {v // v ∈ M}, H v.1) ℂ)
    (ω₂ : Matrix (∀ v : {v // v ∉ M}, H v.1) (∀ v : {v // v ∉ M}, H v.1) ℂ),
    IsDensity ω₁ ∧ IsDensity ω₂ ∧
    ρ = reindexLin (Equiv.piEquivPiSubtypeProd (· ∈ M) H).symm (tensor ω₁ ω₂)

/-- Biseparable states: closure of the convex hull of product states across all nontrivial
bipartitions `∅ ≠ M ⊊ V`. (Taking the closure yields the strongest standard definition.) -/
noncomputable def Biseparable {V : Type} [Fintype V] [DecidableEq V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)] :
    Set (Matrix (∀ v, H v) (∀ v, H v) ℂ) :=
  closure (convexHull ℝ
    {ρ | ∃ M : Finset V, M.Nonempty ∧ M ≠ Finset.univ ∧ IsProductAcross M ρ})

/-- Any finite convex combination of states each lying in the closed convex hull of product states
across its own nontrivial cut is `Biseparable`. -/
lemma mem_biseparable_of_convex_combo {V : Type} [Fintype V] [DecidableEq V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (M : ι → Finset V)
    (ω : ι → Matrix (∀ v, H v) (∀ v, H v) ℂ)
    (hμ0 : ∀ t ∈ s, 0 ≤ μ t) (hμ1 : ∑ t ∈ s, μ t = 1)
    (hM : ∀ t ∈ s, (M t).Nonempty ∧ M t ≠ Finset.univ)
    (hω : ∀ t ∈ s, ω t ∈ closure (convexHull ℝ {σ | IsProductAcross (M t) σ})) :
    (∑ t ∈ s, μ t • ω t) ∈ Biseparable := by
  have hsub : ∀ t ∈ s, ω t ∈ Biseparable := fun t ht =>
    closure_mono (convexHull_mono fun σ hσ =>
      show ∃ M' : Finset V, M'.Nonempty ∧ M' ≠ Finset.univ ∧ IsProductAcross M' σ from
        ⟨M t, (hM t ht).1, (hM t ht).2, hσ⟩) (hω t ht)
  have hconv : Convex ℝ (Biseparable (H := H)) :=
    (convex_convexHull ℝ _).closure
  exact hconv.sum_mem hμ0 hμ1 hsub

/-- Genuinely multipartite entangled (GME): not biseparable. -/
def GME {V : Type} [Fintype V] [DecidableEq V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    (ρ : Matrix (∀ v, H v) (∀ v, H v) ℂ) : Prop :=
  ρ ∉ Biseparable

/-- A separable TP operation maps a product state across `M` to a two-qubit state of Bell
fidelity at most `1/2` whenever `i ∈ M` and `j ∉ M`. -/
lemma bellFid_sepTP_split_le_half {V : Type} [Fintype V] [DecidableEq V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    {i j : V} (hij : i ≠ j) {M : Finset V} (hi : i ∈ M) (hj : j ∉ M)
    {Φ : Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ]
      Matrix (∀ v, pairSpace i j v) (∀ v, pairSpace i j v) ℂ}
    (hΦ : IsSepTP Φ)
    {ρ : Matrix (∀ v, H v) (∀ v, H v) ℂ} (hρ : IsProductAcross M ρ) :
    bellFid (pairOut hij (Φ ρ)) ≤ 1 / 2 := by
  rcases hΦ with ⟨α, _, K, hrep, hTP⟩
  rcases hρ with ⟨ω₁, ω₂, hω₁, hω₂, rfl⟩
  let eIn := Equiv.piEquivPiSubtypeProd (· ∈ M) H
  let eOut := Equiv.piEquivPiSubtypeProd (· ∈ M) (pairSpace i j)
  let e1 : (∀ v : {v // v ∈ M}, pairSpace i j v.1) ≃ Fin 2 :=
    { toFun := fun f => cast (by simp [pairSpace]) (f ⟨i, hi⟩)
      invFun := fun b v =>
        if h : v.1 = i then cast (by simp [pairSpace, h]) b
        else cast (by
          have hvj : v.1 ≠ j := fun heq => hj (heq ▸ v.2)
          simp [pairSpace, h, hvj]) ()
      left_inv := fun f => funext fun ⟨v, hv⟩ => by
        by_cases h : v = i
        · subst h; simp
        · simp only [dif_neg h]
          have hvj : v ≠ j := fun heq => hj (heq ▸ hv)
          have : Subsingleton (pairSpace i j v) := by simp [pairSpace, h, hvj]; infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun b => by simp }
  let e2 : (∀ v : {v // v ∉ M}, pairSpace i j v.1) ≃ Fin 2 :=
    { toFun := fun f => cast (by simp [pairSpace]) (f ⟨j, hj⟩)
      invFun := fun b v =>
        if h : v.1 = j then cast (by simp [pairSpace, h]) b
        else cast (by
          have hvi : v.1 ≠ i := fun heq => v.2 (heq ▸ hi)
          simp [pairSpace, hvi, h]) ()
      left_inv := fun f => funext fun ⟨v, hv⟩ => by
        by_cases h : v = j
        · subst h; simp
        · simp only [dif_neg h]
          have hvi : v ≠ i := fun heq => hv (heq ▸ hi)
          have : Subsingleton (pairSpace i j v) := by simp [pairSpace, hvi, h]; infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun b => by simp }
  have hterm : ∀ a : α,
      pairOut hij (piTensorRect (K a) *
        reindexLin eIn.symm (tensor ω₁ ω₂) * (piTensorRect (K a))ᴴ) =
      tensor
        (reindexLin e1 (piTensorRect (fun v : {v // v ∈ M} => K a v.1) * ω₁ *
          (piTensorRect (fun v : {v // v ∈ M} => K a v.1))ᴴ))
        (reindexLin e2 (piTensorRect (fun v : {v // v ∉ M} => K a v.1) * ω₂ *
          (piTensorRect (fun v : {v // v ∉ M} => K a v.1))ᴴ)) := by
    intro a
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [pairOut, reindexLin_apply, tensor_apply, Matrix.mul_apply, conjTranspose_apply,
      Equiv.symm_symm]
    let K1 := piTensorRect (fun v : {v // v ∈ M} => K a v.1)
    let K2 := piTensorRect (fun v : {v // v ∉ M} => K a v.1)
    have hKeq : ∀ (x : ∀ v, pairSpace i j v) (y : ∀ v, H v),
        piTensorRect (K a) x y = K1 (eOut x).1 (eIn y).1 * K2 (eOut x).2 (eIn y).2 :=
      fun x y => by
        rw [piTensorRect_split (· ∈ M) (K a) x y, tensor_apply]
        congr 1
        dsimp only [K1, piTensorRect, of_apply, eOut, eIn]
        exact Finset.prod_congr (by ext v; simp) (fun _ _ => rfl)
    have hout1 : ∀ p : Fin 2 × Fin 2, (eOut ((pairSpaceEquiv hij).symm p)).1 = e1.symm p.1 := by
      intro ⟨b, c⟩; apply e1.injective; simp [e1, eOut, pairSpaceEquiv]
    have hout2 : ∀ p : Fin 2 × Fin 2, (eOut ((pairSpaceEquiv hij).symm p)).2 = e2.symm p.2 := by
      intro ⟨b, c⟩; apply e2.injective; simp [e2, eOut, pairSpaceEquiv, hij.symm]
    simp_rw [hKeq, hout1, hout2]
    change ∑ y₂ : ∀ v, H v, (∑ y₁ : ∀ v, H v,
        K1 (e1.symm b₁) (eIn y₁).1 * K2 (e2.symm c₁) (eIn y₁).2 *
          (ω₁ (eIn y₁).1 (eIn y₂).1 * ω₂ (eIn y₁).2 (eIn y₂).2)) *
      star (K1 (e1.symm b₂) (eIn y₂).1 * K2 (e2.symm c₂) (eIn y₂).2) = _
    rw [← eIn.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [Equiv.apply_symm_apply, ← eIn.symm.sum_comp, Fintype.sum_prod_type,
      Equiv.apply_symm_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y₂₁ _ => Finset.sum_congr rfl fun y₂₂ _ => ?_
    rw [star_mul']
    have hinner : (∑ x₁, ∑ x₂,
        K1 (e1.symm b₁) x₁ * K2 (e2.symm c₁) x₂ * (ω₁ x₁ y₂₁ * ω₂ x₂ y₂₂)) =
        (∑ x₁, K1 (e1.symm b₁) x₁ * ω₁ x₁ y₂₁) *
        (∑ x₂, K2 (e2.symm c₁) x₂ * ω₂ x₂ y₂₂) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hinner]; ring
  have hbound : ∀ a : α,
      bellFid (pairOut hij (piTensorRect (K a) *
        reindexLin eIn.symm (tensor ω₁ ω₂) * (piTensorRect (K a))ᴴ)) ≤
      (1 / 2 : ℝ) *
        (pairOut hij (piTensorRect (K a) *
          reindexLin eIn.symm (tensor ω₁ ω₂) * (piTensorRect (K a))ᴴ)).trace.re := by
    intro a
    rw [hterm a]
    set P := reindexLin e1 (piTensorRect (fun v : {v // v ∈ M} => K a v.1) * ω₁ *
      (piTensorRect (fun v : {v // v ∈ M} => K a v.1))ᴴ)
    set Q := reindexLin e2 (piTensorRect (fun v : {v // v ∉ M} => K a v.1) * ω₂ *
      (piTensorRect (fun v : {v // v ∉ M} => K a v.1))ᴴ)
    have hP : P.PosSemidef := reindexLin_posSemidef e1 (hω₁.1.mul_mul_conjTranspose_same _)
    have hQ : Q.PosSemidef := reindexLin_posSemidef e2 (hω₂.1.mul_mul_conjTranspose_same _)
    have hPi : P.trace.im = 0 := (Complex.le_def.mp hP.trace_nonneg).2.symm
    have hQi : Q.trace.im = 0 := (Complex.le_def.mp hQ.trace_nonneg).2.symm
    have htr : (tensor P Q).trace.re = P.trace.re * Q.trace.re := by
      rw [tensor_trace, Complex.mul_re, hPi, hQi]; ring
    rw [htr, ← mul_assoc]
    exact bellFid_tensor_le_half hP hQ
  have hlin : bellFid (pairOut hij (Φ (reindexLin eIn.symm (tensor ω₁ ω₂)))) =
      ∑ a : α, bellFid (pairOut hij (piTensorRect (K a) *
        reindexLin eIn.symm (tensor ω₁ ω₂) * (piTensorRect (K a))ᴴ)) := by
    rw [hrep, map_sum]
    exact map_sum bellFidLinear _ _
  rw [hlin]
  calc ∑ a : α, bellFid (pairOut hij (piTensorRect (K a) *
          reindexLin eIn.symm (tensor ω₁ ω₂) * (piTensorRect (K a))ᴴ))
      ≤ ∑ a : α, (1 / 2 : ℝ) *
          (pairOut hij (piTensorRect (K a) *
            reindexLin eIn.symm (tensor ω₁ ω₂) * (piTensorRect (K a))ᴴ)).trace.re :=
        Finset.sum_le_sum fun a _ => hbound a
    _ = (1 / 2 : ℝ) * (pairOut hij (Φ (reindexLin eIn.symm (tensor ω₁ ω₂)))).trace.re := by
        rw [← Finset.mul_sum, hrep, map_sum, trace_sum, Complex.re_sum]
    _ = (1 / 2 : ℝ) * 1 := by
        congr 1
        have htp : (Φ (reindexLin eIn.symm (tensor ω₁ ω₂))).trace = 1 := by
          rw [IsSepTP.trace_preserving ⟨α, inferInstance, K, hrep, hTP⟩]
          rw [reindexLin_trace, tensor_trace, hω₁.2, hω₂.2, mul_one]
        rw [pairOut, reindexLin_trace, htp, Complex.one_re]
    _ = 1 / 2 := mul_one _

/-- Unordered pairs `(i, j)` with `i < j`. -/
def pairFinset (V : Type) [Fintype V] [LinearOrder V] : Finset (V × V) :=
  Finset.univ.filter (fun p => p.1 < p.2)

lemma card_pairFinset (V : Type) [Fintype V] [LinearOrder V] :
    2 * (pairFinset V).card = Fintype.card V * (Fintype.card V - 1) := by
  let S := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2)
  let L := Finset.univ.filter (fun p : V × V => p.1 < p.2)
  let R := Finset.univ.filter (fun p : V × V => p.2 < p.1)
  have hpart : S = L ∪ R := by
    ext ⟨i, j⟩
    simp only [S, L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hLR : L.card = R.card :=
    Finset.card_bij (fun p _ => (p.2, p.1))
      (fun ⟨i, j⟩ h => by simpa [L, R] using h)
      (fun ⟨a, b⟩ _ ⟨c, d⟩ _ h => by cases h; rfl)
      (fun ⟨i, j⟩ h => ⟨(j, i), by simpa [L, R] using h, rfl⟩)
  have hS : S.card = Fintype.card V * (Fintype.card V - 1) := by
    have hdiag : (Finset.univ.filter (fun p : V × V => p.1 = p.2)).card = Fintype.card V :=
      Finset.card_bij (fun p _ => p.1)
        (fun _ _ => Finset.mem_univ _)
        (fun ⟨a, b⟩ h1 ⟨c, d⟩ h2 heq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          subst h1; subst h2; dsimp at heq; subst heq; rfl)
        (fun v _ => ⟨(v, v), by simp, rfl⟩)
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (V × V))) (p := fun p : V × V => p.1 = p.2)
    have htot' : (Finset.univ : Finset (V × V)).card = Fintype.card V * Fintype.card V := by
      simp [Fintype.card_prod]
    rw [hdiag, htot'] at htot
    change Fintype.card V + S.card = Fintype.card V * Fintype.card V at htot
    have : Fintype.card V * (Fintype.card V - 1) + Fintype.card V =
        Fintype.card V * Fintype.card V := by
      cases hn : Fintype.card V with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  change 2 * L.card = _
  rw [← hS, hpart, Finset.card_union_of_disjoint hdisj, hLR]
  omega

/-- Number of unordered pairs split across a cut `M | Mᶜ` is `|M| * (|V| - |M|)`. -/
lemma card_split_pairs {V : Type} [Fintype V] [LinearOrder V] (M : Finset V) :
    ((pairFinset V).filter (fun p => (p.1 ∈ M ∧ p.2 ∉ M) ∨ (p.1 ∉ M ∧ p.2 ∈ M))).card =
      M.card * (Fintype.card V - M.card) := by
  let split := (pairFinset V).filter (fun p => (p.1 ∈ M ∧ p.2 ∉ M) ∨ (p.1 ∉ M ∧ p.2 ∈ M))
  have hcard : split.card = (M ×ˢ Mᶜ).card :=
    Finset.card_bij
      (fun p _ => if p.1 ∈ M then p else (p.2, p.1))
      (fun ⟨i, j⟩ hp => by
        simp only [split, pairFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.2 with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · simp [hi, hj]
        · simp [hi, hj])
      (fun ⟨a, b⟩ ha ⟨c, d⟩ hc heq => by
        simp only [split, pairFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
        split_ifs at heq with h1 h2
        · exact heq
        · cases heq; exact (lt_asymm ha.1 hc.1).elim
        · cases heq; exact (lt_asymm ha.1 hc.1).elim
        · cases heq; rfl)
      (fun ⟨a, b⟩ hab => by
        simp only [Finset.mem_product, Finset.mem_compl] at hab
        rcases lt_or_gt_of_ne (show a ≠ b from fun h => hab.2 (h ▸ hab.1)) with hlt | hgt
        · exact ⟨(a, b), by simp [split, pairFinset, hlt, hab.1, hab.2], by simp [hab.1]⟩
        · exact ⟨(b, a), by simp [split, pairFinset, hgt, hab.1, hab.2], by simp [hab.2]⟩)
  rw [hcard, Finset.card_product, Finset.card_compl]

/-- Average pair fidelity for a family of pair LOCC channels `Λ`. -/
noncomputable def avgPairFid {V : Type} [Fintype V] [LinearOrder V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    (Λ : ∀ p : {p : V × V // p.1 < p.2},
      Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ]
        Matrix (∀ v, pairSpace p.1.1 p.1.2 v) (∀ v, pairSpace p.1.1 p.1.2 v) ℂ)
    (ρ : Matrix (∀ v, H v) (∀ v, H v) ℂ) : ℝ :=
  (1 / ((pairFinset V).card : ℝ)) *
    ∑ p ∈ (pairFinset V).attach,
      bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
        (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ))

/-- **Lemma 3.1** (average pair-fidelity witness, arXiv:2411.12548 Lemma 4.1):
For every biseparable `N`-partite state `ρ` (`N ≥ 2`) and every family of pair LOCC channels `Λ`,
`avgPairFid Λ ρ ≤ 1 - 1 / N`. -/
theorem lemma_3_1 {V : Type} [Fintype V] [LinearOrder V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    (hN : 2 ≤ Fintype.card V)
    (Λ : ∀ p : {p : V × V // p.1 < p.2},
      Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ]
        Matrix (∀ v, pairSpace p.1.1 p.1.2 v) (∀ v, pairSpace p.1.1 p.1.2 v) ℂ)
    (hLOCC : ∀ p, IsLOCC (Λ p))
    {ρ : Matrix (∀ v, H v) (∀ v, H v) ℂ} (hρ : ρ ∈ Biseparable) :
    avgPairFid Λ ρ ≤ 1 - 1 / (Fintype.card V : ℝ) := by
  set N := Fintype.card V
  set P := (pairFinset V).card
  have h2P : 2 * P = N * (N - 1) := card_pairFinset V
  have hPpos : (0 : ℝ) < (P : ℝ) := by
    have : 0 < 2 * P := by rw [h2P]; exact Nat.mul_pos (by omega) (by omega)
    exact Nat.cast_pos.mpr (by omega)
  let f : Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℝ] ℝ :=
    { toFun := avgPairFid Λ
      map_add' := fun ρ₁ ρ₂ => by
        simp only [avgPairFid, map_add]
        have : ∀ p ∈ (pairFinset V).attach,
            bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
              (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ₁) +
            pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
              (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ₂)) =
            bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
              (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ₁)) +
            bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
              (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ₂)) :=
          fun p _ => bellFidLinear.map_add _ _
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c ρ => by
        simp only [avgPairFid, RingHom.id_apply, smul_eq_mul]
        have : ∀ p ∈ (pairFinset V).attach,
            bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
              (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ (c • ρ))) =
            c * bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
              (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ)) := by
          intro p _
          have h1 : Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ (c • ρ) =
              c • Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ := by
            have := (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩).map_smul (c : ℂ) ρ
            simpa [Complex.real_smul] using this
          rw [h1]
          have h2 : pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
              (c • Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ) =
              c • pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
                (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ) := by
            have := (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)).map_smul (c : ℂ)
              (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ)
            simpa [Complex.real_smul] using this
          rw [h2]
          exact bellFidLinear.map_smul c _
        have hsum : ∑ p ∈ (pairFinset V).attach,
            bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
              (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ (c • ρ))) =
            ∑ p ∈ (pairFinset V).attach, c * bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
              (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ)) :=
          Finset.sum_congr rfl this
        rw [hsum, ← Finset.mul_sum]; ring }
  have hcont : Continuous f := f.continuous_of_finiteDimensional
  have hclosed : IsClosed {σ | f σ ≤ 1 - 1 / (N : ℝ)} :=
    isClosed_le hcont continuous_const
  have hconv : Convex ℝ {σ | f σ ≤ 1 - 1 / (N : ℝ)} := by
    intro x hx y hy a b ha hb hab
    change f (a • x + b • y) ≤ 1 - 1 / (N : ℝ)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hx' : f x ≤ 1 - 1 / (N : ℝ) := hx
    have hy' : f y ≤ 1 - 1 / (N : ℝ) := hy
    calc a * f x + b * f y
        ≤ a * (1 - 1 / (N : ℝ)) + b * (1 - 1 / (N : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = (a + b) * (1 - 1 / (N : ℝ)) := by ring
      _ = 1 - 1 / (N : ℝ) := by rw [hab, one_mul]
  refine (closure_minimal (convexHull_min ?_ hconv) hclosed) hρ
  intro σ hσ
  rcases hσ with ⟨M, hMne, hMnu, hprod⟩
  change avgPairFid Λ σ ≤ 1 - 1 / (N : ℝ)
  have hσ_dens : IsDensity σ := by
    rcases hprod with ⟨ω₁, ω₂, hω₁, hω₂, rfl⟩
    exact reindexLin_isDensity _ (tensor_isDensity hω₁ hω₂)
  let isSplit : {p // p ∈ pairFinset V} → Prop :=
    fun p => (p.1.1 ∈ M ∧ p.1.2 ∉ M) ∨ (p.1.1 ∉ M ∧ p.1.2 ∈ M)
  have hbound_each : ∀ p ∈ (pairFinset V).attach,
      bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
        (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ σ)) ≤
      1 - if isSplit p then (1 / 2 : ℝ) else 0 := by
    intro p _
    have hlt := (Finset.mem_filter.mp p.2).2
    by_cases hs : isSplit p
    · rw [if_pos hs]
      have hle : bellFid (pairOut (ne_of_lt hlt) (Λ ⟨p.1, hlt⟩ σ)) ≤ 1 / 2 := by
        rcases hs with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact bellFid_sepTP_split_le_half (ne_of_lt hlt) hi hj (hLOCC _).toSepTP hprod
        · let M' := Mᶜ
          have hprod' : IsProductAcross M' σ := by
            rcases hprod with ⟨ω₁, ω₂, hω₁, hω₂, rfl⟩
            let e1 : (∀ v : {v // v ∈ M'}, H v.1) ≃ (∀ v : {v // v ∉ M}, H v.1) :=
              { toFun := fun f v => f ⟨v.1, Finset.mem_compl.mpr v.2⟩
                invFun := fun g v => g ⟨v.1, Finset.mem_compl.mp v.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            let e2 : (∀ v : {v // v ∉ M'}, H v.1) ≃ (∀ v : {v // v ∈ M}, H v.1) :=
              { toFun := fun f v => f ⟨v.1, by simp [M', v.2]⟩
                invFun := fun g v => g ⟨v.1, by simpa [M'] using v.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            refine ⟨reindexLin e1.symm ω₂, reindexLin e2.symm ω₁,
              reindexLin_isDensity _ hω₂, reindexLin_isDensity _ hω₁, ?_⟩
            ext x y
            simp only [reindexLin_apply, Equiv.symm_symm, tensor_apply, e1, e2]
            rw [mul_comm]; rfl
          exact bellFid_sepTP_split_le_half (ne_of_lt hlt)
            (by simp [M', hi]) (by simp [M', hj]) (hLOCC _).toSepTP hprod'
      linarith
    · rw [ite_eq_right hs, sub_zero]
      exact bellFid_le_one (reindexLin_isDensity _ ((hLOCC _).isDensity hσ_dens))
  have hsum_le : ∑ p ∈ (pairFinset V).attach,
      bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
        (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ σ)) ≤
      (P : ℝ) - (1 / 2 : ℝ) * ((M.card * (N - M.card) : ℕ) : ℝ) := by
    calc ∑ p ∈ (pairFinset V).attach,
            bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
              (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ σ))
        ≤ ∑ p ∈ (pairFinset V).attach, (1 - if isSplit p then (1 / 2 : ℝ) else 0) :=
          Finset.sum_le_sum hbound_each
      _ = (P : ℝ) - (1 / 2 : ℝ) *
            (((pairFinset V).attach.filter isSplit).card : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]
          congr 1
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
      _ = (P : ℝ) - (1 / 2 : ℝ) * ((M.card * (N - M.card) : ℕ) : ℝ) := by
          rw [← card_split_pairs M]
          congr 3
          exact Finset.card_bij (fun p _ => p.1)
            (fun p hp => by
              simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hp
              exact Finset.mem_filter.mpr ⟨p.2, hp⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).1⟩,
              by simp [isSplit, (Finset.mem_filter.mp hp).2], rfl⟩)
  have hMlt : M.card < N := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hMnu)
  have hsplit_ge : N - 1 ≤ M.card * (N - M.card) := by
    have hs1 : 1 ≤ M.card := Finset.card_pos.mpr hMne
    have hZ : (0 : ℤ) ≤ ((M.card : ℤ) - 1) * ((N - M.card : ℤ) - 1) :=
      mul_nonneg (by omega) (by omega)
    have hZ' : (N : ℤ) - 1 ≤ (M.card : ℤ) * ((N - M.card : ℕ) : ℤ) := by
      have : ((N - M.card : ℕ) : ℤ) = (N : ℤ) - (M.card : ℤ) := Nat.cast_sub (le_of_lt hMlt)
      rw [this]; nlinarith
    have hZ'' : ((N - 1 : ℕ) : ℤ) ≤ ((M.card * (N - M.card) : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, Nat.cast_mul]; exact hZ'
    exact_mod_cast hZ''
  have hsplit_ge_r : (N : ℝ) - 1 ≤ ((M.card * (N - M.card) : ℕ) : ℝ) := by
    have h1 : ((N - 1 : ℕ) : ℝ) ≤ ((M.card * (N - M.card) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hsplit_ge
    rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h1
  have h2P_r : 2 * (P : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    have h := congr_arg (Nat.cast (R := ℝ)) h2P
    push_cast at h
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at h
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [avgPairFid]
  have hdiv : (1 / (P : ℝ)) * ((P : ℝ) - (1 / 2 : ℝ) * ((N : ℝ) - 1)) = 1 - 1 / (N : ℝ) := by
    field_simp
    linarith [h2P_r]
  calc (1 / (P : ℝ)) * ∑ p ∈ (pairFinset V).attach,
          bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
            (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ σ))
      ≤ (1 / (P : ℝ)) * ((P : ℝ) - (1 / 2 : ℝ) * ((M.card * (N - M.card) : ℕ) : ℝ)) := by
        gcongr
    _ ≤ (1 / (P : ℝ)) * ((P : ℝ) - (1 / 2 : ℝ) * ((N : ℝ) - 1)) := by
        gcongr
    _ = 1 - 1 / (N : ℝ) := hdiv

/-- Corollary of Lemma 3.1: if `F(Λ_ij(ρ)) > 1 - 1 / N` for every pair `{i, j}`, then `ρ` is GME. -/
theorem gme_of_pairFid_gt {V : Type} [Fintype V] [LinearOrder V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    (hN : 2 ≤ Fintype.card V)
    (Λ : ∀ p : {p : V × V // p.1 < p.2},
      Matrix (∀ v, H v) (∀ v, H v) ℂ →ₗ[ℂ]
        Matrix (∀ v, pairSpace p.1.1 p.1.2 v) (∀ v, pairSpace p.1.1 p.1.2 v) ℂ)
    (hLOCC : ∀ p, IsLOCC (Λ p))
    {ρ : Matrix (∀ v, H v) (∀ v, H v) ℂ}
    (hgt : ∀ p : {p : V × V // p.1 < p.2},
      1 - 1 / (Fintype.card V : ℝ) < bellFid (pairOut (ne_of_lt p.2) (Λ p ρ))) :
    GME ρ := by
  intro hbi
  have hle := lemma_3_1 hN Λ hLOCC hbi
  have hPpos : 0 < (pairFinset V).card := by
    have h2P := card_pairFinset V
    have : 0 < Fintype.card V * (Fintype.card V - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hPpos_r : (0 : ℝ) < ((pairFinset V).card : ℝ) := Nat.cast_pos.mpr hPpos
  have havg_gt : 1 - 1 / (Fintype.card V : ℝ) < avgPairFid Λ ρ := by
    rw [avgPairFid]
    have hne : (pairFinset V).attach.Nonempty := by
      rw [Finset.attach_nonempty_iff]
      exact Finset.card_pos.mp hPpos
    have hsum_gt : ((pairFinset V).card : ℝ) * (1 - 1 / (Fintype.card V : ℝ)) <
        ∑ p ∈ (pairFinset V).attach,
          bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
            (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ)) := by
      calc ((pairFinset V).card : ℝ) * (1 - 1 / (Fintype.card V : ℝ))
          = ∑ _p ∈ (pairFinset V).attach, (1 - 1 / (Fintype.card V : ℝ)) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        _ < ∑ p ∈ (pairFinset V).attach,
              bellFid (pairOut (ne_of_lt (Finset.mem_filter.mp p.2).2)
                (Λ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩ ρ)) :=
            Finset.sum_lt_sum_of_nonempty hne (fun p _ => hgt ⟨p.1, (Finset.mem_filter.mp p.2).2⟩)
    calc 1 - 1 / (Fintype.card V : ℝ)
        = (1 / ((pairFinset V).card : ℝ)) *
            (((pairFinset V).card : ℝ) * (1 - 1 / (Fintype.card V : ℝ))) := by
          field_simp
      _ < _ := by gcongr
  linarith

end Basics

end NoisyGmeThm1
