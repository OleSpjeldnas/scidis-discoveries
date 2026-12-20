import NoisyGmeThm1.QI
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Channel toolkit: Pauli/Bell basis, depolarizing, teleportation, swapping, Lemma 4.4

This module formalizes §4 of `proof.md`:
1. Single-qubit Pauli matrices (`Pauli`, `pauliMat`), Bell basis (`bellVec`, `bellState`),
   and the Pauli twirl identity `∑ P, P w P = (2 Tr w) 1`.
2. Generalized maximally entangled states `phiPlus d`, isotropic states `isoState p d`,
   and depolarizing channels `depol lam d` with composition, covariance, Pauli form (`d = 2`),
   and CPTP Kraus representation.
3. Generalized `d`-dimensional teleportation (`weylMat`, `teleMeas`, `teleportLOCC`)
   implementing `id ⊗ D_p^(d)` through `isoState p d` for every `d ≥ 1`.
4. Entanglement swapping (`swapLOCC`) and iterated swapping along a chain of `L ≥ 1` Bell pairs
   (`swapChainLOCC`).
5. **Lemma 4.4**: explicit one-way LOCC map `quditToQubitLOCC : ρ(p, d) ↦ ρ(p, 2)` for every
   `d ≥ 2` and `p ∈ [0, 1]`.
6. Elementary Bernoulli product inequality (`one_sub_sum_le_prod_one_sub`).
-/

open scoped Matrix ComplexOrder BigOperators
open Matrix

namespace NoisyGmeThm1

private lemma piCR_apply {ι : Type*} {α β : ι → Type*} (e : ∀ i, α i ≃ β i)
    (f : ∀ i, α i) (i : ι) : Equiv.piCongrRight e f i = e i (f i) := rfl

private lemma piCR_symm_apply {ι : Type*} {α β : ι → Type*} (e : ∀ i, α i ≃ β i)
    (g : ∀ i, β i) (i : ι) : (Equiv.piCongrRight e).symm g i = (e i).symm (g i) := rfl

private lemma castEquiv_apply {α β : Type _} (h : α = β) (x : α) :
    Equiv.cast h x = cast h x := rfl

private lemma castEquiv_symm_apply {α β : Type _} (h : α = β) (y : β) :
    (Equiv.cast h).symm y = cast h.symm y := rfl

private lemma trans_symm_apply {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ) (z : γ) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-! ## 1. Pauli matrices and Bell basis -/

/-- Single-qubit Pauli labels. -/
inductive Pauli : Type
  | I | X | Y | Z
  deriving DecidableEq, Repr

instance : Fintype Pauli where
  elems := {.I, .X, .Y, .Z}
  complete P := by cases P <;> simp

/-- Standard `2 × 2` Pauli matrix. -/
def pauliMat : Pauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => !![1, 0; 0, 1]
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

lemma pauliMat_I : pauliMat .I = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat]

lemma pauliMat_conjTranspose (P : Pauli) : (pauliMat P)ᴴ = pauliMat P := by
  cases P <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMat, conjTranspose_apply]

lemma pauliMat_mul_self (P : Pauli) : pauliMat P * pauliMat P = 1 := by
  cases P <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

lemma pauliMat_trace (P : Pauli) : (pauliMat P).trace = if P = .I then 2 else 0 := by
  cases P <;> simp [pauliMat, Matrix.trace, Fin.sum_univ_two] <;> norm_num

/-- Pauli twirl identity: `∑_{P} P w P = 2 Tr(w) I`. -/
lemma pauli_twirl (w : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ P : Pauli, pauliMat P * w * pauliMat P = (2 * w.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have huniv : (Finset.univ : Finset Pauli) = {.I, .X, .Y, .Z} := by
    ext P; cases P <;> simp
  rw [huniv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Complex.I_mul_I] <;>
    (try ring_nf) <;> (try simp only [Complex.I_sq]) <;> ring

/-- Multiplication of Pauli labels modulo phase. -/
def pauliMul : Pauli → Pauli → Pauli
  | .I, P => P
  | P, .I => P
  | .X, .X => .I | .Y, .Y => .I | .Z, .Z => .I
  | .X, .Y => .Z | .Y, .X => .Z
  | .Y, .Z => .X | .Z, .Y => .X
  | .Z, .X => .Y | .X, .Z => .Y

/-- Phase factor in `pauliMat P * pauliMat Q = pauliPhase P Q • pauliMat (pauliMul P Q)`. -/
def pauliPhase : Pauli → Pauli → ℂ
  | .I, _ => 1 | _, .I => 1
  | .X, .X => 1 | .Y, .Y => 1 | .Z, .Z => 1
  | .X, .Y => Complex.I | .Y, .X => -Complex.I
  | .Y, .Z => Complex.I | .Z, .Y => -Complex.I
  | .Z, .X => Complex.I | .X, .Z => -Complex.I

lemma pauliPhase_norm (P Q : Pauli) : ‖pauliPhase P Q‖ = 1 := by
  cases P <;> cases Q <;> simp [pauliPhase]

lemma pauliPhase_mul_star (P Q : Pauli) : pauliPhase P Q * star (pauliPhase P Q) = 1 := by
  cases P <;> cases Q <;> simp [pauliPhase, Complex.I_mul_I]

lemma pauliMat_mul (P Q : Pauli) :
    pauliMat P * pauliMat Q = pauliPhase P Q • pauliMat (pauliMul P Q) := by
  cases P <;> cases Q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliPhase, pauliMul, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

/-- Pauli commutation bit: `true` iff `P` and `Q` anticommute. -/
def pauliAnticomm : Pauli → Pauli → Bool
  | .I, _ => false | _, .I => false
  | .X, .X => false | .Y, .Y => false | .Z, .Z => false
  | _, _ => true

lemma pauliMat_comm (P Q : Pauli) :
    pauliMat P * pauliMat Q =
      (if pauliAnticomm P Q then (-1 : ℂ) else 1) • (pauliMat Q * pauliMat P) := by
  cases P <;> cases Q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMat, pauliAnticomm, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

/-! ## 2. Maximally entangled and isotropic states -/

/-- Maximally entangled state vector `|Φ_d⟩ = d^{-1/2} ∑_{i=0}^{d-1} |ii⟩`. -/
noncomputable def phiVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt d)⁻¹ : ℂ) else 0

/-- Maximally entangled projector `φ⁺_d = |Φ_d⟩⟨Φ_d|`. -/
noncomputable def phiPlus (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ketBra (phiVec d)

lemma phiPlus_two_eq_phi2Proj : phiPlus 2 = phi2Proj := by
  unfold phiPlus phi2Proj
  congr 1

lemma phiVec_norm_sq {d : ℕ} (hd : 1 ≤ d) :
    ∑ p : Fin d × Fin d, phiVec d p * star (phiVec d p) = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : ((Real.sqrt d)⁻¹ : ℂ) * star ((Real.sqrt d)⁻¹ : ℂ) = ((d : ℂ)⁻¹) := by
    rw [show star ((Real.sqrt d)⁻¹ : ℂ) = ((Real.sqrt d)⁻¹ : ℂ) by
      simp [← Complex.ofReal_inv]]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le]
    push_cast; rfl
  simp only [Fintype.sum_prod_type, phiVec, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

lemma phiPlus_isDensity {d : ℕ} (hd : 1 ≤ d) : IsDensity (phiPlus d) :=
  ⟨ketBra_posSemidef _, by rw [phiPlus, ketBra_trace, phiVec_norm_sq hd]⟩

/-- Swap equivalence on `α × α`. -/
def swapProdEquiv (α : Type*) : α × α ≃ α × α := Equiv.prodComm α α

lemma phiPlus_swap (d : ℕ) : reindexLin (swapProdEquiv (Fin d)) (phiPlus d) = phiPlus d := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [reindexLin_apply, swapProdEquiv, phiPlus, ketBra_apply, phiVec, eq_comm]

/-- Isotropic two-qudit state `ρ(p, d) = p φ⁺_d + ((1 - p) / d²) I`. -/
noncomputable def isoState (p : ℝ) (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (p : ℂ) • phiPlus d + (((1 - p) / (d ^ 2 : ℝ)) : ℂ) • 1

lemma isoState_isDensity {p : ℝ} {d : ℕ} (hd : 1 ≤ d) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsDensity (isoState p d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc1 : (0 : ℝ) ≤ (1 - p) / (d ^ 2 : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · refine Matrix.PosSemidef.add ?_ ?_
    · exact (ketBra_posSemidef (phiVec d)).smul (by exact_mod_cast hp0)
    · exact Matrix.PosSemidef.one.smul (by exact_mod_cast hc1)
  · simp only [isoState, trace_add, trace_smul, smul_eq_mul,
      (phiPlus_isDensity hd).2, mul_one, trace_one, Fintype.card_prod, Fintype.card_fin]
    have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring

lemma isoState_swap (p : ℝ) (d : ℕ) :
    reindexLin (swapProdEquiv (Fin d)) (isoState p d) = isoState p d := by
  simp [isoState, map_add, map_smul, phiPlus_swap, reindexLin_one]

/-- Bell vectors `|β_P⟩ = (I ⊗ P)|Φ₂⟩`. -/
noncomputable def bellVec (P : Pauli) : Fin 2 × Fin 2 → ℂ :=
  (tensor (1 : Matrix (Fin 2) (Fin 2) ℂ) (pauliMat P)).mulVec (phiVec 2)

/-- Bell state projectors `β_P = |β_P⟩⟨β_P|`. -/
noncomputable def bellState (P : Pauli) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ketBra (bellVec P)

lemma bellState_eq_conj (P : Pauli) :
    bellState P = tensor 1 (pauliMat P) * phiPlus 2 * (tensor 1 (pauliMat P))ᴴ := by
  rw [bellState, bellVec, ← ketBra_mul_vec]; rfl

lemma bellState_I : bellState .I = phi2Proj := by
  rw [bellState_eq_conj, pauliMat_I, tensor_one, conjTranspose_one, one_mul, mul_one,
    phiPlus_two_eq_phi2Proj]

lemma bellState_isDensity (P : Pauli) : IsDensity (bellState P) := by
  rw [bellState_eq_conj]
  refine ⟨(phiPlus_isDensity (by omega)).1.mul_mul_conjTranspose_same _, ?_⟩
  rw [Matrix.trace_mul_cycle, tensor_conjTranspose, conjTranspose_one, pauliMat_conjTranspose,
    tensor_mul, one_mul, pauliMat_mul_self, tensor_one, one_mul]
  exact (phiPlus_isDensity (by omega)).2

lemma bellFid_bellState_I : bellFid (bellState .I) = 1 := by
  rw [bellState_I, bellFid, phi2Proj, trace_mul_ketBra]
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  simp [dotProduct, mulVec, ketBra_apply, phi2Vec, Fintype.sum_prod_type, Fin.sum_univ_two, hsq]

lemma bellFid_isoState_two (v : ℝ) : bellFid (isoState v 2) = (1 + 3 * v) / 4 := by
  rw [isoState, phiPlus_two_eq_phi2Proj]
  have h1 : bellFid phi2Proj = 1 := by rw [← bellState_I]; exact bellFid_bellState_I
  have h2 : bellFid (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
    simp only [bellFid, one_mul, phi2Proj, ketBra_trace]
    have hsq : (Real.sqrt 2 : ℝ) / 2 * ((Real.sqrt 2 : ℝ) / 2) = 1 / 2 := by
      have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, phi2Vec, hsq]
  have hadd : bellFid ((v : ℂ) • phi2Proj + (((1 - v) / (2 ^ 2 : ℝ)) : ℂ) • 1) =
      v * bellFid phi2Proj + ((1 - v) / 4) * bellFid 1 := by
    have hsm : (v : ℂ) • phi2Proj + (((1 - v) / (2 ^ 2 : ℝ)) : ℂ) • (1 : Matrix _ _ ℂ) =
        v • phi2Proj + ((1 - v) / 4) • (1 : Matrix _ _ ℂ) := by
      congr 1
      · ext i j; simp [Complex.real_smul]; left; ring
    rw [hsm]
    change bellFidLinear _ = _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  rw [show (((1 - v) / ((2 : ℕ) ^ 2 : ℝ)) : ℂ) = (((1 - v) / (2 ^ 2 : ℝ)) : ℂ) by push_cast; rfl]
  rw [hadd, h1, h2]; ring

/-! ## 3. Depolarizing channel `D_λ^(d)` -/

/-- Depolarizing channel `D_λ^(d)(X) = λ X + ((1 - λ) / d) Tr(X) I_d`. -/
noncomputable def depol (lam : ℝ) (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := (lam : ℂ) • X + (((1 - lam) / (d : ℝ)) : ℂ) • (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ))
  map_add' X Y := by simp [smul_add, add_smul, trace_add]; abel
  map_smul' c X := by
    ext i j
    simp only [RingHom.id_apply, trace_smul, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
    ring

lemma depol_apply (lam : ℝ) (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) :
    depol lam d X =
      (lam : ℂ) • X + (((1 - lam) / (d : ℝ)) : ℂ) • (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
  rfl

/-- Apply a single-system linear channel on the second factor of `γ × α`. -/
def onRight {γ α β : Type*} [Fintype α] [Fintype β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :
    Matrix (γ × α) (γ × α) ℂ →ₗ[ℂ] Matrix (γ × β) (γ × β) ℂ where
  toFun ρ := Matrix.of fun (g₁, b₁) (g₂, b₂) =>
    Φ (Matrix.of fun a₁ a₂ => ρ (g₁, a₁) (g₂, a₂)) b₁ b₂
  map_add' ρ₁ ρ₂ := by
    ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩
    have h : (Matrix.of fun a₁ a₂ => (ρ₁ + ρ₂) (g₁, a₁) (g₂, a₂)) =
        (Matrix.of fun a₁ a₂ => ρ₁ (g₁, a₁) (g₂, a₂)) +
        (Matrix.of fun a₁ a₂ => ρ₂ (g₁, a₁) (g₂, a₂)) := rfl
    change Φ (Matrix.of fun a₁ a₂ => (ρ₁ + ρ₂) (g₁, a₁) (g₂, a₂)) b₁ b₂ = _
    rw [h, map_add]; rfl
  map_smul' c ρ := by
    ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩
    have h : (Matrix.of fun a₁ a₂ => (c • ρ) (g₁, a₁) (g₂, a₂)) =
        c • (Matrix.of fun a₁ a₂ => ρ (g₁, a₁) (g₂, a₂)) := rfl
    change Φ (Matrix.of fun a₁ a₂ => (c • ρ) (g₁, a₁) (g₂, a₂)) b₁ b₂ = _
    rw [h, map_smul]; rfl

lemma onRight_apply {γ α β : Type*} [Fintype α] [Fintype β]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (ρ : Matrix (γ × α) (γ × α) ℂ)
    (p q : γ × β) :
    onRight Φ ρ p q = Φ (Matrix.of fun a₁ a₂ => ρ (p.1, a₁) (q.1, a₂)) p.2 q.2 := rfl

lemma onRight_comp {γ α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ]
    (Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) (Ψ : Matrix β β ℂ →ₗ[ℂ] Matrix δ δ ℂ) :
    onRight (γ := γ) (Ψ.comp Φ) = (onRight (γ := γ) Ψ).comp (onRight (γ := γ) Φ) := by
  ext ρ ⟨g₁, d₁⟩ ⟨g₂, d₂⟩
  simp only [LinearMap.comp_apply, onRight_apply]
  congr 1

lemma onRight_depol_eq {γ : Type*} {d : ℕ} (lam : ℝ) (ρ : Matrix (γ × Fin d) (γ × Fin d) ℂ) :
    onRight (depol lam d) ρ =
      (lam : ℂ) • ρ + (((1 - lam) / (d : ℝ)) : ℂ) •
        Matrix.of fun (g₁, b₁) (g₂, b₂) =>
          (∑ a : Fin d, ρ (g₁, a) (g₂, a)) * (1 : Matrix (Fin d) (Fin d) ℂ) b₁ b₂ := by
  ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩
  simp [onRight_apply, depol_apply, Matrix.trace]

/-- (4.1a) `(id ⊗ D_p^(d))(φ⁺_d) = ρ(p, d)`. -/
lemma onRight_depol_phiPlus {d : ℕ} (hd : 1 ≤ d) (p : ℝ) :
    onRight (depol p d) (phiPlus d) = isoState p d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : ((Real.sqrt d)⁻¹ : ℂ) * star ((Real.sqrt d)⁻¹ : ℂ) = ((d : ℂ)⁻¹) := by
    rw [show star ((Real.sqrt d)⁻¹ : ℂ) = ((Real.sqrt d)⁻¹ : ℂ) by simp [← Complex.ofReal_inv]]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le]
    push_cast; rfl
  rw [onRight_depol_eq, isoState]
  congr 1
  ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩
  simp only [Matrix.smul_apply, smul_eq_mul, of_apply, phiPlus, ketBra_apply, phiVec,
    Matrix.one_apply, Prod.mk.injEq]
  have hsum : ∑ a : Fin d,
      (if g₁ = a then ((Real.sqrt d)⁻¹ : ℂ) else 0) *
      star (if g₂ = a then ((Real.sqrt d)⁻¹ : ℂ) else 0) =
      if g₁ = g₂ then (d : ℂ)⁻¹ else 0 := by
    by_cases h : g₁ = g₂
    · subst h
      rw [if_pos rfl, Finset.sum_eq_single g₁]
      · simp only [↓reduceIte]
        exact hsq
      · intro a _ ha; simp [ha.symm]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : g₁ = a
      · subst ha; simp [Ne.symm h]
      · simp [ha]
  rw [hsum]
  by_cases hg : g₁ = g₂ <;> by_cases hb : b₁ = b₂ <;> simp [hg, hb]
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp

/-- (4.1b) `D_λ ∘ D_μ = D_{λμ}`. -/
lemma depol_comp {d : ℕ} (hd : 1 ≤ d) (lam mu : ℝ) :
    (depol lam d).comp (depol mu d) = depol (lam * mu) d := by
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext X i j
  simp only [LinearMap.comp_apply, depol_apply, trace_add, trace_smul, smul_eq_mul, trace_one,
    Fintype.card_fin, Matrix.add_apply, Matrix.smul_apply]
  push_cast
  field_simp
  ring

/-- (4.1b) `(id ⊗ D_λ)(ρ(p, d)) = ρ(λp, d)`. -/
lemma onRight_depol_isoState {d : ℕ} (hd : 1 ≤ d) (lam p : ℝ) :
    onRight (depol lam d) (isoState p d) = isoState (lam * p) d := by
  rw [← onRight_depol_phiPlus hd p, ← LinearMap.comp_apply, ← onRight_comp, depol_comp hd,
    onRight_depol_phiPlus hd]

/-- (4.1d) Unitary covariance `D_λ(U X Uᴴ) = U D_λ(X) Uᴴ`. -/
lemma depol_unitary_cov {d : ℕ} (lam : ℝ) {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U * Uᴴ = 1) (X : Matrix (Fin d) (Fin d) ℂ) :
    depol lam d (U * X * Uᴴ) = U * depol lam d X * Uᴴ := by
  have htr : (U * X * Uᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_cycle, mul_eq_one_comm.mp hU, one_mul]
  simp only [depol_apply, htr, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU]

/-- Pauli error probability under `D_q^(2)`. -/
noncomputable def pauliProb (q : ℝ) (P : Pauli) : ℝ :=
  if P = .I then (1 + 3 * q) / 4 else (1 - q) / 4

lemma pauliProb_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P : Pauli) :
    0 ≤ pauliProb q P := by
  unfold pauliProb; split_ifs <;> linarith

lemma pauliProb_sum_one (q : ℝ) : ∑ P : Pauli, pauliProb q P = 1 := by
  have huniv : (Finset.univ : Finset Pauli) = {.I, .X, .Y, .Z} := by
    ext P; cases P <;> simp
  rw [huniv]
  simp [pauliProb]
  ring

/-- (4.1e) Pauli form of the qubit depolarizing channel. -/
lemma depol_two_pauli_form (q : ℝ) (w : Matrix (Fin 2) (Fin 2) ℂ) :
    depol q 2 w = ∑ P : Pauli, (pauliProb q P : ℂ) • (pauliMat P * w * pauliMat P) := by
  have htw := pauli_twirl w
  have huniv : (Finset.univ : Finset Pauli) = {.I, .X, .Y, .Z} := by
    ext P; cases P <;> simp
  rw [huniv] at htw ⊢
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
    or_self, not_false_eq_true, Finset.sum_singleton, pauliProb, ↓reduceIte,
    pauliMat_I, one_mul, mul_one] at htw ⊢
  have hXYZ : pauliMat .X * w * pauliMat .X + pauliMat .Y * w * pauliMat .Y +
      pauliMat .Z * w * pauliMat .Z = (2 * w.trace) • 1 - w := by
    have : w + (pauliMat .X * w * pauliMat .X + pauliMat .Y * w * pauliMat .Y +
        pauliMat .Z * w * pauliMat .Z) = (2 * w.trace) • 1 := by
      simpa [add_assoc] using htw
    exact eq_sub_of_add_eq' this
  ext i j
  have h' := congr_fun (congr_fun hXYZ i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    depol_apply] at h' ⊢
  push_cast at h' ⊢
  calc (q : ℂ) * w i j + (1 - (q : ℂ)) / 2 * (w.trace * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
      = ((1 + 3 * (q : ℂ)) / 4) * w i j + ((1 - (q : ℂ)) / 4) *
          ((2 * w.trace) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j - w i j) := by ring
    _ = ((1 + 3 * (q : ℂ)) / 4) * w i j + ((1 - (q : ℂ)) / 4) *
          ((pauliMat .X * w * pauliMat .X) i j +
            ((pauliMat .Y * w * pauliMat .Y) i j + (pauliMat .Z * w * pauliMat .Z) i j)) := by
        rw [← h']; ring
    _ = _ := by ring

/-- Explicit Kraus operators for `D_λ^(d)` (`lam ∈ [0, 1]`, `d ≥ 1`). -/
noncomputable def depolKraus (lam : ℝ) (d : ℕ) :
    Option (Fin d × Fin d) → Matrix (Fin d) (Fin d) ℂ
  | none => (Real.sqrt lam : ℂ) • 1
  | some (i, j) => (Real.sqrt ((1 - lam) / (d : ℝ)) : ℂ) •
      Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

lemma depolKraus_TP {lam : ℝ} {d : ℕ} (hd : 1 ≤ d) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∑ k : Option (Fin d × Fin d), (depolKraus lam d k)ᴴ * depolKraus lam d k = 1 := by
  have hsq1 : (Real.sqrt lam : ℂ) * (Real.sqrt lam : ℂ) = (lam : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  have hsq2 : (Real.sqrt ((1 - lam) / (d : ℝ)) : ℂ) * (Real.sqrt ((1 - lam) / (d : ℝ)) : ℂ) =
      (((1 - lam) / (d : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  ext r c
  simp only [Matrix.add_apply, Matrix.sum_apply, depolKraus, conjTranspose_smul,
    conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, Matrix.smul_apply,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Matrix.mul_apply,
    conjTranspose_apply, of_apply, Matrix.one_apply]
  have hsq1' : (Real.sqrt lam : ℂ) * ((Real.sqrt lam : ℂ) * (if r = c then 1 else 0)) =
      (lam : ℂ) * (if r = c then 1 else 0) := by rw [← mul_assoc, hsq1]
  have hsum : ∑ i : Fin d, ∑ j : Fin d,
      (((1 - lam) / (d : ℝ)) : ℂ) *
        ∑ m : Fin d, (if m = i ∧ r = j then (1 : ℂ) else 0) *
          (if m = i ∧ c = j then 1 else 0) =
      (((1 - lam) / (d : ℝ)) : ℂ) * (d : ℂ) * (if r = c then 1 else 0) := by
    have hinner : ∀ i j : Fin d,
        ∑ m : Fin d, (if m = i ∧ r = j then (1 : ℂ) else 0) *
          (if m = i ∧ c = j then 1 else 0) =
        if r = j ∧ c = j then 1 else 0 := by
      intro i j
      rw [Finset.sum_eq_single i]
      · by_cases hr : r = j <;> by_cases hc : c = j <;> simp [hr, hc]
      · intro m _ hm; simp [hm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner, ← Finset.mul_sum]
    by_cases hrc : r = c
    · subst hrc
      simp only [and_self, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    · simp only [ite_eq_right hrc, mul_zero]
      have : ∀ j : Fin d, ¬ (r = j ∧ c = j) := fun j ⟨h1, h2⟩ => hrc (h1.trans h2.symm)
      simp [this]
  have hstar_ite : ∀ (p : Prop) [Decidable p], starRingEnd ℂ (if p then (1 : ℂ) else 0) =
      if p then 1 else 0 := fun p _ => by split_ifs <;> simp
  simp_rw [hstar_ite, ← mul_assoc, hsq1, hsq2]
  calc (lam : ℂ) * (if r = c then 1 else 0) +
        ∑ x : Fin d, ∑ y : Fin d,
          (((1 - lam) / (d : ℝ)) : ℂ) *
            ∑ m : Fin d, (if m = x ∧ r = y then (1 : ℂ) else 0) *
              (if m = x ∧ c = y then 1 else 0)
      = (lam : ℂ) * (if r = c then 1 else 0) +
          (((1 - lam) / (d : ℝ)) : ℂ) * (d : ℂ) * (if r = c then 1 else 0) := by
        exact congrArg _ hsum
    _ = if r = c then 1 else 0 := by
        have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp; ring

lemma depolKraus_eq_depol {lam : ℝ} {d : ℕ} (hd : 1 ≤ d) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    ∑ k : Option (Fin d × Fin d), depolKraus lam d k * X * (depolKraus lam d k)ᴴ =
      depol lam d X := by
  have hsq1 : (Real.sqrt lam : ℂ) * (Real.sqrt lam : ℂ) = (lam : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  have hsq2 : (Real.sqrt ((1 - lam) / (d : ℝ)) : ℂ) * (Real.sqrt ((1 - lam) / (d : ℝ)) : ℂ) =
      (((1 - lam) / (d : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  ext r c
  simp only [Matrix.add_apply, Matrix.sum_apply, depolKraus, conjTranspose_smul,
    conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, Matrix.smul_apply,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal, depol_apply,
    Matrix.one_apply, Matrix.trace, diag_apply]
  have hmul : ∀ i j : Fin d,
      ((Matrix.of fun a b : Fin d => if a = i ∧ b = j then (1 : ℂ) else 0) * X *
        (Matrix.of fun a b : Fin d => if a = i ∧ b = j then (1 : ℂ) else 0)ᴴ) r c =
      if r = i ∧ c = i then X j j else 0 := by
    intro i j
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply]
    by_cases hri : r = i <;> by_cases hci : c = i
    · subst hri; subst hci
      simp only [true_and, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp [Finset.sum_eq_single j]
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hri, hci]
    · simp [hri, hci]
    · simp [hri, hci]
  have hsum : ∑ i : Fin d, ∑ j : Fin d,
      (((1 - lam) / (d : ℝ)) : ℂ) *
        (if r = i ∧ c = i then X j j else 0) =
      (((1 - lam) / (d : ℝ)) : ℂ) * ((∑ j : Fin d, X j j) * (if r = c then 1 else 0)) := by
    by_cases hrc : r = c
    · subst hrc
      simp only [and_self, ↓reduceIte, mul_one, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [ite_eq_right hrc, mul_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have : ¬ (r = i ∧ c = i) := fun ⟨h1, h2⟩ => hrc (h1.trans h2.symm)
      simp [this]
  simp_rw [← mul_assoc, hsq1, hsq2]
  calc (lam : ℂ) * X r c +
        ∑ i : Fin d, ∑ j : Fin d,
          (((1 - lam) / (d : ℝ)) : ℂ) *
            ((Matrix.of fun a b : Fin d => if a = i ∧ b = j then (1 : ℂ) else 0) * X *
              (Matrix.of fun a b : Fin d => if a = i ∧ b = j then (1 : ℂ) else 0)ᴴ) r c
      = (lam : ℂ) * X r c + ∑ i : Fin d, ∑ j : Fin d,
          (((1 - lam) / (d : ℝ)) : ℂ) * (if r = i ∧ c = i then X j j else 0) := by
        congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hmul]
    _ = _ := by
        rw [hsum]
        congr 1
        push_cast; ring

/-- `depol` applied locally at a vertex `v₀` as an `IsLOCC` channel. -/
lemma depol_local_isLOCC {V : Type} [Fintype V] [DecidableEq V] {H : V → Type}
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    (v₀ : V) {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (e : H v₀ ≃ Fin d) :
    let eIn : ∀ v, H v ≃ updType H v₀ (Fin d) v := fun v =>
      if h : v = v₀ then (Equiv.cast (congrArg H h)).trans (e.trans (Equiv.cast (by simp [updType, h])))
      else Equiv.cast (by simp [updType, h])
    let eOut : ∀ v, updType (updType H v₀ (Fin d)) v₀ (Fin d) v ≃ H v := fun v =>
      if h : v = v₀ then (Equiv.cast (by simp [updType, h])).trans (e.symm.trans (Equiv.cast (congrArg H h.symm)))
      else Equiv.cast (by simp [updType, h])
    IsLOCC ((reindexLin (Equiv.piCongrRight eOut)).comp
      ((localCPTP (H := updType H v₀ (Fin d)) v₀
          (fun k => Matrix.of fun (r : Fin d) (s : updType H v₀ (Fin d) v₀) =>
            depolKraus lam d k r (cast (by simp [updType]) s))).comp
        (reindexLin (Equiv.piCongrRight eIn)))) := by
  intro eIn eOut
  refine IsLOCC.congrEquiv eIn eOut (IsLOCC.localCPTP_isLOCC v₀ _ ?_)
  have h := depolKraus_TP hd h0 h1
  ext x₁ x₂
  have hx := congr_fun (congr_fun h (cast (by simp [updType]) x₁)) (cast (by simp [updType]) x₂)
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
    Matrix.one_apply] at hx ⊢
  convert hx using 1
  simp [cast_inj]

/-! ## 4. Multi-qubit i.i.d. Pauli noise `D_q^{⊗ α}` -/

/-- Tensor product of single-qubit Paulis indexed by `α`. -/
def pauliPi {α : Type*} [Fintype α] (Q : α → Pauli) :
    Matrix (α → Fin 2) (α → Fin 2) ℂ :=
  piTensor (fun t => pauliMat (Q t))

/-- Applying `depol q 2` to every qubit in `α` yields an i.i.d. random Pauli channel. -/
lemma depol_two_pi_eq_pauli_sum {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ]
    (q : ℝ) (σ : Matrix (γ × (α → Fin 2)) (γ × (α → Fin 2)) ℂ) :
    let applyOne : α → (Matrix (γ × (α → Fin 2)) (γ × (α → Fin 2)) ℂ →ₗ[ℂ]
        Matrix (γ × (α → Fin 2)) (γ × (α → Fin 2)) ℂ) :=
      fun t =>
        let e : (α → Fin 2) ≃ ({s // s ≠ t} → Fin 2) × Fin 2 :=
          { toFun := fun f => (fun s => f s.1, f t)
            invFun := fun p s => if h : s = t then p.2 else p.1 ⟨s, h⟩
            left_inv := fun f => funext fun s => by by_cases h : s = t <;> simp [h]
            right_inv := fun ⟨g, b⟩ => Prod.ext (funext fun ⟨s, hs⟩ => by simp [hs]) (by simp) }
        (reindexLin ((Equiv.refl γ).prodCongr e.symm)).comp
          (((reindexLin (Equiv.prodAssoc γ ({s // s ≠ t} → Fin 2) (Fin 2))).comp
            ((onRight (γ := γ × ({s // s ≠ t} → Fin 2)) (depol q 2)).comp
              (reindexLin (Equiv.prodAssoc γ ({s // s ≠ t} → Fin 2) (Fin 2)).symm))).comp
            (reindexLin ((Equiv.refl γ).prodCongr e)))
    ∀ (s : Finset α),
      (s.toList.foldl (fun acc t => (applyOne t).comp acc) LinearMap.id) σ =
      ∑ Q : {t // t ∈ s} → Pauli,
        (∏ t, (pauliProb q (Q t) : ℂ)) •
          (tensor (1 : Matrix γ γ ℂ)
              (piTensor fun t : α => if h : t ∈ s then pauliMat (Q ⟨t, h⟩) else 1)) * σ *
          (tensor (1 : Matrix γ γ ℂ)
              (piTensor fun t : α => if h : t ∈ s then pauliMat (Q ⟨t, h⟩) else 1))ᴴ := by
  intro applyOne s
  -- Prove via list induction on nodup lists
  have hlist : ∀ (l : List α), l.Nodup →
      (l.foldl (fun acc t => (applyOne t).comp acc) LinearMap.id) σ =
      ∑ Q : {t // t ∈ l} → Pauli,
        (∏ t, (pauliProb q (Q t) : ℂ)) •
          (tensor (1 : Matrix γ γ ℂ)
              (piTensor fun t : α => if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else 1)) * σ *
          (tensor (1 : Matrix γ γ ℂ)
              (piTensor fun t : α => if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else 1))ᴴ := by
    intro l hnd
    induction l using List.reverseRecOn with
    | nil =>
      simp only [List.foldl_nil, LinearMap.id_apply, List.not_mem_nil, ↓reduceDIte]
      have huniq : Unique ({t // t ∈ ([] : List α)} → Pauli) :=
        ⟨⟨fun t => (List.not_mem_nil t.2).elim⟩, fun f => funext fun t => (List.not_mem_nil t.2).elim⟩
      rw [Fintype.sum_unique]
      have hprod : (∏ t : {t // t ∈ ([] : List α)}, (pauliProb q ((fun t => (List.not_mem_nil t.2).elim) t) : ℂ)) = 1 :=
        Finset.prod_empty
      rw [show (default : {t // t ∈ ([] : List α)} → Pauli) = fun t => (List.not_mem_nil t.2).elim from
        funext fun t => (List.not_mem_nil t.2).elim]
      rw [hprod, one_smul, piTensor_one, tensor_one, conjTranspose_one, one_mul, mul_one]
    | append_singleton l t₀ ih =>
      rw [List.nodup_append] at hnd
      have hnd_l : l.Nodup := hnd.1
      have hnotmem : t₀ ∉ l := fun h => hnd.2.2 t₀ h t₀ (List.mem_singleton_self t₀) rfl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, LinearMap.comp_apply, ih hnd_l]
      rw [map_sum]
      have hstep : ∀ (Q : {t // t ∈ l} → Pauli),
          applyOne t₀ ((∏ t, (pauliProb q (Q t) : ℂ)) •
            (tensor (1 : Matrix γ γ ℂ)
              (piTensor fun t : α => if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else 1)) * σ *
            (tensor (1 : Matrix γ γ ℂ)
              (piTensor fun t : α => if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else 1))ᴴ) =
          ∑ P : Pauli, ((∏ t, (pauliProb q (Q t) : ℂ)) * (pauliProb q P : ℂ)) •
            (tensor (1 : Matrix γ γ ℂ)
              (piTensor fun t : α =>
                if h : t ∈ l then pauliMat (Q ⟨t, h⟩)
                else if t = t₀ then pauliMat P else 1)) * σ *
            (tensor (1 : Matrix γ γ ℂ)
              (piTensor fun t : α =>
                if h : t ∈ l then pauliMat (Q ⟨t, h⟩)
                else if t = t₀ then pauliMat P else 1))ᴴ := by
        intro Q
        rw [smul_mul_assoc, smul_mul_assoc, map_smul]
        rw [show (∑ P : Pauli, ((∏ t, (pauliProb q (Q t) : ℂ)) * (pauliProb q P : ℂ)) •
            (tensor (1 : Matrix γ γ ℂ)
              (piTensor fun t : α =>
                if h : t ∈ l then pauliMat (Q ⟨t, h⟩)
                else if t = t₀ then pauliMat P else 1)) * σ *
            (tensor (1 : Matrix γ γ ℂ)
              (piTensor fun t : α =>
                if h : t ∈ l then pauliMat (Q ⟨t, h⟩)
                else if t = t₀ then pauliMat P else 1))ᴴ) =
          (∏ t, (pauliProb q (Q t) : ℂ)) •
            ∑ P : Pauli, (pauliProb q P : ℂ) •
              (tensor (1 : Matrix γ γ ℂ)
                (piTensor fun t : α =>
                  if h : t ∈ l then pauliMat (Q ⟨t, h⟩)
                  else if t = t₀ then pauliMat P else 1)) * σ *
              (tensor (1 : Matrix γ γ ℂ)
                (piTensor fun t : α =>
                  if h : t ∈ l then pauliMat (Q ⟨t, h⟩)
                  else if t = t₀ then pauliMat P else 1))ᴴ from by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun P _ => by
              rw [← smul_smul, ← smul_mul_assoc, ← smul_mul_assoc]]
        congr 1
        set M := (tensor (1 : Matrix γ γ ℂ)
          (piTensor fun t : α => if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else 1)) * σ *
          (tensor (1 : Matrix γ γ ℂ)
            (piTensor fun t : α => if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else 1))ᴴ
        -- Expand applyOne t₀ M using depol_two_pauli_form
        dsimp only [applyOne]
        ext ⟨g₁, f₁⟩ ⟨g₂, f₂⟩
        simp only [LinearMap.comp_apply, reindexLin_apply, onRight_apply, depol_two_pauli_form,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
          Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
          Prod.map_apply, Equiv.refl_apply, Equiv.symm_symm,
          Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        refine Finset.sum_congr rfl fun P _ => ?_
        congr 1
        have hpauli : ∀ (u v : α → Fin 2) (b : Fin 2),
            piTensor (fun t : α =>
              if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else if t = t₀ then pauliMat P else 1)
              u v =
            piTensor (fun t : α => if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else 1)
              (fun t => if t = t₀ then v t₀ else u t) v * pauliMat P (u t₀) (v t₀) := by
          intro u v _
          simp only [piTensorRect_apply]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀),
              ← Finset.mul_prod_erase Finset.univ
                (fun t => (if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else 1)
                  (if t = t₀ then v t₀ else u t) (v t)) (Finset.mem_univ t₀)]
          simp only [dif_neg hnotmem, ↓reduceIte, Matrix.one_apply_eq, one_mul]
          rw [mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun t ht => ?_
          have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
          simp [hne]
        have hmul_eq : ∀ (x : γ × (α → Fin 2)) (y : γ × (α → Fin 2)),
            (tensor (1 : Matrix γ γ ℂ)
              (piTensor fun t : α =>
                if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else if t = t₀ then pauliMat P else 1) * σ *
              (tensor (1 : Matrix γ γ ℂ)
                (piTensor fun t : α =>
                  if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else if t = t₀ then pauliMat P else 1))ᴴ)
              x y =
            ∑ a₁ : Fin 2, ∑ a₂ : Fin 2,
              pauliMat P (x.2 t₀) a₁ * M (x.1, fun t => if t = t₀ then a₁ else x.2 t)
                (y.1, fun t => if t = t₀ then a₂ else y.2 t) * pauliMat P a₂ (y.2 t₀) := by
          intro x y
          let Qp : Matrix (α → Fin 2) (α → Fin 2) ℂ :=
            piTensor fun t : α =>
              if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else if t = t₀ then pauliMat P else 1
          let Q0 : Matrix (α → Fin 2) (α → Fin 2) ℂ :=
            piTensor fun t : α => if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else 1
          let Pt : Matrix (α → Fin 2) (α → Fin 2) ℂ :=
            piTensor fun t : α => if t = t₀ then pauliMat P else 1
          have hfac : Qp = Pt * Q0 := by
            have hmul : Pt * Q0 = piTensor (fun t : α =>
                (if t = t₀ then pauliMat P else 1) *
                (if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else 1)) := by
              ext u v
              simp only [Pt, Q0, Matrix.mul_apply, piTensorRect_apply]
              simp_rw [← Finset.prod_mul_distrib]
              exact (Fintype.prod_sum (fun t k =>
                (if t = t₀ then pauliMat P else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (u t) k *
                (if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else (1 : Matrix (Fin 2) (Fin 2) ℂ)) k (v t))).symm
            rw [hmul]
            exact congrArg piTensor (funext fun t => by
              by_cases ht : t ∈ l
              · have hne : t ≠ t₀ := fun h => hnotmem (h ▸ ht)
                simp only [ht, hne, ↓reduceIte, ↓reduceDIte, Matrix.one_mul]
              · by_cases h : t = t₀
                · subst h; simp only [hnotmem, ↓reduceIte, ↓reduceDIte, Matrix.mul_one]
                · simp only [ht, h, ↓reduceIte, ↓reduceDIte, Matrix.one_mul])
          have hPtH : Ptᴴ = Pt := by
            rw [show Ptᴴ = piTensor (fun t : α => (if t = t₀ then pauliMat P else 1)ᴴ) from
              piTensorRect_conjTranspose _]
            exact congrArg piTensor (funext fun t => by
              split_ifs <;> simp [pauliMat_conjTranspose])
          have htensor_fac : tensor (1 : Matrix γ γ ℂ) Qp =
              tensor 1 Pt * tensor 1 Q0 := by
            rw [hfac, tensor_mul, one_mul]
          have hM_eq : tensor (1 : Matrix γ γ ℂ) Qp * σ * (tensor (1 : Matrix γ γ ℂ) Qp)ᴴ =
              tensor (1 : Matrix γ γ ℂ) Pt * M * (tensor (1 : Matrix γ γ ℂ) Pt)ᴴ := by
            rw [htensor_fac, conjTranspose_mul]
            change (tensor (1 : Matrix γ γ ℂ) Pt * tensor 1 Q0 * σ) *
              ((tensor (1 : Matrix γ γ ℂ) Q0)ᴴ * (tensor (1 : Matrix γ γ ℂ) Pt)ᴴ) =
              tensor (1 : Matrix γ γ ℂ) Pt * (tensor 1 Q0 * σ * (tensor 1 Q0)ᴴ) * (tensor 1 Pt)ᴴ
            simp only [Matrix.mul_assoc]
          change (tensor (1 : Matrix γ γ ℂ) Qp * σ * (tensor (1 : Matrix γ γ ℂ) Qp)ᴴ) x y = _
          rw [hM_eq]
          simp only [Matrix.mul_apply, tensor_apply, conjTranspose_apply, star_mul']
          have h1s : ∀ g : γ, star ((1 : Matrix γ γ ℂ) y.1 g) = (1 : Matrix γ γ ℂ) y.1 g := fun g => by
            by_cases h : y.1 = g <;> simp [Matrix.one_apply, h]
          have hPs : ∀ v : α → Fin 2, star (Pt y.2 v) = Pt v y.2 := fun v => by
            simpa [conjTranspose_apply] using congr_fun (congr_fun hPtH v) y.2
          simp_rw [h1s, hPs]
          have hPt_entry : ∀ u v : α → Fin 2,
              Pt u v = if ∀ t, t ≠ t₀ → u t = v t then pauliMat P (u t₀) (v t₀) else 0 := by
            intro u v
            simp only [Pt, piTensorRect_apply]
            by_cases h : ∀ t, t ≠ t₀ → u t = v t
            · rw [if_pos h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀)]
              simp only [↓reduceIte]
              have : ∏ t ∈ Finset.univ.erase t₀,
                  (if t = t₀ then pauliMat P else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (u t) (v t) = 1 :=
                Finset.prod_eq_one fun t ht => by
                  have hne := Finset.ne_of_mem_erase ht
                  simp [hne, h t hne, Matrix.one_apply]
              rw [this, mul_one]
            · rw [if_neg h]
              push_neg at h
              obtain ⟨t, htne, hne⟩ := h
              exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [htne, hne])
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single y.1]
          · simp only [Matrix.one_apply_eq, one_mul]
            let emb : Fin 2 → (α → Fin 2) := fun a t => if t = t₀ then a else y.2 t
            have hsum_y : ∀ F : (α → Fin 2) → ℂ,
                ∑ v : α → Fin 2, (if ∀ t, t ≠ t₀ → v t = y.2 t then F v else 0) =
                ∑ a₂ : Fin 2, F (emb a₂) := by
              intro F
              rw [← (Finset.sum_subset (Finset.subset_univ (Finset.image emb Finset.univ)) ?_)]
              · rw [Finset.sum_image (fun a _ b _ h => by simpa [emb] using congr_fun h t₀)]
                refine Finset.sum_congr rfl fun a₂ _ => ?_
                have : ∀ t, t ≠ t₀ → emb a₂ t = y.2 t := fun t ht => by simp [emb, ht]
                rw [if_pos this]
              · intro v _ hv
                by_cases hall : ∀ t, t ≠ t₀ → v t = y.2 t
                · exfalso; apply hv
                  rw [Finset.mem_image]
                  refine ⟨v t₀, Finset.mem_univ _, funext fun t => ?_⟩
                  by_cases ht : t = t₀ <;> simp [emb, ht, hall]
                · rw [if_neg hall]
            have hstep_y :
                ∑ v : α → Fin 2,
                  (∑ u : γ × (α → Fin 2),
                    (1 : Matrix γ γ ℂ) x.1 u.1 * Pt x.2 u.2 * M u (y.1, v)) *
                  Pt v y.2 =
                ∑ a₂ : Fin 2,
                  (∑ u : γ × (α → Fin 2),
                    (1 : Matrix γ γ ℂ) x.1 u.1 * Pt x.2 u.2 * M u (y.1, emb a₂)) *
                  pauliMat P a₂ (y.2 t₀) := by
              have hsy := hsum_y (fun v =>
                (∑ u : γ × (α → Fin 2),
                  (1 : Matrix γ γ ℂ) x.1 u.1 * Pt x.2 u.2 * M u (y.1, v)) *
                pauliMat P (v t₀) (y.2 t₀))
              simp_rw [hPt_entry, mul_ite, mul_zero] at hsy ⊢
              rw [hsy]
              rw [Fin.sum_univ_two, Fin.sum_univ_two]
              dsimp only [emb]
              simp only [↓reduceIte]
            rw [hstep_y]
            let embX : Fin 2 → (α → Fin 2) := fun a t => if t = t₀ then a else x.2 t
            have hinner : ∀ a₂ : Fin 2,
                (∑ u : γ × (α → Fin 2),
                  (1 : Matrix γ γ ℂ) x.1 u.1 * Pt x.2 u.2 * M u (y.1, emb a₂)) =
                ∑ a₁ : Fin 2, pauliMat P (x.2 t₀) a₁ * M (x.1, embX a₁) (y.1, emb a₂) := by
              intro a₂
              rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1]
              · simp only [Matrix.one_apply_eq, one_mul, hPt_entry, ite_mul, zero_mul]
                have hsum_x : ∀ F : (α → Fin 2) → ℂ,
                    ∑ v : α → Fin 2, (if ∀ t, t ≠ t₀ → x.2 t = v t then F v else 0) =
                    ∑ a₁ : Fin 2, F (embX a₁) := by
                  intro F
                  rw [← (Finset.sum_subset (Finset.subset_univ (Finset.image embX Finset.univ)) ?_)]
                  · rw [Finset.sum_image (fun a _ b _ h => by simpa [embX] using congr_fun h t₀)]
                    refine Finset.sum_congr rfl fun a₁ _ => ?_
                    have : ∀ t, t ≠ t₀ → x.2 t = embX a₁ t := fun t ht => by simp [embX, ht]
                    rw [if_pos this]
                  · intro v _ hv
                    by_cases hall : ∀ t, t ≠ t₀ → x.2 t = v t
                    · exfalso; apply hv
                      rw [Finset.mem_image]
                      refine ⟨v t₀, Finset.mem_univ _, funext fun t => ?_⟩
                      by_cases ht : t = t₀ <;> simp [embX, ht, hall]
                    · rw [if_neg hall]
                simpa [embX] using hsum_x (fun v => pauliMat P (x.2 t₀) (v t₀) * M (x.1, v) (y.1, emb a₂))
              · intro g _ hg; simp [Matrix.one_apply_ne hg.symm]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp_rw [hinner, Finset.sum_mul]
            rw [Finset.sum_comm]
          · intro g _ hg; simp [Matrix.one_apply, hg.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hstep_lhs :
            (pauliMat P * (Matrix.of fun a₁ a₂ =>
              M (g₁, fun s => if h : s = t₀ then a₁ else f₁ s)
                (g₂, fun s => if h : s = t₀ then a₂ else f₂ s)) * pauliMat P) (f₁ t₀) (f₂ t₀) =
            ∑ a₁ : Fin 2, ∑ a₂ : Fin 2,
              pauliMat P (f₁ t₀) a₁ * M (g₁, fun t => if t = t₀ then a₁ else f₁ t)
                (g₂, fun t => if t = t₀ then a₂ else f₂ t) * pauliMat P a₂ (f₂ t₀) := by
          simp only [Matrix.mul_apply, of_apply]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by
            simp only [dite_eq_ite]
        rw [smul_mul_assoc, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul]
        exact congrArg (fun z => (pauliProb q P : ℂ) * z) (hstep_lhs.trans (hmul_eq (g₁, f₁) (g₂, f₂)).symm)
      simp_rw [hstep]
      rw [← Fintype.sum_prod_type']
      let eQ : ({t // t ∈ l} → Pauli) × Pauli ≃ ({t // t ∈ l ++ [t₀]} → Pauli) :=
        { toFun := fun ⟨Q, P⟩ t =>
            if h : t.1 ∈ l then Q ⟨t.1, h⟩ else P
          invFun := fun Q' =>
            (fun t => Q' ⟨t.1, List.mem_append_left _ t.2⟩,
             Q' ⟨t₀, List.mem_append_right _ (List.mem_singleton_self t₀)⟩)
          left_inv := fun ⟨Q, P⟩ => Prod.ext
            (funext fun ⟨t, ht⟩ => by simp [ht])
            (by simp [hnotmem])
          right_inv := fun Q' => funext fun ⟨t, ht⟩ => by
            by_cases h : t ∈ l
            · simp [h]
            · have heq : t = t₀ := by
                rcases List.mem_append.mp ht with hl | h1
                · exact (h hl).elim
                · exact List.mem_singleton.mp h1
              subst heq; simp [hnotmem] }
      rw [← eQ.sum_comp]
      refine Finset.sum_congr rfl fun ⟨Q, P⟩ _ => ?_
      have hprod_eq : (∏ t : {t // t ∈ l ++ [t₀]}, (pauliProb q (eQ (Q, P) t) : ℂ)) =
          (∏ t : {t // t ∈ l}, (pauliProb q (Q t) : ℂ)) * (pauliProb q P : ℂ) := by
        let eIdx : {t // t ∈ l ++ [t₀]} ≃ Option {t // t ∈ l} :=
          { toFun := fun t => if h : t.1 ∈ l then some ⟨t.1, h⟩ else none
            invFun := fun o => match o with
              | none => ⟨t₀, List.mem_append_right _ (List.mem_singleton_self t₀)⟩
              | some t => ⟨t.1, List.mem_append_left _ t.2⟩
            left_inv := fun ⟨t, ht⟩ => by
              by_cases h : t ∈ l
              · simp [h]
              · have heq : t = t₀ := (List.mem_append.mp ht).resolve_left h |> List.mem_singleton.mp
                subst heq; simp [hnotmem]
            right_inv := fun o => by
              cases o with
              | none => simp [hnotmem]
              | some t => simp [t.2] }
        rw [← eIdx.symm.prod_comp, Fintype.prod_option]
        dsimp only [eIdx, eQ, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
        simp only [hnotmem, ↓reduceDIte, ↓reduceIte]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun t _ => ?_
        simp only [t.2, ↓reduceDIte]
      have hmat_eq : (fun t : α => if h : t ∈ l ++ [t₀] then pauliMat (eQ (Q, P) ⟨t, h⟩) else 1) =
          (fun t : α => if h : t ∈ l then pauliMat (Q ⟨t, h⟩) else if t = t₀ then pauliMat P else 1) := by
        funext t
        by_cases h : t ∈ l
        · simp [h, eQ, List.mem_append_left _ h]
        · by_cases ht : t = t₀
          · subst ht; simp [hnotmem, eQ]
          · have : t ∉ l ++ [t₀] := by simp [h, ht]
            simp [h, ht, this]
      have hprod_eq' : (∏ t : {t // t ∈ l ++ [t₀]}, (pauliProb q (eQ (Q, P) t) : ℂ)) =
          (∏ t : {t // t ∈ l}, (pauliProb q (Q t) : ℂ)) * (pauliProb q P : ℂ) := hprod_eq
      rw [hprod_eq', hmat_eq]
  have hS := hlist s.toList s.nodup_toList
  have hmem : ∀ t : α, t ∈ s.toList ↔ t ∈ s := fun _ => Finset.mem_toList
  let eSub : {t : α // t ∈ s.toList} ≃ {t : α // t ∈ s} :=
    { toFun := fun t => ⟨t.1, (hmem t.1).mp t.2⟩
      invFun := fun t => ⟨t.1, (hmem t.1).mpr t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let hequiv : ({t : α // t ∈ s.toList} → Pauli) ≃ ({t : α // t ∈ s} → Pauli) :=
    Equiv.arrowCongr eSub (Equiv.refl Pauli)
  rw [hS, ← hequiv.symm.sum_comp]
  refine Finset.sum_congr rfl fun Q _ => ?_
  have hpr : (∏ t : {t : α // t ∈ s.toList}, (pauliProb q (hequiv.symm Q t) : ℂ)) =
      ∏ t : {t : α // t ∈ s}, (pauliProb q (Q t) : ℂ) :=
    Fintype.prod_equiv eSub _ _ (fun _ => rfl)
  have hmt : (fun t : α => if h : t ∈ s.toList then pauliMat (hequiv.symm Q ⟨t, h⟩) else 1) =
      (fun t : α => if h : t ∈ s then pauliMat (Q ⟨t, h⟩) else 1) :=
    funext fun t => by by_cases ht : t ∈ s <;> simp [ht, hequiv, eSub, hmem]
  rw [hpr, hmt]

/-! ## 5. Generalized `d`-dimensional teleportation (4.2) -/

/-- Primitive `d`-th root of unity `ω_d = exp(2πi / d)`. -/
noncomputable def omegaD (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

lemma omegaD_pow_self {d : ℕ} (hd : 1 ≤ d) : (omegaD d) ^ d = 1 := by
  rw [omegaD, ← Complex.exp_nat_mul]
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : (d : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp
  rw [this, Complex.exp_two_pi_mul_I]

lemma omegaD_star {d : ℕ} : star (omegaD d) = (omegaD d)⁻¹ := by
  rw [omegaD, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

lemma omegaD_norm {d : ℕ} : ‖omegaD d‖ = 1 := by
  rw [omegaD]
  have : 2 * ↑Real.pi * Complex.I / (d : ℂ) = ((2 * Real.pi / (d : ℝ)) : ℝ) * Complex.I := by
    push_cast; ring
  rw [this]
  exact Complex.norm_exp_ofReal_mul_I _

lemma omegaD_sum_eq {d : ℕ} (hd : 1 ≤ d) (c₁ c₂ : Fin d) :
    ∑ b : Fin d, (omegaD d) ^ (b.val * c₁.val) * star ((omegaD d) ^ (b.val * c₂.val)) =
      if c₁ = c₂ then (d : ℂ) else 0 := by
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases h : c₁ = c₂
  · subst h
    simp only [↓reduceIte]
    have hone : ∀ b : Fin d,
        (omegaD d) ^ (b.val * c₁.val) * star ((omegaD d) ^ (b.val * c₁.val)) = 1 := by
      intro b
      rw [star_pow, omegaD_star, ← mul_pow, omegaD,
        mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow]
    simp_rw [hone]
    simp
  · rw [ite_eq_right h]
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((c₁.val : ℤ) - (c₂.val : ℤ) : ℤ) : ℂ) / (d : ℂ))
    have hterm : ∀ b : Fin d,
        (omegaD d) ^ (b.val * c₁.val) * star ((omegaD d) ^ (b.val * c₂.val)) = ζ ^ b.val := by
      intro b
      rw [star_pow, omegaD_star, omegaD, ← Complex.exp_neg, ← Complex.exp_nat_mul,
        ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    simp_rw [hterm]
    have hζd : ζ ^ d = 1 := by
      rw [← Complex.exp_nat_mul]
      have : (d : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((c₁.val : ℤ) - (c₂.val : ℤ)) / (d : ℂ)) =
          ↑((c₁.val : ℤ) - (c₂.val : ℤ)) * (2 * ↑Real.pi * Complex.I) := by
        field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hζne : ζ ≠ 1 := by
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨k, hk⟩
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk' : (((c₁.val : ℤ) - (c₂.val : ℤ) : ℤ) : ℂ) = (k : ℂ) * (d : ℂ) := by
        have := congr_arg (fun z => z * (d : ℂ) / (2 * ↑Real.pi * Complex.I)) hk
        field_simp at this
        simpa [mul_comm] using this
      have hkZ : (c₁.val : ℤ) - (c₂.val : ℤ) = k * (d : ℤ) := by exact_mod_cast hk'
      have hlt : |(c₁.val : ℤ) - (c₂.val : ℤ)| < (d : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have hkne : k ≠ 0 := by
        intro hz; subst hz; simp at hkZ
        exact h (Fin.ext (by omega))
      have : (d : ℤ) ≤ |k * (d : ℤ)| := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < d)]
        have : 1 ≤ |k| := Int.one_le_abs hkne
        nlinarith
      rw [← hkZ] at this
      omega
    have hgeom : (∑ b : Fin d, ζ ^ b.val) * (ζ - 1) = ζ ^ d - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => ζ ^ n) d]
      exact geom_sum_mul ζ d
    rw [hζd, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)

/-- Generalized Weyl unitary `X_d^a Z_d^b`. -/
noncomputable def weylMat (d : ℕ) (hd : 1 ≤ d) (a b : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun x c =>
    if x.val = (c.val + a.val) % d then (omegaD d) ^ (b.val * c.val) else 0

lemma weylMat_mul_conjTranspose {d : ℕ} (hd : 1 ≤ d) (a b : Fin d) :
    weylMat d hd a b * (weylMat d hd a b)ᴴ = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, weylMat, of_apply, conjTranspose_apply, Matrix.one_apply]
  have hbij : ∀ c₁ c₂ : Fin d, (c₁.val + a.val) % d = (c₂.val + a.val) % d → c₁ = c₂ := by
    intro c₁ c₂ h; ext
    have h1 : c₁.val + a.val ≡ c₂.val + a.val [MOD d] := h
    have h2 : c₁.val ≡ c₂.val [MOD d] := Nat.ModEq.add_right_cancel' a.val h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt c₁.isLt, Nat.mod_eq_of_lt c₂.isLt] at h2
    exact h2
  by_cases hx : x₁ = x₂
  · subst hx
    rw [if_pos rfl]
    let c₀ : Fin d := ⟨(x₁.val + d - a.val) % d, Nat.mod_lt _ hd⟩
    have hc₀ : x₁.val = (c₀.val + a.val) % d := by
      dsimp only [c₀]
      rw [Nat.mod_add_mod, show x₁.val + d - a.val + a.val = x₁.val + d by have := a.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt x₁.isLt]
    rw [Finset.sum_eq_single c₀]
    · simp only [hc₀, ↓reduceIte, star_pow, omegaD_star, ← mul_pow, omegaD,
        Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have : 2 * ↑Real.pi * Complex.I / ↑d + (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I / ↑d) = 0 := by
        simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
        ring
      rw [this, Complex.exp_zero, one_pow]
    · intro c _ hc
      have hne : x₁.val ≠ (c.val + a.val) % d := fun h => hc (hbij c c₀ (h.symm.trans hc₀))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hx]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : x₁.val = (c.val + a.val) % d
    · have h2 : x₂.val ≠ (c.val + a.val) % d := fun h => hx (Fin.ext (h1.trans h.symm))
      simp [h1, h2]
    · simp [h1]

lemma weylMat_conjTranspose_mul {d : ℕ} (hd : 1 ≤ d) (a b : Fin d) :
    (weylMat d hd a b)ᴴ * weylMat d hd a b = 1 := by
  have h := weylMat_mul_conjTranspose hd a b
  exact mul_eq_one_comm.mp h

/-- Generalized Bell measurement Kraus operators `M_{a,b} = d^{-1/2} ⟨β_{a,b}|`. -/
noncomputable def teleMeas (d : ℕ) (hd : 1 ≤ d) (ab : Fin d × Fin d) :
    Matrix Unit (Fin d × Fin d) ℂ :=
  Matrix.of fun _ (c, x) => ((Real.sqrt d)⁻¹ : ℂ) * star (weylMat d hd ab.1 ab.2 c x)

lemma teleMeas_TP {d : ℕ} (hd : 1 ≤ d) :
    ∑ ab : Fin d × Fin d, (teleMeas d hd ab)ᴴ * teleMeas d hd ab = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : ((Real.sqrt d)⁻¹ : ℂ) * ((Real.sqrt d)⁻¹ : ℂ) = ((d : ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le]
    push_cast; rfl
  ext ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply,
    teleMeas, of_apply, star_mul', Complex.star_def, Complex.conj_conj,
    show starRingEnd ℂ ((Real.sqrt d)⁻¹ : ℂ) = ((Real.sqrt d)⁻¹ : ℂ) by
      simp [← Complex.ofReal_inv], Matrix.one_apply, Prod.mk.injEq]
  rw [show ∑ ab : Fin d × Fin d,
        ((Real.sqrt d)⁻¹ : ℂ) * weylMat d hd ab.1 ab.2 c₁ x₁ *
          (((Real.sqrt d)⁻¹ : ℂ) * starRingEnd ℂ (weylMat d hd ab.1 ab.2 c₂ x₂)) =
      ∑ ab : Fin d × Fin d,
        (d : ℂ)⁻¹ * (weylMat d hd ab.1 ab.2 c₁ x₁ * star (weylMat d hd ab.1 ab.2 c₂ x₂)) from
    Finset.sum_congr rfl fun ab _ => by
      rw [Complex.star_def]
      calc ((Real.sqrt d)⁻¹ : ℂ) * weylMat d hd ab.1 ab.2 c₁ x₁ *
            (((Real.sqrt d)⁻¹ : ℂ) * starRingEnd ℂ (weylMat d hd ab.1 ab.2 c₂ x₂))
          = (((Real.sqrt d)⁻¹ : ℂ) * ((Real.sqrt d)⁻¹ : ℂ)) *
              (weylMat d hd ab.1 ab.2 c₁ x₁ * starRingEnd ℂ (weylMat d hd ab.1 ab.2 c₂ x₂)) := by ring
        _ = _ := by rw [hsq]]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have hsum : ∑ a : Fin d, ∑ b : Fin d,
      weylMat d hd a b c₁ x₁ * star (weylMat d hd a b c₂ x₂) =
      if c₁ = c₂ ∧ x₁ = x₂ then (d : ℂ) else 0 := by
    have hinner : ∀ a : Fin d,
        ∑ b : Fin d, weylMat d hd a b c₁ x₁ * star (weylMat d hd a b c₂ x₂) =
        if c₁.val = (x₁.val + a.val) % d ∧ c₂.val = (x₂.val + a.val) % d then
          (if x₁ = x₂ then (d : ℂ) else 0)
        else 0 := by
      intro a
      by_cases h1 : c₁.val = (x₁.val + a.val) % d <;> by_cases h2 : c₂.val = (x₂.val + a.val) % d
      · simp only [weylMat, of_apply, h1, h2, ↓reduceIte, and_self]
        exact omegaD_sum_eq hd x₁ x₂
      · simp [weylMat, h1, h2]
      · simp [weylMat, h1, h2]
      · simp [weylMat, h1, h2]
    simp_rw [hinner]
    by_cases hx : x₁ = x₂
    · subst hx
      by_cases hc : c₁ = c₂
      · subst hc
        simp only [and_self, ↓reduceIte]
        let a₀ : Fin d := ⟨(c₁.val + d - x₁.val) % d, Nat.mod_lt _ hd⟩
        have ha₀ : c₁.val = (x₁.val + a₀.val) % d := by
          dsimp only [a₀]
          rw [Nat.add_mod_mod, show x₁.val + (c₁.val + d - x₁.val) = c₁.val + d by have := x₁.isLt; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt c₁.isLt]
        rw [Finset.sum_eq_single a₀]
        · simp [ha₀]
        · intro a _ ha
          have : c₁.val ≠ (x₁.val + a.val) % d := by
            intro h; apply ha; ext
            have hmod : x₁.val + a.val ≡ x₁.val + a₀.val [MOD d] := h.symm.trans ha₀
            have h2 : a.val ≡ a₀.val [MOD d] := Nat.ModEq.add_left_cancel' x₁.val hmod
            rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt a₀.isLt] at h2
            exact h2
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [and_true, if_neg hc]
        refine Finset.sum_eq_zero fun a _ => ?_
        have : ¬ (c₁.val = (x₁.val + a.val) % d ∧ c₂.val = (x₁.val + a.val) % d) :=
          fun ⟨h1, h2⟩ => hc (Fin.ext (h1.trans h2.symm))
        simp [this]
    · simp [hx]
  rw [hsum]
  by_cases h : c₁ = c₂ ∧ x₁ = x₂
  · simp [h, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (d : ℂ) ≠ 0)]
  · simp [h]

/-- Pure teleportation identity with an arbitrary reference system `γ` and isotropic noise
`isoState p d`: Alice Bell-measures `(C, A)` and Bob applies `weylMat ab`, producing
`(id_γ ⊗ D_p^(d))(ψ)`. -/
theorem teleport_action_ref {γ : Type*} [Fintype γ] [DecidableEq γ] {d : ℕ} (hd : 1 ≤ d) (p : ℝ)
    (ψ : Matrix (γ × Fin d) (γ × Fin d) ℂ) :
    ∑ ab : Fin d × Fin d,
      (Matrix.of fun (gb : γ × Fin d) (gx : γ × ((Fin d × Fin d) × Fin d)) =>
        if gb.1 = gx.1 then
          teleMeas d hd ab () gx.2.1 * weylMat d hd ab.1 ab.2 gb.2 gx.2.2
        else 0) *
      (Matrix.of fun (g1 : γ × ((Fin d × Fin d) × Fin d)) (g2 : γ × ((Fin d × Fin d) × Fin d)) =>
        ψ (g1.1, g1.2.1.1) (g2.1, g2.2.1.1) * isoState p d (g1.2.1.2, g1.2.2) (g2.2.1.2, g2.2.2)) *
      (Matrix.of fun (gb : γ × Fin d) (gx : γ × ((Fin d × Fin d) × Fin d)) =>
        if gb.1 = gx.1 then
          teleMeas d hd ab () gx.2.1 * weylMat d hd ab.1 ab.2 gb.2 gx.2.2
        else 0)ᴴ =
      onRight (depol p d) ψ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : ((Real.sqrt d)⁻¹ : ℂ) * ((Real.sqrt d)⁻¹ : ℂ) = ((d : ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd_pos.le]
    push_cast; rfl
  have hstep1 : ∀ (ab : Fin d × Fin d) (φ : Matrix (γ × Fin d) (γ × Fin d) ℂ),
      (Matrix.of fun (gb : γ × Fin d) (gx : γ × ((Fin d × Fin d) × Fin d)) =>
        if gb.1 = gx.1 then
          teleMeas d hd ab () gx.2.1 * weylMat d hd ab.1 ab.2 gb.2 gx.2.2
        else 0) *
      (Matrix.of fun (g1 : γ × ((Fin d × Fin d) × Fin d)) (g2 : γ × ((Fin d × Fin d) × Fin d)) =>
        φ (g1.1, g1.2.1.1) (g2.1, g2.2.1.1) * phiPlus d (g1.2.1.2, g1.2.2) (g2.2.1.2, g2.2.2)) *
      (Matrix.of fun (gb : γ × Fin d) (gx : γ × ((Fin d × Fin d) × Fin d)) =>
        if gb.1 = gx.1 then
          teleMeas d hd ab () gx.2.1 * weylMat d hd ab.1 ab.2 gb.2 gx.2.2
        else 0)ᴴ =
      ((d ^ 2 : ℂ)⁻¹) • φ := by
    intro ab φ
    ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩
    simp only [Matrix.mul_apply, of_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    have hleft : ∀ (c₂ a₂ b₂' : Fin d),
        ∑ g' : γ, ∑ c₁ : Fin d, ∑ a₁ : Fin d, ∑ b₁' : Fin d,
          (if g₁ = g' then teleMeas d hd ab () (c₁, a₁) * weylMat d hd ab.1 ab.2 b₁ b₁' else 0) *
          (φ (g', c₁) (g₂, c₂) * phiPlus d (a₁, b₁') (a₂, b₂')) =
        ((d : ℂ)⁻¹) * φ (g₁, b₁) (g₂, c₂) * star (phiVec d (a₂, b₂')) := by
      intro c₂ a₂ b₂'
      rw [Finset.sum_eq_single g₁]
      · simp only [↓reduceIte, phiPlus, ketBra_apply, teleMeas, of_apply]
        have hsum :
            ∑ c₁ : Fin d, ∑ a₁ : Fin d, ∑ b₁' : Fin d,
              ((Real.sqrt d)⁻¹ : ℂ) * star (weylMat d hd ab.1 ab.2 c₁ a₁) *
                weylMat d hd ab.1 ab.2 b₁ b₁' *
                (φ (g₁, c₁) (g₂, c₂) * (phiVec d (a₁, b₁') * star (phiVec d (a₂, b₂')))) =
            (∑ c₁ : Fin d, φ (g₁, c₁) (g₂, c₂) *
              (∑ b₁' : Fin d, weylMat d hd ab.1 ab.2 b₁ b₁' * star (weylMat d hd ab.1 ab.2 c₁ b₁'))) *
              (((Real.sqrt d)⁻¹ : ℂ) * ((Real.sqrt d)⁻¹ : ℂ) * star (phiVec d (a₂, b₂'))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          have hdiag : ∀ a₁ : Fin d,
              ∑ b₁' : Fin d, ((Real.sqrt d)⁻¹ : ℂ) * star (weylMat d hd ab.1 ab.2 c₁ a₁) *
                weylMat d hd ab.1 ab.2 b₁ b₁' *
                (φ (g₁, c₁) (g₂, c₂) * (phiVec d (a₁, b₁') * star (phiVec d (a₂, b₂')))) =
              φ (g₁, c₁) (g₂, c₂) *
                (weylMat d hd ab.1 ab.2 b₁ a₁ * star (weylMat d hd ab.1 ab.2 c₁ a₁)) *
                (((Real.sqrt d)⁻¹ : ℂ) * ((Real.sqrt d)⁻¹ : ℂ) * star (phiVec d (a₂, b₂'))) := by
            intro a₁
            rw [Finset.sum_eq_single a₁]
            · simp only [phiVec, ↓reduceIte]; ring
            · intro b₁' _ hne; simp [phiVec, hne.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp_rw [hdiag]
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hsum]
        have hu : ∀ c₁ : Fin d,
            ∑ b₁' : Fin d, weylMat d hd ab.1 ab.2 b₁ b₁' * star (weylMat d hd ab.1 ab.2 c₁ b₁') =
            if b₁ = c₁ then 1 else 0 := by
          intro c₁
          simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using
            congr_fun (congr_fun (weylMat_mul_conjTranspose hd ab.1 ab.2) b₁) c₁
        simp_rw [hu, mul_ite, mul_one, mul_zero]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsq]
        ring
      · intro g' _ hg'; simp [hg'.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hright : ∀ (g' : γ) (c₂ a₂ b₂' : Fin d),
        star (if g₂ = g' then teleMeas d hd ab () (c₂, a₂) * weylMat d hd ab.1 ab.2 b₂ b₂' else 0) =
        if g₂ = g' then
          ((Real.sqrt d)⁻¹ : ℂ) * weylMat d hd ab.1 ab.2 c₂ a₂ * star (weylMat d hd ab.1 ab.2 b₂ b₂')
        else 0 := by
      intro g' c₂ a₂ b₂'
      split_ifs
      · simp only [teleMeas, of_apply, star_mul', Complex.star_def, Complex.conj_conj,
          show starRingEnd ℂ ((Real.sqrt d)⁻¹ : ℂ) = ((Real.sqrt d)⁻¹ : ℂ) by
            simp [← Complex.ofReal_inv]]
      · simp
    rw [Finset.sum_eq_single g₂]
    · have hr0 : ∀ c₂ a₂ b₂' : Fin d,
          star (if g₂ = g₂ then teleMeas d hd ab () (c₂, a₂) * weylMat d hd ab.1 ab.2 b₂ b₂' else 0) =
          ((Real.sqrt d)⁻¹ : ℂ) * weylMat d hd ab.1 ab.2 c₂ a₂ * star (weylMat d hd ab.1 ab.2 b₂ b₂') := by
        intro c₂ a₂ b₂'; simpa using hright g₂ c₂ a₂ b₂'
      rw [Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun a₂ _ =>
        Finset.sum_congr rfl fun b₂' _ => by rw [hr0 c₂ a₂ b₂']]
      have hl : ∀ c₂ a₂ b₂' : Fin d,
          ∑ g₁' : γ, ∑ c₁ : Fin d, ∑ a₁ : Fin d, ∑ b₁' : Fin d,
            (if g₁ = g₁' then teleMeas d hd ab () (c₁, a₁) * weylMat d hd ab.1 ab.2 b₁ b₁' else 0) *
            (φ (g₁', c₁) (g₂, c₂) * phiPlus d (a₁, b₁') (a₂, b₂')) =
          ((d : ℂ)⁻¹) * φ (g₁, b₁) (g₂, c₂) * star (phiVec d (a₂, b₂')) := hleft
      simp_rw [hl]
      have hcollapse :
          ∑ c₂ : Fin d, ∑ a₂ : Fin d, ∑ b₂' : Fin d,
            ((d : ℂ)⁻¹) * φ (g₁, b₁) (g₂, c₂) * star (phiVec d (a₂, b₂')) *
              (((Real.sqrt d)⁻¹ : ℂ) * weylMat d hd ab.1 ab.2 c₂ a₂ *
                star (weylMat d hd ab.1 ab.2 b₂ b₂')) =
          ((d : ℂ)⁻¹) * (((Real.sqrt d)⁻¹ : ℂ) * ((Real.sqrt d)⁻¹ : ℂ)) *
            ∑ c₂ : Fin d, φ (g₁, b₁) (g₂, c₂) *
              ∑ a₂ : Fin d, weylMat d hd ab.1 ab.2 c₂ a₂ * star (weylMat d hd ab.1 ab.2 b₂ a₂) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_eq_single a₂]
        · simp only [phiVec, ↓reduceIte, Complex.star_def,
            show starRingEnd ℂ ((Real.sqrt d)⁻¹ : ℂ) = ((Real.sqrt d)⁻¹ : ℂ) by
              simp [← Complex.ofReal_inv]]; ring
        · intro b₂' _ hne; simp [phiVec, hne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hcollapse]
      have hu : ∀ c₂ : Fin d,
          ∑ a₂ : Fin d, weylMat d hd ab.1 ab.2 c₂ a₂ * star (weylMat d hd ab.1 ab.2 b₂ a₂) =
          if b₂ = c₂ then 1 else 0 := by
        intro c₂
        have := congr_fun (congr_fun (weylMat_mul_conjTranspose hd ab.1 ab.2) c₂) b₂
        simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, eq_comm] using this
      simp_rw [hu, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hsq]
      ring
    · intro g₂' _ hg₂'; simp [hg₂'.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Now prove the identity using isoState p d = (id ⊗ depol p d) phiPlus d + covariance!
  have hcov : ∀ ab : Fin d × Fin d,
      (Matrix.of fun (gb : γ × Fin d) (gx : γ × ((Fin d × Fin d) × Fin d)) =>
        if gb.1 = gx.1 then
          teleMeas d hd ab () gx.2.1 * weylMat d hd ab.1 ab.2 gb.2 gx.2.2
        else 0) *
      (Matrix.of fun (g1 : γ × ((Fin d × Fin d) × Fin d)) (g2 : γ × ((Fin d × Fin d) × Fin d)) =>
        ψ (g1.1, g1.2.1.1) (g2.1, g2.2.1.1) * isoState p d (g1.2.1.2, g1.2.2) (g2.2.1.2, g2.2.2)) *
      (Matrix.of fun (gb : γ × Fin d) (gx : γ × ((Fin d × Fin d) × Fin d)) =>
        if gb.1 = gx.1 then
          teleMeas d hd ab () gx.2.1 * weylMat d hd ab.1 ab.2 gb.2 gx.2.2
        else 0)ᴴ =
      onRight (depol p d) (((d ^ 2 : ℂ)⁻¹) • ψ) := by
    intro ab
    have hsplit : (Matrix.of fun (g1 : γ × ((Fin d × Fin d) × Fin d)) (g2 : γ × ((Fin d × Fin d) × Fin d)) =>
        ψ (g1.1, g1.2.1.1) (g2.1, g2.2.1.1) * isoState p d (g1.2.1.2, g1.2.2) (g2.2.1.2, g2.2.2)) =
        (p : ℂ) • (Matrix.of fun (g1 : γ × ((Fin d × Fin d) × Fin d)) (g2 : γ × ((Fin d × Fin d) × Fin d)) =>
          ψ (g1.1, g1.2.1.1) (g2.1, g2.2.1.1) * phiPlus d (g1.2.1.2, g1.2.2) (g2.2.1.2, g2.2.2)) +
        (((1 - p) / (d ^ 2 : ℝ)) : ℂ) • (Matrix.of fun (g1 : γ × ((Fin d × Fin d) × Fin d)) (g2 : γ × ((Fin d × Fin d) × Fin d)) =>
          ψ (g1.1, g1.2.1.1) (g2.1, g2.2.1.1) * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (g1.2.1.2, g1.2.2) (g2.2.1.2, g2.2.2)) := by
      ext ⟨g₁, ⟨c₁, a₁⟩, b₁⟩ ⟨g₂, ⟨c₂, a₂⟩, b₂⟩
      simp [isoState]; ring
    rw [hsplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hstep1 ab ψ]
    have hnoise :
        (Matrix.of fun (gb : γ × Fin d) (gx : γ × ((Fin d × Fin d) × Fin d)) =>
          if gb.1 = gx.1 then
            teleMeas d hd ab () gx.2.1 * weylMat d hd ab.1 ab.2 gb.2 gx.2.2
          else 0) *
        (Matrix.of fun (g1 : γ × ((Fin d × Fin d) × Fin d)) (g2 : γ × ((Fin d × Fin d) × Fin d)) =>
          ψ (g1.1, g1.2.1.1) (g2.1, g2.2.1.1) * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (g1.2.1.2, g1.2.2) (g2.2.1.2, g2.2.2)) *
        (Matrix.of fun (gb : γ × Fin d) (gx : γ × ((Fin d × Fin d) × Fin d)) =>
          if gb.1 = gx.1 then
            teleMeas d hd ab () gx.2.1 * weylMat d hd ab.1 ab.2 gb.2 gx.2.2
          else 0)ᴴ =
        ((d : ℂ)⁻¹) • Matrix.of fun (g₁, b₁) (g₂, b₂) =>
          (∑ c : Fin d, ψ (g₁, c) (g₂, c)) * (1 : Matrix (Fin d) (Fin d) ℂ) b₁ b₂ := by
      ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩
      simp only [Matrix.mul_apply, of_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single g₂]
      · simp only [↓reduceIte]
        have hl : ∀ c₂ a₂ b₂' : Fin d,
            ∑ g₁' : γ, ∑ c₁ : Fin d, ∑ a₁ : Fin d, ∑ b₁' : Fin d,
              (if g₁ = g₁' then teleMeas d hd ab () (c₁, a₁) * weylMat d hd ab.1 ab.2 b₁ b₁' else 0) *
              (ψ (g₁', c₁) (g₂, c₂) * (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a₁, b₁') (a₂, b₂')) =
            teleMeas d hd ab () (c₂, a₂) * weylMat d hd ab.1 ab.2 b₁ b₂' * 0 +
              ∑ c₁ : Fin d, teleMeas d hd ab () (c₁, a₂) * weylMat d hd ab.1 ab.2 b₁ b₂' * ψ (g₁, c₁) (g₂, c₂) := by
          intro c₂ a₂ b₂'
          simp only [mul_zero, zero_add]
          rw [Finset.sum_eq_single g₁]
          · simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun c₁ _ => ?_
            rw [Finset.sum_eq_single a₂]
            · rw [Finset.sum_eq_single b₂']
              · simp [Matrix.one_apply]
              · intro b₁' _ hb'; simp [Matrix.one_apply, hb']
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro a₁ _ ha'; simp [Matrix.one_apply, ha']
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro g₁' _ hg'; simp [hg'.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hl, mul_zero, zero_add]
        have hstep_sum :
            ∑ c₂ : Fin d, ∑ a₂ : Fin d, ∑ b₂' : Fin d,
              (∑ c₁ : Fin d, teleMeas d hd ab () (c₁, a₂) * weylMat d hd ab.1 ab.2 b₁ b₂' *
                ψ (g₁, c₁) (g₂, c₂)) *
              star (teleMeas d hd ab () (c₂, a₂) * weylMat d hd ab.1 ab.2 b₂ b₂') =
            ∑ c₂ : Fin d, ∑ c₁ : Fin d, ψ (g₁, c₁) (g₂, c₂) *
              (∑ a₂ : Fin d, teleMeas d hd ab () (c₁, a₂) * star (teleMeas d hd ab () (c₂, a₂))) *
              (∑ b₂' : Fin d, weylMat d hd ab.1 ab.2 b₁ b₂' * star (weylMat d hd ab.1 ab.2 b₂ b₂')) := by
          refine Finset.sum_congr rfl fun c₂ _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum, star_mul']
          conv_lhs => arg 2; ext a₂; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          conv_rhs => arg 2; ext b₂'; rw [Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂' _ => ?_
          ring
        rw [hstep_sum]
        have hW : ∑ b₂' : Fin d, weylMat d hd ab.1 ab.2 b₁ b₂' * star (weylMat d hd ab.1 ab.2 b₂ b₂') =
            (1 : Matrix (Fin d) (Fin d) ℂ) b₁ b₂ := by
          have hw := congr_fun (congr_fun (weylMat_mul_conjTranspose hd ab.1 ab.2) b₁) b₂
          simp only [Matrix.mul_apply, conjTranspose_apply] at hw
          exact hw
        have hT : ∀ c₁ c₂ : Fin d,
            ∑ a₂ : Fin d, teleMeas d hd ab () (c₁, a₂) * star (teleMeas d hd ab () (c₂, a₂)) =
            if c₁ = c₂ then (d : ℂ)⁻¹ else 0 := by
          intro c₁ c₂
          simp only [teleMeas, of_apply, star_mul', Complex.star_def, Complex.conj_conj,
            show starRingEnd ℂ ((Real.sqrt d)⁻¹ : ℂ) = ((Real.sqrt d)⁻¹ : ℂ) by
              simp [← Complex.ofReal_inv]]
          have : ∑ a₂ : Fin d,
              ((Real.sqrt d)⁻¹ : ℂ) * starRingEnd ℂ (weylMat d hd ab.1 ab.2 c₁ a₂) *
                (((Real.sqrt d)⁻¹ : ℂ) * weylMat d hd ab.1 ab.2 c₂ a₂) =
              ((d : ℂ)⁻¹) * ∑ a₂ : Fin d,
                weylMat d hd ab.1 ab.2 c₂ a₂ * starRingEnd ℂ (weylMat d hd ab.1 ab.2 c₁ a₂) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
            linear_combination (weylMat d hd ab.1 ab.2 c₂ a₂ * starRingEnd ℂ (weylMat d hd ab.1 ab.2 c₁ a₂)) * hsq
          rw [this]
          have hu := congr_fun (congr_fun (weylMat_mul_conjTranspose hd ab.1 ab.2) c₂) c₁
          simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Matrix.one_apply] at hu
          rw [hu]; by_cases hcc : c₁ = c₂ <;> simp [hcc, eq_comm]
        simp_rw [hW, hT]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [Finset.sum_eq_single c₂]
        · simp; ring
        · intro c₁ _ hc₁; simp [hc₁]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro g₂' _ hg₂'; simp [hg₂'.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hnoise, onRight_depol_eq]
    ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply, Finset.mul_sum]
    have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [show ∑ a : Fin d, (d ^ 2 : ℂ)⁻¹ * ψ (g₁, a) (g₂, a) =
        (d ^ 2 : ℂ)⁻¹ * ∑ a : Fin d, ψ (g₁, a) (g₂, a) from (Finset.mul_sum _ _ _).symm]
    field_simp
  rw [Finset.sum_congr rfl fun ab _ => hcov ab]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ,
    show (((d * d : ℕ) : ℂ) • onRight (depol p d) ((d ^ 2 : ℂ)⁻¹ • ψ)) =
      onRight (depol p d) ((((d * d : ℕ) : ℂ) * (d ^ 2 : ℂ)⁻¹) • ψ) by
      rw [map_smul, smul_smul, ← map_smul]]
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((d * d : ℕ) : ℂ) * (d ^ 2 : ℂ)⁻¹ = 1 := by
    push_cast; field_simp
  rw [h1, one_smul]

/-- Two-party Hilbert space for teleportation input: party `a` holds `(C, A) : Fin d × Fin d`,
party `b` holds `B : Fin d`. -/
def teleInSpace {V : Type} [DecidableEq V] (a b : V) (d : ℕ) (v : V) : Type :=
  if v = a then Fin d × Fin d else if v = b then Fin d else Unit

/-- Two-party Hilbert space for teleportation output: party `b` holds `Fin d`. -/
def teleOutSpace {V : Type} [DecidableEq V] (b : V) (d : ℕ) (v : V) : Type :=
  if v = b then Fin d else Unit

instance {V : Type} [DecidableEq V] (a b : V) (d : ℕ) (v : V) : Fintype (teleInSpace a b d v) := by
  unfold teleInSpace; split_ifs <;> infer_instance

instance {V : Type} [DecidableEq V] (a b : V) (d : ℕ) (v : V) : DecidableEq (teleInSpace a b d v) := by
  unfold teleInSpace; split_ifs <;> infer_instance

instance {V : Type} [DecidableEq V] (b : V) (d : ℕ) (v : V) : Fintype (teleOutSpace b d v) := by
  unfold teleOutSpace; split_ifs <;> infer_instance

instance {V : Type} [DecidableEq V] (b : V) (d : ℕ) (v : V) : DecidableEq (teleOutSpace b d v) := by
  unfold teleOutSpace; split_ifs <;> infer_instance

/-- One-way LOCC teleportation protocol from `a` to `b` on `teleInSpace → teleOutSpace`. -/
noncomputable def teleportLOCC {V : Type} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (d : ℕ) (hd : 1 ≤ d) :
    Matrix (∀ v, teleInSpace a b d v) (∀ v, teleInSpace a b d v) ℂ →ₗ[ℂ]
      Matrix (∀ v, teleOutSpace b d v) (∀ v, teleOutSpace b d v) ℂ :=
  let eOut : ∀ v, updType (updType (teleInSpace a b d) a Unit) b (Fin d) v ≃
      teleOutSpace b d v := fun v =>
    if hv : v = b then
      Equiv.cast (by simp [updType, teleOutSpace, hv])
    else if ha : v = a then
      Equiv.cast (by simp [updType, teleOutSpace, hv, ha])
    else
      Equiv.cast (by simp [updType, teleOutSpace, hv, ha, teleInSpace])
  loccBind (H := teleInSpace a b d) a
    (fun ab => Matrix.of fun (_ : Unit) (x : teleInSpace a b d a) =>
      teleMeas d hd ab () (cast (by simp [teleInSpace]) x))
    (fun ab =>
      (reindexLin (Equiv.piCongrRight eOut)).comp
        (localCPTP (H := updType (teleInSpace a b d) a Unit) b
          (fun (_ : Unit) => Matrix.of fun (y : Fin d)
              (x : updType (teleInSpace a b d) a Unit b) =>
            weylMat d hd ab.1 ab.2 y (cast (by simp [updType, teleInSpace, hab.symm]) x))))

lemma teleportLOCC_isLOCC {V : Type} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (d : ℕ) (hd : 1 ≤ d) :
    IsLOCC (teleportLOCC a b hab d hd) := by
  unfold teleportLOCC
  refine IsLOCC.measBroadcast a _ ?_ _ fun ab =>
    IsLOCC.comp (IsLOCC.localCPTP_isLOCC (H := updType (teleInSpace a b d) a Unit) b _ ?_)
      (IsLOCC.reindex _)
  · have h := teleMeas_TP hd
    ext x₁ x₂
    have := congr_fun (congr_fun h (cast (by simp [teleInSpace]) x₁))
      (cast (by simp [teleInSpace]) x₂)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply,
      of_apply, Matrix.one_apply] at this ⊢
    convert this using 1
    simp [cast_inj]
  · rw [Fintype.sum_unique]
    have h := weylMat_conjTranspose_mul hd ab.1 ab.2
    ext x₁ x₂
    have := congr_fun (congr_fun h (cast (by simp [updType, teleInSpace, hab.symm]) x₁))
      (cast (by simp [updType, teleInSpace, hab.symm]) x₂)
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply] at this ⊢
    convert this using 1
    simp [cast_inj]

/-- Canonical equivalence `(∀ v, teleInSpace a b d v) ≃ (Fin d × Fin d) × Fin d`. -/
def teleInEquiv {V : Type} [DecidableEq V] {a b : V} (hab : a ≠ b) (d : ℕ) :
    (∀ v, teleInSpace a b d v) ≃ (Fin d × Fin d) × Fin d where
  toFun f := (cast (by simp [teleInSpace]) (f a), cast (by simp [teleInSpace, hab.symm]) (f b))
  invFun p v :=
    if ha : v = a then cast (by simp [teleInSpace, ha]) p.1
    else if hb : v = b then cast (by simp [teleInSpace, hb, hab.symm]) p.2
    else cast (by simp [teleInSpace, ha, hb]) ()
  left_inv f := funext fun v => by
    by_cases ha : v = a
    · subst ha; simp
    · by_cases hb : v = b
      · subst hb; simp [hab.symm]
      · simp only [dif_neg ha, dif_neg hb]
        have : Subsingleton (teleInSpace a b d v) := by simp [teleInSpace, ha, hb]; infer_instance
        exact Subsingleton.elim _ _
  right_inv p := by ext <;> simp [hab.symm]

/-- Canonical equivalence `(∀ v, teleOutSpace b d v) ≃ Fin d`. -/
def teleOutEquiv {V : Type} [DecidableEq V] (b : V) (d : ℕ) :
    (∀ v, teleOutSpace b d v) ≃ Fin d where
  toFun f := cast (by simp [teleOutSpace]) (f b)
  invFun x v :=
    if hb : v = b then cast (by simp [teleOutSpace, hb]) x
    else cast (by simp [teleOutSpace, hb]) ()
  left_inv f := funext fun v => by
    by_cases hb : v = b
    · subst hb; simp
    · simp only [dif_neg hb]
      have : Subsingleton (teleOutSpace b d v) := by simp [teleOutSpace, hb]; infer_instance
      exact Subsingleton.elim _ _
  right_inv x := by simp

/-- Lifted `teleportLOCC` with any passive reference `B : V → Type` implements `id ⊗ D_p^(d)`
through `isoState p d`. -/
theorem teleportLOCC_liftProd_action {V : Type} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (d : ℕ) (hd : 1 ≤ d) (p : ℝ)
    {B : V → Type} [∀ v, Fintype (B v)] [∀ v, DecidableEq (B v)]
    (ψ : Matrix ((∀ v, B v) × Fin d) ((∀ v, B v) × Fin d) ℂ) :
    reindexLin ((piProdEquiv (teleOutSpace b d) B).trans
        (((teleOutEquiv b d).prodCongr (Equiv.refl (∀ v, B v))).trans (Equiv.prodComm _ _)))
      (liftProd (B := B) (teleportLOCC a b hab d hd)
        (reindexLin ((piProdEquiv (teleInSpace a b d) B).trans
            (((teleInEquiv hab d).prodCongr (Equiv.refl (∀ v, B v))).trans
              (Equiv.prodComm _ _))).symm
          (Matrix.of fun (g₁, (c₁, a₁), b₁) (g₂, (c₂, a₂), b₂) =>
            ψ (g₁, c₁) (g₂, c₂) * isoState p d (a₁, b₁) (a₂, b₂)))) =
      onRight (depol p d) ψ := by
  have hmat := teleport_action_ref (γ := ∀ v, B v) hd p ψ
  rw [← hmat]
  ext ⟨g₁, x₁⟩ ⟨g₂, x₂⟩
  simp only [reindexLin_apply, Equiv.symm_symm, liftProd_apply, teleportLOCC, loccBind,
    LinearMap.sum_apply, LinearMap.comp_apply, localConjLin, localCPTP,
    LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_unique, Matrix.sum_apply,
    Matrix.mul_apply, piTensorRect_apply, conjTranspose_apply,
    Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, piProdEquiv, Equiv.arrowProdEquivProdArrow_symm_apply]
  refine Finset.sum_congr rfl fun ab _ => ?_
  have hkraus : ∀ (y : ∀ v, teleOutSpace b d v) (z : ∀ v, teleInSpace a b d v),
      (∑ w : ∀ v, updType (teleInSpace a b d) a Unit v,
        (∏ v, localKrausTuple (H := updType (teleInSpace a b d) a Unit) b
          (Matrix.of fun (r : Fin d) (s : updType (teleInSpace a b d) a Unit b) =>
            weylMat d hd ab.1 ab.2 r (cast (by simp [updType, teleInSpace, hab.symm]) s)) v
          ((Equiv.piCongrRight fun v =>
            if hv : v = b then Equiv.cast (by simp [updType, teleOutSpace, hv])
            else if ha : v = a then Equiv.cast (by simp [updType, teleOutSpace, hv, ha])
            else Equiv.cast (by simp [updType, teleOutSpace, hv, ha, teleInSpace])).symm y v) (w v)) *
        (∏ v, localKrausTuple (H := teleInSpace a b d) a
          (Matrix.of fun (_ : Unit) (s : teleInSpace a b d a) =>
            teleMeas d hd ab () (cast (by simp [teleInSpace]) s)) v (w v) (z v))) =
      teleMeas d hd ab () (teleInEquiv hab d z).1 *
        weylMat d hd ab.1 ab.2 (teleOutEquiv b d y) (teleInEquiv hab d z).2 := by
    intro y z
    rw [Finset.sum_eq_single (fun v =>
      if ha : v = a then cast (by simp [updType, ha]) ()
      else if hb : v = b then cast (by simp [updType, ha, hb, teleInSpace, hab.symm]) (teleInEquiv hab d z).2
      else cast (by simp [updType, ha]) (z v))]
    · have h1 : (∏ v, localKrausTuple (H := updType (teleInSpace a b d) a Unit) b
          (Matrix.of fun (r : Fin d) (s : updType (teleInSpace a b d) a Unit b) =>
            weylMat d hd ab.1 ab.2 r (cast (by simp [updType, teleInSpace, hab.symm]) s)) v
          ((Equiv.piCongrRight fun v =>
            if hv : v = b then Equiv.cast (by simp [updType, teleOutSpace, hv])
            else if ha : v = a then Equiv.cast (by simp [updType, teleOutSpace, hv, ha])
            else Equiv.cast (by simp [updType, teleOutSpace, hv, ha, teleInSpace])).symm y v)
          (if ha : v = a then cast (by simp [updType, ha]) ()
           else if hb : v = b then cast (by simp [updType, ha, hb, teleInSpace, hab.symm]) (teleInEquiv hab d z).2
           else cast (by simp [updType, ha]) (z v))) =
          weylMat d hd ab.1 ab.2 (teleOutEquiv b d y) (teleInEquiv hab d z).2 := by
        rw [Finset.prod_eq_single b]
        · simp only [localKrausTuple, updGetT, teleOutEquiv, piCR_symm_apply,
            Equiv.coe_fn_mk, Equiv.symm_mk, castEquiv_apply, castEquiv_symm_apply,
            ↓reduceDIte, hab.symm, of_apply, cast_cast, cast_eq]
        · intro v _ hv
          by_cases ha : v = a
          · subst v
            simp only [localKrausTuple, dif_neg hab, dif_pos rfl, of_apply, updGetH]
            exact if_pos (by
              have : Subsingleton (updType (teleInSpace a b d) a Unit a) := by
                simp [updType]; infer_instance
              exact Subsingleton.elim _ _)
          · simp only [localKrausTuple, dif_neg hv, updGetH, of_apply]
            have : Subsingleton (updType (teleInSpace a b d) a Unit v) := by
              simp [updType, teleInSpace, hv, ha]; infer_instance
            exact if_pos (Subsingleton.elim _ _)
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : (∏ v, localKrausTuple (H := teleInSpace a b d) a
          (Matrix.of fun (_ : Unit) (s : teleInSpace a b d a) =>
            teleMeas d hd ab () (cast (by simp [teleInSpace]) s)) v
          (if ha : v = a then cast (by simp [updType, ha]) ()
           else if hb : v = b then cast (by simp [updType, ha, hb, teleInSpace, hab.symm]) (teleInEquiv hab d z).2
           else cast (by simp [updType, ha]) (z v)) (z v)) =
          teleMeas d hd ab () (teleInEquiv hab d z).1 := by
        rw [Finset.prod_eq_single a]
        · simp [localKrausTuple, updGetT, teleInEquiv]
        · intro v _ hv
          by_cases hb : v = b
          · subst v; simp [localKrausTuple, updGetH, hv, teleInEquiv, hab.symm]
          · simp [localKrausTuple, updGetH, hv, hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2, mul_comm]
    · intro w _ hw
      have ⟨v, hv⟩ : ∃ v, w v ≠
          (if ha : v = a then cast (by simp [updType, ha]) ()
           else if hb : v = b then cast (by simp [updType, ha, hb, teleInSpace, hab.symm]) (teleInEquiv hab d z).2
           else cast (by simp [updType, ha]) (z v)) := by
        by_contra hall; push_neg at hall; exact hw (funext hall)
      have hzero : (∏ v', localKrausTuple (H := teleInSpace a b d) a
          (Matrix.of fun (_ : Unit) (s : teleInSpace a b d a) =>
            teleMeas d hd ab () (cast (by simp [teleInSpace]) s)) v' (w v') (z v')) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
        by_cases ha : v = a
        · subst v; exfalso; apply hv
          have : Subsingleton (updType (teleInSpace a b d) a Unit a) := by
            simp [updType]; infer_instance
          exact Subsingleton.elim _ _
        · simp only [dif_neg ha] at hv
          simp only [localKrausTuple, dif_neg ha, of_apply]
          by_cases hb : v = b
          · subst v
            simp only [dif_pos rfl] at hv
            have : updGetH ha (w b) ≠ z b := by
              intro h; apply hv
              simp only [updGetH] at h
              simp only [teleInEquiv, dif_neg hab.symm, dif_pos rfl, Equiv.coe_fn_mk,
                dite_true]
              have hheq : w b ≍ z b := cast_eq_iff_heq.mp h
              exact eq_of_heq (hheq.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
            simp [this]
          · exfalso; apply hv
            have : Subsingleton (updType (teleInSpace a b d) a Unit v) := by
              simp [updType, teleInSpace, ha, hb]; infer_instance
            exact Subsingleton.elim _ _
      rw [hzero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum_z : ∀ (f : (∀ v, teleInSpace a b d v) → (∀ v, teleInSpace a b d v) → ℂ),
      (∑ z₂, ∑ z₁, f z₁ z₂) =
      ∑ z₂ : (Fin d × Fin d) × Fin d, ∑ z₁ : (Fin d × Fin d) × Fin d,
        f ((teleInEquiv hab d).symm z₁) ((teleInEquiv hab d).symm z₂) := by
    intro f
    rw [← (teleInEquiv hab d).symm.sum_comp]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    exact ((teleInEquiv hab d).symm.sum_comp _).symm
  let Kb := localKrausTuple (H := updType (teleInSpace a b d) a Unit) b
    (Matrix.of fun (r : Fin d) (s : updType (teleInSpace a b d) a Unit b) =>
      weylMat d hd ab.1 ab.2 r (cast (by simp [updType, teleInSpace, hab.symm]) s))
  let Ka := localKrausTuple (H := teleInSpace a b d) a
    (Matrix.of fun (_ : Unit) (s : teleInSpace a b d a) =>
      teleMeas d hd ab () (cast (by simp [teleInSpace]) s))
  have hRHS :
      ∑ g₂' : ∀ v, B v, ∑ x₂' : (Fin d × Fin d) × Fin d,
        (∑ g₁' : ∀ v, B v, ∑ x₁' : (Fin d × Fin d) × Fin d,
          (if g₁ = g₁' then teleMeas d hd ab () x₁'.1 * weylMat d hd ab.1 ab.2 x₁ x₁'.2 else 0) *
          (ψ (g₁', x₁'.1.1) (g₂', x₂'.1.1) * isoState p d (x₁'.1.2, x₁'.2) (x₂'.1.2, x₂'.2))) *
        star (if g₂ = g₂' then teleMeas d hd ab () x₂'.1 * weylMat d hd ab.1 ab.2 x₂ x₂'.2 else 0) =
      ∑ x₂' : (Fin d × Fin d) × Fin d,
        (∑ x₁' : (Fin d × Fin d) × Fin d,
          (teleMeas d hd ab () x₁'.1 * weylMat d hd ab.1 ab.2 x₁ x₁'.2) *
          (ψ (g₁, x₁'.1.1) (g₂, x₂'.1.1) * isoState p d (x₁'.1.2, x₁'.2) (x₂'.1.2, x₂'.2))) *
        star (teleMeas d hd ab () x₂'.1 * weylMat d hd ab.1 ab.2 x₂ x₂'.2) := by
    rw [Finset.sum_eq_single g₂]
    · refine Finset.sum_congr rfl fun x₂' _ => ?_
      rw [Finset.sum_eq_single g₁]
      · simp
      · intro g₁' _ hg₁'; simp [hg₁'.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro g₂' _ hg₂'; simp [hg₂'.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hLHS :
      (∑ w₂ : ∀ v, updType (teleInSpace a b d) a Unit v,
        (∑ w₁ : ∀ v, updType (teleInSpace a b d) a Unit v,
          (∏ v, Kb v ((Equiv.piCongrRight fun v =>
            if hv : v = b then Equiv.cast (by simp [updType, teleOutSpace, hv])
            else if ha : v = a then Equiv.cast (by simp [updType, teleOutSpace, hv, ha])
            else Equiv.cast (by simp [updType, teleOutSpace, hv, ha, teleInSpace])).symm
              ((teleOutEquiv b d).symm x₁) v) (w₁ v)) *
          (∑ z₂ : ∀ v, teleInSpace a b d v,
            (∑ z₁ : ∀ v, teleInSpace a b d v,
              (∏ v, Ka v (w₁ v) (z₁ v)) *
              (ψ (g₁, (teleInEquiv hab d z₁).1.1) (g₂, (teleInEquiv hab d z₂).1.1) *
                isoState p d ((teleInEquiv hab d z₁).1.2, (teleInEquiv hab d z₁).2)
                  ((teleInEquiv hab d z₂).1.2, (teleInEquiv hab d z₂).2))) *
            star (∏ v, Ka v (w₂ v) (z₂ v)))) *
        star (∏ v, Kb v ((Equiv.piCongrRight fun v =>
          if hv : v = b then Equiv.cast (by simp [updType, teleOutSpace, hv])
          else if ha : v = a then Equiv.cast (by simp [updType, teleOutSpace, hv, ha])
          else Equiv.cast (by simp [updType, teleOutSpace, hv, ha, teleInSpace])).symm
            ((teleOutEquiv b d).symm x₂) v) (w₂ v))) =
      ∑ x₂' : (Fin d × Fin d) × Fin d,
        (∑ x₁' : (Fin d × Fin d) × Fin d,
          (teleMeas d hd ab () x₁'.1 * weylMat d hd ab.1 ab.2 x₁ x₁'.2) *
          (ψ (g₁, x₁'.1.1) (g₂, x₂'.1.1) * isoState p d (x₁'.1.2, x₁'.2) (x₂'.1.2, x₂'.2))) *
        star (teleMeas d hd ab () x₂'.1 * weylMat d hd ab.1 ab.2 x₂ x₂'.2) := by
    let y₁ := (teleOutEquiv b d).symm x₁
    let y₂ := (teleOutEquiv b d).symm x₂
    let fK₁ : (∀ v, updType (teleInSpace a b d) a Unit v) → ℂ := fun w =>
      ∏ v, Kb v ((Equiv.piCongrRight fun v =>
        if hv : v = b then Equiv.cast (by simp [updType, teleOutSpace, hv])
        else if ha : v = a then Equiv.cast (by simp [updType, teleOutSpace, hv, ha])
        else Equiv.cast (by simp [updType, teleOutSpace, hv, ha, teleInSpace])).symm y₁ v) (w v)
    let fK₂ : (∀ v, updType (teleInSpace a b d) a Unit v) → ℂ := fun w =>
      ∏ v, Kb v ((Equiv.piCongrRight fun v =>
        if hv : v = b then Equiv.cast (by simp [updType, teleOutSpace, hv])
        else if ha : v = a then Equiv.cast (by simp [updType, teleOutSpace, hv, ha])
        else Equiv.cast (by simp [updType, teleOutSpace, hv, ha, teleInSpace])).symm y₂ v) (w v)
    let fA : (∀ v, updType (teleInSpace a b d) a Unit v) → (∀ v, teleInSpace a b d v) → ℂ :=
      fun w z => ∏ v, Ka v (w v) (z v)
    let M : (∀ v, teleInSpace a b d v) → (∀ v, teleInSpace a b d v) → ℂ := fun z₁ z₂ =>
      ψ (g₁, (teleInEquiv hab d z₁).1.1) (g₂, (teleInEquiv hab d z₂).1.1) *
        isoState p d ((teleInEquiv hab d z₁).1.2, (teleInEquiv hab d z₁).2)
          ((teleInEquiv hab d z₂).1.2, (teleInEquiv hab d z₂).2)
    calc ∑ w₂, (∑ w₁, fK₁ w₁ * (∑ z₂, (∑ z₁, fA w₁ z₁ * M z₁ z₂) * star (fA w₂ z₂))) * star (fK₂ w₂)
        = ∑ w₂, ∑ w₁, ∑ z₂, ∑ z₁, (fK₁ w₁ * fA w₁ z₁) * M z₁ z₂ * star (fK₂ w₂ * fA w₂ z₂) := by
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [star_mul']; ring
      _ = ∑ z₂, ∑ z₁, (∑ w₁, fK₁ w₁ * fA w₁ z₁) * M z₁ z₂ * star (∑ w₂, fK₂ w₂ * fA w₂ z₂) := by
          conv_lhs => arg 2; ext w₂; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext z₂; arg 2; ext w₂; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext z₂; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun z₁ _ => ?_
          rw [star_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ z₂, ∑ z₁,
            (teleMeas d hd ab () (teleInEquiv hab d z₁).1 *
              weylMat d hd ab.1 ab.2 x₁ (teleInEquiv hab d z₁).2) *
            M z₁ z₂ *
            star (teleMeas d hd ab () (teleInEquiv hab d z₂).1 *
              weylMat d hd ab.1 ab.2 x₂ (teleInEquiv hab d z₂).2) := by
          refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun z₁ _ => ?_
          have h1 := hkraus y₁ z₁
          have h2 := hkraus y₂ z₂
          simp only [y₁, y₂, Equiv.apply_symm_apply] at h1 h2
          rw [show (∑ w₁, fK₁ w₁ * fA w₁ z₁) = _ from h1,
              show (∑ w₂, fK₂ w₂ * fA w₂ z₂) = _ from h2]
      _ = ∑ z₂ : (Fin d × Fin d) × Fin d, ∑ z₁ : (Fin d × Fin d) × Fin d,
            (teleMeas d hd ab () z₁.1 * weylMat d hd ab.1 ab.2 x₁ z₁.2) *
            (ψ (g₁, z₁.1.1) (g₂, z₂.1.1) * isoState p d (z₁.1.2, z₁.2) (z₂.1.2, z₂.2)) *
            star (teleMeas d hd ab () z₂.1 * weylMat d hd ab.1 ab.2 x₂ z₂.2) := by
          rw [hsum_z]
          refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun z₁ _ => ?_
          simp [M]
      _ = _ := by
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_mul]
  refine (hLHS.trans hRHS.symm).trans ?_
  symm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g₂' _ => Finset.sum_congr rfl fun x₂' _ => ?_
  refine congrArg (· * _) ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g₁' _ => Finset.sum_congr rfl fun x₁' _ => ?_
  simp only [of_apply]

/-! ## 6. Entanglement swapping and Bell chain (4.3) -/

/-- Two-edge path space: `x` holds qubit 1, `y` holds qubits 2 and 3, `z` holds qubit 4. -/
def swapInSpace {V : Type} [DecidableEq V] (x y z : V) (v : V) : Type :=
  if v = y then Fin 2 × Fin 2 else if v = x ∨ v = z then Fin 2 else Unit

instance {V : Type} [DecidableEq V] (x y z v : V) : Fintype (swapInSpace x y z v) := by
  unfold swapInSpace; split_ifs <;> infer_instance

instance {V : Type} [DecidableEq V] (x y z v : V) : DecidableEq (swapInSpace x y z v) := by
  unfold swapInSpace; split_ifs <;> infer_instance

/-- Helper equivalences for dropping `Unit` factors. -/
private def prodUnitEquiv (α : Type*) : α × Unit ≃ α where
  toFun p := p.1
  invFun a := (a, ())
  left_inv p := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

private def unitProdEquiv (α : Type*) : Unit × α ≃ α where
  toFun p := p.2
  invFun a := ((), a)
  left_inv p := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl

/-- Split `swapInSpace x y z` into `teleInSpace y z 2 × teleOutSpace x 2`. -/
def swapInSplit {V : Type} [DecidableEq V] {x y z : V}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (v : V) :
    swapInSpace x y z v ≃ teleInSpace y z 2 v × teleOutSpace x 2 v :=
  if hy : v = y then
    (Equiv.cast (by simp [swapInSpace, hy])).trans
      ((prodUnitEquiv (Fin 2 × Fin 2)).symm.trans
        (Equiv.prodCongr (Equiv.cast (by simp [teleInSpace, hy]))
          (Equiv.cast (by simp [teleOutSpace, hy, hxy.symm]))))
  else if hz : v = z then
    (Equiv.cast (by simp [swapInSpace, hz, hyz.symm])).trans
      ((prodUnitEquiv (Fin 2)).symm.trans
        (Equiv.prodCongr (Equiv.cast (by simp [teleInSpace, hz, hyz.symm]))
          (Equiv.cast (by simp [teleOutSpace, hz, hxz.symm]))))
  else if hx : v = x then
    (Equiv.cast (by simp [swapInSpace, hx, hxy])).trans
      ((unitProdEquiv (Fin 2)).symm.trans
        (Equiv.prodCongr (Equiv.cast (by simp [teleInSpace, hx, hxy, hxz]))
          (Equiv.cast (by simp [teleOutSpace, hx]))))
  else
    (Equiv.cast (by simp [swapInSpace, hy, hz, hx])).trans
      ((prodUnitEquiv Unit).symm.trans
        (Equiv.prodCongr (Equiv.cast (by simp [teleInSpace, hy, hz, hx]))
          (Equiv.cast (by simp [teleOutSpace, hx]))))

/-- Merge `teleOutSpace z 2 × teleOutSpace x 2` into `pairSpace x z`. -/
def swapOutMerge {V : Type} [DecidableEq V] {x z : V} (hxz : x ≠ z) (v : V) :
    teleOutSpace z 2 v × teleOutSpace x 2 v ≃ pairSpace x z v :=
  if hx : v = x then
    (Equiv.prodCongr (Equiv.cast (by simp [teleOutSpace, hx, hxz]))
      (Equiv.cast (by simp [teleOutSpace, hx]))).trans
      ((unitProdEquiv (Fin 2)).trans (Equiv.cast (by simp [pairSpace, hx])))
  else if hz : v = z then
    (Equiv.prodCongr (Equiv.cast (by simp [teleOutSpace, hz]))
      (Equiv.cast (by simp [teleOutSpace, hz, hxz.symm]))).trans
      ((prodUnitEquiv (Fin 2)).trans (Equiv.cast (by simp [pairSpace, hx, hz])))
  else
    (Equiv.prodCongr (Equiv.cast (by simp [teleOutSpace, hz]))
      (Equiv.cast (by simp [teleOutSpace, hx]))).trans
      ((prodUnitEquiv Unit).trans (Equiv.cast (by simp [pairSpace, hx, hz])))

/-- One-way LOCC entanglement swapping: `y` Bell-measures its qubits on `(x, y)` and `(y, z)`
and sends the outcome to `z`, leaving the swapped pair on `(x, z)`. -/
noncomputable def swapLOCC {V : Type} [Fintype V] [DecidableEq V]
    (x y z : V) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    Matrix (∀ v, swapInSpace x y z v) (∀ v, swapInSpace x y z v) ℂ →ₗ[ℂ]
      Matrix (∀ v, pairSpace x z v) (∀ v, pairSpace x z v) ℂ :=
  (reindexLin (Equiv.piCongrRight (swapOutMerge hxz))).comp
    ((liftProd (B := teleOutSpace x 2) (teleportLOCC y z hyz 2 (by omega))).comp
      (reindexLin (Equiv.piCongrRight (swapInSplit hxy hyz hxz))))

lemma swapLOCC_isLOCC {V : Type} [Fintype V] [DecidableEq V]
    (x y z : V) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    IsLOCC (swapLOCC x y z hxy hyz hxz) :=
  IsLOCC.congrEquiv (swapInSplit hxy hyz hxz) (swapOutMerge hxz)
    (teleportLOCC_isLOCC y z hyz 2 (by omega)).liftProd

/-- Equivalence extracting `(x, y₁, y₂, z)` from `swapInSpace x y z`. -/
def swapInPairEquiv {V : Type} [DecidableEq V] {x y z : V}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (∀ v, swapInSpace x y z v) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
  (Equiv.piCongrRight (swapInSplit hxy hyz hxz)).trans <|
    (piProdEquiv (teleInSpace y z 2) (teleOutSpace x 2)).trans <|
      (((teleInEquiv hyz 2).prodCongr (teleOutEquiv x 2)).trans
        { toFun := fun ⟨⟨⟨y1, y2⟩, zv⟩, xv⟩ => ((xv, y1), (y2, zv))
          invFun := fun ⟨⟨xv, y1⟩, ⟨y2, zv⟩⟩ => (((y1, y2), zv), xv)
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl })

/-- **(4.3) Entanglement swapping:** `ρ(a, 2)_{xy} ⊗ ρ(b, 2)_{yz} ↦ ρ(ab, 2)_{xz}`. -/
theorem swapLOCC_isoState {V : Type} [Fintype V] [DecidableEq V]
    (x y z : V) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (a b : ℝ) :
    pairOut hxz (swapLOCC x y z hxy hyz hxz
      (reindexLin (swapInPairEquiv hxy hyz hxz).symm (tensor (isoState a 2) (isoState b 2)))) =
      isoState (a * b) 2 := by
  have htele := teleportLOCC_liftProd_action y z hyz 2 (by omega) b
    (reindexLin ((teleOutEquiv x 2).prodCongr (Equiv.refl (Fin 2))).symm (isoState a 2))
  have hRHS : onRight (depol b 2)
      (reindexLin ((teleOutEquiv x 2).prodCongr (Equiv.refl (Fin 2))).symm (isoState a 2)) =
      reindexLin ((teleOutEquiv x 2).prodCongr (Equiv.refl (Fin 2))).symm (isoState (b * a) 2) := by
    rw [← onRight_depol_isoState (by omega : 1 ≤ 2) b a]
    ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩
    simp [onRight_depol_eq, reindexLin_apply]
  rw [hRHS, mul_comm b a] at htele
  have hLHS :
      pairOut hxz (swapLOCC x y z hxy hyz hxz
        (reindexLin (swapInPairEquiv hxy hyz hxz).symm (tensor (isoState a 2) (isoState b 2)))) =
      reindexLin ((teleOutEquiv x 2).prodCongr (Equiv.refl (Fin 2)))
        (reindexLin ((piProdEquiv (teleOutSpace z 2) (teleOutSpace x 2)).trans
            (((teleOutEquiv z 2).prodCongr (Equiv.refl (∀ v, teleOutSpace x 2 v))).trans
              (Equiv.prodComm _ _)))
          (liftProd (B := teleOutSpace x 2) (teleportLOCC y z hyz 2 (by omega))
            (reindexLin ((piProdEquiv (teleInSpace y z 2) (teleOutSpace x 2)).trans
                (((teleInEquiv hyz 2).prodCongr (Equiv.refl (∀ v, teleOutSpace x 2 v))).trans
                  (Equiv.prodComm _ _))).symm
              (Matrix.of fun (g₁, (c₁, a₁), b₁) (g₂, (c₂, a₂), b₂) =>
                reindexLin ((teleOutEquiv x 2).prodCongr (Equiv.refl (Fin 2))).symm (isoState a 2)
                  (g₁, c₁) (g₂, c₂) * isoState b 2 (a₁, b₁) (a₂, b₂))))) := by
    have hinp :
        reindexLin (Equiv.piCongrRight (swapInSplit hxy hyz hxz))
          (reindexLin (swapInPairEquiv hxy hyz hxz).symm (tensor (isoState a 2) (isoState b 2))) =
        reindexLin ((piProdEquiv (teleInSpace y z 2) (teleOutSpace x 2)).trans
            (((teleInEquiv hyz 2).prodCongr (Equiv.refl (∀ v, teleOutSpace x 2 v))).trans
              (Equiv.prodComm _ _))).symm
          (Matrix.of fun (g₁, (c₁, a₁), b₁) (g₂, (c₂, a₂), b₂) =>
            reindexLin ((teleOutEquiv x 2).prodCongr (Equiv.refl (Fin 2))).symm (isoState a 2)
              (g₁, c₁) (g₂, c₂) * isoState b 2 (a₁, b₁) (a₂, b₂)) := by
      ext p q
      have harg : ∀ r : ∀ v, teleInSpace y z 2 v × teleOutSpace x 2 v,
          swapInPairEquiv hxy hyz hxz ((Equiv.piCongrRight (swapInSplit hxy hyz hxz)).symm r) =
          let u := piProdEquiv (teleInSpace y z 2) (teleOutSpace x 2) r
          let t := teleInEquiv hyz 2 u.1
          let s := teleOutEquiv x 2 u.2
          ((s, t.1.1), (t.1.2, t.2)) := by
        intro r
        change (let u := piProdEquiv (teleInSpace y z 2) (teleOutSpace x 2)
                  ((Equiv.piCongrRight (swapInSplit hxy hyz hxz))
                    ((Equiv.piCongrRight (swapInSplit hxy hyz hxz)).symm r))
                let t := teleInEquiv hyz 2 u.1
                let s := teleOutEquiv x 2 u.2
                ((s, t.1.1), (t.1.2, t.2))) = _
        rw [Equiv.apply_symm_apply]
      simp only [reindexLin_apply, tensor_apply, of_apply, Equiv.symm_symm, Equiv.trans_apply,
        Equiv.prodComm_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, harg]
      simp only [piProdEquiv, Equiv.arrowProdEquivProdArrow_apply, Equiv.symm_apply_apply]
      rfl
    have hout : ∀ (σ : Matrix (∀ v, teleOutSpace z 2 v × teleOutSpace x 2 v)
        (∀ v, teleOutSpace z 2 v × teleOutSpace x 2 v) ℂ),
        pairOut hxz (reindexLin (Equiv.piCongrRight (swapOutMerge hxz)) σ) =
        reindexLin ((teleOutEquiv x 2).prodCongr (Equiv.refl (Fin 2)))
          (reindexLin ((piProdEquiv (teleOutSpace z 2) (teleOutSpace x 2)).trans
              (((teleOutEquiv z 2).prodCongr (Equiv.refl (∀ v, teleOutSpace x 2 v))).trans
                (Equiv.prodComm _ _))) σ) := by
      intro σ
      have heq_f : ∀ r : Fin 2 × Fin 2,
          (Equiv.piCongrRight (swapOutMerge hxz)).symm ((pairSpaceEquiv hxz).symm r) =
          (piProdEquiv (teleOutSpace z 2) (teleOutSpace x 2)).symm
            ((teleOutEquiv z 2).symm r.2, (teleOutEquiv x 2).symm r.1) := by
        intro ⟨xv, zv⟩
        funext v
        by_cases hx : v = x
        · subst v
          change (swapOutMerge hxz x).symm _ = _
          simp [swapOutMerge, pairSpaceEquiv, piProdEquiv, teleOutEquiv, hxz,
            Prod.map, unitProdEquiv, castEquiv_symm_apply, cast_cast, cast_eq]
        · by_cases hz : v = z
          · subst v
            change (swapOutMerge hxz z).symm _ = _
            simp [swapOutMerge, pairSpaceEquiv, piProdEquiv, teleOutEquiv, hxz.symm,
              Prod.map, prodUnitEquiv, castEquiv_symm_apply, cast_cast, cast_eq]
          · change (swapOutMerge hxz v).symm _ = _
            simp [swapOutMerge, pairSpaceEquiv, piProdEquiv, teleOutEquiv, hx, hz]
            haveI : Subsingleton (teleOutSpace z 2 v) := by
              rw [teleOutSpace, ite_eq_right hz]; infer_instance
            haveI : Subsingleton (teleOutSpace x 2 v) := by
              rw [teleOutSpace, ite_eq_right hx]; infer_instance
            exact Subsingleton.elim _ _
      ext ⟨xv₁, zv₁⟩ ⟨xv₂, zv₂⟩
      simp only [pairOut, reindexLin_apply, Equiv.trans_apply, Equiv.prodComm_apply,
        Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.symm_symm]
      rw [heq_f (xv₁, zv₁), heq_f (xv₂, zv₂)]
      simp only [Equiv.apply_symm_apply]
      rfl
    change pairOut hxz (reindexLin (Equiv.piCongrRight (swapOutMerge hxz))
      (liftProd (B := teleOutSpace x 2) (teleportLOCC y z hyz 2 (by omega))
        (reindexLin (Equiv.piCongrRight (swapInSplit hxy hyz hxz))
          (reindexLin (swapInPairEquiv hxy hyz hxz).symm (tensor (isoState a 2) (isoState b 2)))))) = _
    rw [hinp, hout]
  rw [hLHS, htele]
  have hcast_eq : reindexLin ((teleOutEquiv x 2).prodCongr (Equiv.refl (Fin 2)))
      (reindexLin ((teleOutEquiv x 2).prodCongr (Equiv.refl (Fin 2))).symm (isoState (a * b) 2)) =
      isoState (a * b) 2 := by
    ext ⟨x₁, z₁⟩ ⟨x₂, z₂⟩
    simp only [reindexLin_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  exact hcast_eq

/-- Corollary of (4.3): swapping two perfect Bell pairs gives a perfect Bell pair. -/
lemma swapLOCC_phi2Proj {V : Type} [Fintype V] [DecidableEq V]
    (x y z : V) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    pairOut hxz (swapLOCC x y z hxy hyz hxz
      (reindexLin (swapInPairEquiv hxy hyz hxz).symm (tensor phi2Proj phi2Proj))) =
      phi2Proj := by
  have h1 : isoState 1 2 = phi2Proj := by simp [isoState, phiPlus_two_eq_phi2Proj]
  have := swapLOCC_isoState x y z hxy hyz hxz 1 1
  simpa [h1] using this

/-- Hilbert space for a chain of `L` two-qubit pairs along vertices `a 0, a 1, ..., a L`. -/
def chainSpace {V : Type} [DecidableEq V] {L : ℕ} (a : Fin (L + 1) → V) (v : V) : Type :=
  ∀ r : Fin L, pairSpace (a r.castSucc) (a r.succ) v

instance {V : Type} [DecidableEq V] {L : ℕ} (a : Fin (L + 1) → V) (v : V) :
    Fintype (chainSpace a v) := by
  unfold chainSpace; infer_instance

instance {V : Type} [DecidableEq V] {L : ℕ} (a : Fin (L + 1) → V) (v : V) :
    DecidableEq (chainSpace a v) := by
  unfold chainSpace; infer_instance

/-- Canonical equivalence `(∀ v, chainSpace a v) ≃ (Fin L → Fin 2 × Fin 2)`. -/
def chainEquiv {V : Type} [DecidableEq V] {L : ℕ} {a : Fin (L + 1) → V}
    (hinj : Function.Injective a) :
    (∀ v, chainSpace a v) ≃ (Fin L → Fin 2 × Fin 2) :=
  let piComm : (∀ v : V, ∀ r : Fin L, pairSpace (a r.castSucc) (a r.succ) v) ≃
      (∀ r : Fin L, ∀ v : V, pairSpace (a r.castSucc) (a r.succ) v) :=
    { toFun := fun f r v => f v r
      invFun := fun f v r => f r v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  piComm.trans (Equiv.piCongrRight fun r =>
    pairSpaceEquiv (fun h => Fin.ne_of_lt r.castSucc_lt_succ (hinj h)))

/-- Product state on a chain of `L` hops with state `τ r` on hop `r`. -/
def chainState {V : Type} [Fintype V] [DecidableEq V] {L : ℕ} {a : Fin (L + 1) → V}
    (hinj : Function.Injective a)
    (τ : Fin L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (∀ v, chainSpace a v) (∀ v, chainSpace a v) ℂ :=
  reindexLin (chainEquiv hinj).symm (piTensor τ)

/-- **(4.3, iterated chain):** For any `L ≥ 1` and injective relay sequence `a : Fin (L + 1) → V`,
there is an LOCC channel from `chainSpace a` to `pairSpace (a 0) (a (Fin.last L))` that maps the
chain of `L` perfect Bell pairs `φ⁺₂^{⊗L}` exactly to `φ⁺₂`. -/
theorem exists_swapChainLOCC {V : Type} [Fintype V] [DecidableEq V] :
    ∀ {L : ℕ} (hL : 1 ≤ L) (a : Fin (L + 1) → V) (hinj : Function.Injective a),
      ∃ Φ : Matrix (∀ v, chainSpace a v) (∀ v, chainSpace a v) ℂ →ₗ[ℂ]
              Matrix (∀ v, pairSpace (a 0) (a (Fin.last L)) v)
                     (∀ v, pairSpace (a 0) (a (Fin.last L)) v) ℂ,
        IsLOCC Φ ∧
        pairOut (fun h => by
          have := hinj h
          have : (0 : ℕ) = L := congr_arg Fin.val this
          omega)
          (Φ (chainState hinj (fun _ => phi2Proj))) = phi2Proj := by
  intro L hL
  induction L with
  | zero => omega
  | succ n ih =>
    intro a hinj
    cases n with
    | zero =>
      -- Base case L = 1: single hop
      let e : ∀ v, chainSpace a v ≃ pairSpace (a 0) (a (Fin.last 1)) v := fun v =>
        { toFun := fun f => f 0
          invFun := fun x r => cast (by have hr : r = 0 := Subsingleton.elim r 0; rw [hr]; rfl) x
          left_inv := fun f => funext fun r => by
            have hr : r = 0 := Subsingleton.elim r 0
            subst hr; simp
          right_inv := fun x => by simp }
      have he_symm : ∀ v x r, (e v).symm x r =
          cast (by have hr : r = 0 := Subsingleton.elim r 0; rw [hr]; rfl) x := fun _ _ _ => rfl
      refine ⟨reindexLin (Equiv.piCongrRight e), IsLOCC.reindex e, ?_⟩
      ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
      simp only [pairOut, reindexLin_apply, chainState, piTensorRect_apply, Fin.prod_univ_one]
      have h01 : a 0 ≠ a (Fin.last 1) := fun h => by
        have := congr_arg Fin.val (hinj h); simp at this
      have harg : ∀ p : Fin 2 × Fin 2,
          (chainEquiv hinj) ((Equiv.piCongrRight e).symm ((pairSpaceEquiv h01).symm p)) 0 = p := by
        intro ⟨b, c⟩
        have h0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
        have h1 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
        have hce : ∀ (f : ∀ v, chainSpace a v) (r : Fin 1),
            chainEquiv hinj f r = pairSpaceEquiv (fun h => Fin.ne_of_lt r.castSucc_lt_succ (hinj h)) (fun v => f v r) :=
          fun _ _ => rfl
        rw [hce]
        apply Prod.ext
        · simp only [piCR_symm_apply, he_symm, pairSpaceEquiv, Equiv.coe_fn_mk, Equiv.symm_mk,
            h0, h1, ↓reduceDIte, cast_cast, cast_eq]
        · simp only [piCR_symm_apply, he_symm, pairSpaceEquiv, Equiv.coe_fn_mk, Equiv.symm_mk,
            h0, h1, ↓reduceDIte, show (1 : Fin 2) = Fin.last 1 from rfl,
            dite_eq_right h01.symm, cast_cast, cast_eq]
      simp [harg]
    | succ m =>
      -- Inductive step L = (m + 1) + 1: swap prefix of length m+1, then swap with last hop
      let aPref : Fin (m + 2) → V := fun i => a i.castSucc
      have hinjPref : Function.Injective aPref := fun i j h =>
        Fin.castSucc_injective _ (hinj h)
      obtain ⟨Φpref, hΦpref_locc, hΦpref_act⟩ := ih (by omega : 1 ≤ m + 1) aPref hinjPref
      let lastHop : Fin (m + 2) := Fin.last (m + 1)
      let x := aPref 0
      let y := aPref (Fin.last (m + 1))
      let z := a (Fin.last (m + 2))
      have hxy : x ≠ y := fun h => by
        have := congr_arg Fin.val (hinj h); simp at this
      have hyz : y ≠ z := fun h => by
        have := congr_arg Fin.val (hinj h); simp at this
      have hxz : x ≠ z := fun h => by
        have := congr_arg Fin.val (hinj h); simp at this
      let eSplit : ∀ v, chainSpace a v ≃
          chainSpace aPref v × pairSpace y z v := fun v =>
        { toFun := fun f => (fun r => f r.castSucc, f lastHop)
          invFun := fun ⟨fp, fl⟩ r =>
            if hr : r.val < m + 1 then fp ⟨r.val, hr⟩
            else cast (by
              have heq : r = lastHop := Fin.ext (by dsimp [lastHop]; omega)
              rw [heq]; rfl) fl
          left_inv := fun f => funext fun r => by
            by_cases hr : r.val < m + 1
            · simp [hr]
            · have heq : r = lastHop := Fin.ext (by dsimp [lastHop]; omega)
              subst heq; simp [lastHop]
          right_inv := fun ⟨fp, fl⟩ => Prod.ext
            (funext fun r => by simp [r.isLt])
            (by simp [lastHop]) }
      have heS_symm : ∀ v (p : chainSpace aPref v × pairSpace y z v) r,
          (eSplit v).symm p r =
          if hr : r.val < m + 1 then p.1 ⟨r.val, hr⟩
          else cast (by
            have heq : r = lastHop := Fin.ext (by dsimp [lastHop]; omega)
            rw [heq]; rfl) p.2 := fun _ _ _ => rfl
      let eMerge : ∀ v, pairSpace x y v × pairSpace y z v ≃ swapInSpace x y z v := fun v =>
        if hy : v = y then
          (Equiv.prodCongr (Equiv.cast (by simp [pairSpace, hy]) : pairSpace x y v ≃ Fin 2)
            (Equiv.cast (by simp [pairSpace, hy]) : pairSpace y z v ≃ Fin 2)).trans
            (Equiv.cast (by simp [swapInSpace, hy]))
        else if hx : v = x then
          (Equiv.prodCongr (Equiv.cast (by simp [pairSpace, hx]) : pairSpace x y v ≃ Fin 2)
            (Equiv.cast (by simp [pairSpace, hx, hxy, hxz]) : pairSpace y z v ≃ Unit)).trans
            ((prodUnitEquiv (Fin 2)).trans (Equiv.cast (by simp [swapInSpace, hx, hxy])))
        else if hz : v = z then
          (Equiv.prodCongr (Equiv.cast (by simp [pairSpace, hz, hxz.symm, hyz.symm]) : pairSpace x y v ≃ Unit)
            (Equiv.cast (by simp [pairSpace, hz]) : pairSpace y z v ≃ Fin 2)).trans
            ((unitProdEquiv (Fin 2)).trans (Equiv.cast (by simp [swapInSpace, hz, hyz.symm])))
        else
          (Equiv.prodCongr (Equiv.cast (by simp [pairSpace, hx, hy]) : pairSpace x y v ≃ Unit)
            (Equiv.cast (by simp [pairSpace, hy, hz]) : pairSpace y z v ≃ Unit)).trans
            ((prodUnitEquiv Unit).trans (Equiv.cast (by simp [swapInSpace, hy, hx, hz])))
      let Φ := (swapLOCC x y z hxy hyz hxz).comp
        ((reindexLin (Equiv.piCongrRight eMerge)).comp
          ((liftProd (B := pairSpace y z) Φpref).comp
            (reindexLin (Equiv.piCongrRight eSplit))))
      refine ⟨Φ,
        IsLOCC.comp
          (IsLOCC.comp
            (IsLOCC.comp (IsLOCC.reindex eSplit) hΦpref_locc.liftProd)
            (IsLOCC.reindex eMerge))
          (swapLOCC_isLOCC x y z hxy hyz hxz), ?_⟩
      -- Show the input splits as (chainState hinjPref φ⁺₂) ⊗ (pairSpace y z state φ⁺₂)
      have hstate_split :
          reindexLin (Equiv.piCongrRight eSplit) (chainState hinj (fun _ => phi2Proj)) =
          reindexLin (piProdEquiv (chainSpace aPref) (pairSpace y z)).symm
            (tensor (chainState hinjPref (fun _ => phi2Proj))
                    (reindexLin (pairSpaceEquiv hyz).symm phi2Proj)) := by
        ext p q
        simp only [reindexLin_apply, chainState, piTensorRect_apply, tensor_apply,
          piProdEquiv, Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.symm_symm]
        rw [Fin.prod_univ_castSucc]
        have hce : ∀ (f : ∀ v, chainSpace a v) (r : Fin (m + 2)),
            chainEquiv hinj f r = pairSpaceEquiv (fun h => Fin.ne_of_lt r.castSucc_lt_succ (hinj h)) (fun v => f v r) :=
          fun _ _ => rfl
        have hceP : ∀ (f : ∀ v, chainSpace aPref v) (r : Fin (m + 1)),
            chainEquiv hinjPref f r = pairSpaceEquiv (fun h => Fin.ne_of_lt r.castSucc_lt_succ (hinjPref h)) (fun v => f v r) :=
          fun _ _ => rfl
        have hlast : ∀ r : ∀ v, chainSpace aPref v × pairSpace y z v,
            (chainEquiv hinj ((Equiv.piCongrRight eSplit).symm r)) lastHop =
            pairSpaceEquiv hyz (fun v => (r v).2) := by
          intro r
          rw [hce]
          apply Prod.ext
          · simp only [piCR_symm_apply, heS_symm, pairSpaceEquiv, Equiv.coe_fn_mk,
              lastHop, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
              cast_cast, cast_eq]
            rfl
          · simp only [piCR_symm_apply, heS_symm, pairSpaceEquiv, Equiv.coe_fn_mk,
              lastHop, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
              cast_cast, cast_eq]
            rfl
        have hpref : ∀ (r : ∀ v, chainSpace aPref v × pairSpace y z v) (i : Fin (m + 1)),
            (chainEquiv hinj ((Equiv.piCongrRight eSplit).symm r)) i.castSucc =
            chainEquiv hinjPref (fun v => (r v).1) i := by
          intro r i
          rw [hce, hceP]
          apply Prod.ext
          · simp only [piCR_symm_apply, heS_symm, pairSpaceEquiv, Equiv.coe_fn_mk, aPref,
              Fin.val_castSucc, i.isLt, ↓reduceDIte, cast_cast, cast_eq]
          · simp only [piCR_symm_apply, heS_symm, pairSpaceEquiv, Equiv.coe_fn_mk, aPref,
              Fin.val_castSucc, i.isLt, ↓reduceDIte, cast_cast, cast_eq]
            rfl
        rw [hlast p, hlast q]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hpref p i, hpref q i]
        rfl
      have hmerge_eq :
          reindexLin (Equiv.piCongrRight eMerge)
            (reindexLin (piProdEquiv (pairSpace x y) (pairSpace y z)).symm
              (tensor (Φpref (chainState hinjPref (fun _ => phi2Proj)))
                      (reindexLin (pairSpaceEquiv hyz).symm phi2Proj))) =
          reindexLin (swapInPairEquiv hxy hyz hxz).symm (tensor phi2Proj phi2Proj) := by
        ext p q
        simp only [reindexLin_apply, tensor_apply, Equiv.symm_symm]
        have h1 : ∀ r : ∀ v, swapInSpace x y z v,
            (pairSpaceEquiv hxy) ((piProdEquiv (pairSpace x y) (pairSpace y z) ((Equiv.piCongrRight eMerge).symm r)).1) =
              (swapInPairEquiv hxy hyz hxz r).1 := by
          intro r
          apply Prod.ext
          · simp only [pairSpaceEquiv, swapInPairEquiv, swapInSplit, eMerge, piProdEquiv,
              Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_fn_mk, Equiv.symm_symm,
              piCR_apply, piCR_symm_apply, Equiv.arrowProdEquivProdArrow_apply,
              teleOutEquiv, teleInEquiv, trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
              dite_eq_right hxy, dite_eq_right hxz, ↓reduceDIte, prodUnitEquiv, unitProdEquiv,
              Equiv.symm_mk, Equiv.prodCongr_symm, cast_cast, cast_eq]
          · simp only [pairSpaceEquiv, swapInPairEquiv, swapInSplit, eMerge, piProdEquiv,
              Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_fn_mk, Equiv.symm_symm,
              piCR_apply, piCR_symm_apply, Equiv.arrowProdEquivProdArrow_apply,
              teleOutEquiv, teleInEquiv, trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
              ↓reduceDIte, prodUnitEquiv, Equiv.symm_mk, Equiv.prodCongr_symm,
              cast_cast, cast_eq]
        have h2 : ∀ r : ∀ v, swapInSpace x y z v,
            (pairSpaceEquiv hyz) ((piProdEquiv (pairSpace x y) (pairSpace y z) ((Equiv.piCongrRight eMerge).symm r)).2) =
              (swapInPairEquiv hxy hyz hxz r).2 := by
          intro r
          apply Prod.ext
          · simp only [pairSpaceEquiv, swapInPairEquiv, swapInSplit, eMerge, piProdEquiv,
              Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_fn_mk, Equiv.symm_symm,
              piCR_apply, piCR_symm_apply, Equiv.arrowProdEquivProdArrow_apply,
              teleOutEquiv, teleInEquiv, trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
              ↓reduceDIte, prodUnitEquiv, Equiv.symm_mk, Equiv.prodCongr_symm,
              cast_cast, cast_eq]
          · simp only [pairSpaceEquiv, swapInPairEquiv, swapInSplit, eMerge, piProdEquiv,
              Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_fn_mk, Equiv.symm_symm,
              piCR_apply, piCR_symm_apply, Equiv.arrowProdEquivProdArrow_apply,
              teleOutEquiv, teleInEquiv, trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
              dite_eq_right hyz.symm, dite_eq_right hxz.symm, ↓reduceDIte,
              unitProdEquiv, prodUnitEquiv, Equiv.symm_mk, Equiv.prodCongr_symm,
              cast_cast, cast_eq]
        have h1' : ∀ r : ∀ v, swapInSpace x y z v,
            (piProdEquiv (pairSpace x y) (pairSpace y z) ((Equiv.piCongrRight eMerge).symm r)).1 =
            (pairSpaceEquiv hxy).symm (swapInPairEquiv hxy hyz hxz r).1 :=
          fun r => (pairSpaceEquiv hxy).injective (by rw [Equiv.apply_symm_apply, h1 r])
        have h2' : ∀ r : ∀ v, swapInSpace x y z v,
            (piProdEquiv (pairSpace x y) (pairSpace y z) ((Equiv.piCongrRight eMerge).symm r)).2 =
            (pairSpaceEquiv hyz).symm (swapInPairEquiv hxy hyz hxz r).2 :=
          fun r => (pairSpaceEquiv hyz).injective (by rw [Equiv.apply_symm_apply, h2 r])
        have hp_eq := congr_fun (congr_fun hΦpref_act (swapInPairEquiv hxy hyz hxz p).1)
          (swapInPairEquiv hxy hyz hxz q).1
        simp only [pairOut, reindexLin_apply] at hp_eq
        rw [h1' p, h1' q, h2 p, h2 q]
        exact congrArg (· * _) hp_eq
      change pairOut hxz (swapLOCC x y z hxy hyz hxz
        (reindexLin (Equiv.piCongrRight eMerge)
          (liftProd (B := pairSpace y z) Φpref
            (reindexLin (Equiv.piCongrRight eSplit) (chainState hinj (fun _ => phi2Proj)))))) = _
      rw [hstate_split, liftProd_tensor, hmerge_eq]
      exact swapLOCC_phi2Proj x y z hxy hyz hxz

/-! ## 7. Qudit-to-qubit conversion (Lemma 4.4) -/

/-- Embedding `ι : ℂ² → ℂ^d` sending `|0⟩ ↦ |0⟩`, `|1⟩ ↦ |1⟩`. -/
def embedMat (d : ℕ) (hd : 2 ≤ d) : Matrix (Fin d) (Fin 2) ℂ :=
  Matrix.of fun r b => if r.val = b.val then 1 else 0

lemma embedMat_isometry {d : ℕ} (hd : 2 ≤ d) : (embedMat d hd)ᴴ * embedMat d hd = 1 := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, conjTranspose_apply, embedMat, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨b₁.val, by omega⟩]
  · simp [Fin.ext_iff, eq_comm]
  · intro r _ hr
    have : r.val ≠ b₁.val := fun h => hr (Fin.ext h)
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Project-or-replace Kraus operators for `Rc : M_d(ℂ) → M_2(ℂ)`. -/
noncomputable def projOrReplaceKraus (d : ℕ) (hd : 2 ≤ d) :
    Option ({x : Fin d // 2 ≤ x.val} × Fin 2) → Matrix (Fin 2) (Fin d) ℂ
  | none => (embedMat d hd)ᴴ
  | some (x, b) => ((Real.sqrt 2)⁻¹ : ℂ) • Matrix.of fun r c => if r = b ∧ c = x.1 then 1 else 0

lemma projOrReplaceKraus_TP {d : ℕ} (hd : 2 ≤ d) :
    ∑ k, (projOrReplaceKraus d hd k)ᴴ * projOrReplaceKraus d hd k = 1 := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  ext r c
  simp only [Matrix.add_apply, Matrix.sum_apply, projOrReplaceKraus, conjTranspose_conjTranspose,
    conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, show starRingEnd ℂ ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) by
      simp [← Complex.ofReal_inv], hsq, Matrix.mul_apply, embedMat, of_apply,
    conjTranspose_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [if_pos rfl]
    have hstar_ite : ∀ (p : Prop) [Decidable p], starRingEnd ℂ (if p then (1 : ℂ) else 0) =
        if p then 1 else 0 := fun p _ => by split_ifs <;> simp
    simp_rw [hstar_ite]
    by_cases hr2 : r.val < 2
    · have h1 : ∑ b : Fin 2, (if r.val = b.val then (1 : ℂ) else 0) *
          (if r.val = b.val then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨r.val, hr2⟩]
        · simp
        · intro b _ hb; have : r.val ≠ b.val := fun h => hb (Fin.ext h.symm); simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : ∑ x : {x : Fin d // 2 ≤ x.val}, ∑ b : Fin 2,
          (2 : ℂ)⁻¹ * ∑ m : Fin 2,
            (if m = b ∧ r = x.1 then (1 : ℂ) else 0) * (if m = b ∧ r = x.1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ => by
          have : r ≠ x.1 := fun h => by have := x.2; rw [← h] at this; omega
          simp [this]
      rw [show ∑ x : {x : Fin d // 2 ≤ x.val}, ∑ b : Fin 2,
          ((Real.sqrt 2)⁻¹ : ℂ) * (((Real.sqrt 2)⁻¹ : ℂ) *
            ∑ m : Fin 2, (if m = b ∧ r = x.1 then (1 : ℂ) else 0) *
              (if m = b ∧ r = x.1 then 1 else 0)) =
          ∑ x : {x : Fin d // 2 ≤ x.val}, ∑ b : Fin 2,
            (2 : ℂ)⁻¹ * ∑ m : Fin 2,
              (if m = b ∧ r = x.1 then (1 : ℂ) else 0) * (if m = b ∧ r = x.1 then 1 else 0) by
        simp_rw [← mul_assoc, hsq]]
      rw [h1, h2, add_zero]
    · have h1 : ∑ b : Fin 2, (if r.val = b.val then (1 : ℂ) else 0) *
          (if r.val = b.val then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => by
          have : r.val ≠ b.val := by have := b.isLt; omega
          simp [this]
      have h2 : ∑ x : {x : Fin d // 2 ≤ x.val}, ∑ b : Fin 2,
          (2 : ℂ)⁻¹ * ∑ m : Fin 2,
            (if m = b ∧ r = x.1 then (1 : ℂ) else 0) * (if m = b ∧ r = x.1 then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨r, by omega⟩]
        · simp only [and_true, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
        · intro x _ hx; refine Finset.sum_eq_zero fun b _ => ?_
          have : r ≠ x.1 := fun h => hx (Subtype.ext h.symm)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [show ∑ x : {x : Fin d // 2 ≤ x.val}, ∑ b : Fin 2,
          ((Real.sqrt 2)⁻¹ : ℂ) * (((Real.sqrt 2)⁻¹ : ℂ) *
            ∑ m : Fin 2, (if m = b ∧ r = x.1 then (1 : ℂ) else 0) *
              (if m = b ∧ r = x.1 then 1 else 0)) =
          ∑ x : {x : Fin d // 2 ≤ x.val}, ∑ b : Fin 2,
            (2 : ℂ)⁻¹ * ∑ m : Fin 2,
              (if m = b ∧ r = x.1 then (1 : ℂ) else 0) * (if m = b ∧ r = x.1 then 1 else 0) by
        simp_rw [← mul_assoc, hsq]]
      rw [h1, h2, zero_add]
  · rw [ite_eq_right hrc]
    have hstar_ite : ∀ (p : Prop) [Decidable p], starRingEnd ℂ (if p then (1 : ℂ) else 0) =
        if p then 1 else 0 := fun p _ => by split_ifs <;> simp
    simp_rw [hstar_ite, ← mul_assoc, hsq]
    have h1 : ∑ b : Fin 2, (if r.val = b.val then (1 : ℂ) else 0) *
        (if c.val = b.val then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        by_cases h : r.val = b.val
        · have : c.val ≠ b.val := fun h' => hrc (Fin.ext (h.trans h'.symm)); simp [this]
        · simp [h]
    have h2 : ∑ x : {x : Fin d // 2 ≤ x.val}, ∑ b : Fin 2,
        (2 : ℂ)⁻¹ * ∑ m : Fin 2,
          (if m = b ∧ r = x.1 then (1 : ℂ) else 0) * (if m = b ∧ c = x.1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ => by
        by_cases hr : r = x.1
        · have hc : c ≠ x.1 := fun h => hrc (hr.trans h.symm); simp [hc]
        · simp [hr]
    rw [h1, h2, add_zero]

/-- Project-or-replace channel `Rc(Y) = Π Y Π + Tr((1 - Π) Y) I₂ / 2`. -/
noncomputable def projOrReplace (d : ℕ) (hd : 2 ≤ d) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun Y := ∑ k, projOrReplaceKraus d hd k * Y * (projOrReplaceKraus d hd k)ᴴ
  map_add' Y₁ Y₂ := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c Y := by simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Key identity of Lemma 4.4: `Rc(D_p^(d)(ι X ιᴴ)) = D_p^(2)(X)` for every `d ≥ 2`. -/
lemma projOrReplace_depol_embed {d : ℕ} (hd : 2 ≤ d) (p : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    projOrReplace d hd (depol p d (embedMat d hd * X * (embedMat d hd)ᴴ)) = depol p 2 X := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  have hproj_eq : ∀ Y : Matrix (Fin d) (Fin d) ℂ,
      projOrReplace d hd Y =
        (embedMat d hd)ᴴ * Y * embedMat d hd +
        ((2 : ℂ)⁻¹ * ∑ x : {x : Fin d // 2 ≤ x.val}, Y x.1 x.1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro Y
    simp only [projOrReplace, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_option,
      Fintype.sum_prod_type, projOrReplaceKraus, conjTranspose_conjTranspose,
      conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    ext b₁ b₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def,
      show starRingEnd ℂ ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) by
        simp [← Complex.ofReal_inv], hsq, Matrix.one_apply, Matrix.mul_apply,
      conjTranspose_apply, of_apply]
    have hstar_ite : ∀ (p : Prop) [Decidable p], starRingEnd ℂ (if p then (1 : ℂ) else 0) =
        if p then 1 else 0 := fun p _ => by split_ifs <;> simp
    have hterm : ∀ (x : {x : Fin d // 2 ≤ x.val}) (b : Fin 2),
        (∑ c : Fin d, (∑ a : Fin d, (if b₁ = b ∧ a = x.1 then (1 : ℂ) else 0) * Y a c) *
          starRingEnd ℂ (if b₂ = b ∧ c = x.1 then (1 : ℂ) else 0)) =
        if b₁ = b ∧ b₂ = b then Y x.1 x.1 else 0 := by
      intro x b
      simp_rw [hstar_ite]
      rw [Finset.sum_eq_single x.1]
      · rw [Finset.sum_eq_single x.1]
        · by_cases h1 : b₁ = b <;> by_cases h2 : b₂ = b <;> simp [h1, h2]
        · intro a _ ha; simp [ha]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c _ hc; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [← mul_assoc, hsq, hterm]
    by_cases hbb : b₁ = b₂
    · subst hbb
      simp only [and_self, ↓reduceIte, mul_one, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [ite_eq_right hbb, mul_zero]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun b _ => ?_
      have : ¬ (b₁ = b ∧ b₂ = b) := fun ⟨h1, h2⟩ => hbb (h1.trans h2.symm)
      simp [this]
  rw [hproj_eq, depol_apply]
  have htr : (embedMat d hd * X * (embedMat d hd)ᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_cycle, embedMat_isometry hd, one_mul]
  rw [htr]
  have h1 : (embedMat d hd)ᴴ * ((p : ℂ) • (embedMat d hd * X * (embedMat d hd)ᴴ) +
      (((1 - p) / (d : ℝ)) : ℂ) • (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ))) * embedMat d hd =
      (p : ℂ) • X + (((1 - p) / (d : ℝ)) : ℂ) • (X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, embedMat_isometry hd]
    congr 1
    congr 1
    calc (embedMat d hd)ᴴ * (embedMat d hd * X * (embedMat d hd)ᴴ) * embedMat d hd
        = ((embedMat d hd)ᴴ * embedMat d hd) * X * ((embedMat d hd)ᴴ * embedMat d hd) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [embedMat_isometry hd, Matrix.one_mul, Matrix.mul_one]
  have h2 : ∑ x : {x : Fin d // 2 ≤ x.val},
      ((p : ℂ) • (embedMat d hd * X * (embedMat d hd)ᴴ) +
        (((1 - p) / (d : ℝ)) : ℂ) • (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ))) x.1 x.1 =
      (((d - 2 : ℕ) : ℂ)) * ((((1 - p) / (d : ℝ)) : ℂ) * X.trace) := by
    have hzero : ∀ x : {x : Fin d // 2 ≤ x.val},
        (embedMat d hd * X * (embedMat d hd)ᴴ) x.1 x.1 = 0 := by
      intro x
      simp only [Matrix.mul_apply, embedMat, of_apply, conjTranspose_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hx2 := x.2; have hb2 := b.isLt
      have : x.1.val ≠ b.val := by omega
      simp [this]
    simp_rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hzero, mul_zero, zero_add,
      Matrix.one_apply_eq, mul_one, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : Fintype.card {x : Fin d // 2 ≤ x.val} = d - 2 := by
      have htot := Fintype.card_subtype_compl (fun x : Fin d => x.val < 2)
      have hlt : Fintype.card {x : Fin d // x.val < 2} = 2 := by
        rw [show Fintype.card {x : Fin d // x.val < 2} = Fintype.card (Fin 2) from
          Fintype.card_congr {
            toFun := fun x => ⟨x.1.val, x.2⟩
            invFun := fun b => ⟨⟨b.val, by omega⟩, b.isLt⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }]
        simp
      have heq : Fintype.card {x : Fin d // 2 ≤ x.val} = Fintype.card {x : Fin d // ¬ x.val < 2} :=
        Fintype.card_congr {
          toFun := fun x => ⟨x.1, by have := x.2; omega⟩
          invFun := fun x => ⟨x.1, by have := x.2; omega⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [heq, htot, Fintype.card_fin, hlt]
    rw [Finset.card_univ, hcard]
  rw [h1, h2, depol_apply]
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext b₁ b₂
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Nat.cast_sub hd]
  push_cast
  field_simp
  ring

/-- Local state-preparation isometry `C : ℂ^d → ℂ² ⊗ ℂ^d ⊗ ℂ^d` sending
`|a⟩ ↦ |Φ₂⟩_{A' A''} ⊗ |a⟩_A` with `A''` embedded in `ℂ^d`. -/
noncomputable def prepPhi2Embed (d : ℕ) (hd : 2 ≤ d) :
    Matrix (Fin 2 × (Fin d × Fin d)) (Fin d) ℂ :=
  Matrix.of fun (b, (x, a')) a =>
    if a' = a ∧ x.val = b.val then ((Real.sqrt 2)⁻¹ : ℂ) else 0

lemma prepPhi2Embed_isometry {d : ℕ} (hd : 2 ≤ d) :
    (prepPhi2Embed d hd)ᴴ * prepPhi2Embed d hd = 1 := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  ext a₁ a₂
  simp only [Matrix.mul_apply, conjTranspose_apply, prepPhi2Embed, of_apply,
    Fintype.sum_prod_type, Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    rw [if_pos rfl]
    have hsum : ∀ b : Fin 2,
        ∑ x : Fin d, ∑ a' : Fin d,
          star (if a' = a₁ ∧ x.val = b.val then ((Real.sqrt 2)⁻¹ : ℂ) else 0) *
          (if a' = a₁ ∧ x.val = b.val then ((Real.sqrt 2)⁻¹ : ℂ) else 0) = (2 : ℂ)⁻¹ := by
      intro b
      rw [Finset.sum_eq_single ⟨b.val, by omega⟩]
      · rw [Finset.sum_eq_single a₁]
        · simp [Complex.star_def,
            show starRingEnd ℂ ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) by
              simp [← Complex.ofReal_inv], hsq]
        · intro a' _ h; simp [h]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx
        exact Finset.sum_eq_zero fun a' _ => by
          have : x.val ≠ b.val := fun h => hx (Fin.ext h)
          simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum' : ∀ b : Fin 2,
        ∑ x : Fin d, ∑ a' : Fin d,
          (starRingEnd ℂ) (if a' = a₁ ∧ x.val = b.val then ((Real.sqrt 2)⁻¹ : ℂ) else 0) *
          (if a' = a₁ ∧ x.val = b.val then ((Real.sqrt 2)⁻¹ : ℂ) else 0) = (2 : ℂ)⁻¹ :=
      fun b => hsum b
    exact (Finset.sum_congr rfl fun b _ => hsum' b).trans (by norm_num)
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a' _ => ?_
    by_cases h1 : a' = a₁
    · subst h1; simp [ha]
    · simp [h1]

/-- Two-party space holding one `d`-dimensional qudit at `a` and one at `b`. -/
def edgeSpace {V : Type} [DecidableEq V] (a b : V) (d : ℕ) (v : V) : Type :=
  if v = a ∨ v = b then Fin d else Unit

instance {V : Type} [DecidableEq V] (a b : V) (d : ℕ) (v : V) : Fintype (edgeSpace a b d v) := by
  unfold edgeSpace; split_ifs <;> infer_instance

instance {V : Type} [DecidableEq V] (a b : V) (d : ℕ) (v : V) : DecidableEq (edgeSpace a b d v) := by
  unfold edgeSpace; split_ifs <;> infer_instance

/-- Canonical equivalence `(∀ v, edgeSpace a b d v) ≃ Fin d × Fin d` for `a ≠ b`. -/
def edgeSpaceEquiv {V : Type} [DecidableEq V] {a b : V} (hab : a ≠ b) (d : ℕ) :
    (∀ v, edgeSpace a b d v) ≃ Fin d × Fin d where
  toFun f := (cast (by simp [edgeSpace]) (f a), cast (by simp [edgeSpace]) (f b))
  invFun p v :=
    if ha : v = a then cast (by simp [edgeSpace, ha]) p.1
    else if hb : v = b then cast (by simp [edgeSpace, hb]) p.2
    else cast (by simp [edgeSpace, ha, hb]) ()
  left_inv f := funext fun v => by
    by_cases ha : v = a
    · subst ha; simp
    · by_cases hb : v = b
      · subst hb; simp [hab.symm]
      · simp only [dif_neg ha, dif_neg hb]
        have : Subsingleton (edgeSpace a b d v) := by simp [edgeSpace, ha, hb]; infer_instance
        exact Subsingleton.elim _ _
  right_inv p := by ext <;> simp [hab.symm]

/-- Auxiliary single-qubit space supported at `a`. -/
def auxBitSpace {V : Type} [DecidableEq V] (a : V) (v : V) : Type :=
  if v = a then Fin 2 else Unit

instance {V : Type} [DecidableEq V] (a v : V) : Fintype (auxBitSpace a v) := by
  unfold auxBitSpace; split_ifs <;> infer_instance

instance {V : Type} [DecidableEq V] (a v : V) : DecidableEq (auxBitSpace a v) := by
  unfold auxBitSpace; split_ifs <;> infer_instance

/-- **Lemma 4.4**: Explicit one-way LOCC channel `Ξ : edgeSpace a b d → pairSpace a b`
mapping `ρ(p, d)` to `ρ(p, 2)` for every `d ≥ 2` and `p ∈ [0, 1]` (uniformly in `p`!). -/
noncomputable def quditToQubitLOCC {V : Type} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (d : ℕ) (hd : 2 ≤ d) :
    Matrix (∀ v, edgeSpace a b d v) (∀ v, edgeSpace a b d v) ℂ →ₗ[ℂ]
      Matrix (∀ v, pairSpace a b v) (∀ v, pairSpace a b v) ℂ :=
  let e1 : ∀ v, updType (edgeSpace a b d) a (Fin 2 × (Fin d × Fin d)) v ≃
      teleInSpace a b d v × auxBitSpace a v := fun v =>
    if ha : v = a then
      (Equiv.cast (by simp [updType, ha]) : _ ≃ Fin 2 × (Fin d × Fin d)).trans
        ((Equiv.prodComm (Fin 2) (Fin d × Fin d)).trans
          (Equiv.prodCongr (Equiv.cast (by simp [teleInSpace, ha]))
            (Equiv.cast (by simp [auxBitSpace, ha]))))
    else if hb : v = b then
      (Equiv.cast (by simp [updType, hb, hab.symm, edgeSpace]) : _ ≃ Fin d).trans
        ((prodUnitEquiv (Fin d)).symm.trans
          (Equiv.prodCongr (Equiv.cast (by simp [teleInSpace, hb, hab.symm]))
            (Equiv.cast (by simp [auxBitSpace, hb, hab.symm]))))
    else
      (Equiv.cast (by simp [updType, ha, hb, edgeSpace]) : _ ≃ Unit).trans
        ((prodUnitEquiv Unit).symm.trans
          (Equiv.prodCongr (Equiv.cast (by simp [teleInSpace, ha, hb]))
            (Equiv.cast (by simp [auxBitSpace, ha]))))
  let e2 : ∀ v, updType (fun v => teleOutSpace b d v × auxBitSpace a v) b (Fin 2) v ≃
      pairSpace a b v := fun v =>
    if hb : v = b then
      Equiv.cast (by simp [updType, hb, pairSpace])
    else if ha : v = a then
      (Equiv.cast (by simp [updType, hb, ha, teleOutSpace, hab, auxBitSpace])).trans
        ((unitProdEquiv (Fin 2)).trans (Equiv.cast (by simp [pairSpace, ha])))
    else
      (Equiv.cast (by simp [updType, hb, ha, teleOutSpace, auxBitSpace])).trans
        ((prodUnitEquiv Unit).trans (Equiv.cast (by simp [pairSpace, ha, hb])))
  (reindexLin (Equiv.piCongrRight e2)).comp <|
    (localCPTP (H := fun v => teleOutSpace b d v × auxBitSpace a v) b
      (fun k => Matrix.of fun (r : Fin 2)
          (s : teleOutSpace b d b × auxBitSpace a b) =>
        projOrReplaceKraus d hd k r (cast (by simp [teleOutSpace]) s.1))).comp <|
    (liftProd (B := auxBitSpace a) (teleportLOCC a b hab d (by omega))).comp <|
    (reindexLin (Equiv.piCongrRight e1)).comp <|
    localCPTP (H := edgeSpace a b d) a
      (fun (_ : Unit) => Matrix.of fun (r : Fin 2 × (Fin d × Fin d)) (s : edgeSpace a b d a) =>
        prepPhi2Embed d hd r (cast (by simp [edgeSpace]) s))

lemma quditToQubitLOCC_isLOCC {V : Type} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (d : ℕ) (hd : 2 ≤ d) :
    IsLOCC (quditToQubitLOCC a b hab d hd) := by
  unfold quditToQubitLOCC
  refine IsLOCC.comp (IsLOCC.comp (IsLOCC.comp (IsLOCC.comp
    (IsLOCC.localCPTP_isLOCC (H := edgeSpace a b d) a
      (fun (_ : Unit) => Matrix.of fun (r : Fin 2 × (Fin d × Fin d)) (s : edgeSpace a b d a) =>
        prepPhi2Embed d hd r (cast (by simp [edgeSpace]) s)) ?_) (IsLOCC.reindex _))
    (teleportLOCC_isLOCC a b hab d (by omega)).liftProd)
    (IsLOCC.localCPTP_isLOCC (H := fun v => teleOutSpace b d v × auxBitSpace a v) b _ ?_))
    (IsLOCC.reindex _)
  · rw [Fintype.sum_unique]
    have h := prepPhi2Embed_isometry hd
    ext x₁ x₂
    have := congr_fun (congr_fun h (cast (by simp [edgeSpace]) x₁))
      (cast (by simp [edgeSpace]) x₂)
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply] at this ⊢
    convert this using 1; simp [cast_inj]
  · have h := projOrReplaceKraus_TP hd
    ext ⟨x₁, u₁⟩ ⟨x₂, u₂⟩
    have hu : u₁ = u₂ := by
      have : Subsingleton (auxBitSpace a b) := by simp [auxBitSpace, hab.symm]; infer_instance
      exact Subsingleton.elim _ _
    subst hu
    have := congr_fun (congr_fun h (cast (by simp [teleOutSpace]) x₁))
      (cast (by simp [teleOutSpace]) x₂)
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Matrix.one_apply, Prod.mk.injEq, and_true] at this ⊢
    convert this using 1; simp [cast_inj]

/-- **Lemma 4.4 (exact visibility preservation):** `Ξ(ρ(p, d)) = ρ(p, 2)` for every `d ≥ 2` and
every `p : ℝ`. -/
theorem quditToQubitLOCC_isoState {V : Type} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (d : ℕ) (hd : 2 ≤ d) (p : ℝ) :
    pairOut hab (quditToQubitLOCC a b hab d hd
      (reindexLin (edgeSpaceEquiv hab d).symm (isoState p d))) = isoState p 2 := by
  let B : V → Type := auxBitSpace a
  let eB : (∀ v, B v) ≃ Fin 2 :=
    { toFun := fun g => cast (by simp [B, auxBitSpace]) (g a)
      invFun := fun r v =>
        if ha : v = a then cast (by simp [B, auxBitSpace, ha]) r
        else cast (by simp [B, auxBitSpace, ha]) ()
      left_inv := fun g => funext fun v => by
        by_cases ha : v = a
        · subst ha; simp
        · simp only [dite_eq_right ha]
          have : Subsingleton (B v) := by simp [B, auxBitSpace, ha]; infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun r => by simp }
  let ψ : Matrix ((∀ v, B v) × Fin d) ((∀ v, B v) × Fin d) ℂ :=
    Matrix.of fun (g₁, x₁) (g₂, x₂) =>
      ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) *
        (if x₁.val = (eB g₁).val then 1 else 0) *
        (if x₂.val = (eB g₂).val then 1 else 0)
  let e1 : ∀ v, updType (edgeSpace a b d) a (Fin 2 × (Fin d × Fin d)) v ≃
      teleInSpace a b d v × auxBitSpace a v := fun v =>
    if ha : v = a then
      (Equiv.cast (by simp [updType, ha]) : _ ≃ Fin 2 × (Fin d × Fin d)).trans
        ((Equiv.prodComm (Fin 2) (Fin d × Fin d)).trans
          (Equiv.prodCongr (Equiv.cast (by simp [teleInSpace, ha]))
            (Equiv.cast (by simp [auxBitSpace, ha]))))
    else if hb : v = b then
      (Equiv.cast (by simp [updType, hb, hab.symm, edgeSpace]) : _ ≃ Fin d).trans
        ((prodUnitEquiv (Fin d)).symm.trans
          (Equiv.prodCongr (Equiv.cast (by simp [teleInSpace, hb, hab.symm]))
            (Equiv.cast (by simp [auxBitSpace, hb, hab.symm]))))
    else
      (Equiv.cast (by simp [updType, ha, hb, edgeSpace]) : _ ≃ Unit).trans
        ((prodUnitEquiv Unit).symm.trans
          (Equiv.prodCongr (Equiv.cast (by simp [teleInSpace, ha, hb]))
            (Equiv.cast (by simp [auxBitSpace, ha]))))
  -- Step 1: after prepPhi2Embed, state matches teleportLOCC_liftProd_action input
  have hprep :
      reindexLin (Equiv.piCongrRight e1)
        (localCPTP (H := edgeSpace a b d) a
          (fun (_ : Unit) => Matrix.of fun (r : Fin 2 × (Fin d × Fin d)) (s : edgeSpace a b d a) =>
            prepPhi2Embed d hd r (cast (by simp [edgeSpace]) s))
          (reindexLin (edgeSpaceEquiv hab d).symm (isoState p d))) =
      reindexLin ((piProdEquiv (teleInSpace a b d) B).trans
          (((teleInEquiv hab d).prodCongr (Equiv.refl (∀ v, B v))).trans
            (Equiv.prodComm _ _))).symm
        (Matrix.of fun (g₁, (c₁, a₁), b₁) (g₂, (c₂, a₂), b₂) =>
          ψ (g₁, c₁) (g₂, c₂) * isoState p d (a₁, b₁) (a₂, b₂)) := by
    ext p₁ p₂
    simp only [reindexLin_apply, localCPTP, loccBind, Fintype.sum_unique, LinearMap.comp_apply,
      LinearMap.id_apply, localConjLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
      piTensorRect_apply, conjTranspose_apply, of_apply, Equiv.symm_symm,
      Equiv.trans_apply, Equiv.prodComm_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, piProdEquiv,
      Equiv.arrowProdEquivProdArrow_apply, ψ]
    let z₁ : ∀ v, edgeSpace a b d v := (edgeSpaceEquiv hab d).symm
      ((teleInEquiv hab d (fun v => (p₁ v).1)).1.2, (teleInEquiv hab d (fun v => (p₁ v).1)).2)
    let z₂ : ∀ v, edgeSpace a b d v := (edgeSpaceEquiv hab d).symm
      ((teleInEquiv hab d (fun v => (p₂ v).1)).1.2, (teleInEquiv hab d (fun v => (p₂ v).1)).2)
    rw [Finset.sum_eq_single z₂]
    · rw [Finset.sum_eq_single z₁]
      · have hk1 : (∏ v, localKrausTuple (H := edgeSpace a b d) a
            (Matrix.of fun (r : Fin 2 × (Fin d × Fin d)) (s : edgeSpace a b d a) =>
              prepPhi2Embed d hd r (cast (by simp [edgeSpace]) s)) v
            ((Equiv.piCongrRight e1).symm p₁ v) (z₁ v)) =
            ((Real.sqrt 2)⁻¹ : ℂ) *
              if (teleInEquiv hab d (fun v => (p₁ v).1)).1.1.val = (eB (fun v => (p₁ v).2)).val
              then 1 else 0 := by
          rw [Finset.prod_eq_single a]
          · simp only [localKrausTuple, updGetT, prepPhi2Embed, z₁, edgeSpaceEquiv, teleInEquiv,
              eB, e1, piCR_symm_apply, Equiv.coe_fn_mk, Equiv.symm_mk,
              trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
              ↓reduceDIte, of_apply, Equiv.trans_apply,
              Equiv.prodComm_symm, Equiv.prodComm_apply,
              Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Prod.swap_prod_mk,
              cast_cast, cast_eq, hab.symm, and_self, true_and, ↓reduceIte]
            have hmul_ite : ∀ (P : Prop) [Decidable P] (c : ℂ),
                (if P then c else 0) = c * (if P then 1 else 0) := fun P _ c => by
              by_cases h : P <;> simp [h]
            exact hmul_ite _ _
          · intro v _ hv
            by_cases hb : v = b
            · subst v
              simp only [localKrausTuple, updGetH, z₁, edgeSpaceEquiv, teleInEquiv, e1,
                piCR_symm_apply, Equiv.coe_fn_mk, Equiv.symm_mk, Equiv.symm_symm,
                trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
                dite_eq_right hv, ↓reduceDIte, of_apply,
                Equiv.trans_apply, prodUnitEquiv, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
                Prod.map, cast_cast, cast_eq, hab.symm, ↓reduceIte]
            · simp only [localKrausTuple, updGetH, z₁, edgeSpaceEquiv, e1,
                piCR_symm_apply, Equiv.coe_fn_mk, Equiv.symm_mk,
                dite_eq_right hv, of_apply]
              haveI : Subsingleton (edgeSpace a b d v) := by
                simp [edgeSpace, hv, hb]; infer_instance
              exact ite_eq_left (Subsingleton.elim _ _)
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hk2 : (∏ v, localKrausTuple (H := edgeSpace a b d) a
            (Matrix.of fun (r : Fin 2 × (Fin d × Fin d)) (s : edgeSpace a b d a) =>
              prepPhi2Embed d hd r (cast (by simp [edgeSpace]) s)) v
            ((Equiv.piCongrRight e1).symm p₂ v) (z₂ v)) =
            ((Real.sqrt 2)⁻¹ : ℂ) *
              if (teleInEquiv hab d (fun v => (p₂ v).1)).1.1.val = (eB (fun v => (p₂ v).2)).val
              then 1 else 0 := by
          rw [Finset.prod_eq_single a]
          · simp only [localKrausTuple, updGetT, prepPhi2Embed, z₂, edgeSpaceEquiv, teleInEquiv,
              eB, e1, piCR_symm_apply, Equiv.coe_fn_mk, Equiv.symm_mk,
              trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
              ↓reduceDIte, of_apply, Equiv.trans_apply,
              Equiv.prodComm_symm, Equiv.prodComm_apply,
              Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Prod.swap_prod_mk,
              cast_cast, cast_eq, hab.symm, and_self, true_and, ↓reduceIte]
            have hmul_ite : ∀ (P : Prop) [Decidable P] (c : ℂ),
                (if P then c else 0) = c * (if P then 1 else 0) := fun P _ c => by
              by_cases h : P <;> simp [h]
            exact hmul_ite _ _
          · intro v _ hv
            by_cases hb : v = b
            · subst v
              simp only [localKrausTuple, updGetH, z₂, edgeSpaceEquiv, teleInEquiv, e1,
                piCR_symm_apply, Equiv.coe_fn_mk, Equiv.symm_mk, Equiv.symm_symm,
                trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
                dite_eq_right hv, ↓reduceDIte, of_apply,
                Equiv.trans_apply, prodUnitEquiv, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
                Prod.map, cast_cast, cast_eq, hab.symm, ↓reduceIte]
            · dsimp only [localKrausTuple, updGetH, z₂, edgeSpaceEquiv, e1,
                piCR_symm_apply, Equiv.coe_fn_mk, Equiv.symm_mk]
              simp only [dite_eq_right hv, of_apply]
              haveI : Subsingleton (edgeSpace a b d v) := by
                simp [edgeSpace, hv, hb]; infer_instance
              exact ite_eq_left (Subsingleton.elim _ _)
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hk1, hk2]
        have hz1 : edgeSpaceEquiv hab d z₁ =
            ((teleInEquiv hab d (fun v => (p₁ v).1)).1.2, (teleInEquiv hab d (fun v => (p₁ v).1)).2) :=
          Equiv.apply_symm_apply _ _
        have hz2 : edgeSpaceEquiv hab d z₂ =
            ((teleInEquiv hab d (fun v => (p₂ v).1)).1.2, (teleInEquiv hab d (fun v => (p₂ v).1)).2) :=
          Equiv.apply_symm_apply _ _
        rw [hz1, hz2]
        have hsi : ∀ (P : Prop) [Decidable P],
            (starRingEnd ℂ) (if P then (1 : ℂ) else 0) = if P then 1 else 0 :=
          fun P _ => by by_cases h : P <;> simp [h]
        simp only [eB, star_mul', Complex.star_def, hsi, Prod.swap_prod_mk,
          show starRingEnd ℂ ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) by
            simp [← Complex.ofReal_inv]]
        ring
      · intro w₁ _ hw₁
        have hzero : (∏ v, localKrausTuple (H := edgeSpace a b d) a
            (Matrix.of fun (r : Fin 2 × (Fin d × Fin d)) (s : edgeSpace a b d a) =>
              prepPhi2Embed d hd r (cast (by simp [edgeSpace]) s)) v
            ((Equiv.piCongrRight e1).symm p₁ v) (w₁ v)) = 0 := by
          have ⟨v, hv⟩ : ∃ v, w₁ v ≠ z₁ v := by
            by_contra hall; push_neg at hall; exact hw₁ (funext hall)
          refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
          by_cases ha : v = a
          · subst v
            simp only [localKrausTuple, dif_pos rfl, of_apply, updGetT, prepPhi2Embed]
            have hne : cast (by simp [edgeSpace]) (w₁ a) ≠
                (teleInEquiv hab d (fun v => (p₁ v).1)).1.2 := by
              intro heq; apply hv
              have hz1a : cast (by simp [edgeSpace]) (z₁ a) =
                  (teleInEquiv hab d (fun v => (p₁ v).1)).1.2 :=
                congr_arg Prod.fst (Equiv.apply_symm_apply (edgeSpaceEquiv hab d) _)
              exact (Equiv.cast (by simp [edgeSpace] : edgeSpace a b d a = Fin d)).injective
                (heq.trans hz1a.symm)
            have hne' : ¬ ((cast (by simp [teleInSpace]) (p₁ a).1 : Fin d × Fin d).2 =
                cast (by simp [edgeSpace]) (w₁ a)) := fun heq => hne heq.symm
            have harg_eq : ((Equiv.piCongrRight e1).symm p₁ a) =
                cast (by simp [updType]) ((cast (by simp [auxBitSpace]) (p₁ a).2 : Fin 2),
                  (cast (by simp [teleInSpace]) (p₁ a).1 : Fin d × Fin d)) := by
              simp only [piCR_symm_apply, e1, trans_symm_apply, castEquiv_apply,
                castEquiv_symm_apply, ↓reduceDIte, Equiv.trans_apply, Equiv.prodComm_symm,
                Equiv.prodComm_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
                Prod.swap_prod_mk, cast_cast, cast_eq]
            rw [harg_eq, cast_cast, cast_eq]
            exact ite_eq_right (fun hc => hne' hc.1)
          · by_cases hb : v = b
            · subst v
              simp only [localKrausTuple, dif_neg ha, updGetH, of_apply]
              have hne : cast (by simp [edgeSpace, hab.symm]) (w₁ b) ≠
                  (teleInEquiv hab d (fun v => (p₁ v).1)).2 := by
                intro heq; apply hv
                have hz1b : cast (by simp [edgeSpace, hab.symm]) (z₁ b) =
                    (teleInEquiv hab d (fun v => (p₁ v).1)).2 :=
                  congr_arg Prod.snd (Equiv.apply_symm_apply (edgeSpaceEquiv hab d) _)
                exact (Equiv.cast (by simp [edgeSpace, hab.symm] : edgeSpace a b d b = Fin d)).injective
                  (heq.trans hz1b.symm)
              have harg_eq : cast (by simp [updType, ha]) ((Equiv.piCongrRight e1).symm p₁ b) =
                  cast (by simp [edgeSpace, hab.symm] : Fin d = edgeSpace a b d b) (teleInEquiv hab d (fun v => (p₁ v).1)).2 := by
                simp only [piCR_symm_apply, e1, teleInEquiv, Equiv.coe_fn_mk,
                  trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
                  dite_eq_right ha, ↓reduceDIte, Equiv.trans_apply, prodUnitEquiv,
                  Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
                  Equiv.symm_symm, cast_cast, cast_eq, hab.symm]
              refine ite_eq_right (fun heq => hne ?_)
              have := congr_arg (cast (by simp [edgeSpace, hab.symm] : edgeSpace a b d b = Fin d)) (harg_eq.symm.trans heq)
              simp only [cast_cast, cast_eq] at this
              exact this.symm
            · exfalso; apply hv
              have : Subsingleton (edgeSpace a b d v) := by simp [edgeSpace, ha, hb]; infer_instance
              exact Subsingleton.elim _ _
        simp only [piCR_symm_apply] at hzero
        simp [hzero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro w₂ _ hw₂
      have hzero : (∏ v, localKrausTuple (H := edgeSpace a b d) a
          (Matrix.of fun (r : Fin 2 × (Fin d × Fin d)) (s : edgeSpace a b d a) =>
            prepPhi2Embed d hd r (cast (by simp [edgeSpace]) s)) v
          ((Equiv.piCongrRight e1).symm p₂ v) (w₂ v)) = 0 := by
        have ⟨v, hv⟩ : ∃ v, w₂ v ≠ z₂ v := by
          by_contra hall; push_neg at hall; exact hw₂ (funext hall)
        refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
        by_cases ha : v = a
        · subst v
          simp only [localKrausTuple, dif_pos rfl, of_apply, updGetT, prepPhi2Embed]
          have hne : cast (by simp [edgeSpace]) (w₂ a) ≠
              (teleInEquiv hab d (fun v => (p₂ v).1)).1.2 := by
            intro heq; apply hv
            have hz2a : cast (by simp [edgeSpace]) (z₂ a) =
                (teleInEquiv hab d (fun v => (p₂ v).1)).1.2 :=
              congr_arg Prod.fst (Equiv.apply_symm_apply (edgeSpaceEquiv hab d) _)
            exact (Equiv.cast (by simp [edgeSpace] : edgeSpace a b d a = Fin d)).injective
              (heq.trans hz2a.symm)
          have hne' : ¬ ((cast (by simp [teleInSpace]) (p₂ a).1 : Fin d × Fin d).2 =
              cast (by simp [edgeSpace]) (w₂ a)) := fun heq => hne heq.symm
          have harg_eq : ((Equiv.piCongrRight e1).symm p₂ a) =
              cast (by simp [updType]) ((cast (by simp [auxBitSpace]) (p₂ a).2 : Fin 2),
                (cast (by simp [teleInSpace]) (p₂ a).1 : Fin d × Fin d)) := by
            simp only [piCR_symm_apply, e1, trans_symm_apply, castEquiv_apply,
              castEquiv_symm_apply, ↓reduceDIte, Equiv.trans_apply, Equiv.prodComm_symm,
              Equiv.prodComm_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
              Prod.swap_prod_mk, cast_cast, cast_eq]
          rw [harg_eq, cast_cast, cast_eq]
          exact ite_eq_right (fun hc => hne' hc.1)
        · by_cases hb : v = b
          · subst v
            simp only [localKrausTuple, dif_neg ha, updGetH, of_apply]
            have hne : cast (by simp [edgeSpace, hab.symm]) (w₂ b) ≠
                (teleInEquiv hab d (fun v => (p₂ v).1)).2 := by
              intro heq; apply hv
              have hz2b : cast (by simp [edgeSpace, hab.symm]) (z₂ b) =
                  (teleInEquiv hab d (fun v => (p₂ v).1)).2 :=
                congr_arg Prod.snd (Equiv.apply_symm_apply (edgeSpaceEquiv hab d) _)
              exact (Equiv.cast (by simp [edgeSpace, hab.symm] : edgeSpace a b d b = Fin d)).injective
                (heq.trans hz2b.symm)
            have harg_eq : cast (by simp [updType, ha]) ((Equiv.piCongrRight e1).symm p₂ b) =
                cast (by simp [edgeSpace, hab.symm] : Fin d = edgeSpace a b d b) (teleInEquiv hab d (fun v => (p₂ v).1)).2 := by
              simp only [piCR_symm_apply, e1, teleInEquiv, Equiv.coe_fn_mk,
                trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
                dite_eq_right ha, ↓reduceDIte, Equiv.trans_apply, prodUnitEquiv,
                Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
                Equiv.symm_symm, cast_cast, cast_eq, hab.symm]
            refine ite_eq_right (fun heq => hne ?_)
            have := congr_arg (cast (by simp [edgeSpace, hab.symm] : edgeSpace a b d b = Fin d)) (harg_eq.symm.trans heq)
            simp only [cast_cast, cast_eq] at this
            exact this.symm
          · exfalso; apply hv
            have : Subsingleton (edgeSpace a b d v) := by simp [edgeSpace, ha, hb]; infer_instance
            exact Subsingleton.elim _ _
      simp only [piCR_symm_apply] at hzero
      simp [hzero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Step 2: apply teleportLOCC_liftProd_action
  have htele := teleportLOCC_liftProd_action a b hab d (by omega) p ψ
  -- Step 3: apply projOrReplace_depol_embed
  have hψ_eq : ψ = reindexLin (eB.prodCongr (Equiv.refl (Fin d))).symm
      (tensor (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) |> fun _ =>
        Matrix.of fun (r₁, x₁) (r₂, x₂) =>
          embedMat d hd x₁ r₁ * phi2Proj (r₁, r₁) (r₂, r₂) * star (embedMat d hd x₂ r₂)) := by
    ext ⟨g₁, x₁⟩ ⟨g₂, x₂⟩
    simp [ψ, reindexLin_apply, embedMat, phi2Proj, ketBra_apply, phi2Vec, eB]
  have hfin : onRight (projOrReplace d hd)
      (onRight (depol p d) (reindexLin (eB.prodCongr (Equiv.refl (Fin d))).symm
        (Matrix.of fun (r₁, x₁) (r₂, x₂) =>
          embedMat d hd x₁ r₁ * phi2Proj (r₁, r₁) (r₂, r₂) * star (embedMat d hd x₂ r₂)))) =
      reindexLin (eB.prodCongr (Equiv.refl (Fin 2))).symm (isoState p 2) := by
    rw [← LinearMap.comp_apply, ← onRight_comp]
    have hcomp_eq : ∀ (r₁ r₂ : Fin 2),
        projOrReplace d hd (depol p d (Matrix.of fun x₁ x₂ =>
          embedMat d hd x₁ r₁ * phi2Proj (r₁, r₁) (r₂, r₂) * star (embedMat d hd x₂ r₂))) =
        phi2Proj (r₁, r₁) (r₂, r₂) • depol p 2 (Matrix.of fun b₁ b₂ =>
          (if b₁ = r₁ ∧ b₂ = r₂ then (1 : ℂ) else 0)) := by
      intro r₁ r₂
      have hm : (Matrix.of fun x₁ x₂ =>
          embedMat d hd x₁ r₁ * phi2Proj (r₁, r₁) (r₂, r₂) * star (embedMat d hd x₂ r₂)) =
          phi2Proj (r₁, r₁) (r₂, r₂) •
            (embedMat d hd * (Matrix.of fun b₁ b₂ => if b₁ = r₁ ∧ b₂ = r₂ then (1 : ℂ) else 0) *
              (embedMat d hd)ᴴ) := by
        ext x₁ x₂
        simp only [Matrix.smul_apply, smul_eq_mul, of_apply, Matrix.mul_apply,
          conjTranspose_apply, Fin.sum_univ_two]
        fin_cases r₁ <;> fin_cases r₂ <;> simp <;> ring
      rw [hm, map_smul, map_smul, projOrReplace_depol_embed hd p]
    rw [← onRight_depol_phiPlus (by omega : 1 ≤ 2) p]
    ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩
    simp only [onRight_apply, LinearMap.comp_apply, reindexLin_apply, Equiv.symm_symm,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, of_apply]
    have hslice := congr_fun (congr_fun (hcomp_eq (eB g₁) (eB g₂)) b₁) b₂
    simp only [Matrix.smul_apply, smul_eq_mul] at hslice
    rw [hslice]
    have hphi : (Matrix.of fun a₁ a₂ => phiPlus 2 (eB g₁, a₁) (eB g₂, a₂)) =
        phi2Proj (eB g₁, eB g₁) (eB g₂, eB g₂) •
          (Matrix.of fun a₁ a₂ => if a₁ = eB g₁ ∧ a₂ = eB g₂ then (1 : ℂ) else 0) := by
      ext a₁ a₂
      simp [phiPlus_two_eq_phi2Proj, phi2Proj, ketBra_apply, phi2Vec]
      by_cases h1 : a₁ = eB g₁ <;> by_cases h2 : a₂ = eB g₂ <;> simp [h1, h2, eq_comm]
    rw [hphi, map_smul, Matrix.smul_apply, smul_eq_mul]
  -- Assemble Steps 1–3
  have hfin' : reindexLin (eB.prodCongr (Equiv.refl (Fin 2)))
      (onRight (projOrReplace d hd)
        (onRight (depol p d) (reindexLin (eB.prodCongr (Equiv.refl (Fin d))).symm
          (Matrix.of fun (r₁, x₁) (r₂, x₂) =>
            embedMat d hd x₁ r₁ * phi2Proj (r₁, r₁) (r₂, r₂) * star (embedMat d hd x₂ r₂))))) =
      isoState p 2 := by
    rw [hfin]; ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩; simp [reindexLin_apply]
  rw [← hfin', ← hψ_eq, ← htele]
  unfold quditToQubitLOCC
  simp only [LinearMap.comp_apply]
  rw [hprep]
  ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
  simp only [pairOut, reindexLin_apply, localCPTP, loccBind, LinearMap.sum_apply,
    LinearMap.id_apply, localConjLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    Matrix.mul_apply, piTensorRect_apply, conjTranspose_apply, onRight_apply,
    projOrReplace]
  rw [Finset.sum_congr rfl fun k _ => ?_]
  have hcast_prod_snd : ∀ {A B A' B' : Type} (hA : A = A') (hB : B = B') (p : A × B),
      (cast (congrArg₂ Prod hA hB) p).2 = cast hB p.2 := by
    rintro _ _ _ _ rfl rfl p; rfl
  set σ := liftProd (B := B) (teleportLOCC a b hab d (by omega))
    (reindexLin ((piProdEquiv (teleInSpace a b d) B).trans
        (((teleInEquiv hab d).prodCongr (Equiv.refl (∀ v, B v))).trans
          (Equiv.prodComm _ _))).symm
      (Matrix.of fun (g₁, (c₁, a₁), b₁) (g₂, (c₂, a₂), b₂) =>
        ψ (g₁, c₁) (g₂, c₂) * isoState p d (a₁, b₁) (a₂, b₂)))
  let e2 : ∀ v, updType (fun v => teleOutSpace b d v × auxBitSpace a v) b (Fin 2) v ≃
      pairSpace a b v := fun v =>
    if hb : v = b then
      Equiv.cast (by simp [updType, hb, pairSpace])
    else if ha : v = a then
      (Equiv.cast (by simp [updType, hb, ha, teleOutSpace, hab, auxBitSpace])).trans
        ((unitProdEquiv (Fin 2)).trans (Equiv.cast (by simp [pairSpace, ha])))
    else
      (Equiv.cast (by simp [updType, hb, ha, teleOutSpace, auxBitSpace])).trans
        ((prodUnitEquiv Unit).trans (Equiv.cast (by simp [pairSpace, ha, hb])))
  have hrow : ∀ (y : ∀ v, pairSpace a b v) (w : ∀ v, teleOutSpace b d v × auxBitSpace a v),
      (∏ v, localKrausTuple (H := fun v => teleOutSpace b d v × auxBitSpace a v) b
        (Matrix.of fun (r : Fin 2) (s : teleOutSpace b d b × auxBitSpace a b) =>
          projOrReplaceKraus d hd k r (cast (by simp [teleOutSpace]) s.1)) v
        ((Equiv.piCongrRight e2).symm y v) (w v)) =
      if (fun v => (w v).2) = eB.symm (pairSpaceEquiv hab y).1 then
        projOrReplaceKraus d hd k (pairSpaceEquiv hab y).2 (teleOutEquiv b d (fun v => (w v).1))
      else 0 := by
    intro y w
    by_cases hg : (fun v => (w v).2) = eB.symm (pairSpaceEquiv hab y).1
    · rw [if_pos hg, Finset.prod_eq_single b]
      · simp only [localKrausTuple, updGetT, teleOutEquiv, pairSpaceEquiv, e2,
          piCR_symm_apply, Equiv.coe_fn_mk, Equiv.symm_mk,
          castEquiv_apply, castEquiv_symm_apply,
          ↓reduceDIte, of_apply, cast_cast, cast_eq, hab.symm]
      · intro v _ hv
        have hgv : (w v).2 = eB.symm (pairSpaceEquiv hab y).1 v := congr_fun hg v
        by_cases ha : v = a
        · subst v
          simp only [localKrausTuple, dite_eq_right hab, updGetH]
          haveI : Subsingleton (teleOutSpace b d a) := by simp [teleOutSpace, hab]; infer_instance
          refine ite_eq_left (Prod.ext (Subsingleton.elim _ _) ?_)
          · simp only [piCR_symm_apply, e2, trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
              hab, dite_eq_right hab, ↓reduceDIte, Equiv.trans_apply,
              unitProdEquiv, Equiv.symm_mk, Equiv.coe_fn_mk,
              cast_cast, cast_eq] at hgv ⊢
            rw [hcast_prod_snd (by simp [teleOutSpace, hab]) (by simp [auxBitSpace]), hgv]
            simp [eB, pairSpaceEquiv]
        · simp only [localKrausTuple, dif_neg hv, updGetH]
          haveI : Subsingleton (teleOutSpace b d v) := by
            rw [teleOutSpace, ite_eq_right hv]; infer_instance
          have h1 : (w v).1 = cast (by simp [teleOutSpace, hv]) () := Subsingleton.elim _ _
          refine if_pos (Prod.ext ?_ ?_)
          · exact (Subsingleton.elim (α := teleOutSpace b d v) _ _).trans h1.symm
          · haveI : Subsingleton (auxBitSpace a v) := by simp [auxBitSpace, ha]; infer_instance
            exact Subsingleton.elim _ _
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hg]
      have ⟨v, hv⟩ : ∃ v, (w v).2 ≠ eB.symm (pairSpaceEquiv hab y).1 v := by
        by_contra hall; push_neg at hall; exact hg (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      by_cases hvb : v = b
      · subst v; exfalso; apply hv
        have : Subsingleton (auxBitSpace a b) := by simp [auxBitSpace, hab.symm]; infer_instance
        exact Subsingleton.elim _ _
      · simp only [localKrausTuple, dite_eq_right hvb, updGetH, of_apply, piCR_symm_apply]
        have : ¬ (cast (by simp [updType, hvb]) ((Equiv.piCongrRight e2).symm y v) = w v) := fun heq => hv (by
          have h2 := congr_arg Prod.snd heq
          by_cases ha : v = a
          · subst v
            simp only [piCR_symm_apply, e2, trans_symm_apply, castEquiv_apply, castEquiv_symm_apply,
              hab, dite_eq_right hab, ↓reduceDIte, Equiv.trans_apply,
              unitProdEquiv, Equiv.symm_mk, Equiv.coe_fn_mk,
              cast_cast, cast_eq] at h2
            rw [hcast_prod_snd (by simp [teleOutSpace, hab]) (by simp [auxBitSpace])] at h2
            rw [← h2]; simp [eB, pairSpaceEquiv]
          · exfalso; apply hv
            have : Subsingleton (auxBitSpace a v) := by simp [auxBitSpace, ha]; infer_instance
            exact Subsingleton.elim _ _)
        rw [piCR_symm_apply] at this
        simp [this]
  have hrow' : ∀ (y : ∀ v, pairSpace a b v) (w : ∀ v, teleOutSpace b d v × auxBitSpace a v),
      (∏ v, localKrausTuple (H := fun v => teleOutSpace b d v × auxBitSpace a v) b
        (Matrix.of fun (r : Fin 2) (s : teleOutSpace b d b × auxBitSpace a b) =>
          projOrReplaceKraus d hd k r (cast (by simp [teleOutSpace]) s.1)) v
        ((Equiv.piCongrRight e2).symm y v) (w v)) = _ := hrow
  have hconv : ∀ (y₁ y₂ : ∀ v, pairSpace a b v),
      (∑ w₂, (∑ w₁, (∏ v, localKrausTuple (H := fun v => teleOutSpace b d v × auxBitSpace a v) b
        (Matrix.of fun (r : Fin 2) (s : teleOutSpace b d b × auxBitSpace a b) =>
          projOrReplaceKraus d hd k r (cast (by simp [teleOutSpace]) s.1)) v
        ((Equiv.piCongrRight e2).symm y₁ v) (w₁ v)) * σ w₁ w₂) *
      star (∏ v, localKrausTuple (H := fun v => teleOutSpace b d v × auxBitSpace a v) b
        (Matrix.of fun (r : Fin 2) (s : teleOutSpace b d b × auxBitSpace a b) =>
          projOrReplaceKraus d hd k r (cast (by simp [teleOutSpace]) s.1)) v
        ((Equiv.piCongrRight e2).symm y₂ v) (w₂ v))) =
      ∑ w₂, (∑ w₁,
        (if (fun v => (w₁ v).2) = eB.symm (pairSpaceEquiv hab y₁).1 then
          projOrReplaceKraus d hd k (pairSpaceEquiv hab y₁).2 (teleOutEquiv b d (fun v => (w₁ v).1))
         else 0) * σ w₁ w₂) *
      star (if (fun v => (w₂ v).2) = eB.symm (pairSpaceEquiv hab y₂).1 then
          projOrReplaceKraus d hd k (pairSpaceEquiv hab y₂).2 (teleOutEquiv b d (fun v => (w₂ v).1))
         else 0) := fun y₁ y₂ => by
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [hrow y₂ w₂]
    congr 1; refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [hrow y₁ w₁]
  refine (hconv _ _).trans ?_
  rw [← (piProdEquiv (teleOutSpace b d) B).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single (eB.symm r₂)]
  · simp_rw [piProdEquiv, Equiv.arrowProdEquivProdArrow_symm_apply]
    simp only [↓reduceIte, Equiv.apply_symm_apply]
    conv_lhs =>
      arg 2; ext x₂; arg 1
      rw [← (piProdEquiv (teleOutSpace b d) B).symm.sum_comp, Fintype.sum_prod_type]
      arg 2; ext x₁
      simp only [piProdEquiv, Equiv.arrowProdEquivProdArrow_symm_apply]
      rw [show (∑ g₁ : ∀ v, B v,
        (if g₁ = eB.symm r₁ then
          projOrReplaceKraus d hd k b₁ (teleOutEquiv b d x₁) else 0) * σ _ _) =
        projOrReplaceKraus d hd k b₁ (teleOutEquiv b d x₁) *
          σ (fun v => (x₁ v, eB.symm r₁ v)) (fun v => (x₂ v, eB.symm r₂ v)) from by
        rw [Finset.sum_eq_single (eB.symm r₁)]
        · simp only [↓reduceIte, Equiv.apply_symm_apply]
          rfl
        · intro g₁ _ hg₁; simp [hg₁]
        · intro h; exact (h (Finset.mem_univ _)).elim]
    rw [← (teleOutEquiv b d).symm.sum_comp]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [← (teleOutEquiv b d).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
      Equiv.refl_symm, Equiv.refl_apply, of_apply, Equiv.trans_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, piProdEquiv,
      Equiv.arrowProdEquivProdArrow_symm_apply]
    rfl
  · intro g₂ _ hg₂
    simp only [piProdEquiv, Equiv.arrowProdEquivProdArrow_symm_apply, Equiv.apply_symm_apply,
      ite_eq_right hg₂, star_zero, mul_zero, Finset.sum_const_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ## 8. Elementary Bernoulli inequality (4.6) -/

/-- For `x_r ∈ [0, 1]`, `1 - ∑ x_r ≤ ∏ (1 - x_r)`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ x a := h0 a (Finset.mem_insert_self a s)
    have ha1 : x a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ x i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, x i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hs0
    have hih := ih hs0 hs1
    nlinarith [mul_nonneg ha0 hsum0]

end NoisyGmeThm1
