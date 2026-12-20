import NoisyGmeThm1.CodeBase
open scoped Matrix ComplexOrder BigOperators
open Matrix
namespace NoisyGmeThm1
theorem decodeNoise (ρ : ℕ) (q : ℝ) :
  let α := CodeIdx ρ
  let ψ0 : Matrix (Fin 2 × (α → Fin 2)) (Fin 2 × (α → Fin 2)) ℂ :=
    tensor (1 : Matrix (Fin 2) (Fin 2) ℂ) (encV ρ) * phi2Proj *
      (tensor (1 : Matrix (Fin 2) (Fin 2) ℂ) (encV ρ))ᴴ
  ∑ Q : {t : α // t ∈ (Finset.univ : Finset α)} → Pauli,
      onRight (decConc ρ)
        ((∏ t, (pauliProb q (Q t) : ℂ)) •
          (tensor (1 : Matrix (Fin 2) (Fin 2) ℂ)
              (piTensor fun t : α => if h : t ∈ (Finset.univ : Finset α) then pauliMat (Q ⟨t, h⟩) else 1)) * ψ0 *
          (tensor (1 : Matrix (Fin 2) (Fin 2) ℂ)
              (piTensor fun t : α => if h : t ∈ (Finset.univ : Finset α) then pauliMat (Q ⟨t, h⟩) else 1))ᴴ) =
    ∑ P : Pauli, (bellWeight q ρ P : ℂ) • bellState P := by
  intro α ψ0
  have hQ_term : ∀ Q : {t : α // t ∈ (Finset.univ : Finset α)} → Pauli,
      onRight (decConc ρ)
        ((∏ t, (pauliProb q (Q t) : ℂ)) •
          (tensor (1 : Matrix (Fin 2) (Fin 2) ℂ)
              (piTensor fun t : α => if h : t ∈ (Finset.univ : Finset α) then pauliMat (Q ⟨t, h⟩) else 1)) * ψ0 *
          (tensor (1 : Matrix (Fin 2) (Fin 2) ℂ)
              (piTensor fun t : α => if h : t ∈ (Finset.univ : Finset α) then pauliMat (Q ⟨t, h⟩) else 1))ᴴ) =
      (∏ t, (pauliProb q (Q t) : ℂ)) • bellState (Pconc ρ (fun t => Q ⟨t, Finset.mem_univ t⟩)) := by
    intro Q
    rw [Matrix.smul_mul, Matrix.smul_mul, map_smul]
    congr 1
    let Q' : α → Pauli := fun t => Q ⟨t, Finset.mem_univ t⟩
    have hmat : tensor (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (piTensor fun t : α => if h : t ∈ (Finset.univ : Finset α) then pauliMat (Q ⟨t, h⟩) else 1) *
        tensor (1 : Matrix (Fin 2) (Fin 2) ℂ) (encV ρ) = tensor (1 : Matrix (Fin 2) (Fin 2) ℂ) (pauliPi Q' * encV ρ) := by
      rw [tensor_mul, one_mul]; simp [pauliPi, Q']
    have h1 : tensor (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (piTensor fun t : α => if h : t ∈ (Finset.univ : Finset α) then pauliMat (Q ⟨t, h⟩) else 1) * ψ0 *
        (tensor (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (piTensor fun t : α => if h : t ∈ (Finset.univ : Finset α) then pauliMat (Q ⟨t, h⟩) else 1))ᴴ =
        tensor (1 : Matrix (Fin 2) (Fin 2) ℂ) (pauliPi Q' * encV ρ) * phi2Proj * (tensor (1 : Matrix (Fin 2) (Fin 2) ℂ) (pauliPi Q' * encV ρ))ᴴ := by
      dsimp only [ψ0]
      rw [← hmat, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, decConc_pauli_encV ρ Q' phi2Proj, bellState_eq_conj, phiPlus_two_eq_phi2Proj]
  simp_rw [hQ_term]
  let eU : ({t : α // t ∈ (Finset.univ : Finset α)} → Pauli) ≃ (α → Pauli) :=
    { toFun := fun Q t => Q ⟨t, Finset.mem_univ t⟩
      invFun := fun Q t => Q t.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← eU.symm.sum_comp]
  calc ∑ Q : α → Pauli, (∏ t : {t // t ∈ (Finset.univ : Finset α)}, (pauliProb q (Q t.1) : ℂ)) •
          bellState (Pconc ρ Q)
      = ∑ Q : α → Pauli, (∏ t : α, (pauliProb q (Q t) : ℂ)) • bellState (Pconc ρ Q) := by
        refine Finset.sum_congr rfl fun Q _ => ?_
        congr 1; exact Finset.prod_coe_sort Finset.univ (fun t => (pauliProb q (Q t) : ℂ))
    _ = ∑ P : Pauli, ∑ Q ∈ Finset.univ.filter (fun Q : α → Pauli => Pconc ρ Q = P),
          (∏ t : α, (pauliProb q (Q t) : ℂ)) • bellState P := by
        symm
        calc ∑ P : Pauli, ∑ Q ∈ Finset.univ.filter (fun Q : α → Pauli => Pconc ρ Q = P),
              (∏ t : α, (pauliProb q (Q t) : ℂ)) • bellState P
            = ∑ P : Pauli, ∑ Q ∈ Finset.univ.filter (fun Q : α → Pauli => Pconc ρ Q = P),
                (∏ t : α, (pauliProb q (Q t) : ℂ)) • bellState (Pconc ρ Q) :=
              Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q hQ => by
                rw [(Finset.mem_filter.mp hQ).2]
          _ = ∑ Q ∈ Finset.univ.biUnion (fun P : Pauli =>
                Finset.univ.filter (fun Q : α → Pauli => Pconc ρ Q = P)),
                (∏ t : α, (pauliProb q (Q t) : ℂ)) • bellState (Pconc ρ Q) := by
              rw [Finset.sum_biUnion]
              intro P₁ _ P₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]; intro Q h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact hne (h1.symm.trans h2)
          _ = _ := by
              have hu : Finset.univ.biUnion (fun P : Pauli =>
                  Finset.univ.filter (fun Q : α → Pauli => Pconc ρ Q = P)) = Finset.univ := by
                ext Q; simp
              rw [hu]
    _ = ∑ P : Pauli, (bellWeight q ρ P : ℂ) • bellState P := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [← Finset.sum_smul]
        congr 1; unfold bellWeight; push_cast; rfl

end NoisyGmeThm1
