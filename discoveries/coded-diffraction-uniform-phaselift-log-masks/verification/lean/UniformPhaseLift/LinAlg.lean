import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

open Matrix
open scoped ComplexOrder

namespace UniformPhaseLift

variable {n : ℕ}

/-- `∑ j, conj (a j) * u j`. -/
noncomputable def ip (a u : Fin n → ℂ) : ℂ := star a ⬝ᵥ u

lemma ip_eq (a u : Fin n → ℂ) : ip a u = ∑ j, star (a j) * u j := rfl

lemma ip_conj (a u : Fin n → ℂ) : star (ip a u) = ip u a := by
  simp only [ip_eq, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Diagonalisation of the quadratic form of a Hermitian matrix. -/
lemma exists_diag {N : Matrix (Fin n) (Fin n) ℂ} (hN : N.IsHermitian) :
    ∃ (μ : Fin n → ℝ) (b : Fin n → Fin n → ℂ),
      (∀ i j, ip (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ a : Fin n → ℂ, star a ⬝ᵥ (N *ᵥ a) = ∑ i, (μ i : ℂ) * (‖ip a (b i)‖ ^ 2 : ℝ)) ∧
      N.trace = ∑ i, (μ i : ℂ) ∧ ((∀ i, μ i = 0) → N = 0) := by
  refine ⟨hN.eigenvalues, fun i => (hN.eigenvectorBasis i).ofLp, ?_, ?_, ?_, ?_⟩
  · intro i j
    have := orthonormal_iff_ite.1 hN.eigenvectorBasis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    rw [ip, dotProduct_comm]; exact this
  · intro a
    have hs := hN.spectral_theorem
    set U : Matrix (Fin n) (Fin n) ℂ := (hN.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
    have hs' : N = U * diagonal (fun i => (hN.eigenvalues i : ℂ)) * star U := by
      conv_lhs => rw [hs]
      rfl
    have h1 : star a ⬝ᵥ (N *ᵥ a)
        = ∑ i, (hN.eigenvalues i : ℂ) * ((star a ᵥ* U) i * (star U *ᵥ a) i) := by
      conv_lhs => rw [hs']
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (star a ᵥ* U) i = ip a (hN.eigenvectorBasis i).ofLp := by
      simp only [vecMul, ip, dotProduct, hU]; rfl
    have h3 : (star U *ᵥ a) i = star (ip a (hN.eigenvectorBasis i).ofLp) := by
      rw [ip_conj]
      simp only [mulVec, ip, dotProduct, hU]; rfl
    rw [h2, h3]
    congr 1
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _
  · simpa using hN.trace_eq_sum_eigenvalues
  · intro h
    exact hN.eigenvalues_eq_zero_iff.1 (funext h)

/-- **Reduction.** If every unit vector `y` admits nonnegative weights separating `y` from its orthogonal
complement, a trace-one PSD matrix with the measurements of `x x^*` equals `x x^*`. -/
theorem unique_of_separating {R : Type*} [Fintype R] (a : R → Fin n → ℂ)
    (hsep : ∀ y : Fin n → ℂ, ∑ j, ‖y j‖ ^ 2 = 1 → ∃ ψ : R → ℝ, (∀ r, 0 ≤ ψ r) ∧
      (19 / 10 ≤ ∑ r, ψ r * ‖ip (a r) y‖ ^ 2) ∧
      ∀ u : Fin n → ℂ, ∑ j, ‖u j‖ ^ 2 = 1 → ip y u = 0 → ∑ r, ψ r * ‖ip (a r) u‖ ^ 2 ≤ 6 / 5)
    (x : Fin n → ℂ) (Z : Matrix (Fin n) (Fin n) ℂ) (hx : ∑ j, ‖x j‖ ^ 2 = 1)
    (hZ : Z.PosSemidef) (htr : Z.trace = 1)
    (hA : ∀ r, star (a r) ⬝ᵥ (Z *ᵥ a r) = star (a r) ⬝ᵥ (vecMulVec x (star x) *ᵥ a r)) :
    Z = vecMulVec x (star x) := by
  set N := Z - vecMulVec x (star x) with hNdef
  have hxx : (vecMulVec x (star x)).IsHermitian := by
    ext i j; simp [vecMulVec_apply, mul_comm]
  have hN : N.IsHermitian := hZ.isHermitian.sub hxx
  obtain ⟨μ, b, hb, hq, ht, h0⟩ := exists_diag hN
  have hbn : ∀ i, ∑ j, ‖b i j‖ ^ 2 = 1 := by
    intro i
    have h := hb i i
    rw [ite_eq_left rfl, ip_eq] at h
    have e : ∀ j, star (b i j) * b i j = ((‖b i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
    simp_rw [e] at h
    exact_mod_cast h
  have hsum : ∑ i, μ i = 0 := by
    have h1 : N.trace = 0 := by
      rw [hNdef, trace_sub, htr, trace_vecMulVec, dotProduct]
      have e : ∀ j, x j * star x j = ((‖x j‖ ^ 2 : ℝ) : ℂ) := fun j => by
        rw [← Complex.normSq_eq_norm_sq]; exact Complex.mul_conj _
      simp_rw [e]
      rw [← Complex.ofReal_sum, hx]; simp
    rw [h1] at ht; exact_mod_cast ht.symm
  -- on the orthogonal complement of `x` the form is nonnegative
  have hpos : ∀ w : Fin n → ℂ, ip x w = 0 → 0 ≤ ∑ i, μ i * ‖ip w (b i)‖ ^ 2 := by
    intro w hw
    have h1 := hZ.dotProduct_mulVec_nonneg w
    have h2 : star w ⬝ᵥ (vecMulVec x (star x) *ᵥ w) = 0 := by
      rw [vecMulVec_mulVec]
      have : star x ⬝ᵥ w = 0 := hw
      simp [this]
    have h3 := hq w
    rw [hNdef, sub_mulVec, dotProduct_sub, h2, sub_zero] at h3
    rw [h3] at h1
    have : (0 : ℂ) ≤ ((∑ i, μ i * ‖ip w (b i)‖ ^ 2 : ℝ) : ℂ) := by push_cast; push_cast at h1; exact h1
    exact_mod_cast this
  have hone : ∀ i j, i ≠ j → μ i < 0 → 0 ≤ μ j := by
    intro i j hij hi
    by_contra hj
    push Not at hj
    -- a combination of the two eigenvectors orthogonal to `x`
    obtain ⟨α, β, hαβ, hor⟩ : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ α * ip x (b i) + β * ip x (b j) = 0 := by
      by_cases h : ip x (b i) = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
      · exact ⟨ip x (b j), -ip x (b i), Or.inr (neg_ne_zero.2 h), by ring⟩
    have hlin : ∀ (z : Fin n → ℂ), ip z (α • b i + β • b j) = α * ip z (b i) + β * ip z (b j) := by
      intro z; simp [ip, dotProduct_add, dotProduct_smul]
    have h1 := hpos (α • b i + β • b j) (by rw [hlin]; exact hor)
    have hval : ∀ k, ‖ip (α • b i + β • b j) (b k)‖ ^ 2
        = (if k = i then ‖α‖ ^ 2 else 0) + (if k = j then ‖β‖ ^ 2 else 0) := by
      intro k
      rw [← norm_star, ip_conj, hlin, hb, hb]
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj]
    simp_rw [hval, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h1
    rcases hαβ with h | h
    · have : 0 < ‖α‖ ^ 2 := by positivity
      nlinarith [sq_nonneg ‖β‖]
    · have : 0 < ‖β‖ ^ 2 := by positivity
      nlinarith [sq_nonneg ‖α‖]
  by_contra hne
  have hNne : N ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  have hex : ∃ i, μ i < 0 := by
    by_contra h
    push Not at h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h i).1 hsum
    exact hNne (h0 fun i => this i (Finset.mem_univ i))
  obtain ⟨i, hi⟩ := hex
  obtain ⟨ψ, hψ, hlo, hup⟩ := hsep (b i) (hbn i)
  have hz : ∀ r, ∑ k, μ k * ‖ip (a r) (b k)‖ ^ 2 = 0 := by
    intro r
    have h1 := hq (a r)
    rw [hNdef, sub_mulVec, dotProduct_sub, hA r, sub_self] at h1
    exact_mod_cast h1.symm
  have hswap : ∑ k, μ k * ∑ r, ψ r * ‖ip (a r) (b k)‖ ^ 2 = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have : ∑ k, μ k * (ψ r * ‖ip (a r) (b k)‖ ^ 2) = ψ r * ∑ k, μ k * ‖ip (a r) (b k)‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hz r, mul_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hswap hsum
  have h1 : ∑ k ∈ Finset.univ.erase i, μ k * ∑ r, ψ r * ‖ip (a r) (b k)‖ ^ 2
      ≤ ∑ k ∈ Finset.univ.erase i, μ k * (6 / 5) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hki := Finset.ne_of_mem_erase hk
    exact mul_le_mul_of_nonneg_left (hup _ (hbn k) (by rw [hb, ite_eq_right hki.symm])) (hone i k hki.symm hi)
  rw [← Finset.sum_mul] at h1
  nlinarith

end UniformPhaseLift
