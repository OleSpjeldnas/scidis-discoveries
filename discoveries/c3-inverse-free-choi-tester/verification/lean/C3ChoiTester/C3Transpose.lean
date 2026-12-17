import C3ChoiTester.C3AffineAlgebra

namespace C3

/-! ### Elementary complex unit-modulus helpers -/

lemma complex_mul_star_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  change z * starRingEnd ℂ z = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

lemma complex_star_mul_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]
  exact complex_mul_star_of_norm_one hz

lemma zmod2I_mul_star_zmod2I (x y : ZMod 2) :
    zmod2I x * star (zmod2I y) = star (zmod2I (x + y)) * zmod2Sign ((x + y) * x) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
  simp [zmod2I, zmod2Sign, zmod2_one_add_one]

lemma zmod2Sign_injective : Function.Injective zmod2Sign := by
  intro x y h
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
  simp only [zmod2Sign_zero, zmod2Sign_one] at h
  · rfl
  · norm_num at h
  · norm_num at h
  · rfl

/-! ### Unitary matrix helpers -/

lemma IsUnitary.one {n : ℕ} : IsUnitary (1 : QubitMat n) := by
  simp [IsUnitary]

lemma IsUnitary.conjTranspose {n : ℕ} {U : QubitMat n} (hU : IsUnitary U) :
    IsUnitary U.conjTranspose := by
  refine ⟨?_, ?_⟩
  · simpa [Matrix.conjTranspose_conjTranspose] using hU.2
  · simpa [Matrix.conjTranspose_conjTranspose] using hU.1

lemma IsUnitary.transpose {n : ℕ} {U : QubitMat n} (hU : IsUnitary U) :
    IsUnitary U.transpose := by
  have hct : U.transpose.conjTranspose = U.conjTranspose.transpose := by
    ext y z
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  refine ⟨?_, ?_⟩
  · rw [hct, ← Matrix.transpose_mul, hU.2, Matrix.transpose_one]
  · rw [hct, ← Matrix.transpose_mul, hU.1, Matrix.transpose_one]

lemma IsUnitary.mul {n : ℕ} {U V : QubitMat n} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U * V) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV.1, Matrix.one_mul,
      hU.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose, hU.2,
      Matrix.one_mul, hV.2]

lemma IsUnitary.smul {n : ℕ} {α : ℂ} {U : QubitMat n} (hα : ‖α‖ = 1) (hU : IsUnitary U) :
    IsUnitary (α • U) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      complex_mul_star_of_norm_one hα, one_smul, hU.1]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      complex_star_mul_of_norm_one hα, one_smul, hU.2]

/-! ### Pauli operator algebra and basis expansion -/

lemma pauliOp_apply {n : ℕ} (a b y z : Vec n) :
    pauliOp a b y z =
      if z = y + a then zmod2I (dotProduct a b) * zmod2Sign (dotProduct b z) else 0 := by
  simp only [pauliOp, Matrix.smul_apply, Matrix.mul_apply, pauliX, pauliZ, Matrix.diagonal_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (y + a)]
  · simp only [↓reduceIte, one_mul]
    by_cases hz : z = y + a
    · subst hz; simp
    · have hne : y + a ≠ z := Ne.symm hz
      simp [hz, hne]
  · intro x _ hx
    simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma pauliOp_conjTranspose {n : ℕ} (a b : Vec n) :
    (pauliOp a b).conjTranspose = pauliOp a b := by
  ext y z
  rw [Matrix.conjTranspose_apply, pauliOp_apply, pauliOp_apply]
  have hiff : y = z + a ↔ z = y + a := by
    constructor
    · intro h; rw [h, vec_add_cancel_right]
    · intro h; rw [h, vec_add_cancel_right]
  by_cases hz : z = y + a
  · have hy : y = z + a := hiff.mpr hz
    rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hz), star_mul,
      star_zmod2Sign]
    rw [hy, dotProduct_add, zmod2Sign_add, dotProduct_comm b a]
    calc
      zmod2Sign (dotProduct b z) * zmod2Sign (dotProduct a b) * star (zmod2I (dotProduct a b))
          = (star (zmod2I (dotProduct a b)) * zmod2Sign (dotProduct a b)) *
            zmod2Sign (dotProduct b z) := by ring
      _ = zmod2I (dotProduct a b) * zmod2Sign (dotProduct b z) := by
            rw [star_zmod2I_mul_zmod2Sign]
  · have hy : y ≠ z + a := fun h => hz (hiff.mp h)
    simp only [hz, hy, ↓reduceIte, star_zero]

lemma pauliOp_transpose {n : ℕ} (a b : Vec n) :
    (pauliOp a b).transpose = zmod2Sign (dotProduct a b) • pauliOp a b := by
  ext y z
  rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, pauliOp_apply, pauliOp_apply]
  have hiff : y = z + a ↔ z = y + a := by
    constructor
    · intro h; rw [h, vec_add_cancel_right]
    · intro h; rw [h, vec_add_cancel_right]
  by_cases hz : z = y + a
  · have hy : y = z + a := hiff.mpr hz
    rw [ite_eq_left_of_eq_true _ _ (eq_true hy), ite_eq_left_of_eq_true _ _ (eq_true hz)]
    rw [hy, dotProduct_add, zmod2Sign_add, dotProduct_comm b a]
    ring
  · have hy : y ≠ z + a := fun h => hz (hiff.mp h)
    simp only [hz, hy, ↓reduceIte, mul_zero]

def pauliMulPhase {n : ℕ} (a₁ b₁ a₂ b₂ : Vec n) : ℂ :=
  zmod2I (dotProduct a₁ b₁) * zmod2I (dotProduct a₂ b₂) *
    zmod2Sign (dotProduct b₁ a₂) * star (zmod2I (dotProduct (a₁ + a₂) (b₁ + b₂)))

lemma norm_pauliMulPhase {n : ℕ} (a₁ b₁ a₂ b₂ : Vec n) :
    ‖pauliMulPhase a₁ b₁ a₂ b₂‖ = 1 := by
  simp only [pauliMulPhase, norm_mul, norm_star, norm_zmod2I, norm_zmod2Sign, mul_one]

lemma pauliOp_mul {n : ℕ} (a₁ b₁ a₂ b₂ : Vec n) :
    pauliOp a₁ b₁ * pauliOp a₂ b₂ =
      pauliMulPhase a₁ b₁ a₂ b₂ • pauliOp (a₁ + a₂) (b₁ + b₂) := by
  ext y z
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliOp_apply]
  rw [Finset.sum_eq_single (y + a₁)]
  · rw [pauliOp_apply, pauliOp_apply]
    simp only [↓reduceIte]
    have hiff : z = y + a₁ + a₂ ↔ z = y + (a₁ + a₂) := by rw [add_assoc]
    by_cases hz : z = y + (a₁ + a₂)
    · have hz' : z = y + a₁ + a₂ := hiff.mpr hz
      rw [ite_eq_left_of_eq_true _ _ (eq_true hz'), ite_eq_left_of_eq_true _ _ (eq_true hz)]
      have hya : y + a₁ = z + a₂ := by rw [hz', vec_add_cancel_right]
      rw [hya, dotProduct_add, zmod2Sign_add, add_dotProduct b₁ b₂ z, zmod2Sign_add]
      dsimp only [pauliMulPhase]
      have hst : star (zmod2I (dotProduct (a₁ + a₂) (b₁ + b₂))) *
          zmod2I (dotProduct (a₁ + a₂) (b₁ + b₂)) = 1 :=
        complex_star_mul_of_norm_one (norm_zmod2I _)
      calc
        zmod2I (dotProduct a₁ b₁) * (zmod2Sign (dotProduct b₁ z) * zmod2Sign (dotProduct b₁ a₂)) *
            (zmod2I (dotProduct a₂ b₂) * zmod2Sign (dotProduct b₂ z))
            = (zmod2I (dotProduct a₁ b₁) * zmod2I (dotProduct a₂ b₂) *
                zmod2Sign (dotProduct b₁ a₂)) *
              (zmod2Sign (dotProduct b₁ z) * zmod2Sign (dotProduct b₂ z)) * 1 := by ring
        _ = (zmod2I (dotProduct a₁ b₁) * zmod2I (dotProduct a₂ b₂) *
                zmod2Sign (dotProduct b₁ a₂)) *
              (zmod2Sign (dotProduct b₁ z) * zmod2Sign (dotProduct b₂ z)) *
              (star (zmod2I (dotProduct (a₁ + a₂) (b₁ + b₂))) *
                zmod2I (dotProduct (a₁ + a₂) (b₁ + b₂))) := by rw [hst]
        _ = zmod2I (dotProduct a₁ b₁) * zmod2I (dotProduct a₂ b₂) *
              zmod2Sign (dotProduct b₁ a₂) *
              star (zmod2I (dotProduct (a₁ + a₂) (b₁ + b₂))) *
              (zmod2I (dotProduct (a₁ + a₂) (b₁ + b₂)) *
                (zmod2Sign (dotProduct b₁ z) * zmod2Sign (dotProduct b₂ z))) := by ring
    · have hz' : z ≠ y + a₁ + a₂ := fun h => hz (hiff.mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz'), ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero,
        mul_zero]
  · intro u _ hu
    rw [pauliOp_apply]
    simp [hu]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma pauliOp_mul_self {n : ℕ} (a b : Vec n) :
    pauliOp a b * pauliOp a b = 1 := by
  rw [pauliOp_mul]
  ext y z
  rw [Matrix.smul_apply, smul_eq_mul, pauliOp_apply, Matrix.one_apply]
  simp only [pauliMulPhase, vec_add_self, dotProduct_zero, zmod2I_zero, star_one,
    mul_one, add_zero, dotProduct_comm b a]
  rw [zmod2I_sq, zmod2Sign_mul_self, one_mul]
  by_cases h : y = z
  · subst h; simp [zmod2Sign_zero]
  · have h' : z ≠ y := Ne.symm h
    simp [h, h']

lemma pauliOp_isUnitary {n : ℕ} (a b : Vec n) : IsUnitary (pauliOp a b) := by
  refine ⟨?_, ?_⟩ <;> rw [pauliOp_conjTranspose, pauliOp_mul_self]

lemma pauliOp_comm {n : ℕ} (a₁ b₁ a₂ b₂ : Vec n) :
    pauliOp a₁ b₁ * pauliOp a₂ b₂ =
      zmod2Sign (dotProduct a₁ b₂ + dotProduct b₁ a₂) • (pauliOp a₂ b₂ * pauliOp a₁ b₁) := by
  rw [pauliOp_mul, pauliOp_mul, smul_smul,
    show a₂ + a₁ = a₁ + a₂ from add_comm a₂ a₁,
    show b₂ + b₁ = b₁ + b₂ from add_comm b₂ b₁]
  congr 1
  dsimp only [pauliMulPhase]
  rw [show a₂ + a₁ = a₁ + a₂ from add_comm a₂ a₁, show b₂ + b₁ = b₁ + b₂ from add_comm b₂ b₁]
  rw [zmod2Sign_add, dotProduct_comm a₁ b₂]
  have h1 : zmod2Sign (dotProduct b₂ a₁) * zmod2Sign (dotProduct b₂ a₁) = 1 :=
    zmod2Sign_mul_self _
  calc
    zmod2I (dotProduct a₁ b₁) * zmod2I (dotProduct a₂ b₂) *
        zmod2Sign (dotProduct b₁ a₂) * star (zmod2I (dotProduct (a₁ + a₂) (b₁ + b₂)))
        = zmod2I (dotProduct a₁ b₁) * zmod2I (dotProduct a₂ b₂) *
            zmod2Sign (dotProduct b₁ a₂) * star (zmod2I (dotProduct (a₁ + a₂) (b₁ + b₂))) *
            (zmod2Sign (dotProduct b₂ a₁) * zmod2Sign (dotProduct b₂ a₁)) := by rw [h1, mul_one]
    _ = zmod2Sign (dotProduct b₂ a₁) * zmod2Sign (dotProduct b₁ a₂) *
          (zmod2I (dotProduct a₂ b₂) * zmod2I (dotProduct a₁ b₁) *
            zmod2Sign (dotProduct b₂ a₁) * star (zmod2I (dotProduct (a₁ + a₂) (b₁ + b₂)))) := by
          ring

lemma sum_zmod2Sign_dotProduct {n : ℕ} (w : Vec n) :
    (∑ b : Vec n, zmod2Sign (dotProduct b w)) =
      if w = 0 then ((2 : ℝ) ^ n : ℂ) else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp only [↓reduceIte, dotProduct_zero, zmod2Sign_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const, nsmul_eq_mul, mul_one]
    norm_cast
  · simp only [hw, ↓reduceIte]
    have hex : ∃ i : Fin n, w i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hwi : w i = 1 := (zmod2_ne_zero_iff (w i)).mp hi
    let e : Vec n := Pi.single i 1
    have hew : dotProduct e w = 1 := by
      rw [dotProduct_single_left, hwi]
    let S : ℂ := ∑ b : Vec n, zmod2Sign (dotProduct b w)
    have hS : S = -S := by
      have hbij : (∑ b : Vec n, zmod2Sign (dotProduct b w)) =
          ∑ b : Vec n, zmod2Sign (dotProduct (b + e) w) :=
        (Equiv.sum_comp (Equiv.addRight e) (fun b => zmod2Sign (dotProduct b w))).symm
      calc
        S = ∑ b : Vec n, zmod2Sign (dotProduct (b + e) w) := hbij
        _ = ∑ b : Vec n, (-zmod2Sign (dotProduct b w)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [add_dotProduct, hew, zmod2Sign_add, zmod2Sign_one, mul_neg, mul_one]
        _ = -S := by rw [Finset.sum_neg_distrib]
    have h2 : S + S = 0 := by linear_combination hS
    have h2' : (2 : ℂ) * S = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)

lemma pauli_basis_expansion {n : ℕ} (M : QubitMat n) :
    M = ∑ a : Vec n, ∑ b : Vec n, hsInner (pauliOp a b) M • pauliOp a b := by
  ext y z
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (y + z)]
  · have ha : z = y + (y + z) := (vec_add_cancel_left y z).symm
    have hinner : ∀ b : Vec n,
        hsInner (pauliOp (y + z) b) M * pauliOp (y + z) b y z =
          ((2 : ℝ) ^ n : ℂ)⁻¹ *
            ∑ u : Vec n, M (u + (y + z)) u * zmod2Sign (dotProduct b (u + z)) := by
      intro b
      unfold hsInner
      rw [pauliOp_conjTranspose]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have hterm : ∀ u : Vec n,
          (∑ v : Vec n, pauliOp (y + z) b u v * M v u) =
            zmod2I (dotProduct (y + z) b) * zmod2Sign (dotProduct b (u + (y + z))) *
              M (u + (y + z)) u := by
        intro u
        rw [Finset.sum_eq_single (u + (y + z))]
        · rw [pauliOp_apply]; simp
        · intro v _ hv; rw [pauliOp_apply]; simp [hv]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hterm]
      rw [pauliOp_apply, ite_eq_left_of_eq_true _ _ (eq_true ha)]
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [dotProduct_add b u (y + z), zmod2Sign_add, dotProduct_add b u z, zmod2Sign_add]
      have hI : zmod2I (dotProduct (y + z) b) * zmod2I (dotProduct (y + z) b) =
          zmod2Sign (dotProduct b (y + z)) := by
        rw [zmod2I_sq, dotProduct_comm]
      have hS : zmod2Sign (dotProduct b (y + z)) * zmod2Sign (dotProduct b (y + z)) = 1 :=
        zmod2Sign_mul_self _
      calc
        ((2 : ℝ) ^ n : ℂ)⁻¹ *
            (zmod2I (dotProduct (y + z) b) *
              (zmod2Sign (dotProduct b u) * zmod2Sign (dotProduct b (y + z))) *
              M (u + (y + z)) u *
              (zmod2I (dotProduct (y + z) b) * zmod2Sign (dotProduct b z)))
            = ((2 : ℝ) ^ n : ℂ)⁻¹ *
              (M (u + (y + z)) u *
                (zmod2Sign (dotProduct b u) * zmod2Sign (dotProduct b z)) *
                ((zmod2I (dotProduct (y + z) b) * zmod2I (dotProduct (y + z) b)) *
                  zmod2Sign (dotProduct b (y + z)))) := by ring
        _ = ((2 : ℝ) ^ n : ℂ)⁻¹ *
              (M (u + (y + z)) u *
                (zmod2Sign (dotProduct b u) * zmod2Sign (dotProduct b z))) := by
              rw [hI, hS, mul_one]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap :
        (∑ u : Vec n, ∑ b : Vec n, M (u + (y + z)) u * zmod2Sign (dotProduct b (u + z))) =
          M y z * ((2 : ℝ) ^ n : ℂ) := by
      simp_rw [← Finset.mul_sum, sum_zmod2Sign_dotProduct]
      rw [Finset.sum_eq_single z]
      · simp [vec_add_self, add_comm y z, vec_add_cancel_left]
      · intro u _ hu
        have hne : u + z ≠ 0 := by
          intro h
          apply hu
          exact (vec_eq_iff_add_eq_zero u z).mpr h
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hswap]
    have h2ne : ((2 : ℝ) ^ n : ℂ) ≠ 0 := by
      exact_mod_cast (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0))
    field_simp [h2ne]
  · intro a _ hne
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [pauliOp_apply]
    have hnot : z ≠ y + a := by
      intro h
      apply hne
      rw [h, vec_add_cancel_left]
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma inC1_of_conj_pauli_sign {n : ℕ} {W : QubitMat n}
    (hW : IsUnitary W)
    (hconj : ∀ a b : Vec n, ∃ s : ℂ, s ^ 2 = 1 ∧
      W * pauliOp a b * W.conjTranspose = s • pauliOp a b) :
    InC1 W := by
  let c : Vec n → Vec n → ℂ := fun x y => hsInner (pauliOp x y) W
  have hrel : ∀ (a b x y : Vec n) (s : ℂ),
      W * pauliOp a b * W.conjTranspose = s • pauliOp a b →
      s ^ 2 = 1 →
      zmod2Sign (dotProduct a y + dotProduct b x) * c x y = s * c x y := by
    intro a b x y s hEq hs2
    have hcommW : pauliOp a b * W * pauliOp a b = s • W := by
      have h1 : W * pauliOp a b = s • (pauliOp a b * W) := by
        calc
          W * pauliOp a b = (W * pauliOp a b * W.conjTranspose) * W := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hW.2, Matrix.mul_one]
          _ = (s • pauliOp a b) * W := by rw [hEq]
          _ = s • (pauliOp a b * W) := Matrix.smul_mul _ _ _
      calc
        pauliOp a b * W * pauliOp a b = pauliOp a b * (W * pauliOp a b) := by rw [Matrix.mul_assoc]
        _ = pauliOp a b * (s • (pauliOp a b * W)) := by rw [h1]
        _ = s • ((pauliOp a b * pauliOp a b) * W) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
        _ = s • W := by rw [pauliOp_mul_self, Matrix.one_mul]
    have htr1 : hsInner (pauliOp x y) (pauliOp a b * W * pauliOp a b) = s * c x y := by
      rw [hcommW]
      simp only [c, hsInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      ring
    have htr2 : hsInner (pauliOp x y) (pauliOp a b * W * pauliOp a b) =
        zmod2Sign (dotProduct a y + dotProduct b x) * c x y := by
      simp only [c, hsInner, pauliOp_conjTranspose]
      have hcyc : Matrix.trace (pauliOp x y * (pauliOp a b * W * pauliOp a b)) =
          Matrix.trace ((pauliOp a b * pauliOp x y * pauliOp a b) * W) := by
        rw [← Matrix.mul_assoc (pauliOp x y), Matrix.trace_mul_comm, Matrix.mul_assoc,
          Matrix.mul_assoc]
      rw [hcyc]
      have hP : pauliOp a b * pauliOp x y * pauliOp a b =
          zmod2Sign (dotProduct a y + dotProduct b x) • pauliOp x y := by
        rw [pauliOp_comm a b x y, Matrix.smul_mul, Matrix.mul_assoc, pauliOp_mul_self,
          Matrix.mul_one]
      rw [hP, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [← htr2, htr1]
  have huniq : ∀ x₁ y₁ x₂ y₂ : Vec n, c x₁ y₁ ≠ 0 → c x₂ y₂ ≠ 0 → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ h1 h2
    have hsymp : ∀ a b : Vec n,
        dotProduct a y₁ + dotProduct b x₁ = dotProduct a y₂ + dotProduct b x₂ := by
      intro a b
      obtain ⟨s, hs2, hsEq⟩ := hconj a b
      have hL := hrel a b x₁ y₁ s hsEq hs2
      have hR := hrel a b x₂ y₂ s hsEq hs2
      have hs1 : zmod2Sign (dotProduct a y₁ + dotProduct b x₁) = s := mul_right_cancel₀ h1 hL
      have hs2' : zmod2Sign (dotProduct a y₂ + dotProduct b x₂) = s := mul_right_cancel₀ h2 hR
      exact zmod2Sign_injective (hs1.trans hs2'.symm)
    refine ⟨vec_eq_of_dotProduct_eq fun b => ?_, vec_eq_of_dotProduct_eq fun a => ?_⟩
    · have h := hsymp 0 b
      simpa [zero_dotProduct, dotProduct_comm] using h
    · have h := hsymp a 0
      simpa [zero_dotProduct, dotProduct_comm] using h
  have hex : ∃ x₀ y₀ : Vec n, c x₀ y₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hW0 : W = 0 := by
      rw [pauli_basis_expansion W]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      change c x y • pauliOp x y = 0
      rw [hall x y, zero_smul]
    have h10 : (1 : QubitMat n) 0 0 = (0 : QubitMat n) 0 0 := by
      have := hW.1
      rw [hW0, Matrix.zero_mul] at this
      exact congrFun (congrFun this.symm 0) 0
    simp at h10
  obtain ⟨x₀, y₀, hc₀⟩ := hex
  have hWeq : W = c x₀ y₀ • pauliOp x₀ y₀ := by
    rw [pauli_basis_expansion W]
    rw [Finset.sum_eq_single x₀]
    · rw [Finset.sum_eq_single y₀]
      · intro y _ hy
        have hcy : c x₀ y = 0 := by
          by_contra hne
          exact hy (huniq x₀ y x₀ y₀ hne hc₀).2
        change c x₀ y • pauliOp x₀ y = 0
        rw [hcy, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      have hcx : c x y = 0 := by
        by_contra hne
        exact hx (huniq x y x₀ y₀ hne hc₀).1
      change c x y • pauliOp x y = 0
      rw [hcx, zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hnorm : ‖c x₀ y₀‖ = 1 := by
    have h1 := hW.1
    rw [hWeq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pauliOp_conjTranspose, pauliOp_mul_self] at h1
    have h00 := congrFun (congrFun h1 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    have hnsq : (‖c x₀ y₀‖ : ℝ) ^ 2 = 1 := by
      have hc : c x₀ y₀ * starRingEnd ℂ (c x₀ y₀) = 1 := h00
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hc
      exact_mod_cast hc
    nlinarith [norm_nonneg (c x₀ y₀)]
  exact ⟨c x₀ y₀, x₀, y₀, hnorm, hWeq⟩

/-! ### Group properties of `InC1`, `InC2`, `InD2`, and `InC3` -/

lemma InC1.smul {n : ℕ} {α : ℂ} {P : QubitMat n} (hα : ‖α‖ = 1) (hP : InC1 P) :
    InC1 (α • P) := by
  rcases hP with ⟨β, a, b, hβ, rfl⟩
  refine ⟨α * β, a, b, by rw [norm_mul, hα, hβ, mul_one], ?_⟩
  rw [smul_smul]

lemma InC1.toInC2 {n : ℕ} {P : QubitMat n} (hP : InC1 P) : InC2 P := by
  rcases hP with ⟨α, a, b, hα, rfl⟩
  refine ⟨(pauliOp_isUnitary a b).smul hα, fun x y => ?_⟩
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    complex_star_mul_of_norm_one hα, one_smul, pauliOp_conjTranspose]
  rw [pauliOp_comm a b x y, Matrix.smul_mul, Matrix.mul_assoc, pauliOp_mul_self, Matrix.mul_one]
  exact ⟨zmod2Sign (dotProduct a y + dotProduct b x), x, y, norm_zmod2Sign _, rfl⟩

lemma InC2.smul {n : ℕ} {α : ℂ} {C : QubitMat n} (hα : ‖α‖ = 1) (hC : InC2 C) :
    InC2 (α • C) := by
  refine ⟨hC.1.smul hα, fun a b => ?_⟩
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    complex_star_mul_of_norm_one hα, one_smul]
  exact hC.2 a b

lemma InC2.mul {n : ℕ} {C₁ C₂ : QubitMat n} (h₁ : InC2 C₁) (h₂ : InC2 C₂) :
    InC2 (C₁ * C₂) := by
  refine ⟨h₁.1.mul h₂.1, fun a b => ?_⟩
  rcases h₂.2 a b with ⟨α, a', b', hα, hEq⟩
  have hassoc : (C₁ * C₂) * pauliOp a b * (C₁ * C₂).conjTranspose =
      C₁ * (C₂ * pauliOp a b * C₂.conjTranspose) * C₁.conjTranspose := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hassoc, hEq, Matrix.mul_smul, Matrix.smul_mul]
  exact (h₁.2 a' b').smul hα

lemma InC2.conjTranspose {n : ℕ} {C : QubitMat n} (hC : InC2 C) :
    InC2 C.conjTranspose := by
  refine ⟨hC.1.conjTranspose, fun a b => ?_⟩
  have hW : IsUnitary (C.conjTranspose * pauliOp a b * C) :=
    (hC.1.conjTranspose.mul (pauliOp_isUnitary a b)).mul hC.1
  rw [Matrix.conjTranspose_conjTranspose]
  apply inC1_of_conj_pauli_sign hW
  intro x y
  rcases hC.2 x y with ⟨α, x', y', hα, hEq⟩
  refine ⟨zmod2Sign (dotProduct a y' + dotProduct b x'), by rw [sq, zmod2Sign_mul_self], ?_⟩
  have hct : (C.conjTranspose * pauliOp a b * C).conjTranspose =
      C.conjTranspose * pauliOp a b * C := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      pauliOp_conjTranspose, Matrix.mul_assoc]
  rw [hct]
  calc
    C.conjTranspose * pauliOp a b * C * pauliOp x y * (C.conjTranspose * pauliOp a b * C)
        = C.conjTranspose * (pauliOp a b * (C * pauliOp x y * C.conjTranspose) * pauliOp a b) * C := by
          simp only [Matrix.mul_assoc]
    _ = C.conjTranspose * (pauliOp a b * (α • pauliOp x' y') * pauliOp a b) * C := by rw [hEq]
    _ = C.conjTranspose *
          (zmod2Sign (dotProduct a y' + dotProduct b x') • (α • pauliOp x' y')) * C := by
          rw [Matrix.mul_smul, Matrix.smul_mul, pauliOp_comm a b x' y', Matrix.smul_mul,
            Matrix.mul_assoc (pauliOp x' y'), pauliOp_mul_self, Matrix.mul_one, smul_comm]
    _ = zmod2Sign (dotProduct a y' + dotProduct b x') •
          (C.conjTranspose * (C * pauliOp x y * C.conjTranspose) * C) := by
          rw [← hEq, Matrix.mul_smul, Matrix.smul_mul]
    _ = zmod2Sign (dotProduct a y' + dotProduct b x') • pauliOp x y := by
          have hcancel : C.conjTranspose * (C * pauliOp x y * C.conjTranspose) * C =
              pauliOp x y := by
            calc
              C.conjTranspose * (C * pauliOp x y * C.conjTranspose) * C
                  = (C.conjTranspose * C) * pauliOp x y * (C.conjTranspose * C) := by
                    simp only [Matrix.mul_assoc]
              _ = pauliOp x y := by rw [hC.1.2, Matrix.one_mul, Matrix.mul_one]
          rw [hcancel]

lemma InC3.mul_inC2_left_right {n : ℕ} {A U B : QubitMat n}
    (hA : InC2 A) (hU : InC3 U) (hB : InC2 B) : InC3 (A * U * B) := by
  refine ⟨(hA.1.mul hU.1).mul hB.1, fun a b => ?_⟩
  rcases hB.2 a b with ⟨α, a', b', hα, hEq⟩
  have hassoc : (A * U * B) * pauliOp a b * (A * U * B).conjTranspose =
      A * (U * (B * pauliOp a b * B.conjTranspose) * U.conjTranspose) * A.conjTranspose := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hassoc, hEq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact ((hA.mul (hU.2 a' b')).mul hA.conjTranspose).smul hα

lemma diagonal_conjTranspose {n : ℕ} (f : Vec n → ℂ) :
    (Matrix.diagonal f).conjTranspose = Matrix.diagonal (fun y => star (f y)) := by
  ext y z
  by_cases h : y = z
  · subst h; simp [Matrix.conjTranspose_apply]
  · have h' : z ≠ y := Ne.symm h
    simp [Matrix.conjTranspose_apply, h, h']

lemma InD2.toInC2 {n : ℕ} {D : QubitMat n} (hD : InD2 D) : InC2 D := by
  rcases hD with ⟨α, p, s, hα, ⟨vp, cp, hp⟩, ⟨Q, ℓ, cs, hQ, hs⟩, rfl⟩
  let f : Vec n → ℂ := fun y => α * zmod2I (p y) * zmod2Sign (s y)
  have hf_norm : ∀ y, ‖f y‖ = 1 := fun y => by
    simp only [f, norm_mul, hα, norm_zmod2I, norm_zmod2Sign, mul_one]
  have hunit : IsUnitary (Matrix.diagonal f) := by
    refine ⟨?_, ?_⟩
    · rw [diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext y z
      rw [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : y = z
      · subst h
        simp only [↓reduceIte, complex_mul_star_of_norm_one (hf_norm y)]
      · simp [h]
    · rw [diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext y z
      rw [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : y = z
      · subst h
        simp only [↓reduceIte, complex_star_mul_of_norm_one (hf_norm y)]
      · simp [h]
  refine ⟨hunit, fun a b => ?_⟩
  let γ : ZMod 2 := dotProduct vp a
  let b' : Vec n := Q.mulVec a + γ • vp
  let c' : ZMod 2 := quadForm Q a + dotProduct ℓ a + γ * cp
  let β : ℂ := star (zmod2I γ) * zmod2Sign c' * zmod2Sign (dotProduct b' a) *
    zmod2I (dotProduct a b) * star (zmod2I (dotProduct a (b + b')))
  have hβ_norm : ‖β‖ = 1 := by
    simp only [β, norm_mul, norm_star, norm_zmod2I, norm_zmod2Sign, mul_one]
  refine ⟨β, a, b + b', hβ_norm, ?_⟩
  change Matrix.diagonal f * pauliOp a b * (Matrix.diagonal f).conjTranspose = β • pauliOp a (b + b')
  ext y z
  rw [diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul, pauliOp_apply, pauliOp_apply]
  by_cases hz : z = y + a
  · simp only [hz, ↓reduceIte]
    have hp_diff : p y + p (y + a) = γ := by
      rw [hp y, hp (y + a), dotProduct_add]
      have hring : (dotProduct vp y + cp) + (dotProduct vp y + dotProduct vp a + cp) =
          dotProduct vp a + (dotProduct vp y + dotProduct vp y) + (cp + cp) := by ring
      rw [hring, zmod2_add_self, zmod2_add_self, add_zero, add_zero]
    have hs_diff : s y + s (y + a) + γ * p y = dotProduct b' y + c' := by
      rw [hs y, hs (y + a), quadForm_add hQ y a, dotProduct_add, hp y]
      have hdot : dotProduct y (Q.mulVec a) = dotProduct (Q.mulVec a) y := dotProduct_comm _ _
      rw [hdot]
      have hbp : dotProduct b' y = dotProduct (Q.mulVec a) y + γ * dotProduct vp y := by
        simp only [b', add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [hbp]
      dsimp only [c']
      have hring :
          (quadForm Q y + dotProduct ℓ y + cs) +
            (quadForm Q y + quadForm Q a + dotProduct (Q.mulVec a) y +
              (dotProduct ℓ y + dotProduct ℓ a) + cs) +
            γ * (dotProduct vp y + cp) =
          (dotProduct (Q.mulVec a) y + γ * dotProduct vp y) +
            (quadForm Q a + dotProduct ℓ a + γ * cp) +
            (quadForm Q y + quadForm Q y) + (dotProduct ℓ y + dotProduct ℓ y) + (cs + cs) := by
        ring
      rw [hring, zmod2_add_self, zmod2_add_self, zmod2_add_self, add_zero, add_zero, add_zero]
    have hf_prod : f y * star (f (y + a)) =
        star (zmod2I γ) * zmod2Sign c' * zmod2Sign (dotProduct b' y) := by
      dsimp only [f]
      rw [star_mul, star_mul, star_zmod2Sign]
      calc
        α * zmod2I (p y) * zmod2Sign (s y) *
            (zmod2Sign (s (y + a)) * (star (zmod2I (p (y + a))) * star α))
            = (α * star α) * (zmod2I (p y) * star (zmod2I (p (y + a)))) *
              (zmod2Sign (s y) * zmod2Sign (s (y + a))) := by ring
        _ = 1 * (star (zmod2I (p y + p (y + a))) * zmod2Sign ((p y + p (y + a)) * p y)) *
              zmod2Sign (s y + s (y + a)) := by
              rw [complex_mul_star_of_norm_one hα, zmod2I_mul_star_zmod2I, zmod2Sign_add]
        _ = star (zmod2I γ) *
              (zmod2Sign (s y + s (y + a)) * zmod2Sign (γ * p y)) := by
              rw [hp_diff]; ring
        _ = star (zmod2I γ) * zmod2Sign (s y + s (y + a) + γ * p y) := by
              rw [← zmod2Sign_add]
        _ = star (zmod2I γ) * zmod2Sign (dotProduct b' y + c') := by rw [hs_diff]
        _ = star (zmod2I γ) * zmod2Sign c' * zmod2Sign (dotProduct b' y) := by
              rw [zmod2Sign_add]; ring
    have hby : dotProduct b' y = dotProduct b' (y + a) + dotProduct b' a := by
      rw [dotProduct_add, zmod2_add_cancel_right]
    have hbb' : dotProduct (b + b') (y + a) =
        dotProduct b (y + a) + dotProduct b' (y + a) := add_dotProduct _ _ _
    have hIcancel : star (zmod2I (dotProduct a (b + b'))) *
        zmod2I (dotProduct a (b + b')) = 1 :=
      complex_star_mul_of_norm_one (norm_zmod2I _)
    calc
      f y * (zmod2I (dotProduct a b) * zmod2Sign (dotProduct b (y + a))) * star (f (y + a))
          = (f y * star (f (y + a))) *
            (zmod2I (dotProduct a b) * zmod2Sign (dotProduct b (y + a))) := by ring
      _ = (star (zmod2I γ) * zmod2Sign c' * zmod2Sign (dotProduct b' y)) *
            (zmod2I (dotProduct a b) * zmod2Sign (dotProduct b (y + a))) := by rw [hf_prod]
      _ = (star (zmod2I γ) * zmod2Sign c' *
            (zmod2Sign (dotProduct b' (y + a)) * zmod2Sign (dotProduct b' a))) *
            (zmod2I (dotProduct a b) * zmod2Sign (dotProduct b (y + a))) *
            (star (zmod2I (dotProduct a (b + b'))) * zmod2I (dotProduct a (b + b'))) := by
            rw [hby, zmod2Sign_add (dotProduct b' (y + a)) (dotProduct b' a), hIcancel, mul_one]
      _ = β * (zmod2I (dotProduct a (b + b')) * zmod2Sign (dotProduct (b + b') (y + a))) := by
            rw [hbb', zmod2Sign_add (dotProduct b (y + a)) (dotProduct b' (y + a))]
            dsimp only [β]
            ring
  · simp [hz]

/-! ### Clifford Transpose-Product Lemma (`clifford_mul_transpose_pauli`) -/

theorem clifford_mul_transpose_pauli {n : ℕ} (C : QubitMat n) (hC : InC2 C) :
    InC1 (C * C.transpose) := by
  have hW : IsUnitary (C * C.transpose) := hC.1.mul hC.1.transpose
  apply inC1_of_conj_pauli_sign hW
  intro a b
  have hCct : InC2 C.conjTranspose := hC.conjTranspose
  rcases hCct.2 a b with ⟨α, a', b', hα, hEq⟩
  rw [Matrix.conjTranspose_conjTranspose] at hEq
  refine ⟨zmod2Sign (dotProduct a b) * zmod2Sign (dotProduct a' b'), ?_, ?_⟩
  · calc
      (zmod2Sign (dotProduct a b) * zmod2Sign (dotProduct a' b')) ^ 2
          = (zmod2Sign (dotProduct a b) * zmod2Sign (dotProduct a b)) *
            (zmod2Sign (dotProduct a' b') * zmod2Sign (dotProduct a' b')) := by ring
      _ = 1 := by rw [zmod2Sign_mul_self, zmod2Sign_mul_self, mul_one]
  · have hct : C.transpose.conjTranspose = C.conjTranspose.transpose := by
      ext y z; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hmid : C.transpose * pauliOp a b * C.transpose.conjTranspose =
        (C.conjTranspose * (pauliOp a b).transpose * C).transpose := by
      rw [hct, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    have hmid2 : (C.conjTranspose * (pauliOp a b).transpose * C).transpose =
        (zmod2Sign (dotProduct a b) * zmod2Sign (dotProduct a' b')) •
          (C.conjTranspose * pauliOp a b * C) := by
      rw [pauliOp_transpose, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, hEq,
        Matrix.transpose_smul, pauliOp_transpose, smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    calc
      (C * C.transpose) * pauliOp a b * (C * C.transpose).conjTranspose
          = C * (C.transpose * pauliOp a b * C.transpose.conjTranspose) * C.conjTranspose := by
            rw [Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
      _ = C * ((zmod2Sign (dotProduct a b) * zmod2Sign (dotProduct a' b')) •
            (C.conjTranspose * pauliOp a b * C)) * C.conjTranspose := by rw [hmid, hmid2]
      _ = (zmod2Sign (dotProduct a b) * zmod2Sign (dotProduct a' b')) •
            ((C * C.conjTranspose) * pauliOp a b * (C * C.conjTranspose)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
      _ = (zmod2Sign (dotProduct a b) * zmod2Sign (dotProduct a' b')) • pauliOp a b := by
            rw [hC.1.1, Matrix.one_mul, Matrix.mul_one]

/-! ### Beigi–Shor Theorem 1.1 hypothesis and transpose theorem (`c3_mul_transpose_in_c2`) -/

def BeigiShorThm11 (n : ℕ) : Prop :=
  ∀ U : QubitMat n, InC3 U →
    ∃ (C₁ C₂ : QubitMat n) (d : Vec n → ℂ) (π : Equiv.Perm (Vec n)),
      InC2 C₁ ∧ InC2 C₂ ∧ (∀ y, ‖d y‖ = 1) ∧
      U = C₁ * (Matrix.diagonal d * permMatrix π) * C₂

lemma permMatrix_mul_transpose {n : ℕ} (π : Equiv.Perm (Vec n)) :
    permMatrix π * (permMatrix π).transpose = 1 := by
  ext y z
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (π.symm y)]
  · simp only [permMatrix, Matrix.transpose_apply, Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases h : y = z
    · subst h; simp
    · have hne : z ≠ y := Ne.symm h
      simp [h, hne]
  · intro u _ hu
    simp only [permMatrix]
    have hne : y ≠ π u := by
      intro hy; apply hu
      rw [hy, Equiv.symm_apply_apply]
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem c3_mul_transpose_in_c2 {n : ℕ} (hBS : BeigiShorThm11 n) {U : QubitMat n} (hU : InC3 U) :
    InC2 (U * U.transpose) ∧ ∀ a b : Vec n, InC2 (U * pauliOp a b * U.transpose) := by
  obtain ⟨C₁, C₂, d, π, hC₁, hC₂, hd, hUeq⟩ := hBS U hU
  obtain ⟨V, hVdef, hUeq'⟩ : ∃ V : QubitMat n,
      V = Matrix.diagonal d * permMatrix π ∧ U = C₁ * V * C₂ := ⟨_, rfl, hUeq⟩
  have hVeq : V = C₁.conjTranspose * U * C₂.conjTranspose := by
    rw [hUeq']
    calc
      V = (1 * V) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (C₁.conjTranspose * C₁) * V * (C₂ * C₂.conjTranspose) := by rw [hC₁.1.2, hC₂.1.1]
      _ = C₁.conjTranspose * (C₁ * V * C₂) * C₂.conjTranspose := by simp only [Matrix.mul_assoc]
  have hV_c3 : InC3 V := by
    rw [hVeq]
    exact hU.mul_inC2_left_right hC₁.conjTranspose hC₂.conjTranspose
  have hD2 : InD2 (Matrix.diagonal (fun y => d y * d y)) := by
    apply monomial_c3_diagonal_square_in_d2 d π hd
    rwa [← hVdef]
  have hVVt : V * V.transpose = Matrix.diagonal (fun y => d y * d y) := by
    rw [hVdef, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc
      Matrix.diagonal d * permMatrix π * ((permMatrix π).transpose * Matrix.diagonal d)
          = Matrix.diagonal d * (permMatrix π * (permMatrix π).transpose) * Matrix.diagonal d := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d * Matrix.diagonal d := by
            rw [permMatrix_mul_transpose, Matrix.mul_one]
      _ = Matrix.diagonal (fun y => d y * d y) := by
            rw [Matrix.diagonal_mul_diagonal]
  have hVVt_c2 : InC2 (V * V.transpose) := by
    rw [hVVt]
    exact hD2.toInC2
  have hC₁t_c2 : InC2 (C₁ * C₁.transpose) := (clifford_mul_transpose_pauli C₁ hC₁).toInC2
  obtain ⟨α, a₀, b₀, hα, hC₂t⟩ := clifford_mul_transpose_pauli C₂ hC₂
  have hUUt : U * U.transpose =
      α • (C₁ * (V * pauliOp a₀ b₀ * V.conjTranspose) * (V * V.transpose) *
        C₁.conjTranspose * (C₁ * C₁.transpose)) := by
    rw [hUeq', Matrix.transpose_mul, Matrix.transpose_mul]
    calc
      C₁ * V * C₂ * (C₂.transpose * (V.transpose * C₁.transpose))
          = C₁ * V * (C₂ * C₂.transpose) * V.transpose * C₁.transpose := by
            simp only [Matrix.mul_assoc]
      _ = C₁ * V * (α • pauliOp a₀ b₀) * V.transpose * C₁.transpose := by rw [hC₂t]
      _ = α • (C₁ * (V * pauliOp a₀ b₀ * (V.conjTranspose * V)) * V.transpose *
            ((C₁.conjTranspose * C₁) * C₁.transpose)) := by
            rw [hV_c3.1.2, hC₁.1.2, Matrix.mul_one, Matrix.one_mul]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = α • (C₁ * (V * pauliOp a₀ b₀ * V.conjTranspose) * (V * V.transpose) *
            C₁.conjTranspose * (C₁ * C₁.transpose)) := by
            simp only [Matrix.mul_assoc]
  have hUUt_c2 : InC2 (U * U.transpose) := by
    rw [hUUt]
    exact ((((hC₁.mul (hV_c3.2 a₀ b₀)).mul hVVt_c2).mul hC₁.conjTranspose).mul hC₁t_c2).smul hα
  refine ⟨hUUt_c2, fun a b => ?_⟩
  have hsplit : U * pauliOp a b * U.transpose =
      (U * pauliOp a b * U.conjTranspose) * (U * U.transpose) := by
    calc
      U * pauliOp a b * U.transpose
          = U * pauliOp a b * 1 * U.transpose := by rw [Matrix.mul_one]
      _ = U * pauliOp a b * (U.conjTranspose * U) * U.transpose := by rw [hU.1.2]
      _ = (U * pauliOp a b * U.conjTranspose) * (U * U.transpose) := by
            simp only [Matrix.mul_assoc]
  rw [hsplit]
  exact (hU.2 a b).mul hUUt_c2

end C3
