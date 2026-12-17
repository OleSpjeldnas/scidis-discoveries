import C3ChoiTester.C3Transpose
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace C3

noncomputable section

/-! ### Tester Definitions & Published Theorem Hypotheses -/

def singleTrialAcceptProb {n : ℕ} (U : Matrix (Vec n) (Vec n) ℂ) : ℝ :=
  (1 + ((4 : ℝ) ^ n)⁻¹ * ∑ a : Vec n, ∑ b : Vec n, p3Norm8 (U * pauliOp a b * U.transpose)) / 2

def numTrials (L ε : ℝ) : ℕ :=
  Nat.ceil (256 * L * Real.log 3 / ε)

def totalForwardQueries (L ε : ℝ) : ℕ :=
  12 * numTrials L ε

def testerAcceptProb {n : ℕ} (L ε : ℝ) (U : Matrix (Vec n) (Vec n) ℂ) : ℝ :=
  (singleTrialAcceptProb U) ^ (numTrials L ε)

def GNWStabilityHyp (n : ℕ) : Prop :=
  ∀ W : QubitMat n, IsUnitary W →
    (0 ≤ p3Norm8 W ∧ p3Norm8 W ≤ 1) ∧
    (InC2 W → p3Norm8 W = 1) ∧
    (∀ C : QubitMat n, InC2 C → ‖hsInner C W‖ ^ 8 ≤ p3Norm8 W) ∧
    (∃ C : QubitMat n, InC2 C ∧ 1 - ‖hsInner C W‖ ^ 2 ≤ (4 : ℝ) * (1 - p3Norm8 W))

def BaoP4InverseHyp (n : ℕ) (L : ℝ) : Prop :=
  1 < L ∧ ∀ U : QubitMat n, IsUnitary U →
    ∃ V : QubitMat n, InC3 V ∧
      1 - ‖hsInner V U‖ ^ 2 ≤ L * (1 - (p4Norm16 U) ^ ((1 : ℝ) / 16))

/-! ### Cardinality & Sum Helpers -/

lemma card_vec_real (n : ℕ) : (Fintype.card (Vec n) : ℝ) = (2 : ℝ) ^ n := by
  simp [Vec, Fintype.card_pi, ZMod.card]

lemma card_vec_prod_real (n : ℕ) : (Fintype.card (Vec n × Vec n) : ℝ) = (4 : ℝ) ^ n := by
  rw [Fintype.card_prod, Nat.cast_mul, card_vec_real]
  rw [← mul_pow]
  norm_num

/-! ### Normalized Frobenius Distance & Hilbert-Schmidt Inner Product -/

def frobDistSq {n : ℕ} (A B : QubitMat n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ y : Vec n, ∑ z : Vec n, ‖A y z - B y z‖ ^ 2

def frobDist {n : ℕ} (A B : QubitMat n) : ℝ :=
  Real.sqrt (frobDistSq A B)

lemma frobDistSq_nonneg {n : ℕ} (A B : QubitMat n) : 0 ≤ frobDistSq A B := by
  unfold frobDistSq
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => ?_)
  positivity

lemma frobDist_sq {n : ℕ} (A B : QubitMat n) : frobDist A B ^ 2 = frobDistSq A B :=
  Real.sq_sqrt (frobDistSq_nonneg A B)

lemma norm_sub_sq_complex (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (star a * b).re := by
  have h1 : (‖a - b‖ ^ 2 : ℝ) = Complex.normSq (a - b) := (Complex.normSq_eq_norm_sq _).symm
  have h2 : (‖a‖ ^ 2 : ℝ) = Complex.normSq a := (Complex.normSq_eq_norm_sq _).symm
  have h3 : (‖b‖ ^ 2 : ℝ) = Complex.normSq b := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2, h3]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma sum_norm_sq_unitary {n : ℕ} {U : QubitMat n} (hU : IsUnitary U) :
    (∑ y : Vec n, ∑ z : Vec n, ‖U y z‖ ^ 2) = (2 : ℝ) ^ n := by
  have htr : Matrix.trace (U.conjTranspose * U) = ((2 : ℝ) ^ n : ℂ) := by
    rw [hU.2]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.one_apply_eq, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : (Fintype.card (Vec n) : ℂ) = ((2 : ℝ) ^ n : ℂ) := by
      exact_mod_cast card_vec_real n
    exact hcard
  have hre : (Matrix.trace (U.conjTranspose * U)).re = (2 : ℝ) ^ n := by
    rw [htr]
    norm_cast
  have htr_re : (Matrix.trace (U.conjTranspose * U)).re =
      ∑ y : Vec n, ∑ z : Vec n, ‖U y z‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    change (starRingEnd ℂ (U y z) * U y z).re = ‖U y z‖ ^ 2
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← htr_re, hre]

lemma hsInner_re_eq_sum {n : ℕ} (A B : QubitMat n) :
    (hsInner A B).re = ((2 : ℝ) ^ n)⁻¹ * ∑ y : Vec n, ∑ z : Vec n, (star (A y z) * B y z).re := by
  unfold hsInner
  have hinv : (((2 : ℝ) ^ n : ℂ)⁻¹) = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by push_cast; rfl
  rw [hinv, Complex.re_ofReal_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]

lemma frobDistSq_eq_two_sub_two_re_hsInner {n : ℕ} {A B : QubitMat n}
    (hA : IsUnitary A) (hB : IsUnitary B) :
    frobDistSq A B = 2 * (1 - (hsInner A B).re) := by
  unfold frobDistSq
  have hsum :
      (∑ y : Vec n, ∑ z : Vec n, ‖A y z - B y z‖ ^ 2) =
        (2 : ℝ) ^ n + (2 : ℝ) ^ n -
          2 * ∑ y : Vec n, ∑ z : Vec n, (star (A y z) * B y z).re := by
    simp_rw [norm_sub_sq_complex, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [sum_norm_sq_unitary hA, sum_norm_sq_unitary hB]
  rw [hsum, hsInner_re_eq_sum]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2ne]
  ring

lemma hsInner_smul_left {n : ℕ} (α : ℂ) (A B : QubitMat n) :
    hsInner (α • A) B = star α * hsInner A B := by
  unfold hsInner
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

lemma hsInner_smul_right {n : ℕ} (α : ℂ) (A B : QubitMat n) :
    hsInner A (α • B) = α * hsInner A B := by
  unfold hsInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

lemma hsInner_conj_symm {n : ℕ} (A B : QubitMat n) :
    hsInner B A = star (hsInner A B) := by
  unfold hsInner
  rw [star_mul, mul_comm]
  have hinv : star (((2 : ℝ) ^ n : ℂ)⁻¹) = ((2 : ℝ) ^ n : ℂ)⁻¹ := by
    have : (((2 : ℝ) ^ n : ℂ)⁻¹) = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by push_cast; rfl
    rw [this, Complex.star_def, Complex.conj_ofReal]
  rw [hinv]
  congr 1
  have htr : Matrix.trace (B.conjTranspose * A) =
      star (Matrix.trace (A.conjTranspose * B)) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact htr

lemma norm_hsInner_symm {n : ℕ} (A B : QubitMat n) :
    ‖hsInner B A‖ = ‖hsInner A B‖ := by
  rw [hsInner_conj_symm, norm_star]

lemma phase_align_exists {n : ℕ} (A B : QubitMat n) :
    ∃ α : ℂ, ‖α‖ = 1 ∧ hsInner (α • A) B = (‖hsInner A B‖ : ℂ) := by
  let z := hsInner A B
  by_cases hz : z = 0
  · refine ⟨1, by simp, ?_⟩
    rw [hsInner_smul_left, star_one, one_mul]
    change z = (‖z‖ : ℂ)
    rw [hz, norm_zero, Complex.ofReal_zero]
  · refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz)]
    · rw [hsInner_smul_left]
      change star (z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ)
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div]
      have hmul : starRingEnd ℂ z * z = ((‖z‖ : ℂ) ^ 2) := Complex.conj_mul' z
      rw [hmul, sq, mul_div_cancel_right₀]
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)

lemma norm_hsInner_le_one {n : ℕ} {A B : QubitMat n} (hA : IsUnitary A) (hB : IsUnitary B) :
    ‖hsInner A B‖ ≤ 1 := by
  obtain ⟨α, hα, halign⟩ := phase_align_exists A B
  have hnn : 0 ≤ frobDistSq (α • A) B := frobDistSq_nonneg _ _
  rw [frobDistSq_eq_two_sub_two_re_hsInner (hA.smul hα) hB, halign, Complex.ofReal_re] at hnn
  linarith

lemma frobDistSq_mul_left_unitary {n : ℕ} {U A B : QubitMat n}
    (hU : IsUnitary U) (hA : IsUnitary A) (hB : IsUnitary B) :
    frobDistSq (U * A) (U * B) = frobDistSq A B := by
  rw [frobDistSq_eq_two_sub_two_re_hsInner (hU.mul hA) (hU.mul hB),
    frobDistSq_eq_two_sub_two_re_hsInner hA hB]
  have hhs : hsInner (U * A) (U * B) = hsInner A B := by
    unfold hsInner
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose, hU.2,
      Matrix.one_mul]
  rw [hhs]

lemma frobDistSq_mul_right_unitary {n : ℕ} {U A B : QubitMat n}
    (hU : IsUnitary U) (hA : IsUnitary A) (hB : IsUnitary B) :
    frobDistSq (A * U) (B * U) = frobDistSq A B := by
  rw [frobDistSq_eq_two_sub_two_re_hsInner (hA.mul hU) (hB.mul hU),
    frobDistSq_eq_two_sub_two_re_hsInner hA hB]
  have hhs : hsInner (A * U) (B * U) = hsInner A B := by
    unfold hsInner
    congr 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_assoc B, hU.1, Matrix.mul_one]
  rw [hhs]

lemma frobDistSq_smul_unitary {n : ℕ} {α : ℂ} {A B : QubitMat n}
    (hα : ‖α‖ = 1) (hA : IsUnitary A) (hB : IsUnitary B) :
    frobDistSq (α • A) (α • B) = frobDistSq A B := by
  rw [frobDistSq_eq_two_sub_two_re_hsInner (hA.smul hα) (hB.smul hα),
    frobDistSq_eq_two_sub_two_re_hsInner hA hB]
  have hhs : hsInner (α • A) (α • B) = hsInner A B := by
    rw [hsInner_smul_left, hsInner_smul_right, ← mul_assoc, complex_star_mul_of_norm_one hα, one_mul]
  rw [hhs]

lemma frobDistSq_conjTranspose_unitary {n : ℕ} {A B : QubitMat n}
    (hA : IsUnitary A) (hB : IsUnitary B) :
    frobDistSq A.conjTranspose B.conjTranspose = frobDistSq A B := by
  rw [frobDistSq_eq_two_sub_two_re_hsInner hA.conjTranspose hB.conjTranspose,
    frobDistSq_eq_two_sub_two_re_hsInner hA hB]
  congr 2
  have h1 : hsInner A.conjTranspose B.conjTranspose = star (hsInner A B) := by
    rw [← hsInner_conj_symm]
    unfold hsInner
    congr 1
    rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rw [h1, Complex.star_def, Complex.conj_re]

lemma frobDist_triangle {n : ℕ} (A B C : QubitMat n) :
    frobDist A C ≤ frobDist A B + frobDist B C := by
  unfold frobDist
  have hAB : 0 ≤ frobDistSq A B := frobDistSq_nonneg A B
  have hBC : 0 ≤ frobDistSq B C := frobDistSq_nonneg B C
  have hsum_nn : 0 ≤ Real.sqrt (frobDistSq A B) + Real.sqrt (frobDistSq B C) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hsum_nn, ?_⟩
  let u : Vec n × Vec n → ℝ := fun p => ‖A p.1 p.2 - B p.1 p.2‖
  let v : Vec n × Vec n → ℝ := fun p => ‖B p.1 p.2 - C p.1 p.2‖
  have htri : ∀ p : Vec n × Vec n, ‖A p.1 p.2 - C p.1 p.2‖ ^ 2 ≤ (u p + v p) ^ 2 := by
    intro p
    have hle : ‖A p.1 p.2 - C p.1 p.2‖ ≤ u p + v p := by
      have hsub : A p.1 p.2 - C p.1 p.2 = (A p.1 p.2 - B p.1 p.2) + (B p.1 p.2 - C p.1 p.2) := by
        ring
      rw [hsub]
      exact norm_add_le _ _
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsum_AC :
      (∑ y : Vec n, ∑ z : Vec n, ‖A y z - C y z‖ ^ 2) =
        ∑ p : Vec n × Vec n, ‖A p.1 p.2 - C p.1 p.2‖ ^ 2 :=
    (Fintype.sum_prod_type (fun p : Vec n × Vec n => ‖A p.1 p.2 - C p.1 p.2‖ ^ 2)).symm
  have hsum_AB :
      (∑ y : Vec n, ∑ z : Vec n, ‖A y z - B y z‖ ^ 2) = ∑ p : Vec n × Vec n, u p ^ 2 :=
    (Fintype.sum_prod_type (fun p : Vec n × Vec n => u p ^ 2)).symm
  have hsum_BC :
      (∑ y : Vec n, ∑ z : Vec n, ‖B y z - C y z‖ ^ 2) = ∑ p : Vec n × Vec n, v p ^ 2 :=
    (Fintype.sum_prod_type (fun p : Vec n × Vec n => v p ^ 2)).symm
  have hcs :
      (∑ p : Vec n × Vec n, u p * v p) ≤
        Real.sqrt (∑ p : Vec n × Vec n, u p ^ 2) * Real.sqrt (∑ p : Vec n × Vec n, v p ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have hprod_nn : 0 ≤ (∑ p : Vec n × Vec n, u p ^ 2) * (∑ p : Vec n × Vec n, v p ^ 2) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  have hbound :
      (∑ p : Vec n × Vec n, ‖A p.1 p.2 - C p.1 p.2‖ ^ 2) ≤
        (Real.sqrt (∑ p : Vec n × Vec n, u p ^ 2) + Real.sqrt (∑ p : Vec n × Vec n, v p ^ 2)) ^ 2 := by
    calc
      (∑ p : Vec n × Vec n, ‖A p.1 p.2 - C p.1 p.2‖ ^ 2)
          ≤ ∑ p : Vec n × Vec n, (u p + v p) ^ 2 := Finset.sum_le_sum fun p _ => htri p
      _ = (∑ p : Vec n × Vec n, u p ^ 2) + 2 * (∑ p : Vec n × Vec n, u p * v p) +
            (∑ p : Vec n × Vec n, v p ^ 2) := by
            simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      _ ≤ (∑ p : Vec n × Vec n, u p ^ 2) +
            2 * (Real.sqrt (∑ p : Vec n × Vec n, u p ^ 2) *
              Real.sqrt (∑ p : Vec n × Vec n, v p ^ 2)) +
            (∑ p : Vec n × Vec n, v p ^ 2) := by linarith
      _ = (Real.sqrt (∑ p : Vec n × Vec n, u p ^ 2) +
            Real.sqrt (∑ p : Vec n × Vec n, v p ^ 2)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            ring
  have hscale : ((2 : ℝ) ^ n)⁻¹ ≥ 0 := by positivity
  calc
    frobDistSq A C = ((2 : ℝ) ^ n)⁻¹ * ∑ p : Vec n × Vec n, ‖A p.1 p.2 - C p.1 p.2‖ ^ 2 := by
      unfold frobDistSq; rw [hsum_AC]
    _ ≤ ((2 : ℝ) ^ n)⁻¹ *
          (Real.sqrt (∑ p : Vec n × Vec n, u p ^ 2) +
            Real.sqrt (∑ p : Vec n × Vec n, v p ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hbound hscale
    _ = (Real.sqrt (frobDistSq A B) + Real.sqrt (frobDistSq B C)) ^ 2 := by
          unfold frobDistSq
          rw [hsum_AB, hsum_BC, Real.sqrt_mul hscale, Real.sqrt_mul hscale, ← mul_add, mul_pow,
            Real.sq_sqrt hscale]

/-! ### Elementary Real Inequalities -/

lemma one_sub_pow_eight_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ^ 8 ≤ 8 * (1 - t) := by
  have hfact : 1 - t ^ 8 = (1 - t) * (1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5 + t ^ 6 + t ^ 7) := by
    ring
  rw [hfact]
  have h1 : t ^ 2 ≤ 1 := by nlinarith
  have h2 : t ^ 3 ≤ 1 := by nlinarith
  have h3 : t ^ 4 ≤ 1 := by nlinarith
  have h4 : t ^ 5 ≤ 1 := by nlinarith
  have h5 : t ^ 6 ≤ 1 := by nlinarith
  have h6 : t ^ 7 ≤ 1 := by nlinarith
  have hsum : 1 + t + t ^ 2 + t ^ 3 + t ^ 4 + t ^ 5 + t ^ 6 + t ^ 7 ≤ 8 := by linarith
  have h1mt : 0 ≤ 1 - t := by linarith
  nlinarith

lemma le_rpow_one_div_sixteen {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ≤ t ^ ((1 : ℝ) / 16) := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [Real.zero_rpow (by norm_num)]
  · conv_lhs => rw [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_ge htpos ht1 (by norm_num)

/-! ### Main Completeness and Soundness Theorem -/

theorem inverse_free_c3_tester_completeness_soundness
    {n : ℕ} (L ε : ℝ)
    (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hBS : BeigiShorThm11 n)
    (hGNW : GNWStabilityHyp n)
    (hBao : BaoP4InverseHyp n L) :
    totalForwardQueries L ε = 12 * Nat.ceil (256 * L * Real.log 3 / ε) ∧
    (∀ U : QubitMat n, InC3 U →
      testerAcceptProb L ε U = 1 ∧ (2 / 3 : ℝ) ≤ testerAcceptProb L ε U) ∧
    (∀ U : QubitMat n, IsUnitary U →
      (∀ V : QubitMat n, InC3 V → ε ≤ 1 - ‖hsInner V U‖) →
      (2 / 3 : ℝ) ≤ 1 - testerAcceptProb L ε U) := by
  have _ := hn
  have _ := hε1
  refine ⟨rfl, ?_, ?_⟩
  -- Part 1: Completeness
  · intro U hU
    have hC2_all := (c3_mul_transpose_in_c2 hBS hU).2
    have hsingle : singleTrialAcceptProb U = 1 := by
      unfold singleTrialAcceptProb
      have hterm : ∀ a b : Vec n, p3Norm8 (U * pauliOp a b * U.transpose) = 1 := fun a b =>
        (hGNW _ (hC2_all a b).1).2.1 (hC2_all a b)
      simp_rw [hterm]
      have hsum : (∑ _a : Vec n, ∑ _b : Vec n, (1 : ℝ)) = (4 : ℝ) ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_vec_real]
        rw [← mul_pow]
        norm_num
      rw [hsum, inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0))]
      norm_num
    have hacc : testerAcceptProb L ε U = 1 := by
      unfold testerAcceptProb
      rw [hsingle, one_pow]
    exact ⟨hacc, by rw [hacc]; norm_num⟩
  -- Part 2: Soundness
  · intro U hU hfar
    let W : Vec n × Vec n → QubitMat n := fun x => U * pauliOp x.1 x.2 * U.transpose
    have hW_unit : ∀ x : Vec n × Vec n, IsUnitary (W x) := fun x =>
      (hU.mul (pauliOp_isUnitary x.1 x.2)).mul hU.transpose
    let η : Vec n × Vec n → ℝ := fun x => 1 - p3Norm8 (W x)
    have hη_bounds : ∀ x : Vec n × Vec n, 0 ≤ η x ∧ η x ≤ 1 := fun x => by
      have hb := (hGNW (W x) (hW_unit x)).1
      exact ⟨by linarith, by linarith⟩
    -- Phase-aligned C2 approximation for each W x
    have hC_approx : ∀ x : Vec n × Vec n,
        ∃ C : QubitMat n, InC2 C ∧ frobDistSq (W x) C ≤ (8 : ℝ) * η x := by
      intro x
      obtain ⟨C₀, hC₀, hstab⟩ := (hGNW (W x) (hW_unit x)).2.2.2
      obtain ⟨α, hα, halign⟩ := phase_align_exists (W x) C₀
      refine ⟨star α • C₀, hC₀.smul (by simpa using hα), ?_⟩
      have hre : (hsInner (W x) (star α • C₀)).re = ‖hsInner C₀ (W x)‖ := by
        rw [hsInner_smul_right]
        have h1 : star α * hsInner (W x) C₀ = hsInner (α • W x) C₀ :=
          (hsInner_smul_left α (W x) C₀).symm
        rw [h1, halign, Complex.ofReal_re, norm_hsInner_symm]
      rw [frobDistSq_eq_two_sub_two_re_hsInner (hW_unit x) (hC₀.1.smul (by simpa using hα)), hre]
      have hle1 : ‖hsInner C₀ (W x)‖ ≤ 1 := norm_hsInner_le_one hC₀.1 (hW_unit x)
      have hnn : 0 ≤ ‖hsInner C₀ (W x)‖ := norm_nonneg _
      have hsq : 1 - ‖hsInner C₀ (W x)‖ ≤ 1 - ‖hsInner C₀ (W x)‖ ^ 2 := by nlinarith
      linarith
    -- Pointwise bound on 1 - p3Norm8 (U * P_y * Uᴴ) for each (x₀, y)
    have hpointwise : ∀ (x₀ y : Vec n × Vec n),
        1 - p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose) ≤
          (64 : ℝ) * (η (x₀.1 + y.1, x₀.2 + y.2) + η x₀) := by
      intro x₀ y
      let x₁ : Vec n × Vec n := (x₀.1 + y.1, x₀.2 + y.2)
      obtain ⟨C₀, hC₀, hdist₀⟩ := hC_approx x₀
      obtain ⟨C₁, hC₁, hdist₁⟩ := hC_approx x₁
      let Uy : QubitMat n := U * pauliOp y.1 y.2 * U.conjTranspose
      have hUy_unit : IsUnitary Uy := (hU.mul (pauliOp_isUnitary y.1 y.2)).mul hU.conjTranspose
      let ω : ℂ := pauliMulPhase x₁.1 x₁.2 x₀.1 x₀.2
      have hω_norm : ‖ω‖ = 1 := norm_pauliMulPhase _ _ _ _
      have hWW : W x₁ * (W x₀).conjTranspose = ω • Uy := by
        have hUt : U.transpose * U.transpose.conjTranspose = 1 := hU.transpose.1
        have hPmul : pauliOp x₁.1 x₁.2 * pauliOp x₀.1 x₀.2 = ω • pauliOp y.1 y.2 := by
          rw [pauliOp_mul]
          have ha : x₁.1 + x₀.1 = y.1 := by
            show (x₀.1 + y.1) + x₀.1 = y.1
            rw [add_comm x₀.1 y.1, vec_add_cancel_right]
          have hb : x₁.2 + x₀.2 = y.2 := by
            show (x₀.2 + y.2) + x₀.2 = y.2
            rw [add_comm x₀.2 y.2, vec_add_cancel_right]
          rw [ha, hb]
        calc
          W x₁ * (W x₀).conjTranspose
              = (U * pauliOp x₁.1 x₁.2 * U.transpose) *
                  (U.transpose.conjTranspose * (pauliOp x₀.1 x₀.2).conjTranspose *
                    U.conjTranspose) := by
                simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = U * pauliOp x₁.1 x₁.2 * (U.transpose * U.transpose.conjTranspose) *
                pauliOp x₀.1 x₀.2 * U.conjTranspose := by
                rw [pauliOp_conjTranspose]; simp only [Matrix.mul_assoc]
          _ = U * (pauliOp x₁.1 x₁.2 * pauliOp x₀.1 x₀.2) * U.conjTranspose := by
                rw [hUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * (ω • pauliOp y.1 y.2) * U.conjTranspose := by rw [hPmul]
          _ = ω • Uy := by simp only [Uy, Matrix.mul_smul, Matrix.smul_mul]
      let C' : QubitMat n := star ω • (C₁ * C₀.conjTranspose)
      have hC' : InC2 C' := (hC₁.mul hC₀.conjTranspose).smul (by simpa using hω_norm)
      have hωC' : ω • C' = C₁ * C₀.conjTranspose := by
        simp only [C', smul_smul, complex_mul_star_of_norm_one hω_norm, one_smul]
      have hfrob_le : frobDist Uy C' ≤ frobDist (W x₁) C₁ + frobDist (W x₀) C₀ := by
        have h1 : frobDist Uy C' = frobDist (W x₁ * (W x₀).conjTranspose) (C₁ * C₀.conjTranspose) := by
          unfold frobDist
          rw [← frobDistSq_smul_unitary hω_norm hUy_unit hC'.1, hWW, hωC']
        have h2 : frobDist (W x₁ * (W x₀).conjTranspose) (C₁ * (W x₀).conjTranspose) =
            frobDist (W x₁) C₁ := by
          unfold frobDist
          rw [frobDistSq_mul_right_unitary (hW_unit x₀).conjTranspose (hW_unit x₁) hC₁.1]
        have h3 : frobDist (C₁ * (W x₀).conjTranspose) (C₁ * C₀.conjTranspose) =
            frobDist (W x₀) C₀ := by
          unfold frobDist
          rw [frobDistSq_mul_left_unitary hC₁.1 (hW_unit x₀).conjTranspose hC₀.1.conjTranspose,
            frobDistSq_conjTranspose_unitary (hW_unit x₀) hC₀.1]
        calc
          frobDist Uy C' = frobDist (W x₁ * (W x₀).conjTranspose) (C₁ * C₀.conjTranspose) := h1
          _ ≤ frobDist (W x₁ * (W x₀).conjTranspose) (C₁ * (W x₀).conjTranspose) +
                frobDist (C₁ * (W x₀).conjTranspose) (C₁ * C₀.conjTranspose) :=
                frobDist_triangle _ _ _
          _ = frobDist (W x₁) C₁ + frobDist (W x₀) C₀ := by rw [h2, h3]
      have hsq_le : frobDistSq Uy C' ≤ 2 * (frobDistSq (W x₁) C₁ + frobDistSq (W x₀) C₀) := by
        have hnn : 0 ≤ frobDist Uy C' := Real.sqrt_nonneg _
        have h1 : frobDist Uy C' ^ 2 ≤ (frobDist (W x₁) C₁ + frobDist (W x₀) C₀) ^ 2 :=
          pow_le_pow_left₀ hnn hfrob_le 2
        have h2 : (frobDist (W x₁) C₁ + frobDist (W x₀) C₀) ^ 2 ≤
            2 * (frobDist (W x₁) C₁ ^ 2 + frobDist (W x₀) C₀ ^ 2) := by
          nlinarith [sq_nonneg (frobDist (W x₁) C₁ - frobDist (W x₀) C₀)]
        rw [frobDist_sq] at h1
        rw [frobDist_sq, frobDist_sq] at h2
        linarith
      have hre_le : (hsInner Uy C').re ≤ ‖hsInner C' Uy‖ := by
        rw [← norm_hsInner_symm C' Uy]
        exact Complex.re_le_norm _
      have hdist_Uy : 1 - ‖hsInner C' Uy‖ ≤ (8 : ℝ) * (η x₁ + η x₀) := by
        rw [frobDistSq_eq_two_sub_two_re_hsInner hUy_unit hC'.1] at hsq_le
        linarith
      have hgnw3 : ‖hsInner C' Uy‖ ^ 8 ≤ p3Norm8 Uy := (hGNW Uy hUy_unit).2.2.1 C' hC'
      have hbern : 1 - ‖hsInner C' Uy‖ ^ 8 ≤ 8 * (1 - ‖hsInner C' Uy‖) :=
        one_sub_pow_eight_le (norm_nonneg _) (norm_hsInner_le_one hC'.1 hUy_unit)
      linarith
    -- Define δ = 1 - singleTrialAcceptProb U and relate to ∑ η
    let δ : ℝ := 1 - singleTrialAcceptProb U
    have h4ne : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    have hη_avg : ((4 : ℝ) ^ n)⁻¹ * (∑ x : Vec n × Vec n, η x) = 2 * δ := by
      have hsum_one : (∑ x : Vec n × Vec n, (1 : ℝ)) = (4 : ℝ) ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact card_vec_prod_real n
      have hsum_p3 :
          (∑ x : Vec n × Vec n, p3Norm8 (W x)) =
            ∑ a : Vec n, ∑ b : Vec n, p3Norm8 (U * pauliOp a b * U.transpose) :=
        Fintype.sum_prod_type _
      have hsum_η : (∑ x : Vec n × Vec n, η x) =
          (4 : ℝ) ^ n - ∑ a : Vec n, ∑ b : Vec n, p3Norm8 (U * pauliOp a b * U.transpose) := by
        simp only [η, Finset.sum_sub_distrib, hsum_one, hsum_p3]
      dsimp only [δ, singleTrialAcceptProb]
      rw [hsum_η]
      field_simp [h4ne]
      ring
    -- Average pointwise bound over x₀ for each y
    have hper_y : ∀ y : Vec n × Vec n,
        1 - p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose) ≤ (256 : ℝ) * δ := by
      intro y
      let shift : Vec n × Vec n ≃ Vec n × Vec n :=
        (Equiv.addRight y.1).prodCongr (Equiv.addRight y.2)
      have hshift_sum :
          (∑ x₀ : Vec n × Vec n, η (x₀.1 + y.1, x₀.2 + y.2)) = ∑ x₀ : Vec n × Vec n, η x₀ :=
        Equiv.sum_comp shift η
      have hsum_le :
          (∑ _x₀ : Vec n × Vec n, (1 - p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose))) ≤
            (64 : ℝ) * (2 * ∑ x₀ : Vec n × Vec n, η x₀) := by
        calc
          (∑ _x₀ : Vec n × Vec n, (1 - p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose)))
              ≤ ∑ x₀ : Vec n × Vec n,
                  (64 : ℝ) * (η (x₀.1 + y.1, x₀.2 + y.2) + η x₀) :=
                Finset.sum_le_sum fun x₀ _ => hpointwise x₀ y
          _ = (64 : ℝ) *
                ((∑ x₀ : Vec n × Vec n, η (x₀.1 + y.1, x₀.2 + y.2)) +
                  ∑ x₀ : Vec n × Vec n, η x₀) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ = (64 : ℝ) * (2 * ∑ x₀ : Vec n × Vec n, η x₀) := by
                rw [hshift_sum]; ring
      have hlhs :
          (∑ _x₀ : Vec n × Vec n, (1 - p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose))) =
            (4 : ℝ) ^ n * (1 - p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_vec_prod_real]
      rw [hlhs] at hsum_le
      have hdiv := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h4pos.le)
      rw [inv_mul_cancel_left₀ h4ne] at hdiv
      have htmp : ((4 : ℝ) ^ n)⁻¹ * ((64 : ℝ) * (2 * ∑ x₀ : Vec n × Vec n, η x₀)) =
          (128 : ℝ) * (((4 : ℝ) ^ n)⁻¹ * ∑ x₀ : Vec n × Vec n, η x₀) := by ring
      rw [htmp, hη_avg] at hdiv
      linarith
    -- Bound 1 - p4Norm16 U ≤ 256 * δ
    have hp4_bound : 1 - p4Norm16 U ≤ (256 : ℝ) * δ := by
      unfold p4Norm16
      have hsum_one : (∑ _y : Vec n × Vec n, (1 : ℝ)) = (4 : ℝ) ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact card_vec_prod_real n
      have hsum_le :
          (∑ y : Vec n × Vec n, (1 - p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose))) ≤
            (4 : ℝ) ^ n * ((256 : ℝ) * δ) := by
        calc
          (∑ y : Vec n × Vec n, (1 - p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose)))
              ≤ ∑ _y : Vec n × Vec n, ((256 : ℝ) * δ) :=
                Finset.sum_le_sum fun y _ => hper_y y
          _ = (4 : ℝ) ^ n * ((256 : ℝ) * δ) := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_vec_prod_real]
      rw [Finset.sum_sub_distrib, hsum_one] at hsum_le
      have hdiv := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h4pos.le)
      rw [mul_sub, inv_mul_cancel₀ h4ne, inv_mul_cancel_left₀ h4ne] at hdiv
      exact hdiv
    -- Bounds 0 ≤ p4Norm16 U ≤ 1
    have hp4_bounds : 0 ≤ p4Norm16 U ∧ p4Norm16 U ≤ 1 := by
      unfold p4Norm16
      have h0 : ∀ y : Vec n × Vec n, 0 ≤ p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose) := fun y =>
        (hGNW _ ((hU.mul (pauliOp_isUnitary y.1 y.2)).mul hU.conjTranspose)).1.1
      have h1 : ∀ y : Vec n × Vec n, p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose) ≤ 1 := fun y =>
        (hGNW _ ((hU.mul (pauliOp_isUnitary y.1 y.2)).mul hU.conjTranspose)).1.2
      refine ⟨mul_nonneg (inv_nonneg.mpr h4pos.le) (Finset.sum_nonneg fun y _ => h0 y), ?_⟩
      have hsum : (∑ y : Vec n × Vec n, p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose)) ≤
          (4 : ℝ) ^ n := by
        calc
          (∑ y : Vec n × Vec n, p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose))
              ≤ ∑ _y : Vec n × Vec n, (1 : ℝ) := Finset.sum_le_sum fun y _ => h1 y
          _ = (4 : ℝ) ^ n := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                  card_vec_prod_real]
      calc
        ((4 : ℝ) ^ n)⁻¹ * ∑ y : Vec n × Vec n, p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose)
            ≤ ((4 : ℝ) ^ n)⁻¹ * (4 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr h4pos.le)
        _ = 1 := inv_mul_cancel₀ h4ne
    -- Apply BaoP4InverseHyp to lower-bound δ
    obtain ⟨hL1, hBaoU⟩ := hBao
    obtain ⟨V, hV_c3, hV_ineq⟩ := hBaoU U hU
    have hLpos : 0 < L := by linarith
    have hε_le : ε ≤ L * ((256 : ℝ) * δ) := by
      have h1 : ε ≤ 1 - ‖hsInner V U‖ := hfar V hV_c3
      have h2 : 1 - ‖hsInner V U‖ ≤ 1 - ‖hsInner V U‖ ^ 2 := by
        have hle1 : ‖hsInner V U‖ ≤ 1 := norm_hsInner_le_one hV_c3.1 hU
        have hnn : 0 ≤ ‖hsInner V U‖ := norm_nonneg _
        nlinarith
      have h3 : 1 - (p4Norm16 U) ^ ((1 : ℝ) / 16) ≤ 1 - p4Norm16 U := by
        linarith [le_rpow_one_div_sixteen hp4_bounds.1 hp4_bounds.2]
      have h4 : L * (1 - (p4Norm16 U) ^ ((1 : ℝ) / 16)) ≤ L * ((256 : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left (le_trans h3 hp4_bound) hLpos.le
      linarith
    have hδ_lb : ε / (256 * L) ≤ δ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 256 * L)]
      linarith
    -- Amplification over T = numTrials L ε
    have hsingle_nn : 0 ≤ singleTrialAcceptProb U := by
      unfold singleTrialAcceptProb
      have hsum_nn : 0 ≤ ∑ a : Vec n, ∑ b : Vec n, p3Norm8 (U * pauliOp a b * U.transpose) :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          (hGNW _ ((hU.mul (pauliOp_isUnitary a b)).mul hU.transpose)).1.1
      have hprod_nn : 0 ≤ ((4 : ℝ) ^ n)⁻¹ *
          ∑ a : Vec n, ∑ b : Vec n, p3Norm8 (U * pauliOp a b * U.transpose) :=
        mul_nonneg (by positivity) hsum_nn
      linarith
    have hsingle_eq : singleTrialAcceptProb U = 1 - δ := by dsimp only [δ]; ring
    have h1md_le_exp : 1 - δ ≤ Real.exp (-δ) := by
      linarith [Real.add_one_le_exp (-δ)]
    have hpow_le : testerAcceptProb L ε U ≤ Real.exp (-(δ * (numTrials L ε : ℝ))) := by
      unfold testerAcceptProb
      rw [hsingle_eq]
      calc
        (1 - δ) ^ (numTrials L ε)
            ≤ (Real.exp (-δ)) ^ (numTrials L ε) :=
              pow_le_pow_left₀ (by linarith) h1md_le_exp (numTrials L ε)
        _ = Real.exp ((numTrials L ε : ℝ) * (-δ)) := (Real.exp_nat_mul (-δ) (numTrials L ε)).symm
        _ = Real.exp (-(δ * (numTrials L ε : ℝ))) := by ring_nf
    have hT_ge : 256 * L * Real.log 3 / ε ≤ (numTrials L ε : ℝ) :=
      Nat.le_ceil _
    have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lb
    have hδT_ge : Real.log 3 ≤ δ * (numTrials L ε : ℝ) := by
      have hmul : (ε / (256 * L)) * (256 * L * Real.log 3 / ε) ≤
          δ * (numTrials L ε : ℝ) := by
        refine mul_le_mul hδ_lb hT_ge ?_ hδ_pos.le
        have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        positivity
      have hcancel : (ε / (256 * L)) * (256 * L * Real.log 3 / ε) = Real.log 3 := by
        field_simp [hε0.ne', hLpos.ne']
      linarith
    have hexp_le : Real.exp (-(δ * (numTrials L ε : ℝ))) ≤ 1 / 3 := by
      calc
        Real.exp (-(δ * (numTrials L ε : ℝ)))
            ≤ Real.exp (-Real.log 3) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log 3))⁻¹ := Real.exp_neg _
        _ = 1 / 3 := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
    linarith


/-! ### Six-copy Bell-difference-sampling acceptance formula -/

def sixthMoment {n : ℕ} (W : QubitMat n) : ℝ :=
  ((4 : ℝ) ^ n)⁻¹ *
    ∑ x : Vec n × Vec n, ∑ y : Vec n × Vec n,
      ‖hsInner (pauliOp y.1 y.2) (W * pauliOp x.1 x.2 * W.conjTranspose)‖ ^ 6

def sixCopySingleTrialAcceptProb {n : ℕ} (U : Matrix (Vec n) (Vec n) ℂ) : ℝ :=
  (1 + ((4 : ℝ) ^ n)⁻¹ * ∑ a : Vec n, ∑ b : Vec n, sixthMoment (U * pauliOp a b * U.transpose)) / 2

def sixCopyTesterAcceptProb {n : ℕ} (L ε : ℝ) (U : Matrix (Vec n) (Vec n) ℂ) : ℝ :=
  (sixCopySingleTrialAcceptProb U) ^ (numTrials L ε)

lemma sixthMoment_nonneg {n : ℕ} (W : QubitMat n) : 0 ≤ sixthMoment W := by
  unfold sixthMoment
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  positivity

lemma sixthMoment_le_p3Norm8 {n : ℕ} {W : QubitMat n} (hW : IsUnitary W) :
    sixthMoment W ≤ p3Norm8 W := by
  unfold sixthMoment p3Norm8
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  set t : ℝ := ‖hsInner (pauliOp y.1 y.2) (W * pauliOp x.1 x.2 * W.conjTranspose)‖
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht1 : t ≤ 1 :=
    norm_hsInner_le_one (pauliOp_isUnitary y.1 y.2)
      ((hW.mul (pauliOp_isUnitary x.1 x.2)).mul hW.conjTranspose)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht0 4
  have h6 : t ^ 6 = t ^ 4 * t ^ 2 := by ring
  rw [h6]
  nlinarith

lemma trace_pauliOp {n : ℕ} (a b : Vec n) :
    Matrix.trace (pauliOp a b) = if a = 0 ∧ b = 0 then ((2 : ℝ) ^ n : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, pauliOp_apply]
  by_cases ha : a = 0
  · subst ha
    have hsum : (∑ y : Vec n, if y = y + (0 : Vec n) then
        zmod2I (dotProduct (0 : Vec n) b) * zmod2Sign (dotProduct b y) else 0) =
        ∑ y : Vec n, zmod2Sign (dotProduct y b) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [zmod2I_zero, dotProduct_comm]
    rw [hsum, sum_zmod2Sign_dotProduct b]
    by_cases hb : b = 0 <;> simp [hb]
  · have hzero : ∀ y : Vec n, ¬(y = y + a) := by
      intro y hy
      have h0 : a = 0 := by
        calc
          a = y + (y + a) := (vec_add_cancel_left y a).symm
          _ = y + y := by rw [← hy]
          _ = 0 := vec_add_self y
      exact ha h0
    simp [ha, hzero]

lemma norm_hsInner_pauliOp {n : ℕ} (c d a b : Vec n) :
    ‖hsInner (pauliOp c d) (pauliOp a b)‖ = if (c, d) = (a, b) then 1 else 0 := by
  unfold hsInner
  rw [pauliOp_conjTranspose, pauliOp_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliOp]
  have h2ne : ((2 : ℝ) ^ n : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0))
  by_cases hcd : (c, d) = (a, b)
  · rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
    have hca : c + c = 0 := vec_add_self c
    have hdb : d + d = 0 := vec_add_self d
    simp only [hca, hdb, and_self, ↓reduceIte, mul_left_comm ((2 : ℝ) ^ n : ℂ)⁻¹,
      inv_mul_cancel₀ h2ne, mul_one, norm_pauliMulPhase]
  · have hne : ¬(c + a = 0 ∧ d + b = 0) := by
      rintro ⟨h1, h2⟩
      apply hcd
      refine Prod.ext ?_ ?_
      · calc
          c = (c + a) + a := (vec_add_cancel_right c a).symm
          _ = 0 + a := by rw [h1]
          _ = a := zero_add a
      · calc
          d = (d + b) + b := (vec_add_cancel_right d b).symm
          _ = 0 + b := by rw [h2]
          _ = b := zero_add b
    simp [hcd, hne]

lemma sixthMoment_eq_one_of_inC2 {n : ℕ} {W : QubitMat n} (hW : InC2 W) :
    sixthMoment W = 1 := by
  unfold sixthMoment
  have hinner : ∀ x : Vec n × Vec n,
      (∑ y : Vec n × Vec n,
        ‖hsInner (pauliOp y.1 y.2) (W * pauliOp x.1 x.2 * W.conjTranspose)‖ ^ 6) = 1 := by
    intro x
    obtain ⟨α, a', b', hα, hEq⟩ := hW.2 x.1 x.2
    have hterm : ∀ y : Vec n × Vec n,
        ‖hsInner (pauliOp y.1 y.2) (W * pauliOp x.1 x.2 * W.conjTranspose)‖ ^ 6 =
          if y = (a', b') then (1 : ℝ) else 0 := by
      intro y
      rw [hEq, hsInner_smul_right, norm_mul, hα, one_mul, norm_hsInner_pauliOp]
      by_cases hy : y = (a', b')
      · subst hy; simp
      · simp [hy]
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  have hsum : (∑ _x : Vec n × Vec n, (1 : ℝ)) = (4 : ℝ) ^ n := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_vec_prod_real]
  rw [hsum, inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0))]

theorem six_copy_circuit_completeness_soundness
    {n : ℕ} {L ε : ℝ} (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hBS : BeigiShorThm11 n)
    (hGNW : GNWStabilityHyp n)
    (hBao : BaoP4InverseHyp n L)
    (U : QubitMat n) (hU : IsUnitary U) :
    (InC3 U → sixCopyTesterAcceptProb L ε U = 1 ∧ sixCopyTesterAcceptProb L ε U ≥ 2 / 3) ∧
    (0 ≤ sixCopySingleTrialAcceptProb U ∧ sixCopySingleTrialAcceptProb U ≤ singleTrialAcceptProb U) ∧
    ((∀ V : QubitMat n, InC3 V → hsDist V U ≥ ε) → sixCopyTesterAcceptProb L ε U ≤ 1 / 3) ∧
    totalForwardQueries L ε = 12 * numTrials L ε := by
  have hbound :
      0 ≤ sixCopySingleTrialAcceptProb U ∧
      sixCopySingleTrialAcceptProb U ≤ singleTrialAcceptProb U := by
    constructor
    · unfold sixCopySingleTrialAcceptProb
      have hsum_nn : 0 ≤ ∑ a : Vec n, ∑ b : Vec n, sixthMoment (U * pauliOp a b * U.transpose) :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sixthMoment_nonneg _
      have hprod_nn : 0 ≤ ((4 : ℝ) ^ n)⁻¹ *
          ∑ a : Vec n, ∑ b : Vec n, sixthMoment (U * pauliOp a b * U.transpose) :=
        mul_nonneg (by positivity) hsum_nn
      linarith
    · unfold sixCopySingleTrialAcceptProb singleTrialAcceptProb
      have hsum_le :
          (∑ a : Vec n, ∑ b : Vec n, sixthMoment (U * pauliOp a b * U.transpose)) ≤
            ∑ a : Vec n, ∑ b : Vec n, p3Norm8 (U * pauliOp a b * U.transpose) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          sixthMoment_le_p3Norm8 ((hU.mul (pauliOp_isUnitary a b)).mul hU.transpose)
      have hmul_le :
          ((4 : ℝ) ^ n)⁻¹ *
              (∑ a : Vec n, ∑ b : Vec n, sixthMoment (U * pauliOp a b * U.transpose)) ≤
            ((4 : ℝ) ^ n)⁻¹ *
              (∑ a : Vec n, ∑ b : Vec n, p3Norm8 (U * pauliOp a b * U.transpose)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      linarith
  refine ⟨?_, hbound, ?_, rfl⟩
  · intro hC3
    have hC2_all := (c3_mul_transpose_in_c2 hBS hC3).2
    have hsingle : sixCopySingleTrialAcceptProb U = 1 := by
      unfold sixCopySingleTrialAcceptProb
      have hterm : ∀ a b : Vec n, sixthMoment (U * pauliOp a b * U.transpose) = 1 := fun a b =>
        sixthMoment_eq_one_of_inC2 (hC2_all a b)
      simp_rw [hterm]
      have hsum : (∑ _a : Vec n, ∑ _b : Vec n, (1 : ℝ)) = (4 : ℝ) ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_vec_real]
        rw [← mul_pow]
        norm_num
      rw [hsum, inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0))]
      norm_num
    have hacc : sixCopyTesterAcceptProb L ε U = 1 := by
      unfold sixCopyTesterAcceptProb
      rw [hsingle, one_pow]
    exact ⟨hacc, by rw [hacc]; norm_num⟩
  · intro hfar
    have hmain :=
      (inverse_free_c3_tester_completeness_soundness L ε hn hε0 hε1 hBS hGNW hBao).2.2 U hU
        (fun V hV => hfar V hV)
    have hpow : sixCopyTesterAcceptProb L ε U ≤ testerAcceptProb L ε U := by
      unfold sixCopyTesterAcceptProb testerAcceptProb
      exact pow_le_pow_left₀ hbound.1 hbound.2 (numTrials L ε)
    linarith

end

end C3

export C3 (sublemma_4b sublemma_4a clifford_mul_transpose_pauli c3_mul_transpose_in_c2
  inverse_free_c3_tester_completeness_soundness six_copy_circuit_completeness_soundness)
