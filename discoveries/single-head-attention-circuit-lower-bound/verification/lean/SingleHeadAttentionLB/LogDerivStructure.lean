import SingleHeadAttentionLB.AnalyticField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Step 3: Differential Algebra & Elementary Log-Derivative Structure Theorem

Proves:
1. Unique extension of derivations to algebraic extensions in characteristic 0 (`algExtDeriv`).
2. Trace-Norm logarithmic derivative identity: `Tr(D v / v) = D (N v) / (N v)`.
3. The No-Poles Lemma for finite extensions `F / L(T)` (`L` algebraically closed, char 0).
4. The Elementary Log-Derivative Structure Theorem for towers of algebraically closed
   subfields of `AlgebraicClosure (Mω d)`.
-/

open scoped BigOperators Polynomial
open Polynomial

namespace SingleHeadAttentionLB

section DerivHelpers

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

lemma deriv_div_eq (D : Derivation R K K) {a b : K} (hb : b ≠ 0) :
    D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  have h1 : D ((a / b) * b) = D a := by rw [div_mul_cancel₀ a hb]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h2 : D (a / b) * b = D a - (a / b) * D b := by
    linear_combination h1
  field_simp [hb] at h2 ⊢
  linear_combination h2

lemma deriv_inv_eq (D : Derivation R K K) {b : K} (hb : b ≠ 0) :
    D b⁻¹ = -D b / b ^ 2 := by
  simpa [one_div, map_one] using deriv_div_eq D (a := 1) hb

lemma logDeriv_mul (D : Derivation R K K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a * b) / (a * b) = D a / a + D b / b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp [ha, hb]
  ring

lemma logDeriv_div (D : Derivation R K K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a / b) / (a / b) = D a / a - D b / b := by
  rw [deriv_div_eq D hb]
  field_simp [ha, hb]

lemma logDeriv_inv (D : Derivation R K K) {a : K} (ha : a ≠ 0) :
    D a⁻¹ / a⁻¹ = -(D a / a) := by
  rw [deriv_inv_eq D ha]
  field_simp [ha]

lemma logDeriv_pow (D : Derivation R K K) {a : K} (ha : a ≠ 0) (n : ℕ) :
    D (a ^ n) / a ^ n = (n : K) * (D a / a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, logDeriv_mul D (pow_ne_zero n ha) ha, ih]
    push_cast; ring

lemma logDeriv_zpow (D : Derivation R K K) {a : K} (ha : a ≠ 0) (n : ℤ) :
    D (a ^ n) / a ^ n = (n : K) * (D a / a) := by
  cases n with
  | ofNat n => simpa using logDeriv_pow D ha n
  | negSucc n =>
    rw [zpow_negSucc, logDeriv_inv D (pow_ne_zero _ ha), logDeriv_pow D ha]
    push_cast; ring

lemma logDeriv_prod {ι : Type*} (D : Derivation R K K) (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [logDeriv_mul D hfa (Finset.prod_ne_zero_iff.mpr hfs), ih hfs]

/-- Apply a derivation `D : Derivation R K K` coefficientwise to a polynomial `p : K[X]`. -/
noncomputable def polyMapDeriv (D : Derivation R K K) (p : K[X]) : K[X] :=
  ∑ i ∈ p.support, Polynomial.monomial i (D (p.coeff i))

lemma coeff_polyMapDeriv (D : Derivation R K K) (p : K[X]) (n : ℕ) :
    (polyMapDeriv D p).coeff n = D (p.coeff n) := by
  classical
  rw [polyMapDeriv, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [hbn]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · have h0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [h0, map_zero]
    · intro b hb
      have : b ≠ n := fun h => hn (h ▸ hb)
      simp [this]

lemma polyMapDeriv_add (D : Derivation R K K) (p q : K[X]) :
    polyMapDeriv D (p + q) = polyMapDeriv D p + polyMapDeriv D q := by
  ext n; simp [coeff_polyMapDeriv, map_add]

lemma polyMapDeriv_C (D : Derivation R K K) (c : K) :
    polyMapDeriv D (C c) = C (D c) := by
  ext n; cases n <;> simp [coeff_polyMapDeriv]

lemma polyMapDeriv_X (D : Derivation R K K) :
    polyMapDeriv D (X : K[X]) = 0 := by
  ext n; rcases n with _ | _ | n <;> simp [coeff_polyMapDeriv, Polynomial.coeff_X]

lemma polyMapDeriv_monomial (D : Derivation R K K) (n : ℕ) (c : K) :
    polyMapDeriv D (monomial n c) = monomial n (D c) := by
  ext k
  by_cases h : n = k <;> simp [coeff_polyMapDeriv, Polynomial.coeff_monomial, h]

lemma polyMapDeriv_mul (D : Derivation R K K) (p q : K[X]) :
    polyMapDeriv D (p * q) = polyMapDeriv D p * q + p * polyMapDeriv D q := by
  ext n
  simp only [coeff_polyMapDeriv, coeff_add, coeff_mul, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma polyMapDeriv_smul (D : Derivation R K K) (r : R) (p : K[X]) :
    polyMapDeriv D (r • p) = r • polyMapDeriv D p := by
  ext n; simp [coeff_polyMapDeriv]

lemma natDegree_polyMapDeriv_lt_of_monic (D : Derivation R K K) {p : K[X]}
    (hp : p.Monic) (hpos : 0 < p.natDegree) :
    (polyMapDeriv D p).natDegree < p.natDegree := by
  by_cases h0 : polyMapDeriv D p = 0
  · rw [h0, natDegree_zero]; exact hpos
  · refine (natDegree_lt_iff_degree_lt h0).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_polyMapDeriv]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [hp.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt hlt, map_zero]

/-- Chain rule for `aeval x p` under any derivation `D' : Derivation R E E` extending `D`. -/
lemma deriv_aeval_eq {E : Type*} [Field E] [Algebra R E] [Algebra K E] [IsScalarTower R K E]
    (D : Derivation R K K) (D' : Derivation R E E)
    (hext : ∀ a : K, D' (algebraMap K E a) = algebraMap K E (D a))
    (x : E) (p : K[X]) :
    D' (aeval x p) = aeval x (polyMapDeriv D p) + aeval x p.derivative * D' x := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, polyMapDeriv_add, ihp, ihq]
    ring
  | monomial n c =>
    rw [aeval_monomial, polyMapDeriv_monomial, aeval_monomial, derivative_monomial,
      aeval_monomial, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hext,
      Derivation.leibniz_pow, smul_eq_mul]
    cases n with
    | zero => simp
    | succ n =>
      push_cast
      ring

end DerivHelpers

/-! ## Section 1: Unique Extension of Derivations to Algebraic Extensions (char 0) -/

section AlgExtDeriv

variable {R K E : Type*} [CommRing R] [Field K] [Field E] [CharZero K]
  [Algebra R K] [Algebra R E] [Algebra K E] [IsScalarTower R K E]

lemma aeval_minpoly_derivative_ne_zero {x : E} (hx : IsIntegral K x) :
    aeval x (minpoly K x).derivative ≠ 0 := by
  have hsep : (minpoly K x).Separable := (minpoly.irreducible hx).separable
  intro h0
  have hdvd : minpoly K x ∣ (minpoly K x).derivative := minpoly.dvd K x h0
  have hdeg_pos : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hx
  have hderiv_ne : (minpoly K x).derivative ≠ 0 := by
    intro hd
    obtain ⟨a, b, hab⟩ := hsep
    rw [hd, mul_zero, add_zero] at hab
    exact (minpoly.irreducible hx).not_isUnit ⟨⟨minpoly K x, a, mul_comm a (minpoly K x) ▸ hab, hab⟩, rfl⟩
  have hle := Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
  have hlt := Polynomial.natDegree_derivative_lt hdeg_pos.ne'
  omega

/-- Formula for the unique extension of `D : Derivation R K K` to an algebraic element `x : E`. -/
noncomputable def algExtDerivFun (D : Derivation R K K) (x : E) : E :=
  -(aeval x (polyMapDeriv D (minpoly K x))) / aeval x (minpoly K x).derivative

lemma deriv_eq_algExtDerivFun (D : Derivation R K K) (D' : Derivation R E E)
    (hext : ∀ a : K, D' (algebraMap K E a) = algebraMap K E (D a))
    {x : E} (hx : IsIntegral K x) :
    D' x = algExtDerivFun D x := by
  have h0 : D' (aeval x (minpoly K x)) = 0 := by rw [minpoly.aeval, map_zero]
  rw [deriv_aeval_eq D D' hext x (minpoly K x)] at h0
  have hne : aeval x (minpoly K x).derivative ≠ 0 := aeval_minpoly_derivative_ne_zero hx
  unfold algExtDerivFun
  rw [eq_div_iff hne]
  linear_combination h0

/-- For a single algebraic element `α : E`, construct the derivation on `K⟮α⟯` extending `D`. -/
private lemma exists_deriv_on_adjoin_simple (D : Derivation R K K) (α : E) (hα : IsIntegral K α) :
    ∃ D' : Derivation R (IntermediateField.adjoin K {α}) (IntermediateField.adjoin K {α}),
      ∀ a : K, D' (algebraMap K _ a) = algebraMap K _ (D a) := by
  let M := IntermediateField.adjoin K {α}
  let αM : M := ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩
  have hmin : minpoly K αM = minpoly K α := by
    have hinj : Function.Injective (M.val) := Subtype.val_injective
    exact (minpoly.algHom_eq (M.val) hinj αM).symm
  have hne_d : aeval αM (minpoly K α).derivative ≠ 0 := by
    intro h0
    apply aeval_minpoly_derivative_ne_zero hα
    have := congrArg M.val h0
    rw [← aeval_algHom_apply, map_zero] at this
    exact this
  let δ : M := -(aeval αM (polyMapDeriv D (minpoly K α))) / aeval αM (minpoly K α).derivative
  -- Define F : K[X] → M by p ↦ aeval αM (polyMapDeriv D p) + aeval αM p.derivative * δ
  let F : K[X] → M := fun p => aeval αM (polyMapDeriv D p) + aeval αM p.derivative * δ
  have hF_zero : ∀ p : K[X], aeval αM p = 0 → F p = 0 := by
    intro p hp
    have hp' : aeval α p = 0 := by
      have := congrArg M.val hp
      rw [← aeval_algHom_apply, map_zero] at this
      exact this
    obtain ⟨q, rfl⟩ := minpoly.dvd K α hp'
    have hmin_zero : aeval αM (minpoly K α) = 0 := by
      apply Subtype.ext
      change M.val (aeval αM (minpoly K α)) = 0
      rw [← aeval_algHom_apply]
      exact minpoly.aeval K α
    simp only [F, polyMapDeriv_mul, derivative_mul, map_add, map_mul, hmin_zero, zero_mul,
      add_zero]
    have hδ : aeval αM (polyMapDeriv D (minpoly K α)) + aeval αM (minpoly K α).derivative * δ = 0 := by
      simp only [δ]; field_simp [hne_d]; ring
    linear_combination aeval αM q * hδ
  -- Every element of M = K⟮α⟯ is of the form aeval αM p for some p : K[X]
  have hsurj : ∀ z : M, ∃ p : K[X], aeval αM p = z := by
    intro z
    have hz : z.1 ∈ Algebra.adjoin K ({α} : Set E) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα.isAlgebraic]
      exact z.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨p, hp⟩ := hz
    refine ⟨p, Subtype.ext ?_⟩
    change M.val (aeval αM p) = z.1
    rw [← aeval_algHom_apply]
    exact hp
  -- Define D' z := F (Classical.choose (hsurj z))
  let Dfun : M → M := fun z => F (Classical.choose (hsurj z))
  have hDfun_aeval : ∀ p : K[X], Dfun (aeval αM p) = F p := by
    intro p
    have h1 := Classical.choose_spec (hsurj (aeval αM p))
    have hsub : aeval αM (Classical.choose (hsurj (aeval αM p)) - p) = 0 := by
      rw [map_sub, h1, sub_self]
    have hFsub := hF_zero _ hsub
    have hFlin : F (Classical.choose (hsurj (aeval αM p)) - p) =
        F (Classical.choose (hsurj (aeval αM p))) - F p := by
      simp only [F, sub_eq_add_neg, polyMapDeriv_add, map_add]
      have hneg : ∀ q : K[X], polyMapDeriv D (-q) = -polyMapDeriv D q := fun q => by
        ext n; simp [coeff_polyMapDeriv]
      simp only [hneg, map_neg]
      ring
    exact sub_eq_zero.mp (hFlin.symm.trans hFsub)
  refine ⟨{
    toFun := Dfun
    map_add' := fun x y => by
      obtain ⟨p, rfl⟩ := hsurj x
      obtain ⟨q, rfl⟩ := hsurj y
      rw [← map_add, hDfun_aeval, hDfun_aeval, hDfun_aeval]
      simp only [F, polyMapDeriv_add, map_add]; ring
    map_smul' := fun r x => by
      obtain ⟨p, rfl⟩ := hsurj x
      have hsmul_aeval : r • aeval αM p = aeval αM (r • p) := by
        rw [← IsScalarTower.algebraMap_smul K r, ← IsScalarTower.algebraMap_smul K r, map_smul]
      rw [hsmul_aeval, hDfun_aeval, hDfun_aeval]
      simp only [F, polyMapDeriv_smul, derivative_smul, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_smul K r (polyMapDeriv D p),
        ← IsScalarTower.algebraMap_smul K r p.derivative, map_smul, map_smul,
        IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, smul_add, smul_mul_assoc]
    map_one_eq_zero' := by
      change Dfun 1 = 0
      rw [← map_one (aeval (R := K) αM), hDfun_aeval]
      change aeval αM (polyMapDeriv D 1) + aeval αM (1 : K[X]).derivative * δ = 0
      rw [show (1 : K[X]) = C 1 from (map_one C).symm, polyMapDeriv_C, Derivation.map_one_eq_zero, derivative_C]
      simp
    leibniz' := fun x y => by
      change Dfun (x * y) = x • Dfun y + y • Dfun x
      obtain ⟨p, rfl⟩ := hsurj x
      obtain ⟨q, rfl⟩ := hsurj y
      rw [← map_mul, hDfun_aeval, hDfun_aeval, hDfun_aeval]
      simp only [F, polyMapDeriv_mul, derivative_mul, map_add, map_mul, smul_eq_mul]; ring
  }, fun a => ?_⟩
  change Dfun (algebraMap K M a) = algebraMap K M (D a)
  have : algebraMap K M a = aeval αM (C a) := by simp
  rw [this, hDfun_aeval]
  simp only [F, polyMapDeriv_C, aeval_C, derivative_C, map_zero, zero_mul, add_zero]

/-- Unique extension of `D : Derivation R K K` to any algebraic extension `E / K` (char 0). -/
noncomputable def algExtDeriv [Algebra.IsAlgebraic K E] (D : Derivation R K K) :
    Derivation R E E where
  toFun := algExtDerivFun D
  map_add' x y := by
    let L := IntermediateField.adjoin K ({x, y} : Set E)
    have hfin : FiniteDimensional K L :=
      IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsAlgebraic.isAlgebraic z |>.isIntegral
    obtain ⟨α, hα_eq⟩ := Field.exists_primitive_element K L
    have hα_int : IsIntegral K α.1 := (Algebra.IsAlgebraic.isAlgebraic α.1).isIntegral
    obtain ⟨D', hD'⟩ := exists_deriv_on_adjoin_simple D α.1 hα_int
    let M := IntermediateField.adjoin K ({α.1} : Set E)
    have hLM : L ≤ M := by
      intro z hz
      have hz' : (⟨z, hz⟩ : L) ∈ (IntermediateField.adjoin K ({α} : Set L)).toSubalgebra := by
        show (⟨z, hz⟩ : L) ∈ IntermediateField.adjoin K ({α} : Set L)
        rw [hα_eq]; trivial
      have hα_intL : IsIntegral K α := (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_intL.isAlgebraic] at hz'
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hz'
      obtain ⟨p, hp⟩ := hz'
      change aeval α p = ⟨z, hz⟩ at hp
      have hpeq : aeval α.1 p = z := by
        have := congrArg L.val hp
        rw [← aeval_algHom_apply] at this
        exact this
      rw [← hpeq]
      show aeval α.1 p ∈ M.toSubalgebra
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_int.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨p, rfl⟩
    have hxM : x ∈ M := hLM (IntermediateField.subset_adjoin K {x, y} (by simp))
    have hyM : y ∈ M := hLM (IntermediateField.subset_adjoin K {x, y} (by simp))
    have hEq : ∀ (z : M), (D' z).1 = algExtDerivFun D z.1 := fun z => by
      have hz_int : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
      have hmin : minpoly K z = minpoly K z.1 := (minpoly.algHom_eq M.val Subtype.val_injective z).symm
      have hdz := deriv_eq_algExtDerivFun D D' hD' hz_int
      have := congrArg M.val hdz
      rw [algExtDerivFun, map_div₀, map_neg, ← aeval_algHom_apply, ← aeval_algHom_apply, hmin] at this
      exact this
    have h1 := hEq (⟨x, hxM⟩ + ⟨y, hyM⟩)
    have h2 := hEq ⟨x, hxM⟩
    have h3 := hEq ⟨y, hyM⟩
    have hadd' : (D' (⟨x, hxM⟩ + ⟨y, hyM⟩)).1 = (D' ⟨x, hxM⟩).1 + (D' ⟨y, hyM⟩).1 :=
      congrArg Subtype.val (map_add D' ⟨x, hxM⟩ ⟨y, hyM⟩)
    rw [h1, h2, h3] at hadd'
    exact hadd'
  map_smul' r x := by
    have hx_int : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    obtain ⟨D', hD'⟩ := exists_deriv_on_adjoin_simple D x hx_int
    let M := IntermediateField.adjoin K ({x} : Set E)
    have hxM : x ∈ M := IntermediateField.mem_adjoin_simple_self K x
    have hEq : ∀ (z : M), (D' z).1 = algExtDerivFun D z.1 := fun z => by
      have hz_int : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
      have hmin : minpoly K z = minpoly K z.1 := (minpoly.algHom_eq M.val Subtype.val_injective z).symm
      have := congrArg M.val (deriv_eq_algExtDerivFun D D' hD' hz_int)
      rw [algExtDerivFun, map_div₀, map_neg, ← aeval_algHom_apply, ← aeval_algHom_apply, hmin] at this
      exact this
    have h1 := hEq (r • ⟨x, hxM⟩)
    have h2 := hEq ⟨x, hxM⟩
    have hsmul : (D' (r • ⟨x, hxM⟩)).1 = r • (D' ⟨x, hxM⟩).1 :=
      congrArg Subtype.val (D'.map_smul r ⟨x, hxM⟩)
    rw [h1, h2] at hsmul
    exact hsmul
  map_one_eq_zero' := by
    change algExtDerivFun D 1 = 0
    have h1 : (1 : E) = algebraMap K E 1 := (map_one _).symm
    have hmin : minpoly K (1 : E) = X - C 1 := by
      rw [h1]; exact minpoly.eq_X_sub_C E (1 : K)
    have hsub : polyMapDeriv D (X - C (1 : K)) = 0 := by
      rw [sub_eq_add_neg, polyMapDeriv_add, polyMapDeriv_X, zero_add, ← C_neg, polyMapDeriv_C,
        map_neg, Derivation.map_one_eq_zero, neg_zero, map_zero]
    rw [algExtDerivFun, hmin, hsub]
    simp
  leibniz' x y := by
    change algExtDerivFun D (x * y) = x • algExtDerivFun D y + y • algExtDerivFun D x
    let L := IntermediateField.adjoin K ({x, y} : Set E)
    have hfin : FiniteDimensional K L :=
      IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsAlgebraic.isAlgebraic z |>.isIntegral
    obtain ⟨α, hα_eq⟩ := Field.exists_primitive_element K L
    have hα_int : IsIntegral K α.1 := (Algebra.IsAlgebraic.isAlgebraic α.1).isIntegral
    obtain ⟨D', hD'⟩ := exists_deriv_on_adjoin_simple D α.1 hα_int
    let M := IntermediateField.adjoin K ({α.1} : Set E)
    have hLM : L ≤ M := by
      intro z hz
      have hz' : (⟨z, hz⟩ : L) ∈ (IntermediateField.adjoin K ({α} : Set L)).toSubalgebra := by
        show (⟨z, hz⟩ : L) ∈ IntermediateField.adjoin K ({α} : Set L)
        rw [hα_eq]; trivial
      have hα_intL : IsIntegral K α := (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_intL.isAlgebraic] at hz'
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hz'
      obtain ⟨p, hp⟩ := hz'
      change aeval α p = ⟨z, hz⟩ at hp
      have hpeq : aeval α.1 p = z := by
        have := congrArg L.val hp
        rw [← aeval_algHom_apply] at this
        exact this
      rw [← hpeq]
      show aeval α.1 p ∈ M.toSubalgebra
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_int.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨p, rfl⟩
    have hxM : x ∈ M := hLM (IntermediateField.subset_adjoin K {x, y} (by simp))
    have hyM : y ∈ M := hLM (IntermediateField.subset_adjoin K {x, y} (by simp))
    have hEq : ∀ (z : M), (D' z).1 = algExtDerivFun D z.1 := fun z => by
      have hz_int : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
      have hmin : minpoly K z = minpoly K z.1 := (minpoly.algHom_eq M.val Subtype.val_injective z).symm
      have := congrArg M.val (deriv_eq_algExtDerivFun D D' hD' hz_int)
      rw [algExtDerivFun, map_div₀, map_neg, ← aeval_algHom_apply, ← aeval_algHom_apply, hmin] at this
      exact this
    have h1 := hEq (⟨x, hxM⟩ * ⟨y, hyM⟩)
    have h2 := hEq ⟨x, hxM⟩
    have h3 := hEq ⟨y, hyM⟩
    have hleib : (D' (⟨x, hxM⟩ * ⟨y, hyM⟩)).1 = x * (D' ⟨y, hyM⟩).1 + y * (D' ⟨x, hxM⟩).1 :=
      congrArg Subtype.val (Derivation.leibniz D' ⟨x, hxM⟩ ⟨y, hyM⟩)
    rw [h1, h2, h3] at hleib
    simpa [smul_eq_mul] using hleib

lemma algExtDeriv_algebraMap [Algebra.IsAlgebraic K E] (D : Derivation R K K) (a : K) :
    algExtDeriv (E := E) D (algebraMap K E a) = algebraMap K E (D a) := by
  have hmin : minpoly K (algebraMap K E a) = X - C a := minpoly.eq_X_sub_C E a
  change algExtDerivFun D (algebraMap K E a) = algebraMap K E (D a)
  unfold algExtDerivFun
  rw [hmin]
  have hsub : polyMapDeriv D (X - C a) = -C (D a) := by
    rw [sub_eq_add_neg, polyMapDeriv_add, polyMapDeriv_X, zero_add, ← C_neg, polyMapDeriv_C, map_neg, C_neg]
  rw [hsub]
  simp

lemma algExtDeriv_unique [Algebra.IsAlgebraic K E] (D : Derivation R K K) (D' : Derivation R E E)
    (hext : ∀ a : K, D' (algebraMap K E a) = algebraMap K E (D a)) :
    D' = algExtDeriv D := by
  ext x
  exact deriv_eq_algExtDerivFun D D' hext (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

/-- Two derivations on an algebraic extension that agree on the base field are equal. -/
lemma deriv_eq_of_algExt [Algebra.IsAlgebraic K E] (D₁ D₂ : Derivation R E E)
    (heq : ∀ a : K, D₁ (algebraMap K E a) = D₂ (algebraMap K E a)) :
    D₁ = D₂ := by
  ext x
  have hdiff : (D₁ - D₂) x = 0 := by
    have h0 : ∀ a : K, (D₁ - D₂) (algebraMap K E a) = algebraMap K E ((0 : Derivation R K K) a) := by
      intro a; simp [heq a]
    have := deriv_eq_algExtDerivFun (0 : Derivation R K K) (D₁ - D₂) h0
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have hpoly0 : polyMapDeriv (0 : Derivation R K K) (minpoly K x) = 0 := by
      ext n; simp [coeff_polyMapDeriv]
    simpa [algExtDerivFun, hpoly0] using this
  exact sub_eq_zero.mp hdiff

/-- Commutator of two derivations is a derivation. -/
def derivBracket (D₁ D₂ : Derivation R E E) : Derivation R E E where
  toFun x := D₁ (D₂ x) - D₂ (D₁ x)
  map_add' x y := by simp only [map_add]; ring
  map_smul' r x := by simp only [Derivation.map_smul, RingHom.id_apply, smul_sub]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change D₁ (D₂ (x * y)) - D₂ (D₁ (x * y)) = x • (D₁ (D₂ y) - D₂ (D₁ y)) + y • (D₁ (D₂ x) - D₂ (D₁ x))
    simp only [Derivation.leibniz, map_add, smul_eq_mul]
    ring

/-- If `D₁, D₂` commute on `K`, they commute on any algebraic extension `E / K` (char 0). -/
lemma deriv_comm_of_algExt [Algebra.IsAlgebraic K E] (D₁ D₂ : Derivation R E E)
    (hcomm : ∀ a : K, D₁ (D₂ (algebraMap K E a)) = D₂ (D₁ (algebraMap K E a))) :
    ∀ x : E, D₁ (D₂ x) = D₂ (D₁ x) := by
  have h0 : derivBracket D₁ D₂ = 0 := by
    apply deriv_eq_of_algExt (K := K)
    intro a; exact sub_eq_zero.mpr (hcomm a)
  intro x
  have := congrArg (fun D : Derivation R E E => D x) h0
  exact sub_eq_zero.mp this

end AlgExtDeriv

/-! ## Section 2: Trace-Norm Logarithmic Derivative Identity -/

section TraceNormLogDeriv

variable {R K E : Type*} [CommRing R] [Field K] [Field E]
  [Algebra R K] [Algebra R E] [Algebra K E] [IsScalarTower R K E]
  [FiniteDimensional K E]

/-- Jacobi's formula for a derivation applied to a matrix determinant. -/
lemma deriv_det_eq_trace_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Derivation R K K) (A : Matrix ι ι K) :
    D A.det = (A.adjugate * A.map D).trace := by
  classical
  -- Expand det A = ∑ σ, sign σ * ∏ i, A (σ i) i and apply D
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm ι,
      D (Equiv.Perm.sign σ • ∏ i : ι, A (σ i) i) =
        ∑ k : ι, (Equiv.Perm.sign σ : ℤ) • (D (A (σ k) k) * ∏ i ∈ Finset.univ.erase k, A (σ i) i) := by
    intro σ
    rw [Units.smul_def, map_zsmul]
    -- Product rule for ∏ i, A (σ i) i
    have hprod : ∀ (s : Finset ι),
        D (∏ i ∈ s, A (σ i) i) = ∑ k ∈ s, D (A (σ k) k) * ∏ i ∈ s.erase k, A (σ i) i := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
          Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, add_comm]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hka : k ≠ a := fun h => ha (h ▸ hk)
          rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp [ha])]
          ring
    rw [hprod, Finset.smul_sum]
  refine (Finset.sum_congr rfl fun σ _ => hterm σ).trans ?_
  rw [Finset.sum_comm]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]
  -- Now compare ∑ σ, sign σ * D (A (σ k) k) * ∏_{i ≠ k} A (σ i) i with ∑ j, A.adjugate k j * D (A j k)
  -- Group permutations σ by j = σ k
  have hgroup :
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • (D (A (σ k) k) * ∏ i ∈ Finset.univ.erase k, A (σ i) i) =
      ∑ j : ι, (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => σ k = j),
        (Equiv.Perm.sign σ : ℤ) • ∏ i ∈ Finset.univ.erase k, A (σ i) i) * D (A j k) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm ι => σ k)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [hσ, zsmul_eq_mul, zsmul_eq_mul]
    ring
  rw [hgroup]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  -- Show A.adjugate k j = ∑_{σ : σ k = j} sign σ * ∏_{i ≠ k} A (σ i) i
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  -- In updateRow A j (Pi.single k 1), row j has 1 at column k and 0 elsewhere
  have hupd : ∀ σ : Equiv.Perm ι,
      (∏ i : ι, A.updateRow j (Pi.single k 1) (σ i) i) =
        if σ k = j then ∏ i ∈ Finset.univ.erase k, A (σ i) i else 0 := by
    intro σ
    by_cases hσ : σ k = j
    · rw [if_pos hσ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hk_val : A.updateRow j (Pi.single k 1) (σ k) k = 1 := by
        rw [hσ, Matrix.updateRow_self, Pi.single_eq_same]
      rw [hk_val, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      have hne : σ i ≠ j := by rw [← hσ]; exact σ.injective.ne hik
      rw [Matrix.updateRow_ne hne]
    · rw [if_neg hσ]
      -- Let i₀ = σ⁻¹ j; then σ i₀ = j and i₀ ≠ k, so entry is Pi.single k 1 i₀ = 0
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) ?_
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
      have hne : σ.symm j ≠ k := fun h => hσ (by rw [← h, Equiv.apply_symm_apply])
      rw [Pi.single_eq_of_ne hne]
  simp_rw [hupd, smul_ite, smul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun σ _ => (Units.smul_def _ _).symm

/-- Trace-Norm Logarithmic Derivative Identity:
`Tr_{E/K}(D' v / v) = D (N_{E/K}(v)) / N_{E/K}(v)` for all `v ≠ 0`. -/
theorem trace_logDeriv_eq_logDeriv_norm (D : Derivation R K K) (D' : Derivation R E E)
    (hext : ∀ a : K, D' (algebraMap K E a) = algebraMap K E (D a))
    {v : E} (hv : v ≠ 0) :
    Algebra.trace K E (D' v / v) = D (Algebra.norm K v) / Algebra.norm K v := by
  classical
  let b := Module.Basis.ofVectorSpace K E
  -- Matrix representation M x := Algebra.leftMulMatrix b x
  let M : E → Matrix _ _ K := Algebra.leftMulMatrix b
  -- Express D' on basis vectors: D' (b j) = ∑ i, C i j • b i
  let C : Matrix _ _ K := fun i j => b.repr (D' (b j)) i
  have hM_entry : ∀ (y : E) (i j), M y i j = b.repr (y * b j) i := fun y i j => by
    simp [M, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  -- Key commutator identity: M (D' x) = (M x).map D + C * M x - M x * C
  have hM_deriv : ∀ x : E, M (D' x) = (M x).map D + C * M x - M x * C := by
    intro x
    ext i j
    -- Compute b.repr (D' (x * b j)) i in two ways:
    -- Way 1: D' (x * b j) = D' x * b j + x * D' (b j)
    have h1 : b.repr (D' (x * b j)) i = M (D' x) i j + (M x * C) i j := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Finsupp.add_apply]
      have hA : b.repr (b j * D' x) i = M (D' x) i j := by
        rw [mul_comm]; exact (hM_entry (D' x) i j).symm
      have hB : b.repr (x * D' (b j)) i = (M x * C) i j := by
        have hdecomp : D' (b j) = ∑ k, C k j • b k := (b.sum_repr (D' (b j))).symm
        conv_lhs => rw [hdecomp, Finset.mul_sum]
        simp only [Algebra.mul_smul_comm, map_sum, map_smul]
        have hsum_eval : (∑ k, C k j • b.repr (x * b k)) i = ∑ k, (C k j • b.repr (x * b k)) i :=
          map_sum (Finsupp.applyAddHom i) _ _
        rw [hsum_eval, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finsupp.smul_apply, smul_eq_mul, hM_entry]; ring
      rw [hA, hB, add_comm]
    -- Way 2: x * b j = ∑ k, M x k j • b k, apply D'
    have h2 : b.repr (D' (x * b j)) i = ((M x).map D) i j + (C * M x) i j := by
      have hdecomp : x * b j = ∑ k, M x k j • b k := by
        have := (b.sum_repr (x * b j)).symm
        refine this.trans (Finset.sum_congr rfl fun k _ => ?_)
        rw [hM_entry]
      rw [hdecomp, map_sum]
      simp only [Algebra.smul_def]
      simp only [Derivation.leibniz, hext]
      rw [map_sum]
      have hsum_eval : (∑ k, b.repr (algebraMap K E (M x k j) • D' (b k) + b k • algebraMap K E (D (M x k j)))) i =
          ∑ k, b.repr (algebraMap K E (M x k j) • D' (b k) + b k • algebraMap K E (D (M x k j))) i :=
        map_sum (Finsupp.applyAddHom i) _ _
      rw [hsum_eval]
      have hsum : ∑ k, b.repr (algebraMap K E (M x k j) • D' (b k) + b k • algebraMap K E (D (M x k j))) i =
          (∑ k, C i k * M x k j) + D (M x i j) := by
        simp only [smul_eq_mul, map_add, Finsupp.add_apply, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
        · rw [Finset.sum_eq_single i]
          · rw [mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply,
              smul_eq_mul, b.repr_self, Finsupp.single_eq_same, mul_one]
          · intro k _ hki
            rw [mul_comm, ← Algebra.smul_def, map_smul, Finsupp.smul_apply,
              smul_eq_mul, b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hki), mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, Matrix.map_apply, Matrix.mul_apply, add_comm]
    have h12 : M (D' x) i j + (M x * C) i j = ((M x).map D) i j + (C * M x) i j :=
      h1.symm.trans h2
    simp only [Matrix.sub_apply, Matrix.add_apply]
    linear_combination h12
  -- Now compute trace (M (D' v / v)) = trace (M (v⁻¹) * M (D' v))
  have hnorm_eq : Algebra.norm K v = (M v).det := Algebra.norm_eq_matrix_det b v
  have hnorm_ne : (M v).det ≠ 0 := by
    rw [← hnorm_eq]
    exact Algebra.norm_ne_zero_iff.mpr hv
  have hM_inv : M v⁻¹ * M v = 1 := by
    rw [← map_mul (Algebra.leftMulMatrix b), inv_mul_cancel₀ hv, map_one]
  have hM_inv_eq : M v⁻¹ = (M v).det⁻¹ • (M v).adjugate := by
    have hadj : (M v).adjugate * M v = (M v).det • (1 : Matrix _ _ K) := Matrix.adjugate_mul (M v)
    have h1 : ((M v).det⁻¹ • (M v).adjugate) * M v = 1 := by
      rw [Matrix.smul_mul, hadj, smul_smul, inv_mul_cancel₀ hnorm_ne, one_smul]
    calc M v⁻¹ = M v⁻¹ * ((M v) * ((M v).det⁻¹ • (M v).adjugate)) := by
          have h2 : M v * ((M v).det⁻¹ • (M v).adjugate) = 1 := by
            rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hnorm_ne, one_smul]
          rw [h2, mul_one]
      _ = (M v⁻¹ * M v) * ((M v).det⁻¹ • (M v).adjugate) := by rw [Matrix.mul_assoc]
      _ = (M v).det⁻¹ • (M v).adjugate := by rw [hM_inv, one_mul]
  rw [Algebra.trace_eq_matrix_trace b, div_eq_inv_mul, map_mul (Algebra.leftMulMatrix b)]
  change (M v⁻¹ * M (D' v)).trace = D (Algebra.norm K v) / Algebra.norm K v
  rw [hM_deriv v, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
  -- Show trace (M v⁻¹ * (C * M v)) = trace (M v⁻¹ * (M v * C))
  have hcomm_tr : (M v⁻¹ * (C * M v)).trace = (M v⁻¹ * (M v * C)).trace := by
    calc (M v⁻¹ * (C * M v)).trace
        = ((M v⁻¹ * C) * M v).trace := by rw [Matrix.mul_assoc]
      _ = (M v * (M v⁻¹ * C)).trace := Matrix.trace_mul_comm _ _
      _ = ((M v * M v⁻¹) * C).trace := by rw [Matrix.mul_assoc]
      _ = (1 * C).trace := by
          have : M v * M v⁻¹ = 1 := by
            rw [← map_mul (Algebra.leftMulMatrix b), mul_inv_cancel₀ hv, map_one]
          rw [this]
      _ = (M v⁻¹ * M v * C).trace := by rw [hM_inv]
      _ = (M v⁻¹ * (M v * C)).trace := by rw [Matrix.mul_assoc]
  rw [hcomm_tr, add_sub_cancel_right, hM_inv_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← deriv_det_eq_trace_adjugate D (M v), hnorm_eq, div_eq_inv_mul]

end TraceNormLogDeriv

/-! ## Section 3: The No-Poles Lemma -/

section NoPoles

variable {L : Type*} [Field L] [IsAlgClosed L] [CharZero L]

/-- The standard `L`-derivation `∂_T` on `RatFunc L`. -/
noncomputable def ratFuncDeriv (L : Type*) [Field L] :
    Derivation L (RatFunc L) (RatFunc L) :=
  let φ : RatFunc L → RatFunc L := fun f =>
    (algebraMap L[X] (RatFunc L) f.num.derivative * algebraMap L[X] (RatFunc L) f.denom -
      algebraMap L[X] (RatFunc L) f.num * algebraMap L[X] (RatFunc L) f.denom.derivative) /
      (algebraMap L[X] (RatFunc L) f.denom) ^ 2
  have hne : ∀ {q : L[X]}, q ≠ 0 → algebraMap L[X] (RatFunc L) q ≠ 0 := fun hq h0 =>
    hq (IsFractionRing.injective L[X] (RatFunc L) (by simpa using h0))
  have hquot : ∀ (p q : L[X]) (hq : q ≠ 0),
      φ (algebraMap L[X] (RatFunc L) p / algebraMap L[X] (RatFunc L) q) =
        (algebraMap L[X] (RatFunc L) p.derivative * algebraMap L[X] (RatFunc L) q -
          algebraMap L[X] (RatFunc L) p * algebraMap L[X] (RatFunc L) q.derivative) /
          (algebraMap L[X] (RatFunc L) q) ^ 2 := by
    intro p q hq
    set f := algebraMap L[X] (RatFunc L) p / algebraMap L[X] (RatFunc L) q
    have hd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
    have hfeq : algebraMap L[X] (RatFunc L) f.num / algebraMap L[X] (RatFunc L) f.denom =
        algebraMap L[X] (RatFunc L) p / algebraMap L[X] (RatFunc L) q := RatFunc.num_div_denom f
    rw [div_eq_div_iff (hne hd) (hne hq)] at hfeq
    have hmul : f.num * q = p * f.denom :=
      IsFractionRing.injective L[X] (RatFunc L) (by simpa [map_mul] using hfeq)
    have hderiv := congrArg Polynomial.derivative hmul
    simp only [derivative_mul] at hderiv
    have hpoly : (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2 =
        (p.derivative * q - p * q.derivative) * f.denom ^ 2 := by
      linear_combination (f.denom * q) * hderiv - (f.denom.derivative * q + f.denom * q.derivative) * hmul
    show (algebraMap L[X] (RatFunc L) f.num.derivative * algebraMap L[X] (RatFunc L) f.denom -
        algebraMap L[X] (RatFunc L) f.num * algebraMap L[X] (RatFunc L) f.denom.derivative) /
        (algebraMap L[X] (RatFunc L) f.denom) ^ 2 = _
    rw [div_eq_div_iff (pow_ne_zero 2 (hne hd)) (pow_ne_zero 2 (hne hq))]
    have hmap := congrArg (algebraMap L[X] (RatFunc L)) hpoly
    simpa [map_mul, map_sub, map_pow] using hmap
  { toFun := φ
    map_add' := fun f g => by
      have hf : f = algebraMap L[X] (RatFunc L) f.num / algebraMap L[X] (RatFunc L) f.denom :=
        (RatFunc.num_div_denom f).symm
      have hg : g = algebraMap L[X] (RatFunc L) g.num / algebraMap L[X] (RatFunc L) g.denom :=
        (RatFunc.num_div_denom g).symm
      have hfd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
      have hgd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
      have hfg : f + g = algebraMap L[X] (RatFunc L) (f.num * g.denom + g.num * f.denom) /
          algebraMap L[X] (RatFunc L) (f.denom * g.denom) := by
        conv_lhs => rw [hf, hg]
        simp only [map_add, map_mul]
        field_simp [hne hfd, hne hgd]
      rw [hfg, hquot _ _ (mul_ne_zero hfd hgd)]
      simp only [φ, derivative_add, derivative_mul, map_add, map_mul]
      field_simp [hne hfd, hne hgd]
      ring
    map_smul' := fun c f => by
      have hf : f = algebraMap L[X] (RatFunc L) f.num / algebraMap L[X] (RatFunc L) f.denom :=
        (RatFunc.num_div_denom f).symm
      have hfd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
      have hcf : c • f = algebraMap L[X] (RatFunc L) (C c * f.num) /
          algebraMap L[X] (RatFunc L) f.denom := by
        conv_lhs => rw [hf]
        rw [Algebra.smul_def, map_mul, mul_div_assoc]
        rfl
      rw [hcf, hquot _ _ hfd]
      simp only [φ, derivative_C_mul, RingHom.id_apply, Algebra.smul_def, map_mul]
      have hCc : algebraMap L[X] (RatFunc L) (C c) = algebraMap L (RatFunc L) c := rfl
      rw [hCc]
      field_simp [hne hfd]
    map_one_eq_zero' := by
      change φ 1 = 0
      have h1 : (1 : RatFunc L) = algebraMap L[X] (RatFunc L) 1 / algebraMap L[X] (RatFunc L) 1 := by simp
      rw [h1, hquot 1 1 one_ne_zero]
      simp
    leibniz' := fun f g => by
      change φ (f * g) = f • φ g + g • φ f
      have hf : f = algebraMap L[X] (RatFunc L) f.num / algebraMap L[X] (RatFunc L) f.denom :=
        (RatFunc.num_div_denom f).symm
      have hg : g = algebraMap L[X] (RatFunc L) g.num / algebraMap L[X] (RatFunc L) g.denom :=
        (RatFunc.num_div_denom g).symm
      have hfd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
      have hgd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
      have hfg : f * g = algebraMap L[X] (RatFunc L) (f.num * g.num) /
          algebraMap L[X] (RatFunc L) (f.denom * g.denom) := by
        conv_lhs => rw [hf, hg]
        simp only [map_mul]
        ring
      have hφfg : φ (f * g) = (algebraMap L[X] (RatFunc L) (f.num * g.num).derivative *
          algebraMap L[X] (RatFunc L) (f.denom * g.denom) -
          algebraMap L[X] (RatFunc L) (f.num * g.num) *
          algebraMap L[X] (RatFunc L) (f.denom * g.denom).derivative) /
          (algebraMap L[X] (RatFunc L) (f.denom * g.denom)) ^ 2 := by
        rw [hfg]; exact hquot _ _ (mul_ne_zero hfd hgd)
      have hφf : φ f = (algebraMap L[X] (RatFunc L) f.num.derivative * algebraMap L[X] (RatFunc L) f.denom -
          algebraMap L[X] (RatFunc L) f.num * algebraMap L[X] (RatFunc L) f.denom.derivative) /
          (algebraMap L[X] (RatFunc L) f.denom) ^ 2 := rfl
      have hφg : φ g = (algebraMap L[X] (RatFunc L) g.num.derivative * algebraMap L[X] (RatFunc L) g.denom -
          algebraMap L[X] (RatFunc L) g.num * algebraMap L[X] (RatFunc L) g.denom.derivative) /
          (algebraMap L[X] (RatFunc L) g.denom) ^ 2 := rfl
      rw [hφfg, smul_eq_mul, smul_eq_mul, hφf, hφg]
      conv_rhs =>
        arg 1; arg 1; rw [hf]
      conv_rhs =>
        arg 2; arg 1; rw [hg]
      simp only [derivative_mul, map_add, map_mul]
      field_simp [hne hfd, hne hgd]
      ring }

lemma ratFuncDeriv_algebraMap (p : L[X]) :
    ratFuncDeriv L (algebraMap L[X] (RatFunc L) p) = algebraMap L[X] (RatFunc L) p.derivative := by
  have h1 : algebraMap L[X] (RatFunc L) p =
      algebraMap L[X] (RatFunc L) p / algebraMap L[X] (RatFunc L) 1 := by simp
  set f := algebraMap L[X] (RatFunc L) p
  have hd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hne : ∀ {q : L[X]}, q ≠ 0 → algebraMap L[X] (RatFunc L) q ≠ 0 := fun hq h0 =>
    hq (IsFractionRing.injective L[X] (RatFunc L) (by simpa using h0))
  have hfeq : algebraMap L[X] (RatFunc L) f.num / algebraMap L[X] (RatFunc L) f.denom =
      algebraMap L[X] (RatFunc L) p := RatFunc.num_div_denom f
  rw [div_eq_iff (hne hd)] at hfeq
  have hmul : f.num = p * f.denom :=
    IsFractionRing.injective L[X] (RatFunc L) (by simpa [map_mul] using hfeq)
  have hderiv := congrArg Polynomial.derivative hmul
  simp only [derivative_mul] at hderiv
  have hpoly : f.num.derivative * f.denom - f.num * f.denom.derivative = p.derivative * f.denom ^ 2 := by
    linear_combination f.denom * hderiv - f.denom.derivative * hmul
  change (algebraMap L[X] (RatFunc L) f.num.derivative * algebraMap L[X] (RatFunc L) f.denom -
      algebraMap L[X] (RatFunc L) f.num * algebraMap L[X] (RatFunc L) f.denom.derivative) /
      (algebraMap L[X] (RatFunc L) f.denom) ^ 2 = _
  rw [div_eq_iff (pow_ne_zero 2 (hne hd))]
  have hmap := congrArg (algebraMap L[X] (RatFunc L)) hpoly
  simpa [map_mul, map_sub, map_pow] using hmap

lemma ratFuncDeriv_X : ratFuncDeriv L (RatFunc.X : RatFunc L) = 1 := by
  have hX : (RatFunc.X : RatFunc L) = algebraMap L[X] (RatFunc L) Polynomial.X := rfl
  rw [hX, ratFuncDeriv_algebraMap, Polynomial.derivative_X, map_one]

private lemma reverse_eq_sum_range {K : Type*} [CommRing K] (q : K[X]) :
    q.reverse = ∑ i ∈ Finset.range (q.natDegree + 1), C (q.coeff i) * X ^ (q.natDegree - i) := by
  ext k
  conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ q.natDegree
  · rw [Finset.sum_eq_single (q.natDegree - k)]
    · have hsub : q.natDegree - (q.natDegree - k) = k := Nat.sub_sub_self hk
      rw [hsub, if_pos rfl, mul_one, Polynomial.coeff_reverse, Polynomial.revAt_le hk]
    · intro i hi hne
      have hle : i ≤ q.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hneq : k ≠ q.natDegree - i := by omega
      rw [if_neg hneq, mul_zero]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt (by omega)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · intro i hi
      have hle : i ≤ q.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [if_neg (by omega), mul_zero]

/-- The `L`-algebra involution `σ : RatFunc L ≃ₐ[L] RatFunc L` sending `X ↦ X⁻¹`. -/
noncomputable def ratFuncInvHom (L : Type*) [Field L] : RatFunc L →ₐ[L] RatFunc L :=
  let φ : L[X] →ₐ[L] RatFunc L := Polynomial.aeval (RatFunc.X⁻¹ : RatFunc L)
  have hinj : ∀ p : L[X], p ≠ 0 → φ p ≠ 0 := by
    intro p hp h0
    -- Write X^d * φ p = reverse p in RatFunc L
    have hX : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
    have hrev : ∀ q : L[X], (RatFunc.X : RatFunc L) ^ q.natDegree * φ q =
        algebraMap L[X] (RatFunc L) q.reverse := by
      intro q
      rw [reverse_eq_sum_range]
      simp only [φ, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ q.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp only [map_mul, RatFunc.algebraMap_C, map_pow]
      have : (RatFunc.X : RatFunc L) ^ q.natDegree * (RatFunc.X⁻¹ : RatFunc L) ^ i =
          (RatFunc.X : RatFunc L) ^ (q.natDegree - i) := by
        rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero i hX), ← pow_add, Nat.sub_add_cancel hle]
      rw [mul_left_comm, this]
      rfl
    have hrev0 : algebraMap L[X] (RatFunc L) p.reverse = 0 := by
      rw [← hrev p, h0, mul_zero]
    have hp_rev0 : p.reverse = 0 :=
      (IsFractionRing.injective L[X] (RatFunc L)) (by simpa using hrev0)
    have hlc : p.reverse.coeff 0 = p.leadingCoeff := Polynomial.coeff_zero_reverse p
    rw [hp_rev0, coeff_zero] at hlc
    exact hp (Polynomial.leadingCoeff_eq_zero.mp hlc.symm)
  { toRingHom := IsLocalization.lift (M := nonZeroDivisors L[X]) (g := φ.toRingHom)
      (fun ⟨p, hp⟩ => isUnit_iff_ne_zero.mpr (hinj p (nonZeroDivisors.ne_zero hp)))
    commutes' := fun c => by
      change IsLocalization.lift _ (algebraMap L[X] (RatFunc L) (C c)) = algebraMap L (RatFunc L) c
      rw [IsLocalization.lift_eq]
      simp [φ] }

lemma ratFuncInvHom_X (L : Type*) [Field L] :
    ratFuncInvHom L (RatFunc.X : RatFunc L) = (RatFunc.X : RatFunc L)⁻¹ := by
  change IsLocalization.lift _ (algebraMap L[X] (RatFunc L) Polynomial.X) = _
  rw [IsLocalization.lift_eq]
  simp

lemma ratFuncInvHom_comp_self (L : Type*) [Field L] :
    (ratFuncInvHom L).comp (ratFuncInvHom L) = AlgHom.id L (RatFunc L) := by
  apply AlgHom.ext
  intro f
  have hpoly : ∀ r : L[X], ratFuncInvHom L (ratFuncInvHom L (algebraMap L[X] (RatFunc L) r)) =
      algebraMap L[X] (RatFunc L) r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial n c =>
      have : algebraMap L[X] (RatFunc L) (monomial n c) =
          algebraMap L (RatFunc L) c * (RatFunc.X : RatFunc L) ^ n := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
      rw [this, map_mul, map_mul, map_pow, map_pow, AlgHom.commutes, AlgHom.commutes,
        ratFuncInvHom_X, map_inv₀, ratFuncInvHom_X, inv_inv]
  rw [← RatFunc.num_div_denom f]
  simp only [AlgHom.comp_apply, AlgHom.id_apply, map_div₀, hpoly]

noncomputable def ratFuncInvEquiv (L : Type*) [Field L] : RatFunc L ≃ₐ[L] RatFunc L :=
  AlgEquiv.ofAlgHom (ratFuncInvHom L) (ratFuncInvHom L)
    (ratFuncInvHom_comp_self L) (ratFuncInvHom_comp_self L)

/-- If `p ∈ L[X]` and `σ(p) ∈ L[X]`, then `p` is a constant polynomial. -/
lemma poly_eq_C_of_ratFuncInv_mem (p : L[X])
    (h : ∃ q : L[X], ratFuncInvHom L (algebraMap L[X] (RatFunc L) p) = algebraMap L[X] (RatFunc L) q) :
    ∃ c : L, p = C c := by
  obtain ⟨q, hq⟩ := h
  by_cases hdeg : p.natDegree = 0
  · exact ⟨p.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  · exfalso
    have hX : (RatFunc.X : RatFunc L) ≠ 0 := RatFunc.X_ne_zero
    have hrev : (RatFunc.X : RatFunc L) ^ p.natDegree * ratFuncInvHom L (algebraMap L[X] (RatFunc L) p) =
        algebraMap L[X] (RatFunc L) p.reverse := by
      have heq : ratFuncInvHom L (algebraMap L[X] (RatFunc L) p) = Polynomial.aeval (RatFunc.X⁻¹ : RatFunc L) p := by
        change IsLocalization.lift _ (algebraMap L[X] (RatFunc L) p) = _
        rw [IsLocalization.lift_eq]; rfl
      rw [heq, reverse_eq_sum_range]
      simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp only [map_mul, RatFunc.algebraMap_C, map_pow]
      have : (RatFunc.X : RatFunc L) ^ p.natDegree * (RatFunc.X⁻¹ : RatFunc L) ^ i =
          (RatFunc.X : RatFunc L) ^ (p.natDegree - i) := by
        rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero i hX), ← pow_add, Nat.sub_add_cancel hle]
      rw [mul_left_comm, this]; rfl
    rw [hq] at hrev
    change (algebraMap L[X] (RatFunc L) Polynomial.X) ^ p.natDegree * algebraMap L[X] (RatFunc L) q =
      algebraMap L[X] (RatFunc L) p.reverse at hrev
    rw [← map_pow, ← map_mul] at hrev
    have hpoly : Polynomial.X ^ p.natDegree * q = p.reverse :=
      IsFractionRing.injective L[X] (RatFunc L) hrev
    have h0 := congrArg (fun r : L[X] => r.coeff 0) hpoly
    rw [Polynomial.coeff_zero_reverse] at h0
    have hX0' : (Polynomial.X ^ p.natDegree * q).coeff 0 = 0 := by
      rw [mul_comm, Polynomial.coeff_mul_X_pow', if_neg (by omega)]
    rw [hX0'] at h0
    have hp0 : p = 0 := Polynomial.leadingCoeff_eq_zero.mp h0.symm
    exact hdeg (by rw [hp0, natDegree_zero])

private lemma exists_eq_algebraMap_of_isAlgebraic {L F : Type*} [Field L] [IsAlgClosed L]
    [Field F] [Algebra L F] {x : F} (hx : IsAlgebraic L x) :
    ∃ a : L, x = algebraMap L F a := by
  have hint := hx.isIntegral
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (minpoly L x) (ne_of_gt (minpoly.degree_pos hint))
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hq_unit : IsUnit q := ((minpoly.irreducible hint).isUnit_or_isUnit hq).resolve_left (fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp at this)
  have h0 : aeval x (X - C a) * aeval x q = 0 := by rw [← map_mul, ← hq, minpoly.aeval]
  have hq_ne : aeval x q ≠ 0 := (hq_unit.map (aeval x)).ne_zero
  have hlin : aeval x (X - C a) = 0 := (mul_eq_zero.mp h0).resolve_right hq_ne
  exact ⟨a, sub_eq_zero.mp (by simpa using hlin)⟩

set_option maxHeartbeats 800000 in
/-- First half of No-Poles Lemma: `Q` lies in the integral closure of `L[X]` in `F`. -/
lemma no_poles_integral {F : Type*} [Field F] [Algebra L F] [Algebra (RatFunc L) F]
    [IsScalarTower L (RatFunc L) F] [FiniteDimensional (RatFunc L) F]
    [Algebra L[X] F] [IsScalarTower L[X] (RatFunc L) F] [IsScalarTower L L[X] F]
    (Q : F) {q : ℕ} (c : Fin q → L) (v : Fin q → F) (hv : ∀ j, v j ≠ 0) (lam : L)
    (heq : algExtDeriv (E := F) (ratFuncDeriv L) Q =
      (∑ j : Fin q, algebraMap L F (c j) * (algExtDeriv (E := F) (ratFuncDeriv L) (v j) / v j)) +
      algebraMap L F lam * (algebraMap (RatFunc L) F RatFunc.X)⁻¹) :
    Q ∈ integralClosure L[X] F := by
  classical
  let D : Derivation L F F := algExtDeriv (E := F) (ratFuncDeriv L)
  let S := integralClosure L[X] F
  haveI : IsDedekindDomain S := integralClosure.isDedekindDomain L[X] (RatFunc L) F
  haveI : IsNoetherian L[X] S := IsIntegralClosure.isNoetherian L[X] (RatFunc L) F S
  haveI : IsFractionRing S F := IsIntegralClosure.isFractionRing_of_finite_extension L[X] (RatFunc L) F S
  -- Conductor ideal I = {a : S | (a : F) * Q ∈ S}
  let I : Ideal S :=
    { carrier := {a : S | (a : F) * Q ∈ S}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : S) : F) * Q ∈ S
        rw [Subalgebra.coe_add, add_mul]
        exact S.add_mem ha hb
      zero_mem' := by show ((0 : S) : F) * Q ∈ S; simp
      smul_mem' := fun r {a} ha => by
        show ((r * a : S) : F) * Q ∈ S
        rw [Subalgebra.coe_mul, mul_assoc]
        exact S.mul_mem r.2 ha }
  suffices hI : I = ⊤ by
    have h1 : (1 : S) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using h1
  by_contra hI_ne
  obtain ⟨P, hPmax, hIP⟩ := Ideal.exists_le_maximal I hI_ne
  have hPprime : P.IsPrime := hPmax.isPrime
  -- P ≠ ⊥ because Q has a nonzero denominator in S
  have hP_ne_bot : P ≠ ⊥ := by
    obtain ⟨⟨num, den⟩, hQ⟩ := IsLocalization.surj (nonZeroDivisors S) Q
    have hden_ne : den.1 ≠ 0 := nonZeroDivisors.ne_zero den.2
    have hden_mem : den.1 ∈ I := by
      show (den.1 : F) * Q ∈ S
      rw [mul_comm]
      change Q * algebraMap S F den.1 ∈ S
      rw [hQ]
      exact num.2
    intro hbot
    rw [hbot] at hIP
    exact hden_ne (Ideal.mem_bot.mp (hIP hden_mem))
  -- Localization R := Localization.AtPrime P is a DVR with fraction field F
  let R := Localization.AtPrime P
  haveI : IsDiscreteValuationRing R := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hP_ne_bot R
  -- Embed R into F
  let ιR : R →+* F := IsLocalization.lift (M := P.primeCompl) (g := algebraMap S F)
    (fun ⟨t, ht⟩ => isUnit_iff_ne_zero.mpr (by
      intro h0
      have ht0 : t = 0 := (FaithfulSMul.algebraMap_injective S F) (by simpa using h0)
      exact ht (ht0 ▸ P.zero_mem)))
  have hιR_inj : Function.Injective ιR := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    induction r using Localization.induction_on with | H st =>
    rcases st with ⟨s, t⟩
    have ht_ne : (t.1 : F) ≠ 0 := fun h0 =>
      t.2 ((FaithfulSMul.algebraMap_injective S F (by simpa using h0)) ▸ P.zero_mem)
    have hmk : ιR (Localization.mk s t) = (s : F) / (t.1 : F) := by
      rw [eq_div_iff ht_ne, Localization.mk_eq_mk']
      have hspec : algebraMap S F s = algebraMap S F t.1 * ιR (IsLocalization.mk' R s t) :=
        (IsLocalization.lift_mk'_spec (S := R) (g := algebraMap S F) _ s _ t).mp rfl
      simpa [mul_comm] using hspec.symm
    rw [hmk] at hr
    have hs0 : (s : F) = 0 := (div_eq_zero_iff.mp hr).resolve_right ht_ne
    have hs0' : s = 0 := FaithfulSMul.algebraMap_injective S F (by simpa using hs0)
    subst hs0'
    exact Localization.mk_zero t
  -- If Q ∈ ιR.range, we get a contradiction with I ≤ P
  suffices hQ_in_R : ∃ r : R, ιR r = Q by
    obtain ⟨r, hr⟩ := hQ_in_R
    induction r using Localization.induction_on with | H st =>
    rcases st with ⟨s, t⟩
    have hmul : (t.1 : F) * Q = (s : F) := by
      rw [← hr, Localization.mk_eq_mk']
      exact ((IsLocalization.lift_mk'_spec (S := R) (g := algebraMap S F) _ s _ t).mp rfl).symm
    have htI : t.1 ∈ I := by show (t.1 : F) * Q ∈ S; rw [hmul]; exact s.2
    exact t.2 (hIP htI)
  -- Pick a uniformizer π of R
  obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
  have hπF_ne : ιR π ≠ 0 := fun h0 => hπ_ne (hιR_inj (by simpa using h0))
  -- Show D (ιR π) ≠ 0 (otherwise ιR π ∈ L, contradicting non-unit π)
  have hDπ_ne : D (ιR π) ≠ 0 := by
    intro h0
    -- If D z = 0 for z ∈ F, then every coeff of minpoly (RatFunc L) z has ratFuncDeriv = 0,
    -- hence lies in L, so z is algebraic over L, hence z ∈ L!
    have hz_int : IsIntegral (RatFunc L) (ιR π) :=
      (Algebra.IsAlgebraic.isAlgebraic (ιR π)).isIntegral
    have hmin_deriv : polyMapDeriv (ratFuncDeriv L) (minpoly (RatFunc L) (ιR π)) = 0 := by
      have haev := deriv_aeval_eq (ratFuncDeriv L) D
        (fun a => algExtDeriv_algebraMap (E := F) (ratFuncDeriv L) a) (ιR π) (minpoly (RatFunc L) (ιR π))
      rw [minpoly.aeval, map_zero, h0, mul_zero, add_zero] at haev
      by_contra hne
      have hdvd := minpoly.dvd (RatFunc L) (ιR π) haev.symm
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      have hlt := natDegree_polyMapDeriv_lt_of_monic (ratFuncDeriv L)
        (minpoly.monic hz_int) (minpoly.natDegree_pos hz_int)
      omega
    -- Every coeff a of minpoly has ratFuncDeriv a = 0, so a ∈ L
    have hconst : ∀ a : RatFunc L, ratFuncDeriv L a = 0 → ∃ c : L, a = algebraMap L (RatFunc L) c := by
      intro a ha
      -- Write a = p / q with gcd p q = 1 (use RatFunc.num / RatFunc.denom)
      have ha_eq : a = algebraMap L[X] (RatFunc L) a.num / algebraMap L[X] (RatFunc L) a.denom :=
        (RatFunc.num_div_denom a).symm
      have hden_ne : a.denom ≠ 0 := RatFunc.denom_ne_zero a
      have hden_ne' : algebraMap L[X] (RatFunc L) a.denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr hden_ne
      rw [ha_eq, deriv_div_eq (ratFuncDeriv L) hden_ne', ratFuncDeriv_algebraMap,
        ratFuncDeriv_algebraMap, div_eq_zero_iff] at ha
      have hnum0 : a.num.derivative * a.denom - a.num * a.denom.derivative = 0 := by
        rcases ha with h1 | h2
        · exact IsFractionRing.injective L[X] (RatFunc L) (by simpa [map_sub, map_mul] using h1)
        · exact absurd h2 (pow_ne_zero 2 hden_ne')
      have heq' : a.num.derivative * a.denom = a.num * a.denom.derivative := sub_eq_zero.mp hnum0
      -- Since IsCoprime a.num a.denom, a.denom ∣ a.denom.derivative, so a.denom.derivative = 0
      have hcop : IsCoprime a.num a.denom :=
        (RatFunc.isCoprime_num_denom a)
      have hdvd : a.denom ∣ a.denom.derivative :=
        hcop.symm.dvd_of_dvd_mul_left ⟨a.num.derivative, by rw [mul_comm a.denom, heq', mul_comm]⟩
      have hden_d0 : a.denom.derivative = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd hne
        have hlt := Polynomial.natDegree_derivative_lt (by
          intro h0; exact hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero (p := a.denom) h0, derivative_C]))
        omega
      have hden_deg : a.denom.natDegree = 0 :=
        Polynomial.derivative_eq_zero.mp hden_d0
      have hnum_d0 : a.num.derivative = 0 := by
        rw [hden_d0, mul_zero] at heq'
        exact (mul_eq_zero.mp heq').resolve_right hden_ne
      have hnum_deg : a.num.natDegree = 0 :=
        Polynomial.derivative_eq_zero.mp hnum_d0
      refine ⟨a.num.coeff 0 / a.denom.coeff 0, ?_⟩
      have hnum_eq : a.num = C (a.num.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnum_deg
      have hden_eq : a.denom = C (a.denom.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hden_deg
      conv_lhs => rw [ha_eq, hnum_eq, hden_eq]
      rw [map_div₀]
      rfl
    -- Build polynomial over L having ιR π as root
    have hci : ∀ i, ratFuncDeriv L ((minpoly (RatFunc L) (ιR π)).coeff i) = 0 := fun i => by
      have := congrArg (fun r => r.coeff i) hmin_deriv
      rw [coeff_polyMapDeriv, Polynomial.coeff_zero] at this
      exact this
    let pL : L[X] := ∑ i ∈ (minpoly (RatFunc L) (ιR π)).support,
      monomial i (Classical.choose (hconst _ (hci i)))
    have hpL_map : pL.map (algebraMap L (RatFunc L)) = minpoly (RatFunc L) (ιR π) := by
      ext i
      rw [coeff_map]
      dsimp only [pL]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      by_cases hi : i ∈ (minpoly (RatFunc L) (ιR π)).support
      · rw [Finset.sum_eq_single i]
        · rw [Finsupp.single_eq_same]
          exact (Classical.choose_spec (hconst _ (hci i))).symm
        · intro b _ hbi; simp [hbi]
        · intro h; exact absurd hi h
      · rw [Finset.sum_eq_zero]
        · rw [map_zero, Polynomial.notMem_support_iff.mp hi]
        · intro b hb; simp [show b ≠ i from fun h => hi (h ▸ hb)]
    have hpL_ne : pL ≠ 0 := by
      intro h0; rw [h0, Polynomial.map_zero] at hpL_map
      exact minpoly.ne_zero hz_int hpL_map.symm
    have hroot : aeval (ιR π) pL = 0 := by
      have : aeval (ιR π) pL = aeval (ιR π) (pL.map (algebraMap L (RatFunc L))) := by
        rw [aeval_map_algebraMap]
      rw [this, hpL_map, minpoly.aeval]
    have hπ_algL : IsAlgebraic L (ιR π) := ⟨pL, hpL_ne, hroot⟩
    -- Since L is algebraically closed, ιR π ∈ L^\times, so π is a unit in R, contradicting hπ_irr!
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_isAlgebraic hπ_algL
    have hc_ne : c ≠ 0 := fun h0 => hπF_ne (by rw [hc, h0, map_zero])
    -- c⁻¹ ∈ L ⊆ S ⊆ R, so π * (c⁻¹ : R) = 1, contradicting ¬IsUnit π
    let invS : S := ⟨algebraMap L F c⁻¹,
      (IsScalarTower.algebraMap_apply L L[X] F c⁻¹).symm ▸ isIntegral_algebraMap (R := L[X]) (x := C c⁻¹)⟩
    let invR : R := algebraMap S R invS
    have hmul1 : π * invR = 1 := hιR_inj (by
      rw [map_mul, map_one, hc]
      have hinv : ιR invR = algebraMap L F c⁻¹ := by
        change IsLocalization.lift _ (algebraMap S R invS) = _
        rw [IsLocalization.lift_eq]; rfl
      rw [hinv, ← map_mul, mul_inv_cancel₀ hc_ne, map_one])
    exact hπ_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨invR, hmul1⟩)
  -- Rescaled derivation Dπ := (D (ιR π))⁻¹ • D, so Dπ (ιR π) = 1
  let Dπ : Derivation L F F := (D (ιR π))⁻¹ • D
  have hDπ_pi : Dπ (ιR π) = 1 := by
    change (D (ιR π))⁻¹ * D (ιR π) = 1
    exact inv_mul_cancel₀ hDπ_ne
  -- Helper: every element of F can be written as ιR u * (ιR π)^k (for nonzero) or 0,
  -- and in particular for every z : F there exists M : ℕ with (ιR π)^M * z ∈ ιR.range
  have hclear_denom : ∀ z : F, ∃ M : ℕ, ∃ r : R, ιR r = (ιR π) ^ M * z := by
    intro z
    obtain ⟨⟨num, den⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors S) z
    have hden_ne : (algebraMap S R den.1) ≠ 0 := by
      intro h0
      have h0' : (den.1 : F) = 0 := by
        have := congrArg ιR h0
        simpa [ιR, IsLocalization.lift_eq] using this
      exact nonZeroDivisors.ne_zero den.2 (FaithfulSMul.algebraMap_injective S F (by simpa using h0'))
    obtain ⟨M, u, hden_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hden_ne hπ_irr
    refine ⟨M, algebraMap S R num * (u⁻¹ : Rˣ), ?_⟩
    have hιS : ∀ s : S, ιR (algebraMap S R s) = (s : F) := fun s => by
      change IsLocalization.lift _ (algebraMap S R s) = (s : F)
      rw [IsLocalization.lift_eq]; rfl
    have hdenF : (den.1 : F) = ιR (u : R) * (ιR π) ^ M := by
      rw [← hιS den.1, hden_eq, map_mul, map_pow]
    have huF : ιR (u : R) * ιR ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← map_mul]; simp
    have hden_neF : (den.1 : F) ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero den.2 (FaithfulSMul.algebraMap_injective S F (by simpa using h0))
    rw [map_mul, hιS num]
    have hz' : z * (den.1 : F) = (num : F) := hz
    calc (num : F) * ιR ((u⁻¹ : Rˣ) : R)
        = (z * (ιR (u : R) * (ιR π) ^ M)) * ιR ((u⁻¹ : Rˣ) : R) := by rw [← hdenF, hz']
      _ = (ιR π) ^ M * z * (ιR (u : R) * ιR ((u⁻¹ : Rˣ) : R)) := by ring
      _ = (ιR π) ^ M * z := by rw [huF, mul_one]
  -- Bound pole order of Dπ on R using finite generation of S over L[X]
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (⊤ : Submodule L[X] S)
  obtain ⟨M₀, r₀, hr₀⟩ := hclear_denom (Dπ (algebraMap (RatFunc L) F RatFunc.X))
  have hM_gen : ∀ g ∈ G, ∃ M : ℕ, ∃ r : R, ιR r = (ιR π) ^ M * Dπ (g : F) :=
    fun g _ => hclear_denom (Dπ (g : F))
  choose Mg rg hrg using hM_gen
  let M : ℕ := max M₀ (G.sup fun g => if h : g ∈ G then Mg g h else 0)
  have hDπ_X : ∃ r : R, ιR r = (ιR π) ^ M * Dπ (algebraMap (RatFunc L) F RatFunc.X) := by
    refine ⟨π ^ (M - M₀) * r₀, ?_⟩
    rw [map_mul, map_pow, hr₀, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
  have hDπ_poly : ∀ p : L[X], ∃ r : R, ιR r = (ιR π) ^ M * Dπ (algebraMap L[X] F p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨r₁, hr₁⟩ := ih₁; obtain ⟨r₂, hr₂⟩ := ih₂
      exact ⟨r₁ + r₂, by rw [map_add, hr₁, hr₂, map_add, map_add, mul_add]⟩
    | monomial n c =>
      have hm : algebraMap L[X] F (monomial n c) =
          algebraMap L F c * (algebraMap (RatFunc L) F RatFunc.X) ^ n := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply L L[X] F c,
          IsScalarTower.algebraMap_apply L[X] (RatFunc L) F Polynomial.X]
        rfl
      rw [hm, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_algebraMap, mul_zero,
        add_zero, Derivation.leibniz_pow, smul_eq_mul]
      obtain ⟨rX, hrX⟩ := hDπ_X
      let cS : S := ⟨algebraMap L F c,
        (IsScalarTower.algebraMap_apply L L[X] F c).symm ▸ isIntegral_algebraMap (R := L[X]) (x := C c)⟩
      let xS : S := ⟨algebraMap (RatFunc L) F RatFunc.X,
        (IsScalarTower.algebraMap_apply L[X] (RatFunc L) F Polynomial.X).symm ▸
          isIntegral_algebraMap (R := L[X]) (x := Polynomial.X)⟩
      refine ⟨(n : R) * algebraMap S R cS * (algebraMap S R xS) ^ (n - 1) * rX, ?_⟩
      have hιS : ∀ s : S, ιR (algebraMap S R s) = (s : F) := fun s => by
        change IsLocalization.lift _ (algebraMap S R s) = (s : F)
        rw [IsLocalization.lift_eq]; rfl
      simp only [map_mul, map_pow, map_natCast, hιS, hrX, cS, xS]
      ring
  have hDπ_S : ∀ s : S, ∃ r : R, ιR r = (ιR π) ^ M * Dπ (s : F) := by
    intro s
    have hs : s ∈ Submodule.span L[X] (G : Set S) := by rw [hG]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
    · intro g hg
      have hg' : g ∈ G := Finset.mem_coe.mp hg
      have hle : Mg g hg' ≤ M := by
        have h1 := Finset.le_sup (f := fun x => if h : x ∈ G then Mg x h else 0) hg'
        rw [dif_pos hg'] at h1
        exact le_trans h1 (le_max_right _ _)
      refine ⟨π ^ (M - Mg g hg') * rg g hg', ?_⟩
      rw [map_mul, map_pow, hrg g hg', ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    · exact ⟨0, by simp⟩
    · intro x y _ _ ⟨rx, hrx⟩ ⟨ry, hry⟩
      exact ⟨rx + ry, by rw [map_add, hrx, hry, Subalgebra.coe_add, map_add, mul_add]⟩
    · intro p x _ ⟨rx, hrx⟩
      obtain ⟨rp, hrp⟩ := hDπ_poly p
      have hsmul : ((p • x : S) : F) = algebraMap L[X] F p * (x : F) := by
        rw [Subalgebra.coe_smul, Algebra.smul_def]
      rw [hsmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
      let pS : S := ⟨algebraMap L[X] F p, isIntegral_algebraMap (R := L[X]) (x := p)⟩
      refine ⟨algebraMap S R pS * rx + algebraMap S R x * rp, ?_⟩
      have hιS : ∀ s : S, ιR (algebraMap S R s) = (s : F) := fun s => by
        change IsLocalization.lift _ (algebraMap S R s) = (s : F)
        rw [IsLocalization.lift_eq]; rfl
      simp only [map_add, map_mul, hιS, hrx, hrp, pS]; ring
  have hDπ_R_bound : ∀ y : R, ∃ r : R, ιR r = (ιR π) ^ M * Dπ (ιR y) := by
    intro y
    induction y using Localization.induction_on with | H st =>
    rcases st with ⟨s, t⟩
    have ht_ne : (t.1 : F) ≠ 0 := fun h0 =>
      t.2 ((FaithfulSMul.algebraMap_injective S F (by simpa using h0)) ▸ P.zero_mem)
    have hmk : ιR (Localization.mk s t) = (s : F) / (t.1 : F) := by
      rw [eq_div_iff ht_ne, Localization.mk_eq_mk']
      have hspec : algebraMap S F s = algebraMap S F t.1 * ιR (IsLocalization.mk' R s t) :=
        (IsLocalization.lift_mk'_spec (S := R) (g := algebraMap S F) _ s _ t).mp rfl
      simpa [mul_comm] using hspec.symm
    rw [hmk, deriv_div_eq Dπ ht_ne]
    obtain ⟨rs, hrs⟩ := hDπ_S s
    obtain ⟨rt, hrt⟩ := hDπ_S t.1
    -- t is a unit in R
    have ht_unit : IsUnit (algebraMap S R t.1) := IsLocalization.map_units R t
    obtain ⟨ut, hut⟩ := ht_unit
    refine ⟨(rs * algebraMap S R t.1 - algebraMap S R s * rt) * ((ut⁻¹ : Rˣ) : R) ^ 2, ?_⟩
    have hιS : ∀ a : S, ιR (algebraMap S R a) = (a : F) := fun a => by
      change IsLocalization.lift _ (algebraMap S R a) = (a : F)
      rw [IsLocalization.lift_eq]; rfl
    have hutF : ιR ((ut⁻¹ : Rˣ) : R) = (t.1 : F)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hιS t.1, ← hut, ← map_mul]; simp
    simp only [map_mul, map_sub, map_pow, hιS, hrs, hrt, hutF]
    field_simp [ht_ne]
  -- Residue field R / (π) ≅ L: every x ∈ R can be written as c + π * x₁ with c ∈ L
  have hres : ∀ x : R, ∃ (c : L) (x₁ : R), ιR x = algebraMap L F c + ιR π * ιR x₁ := by
    -- First show S / P is a finite-dimensional L-algebra, hence every s ∈ S is congruent to c ∈ L mod P
    have hP_int_ne : P.comap (algebraMap L[X] S) ≠ ⊥ := by
      -- Since S is integral over L[X] and P ≠ ⊥, pick 0 ≠ a ∈ P and take its minimal polynomial over L[X]
      obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne_bot
      have ha_int : IsIntegral L[X] a := by
        obtain ⟨p, hp_monic, hp_eval⟩ := a.2
        refine ⟨p, hp_monic, ?_⟩
        apply Subtype.ext
        change S.val.toRingHom (Polynomial.eval₂ (algebraMap L[X] S) a p) = 0
        rw [Polynomial.hom_eval₂]
        exact hp_eval
      have hex : ∃ p : L[X][X], p ≠ 0 ∧ aeval a p = 0 := by
        obtain ⟨p, hp_monic, hp_eval⟩ := ha_int
        exact ⟨p, hp_monic.ne_zero, hp_eval⟩
      let n := Nat.find (show ∃ d : ℕ, ∃ p : L[X][X], p ≠ 0 ∧ p.natDegree = d ∧ aeval a p = 0 from
        let ⟨p, hp0, hp⟩ := hex; ⟨p.natDegree, p, hp0, rfl, hp⟩)
      obtain ⟨p, hp0, hpdeg, hpeval⟩ := Nat.find_spec (show ∃ d : ℕ, ∃ p : L[X][X], p ≠ 0 ∧ p.natDegree = d ∧ aeval a p = 0 from
        let ⟨p, hp0, hp⟩ := hex; ⟨p.natDegree, p, hp0, rfl, hp⟩)
      have hp_const_ne : p.coeff 0 ≠ 0 := by
        intro hc0
        have hXdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hc0
        obtain ⟨q, rfl⟩ := hXdvd
        have hq0 : q ≠ 0 := right_ne_zero_of_mul hp0
        have hq_eval : aeval a q = 0 := by
          rw [map_mul, aeval_X] at hpeval
          exact (mul_eq_zero.mp hpeval).resolve_left ha0
        have hq_deg : q.natDegree < n := by
          dsimp only [n]
          rw [← hpdeg, Polynomial.natDegree_X_mul hq0]; omega
        exact Nat.find_min _ hq_deg ⟨q, hq0, rfl, hq_eval⟩
      have hc0_mem : algebraMap L[X] S (p.coeff 0) ∈ P := by
        have hp_split : p = C (p.coeff 0) + Polynomial.X * p.divX := by
          ext k; cases k <;> simp [Polynomial.coeff_divX]
        have h0 := hpeval
        rw [hp_split, map_add, map_mul, aeval_C, aeval_X] at h0
        have heq : algebraMap L[X] S (p.coeff 0) = -(a * aeval a p.divX) :=
          eq_neg_of_add_eq_zero_left h0
        rw [heq]
        exact P.neg_mem (P.mul_mem_right _ haP)
      intro hbot
      have : p.coeff 0 ∈ P.comap (algebraMap L[X] S) := hc0_mem
      rw [hbot, Ideal.mem_bot] at this
      exact hp_const_ne this
    -- Therefore every s ∈ S has a representative c ∈ L mod P (since L is algebraically closed)
    have hS_mod_P : ∀ s : S, ∃ c : L, s - algebraMap L[X] S (C c) ∈ P := by
      letI : Field (S ⧸ P) := Ideal.Quotient.field P
      letI : Algebra L (S ⧸ P) :=
        RingHom.toAlgebra ((Ideal.Quotient.mk P).comp ((algebraMap L[X] S).comp Polynomial.C))
      obtain ⟨q, hq_mem, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_int_ne
      let xRes : S ⧸ P := Ideal.Quotient.mk P (algebraMap L[X] S Polynomial.X)
      have hx_root : aeval xRes q = 0 := by
        have h1 : ∀ p : L[X], aeval xRes p = Ideal.Quotient.mk P (algebraMap L[X] S p) := fun p => by
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
          | monomial n a =>
            rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, aeval_C, map_pow, map_pow,
              map_pow, aeval_X]
            rfl
        rw [h1 q, Ideal.Quotient.eq_zero_iff_mem]
        exact hq_mem
      have hx_alg : IsAlgebraic L xRes := ⟨q, hq0, hx_root⟩
      obtain ⟨c₀, hc₀⟩ := exists_eq_algebraMap_of_isAlgebraic hx_alg
      have hpoly_map : ∀ p : L[X], Ideal.Quotient.mk P (algebraMap L[X] S p) =
          algebraMap L (S ⧸ P) (p.eval c₀) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          rw [RingHom.map_add, RingHom.map_add, Polynomial.eval_add, RingHom.map_add, ih₁, ih₂]
        | monomial n a =>
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            map_mul, map_pow]
          change algebraMap L (S ⧸ P) a * xRes ^ n = _
          rw [hc₀]
      intro s
      obtain ⟨f, hf_monic, hf_eval⟩ := s.2
      let f₀ : L[X] := f.map (Polynomial.evalRingHom c₀)
      have hf₀_monic : f₀.Monic := hf_monic.map (Polynomial.evalRingHom c₀)
      have hs_root : aeval (Ideal.Quotient.mk P s) f₀ = 0 := by
        have h1 : aeval (Ideal.Quotient.mk P s) f₀ =
            Ideal.Quotient.mk P (Polynomial.eval₂ (algebraMap L[X] S) s f) := by
          dsimp only [f₀]
          rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
          refine Polynomial.eval₂_congr ?_ rfl rfl
          exact RingHom.ext fun p => (hpoly_map p).symm
        have h2 : Polynomial.eval₂ (algebraMap L[X] S) s f = 0 := by
          apply Subtype.ext
          change S.val.toRingHom (Polynomial.eval₂ (algebraMap L[X] S) s f) = 0
          rw [Polynomial.hom_eval₂]
          exact hf_eval
        rw [h1, h2, map_zero]
      have hs_alg : IsAlgebraic L (Ideal.Quotient.mk P s) := ⟨f₀, hf₀_monic.ne_zero, hs_root⟩
      obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_isAlgebraic hs_alg
      refine ⟨c, ?_⟩
      have hmk0 : Ideal.Quotient.mk P (s - algebraMap L[X] S (C c)) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hc
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    -- Now lift hS_mod_P to R = Localization.AtPrime P
    intro x
    induction x using Localization.induction_on with | H st =>
    rcases st with ⟨s, t⟩
    obtain ⟨cs, hcs⟩ := hS_mod_P s
    obtain ⟨ct, hct⟩ := hS_mod_P t.1
    have hct_ne : ct ≠ 0 := by
      intro h0; rw [h0, map_zero, map_zero, sub_zero] at hct; exact t.2 hct
    let c := cs / ct
    -- Show s - c * t ∈ P, hence x - c ∈ maximalIdeal R = (π)
    have hstP : s - algebraMap L[X] S (C c) * t.1 ∈ P := by
      have : s - algebraMap L[X] S (C c) * t.1 =
          (s - algebraMap L[X] S (C cs)) - algebraMap L[X] S (C c) * (t.1 - algebraMap L[X] S (C ct)) := by
        have hcc : C c * C ct = C cs := by rw [← map_mul, div_mul_cancel₀ _ hct_ne]
        calc s - algebraMap L[X] S (C c) * t.1
            = (s - algebraMap L[X] S (C cs)) - algebraMap L[X] S (C c) * (t.1 - algebraMap L[X] S (C ct)) +
              (algebraMap L[X] S (C cs) - algebraMap L[X] S (C c * C ct)) := by rw [map_mul]; ring
          _ = _ := by rw [hcc, sub_self, add_zero]
      rw [this]
      exact P.sub_mem hcs (P.mul_mem_left _ hct)
    let cR : R := algebraMap S R (algebraMap L[X] S (C c))
    have hmem_max : Localization.mk s t - cR ∈ IsLocalRing.maximalIdeal R := by
      have heq : Localization.mk s t - cR = Localization.mk (s - algebraMap L[X] S (C c) * t.1) t := by
        apply hιR_inj
        have ht_ne : (t.1 : F) ≠ 0 := fun h0 =>
          t.2 ((FaithfulSMul.algebraMap_injective S F (by simpa using h0)) ▸ P.zero_mem)
        have hmk : ∀ a : S, ιR (Localization.mk a t) = (a : F) / (t.1 : F) := fun a => by
          rw [eq_div_iff ht_ne, Localization.mk_eq_mk']
          have hspec : algebraMap S F a = algebraMap S F t.1 * ιR (IsLocalization.mk' R a t) :=
            (IsLocalization.lift_mk'_spec (S := R) (g := algebraMap S F) _ a _ t).mp rfl
          simpa [mul_comm] using hspec.symm
        have hcR : ιR cR = (algebraMap L[X] S (C c) : F) := by
          change IsLocalization.lift _ (algebraMap S R _) = _; rw [IsLocalization.lift_eq]; rfl
        rw [map_sub, hmk s, hmk _, hcR, Subalgebra.coe_sub, Subalgebra.coe_mul]
        field_simp [ht_ne]
      rw [heq, Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff R P _).mpr hstP)
    have hdvd : π ∣ Localization.mk s t - cR := by
      by_cases h0 : Localization.mk s t - cR = 0
      · rw [h0]; exact dvd_zero π
      · obtain ⟨k, u, hfac⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ_irr
        cases k with
        | zero =>
          rw [pow_zero, mul_one] at hfac
          exact absurd (hfac ▸ u.isUnit) ((IsLocalRing.mem_maximalIdeal _).mp hmem_max)
        | succ k =>
          refine ⟨(u : R) * π ^ k, ?_⟩
          rw [hfac, pow_succ]; ring
    obtain ⟨x₁, hx₁⟩ := hdvd
    refine ⟨c, x₁, ?_⟩
    have h1 : Localization.mk s t = cR + π * x₁ := by rw [← hx₁]; ring
    rw [h1, map_add, map_mul]
    congr 1
    change IsLocalization.lift _ (algebraMap S R (algebraMap L[X] S (C c))) = algebraMap L F c
    rw [IsLocalization.lift_eq]
    exact (IsScalarTower.algebraMap_apply L L[X] F c).symm
  -- By induction on N, expand any x ∈ R as ∑_{k<N} c_k π^k + π^N y
  have hexpand : ∀ (N : ℕ) (x : R), ∃ (p : L[X]) (y : R),
      ιR x = aeval (ιR π) p + (ιR π) ^ N * ιR y := by
    intro N
    induction N with
    | zero => intro x; exact ⟨0, x, by simp⟩
    | succ N ih =>
      intro x
      obtain ⟨p, y, hxy⟩ := ih x
      obtain ⟨c, y₁, hy⟩ := hres y
      refine ⟨p + C c * Polynomial.X ^ N, y₁, ?_⟩
      rw [hxy, hy, map_add, map_mul, aeval_C, map_pow, aeval_X]
      ring
  -- Therefore Dπ preserves R!
  have hDπ_R : ∀ x : R, ∃ r : R, ιR r = Dπ (ιR x) := by
    intro x
    obtain ⟨p, y, hxy⟩ := hexpand (M + 1) x
    obtain ⟨ry, hry⟩ := hDπ_R_bound y
    -- Dπ (aeval (ιR π) p) = aeval (ιR π) p.derivative
    have hDp : Dπ (aeval (ιR π) p) = aeval (ιR π) p.derivative := by
      have := deriv_aeval_eq (0 : Derivation L L L) Dπ (fun a => by simp) (ιR π) p
      have h0 : polyMapDeriv (0 : Derivation L L L) p = 0 := by ext n; simp [coeff_polyMapDeriv]
      rw [h0, map_zero, zero_add, hDπ_pi, mul_one] at this
      exact this
    -- Express aeval (ιR π) p.derivative as ιR r₁
    have hr1 : ∃ r₁ : R, ιR r₁ = aeval (ιR π) p.derivative := by
      let f : L →+* R := (algebraMap S R).comp ((algebraMap L[X] S).comp Polynomial.C)
      refine ⟨Polynomial.eval₂ f π p.derivative, ?_⟩
      have hιf : ∀ c : L, ιR (f c) = algebraMap L F c := fun c => by
        change IsLocalization.lift _ (algebraMap S R (algebraMap L[X] S (C c))) = algebraMap L F c
        rw [IsLocalization.lift_eq]
        exact (IsScalarTower.algebraMap_apply L L[X] F c).symm
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hιf]
    obtain ⟨r₁, hr₁⟩ := hr1
    refine ⟨r₁ + ((M + 1 : ℕ) : R) * π ^ M * y + π * ry, ?_⟩
    rw [hxy, map_add Dπ, hDp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow,
      smul_eq_mul, hDπ_pi, mul_one]
    simp only [map_add, map_mul, map_pow, map_natCast, map_one, hr₁, hry, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    ring
  -- For any nonzero w : F, ιR π * (Dπ w / w) ∈ ιR.range
  have hlogDeriv_R : ∀ w : F, w ≠ 0 → ∃ r : R, ιR r = ιR π * (Dπ w / w) := by
    intro w hw
    obtain ⟨⟨num, den⟩, hw_eq⟩ := IsLocalization.surj (nonZeroDivisors S) w
    dsimp only at hw_eq
    change w * (den.1 : F) = (num : F) at hw_eq
    have hnum_ne : algebraMap S R num ≠ 0 := by
      intro h0
      have hnum0 : (num : F) = 0 := by
        have := congrArg ιR h0; simpa [ιR, IsLocalization.lift_eq] using this
      rw [hnum0] at hw_eq
      have hden_ne : (den.1 : F) ≠ 0 := fun h =>
        nonZeroDivisors.ne_zero den.2 (FaithfulSMul.algebraMap_injective S F (by simpa using h))
      exact hw ((mul_eq_zero.mp hw_eq).resolve_right hden_ne)
    have hden_ne : algebraMap S R den.1 ≠ 0 := by
      intro h0
      have hden0 : (den.1 : F) = 0 := by
        have := congrArg ιR h0; simpa [ιR, IsLocalization.lift_eq] using this
      exact nonZeroDivisors.ne_zero den.2 (FaithfulSMul.algebraMap_injective S F (by simpa using hden0))
    obtain ⟨k₁, u₁, hnum_fac⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hnum_ne hπ_irr
    obtain ⟨k₂, u₂, hden_fac⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hden_ne hπ_irr
    let u : Rˣ := u₁ * u₂⁻¹
    have hw_fac : w = ιR (u : R) * (ιR π) ^ ((k₁ : ℤ) - (k₂ : ℤ)) := by
      have hιS : ∀ a : S, ιR (algebraMap S R a) = (a : F) := fun a => by
        change IsLocalization.lift _ (algebraMap S R a) = (a : F)
        rw [IsLocalization.lift_eq]; rfl
      have h1 : (num : F) = ιR (u₁ : R) * (ιR π) ^ k₁ := by rw [← hιS num, hnum_fac, map_mul, map_pow]
      have h2 : (den.1 : F) = ιR (u₂ : R) * (ιR π) ^ k₂ := by rw [← hιS den.1, hden_fac, map_mul, map_pow]
      have hden_neF : (den.1 : F) ≠ 0 := by rw [h2]; exact mul_ne_zero (fun h0 => by
        have : (u₂ : R) = 0 := hιR_inj (by simpa using h0); exact u₂.ne_zero this) (pow_ne_zero _ hπF_ne)
      rw [(eq_div_iff hden_neF).mpr hw_eq, h1, h2, zpow_sub₀ hπF_ne, zpow_natCast, zpow_natCast]
      have hu_eq : ιR (u : R) = ιR (u₁ : R) / ιR (u₂ : R) := by
        have hu2 : ιR (u₂ : R) ≠ 0 := fun h0 => u₂.ne_zero (hιR_inj (by simpa using h0))
        rw [eq_div_iff hu2, ← map_mul]
        change ιR ((u₁ * u₂⁻¹ * u₂ : Rˣ) : R) = ιR (u₁ : R)
        simp
      rw [hu_eq]; ring
    have hu_ne : ιR (u : R) ≠ 0 := fun h0 => u.ne_zero (hιR_inj (by simpa using h0))
    rw [hw_fac, logDeriv_mul Dπ hu_ne (zpow_ne_zero _ hπF_ne), logDeriv_zpow Dπ hπF_ne, hDπ_pi,
      one_div, mul_add]
    obtain ⟨ru, hru⟩ := hDπ_R (u : R)
    refine ⟨π * ru * ((u⁻¹ : Rˣ) : R) + ((k₁ : ℤ) - (k₂ : ℤ)), ?_⟩
    have hu_inv : ιR ((u⁻¹ : Rˣ) : R) = (ιR (u : R))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left; rw [← map_mul]; simp
    simp only [map_add, map_mul, map_sub, map_natCast, Int.cast_sub, Int.cast_natCast, hru, hu_inv]
    field_simp [hu_ne, hπF_ne]
  -- Therefore ιR π * Dπ Q ∈ ιR.range!
  have hQ_res : ∃ r : R, ιR r = ιR π * Dπ Q := by
    have hDπ_Q : Dπ Q =
        (∑ j : Fin q, algebraMap L F (c j) * (Dπ (v j) / v j)) +
        algebraMap L F lam * (Dπ (algebraMap (RatFunc L) F RatFunc.X) / algebraMap (RatFunc L) F RatFunc.X) := by
      -- Multiply heq by (D (ιR π))⁻¹
      have hDX : D (algebraMap (RatFunc L) F RatFunc.X) = 1 := by
        change algExtDeriv (E := F) (ratFuncDeriv L) (algebraMap (RatFunc L) F RatFunc.X) = 1
        rw [algExtDeriv_algebraMap, ratFuncDeriv_X, map_one]
      have hDπX : Dπ (algebraMap (RatFunc L) F RatFunc.X) = (D (ιR π))⁻¹ := by
        change (D (ιR π))⁻¹ * D (algebraMap (RatFunc L) F RatFunc.X) = _
        rw [hDX, mul_one]
      have hQ' := congrArg ((D (ιR π))⁻¹ * ·) heq
      dsimp only [Dπ]
      rw [hDπX]
      simp only [Derivation.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum] at hQ' ⊢
      convert hQ' using 2
      · refine Finset.sum_congr rfl fun j _ => ?_; ring
      · ring
    rw [hDπ_Q, mul_add, Finset.mul_sum]
    have hX_ne : algebraMap (RatFunc L) F RatFunc.X ≠ 0 := by
      intro h0
      exact RatFunc.X_ne_zero ((algebraMap (RatFunc L) F).injective (by simpa using h0))
    obtain ⟨rX, hrX⟩ := hlogDeriv_R (algebraMap (RatFunc L) F RatFunc.X) hX_ne
    have hv_R : ∀ j : Fin q, ∃ r : R, ιR r = ιR π * (Dπ (v j) / v j) :=
      fun j => hlogDeriv_R (v j) (hv j)
    choose rv hrv using hv_R
    let fL : L →+* R := (algebraMap S R).comp ((algebraMap L[X] S).comp Polynomial.C)
    have hιf : ∀ a : L, ιR (fL a) = algebraMap L F a := fun a => by
      change IsLocalization.lift _ (algebraMap S R (algebraMap L[X] S (C a))) = algebraMap L F a
      rw [IsLocalization.lift_eq]
      exact (IsScalarTower.algebraMap_apply L L[X] F a).symm
    refine ⟨(∑ j : Fin q, fL (c j) * rv j) + fL lam * rX, ?_⟩
    simp only [map_add, map_sum, map_mul, hιf, hrv, hrX]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_; ring
    · ring
  -- Now deduce Q ∈ ιR.range!
  by_cases hQ0 : Q = 0
  · exact ⟨0, by simp [hQ0]⟩
  obtain ⟨⟨num, den⟩, hQ_eq⟩ := IsLocalization.surj (nonZeroDivisors S) Q
  dsimp only at hQ_eq
  change Q * (den.1 : F) = (num : F) at hQ_eq
  have hnum_ne : algebraMap S R num ≠ 0 := by
    intro h0
    have hnum0 : (num : F) = 0 := by
      have := congrArg ιR h0; simpa [ιR, IsLocalization.lift_eq] using this
    rw [hnum0] at hQ_eq
    have hden_ne : (den.1 : F) ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero den.2 (FaithfulSMul.algebraMap_injective S F (by simpa using h))
    exact hQ0 ((mul_eq_zero.mp hQ_eq).resolve_right hden_ne)
  have hden_ne : algebraMap S R den.1 ≠ 0 := by
    intro h0
    have hden0 : (den.1 : F) = 0 := by
      have := congrArg ιR h0; simpa [ιR, IsLocalization.lift_eq] using this
    exact nonZeroDivisors.ne_zero den.2 (FaithfulSMul.algebraMap_injective S F (by simpa using hden0))
  obtain ⟨k₁, u₁, hnum_fac⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hnum_ne hπ_irr
  obtain ⟨k₂, u₂, hden_fac⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hden_ne hπ_irr
  let u : Rˣ := u₁ * u₂⁻¹
  have hιS : ∀ a : S, ιR (algebraMap S R a) = (a : F) := fun a => by
    change IsLocalization.lift _ (algebraMap S R a) = (a : F)
    rw [IsLocalization.lift_eq]; rfl
  have hu_eq : ιR (u : R) = ιR (u₁ : R) / ιR (u₂ : R) := by
    have hu2 : ιR (u₂ : R) ≠ 0 := fun h0 => u₂.ne_zero (hιR_inj (by simpa using h0))
    rw [eq_div_iff hu2, ← map_mul]
    change ιR ((u₁ * u₂⁻¹ * u₂ : Rˣ) : R) = ιR (u₁ : R); simp
  have hQ_fac : Q = ιR (u : R) * (ιR π) ^ ((k₁ : ℤ) - (k₂ : ℤ)) := by
    have h1 : (num : F) = ιR (u₁ : R) * (ιR π) ^ k₁ := by rw [← hιS num, hnum_fac, map_mul, map_pow]
    have h2 : (den.1 : F) = ιR (u₂ : R) * (ιR π) ^ k₂ := by rw [← hιS den.1, hden_fac, map_mul, map_pow]
    have hden_neF : (den.1 : F) ≠ 0 := by
      rw [h2]; exact mul_ne_zero (fun h0 => u₂.ne_zero (hιR_inj (by simpa using h0))) (pow_ne_zero _ hπF_ne)
    rw [(eq_div_iff hden_neF).mpr hQ_eq, h1, h2, zpow_sub₀ hπF_ne, zpow_natCast, zpow_natCast, hu_eq]
    ring
  by_cases hle : k₂ ≤ k₁
  · refine ⟨(u : R) * π ^ (k₁ - k₂), ?_⟩
    rw [map_mul, map_pow, hQ_fac]
    have : (k₁ : ℤ) - (k₂ : ℤ) = ((k₁ - k₂ : ℕ) : ℤ) := by omega
    rw [this, zpow_natCast]
  · -- k₂ > k₁: write p = k₂ - k₁ ≥ 1, derive contradiction!
    exfalso
    let p : ℕ := k₂ - k₁
    have hp_pos : 1 ≤ p := by omega
    have hQp : Q = ιR (u : R) / (ιR π) ^ p := by
      rw [hQ_fac]
      have : (k₁ : ℤ) - (k₂ : ℤ) = -(p : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast, div_eq_mul_inv]
    obtain ⟨ru, hru⟩ := hDπ_R (u : R)
    obtain ⟨rQ, hrQ⟩ := hQ_res
    -- Compute (ιR π)^(p + 1) * Dπ Q in two ways
    have h1 : (ιR π) ^ (p + 1) * Dπ Q = ιR (π ^ p * rQ) := by
      rw [map_mul, map_pow, hrQ, pow_succ, mul_assoc]
    have h2 : (ιR π) ^ (p + 1) * Dπ Q = ιR (π * ru - (p : R) * (u : R)) := by
      rw [hQp, deriv_div_eq Dπ (pow_ne_zero p hπF_ne), Derivation.leibniz_pow, smul_eq_mul,
        hDπ_pi, mul_one]
      simp only [map_sub, map_mul, map_natCast, hru]
      have hpp : (ιR π) ^ p ≠ 0 := pow_ne_zero p hπF_ne
      field_simp [hpp, hπF_ne]
      obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      rw [hp']
      simp [pow_succ]; ring
    have heqR : π ^ p * rQ = π * ru - (p : R) * (u : R) := hιR_inj (h1.symm.trans h2)
    have hp_dvd : π ∣ (p : R) * (u : R) := by
      refine ⟨ru - π ^ (p - 1) * rQ, ?_⟩
      have hmul : π * (π ^ (p - 1) * rQ) = π ^ p * rQ := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp_pos]
      rw [show π * (ru - π ^ (p - 1) * rQ) = π * ru - π * (π ^ (p - 1) * rQ) by ring, hmul, heqR]; ring
    -- (p : R) * (u : R) is a unit in R (since CharZero L and L ⊆ R)
    have hp_unit : IsUnit ((p : R) * (u : R)) := by
      have hpL_ne : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let fL : L →+* R := (algebraMap S R).comp ((algebraMap L[X] S).comp Polynomial.C)
      have hpf : (p : R) = fL (p : L) := by simp [fL]
      have hpU : IsUnit (p : R) := by
        rw [hpf]; exact isUnit_iff_exists_inv.mpr ⟨fL (p : L)⁻¹, by rw [← map_mul, mul_inv_cancel₀ hpL_ne, map_one]⟩
      exact hpU.mul u.isUnit
    exact hπ_irr.not_isUnit (isUnit_of_dvd_unit hp_dvd hp_unit)

/-- Type synonym for `F` with `RatFunc L`-algebra structure twisted by `X ↦ X⁻¹`. -/
def TwistedRatFunc (L : Type*) (F : Type*) := F

instance {F : Type*} [Field F] : Field (TwistedRatFunc L F) := ‹Field F›

instance {F : Type*} [Field F] [Algebra L F] : Algebra L (TwistedRatFunc L F) := ‹Algebra L F›

noncomputable instance {F : Type*} [Field F] [Algebra (RatFunc L) F] :
    Algebra (RatFunc L) (TwistedRatFunc L F) :=
  RingHom.toAlgebra ((algebraMap (RatFunc L) F).comp (ratFuncInvEquiv L).toRingHom)

instance {F : Type*} [Field F] [Algebra L F] [Algebra (RatFunc L) F]
    [IsScalarTower L (RatFunc L) F] :
    IsScalarTower L (RatFunc L) (TwistedRatFunc L F) :=
  IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap L F a = algebraMap (RatFunc L) F ((ratFuncInvEquiv L) (algebraMap L (RatFunc L) a))
    rw [(ratFuncInvEquiv L).commutes, IsScalarTower.algebraMap_apply L (RatFunc L) F]

instance {F : Type*} [Field F] [Algebra (RatFunc L) F] [FiniteDimensional (RatFunc L) F] :
    FiniteDimensional (RatFunc L) (TwistedRatFunc L F) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := RatFunc L) (M := F)
  let stw : Finset (TwistedRatFunc L F) := s
  refine Module.Finite.of_fg_top ⟨stw, ?_⟩
  ext x
  simp only [Submodule.mem_top, iff_true]
  have hx : (x : F) ∈ Submodule.span (RatFunc L) (s : Set F) := by rw [hs]; trivial
  refine Submodule.span_induction
    (p := fun (y : F) _ => (y : TwistedRatFunc L F) ∈ Submodule.span (RatFunc L) (stw : Set (TwistedRatFunc L F)))
    ?_ ?_ ?_ ?_ hx
  · intro y hy; exact Submodule.subset_span hy
  · exact Submodule.zero_mem _
  · intro y z _ _ hy hz; exact Submodule.add_mem _ hy hz
  · intro r y _ hy
    let y' : TwistedRatFunc L F := y
    have hmem : ((ratFuncInvEquiv L) r) • y' ∈ Submodule.span (RatFunc L) (stw : Set (TwistedRatFunc L F)) :=
      Submodule.smul_mem _ ((ratFuncInvEquiv L) r) hy
    have hEq : ((r • y : F) : TwistedRatFunc L F) = ((ratFuncInvEquiv L) r) • y' := by
      rw [Algebra.smul_def, Algebra.smul_def]
      change algebraMap (RatFunc L) F r * y =
        algebraMap (RatFunc L) F ((ratFuncInvEquiv L) ((ratFuncInvEquiv L) r)) * y
      have hinv : (ratFuncInvEquiv L) ((ratFuncInvEquiv L) r) = r := by
        change ((ratFuncInvHom L).comp (ratFuncInvHom L)) r = r
        rw [ratFuncInvHom_comp_self]; rfl
      rw [hinv]
    exact hEq.symm ▸ hmem

/-- Full No-Poles Lemma: if `∂_T Q = ∑ c_j (∂_T v_j / v_j) + λ / T` in a finite extension
`F / L(T)` (`L` algebraically closed, char 0), then `Q ∈ L`. -/
theorem no_poles_lemma {F : Type*} [Field F] [Algebra L F] [Algebra (RatFunc L) F]
    [IsScalarTower L (RatFunc L) F] [FiniteDimensional (RatFunc L) F]
    (Q : F) {q : ℕ} (c : Fin q → L) (v : Fin q → F) (hv : ∀ j, v j ≠ 0) (lam : L)
    (heq : algExtDeriv (E := F) (ratFuncDeriv L) Q =
      (∑ j : Fin q, algebraMap L F (c j) * (algExtDeriv (E := F) (ratFuncDeriv L) (v j) / v j)) +
      algebraMap L F lam * (algebraMap (RatFunc L) F RatFunc.X)⁻¹) :
    ∃ a : L, Q = algebraMap L F a := by
  classical
  letI : Algebra L[X] F := RingHom.toAlgebra ((algebraMap (RatFunc L) F).comp (algebraMap L[X] (RatFunc L)))
  letI : IsScalarTower L[X] (RatFunc L) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower L L[X] F := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L F c = algebraMap (RatFunc L) F (algebraMap L[X] (RatFunc L) (C c))
    rw [IsScalarTower.algebraMap_apply L (RatFunc L) F]; rfl
  -- Part 1: Q is integral over L[X]
  have hQ_int1 : IsIntegral L[X] Q := no_poles_integral Q c v hv lam heq
  -- Part 2: Apply no_poles_integral to TwistedRatFunc L F!
  let D : Derivation L F F := algExtDeriv (E := F) (ratFuncDeriv L)
  let T : F := algebraMap (RatFunc L) F RatFunc.X
  have hT_ne : T ≠ 0 := fun h0 =>
    RatFunc.X_ne_zero ((algebraMap (RatFunc L) F).injective (by simpa [T] using h0))
  -- Under TwistedRatFunc, the extension of ratFuncDeriv L is -(T^2) • D!
  let Dtw : Derivation L (TwistedRatFunc L F) (TwistedRatFunc L F) := (-(T ^ 2)) • D
  have hDtw_eq : Dtw = algExtDeriv (E := TwistedRatFunc L F) (ratFuncDeriv L) := by
    apply algExtDeriv_unique (K := RatFunc L) (E := TwistedRatFunc L F)
    intro f
    -- Both sides are L-derivations on RatFunc L composed with twisted algebraMap, agreeing on X!
    -- Verify on polynomials p ∈ L[X] first, then fractions
    have hpoly : ∀ p : L[X],
        Dtw (algebraMap (RatFunc L) (TwistedRatFunc L F) (algebraMap L[X] (RatFunc L) p)) =
          algebraMap (RatFunc L) (TwistedRatFunc L F) (ratFuncDeriv L (algebraMap L[X] (RatFunc L) p)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | monomial n a =>
        have hmon : algebraMap L[X] (RatFunc L) (monomial n a) =
            algebraMap L (RatFunc L) a * (RatFunc.X : RatFunc L) ^ n := by
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]; rfl
        let Ttw : TwistedRatFunc L F := T⁻¹
        have hXtw : algebraMap (RatFunc L) (TwistedRatFunc L F) (RatFunc.X : RatFunc L) = Ttw := by
          change algebraMap (RatFunc L) F (ratFuncInvHom L RatFunc.X) = T⁻¹
          rw [ratFuncInvHom_X, map_inv₀]
        have hDT : D T = 1 := by
          change algExtDeriv (E := F) (ratFuncDeriv L) (algebraMap (RatFunc L) F RatFunc.X) = 1
          rw [algExtDeriv_algebraMap, ratFuncDeriv_X, map_one]
        have hDtwX : Dtw Ttw = 1 := by
          change -(T ^ 2) * D (T⁻¹) = 1
          rw [deriv_inv_eq D hT_ne, hDT]
          field_simp [hT_ne]
        conv_lhs => rw [hmon]
        rw [map_mul, map_pow, hXtw, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        have hconst : algebraMap (RatFunc L) (TwistedRatFunc L F) (algebraMap L (RatFunc L) a) =
            algebraMap L (TwistedRatFunc L F) a := (IsScalarTower.algebraMap_apply L (RatFunc L) _ a).symm
        rw [hconst, Derivation.map_algebraMap, mul_zero, add_zero, Derivation.leibniz_pow, smul_eq_mul, hDtwX, mul_one]
        rw [ratFuncDeriv_algebraMap, derivative_monomial]
        cases n with
        | zero => simp
        | succ n =>
          have hmon2 : algebraMap L[X] (RatFunc L) (monomial n (a * ((n + 1 : ℕ) : L))) =
              algebraMap L (RatFunc L) a * ((n + 1 : ℕ) : RatFunc L) * (RatFunc.X : RatFunc L) ^ n := by
            simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_natCast]; rfl
          rw [Nat.add_sub_cancel, hmon2, map_mul, map_mul, map_pow, hconst, hXtw, map_natCast, nsmul_eq_mul]
          ring
    have hq_ne : algebraMap L[X] (RatFunc L) f.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr (RatFunc.denom_ne_zero f)
    have hq_neF : algebraMap (RatFunc L) (TwistedRatFunc L F) (algebraMap L[X] (RatFunc L) f.denom) ≠ 0 :=
      fun h0 => hq_ne ((algebraMap (RatFunc L) (TwistedRatFunc L F)).injective (by simpa using h0))
    conv_lhs => rw [← RatFunc.num_div_denom f]
    conv_rhs => rw [← RatFunc.num_div_denom f]
    rw [map_div₀, deriv_div_eq Dtw hq_neF, hpoly f.num, hpoly f.denom, deriv_div_eq (ratFuncDeriv L) hq_ne,
      map_div₀, map_sub, map_mul, map_mul, map_pow]
  let Qtw : TwistedRatFunc L F := Q
  let vtw : Fin q → TwistedRatFunc L F := v
  have hQ_eq_tw : algExtDeriv (E := TwistedRatFunc L F) (ratFuncDeriv L) Qtw =
      (∑ j : Fin q, algebraMap L (TwistedRatFunc L F) (c j) *
        (algExtDeriv (E := TwistedRatFunc L F) (ratFuncDeriv L) (vtw j) / vtw j)) +
      algebraMap L (TwistedRatFunc L F) (-lam) * (algebraMap (RatFunc L) (TwistedRatFunc L F) RatFunc.X)⁻¹ := by
    rw [← hDtw_eq]
    have hXtw : algebraMap (RatFunc L) (TwistedRatFunc L F) RatFunc.X = (T⁻¹ : F) := by
      change algebraMap (RatFunc L) F (ratFuncInvHom L RatFunc.X) = T⁻¹
      rw [ratFuncInvHom_X, map_inv₀]
    rw [hXtw]
    change -(T ^ 2) * D Q = (∑ j : Fin q, algebraMap L F (c j) * ((-(T ^ 2) * D (v j)) / v j)) +
      algebraMap L F (-lam) * (T⁻¹)⁻¹
    rw [inv_inv, heq, mul_add, Finset.mul_sum, map_neg]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_; ring
    · change -(T ^ 2) * (algebraMap L F lam * T⁻¹) = -(algebraMap L F lam) * T
      field_simp [hT_ne]
  have hQ_int2 : @IsIntegral L[X] (TwistedRatFunc L F) _ _
      (RingHom.toAlgebra ((algebraMap (RatFunc L) (TwistedRatFunc L F)).comp (algebraMap L[X] (RatFunc L))))
      Qtw := by
    letI : Algebra L[X] (TwistedRatFunc L F) :=
      RingHom.toAlgebra ((algebraMap (RatFunc L) (TwistedRatFunc L F)).comp (algebraMap L[X] (RatFunc L)))
    letI : IsScalarTower L[X] (RatFunc L) (TwistedRatFunc L F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : IsScalarTower L L[X] (TwistedRatFunc L F) := IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap L (TwistedRatFunc L F) c =
        algebraMap (RatFunc L) (TwistedRatFunc L F) (algebraMap L[X] (RatFunc L) (C c))
      rw [IsScalarTower.algebraMap_apply L (RatFunc L) (TwistedRatFunc L F)]; rfl
    exact no_poles_integral (F := TwistedRatFunc L F) Qtw c vtw hv (-lam) hQ_eq_tw
  -- Part 3: Every coefficient of minpoly (RatFunc L) Q lies in L[X] AND its σ-image lies in L[X],
  -- hence lies in L!
  have hQ_intK : IsIntegral (RatFunc L) Q := (Algebra.IsAlgebraic.isAlgebraic Q).isIntegral
  have hcoeff1 : ∀ i, ∃ p : L[X], (minpoly (RatFunc L) Q).coeff i = algebraMap L[X] (RatFunc L) p := by
    -- Since Q is integral over L[X] and L[X] is integrally closed (PID/UFD), minpoly (RatFunc L) Q has coeffs in L[X]
    have hmin_eq := minpoly.isIntegrallyClosed_eq_field_fractions' (R := L[X]) (K := RatFunc L) hQ_int1
    intro i
    refine ⟨(minpoly L[X] Q).coeff i, ?_⟩
    rw [hmin_eq, Polynomial.coeff_map]
  have hcoeff2 : ∀ i, ∃ q : L[X],
      ratFuncInvHom L ((minpoly (RatFunc L) Q).coeff i) = algebraMap L[X] (RatFunc L) q := by
    letI algLtw : Algebra L[X] (TwistedRatFunc L F) :=
      RingHom.toAlgebra ((algebraMap (RatFunc L) (TwistedRatFunc L F)).comp (algebraMap L[X] (RatFunc L)))
    letI : IsScalarTower L[X] (RatFunc L) (TwistedRatFunc L F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hmin_eq2 := minpoly.isIntegrallyClosed_eq_field_fractions' (R := L[X]) (K := RatFunc L) hQ_int2
    -- Relate minpoly (RatFunc L) (Q : TwistedRatFunc L F) to (minpoly (RatFunc L) Q).map (ratFuncInvHom L)
    have hmin_tw : minpoly (RatFunc L) Qtw =
        (minpoly (RatFunc L) Q).map (ratFuncInvHom L).toRingHom := by
      symm
      refine minpoly.eq_of_irreducible_of_monic ?_ ?_ ?_
      · exact (minpoly.irreducible hQ_intK).map (Polynomial.mapEquiv (ratFuncInvEquiv L).toRingEquiv)
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap (RatFunc L) (TwistedRatFunc L F)).comp (ratFuncInvHom L).toRingHom =
            algebraMap (RatFunc L) F := by
          ext f
          change algebraMap (RatFunc L) F ((ratFuncInvHom L) ((ratFuncInvHom L) f)) =
            algebraMap (RatFunc L) F f
          have hinv : (ratFuncInvHom L) ((ratFuncInvHom L) f) = f := by
            change ((ratFuncInvHom L).comp (ratFuncInvHom L)) f = f
            rw [ratFuncInvHom_comp_self]; rfl
          rw [hinv]
        change Polynomial.eval₂ ((algebraMap (RatFunc L) (TwistedRatFunc L F)).comp (ratFuncInvHom L).toRingHom) Q
            (minpoly (RatFunc L) Q) = 0
        rw [hcomp]
        exact minpoly.aeval (RatFunc L) Q
      · exact (minpoly.monic hQ_intK).map _
    intro i
    refine ⟨(@minpoly L[X] (TwistedRatFunc L F) _ _ algLtw Qtw).coeff i, ?_⟩
    have h1 := congrArg (fun r => r.coeff i) hmin_eq2
    rw [hmin_tw, Polynomial.coeff_map, Polynomial.coeff_map] at h1
    exact h1
  -- Therefore every coefficient of minpoly (RatFunc L) Q lies in L!
  have hcoeffL : ∀ i, ∃ a : L, (minpoly (RatFunc L) Q).coeff i = algebraMap L (RatFunc L) a := by
    intro i
    obtain ⟨p, hp⟩ := hcoeff1 i
    obtain ⟨q, hq⟩ := hcoeff2 i
    rw [hp] at hq
    obtain ⟨a, ha⟩ := poly_eq_C_of_ratFuncInv_mem p ⟨q, hq⟩
    exact ⟨a, by rw [hp, ha]; rfl⟩
  let pL : L[X] := ∑ i ∈ (minpoly (RatFunc L) Q).support, monomial i (Classical.choose (hcoeffL i))
  have hpL_map : pL.map (algebraMap L (RatFunc L)) = minpoly (RatFunc L) Q := by
    ext i
    rw [coeff_map]
    dsimp only [pL]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hi : i ∈ (minpoly (RatFunc L) Q).support
    · rw [Finset.sum_eq_single i]
      · rw [Finsupp.single_eq_same]; exact (Classical.choose_spec (hcoeffL i)).symm
      · intro b _ hbi; simp [hbi]
      · intro h; exact absurd hi h
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, Polynomial.notMem_support_iff.mp hi]
      · intro b hb; simp [show b ≠ i from fun h => hi (h ▸ hb)]
  have hpL_ne : pL ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hpL_map
    exact minpoly.ne_zero hQ_intK hpL_map.symm
  have hQ_root : aeval Q pL = 0 := by
    have : aeval Q pL = aeval Q (pL.map (algebraMap L (RatFunc L))) := by rw [aeval_map_algebraMap]
    rw [this, hpL_map, minpoly.aeval]
  have hQ_algL : IsAlgebraic L Q := ⟨pL, hpL_ne, hQ_root⟩
  exact exists_eq_algebraMap_of_isAlgebraic hQ_algL

end NoPoles

/-! ## Section 4: Rational Function Residue Cancellation (Degree Argument) -/

section RatFuncResidue

variable {L : Type*} [Field L] [IsAlgClosed L] [CharZero L] [Algebra ℂ L]

/-- Key degree lemma: if `∑ γ ∈ S, b γ / (X - γ) = C_0` in `RatFunc L`, then `C_0 = 0`. -/
lemma const_eq_zero_of_eq_sum_simple_poles (S : Finset L) (b : L → L) (C₀ : L)
    (heq : ∑ γ ∈ S, algebraMap L (RatFunc L) (b γ) / (RatFunc.X - algebraMap L (RatFunc L) γ) =
      algebraMap L (RatFunc L) C₀) :
    C₀ = 0 := by
  classical
  by_cases hS : S = ∅
  · subst hS; simp only [Finset.sum_empty] at heq
    exact (algebraMap L (RatFunc L)).injective (by simpa using heq.symm)
  -- Multiply both sides by P = ∏ γ ∈ S, (X - C γ) ∈ L[X]
  let P : L[X] := ∏ γ ∈ S, (Polynomial.X - C γ)
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic S _ fun γ _ => Polynomial.monic_X_sub_C γ
  have hP_deg : P.natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun γ _ => Polynomial.monic_X_sub_C γ)]
    simp [Polynomial.natDegree_X_sub_C]
  have hpoly_eq : (∑ γ ∈ S, C (b γ) * ∏ δ ∈ S.erase γ, (Polynomial.X - C δ)) = C C₀ * P := by
    apply IsFractionRing.injective L[X] (RatFunc L)
    rw [map_sum, map_mul]
    change _ = algebraMap L (RatFunc L) C₀ * algebraMap L[X] (RatFunc L) P
    rw [← heq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [map_mul, RatFunc.algebraMap_C, map_prod]
    have hP_split : algebraMap L[X] (RatFunc L) P =
        (RatFunc.X - algebraMap L (RatFunc L) γ) *
        ∏ δ ∈ S.erase γ, (RatFunc.X - algebraMap L (RatFunc L) δ) := by
      simp only [P, map_prod, map_sub, RatFunc.algebraMap_C]
      rw [← Finset.mul_prod_erase S _ hγ]; rfl
    have hne : (RatFunc.X : RatFunc L) - algebraMap L (RatFunc L) γ ≠ 0 := by
      intro h0
      have h1 : algebraMap L[X] (RatFunc L) (Polynomial.X - C γ) = 0 := by
        simpa [map_sub, RatFunc.algebraMap_C] using h0
      have h2 := IsFractionRing.injective L[X] (RatFunc L) (h1.trans (map_zero _).symm)
      exact Polynomial.X_sub_C_ne_zero γ h2
    rw [hP_split, div_mul_eq_mul_div, mul_comm (RatFunc.X - algebraMap L (RatFunc L) γ),
      ← mul_assoc, mul_div_cancel_right₀ _ hne]
    simp [map_sub, RatFunc.algebraMap_C]
  by_contra hC0
  -- RHS has natDegree = S.card, while LHS has natDegree < S.card
  have hrhs_deg : (C C₀ * P).natDegree = S.card := by
    rw [Polynomial.natDegree_C_mul hC0, hP_deg]
  have hlhs_deg : (∑ γ ∈ S, C (b γ) * ∏ δ ∈ S.erase γ, (Polynomial.X - C δ)).natDegree < S.card := by
    have hS_pos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le S _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨hS_pos, fun γ hγ => ?_⟩
    have hprod_monic : (∏ δ ∈ S.erase γ, (Polynomial.X - C δ)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun δ _ => Polynomial.monic_X_sub_C δ
    have hprod_deg : (∏ δ ∈ S.erase γ, (Polynomial.X - C δ)).natDegree = S.card - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun δ _ => Polynomial.monic_X_sub_C δ)]
      simp [Polynomial.natDegree_X_sub_C, Finset.card_erase_of_mem hγ]
    by_cases hb : b γ = 0
    · simp [hb, hS_pos]
    · dsimp only [Function.comp_apply]
      rw [Polynomial.natDegree_C_mul hb, hprod_deg]; omega
  rw [hpoly_eq, hrhs_deg] at hlhs_deg
  exact lt_irrefl _ hlhs_deg

/-- Factor any nonzero polynomial `p ∈ L[X]` (`L` algebraically closed) as
`C p.leadingCoeff * ∏ γ ∈ p.roots.toFinset, (X - C γ) ^ (p.roots.count γ)`. -/
lemma poly_eq_leadingCoeff_mul_prod_roots [DecidableEq L] {p : L[X]} (hp : p ≠ 0) :
    p = C p.leadingCoeff * ∏ γ ∈ p.roots.toFinset, (Polynomial.X - C γ) ^ (p.roots.count γ) := by
  have _ := hp
  have hroots : Multiset.card p.roots = p.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots]
  congr 1
  exact Finset.prod_multiset_map_count p.roots (fun γ => Polynomial.X - C γ)

/-- Logarithmic derivative of a nonzero polynomial in `RatFunc L` under a derivation `D_T`
extending `D : Derivation ℂ L L` with `D_T X = w ∈ L` (log case). -/
lemma logDeriv_poly_log_case [DecidableEq L] (D : Derivation ℂ L L) (D_T : Derivation ℂ (RatFunc L) (RatFunc L))
    (hext : ∀ a : L, D_T (algebraMap L (RatFunc L) a) = algebraMap L (RatFunc L) (D a))
    (w : L) (hX : D_T RatFunc.X = algebraMap L (RatFunc L) w)
    {p : L[X]} (hp : p ≠ 0) :
    D_T (algebraMap L[X] (RatFunc L) p) / algebraMap L[X] (RatFunc L) p =
      algebraMap L (RatFunc L) (D p.leadingCoeff / p.leadingCoeff) +
      ∑ γ ∈ p.roots.toFinset,
        algebraMap L (RatFunc L) ((p.roots.count γ : L) * (w - D γ)) /
          (RatFunc.X - algebraMap L (RatFunc L) γ) := by
  have hfac := poly_eq_leadingCoeff_mul_prod_roots hp
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlc_ne' : algebraMap L (RatFunc L) p.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap L (RatFunc L)).injective).mpr hlc_ne
  have hlin_ne : ∀ γ : L, (RatFunc.X : RatFunc L) - algebraMap L (RatFunc L) γ ≠ 0 := fun γ h0 => by
    have h1 : algebraMap L[X] (RatFunc L) (Polynomial.X - C γ) = 0 := by
      simpa [map_sub, RatFunc.algebraMap_C] using h0
    exact Polynomial.X_sub_C_ne_zero γ (IsFractionRing.injective L[X] (RatFunc L) (by simpa using h1))
  conv_lhs => rw [hfac]
  rw [map_mul, map_prod]
  have hprod_ne : (∏ γ ∈ p.roots.toFinset, algebraMap L[X] (RatFunc L) ((Polynomial.X - C γ) ^ p.roots.count γ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun γ _ => by
      rw [map_pow, map_sub, RatFunc.algebraMap_C]; exact pow_ne_zero _ (hlin_ne γ)
  change D_T (algebraMap L (RatFunc L) p.leadingCoeff * _) /
      (algebraMap L (RatFunc L) p.leadingCoeff * _) = _
  rw [logDeriv_mul D_T hlc_ne' hprod_ne, hext, ← map_div₀]
  congr 1
  rw [logDeriv_prod D_T _ _ (fun γ _ => by
    rw [map_pow, map_sub, RatFunc.algebraMap_C]; exact pow_ne_zero _ (hlin_ne γ))]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_pow, map_sub, RatFunc.algebraMap_C]
  change D_T ((RatFunc.X - algebraMap L (RatFunc L) γ) ^ p.roots.count γ) /
    (RatFunc.X - algebraMap L (RatFunc L) γ) ^ p.roots.count γ = _
  rw [logDeriv_pow D_T (hlin_ne γ), map_sub, hX, hext, ← map_sub, map_mul, map_natCast, mul_div_assoc]

/-- Logarithmic derivative of a nonzero polynomial in `RatFunc L` under a derivation `D_T`
extending `D : Derivation ℂ L L` with `D_T X = u * X` (exp case). -/
lemma logDeriv_poly_exp_case [DecidableEq L] (D : Derivation ℂ L L) (D_T : Derivation ℂ (RatFunc L) (RatFunc L))
    (hext : ∀ a : L, D_T (algebraMap L (RatFunc L) a) = algebraMap L (RatFunc L) (D a))
    (u : L) (hX : D_T RatFunc.X = algebraMap L (RatFunc L) u * RatFunc.X)
    {p : L[X]} (hp : p ≠ 0) :
    D_T (algebraMap L[X] (RatFunc L) p) / algebraMap L[X] (RatFunc L) p =
      algebraMap L (RatFunc L) (D p.leadingCoeff / p.leadingCoeff + (p.natDegree : L) * u) +
      ∑ γ ∈ p.roots.toFinset,
        algebraMap L (RatFunc L) ((p.roots.count γ : L) * (u * γ - D γ)) /
          (RatFunc.X - algebraMap L (RatFunc L) γ) := by
  have hfac := poly_eq_leadingCoeff_mul_prod_roots hp
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlc_ne' : algebraMap L (RatFunc L) p.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap L (RatFunc L)).injective).mpr hlc_ne
  have hlin_ne : ∀ γ : L, (RatFunc.X : RatFunc L) - algebraMap L (RatFunc L) γ ≠ 0 := fun γ h0 => by
    have h1 : algebraMap L[X] (RatFunc L) (Polynomial.X - C γ) = 0 := by
      simpa [map_sub, RatFunc.algebraMap_C] using h0
    exact Polynomial.X_sub_C_ne_zero γ (IsFractionRing.injective L[X] (RatFunc L) (by simpa using h1))
  have hdeg_sum : (∑ γ ∈ p.roots.toFinset, p.roots.count γ) = p.natDegree := by
    rw [Multiset.toFinset_sum_count_eq]
    exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
  conv_lhs => rw [hfac]
  rw [map_mul, map_prod]
  have hprod_ne : (∏ γ ∈ p.roots.toFinset, algebraMap L[X] (RatFunc L) ((Polynomial.X - C γ) ^ p.roots.count γ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun γ _ => by
      rw [map_pow, map_sub, RatFunc.algebraMap_C]; exact pow_ne_zero _ (hlin_ne γ)
  change D_T (algebraMap L (RatFunc L) p.leadingCoeff * _) /
      (algebraMap L (RatFunc L) p.leadingCoeff * _) = _
  rw [logDeriv_mul D_T hlc_ne' hprod_ne, hext, ← map_div₀]
  rw [logDeriv_prod D_T _ _ (fun γ _ => by
    rw [map_pow, map_sub, RatFunc.algebraMap_C]; exact pow_ne_zero _ (hlin_ne γ))]
  have hterm : ∀ γ ∈ p.roots.toFinset,
      D_T (algebraMap L[X] (RatFunc L) ((Polynomial.X - C γ) ^ p.roots.count γ)) /
        algebraMap L[X] (RatFunc L) ((Polynomial.X - C γ) ^ p.roots.count γ) =
      algebraMap L (RatFunc L) ((p.roots.count γ : L) * u) +
      algebraMap L (RatFunc L) ((p.roots.count γ : L) * (u * γ - D γ)) /
        (RatFunc.X - algebraMap L (RatFunc L) γ) := by
    intro γ _
    rw [map_pow, map_sub, RatFunc.algebraMap_C]
    change D_T ((RatFunc.X - algebraMap L (RatFunc L) γ) ^ p.roots.count γ) /
      (RatFunc.X - algebraMap L (RatFunc L) γ) ^ p.roots.count γ = _
    rw [logDeriv_pow D_T (hlin_ne γ), map_sub, hX, hext]
    have hlin : (algebraMap L (RatFunc L) u * RatFunc.X - algebraMap L (RatFunc L) (D γ)) /
        (RatFunc.X - algebraMap L (RatFunc L) γ) =
        algebraMap L (RatFunc L) u +
        algebraMap L (RatFunc L) (u * γ - D γ) / (RatFunc.X - algebraMap L (RatFunc L) γ) := by
      have hne := hlin_ne γ
      simp only [map_sub, map_mul]
      field_simp [hne]
      ring
    rw [hlin, mul_add, map_mul, map_mul, map_natCast, mul_div_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← map_sum, ← Finset.sum_mul,
    ← Nat.cast_sum, hdeg_sum, ← add_assoc, ← map_add]

/-- Log-case residue cancellation in `RatFunc L`: if `∑ c_j (D_T N_j / N_j) = rhs ∈ L`,
then `∑ c_j (D a_j / a_j) = rhs` where `a_j = N_j.num.leadingCoeff / N_j.denom.leadingCoeff ∈ L^\times`. -/
lemma ratFunc_logDeriv_cancel_log (D : Derivation ℂ L L) (D_T : Derivation ℂ (RatFunc L) (RatFunc L))
    (hext : ∀ a : L, D_T (algebraMap L (RatFunc L) a) = algebraMap L (RatFunc L) (D a))
    (w : L) (hX : D_T RatFunc.X = algebraMap L (RatFunc L) w)
    {q : ℕ} (c : Fin q → L) (N : Fin q → RatFunc L) (hN : ∀ j, N j ≠ 0) (rhs : L)
    (heq : ∑ j : Fin q, algebraMap L (RatFunc L) (c j) * (D_T (N j) / N j) =
      algebraMap L (RatFunc L) rhs) :
    let a : Fin q → L := fun j => (N j).num.leadingCoeff / (N j).denom.leadingCoeff
    (∀ j, a j ≠ 0) ∧
    ∑ j : Fin q, c j * (D (a j) / a j) = rhs := by
  classical
  intro a
  have hnum_ne : ∀ j, (N j).num ≠ 0 := fun j => RatFunc.num_ne_zero (hN j)
  have hden_ne : ∀ j, (N j).denom ≠ 0 := fun j => RatFunc.denom_ne_zero (N j)
  have ha_ne : ∀ j, a j ≠ 0 := fun j =>
    div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hnum_ne j))
      (Polynomial.leadingCoeff_ne_zero.mpr (hden_ne j))
  refine ⟨ha_ne, ?_⟩
  -- Collect all roots into a single Finset S
  let S : Finset L := Finset.univ.biUnion fun j : Fin q =>
    (N j).num.roots.toFinset ∪ (N j).denom.roots.toFinset
  let b : L → L := fun γ =>
    ∑ j : Fin q, c j *
      (((N j).num.roots.count γ : L) - ((N j).denom.roots.count γ : L)) * (w - D γ)
  have hsum_eq : ∑ γ ∈ S, algebraMap L (RatFunc L) (b γ) / (RatFunc.X - algebraMap L (RatFunc L) γ) =
      algebraMap L (RatFunc L) (rhs - ∑ j : Fin q, c j * (D (a j) / a j)) := by
    -- Expand each D_T (N j) / N j = D_T num / num - D_T denom / denom
    have hNj : ∀ j : Fin q, D_T (N j) / N j =
        algebraMap L (RatFunc L) (D (a j) / a j) +
        ∑ γ ∈ S, algebraMap L (RatFunc L)
          ((((N j).num.roots.count γ : L) - ((N j).denom.roots.count γ : L)) * (w - D γ)) /
          (RatFunc.X - algebraMap L (RatFunc L) γ) := by
      intro j
      have hdiv : N j = algebraMap L[X] (RatFunc L) (N j).num / algebraMap L[X] (RatFunc L) (N j).denom :=
        (RatFunc.num_div_denom (N j)).symm
      have h1 : algebraMap L[X] (RatFunc L) (N j).num ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr (hnum_ne j)
      have h2 : algebraMap L[X] (RatFunc L) (N j).denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr (hden_ne j)
      conv_lhs => rw [hdiv]
      rw [logDeriv_div D_T h1 h2, logDeriv_poly_log_case D D_T hext w hX (hnum_ne j),
        logDeriv_poly_log_case D D_T hext w hX (hden_ne j)]
      have hDa : D (a j) / a j =
          D (N j).num.leadingCoeff / (N j).num.leadingCoeff -
          D (N j).denom.leadingCoeff / (N j).denom.leadingCoeff :=
        logDeriv_div D (Polynomial.leadingCoeff_ne_zero.mpr (hnum_ne j))
          (Polynomial.leadingCoeff_ne_zero.mpr (hden_ne j))
      rw [hDa, map_sub]
      -- Extend both sums to S
      have hS1 : (N j).num.roots.toFinset ⊆ S :=
        Finset.Subset.trans Finset.subset_union_left
          (Finset.subset_biUnion_of_mem (u := fun j => (N j).num.roots.toFinset ∪ (N j).denom.roots.toFinset)
            (Finset.mem_univ j))
      have hS2 : (N j).denom.roots.toFinset ⊆ S :=
        Finset.Subset.trans Finset.subset_union_right
          (Finset.subset_biUnion_of_mem (u := fun j => (N j).num.roots.toFinset ∪ (N j).denom.roots.toFinset)
            (Finset.mem_univ j))
      rw [Finset.sum_subset hS1 (fun γ _ hγ => by
            have : (N j).num.roots.count γ = 0 := Multiset.count_eq_zero.mpr (by simpa using hγ)
            rw [this]; simp),
          Finset.sum_subset hS2 (fun γ _ hγ => by
            have : (N j).denom.roots.count γ = 0 := Multiset.count_eq_zero.mpr (by simpa using hγ)
            rw [this]; simp)]
      rw [show ∀ x y z u : RatFunc L, (x + y) - (z + u) = (x - z) + (y - u) by intros; ring]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← sub_div, ← map_sub]
      congr 2; ring
    have htot := heq
    simp_rw [hNj, mul_add, Finset.sum_add_distrib] at htot
    have hconst_sum : (∑ j : Fin q, algebraMap L (RatFunc L) (c j) * algebraMap L (RatFunc L) (D (a j) / a j)) =
        algebraMap L (RatFunc L) (∑ j : Fin q, c j * (D (a j) / a j)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
    rw [hconst_sum] at htot
    have hpole_sum : (∑ j : Fin q, algebraMap L (RatFunc L) (c j) *
        ∑ γ ∈ S, algebraMap L (RatFunc L)
          ((((N j).num.roots.count γ : L) - ((N j).denom.roots.count γ : L)) * (w - D γ)) /
          (RatFunc.X - algebraMap L (RatFunc L) γ)) =
        ∑ γ ∈ S, algebraMap L (RatFunc L) (b γ) / (RatFunc.X - algebraMap L (RatFunc L) γ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [b, map_sum]
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc', div_eq_mul_inv, ← map_mul]
      congr 2; ring
    rw [hpole_sum] at htot
    rw [map_sub]
    linear_combination htot
  have h0 := const_eq_zero_of_eq_sum_simple_poles S b _ hsum_eq
  exact (sub_eq_zero.mp h0).symm

/-- Exp-case residue cancellation in `RatFunc L`: if `∑ c_j (D_T N_j / N_j) = rhs ∈ L`,
then `∑ c_j (D a_j / a_j) + α * u = rhs` where `α = ∑ c_j * (deg num_j - deg denom_j) ∈ L`. -/
lemma ratFunc_logDeriv_cancel_exp (D : Derivation ℂ L L) (D_T : Derivation ℂ (RatFunc L) (RatFunc L))
    (hext : ∀ a : L, D_T (algebraMap L (RatFunc L) a) = algebraMap L (RatFunc L) (D a))
    (u : L) (hX : D_T RatFunc.X = algebraMap L (RatFunc L) u * RatFunc.X)
    {q : ℕ} (c : Fin q → L) (N : Fin q → RatFunc L) (hN : ∀ j, N j ≠ 0) (rhs : L)
    (heq : ∑ j : Fin q, algebraMap L (RatFunc L) (c j) * (D_T (N j) / N j) =
      algebraMap L (RatFunc L) rhs) :
    let a : Fin q → L := fun j => (N j).num.leadingCoeff / (N j).denom.leadingCoeff
    let α : L := ∑ j : Fin q, c j * (((N j).num.natDegree : L) - ((N j).denom.natDegree : L))
    (∀ j, a j ≠ 0) ∧
    ∑ j : Fin q, c j * (D (a j) / a j) + α * u = rhs := by
  classical
  intro a α
  have hnum_ne : ∀ j, (N j).num ≠ 0 := fun j => RatFunc.num_ne_zero (hN j)
  have hden_ne : ∀ j, (N j).denom ≠ 0 := fun j => RatFunc.denom_ne_zero (N j)
  have ha_ne : ∀ j, a j ≠ 0 := fun j =>
    div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hnum_ne j))
      (Polynomial.leadingCoeff_ne_zero.mpr (hden_ne j))
  refine ⟨ha_ne, ?_⟩
  let S : Finset L := Finset.univ.biUnion fun j : Fin q =>
    (N j).num.roots.toFinset ∪ (N j).denom.roots.toFinset
  let b : L → L := fun γ =>
    ∑ j : Fin q, c j *
      (((N j).num.roots.count γ : L) - ((N j).denom.roots.count γ : L)) * (u * γ - D γ)
  have hsum_eq : ∑ γ ∈ S, algebraMap L (RatFunc L) (b γ) / (RatFunc.X - algebraMap L (RatFunc L) γ) =
      algebraMap L (RatFunc L) (rhs - (∑ j : Fin q, c j * (D (a j) / a j) +
        α * u)) := by
    have hNj : ∀ j : Fin q, D_T (N j) / N j =
        algebraMap L (RatFunc L) (D (a j) / a j + (((N j).num.natDegree : L) - ((N j).denom.natDegree : L)) * u) +
        ∑ γ ∈ S, algebraMap L (RatFunc L)
          ((((N j).num.roots.count γ : L) - ((N j).denom.roots.count γ : L)) * (u * γ - D γ)) /
          (RatFunc.X - algebraMap L (RatFunc L) γ) := by
      intro j
      have hdiv : N j = algebraMap L[X] (RatFunc L) (N j).num / algebraMap L[X] (RatFunc L) (N j).denom :=
        (RatFunc.num_div_denom (N j)).symm
      have h1 : algebraMap L[X] (RatFunc L) (N j).num ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr (hnum_ne j)
      have h2 : algebraMap L[X] (RatFunc L) (N j).denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective L[X] (RatFunc L))).mpr (hden_ne j)
      conv_lhs => rw [hdiv]
      rw [logDeriv_div D_T h1 h2, logDeriv_poly_exp_case D D_T hext u hX (hnum_ne j),
        logDeriv_poly_exp_case D D_T hext u hX (hden_ne j)]
      have hDa : D (a j) / a j =
          D (N j).num.leadingCoeff / (N j).num.leadingCoeff -
          D (N j).denom.leadingCoeff / (N j).denom.leadingCoeff :=
        logDeriv_div D (Polynomial.leadingCoeff_ne_zero.mpr (hnum_ne j))
          (Polynomial.leadingCoeff_ne_zero.mpr (hden_ne j))
      have hS1 : (N j).num.roots.toFinset ⊆ S :=
        Finset.Subset.trans Finset.subset_union_left
          (Finset.subset_biUnion_of_mem (u := fun j => (N j).num.roots.toFinset ∪ (N j).denom.roots.toFinset)
            (Finset.mem_univ j))
      have hS2 : (N j).denom.roots.toFinset ⊆ S :=
        Finset.Subset.trans Finset.subset_union_right
          (Finset.subset_biUnion_of_mem (u := fun j => (N j).num.roots.toFinset ∪ (N j).denom.roots.toFinset)
            (Finset.mem_univ j))
      rw [Finset.sum_subset hS1 (fun γ _ hγ => by
            have : (N j).num.roots.count γ = 0 := Multiset.count_eq_zero.mpr (by simpa using hγ)
            rw [this]; simp),
          Finset.sum_subset hS2 (fun γ _ hγ => by
            have : (N j).denom.roots.count γ = 0 := Multiset.count_eq_zero.mpr (by simpa using hγ)
            rw [this]; simp)]
      rw [show ∀ x y z u : RatFunc L, (x + y) - (z + u) = (x - z) + (y - u) by intros; ring]
      congr 1
      · rw [← map_sub]; congr 1; rw [hDa]; ring
      · rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← sub_div, ← map_sub]
        congr 2; ring
    have htot := heq
    simp_rw [hNj, mul_add, Finset.sum_add_distrib] at htot
    have hconst_sum : (∑ j : Fin q, algebraMap L (RatFunc L) (c j) *
        algebraMap L (RatFunc L) (D (a j) / a j + (((N j).num.natDegree : L) - ((N j).denom.natDegree : L)) * u)) =
        algebraMap L (RatFunc L) (∑ j : Fin q, c j * (D (a j) / a j) +
          α * u) := by
      simp only [α, map_add, map_sum, map_mul, map_sub, map_natCast, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hconst_sum] at htot
    have hpole_sum : (∑ j : Fin q, algebraMap L (RatFunc L) (c j) *
        ∑ γ ∈ S, algebraMap L (RatFunc L)
          ((((N j).num.roots.count γ : L) - ((N j).denom.roots.count γ : L)) * (u * γ - D γ)) /
          (RatFunc.X - algebraMap L (RatFunc L) γ)) =
        ∑ γ ∈ S, algebraMap L (RatFunc L) (b γ) / (RatFunc.X - algebraMap L (RatFunc L) γ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [b, map_sum]
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc', div_eq_mul_inv, ← map_mul]
      congr 2; ring
    rw [hpole_sum] at htot
    rw [map_sub]
    linear_combination htot
  have h0 := const_eq_zero_of_eq_sum_simple_poles S b _ hsum_eq
  exact (sub_eq_zero.mp h0).symm

end RatFuncResidue

/-! ## Section 5: Elementary Log-Derivative Structure Theorem -/

section StructureTheorem

/-- Algebraic closure of `Mω d`, with unique extensions of all coordinate derivations `fracDeriv i`. -/
abbrev MωBar (d : ℕ) := AlgebraicClosure (Mω d)

/-- Unique extension of `fracDeriv i` from `Mω d` to `MωBar d`. -/
noncomputable def barDeriv {d : ℕ} (i : Fin d) : Derivation ℂ (MωBar d) (MωBar d) :=
  algExtDeriv (E := MωBar d) (fracDeriv i)

lemma barDeriv_algebraMap {d : ℕ} (i : Fin d) (x : Mω d) :
    barDeriv i (algebraMap (Mω d) (MωBar d) x) = algebraMap (Mω d) (MωBar d) (fracDeriv i x) :=
  algExtDeriv_algebraMap (E := MωBar d) (fracDeriv i) x

/-- Every element of `MωBar d` annihilated by all `barDeriv i` is algebraic over `ℂ`. -/
theorem isAlgebraic_C_of_barDeriv_zero {d : ℕ} (x : MωBar d) (hx : ∀ i : Fin d, barDeriv i x = 0) :
    IsAlgebraic ℂ x := by
  have hx_int : IsIntegral (Mω d) x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hmin_deriv : ∀ i : Fin d, polyMapDeriv (fracDeriv i) (minpoly (Mω d) x) = 0 := by
    intro i
    have haev := deriv_aeval_eq (fracDeriv i) (barDeriv i) (barDeriv_algebraMap i) x (minpoly (Mω d) x)
    rw [minpoly.aeval, map_zero, hx i, mul_zero, add_zero] at haev
    by_contra hne
    have hdvd := minpoly.dvd (Mω d) x haev.symm
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt := natDegree_polyMapDeriv_lt_of_monic (fracDeriv i)
      (minpoly.monic hx_int) (minpoly.natDegree_pos hx_int)
    omega
  have hcoeffC : ∀ j, ∃ c : ℂ, (minpoly (Mω d) x).coeff j = algebraMap ℂ (Mω d) c := fun j =>
    constField_Mω ((minpoly (Mω d) x).coeff j) fun i => by
      have := congrArg (fun p => p.coeff j) (hmin_deriv i)
      simpa [coeff_polyMapDeriv] using this
  let pC : ℂ[X] := ∑ j ∈ (minpoly (Mω d) x).support, monomial j (Classical.choose (hcoeffC j))
  have hpC_map : pC.map (algebraMap ℂ (Mω d)) = minpoly (Mω d) x := by
    ext j
    rw [coeff_map]
    dsimp only [pC]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hj : j ∈ (minpoly (Mω d) x).support
    · rw [Finset.sum_eq_single j]
      · rw [Finsupp.single_eq_same]; exact (Classical.choose_spec (hcoeffC j)).symm
      · intro b _ hbj; simp [hbj]
      · intro h; exact absurd hj h
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, Polynomial.notMem_support_iff.mp hj]
      · intro b hb; simp [show b ≠ j from fun h => hj (h ▸ hb)]
  have hpC_ne : pC ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hpC_map
    exact minpoly.ne_zero hx_int hpC_map.symm
  have hx_root : aeval x pC = 0 := by
    have : aeval x pC = aeval x (pC.map (algebraMap ℂ (Mω d))) := by rw [aeval_map_algebraMap]
    rw [this, hpC_map, minpoly.aeval]
  exact ⟨pC, hpC_ne, hx_root⟩

/-- Relative algebraic closure of a subfield `K ⊆ MωBar d` inside `MωBar d`. -/
noncomputable def algClosureSubfield {d : ℕ} (K : Subfield (MωBar d)) : Subfield (MωBar d) :=
  (IntermediateField.adjoin (K : Subfield (MωBar d))
    {x : MωBar d | IsAlgebraic K x}).toSubfield

/-- Relative algebraic closure of `K` in `MωBar d` is algebraically closed. -/
lemma isAlgClosed_algClosureSubfield {d : ℕ} (K : Subfield (MωBar d)) :
    IsAlgClosed (algClosureSubfield K) := by
  refine IsAlgClosed.of_exists_root _ fun p hp_monic hp_irr => ?_
  -- p has a root r in MωBar d (which is algebraically closed)
  have hp_deg : (p.map (algClosureSubfield K).subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Subtype.val_injective]
    intro h0
    exact hp_irr.natDegree_pos.ne' (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map (algClosureSubfield K).subtype) hp_deg
  -- r is algebraic over algClosureSubfield K, which is algebraic over K, so r is algebraic over K!
  have hr_alg_cl : IsAlgebraic (algClosureSubfield K) r := by
    refine ⟨p, hp_monic.ne_zero, ?_⟩
    rw [Polynomial.aeval_def]
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hr
    exact hr
  letI : Algebra K (algClosureSubfield K) :=
    RingHom.toAlgebra (Subfield.inclusion (show K ≤ algClosureSubfield K from
      fun x hx => IntermediateField.algebraMap_mem
        (IntermediateField.adjoin (K : Subfield (MωBar d)) {y : MωBar d | IsAlgebraic K y})
        (⟨x, hx⟩ : K)))
  letI : IsScalarTower K (algClosureSubfield K) (MωBar d) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic K (algClosureSubfield K) := by
    refine ⟨fun ⟨x, hx⟩ => ?_⟩
    have hx' : x ∈ IntermediateField.adjoin K {y : MωBar d | IsAlgebraic K y} := hx
    have h_alg : IsAlgebraic K x := by
      refine IntermediateField.adjoin_induction K (motive := fun y _ => IsAlgebraic K y) ?_ ?_ ?_ ?_ ?_ hx'
      · intro y hy; exact hy
      · intro a; exact isAlgebraic_algebraMap a
      · intro y z _ _ hy hz; exact (hy.isIntegral.add hz.isIntegral).isAlgebraic
      · intro y _ hy; exact IsAlgebraic.inv_iff.mpr hy
      · intro y z _ _ hy hz; exact (hy.isIntegral.mul hz.isIntegral).isAlgebraic
    exact isAlgebraic_iff_isIntegral.mpr (by
      obtain ⟨q, hq_m, hq_e⟩ := h_alg.isIntegral
      refine ⟨q, hq_m, Subtype.ext ?_⟩
      change (algClosureSubfield K).subtype (Polynomial.eval₂ (algebraMap K (algClosureSubfield K)) ⟨x, hx⟩ q) = 0
      rw [Polynomial.hom_eval₂]
      exact hq_e)
  haveI : Algebra.IsIntegral K (algClosureSubfield K) := Algebra.IsAlgebraic.isIntegral
  have hr_alg_K : IsAlgebraic K r :=
    (isIntegral_trans r hr_alg_cl.isIntegral).isAlgebraic
  have hr_mem : r ∈ algClosureSubfield K :=
    IntermediateField.subset_adjoin K _ hr_alg_K
  refine ⟨⟨r, hr_mem⟩, ?_⟩
  apply Subtype.ext
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hr
  change (algClosureSubfield K).subtype (Polynomial.eval₂ (RingHom.id _) ⟨r, hr_mem⟩ p) = 0
  rw [Polynomial.hom_eval₂]
  exact hr

/-- Every element of `algClosureSubfield K` is algebraic over `K`. -/
lemma mem_algClosureSubfield_iff {d : ℕ} {K : Subfield (MωBar d)} {x : MωBar d} :
    x ∈ algClosureSubfield K ↔ IsAlgebraic K x := by
  constructor
  · intro hx
    have hx' : x ∈ IntermediateField.adjoin K {y : MωBar d | IsAlgebraic K y} := hx
    refine IntermediateField.adjoin_induction K (motive := fun y _ => IsAlgebraic K y) ?_ ?_ ?_ ?_ ?_ hx'
    · intro y hy; exact hy
    · intro a; exact isAlgebraic_algebraMap a
    · intro y z _ _ hy hz; exact (hy.isIntegral.add hz.isIntegral).isAlgebraic
    · intro y _ hy; exact IsAlgebraic.inv_iff.mpr hy
    · intro y z _ _ hy hz; exact (hy.isIntegral.mul hz.isIntegral).isAlgebraic
  · intro hx
    exact IntermediateField.subset_adjoin K _ hx

/-- Relative algebraic closure of `ℂ` inside `MωBar d` (defined purely algebraically,
without importing the Fundamental Theorem of Algebra). -/
noncomputable abbrev CBar (d : ℕ) : Subfield (MωBar d) :=
  algClosureSubfield (Subfield.map (algebraMap ℂ (MωBar d)) ⊤)

lemma mem_CBar_iff {d : ℕ} {x : MωBar d} : x ∈ CBar d ↔ IsAlgebraic ℂ x := by
  rw [CBar, mem_algClosureSubfield_iff]
  constructor
  · rintro ⟨p, hp0, hpe⟩
    let e : ℂ ≃+* Subfield.map (algebraMap ℂ (MωBar d)) ⊤ :=
      RingEquiv.ofBijective
        (RingHom.codRestrict (algebraMap ℂ (MωBar d))
          (Subfield.map (algebraMap ℂ (MωBar d)) ⊤) fun a => ⟨a, trivial, rfl⟩)
        ⟨fun a b h => (algebraMap ℂ (MωBar d)).injective (congrArg Subtype.val h),
         fun ⟨_, a, _, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
    refine ⟨p.map e.symm.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℂ (MωBar d)).comp e.symm.toRingHom =
        (Subfield.map (algebraMap ℂ (MωBar d)) ⊤).subtype := by
      ext a
      exact congrArg Subtype.val (e.apply_symm_apply a)
    rw [hcomp]
    exact hpe
  · rintro ⟨p, hp0, hpe⟩
    let f : ℂ →+* Subfield.map (algebraMap ℂ (MωBar d)) ⊤ :=
      RingHom.codRestrict (algebraMap ℂ (MωBar d)) _ fun a => ⟨a, trivial, rfl⟩
    have hf_inj : Function.Injective f := fun a b h =>
      (algebraMap ℂ (MωBar d)).injective (congrArg Subtype.val h)
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf_inj).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hpe

lemma algebraMap_C_mem_CBar {d : ℕ} (a : ℂ) : algebraMap ℂ (MωBar d) a ∈ CBar d :=
  mem_CBar_iff.mpr (isAlgebraic_algebraMap a)

/-- The constant field of `(MωBar d, {barDeriv i})` is contained in `CBar d`. -/
lemma constField_MωBar_CBar {d : ℕ} (x : MωBar d) (hx : ∀ i : Fin d, barDeriv i x = 0) :
    x ∈ CBar d :=
  mem_CBar_iff.mpr (isAlgebraic_C_of_barDeriv_zero x hx)

/-- Every element of `CBar d` is annihilated by every `barDeriv i`. -/
lemma barDeriv_eq_zero_of_mem_CBar {d : ℕ} {x : MωBar d} (hx : x ∈ CBar d) (i : Fin d) :
    barDeriv i x = 0 := by
  have hint : IsIntegral ℂ x := (mem_CBar_iff.mp hx).isIntegral
  have h0 : barDeriv i (Polynomial.aeval x (minpoly ℂ x)) = 0 := by
    rw [minpoly.aeval, map_zero]
  rw [deriv_aeval_eq (0 : Derivation ℂ ℂ ℂ) (barDeriv i) (fun a => by simp) x (minpoly ℂ x)] at h0
  have hpm0 : polyMapDeriv (0 : Derivation ℂ ℂ ℂ) (minpoly ℂ x) = 0 := by
    ext n; simp [coeff_polyMapDeriv]
  rw [hpm0, map_zero, zero_add] at h0
  exact (mul_eq_zero.mp h0).resolve_left (aeval_minpoly_derivative_ne_zero hint)

/-- If `K` contains `ℂ`, then `CBar d ≤ algClosureSubfield K`. -/
lemma CBar_le_algClosureSubfield {d : ℕ} {K : Subfield (MωBar d)}
    (hC : ∀ a : ℂ, algebraMap ℂ (MωBar d) a ∈ K) :
    CBar d ≤ algClosureSubfield K := by
  intro x hx
  rw [mem_algClosureSubfield_iff]
  obtain ⟨p, hp0, hpe⟩ := mem_CBar_iff.mp hx
  let f : ℂ →+* K := RingHom.codRestrict (algebraMap ℂ (MωBar d)) K hC
  have hf_inj : Function.Injective f := fun a b h =>
    (algebraMap ℂ (MωBar d)).injective (congrArg Subtype.val h)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf_inj).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpe

/-- Linear disjointness of `Mω d` and `CBar d` over `ℂ` inside `MωBar d`:
any `ℂ`-linearly independent family in `CBar d` is `Mω d`-linearly independent. -/
private lemma linearIndependent_Mω_of_CBar {d : ℕ} {ι : Type*} [DecidableEq ι]
    (e : ι → MωBar d) (he_mem : ∀ j, e j ∈ CBar d)
    (he_ind : LinearIndependent ℂ e) :
    ∀ (S : Finset ι) (f : ι → Mω d),
      (∑ j ∈ S, algebraMap (Mω d) (MωBar d) (f j) * e j) = 0 →
      ∀ j ∈ S, f j = 0 := by
  classical
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    intro f hsum
    by_contra hnot
    push Not at hnot
    -- Reduce to the support T ⊆ S where f j ≠ 0
    let T := S.filter (fun j => f j ≠ 0)
    have hT_sub : T ⊆ S := Finset.filter_subset _ _
    have hT_sum : (∑ j ∈ T, algebraMap (Mω d) (MωBar d) (f j) * e j) = 0 := by
      rw [← hsum]
      refine Finset.sum_subset hT_sub fun j hj hjT => ?_
      have hfj : f j = 0 := by
        by_contra hne; exact hjT (Finset.mem_filter.mpr ⟨hj, hne⟩)
      simp [hfj]
    obtain ⟨j₀, hj₀S, hfj₀⟩ := hnot
    have hj₀T : j₀ ∈ T := Finset.mem_filter.mpr ⟨hj₀S, hfj₀⟩
    -- Divide by f j₀ so the coefficient of e j₀ is 1
    let g : ι → Mω d := fun j => f j / f j₀
    have hg_sum : (∑ j ∈ T, algebraMap (Mω d) (MωBar d) (g j) * e j) = 0 := by
      have hmul := congrArg ((algebraMap (Mω d) (MωBar d) (f j₀))⁻¹ * ·) hT_sum
      rw [mul_zero, Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [g, map_div₀]; rw [div_eq_mul_inv]; ring
    -- Apply barDeriv i to hg_sum; since g j₀ = 1 and barDeriv i (e j) = 0, j₀ drops out!
    have hderiv_zero : ∀ (i : Fin d) (j : ι), j ∈ T.erase j₀ → fracDeriv i (g j) = 0 := by
      intro i
      have hcard_lt : (T.erase j₀).card < n := by
        rw [← hn]
        exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem hj₀T) (Finset.card_le_card hT_sub)
      refine ih (T.erase j₀).card hcard_lt (T.erase j₀) rfl (fun j => fracDeriv i (g j)) ?_
      have hd := congrArg (barDeriv i) hg_sum
      rw [map_zero, map_sum] at hd
      rw [← hd, ← Finset.add_sum_erase _ _ hj₀T]
      have hj₀_term : barDeriv i (algebraMap (Mω d) (MωBar d) (g j₀) * e j₀) = 0 := by
        have hg1 : g j₀ = 1 := div_self hfj₀
        rw [hg1, map_one, one_mul, barDeriv_eq_zero_of_mem_CBar (he_mem j₀) i]
      rw [hj₀_term, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        barDeriv_eq_zero_of_mem_CBar (he_mem j) i, barDeriv_algebraMap]
      ring
    -- Hence every g j (for j ∈ T) lies in ℂ!
    have hg_C : ∀ j ∈ T, ∃ c : ℂ, g j = algebraMap ℂ (Mω d) c := by
      intro j hj
      by_cases hjj : j = j₀
      · subst hjj; exact ⟨1, by simp [g, div_self hfj₀]⟩
      · exact constField_Mω (g j) fun i => hderiv_zero i j (Finset.mem_erase.mpr ⟨hjj, hj⟩)
    choose c hc using hg_C
    -- Now ∑ j ∈ T, c j • e j = 0 contradicts LinearIndependent ℂ e!
    let c' : ι → ℂ := fun j => if hj : j ∈ T then c j hj else 0
    have hc'_sum : (∑ j ∈ T, c' j • e j) = 0 := by
      rw [← hg_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [c', dif_pos hj, hc j hj, Algebra.smul_def]
      rw [IsScalarTower.algebraMap_apply ℂ (Mω d) (MωBar d)]
    have hc'_zero := (linearIndependent_iff'.mp he_ind) T c' hc'_sum j₀ hj₀T
    have h1 : c' j₀ = 1 := by
      simp only [c', dif_pos hj₀T]
      have hEq := hc j₀ hj₀T
      rw [show g j₀ = 1 from div_self hfj₀] at hEq
      exact ((algebraMap ℂ (Mω d)).injective (by simpa using hEq)).symm
    rw [h1] at hc'_zero
    exact one_ne_zero hc'_zero

/-- Descent of a `CBar d`-linear relation among elements of `Mω d` to a `ℂ`-linear relation. -/
private lemma descend_CBar_to_C {d k : ℕ} (Q : Mω d) (gen : Fin k → Mω d)
    (c₀ : CBar d) (α : Fin k → CBar d)
    (hrel : algebraMap (Mω d) (MωBar d) Q =
      c₀.1 + ∑ r : Fin k, (α r).1 * algebraMap (Mω d) (MωBar d) (gen r)) :
    ∃ (c₀' : ℂ) (α' : Fin k → ℂ),
      algebraMap (Mω d) (MωBar d) Q =
        algebraMap ℂ (MωBar d) c₀' +
        ∑ r : Fin k, algebraMap ℂ (MωBar d) (α' r) * algebraMap (Mω d) (MωBar d) (gen r) := by
  classical
  -- Decompose CBar d (as a ℂ-vector space) into ℂ·1 ⊕ W via Submodule.exists_isCompl
  letI : Algebra ℂ (CBar d) := RingHom.toAlgebra
    (RingHom.codRestrict (algebraMap ℂ (MωBar d)) (CBar d) algebraMap_C_mem_CBar)
  let L_span : Submodule ℂ (CBar d) := Submodule.span ℂ {(1 : CBar d)}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L_span
  -- Decompose any element of CBar d into a • 1 + w with a ∈ ℂ, w ∈ W
  have hdecomp : ∀ x : CBar d, ∃ (a : ℂ) (w : W), x = a • (1 : CBar d) + w.1 := by
    intro x
    have hx : x ∈ L_span ⊔ W := by rw [hW.sup_eq_top]; trivial
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact ⟨a, ⟨w, hw⟩, rfl⟩
  obtain ⟨c₀', w₀, hw₀⟩ := hdecomp c₀
  choose α' w hw using fun r => hdecomp (α r)
  refine ⟨c₀', α', ?_⟩
  -- Take a ℂ-basis of the finite-dimensional subspace V_W = span ℂ ({w₀} ∪ range w) ⊆ W
  let S_W : Finset (CBar d) := insert w₀.1 (Finset.univ.image fun r => (w r).1)
  let V_W : Submodule ℂ (CBar d) := Submodule.span ℂ (S_W : Set (CBar d))
  have hVW_le_W : V_W ≤ W := by
    rw [Submodule.span_le]
    rintro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact w₀.2
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx'
      exact (w r).2
  haveI : FiniteDimensional ℂ V_W := FiniteDimensional.span_of_finite ℂ S_W.finite_toSet
  let b := Module.finBasis ℂ V_W
  -- Extend b with 1 : CBar d to get a ℂ-linearly independent family in CBar d
  let m := Module.finrank ℂ V_W
  let e : Option (Fin m) → MωBar d := fun o =>
    match o with
    | none => 1
    | some s => (b s).1.1
  have he_mem : ∀ o, e o ∈ CBar d := fun o => by
    cases o with
    | none => exact Subfield.one_mem _
    | some s => exact (b s).1.2
  have hcoe_smul : ∀ (a : ℂ) (x : CBar d), (a • x : CBar d).1 = algebraMap ℂ (MωBar d) a * x.1 :=
    fun _ _ => rfl
  have hcoe_C : ∀ a : ℂ, ((algebraMap ℂ (CBar d) a : CBar d) : MωBar d) = algebraMap ℂ (MωBar d) a :=
    fun _ => rfl
  have he_ind : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_cb : g none • (1 : CBar d) + ∑ s : Fin m, g (some s) • (b s).1 = 0 := by
      apply Subtype.ext
      change (CBar d).subtype (g none • (1 : CBar d) + ∑ s : Fin m, g (some s) • (b s).1) = 0
      rw [map_add, map_sum]
      rw [Fintype.sum_option] at hg
      simpa [e, Algebra.smul_def, hcoe_smul, hcoe_C] using hg
    have hL1_mem : g none • (1 : CBar d) ∈ L_span :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hW_mem : (∑ s : Fin m, g (some s) • (b s).1) ∈ W :=
      Submodule.sum_mem W fun s _ => Submodule.smul_mem W _ (hVW_le_W (b s).2)
    have hzero_both : g none • (1 : CBar d) = 0 ∧ (∑ s : Fin m, g (some s) • (b s).1) = 0 := by
      have hneg : g none • (1 : CBar d) = -(∑ s : Fin m, g (some s) • (b s).1) :=
        eq_neg_of_add_eq_zero_left hg_cb
      have hin : g none • (1 : CBar d) ∈ L_span ⊓ W :=
        ⟨hL1_mem, hneg ▸ W.neg_mem hW_mem⟩
      rw [hW.inf_eq_bot, Submodule.mem_bot] at hin
      exact ⟨hin, by rw [hin, zero_add] at hg_cb; exact hg_cb⟩
    intro o
    cases o with
    | none =>
      have h1 : algebraMap ℂ (MωBar d) (g none) * (1 : MωBar d) = 0 :=
        congrArg Subtype.val hzero_both.1
      rw [mul_one] at h1
      exact (algebraMap ℂ (MωBar d)).injective (by simpa using h1)
    | some s =>
      have hsum_V : (∑ s' : Fin m, g (some s') • b s') = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hzero_both.2
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun s' => g (some s')) hsum_V s
  -- Expand w₀ and w r in the basis b
  have hw₀_mem : w₀.1 ∈ V_W := Submodule.subset_span (Finset.mem_insert_self _ _)
  have hwr_mem : ∀ r : Fin k, (w r).1 ∈ V_W := fun r =>
    Submodule.subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
  let coord0 : Fin m → ℂ := b.repr ⟨w₀.1, hw₀_mem⟩
  let coordr : Fin k → Fin m → ℂ := fun r => b.repr ⟨(w r).1, hwr_mem r⟩
  have hw₀_exp : w₀.1.1 = ∑ s : Fin m, algebraMap ℂ (MωBar d) (coord0 s) * (b s).1.1 := by
    have h1 := congrArg (fun v : V_W => (CBar d).subtype v.1) (b.sum_repr ⟨w₀.1, hw₀_mem⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum] at h1
    exact h1.symm
  have hwr_exp : ∀ r : Fin k, (w r).1.1 = ∑ s : Fin m, algebraMap ℂ (MωBar d) (coordr r s) * (b s).1.1 := fun r => by
    have h1 := congrArg (fun v : V_W => (CBar d).subtype v.1) (b.sum_repr ⟨(w r).1, hwr_mem r⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum] at h1
    exact h1.symm
  -- Assemble the Mω d-linear relation among e : Option (Fin m) → MωBar d
  let coeff : Option (Fin m) → Mω d := fun o =>
    match o with
    | none => Q - algebraMap ℂ (Mω d) c₀' - ∑ r : Fin k, algebraMap ℂ (Mω d) (α' r) * gen r
    | some s => -(algebraMap ℂ (Mω d) (coord0 s) + ∑ r : Fin k, algebraMap ℂ (Mω d) (coordr r s) * gen r)
  have hcoeff_sum : (∑ o ∈ (Finset.univ : Finset (Option (Fin m))),
      algebraMap (Mω d) (MωBar d) (coeff o) * e o) = 0 := by
    rw [Fintype.sum_option]
    simp only [coeff, e, map_sub, map_neg, map_add, map_sum, map_mul, mul_one,
      ← IsScalarTower.algebraMap_apply ℂ (Mω d) (MωBar d)]
    have hc₀_val : c₀.1 = algebraMap ℂ (MωBar d) c₀' + w₀.1.1 := by
      have h1 := congrArg Subtype.val hw₀
      simpa only [Subfield.coe_add, hcoe_smul, Subfield.coe_one, mul_one] using h1
    have hα_val : ∀ r, (α r).1 = algebraMap ℂ (MωBar d) (α' r) + (w r).1.1 := fun r => by
      have h1 := congrArg Subtype.val (hw r)
      simpa only [Subfield.coe_add, hcoe_smul, Subfield.coe_one, mul_one] using h1
    rw [hc₀_val, hw₀_exp] at hrel
    simp_rw [hα_val, hwr_exp, add_mul, Finset.sum_add_distrib, Finset.sum_mul] at hrel
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at hrel
    have hswap : (∑ s : Fin m, -(algebraMap ℂ (MωBar d) (coord0 s) +
          ∑ r : Fin k, algebraMap ℂ (MωBar d) (coordr r s) * algebraMap (Mω d) (MωBar d) (gen r)) * (b s).1.1) =
        -(∑ s : Fin m, algebraMap ℂ (MωBar d) (coord0 s) * (b s).1.1) -
        ∑ s : Fin m, ∑ r : Fin k, algebraMap ℂ (MωBar d) (coordr r s) * (b s).1.1 * algebraMap (Mω d) (MωBar d) (gen r) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [neg_add, ← sub_eq_add_neg]
      congr 1
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hswap]
    linear_combination hrel
  have hnone := linearIndependent_Mω_of_CBar e he_mem he_ind Finset.univ coeff hcoeff_sum none (Finset.mem_univ none)
  have hnone_bar := congrArg (algebraMap (Mω d) (MωBar d)) hnone
  simp only [coeff, map_zero, map_sub, map_sum, map_mul,
    ← IsScalarTower.algebraMap_apply ℂ (Mω d) (MωBar d)] at hnone_bar
  rw [sub_sub] at hnone_bar
  exact sub_eq_zero.mp hnone_bar

private noncomputable def polyMapDerivSubfield {A : Type*} [Field A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (K : Subfield A) (hK : ∀ a ∈ K, D a ∈ K) (p : K[X]) : K[X] :=
  ∑ i ∈ p.support, Polynomial.monomial i ⟨D (p.coeff i).1, hK _ (p.coeff i).2⟩

private lemma coeff_polyMapDerivSubfield {A : Type*} [Field A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (K : Subfield A) (hK : ∀ a ∈ K, D a ∈ K) (p : K[X]) (n : ℕ) :
    (polyMapDerivSubfield D K hK p).coeff n = ⟨D (p.coeff n).1, hK _ (p.coeff n).2⟩ := by
  unfold polyMapDerivSubfield
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · rw [Finsupp.single_eq_same]
    · intro b _ hbn; simp [hbn]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · apply Subtype.ext
      change (0 : A) = D (p.coeff n).1
      rw [Polynomial.notMem_support_iff.mp hn, Subfield.coe_zero, map_zero]
    · intro b hb; simp [show b ≠ n from fun h => hn (h ▸ hb)]

private lemma polyMapDerivSubfield_add {A : Type*} [Field A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (K : Subfield A) (hK : ∀ a ∈ K, D a ∈ K) (p q : K[X]) :
    polyMapDerivSubfield D K hK (p + q) =
      polyMapDerivSubfield D K hK p + polyMapDerivSubfield D K hK q := by
  ext n
  rw [Polynomial.coeff_add, coeff_polyMapDerivSubfield, coeff_polyMapDerivSubfield,
    coeff_polyMapDerivSubfield, Polynomial.coeff_add]
  exact map_add D _ _

private lemma polyMapDerivSubfield_monomial {A : Type*} [Field A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (K : Subfield A) (hK : ∀ a ∈ K, D a ∈ K) (n : ℕ) (a : K) :
    polyMapDerivSubfield D K hK (Polynomial.monomial n a) =
      Polynomial.monomial n ⟨D a.1, hK a.1 a.2⟩ := by
  ext m
  rw [coeff_polyMapDerivSubfield, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  by_cases h : n = m
  · subst h; simp only [Finsupp.single_eq_same]
  · simp only [Finsupp.single_eq_of_ne (Ne.symm h)]
    exact map_zero D

private lemma deriv_aeval_eq_subfield {A : Type*} [Field A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (K : Subfield A) (hK : ∀ a ∈ K, D a ∈ K)
    (x : A) (p : K[X]) :
    D (aeval x p) = aeval x (polyMapDerivSubfield D K hK p) + aeval x p.derivative * D x := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, polyMapDerivSubfield_add, map_add, Polynomial.derivative_add,
      map_add, add_mul, ih₁, ih₂]
    ring
  | monomial n c =>
    rw [aeval_monomial, polyMapDerivSubfield_monomial, aeval_monomial,
      Polynomial.derivative_monomial, aeval_monomial]
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    cases n with
    | zero => simp; rfl
    | succ n =>
      simp only [Nat.add_sub_cancel, map_mul, map_add, map_natCast, map_one, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      change c.1 * (((n : A) + 1) * (x ^ n * D x)) + x ^ (n + 1) * D c.1 =
        D c.1 * x ^ (n + 1) + c.1 * ((n : A) + 1) * x ^ n * D x
      ring

private lemma deriv_eq_subfield_formula {A : Type*} [Field A] [CharZero A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (K : Subfield A) (hK : ∀ a ∈ K, D a ∈ K)
    {x : A} (hx : IsIntegral K x) :
    D x = -(aeval x (polyMapDerivSubfield D K hK (minpoly K x))) /
      aeval x (minpoly K x).derivative := by
  have h1 : D (aeval x (minpoly K x)) = 0 := by rw [minpoly.aeval, map_zero]
  rw [deriv_aeval_eq_subfield D K hK x (minpoly K x)] at h1
  haveI : CharZero K := ⟨fun a b h => by simpa using congrArg (Subtype.val : K → A) h⟩
  have hne : aeval x (minpoly K x).derivative ≠ 0 := aeval_minpoly_derivative_ne_zero hx
  rw [eq_div_iff hne]
  linear_combination h1

private lemma deriv_eq_zero_of_isIntegral {A : Type*} [Field A] [CharZero A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (K : Subfield A) (hK : ∀ a ∈ K, D a = 0)
    {x : A} (hx : IsIntegral K x) :
    D x = 0 := by
  have hK' : ∀ a ∈ K, D a ∈ K := fun a ha => by rw [hK a ha]; exact K.zero_mem
  rw [deriv_eq_subfield_formula D K hK' hx]
  have hpoly0 : polyMapDerivSubfield D K hK' (minpoly K x) = 0 := by
    ext n
    rw [coeff_polyMapDerivSubfield, Polynomial.coeff_zero]
    exact hK _ ((minpoly K x).coeff n).2
  rw [hpoly0, map_zero, neg_zero, zero_div]

private lemma deriv_aeval_eq_zero_base {A : Type*} [Field A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (K : Subfield A) (hK : ∀ a ∈ K, D a = 0)
    (x : A) (p : K[X]) :
    D (aeval x p) = aeval x p.derivative * D x := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, Polynomial.derivative_add, map_add, add_mul, ih₁, ih₂]
  | monomial n c =>
    rw [aeval_monomial, Polynomial.derivative_monomial, aeval_monomial]
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hc : D (algebraMap K A c) = 0 := hK c.1 c.2
    rw [hc, mul_zero, add_zero]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, map_mul, map_add, map_natCast, map_one,
        Nat.cast_add, Nat.cast_one]
      ring

/-- If `D : Derivation ℂ (MωBar d) (MωBar d)` preserves `K`, then it preserves `algClosureSubfield K`. -/
lemma deriv_mem_algClosureSubfield {d : ℕ} (D : Derivation ℂ (MωBar d) (MωBar d))
    (K : Subfield (MωBar d)) (hK : ∀ a ∈ K, D a ∈ K)
    {x : MωBar d} (hx : x ∈ algClosureSubfield K) :
    D x ∈ algClosureSubfield K := by
  have hx_int : IsIntegral K x := (mem_algClosureSubfield_iff.mp hx).isIntegral
  rw [deriv_eq_subfield_formula D K hK hx_int]
  have haeval_mem : ∀ p : K[X], aeval x p ∈ algClosureSubfield K := fun p => by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact (algClosureSubfield K).add_mem ih₁ ih₂
    | monomial n c =>
      rw [aeval_monomial]
      exact (algClosureSubfield K).mul_mem
        (mem_algClosureSubfield_iff.mpr (isAlgebraic_algebraMap c))
        ((algClosureSubfield K).pow_mem hx n)
  exact (algClosureSubfield K).div_mem
    ((algClosureSubfield K).neg_mem (haeval_mem _))
    (haeval_mem _)

/-- Specification of the differential relation of gate `k` in an `ExpLogCircuit`. -/
inductive GateDiffRel {d : ℕ} (L_prev : Subfield (MωBar d)) (g : MωBar d) : Prop
  | arith (hg : g ∈ L_prev)
  | exp (u : MωBar d) (hu : u ∈ L_prev) (hg0 : g ≠ 0)
      (hderiv : ∀ i : Fin d, barDeriv i g = barDeriv i u * g)
  | log (w : MωBar d) (hw : w ∈ L_prev) (hw0 : w ≠ 0)
      (hderiv : ∀ i : Fin d, barDeriv i g = barDeriv i w / w)

/-- Helper: given a transcendental `T : MωBar d` over an algebraically closed subfield `L ⊂ MωBar d`,
construct the `L`-algebra isomorphism `RatFunc L ≃ₐ[L] L(T)` (as an `L`-algebra embedding
`RatFunc L →ₐ[L] MωBar d` sending `X ↦ T`). -/
noncomputable def ratFuncEmbed {d : ℕ} (L : Subfield (MωBar d)) (T : MωBar d)
    (hT : ¬IsAlgebraic L T) : RatFunc L →ₐ[L] MωBar d :=
  have hinj : ∀ p : L[X], p ≠ 0 → aeval T p ≠ 0 := fun p hp h0 => hT ⟨p, hp, h0⟩
  { toRingHom := IsLocalization.lift (M := nonZeroDivisors L[X]) (g := (Polynomial.aeval T).toRingHom)
      (fun ⟨p, hp⟩ => isUnit_iff_ne_zero.mpr (hinj p (nonZeroDivisors.ne_zero hp)))
    commutes' := fun c => by
      change IsLocalization.lift _ (algebraMap L[X] (RatFunc L) (C c)) = algebraMap L (MωBar d) c
      rw [IsLocalization.lift_eq]; simp }

lemma ratFuncEmbed_X {d : ℕ} (L : Subfield (MωBar d)) (T : MωBar d) (hT : ¬IsAlgebraic L T) :
    ratFuncEmbed L T hT RatFunc.X = T := by
  change IsLocalization.lift _ (algebraMap L[X] (RatFunc L) Polynomial.X) = T
  rw [IsLocalization.lift_eq]; simp

set_option maxHeartbeats 2000000 in
/-- Elementary Log-Derivative Structure Theorem:
Let `L_0 = algClosureSubfield (ℂ(x_1, ..., x_d))` and `L_{k+1} = algClosureSubfield (L_k(g_k))`.
For each gate `k`, we track an element `gen k : MωBar d`:
- for an exp gate `g_k = exp(u_k)`, `gen k = u_k`;
- for a log gate `g_k = log(w_k)`, `gen k = g_k`;
- for an arith gate, `gen k = 0`.
If `Q ∈ L_k` and `v_1, ..., v_q ∈ L_k^\times` and `c_1, ..., c_q ∈ ℂ` satisfy
`∑ j, c_j * (barDeriv i (v j) / v j) = barDeriv i Q` for all `i : Fin d`, then
`Q = c_0 + ∑_{r < k} α_r * gen r` for some `c_0 ∈ ℂ` and `α_r ∈ ℂ`. -/
theorem elementary_log_deriv_structure {d t : ℕ}
    (g gen : Fin t → MωBar d)
    (L : Fin (t + 1) → Subfield (MωBar d))
    (hL0 : L 0 = algClosureSubfield (Subfield.closure
      (Set.range (algebraMap ℂ (MωBar d)) ∪
       Set.range (fun i : Fin d => algebraMap (Mω d) (MωBar d) (algebraMap (Cω d) (Mω d) (Cω.coord i))))))
    (hLstep : ∀ k : Fin t, L k.succ = algClosureSubfield (Subfield.closure ((L k.castSucc : Set (MωBar d)) ∪ {g k})))
    (hgate : ∀ k : Fin t,
      (g k ∈ L k.castSucc ∧ gen k = 0) ∨
      (gen k ∈ L k.castSucc ∧ g k ≠ 0 ∧ ∀ i : Fin d, barDeriv i (g k) = barDeriv i (gen k) * g k) ∨
      (gen k = g k ∧ ∃ w ∈ L k.castSucc, w ≠ 0 ∧ ∀ i : Fin d, barDeriv i (g k) = barDeriv i w / w)) :
    ∀ (k : ℕ) (hk : k ≤ t) {q : ℕ} (c : Fin q → ℂ) (v : Fin q → MωBar d) (Q : MωBar d),
      (∀ j, v j ∈ L ⟨k, Nat.lt_succ_of_le hk⟩) →
      (∀ j, v j ≠ 0) →
      Q ∈ L ⟨k, Nat.lt_succ_of_le hk⟩ →
      (∀ i : Fin d, ∑ j : Fin q, algebraMap ℂ (MωBar d) (c j) * (barDeriv i (v j) / v j) = barDeriv i Q) →
      (Q ∈ Set.range (algebraMap (Mω d) (MωBar d))) →
      (∀ r : Fin k, gen ⟨r.1, lt_of_lt_of_le r.2 hk⟩ ∈ Set.range (algebraMap (Mω d) (MωBar d))) →
      ∃ (c₀ : ℂ) (α : Fin k → ℂ),
        Q = algebraMap ℂ (MωBar d) c₀ + ∑ r : Fin k, algebraMap ℂ (MωBar d) (α r) * gen ⟨r.1, lt_of_lt_of_le r.2 hk⟩ := by
  classical
  -- First note every L k contains CBar d (and hence ℂ) and is preserved by all barDeriv i
  have hL_C : ∀ (k : Fin (t + 1)) (a : ℂ), algebraMap ℂ (MωBar d) a ∈ L k := by
    intro ⟨k, hk⟩ a
    induction k with
    | zero =>
      change algebraMap ℂ (MωBar d) a ∈ L 0
      rw [hL0]
      exact mem_algClosureSubfield_iff.mpr (isAlgebraic_algebraMap
        (⟨algebraMap ℂ (MωBar d) a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩)⟩ :
          Subfield.closure _))
    | succ k ih =>
      have hk' : k < t := Nat.lt_of_succ_lt_succ hk
      have hsub := hLstep ⟨k, hk'⟩
      change algebraMap ℂ (MωBar d) a ∈ L (Fin.succ ⟨k, hk'⟩)
      rw [hsub]
      exact mem_algClosureSubfield_iff.mpr (isAlgebraic_algebraMap
        (⟨algebraMap ℂ (MωBar d) a, Subfield.subset_closure (Or.inl (ih (Nat.lt_succ_of_lt hk')))⟩ :
          Subfield.closure _))
  have hL_CBar : ∀ (k : Fin (t + 1)), CBar d ≤ L k := by
    intro ⟨k, hk⟩
    cases k with
    | zero =>
      change CBar d ≤ L 0
      rw [hL0]
      exact CBar_le_algClosureSubfield fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
    | succ k =>
      have hk' : k < t := Nat.lt_of_succ_lt_succ hk
      change CBar d ≤ L (Fin.succ ⟨k, hk'⟩)
      rw [hLstep ⟨k, hk'⟩]
      exact CBar_le_algClosureSubfield fun a => Subfield.subset_closure (Or.inl (hL_C ⟨k, Nat.lt_succ_of_lt hk'⟩ a))
  have hL_deriv : ∀ (k : Fin (t + 1)) (i : Fin d) (x : MωBar d), x ∈ L k → barDeriv i x ∈ L k := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      intro i x hx
      change x ∈ L 0 at hx
      change barDeriv i x ∈ L 0
      rw [hL0] at hx ⊢
      refine deriv_mem_algClosureSubfield (barDeriv i) _ ?_ hx
      intro y hy
      refine Subfield.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hy
      · rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
        · rw [Derivation.map_algebraMap]; exact Subfield.zero_mem _
        · rw [barDeriv_algebraMap, fracDeriv_algebraMap, Cω.partialDeriv_coord]
          split_ifs
          · simp only [map_one]; exact Subfield.one_mem _
          · simp only [map_zero]; exact Subfield.zero_mem _
      · rw [Derivation.map_one_eq_zero]; exact Subfield.zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact Subfield.add_mem _ ha hb
      · intro a _ ha; rw [map_neg]; exact Subfield.neg_mem _ ha
      · intro a ha hda
        by_cases ha0 : a = 0
        · rw [ha0, inv_zero, map_zero]; exact Subfield.zero_mem _
        · rw [deriv_inv_eq (barDeriv i) ha0]
          exact Subfield.div_mem _ (Subfield.neg_mem _ hda) (Subfield.pow_mem _ ha 2)
      · intro a b ha hb hda hdb
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact Subfield.add_mem _ (Subfield.mul_mem _ ha hdb) (Subfield.mul_mem _ hb hda)
    | succ k ih =>
      intro i x hx
      have hk' : k < t := Nat.lt_of_succ_lt_succ hk
      have hsub := hLstep ⟨k, hk'⟩
      change x ∈ L (Fin.succ ⟨k, hk'⟩) at hx
      change barDeriv i x ∈ L (Fin.succ ⟨k, hk'⟩)
      rw [hsub] at hx ⊢
      refine deriv_mem_algClosureSubfield (barDeriv i) _ ?_ hx
      intro y hy
      refine Subfield.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hy
      · rintro _ (hy_prev | rfl)
        · exact Subfield.subset_closure (Or.inl (ih (Nat.lt_succ_of_lt hk') i _ hy_prev))
        · rcases hgate ⟨k, hk'⟩ with ⟨hg, _⟩ | ⟨hu, _, hdg⟩ | ⟨_, w, hw, _, hdg⟩
          · exact Subfield.subset_closure (Or.inl (ih (Nat.lt_succ_of_lt hk') i _ hg))
          · rw [hdg i]
            exact Subfield.mul_mem _
              (Subfield.subset_closure (Or.inl (ih (Nat.lt_succ_of_lt hk') i _ hu)))
              (Subfield.subset_closure (Or.inr rfl))
          · rw [hdg i]
            exact Subfield.div_mem _
              (Subfield.subset_closure (Or.inl (ih (Nat.lt_succ_of_lt hk') i _ hw)))
              (Subfield.subset_closure (Or.inl hw))
      · rw [Derivation.map_one_eq_zero]; exact Subfield.zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact Subfield.add_mem _ ha hb
      · intro a _ ha; rw [map_neg]; exact Subfield.neg_mem _ ha
      · intro a ha hda
        by_cases ha0 : a = 0
        · rw [ha0, inv_zero, map_zero]; exact Subfield.zero_mem _
        · rw [deriv_inv_eq (barDeriv i) ha0]
          exact Subfield.div_mem _ (Subfield.neg_mem _ hda) (Subfield.pow_mem _ ha 2)
      · intro a b ha hb hda hdb
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact Subfield.add_mem _ (Subfield.mul_mem _ ha hdb) (Subfield.mul_mem _ hb hda)
  -- Main induction on k over the constant field CBar d, followed by descent to ℂ
  suffices hmain : ∀ (k : ℕ) (hk : k ≤ t) {q : ℕ} (c : Fin q → CBar d) (v : Fin q → MωBar d) (Q : MωBar d),
      (∀ j, v j ∈ L ⟨k, Nat.lt_succ_of_le hk⟩) →
      (∀ j, v j ≠ 0) →
      Q ∈ L ⟨k, Nat.lt_succ_of_le hk⟩ →
      (∀ i : Fin d, ∑ j : Fin q, (c j).1 * (barDeriv i (v j) / v j) = barDeriv i Q) →
      ∃ (c₀ : CBar d) (α : Fin k → CBar d),
        Q = c₀.1 + ∑ r : Fin k, (α r).1 * gen ⟨r.1, lt_of_lt_of_le r.2 hk⟩ by
    intro k hk q c v Q hv hv0 hQ heq hQ_Mω hgen_Mω
    obtain ⟨c₀, α, hα⟩ := hmain k hk (fun j => ⟨algebraMap ℂ (MωBar d) (c j), algebraMap_C_mem_CBar (c j)⟩)
      v Q hv hv0 hQ heq
    obtain ⟨Q_m, hQm⟩ := hQ_Mω
    choose gen_m hgenm using hgen_Mω
    have hrel : algebraMap (Mω d) (MωBar d) Q_m =
        c₀.1 + ∑ r : Fin k, (α r).1 * algebraMap (Mω d) (MωBar d) (gen_m r) := by
      rw [hQm, hα]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by rw [hgenm r]
    obtain ⟨c₀', α', hrel'⟩ := descend_CBar_to_C Q_m gen_m c₀ α hrel
    refine ⟨c₀', α', ?_⟩
    rw [← hQm, hrel']
    congr 1
    refine Finset.sum_congr rfl fun r _ => by rw [hgenm r]
  intro k
  induction k with
  | zero =>
    intro hk q c v Q hv hv0 hQ heq
    -- Show barDeriv i Q = 0 for every i : Fin d by applying No-Poles Lemma in variable x_i!
    have hQ_const : ∀ i : Fin d, barDeriv i Q = 0 := by
      intro i
      -- Let L_i = algClosureSubfield (ℂ({x_j | j ≠ i}))
      let L_i : Subfield (MωBar d) := algClosureSubfield (Subfield.closure
        (Set.range (algebraMap ℂ (MωBar d)) ∪
         Set.image (fun j : Fin d => algebraMap (Mω d) (MωBar d) (algebraMap (Cω d) (Mω d) (Cω.coord j)))
           {j : Fin d | j ≠ i}))
      haveI : IsAlgClosed L_i := isAlgClosed_algClosureSubfield _
      have hC_Li_mem : ∀ a : ℂ, algebraMap ℂ (MωBar d) a ∈ L_i := fun a =>
        mem_algClosureSubfield_iff.mpr (isAlgebraic_algebraMap
          (⟨algebraMap ℂ (MωBar d) a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩)⟩ : Subfield.closure _))
      have hCBar_Li : CBar d ≤ L_i :=
        CBar_le_algClosureSubfield fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
      haveI : CharZero L_i :=
        ⟨fun a b h => by simpa using congrArg (Subtype.val : L_i → MωBar d) h⟩
      -- barDeriv i vanishes on L_i!
      have hLi_zero : ∀ y ∈ L_i, barDeriv i y = 0 := by
        -- First vanishes on the base subfield, hence on its algebraic closure
        have hbase : ∀ y ∈ Subfield.closure
            (Set.range (algebraMap ℂ (MωBar d)) ∪
             Set.image (fun j : Fin d => algebraMap (Mω d) (MωBar d) (algebraMap (Cω d) (Mω d) (Cω.coord j)))
               {j : Fin d | j ≠ i}), barDeriv i y = 0 := by
          intro y hy
          refine Subfield.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hy
          · rintro _ (⟨a, rfl⟩ | ⟨j, hji, rfl⟩)
            · exact Derivation.map_algebraMap _ _
            · rw [barDeriv_algebraMap, fracDeriv_algebraMap, Cω.partialDeriv_coord, if_neg (Ne.symm hji),
                map_zero, map_zero]
          · exact Derivation.map_one_eq_zero _
          · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
          · intro a _ ha; rw [map_neg, ha, neg_zero]
          · intro a _ ha
            by_cases ha0 : a = 0
            · rw [ha0, inv_zero, map_zero]
            · rw [deriv_inv_eq (barDeriv i) ha0, ha, neg_zero, zero_div]
          · intro a b _ _ ha hb; rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
        intro y hy
        exact deriv_eq_zero_of_isIntegral (barDeriv i) (Subfield.closure _) hbase
          (mem_algClosureSubfield_iff.mp hy).isIntegral
      -- x_i is transcendental over L_i (since barDeriv i x_i = 1 ≠ 0 while barDeriv i = 0 on L_i)
      let xi : MωBar d := algebraMap (Mω d) (MωBar d) (algebraMap (Cω d) (Mω d) (Cω.coord i))
      have hDxi : barDeriv i xi = 1 := by
        rw [barDeriv_algebraMap, fracDeriv_algebraMap, Cω.partialDeriv_coord, if_pos rfl, map_one, map_one]
      have hxi_trans : ¬IsAlgebraic L_i xi := by
        intro halg
        have h0 := deriv_eq_zero_of_isIntegral (barDeriv i) L_i hLi_zero halg.isIntegral
        exact one_ne_zero (hDxi.symm.trans h0)
      -- Embed RatFunc L_i into MωBar d via X ↦ xi
      let φ := ratFuncEmbed L_i xi hxi_trans
      -- Let F = IntermediateField.adjoin φ.range ({Q} ∪ Set.range v) inside MωBar d!
      let K_T : Subfield (MωBar d) := φ.toRingHom.fieldRange
      have hL0_alg_KT : ∀ z ∈ L 0, IsAlgebraic K_T z := by
        intro z hz
        rw [hL0] at hz
        -- Every generator of L 0 lies in K_T, so L 0 ⊆ algClosureSubfield K_T
        have hsub_KT : Subfield.closure
            (Set.range (algebraMap ℂ (MωBar d)) ∪
             Set.range (fun j : Fin d => algebraMap (Mω d) (MωBar d) (algebraMap (Cω d) (Mω d) (Cω.coord j)))) ≤
            K_T := by
          rw [Subfield.closure_le]
          rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
          · refine ⟨algebraMap L_i (RatFunc L_i) ⟨algebraMap ℂ (MωBar d) a, hC_Li_mem a⟩, ?_⟩
            change φ (algebraMap L_i (RatFunc L_i) ⟨algebraMap ℂ (MωBar d) a, hC_Li_mem a⟩) =
              algebraMap ℂ (MωBar d) a
            rw [φ.commutes]; rfl
          · by_cases hji : j = i
            · subst hji; exact ⟨RatFunc.X, ratFuncEmbed_X L_i xi hxi_trans⟩
            · refine ⟨algebraMap L_i (RatFunc L_i) ⟨_, mem_algClosureSubfield_iff.mpr
                (isAlgebraic_algebraMap (⟨_, Subfield.subset_closure (Or.inr ⟨j, hji, rfl⟩)⟩ : Subfield.closure _))⟩, ?_⟩
              change φ (algebraMap L_i (RatFunc L_i) _) = _
              rw [φ.commutes]; rfl
        have hz_alg := mem_algClosureSubfield_iff.mp hz
        obtain ⟨p, hp0, hpeval⟩ := hz_alg
        refine ⟨p.map (Subfield.inclusion hsub_KT), ?_, ?_⟩
        · exact (Polynomial.map_ne_zero_iff (Subfield.inclusion hsub_KT).injective).mpr hp0
        · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          exact hpeval
      let Sfin : Set (MωBar d) := {Q} ∪ Set.range v
      have hSfin_fin : Sfin.Finite := (Set.finite_singleton Q).union (Set.finite_range v)
      let F := IntermediateField.adjoin K_T Sfin
      haveI : FiniteDimensional K_T F := by
        have hSfin_alg : ∀ z ∈ Sfin, IsIntegral K_T z := by
          rintro z (rfl | ⟨j, rfl⟩)
          · exact (hL0_alg_KT z hQ).isIntegral
          · exact (hL0_alg_KT (v j) (hv j)).isIntegral
        haveI : Finite Sfin := hSfin_fin.to_subtype
        exact IntermediateField.finiteDimensional_adjoin hSfin_alg
      -- Equip F with RatFunc L_i-algebra structure via φ : RatFunc L_i ≃ₐ[L_i] K_T
      let φ_eq : RatFunc L_i ≃+* K_T := RingEquiv.ofBijective
        (φ.toRingHom.codRestrict K_T fun r => ⟨r, rfl⟩)
        ⟨fun a b h => φ.injective (congrArg Subtype.val h), fun ⟨y, r, hr⟩ => ⟨r, Subtype.ext hr⟩⟩
      letI algRF : Algebra (RatFunc L_i) F := RingHom.toAlgebra ((algebraMap K_T F).comp φ_eq.toRingHom)
      letI algLi : Algebra L_i F := RingHom.toAlgebra ((algebraMap (RatFunc L_i) F).comp (algebraMap L_i (RatFunc L_i)))
      haveI : IsScalarTower L_i (RatFunc L_i) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : FiniteDimensional (RatFunc L_i) F := by
        obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K_T) (M := F)
        refine Module.Finite.of_fg_top ⟨s, ?_⟩
        ext x; simp only [Submodule.mem_top, iff_true]
        have hx : x ∈ Submodule.span K_T (s : Set F) := by rw [hs]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro y hy; exact Submodule.subset_span hy
        · exact Submodule.zero_mem _
        · intro y z _ _ hy hz; exact Submodule.add_mem _ hy hz
        · intro r y _ hy
          have : r • y = (φ_eq.symm r) • y := by
            change algebraMap K_T F r * y = algebraMap K_T F (φ_eq (φ_eq.symm r)) * y
            rw [φ_eq.apply_symm_apply]
          rw [this]; exact Submodule.smul_mem _ _ hy
      -- Restrict barDeriv i to F, show it equals algExtDeriv (ratFuncDeriv L_i)
      have hφ_deriv : ∀ r : RatFunc L_i, barDeriv i (φ r) = φ (ratFuncDeriv L_i r) := by
        intro r
        have hpoly_d : ∀ s : L_i[X], barDeriv i (φ (algebraMap L_i[X] (RatFunc L_i) s)) =
            φ (ratFuncDeriv L_i (algebraMap L_i[X] (RatFunc L_i) s)) := by
          intro s
          rw [ratFuncDeriv_algebraMap]
          have h1 : φ (algebraMap L_i[X] (RatFunc L_i) s) = aeval xi s := by
            change IsLocalization.lift _ (algebraMap L_i[X] (RatFunc L_i) s) = aeval xi s
            rw [IsLocalization.lift_eq]; rfl
          have h2 : φ (algebraMap L_i[X] (RatFunc L_i) s.derivative) = aeval xi s.derivative := by
            change IsLocalization.lift _ (algebraMap L_i[X] (RatFunc L_i) s.derivative) = _
            rw [IsLocalization.lift_eq]; rfl
          rw [h1, h2, deriv_aeval_eq_zero_base (barDeriv i) L_i hLi_zero xi s, hDxi, mul_one]
        have hq_ne : algebraMap L_i[X] (RatFunc L_i) r.denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
        have hq_ne' : φ (algebraMap L_i[X] (RatFunc L_i) r.denom) ≠ 0 :=
          fun h0 => hq_ne (φ.injective (by simpa using h0))
        rw [← RatFunc.num_div_denom r, map_div₀, deriv_div_eq (barDeriv i) hq_ne',
          hpoly_d r.num, hpoly_d r.denom, deriv_div_eq (ratFuncDeriv L_i) hq_ne,
          map_div₀, map_sub, map_mul, map_mul, map_pow]
      have hbar_F : ∀ x : F, barDeriv i x.1 ∈ F := by
        -- barDeriv i preserves K_T (since it vanishes on L_i and sends xi ↦ 1) and hence F (algebraic over K_T)!
        have hKT_deriv : ∀ y ∈ K_T, barDeriv i y ∈ K_T := by
          rintro _ ⟨r, rfl⟩
          change barDeriv i (φ r) ∈ K_T
          rw [hφ_deriv r]
          exact ⟨ratFuncDeriv L_i r, rfl⟩
        intro x
        have hx_int : IsIntegral K_T x.1 := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral |> fun h => by
          obtain ⟨p, hpm, hpe⟩ := h
          refine ⟨p, hpm, ?_⟩
          have := congrArg F.val hpe
          simpa using this
        rw [deriv_eq_subfield_formula (barDeriv i) K_T hKT_deriv hx_int]
        have haev : ∀ p : K_T[X], aeval x.1 p ∈ F := fun p => by
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact F.add_mem ih₁ ih₂
          | monomial n a =>
            rw [aeval_monomial]
            exact F.mul_mem (F.algebraMap_mem a) (pow_mem x.2 n)
        exact F.div_mem (F.neg_mem (haev _)) (haev _)
      have hcoe_Li : ∀ a : L_i, ((algebraMap L_i F a : F) : MωBar d) = a.1 := fun a => by
        change (φ (algebraMap L_i (RatFunc L_i) a) : MωBar d) = a.1
        exact φ.commutes a
      let DF : Derivation L_i F F :=
        { toFun := fun x => ⟨barDeriv i x.1, hbar_F x⟩
          map_add' := fun x y => Subtype.ext (map_add _ _ _)
          map_smul' := fun a x => Subtype.ext (by
            change barDeriv i ((algebraMap L_i F a * x : F) : MωBar d) =
              ((algebraMap L_i F a * ⟨barDeriv i x.1, hbar_F x⟩ : F) : MωBar d)
            rw [IntermediateField.coe_mul, IntermediateField.coe_mul, hcoe_Li,
              Derivation.leibniz, smul_eq_mul, smul_eq_mul, hLi_zero a.1 a.2, mul_zero, add_zero])
          map_one_eq_zero' := Subtype.ext (Derivation.map_one_eq_zero _)
          leibniz' := fun x y => Subtype.ext (Derivation.leibniz _ _ _) }
      have hDF_eq : DF = algExtDeriv (E := F) (ratFuncDeriv L_i) := by
        apply algExtDeriv_unique (K := RatFunc L_i) (E := F)
        intro r
        apply Subtype.ext
        change barDeriv i (φ r) = φ (ratFuncDeriv L_i r)
        exact hφ_deriv r
      -- Apply No-Poles Lemma with λ = 0!
      let QF : F := ⟨Q, IntermediateField.subset_adjoin K_T Sfin (Or.inl rfl)⟩
      let vF : Fin q → F := fun j => ⟨v j, IntermediateField.subset_adjoin K_T Sfin (Or.inr ⟨j, rfl⟩)⟩
      have hvF : ∀ j, vF j ≠ 0 := fun j h0 => hv0 j (congrArg Subtype.val h0)
      let cLi : Fin q → L_i := fun j => ⟨(c j).1, hCBar_Li (c j).2⟩
      have hQF_eq : algExtDeriv (E := F) (ratFuncDeriv L_i) QF =
          (∑ j : Fin q, algebraMap L_i F (cLi j) *
            (algExtDeriv (E := F) (ratFuncDeriv L_i) (vF j) / vF j)) +
          algebraMap L_i F 0 * (algebraMap (RatFunc L_i) F RatFunc.X)⁻¹ := by
        rw [← hDF_eq, map_zero, zero_mul, add_zero]
        apply Subtype.ext
        simpa [DF, QF, vF, cLi, hcoe_Li] using (heq i).symm
      obtain ⟨a, ha⟩ := no_poles_lemma (L := L_i) (F := F) QF cLi vF hvF 0 hQF_eq
      have hQ_in_Li : Q ∈ L_i := by
        have := congrArg Subtype.val ha
        rw [hcoe_Li] at this
        change Q = a.1 at this
        rw [this]; exact a.2
      exact hLi_zero Q hQ_in_Li
    exact ⟨⟨Q, constField_MωBar_CBar Q hQ_const⟩, Fin.elim0, by simp⟩
  | succ k ih =>
    intro hk q c v Q hv hv0 hQ heq
    let kFin : Fin t := ⟨k, hk⟩
    let Lprev := L kFin.castSucc
    let Lcurr := L kFin.succ
    have hLprev_alg : IsAlgClosed Lprev := by
      cases k with
      | zero => rw [show Lprev = L 0 from rfl, hL0]; exact isAlgClosed_algClosureSubfield _
      | succ k' =>
        change IsAlgClosed (L (Fin.succ ⟨k', Nat.lt_of_succ_lt hk⟩))
        rw [hLstep ⟨k', Nat.lt_of_succ_lt hk⟩]
        exact isAlgClosed_algClosureSubfield _
    -- Case 1: g kFin ∈ Lprev (so Lcurr = Lprev)
    by_cases hgk_mem : g kFin ∈ Lprev
    · have hL_eq : Lcurr = Lprev := by
        have h1 : Lcurr = algClosureSubfield (Subfield.closure ((Lprev : Set (MωBar d)) ∪ {g kFin})) :=
          hLstep kFin
        rw [h1]
        have hcl : Subfield.closure ((Lprev : Set (MωBar d)) ∪ {g kFin}) = Lprev := by
          apply le_antisymm
          · rw [Subfield.closure_le]
            rintro x (hx | rfl)
            · exact hx
            · exact hgk_mem
          · exact fun x hx => Subfield.subset_closure (Or.inl hx)
        rw [hcl]
        ext x
        rw [mem_algClosureSubfield_iff]
        constructor
        · intro halg
          haveI := hLprev_alg
          obtain ⟨a, ha⟩ := exists_eq_algebraMap_of_isAlgebraic halg
          rw [ha]; exact a.2
        · intro hx; exact isAlgebraic_algebraMap (⟨x, hx⟩ : Lprev)
      have hv' : ∀ j, v j ∈ Lprev := fun j => hL_eq ▸ hv j
      have hQ' : Q ∈ Lprev := hL_eq ▸ hQ
      obtain ⟨c₀, α, hα⟩ := ih (Nat.le_of_lt hk) c v Q hv' hv0 hQ' heq
      refine ⟨c₀, Fin.snoc α 0, ?_⟩
      rw [hα, Fin.sum_univ_castSucc]
      simp [Fin.snoc]
    -- Case 2: T := g kFin ∉ Lprev, so T is transcendental over Lprev (since Lprev is algebraically closed!)
    · let T := g kFin
      haveI : IsAlgClosed Lprev := hLprev_alg
      letI : Algebra ℂ Lprev := RingHom.toAlgebra
        { toFun := fun a => ⟨algebraMap ℂ (MωBar d) a, hL_C kFin.castSucc a⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
      have : IsScalarTower ℂ Lprev (MωBar d) := IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : CharZero Lprev := charZero_of_injective_algebraMap (algebraMap ℂ Lprev).injective
      have hT_trans : ¬IsAlgebraic Lprev T := by
        intro halg
        obtain ⟨a, ha⟩ := exists_eq_algebraMap_of_isAlgebraic halg
        exact hgk_mem (show T ∈ Lprev by rw [ha]; exact a.2)
      -- Embed RatFunc Lprev into MωBar d via X ↦ T
      let φ := ratFuncEmbed Lprev T hT_trans
      let K_T : Subfield (MωBar d) := φ.toRingHom.fieldRange
      have hLcurr_alg_KT : ∀ z ∈ Lcurr, IsAlgebraic K_T z := by
        intro z hz
        change z ∈ L kFin.succ at hz
        rw [hLstep kFin] at hz
        have hsub : Subfield.closure ((Lprev : Set (MωBar d)) ∪ {T}) ≤ K_T := by
          rw [Subfield.closure_le]
          rintro x (hx | rfl)
          · exact ⟨algebraMap Lprev (RatFunc Lprev) ⟨x, hx⟩, by change φ _ = _; rw [φ.commutes]; rfl⟩
          · exact ⟨RatFunc.X, ratFuncEmbed_X Lprev T hT_trans⟩
        obtain ⟨p, hp0, hpeval⟩ := mem_algClosureSubfield_iff.mp hz
        exact ⟨p.map (Subfield.inclusion hsub),
          (Polynomial.map_ne_zero_iff (Subfield.inclusion hsub).injective).mpr hp0,
          by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hpeval⟩
      -- Finite extension F / K_T containing Q and all v_j
      let Sfin : Set (MωBar d) := {Q} ∪ Set.range v
      have hSfin_fin : Sfin.Finite := (Set.finite_singleton Q).union (Set.finite_range v)
      let F := IntermediateField.adjoin K_T Sfin
      haveI : FiniteDimensional K_T F := by
        haveI : Finite Sfin := hSfin_fin.to_subtype
        exact IntermediateField.finiteDimensional_adjoin (by
          rintro z (rfl | ⟨j, rfl⟩)
          · exact (hLcurr_alg_KT z hQ).isIntegral
          · exact (hLcurr_alg_KT (v j) (hv j)).isIntegral)
      let φ_eq : RatFunc Lprev ≃+* K_T := RingEquiv.ofBijective
        (φ.toRingHom.codRestrict K_T fun r => ⟨r, rfl⟩)
        ⟨fun a b h => φ.injective (congrArg Subtype.val h), fun ⟨y, r, hr⟩ => ⟨r, Subtype.ext hr⟩⟩
      letI algRF : Algebra (RatFunc Lprev) F := RingHom.toAlgebra ((algebraMap K_T F).comp φ_eq.toRingHom)
      letI algLp : Algebra Lprev F := RingHom.toAlgebra ((algebraMap (RatFunc Lprev) F).comp (algebraMap Lprev (RatFunc Lprev)))
      letI algC_F : Algebra ℂ F := RingHom.toAlgebra ((algebraMap Lprev F).comp (algebraMap ℂ Lprev))
      haveI : IsScalarTower Lprev (RatFunc Lprev) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : IsScalarTower ℂ Lprev F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : IsScalarTower ℂ Lprev (RatFunc Lprev) := IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : IsScalarTower ℂ (RatFunc Lprev) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : FiniteDimensional (RatFunc Lprev) F := by
        obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K_T) (M := F)
        refine Module.Finite.of_fg_top ⟨s, ?_⟩
        ext x; simp only [Submodule.mem_top, iff_true]
        have hx : x ∈ Submodule.span K_T (s : Set F) := by rw [hs]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro y hy; exact Submodule.subset_span hy
        · exact Submodule.zero_mem _
        · intro y z _ _ hy hz; exact Submodule.add_mem _ hy hz
        · intro r y _ hy
          have : r • y = (φ_eq.symm r) • y := by
            change algebraMap K_T F r * y = algebraMap K_T F (φ_eq (φ_eq.symm r)) * y
            rw [φ_eq.apply_symm_apply]
          rw [this]; exact Submodule.smul_mem _ _ hy
      -- Restrict barDeriv i to Lprev, RatFunc Lprev, and F!
      have hbar_Lp : ∀ (i : Fin d) (a : Lprev), barDeriv i a.1 ∈ Lprev :=
        fun i a => hL_deriv kFin.castSucc i a.1 a.2
      let DLp : Fin d → Derivation ℂ Lprev Lprev := fun i =>
        { toFun := fun a => ⟨barDeriv i a.1, hbar_Lp i a⟩
          map_add' := fun a b => Subtype.ext (map_add _ _ _)
          map_smul' := fun r a => Subtype.ext (by
            change barDeriv i ((algebraMap ℂ Lprev r * a : Lprev) : MωBar d) =
              ((algebraMap ℂ Lprev r * ⟨barDeriv i a.1, hbar_Lp i a⟩ : Lprev) : MωBar d)
            rw [Subfield.coe_mul, Subfield.coe_mul]
            change barDeriv i (algebraMap ℂ (MωBar d) r * a.1) =
              algebraMap ℂ (MωBar d) r * barDeriv i a.1
            rw [← Algebra.smul_def, ← Algebra.smul_def, (barDeriv i).map_smul])
          map_one_eq_zero' := Subtype.ext (Derivation.map_one_eq_zero _)
          leibniz' := fun a b => Subtype.ext (Derivation.leibniz _ _ _) }
      -- barDeriv i preserves K_T (because barDeriv i T ∈ K_T in both exp and log cases!)
      have hT_deriv_KT : ∀ i : Fin d, barDeriv i T ∈ K_T := by
        intro i
        rcases hgate kFin with ⟨hg, _⟩ | ⟨hu, _, hdg⟩ | ⟨_, w, hw, _, hdg⟩
        · exact absurd hg hgk_mem
        · rw [hdg i]
          exact K_T.mul_mem ⟨algebraMap Lprev (RatFunc Lprev) ⟨barDeriv i (gen kFin), hL_deriv kFin.castSucc i _ hu⟩,
            by change φ _ = _; rw [φ.commutes]; rfl⟩ ⟨RatFunc.X, ratFuncEmbed_X Lprev T hT_trans⟩
        · rw [hdg i]
          exact ⟨algebraMap Lprev (RatFunc Lprev) ⟨barDeriv i w / w,
            Lprev.div_mem (hL_deriv kFin.castSucc i w hw) hw⟩, by change φ _ = _; rw [φ.commutes]; rfl⟩
      have hKT_deriv : ∀ (i : Fin d) (y : MωBar d), y ∈ K_T → barDeriv i y ∈ K_T := by
        rintro i _ ⟨r, rfl⟩
        change barDeriv i (φ r) ∈ K_T
        have hpoly_KT : ∀ s : Lprev[X], barDeriv i (φ (algebraMap Lprev[X] (RatFunc Lprev) s)) ∈ K_T := by
          intro s
          have h1 : φ (algebraMap Lprev[X] (RatFunc Lprev) s) = aeval T s := by
            change IsLocalization.lift _ (algebraMap Lprev[X] (RatFunc Lprev) s) = aeval T s
            rw [IsLocalization.lift_eq]; rfl
          rw [h1, deriv_aeval_eq (DLp i) (barDeriv i) (fun _ => rfl) T s]
          have haev_KT : ∀ u : Lprev[X], aeval T u ∈ K_T := fun u =>
            ⟨algebraMap Lprev[X] (RatFunc Lprev) u, by
              change IsLocalization.lift _ (algebraMap Lprev[X] (RatFunc Lprev) u) = aeval T u
              rw [IsLocalization.lift_eq]; rfl⟩
          exact K_T.add_mem (haev_KT _) (K_T.mul_mem (haev_KT _) (hT_deriv_KT i))
        have hq_ne : algebraMap Lprev[X] (RatFunc Lprev) r.denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
        have hq_ne' : φ (algebraMap Lprev[X] (RatFunc Lprev) r.denom) ≠ 0 :=
          fun h0 => hq_ne (φ.injective (by simpa using h0))
        rw [← RatFunc.num_div_denom r, map_div₀, deriv_div_eq (barDeriv i) hq_ne']
        exact K_T.div_mem (K_T.sub_mem (K_T.mul_mem (hpoly_KT r.num) ⟨_, rfl⟩)
          (K_T.mul_mem ⟨_, rfl⟩ (hpoly_KT r.denom))) (K_T.pow_mem ⟨_, rfl⟩ 2)
      -- Pull barDeriv i back to RatFunc Lprev and restrict to F
      let DRF : Fin d → Derivation ℂ (RatFunc Lprev) (RatFunc Lprev) := fun i =>
        { toFun := fun r => φ_eq.symm ⟨barDeriv i (φ r), hKT_deriv i (φ r) ⟨r, rfl⟩⟩
          map_add' := fun r s => by apply φ_eq.injective; apply Subtype.ext; simp [map_add]
          map_smul' := fun a r => by
            apply φ_eq.injective; apply Subtype.ext
            rw [RingEquiv.apply_symm_apply]
            have hsmul : ∀ x : RatFunc Lprev, φ (a • x) = a • φ x := fun x => by
              rw [Algebra.smul_def, Algebra.smul_def, map_mul]
              congr 1; rw [IsScalarTower.algebraMap_apply ℂ Lprev (RatFunc Lprev), φ.commutes]; rfl
            change barDeriv i (φ (a • r)) = φ (a • φ_eq.symm ⟨barDeriv i (φ r), _⟩)
            rw [hsmul, (barDeriv i).map_smul, hsmul]
            congr 1
            exact (congrArg Subtype.val (φ_eq.apply_symm_apply ⟨barDeriv i (φ r), _⟩)).symm
          map_one_eq_zero' := by apply φ_eq.injective; apply Subtype.ext; simp
          leibniz' := fun r s => by
            apply φ_eq.injective; apply Subtype.ext
            simp only [map_mul, map_add, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
              RingEquiv.apply_symm_apply]
            change barDeriv i (φ r * φ s) = φ r * barDeriv i (φ s) + φ s * barDeriv i (φ r)
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] }
      have hDRF_apply : ∀ (i : Fin d) (r : RatFunc Lprev), φ (DRF i r) = barDeriv i (φ r) := fun i r =>
        congrArg Subtype.val (φ_eq.apply_symm_apply ⟨barDeriv i (φ r), hKT_deriv i (φ r) ⟨r, rfl⟩⟩)
      have hbar_F : ∀ (i : Fin d) (x : F), barDeriv i x.1 ∈ F := by
        intro i x
        have hx_int : IsIntegral K_T x.1 := by
          obtain ⟨p, hpm, hpe⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K_T) x).isIntegral
          exact ⟨p, hpm, by simpa using congrArg F.val hpe⟩
        rw [deriv_eq_subfield_formula (barDeriv i) K_T (hKT_deriv i) hx_int]
        have haev : ∀ p : K_T[X], aeval x.1 p ∈ F := fun p => by
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ => rw [map_add]; exact F.add_mem ih₁ ih₂
          | monomial n a => rw [aeval_monomial]; exact F.mul_mem (F.algebraMap_mem a) (pow_mem x.2 n)
        exact F.div_mem (F.neg_mem (haev _)) (haev _)
      have hcoe_RF : ∀ r : RatFunc Lprev, ((algebraMap (RatFunc Lprev) F r : F) : MωBar d) = φ r :=
        fun _ => rfl
      have hcoe_Lp : ∀ a : Lprev, ((algebraMap Lprev F a : F) : MωBar d) = a.1 := fun a => by
        change (φ (algebraMap Lprev (RatFunc Lprev) a) : MωBar d) = a.1
        exact φ.commutes a
      have hcoe_C : ∀ c : ℂ, ((algebraMap ℂ F c : F) : MωBar d) = algebraMap ℂ (MωBar d) c := fun c => by
        change ((algebraMap Lprev F (algebraMap ℂ Lprev c) : F) : MωBar d) = _
        rw [hcoe_Lp]; rfl
      let DF : Fin d → Derivation ℂ F F := fun i =>
        { toFun := fun x => ⟨barDeriv i x.1, hbar_F i x⟩
          map_add' := fun x y => Subtype.ext (map_add _ _ _)
          map_smul' := fun r x => Subtype.ext (by
            change barDeriv i ((algebraMap ℂ F r * x : F) : MωBar d) =
              ((algebraMap ℂ F r * ⟨barDeriv i x.1, hbar_F i x⟩ : F) : MωBar d)
            rw [IntermediateField.coe_mul, IntermediateField.coe_mul, hcoe_C,
              ← Algebra.smul_def, ← Algebra.smul_def, (barDeriv i).map_smul])
          map_one_eq_zero' := Subtype.ext (Derivation.map_one_eq_zero _)
          leibniz' := fun x y => Subtype.ext (Derivation.leibniz _ _ _) }
      have hDF_ext : ∀ (i : Fin d) (r : RatFunc Lprev),
          DF i (algebraMap (RatFunc Lprev) F r) = algebraMap (RatFunc Lprev) F (DRF i r) := by
        intro i r; apply Subtype.ext
        exact (hDRF_apply i r).symm
      have hDRF_ext : ∀ (i : Fin d) (a : Lprev),
          DRF i (algebraMap Lprev (RatFunc Lprev) a) = algebraMap Lprev (RatFunc Lprev) (DLp i a) := by
        intro i a; apply φ.injective
        change φ _ = φ _
        rw [hDRF_apply, φ.commutes, φ.commutes]; rfl
      -- Elements Q, v_j in F, and norms N_j = Algebra.norm (RatFunc Lprev) (vF j)
      let QF : F := ⟨Q, IntermediateField.subset_adjoin K_T Sfin (Or.inl rfl)⟩
      let vF : Fin q → F := fun j => ⟨v j, IntermediateField.subset_adjoin K_T Sfin (Or.inr ⟨j, rfl⟩)⟩
      have hvF : ∀ j, vF j ≠ 0 := fun j h0 => hv0 j (congrArg Subtype.val h0)
      let degF : ℕ := Module.finrank (RatFunc Lprev) F
      have hdegF_pos : 0 < degF := Module.finrank_pos
      have hdegF_neC : (degF : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdegF_pos.ne'
      let dT : Derivation Lprev F F := algExtDeriv (E := F) (ratFuncDeriv Lprev)
      let dT_C : Derivation ℂ F F := dT.restrictScalars ℂ
      -- Now split into Exp case vs Log case!
      rcases hgate kFin with ⟨hg, _⟩ | ⟨hu, hT0, hdg⟩ | ⟨hgen_eq, w, hw, hw0, hdg⟩
      · exact absurd hg hgk_mem
      · -- EXPONENTIAL CASE: D_i T = D_i u * T
        let uLp : Lprev := ⟨gen kFin, hu⟩
        have hDRF_X : ∀ i : Fin d, DRF i RatFunc.X = algebraMap Lprev (RatFunc Lprev) (DLp i uLp) * RatFunc.X := by
          intro i; apply φ.injective
          change φ _ = φ _
          rw [hDRF_apply, map_mul, φ.commutes, ratFuncEmbed_X]
          exact hdg i
        -- θ = T • dT commutes with every DF i on F!
        let θ : Derivation ℂ F F := (algebraMap (RatFunc Lprev) F RatFunc.X) • dT_C
        have hθ_comm : ∀ (i : Fin d) (x : F), DF i (θ x) = θ (DF i x) := by
          intro i
          apply deriv_comm_of_algExt (K := RatFunc Lprev) (E := F) (DF i) θ
          intro r
          -- Verify derivBracket (DF i) θ vanishes on RatFunc Lprev
          have hbr_a : ∀ a : Lprev, derivBracket (DF i) θ
              (algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) a)) = 0 := by
            intro a
            change DF i (θ _) - θ (DF i _) = 0
            have h1 : θ (algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) a)) = 0 := by
              change algebraMap (RatFunc Lprev) F RatFunc.X * dT (algebraMap Lprev F a) = 0
              rw [Derivation.map_algebraMap, mul_zero]
            have h2 : DF i (algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) a)) =
                algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) (DLp i a)) := by
              rw [hDF_ext, hDRF_ext]
            have h3 : θ (algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) (DLp i a))) = 0 := by
              change algebraMap (RatFunc Lprev) F RatFunc.X * dT (algebraMap Lprev F (DLp i a)) = 0
              rw [Derivation.map_algebraMap, mul_zero]
            rw [h1, map_zero, h2, h3, sub_self]
          have hbr_X : derivBracket (DF i) θ (algebraMap (RatFunc Lprev) F RatFunc.X) = 0 := by
            change DF i (θ _) - θ (DF i _) = 0
            have hθX : θ (algebraMap (RatFunc Lprev) F RatFunc.X) = algebraMap (RatFunc Lprev) F RatFunc.X := by
              change algebraMap (RatFunc Lprev) F RatFunc.X * algExtDeriv (E := F) (ratFuncDeriv Lprev)
                (algebraMap (RatFunc Lprev) F RatFunc.X) = _
              rw [algExtDeriv_algebraMap, ratFuncDeriv_X, map_one, mul_one]
            have hDFX : DF i (algebraMap (RatFunc Lprev) F RatFunc.X) =
                algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) (DLp i uLp)) *
                  algebraMap (RatFunc Lprev) F RatFunc.X := by
              rw [hDF_ext, hDRF_X, map_mul]
            have hθu : θ (algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) (DLp i uLp))) = 0 := by
              change algebraMap (RatFunc Lprev) F RatFunc.X * dT (algebraMap Lprev F (DLp i uLp)) = 0
              rw [Derivation.map_algebraMap, mul_zero]
            rw [hθX, hDFX, Derivation.leibniz, hθX, hθu, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, sub_self]
          have hpoly_br : ∀ p : Lprev[X],
              derivBracket (DF i) θ (algebraMap (RatFunc Lprev) F (algebraMap Lprev[X] (RatFunc Lprev) p)) = 0 := by
            intro p
            refine Polynomial.induction_on p (fun a => hbr_a a)
              (fun p₁ p₂ ih₁ ih₂ => by rw [map_add, map_add, map_add, ih₁, ih₂, add_zero])
              (fun n a ih => by
                rw [pow_succ, ← mul_assoc, map_mul, map_mul, Derivation.leibniz, ih, RatFunc.algebraMap_X, hbr_X,
                  smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero])
          have hq_ne : algebraMap Lprev[X] (RatFunc Lprev) r.denom ≠ 0 :=
            RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
          have hq_neF : algebraMap (RatFunc Lprev) F (algebraMap Lprev[X] (RatFunc Lprev) r.denom) ≠ 0 :=
            fun h0 => hq_ne ((algebraMap (RatFunc Lprev) F).injective (by simpa using h0))
          rw [← RatFunc.num_div_denom r, map_div₀]
          -- Commutator of derivations vanishes on a / b if it vanishes on a and b!
          have hbr_zero : ∀ a b : F, b ≠ 0 →
              derivBracket (DF i) θ a = 0 → derivBracket (DF i) θ b = 0 →
              derivBracket (DF i) θ (a / b) = 0 := fun a b hb ha hb' => by
            rw [deriv_div_eq (derivBracket (DF i) θ) hb, ha, hb']; simp
          exact sub_eq_zero.mp (hbr_zero _ _ hq_neF (hpoly_br r.num) (hpoly_br r.denom))
        -- Apply θ to heq: DF i (θ QF - ∑ c_j θ(vF j)/vF j) = 0 for all i
        let cLp : Fin q → Lprev := fun j => ⟨(c j).1, hL_CBar kFin.castSucc (c j).2⟩
        have hDF_cLp : ∀ (i : Fin d) (j : Fin q), DF i (algebraMap Lprev F (cLp j)) = 0 := fun i j => by
          apply Subtype.ext
          change barDeriv i ((algebraMap Lprev F (cLp j) : F) : MωBar d) = 0
          rw [hcoe_Lp]
          exact barDeriv_eq_zero_of_mem_CBar (c j).2 i
        let lamF : F := θ QF - ∑ j : Fin q, algebraMap Lprev F (cLp j) * (θ (vF j) / vF j)
        have hlam_const : ∀ i : Fin d, barDeriv i lamF.1 = 0 := by
          intro i
          suffices h0 : DF i lamF = 0 from congrArg Subtype.val h0
          have h1 : DF i (θ QF) = θ (DF i QF) := hθ_comm i QF
          have h2 : ∀ j : Fin q, DF i (θ (vF j) / vF j) = θ (DF i (vF j) / vF j) := fun j => by
            rw [deriv_div_eq (DF i) (hvF j), deriv_div_eq θ (hvF j), hθ_comm i (vF j)]
            ring
          have hθ_cLp : ∀ j : Fin q, θ (algebraMap Lprev F (cLp j)) = 0 := fun j => by
            change algebraMap (RatFunc Lprev) F RatFunc.X * dT (algebraMap Lprev F (cLp j)) = 0
            rw [Derivation.map_algebraMap, mul_zero]
          have hsum_eq : DF i QF = ∑ j : Fin q, algebraMap Lprev F (cLp j) * (DF i (vF j) / vF j) := by
            apply Subtype.ext
            simpa [DF, QF, vF, cLp, hcoe_Lp] using (heq i).symm
          simp only [lamF, map_sub, map_sum, Derivation.leibniz, hDF_cLp, hθ_cLp,
            smul_eq_mul, mul_zero, add_zero, h1, h2, hsum_eq, sub_self]
        have hlam_CBar : lamF.1 ∈ CBar d := constField_MωBar_CBar lamF.1 hlam_const
        let lamLp : Lprev := ⟨lamF.1, hL_CBar kFin.castSucc hlam_CBar⟩
        -- Apply No-Poles Lemma to QF with λ = lamLp!
        have hX_neF : algebraMap (RatFunc Lprev) F RatFunc.X ≠ 0 := fun h0 =>
          RatFunc.X_ne_zero ((algebraMap (RatFunc Lprev) F).injective (by simpa using h0))
        have hNoPoles_eq : dT QF =
            (∑ j : Fin q, algebraMap Lprev F (cLp j) * (dT (vF j) / vF j)) +
            algebraMap Lprev F lamLp * (algebraMap (RatFunc Lprev) F RatFunc.X)⁻¹ := by
          have hlamF_eq : lamF = algebraMap Lprev F lamLp := by
            apply Subtype.ext; rw [hcoe_Lp]
          have hmul : algebraMap (RatFunc Lprev) F RatFunc.X * dT QF =
              algebraMap (RatFunc Lprev) F RatFunc.X *
                (∑ j : Fin q, algebraMap Lprev F (cLp j) * (dT (vF j) / vF j)) +
              algebraMap Lprev F lamLp := by
            have hdef : θ QF = (∑ j : Fin q, algebraMap Lprev F (cLp j) * (θ (vF j) / vF j)) + lamF :=
              eq_add_of_sub_eq' rfl
            rw [hlamF_eq] at hdef
            change θ QF = _
            rw [hdef, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            change algebraMap Lprev F (cLp j) * ((algebraMap (RatFunc Lprev) F RatFunc.X * dT (vF j)) / vF j) = _
            ring
          have := congrArg ((algebraMap (RatFunc Lprev) F RatFunc.X)⁻¹ * ·) hmul
          simp only [← mul_assoc, inv_mul_cancel₀ hX_neF, one_mul, mul_add] at this
          rw [this, mul_comm (algebraMap (RatFunc Lprev) F RatFunc.X)⁻¹]
        obtain ⟨QLp, hQLp⟩ := no_poles_lemma (L := Lprev) (F := F) QF
          cLp vF hvF lamLp hNoPoles_eq
        -- Take trace of DF i QF = ∑ c_j DF i (vF j) / vF j!
        let N : Fin q → RatFunc Lprev := fun j => Algebra.norm (RatFunc Lprev) (vF j)
        have hN_ne : ∀ j, N j ≠ 0 := fun j => Algebra.norm_ne_zero_iff.mpr (hvF j)
        let cDivLp : Fin q → Lprev := fun j => cLp j / (degF : Lprev)
        have htrace_eq : ∀ i : Fin d,
            ∑ j : Fin q, algebraMap Lprev (RatFunc Lprev) (cDivLp j) * (DRF i (N j) / N j) =
              algebraMap Lprev (RatFunc Lprev) (DLp i QLp) := by
          intro i
          have hDFQ : DF i QF = algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) (DLp i QLp)) := by
            rw [hQLp, IsScalarTower.algebraMap_apply Lprev (RatFunc Lprev) F, hDF_ext, hDRF_ext]
          have hsum_F : ∑ j : Fin q, algebraMap Lprev F (cLp j) * (DF i (vF j) / vF j) = DF i QF := by
            apply Subtype.ext; simpa [DF, QF, vF, cLp, hcoe_Lp] using heq i
          have htr := congrArg (Algebra.trace (RatFunc Lprev) F) hsum_F
          rw [map_sum, hDFQ, Algebra.trace_algebraMap, nsmul_eq_mul,
            show (degF : RatFunc Lprev) = algebraMap Lprev (RatFunc Lprev) (degF : Lprev) from by simp] at htr
          have htr_lhs : ∀ j : Fin q,
              Algebra.trace (RatFunc Lprev) F (algebraMap Lprev F (cLp j) * (DF i (vF j) / vF j)) =
              algebraMap Lprev (RatFunc Lprev) (cLp j) * (DRF i (N j) / N j) := fun j => by
            rw [IsScalarTower.algebraMap_apply Lprev (RatFunc Lprev) F, ← Algebra.smul_def,
              map_smul, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
              trace_logDeriv_eq_logDeriv_norm (DRF i) (DF i) (hDF_ext i) (hvF j)]
          simp_rw [htr_lhs] at htr
          have hdeg_neRF : algebraMap Lprev (RatFunc Lprev) (degF : Lprev) ≠ 0 := by
            intro h0
            have h1 : (degF : Lprev) = 0 := (algebraMap Lprev (RatFunc Lprev)).injective (by simpa using h0)
            exact hdegF_pos.ne' (Nat.cast_eq_zero.mp h1)
          have hmul_inv := congrArg ((algebraMap Lprev (RatFunc Lprev) (degF : Lprev))⁻¹ * ·) htr
          rw [← mul_assoc, inv_mul_cancel₀ hdeg_neRF, one_mul, Finset.mul_sum] at hmul_inv
          rw [← hmul_inv]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [cDivLp, div_eq_mul_inv, map_mul, map_inv₀]; ring
        -- Apply exp-case residue cancellation!
        let a : Fin q → Lprev := fun j => (N j).num.leadingCoeff / (N j).denom.leadingCoeff
        let αk : CBar d := ∑ j : Fin q, (c j / (degF : CBar d)) * (((N j).num.natDegree : CBar d) - ((N j).denom.natDegree : CBar d))
        have hαk_coe : αk.1 = (∑ j : Fin q, cDivLp j * (((N j).num.natDegree : Lprev) - ((N j).denom.natDegree : Lprev))).1 := by
          change (CBar d).subtype αk = Lprev.subtype _
          simp only [αk, cDivLp, cLp, map_sum, map_mul, map_div₀, map_sub, map_natCast]
          rfl
        have ha_ne' : ∀ j, a j ≠ 0 := fun j =>
          div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero (hN_ne j)))
            (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero (N j)))
        have hred : ∀ i : Fin d,
            ∑ j : Fin q, (c j / (degF : CBar d)).1 * (barDeriv i (a j).1 / (a j).1) =
              barDeriv i (QLp.1 - αk.1 * gen kFin) := by
          intro i
          have hcan := (ratFunc_logDeriv_cancel_exp (DLp i) (DRF i) (hDRF_ext i) (DLp i uLp) (hDRF_X i)
            cDivLp N hN_ne (DLp i QLp) (htrace_eq i)).2
          have hcan' : (∑ j : Fin q, (c j / (degF : CBar d)).1 * (barDeriv i (a j).1 / (a j).1)) +
              αk.1 * (DLp i uLp).1 = (DLp i QLp).1 := by
            have h1 := congrArg Lprev.subtype hcan
            rw [map_add, map_sum, map_mul] at h1
            rw [hαk_coe]
            exact Eq.trans (by congr 1) h1
          rw [map_sub, Derivation.leibniz, barDeriv_eq_zero_of_mem_CBar αk.2 i, smul_eq_mul, smul_eq_mul,
            mul_zero, add_zero]
          change _ = (DLp i QLp).1 - αk.1 * (DLp i uLp).1
          linear_combination hcan'
        -- Apply induction hypothesis to QLp - αk * gen kFin ∈ Lprev!
        have hQ_eq : Q = QLp.1 := by
          have h := congrArg Subtype.val hQLp
          rw [hcoe_Lp] at h
          exact h
        obtain ⟨c₀, α, hα⟩ := ih (Nat.le_of_lt hk) (fun j => c j / (degF : CBar d)) (fun j => (a j).1)
          (QLp.1 - αk.1 * gen kFin)
          (fun j => (a j).2) (fun j h0 => ha_ne' j (Subtype.ext h0))
          (Lprev.sub_mem QLp.2 (Lprev.mul_mem (hL_CBar kFin.castSucc αk.2) hu)) hred
        refine ⟨c₀, Fin.snoc α αk, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        change Q = c₀.1 +
          ((∑ x : Fin k, (α x).1 * gen ⟨x.1, Nat.lt_trans x.2 hk⟩) +
            αk.1 * gen kFin)
        rw [hQ_eq]
        linear_combination hα
      · -- LOGARITHMIC CASE: D_i T = D_i w / w ∈ Lprev, gen kFin = T
        let wLp : Lprev := ⟨w, hw⟩
        have hwLp_ne : wLp ≠ 0 := fun h0 => hw0 (congrArg Subtype.val h0)
        have hDRF_X : ∀ i : Fin d, DRF i RatFunc.X =
            algebraMap Lprev (RatFunc Lprev) (DLp i wLp / wLp) := by
          intro i; apply φ.injective
          change φ _ = φ _
          rw [hDRF_apply, φ.commutes, ratFuncEmbed_X]
          exact hdg i
        -- dT_C commutes with every DF i on F!
        have hdT_comm : ∀ (i : Fin d) (x : F), DF i (dT_C x) = dT_C (DF i x) := by
          intro i
          apply deriv_comm_of_algExt (K := RatFunc Lprev) (E := F) (DF i) dT_C
          intro r
          have hbr_a : ∀ a : Lprev, derivBracket (DF i) dT_C
              (algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) a)) = 0 := by
            intro a
            change DF i (dT_C _) - dT_C (DF i _) = 0
            have h1 : dT_C (algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) a)) = 0 :=
              Derivation.map_algebraMap dT a
            have h2 : DF i (algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) a)) =
                algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) (DLp i a)) := by
              rw [hDF_ext, hDRF_ext]
            have h3 : dT_C (algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) (DLp i a))) = 0 :=
              Derivation.map_algebraMap dT (DLp i a)
            rw [h1, map_zero, h2, h3, sub_self]
          have hbr_X : derivBracket (DF i) dT_C (algebraMap (RatFunc Lprev) F RatFunc.X) = 0 := by
            change DF i (dT_C _) - dT_C (DF i _) = 0
            have hdX : dT_C (algebraMap (RatFunc Lprev) F RatFunc.X) = 1 := by
              change algExtDeriv (E := F) (ratFuncDeriv Lprev) (algebraMap (RatFunc Lprev) F RatFunc.X) = 1
              rw [algExtDeriv_algebraMap, ratFuncDeriv_X, map_one]
            have hDFX : DF i (algebraMap (RatFunc Lprev) F RatFunc.X) =
                algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) (DLp i wLp / wLp)) := by
              rw [hDF_ext, hDRF_X]
            have hdw : dT_C (algebraMap (RatFunc Lprev) F (algebraMap Lprev (RatFunc Lprev) (DLp i wLp / wLp))) = 0 :=
              Derivation.map_algebraMap dT (DLp i wLp / wLp)
            rw [hdX, Derivation.map_one_eq_zero, hDFX, hdw, sub_self]
          have hpoly_br : ∀ p : Lprev[X],
              derivBracket (DF i) dT_C (algebraMap (RatFunc Lprev) F (algebraMap Lprev[X] (RatFunc Lprev) p)) = 0 := by
            intro p
            refine Polynomial.induction_on p (fun a => hbr_a a)
              (fun p₁ p₂ ih₁ ih₂ => by rw [map_add, map_add, map_add, ih₁, ih₂, add_zero])
              (fun n a ih => by
                rw [pow_succ, ← mul_assoc, map_mul, map_mul, Derivation.leibniz, ih, RatFunc.algebraMap_X, hbr_X,
                  smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero])
          have hq_ne : algebraMap Lprev[X] (RatFunc Lprev) r.denom ≠ 0 :=
            RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
          have hq_neF : algebraMap (RatFunc Lprev) F (algebraMap Lprev[X] (RatFunc Lprev) r.denom) ≠ 0 :=
            fun h0 => hq_ne ((algebraMap (RatFunc Lprev) F).injective (by simpa using h0))
          rw [← RatFunc.num_div_denom r, map_div₀]
          have hbr_zero : ∀ a b : F, b ≠ 0 →
              derivBracket (DF i) dT_C a = 0 → derivBracket (DF i) dT_C b = 0 →
              derivBracket (DF i) dT_C (a / b) = 0 := fun a b hb ha hb' => by
            rw [deriv_div_eq (derivBracket (DF i) dT_C) hb, ha, hb']; simp
          exact sub_eq_zero.mp (hbr_zero _ _ hq_neF (hpoly_br r.num) (hpoly_br r.denom))
        -- Apply dT_C to heq: dT QF - ∑ c_j dT(vF j)/vF j = βk ∈ CBar d!
        let cLp : Fin q → Lprev := fun j => ⟨(c j).1, hL_CBar kFin.castSucc (c j).2⟩
        have hDF_cLp : ∀ (i : Fin d) (j : Fin q), DF i (algebraMap Lprev F (cLp j)) = 0 := fun i j => by
          apply Subtype.ext
          change barDeriv i ((algebraMap Lprev F (cLp j) : F) : MωBar d) = 0
          rw [hcoe_Lp]
          exact barDeriv_eq_zero_of_mem_CBar (c j).2 i
        have hdT_cLp : ∀ j : Fin q, dT_C (algebraMap Lprev F (cLp j)) = 0 := fun j =>
          Derivation.map_algebraMap dT (cLp j)
        let betF : F := dT_C QF - ∑ j : Fin q, algebraMap Lprev F (cLp j) * (dT_C (vF j) / vF j)
        have hbet_const : ∀ i : Fin d, barDeriv i betF.1 = 0 := by
          intro i
          suffices h0 : DF i betF = 0 from congrArg Subtype.val h0
          have h1 : DF i (dT_C QF) = dT_C (DF i QF) := hdT_comm i QF
          have h2 : ∀ j : Fin q, DF i (dT_C (vF j) / vF j) = dT_C (DF i (vF j) / vF j) := fun j => by
            rw [deriv_div_eq (DF i) (hvF j), deriv_div_eq dT_C (hvF j), hdT_comm i (vF j)]
            ring
          have hsum_eq : DF i QF = ∑ j : Fin q, algebraMap Lprev F (cLp j) * (DF i (vF j) / vF j) := by
            apply Subtype.ext; simpa [DF, QF, vF, cLp, hcoe_Lp] using (heq i).symm
          simp only [betF, map_sub, map_sum, Derivation.leibniz, hDF_cLp, hdT_cLp,
            smul_eq_mul, mul_zero, add_zero, h1, h2, hsum_eq, sub_self]
        let βk : CBar d := ⟨betF.1, constField_MωBar_CBar betF.1 hbet_const⟩
        let βkLp : Lprev := ⟨βk.1, hL_CBar kFin.castSucc βk.2⟩
        -- Set Q0 := QF - βk * T ∈ F; then dT Q0 = ∑ c_j dT(vF j)/vF j, so by No-Poles Q0 ∈ Lprev!
        let Q0F : F := QF - algebraMap Lprev F βkLp * algebraMap (RatFunc Lprev) F RatFunc.X
        have hNoPoles_eq : dT Q0F =
            (∑ j : Fin q, algebraMap Lprev F (cLp j) * (dT (vF j) / vF j)) +
            algebraMap Lprev F 0 * (algebraMap (RatFunc Lprev) F RatFunc.X)⁻¹ := by
          rw [map_zero, zero_mul, add_zero]
          have hdX : dT (algebraMap (RatFunc Lprev) F RatFunc.X) = 1 := by
            rw [algExtDeriv_algebraMap, ratFuncDeriv_X, map_one]
          have hbetF_eq : betF = algebraMap Lprev F βkLp := Subtype.ext (hcoe_Lp βkLp).symm
          have hdβ : dT_C (algebraMap Lprev F βkLp) = 0 :=
            Derivation.map_algebraMap dT βkLp
          have hdQ0 : dT Q0F = dT_C QF - algebraMap Lprev F βkLp := by
            change dT_C (QF - algebraMap Lprev F βkLp * algebraMap (RatFunc Lprev) F RatFunc.X) = _
            rw [map_sub, Derivation.leibniz, hdβ, smul_eq_mul, smul_eq_mul,
              mul_zero, add_zero]
            change dT_C QF - algebraMap Lprev F βkLp * dT (algebraMap (RatFunc Lprev) F RatFunc.X) = _
            rw [hdX, mul_one]
          rw [hdQ0, ← hbetF_eq]
          simp only [betF, sub_sub_cancel]
          rfl
        obtain ⟨Q0Lp, hQ0Lp⟩ := no_poles_lemma (L := Lprev) (F := F) Q0F
          cLp vF hvF 0 hNoPoles_eq
        -- Take trace of ∑ c_j DF i (vF j)/vF j = DF i Q0F + βk * (DLp i wLp / wLp)
        let N : Fin q → RatFunc Lprev := fun j => Algebra.norm (RatFunc Lprev) (vF j)
        have hN_ne : ∀ j, N j ≠ 0 := fun j => Algebra.norm_ne_zero_iff.mpr (hvF j)
        let cDivLp : Fin q → Lprev := fun j => cLp j / (degF : Lprev)
        have htrace_eq : ∀ i : Fin d,
            ∑ j : Fin q, algebraMap Lprev (RatFunc Lprev) (cDivLp j) * (DRF i (N j) / N j) =
              algebraMap Lprev (RatFunc Lprev) (DLp i Q0Lp + βkLp * (DLp i wLp / wLp)) := by
          intro i
          have hDF_βk : DF i (algebraMap Lprev F βkLp) = 0 := by
            apply Subtype.ext
            change barDeriv i ((algebraMap Lprev F βkLp : F) : MωBar d) = 0
            rw [hcoe_Lp]
            exact barDeriv_eq_zero_of_mem_CBar βk.2 i
          have hDFQ : DF i QF = algebraMap (RatFunc Lprev) F
              (algebraMap Lprev (RatFunc Lprev) (DLp i Q0Lp + βkLp * (DLp i wLp / wLp))) := by
            have hQF_split : QF = Q0F + algebraMap Lprev F βkLp * algebraMap (RatFunc Lprev) F RatFunc.X :=
              (sub_add_cancel _ _).symm
            rw [hQF_split, map_add, Derivation.leibniz, hDF_βk, smul_eq_mul,
              smul_eq_mul, mul_zero, add_zero, hQ0Lp,
              IsScalarTower.algebraMap_apply Lprev (RatFunc Lprev) F, hDF_ext, hDRF_ext,
              hDF_ext, hDRF_X, map_add, map_mul, map_add, map_mul,
              IsScalarTower.algebraMap_apply Lprev (RatFunc Lprev) F]
          have hsum_F : ∑ j : Fin q, algebraMap Lprev F (cLp j) * (DF i (vF j) / vF j) = DF i QF := by
            apply Subtype.ext; simpa [DF, QF, vF, cLp, hcoe_Lp] using heq i
          have htr := congrArg (Algebra.trace (RatFunc Lprev) F) hsum_F
          rw [map_sum, hDFQ, Algebra.trace_algebraMap, nsmul_eq_mul,
            show (degF : RatFunc Lprev) = algebraMap Lprev (RatFunc Lprev) (degF : Lprev) from by simp] at htr
          have htr_lhs : ∀ j : Fin q,
              Algebra.trace (RatFunc Lprev) F (algebraMap Lprev F (cLp j) * (DF i (vF j) / vF j)) =
              algebraMap Lprev (RatFunc Lprev) (cLp j) * (DRF i (N j) / N j) := fun j => by
            rw [IsScalarTower.algebraMap_apply Lprev (RatFunc Lprev) F, ← Algebra.smul_def,
              map_smul, Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply,
              trace_logDeriv_eq_logDeriv_norm (DRF i) (DF i) (hDF_ext i) (hvF j)]
          simp_rw [htr_lhs] at htr
          have hdeg_neRF : algebraMap Lprev (RatFunc Lprev) (degF : Lprev) ≠ 0 := by
            intro h0
            have h1 : (degF : Lprev) = 0 := (algebraMap Lprev (RatFunc Lprev)).injective (by simpa using h0)
            exact hdegF_pos.ne' (Nat.cast_eq_zero.mp h1)
          have hmul_inv := congrArg ((algebraMap Lprev (RatFunc Lprev) (degF : Lprev))⁻¹ * ·) htr
          rw [← mul_assoc, inv_mul_cancel₀ hdeg_neRF, one_mul, Finset.mul_sum] at hmul_inv
          rw [← hmul_inv]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [cDivLp, div_eq_mul_inv, map_mul, map_inv₀]; ring
        -- Apply log-case residue cancellation!
        let a : Fin q → Lprev := fun j => (N j).num.leadingCoeff / (N j).denom.leadingCoeff
        have ha_ne : ∀ j, a j ≠ 0 := fun j =>
          div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero (hN_ne j)))
            (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero (N j)))
        -- Combine a_j (with coeff c_j / degF) and w (with coeff -βk) into Fin (q + 1)!
        let c' : Fin (q + 1) → CBar d := Fin.snoc (fun j => c j / (degF : CBar d)) (-βk)
        let v' : Fin (q + 1) → MωBar d := Fin.snoc (fun j => (a j).1) w
        have hred : ∀ i : Fin d,
            ∑ j : Fin (q + 1), (c' j).1 * (barDeriv i (v' j) / v' j) =
              barDeriv i Q0Lp.1 := by
          intro i
          have hcan := (ratFunc_logDeriv_cancel_log (DLp i) (DRF i) (hDRF_ext i) (DLp i wLp / wLp)
            (hDRF_X i) cDivLp N hN_ne _ (htrace_eq i)).2
          have hcan' : (∑ j : Fin q, (c j / (degF : CBar d)).1 * ((DLp i (a j)).1 / (a j).1)) =
              (DLp i Q0Lp).1 + βk.1 * ((DLp i wLp).1 / wLp.1) := by
            have h1 := congrArg Lprev.subtype hcan
            rw [map_sum, map_add, map_mul, map_div₀] at h1
            refine Eq.trans ?_ h1
            refine Finset.sum_congr rfl fun j _ => ?_
            change ((CBar d).subtype (c j / (degF : CBar d))) * ((DLp i (a j)).1 / (a j).1) =
              Lprev.subtype (cDivLp j * (DLp i (a j) / a j))
            simp only [cDivLp, cLp, map_mul, map_div₀, map_natCast]; rfl
          rw [Fin.sum_univ_castSucc]
          simp only [c', v', Fin.snoc_castSucc, Fin.snoc_last, Subfield.coe_neg]
          change (∑ j : Fin q, (c j / (degF : CBar d)).1 * ((DLp i (a j)).1 / (a j).1)) +
            -(βk.1) * ((DLp i wLp).1 / wLp.1) = (DLp i Q0Lp).1
          linear_combination hcan'
        obtain ⟨c₀, α, hα⟩ := ih (Nat.le_of_lt hk) c' v' Q0Lp.1
          (fun j => Fin.lastCases (by simp only [v', Fin.snoc_last]; exact hw)
            (fun j' => by simp only [v', Fin.snoc_castSucc]; exact (a j').2) j)
          (fun j => Fin.lastCases (by simpa [v', Fin.snoc_last] using hw0)
            (fun j' h0 => ha_ne j' (Subtype.ext (by simpa [v', Fin.snoc_castSucc] using h0))) j)
          Q0Lp.2 hred
        refine ⟨c₀, Fin.snoc α βk, ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hQ_eq : Q = Q0Lp.1 + βk.1 * T := by
          have h1 := congrArg F.val hQ0Lp
          simp only [Q0F, QF, map_sub, map_mul] at h1
          change Q - ((algebraMap Lprev F βkLp : F) : MωBar d) *
            ((algebraMap (RatFunc Lprev) F RatFunc.X : F) : MωBar d) =
            ((algebraMap Lprev F Q0Lp : F) : MωBar d) at h1
          rw [hcoe_Lp, hcoe_Lp, hcoe_RF, ratFuncEmbed_X] at h1
          exact eq_add_of_sub_eq h1
        change Q = c₀.1 +
          ((∑ x : Fin k, (α x).1 * gen ⟨x.1, Nat.lt_trans x.2 hk⟩) +
            βk.1 * gen kFin)
        rw [hQ_eq, hgen_eq]
        linear_combination hα

end StructureTheorem

end SingleHeadAttentionLB
