import SingleHeadAttentionLB.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Algebra.CharP.Algebra

namespace SingleHeadAttentionLB
open scoped Matrix

/-!
# Real-Analytic Function Ring `Cω n`, Meromorphic Field `Mω n`, and Affine Embedding

This file implements Steps 1 and 2 of the proof:
1. The integral domain `Cω n` of globally real-analytic functions `(Fin n → ℝ) → ℂ`,
   its coordinate partial derivations `partialDeriv i`, its fraction field `Mω n`,
   the lifted derivations `fracDeriv i`, and the constant-field theorem (`constField_Mω`).
2. The affine embedding `(A, B, c, v) ↦ (X, Q, K, V)` for `N ≥ 4, m ≥ 5`, showing
   `F_{i, 2*m'}(A, B, c, v) = v * ∑ j, p_{ij}(A, B) * c j`.
3. The derivative-closed subring `R ⊂ Cω (2*N'*m' + N' + 1)` containing all gate outputs
   of the embedded circuit, the specialization `ev₀` at `(c, v) = (0, 0)`, the specialized
   circuit `specCircuit C` of size `C.size`, and membership `exp((ABᵀ)_{ij}) ∈ K_t`.
-/

/-! ## Section 1: Globally Real-Analytic Functions `Cω n` -/

/-- Globally real-analytic `ℂ`-valued functions on `ℝ^n`. -/
structure Cω (n : ℕ) where
  toFun : (Fin n → ℝ) → ℂ
  analytic : AnalyticOnNhd ℝ toFun Set.univ

namespace Cω

instance {n : ℕ} : CoeFun (Cω n) (fun _ => (Fin n → ℝ) → ℂ) := ⟨Cω.toFun⟩

@[ext]
lemma ext {n : ℕ} {f g : Cω n} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; simp only [mk.injEq]; funext x; exact h x

instance {n : ℕ} : Zero (Cω n) := ⟨⟨fun _ => 0, analyticOnNhd_const⟩⟩
instance {n : ℕ} : One (Cω n) := ⟨⟨fun _ => 1, analyticOnNhd_const⟩⟩
instance {n : ℕ} : Add (Cω n) := ⟨fun f g => ⟨fun x => f x + g x, f.analytic.add g.analytic⟩⟩
instance {n : ℕ} : Sub (Cω n) := ⟨fun f g => ⟨fun x => f x - g x, f.analytic.sub g.analytic⟩⟩
instance {n : ℕ} : Neg (Cω n) := ⟨fun f => ⟨fun x => -f x, f.analytic.neg⟩⟩
instance {n : ℕ} : Mul (Cω n) := ⟨fun f g => ⟨fun x => f x * g x, f.analytic.mul g.analytic⟩⟩
instance {n : ℕ} : SMul ℂ (Cω n) :=
  ⟨fun c f => ⟨fun x => c * f x, analyticOnNhd_const.mul f.analytic⟩⟩

@[simp] lemma zero_apply {n : ℕ} (x : Fin n → ℝ) : (0 : Cω n) x = 0 := rfl
@[simp] lemma one_apply {n : ℕ} (x : Fin n → ℝ) : (1 : Cω n) x = 1 := rfl
@[simp] lemma add_apply {n : ℕ} (f g : Cω n) (x : Fin n → ℝ) : (f + g) x = f x + g x := rfl
@[simp] lemma sub_apply {n : ℕ} (f g : Cω n) (x : Fin n → ℝ) : (f - g) x = f x - g x := rfl
@[simp] lemma neg_apply {n : ℕ} (f : Cω n) (x : Fin n → ℝ) : (-f) x = -(f x) := rfl
@[simp] lemma mul_apply {n : ℕ} (f g : Cω n) (x : Fin n → ℝ) : (f * g) x = f x * g x := rfl
@[simp] lemma smul_apply {n : ℕ} (c : ℂ) (f : Cω n) (x : Fin n → ℝ) : (c • f) x = c * f x := rfl

instance {n : ℕ} : CommRing (Cω n) where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  add_comm a b := by ext x; exact add_comm _ _
  mul_assoc a b c := by ext x; exact mul_assoc _ _ _
  one_mul a := by ext x; exact one_mul _
  mul_one a := by ext x; exact mul_one _
  left_distrib a b c := by ext x; exact left_distrib _ _ _
  right_distrib a b c := by ext x; exact right_distrib _ _ _
  zero_mul a := by ext x; exact zero_mul _
  mul_zero a := by ext x; exact mul_zero _
  mul_comm a b := by ext x; exact mul_comm _ _
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg _ _

/-- Constant embedding `ℂ →+* Cω n`. -/
def constHom (n : ℕ) : ℂ →+* Cω n where
  toFun c := ⟨fun _ => c, analyticOnNhd_const⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance {n : ℕ} : Algebra ℂ (Cω n) where
  algebraMap := constHom n
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := rfl

@[simp] lemma algebraMap_apply {n : ℕ} (c : ℂ) (x : Fin n → ℝ) :
    (algebraMap ℂ (Cω n) c) x = c := rfl

/-- `Cω n` is nontrivial (`0 ≠ 1`). -/
instance {n : ℕ} : Nontrivial (Cω n) :=
  ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : Cω n => f 0) h
    exact zero_ne_one this⟩⟩

/-- `Cω n` has no zero divisors by the real-analytic identity principle on connected `ℝ^n`. -/
instance {n : ℕ} : NoZeroDivisors (Cω n) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    by_contra h
    push_neg at h
    rcases h with ⟨hf, hg⟩
    have hfx : ∃ x₀, f x₀ ≠ 0 := by
      by_contra hall; push_neg at hall; exact hf (ext hall)
    rcases hfx with ⟨x₀, hx₀⟩
    have hcont : ContinuousAt f x₀ :=
      (f.analytic.continuousOn.continuousAt (Filter.univ_mem))
    have hne : ∀ᶠ x in nhds x₀, f x ≠ 0 :=
      hcont.eventually_ne hx₀
    have hg_ev : ∀ᶠ x in nhds x₀, g x = 0 := by
      filter_upwards [hne] with x hfx'
      have h0 : f x * g x = 0 := congrArg (fun h : Cω n => h x) hfg
      exact (mul_eq_zero.mp h0).resolve_left hfx'
    have hg_zero : Set.EqOn g 0 Set.univ :=
      g.analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x₀) hg_ev
    exact hg (ext fun x => hg_zero (Set.mem_univ x))

/-- `Cω n` is an integral domain. -/
instance {n : ℕ} : IsDomain (Cω n) := NoZeroDivisors.to_isDomain _

/-- Lift a real-valued `AnalyticOnNhd ℝ f Set.univ` function into `Cω n`. -/
def ofReal {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ) : Cω n :=
  ⟨fun x => (f x : ℂ), (Complex.ofRealCLM.analyticOnNhd Set.univ).comp hf (Set.mapsTo_univ _ _)⟩

/-- Coordinate function `x ↦ (x i : ℂ)` in `Cω n`. -/
def coord {n : ℕ} (i : Fin n) : Cω n :=
  ofReal (fun x => x i)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticOnNhd Set.univ)

/-- Reciprocal of an everywhere-nonzero function in `Cω n`. -/
noncomputable def invOfNeZero {n : ℕ} (f : Cω n) (hf : ∀ x, f x ≠ 0) : Cω n :=
  ⟨fun x => (f x)⁻¹, fun x hx => (f.analytic x hx).inv (hf x)⟩

@[simp] lemma mul_invOfNeZero {n : ℕ} (f : Cω n) (hf : ∀ x, f x ≠ 0) :
    f * invOfNeZero f hf = 1 := by
  ext x; exact mul_inv_cancel₀ (hf x)

/-- Complex exponential of a function in `Cω n`. -/
noncomputable def cexp {n : ℕ} (f : Cω n) : Cω n :=
  ⟨fun x => Complex.exp (f x), fun x hx =>
    (analyticAt_cexp (z := f x)).restrictScalars.comp (f.analytic x hx)⟩

/-- Real logarithm is real-analytic at every positive point (via the Mercator power series). -/
lemma real_analyticAt_log {x₀ : ℝ} (hx₀ : 0 < x₀) : AnalyticAt ℝ Real.log x₀ := by
  let c : ℕ → ℝ := fun n =>
    match n with
    | 0 => Real.log x₀
    | k + 1 => -((-x₀⁻¹) ^ (k + 1) / (k + 1 : ℝ))
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  let r : NNReal := ⟨x₀, hx₀.le⟩
  refine ⟨p, (r : ENNReal), ?_⟩
  refine { r_le := ?_, r_pos := ENNReal.coe_pos.mpr hx₀, hasSum := ?_ }
  · refine FormalMultilinearSeries.le_radius_of_bound p (max |Real.log x₀| 1) fun n => ?_
    change ‖FormalMultilinearSeries.ofScalars ℝ c n‖ * (r : ℝ) ^ n ≤ max |Real.log x₀| 1
    rw [FormalMultilinearSeries.ofScalars_norm]
    change |c n| * x₀ ^ n ≤ max |Real.log x₀| 1
    cases n with
    | zero =>
      simp only [c, pow_zero, mul_one]
      exact le_max_left _ _
    | succ k =>
      simp only [c, abs_neg, abs_div, abs_pow, abs_inv,
        abs_of_pos hx₀, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hcancel : (x₀⁻¹) ^ (k + 1) * x₀ ^ (k + 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hx₀.ne', one_pow]
      calc (x₀⁻¹) ^ (k + 1) / (k + 1 : ℝ) * x₀ ^ (k + 1)
          = ((x₀⁻¹) ^ (k + 1) * x₀ ^ (k + 1)) / (k + 1 : ℝ) := by ring
        _ = 1 / (k + 1 : ℝ) := by rw [hcancel]
        _ ≤ 1 := div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]) (by positivity)
        _ ≤ max |Real.log x₀| 1 := le_max_right _ _
  · intro y hy
    have hy_abs : |y| < x₀ := by
      have h1 : |y| < (r : ℝ) := by simpa [Metric.mem_eball, edist_zero_right] using hy
      exact h1
    have hu : |-y / x₀| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos hx₀, div_lt_one hx₀]
      exact hy_abs
    have hsum := (Real.hasSum_pow_div_log_of_abs_lt_one hu).neg
    have h1 : 0 < 1 - (-y / x₀) := by linarith [(abs_lt.mp hu).2]
    have hlog : Real.log (x₀ + y) = Real.log x₀ + (- -Real.log (1 - (-y / x₀))) := by
      rw [neg_neg, ← Real.log_mul hx₀.ne' h1.ne']
      congr 1; field_simp [hx₀.ne']; ring
    rw [hlog]
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, pow_zero, mul_one, c]
    rw [add_sub_cancel_left]
    convert hsum using 1
    ext k
    have hpow : (-y / x₀) ^ (k + 1) = y ^ (k + 1) * (-x₀⁻¹) ^ (k + 1) := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow]; ring

/-- Real logarithm of an everywhere-positive real-analytic function, cast to `Cω n`. -/
noncomputable def rlog {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ)
    (hpos : ∀ x, 0 < f x) : Cω n :=
  ofReal (fun x => Real.log (f x)) (fun x hx => (real_analyticAt_log (hpos x)).comp (hf x hx))

/-- Coordinate partial derivative `∂_i : Derivation ℂ (Cω n) (Cω n)`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) : Derivation ℂ (Cω n) (Cω n) where
  toFun f :=
    let L : ((Fin n → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ))
    ⟨fun x => fderiv ℝ f.toFun x (Pi.single i 1),
      (L.analyticOnNhd Set.univ).comp f.analytic.fderiv (Set.mapsTo_univ _ _)⟩
  map_add' f g := by
    ext x
    change fderiv ℝ (fun y => f y + g y) x (Pi.single i 1) =
      fderiv ℝ f x (Pi.single i 1) + fderiv ℝ g x (Pi.single i 1)
    rw [fderiv_fun_add (f.analytic x (Set.mem_univ x)).differentiableAt
                       (g.analytic x (Set.mem_univ x)).differentiableAt]
    rfl
  map_smul' c f := by
    ext x
    change fderiv ℝ (c • f.toFun) x (Pi.single i 1) =
      c * fderiv ℝ f x (Pi.single i 1)
    rw [fderiv_const_smul (f.analytic x (Set.mem_univ x)).differentiableAt]
    rfl
  map_one_eq_zero' := by
    ext x
    change fderiv ℝ (fun _ => (1 : ℂ)) x (Pi.single i 1) = 0
    simp
  leibniz' f g := by
    ext x
    change fderiv ℝ (fun y => f y * g y) x (Pi.single i 1) =
      f x * fderiv ℝ g x (Pi.single i 1) + g x * fderiv ℝ f x (Pi.single i 1)
    rw [fderiv_fun_mul (f.analytic x (Set.mem_univ x)).differentiableAt
                       (g.analytic x (Set.mem_univ x)).differentiableAt]
    simp [mul_comm]

lemma partialDeriv_apply {n : ℕ} (i : Fin n) (f : Cω n) (x : Fin n → ℝ) :
    (partialDeriv i f) x = fderiv ℝ f.toFun x (Pi.single i 1) := rfl

lemma partialDeriv_coord {n : ℕ} (i j : Fin n) :
    partialDeriv i (coord j) = if i = j then 1 else 0 := by
  ext x
  simp only [partialDeriv_apply, coord, ofReal]
  have hclm : (fun y : Fin n → ℝ => (y j : ℂ)) =
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)) := rfl
  rw [hclm, ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Pi.single_eq_of_ne (Ne.symm h)]

lemma partialDeriv_cexp {n : ℕ} (i : Fin n) (f : Cω n) :
    partialDeriv i (cexp f) = partialDeriv i f * cexp f := by
  ext x
  simp only [partialDeriv_apply, cexp, mul_apply]
  have hf := (f.analytic x (Set.mem_univ x)).differentiableAt.hasFDerivAt
  have hexp := (Complex.hasDerivAt_exp (f x)).hasFDerivAt.restrictScalars ℝ
  have hcomp := hexp.comp x hf
  change fderiv ℝ (Complex.exp ∘ f.toFun) x (Pi.single i 1) = _
  rw [hcomp.fderiv]
  simp [mul_comm]

lemma partialDeriv_rlog {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ)
    (hf : AnalyticOnNhd ℝ f Set.univ) (hpos : ∀ x, 0 < f x) :
    partialDeriv i (rlog f hf hpos) =
      partialDeriv i (ofReal f hf) * invOfNeZero (ofReal f hf)
        (fun x => Complex.ofReal_ne_zero.mpr (hpos x).ne') := by
  ext x
  simp only [partialDeriv_apply, rlog, ofReal, invOfNeZero, mul_apply]
  have hfx := (hf x (Set.mem_univ x)).differentiableAt.hasFDerivAt
  have hlog := (Real.hasDerivAt_log (hpos x).ne').hasFDerivAt
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp x (hlog.comp x hfx)
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp x hfx
  change fderiv ℝ (⇑Complex.ofRealCLM ∘ Real.log ∘ f) x (Pi.single i 1) =
    fderiv ℝ (⇑Complex.ofRealCLM ∘ f) x (Pi.single i 1) * (f x : ℂ)⁻¹
  rw [h1.fderiv, h2.fderiv]
  simp [mul_comm]

lemma partialDeriv_invOfNeZero {n : ℕ} (i : Fin n) (f : Cω n) (hf : ∀ x, f x ≠ 0) :
    partialDeriv i (invOfNeZero f hf) =
      -(partialDeriv i f) * (invOfNeZero f hf) * (invOfNeZero f hf) := by
  have h := (partialDeriv i).leibniz f (invOfNeZero f hf)
  rw [mul_invOfNeZero, Derivation.map_one_eq_zero] at h
  ext x
  have hx := congrArg (fun g : Cω n => g x) h
  simp only [zero_apply, add_apply, mul_apply, neg_apply, smul_eq_mul, invOfNeZero] at hx ⊢
  have hfx : f x ≠ 0 := hf x
  field_simp [hfx] at hx ⊢
  linear_combination -hx

/-- Restriction along a continuous affine map `φ : (Fin m → ℝ) → (Fin n → ℝ)` is a ring hom
`Cω n →+* Cω m`. -/
def pullback {m n : ℕ} (φ : (Fin m → ℝ) → (Fin n → ℝ))
    (hφ : AnalyticOnNhd ℝ φ Set.univ) : Cω n →+* Cω m where
  toFun f := ⟨fun x => f (φ x), fun x hx => (f.analytic (φ x) (Set.mem_univ _)).comp (hφ x hx)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end Cω

/-! ## Section 2: Meromorphic Field `Mω n = FractionRing (Cω n)` and Constant Field -/

/-- The fraction field of globally real-analytic functions `Cω n`. -/
abbrev Mω (n : ℕ) := FractionRing (Cω n)

instance {n : ℕ} : CharZero (Mω n) :=
  charZero_of_injective_algebraMap (R := ℂ) (IsFractionRing.injective (Cω n) (Mω n) |>.comp
    (show Function.Injective (algebraMap ℂ (Cω n)) from fun a b h =>
      congrArg (fun f : Cω n => f 0) h))

/-- Lift a derivation `D : Derivation ℂ R R` on an integral domain `R` to `FractionRing R`. -/
noncomputable def liftDerivationToFrac {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (D : Derivation ℂ R R) : Derivation ℂ (FractionRing R) (FractionRing R) := by
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  -- Define on pairs (a, b) with b ∈ nonZeroDivisors R as (D a * b - a * D b) / b^2
  let f : R → nonZeroDivisors R → K := fun a b =>
    (algebraMap R K (D a) * algebraMap R K b - algebraMap R K a * algebraMap R K (D b)) /
      (algebraMap R K b) ^ 2
  have hwd : ∀ {a₁ a₂ : R} {b₁ b₂ : nonZeroDivisors R},
      Localization.r (nonZeroDivisors R) (a₁, b₁) (a₂, b₂) → f a₁ b₁ = f a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ h
    obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
    have hmul : a₁ * (b₂ : R) = a₂ * (b₁ : R) := by
      have : (c : R) * (a₁ * b₂) = (c : R) * (a₂ * b₁) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hc
      exact mul_left_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp c.2) this
    have hD := congrArg D hmul
    simp only [D.leibniz, smul_eq_mul] at hD
    have hb₁ : algebraMap R K b₁ ≠ 0 := by
      intro h; exact mem_nonZeroDivisors_iff_ne_zero.mp b₁.2 (hinj (by simpa using h))
    have hb₂ : algebraMap R K b₂ ≠ 0 := by
      intro h; exact mem_nonZeroDivisors_iff_ne_zero.mp b₂.2 (hinj (by simpa using h))
    simp only [f]
    field_simp [hb₁, hb₂]
    have hD' := congrArg (algebraMap R K) hD
    have hmul' := congrArg (algebraMap R K) hmul
    simp only [map_add, map_mul] at hD' hmul'
    linear_combination (algebraMap R K b₁ * algebraMap R K b₂) * hD' -
      (algebraMap R K (D b₁) * algebraMap R K b₂ + algebraMap R K b₁ * algebraMap R K (D b₂)) * hmul'
  let g : K → K := fun x => Localization.liftOn x f (fun h => hwd h)
  have hg_mk : ∀ (a : R) (b : nonZeroDivisors R),
      g (Localization.mk a b) = f a b := fun a b => Localization.liftOn_mk f _ a b
  have hg_alg : ∀ (a : R), g (algebraMap R K a) = algebraMap R K (D a) := by
    intro a
    change g (Localization.mk a 1) = _
    rw [hg_mk]
    simp [f]
  refine
    { toFun := g
      map_add' := fun x y => by
        refine Localization.induction_on₂ x y (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ?_)
        rw [Localization.add_mk, hg_mk, hg_mk, hg_mk]
        have hb₁ : algebraMap R K b₁ ≠ 0 := fun h =>
          mem_nonZeroDivisors_iff_ne_zero.mp b₁.2 (hinj (by simpa using h))
        have hb₂ : algebraMap R K b₂ ≠ 0 := fun h =>
          mem_nonZeroDivisors_iff_ne_zero.mp b₂.2 (hinj (by simpa using h))
        simp only [f, Submonoid.coe_mul, map_add, map_mul, D.leibniz, smul_eq_mul]
        field_simp [hb₁, hb₂]
        ring
      map_smul' := fun c x => by
        refine Localization.induction_on x (fun ⟨a, b⟩ => ?_)
        have hsmul : c • Localization.mk a b = Localization.mk (c • a) b := by
          rw [Algebra.smul_def]
          change Localization.mk (algebraMap ℂ R c) 1 * Localization.mk a b = _
          rw [Localization.mk_mul, one_mul, Algebra.smul_def]
        rw [hsmul, hg_mk, hg_mk]
        have hb : algebraMap R K b ≠ 0 := fun h =>
          mem_nonZeroDivisors_iff_ne_zero.mp b.2 (hinj (by simp at h))
        dsimp only [f]
        rw [D.map_smul]
        simp only [Algebra.smul_def, map_mul, RingHom.id_apply, ← IsScalarTower.algebraMap_apply ℂ R K]
        field_simp [hb]
        ring
      map_one_eq_zero' := by
        simpa using hg_alg 1
      leibniz' := fun x y => by
        refine Localization.induction_on₂ x y (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ?_)
        rw [Localization.mk_mul]
        change g (Localization.mk (a₁ * a₂) (b₁ * b₂)) =
          Localization.mk a₁ b₁ • g (Localization.mk a₂ b₂) +
          Localization.mk a₂ b₂ • g (Localization.mk a₁ b₁)
        rw [hg_mk, hg_mk, hg_mk]
        have hb₁ : algebraMap R K b₁ ≠ 0 := fun h =>
          mem_nonZeroDivisors_iff_ne_zero.mp b₁.2 (hinj (by rw [h, map_zero]))
        have hb₂ : algebraMap R K b₂ ≠ 0 := fun h =>
          mem_nonZeroDivisors_iff_ne_zero.mp b₂.2 (hinj (by rw [h, map_zero]))
        simp only [f, Submonoid.coe_mul, Localization.mk_eq_mk', IsFractionRing.mk'_eq_div,
          map_mul, map_add, D.leibniz, smul_eq_mul]
        change _ = (algebraMap R K a₁ / algebraMap R K b₁) * _ +
          (algebraMap R K a₂ / algebraMap R K b₂) * _
        field_simp [hb₁, hb₂]
        ring }

private lemma liftDerivationToFrac_mk {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (a : R) (b : nonZeroDivisors R) :
    liftDerivationToFrac D (Localization.mk a b) =
      (algebraMap R (FractionRing R) (D a) * algebraMap R (FractionRing R) b -
        algebraMap R (FractionRing R) a * algebraMap R (FractionRing R) (D b)) /
        (algebraMap R (FractionRing R) b) ^ 2 := rfl

/-- Coordinate partial derivation on `Mω n`. -/
noncomputable def fracDeriv {n : ℕ} (i : Fin n) : Derivation ℂ (Mω n) (Mω n) :=
  liftDerivationToFrac (Cω.partialDeriv i)

lemma fracDeriv_algebraMap {n : ℕ} (i : Fin n) (f : Cω n) :
    fracDeriv i (algebraMap (Cω n) (Mω n) f) = algebraMap (Cω n) (Mω n) (Cω.partialDeriv i f) := by
  have h1 : algebraMap (Cω n) (Mω n) f = Localization.mk f 1 := rfl
  rw [h1, fracDeriv, liftDerivationToFrac_mk]
  simp

/-- The joint constant field of `{fracDeriv i : i : Fin n}` in `Mω n` is `ℂ`. -/
theorem constField_Mω {n : ℕ} (x : Mω n) (hx : ∀ i : Fin n, fracDeriv i x = 0) :
    ∃ c : ℂ, x = algebraMap ℂ (Mω n) c := by
  revert hx
  refine Localization.induction_on x (fun ⟨f, g⟩ => ?_)
  intro hzero
  have hg_ne : (g : Cω n) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp g.2
  have hinj := IsFractionRing.injective (Cω n) (Mω n)
  have hrel : ∀ i : Fin n, Cω.partialDeriv i f * (g : Cω n) = f * Cω.partialDeriv i (g : Cω n) := by
    intro i
    have hi := hzero i
    rw [fracDeriv, liftDerivationToFrac_mk] at hi
    have hgk : algebraMap (Cω n) (Mω n) (g : Cω n) ≠ 0 := fun h =>
      hg_ne (hinj (by simpa using h))
    have hnum : algebraMap (Cω n) (Mω n) (Cω.partialDeriv i f) * algebraMap (Cω n) (Mω n) g -
        algebraMap (Cω n) (Mω n) f * algebraMap (Cω n) (Mω n) (Cω.partialDeriv i g) = 0 :=
      (div_eq_zero_iff.mp hi).resolve_right (pow_ne_zero 2 hgk)
    have hnum' : algebraMap (Cω n) (Mω n) (Cω.partialDeriv i f * g - f * Cω.partialDeriv i g) = 0 := by
      simpa [map_sub, map_mul] using hnum
    exact sub_eq_zero.mp (hinj (by simpa using hnum'))
  -- Pick x₀ where g x₀ ≠ 0, and an open ball B(x₀, r) where g ≠ 0
  have hgx₀ : ∃ x₀ : Fin n → ℝ, (g : Cω n) x₀ ≠ 0 := by
    by_contra hall; push_neg at hall; exact hg_ne (Cω.ext hall)
  rcases hgx₀ with ⟨x₀, hx₀⟩
  have hg_cont : ContinuousAt (g : Cω n).toFun x₀ :=
    (g : Cω n).analytic.continuousOn.continuousAt Filter.univ_mem
  rcases Metric.eventually_nhds_iff.mp (hg_cont.eventually_ne hx₀) with ⟨r, hr_pos, hr_ne⟩
  -- On B(x₀, r), h y = f y / g y has zero derivative everywhere
  let h : (Fin n → ℝ) → ℂ := fun y => f y / (g : Cω n) y
  have hh_eq : h = fun y => f y * ((g : Cω n) y)⁻¹ := funext fun y => div_eq_mul_inv _ _
  have hh_diff : ∀ y ∈ Metric.ball x₀ r, DifferentiableAt ℝ h y := by
    intro y hy
    have hgy : (g : Cω n) y ≠ 0 := hr_ne (Metric.mem_ball.mp hy)
    have hfy := (f.analytic y (Set.mem_univ y)).differentiableAt.hasFDerivAt
    have hgy_d := ((g : Cω n).analytic y (Set.mem_univ y)).differentiableAt.hasFDerivAt
    have hinv := ((hasDerivAt_inv hgy).hasFDerivAt.restrictScalars ℝ).comp y hgy_d
    rw [hh_eq]
    exact (hfy.mul hinv).differentiableAt
  have hh_deriv : ∀ y ∈ Metric.ball x₀ r, fderiv ℝ h y = 0 := by
    intro y hy
    have hgy : (g : Cω n) y ≠ 0 := hr_ne (Metric.mem_ball.mp hy)
    have hfy := (f.analytic y (Set.mem_univ y)).differentiableAt.hasFDerivAt
    have hgy_d := ((g : Cω n).analytic y (Set.mem_univ y)).differentiableAt.hasFDerivAt
    have hinv := ((hasDerivAt_inv hgy).hasFDerivAt.restrictScalars ℝ).comp y hgy_d
    have hmul : HasFDerivAt h
        (f.toFun y •
            (ContinuousLinearMap.restrictScalars ℝ
              (ContinuousLinearMap.toSpanSingleton ℂ (-((g : Cω n).toFun y ^ 2)⁻¹))).comp
              (fderiv ℝ (g : Cω n).toFun y) +
          ((g : Cω n).toFun y)⁻¹ • fderiv ℝ f.toFun y) y := by
      rw [hh_eq]
      exact hfy.mul hinv
    rw [hmul.fderiv]
    ext v
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul, ContinuousLinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hri := congrArg (fun u : Cω n => u y) (hrel i)
    simp only [Cω.mul_apply, Cω.partialDeriv_apply] at hri
    have hval : (f.toFun y •
            (ContinuousLinearMap.restrictScalars ℝ
              (ContinuousLinearMap.toSpanSingleton ℂ (-((g : Cω n).toFun y ^ 2)⁻¹))).comp
              (fderiv ℝ (g : Cω n).toFun y) +
          ((g : Cω n).toFun y)⁻¹ • fderiv ℝ f.toFun y) (Pi.single i 1) = 0 := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp [hgy]
      linear_combination hri
    rw [hval, smul_zero]
  -- By convexity of Metric.ball x₀ r, h is constant = f x₀ / g x₀ on Metric.ball x₀ r
  let c : ℂ := f x₀ / (g : Cω n) x₀
  have hh_const : ∀ y ∈ Metric.ball x₀ r, h y = c := by
    intro y hy
    have hconv : Convex ℝ (Metric.ball x₀ r) := convex_ball x₀ r
    have hdiff : ∀ z ∈ Metric.ball x₀ r, DifferentiableAt ℝ h z := hh_diff
    exact hconv.is_const_of_fderivWithin_eq_zero
      (fun z hz => (hdiff z hz).differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, hh_deriv z hz])
      hy (Metric.mem_ball_self hr_pos)
  -- Therefore f - c • g vanishes on Metric.ball x₀ r, hence everywhere on ℝ^n
  have hdiff_ev : ∀ᶠ y in nhds x₀, (f - c • (g : Cω n)) y = 0 := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr_pos] with y hy
    have hgy : (g : Cω n) y ≠ 0 := hr_ne (Metric.mem_ball.mp hy)
    have hhy : f y / (g : Cω n) y = c := hh_const y hy
    simp only [Cω.sub_apply, Cω.smul_apply]
    rw [← hhy, div_mul_cancel₀ _ hgy, sub_self]
  have hdiff_zero : f - c • (g : Cω n) = 0 :=
    Cω.ext fun y => (f - c • (g : Cω n)).analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ x₀) hdiff_ev (Set.mem_univ y)
  have hf_eq : f = c • (g : Cω n) := sub_eq_zero.mp hdiff_zero
  refine ⟨c, ?_⟩
  rw [hf_eq, Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ (Cω n) (Mω n),
    ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff]
  exact Localization.r_iff_exists.mpr ⟨1, by simp [mul_comm]⟩

/-! ## Section 3: Affine Embedding `(A, B, c, v) ↦ (X, Q, K, V)` -/

section Embedding

variable {N m : ℕ}

/-- Embedded `X ∈ ℝ^(N×m)` for `N' = N / 2`, `m' = (m - 1) / 2` (requires `N ≥ 4, m ≥ 5`). -/
def embedX (hN : 4 ≤ N) (hm : 5 ≤ m)
    (A B : Matrix (Fin (N / 2)) (Fin ((m - 1) / 2)) ℝ)
    (c : Fin (N / 2) → ℝ) : Matrix (Fin N) (Fin m) ℝ :=
  let N' := N / 2
  let m' := (m - 1) / 2
  fun i q =>
    if hi : i.1 < N' then
      if hq : q.1 < m' then A ⟨i.1, hi⟩ ⟨q.1, hq⟩ else 0
    else if hi2 : i.1 < 2 * N' then
      if hq1 : m' ≤ q.1 ∧ q.1 < 2 * m' then
        B ⟨i.1 - N', by omega⟩ ⟨q.1 - m', by omega⟩
      else if q.1 = 2 * m' then
        c ⟨i.1 - N', by omega⟩
      else 0
    else 0

/-- Embedded `Q ∈ ℝ^(m×m)`: top-left `m' × m'` identity block. -/
def embedQ (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  let m' := (m - 1) / 2
  fun q r => if q.1 < m' ∧ q.1 = r.1 then 1 else 0

/-- Embedded `K ∈ ℝ^(m×m)`: block `[m', 2m') × [0, m')` identity. -/
def embedK (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  let m' := (m - 1) / 2
  fun q r => if m' ≤ q.1 ∧ q.1 < 2 * m' ∧ q.1 - m' = r.1 then 1 else 0

/-- Embedded `V ∈ ℝ^(m×m)`: single entry `v` at `(2*m', 2*m')`. -/
def embedV (m : ℕ) (v : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let m' := (m - 1) / 2
  fun q r => if q.1 = 2 * m' ∧ r.1 = 2 * m' then v else 0

/-- The `(i, 2*m')`-th entry of `singleHeadAttention` under the affine embedding equals
`v * ∑ j, p_{ij}(A, B) * c j`. -/
theorem singleHeadAttention_embed_eq (hN : 4 ≤ N) (hm : 5 ≤ m)
    (A B : Matrix (Fin (N / 2)) (Fin ((m - 1) / 2)) ℝ)
    (c : Fin (N / 2) → ℝ) (v : ℝ) (i : Fin (N / 2)) :
    let N' := N / 2
    let m' := (m - 1) / 2
    let X := embedX hN hm A B c
    let Q := embedQ m
    let K := embedK m
    let V := embedV m v
    singleHeadAttention X Q K V ⟨i.1, by omega⟩ ⟨2 * m', by omega⟩ =
      v * ∑ j : Fin N',
        (Real.exp ((A * Bᵀ) i j) /
          (((N - N' : ℕ) : ℝ) + ∑ r : Fin N', Real.exp ((A * Bᵀ) i r))) * c j := by
  intro N' m' X Q K V
  have h2m' : 2 * m' < m := by omega
  have h2N' : 2 * N' ≤ N := by omega
  -- 1. Compute X * Q
  have hXQ : ∀ (a : Fin N) (r : Fin m),
      (X * Q) a r = if ha : a.1 < N' then
        if hr : r.1 < m' then A ⟨a.1, ha⟩ ⟨r.1, hr⟩ else 0
      else 0 := by
    intro a r
    rw [Matrix.mul_apply]
    by_cases hr : r.1 < m'
    · rw [Finset.sum_eq_single r]
      · simp only [X, Q, embedX, embedQ, N', m'] at hr ⊢
        simp only [hr, and_self, ↓reduceIte, ↓reduceDIte, mul_one]
        split_ifs <;> first | rfl | omega
      · intro q _ hqr
        have : ¬(q.1 < (m - 1) / 2 ∧ q.1 = r.1) := fun h => hqr (Fin.ext h.2)
        simp [Q, embedQ, this]
      · intro hr'; exact absurd (Finset.mem_univ r) hr'
    · refine (Finset.sum_eq_zero fun q _ => ?_).trans (by split_ifs <;> rfl)
      have : ¬(q.1 < (m - 1) / 2 ∧ q.1 = r.1) := fun h => hr (h.2 ▸ h.1)
      simp [Q, embedQ, this]
  -- 2. Compute X * K
  have hXK : ∀ (b : Fin N) (r : Fin m),
      (X * K) b r = if hb1 : N' ≤ b.1 then
        if hb2 : b.1 < 2 * N' then
          if hr : r.1 < m' then B ⟨b.1 - N', by omega⟩ ⟨r.1, hr⟩ else 0
        else 0
      else 0 := by
    intro b r
    rw [Matrix.mul_apply]
    by_cases hr : r.1 < m'
    · let q₀ : Fin m := ⟨m' + r.1, by omega⟩
      rw [Finset.sum_eq_single q₀]
      · have hq₀ : (m - 1) / 2 ≤ q₀.1 ∧ q₀.1 < 2 * ((m - 1) / 2) ∧ q₀.1 - (m - 1) / 2 = r.1 := by
          simp only [q₀, m']; omega
        simp only [K, embedK, hq₀, and_self, ↓reduceIte, mul_one]
        simp only [X, embedX, N', m'] at hr ⊢
        by_cases hb1 : N / 2 ≤ b.1
        · have hb1' : ¬(b.1 < N / 2) := by omega
          simp only [hb1, hb1', ↓reduceDIte]
          by_cases hb2 : b.1 < 2 * (N / 2)
          · have hq₀' : (m - 1) / 2 ≤ q₀.1 ∧ q₀.1 < 2 * ((m - 1) / 2) := ⟨hq₀.1, hq₀.2.1⟩
            simp [hb2, hq₀', q₀, m', hr]
          · simp [hb2]
        · have hb1' : b.1 < N / 2 := by omega
          have hq₀' : ¬(q₀.1 < (m - 1) / 2) := by simp only [q₀, m']; omega
          simp [hb1, hb1', hq₀']
      · intro q _ hq
        have : ¬((m - 1) / 2 ≤ q.1 ∧ q.1 < 2 * ((m - 1) / 2) ∧ q.1 - (m - 1) / 2 = r.1) := by
          intro h; apply hq; ext; simp only [q₀, m']; omega
        simp [K, embedK, this]
      · intro hq'; exact absurd (Finset.mem_univ q₀) hq'
    · refine (Finset.sum_eq_zero fun q _ => ?_).trans (by split_ifs <;> rfl)
      have : ¬((m - 1) / 2 ≤ q.1 ∧ q.1 < 2 * ((m - 1) / 2) ∧ q.1 - (m - 1) / 2 = r.1) := by
        intro h; dsimp only [m'] at hr; omega
      simp [K, embedK, this]
  -- 3. Compute ((X * Q) * (X * K)ᵀ) at row i
  have hscore : ∀ (b : Fin N),
      ((X * Q) * (X * K)ᵀ) ⟨i.1, by omega⟩ b =
        if hb : N' ≤ b.1 ∧ b.1 < 2 * N' then
          (A * Bᵀ) i ⟨b.1 - N', by omega⟩
        else 0 := by
    intro b
    rw [Matrix.mul_apply]
    by_cases hb : N' ≤ b.1 ∧ b.1 < 2 * N'
    · rw [dif_pos hb]
      have hi : i.1 < N' := i.2
      simp only [Matrix.transpose_apply, hXQ, hXK, hi, ↓reduceDIte, hb.1, hb.2]
      rw [Matrix.mul_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m => r.1 < m')]
      have hzero_r : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬(r.1 < m')),
          (if hr : r.1 < m' then A i ⟨r.1, hr⟩ else 0) *
          (if hr : r.1 < m' then B ⟨b.1 - N', by omega⟩ ⟨r.1, hr⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp [hr]
      rw [hzero_r, add_zero]
      refine Finset.sum_bij (fun r hr => (⟨r.1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; exact hr⟩ : Fin m'))
        (fun _ _ => Finset.mem_univ _)
        (fun r₁ _ r₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun r _ => ⟨⟨r.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact r.2, Fin.ext rfl⟩)
        (fun r hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp [hr, Matrix.transpose_apply])
    · rw [dif_neg hb]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp only [Matrix.transpose_apply, hXQ, hXK, i.2, ↓reduceDIte]
      by_cases hb1 : N' ≤ b.1
      · have hb2 : ¬(b.1 < 2 * N') := fun h => hb ⟨hb1, h⟩
        simp [hb1, hb2]
      · simp [hb1]
  -- 4. Compute (X * V) at column 2*m'
  have hXV : ∀ (b : Fin N),
      (X * V) b ⟨2 * m', h2m'⟩ =
        if hb : N' ≤ b.1 ∧ b.1 < 2 * N' then c ⟨b.1 - N', by omega⟩ * v else 0 := by
    intro b
    rw [Matrix.mul_apply]
    let q₀ : Fin m := ⟨2 * m', h2m'⟩
    rw [Finset.sum_eq_single q₀]
    · simp only [V, embedV, q₀, m', and_self, ↓reduceIte]
      simp only [X, embedX, N', m']
      by_cases hb1 : N / 2 ≤ b.1
      · have hb1' : ¬(b.1 < N / 2) := by omega
        by_cases hb2 : b.1 < 2 * (N / 2)
        · have hnot : ¬((m - 1) / 2 ≤ 2 * ((m - 1) / 2) ∧ 2 * ((m - 1) / 2) < 2 * ((m - 1) / 2)) := by omega
          simp [hb1, hb1', hb2, hnot]
        · simp [hb1, hb1', hb2]
      · have hb1' : b.1 < N / 2 := by omega
        have hnot : ¬(2 * ((m - 1) / 2) < (m - 1) / 2) := by omega
        simp [hb1, hb1', hnot]
    · intro q _ hq
      have hq' : q.1 ≠ 2 * ((m - 1) / 2) := fun h => hq (Fin.ext h)
      simp [V, embedV, m', hq']
    · intro hq'; exact absurd (Finset.mem_univ q₀) hq'
  -- 5. Compute the softmax denominator for row i
  have hdenom : ∑ b : Fin N, Real.exp (((X * Q) * (X * K)ᵀ) ⟨i.1, by omega⟩ b) =
      ((N - N' : ℕ) : ℝ) + ∑ r : Fin N', Real.exp ((A * Bᵀ) i r) := by
    simp_rw [hscore]
    let S : Finset (Fin N) := Finset.univ.filter (fun b : Fin N => N' ≤ b.1 ∧ b.1 < 2 * N')
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin N => N' ≤ b.1 ∧ b.1 < 2 * N')]
    rw [add_comm]
    congr 1
    · have h1 : ∀ b ∈ Finset.univ.filter (fun b : Fin N => ¬(N' ≤ b.1 ∧ b.1 < 2 * N')),
          Real.exp (if hb : N' ≤ b.1 ∧ b.1 < 2 * N' then (A * Bᵀ) i ⟨b.1 - N', by omega⟩ else 0) = 1 := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        simp [hb]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcardS : S.card = N' := by
        have := Finset.card_bij (s := (Finset.univ : Finset (Fin N'))) (t := S)
          (fun (r : Fin N') _ => (⟨N' + r.1, by omega⟩ : Fin N))
          (fun r _ => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun r₁ _ r₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun b hb => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact ⟨⟨b.1 - N', by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        simpa using this.symm
      have hcard_compl : (Finset.univ.filter (fun b : Fin N => ¬(N' ≤ b.1 ∧ b.1 < 2 * N'))).card = N - N' := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin N))) (p := fun b : Fin N => N' ≤ b.1 ∧ b.1 < 2 * N')
        simp only [Finset.card_univ, Fintype.card_fin] at htot
        change S.card + _ = N at htot
        omega
      rw [hcard_compl]
    · refine Finset.sum_bij (fun b hb => (⟨b.1 - N', by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; omega⟩ : Fin N'))
        (fun _ _ => Finset.mem_univ _)
        (fun b₁ hb₁ b₂ hb₂ h => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
          have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
        (fun r _ => ⟨⟨N' + r.1, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩)
        (fun b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          simp [hb])
  -- 6. Combine into singleHeadAttention
  have hX0 : X ⟨i.1, by omega⟩ ⟨2 * m', h2m'⟩ = 0 := by
    simp only [X, embedX, i.2, ↓reduceDIte]
    have : ¬(2 * m' < (m - 1) / 2) := by dsimp only [m']; omega
    simp [this]
  unfold singleHeadAttention
  rw [Matrix.add_apply, hX0, zero_add, Matrix.mul_apply]
  simp only [softmaxRow]
  simp_rw [hdenom, hXV, hscore]
  rw [Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin N => N' ≤ b.1 ∧ b.1 < 2 * N')]
  have hzero_compl : ∑ b ∈ Finset.univ.filter (fun b : Fin N => ¬(N' ≤ b.1 ∧ b.1 < 2 * N')),
      Real.exp (if hb : N' ≤ b.1 ∧ b.1 < 2 * N' then (A * Bᵀ) i ⟨b.1 - N', by omega⟩ else 0) /
        (((N - N' : ℕ) : ℝ) + ∑ r : Fin N', Real.exp ((A * Bᵀ) i r)) *
        (if hb : N' ≤ b.1 ∧ b.1 < 2 * N' then c ⟨b.1 - N', by omega⟩ * v else 0) = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp [hb]
  rw [hzero_compl, add_zero]
  refine Finset.sum_bij (fun b hb => (⟨b.1 - N', by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; omega⟩ : Fin N'))
    (fun _ _ => Finset.mem_univ _)
    (fun b₁ hb₁ b₂ hb₂ h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
    (fun r _ => ⟨⟨N' + r.1, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩)
    (fun b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [dif_pos hb, dif_pos hb]
      ring)

end Embedding

end SingleHeadAttentionLB
