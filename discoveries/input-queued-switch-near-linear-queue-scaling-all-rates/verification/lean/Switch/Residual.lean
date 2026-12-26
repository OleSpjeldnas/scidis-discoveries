import Switch.Statements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The residual pairs: a batch-service queue (Section 4.1) -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Switch

private lemma AgreeOn.mono {n s t s' t' : ℕ} {ω ω' : Om n} (h : AgreeOn s' t' ω ω') (h1 : s' ≤ s)
    (h2 : t ≤ t') : AgreeOn s t ω ω' :=
  fun r hr hr' => h r (h1.trans hr) (hr'.trans_le h2)

private lemma arrivals_congr {n s t : ℕ} {ω ω' : Om n} (h : AgreeOn s t ω ω') :
    arrivals ω s t = arrivals ω' s t := by
  funext i j
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Ico] at hr
  rw [h r hr.1 hr.2]

private lemma yr_congr {n : ℕ} (T c : ℕ) (i j : Fin n) {ω ω' : Om n} :
    ∀ k, AgreeOn 0 (k * T) ω ω' → yr T c i j ω k = yr T c i j ω' k
  | 0, _ => rfl
  | k + 1, h => by
    have hk : k * T ≤ (k + 1) * T := Nat.mul_le_mul_right _ (Nat.le_succ k)
    rw [yr, yr, yr_congr T c i j k (h.mono le_rfl hk),
      arrivals_congr (h.mono (Nat.zero_le _) le_rfl)]

/-- Centred arrivals. -/
private noncomputable def cen {n : ℕ} (lam : Fin n → Fin n → ℝ) (i j : Fin n) (s m : ℕ) (ω : Om n) : ℝ :=
  (arrivals ω s (s + m) i j : ℝ) - m * lam i j

private lemma cen_congr {n : ℕ} (lam : Fin n → Fin n → ℝ) (i j : Fin n) (s m : ℕ) (ω ω' : Om n)
    (h : AgreeOn s (s + m) ω ω') : cen lam i j s m ω = cen lam i j s m ω' := by
  rw [cen, cen, arrivals_congr h]

private lemma cen_succ {n : ℕ} (lam : Fin n → Fin n → ℝ) (i j : Fin n) (s m : ℕ) (ω : Om n) :
    cen lam i j s (m + 1) ω = cen lam i j s m ω + (((ω (s + m, i, j)).toNat : ℝ) - lam i j) := by
  have : arrivals ω s (s + (m + 1)) i j = arrivals ω s (s + m) i j + (ω (s + m, i, j)).toNat :=
    Finset.sum_Ico_succ_top (Nat.le_add_right s m) _
  rw [cen, cen, this]
  push_cast
  ring

private lemma one_congr {n : ℕ} (lam : Fin n → Fin n → ℝ) (i j : Fin n) (r : ℕ) (ω ω' : Om n)
    (h : AgreeOn r (r + 1) ω ω') :
    ((ω (r, i, j)).toNat : ℝ) - lam i j = ((ω' (r, i, j)).toNat : ℝ) - lam i j := by
  rw [h r le_rfl (Nat.lt_succ_self r)]

/-- Linearity of the integral, in the form used below. -/
private lemma int_lin {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f1 f2 f3 f4 : Ω → ℝ} (h1 : Integrable f1 ν) (h2 : Integrable f2 ν) (h3 : Integrable f3 ν)
    (h4 : Integrable f4 ν) (a b c d : ℝ) :
    ∫ ω, (f1 ω + a * f2 ω + b * f3 ω + c * f4 ω + d) ∂ν =
      ∫ ω, f1 ω ∂ν + a * ∫ ω, f2 ω ∂ν + b * ∫ ω, f3 ω ∂ν + c * ∫ ω, f4 ω ∂ν + d := by
  have e2 : Integrable (fun ω => f1 ω + a * f2 ω) ν := h1.add (h2.const_mul a)
  have e3 : Integrable (fun ω => f1 ω + a * f2 ω + b * f3 ω) ν := e2.add (h3.const_mul b)
  have e4 : Integrable (fun ω => f1 ω + a * f2 ω + b * f3 ω + c * f4 ω) ν :=
    e3.add (h4.const_mul c)
  rw [integral_add e4 (integrable_const _), integral_add e3 (h4.const_mul c),
    integral_add e2 (h3.const_mul b), integral_add h1 (h2.const_mul a), integral_const_mul,
    integral_const_mul, integral_const_mul]
  simp

/-- Mean zero and variance at most `m λ`. -/
private lemma cen_moments (hP : ProbToolsStatement) {n : ℕ} {lam : Fin n → Fin n → ℝ} (h : Adm lam)
    (i j : Fin n) (s : ℕ) : ∀ m : ℕ, ∫ ω, cen lam i j s m ω ∂(mu lam) = 0 ∧
      ∫ ω, cen lam i j s m ω ^ 2 ∂(mu lam) ≤ m * lam i j
  | 0 => by simp [cen, arrivals]
  | m + 1 => by
    obtain ⟨-, hI, hM, hE, -⟩ := hP n lam
    obtain ⟨h1, h2⟩ := cen_moments hP h i j s m
    set D := cen lam i j s m with hD
    set X : Om n → ℝ := fun ω => ((ω (s + m, i, j)).toNat : ℝ) with hX
    have cD : ∀ ω ω', AgreeOn s (s + m) ω ω' → D ω = D ω' := cen_congr lam i j s m
    have cX : ∀ ω ω', AgreeOn (s + m) (s + m + 1) ω ω' → X ω = X ω' := fun ω ω' hh => by
      have := one_congr lam i j (s + m) ω ω' hh
      simpa [hX] using this
    have iD : Integrable D (mu lam) := hI _ _ _ cD
    have iD2 : Integrable (fun ω => D ω ^ 2) (mu lam) :=
      hI s (s + m) _ fun ω ω' hh => by rw [cD _ _ hh]
    have iX : Integrable X (mu lam) := hI _ _ _ cX
    have iDX : Integrable (fun ω => D ω * X ω) (mu lam) :=
      hI s (s + m + 1) _ fun ω ω' hh => by
        rw [cD _ _ (hh.mono le_rfl (Nat.le_succ _)), cX _ _ (hh.mono (Nat.le_add_right _ _) le_rfl)]
    have eX : ∫ ω, X ω ∂(mu lam) = lam i j := hE h _ i j
    have eDX : ∫ ω, D ω * X ω ∂(mu lam) = 0 := by
      rw [hM s (s + m) (s + m) (s + m + 1) D X le_rfl cD cX, h1, zero_mul]
    have X2 : ∀ ω, X ω ^ 2 = X ω := fun ω => by
      simp only [hX]; cases ω (s + m, i, j) <;> simp
    constructor
    · have e : ∀ ω, cen lam i j s (m + 1) ω =
          D ω + 1 * X ω + 0 * X ω + 0 * X ω + -lam i j := fun ω => by
        rw [cen_succ]; ring
      simp_rw [e]
      rw [int_lin iD iX iX iX, h1, eX]
      ring
    · have e : ∀ ω, cen lam i j s (m + 1) ω ^ 2 = D ω ^ 2 + 2 * (D ω * X ω) +
          (-2 * lam i j) * D ω + (1 - 2 * lam i j) * X ω + lam i j ^ 2 := fun ω => by
        rw [cen_succ]
        linear_combination X2 ω
      simp_rw [e]
      rw [int_lin iD2 iDX iD iX, eDX, eX, h1]
      push_cast
      nlinarith [sq_nonneg (lam i j)]

/-- One step of the Lindley recursion; the idle time `J` enters through `J² ≥ 2 g J - g²`. -/
private lemma lindley_step (y a c : ℕ) (e g : ℝ) (hg : g = c - e) :
    (((y + a - c : ℕ) : ℝ)) ^ 2 + 2 * g * ((y + a - c : ℕ) : ℝ) ≤
      (y : ℝ) ^ 2 + 2 * (y * (a - e)) + (a - e) ^ 2 := by
  subst hg
  rcases le_total c (y + a) with h | h
  · rw [Nat.cast_sub h]
    push_cast
    nlinarith [sq_nonneg ((c : ℝ) - e)]
  · rw [Nat.sub_eq_zero_of_le h]
    push_cast
    nlinarith [sq_nonneg ((y : ℝ) + (a - e))]

private lemma residual_step (hP : ProbToolsStatement) {n : ℕ} {lam : Fin n → Fin n → ℝ} (h : Adm lam)
    (T c : ℕ) (i j : Fin n) (k : ℕ) :
    ∫ ω, (yr T c i j ω (k + 1) : ℝ) ^ 2 ∂(mu lam) +
        2 * (c - T * lam i j) * ∫ ω, (yr T c i j ω (k + 1) : ℝ) ∂(mu lam) ≤
      ∫ ω, (yr T c i j ω k : ℝ) ^ 2 ∂(mu lam) + T * lam i j := by
  obtain ⟨-, hI, hM, -, -⟩ := hP n lam
  obtain ⟨h1, h2⟩ := cen_moments hP h i j (k * T) T
  set D := cen lam i j (k * T) T with hD
  have cY : ∀ k ω ω', AgreeOn 0 (k * T) ω ω' → (yr T c i j ω k : ℝ) = yr T c i j ω' k :=
    fun k ω ω' hh => by rw [yr_congr T c i j k hh]
  have cD : ∀ ω ω', AgreeOn (k * T) (k * T + T) ω ω' → D ω = D ω' := cen_congr lam i j _ T
  have iY : ∀ k, Integrable (fun ω => (yr T c i j ω k : ℝ)) (mu lam) := fun k => hI _ _ _ (cY k)
  have iY2 : ∀ k, Integrable (fun ω => (yr T c i j ω k : ℝ) ^ 2) (mu lam) := fun k =>
    hI 0 (k * T) _ fun ω ω' hh => by rw [cY k _ _ hh]
  have iD2 : Integrable (fun ω => D ω ^ 2) (mu lam) :=
    hI (k * T) (k * T + T) _ fun ω ω' hh => by rw [cD _ _ hh]
  have iYD : Integrable (fun ω => (yr T c i j ω k : ℝ) * D ω) (mu lam) :=
    hI 0 (k * T + T) _ fun ω ω' hh => by
      rw [cY k _ _ (hh.mono le_rfl (Nat.le_add_right _ _)), cD _ _ (hh.mono (Nat.zero_le _) le_rfl)]
  have eYD : ∫ ω, (yr T c i j ω k : ℝ) * D ω ∂(mu lam) = 0 := by
    rw [hM 0 (k * T) (k * T) (k * T + T) _ D le_rfl (cY k) cD, h1, mul_zero]
  have key : ∫ ω, ((yr T c i j ω (k + 1) : ℝ) ^ 2 +
      2 * (c - T * lam i j) * (yr T c i j ω (k + 1) : ℝ)) ∂(mu lam) ≤
      ∫ ω, ((yr T c i j ω k : ℝ) ^ 2 + 2 * ((yr T c i j ω k : ℝ) * D ω) + D ω ^ 2) ∂(mu lam) := by
    refine integral_mono ((iY2 _).add ((iY _).const_mul _))
      (((iY2 _).add (iYD.const_mul 2)).add iD2) fun ω => ?_
    have := lindley_step (yr T c i j ω k) (arrivals ω (k * T) ((k + 1) * T) i j) c
      (T * lam i j) _ rfl
    have hk : k * T + T = (k + 1) * T := by ring
    simpa only [hD, cen, yr, hk] using this
  have e := int_lin (iY2 k) iYD iD2 iD2 2 1 0 0
  simp only [one_mul, zero_mul, add_zero] at e
  rw [integral_add (iY2 _) ((iY _).const_mul _), integral_const_mul, e, eYD] at key
  linarith

theorem residual (hP : ProbToolsStatement) : ResidualStatement := by
  intro n lam h T c i j g hg hgc K
  have hg' : (0:ℝ) < c - T * lam i j := hg.trans_le hgc
  have h0 : ∀ k, 0 ≤ ∫ ω, (yr T c i j ω k : ℝ) ∂(mu lam) := fun k =>
    integral_nonneg fun ω => Nat.cast_nonneg _
  have main : ∀ K : ℕ, ∫ ω, (yr T c i j ω K : ℝ) ^ 2 ∂(mu lam) + 2 * (c - T * lam i j) *
      ∑ k ∈ Finset.range (K + 1), ∫ ω, (yr T c i j ω k : ℝ) ∂(mu lam) ≤ K * (T * lam i j) := by
    intro K
    induction K with
    | zero => simp [yr]
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have := residual_step hP h T c i j K
      push_cast
      linarith
  have hS : 0 ≤ ∑ k ∈ Finset.range K, ∫ ω, (yr T c i j ω k : ℝ) ∂(mu lam) :=
    Finset.sum_nonneg fun k _ => h0 k
  have h1 := main K
  rw [Finset.sum_range_succ] at h1
  have h2 : 0 ≤ ∫ ω, (yr T c i j ω K : ℝ) ^ 2 ∂(mu lam) := integral_nonneg fun ω => sq_nonneg _
  have h3 := mul_nonneg hg'.le (h0 K)
  have h4 := mul_le_mul_of_nonneg_right hgc hS
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  linarith

end Switch
