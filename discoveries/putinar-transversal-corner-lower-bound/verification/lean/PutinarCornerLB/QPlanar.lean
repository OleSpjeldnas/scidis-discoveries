import PutinarCornerLB.QDamping
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The planar analytic core

Everything here is about real functions on `ℝ²`. The data: `G₁, G₂` with
`|G₁(x,y) + x|, |G₂(x,y) + y| ≤ K (x² + y²)` near `0`, a sum of squares `s₁ = ∑ P_k²` whose
pieces restrict to polynomials of degree `≤ r` on lines, and the certificate inequality
`s₁ G₁ ≤ G₁ G₂ + ε` wherever `G₂ ≥ 0` near `0`. Conclusion: `ε r⁴ > c_*(K, ρ₀)`.

We use a scalar projection `Φ = ⟨e, P⟩`, (DM-incr) along the diagonal, and the diagonal
itself in Step 2.
-/

noncomputable section

namespace PutinarCornerLB

open Polynomial Filter Topology

/-- `f` restricts to every affine line as a polynomial of degree `≤ r`. -/
def LinePoly (r : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x0 y0 dx dy : ℝ, ∃ p : ℝ[X], p.natDegree ≤ r ∧
    ∀ t, p.eval t = f (x0 + t * dx) (y0 + t * dy)

/-- Hypotheses of the planar corner problem (without the SOS structure of `s₁`). -/
structure PlanarHyp (r : ℕ) (ε K ρ0 : ℝ) (G1 G2 s1 : ℝ → ℝ → ℝ) : Prop where
  s1G1_line : LinePoly r (fun x y => s1 x y * G1 x y)
  s1_line : ∃ R, LinePoly R s1
  s1_nonneg : ∀ x y, 0 ≤ s1 x y
  G1_quad : ∀ x y, |x| ≤ ρ0 → |y| ≤ ρ0 → |G1 x y + x| ≤ K * (x ^ 2 + y ^ 2)
  G2_quad : ∀ x y, |x| ≤ ρ0 → |y| ≤ ρ0 → |G2 x y + y| ≤ K * (x ^ 2 + y ^ 2)
  cert : ∀ x y, |x| ≤ ρ0 → |y| ≤ ρ0 → 0 ≤ G2 x y → s1 x y * G1 x y ≤ G1 x y * G2 x y + ε

/-- Working radius `ρ = min(ρ₀, 1/(8K), 1)`. -/
def rhoOf (K ρ0 : ℝ) : ℝ := min (min ρ0 (1 / (8 * K))) 1

/-- The final constant `c_* = γ⁴ / 10⁶` with `γ = ρ² / 10⁶`. -/
def cstarOf (K ρ0 : ℝ) : ℝ := (rhoOf K ρ0 ^ 2 / 10 ^ 6) ^ 4 / 10 ^ 6

theorem rhoOf_pos {K ρ0 : ℝ} (hK : 0 < K) (hρ0 : 0 < ρ0) : 0 < rhoOf K ρ0 :=
  lt_min (lt_min hρ0 (by positivity)) one_pos

theorem cstarOf_pos {K ρ0 : ℝ} (hK : 0 < K) (hρ0 : 0 < ρ0) : 0 < cstarOf K ρ0 := by
  have := rhoOf_pos hK hρ0
  unfold cstarOf; positivity

theorem K_mul_rhoOf {K ρ0 : ℝ} (hK : 0 < K) : K * rhoOf K ρ0 ≤ 1 / 8 := by
  have h : rhoOf K ρ0 ≤ 1 / (8 * K) := (min_le_left _ _).trans (min_le_right _ _)
  calc K * rhoOf K ρ0 ≤ K * (1 / (8 * K)) := mul_le_mul_of_nonneg_left h hK.le
    _ = 1 / 8 := by field_simp

variable {r : ℕ} {ε K ρ0 : ℝ} {G1 G2 s1 : ℝ → ℝ → ℝ}

/-- Along the diagonal `t ↦ (-t, -t)`, both `G_i ∈ [3t/4, 5t/4]`. -/
theorem diag_G (h : PlanarHyp r ε K ρ0 G1 G2 s1) (hK : 0 < K) {ρ : ℝ} (hρ : ρ ≤ ρ0)
    (hKρ : K * ρ ≤ 1 / 8) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ ρ) :
    3 * t / 4 ≤ G1 (-t) (-t) ∧ G1 (-t) (-t) ≤ 5 * t / 4 ∧
      3 * t / 4 ≤ G2 (-t) (-t) ∧ G2 (-t) (-t) ≤ 5 * t / 4 := by
  have hab : |-t| ≤ ρ0 := by rw [abs_neg, abs_of_nonneg ht0]; linarith
  have e1 := abs_le.mp (h.G1_quad (-t) (-t) hab hab)
  have e2 := abs_le.mp (h.G2_quad (-t) (-t) hab hab)
  have hq : K * ((-t) ^ 2 + (-t) ^ 2) ≤ t / 4 := by
    have : K * t ≤ 1 / 8 := le_trans (mul_le_mul_of_nonneg_left ht hK.le) hKρ
    nlinarith
  refine ⟨by linarith [e1.1], by linarith [e1.2], by linarith [e2.1], by linarith [e2.2]⟩

/-- (U2) on the diagonal: `s₁(-t,-t) ≤ a + 2t` for `t ∈ [3a, ρ]`. -/
theorem diag_s1 (h : PlanarHyp r ε K ρ0 G1 G2 s1) (hK : 0 < K) {ρ : ℝ} (hρ : ρ ≤ ρ0)
    (hKρ : K * ρ ≤ 1 / 8) {a t : ℝ} (ha : 0 < a) (hε : ε ≤ 2 * a ^ 2) (ht0 : 3 * a ≤ t)
    (ht : t ≤ ρ) : s1 (-t) (-t) ≤ a + 2 * t := by
  obtain ⟨g1l, g1u, g2l, g2u⟩ := diag_G h hK hρ hKρ (by linarith) ht
  have hab : |-t| ≤ ρ0 := by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
  have hc := h.cert (-t) (-t) hab hab (by linarith)
  by_contra hcon
  push Not at hcon
  have h1 : (a + 2 * t) * G1 (-t) (-t) < s1 (-t) (-t) * G1 (-t) (-t) :=
    mul_lt_mul_of_pos_right hcon (by linarith)
  have h2 : G1 (-t) (-t) * G2 (-t) (-t) ≤ G1 (-t) (-t) * (5 * t / 4) :=
    mul_le_mul_of_nonneg_left g2u (by linarith)
  have h3 : a * (9 * a / 4) ≤ a * G1 (-t) (-t) :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  have h4 : 0 ≤ t * G1 (-t) (-t) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- (U2) on the tilted line `u ↦ (a - u, -a - u/2)`: `s₁ ≤ 2a + 2u` for `u ∈ [4a, ρ]`. -/
theorem line2_s1 (h : PlanarHyp r ε K ρ0 G1 G2 s1) (hK : 0 < K) {ρ : ℝ} (hρ : ρ ≤ ρ0)
    (hKρ : K * ρ ≤ 1 / 8) {a u : ℝ} (ha : 0 < a) (hε : ε ≤ 10 * a ^ 2) (hu0 : 4 * a ≤ u)
    (hu : u ≤ ρ) : s1 (a + u * -1) (-a + u * (-1 / 2)) ≤ 2 * a + 2 * u := by
  set x := a + u * -1 with hx
  set y := -a + u * (-1 / 2) with hy
  have hxa : |x| ≤ u := abs_le.mpr ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩
  have hya : |y| ≤ u := abs_le.mpr ⟨by rw [hy]; linarith, by rw [hy]; linarith⟩
  have hx0 : |x| ≤ ρ0 := by linarith
  have hy0 : |y| ≤ ρ0 := by linarith
  have hx2 : x ^ 2 ≤ u ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hxa 2
  have hy2 : y ^ 2 ≤ u ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hya 2
  have hq : K * (x ^ 2 + y ^ 2) ≤ u / 4 := by
    have : K * u ≤ 1 / 8 := le_trans (mul_le_mul_of_nonneg_left hu hK.le) hKρ
    have : K * (x ^ 2 + y ^ 2) ≤ K * (2 * u ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hK.le
    nlinarith
  have e1 := abs_le.mp (h.G1_quad x y hx0 hy0)
  have e2 := abs_le.mp (h.G2_quad x y hx0 hy0)
  have g1l : u / 2 ≤ G1 x y := by linarith [e1.1]
  have g2l : a + u / 4 ≤ G2 x y := by linarith [e2.1]
  have g2u : G2 x y ≤ a + 3 * u / 4 := by linarith [e2.2]
  have hc := h.cert x y hx0 hy0 (by linarith)
  by_contra hcon
  push Not at hcon
  have h1 : (2 * a + 2 * u) * G1 x y < s1 x y * G1 x y :=
    mul_lt_mul_of_pos_right hcon (by linarith)
  have h2 : G1 x y * G2 x y ≤ G1 x y * (a + 3 * u / 4) :=
    mul_le_mul_of_nonneg_left g2u (by linarith)
  have h3 : u * (u / 2) ≤ u * G1 x y := mul_le_mul_of_nonneg_left g1l (by linarith)
  have h4 : 0 < a * G1 x y := mul_pos ha (by linarith)
  nlinarith

/-- Step 1: at the outside point `(a, -a)`, `s₁ ≥ a / 2`. -/
theorem step1 (h : PlanarHyp r ε K ρ0 G1 G2 s1) (hK : 0 < K) {ρ : ℝ} (hρ : ρ ≤ ρ0)
    (hKρ : K * ρ ≤ 1 / 8) {a : ℝ} (ha : 0 < a) (haρ : a ≤ ρ) (hε : ε ≤ a ^ 2 / 8) :
    a / 2 ≤ s1 a (-a) := by
  have hab : |a| ≤ ρ0 := by rw [abs_of_pos ha]; linarith
  have hab' : |-a| ≤ ρ0 := by rw [abs_neg]; exact hab
  have e1 := abs_le.mp (h.G1_quad a (-a) hab hab')
  have e2 := abs_le.mp (h.G2_quad a (-a) hab hab')
  have hq : K * (a ^ 2 + (-a) ^ 2) ≤ a / 4 := by
    have : K * a ≤ 1 / 8 := le_trans (mul_le_mul_of_nonneg_left haρ hK.le) hKρ
    nlinarith
  have g1u : G1 a (-a) ≤ -(3 * a / 4) := by linarith [e1.2]
  have g2l : 3 * a / 4 ≤ G2 a (-a) := by linarith [e2.1]
  have hc := h.cert a (-a) hab hab' (by linarith)
  by_contra hcon
  push Not at hcon
  have h1 : a / 2 * G1 a (-a) < s1 a (-a) * G1 a (-a) :=
    mul_lt_mul_of_neg_right hcon (by linarith)
  have h2 : G1 a (-a) * G2 a (-a) ≤ G1 a (-a) * (3 * a / 4) :=
    mul_le_mul_of_nonpos_left g2l (by linarith)
  have h3 : a * (3 * a / 4) ≤ a * (-G1 a (-a)) := mul_le_mul_of_nonneg_left (by linarith) ha.le
  nlinarith

/-- `G₁` along the diagonal has derivative `1` at `0` (from the quadratic bound). -/
theorem diag_hasDerivAt (h : PlanarHyp r ε K ρ0 G1 G2 s1) (hρ0 : 0 < ρ0) :
    HasDerivAt (fun t => G1 (-t) (-t)) 1 0 := by
  have hG0 : G1 0 0 = 0 := by
    have := h.G1_quad 0 0 (by simp; linarith) (by simp; linarith)
    simpa using this
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hbig : (fun t : ℝ => G1 (-(0 + t)) (-(0 + t)) - G1 (-0) (-0) - t • (1 : ℝ)) =O[𝓝 0]
      (fun t : ℝ => t ^ 2) := by
    apply Asymptotics.IsBigO.of_bound (2 * K)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ0] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hab : |-t| ≤ ρ0 := by rw [abs_neg]; linarith
    have hb := h.G1_quad (-t) (-t) hab hab
    simp only [zero_add, neg_zero, hG0, sub_zero, smul_eq_mul, mul_one, Real.norm_eq_abs,
      abs_pow, sq_abs]
    have e : G1 (-t) (-t) - t = G1 (-t) (-t) + -t := by ring
    rw [e]
    calc |G1 (-t) (-t) + -t| ≤ K * ((-t) ^ 2 + (-t) ^ 2) := hb
      _ = 2 * K * t ^ 2 := by ring
  exact hbig.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))

/-- Step 2: the corner bound for `s₁(0, 0)` via (DM-deriv) along the diagonal. -/
theorem step2 (h : PlanarHyp r ε K ρ0 G1 G2 s1) (hr : 1 ≤ r) (hK : 0 < K) (hρ0 : 0 < ρ0)
    {ρ : ℝ} (hρ : ρ ≤ ρ0) (hKρ : K * ρ ≤ 1 / 8) {lam : ℝ} (hlam : 0 < lam) (hlamρ : lam ≤ ρ)
    (hε : 0 ≤ ε) :
    s1 0 0 ≤ (3 * r : ℝ) ^ 2 * (2 / lam) * (ε + 2 * (lam / (r : ℝ) ^ 2) ^ 2) := by
  obtain ⟨p, hpdeg, hp⟩ := h.s1G1_line 0 0 (-1) (-1)
  obtain ⟨R, hR⟩ := h.s1_line
  obtain ⟨S, -, hS⟩ := hR 0 0 (-1) (-1)
  simp only [zero_add, mul_neg, mul_one] at hp hS
  have hG0 : G1 0 0 = 0 := by
    have := h.G1_quad 0 0 (by simp; linarith) (by simp; linarith)
    simpa using this
  have hφ := diag_hasDerivAt h hρ0
  have hprod := (S.hasDerivAt 0).mul hφ
  have hfun : (fun t => p.eval t) = (fun t => S.eval t * G1 (-t) (-t)) := by
    funext t; rw [hp, hS]
  have hderiv : (Polynomial.derivative p).eval 0 = s1 0 0 := by
    have h1 := p.hasDerivAt 0
    rw [hfun] at h1
    rw [h1.unique hprod, hS 0]
    simp [hG0]
  have hp0 : p.eval 0 = 0 := by rw [hp]; simp [hG0]
  have hb : ∀ s, 0 ≤ s → s ≤ lam → |p.eval s| ≤ ε + 2 * s ^ 2 := by
    intro s hs0 hs1
    obtain ⟨g1l, g1u, g2l, g2u⟩ := diag_G h hK hρ hKρ hs0 (hs1.trans hlamρ)
    have hab : |-s| ≤ ρ0 := by rw [abs_neg, abs_of_nonneg hs0]; linarith
    have hc := h.cert (-s) (-s) hab hab (by linarith)
    have hnn := h.s1_nonneg (-s) (-s)
    rw [hp, abs_le]
    constructor
    · nlinarith [mul_nonneg hnn (by linarith : 0 ≤ G1 (-s) (-s))]
    · nlinarith [mul_le_mul g1u g2u (by linarith) (by linarith)]
  have := dm_deriv r hr hlam hε (by norm_num : (0 : ℝ) ≤ 2) p hpdeg hp0 hb
  rw [hderiv] at this
  exact (le_abs_self _).trans this

/-- `exp 6 ≤ 729`. -/
theorem exp_six_le : Real.exp 6 ≤ 729 := by
  have h1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 6
    _ = 729 := by norm_num

/-- Numerics of the two increment bounds (Steps 3 and 4). -/
theorem incr_numeric {R ρ q α B : ℝ} (hR : 1 ≤ R) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hq : q = ρ ^ 2 / (10 ^ 6 * R)) (hα0 : 0 ≤ α) (hα : α ≤ 4 * q ^ 2) (hB0 : 0 ≤ B)
    (hB : B ≤ 2 * q ^ 2) :
    (8 * Real.exp 6 + 2) * R ^ 2 * α * Real.sqrt (B + 2 * ρ ^ 2 / R ^ 2) / ρ ^ 2 ≤ q / 20 := by
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqR : q ≤ ρ / R := by
    rw [hq, div_le_div_iff₀ (by positivity) hR0]
    have h1 : ρ ^ 2 ≤ ρ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hR0.le]
  have hq2 : q ^ 2 ≤ (ρ / R) ^ 2 := pow_le_pow_left₀ hq0.le hqR 2
  have hsq : Real.sqrt (B + 2 * ρ ^ 2 / R ^ 2) ≤ 2 * ρ / R := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e1 : 2 * ρ ^ 2 / R ^ 2 = 2 * (ρ / R) ^ 2 := by rw [div_pow]; ring
    have e2 : (2 * ρ / R) ^ 2 = 4 * (ρ / R) ^ 2 := by rw [div_pow]; ring
    rw [e1, e2]; linarith
  have hC : 8 * Real.exp 6 + 2 ≤ 5834 := by linarith [exp_six_le]
  calc (8 * Real.exp 6 + 2) * R ^ 2 * α * Real.sqrt (B + 2 * ρ ^ 2 / R ^ 2) / ρ ^ 2
      ≤ 5834 * R ^ 2 * (4 * q ^ 2) * (2 * ρ / R) / ρ ^ 2 := by gcongr
    _ = 46672 * q * ρ / 10 ^ 6 := by rw [hq]; field_simp; ring
    _ ≤ q / 20 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Elementary facts about the constants `q = ρ² / (10⁶ R)`. -/
theorem const_facts {R ρ q : ℝ} (hR : 1 ≤ R) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hq : q = ρ ^ 2 / (10 ^ 6 * R)) :
    0 < q ∧ q ^ 2 ≤ ρ ^ 2 ∧ q ^ 2 * R ^ 2 / 1152 ≤ ρ ∧ 4 * q ^ 2 ≤ ρ ^ 2 / (8 * R ^ 2) := by
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqR : q * R = ρ ^ 2 / 10 ^ 6 := by rw [hq]; field_simp
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hρ22 : ρ ^ 2 * ρ ^ 2 ≤ ρ ^ 2 := by nlinarith
  have hρ2ρ : ρ ^ 2 ≤ ρ := by nlinarith
  have hqR2 : q ^ 2 * R ^ 2 = ρ ^ 2 * ρ ^ 2 / 10 ^ 12 := by
    rw [show q ^ 2 * R ^ 2 = (q * R) ^ 2 by ring, hqR]; ring
  refine ⟨hq0, ?_, ?_, ?_⟩
  · have : q ^ 2 ≤ q ^ 2 * R ^ 2 := by
      have : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ hR
      nlinarith [sq_nonneg q]
    have h3 : ρ ^ 2 * ρ ^ 2 / 10 ^ 12 ≤ ρ ^ 2 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    rw [hqR2] at this; linarith
  · have h3 : ρ ^ 2 * ρ ^ 2 / 10 ^ 12 ≤ 1152 * ρ := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    rw [div_le_iff₀ (by norm_num), hqR2]; linarith
  · have h3 : 32 * (ρ ^ 2 * ρ ^ 2 / 10 ^ 12) ≤ ρ ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by norm_num)]; nlinarith
    rw [le_div_iff₀ (by positivity),
      show 4 * q ^ 2 * (8 * R ^ 2) = 32 * (q ^ 2 * R ^ 2) by ring, hqR2]
    exact h3

/-- Numerics of Step 2. -/
theorem step2_numeric {a ε R : ℝ} (ha : 0 < a) (hR : 0 < R) (hε : ε * 10 ^ 6 ≤ a ^ 2) :
    (3 * R) ^ 2 * (2 / (a * R ^ 2 / 1152)) * (ε + 2 * ((a * R ^ 2 / 1152) / R ^ 2) ^ 2) ≤
      a / 16 := by
  have e2 : (3 * R) ^ 2 * (2 / (a * R ^ 2 / 1152)) * (ε + 2 * ((a * R ^ 2 / 1152) / R ^ 2) ^ 2)
      = 20736 * ε / a + a / 32 := by
    field_simp; ring
  rw [e2]
  have e3 : 20736 * ε / a ≤ a / 32 := by rw [div_le_iff₀ ha]; nlinarith
  linarith

/-- Steps 2–5 for a scalar `Φ` with `Φ² ≤ s₁`: `Φ(a, -a)² < a / 2` when `ε r⁴ ≤ c_*`. -/
theorem planar_core (h : PlanarHyp r ε K ρ0 G1 G2 s1) (hr : 1 ≤ r) (hK : 0 < K)
    (hρ0 : 0 < ρ0) (hε : 0 < ε) {q a : ℝ}
    (hq : q = rhoOf K ρ0 ^ 2 / (10 ^ 6 * r)) (ha : a = q ^ 2) (hεa : ε * 10 ^ 6 ≤ a ^ 2)
    (Φ : ℝ → ℝ → ℝ) (hΦ : LinePoly r Φ) (hΦs : ∀ x y, Φ x y ^ 2 ≤ s1 x y) :
    Φ a (-a) ^ 2 < a / 2 := by
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hR0 : (0 : ℝ) < r := by linarith
  have hρpos : 0 < rhoOf K ρ0 := rhoOf_pos hK hρ0
  have hρ1 : rhoOf K ρ0 ≤ 1 := min_le_right _ _
  have hρρ0 : rhoOf K ρ0 ≤ ρ0 := (min_le_left _ _).trans (min_le_left _ _)
  have hKρ : K * rhoOf K ρ0 ≤ 1 / 8 := K_mul_rhoOf hK
  obtain ⟨hq0, hq2, hlam, hα4⟩ := const_facts hR hρpos hρ1 hq
  rw [← ha] at hq2 hlam hα4
  have ha0 : 0 < a := by rw [ha]; positivity
  have hL0 : 0 < rhoOf K ρ0 ^ 2 := by positivity
  have hLρ : rhoOf K ρ0 ^ 2 ≤ rhoOf K ρ0 := by nlinarith
  have hα3 : 3 * a ≤ rhoOf K ρ0 ^ 2 / (8 * (r : ℝ) ^ 2) := by linarith
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hε2 : ε ≤ 2 * a ^ 2 := by linarith
  have hε10 : ε ≤ 10 * a ^ 2 := by linarith
  -- Step 2: `Φ(0,0)² ≤ s₁(0,0) ≤ a / 16`
  have hlam0pos : 0 < a * (r : ℝ) ^ 2 / 1152 := by positivity
  have hs00 := step2 h hr hK hρ0 hρρ0 hKρ hlam0pos hlam hε.le
  have hs00' := step2_numeric ha0 hR0 hεa
  have hΦ0 : -(q / 4) ≤ Φ 0 0 ∧ Φ 0 0 ≤ q / 4 := by
    apply abs_le_of_sq_le_sq' _ (by positivity)
    have := hΦs 0 0
    have e : (q / 4) ^ 2 = a / 16 := by rw [ha]; ring
    rw [e]; linarith
  -- Step 3: the diagonal
  obtain ⟨H1, hH1deg, hH1⟩ := hΦ 0 0 (-1) (-1)
  simp only [zero_add, mul_neg, mul_one] at hH1
  have hinc3 := dm_incr r hr hL0 ha0.le (by linarith : (0 : ℝ) ≤ 3 * a) hα3 H1 hH1deg
    (fun u hu0 hu1 => by
      rw [hH1]
      exact (hΦs _ _).trans (diag_s1 h hK hρρ0 hKρ ha0 hε2 hu0 (hu1.trans hLρ)))
  rw [hH1, hH1, neg_zero] at hinc3
  have hnum3 := incr_numeric hR hρpos hρ1 hq (by linarith : (0 : ℝ) ≤ 3 * a)
    (by rw [← ha]; linarith) ha0.le (by rw [← ha]; linarith)
  -- Step 4: the tilted line through the outside point
  obtain ⟨H2, hH2deg, hH2⟩ := hΦ a (-a) (-1) (-1 / 2)
  have hinc4 := dm_incr r hr hL0 (by linarith : (0 : ℝ) ≤ 2 * a)
    (by linarith : (0 : ℝ) ≤ 4 * a) hα4 H2 hH2deg
    (fun u hu0 hu1 => by
      rw [hH2]
      exact (hΦs _ _).trans (line2_s1 h hK hρρ0 hKρ ha0 hε10 hu0 (hu1.trans hLρ)))
  have hw0 : H2.eval 0 = Φ a (-a) := by rw [hH2]; simp
  have hw1 : H2.eval (4 * a) = Φ (-(3 * a)) (-(3 * a)) := by
    rw [hH2]; congr 1 <;> ring
  rw [hw0, hw1] at hinc4
  have hnum4 := incr_numeric hR hρpos hρ1 hq (by linarith : (0 : ℝ) ≤ 4 * a)
    (by rw [← ha]) (by linarith : (0 : ℝ) ≤ 2 * a) (by rw [← ha])
  -- Step 5
  have b3 := abs_le.mp (hinc3.trans hnum3)
  have b4 := abs_le.mp (hinc4.trans hnum4)
  have hfin : Φ a (-a) ^ 2 ≤ (7 * q / 20) ^ 2 :=
    sq_le_sq' (by linarith [hΦ0.1, b3.2, b4.1]) (by linarith [hΦ0.2, b3.1, b4.2])
  have e : (7 * q / 20) ^ 2 = 49 / 400 * a := by rw [ha]; ring
  linarith

/-- The planar theorem: `ε r⁴ > c_*` whenever `s₁ = ∑ P_k²` with the `P_k` of degree `≤ r`
on lines. -/
theorem planar_main (h : PlanarHyp r ε K ρ0 G1 G2 s1) (hr : 1 ≤ r) (hK : 0 < K)
    (hρ0 : 0 < ρ0) (hε : 0 < ε) {N : ℕ} (P : Fin N → ℝ → ℝ → ℝ)
    (hP : ∀ k, LinePoly r (P k)) (hs : ∀ x y, s1 x y = ∑ k, P k x y ^ 2) :
    cstarOf K ρ0 < ε * (r : ℝ) ^ 4 := by
  by_contra hcon
  push Not at hcon
  set ρ := rhoOf K ρ0 with hρdef
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρpos : 0 < ρ := rhoOf_pos hK hρ0
  set q := ρ ^ 2 / (10 ^ 6 * (r : ℝ)) with hq
  set a := q ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hεa : ε * 10 ^ 6 ≤ a ^ 2 := by
    have e : a ^ 2 * (r : ℝ) ^ 4 = (ρ ^ 2 / 10 ^ 6) ^ 4 := by
      rw [ha, hq]; field_simp
    have h2 : ε * 10 ^ 6 * (r : ℝ) ^ 4 ≤ a ^ 2 * (r : ℝ) ^ 4 := by
      rw [e]; unfold cstarOf at hcon; rw [← hρdef] at hcon
      have := mul_le_mul_of_nonneg_right hcon (by norm_num : (0 : ℝ) ≤ 10 ^ 6)
      have e' : (ρ ^ 2 / 10 ^ 6) ^ 4 / 10 ^ 6 * 10 ^ 6 = (ρ ^ 2 / 10 ^ 6) ^ 4 := by
        field_simp
      linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  -- Step 1 at the outside point
  have hs1out : a / 2 ≤ s1 a (-a) := by
    have hρ1 : ρ ≤ 1 := min_le_right _ _
    have hqρ : q ≤ 1 := by
      rw [hq, div_le_one (by positivity)]; nlinarith
    have : a ≤ ρ := by
      have : q ≤ ρ := by
        rw [hq, div_le_iff₀ (by positivity)]; nlinarith
      have hq0 : 0 < q := by positivity
      rw [ha]; nlinarith [mul_le_mul_of_nonneg_left hqρ hq0.le]
    exact step1 h hK ((min_le_left _ _).trans (min_le_left _ _)) (K_mul_rhoOf hK) ha0 this
      (by nlinarith)
  -- scalar projection
  set v := s1 a (-a) with hv
  have hv0 : 0 < v := by linarith
  set e : Fin N → ℝ := fun k => P k a (-a) / Real.sqrt v with he
  set Φ : ℝ → ℝ → ℝ := fun x y => ∑ k, e k * P k x y with hΦdef
  have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0.le
  have hsv0 : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
  have he2 : ∑ k, e k ^ 2 = 1 := by
    simp only [he, div_pow, ← Finset.sum_div, hsv]
    rw [← hs, ← hv]; field_simp
  have hΦs : ∀ x y, Φ x y ^ 2 ≤ s1 x y := by
    intro x y
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ e (fun k => P k x y)
    rw [he2, one_mul, ← hs] at this
    exact this
  have hΦline : LinePoly r Φ := by
    intro x0 y0 dx dy
    have := fun k => hP k x0 y0 dx dy
    choose p hpdeg hp using this
    refine ⟨∑ k, C (e k) * p k, ?_, ?_⟩
    · apply Polynomial.natDegree_sum_le_of_forall_le
      intro k _
      exact (natDegree_C_mul_le _ _).trans (hpdeg k)
    · intro t
      simp [Polynomial.eval_finsetSum, hp, hΦdef]
  have hΦout : Φ a (-a) ^ 2 = v := by
    have : Φ a (-a) = v / Real.sqrt v := by
      simp only [hΦdef, he]
      rw [hv, hs]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [this, div_pow, hsv]; field_simp
  have := planar_core h hr hK hρ0 hε hq ha hεa Φ hΦline hΦs
  rw [hΦout] at this
  linarith

end PutinarCornerLB
