import PutinarCornerLB.QStatement
import PutinarCornerLB.QPlanar
import OptimalConvergenceRates.BasicNotions.SOS
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Reduction of a transversal corner to the planar problem

`G_i(x, y) = g_i(z + x e₁ + y e₂)` with `∇g₁(z)·e₁ = -1, ∇g₁(z)·e₂ = 0, ∇g₂(z)·e₁ = 0,
∇g₂(z)·e₂ = -1`; `s₁, P` come from the SOS multiplier `σ 0` of `g 0`.
-/

noncomputable section

namespace PutinarCornerLB

open Polynomial Filter Topology

/-- Restriction of a multivariate polynomial to the affine line `t ↦ z + t w`. -/
def lineP {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z w : Fin n → ℝ) : ℝ[X] :=
  MvPolynomial.aeval (fun i => Polynomial.C (z i) + Polynomial.C (w i) * Polynomial.X) p

theorem lineP_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z w : Fin n → ℝ) (t : ℝ) :
    (lineP p z w).eval t = MvPolynomial.eval (fun i => z i + t * w i) p := by
  unfold lineP
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, hp, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X]
    ring

theorem lineP_natDegree {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z w : Fin n → ℝ) :
    (lineP p z w).natDegree ≤ p.totalDegree := by
  unfold lineP
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [MvPolynomial.aeval_monomial]
  refine (natDegree_mul_le).trans ?_
  rw [Polynomial.algebraMap_eq, natDegree_C, zero_add, Finsupp.prod]
  refine (natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  rw [Finsupp.sum]
  apply Finset.sum_le_sum
  intro i _
  refine (natDegree_pow_le).trans ?_
  have : (Polynomial.C (z i) + Polynomial.C (w i) * Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    rw [natDegree_C]
    exact max_le (Nat.zero_le _) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  calc s i * _ ≤ s i * 1 := Nat.mul_le_mul_left _ this
    _ = s i := by ring

/-- Chain rule for the line restriction. -/
theorem lineP_derivative {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z w : Fin n → ℝ) :
    Polynomial.derivative (lineP p z w) =
      ∑ i, lineP (MvPolynomial.pderiv i p) z w * Polynomial.C (w i) := by
  unfold lineP
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    set f : Fin n → ℝ[X] := fun i => Polynomial.C (z i) + Polynomial.C (w i) * Polynomial.X
      with hf
    have e1 : ∀ i, (MvPolynomial.aeval f) ((MvPolynomial.pderiv i) (p * MvPolynomial.X k)) *
        Polynomial.C (w i) =
        (MvPolynomial.aeval f (MvPolynomial.pderiv i p) * Polynomial.C (w i)) * f k +
          (if i = k then MvPolynomial.aeval f p * Polynomial.C (w k) else 0) := by
      intro i
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases h : i = k
      · subst h; simp [smul_eq_mul]; ring
      · simp [smul_eq_mul, Ne.symm h, h]; ring
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_add_distrib, ← Finset.sum_mul,
      ← hp, Finset.sum_ite_eq' Finset.univ k, ite_eq_left_iff.2 (fun h => absurd (Finset.mem_univ k) h), map_mul,
      MvPolynomial.aeval_X, Polynomial.derivative_mul]
    congr 1
    simp [hf]

theorem lineP_derivative_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z w : Fin n → ℝ) (t : ℝ) :
    (Polynomial.derivative (lineP p z w)).eval t =
      ∑ i, MvPolynomial.eval (fun j => z j + t * w j) (MvPolynomial.pderiv i p) * w i := by
  rw [lineP_derivative, Polynomial.eval_finsetSum]
  simp [lineP_eval]

theorem lineP_derivative2_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z w : Fin n → ℝ) (t : ℝ) :
    (Polynomial.derivative (Polynomial.derivative (lineP p z w))).eval t =
      ∑ i, ∑ j, MvPolynomial.eval (fun k => z k + t * w k)
        (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) * w j * w i := by
  rw [lineP_derivative, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
    Polynomial.eval_mul, Polynomial.eval_C, lineP_derivative_eval, Finset.sum_mul]

/-- Quadratic Taylor bound for a multivariate polynomial near `z` (sup norm). -/
theorem taylor_quad {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Fin n → ℝ, ‖w‖ ≤ 1 →
      |MvPolynomial.eval (fun i => z i + w i) p - MvPolynomial.eval z p -
        ∑ i, grad p z i * w i| ≤ C * ‖w‖ ^ 2 := by
  set F : (Fin n → ℝ) → ℝ := fun v =>
    ∑ i, ∑ j, |MvPolynomial.eval v (MvPolynomial.pderiv j (MvPolynomial.pderiv i p))|
  have hF : Continuous F := by
    apply continuous_finsetSum; intro i _
    apply continuous_finsetSum; intro j _
    exact continuous_abs.comp (MvPolynomial.continuous_eval _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall z 1).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro w hw
  set q := lineP p z w
  set B := (|M| + 1) * ‖w‖ ^ 2
  have hwi : ∀ i, |w i| ≤ ‖w‖ := fun i => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w i
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(Polynomial.derivative (Polynomial.derivative q)).eval t‖ ≤ B := by
    intro t ht
    rw [Real.norm_eq_abs, lineP_derivative2_eval]
    have hmem : (fun k => z k + t * w k) ∈ Metric.closedBall z 1 := by
      rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
      intro k
      rw [Real.dist_eq, show z k + t * w k - z k = t * w k by ring, abs_mul,
        abs_of_nonneg ht.1]
      calc t * |w k| ≤ 1 * 1 := mul_le_mul ht.2 ((hwi k).trans hw) (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    have hFM := hM _ hmem
    rw [Real.norm_eq_abs] at hFM
    have hF0 : 0 ≤ F (fun k => z k + t * w k) := by
      apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _
      exact abs_nonneg _
    calc |∑ i, ∑ j, MvPolynomial.eval (fun k => z k + t * w k)
            (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) * w j * w i|
        ≤ ∑ i, ∑ j, |MvPolynomial.eval (fun k => z k + t * w k)
            (MvPolynomial.pderiv j (MvPolynomial.pderiv i p))| * ‖w‖ ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
          intro i _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
          intro j _
          rw [abs_mul, abs_mul, sq, ← mul_assoc]
          gcongr
          · exact hwi j
          · exact hwi i
      _ = F (fun k => z k + t * w k) * ‖w‖ ^ 2 := by
          simp only [F, Finset.sum_mul]
      _ ≤ (|M| + 1) * ‖w‖ ^ 2 := by
          gcongr
          linarith [le_abs_self M, (le_abs_self _).trans hFM]
  -- first mean value step: `|q'(t) - q'(0)| ≤ B` on `[0, 1]`
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(Polynomial.derivative q).eval t - (Polynomial.derivative q).eval 0‖ ≤ B := by
    intro t ht
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => (Polynomial.derivative q).eval s)
      (f' := fun s => (Polynomial.derivative (Polynomial.derivative q)).eval s)
      (fun s _ => ((Polynomial.derivative q).hasDerivAt s).hasDerivWithinAt) h2
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ht
    refine this.trans ?_
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1]
    have : 0 ≤ B := by positivity
    nlinarith [ht.2]
  -- second mean value step for `φ(t) = q(t) - t q'(0)`
  have h0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => q.eval s - s * (Polynomial.derivative q).eval 0)
    (f' := fun s => (Polynomial.derivative q).eval s - (Polynomial.derivative q).eval 0)
    (fun s _ => by
      have h := ((q.hasDerivAt s).sub ((hasDerivAt_id' s).mul_const
        ((Polynomial.derivative q).eval 0)))
      rw [one_mul] at h
      exact h.hasDerivWithinAt) h1
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one, one_mul, zero_mul] at h0
  rw [lineP_eval, lineP_eval, lineP_derivative_eval] at h0
  simp only [zero_mul, add_zero, one_mul] at h0
  have e : (fun i => z i) = z := rfl
  rw [e] at h0
  calc _ = |MvPolynomial.eval (fun i => z i + w i) p -
        ∑ i, MvPolynomial.eval z (MvPolynomial.pderiv i p) * w i - MvPolynomial.eval z p| := by
        unfold grad; ring_nf
    _ ≤ B := h0

/-- Dot product on `Fin n → ℝ`. -/
def dotv {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i

theorem dotv_lin {n : ℕ} (a u v : Fin n → ℝ) (s t : ℝ) :
    dotv a (fun i => s * u i + t * v i) = s * dotv a u + t * dotv a v := by
  simp only [dotv, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

theorem dotv_comm {n : ℕ} (a b : Fin n → ℝ) : dotv a b = dotv b a := by
  simp only [dotv]; apply Finset.sum_congr rfl; intro i _; ring

/-- Dual vectors for two linearly independent vectors. -/
theorem exists_dual {n : ℕ} (a b : Fin n → ℝ) (h : LinearIndependent ℝ ![a, b]) :
    ∃ e1 e2 : Fin n → ℝ, dotv a e1 = -1 ∧ dotv a e2 = 0 ∧ dotv b e1 = 0 ∧ dotv b e2 = -1 := by
  rw [LinearIndependent.pair_iff] at h
  set A := dotv a a
  set B := dotv a b
  set C := dotv b b
  have hD : 0 < A * C - B ^ 2 := by
    -- `u = C a - B b` has `u·u = C (A C - B²)`
    have hb0 : b ≠ 0 := by
      intro hb; have := h 0 1 (by simp [hb]); simp at this
    have hC : 0 < C := by
      have : C = ∑ i, b i ^ 2 := by simp [C, dotv, sq]
      rw [this]
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hb0 (funext hcon)
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum
        (f := fun i => b i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    set u : Fin n → ℝ := fun i => C * a i + (-B) * b i
    have huu : dotv u u = C * (A * C - B ^ 2) := by
      rw [dotv_lin, dotv_comm u a, dotv_comm u b, dotv_lin, dotv_lin]
      simp only [A, B, C, dotv_comm b a]; ring
    have huu0 : 0 ≤ dotv u u := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    rcases (lt_or_eq_of_le huu0) with hlt | heq
    · rw [huu] at hlt; exact pos_of_mul_pos_right hlt hC.le
    · exfalso
      have hu0 : u = 0 := by
        funext i
        have hs : ∑ j, u j * u j = 0 := heq.symm
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).1 hs i
          (Finset.mem_univ i)
        simpa using this
      have := h C (-B) (by
        funext i
        have := congrFun hu0 i
        simpa [u] using this)
      linarith [this.1]
  set D := A * C - B ^ 2
  refine ⟨fun i => (-C / D) * a i + (B / D) * b i, fun i => (B / D) * a i + (-A / D) * b i,
    ?_, ?_, ?_, ?_⟩
  · rw [dotv_lin]; field_simp; simp only [D, A, B, C]; ring
  · rw [dotv_lin]; field_simp; simp only [A, B]; ring
  · rw [dotv_lin, dotv_comm b a]; field_simp; simp only [B, C]; ring
  · rw [dotv_lin, dotv_comm b a]; field_simp; simp only [D, A, B, C]; ring

theorem isSOS_eval_nonneg {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (h : IsSOS p) (v : Fin n → ℝ) :
    0 ≤ MvPolynomial.eval v p := by
  obtain ⟨k, q, rfl⟩ := h
  simp only [map_sum, map_pow]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

/-- Step 0: a transversal corner yields planar data with constants depending only on `g, z`. -/
theorem reduction {n m : ℕ} (g : Fin (m + 2) → MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ)
    (hc : TransversalCorner g z) :
    ∃ K ρ0 : ℝ, 0 < K ∧ 0 < ρ0 ∧ ∀ ε : ℝ, 0 < ε → ∀ d : ℕ,
      InTruncQM g d (g 0 * g 1 + MvPolynomial.C ε) →
        cstarOf K ρ0 < ε * ((max d 1 : ℕ) : ℝ) ^ 4 := by
  obtain ⟨e1, e2, h11, h12, h21, h22⟩ := exists_dual _ _ hc.indep
  obtain ⟨C1, hC1, hT1⟩ := taylor_quad (g 0) z
  obtain ⟨C2, hC2, hT2⟩ := taylor_quad (g 1) z
  have hev : ∀ᶠ v in 𝓝 z, ∀ j : Fin (m + 2), 2 ≤ j.val → 0 < MvPolynomial.eval v (g j) := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : 2 ≤ j.val
    · have := ((MvPolynomial.continuous_eval (g j)).tendsto z).eventually
        (lt_mem_nhds (hc.pos j hj))
      exact this.mono (fun v hv _ => hv)
    · exact Filter.Eventually.of_forall (fun v h => absurd h hj)
  obtain ⟨δ, hδ, hδv⟩ := Metric.eventually_nhds_iff.1 hev
  set E := ‖e1‖ + ‖e2‖ + 1 with hE
  have hE1 : 1 ≤ E := by rw [hE]; linarith [norm_nonneg e1, norm_nonneg e2]
  set ρ0 := min 1 (δ / 2) / (2 * E) with hρ0
  set K := 2 * E ^ 2 * (C1 + C2) with hK
  have hρ0pos : 0 < ρ0 := by
    rw [hρ0]; apply div_pos (lt_min one_pos (by linarith)) (by linarith)
  refine ⟨K, ρ0, by positivity, hρ0pos, ?_⟩
  intro ε hε d hcert
  obtain ⟨σ₀, σ, hσ₀, hσ, hdeg₀, hdeg, heq⟩ := hcert
  obtain ⟨N, qk, hqk⟩ := hσ 0
  set r := max d 1 with hr
  set wv : ℝ → ℝ → (Fin n → ℝ) := fun x y j => x * e1 j + y * e2 j with hwv
  set pt : ℝ → ℝ → (Fin n → ℝ) := fun x y j => z j + wv x y j with hpt
  -- size of the displacement
  have hwnorm : ∀ x y, ‖wv x y‖ ≤ E * (|x| + |y|) := by
    intro x y
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun j => ?_)
    rw [Real.norm_eq_abs]
    have h1 : |e1 j| ≤ ‖e1‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm e1 j
    have h2 : |e2 j| ≤ ‖e2‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm e2 j
    calc |x * e1 j + y * e2 j| ≤ |x| * |e1 j| + |y| * |e2 j| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |x| * E + |y| * E := by
          gcongr
          · linarith [norm_nonneg e2]
          · linarith [norm_nonneg e1]
      _ = E * (|x| + |y|) := by ring
  have hwsmall : ∀ x y, |x| ≤ ρ0 → |y| ≤ ρ0 → ‖wv x y‖ ≤ min 1 (δ / 2) := by
    intro x y hx hy
    refine (hwnorm x y).trans ?_
    have : E * (|x| + |y|) ≤ E * (2 * ρ0) := by gcongr; linarith
    refine this.trans (le_of_eq ?_)
    rw [hρ0]; field_simp
  -- local quadratic bounds
  have hquad : ∀ (i : Fin (m + 2)) (C : ℝ) (c1 c2 : ℝ), 0 < C → MvPolynomial.eval z (g i) = 0 →
      dotv (grad (g i) z) e1 = c1 → dotv (grad (g i) z) e2 = c2 →
      (∀ w : Fin n → ℝ, ‖w‖ ≤ 1 → |MvPolynomial.eval (fun i => z i + w i) (g i) -
        MvPolynomial.eval z (g i) - ∑ j, grad (g i) z j * w j| ≤ C * ‖w‖ ^ 2) →
      ∀ x y, |x| ≤ ρ0 → |y| ≤ ρ0 →
        |MvPolynomial.eval (pt x y) (g i) - (x * c1 + y * c2)| ≤ 2 * E ^ 2 * C * (x ^ 2 + y ^ 2) := by
    intro i C c1 c2 hC hz hc1 hc2 hT x y hx hy
    have hw1 : ‖wv x y‖ ≤ 1 := (hwsmall x y hx hy).trans (min_le_left _ _)
    have := hT (wv x y) hw1
    have hsum : ∑ j, grad (g i) z j * wv x y j = x * c1 + y * c2 := by
      have := dotv_lin (grad (g i) z) e1 e2 x y
      rw [hc1, hc2] at this
      rw [← this]; rfl
    rw [hsum, hz, sub_zero] at this
    refine this.trans ?_
    have hn := hwnorm x y
    have hsq : ‖wv x y‖ ^ 2 ≤ (E * (|x| + |y|)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h2 : (|x| + |y|) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
      nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
    calc C * ‖wv x y‖ ^ 2 ≤ C * (E * (|x| + |y|)) ^ 2 := by gcongr
      _ = C * E ^ 2 * (|x| + |y|) ^ 2 := by ring
      _ ≤ C * E ^ 2 * (2 * (x ^ 2 + y ^ 2)) := by gcongr
      _ = 2 * E ^ 2 * C * (x ^ 2 + y ^ 2) := by ring
  -- line restrictions
  have hline : ∀ (R : ℕ) (p : MvPolynomial (Fin n) ℝ), p.totalDegree ≤ R →
      LinePoly R (fun x y => MvPolynomial.eval (pt x y) p) := by
    intro R p hp x0 y0 dx dy
    refine ⟨lineP p (pt x0 y0) (wv dx dy), (lineP_natDegree _ _ _).trans hp, fun t => ?_⟩
    rw [lineP_eval]
    have e : (fun i => pt x0 y0 i + t * wv dx dy i) = pt (x0 + t * dx) (y0 + t * dy) := by
      funext j; simp only [hpt, hwv]; ring
    rw [e]
  -- degrees
  have hg0 : g 0 ≠ 0 := by
    intro h0
    have := hc.indep.ne_zero 0
    apply this
    funext i
    simp [grad, h0]
  have hdegσ : (σ 0).totalDegree ≤ d := by
    by_cases hσ0 : σ 0 = 0
    · rw [hσ0]; simp
    · have := hdeg 0
      rw [MvPolynomial.totalDegree_mul_of_isDomain hσ0 hg0] at this
      omega
  have hdegq : ∀ k, (qk k).totalDegree ≤ d :=
    OptimalConvergenceRates.sos_summand_totalDegree_le_of_sum_sq_totalDegree (r := d) hqk
      (by omega)
  have hdr : d ≤ r := le_max_left _ _
  have hr1 : 1 ≤ r := le_max_right _ _
  -- the planar hypotheses
  have hP : PlanarHyp r ε K ρ0 (fun x y => MvPolynomial.eval (pt x y) (g 0))
      (fun x y => MvPolynomial.eval (pt x y) (g 1))
      (fun x y => MvPolynomial.eval (pt x y) (σ 0)) := by
    refine ⟨?_, ⟨_, hline _ (σ 0) le_rfl⟩, fun x y => isSOS_eval_nonneg (hσ 0) _, ?_, ?_, ?_⟩
    · intro x0 y0 dx dy
      obtain ⟨p, hp1, hp2⟩ := hline r (σ 0 * g 0) ((hdeg 0).trans hdr) x0 y0 dx dy
      exact ⟨p, hp1, fun t => by rw [hp2]; simp only [map_mul]⟩
    · intro x y hx hy
      have := hquad 0 C1 (-1) 0 hC1 hc.zero₁ h11 h12 hT1 x y hx hy
      have hK1 : 2 * E ^ 2 * C1 * (x ^ 2 + y ^ 2) ≤ K * (x ^ 2 + y ^ 2) := by
        rw [hK]; gcongr; nlinarith [hC2]
      rw [show x * -1 + y * 0 = -x by ring, sub_neg_eq_add] at this
      exact this.trans hK1
    · intro x y hx hy
      have := hquad 1 C2 0 (-1) hC2 hc.zero₂ h21 h22 hT2 x y hx hy
      have hK2 : 2 * E ^ 2 * C2 * (x ^ 2 + y ^ 2) ≤ K * (x ^ 2 + y ^ 2) := by
        rw [hK]; gcongr; nlinarith [hC1]
      rw [show x * 0 + y * -1 = -y by ring, sub_neg_eq_add] at this
      exact this.trans hK2
    · intro x y hx hy hG2
      have hdist : dist (pt x y) z < δ := by
        rw [dist_eq_norm]
        have : pt x y - z = wv x y := by funext j; simp [hpt]
        rw [this]
        have := hwsmall x y hx hy
        have : min 1 (δ / 2) ≤ δ / 2 := min_le_right _ _
        linarith
      have h := congrArg (MvPolynomial.eval (pt x y)) heq
      simp only [map_add, map_mul, MvPolynomial.eval_C, map_sum] at h
      have hσ₀nn := isSOS_eval_nonneg hσ₀ (pt x y)
      have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase 0,
          MvPolynomial.eval (pt x y) (σ i) * MvPolynomial.eval (pt x y) (g i) := by
        apply Finset.sum_nonneg
        intro i hi
        have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
        by_cases hi1 : i = 1
        · subst hi1; exact mul_nonneg (isSOS_eval_nonneg (hσ 1) _) hG2
        · have h2 : 2 ≤ i.val := by
            have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext (by rw [h]; rfl))
            omega
          exact mul_nonneg (isSOS_eval_nonneg (hσ i) _) (hδv hdist i h2).le
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at h
      linarith
  exact planar_main hP hr1 (by positivity) hρ0pos hε (fun k x y => MvPolynomial.eval (pt x y) (qk k))
    (fun k => hline r (qk k) ((hdegq k).trans hdr))
    (fun x y => by simp only [hqk, map_sum, map_pow])

end PutinarCornerLB

