import SingleHeadAttentionLB.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

namespace SingleHeadAttentionLB
open scoped Matrix

/-!
# Degree-(1,1) Taylor Extraction for `ExpLogCircuit`

For any `ExpLogCircuit` of size `s` defined everywhere on `ℝ^{2 N' m'}` (with inputs `(A, B)`),
we extract the `(1, 1)`-bihomogeneous Taylor component at `(0, 0)` of every gate function:
`crossPart h A B = (d/dt)|_{t=0} (d/ds)|_{s=0} h(t • A, s • B)`.

We show:
1. Every gate output of a `DefinedEverywhere` circuit is `ContDiff ℝ 2`.
2. Along the `s` gates, the `crossPart` of every gate (and operand) lies in the `ℝ`-span of
   at most `2 * s` rank-1 bilinear forms `(∑ p q, L l p q * A p q) * (∑ p q, M l p q * B p q)`.
3. Consequently, if every `(A * Bᵀ) i j` lies in `ℝ + span_ℝ { gate outputs and operands }`,
   then `HasBilinearRank N' m' (2 * s)`.
-/

/-- Pack `(A, B) ∈ (ℝ^(N' × m'))^2` into `Fin (N' * m' + N' * m') → ℝ`. -/
def packAB {N' m' : ℕ} (A B : Matrix (Fin N') (Fin m') ℝ) :
    Fin (N' * m' + N' * m') → ℝ :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | .inl p => let q := finProdFinEquiv.symm p; A q.1 q.2
    | .inr p => let q := finProdFinEquiv.symm p; B q.1 q.2

lemma packAB_add {N' m' : ℕ} (A₁ A₂ B₁ B₂ : Matrix (Fin N') (Fin m') ℝ) :
    packAB (A₁ + A₂) (B₁ + B₂) = packAB A₁ B₁ + packAB A₂ B₂ := by
  funext idx
  simp only [packAB, Pi.add_apply]
  cases finSumFinEquiv.symm idx <;> rfl

lemma packAB_smul {N' m' : ℕ} (t : ℝ) (A B : Matrix (Fin N') (Fin m') ℝ) :
    packAB (t • A) (t • B) = t • packAB A B := by
  funext idx
  simp only [packAB, Pi.smul_apply, smul_eq_mul]
  cases finSumFinEquiv.symm idx <;> rfl

/-- The `(0,0)`, `(1,0)`, `(0,1)`, and `(1,1)` directional Taylor jets at `(0, 0)`. -/
noncomputable def constPart {N' m' : ℕ} (h : (Fin (N' * m' + N' * m') → ℝ) → ℝ) : ℝ :=
  h (packAB (N' := N') (m' := m') 0 0)

noncomputable def linA {N' m' : ℕ} (h : (Fin (N' * m' + N' * m') → ℝ) → ℝ)
    (A : Matrix (Fin N') (Fin m') ℝ) : ℝ :=
  deriv (fun t : ℝ => h (packAB (t • A) 0)) 0

noncomputable def linB {N' m' : ℕ} (h : (Fin (N' * m' + N' * m') → ℝ) → ℝ)
    (B : Matrix (Fin N') (Fin m') ℝ) : ℝ :=
  deriv (fun s : ℝ => h (packAB 0 (s • B))) 0

noncomputable def crossPart {N' m' : ℕ} (h : (Fin (N' * m' + N' * m') → ℝ) → ℝ)
    (A B : Matrix (Fin N') (Fin m') ℝ) : ℝ :=
  deriv (fun t : ℝ => deriv (fun s : ℝ => h (packAB (t • A) (s • B))) 0) 0

/-- Smoothness of the 2-parameter slice `(t, s) ↦ packAB (t • A) (s • B)`. -/
lemma contDiff_packAB_slice {N' m' : ℕ} (A B : Matrix (Fin N') (Fin m') ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => packAB (p.1 • A) (p.2 • B)) := by
  rw [contDiff_pi]
  intro idx
  simp only [packAB]
  cases finSumFinEquiv.symm idx with
  | inl p =>
    exact (contDiff_fst.mul contDiff_const)
  | inr p =>
    exact (contDiff_snd.mul contDiff_const)

/-- For a `C²` function `h`, the partial `s`-derivative at `s = 0` as a function of `t` is
`HasDerivAt` at `t = 0`, and `linA` / `linB` are linear functionals represented by matrices. -/
lemma linA_eq_sum {N' m' : ℕ} {h : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hh : ContDiff ℝ 2 h) :
    ∃ L : Matrix (Fin N') (Fin m') ℝ, ∀ A,
      linA h A = ∑ p : Fin N', ∑ q : Fin m', L p q * A p q := by
  have hd : DifferentiableAt ℝ h (packAB (N' := N') (m' := m') 0 0) :=
    (hh.differentiable (by decide)).differentiableAt
  let f := fderiv ℝ h (packAB (N' := N') (m' := m') 0 0)
  refine ⟨fun p q => f (Pi.single (finSumFinEquiv (.inl (finProdFinEquiv (p, q)))) 1), fun A => ?_⟩
  have hpath : HasDerivAt (fun t : ℝ => packAB (t • A) (0 : Matrix (Fin N') (Fin m') ℝ))
      (packAB A 0) 0 := by
    have hsmul : (fun t : ℝ => packAB (t • A) (0 : Matrix (Fin N') (Fin m') ℝ)) =
        fun t : ℝ => t • packAB A 0 := by
      funext t; rw [← packAB_smul, smul_zero]
    rw [hsmul]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (packAB A 0)
  have hcomp : HasDerivAt (fun t : ℝ => h (packAB (t • A) 0)) (f (packAB A 0)) 0 := by
    have hd' : HasFDerivAt h f (packAB ((0 : ℝ) • A) (0 : Matrix (Fin N') (Fin m') ℝ)) := by
      rw [zero_smul]
      exact hd.hasFDerivAt
    exact hd'.comp_hasDerivAt 0 hpath
  rw [linA, hcomp.deriv]
  -- Expand packAB A 0 in the standard basis
  have hexp : packAB A (0 : Matrix (Fin N') (Fin m') ℝ) =
      ∑ p : Fin N', ∑ q : Fin m',
        A p q • Pi.single (finSumFinEquiv (.inl (finProdFinEquiv (p, q)))) (1 : ℝ) := by
    ext idx
    simp only [packAB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [← Fintype.sum_prod_type']
    cases hidx : finSumFinEquiv.symm idx with
    | inl r =>
      have hidx' : idx = finSumFinEquiv (.inl r) :=
        (finSumFinEquiv.apply_symm_apply idx).symm.trans (by rw [hidx])
      rw [Fintype.sum_eq_single (finProdFinEquiv.symm r)]
      · rw [finProdFinEquiv.apply_symm_apply, hidx']
        simp
      · intro pq hpq
        split_ifs with heq
        · exfalso; apply hpq
          have h1 : r = finProdFinEquiv pq :=
            Sum.inl.inj (finSumFinEquiv.injective (hidx'.symm.trans heq))
          exact (finProdFinEquiv.symm_apply_eq.mpr h1).symm
        · rfl
    | inr r =>
      have hidx' : idx = finSumFinEquiv (.inr r) :=
        (finSumFinEquiv.apply_symm_apply idx).symm.trans (by rw [hidx])
      simp only [Matrix.zero_apply]
      symm
      apply Finset.sum_eq_zero
      intro pq _
      split_ifs with heq
      · exfalso
        have h1 := finSumFinEquiv.injective (hidx'.symm.trans heq)
        cases h1
      · rfl
  rw [hexp, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

lemma linB_eq_sum {N' m' : ℕ} {h : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hh : ContDiff ℝ 2 h) :
    ∃ M : Matrix (Fin N') (Fin m') ℝ, ∀ B,
      linB h B = ∑ p : Fin N', ∑ q : Fin m', M p q * B p q := by
  have hd : DifferentiableAt ℝ h (packAB (N' := N') (m' := m') 0 0) :=
    (hh.differentiable (by decide)).differentiableAt
  let f := fderiv ℝ h (packAB (N' := N') (m' := m') 0 0)
  refine ⟨fun p q => f (Pi.single (finSumFinEquiv (.inr (finProdFinEquiv (p, q)))) 1), fun B => ?_⟩
  have hpath : HasDerivAt (fun s : ℝ => packAB (0 : Matrix (Fin N') (Fin m') ℝ) (s • B))
      (packAB 0 B) 0 := by
    have hsmul : (fun s : ℝ => packAB (0 : Matrix (Fin N') (Fin m') ℝ) (s • B)) =
        fun s : ℝ => s • packAB 0 B := by
      funext s; rw [← packAB_smul, smul_zero]
    rw [hsmul]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (packAB 0 B)
  have hcomp : HasDerivAt (fun s : ℝ => h (packAB 0 (s • B))) (f (packAB 0 B)) 0 := by
    have hd' : HasFDerivAt h f (packAB (0 : Matrix (Fin N') (Fin m') ℝ) ((0 : ℝ) • B)) := by
      rw [zero_smul]
      exact hd.hasFDerivAt
    exact hd'.comp_hasDerivAt 0 hpath
  rw [linB, hcomp.deriv]
  have hexp : packAB (0 : Matrix (Fin N') (Fin m') ℝ) B =
      ∑ p : Fin N', ∑ q : Fin m',
        B p q • Pi.single (finSumFinEquiv (.inr (finProdFinEquiv (p, q)))) (1 : ℝ) := by
    ext idx
    simp only [packAB, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [← Fintype.sum_prod_type']
    cases hidx : finSumFinEquiv.symm idx with
    | inl r =>
      have hidx' : idx = finSumFinEquiv (.inl r) :=
        (finSumFinEquiv.apply_symm_apply idx).symm.trans (by rw [hidx])
      simp only [Matrix.zero_apply]
      symm
      apply Finset.sum_eq_zero
      intro pq _
      split_ifs with heq
      · exfalso
        have h1 := finSumFinEquiv.injective (hidx'.symm.trans heq)
        cases h1
      · rfl
    | inr r =>
      have hidx' : idx = finSumFinEquiv (.inr r) :=
        (finSumFinEquiv.apply_symm_apply idx).symm.trans (by rw [hidx])
      rw [Fintype.sum_eq_single (finProdFinEquiv.symm r)]
      · rw [finProdFinEquiv.apply_symm_apply, hidx']
        simp
      · intro pq hpq
        split_ifs with heq
        · exfalso; apply hpq
          have h1 : r = finProdFinEquiv pq :=
            Sum.inr.inj (finSumFinEquiv.injective (hidx'.symm.trans heq))
          exact (finProdFinEquiv.symm_apply_eq.mpr h1).symm
        · rfl
  rw [hexp, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-! ## Calculus Rules for `crossPart` -/

/-- Helper: for `C²` `h`, the `s`-derivative at `s = 0` as a function of `t` is differentiable at `0`. -/
lemma differentiableAt_deriv_s {N' m' : ℕ} {h : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hh : ContDiff ℝ 2 h) (A B : Matrix (Fin N') (Fin m') ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => deriv (fun s : ℝ => h (packAB (t • A) (s • B))) 0) 0 := by
  have hcomp : ContDiff ℝ 2 (fun p : ℝ × ℝ => h (packAB (p.1 • A) (p.2 • B))) :=
    hh.comp (contDiff_packAB_slice A B)
  -- Express deriv_s as fderiv applied to (0, 1)
  have heq : (fun t : ℝ => deriv (fun s : ℝ => h (packAB (t • A) (s • B))) 0) =
      fun t : ℝ => fderiv ℝ (fun p : ℝ × ℝ => h (packAB (p.1 • A) (p.2 • B))) (t, 0) (0, 1) := by
    funext t
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => h (packAB (p.1 • A) (p.2 • B))) (t, 0) :=
      (hcomp.differentiable (by decide)).differentiableAt
    have hpath : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) (0 : ℝ) := by
      have hf := (hasFDerivAt_const (𝕜 := ℝ) t (0 : ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ))
      simpa using hf.hasDerivAt
    exact (hd.hasFDerivAt.comp_hasDerivAt 0 hpath).deriv
  rw [heq]
  have hfd : ContDiff ℝ 1 (fderiv ℝ (fun p : ℝ × ℝ => h (packAB (p.1 • A) (p.2 • B)))) :=
    hcomp.fderiv_right (by decide)
  have h1 : Differentiable ℝ (fun t : ℝ => fderiv ℝ (fun p : ℝ × ℝ => h (packAB (p.1 • A) (p.2 • B))) (t, 0)) :=
    (hfd.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const 0))
  exact (h1.clm_apply (differentiable_const (0, 1))).differentiableAt

lemma differentiableAt_slice_s {N' m' : ℕ} {h : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hh : ContDiff ℝ 2 h) (A B : Matrix (Fin N') (Fin m') ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => h (packAB (t • A) (s • B))) 0 := by
  have hcomp : ContDiff ℝ 2 (fun p : ℝ × ℝ => h (packAB (p.1 • A) (p.2 • B))) :=
    hh.comp (contDiff_packAB_slice A B)
  exact ((hcomp.differentiable (by decide)).comp
    ((differentiable_const t).prodMk differentiable_id)).differentiableAt

lemma differentiableAt_slice_t {N' m' : ℕ} {h : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hh : ContDiff ℝ 2 h) (A : Matrix (Fin N') (Fin m') ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => h (packAB (t • A) 0)) 0 := by
  have hcomp : ContDiff ℝ 2 (fun p : ℝ × ℝ => h (packAB (p.1 • A) (p.2 • (0 : Matrix (Fin N') (Fin m') ℝ)))) :=
    hh.comp (contDiff_packAB_slice A 0)
  have heq : (fun t : ℝ => h (packAB (t • A) 0)) =
      fun t : ℝ => h (packAB (t • A) ((0 : ℝ) • (0 : Matrix (Fin N') (Fin m') ℝ))) := by
    funext t; simp
  rw [heq]
  exact ((hcomp.differentiable (by decide)).comp
    (differentiable_id.prodMk (differentiable_const 0))).differentiableAt

lemma crossPart_const {N' m' : ℕ} (c : ℝ) (A B : Matrix (Fin N') (Fin m') ℝ) :
    crossPart (fun _ => c) A B = 0 := by
  simp [crossPart]

lemma crossPart_inp {N' m' : ℕ} (idx : Fin (N' * m' + N' * m'))
    (A B : Matrix (Fin N') (Fin m') ℝ) :
    crossPart (fun x => x idx) A B = 0 := by
  simp only [crossPart, packAB]
  cases finSumFinEquiv.symm idx with
  | inl p => simp
  | inr p =>
    have : (fun s : ℝ => s * B (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) =
        fun s : ℝ => s * B (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := rfl
    simp [deriv_const]

lemma crossPart_add {N' m' : ℕ} {f g : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (A B : Matrix (Fin N') (Fin m') ℝ) :
    crossPart (fun x => f x + g x) A B = crossPart f A B + crossPart g A B := by
  simp only [crossPart]
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => f (packAB (t • A) (s • B)) + g (packAB (t • A) (s • B))) 0 =
      deriv (fun s : ℝ => f (packAB (t • A) (s • B))) 0 +
      deriv (fun s : ℝ => g (packAB (t • A) (s • B))) 0 := fun t =>
    deriv_add (differentiableAt_slice_s hf A B t) (differentiableAt_slice_s hg A B t)
  simp_rw [h1]
  exact deriv_add (differentiableAt_deriv_s hf A B) (differentiableAt_deriv_s hg A B)

lemma crossPart_sub {N' m' : ℕ} {f g : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (A B : Matrix (Fin N') (Fin m') ℝ) :
    crossPart (fun x => f x - g x) A B = crossPart f A B - crossPart g A B := by
  simp only [crossPart]
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => f (packAB (t • A) (s • B)) - g (packAB (t • A) (s • B))) 0 =
      deriv (fun s : ℝ => f (packAB (t • A) (s • B))) 0 -
      deriv (fun s : ℝ => g (packAB (t • A) (s • B))) 0 := fun t =>
    deriv_sub (differentiableAt_slice_s hf A B t) (differentiableAt_slice_s hg A B t)
  simp_rw [h1]
  exact deriv_sub (differentiableAt_deriv_s hf A B) (differentiableAt_deriv_s hg A B)

lemma crossPart_smul {N' m' : ℕ} (c : ℝ) {f : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (A B : Matrix (Fin N') (Fin m') ℝ) :
    crossPart (fun x => c * f x) A B = c * crossPart f A B := by
  simp only [crossPart]
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => c * f (packAB (t • A) (s • B))) 0 =
      c * deriv (fun s : ℝ => f (packAB (t • A) (s • B))) 0 := fun t =>
    deriv_const_mul c (differentiableAt_slice_s hf A B t)
  simp_rw [h1]
  exact deriv_const_mul c (differentiableAt_deriv_s hf A B)

lemma crossPart_mul {N' m' : ℕ} {f g : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (A B : Matrix (Fin N') (Fin m') ℝ) :
    crossPart (fun x => f x * g x) A B =
      constPart g * crossPart f A B + constPart f * crossPart g A B +
      linA f A * linB g B + linA g A * linB f B := by
  simp only [crossPart, constPart, linA, linB]
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => f (packAB (t • A) (s • B)) * g (packAB (t • A) (s • B))) 0 =
      deriv (fun s : ℝ => f (packAB (t • A) (s • B))) 0 * g (packAB (t • A) 0) +
      f (packAB (t • A) 0) * deriv (fun s : ℝ => g (packAB (t • A) (s • B))) 0 := by
    intro t
    have hd := ((differentiableAt_slice_s hf A B t).hasDerivAt.mul
      (differentiableAt_slice_s hg A B t).hasDerivAt).deriv
    change deriv (fun s : ℝ => f (packAB (t • A) (s • B)) * g (packAB (t • A) (s • B))) 0 = _ at hd
    simpa [zero_smul] using hd
  simp_rw [h1]
  have hdf := differentiableAt_deriv_s hf A B
  have hdg := differentiableAt_deriv_s hg A B
  have hft := differentiableAt_slice_t hf A
  have hgt := differentiableAt_slice_t hg A
  have htot := ((hdf.hasDerivAt.mul hgt.hasDerivAt).add (hft.hasDerivAt.mul hdg.hasDerivAt)).deriv
  change deriv (fun t : ℝ =>
    deriv (fun s : ℝ => f (packAB (t • A) (s • B))) 0 * g (packAB (t • A) 0) +
    f (packAB (t • A) 0) * deriv (fun s : ℝ => g (packAB (t • A) (s • B))) 0) 0 = _ at htot
  rw [htot]
  simp only [zero_smul]
  ring

lemma crossPart_inv {N' m' : ℕ} {g : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hg : ContDiff ℝ 2 g) (hg0 : g (packAB (N' := N') (m' := m') 0 0) ≠ 0)
    (hg_all : ∀ x, g x ≠ 0) (A B : Matrix (Fin N') (Fin m') ℝ) :
    crossPart (fun x => (g x)⁻¹) A B =
      -(constPart g)⁻¹ ^ 2 * crossPart g A B +
      2 * (constPart g)⁻¹ ^ 3 * (linA g A * linB g B) := by
  simp only [crossPart, constPart, linA, linB]
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => (g (packAB (t • A) (s • B)))⁻¹) 0 =
      -(deriv (fun s : ℝ => g (packAB (t • A) (s • B))) 0) / (g (packAB (t • A) 0)) ^ 2 := by
    intro t
    have hd := (differentiableAt_slice_s hg A B t).hasDerivAt
    have hinv := (hd.inv (by simpa [zero_smul] using hg_all (packAB (t • A) 0))).deriv
    change deriv (fun s : ℝ => (g (packAB (t • A) (s • B)))⁻¹) 0 = _ at hinv
    simpa [zero_smul] using hinv
  simp_rw [h1]
  have hdg := differentiableAt_deriv_s hg A B
  have hgt := differentiableAt_slice_t hg A
  have hnum : HasDerivAt (fun t : ℝ => -(deriv (fun s : ℝ => g (packAB (t • A) (s • B))) 0))
      (-(deriv (fun t : ℝ => deriv (fun s : ℝ => g (packAB (t • A) (s • B))) 0) 0)) 0 :=
    hdg.hasDerivAt.neg
  have hden : HasDerivAt (fun t : ℝ => (g (packAB (t • A) 0)) ^ 2)
      (2 * g (packAB 0 0) * deriv (fun t : ℝ => g (packAB (t • A) 0)) 0) 0 := by
    have hpow := hgt.hasDerivAt.pow 2
    change HasDerivAt (fun t : ℝ => (g (packAB (t • A) 0)) ^ 2) _ 0 at hpow
    simpa [zero_smul, pow_one, mul_comm, mul_left_comm, mul_assoc] using hpow
  have hdiv := (hnum.div hden (by simpa [zero_smul] using pow_ne_zero 2 hg0)).deriv
  change deriv (fun t : ℝ => -(deriv (fun s : ℝ => g (packAB (t • A) (s • B))) 0) /
    (g (packAB (t • A) 0)) ^ 2) 0 = _ at hdiv
  rw [hdiv]
  simp only [zero_smul]
  field_simp [hg0]
  ring

lemma crossPart_div {N' m' : ℕ} {f g : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hg_all : ∀ x, g x ≠ 0)
    (A B : Matrix (Fin N') (Fin m') ℝ) :
    crossPart (fun x => f x / g x) A B =
      (constPart g)⁻¹ * crossPart f A B -
      (constPart f * (constPart g)⁻¹ ^ 2) * crossPart g A B +
      (linA f A - (constPart f / constPart g) * linA g A) * (-(constPart g)⁻¹ ^ 2 * linB g B) +
      (-(constPart g)⁻¹ ^ 2 * linA g A) * (linB f B - (constPart f / constPart g) * linB g B) := by
  have hg0 : g (packAB (N' := N') (m' := m') 0 0) ≠ 0 := hg_all _
  have hinv_cd : ContDiff ℝ 2 (fun x => (g x)⁻¹) := hg.inv hg_all
  have hdiv_eq : (fun x => f x / g x) = fun x => f x * (g x)⁻¹ := by
    funext x; exact div_eq_mul_inv _ _
  rw [hdiv_eq, crossPart_mul hf hinv_cd A B, crossPart_inv hg hg0 hg_all A B]
  -- Compute linA (g⁻¹) and linB (g⁻¹)
  have hlinA_inv : linA (fun x => (g x)⁻¹) A = -(constPart g)⁻¹ ^ 2 * linA g A := by
    simp only [linA, constPart]
    have hd := (differentiableAt_slice_t hg A).hasDerivAt.inv (by simpa [zero_smul] using hg0)
    have hderiv : deriv (fun t : ℝ => (g (packAB (t • A) 0))⁻¹) 0 =
        -deriv (fun t : ℝ => g (packAB (t • A) 0)) 0 / g (packAB ((0 : ℝ) • A) 0) ^ 2 :=
      hd.deriv
    rw [hderiv]
    simp only [zero_smul]
    field_simp [hg0]
  have hlinB_inv : linB (fun x => (g x)⁻¹) B = -(constPart g)⁻¹ ^ 2 * linB g B := by
    simp only [linB, constPart]
    have hd : DifferentiableAt ℝ (fun s : ℝ => g (packAB 0 (s • B))) 0 := by
      simpa [zero_smul] using differentiableAt_slice_s hg A B 0
    have hinv := hd.hasDerivAt.inv (by simpa [zero_smul] using hg0)
    have hderiv : deriv (fun s : ℝ => (g (packAB 0 (s • B)))⁻¹) 0 =
        -deriv (fun s : ℝ => g (packAB 0 (s • B))) 0 / g (packAB 0 ((0 : ℝ) • B)) ^ 2 :=
      hinv.deriv
    rw [hderiv]
    simp only [zero_smul]
    field_simp [hg0]
  rw [hlinA_inv, hlinB_inv]
  simp only [constPart]
  field_simp [hg0]
  ring

lemma crossPart_exp {N' m' : ℕ} {f : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (A B : Matrix (Fin N') (Fin m') ℝ) :
    crossPart (fun x => Real.exp (f x)) A B =
      Real.exp (constPart f) * crossPart f A B +
      Real.exp (constPart f) * (linA f A * linB f B) := by
  simp only [crossPart, constPart, linA, linB]
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => Real.exp (f (packAB (t • A) (s • B)))) 0 =
      Real.exp (f (packAB (t • A) 0)) * deriv (fun s : ℝ => f (packAB (t • A) (s • B))) 0 := by
    intro t
    have hd := (differentiableAt_slice_s hf A B t).hasDerivAt.exp
    simpa [zero_smul] using hd.deriv
  simp_rw [h1]
  have hft := (differentiableAt_slice_t hf A).hasDerivAt.exp
  have hdf := (differentiableAt_deriv_s hf A B).hasDerivAt
  have htot := (hft.mul hdf).deriv
  change deriv (fun t : ℝ => Real.exp (f (packAB (t • A) 0)) *
    deriv (fun s : ℝ => f (packAB (t • A) (s • B))) 0) 0 = _ at htot
  rw [htot]
  simp only [zero_smul]
  ring

lemma crossPart_log {N' m' : ℕ} {f : (Fin (N' * m' + N' * m') → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hf_pos : ∀ x, 0 < f x) (A B : Matrix (Fin N') (Fin m') ℝ) :
    crossPart (fun x => Real.log (f x)) A B =
      (constPart f)⁻¹ * crossPart f A B -
      (constPart f)⁻¹ ^ 2 * (linA f A * linB f B) := by
  have hf0 : f (packAB (N' := N') (m' := m') 0 0) ≠ 0 := (hf_pos _).ne'
  simp only [crossPart, constPart, linA, linB]
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => Real.log (f (packAB (t • A) (s • B)))) 0 =
      deriv (fun s : ℝ => f (packAB (t • A) (s • B))) 0 / f (packAB (t • A) 0) := by
    intro t
    have hd := (differentiableAt_slice_s hf A B t).hasDerivAt.log
      (by simpa [zero_smul] using (hf_pos (packAB (t • A) 0)).ne')
    simpa [zero_smul] using hd.deriv
  simp_rw [h1]
  have hft := (differentiableAt_slice_t hf A).hasDerivAt
  have hdf := (differentiableAt_deriv_s hf A B).hasDerivAt
  have htot := (hdf.div hft (by simpa [zero_smul] using hf0)).deriv
  change deriv (fun t : ℝ => deriv (fun s : ℝ => f (packAB (t • A) (s • B))) 0 /
    f (packAB (t • A) 0)) 0 = _ at htot
  rw [htot]
  simp only [zero_smul]
  field_simp [hf0]

/-- `crossPart` of `(A, B) ↦ (A * Bᵀ) i j` is `(A * Bᵀ) i j`. -/
lemma crossPart_matMulT {N' m' : ℕ} (i j : Fin N') (A B : Matrix (Fin N') (Fin m') ℝ) :
    crossPart (fun x => ∑ q : Fin m',
      x (finSumFinEquiv (.inl (finProdFinEquiv (i, q)))) *
      x (finSumFinEquiv (.inr (finProdFinEquiv (j, q))))) A B = (A * Bᵀ) i j := by
  simp only [crossPart, packAB, Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hinner : ∀ t : ℝ,
      (fun s : ℝ => ∑ q : Fin m', (t * A i q) * (s * B j q)) =
      fun s : ℝ => s * (t * ∑ q : Fin m', A i q * B j q) := by
    intro t; funext s
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hinner]
  have hd1 : ∀ t : ℝ, deriv (fun s : ℝ => s * (t * ∑ q : Fin m', A i q * B j q)) 0 =
      t * ∑ q : Fin m', A i q * B j q := fun t => by
    simp
  simp_rw [hd1]
  simp

/-! ## Gate-by-Gate Rank-1 Span Bound -/

/-- Every gate prefix of a `DefinedEverywhere` `ExpLogCircuit` is `ContDiff ℝ 2`. -/
lemma contDiff_evalPrefix {nOut nIn : ℕ} (C : ExpLogCircuit nOut nIn)
    (hdef : C.DefinedEverywhere) :
    ∀ (m : ℕ) (hm : m ≤ C.size) (j : Fin m),
      ContDiff ℝ 2 (fun x => C.evalPrefix x m hm j) := by
  intro m
  induction m with
  | zero => intro _ j; exact Fin.elim0 j
  | succ m ih =>
    intro hm j
    have hOp : ∀ (op : Operand nIn m),
        ContDiff ℝ 2 (fun x => ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) op) := by
      intro op
      cases op with
      | inp i => exact contDiff_apply ℝ (fun _ => ℝ) i
      | const c => exact contDiff_const
      | wire w => exact ih (Nat.le_of_succ_le hm) w
    by_cases hlt : j.1 < m
    · simp only [ExpLogCircuit.evalPrefix, hlt, ↓reduceDIte]
      exact ih (Nat.le_of_succ_le hm) ⟨j.1, hlt⟩
    · simp only [ExpLogCircuit.evalPrefix, hlt, ↓reduceDIte]
      cases hcg : C.gates ⟨m, hm⟩ with
      | add u v => exact (hOp u).add (hOp v)
      | sub u v => exact (hOp u).sub (hOp v)
      | mul u v => exact (hOp u).mul (hOp v)
      | div u v =>
        refine (hOp u).div (hOp v) fun x => ?_
        have hx := hdef x ⟨m, hm⟩
        simpa [hcg] using hx
      | exp u => exact (hOp u).exp
      | log u =>
        refine (hOp u).log fun x => ?_
        have hx := hdef x ⟨m, hm⟩
        have hpos : (0 : ℝ) < ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) u := by
          simpa [hcg] using hx
        exact hpos.ne'

/-- Main theorem of Step 4: for any `DefinedEverywhere` `ExpLogCircuit` on `ℝ^{2N'm'}` of size `s`,
there exist `2 * s` rank-1 bilinear forms `(L l, M l)` whose `ℝ`-span contains `crossPart` of
every gate output (and every operand) of `C`. -/
theorem circuit_crossPart_span {nOut N' m' : ℕ}
    (C : ExpLogCircuit nOut (N' * m' + N' * m')) (hdef : C.DefinedEverywhere) :
    ∃ (L M : Fin (2 * C.size) → Matrix (Fin N') (Fin m') ℝ),
      ∀ (k : Fin C.size),
        ∃ c : Fin (2 * C.size) → ℝ, ∀ A B,
          crossPart (fun x => C.evalPrefix x C.size le_rfl k) A B =
            ∑ l : Fin (2 * C.size), c l *
              (∑ p : Fin N', ∑ q : Fin m', L l p q * A p q) *
              (∑ p : Fin N', ∑ q : Fin m', M l p q * B p q) := by
  -- Prove by induction on m ≤ C.size
  suffices h : ∀ (m : ℕ) (hm : m ≤ C.size),
      ∃ (L M : Fin (2 * m) → Matrix (Fin N') (Fin m') ℝ),
        ∀ (k : Fin m),
          ∃ c : Fin (2 * m) → ℝ, ∀ A B,
            crossPart (fun x => C.evalPrefix x m hm k) A B =
              ∑ l : Fin (2 * m), c l *
                (∑ p : Fin N', ∑ q : Fin m', L l p q * A p q) *
                (∑ p : Fin N', ∑ q : Fin m', M l p q * B p q) from h C.size le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, Fin.elim0, fun k => Fin.elim0 k⟩
  | succ m ih =>
    intro hm
    rcases ih (Nat.le_of_succ_le hm) with ⟨Lprev, Mprev, hprev⟩
    -- Helper: lift a pair (L_new1, M_new1), (L_new2, M_new2) onto (Lprev, Mprev)
    have hOp_cd : ∀ (op : Operand (N' * m' + N' * m') m),
        ContDiff ℝ 2 (fun x => ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) op) := by
      intro op
      cases op with
      | inp i => exact contDiff_apply ℝ (fun _ => ℝ) i
      | const c => exact contDiff_const
      | wire w => exact contDiff_evalPrefix C hdef m (Nat.le_of_succ_le hm) w
    have hOp_span : ∀ (op : Operand (N' * m' + N' * m') m),
        ∃ c : Fin (2 * m) → ℝ, ∀ A B,
          crossPart (fun x => ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) op) A B =
            ∑ l : Fin (2 * m), c l *
              (∑ p : Fin N', ∑ q : Fin m', Lprev l p q * A p q) *
              (∑ p : Fin N', ∑ q : Fin m', Mprev l p q * B p q) := by
      intro op
      cases op with
      | inp i => exact ⟨0, fun A B => by simp [ArithCircuit.evalOp, crossPart_inp]⟩
      | const d => exact ⟨0, fun A B => by simp [ArithCircuit.evalOp, crossPart_const]⟩
      | wire w => exact hprev w
    -- Helper to append 2 new rank-1 forms (LA1, M1), (LA2, M2) to (Lprev, Mprev)
    have append2 : ∀ (LA1 M1 LA2 M2 : Matrix (Fin N') (Fin m') ℝ)
        (cprev : Fin (2 * m) → ℝ) (a1 a2 : ℝ),
        (∀ A B, crossPart (fun x => C.evalPrefix x (m + 1) hm ⟨m, Nat.lt_succ_self m⟩) A B =
          (∑ l : Fin (2 * m), cprev l *
            (∑ p : Fin N', ∑ q : Fin m', Lprev l p q * A p q) *
            (∑ p : Fin N', ∑ q : Fin m', Mprev l p q * B p q)) +
          a1 * (∑ p : Fin N', ∑ q : Fin m', LA1 p q * A p q) *
               (∑ p : Fin N', ∑ q : Fin m', M1 p q * B p q) +
          a2 * (∑ p : Fin N', ∑ q : Fin m', LA2 p q * A p q) *
               (∑ p : Fin N', ∑ q : Fin m', M2 p q * B p q)) →
        ∃ (L M : Fin (2 * (m + 1)) → Matrix (Fin N') (Fin m') ℝ),
          ∀ (k : Fin (m + 1)),
            ∃ c : Fin (2 * (m + 1)) → ℝ, ∀ A B,
              crossPart (fun x => C.evalPrefix x (m + 1) hm k) A B =
                ∑ l : Fin (2 * (m + 1)), c l *
                  (∑ p : Fin N', ∑ q : Fin m', L l p q * A p q) *
                  (∑ p : Fin N', ∑ q : Fin m', M l p q * B p q) := by
      intro LA1 M1 LA2 M2 cprev a1 a2 hlast
      let L : Fin (2 * (m + 1)) → Matrix (Fin N') (Fin m') ℝ := fun l =>
        if h1 : l.1 < 2 * m then Lprev ⟨l.1, h1⟩
        else if l.1 = 2 * m then LA1 else LA2
      let M : Fin (2 * (m + 1)) → Matrix (Fin N') (Fin m') ℝ := fun l =>
        if h1 : l.1 < 2 * m then Mprev ⟨l.1, h1⟩
        else if l.1 = 2 * m then M1 else M2
      refine ⟨L, M, fun k => ?_⟩
      by_cases hk : k.1 < m
      · rcases hprev ⟨k.1, hk⟩ with ⟨ck, hck⟩
        let ck' : Fin (2 * (m + 1)) → ℝ := fun l =>
          if h1 : l.1 < 2 * m then ck ⟨l.1, h1⟩ else 0
        refine ⟨ck', fun A B => ?_⟩
        have heq : (fun x => C.evalPrefix x (m + 1) hm k) =
            fun x => C.evalPrefix x m (Nat.le_of_succ_le hm) ⟨k.1, hk⟩ := by
          funext x; simp [ExpLogCircuit.evalPrefix, hk]
        rw [heq, hck A B]
        have hsplit : ∀ f : Fin (2 * (m + 1)) → ℝ,
            ∑ l : Fin (2 * (m + 1)), f l =
              (∑ l : Fin (2 * m), f ⟨l.1, by omega⟩) +
              f ⟨2 * m, by omega⟩ + f ⟨2 * m + 1, by omega⟩ := by
          intro f
          have heq2 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
          let e : Fin ((2 * m + 1) + 1) ≃ Fin (2 * (m + 1)) := finCongr heq2.symm
          rw [← e.sum_comp, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          rfl
        rw [hsplit]
        simp [ck', L, M]
      · have hkeq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
        subst hkeq
        let cm : Fin (2 * (m + 1)) → ℝ := fun l =>
          if h1 : l.1 < 2 * m then cprev ⟨l.1, h1⟩
          else if l.1 = 2 * m then a1 else a2
        refine ⟨cm, fun A B => ?_⟩
        rw [hlast A B]
        have hsplit : ∀ f : Fin (2 * (m + 1)) → ℝ,
            ∑ l : Fin (2 * (m + 1)), f l =
              (∑ l : Fin (2 * m), f ⟨l.1, by omega⟩) +
              f ⟨2 * m, by omega⟩ + f ⟨2 * m + 1, by omega⟩ := by
          intro f
          have heq2 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
          let e : Fin ((2 * m + 1) + 1) ≃ Fin (2 * (m + 1)) := finCongr heq2.symm
          rw [← e.sum_comp, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          rfl
        rw [hsplit]
        simp [cm, L, M]
    -- Dispatch on gate type at m
    cases hcg : C.gates ⟨m, hm⟩ with
    | add u v =>
      rcases hOp_span u with ⟨cu, hcu⟩
      rcases hOp_span v with ⟨cv, hcv⟩
      refine append2 0 0 0 0 (cu + cv) 0 0 fun A B => ?_
      have heq : (fun x => C.evalPrefix x (m + 1) hm ⟨m, Nat.lt_succ_self m⟩) =
          fun x => ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) u +
                   ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) v := by
        funext x; simp [ExpLogCircuit.evalPrefix, hcg]
      rw [heq, crossPart_add (hOp_cd u) (hOp_cd v) A B, hcu A B, hcv A B]
      simp [add_mul, Finset.sum_add_distrib]
    | sub u v =>
      rcases hOp_span u with ⟨cu, hcu⟩
      rcases hOp_span v with ⟨cv, hcv⟩
      refine append2 0 0 0 0 (cu - cv) 0 0 fun A B => ?_
      have heq : (fun x => C.evalPrefix x (m + 1) hm ⟨m, Nat.lt_succ_self m⟩) =
          fun x => ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) u -
                   ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) v := by
        funext x; simp [ExpLogCircuit.evalPrefix, hcg]
      rw [heq, crossPart_sub (hOp_cd u) (hOp_cd v) A B, hcu A B, hcv A B]
      simp [sub_mul, Finset.sum_sub_distrib]
    | mul u v =>
      rcases hOp_span u with ⟨cu, hcu⟩
      rcases hOp_span v with ⟨cv, hcv⟩
      let fu := fun x => ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) u
      let fv := fun x => ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) v
      rcases linA_eq_sum (hOp_cd u) with ⟨Lu, hLu⟩
      rcases linB_eq_sum (hOp_cd v) with ⟨Mv, hMv⟩
      rcases linA_eq_sum (hOp_cd v) with ⟨Lv, hLv⟩
      rcases linB_eq_sum (hOp_cd u) with ⟨Mu, hMu⟩
      refine append2 Lu Mv Lv Mu (fun l => constPart fv * cu l + constPart fu * cv l) 1 1 fun A B => ?_
      have heq : (fun x => C.evalPrefix x (m + 1) hm ⟨m, Nat.lt_succ_self m⟩) =
          fun x => fu x * fv x := by
        funext x; simp [ExpLogCircuit.evalPrefix, hcg, fu, fv]
      rw [heq, crossPart_mul (hOp_cd u) (hOp_cd v) A B, hcu A B, hcv A B,
        hLu A, hMv B, hLv A, hMu B]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, one_mul, one_mul]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun l _ => by ring
    | div u v =>
      rcases hOp_span u with ⟨cu, hcu⟩
      rcases hOp_span v with ⟨cv, hcv⟩
      let fu := fun x => ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) u
      let fv := fun x => ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) v
      have hv_ne : ∀ x, fv x ≠ 0 := fun x => by
        have hx := hdef x ⟨m, hm⟩; simpa [hcg, fv] using hx
      rcases linA_eq_sum (hOp_cd u) with ⟨Lu, hLu⟩
      rcases linB_eq_sum (hOp_cd v) with ⟨Mv, hMv⟩
      rcases linA_eq_sum (hOp_cd v) with ⟨Lv, hLv⟩
      rcases linB_eq_sum (hOp_cd u) with ⟨Mu, hMu⟩
      let LA1 : Matrix (Fin N') (Fin m') ℝ := Lu - (constPart fu / constPart fv) • Lv
      let M1 : Matrix (Fin N') (Fin m') ℝ := (-(constPart fv)⁻¹ ^ 2) • Mv
      let LA2 : Matrix (Fin N') (Fin m') ℝ := (-(constPart fv)⁻¹ ^ 2) • Lv
      let M2 : Matrix (Fin N') (Fin m') ℝ := Mu - (constPart fu / constPart fv) • Mv
      refine append2 LA1 M1 LA2 M2
        (fun l => (constPart fv)⁻¹ * cu l - (constPart fu * (constPart fv)⁻¹ ^ 2) * cv l) 1 1
        fun A B => ?_
      have heq : (fun x => C.evalPrefix x (m + 1) hm ⟨m, Nat.lt_succ_self m⟩) =
          fun x => fu x / fv x := by
        funext x; simp [ExpLogCircuit.evalPrefix, hcg, fu, fv]
      rw [heq, crossPart_div (hOp_cd u) (hOp_cd v) hv_ne A B, hcu A B, hcv A B,
        hLu A, hMv B, hLv A, hMu B]
      have hL1 : ∑ p : Fin N', ∑ q : Fin m', LA1 p q * A p q =
          (∑ p, ∑ q, Lu p q * A p q) - (constPart fu / constPart fv) * (∑ p, ∑ q, Lv p q * A p q) := by
        simp [LA1, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      have hM1 : ∑ p : Fin N', ∑ q : Fin m', M1 p q * B p q =
          -(constPart fv)⁻¹ ^ 2 * (∑ p, ∑ q, Mv p q * B p q) := by
        simp [M1, Finset.mul_sum, mul_assoc]
      have hL2 : ∑ p : Fin N', ∑ q : Fin m', LA2 p q * A p q =
          -(constPart fv)⁻¹ ^ 2 * (∑ p, ∑ q, Lv p q * A p q) := by
        simp [LA2, Finset.mul_sum, mul_assoc]
      have hM2 : ∑ p : Fin N', ∑ q : Fin m', M2 p q * B p q =
          (∑ p, ∑ q, Mu p q * B p q) - (constPart fu / constPart fv) * (∑ p, ∑ q, Mv p q * B p q) := by
        simp [M2, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      rw [hL1, hM1, hL2, hM2]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, one_mul, one_mul]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun l _ => by ring
    | exp u =>
      rcases hOp_span u with ⟨cu, hcu⟩
      let fu := fun x => ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) u
      rcases linA_eq_sum (hOp_cd u) with ⟨Lu, hLu⟩
      rcases linB_eq_sum (hOp_cd u) with ⟨Mu, hMu⟩
      refine append2 Lu Mu 0 0 (fun l => Real.exp (constPart fu) * cu l)
        (Real.exp (constPart fu)) 0 fun A B => ?_
      have heq : (fun x => C.evalPrefix x (m + 1) hm ⟨m, Nat.lt_succ_self m⟩) =
          fun x => Real.exp (fu x) := by
        funext x; simp [ExpLogCircuit.evalPrefix, hcg, fu]
      rw [heq, crossPart_exp (hOp_cd u) A B, hcu A B, hLu A, hMu B]
      rw [Finset.mul_sum, zero_mul, zero_mul, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => by ring
      · ring
    | log u =>
      rcases hOp_span u with ⟨cu, hcu⟩
      let fu := fun x => ArithCircuit.evalOp x (C.evalPrefix x m (Nat.le_of_succ_le hm)) u
      have hu_pos : ∀ x, 0 < fu x := fun x => by
        have hx := hdef x ⟨m, hm⟩; simpa [hcg, fu] using hx
      rcases linA_eq_sum (hOp_cd u) with ⟨Lu, hLu⟩
      rcases linB_eq_sum (hOp_cd u) with ⟨Mu, hMu⟩
      refine append2 Lu Mu 0 0 (fun l => (constPart fu)⁻¹ * cu l)
        (-(constPart fu)⁻¹ ^ 2) 0 fun A B => ?_
      have heq : (fun x => C.evalPrefix x (m + 1) hm ⟨m, Nat.lt_succ_self m⟩) =
          fun x => Real.log (fu x) := by
        funext x; simp [ExpLogCircuit.evalPrefix, hcg, fu]
      rw [heq, crossPart_log (hOp_cd u) hu_pos A B, hcu A B, hLu A, hMu B]
      rw [Finset.mul_sum, zero_mul, zero_mul, add_zero, sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => by ring
      · ring

/-- Corollary: if every `(A * Bᵀ) i j` is a linear combination of `1`, input coordinates, and
gate outputs of `C`, then `HasBilinearRank N' m' (2 * C.size)`. -/
theorem hasBilinearRank_of_gate_span {nOut N' m' : ℕ}
    (C : ExpLogCircuit nOut (N' * m' + N' * m')) (hdef : C.DefinedEverywhere)
    (hspan : ∀ (i j : Fin N'), ∃ (c0 : ℝ) (a : Fin (N' * m' + N' * m') → ℝ) (w : Fin C.size → ℝ),
      ∀ (A B : Matrix (Fin N') (Fin m') ℝ),
        (A * Bᵀ) i j = c0 +
          (∑ idx : Fin (N' * m' + N' * m'), a idx * packAB A B idx) +
          (∑ k : Fin C.size, w k * C.evalPrefix (packAB A B) C.size le_rfl k)) :
    HasBilinearRank N' m' (2 * C.size) := by
  rcases circuit_crossPart_span C hdef with ⟨L, M, hLM⟩
  choose ck hck using hLM
  choose c0 a w hw using hspan
  -- Transpose M l to get β l : Matrix (Fin m') (Fin N') ℝ
  refine ⟨L, fun l q s => M l s q, fun i j l => ∑ k : Fin C.size, w i j k * ck k l, ?_⟩
  intro A B' i j
  let B : Matrix (Fin N') (Fin m') ℝ := B'ᵀ
  have hB' : Bᵀ = B' := Matrix.transpose_transpose B'
  have hAB : (A * B') i j = (A * Bᵀ) i j := by rw [hB']
  rw [hAB]
  -- Compute crossPart of both sides of hw i j
  have hfun : (fun x : Fin (N' * m' + N' * m') → ℝ =>
      ∑ q : Fin m', x (finSumFinEquiv (.inl (finProdFinEquiv (i, q)))) *
                    x (finSumFinEquiv (.inr (finProdFinEquiv (j, q))))) =
      fun x => c0 i j + (∑ idx : Fin (N' * m' + N' * m'), a i j idx * x idx) +
        (∑ k : Fin C.size, w i j k * C.evalPrefix x C.size le_rfl k) := by
    funext x
    let Ax : Matrix (Fin N') (Fin m') ℝ := fun p q => x (finSumFinEquiv (.inl (finProdFinEquiv (p, q))))
    let Bx : Matrix (Fin N') (Fin m') ℝ := fun p q => x (finSumFinEquiv (.inr (finProdFinEquiv (p, q))))
    have hx : x = packAB Ax Bx := by
      ext idx
      simp only [packAB, Ax, Bx]
      cases h : finSumFinEquiv.symm idx with
      | inl p =>
        dsimp only
        rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply, ← h, finSumFinEquiv.apply_symm_apply]
      | inr p =>
        dsimp only
        rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply, ← h, finSumFinEquiv.apply_symm_apply]
    conv_rhs => rw [hx]
    rw [← hw i j Ax Bx]
    rfl
  have hcp := crossPart_matMulT i j A B
  rw [hfun] at hcp
  -- Compute crossPart of linear input sum (it is 0)
  have hlin_cd : ∀ (s : Finset (Fin (N' * m' + N' * m'))),
      ContDiff ℝ 2 (fun x : Fin (N' * m' + N' * m') → ℝ => ∑ idx ∈ s, a i j idx * x idx) := by
    intro s
    exact ContDiff.sum fun idx _ => contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) idx)
  have hlin_cp : ∀ (s : Finset (Fin (N' * m' + N' * m'))),
      crossPart (fun x => ∑ idx ∈ s, a i j idx * x idx) A B = 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [crossPart_const]
    | insert idx s hidx ih =>
      simp_rw [Finset.sum_insert hidx]
      rw [crossPart_add (contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) idx)) (hlin_cd s) A B,
          crossPart_smul (a i j idx) (contDiff_apply ℝ (fun _ => ℝ) idx) A B, crossPart_inp, mul_zero,
          zero_add, ih]
  -- Compute crossPart of ∑ k, w k * evalPrefix_k
  have hsum_cd : ∀ (s : Finset (Fin C.size)),
      ContDiff ℝ 2 (fun x => ∑ k ∈ s, w i j k * C.evalPrefix x C.size le_rfl k) := by
    intro s
    exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_evalPrefix C hdef C.size le_rfl k)
  have hsum_cp : ∀ (s : Finset (Fin C.size)),
      crossPart (fun x => ∑ k ∈ s, w i j k * C.evalPrefix x C.size le_rfl k) A B =
        ∑ k ∈ s, w i j k * crossPart (fun x => C.evalPrefix x C.size le_rfl k) A B := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [crossPart_const]
    | insert a_k s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [crossPart_add (contDiff_const.mul (contDiff_evalPrefix C hdef C.size le_rfl a_k))
            (hsum_cd s) A B,
          crossPart_smul (w i j a_k) (contDiff_evalPrefix C hdef C.size le_rfl a_k) A B, ih]
  rw [crossPart_add (contDiff_const.add (hlin_cd Finset.univ)) (hsum_cd Finset.univ) A B,
      crossPart_add contDiff_const (hlin_cd Finset.univ) A B,
      crossPart_const, hlin_cp Finset.univ, zero_add, zero_add, hsum_cp Finset.univ] at hcp
  rw [← hcp]
  simp_rw [hck]
  -- Swap sums over k and l, and identify B = B'ᵀ
  have hBsum : ∀ l, ∑ p : Fin N', ∑ q : Fin m', M l p q * B p q =
      ∑ q : Fin m', ∑ s : Fin N', M l s q * B' q s := by
    intro l
    rw [Finset.sum_comm]
    rfl
  simp_rw [hBsum]
  calc ∑ k : Fin C.size, w i j k * ∑ l : Fin (2 * C.size),
        ck k l * (∑ p : Fin N', ∑ q : Fin m', L l p q * A p q) *
          (∑ q : Fin m', ∑ s : Fin N', M l s q * B' q s)
      = ∑ k : Fin C.size, ∑ l : Fin (2 * C.size),
        w i j k * (ck k l * (∑ p : Fin N', ∑ q : Fin m', L l p q * A p q) *
          (∑ q : Fin m', ∑ s : Fin N', M l s q * B' q s)) := by
        refine Finset.sum_congr rfl fun k _ => Finset.mul_sum ..
    _ = ∑ l : Fin (2 * C.size), ∑ k : Fin C.size,
        w i j k * (ck k l * (∑ p : Fin N', ∑ q : Fin m', L l p q * A p q) *
          (∑ q : Fin m', ∑ s : Fin N', M l s q * B' q s)) := Finset.sum_comm
    _ = ∑ l : Fin (2 * C.size),
        (∑ k : Fin C.size, w i j k * ck k l) *
          (∑ p : Fin N', ∑ q : Fin m', L l p q * A p q) *
          (∑ q : Fin m', ∑ s : Fin N', M l s q * B' q s) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring

end SingleHeadAttentionLB
