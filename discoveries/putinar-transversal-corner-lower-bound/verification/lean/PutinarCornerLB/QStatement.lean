import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Statement

Lower half of Conjecture 2 of Baldi–Kočvara (arXiv:2612.07255v1, Sec. 2.4): at a transversal
intersection `z` of `g₁ = 0` and `g₂ = 0` with `gⱼ(z) > 0` for `j > 2`,
`sosdeg_g(g₁ g₂ + ε) ≥ c ε^{-1/4}` for all small `ε > 0`.

Generators are indexed by `Fin (m + 2)`: `g 0` is `g₁`, `g 1` is `g₂`, and `g j` for `j ≥ 2` are the
remaining generators. Degree convention: `p ∈ Q_d(g)` iff `p = σ₀ + ∑ σᵢ gᵢ` with `σᵢ` sums of squares,
`deg σ₀ ≤ d` and `deg (σᵢ gᵢ) ≤ d` (total degree), exactly the convention defining `sosdeg_g`.
-/

namespace PutinarCornerLB

open MvPolynomial

/-- `p` is a finite sum of squares of real polynomials. -/
def IsSOS {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (k : ℕ) (q : Fin k → MvPolynomial (Fin n) ℝ), p = ∑ i, q i ^ 2

/-- Membership in the truncated quadratic module `Q_d(g)`. -/
def InTruncQM {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) (d : ℕ)
    (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (σ₀ : MvPolynomial (Fin n) ℝ) (σ : Fin m → MvPolynomial (Fin n) ℝ),
    IsSOS σ₀ ∧ (∀ i, IsSOS (σ i)) ∧ σ₀.totalDegree ≤ d ∧
    (∀ i, (σ i * g i).totalDegree ≤ d) ∧ p = σ₀ + ∑ i, σ i * g i

/-- The quadratic module `Q(g)` is Archimedean: `N - ∑ xᵢ² ∈ Q(g)` for some `N`. -/
def IsArchimedeanQM {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (N : ℝ) (d : ℕ), InTruncQM g d (C N - ∑ i, X i ^ 2)

/-- Gradient of `p` at `z`. -/
noncomputable def grad {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => eval z (pderiv i p)

/-- `g₁, g₂` meet transversally at `z` and every other generator is positive at `z`. -/
structure TransversalCorner {n m : ℕ} (g : Fin (m + 2) → MvPolynomial (Fin n) ℝ)
    (z : Fin n → ℝ) : Prop where
  zero₁ : eval z (g 0) = 0
  zero₂ : eval z (g 1) = 0
  indep : LinearIndependent ℝ ![grad (g 0) z, grad (g 1) z]
  pos : ∀ j : Fin (m + 2), 2 ≤ j.val → 0 < eval z (g j)

/-- The degree lower bound `sosdeg_g(g₁ g₂ + ε) ≥ c ε^{-1/4}` for `ε ∈ (0, ε₀)`. -/
def SosdegLowerBound {n m : ℕ} (g : Fin (m + 2) → MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ d : ℕ,
    InTruncQM g d (g 0 * g 1 + C ε) → c * ε ^ (-(1 / 4 : ℝ)) ≤ (d : ℝ)

/-- The conjectured statement in full scope: every `n ≥ 2`, every finite tuple with
Archimedean `Q(g)`, every transversal corner `z` with `gⱼ(z) > 0` for `j > 2`. -/
def BranchA : Prop :=
  ∀ (n m : ℕ) (g : Fin (m + 2) → MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ),
    2 ≤ n → IsArchimedeanQM g → TransversalCorner g z → SosdegLowerBound g

/-- Strengthening without the Archimedean hypothesis (the argument is local at `z`). -/
def LocalBranchA : Prop :=
  ∀ (n m : ℕ) (g : Fin (m + 2) → MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ),
    TransversalCorner g z → SosdegLowerBound g

end PutinarCornerLB
