import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic

namespace SingleHeadAttentionLB

/-!
# Definitions for Single-Head Rectangular Softmax Attention Circuit Lower Bound

This file defines:
1. Straight-line arithmetic circuits over `{+, -, *}` with arbitrary real constants (`ArithCircuit`),
   counting every operation once.
2. The rectangular matrix multiplication exponent `omegaR a` for `N × ⌈N^a⌉` by `⌈N^a⌉ × N`.
3. Straight-line real circuits over `{+, -, *, /, exp, ln}` with arbitrary real constants
   (`ExpLogCircuit`), defined on all real inputs (`DefinedEverywhere`), counting every operation once.
4. Exact single-head softmax attention `X + softmax_row((XQ)(XK)ᵀ)(XV)`.
5. Real bilinear rank `HasBilinearRank` / `bilinearRank` of rectangular matrix multiplication.
-/

/-- An operand for gate `k` in a straight-line circuit with `nIn` real inputs:
either an input variable, an arbitrary real constant, or a previously computed gate `< k`. -/
inductive Operand (nIn k : ℕ) where
  | inp (i : Fin nIn)
  | const (c : ℝ)
  | wire (j : Fin k)

/-- An arithmetic gate over `{+, -, *}` at index `k`. -/
inductive ArithGate (nIn k : ℕ) where
  | add (u v : Operand nIn k)
  | sub (u v : Operand nIn k)
  | mul (u v : Operand nIn k)

/-- A nonuniform real straight-line arithmetic circuit over `{+, -, *}` with arbitrary real
constants, `nIn` inputs, `nOut` outputs, and `size` gates (counting every operation once). -/
structure ArithCircuit (nOut nIn : ℕ) where
  size : ℕ
  gates : (k : Fin size) → ArithGate nIn k.1
  outputs : Fin nOut → Operand nIn size

namespace ArithCircuit

/-- Evaluate an operand given input `x` and values of previous gates `vals`. -/
def evalOp {nIn k : ℕ} (x : Fin nIn → ℝ) (vals : Fin k → ℝ) : Operand nIn k → ℝ
  | .inp i => x i
  | .const c => c
  | .wire j => vals j

/-- Evaluate gate values up to prefix `m ≤ C.size`. -/
def evalPrefix {nOut nIn : ℕ} (C : ArithCircuit nOut nIn) (x : Fin nIn → ℝ) :
    (m : ℕ) → m ≤ C.size → Fin m → ℝ
  | 0, _, j => Fin.elim0 j
  | m + 1, hm, j =>
      let prev := C.evalPrefix x m (Nat.le_of_succ_le hm)
      if h : j.1 < m then
        prev ⟨j.1, h⟩
      else
        match C.gates ⟨m, hm⟩ with
        | .add u v => evalOp x prev u + evalOp x prev v
        | .sub u v => evalOp x prev u - evalOp x prev v
        | .mul u v => evalOp x prev u * evalOp x prev v

/-- Evaluate the outputs of an arithmetic circuit on input `x`. -/
def eval {nOut nIn : ℕ} (C : ArithCircuit nOut nIn) (x : Fin nIn → ℝ) : Fin nOut → ℝ :=
  fun o => evalOp x (C.evalPrefix x C.size le_rfl) (C.outputs o)

end ArithCircuit

/-- Flatten a pair of matrices `(A : N × m, B : m × N)` into `Fin (N * m + m * N) → ℝ`. -/
def packMatMul {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) (B : Matrix (Fin m) (Fin N) ℝ) :
    Fin (N * m + m * N) → ℝ :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | .inl p => let q := finProdFinEquiv.symm p; A q.1 q.2
    | .inr p => let q := finProdFinEquiv.symm p; B q.1 q.2

/-- An arithmetic circuit computes `N × m` by `m × N` real matrix multiplication. -/
def MatMulComputes (N m : ℕ) (C : ArithCircuit (N * N) (N * m + m * N)) : Prop :=
  ∀ (A : Matrix (Fin N) (Fin m) ℝ) (B : Matrix (Fin m) (Fin N) ℝ) (i j : Fin N),
    C.eval (packMatMul A B) (finProdFinEquiv (i, j)) = (A * B) i j

/-- Width `m = ⌈N^a⌉`. -/
noncomputable def mOf (a : ℝ) (N : ℕ) : ℕ := Nat.ceil ((N : ℝ) ^ a)

/-- The rectangular matrix multiplication exponent `ω_ℝ(1, a, 1)`: the infimum of `β` for which
arbitrary real `N × ⌈N^a⌉` by `⌈N^a⌉ × N` matrix products have size `O(N^β)` arithmetic circuits
over `{+, -, *}` with real constants. -/
noncomputable def omegaR (a : ℝ) : ℝ :=
  sInf { β : ℝ | ∃ c > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
    ∃ C : ArithCircuit (N * N) (N * mOf a N + mOf a N * N),
      MatMulComputes N (mOf a N) C ∧ (C.size : ℝ) ≤ c * (N : ℝ) ^ β }

/-- A gate over `{+, -, *, /, exp, ln}` at index `k`. -/
inductive ExpLogGate (nIn k : ℕ) where
  | add (u v : Operand nIn k)
  | sub (u v : Operand nIn k)
  | mul (u v : Operand nIn k)
  | div (u v : Operand nIn k)
  | exp (u : Operand nIn k)
  | log (u : Operand nIn k)

/-- A nonuniform real straight-line circuit over `{+, -, *, /, exp, ln}` with arbitrary real
constants, `nIn` inputs, `nOut` outputs, and `size` gates (counting every operation once). -/
structure ExpLogCircuit (nOut nIn : ℕ) where
  size : ℕ
  gates : (k : Fin size) → ExpLogGate nIn k.1
  outputs : Fin nOut → Operand nIn size

namespace ExpLogCircuit

/-- Evaluate gate values up to prefix `m ≤ C.size`. -/
noncomputable def evalPrefix {nOut nIn : ℕ} (C : ExpLogCircuit nOut nIn) (x : Fin nIn → ℝ) :
    (m : ℕ) → m ≤ C.size → Fin m → ℝ
  | 0, _, j => Fin.elim0 j
  | m + 1, hm, j =>
      let prev := C.evalPrefix x m (Nat.le_of_succ_le hm)
      if h : j.1 < m then
        prev ⟨j.1, h⟩
      else
        match C.gates ⟨m, hm⟩ with
        | .add u v => ArithCircuit.evalOp x prev u + ArithCircuit.evalOp x prev v
        | .sub u v => ArithCircuit.evalOp x prev u - ArithCircuit.evalOp x prev v
        | .mul u v => ArithCircuit.evalOp x prev u * ArithCircuit.evalOp x prev v
        | .div u v => ArithCircuit.evalOp x prev u / ArithCircuit.evalOp x prev v
        | .exp u => Real.exp (ArithCircuit.evalOp x prev u)
        | .log u => Real.log (ArithCircuit.evalOp x prev u)

/-- Evaluate the outputs of an exp/log circuit on input `x`. -/
noncomputable def eval {nOut nIn : ℕ} (C : ExpLogCircuit nOut nIn) (x : Fin nIn → ℝ) :
    Fin nOut → ℝ :=
  fun o => ArithCircuit.evalOp x (C.evalPrefix x C.size le_rfl) (C.outputs o)

/-- `C` is defined on all real inputs: at every input `x`, every division denominator is nonzero
and every logarithm argument is strictly positive. -/
def DefinedEverywhere {nOut nIn : ℕ} (C : ExpLogCircuit nOut nIn) : Prop :=
  ∀ (x : Fin nIn → ℝ) (k : Fin C.size),
    let prev := C.evalPrefix x k.1 (Nat.le_of_lt k.2)
    match C.gates k with
    | .div _ v => ArithCircuit.evalOp x prev v ≠ 0
    | .log u => 0 < ArithCircuit.evalOp x prev u
    | _ => True

end ExpLogCircuit

/-- Row-wise softmax of an `N × N` real matrix. -/
noncomputable def softmaxRow {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => Real.exp (M i j) / ∑ r : Fin N, Real.exp (M i r)

/-- Exact single-head softmax attention with residual connection:
`X + softmax_row((XQ)(XK)ᵀ)(XV)`. -/
noncomputable def singleHeadAttention {N m : ℕ}
    (X : Matrix (Fin N) (Fin m) ℝ)
    (Q K V : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin N) (Fin m) ℝ :=
  X + softmaxRow ((X * Q) * (X * K).transpose) * (X * V)

/-- Flatten `(X, Q, K, V) ∈ ℝ^(N×m) × (ℝ^(m×m))^3` into `Fin (N*m + (m*m + (m*m + m*m))) → ℝ`. -/
def packAttention {N m : ℕ}
    (X : Matrix (Fin N) (Fin m) ℝ)
    (Q K V : Matrix (Fin m) (Fin m) ℝ) : Fin (N * m + (m * m + (m * m + m * m))) → ℝ :=
  fun idx =>
    match finSumFinEquiv.symm idx with
    | .inl p => let q := finProdFinEquiv.symm p; X q.1 q.2
    | .inr idx1 =>
      match finSumFinEquiv.symm idx1 with
      | .inl p => let q := finProdFinEquiv.symm p; Q q.1 q.2
      | .inr idx2 =>
        match finSumFinEquiv.symm idx2 with
        | .inl p => let q := finProdFinEquiv.symm p; K q.1 q.2
        | .inr p => let q := finProdFinEquiv.symm p; V q.1 q.2

/-- An `ExpLogCircuit` computes exact single-head attention `X + softmax_row((XQ)(XK)ᵀ)(XV)`. -/
def AttentionComputes (N m : ℕ)
    (C : ExpLogCircuit (N * m) (N * m + (m * m + (m * m + m * m)))) : Prop :=
  ∀ (X : Matrix (Fin N) (Fin m) ℝ) (Q K V : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin N) (j : Fin m),
    C.eval (packAttention X Q K V) (finProdFinEquiv (i, j)) =
      singleHeadAttention X Q K V i j

/-- `HasBilinearRank N m r` means `N × m` by `m × N` real matrix multiplication has a
real bilinear decomposition of rank `r`. -/
def HasBilinearRank (N m r : ℕ) : Prop :=
  ∃ (α : Fin r → Matrix (Fin N) (Fin m) ℝ)
    (β : Fin r → Matrix (Fin m) (Fin N) ℝ)
    (γ : Fin N → Fin N → Fin r → ℝ),
    ∀ (A : Matrix (Fin N) (Fin m) ℝ) (B : Matrix (Fin m) (Fin N) ℝ) (i j : Fin N),
      (A * B) i j =
        ∑ l : Fin r, γ i j l *
          (∑ p : Fin N, ∑ q : Fin m, α l p q * A p q) *
          (∑ q : Fin m, ∑ s : Fin N, β l q s * B q s)

end SingleHeadAttentionLB
