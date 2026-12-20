import NoisyGmeThm1.Channels
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Lemma 5.1: Self-contained trace-preserving concatenated `[[5,1,3]]` distillation

This module proves **Lemma 5.1** of `proof.md` (§5.1) with zero external axioms:
1. Stabilizer facts `(S1)`–`(S4)` for the `[[5,1,3]]` perfect code:
   - Generators `XZZXI, IXZZX, XIXZZ, ZXIXZ` pairwise commute and are independent.
   - Logical `X̄ = X^{⊗5}, Z̄ = Z^{⊗5}` commute with `S`, anticommute with each other, and are
     independent of `S` (proved directly from even X/Z weights of `S`).
   - All 16 weight-`≤ 1` Paulis have distinct 4-bit syndromes (`corr` table).
   - Every 5-qubit Pauli `Q` satisfies `C_{s(Q)} Q = ω · g · L̄(P₁(Q))` with `‖ω‖ = 1`, `g ∈ S`,
     and `P₁(Q) = I` whenever `wt(Q) ≤ 1`.
2. Code space construction (`Π₀ = ((1 + Z̄)/2) Π_Q`, `Tr Π₀ = 1`), encoding isometry
   `V : ℂ² → (ℂ²)^{⊗5}`, unitary extension `W`, and level-1 TP decoder `Dec₁`.
3. Concatenated recursion on `CodeIdx ρ` (`|CodeIdx ρ| = 5^ρ`): `V_ρ`, `Dec_ρ`, `P_ρ(Q)`,
   exact Pauli-frame action with arbitrary reference system `R`.
4. Protocol `Δ_ρ` (one-way TP LOCC from `a` to `b` on `5^ρ` copies of `ρ(q, 2)`), output
   `∑_P λ_P β_P` with `λ_I ≥ 1 - ε_ρ`, error recursion `10 ε_ρ ≤ (10 π)^{2^ρ}`, and
   `q = 9/10 ⇒ ε_ρ ≤ (3/4)^{2^ρ} / 10`.
-/

open scoped Matrix ComplexOrder BigOperators
open Matrix

namespace NoisyGmeThm1

/-! ## 1. Five-qubit Paulis and stabilizer facts (S1)–(S4) -/

/-- Five-qubit Pauli labels. -/
abbrev Pauli5 : Type := Fin 5 → Pauli

/-- Identity five-qubit Pauli. -/
def pauli5I : Pauli5 := fun _ => .I

/-- X-bit of a single-qubit Pauli. -/
def pauliX : Pauli → Bool
  | .X | .Y => true
  | .I | .Z => false

/-- Z-bit of a single-qubit Pauli. -/
def pauliZ : Pauli → Bool
  | .Z | .Y => true
  | .I | .X => false

/-- Reconstruct single-qubit Pauli from `(x, z)` bits. -/
def pauliOfXZ : Bool → Bool → Pauli
  | false, false => .I
  | true, false => .X
  | true, true => .Y
  | false, true => .Z

@[simp]
lemma pauliOfXZ_xz (P : Pauli) : pauliOfXZ (pauliX P) (pauliZ P) = P := by
  cases P <;> rfl

lemma pauliX_mul (P Q : Pauli) : pauliX (pauliMul P Q) = xor (pauliX P) (pauliX Q) := by
  cases P <;> cases Q <;> rfl

lemma pauliZ_mul (P Q : Pauli) : pauliZ (pauliMul P Q) = xor (pauliZ P) (pauliZ Q) := by
  cases P <;> cases Q <;> rfl

lemma pauliMul_self (P : Pauli) : pauliMul P P = .I := by
  cases P <;> rfl

lemma pauliMul_comm (P Q : Pauli) : pauliMul P Q = pauliMul Q P := by
  cases P <;> cases Q <;> rfl

lemma pauliMul_assoc (P Q R : Pauli) :
    pauliMul (pauliMul P Q) R = pauliMul P (pauliMul Q R) := by
  cases P <;> cases Q <;> cases R <;> rfl

/-- Componentwise multiplication of 5-qubit Paulis modulo phase. -/
def pauli5Mul (P Q : Pauli5) : Pauli5 := fun i => pauliMul (P i) (Q i)

/-- Phase factor of `pauli5Mat P * pauli5Mat Q`. -/
def pauli5Phase (P Q : Pauli5) : ℂ := ∏ i : Fin 5, pauliPhase (P i) (Q i)

/-- Matrix representation of a 5-qubit Pauli on `Fin 5 → Fin 2`. -/
def pauli5Mat (P : Pauli5) : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ :=
  piTensor (fun i => pauliMat (P i))

/-- Symplectic inner product on `Pauli5` (`true` iff anticommuting). -/
def symp5 (P Q : Pauli5) : Bool :=
  Fin.foldl 5 (fun acc i => xor acc (pauliAnticomm (P i) (Q i))) false

lemma pauli5Mat_I : pauli5Mat pauli5I = 1 := by
  simp only [pauli5Mat, pauli5I, pauliMat_I]
  exact piTensor_one

lemma pauli5Mat_conjTranspose (P : Pauli5) : (pauli5Mat P)ᴴ = pauli5Mat P := by
  simp [pauli5Mat, piTensorRect_conjTranspose, pauliMat_conjTranspose]

lemma pauli5Mat_mul_self (P : Pauli5) : pauli5Mat P * pauli5Mat P = 1 := by
  simp [pauli5Mat, piTensorRect_mul, pauliMat_mul_self, piTensor_one]

lemma pauli5Mat_mul (P Q : Pauli5) :
    pauli5Mat P * pauli5Mat Q = pauli5Phase P Q • pauli5Mat (pauli5Mul P Q) := by
  ext x y
  simp only [pauli5Mat, pauli5Phase, pauli5Mul, piTensorRect_mul, piTensorRect_apply,
    Matrix.smul_apply, smul_eq_mul, pauliMat_mul, ← Finset.prod_mul_distrib]

lemma pauli5Phase_mul_star (P Q : Pauli5) :
    pauli5Phase P Q * star (pauli5Phase P Q) = 1 := by
  simp only [pauli5Phase, star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => pauliPhase_mul_star (P i) (Q i)

lemma pauli5Phase_ne_zero (P Q : Pauli5) : pauli5Phase P Q ≠ 0 := by
  intro h; have := pauli5Phase_mul_star P Q; simp [h] at this

lemma pauli5Mat_comm (P Q : Pauli5) :
    pauli5Mat P * pauli5Mat Q =
      (if symp5 P Q then (-1 : ℂ) else 1) • (pauli5Mat Q * pauli5Mat P) := by
  have hprod : (∏ i : Fin 5, if pauliAnticomm (P i) (Q i) then (-1 : ℂ) else 1) =
      if symp5 P Q then (-1 : ℂ) else 1 := by
    have hfold : ∀ (b : Bool) (n : ℕ) (f : Fin n → Bool),
        (if Fin.foldl n (fun acc i => xor acc (f i)) b then (-1 : ℂ) else 1) =
        (if b then (-1 : ℂ) else 1) * ∏ i : Fin n, if f i then (-1 : ℂ) else 1 := by
      intro b n f
      induction n generalizing b with
      | zero => cases b <;> simp
      | succ k ih =>
        rw [Fin.foldl_succ, ih, Fin.prod_univ_succ]
        cases b <;> cases f 0 <;> norm_num
    convert (hfold false 5 (fun i => pauliAnticomm (P i) (Q i))).symm using 1
    · simp
    · rfl
  rw [← hprod]
  ext x y
  simp only [pauli5Mat, piTensorRect_mul, piTensorRect_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa [Matrix.smul_apply, smul_eq_mul] using congr_fun (congr_fun (pauliMat_comm (P i) (Q i)) (x i)) (y i)

lemma pauli5Mat_trace (P : Pauli5) :
    (pauli5Mat P).trace = if P = pauli5I then 32 else 0 := by
  rw [pauli5Mat, piTensor_trace]
  by_cases h : P = pauli5I
  · subst h
    simp [pauli5I, pauliMat_trace]
    norm_num
  · rw [if_neg h]
    have ⟨i, hi⟩ : ∃ i, P i ≠ .I := by
      by_contra hall; push_neg at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pauliMat_trace, hi])

/-- The four stabilizer generators of the `[[5,1,3]]` code:
`XZZXI`, `IXZZX`, `XIXZZ`, `ZXIXZ`. -/
def stabGen : Fin 4 → Pauli5
  | 0 => ![.X, .Z, .Z, .X, .I]
  | 1 => ![.I, .X, .Z, .Z, .X]
  | 2 => ![.X, .I, .X, .Z, .Z]
  | 3 => ![.Z, .X, .I, .X, .Z]

/-- Logical `X̄ = X^{⊗5}`. -/
def Xbar : Pauli5 := fun _ => .X

/-- Logical `Z̄ = Z^{⊗5}`. -/
def Zbar : Pauli5 := fun _ => .Z

/-- Logical Pauli matrices matching `X̄ = X^{⊗5}`, `Z̄ = Z^{⊗5}`, `Ȳ = i X̄ Z̄ = Y^{⊗5}`. -/
def LbarMat : Pauli → Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ
  | .I => 1
  | .X => pauli5Mat Xbar
  | .Y => Complex.I • (pauli5Mat Xbar * pauli5Mat Zbar)
  | .Z => pauli5Mat Zbar

/-- Syndrome of a 5-qubit Pauli: 4 commutation bits against `stabGen 0..3`. -/
def syn (Q : Pauli5) : Fin 4 → Bool := fun l => symp5 Q (stabGen l)

/-- Explicit unique weight-`≤ 1` error representative with given syndrome. -/
def corr : (Fin 4 → Bool) → Pauli5
  | s => match s 0, s 1, s 2, s 3 with
    | false, false, false, false => pauli5I
    | false, false, false, true  => ![.X, .I, .I, .I, .I]
    | true,  false, true,  false => ![.Z, .I, .I, .I, .I]
    | true,  false, true,  true  => ![.Y, .I, .I, .I, .I]
    | true,  false, false, false => ![.I, .X, .I, .I, .I]
    | false, true,  false, true  => ![.I, .Z, .I, .I, .I]
    | true,  true,  false, true  => ![.I, .Y, .I, .I, .I]
    | true,  true,  false, false => ![.I, .I, .X, .I, .I]
    | false, false, true,  false => ![.I, .I, .Z, .I, .I]
    | true,  true,  true,  false => ![.I, .I, .Y, .I, .I]
    | false, true,  true,  false => ![.I, .I, .I, .X, .I]
    | true,  false, false, true  => ![.I, .I, .I, .Z, .I]
    | true,  true,  true,  true  => ![.I, .I, .I, .Y, .I]
    | false, false, true,  true  => ![.I, .I, .I, .I, .X]
    | false, true,  false, false => ![.I, .I, .I, .I, .Z]
    | false, true,  true,  true  => ![.I, .I, .I, .I, .Y]

/-- Hamming weight of a 5-qubit Pauli. -/
def pauli5Wt (Q : Pauli5) : ℕ :=
  (Finset.univ.filter (fun i : Fin 5 => Q i ≠ .I)).card

/-- Parity of the number of `X`/`Y` factors in `Q`. -/
def oddX (Q : Pauli5) : Bool :=
  Fin.foldl 5 (fun acc i => xor acc (pauliX (Q i))) false

/-- Parity of the number of `Z`/`Y` factors in `Q`. -/
def oddZ (Q : Pauli5) : Bool :=
  Fin.foldl 5 (fun acc i => xor acc (pauliZ (Q i))) false

lemma oddX_mul (P Q : Pauli5) : oddX (pauli5Mul P Q) = xor (oddX P) (oddX Q) := by
  have h : ∀ (n : ℕ) (a b : Bool) (f g : Fin n → Bool),
      Fin.foldl n (fun acc i => xor acc (xor (f i) (g i))) (xor a b) =
      xor (Fin.foldl n (fun acc i => xor acc (f i)) a)
          (Fin.foldl n (fun acc i => xor acc (g i)) b) := by
    intro n; induction n with
    | zero => intro a b _ _; rfl
    | succ k ih =>
      intro a b f g
      simp only [Fin.foldl_succ]
      have : xor (xor a b) (xor (f 0) (g 0)) = xor (xor a (f 0)) (xor b (g 0)) := by
        cases a <;> cases b <;> cases f 0 <;> cases g 0 <;> rfl
      rw [this, ih]
  simpa [oddX, pauli5Mul, pauliX_mul] using h 5 false false (fun i => pauliX (P i)) (fun i => pauliX (Q i))

lemma oddZ_mul (P Q : Pauli5) : oddZ (pauli5Mul P Q) = xor (oddZ P) (oddZ Q) := by
  have h : ∀ (n : ℕ) (a b : Bool) (f g : Fin n → Bool),
      Fin.foldl n (fun acc i => xor acc (xor (f i) (g i))) (xor a b) =
      xor (Fin.foldl n (fun acc i => xor acc (f i)) a)
          (Fin.foldl n (fun acc i => xor acc (g i)) b) := by
    intro n; induction n with
    | zero => intro a b _ _; rfl
    | succ k ih =>
      intro a b f g
      simp only [Fin.foldl_succ]
      have : xor (xor a b) (xor (f 0) (g 0)) = xor (xor a (f 0)) (xor b (g 0)) := by
        cases a <;> cases b <;> cases f 0 <;> cases g 0 <;> rfl
      rw [this, ih]
  simpa [oddZ, pauli5Mul, pauliZ_mul] using h 5 false false (fun i => pauliZ (P i)) (fun i => pauliZ (Q i))

lemma symp5_mul_left (P Q R : Pauli5) :
    symp5 (pauli5Mul P Q) R = xor (symp5 P R) (symp5 Q R) := by
  have hac : ∀ a b c : Pauli,
      pauliAnticomm (pauliMul a b) c = xor (pauliAnticomm a c) (pauliAnticomm b c) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  have h : ∀ (n : ℕ) (a b : Bool) (f g : Fin n → Bool),
      Fin.foldl n (fun acc i => xor acc (xor (f i) (g i))) (xor a b) =
      xor (Fin.foldl n (fun acc i => xor acc (f i)) a)
          (Fin.foldl n (fun acc i => xor acc (g i)) b) := by
    intro n; induction n with
    | zero => intro a b _ _; rfl
    | succ k ih =>
      intro a b f g
      simp only [Fin.foldl_succ]
      have : xor (xor a b) (xor (f 0) (g 0)) = xor (xor a (f 0)) (xor b (g 0)) := by
        cases a <;> cases b <;> cases f 0 <;> cases g 0 <;> rfl
      rw [this, ih]
  simpa [symp5, pauli5Mul, hac] using
    h 5 false false (fun i => pauliAnticomm (P i) (R i)) (fun i => pauliAnticomm (Q i) (R i))

/-- (S1) Stabilizer generators pairwise commute. -/
lemma stabGen_comm (i j : Fin 4) : symp5 (stabGen i) (stabGen j) = false := by
  revert i j; decide

lemma stabGen_mat_comm (i j : Fin 4) :
    pauli5Mat (stabGen i) * pauli5Mat (stabGen j) =
      pauli5Mat (stabGen j) * pauli5Mat (stabGen i) := by
  rw [pauli5Mat_comm, stabGen_comm]; simp

/-- (S2) `X̄` and `Z̄` commute with all stabilizer generators and anticommute with each other. -/
lemma Xbar_comm_stabGen (i : Fin 4) : symp5 Xbar (stabGen i) = false := by
  revert i; decide

lemma Zbar_comm_stabGen (i : Fin 4) : symp5 Zbar (stabGen i) = false := by
  revert i; decide

lemma Xbar_anticomm_Zbar : symp5 Xbar Zbar = true := by decide

lemma Xbar_mat_comm_stabGen (i : Fin 4) :
    pauli5Mat Xbar * pauli5Mat (stabGen i) = pauli5Mat (stabGen i) * pauli5Mat Xbar := by
  rw [pauli5Mat_comm, Xbar_comm_stabGen]; simp

lemma Zbar_mat_comm_stabGen (i : Fin 4) :
    pauli5Mat Zbar * pauli5Mat (stabGen i) = pauli5Mat (stabGen i) * pauli5Mat Zbar := by
  rw [pauli5Mat_comm, Zbar_comm_stabGen]; simp

lemma Xbar_mat_anticomm_Zbar :
    pauli5Mat Xbar * pauli5Mat Zbar = -(pauli5Mat Zbar * pauli5Mat Xbar) := by
  rw [pauli5Mat_comm, Xbar_anticomm_Zbar]; simp

/-- Clean helper for `stabProd` without `Fin.foldl` casts. -/
def stabProd4 (c : Fin 4 → Bool) : Pauli5 :=
  pauli5Mul (if c 0 then stabGen 0 else pauli5I)
    (pauli5Mul (if c 1 then stabGen 1 else pauli5I)
      (pauli5Mul (if c 2 then stabGen 2 else pauli5I)
        (if c 3 then stabGen 3 else pauli5I)))

def stabProdMat4 (c : Fin 4 → Bool) : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ :=
  (if c 0 then pauli5Mat (stabGen 0) else 1) *
    ((if c 1 then pauli5Mat (stabGen 1) else 1) *
      ((if c 2 then pauli5Mat (stabGen 2) else 1) *
        (if c 3 then pauli5Mat (stabGen 3) else 1)))

lemma stabProdMat4_eq_phase (c : Fin 4 → Bool) :
    ∃ ω : ℂ, ω * star ω = 1 ∧ stabProdMat4 c = ω • pauli5Mat (stabProd4 c) := by
  have hmul : ∀ (ω₁ ω₂ : ℂ) (P₁ P₂ : Pauli5),
      ω₁ * star ω₁ = 1 → ω₂ * star ω₂ = 1 →
      ∃ ω : ℂ, ω * star ω = 1 ∧
        (ω₁ • pauli5Mat P₁) * (ω₂ • pauli5Mat P₂) = ω • pauli5Mat (pauli5Mul P₁ P₂) := by
    intro ω₁ ω₂ P₁ P₂ h₁ h₂
    refine ⟨ω₁ * ω₂ * pauli5Phase P₁ P₂, ?_, ?_⟩
    · rw [star_mul', star_mul']
      linear_combination ω₁ * star ω₁ * (ω₂ * star ω₂) * pauli5Phase_mul_star P₁ P₂ +
        ω₁ * star ω₁ * h₂ + h₁ - (ω₁ * star ω₁ * (ω₂ * star ω₂)) * 1
    · rw [Matrix.smul_mul, Matrix.mul_smul, pauli5Mat_mul, smul_smul, smul_smul]
  have hcond : ∀ (b : Bool) (P : Pauli5),
      (if b then pauli5Mat P else 1) = (1 : ℂ) • pauli5Mat (if b then P else pauli5I) := by
    intro b P; cases b <;> simp [pauli5Mat_I]
  unfold stabProdMat4 stabProd4
  rw [hcond (c 0), hcond (c 1), hcond (c 2), hcond (c 3)]
  obtain ⟨ω₃, hω₃, heq₃⟩ := hmul 1 1 _ _ (by simp) (by simp)
  rw [heq₃]
  obtain ⟨ω₂, hω₂, heq₂⟩ := hmul 1 ω₃ _ _ (by simp) hω₃
  rw [heq₂]
  exact hmul 1 ω₂ _ _ (by simp) hω₂

lemma stabProd4_oddX (c : Fin 4 → Bool) : oddX (stabProd4 c) = false := by
  unfold stabProd4
  simp only [oddX_mul]
  have hg : ∀ i : Fin 4, oddX (stabGen i) = false := by decide
  have hi : oddX pauli5I = false := by decide
  cases c 0 <;> cases c 1 <;> cases c 2 <;> cases c 3 <;> simp [hg, hi]

lemma stabProd4_oddZ (c : Fin 4 → Bool) : oddZ (stabProd4 c) = false := by
  unfold stabProd4
  simp only [oddZ_mul]
  have hg : ∀ i : Fin 4, oddZ (stabGen i) = false := by decide
  have hi : oddZ pauli5I = false := by decide
  cases c 0 <;> cases c 1 <;> cases c 2 <;> cases c 3 <;> simp [hg, hi]

lemma stabProd4_syn (c : Fin 4 → Bool) : syn (stabProd4 c) = fun _ => false := by
  funext l
  unfold syn stabProd4
  simp only [symp5_mul_left]
  have hg : ∀ i j : Fin 4, symp5 (stabGen i) (stabGen j) = false := stabGen_comm
  have hi : ∀ j : Fin 4, symp5 pauli5I (stabGen j) = false := by decide
  cases c 0 <;> cases c 1 <;> cases c 2 <;> cases c 3 <;> simp [hg, hi]

/-- Independence of `{g₀, g₁, g₂, g₃}`: `stabProd4 c = I` iff `c = 0`. -/
lemma stabProd4_eq_I_iff (c : Fin 4 → Bool) :
    stabProd4 c = pauli5I ↔ c = fun _ => false := by
  constructor
  · intro h
    have h0 : c 0 = false := by
      have : ∀ c₀ c₁ c₂ c₃ : Bool,
          stabProd4 ![c₀, c₁, c₂, c₃] = pauli5I → c₀ = false ∧ c₁ = false ∧ c₂ = false ∧ c₃ = false := by
        decide
      have hc : c = ![c 0, c 1, c 2, c 3] := by funext i; fin_cases i <;> rfl
      rw [hc] at h
      exact (this _ _ _ _ h).1
    have hall : ∀ c₀ c₁ c₂ c₃ : Bool,
        stabProd4 ![c₀, c₁, c₂, c₃] = pauli5I → c₀ = false ∧ c₁ = false ∧ c₂ = false ∧ c₃ = false := by
      decide
    have hc : c = ![c 0, c 1, c 2, c 3] := by funext i; fin_cases i <;> rfl
    rw [hc] at h
    obtain ⟨h0, h1, h2, h3⟩ := hall _ _ _ _ h
    funext i; fin_cases i <;> assumption
  · intro h; subst h; decide

/-- Spanning map of the 64-element normalizer `⟨S, X̄, Z̄⟩` modulo phase. -/
def span6 (p : (Fin 4 → Bool) × Bool × Bool) : Pauli5 :=
  pauli5Mul (stabProd4 p.1)
    (pauli5Mul (if p.2.1 then Xbar else pauli5I) (if p.2.2 then Zbar else pauli5I))

lemma span6_oddX (p : (Fin 4 → Bool) × Bool × Bool) : oddX (span6 p) = p.2.1 := by
  unfold span6
  simp only [oddX_mul, stabProd4_oddX, Bool.false_xor]
  cases p.2.1 <;> cases p.2.2 <;> decide

lemma span6_oddZ (p : (Fin 4 → Bool) × Bool × Bool) : oddZ (span6 p) = p.2.2 := by
  unfold span6
  simp only [oddZ_mul, stabProd4_oddZ, Bool.false_xor]
  cases p.2.1 <;> cases p.2.2 <;> decide

lemma span6_syn (p : (Fin 4 → Bool) × Bool × Bool) : syn (span6 p) = fun _ => false := by
  funext l
  unfold syn span6
  simp only [symp5_mul_left, show symp5 (stabProd4 p.1) (stabGen l) = false from
    congr_fun (stabProd4_syn p.1) l, Bool.false_xor]
  have hx := Xbar_comm_stabGen l
  have hz := Zbar_comm_stabGen l
  have hi : symp5 pauli5I (stabGen l) = false := by revert l; decide
  cases p.2.1 <;> cases p.2.2 <;> simp [hx, hz, hi]

lemma pauli5Mul_self (P : Pauli5) : pauli5Mul P P = pauli5I :=
  funext fun i => pauliMul_self (P i)

lemma pauli5Mul_I_left (P : Pauli5) : pauli5Mul pauli5I P = P :=
  funext fun i => by simp only [pauli5Mul, pauli5I]; cases P i <;> rfl

lemma pauli5Mul_I_right (P : Pauli5) : pauli5Mul P pauli5I = P :=
  funext fun i => by simp only [pauli5Mul, pauli5I]; cases P i <;> rfl

lemma pauli5Mul_comm (P Q : Pauli5) : pauli5Mul P Q = pauli5Mul Q P :=
  funext fun i => pauliMul_comm (P i) (Q i)

lemma pauli5Mul_assoc (P Q R : Pauli5) :
    pauli5Mul (pauli5Mul P Q) R = pauli5Mul P (pauli5Mul Q R) :=
  funext fun i => pauliMul_assoc (P i) (Q i) (R i)

lemma stabProd4_mul (c₁ c₂ : Fin 4 → Bool) :
    pauli5Mul (stabProd4 c₁) (stabProd4 c₂) = stabProd4 (fun i => xor (c₁ i) (c₂ i)) := by
  have h : ∀ (b₁ b₂ : Bool) (P : Pauli5),
      pauli5Mul (if b₁ then P else pauli5I) (if b₂ then P else pauli5I) =
      if xor b₁ b₂ then P else pauli5I := by
    intro b₁ b₂ P; cases b₁ <;> cases b₂ <;> simp [pauli5Mul_self, pauli5Mul_I_left, pauli5Mul_I_right]
  unfold stabProd4
  have hswap : ∀ A B C : Pauli5, pauli5Mul A (pauli5Mul B C) = pauli5Mul B (pauli5Mul A C) := by
    intro A B C; rw [← pauli5Mul_assoc, pauli5Mul_comm A B, pauli5Mul_assoc]
  simp only [pauli5Mul_assoc]
  calc pauli5Mul (if c₁ 0 then stabGen 0 else pauli5I)
        (pauli5Mul (if c₁ 1 then stabGen 1 else pauli5I)
          (pauli5Mul (if c₁ 2 then stabGen 2 else pauli5I)
            (pauli5Mul (if c₁ 3 then stabGen 3 else pauli5I)
              (pauli5Mul (if c₂ 0 then stabGen 0 else pauli5I)
                (pauli5Mul (if c₂ 1 then stabGen 1 else pauli5I)
                  (pauli5Mul (if c₂ 2 then stabGen 2 else pauli5I)
                    (if c₂ 3 then stabGen 3 else pauli5I)))))))
      = pauli5Mul (pauli5Mul (if c₁ 0 then stabGen 0 else pauli5I) (if c₂ 0 then stabGen 0 else pauli5I))
        (pauli5Mul (pauli5Mul (if c₁ 1 then stabGen 1 else pauli5I) (if c₂ 1 then stabGen 1 else pauli5I))
          (pauli5Mul (pauli5Mul (if c₁ 2 then stabGen 2 else pauli5I) (if c₂ 2 then stabGen 2 else pauli5I))
            (pauli5Mul (if c₁ 3 then stabGen 3 else pauli5I) (if c₂ 3 then stabGen 3 else pauli5I)))) := by
        simp only [pauli5Mul_assoc]
        repeat rw [hswap _ (if c₂ 0 then stabGen 0 else pauli5I)]
        rw [hswap (if c₁ 3 then stabGen 3 else pauli5I) (if c₂ 1 then stabGen 1 else pauli5I)]
        rw [hswap (if c₁ 2 then stabGen 2 else pauli5I) (if c₂ 1 then stabGen 1 else pauli5I)]
        rw [hswap (if c₁ 3 then stabGen 3 else pauli5I) (if c₂ 2 then stabGen 2 else pauli5I)]
    _ = _ := by simp only [h]

lemma span6_eq_I_iff (p : (Fin 4 → Bool) × Bool × Bool) :
    span6 p = pauli5I ↔ p = (fun _ => false, false, false) := by
  constructor
  · intro h
    have hx : p.2.1 = false := by
      have := congr_arg oddX h
      rw [span6_oddX] at this
      simpa [show oddX pauli5I = false by decide] using this
    have hz : p.2.2 = false := by
      have := congr_arg oddZ h
      rw [span6_oddZ] at this
      simpa [show oddZ pauli5I = false by decide] using this
    rcases p with ⟨c, x, z⟩; dsimp at hx hz; subst hx; subst hz
    simp only [span6, Bool.false_eq_true, ↓reduceIte, pauli5Mul_I_left, pauli5Mul_I_right] at h
    rw [(stabProd4_eq_I_iff c).mp h]
  · intro h; subst h; decide

lemma span6_injective : Function.Injective span6 := by
  intro ⟨c₁, x₁, z₁⟩ ⟨c₂, x₂, z₂⟩ heq
  have hx : x₁ = x₂ := by
    have := congr_arg oddX heq; rwa [span6_oddX, span6_oddX] at this
  have hz : z₁ = z₂ := by
    have := congr_arg oddZ heq; rwa [span6_oddZ, span6_oddZ] at this
  subst hx; subst hz
  have hmul : pauli5Mul (stabProd4 c₁) (stabProd4 c₂) = pauli5I := by
    have hL := congr_arg (fun Q => pauli5Mul Q
      (pauli5Mul (if x₁ then Xbar else pauli5I) (if z₁ then Zbar else pauli5I))) heq
    simp only [span6, pauli5Mul_assoc, pauli5Mul_self, pauli5Mul_I_right] at hL
    rw [hL, pauli5Mul_self]
  rw [stabProd4_mul] at hmul
  have hc := (stabProd4_eq_I_iff _).mp hmul
  have hce : c₁ = c₂ := funext fun i => by
    have := congr_fun hc i
    cases h1 : c₁ i <;> cases h2 : c₂ i <;> simp [h1, h2] at this ⊢
  subst hce; rfl

/-- (S3) Explicit correction table is right-inverse to `syn`. -/
lemma syn_corr (s : Fin 4 → Bool) : syn (corr s) = s := by
  have h : ∀ s0 s1 s2 s3 : Bool, syn (corr ![s0, s1, s2, s3]) = ![s0, s1, s2, s3] := by decide
  have hs : s = ![s 0, s 1, s 2, s 3] := by funext i; fin_cases i <;> rfl
  rw [hs]; exact h _ _ _ _

/-- (S3) Explicit correction table is left-inverse to `syn` on all weight-`≤ 1` Paulis. -/
lemma corr_syn_of_wt_le_one (Q : Pauli5) (hwt : pauli5Wt Q ≤ 1) : corr (syn Q) = Q := by
  have hsingle : ∀ (i : Fin 5) (P : Pauli),
      corr (syn (fun j : Fin 5 => if j = i then P else .I)) =
      (fun j : Fin 5 => if j = i then P else .I) := by
    intro i P; fin_cases i <;> cases P <;> decide
  by_cases h0 : ∃ i, Q i ≠ .I
  · obtain ⟨i, hi⟩ := h0
    have hQ : Q = fun j => if j = i then Q i else .I := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp only [if_neg hj]
        by_contra hne
        have h2 : 2 ≤ pauli5Wt Q := by
          unfold pauli5Wt
          have hsub : ({i, j} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun k => Q k ≠ .I) := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> simp [hi, hne]
          calc 2 = ({i, j} : Finset (Fin 5)).card := by simp [Ne.symm hj]
            _ ≤ _ := Finset.card_le_card hsub
        omega
    rw [hQ]; exact hsingle i (Q i)
  · push_neg at h0
    have : Q = pauli5I := funext h0
    rw [this]; decide

/-- **(S4)** Every zero-syndrome 5-qubit Pauli lies in `range span6`. -/
lemma mem_range_span6_of_syn_zero {N : Pauli5} (hs : syn N = fun _ => false) :
    ∃ p : (Fin 4 → Bool) × Bool × Bool, span6 p = N := by
  let ker := Finset.univ.filter (fun Q : Pauli5 => syn Q = fun _ => false)
  let img := Finset.univ.image span6
  have hsub : img ⊆ ker := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨p, _, rfl⟩
    simp [ker, span6_syn]
  have himg_card : img.card = 64 := by
    rw [Finset.card_image_of_injective _ span6_injective]
    simp [Fintype.card_prod]
  have hker_card : ker.card = 64 := by
    have hbij : ∀ s : Fin 4 → Bool,
        (Finset.univ.filter (fun Q : Pauli5 => syn Q = s)).card = ker.card := by
      intro s
      refine Finset.card_bij (fun Q _ => pauli5Mul (corr s) Q)
        (fun Q hQ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ker] at hQ ⊢
          funext l
          simp only [syn, symp5_mul_left]
          have h1 : symp5 (corr s) (stabGen l) = s l := congr_fun (syn_corr s) l
          have h2 : symp5 Q (stabGen l) = s l := congr_fun hQ l
          rw [h1, h2]; cases s l <;> rfl)
        (fun Q₁ _ Q₂ _ h => by
          have := congr_arg (pauli5Mul (corr s)) h
          simpa [← pauli5Mul_assoc, pauli5Mul_self, pauli5Mul_I_left] using this)
        (fun Q hQ => ⟨pauli5Mul (corr s) Q, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ker] at hQ ⊢
          funext l
          simp only [syn, symp5_mul_left]
          have h1 : symp5 (corr s) (stabGen l) = s l := congr_fun (syn_corr s) l
          have h2 : symp5 Q (stabGen l) = false := congr_fun hQ l
          rw [h1, h2, Bool.xor_false],
          by simp [← pauli5Mul_assoc, pauli5Mul_self, pauli5Mul_I_left]⟩)
    have htot : ∑ s : Fin 4 → Bool,
        (Finset.univ.filter (fun Q : Pauli5 => syn Q = s)).card = Fintype.card Pauli5 := by
      rw [← Finset.card_biUnion]
      · refine congrArg Finset.card (Finset.ext fun Q => ?_)
        exact iff_of_true (Finset.mem_biUnion.mpr ⟨syn Q, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩) (Finset.mem_univ _)
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro Q h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    simp_rw [hbij] at htot
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul] at htot
    have hP : Fintype.card Pauli = 4 := by decide
    rw [hP] at htot
    norm_num at htot
    omega
  have heq : img = ker := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : N ∈ img := by rw [heq]; simp [ker, hs]
  rcases Finset.mem_image.mp hmem with ⟨p, _, hp⟩
  exact ⟨p, hp⟩

/-- Level-1 logical error induced by a 5-qubit Pauli `Q`:
`P₁(Q) = pauliOfXZ (oddX N) (oddZ N)` where `N = C_{s(Q)} · Q`. -/
def P1 (Q : Pauli5) : Pauli :=
  let N := pauli5Mul (corr (syn Q)) Q
  pauliOfXZ (oddX N) (oddZ N)

lemma P1_eq_I_of_wt_le_one (Q : Pauli5) (hwt : pauli5Wt Q ≤ 1) : P1 Q = .I := by
  simp only [P1, corr_syn_of_wt_le_one Q hwt, pauli5Mul_self]
  decide

/-- Exact matrix-level decomposition (S4):
`C_{s(Q)} Q = ω · stabProd4 c · LbarMat (P1 Q)` with `‖ω‖ = 1`. -/
lemma pauli5_corr_mul_eq (Q : Pauli5) :
    ∃ (ω : ℂ) (c : Fin 4 → Bool), ω * star ω = 1 ∧
      pauli5Mat (corr (syn Q)) * pauli5Mat Q = ω • (stabProdMat4 c * LbarMat (P1 Q)) := by
  set N := pauli5Mul (corr (syn Q)) Q
  have hsynN : syn N = fun _ => false := by
    funext l
    simp only [N, syn, symp5_mul_left, show symp5 (corr (syn Q)) (stabGen l) = syn Q l from
      congr_fun (syn_corr (syn Q)) l]
    exact Bool.xor_self _
  obtain ⟨⟨c, x, z⟩, hspan⟩ := mem_range_span6_of_syn_zero hsynN
  have hx : oddX N = x := by rw [← hspan]; exact span6_oddX (c, x, z)
  have hz : oddZ N = z := by rw [← hspan]; exact span6_oddZ (c, x, z)
  have hP1 : P1 Q = pauliOfXZ x z := by simp [P1, N, hx, hz]
  rw [hP1]
  obtain ⟨ωc, hωc, hmatc⟩ := stabProdMat4_eq_phase c
  have hL : ∃ ωL : ℂ, ωL * star ωL = 1 ∧
      LbarMat (pauliOfXZ x z) = ωL • pauli5Mat (pauli5Mul (if x then Xbar else pauli5I)
        (if z then Zbar else pauli5I)) := by
    cases x <;> cases z
    · exact ⟨1, by simp, by simp [pauliOfXZ, LbarMat, pauli5Mul_I_left, pauli5Mat_I]⟩
    · exact ⟨1, by simp, by simp [pauliOfXZ, LbarMat, pauli5Mul_I_left]⟩
    · exact ⟨1, by simp, by simp [pauliOfXZ, LbarMat, pauli5Mul_I_right]⟩
    · refine ⟨Complex.I * pauli5Phase Xbar Zbar, ?_, ?_⟩
      · rw [star_mul']
        have hI : Complex.I * star Complex.I = 1 := by simp [Complex.I_mul_I]
        linear_combination (Complex.I * star Complex.I) * pauli5Phase_mul_star Xbar Zbar + hI -
          (Complex.I * star Complex.I) * 1
      · simp [pauliOfXZ, LbarMat, pauli5Mat_mul, smul_smul]
  obtain ⟨ωL, hωL, hmatL⟩ := hL
  have hRHS : stabProdMat4 c * LbarMat (pauliOfXZ x z) =
      (ωc * ωL * pauli5Phase (stabProd4 c) (pauli5Mul (if x then Xbar else pauli5I)
        (if z then Zbar else pauli5I))) • pauli5Mat N := by
    rw [hmatc, hmatL, Matrix.smul_mul, Matrix.mul_smul, pauli5Mat_mul, smul_smul, smul_smul]
    congr 2
  set α := ωc * ωL * pauli5Phase (stabProd4 c) (pauli5Mul (if x then Xbar else pauli5I)
    (if z then Zbar else pauli5I))
  have hα : α * star α = 1 := by
    simp only [α, star_mul']
    have hp := pauli5Phase_mul_star (stabProd4 c) (pauli5Mul (if x then Xbar else pauli5I)
      (if z then Zbar else pauli5I))
    linear_combination ωc * star ωc * (ωL * star ωL) * hp +
      ωc * star ωc * hωL + hωc - (ωc * star ωc * (ωL * star ωL)) * 1
  refine ⟨pauli5Phase (corr (syn Q)) Q * star α, c, ?_, ?_⟩
  · have hα' : star α * α = 1 := by rwa [mul_comm] at hα
    have hstep : ∀ (p q : ℂ), (p * star q) * star (p * star q) = (p * star p) * (star q * q) := by
      intro p q; rw [star_mul', star_star]; ring
    rw [hstep, pauli5Phase_mul_star, hα', mul_one]
  · rw [pauli5Mat_mul, hRHS, smul_smul]
    congr 1
    have hα' : star α * α = 1 := by rwa [mul_comm] at hα
    linear_combination (pauli5Phase (corr (syn Q)) Q) * hα'.symm

/-! ## 2. Code space, encoding isometry `V`, unitary extension `W`, and decoder `Dec₁` -/

/-- Syndrome projector `Π_s = (1/16) ∏_{l=0}^3 (1 + (-1)^{s_l} g_l)`. -/
noncomputable def projSyn (s : Fin 4 → Bool) : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ :=
  ((16 : ℂ)⁻¹) •
    ((1 + (if s 0 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 0)) *
     ((1 + (if s 1 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 1)) *
      ((1 + (if s 2 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 2)) *
       (1 + (if s 3 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 3)))))

lemma projSyn_conjTranspose (s : Fin 4 → Bool) : (projSyn s)ᴴ = projSyn s := by
  have hfac : ∀ (b : Bool) (i : Fin 4),
      (1 + (if b then (-1 : ℂ) else 1) • pauli5Mat (stabGen i))ᴴ =
      1 + (if b then (-1 : ℂ) else 1) • pauli5Mat (stabGen i) := by
    intro b i; cases b <;> simp [pauli5Mat_conjTranspose]
  have hcomm : ∀ (b₁ b₂ : Bool) (i j : Fin 4),
      (1 + (if b₁ then (-1 : ℂ) else 1) • pauli5Mat (stabGen i)) *
      (1 + (if b₂ then (-1 : ℂ) else 1) • pauli5Mat (stabGen j)) =
      (1 + (if b₂ then (-1 : ℂ) else 1) • pauli5Mat (stabGen j)) *
      (1 + (if b₁ then (-1 : ℂ) else 1) • pauli5Mat (stabGen i)) := by
    intro b₁ b₂ i j
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      stabGen_mat_comm i j, smul_smul]
    rw [mul_comm (if b₁ then (-1 : ℂ) else 1) (if b₂ then (-1 : ℂ) else 1)]
    abel
  unfold projSyn
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    hfac, hfac, hfac, hfac]
  rw [show star ((16 : ℂ)⁻¹) = (16 : ℂ)⁻¹ by norm_num]
  refine congrArg ((16 : ℂ)⁻¹ • ·) ?_
  have hsw : ∀ A B C : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ,
      A * B = B * A → A * (B * C) = B * (A * C) := fun A B C h => by
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have hreord : ∀ A B C D : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ,
      B * A = A * B → C * A = A * C → D * A = A * D →
      C * B = B * C → D * B = B * D → D * C = C * D →
      ((D * C) * B) * A = A * (B * (C * D)) := fun A B C D hba hca hda hcb hdb hdc => by
    rw [Matrix.mul_assoc (D * C) B A, hba, ← Matrix.mul_assoc (D * C) A B,
        Matrix.mul_assoc D C A, hca, ← Matrix.mul_assoc D A C,
        hda, Matrix.mul_assoc A, Matrix.mul_assoc A,
        Matrix.mul_assoc D C B, hcb,
        ← Matrix.mul_assoc D B C, hdb, Matrix.mul_assoc B, hdc]
  exact hreord _ _ _ _ (hcomm _ _ 1 0) (hcomm _ _ 2 0) (hcomm _ _ 3 0)
    (hcomm _ _ 2 1) (hcomm _ _ 3 1) (hcomm _ _ 3 2)

lemma projSyn_mul_projSyn (s t : Fin 4 → Bool) :
    projSyn s * projSyn t = if s = t then projSyn s else 0 := by
  have hfac_mul : ∀ (b₁ b₂ : Bool) (i : Fin 4),
      (1 + (if b₁ then (-1 : ℂ) else 1) • pauli5Mat (stabGen i)) *
      (1 + (if b₂ then (-1 : ℂ) else 1) • pauli5Mat (stabGen i)) =
      if b₁ = b₂ then (2 : ℂ) • (1 + (if b₁ then (-1 : ℂ) else 1) • pauli5Mat (stabGen i))
      else 0 := by
    intro b₁ b₂ i
    cases b₁ <;> cases b₂ <;>
      simp [add_mul, mul_add, pauli5Mat_mul_self, two_smul] <;> abel
  have hcomm : ∀ (b₁ b₂ : Bool) (i j : Fin 4),
      (1 + (if b₁ then (-1 : ℂ) else 1) • pauli5Mat (stabGen i)) *
      (1 + (if b₂ then (-1 : ℂ) else 1) • pauli5Mat (stabGen j)) =
      (1 + (if b₂ then (-1 : ℂ) else 1) • pauli5Mat (stabGen j)) *
      (1 + (if b₁ then (-1 : ℂ) else 1) • pauli5Mat (stabGen i)) := by
    intro b₁ b₂ i j
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      stabGen_mat_comm i j, smul_smul]
    rw [mul_comm (if b₁ then (-1 : ℂ) else 1) (if b₂ then (-1 : ℂ) else 1)]
    abel
  unfold projSyn
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hrearr :
      ((1 + (if s 0 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 0)) *
       ((1 + (if s 1 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 1)) *
        ((1 + (if s 2 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 2)) *
         (1 + (if s 3 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 3))))) *
      ((1 + (if t 0 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 0)) *
       ((1 + (if t 1 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 1)) *
        ((1 + (if t 2 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 2)) *
         (1 + (if t 3 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 3))))) =
      ((1 + (if s 0 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 0)) *
        (1 + (if t 0 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 0))) *
      (((1 + (if s 1 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 1)) *
        (1 + (if t 1 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 1))) *
      (((1 + (if s 2 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 2)) *
        (1 + (if t 2 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 2))) *
      ((1 + (if s 3 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 3)) *
        (1 + (if t 3 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 3))))) := by
    have hreord : ∀ (A0 A1 A2 A3 B0 B1 B2 B3 : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ),
        A3 * B0 = B0 * A3 → A2 * B0 = B0 * A2 → A1 * B0 = B0 * A1 →
        A3 * B1 = B1 * A3 → A2 * B1 = B1 * A2 → A3 * B2 = B2 * A3 →
        (A0 * (A1 * (A2 * A3))) * (B0 * (B1 * (B2 * B3))) =
        (A0 * B0) * ((A1 * B1) * ((A2 * B2) * (A3 * B3))) := by
      intro A0 A1 A2 A3 B0 B1 B2 B3 h30 h20 h10 h31 h21 h32
      have hsw : ∀ X Y Z : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ,
          X * Y = Y * X → X * (Y * Z) = Y * (X * Z) := fun X Y Z h => by
        rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
      calc (A0 * (A1 * (A2 * A3))) * (B0 * (B1 * (B2 * B3)))
          = A0 * (A1 * (A2 * (A3 * (B0 * (B1 * (B2 * B3)))))) := by simp only [Matrix.mul_assoc]
        _ = A0 * (A1 * (A2 * (B0 * (A3 * (B1 * (B2 * B3)))))) :=
            congrArg (A0 * ·) (congrArg (A1 * ·) (congrArg (A2 * ·) (hsw _ _ _ h30)))
        _ = A0 * (A1 * (B0 * (A2 * (A3 * (B1 * (B2 * B3)))))) :=
            congrArg (A0 * ·) (congrArg (A1 * ·) (hsw _ _ _ h20))
        _ = A0 * (B0 * (A1 * (A2 * (A3 * (B1 * (B2 * B3)))))) :=
            congrArg (A0 * ·) (hsw _ _ _ h10)
        _ = A0 * (B0 * (A1 * (A2 * (B1 * (A3 * (B2 * B3)))))) :=
            congrArg (A0 * ·) (congrArg (B0 * ·) (congrArg (A1 * ·) (congrArg (A2 * ·) (hsw _ _ _ h31))))
        _ = A0 * (B0 * (A1 * (B1 * (A2 * (A3 * (B2 * B3)))))) :=
            congrArg (A0 * ·) (congrArg (B0 * ·) (congrArg (A1 * ·) (hsw _ _ _ h21)))
        _ = A0 * (B0 * (A1 * (B1 * (A2 * (B2 * (A3 * B3)))))) :=
            congrArg (A0 * ·) (congrArg (B0 * ·) (congrArg (A1 * ·) (congrArg (B1 * ·) (congrArg (A2 * ·) (hsw _ _ _ h32)))))
        _ = (A0 * B0) * ((A1 * B1) * ((A2 * B2) * (A3 * B3))) := by simp only [Matrix.mul_assoc]
    exact hreord
      (1 + (if s 0 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 0))
      (1 + (if s 1 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 1))
      (1 + (if s 2 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 2))
      (1 + (if s 3 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 3))
      (1 + (if t 0 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 0))
      (1 + (if t 1 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 1))
      (1 + (if t 2 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 2))
      (1 + (if t 3 then (-1 : ℂ) else 1) • pauli5Mat (stabGen 3))
      (hcomm (s 3) (t 0) 3 0) (hcomm (s 2) (t 0) 2 0) (hcomm (s 1) (t 0) 1 0)
      (hcomm (s 3) (t 1) 3 1) (hcomm (s 2) (t 1) 2 1) (hcomm (s 3) (t 2) 3 2)
  rw [hrearr]
  rw [hfac_mul (s 0) (t 0) 0, hfac_mul (s 1) (t 1) 1, hfac_mul (s 2) (t 2) 2, hfac_mul (s 3) (t 3) 3]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    exact congrArg (· • _) (by norm_num)
  · rw [ite_eq_right hst]
    have ⟨i, hi⟩ : ∃ i : Fin 4, s i ≠ t i := by
      by_contra hall; push Not at hall; exact hst (funext hall)
    fin_cases i
    · change s 0 ≠ t 0 at hi; rw [ite_eq_right hi, zero_mul, smul_zero]
    · change s 1 ≠ t 1 at hi; rw [ite_eq_right hi, zero_mul, mul_zero, smul_zero]
    · change s 2 ≠ t 2 at hi; rw [ite_eq_right hi, zero_mul, mul_zero, mul_zero, smul_zero]
    · change s 3 ≠ t 3 at hi; rw [ite_eq_right hi, mul_zero, mul_zero, mul_zero, smul_zero]

lemma projSyn_sum_one : ∑ s : Fin 4 → Bool, projSyn s = 1 := by
  let e : (Fin 4 → Bool) ≃ Bool × Bool × Bool × Bool :=
    { toFun := fun s => (s 0, s 1, s 2, s 3)
      invFun := fun ⟨b0, b1, b2, b3⟩ => ![b0, b1, b2, b3]
      left_inv := fun s => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  let M (b : Bool) (i : Fin 4) : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ :=
    1 + (if b then (-1 : ℂ) else 1) • pauli5Mat (stabGen i)
  have hM2 : ∀ i : Fin 4, M true i + M false i = (2 : ℂ) • 1 := fun i => by
    simp only [M, ↓reduceIte, Bool.false_eq_true, neg_smul, one_smul, two_smul]; abel
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  change ∑ b0 : Bool, ∑ p : Bool × Bool × Bool,
    (16 : ℂ)⁻¹ • (M b0 0 * (M p.1 1 * (M p.2.1 2 * M p.2.2 3))) = 1
  simp_rw [Fintype.sum_prod_type]
  have h3 : ∀ b0 b1 b2 : Bool,
      ∑ b3 : Bool, (16 : ℂ)⁻¹ • (M b0 0 * (M b1 1 * (M b2 2 * M b3 3))) =
      ((16 : ℂ)⁻¹ * 2) • (M b0 0 * (M b1 1 * M b2 2)) := fun b0 b1 b2 => by
    rw [← Finset.smul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_bool,
        hM2 3, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
  simp_rw [h3]
  have h2 : ∀ b0 b1 : Bool,
      ∑ b2 : Bool, ((16 : ℂ)⁻¹ * 2) • (M b0 0 * (M b1 1 * M b2 2)) =
      ((16 : ℂ)⁻¹ * 4) • (M b0 0 * M b1 1) := fun b0 b1 => by
    rw [← Finset.smul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_bool, hM2 2,
        Matrix.mul_smul, mul_one, Matrix.mul_smul, smul_smul]; norm_num
  simp_rw [h2]
  have h1 : ∀ b0 : Bool,
      ∑ b1 : Bool, ((16 : ℂ)⁻¹ * 4) • (M b0 0 * M b1 1) =
      ((16 : ℂ)⁻¹ * 8) • M b0 0 := fun b0 => by
    rw [← Finset.smul_sum, ← Finset.mul_sum, Fintype.sum_bool, hM2 1,
        Matrix.mul_smul, mul_one, smul_smul]; norm_num
  simp_rw [h1]
  rw [← Finset.smul_sum, Fintype.sum_bool, hM2 0, smul_smul]; norm_num

lemma projSyn_mul_pauli5Mat (s : Fin 4 → Bool) (Q : Pauli5) :
    projSyn s * pauli5Mat Q = pauli5Mat Q * projSyn (fun l => xor (s l) (syn Q l)) := by
  have hfac : ∀ (b : Bool) (i : Fin 4),
      (1 + (if b then (-1 : ℂ) else 1) • pauli5Mat (stabGen i)) * pauli5Mat Q =
      pauli5Mat Q * (1 + (if xor b (syn Q i) then (-1 : ℂ) else 1) • pauli5Mat (stabGen i)) := by
    intro b i
    have hcomm := pauli5Mat_comm (stabGen i) Q
    have hsym : symp5 (stabGen i) Q = symp5 Q (stabGen i) := by
      have : ∀ a b : Pauli, pauliAnticomm a b = pauliAnticomm b a := by
        intro a b; cases a <;> cases b <;> rfl
      simp [symp5, this]
    rw [hsym] at hcomm
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hcomm,
      smul_smul, syn]
    have hbool : ∀ (a c : Bool), ((if a then (-1 : ℂ) else 1) * (if c then (-1 : ℂ) else 1)) =
        if xor a c then (-1 : ℂ) else 1 := fun a c => by cases a <;> cases c <;> norm_num
    congr 2
    exact hbool b (symp5 Q (stabGen i))
  unfold projSyn
  rw [Matrix.smul_mul, Matrix.mul_smul]
  refine congrArg ((16 : ℂ)⁻¹ • ·) ?_
  have hpush : ∀ (A0 A1 A2 A3 B0 B1 B2 B3 P : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ),
      A3 * P = P * B3 → A2 * P = P * B2 → A1 * P = P * B1 → A0 * P = P * B0 →
      A0 * (A1 * (A2 * A3)) * P = P * (B0 * (B1 * (B2 * B3))) := by
    intro A0 A1 A2 A3 B0 B1 B2 B3 P h3 h2 h1 h0
    rw [Matrix.mul_assoc A0, Matrix.mul_assoc A1, Matrix.mul_assoc A2, h3,
        ← Matrix.mul_assoc A2, h2, Matrix.mul_assoc P B2 B3,
        ← Matrix.mul_assoc A1, h1, Matrix.mul_assoc P B1,
        ← Matrix.mul_assoc A0, h0, Matrix.mul_assoc P B0]
  exact hpush _ _ _ _ _ _ _ _ _ (hfac (s 3) 3) (hfac (s 2) 2) (hfac (s 1) 1) (hfac (s 0) 0)

lemma stabGen_mul_projSyn_zero (i : Fin 4) :
    pauli5Mat (stabGen i) * projSyn (fun _ => false) = projSyn (fun _ => false) := by
  have hfix : ∀ i : Fin 4,
      pauli5Mat (stabGen i) * (1 + (1 : ℂ) • pauli5Mat (stabGen i)) =
      1 + (1 : ℂ) • pauli5Mat (stabGen i) := by
    intro i; simp [mul_add, pauli5Mat_mul_self, add_comm]
  have hcomm : ∀ i j : Fin 4,
      pauli5Mat (stabGen i) * (1 + (1 : ℂ) • pauli5Mat (stabGen j)) =
      (1 + (1 : ℂ) • pauli5Mat (stabGen j)) * pauli5Mat (stabGen i) := by
    intro i j; simp [mul_add, add_mul, stabGen_mat_comm i j]
  unfold projSyn
  rw [Matrix.mul_smul]
  refine congrArg ((16 : ℂ)⁻¹ • ·) ?_
  have h01 : ∀ (P A0 A1 A2 A3 : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ),
      P * A0 = A0 → P * (A0 * (A1 * (A2 * A3))) = A0 * (A1 * (A2 * A3)) := fun _ _ _ _ _ h => by
    rw [← Matrix.mul_assoc, h]
  have h1 : ∀ (P A0 A1 A2 A3 : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ),
      P * A0 = A0 * P → P * A1 = A1 → P * (A0 * (A1 * (A2 * A3))) = A0 * (A1 * (A2 * A3)) :=
    fun P A0 A1 _ _ hc h => by rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, ← Matrix.mul_assoc P A1, h]
  have h2 : ∀ (P A0 A1 A2 A3 : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ),
      P * A0 = A0 * P → P * A1 = A1 * P → P * A2 = A2 →
      P * (A0 * (A1 * (A2 * A3))) = A0 * (A1 * (A2 * A3)) :=
    fun P A0 A1 A2 _ hc0 hc1 h => by
      rw [← Matrix.mul_assoc, hc0, Matrix.mul_assoc, ← Matrix.mul_assoc P A1, hc1,
          Matrix.mul_assoc, ← Matrix.mul_assoc P A2, h]
  have h3 : ∀ (P A0 A1 A2 A3 : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ),
      P * A0 = A0 * P → P * A1 = A1 * P → P * A2 = A2 * P → P * A3 = A3 →
      P * (A0 * (A1 * (A2 * A3))) = A0 * (A1 * (A2 * A3)) :=
    fun P A0 A1 A2 A3 hc0 hc1 hc2 h => by
      rw [← Matrix.mul_assoc, hc0, Matrix.mul_assoc, ← Matrix.mul_assoc P A1, hc1,
          Matrix.mul_assoc, ← Matrix.mul_assoc P A2, hc2, Matrix.mul_assoc, h]
  simp only [Bool.false_eq_true, ↓reduceIte]
  fin_cases i
  · exact h01 _ _ _ _ _ (hfix 0)
  · exact h1 _ _ _ _ _ (hcomm 1 0) (hfix 1)
  · exact h2 _ _ _ _ _ (hcomm 2 0) (hcomm 2 1) (hfix 2)
  · exact h3 _ _ _ _ _ (hcomm 3 0) (hcomm 3 1) (hcomm 3 2) (hfix 3)

/-- Projector onto the `|0_L⟩` state: `Π₀ = ((1 + Z̄)/2) Π_Q`. -/
noncomputable def projCode0 : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • (1 + pauli5Mat Zbar) * projSyn (fun _ => false)

lemma projCode0_trace : projCode0.trace = 1 := by
  have hexp : projCode0 =
      ((32 : ℂ)⁻¹) • ∑ p : (Fin 4 → Bool) × Bool,
        stabProdMat4 p.1 * (if p.2 then pauli5Mat Zbar else 1) := by
    unfold projCode0 projSyn
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show (2 : ℂ)⁻¹ * (16 : ℂ)⁻¹ = (32 : ℂ)⁻¹ by norm_num]
    refine congrArg ((32 : ℂ)⁻¹ • ·) ?_
    let e : ((Fin 4 → Bool) × Bool) ≃ Bool × Bool × Bool × Bool × Bool :=
      { toFun := fun ⟨c, z⟩ => (c 0, c 1, c 2, c 3, z)
        invFun := fun ⟨c0, c1, c2, c3, z⟩ => (![c0, c1, c2, c3], z)
        left_inv := fun ⟨c, z⟩ => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
        right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
    have hsum_eq : (∑ p : (Fin 4 → Bool) × Bool,
        stabProdMat4 p.1 * (if p.2 then pauli5Mat Zbar else 1)) =
      ((1 + pauli5Mat (stabGen 0)) * ((1 + pauli5Mat (stabGen 1)) *
        ((1 + pauli5Mat (stabGen 2)) * (1 + pauli5Mat (stabGen 3))))) * (1 + pauli5Mat Zbar) := by
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      dsimp only [e, Equiv.coe_fn_symm_mk]
      have hfac : ∀ (X : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ),
          ∑ z : Bool, X * (if z then pauli5Mat Zbar else 1) = X * (1 + pauli5Mat Zbar) := fun X => by
        rw [Fintype.sum_bool]; simp [mul_add, add_comm]
      have hg : ∀ (b0 b1 b2 b3 : Bool),
          ∑ z : Bool, stabProdMat4 ![b0, b1, b2, b3] * (if z then pauli5Mat Zbar else 1) =
          stabProdMat4 ![b0, b1, b2, b3] * (1 + pauli5Mat Zbar) := fun _ _ _ _ => hfac _
      simp_rw [hg, ← Finset.sum_mul]
      refine congrArg (· * (1 + pauli5Mat Zbar)) ?_
      have hsp3 : ∀ b0 b1 b2 : Bool,
          ∑ b3 : Bool, stabProdMat4 ![b0, b1, b2, b3] =
          (if b0 then pauli5Mat (stabGen 0) else 1) *
          ((if b1 then pauli5Mat (stabGen 1) else 1) *
          ((if b2 then pauli5Mat (stabGen 2) else 1) * (1 + pauli5Mat (stabGen 3)))) := fun b0 b1 b2 => by
        rw [Fintype.sum_bool, add_comm]
        cases b0 <;> cases b1 <;> cases b2 <;>
          simp only [stabProdMat4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add]
      simp_rw [hsp3]
      have hsp2 : ∀ b0 b1 : Bool,
          ∑ b2 : Bool, (if b0 then pauli5Mat (stabGen 0) else 1) *
            ((if b1 then pauli5Mat (stabGen 1) else 1) *
            ((if b2 then pauli5Mat (stabGen 2) else 1) * (1 + pauli5Mat (stabGen 3)))) =
          (if b0 then pauli5Mat (stabGen 0) else 1) *
          ((if b1 then pauli5Mat (stabGen 1) else 1) *
          ((1 + pauli5Mat (stabGen 2)) * (1 + pauli5Mat (stabGen 3)))) := fun b0 b1 => by
        rw [Fintype.sum_bool, add_comm]
        cases b0 <;> cases b1 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul] <;>
          abel
      simp_rw [hsp2]
      have hsp1 : ∀ b0 : Bool,
          ∑ b1 : Bool, (if b0 then pauli5Mat (stabGen 0) else 1) *
            ((if b1 then pauli5Mat (stabGen 1) else 1) *
            ((1 + pauli5Mat (stabGen 2)) * (1 + pauli5Mat (stabGen 3)))) =
          (if b0 then pauli5Mat (stabGen 0) else 1) *
          ((1 + pauli5Mat (stabGen 1)) *
          ((1 + pauli5Mat (stabGen 2)) * (1 + pauli5Mat (stabGen 3)))) := fun b0 => by
        rw [Fintype.sum_bool, add_comm]
        cases b0 <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul] <;>
          abel
      simp_rw [hsp1]
      rw [Fintype.sum_bool, add_comm]
      simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, Matrix.add_mul]
    rw [hsum_eq]
    have hcZ : ∀ i : Fin 4, (1 + pauli5Mat Zbar) * (1 + pauli5Mat (stabGen i)) =
        (1 + pauli5Mat (stabGen i)) * (1 + pauli5Mat Zbar) := fun i => by
      simp only [mul_add, add_mul, one_mul, mul_one, Zbar_mat_comm_stabGen i]; abel
    have hmove : ∀ (A0 A1 A2 A3 Z : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ),
        Z * A0 = A0 * Z → Z * A1 = A1 * Z → Z * A2 = A2 * Z → Z * A3 = A3 * Z →
        Z * (A0 * (A1 * (A2 * A3))) = (A0 * (A1 * (A2 * A3))) * Z :=
      fun A0 A1 A2 A3 Z h0 h1 h2 h3 => by
        rw [← Matrix.mul_assoc, h0, Matrix.mul_assoc, ← Matrix.mul_assoc Z A1, h1,
            Matrix.mul_assoc, ← Matrix.mul_assoc Z A2, h2, Matrix.mul_assoc, h3]
        simp only [Matrix.mul_assoc]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    exact hmove _ _ _ _ _ (hcZ 0) (hcZ 1) (hcZ 2) (hcZ 3)
  rw [hexp, trace_smul, smul_eq_mul, trace_sum]
  rw [Finset.sum_eq_single (fun _ => false, false)]
  · simp [stabProdMat4, trace_one]
  · intro ⟨c, z⟩ _ hne
    obtain ⟨ωc, hωc, hmc⟩ := stabProdMat4_eq_phase c
    rw [hmc]
    have hz_eq : (if z then pauli5Mat Zbar else 1) = pauli5Mat (if z then Zbar else pauli5I) := by
      cases z <;> simp [pauli5Mat_I]
    rw [hz_eq, Matrix.smul_mul, pauli5Mat_mul, smul_smul, trace_smul, smul_eq_mul, pauli5Mat_trace]
    have hneq : pauli5Mul (stabProd4 c) (if z then Zbar else pauli5I) ≠ pauli5I := by
      intro heq
      have hsp := (span6_eq_I_iff (c, false, z)).mp (by
        simpa [span6, pauli5Mul_I_left] using heq)
      exact hne (by cases hsp; rfl)
    simp [hneq]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma exists_unit_fixed_vec {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℂ) (hP : P ≠ 0)
    (A : Fin 4 → Matrix α α ℂ) (hA : ∀ k, A k * P = P)
    (B : Matrix α α ℂ) (hB : B * P = P) :
    ∃ v₀ : α → ℂ,
      (star v₀ ⬝ᵥ v₀ = 1) ∧
      (∀ k : Fin 4, (A k).mulVec v₀ = v₀) ∧
      B.mulVec v₀ = v₀ := by
  have ⟨i, j, hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hP (by ext i j; exact hall i j)
  let w : α → ℂ := P.mulVec (Pi.single j 1)
  have hw_ne : w ≠ 0 := by
    intro h; apply hij
    have := congr_fun h i
    simpa [w, mulVec, dotProduct] using this
  have hnorm_pos : 0 < (star w ⬝ᵥ w).re := by
    have ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_ne (funext hall)
    have hre : (star w ⬝ᵥ w).re = ∑ m, ‖w m‖ ^ 2 := by
      simp [dotProduct, Complex.conj_mul', Complex.re_sum, ← Complex.ofReal_pow]
    rw [hre]
    exact Finset.sum_pos' (fun m _ => sq_nonneg _) ⟨k, Finset.mem_univ k, by positivity⟩
  have hww_im : (star w ⬝ᵥ w).im = 0 := by
    simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_sum]
  let r : ℝ := Real.sqrt (star w ⬝ᵥ w).re
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
  have hww : star w ⬝ᵥ w = ((r ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [r, Real.sq_sqrt hnorm_pos.le]
    · rw [Complex.ofReal_im, hww_im]
  let v₀ : α → ℂ := ((r⁻¹ : ℝ) : ℂ) • w
  refine ⟨v₀, ?_, ?_, ?_⟩
  · simp only [v₀, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, hww]
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    push_cast; field_simp
  · intro k
    simp only [v₀, mulVec_smul, w, mulVec_mulVec, hA k]
  · simp only [v₀, mulVec_smul, w, mulVec_mulVec, hB]

private lemma stabGen_mul_projCode0 (k : Fin 4) :
    pauli5Mat (stabGen k) * projCode0 = projCode0 := by
  unfold projCode0
  rw [Matrix.smul_mul, Matrix.mul_smul]
  refine congrArg ((2 : ℂ)⁻¹ • ·) ?_
  have hcomm : pauli5Mat (stabGen k) * (1 + pauli5Mat Zbar) =
      (1 + pauli5Mat Zbar) * pauli5Mat (stabGen k) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Zbar_mat_comm_stabGen k]
  rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, stabGen_mul_projSyn_zero k]

private lemma Zbar_mul_projCode0 : pauli5Mat Zbar * projCode0 = projCode0 := by
  unfold projCode0
  rw [Matrix.smul_mul, Matrix.mul_smul]
  refine congrArg ((2 : ℂ)⁻¹ • ·) ?_
  rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, pauli5Mat_mul_self, add_comm]

/-- Existence of the logical `|0_L⟩` basis vector in the `[[5,1,3]]` code space. -/
lemma exists_logical_zero :
    ∃ v₀ : (Fin 5 → Fin 2) → ℂ,
      (star v₀ ⬝ᵥ v₀ = 1) ∧
      (∀ i : Fin 4, (pauli5Mat (stabGen i)).mulVec v₀ = v₀) ∧
      (pauli5Mat Zbar).mulVec v₀ = v₀ :=
  exists_unit_fixed_vec projCode0
    (by intro h; have := projCode0_trace; rw [h, trace_zero] at this; norm_num at this)
    (fun k => pauli5Mat (stabGen k)) stabGen_mul_projCode0
    (pauli5Mat Zbar) Zbar_mul_projCode0

/-- Chosen logical zero vector `|0_L⟩`. -/
noncomputable def logZero : (Fin 5 → Fin 2) → ℂ := Classical.choose exists_logical_zero

/-- Logical one vector `|1_L⟩ = X̄ |0_L⟩`. -/
noncomputable def logOne : (Fin 5 → Fin 2) → ℂ := (pauli5Mat Xbar).mulVec logZero

lemma logZero_norm : star logZero ⬝ᵥ logZero = 1 := (Classical.choose_spec exists_logical_zero).1

lemma logZero_stab (i : Fin 4) : (pauli5Mat (stabGen i)).mulVec logZero = logZero :=
  (Classical.choose_spec exists_logical_zero).2.1 i

lemma logZero_Zbar : (pauli5Mat Zbar).mulVec logZero = logZero :=
  (Classical.choose_spec exists_logical_zero).2.2

lemma logOne_norm : star logOne ⬝ᵥ logOne = 1 := by
  have : star logOne ⬝ᵥ logOne =
      star logZero ⬝ᵥ ((pauli5Mat Xbar)ᴴ * pauli5Mat Xbar).mulVec logZero := by
    simp [logOne, star_mulVec, dotProduct_mulVec, vecMul_mulVec]
  rw [this, pauli5Mat_conjTranspose, pauli5Mat_mul_self, one_mulVec, logZero_norm]

lemma logZero_dot_logOne : star logZero ⬝ᵥ logOne = 0 := by
  have h1 : star logZero ⬝ᵥ logOne = star logZero ⬝ᵥ (pauli5Mat Zbar * pauli5Mat Xbar).mulVec logZero := by
    have : star logZero ⬝ᵥ (pauli5Mat Zbar).mulVec logOne =
        star ((pauli5Mat Zbar)ᴴ.mulVec logZero) ⬝ᵥ logOne := by
      rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
    rw [pauli5Mat_conjTranspose, logZero_Zbar] at this
    rw [← this, logOne, mulVec_mulVec]
  have h2 : star logZero ⬝ᵥ (pauli5Mat Zbar * pauli5Mat Xbar).mulVec logZero =
      -(star logZero ⬝ᵥ logOne) := by
    have : pauli5Mat Zbar * pauli5Mat Xbar = -(pauli5Mat Xbar * pauli5Mat Zbar) := by
      rw [Xbar_mat_anticomm_Zbar]; simp
    rw [this, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, logZero_Zbar]; rfl
  linear_combination (h1.trans h2) / 2

lemma logOne_stab (i : Fin 4) : (pauli5Mat (stabGen i)).mulVec logOne = logOne := by
  rw [logOne, mulVec_mulVec, ← Xbar_mat_comm_stabGen i, ← mulVec_mulVec, logZero_stab i]

lemma logOne_Zbar : (pauli5Mat Zbar).mulVec logOne = -logOne := by
  rw [logOne, mulVec_mulVec, show pauli5Mat Zbar * pauli5Mat Xbar = -(pauli5Mat Xbar * pauli5Mat Zbar) by
    rw [Xbar_mat_anticomm_Zbar]; simp, neg_mulVec, ← mulVec_mulVec, logZero_Zbar]

/-- Encoding isometry `V : ℂ² → (ℂ²)^{⊗5}` mapping `|b⟩ ↦ |b_L⟩`. -/
noncomputable def encV1 : Matrix (Fin 5 → Fin 2) (Fin 2) ℂ :=
  Matrix.of fun y b => if b = 0 then logZero y else logOne y

lemma encV1_isometry : encV1ᴴ * encV1 = 1 := by
  ext b₁ b₂
  fin_cases b₁ <;> fin_cases b₂ <;>
    simp only [Matrix.mul_apply, conjTranspose_apply, encV1, of_apply, Matrix.one_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  · simpa [dotProduct] using logZero_norm
  · simpa [dotProduct] using logZero_dot_logOne
  · have := congr_arg star logZero_dot_logOne
    simpa [dotProduct, star_sum, star_mul', star_star, mul_comm] using this
  · simpa [dotProduct] using logOne_norm

lemma stabGen_mul_encV1 (i : Fin 4) : pauli5Mat (stabGen i) * encV1 = encV1 := by
  ext y b
  fin_cases b
  · simpa [Matrix.mul_apply, mulVec, dotProduct, encV1] using congr_fun (logZero_stab i) y
  · simpa [Matrix.mul_apply, mulVec, dotProduct, encV1] using congr_fun (logOne_stab i) y

lemma stabProdMat4_mul_encV1 (c : Fin 4 → Bool) : stabProdMat4 c * encV1 = encV1 := by
  have h : ∀ (b : Bool) (i : Fin 4),
      (if b then pauli5Mat (stabGen i) else 1) * encV1 = encV1 := by
    intro b i; cases b <;> simp [stabGen_mul_encV1]
  unfold stabProdMat4
  simp only [Matrix.mul_assoc, h]

lemma LbarMat_mul_encV1 (P : Pauli) : LbarMat P * encV1 = encV1 * pauliMat P := by
  have hX : pauli5Mat Xbar * encV1 = encV1 * pauliMat .X := by
    ext y b; fin_cases b
    · simp [Matrix.mul_apply, mulVec, dotProduct, encV1, pauliMat, Fin.sum_univ_two, logOne]
    · have h1 : (pauli5Mat Xbar).mulVec logOne = logZero := by
        rw [logOne, mulVec_mulVec, pauli5Mat_mul_self, one_mulVec]
      simpa [Matrix.mul_apply, mulVec, dotProduct, encV1, pauliMat, Fin.sum_univ_two] using
        congr_fun h1 y
  have hZ : pauli5Mat Zbar * encV1 = encV1 * pauliMat .Z := by
    ext y b; fin_cases b
    · simpa [Matrix.mul_apply, mulVec, dotProduct, encV1, pauliMat, Fin.sum_univ_two] using
        congr_fun logZero_Zbar y
    · simpa [Matrix.mul_apply, mulVec, dotProduct, encV1, pauliMat, Fin.sum_univ_two] using
        congr_fun logOne_Zbar y
  cases P
  · simp [LbarMat, pauliMat_I]
  · exact hX
  · simp only [LbarMat, Matrix.smul_mul, Matrix.mul_assoc, hZ]
    rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, ← Matrix.mul_smul]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  · exact hZ

lemma projSyn_mul_encV1 (s : Fin 4 → Bool) :
    projSyn s * encV1 = if s = (fun _ => false) then encV1 else 0 := by
  have h0 : projSyn (fun _ => false) * encV1 = encV1 := by
    have hfac : ∀ i : Fin 4,
        (1 + (1 : ℂ) • pauli5Mat (stabGen i)) * encV1 = (2 : ℂ) • encV1 := fun i => by
      rw [Matrix.add_mul, one_smul, stabGen_mul_encV1, Matrix.one_mul, two_smul]
    unfold projSyn
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.smul_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hfac 3]
    simp only [Matrix.mul_smul]
    rw [hfac 2]; simp only [Matrix.mul_smul]
    rw [hfac 1]; simp only [Matrix.mul_smul]
    rw [hfac 0]; simp only [smul_smul]; norm_num
  have hmul : projSyn s * encV1 = (projSyn s * projSyn (fun _ => false)) * encV1 := by
    rw [Matrix.mul_assoc, h0]
  rw [hmul, projSyn_mul_projSyn]
  split_ifs with h
  · rw [h, h0]
  · simp

/-- Existence of a unitary extension `W` of `encV1` mapping `(|ψ⟩ ⊗ |0000⟩) ↦ V|ψ⟩`. -/
lemma exists_unitary_ext_encV1 :
    ∃ W : Matrix (Fin 5 → Fin 2) (Fin 2 × (Fin 4 → Fin 2)) ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      ∀ b : Fin 2, ∀ y : Fin 5 → Fin 2, W y (b, fun _ => 0) = encV1 y b := by
  let E := EuclideanSpace ℂ (Fin 5 → Fin 2)
  let s : Set (Fin 2 × (Fin 4 → Fin 2)) := {(0, fun _ => 0), (1, fun _ => 0)}
  let v : Fin 2 × (Fin 4 → Fin 2) → E := fun p =>
    WithLp.toLp 2 (if p.1 = 0 then logZero else logOne)
  have hinner : ∀ x y : (Fin 5 → Fin 2) → ℂ,
      @inner ℂ E _ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = star x ⬝ᵥ y := by
    intro x y
    change (∑ i, y i * star (x i)) = ∑ i, star (x i) * y i
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hortho : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨p, hp⟩ ⟨q, hq⟩
    simp only [Set.domRestrict_apply, s, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq ⊢
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · simp only [↓reduceIte, v, hinner, logZero_norm]
    · simp only [Subtype.mk.injEq, Prod.mk.injEq, zero_ne_one, false_and, ↓reduceIte,
        v, one_ne_zero, hinner, logZero_dot_logOne]
    · simp only [Subtype.mk.injEq, Prod.mk.injEq, one_ne_zero, false_and, ↓reduceIte,
        v, zero_ne_one, hinner]
      have := congr_arg star logZero_dot_logOne
      simpa [dotProduct, star_sum, star_mul', star_star, mul_comm] using this
    · simp only [↓reduceIte, v, one_ne_zero, hinner, logOne_norm]
  have hcard : Module.finrank ℂ E = Fintype.card (Fin 2 × (Fin 4 → Fin 2)) := by
    simp [E, Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 5 → Fin 2) ℂ).toBasis]
  obtain ⟨B, hB⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let W : Matrix (Fin 5 → Fin 2) (Fin 2 × (Fin 4 → Fin 2)) ℂ :=
    Matrix.of fun y p => (B p).ofLp y
  have hWW1 : Wᴴ * W = 1 := by
    ext p q
    simp only [Matrix.mul_apply, conjTranspose_apply, W, of_apply, Matrix.one_apply]
    have h := (orthonormal_iff_ite.mp B.orthonormal) p q
    rw [show @inner ℂ E _ (B p) (B q) = ∑ y, star ((B p).ofLp y) * (B q).ofLp y from
      hinner (B p).ofLp (B q).ofLp] at h
    exact h
  have hWW2 : W * Wᴴ = 1 := by
    let e : (Fin 5 → Fin 2) ≃ Fin 2 × (Fin 4 → Fin 2) :=
      Fintype.equivOfCardEq (by simp)
    have h1 : (Matrix.reindex (Equiv.refl _) e.symm W)ᴴ *
        (Matrix.reindex (Equiv.refl _) e.symm W) = 1 := by
      ext p q
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.reindex_apply, Matrix.one_apply] using
        congr_fun (congr_fun hWW1 (e p)) (e q)
    have h2 := mul_eq_one_comm.mp h1
    ext y₁ y₂
    have h2' := congr_fun (congr_fun h2 y₁) y₂
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.reindex_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.symm_symm, Matrix.one_apply] at h2' ⊢
    rwa [← e.sum_comp]
  refine ⟨W, hWW1, hWW2, fun b y => ?_⟩
  have hmem : (b, fun _ : Fin 4 => (0 : Fin 2)) ∈ s := by
    fin_cases b <;> simp [s]
  have heq := hB (b, fun _ => 0) hmem
  have := congr_fun (congr_arg WithLp.ofLp heq) y
  fin_cases b <;> simpa [W, v, encV1] using this

/-- Chosen unitary extension `W` of `encV1`. -/
noncomputable def decW1 : Matrix (Fin 5 → Fin 2) (Fin 2 × (Fin 4 → Fin 2)) ℂ :=
  Classical.choose exists_unitary_ext_encV1

lemma decW1_conj_mul : decW1ᴴ * decW1 = 1 := (Classical.choose_spec exists_unitary_ext_encV1).1
lemma decW1_mul_conj : decW1 * decW1ᴴ = 1 := (Classical.choose_spec exists_unitary_ext_encV1).2.1
lemma decW1_zero (b : Fin 2) (y : Fin 5 → Fin 2) : decW1 y (b, fun _ => 0) = encV1 y b :=
  (Classical.choose_spec exists_unitary_ext_encV1).2.2 b y

lemma decW1_conj_mul_encV1 :
    decW1ᴴ * encV1 = Matrix.of fun (b', a) b => if a = (fun _ => 0) ∧ b' = b then 1 else 0 := by
  ext ⟨b', a⟩ b
  have hcol : ∀ y, encV1 y b = decW1 y (b, fun _ => 0) := fun y => (decW1_zero b y).symm
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, hcol]
  have h := congr_fun (congr_fun decW1_conj_mul (b', a)) (b, fun _ => 0)
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at h
  convert h using 1
  simp [and_comm]

/-- Level-1 decoder Kraus operators, indexed by syndrome `s` and 4-qubit ancilla `a`. -/
noncomputable def dec1Kraus (sa : (Fin 4 → Bool) × (Fin 4 → Fin 2)) :
    Matrix (Fin 2) (Fin 5 → Fin 2) ℂ :=
  Matrix.of fun b' y => (decW1ᴴ * pauli5Mat (corr sa.1) * projSyn sa.1) (b', sa.2) y

lemma dec1Kraus_TP : ∑ sa, (dec1Kraus sa)ᴴ * dec1Kraus sa = 1 := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ s : Fin 4 → Bool,
      ∑ a : Fin 4 → Fin 2, (dec1Kraus (s, a))ᴴ * dec1Kraus (s, a) = projSyn s := by
    intro s
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, dec1Kraus, of_apply]
    rw [Finset.sum_comm]
    have hsum :
        ∑ b' : Fin 2, ∑ a : Fin 4 → Fin 2,
          star ((decW1ᴴ * pauli5Mat (corr s) * projSyn s) (b', a) y₁) *
          (decW1ᴴ * pauli5Mat (corr s) * projSyn s) (b', a) y₂ =
        ((decW1ᴴ * pauli5Mat (corr s) * projSyn s)ᴴ *
          (decW1ᴴ * pauli5Mat (corr s) * projSyn s)) y₁ y₂ := by
      let A := decW1ᴴ * pauli5Mat (corr s) * projSyn s
      exact (Fintype.sum_prod_type (fun p : Fin 2 × (Fin 4 → Fin 2) => Aᴴ y₁ p * A p y₂)).symm
    change (∑ b' : Fin 2, ∑ a : Fin 4 → Fin 2,
      star ((decW1ᴴ * pauli5Mat (corr s) * projSyn s) (b', a) y₁) *
      (decW1ᴴ * pauli5Mat (corr s) * projSyn s) (b', a) y₂) = projSyn s y₁ y₂
    have hcalc : (decW1ᴴ * pauli5Mat (corr s) * projSyn s)ᴴ *
        (decW1ᴴ * pauli5Mat (corr s) * projSyn s) = projSyn s := by
      have hcalc_gen : ∀ (P U : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ)
          (W : Matrix (Fin 5 → Fin 2) (Fin 2 × (Fin 4 → Fin 2)) ℂ),
          Pᴴ = P → Uᴴ = U → W * Wᴴ = 1 → U * U = 1 → P * P = P →
          (Wᴴ * U * P)ᴴ * (Wᴴ * U * P) = P := fun P U W hP hU hWW hUU hPP => by
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hP, hU]
        calc P * (U * W) * (Wᴴ * U * P)
            = P * U * (W * Wᴴ) * U * P := by simp only [Matrix.mul_assoc]
          _ = P * (U * U) * P := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = P := by rw [hUU, Matrix.mul_one, hPP]
      exact hcalc_gen (projSyn s) (pauli5Mat (corr s)) decW1
        (projSyn_conjTranspose s) (pauli5Mat_conjTranspose _) decW1_mul_conj
        (pauli5Mat_mul_self _) (by rw [projSyn_mul_projSyn, ite_eq_left rfl])
    exact hsum.trans (congr_fun (congr_fun hcalc y₁) y₂)
  simp_rw [hinner]
  exact projSyn_sum_one

/-- Exact action of `dec1Kraus` on an error-corrupted encoded state:
`dec1Kraus (s, a) * Q * V = δ_{s, syn Q} · δ_{a, 0} · ω · P₁(Q)`. -/
lemma dec1Kraus_mul_pauli_encV1 (sa : (Fin 4 → Bool) × (Fin 4 → Fin 2)) (Q : Pauli5) :
    ∃ ω : ℂ, ω * star ω = 1 ∧
      dec1Kraus sa * pauli5Mat Q * encV1 =
      if sa.1 = syn Q ∧ sa.2 = (fun _ => 0) then ω • pauliMat (P1 Q) else 0 := by
  obtain ⟨ω, c, hω, hdec⟩ := pauli5_corr_mul_eq Q
  refine ⟨ω, hω, ?_⟩
  ext b' b
  have hproj : projSyn sa.1 * pauli5Mat Q * encV1 =
      if sa.1 = syn Q then pauli5Mat Q * encV1 else 0 := by
    rw [projSyn_mul_pauli5Mat, Matrix.mul_assoc, projSyn_mul_encV1]
    have hiff : (fun l => xor (sa.1 l) (syn Q l)) = (fun _ => false) ↔ sa.1 = syn Q := by
      constructor
      · intro h; funext l; have := congr_fun h l
        cases h1 : sa.1 l <;> cases h2 : syn Q l <;> simp [h1, h2] at this ⊢
      · intro h; rw [h]; funext l; exact Bool.xor_self _
    by_cases h1 : sa.1 = syn Q
    · rw [ite_eq_left (hiff.mpr h1), ite_eq_left h1]
    · rw [ite_eq_right (fun h => h1 (hiff.mp h)), ite_eq_right h1, Matrix.mul_zero]
  simp only [dec1Kraus]
  have hM : (decW1ᴴ * pauli5Mat (corr sa.1) * projSyn sa.1) * (pauli5Mat Q * encV1) =
      if sa.1 = syn Q then
        ω • Matrix.of fun (b₁, a₁) b₂ => if a₁ = (fun _ => 0) then pauliMat (P1 Q) b₁ b₂ else 0
      else 0 := by
    rw [Matrix.mul_assoc (decW1ᴴ * pauli5Mat (corr sa.1)) (projSyn sa.1),
        ← Matrix.mul_assoc (projSyn sa.1), hproj]
    by_cases hs : sa.1 = syn Q
    · rw [ite_eq_left hs, ite_eq_left hs, hs,
          Matrix.mul_assoc decW1ᴴ, ← Matrix.mul_assoc (pauli5Mat (corr (syn Q))),
          hdec, Matrix.smul_mul, Matrix.mul_smul]
      refine congrArg (ω • ·) ?_
      rw [Matrix.mul_assoc (stabProdMat4 c), LbarMat_mul_encV1,
          ← Matrix.mul_assoc (stabProdMat4 c), stabProdMat4_mul_encV1,
          ← Matrix.mul_assoc decW1ᴴ, decW1_conj_mul_encV1]
      ext ⟨b₁, a₁⟩ b₂
      simp only [Matrix.mul_apply, of_apply, Fin.sum_univ_two]
      by_cases ha : a₁ = (fun _ => 0) <;> fin_cases b₁ <;> simp [ha]
    · rw [ite_eq_right hs, ite_eq_right hs, Matrix.mul_zero]
  have hrow := congr_fun (congr_fun hM (b', sa.2)) b
  have hlhs : (Matrix.of (fun b' y => (decW1ᴴ * pauli5Mat (corr sa.1) * projSyn sa.1) (b', sa.2) y) *
      (pauli5Mat Q * encV1)) b' b =
      ((decW1ᴴ * pauli5Mat (corr sa.1) * projSyn sa.1) * (pauli5Mat Q * encV1)) (b', sa.2) b := by
    simp [Matrix.mul_apply]
  rw [Matrix.mul_assoc, hlhs, hrow]
  by_cases h1 : sa.1 = syn Q <;> by_cases h2 : sa.2 = (fun _ => 0) <;> simp [h1, h2]

/-- Level-1 trace-preserving decoder channel `Dec₁ : M_{32}(ℂ) → M_2(ℂ)`. -/
noncomputable def dec1 :
    Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun σ := ∑ sa, dec1Kraus sa * σ * (dec1Kraus sa)ᴴ
  map_add' σ₁ σ₂ := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c σ := by simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]

/-- Exact Pauli-frame action of `Dec₁` with an arbitrary reference system `γ`. -/
lemma onRight_dec1_pauli_encV1 {γ : Type*} [Fintype γ] [DecidableEq γ] (Q : Pauli5)
    (ρ : Matrix (γ × Fin 2) (γ × Fin 2) ℂ) :
    onRight dec1
      (tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1) * ρ *
        (tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1))ᴴ) =
    tensor (1 : Matrix γ γ ℂ) (pauliMat (P1 Q)) * ρ *
      (tensor (1 : Matrix γ γ ℂ) (pauliMat (P1 Q)))ᴴ := by
  have hterm : ∀ sa,
      tensor (1 : Matrix γ γ ℂ) (dec1Kraus sa) *
        (tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1) * ρ *
          (tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1))ᴴ) *
        (tensor (1 : Matrix γ γ ℂ) (dec1Kraus sa))ᴴ =
      if sa = (syn Q, fun _ => 0) then
        tensor (1 : Matrix γ γ ℂ) (pauliMat (P1 Q)) * ρ *
          (tensor (1 : Matrix γ γ ℂ) (pauliMat (P1 Q)))ᴴ
      else 0 := by
    intro sa
    obtain ⟨ω, hω, hdec⟩ := dec1Kraus_mul_pauli_encV1 sa Q
    have hmul : tensor (1 : Matrix γ γ ℂ) (dec1Kraus sa) *
          tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1) =
        tensor (1 : Matrix γ γ ℂ) (dec1Kraus sa * pauli5Mat Q * encV1) := by
      rw [tensor_mul, one_mul, Matrix.mul_assoc]
    have hcon : (tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1))ᴴ *
          (tensor (1 : Matrix γ γ ℂ) (dec1Kraus sa))ᴴ =
        (tensor (1 : Matrix γ γ ℂ) (dec1Kraus sa * pauli5Mat Q * encV1))ᴴ := by
      rw [← conjTranspose_mul, hmul]
    rw [show tensor (1 : Matrix γ γ ℂ) (dec1Kraus sa) *
          (tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1) * ρ *
            (tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1))ᴴ) *
          (tensor (1 : Matrix γ γ ℂ) (dec1Kraus sa))ᴴ =
        (tensor (1 : Matrix γ γ ℂ) (dec1Kraus sa) *
          tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1)) * ρ *
          ((tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1))ᴴ *
            (tensor (1 : Matrix γ γ ℂ) (dec1Kraus sa))ᴴ) by
      simp only [Matrix.mul_assoc]]
    rw [hmul, hcon, hdec]
    by_cases h : sa = (syn Q, fun _ => 0)
    · subst h
      simp only [and_self, ↓reduceIte, tensor_smul_right, conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm (star ω) ω, hω, one_smul]
    · have hne : ¬ (sa.1 = syn Q ∧ sa.2 = (fun _ => 0)) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
      simp only [ite_eq_right hne, ite_eq_right h]
      have hz : tensor (1 : Matrix γ γ ℂ) (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
        ext p q; simp [tensor_apply]
      rw [hz, Matrix.zero_mul, Matrix.zero_mul]
  ext ⟨g₁, b₁⟩ ⟨g₂, b₂⟩
  have hsum :
      onRight dec1
        (tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1) * ρ *
          (tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1))ᴴ) =
      ∑ sa, tensor (1 : Matrix γ γ ℂ) (dec1Kraus sa) *
        (tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1) * ρ *
          (tensor (1 : Matrix γ γ ℂ) (pauli5Mat Q * encV1))ᴴ) *
        (tensor (1 : Matrix γ γ ℂ) (dec1Kraus sa))ᴴ := by
    ext ⟨u₁, c₁⟩ ⟨u₂, c₂⟩
    simp only [onRight_apply, dec1, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
      Matrix.mul_apply, tensor_apply, conjTranspose_apply]
    refine Finset.sum_congr rfl fun sa _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u₂]
    · simp only [Matrix.one_apply_eq, mul_one]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [Finset.sum_eq_single u₁]
      · simp
      · intro g _ hg; simp [Matrix.one_apply_ne hg.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro g _ hg; simp [Matrix.one_apply_ne hg.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (syn Q, fun _ => 0)]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ## 3. Recursive concatenation on `CodeIdx ρ` (`|CodeIdx ρ| = 5^ρ`) -/

/-- Recursive qubit index tree of size `5^ρ`. -/
abbrev CodeIdx : ℕ → Type
  | 0 => Unit
  | ρ + 1 => Fin 5 × CodeIdx ρ

instance codeIdxFintype : ∀ ρ, Fintype (CodeIdx ρ)
  | 0 => inferInstanceAs (Fintype Unit)
  | ρ + 1 => @instFintypeProd (Fin 5) (CodeIdx ρ) _ (codeIdxFintype ρ)

instance codeIdxDecidableEq : ∀ ρ, DecidableEq (CodeIdx ρ)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | ρ + 1 => @instDecidableEqProd (Fin 5) (CodeIdx ρ) _ (codeIdxDecidableEq ρ)

lemma card_CodeIdx : ∀ ρ : ℕ, Fintype.card (CodeIdx ρ) = 5 ^ ρ
  | 0 => by simp [CodeIdx]
  | ρ + 1 => by simp [CodeIdx, Fintype.card_prod, card_CodeIdx ρ, pow_succ, mul_comm]

/-- Recursive logical error map `P_ρ : (CodeIdx ρ → Pauli) → Pauli`. -/
def Pconc : ∀ ρ : ℕ, (CodeIdx ρ → Pauli) → Pauli
  | 0, Q => Q ()
  | ρ + 1, Q => P1 (fun b : Fin 5 => Pconc ρ (fun i => Q (b, i)))

/-- Recursive encoding isometry `V_ρ : ℂ² → (ℂ²)^{⊗ CodeIdx ρ}`. -/
noncomputable def encV : ∀ ρ : ℕ, Matrix (CodeIdx ρ → Fin 2) (Fin 2) ℂ
  | 0 => Matrix.of fun f b => if f () = b then 1 else 0
  | ρ + 1 =>
    (Matrix.of fun (x : Fin 5 × CodeIdx ρ → Fin 2) (y : Fin 5 → Fin 2) =>
      ∏ b : Fin 5, encV ρ (fun i => x (b, i)) (y b)) * encV1

lemma encV_isometry : ∀ ρ : ℕ, (encV ρ)ᴴ * encV ρ = 1
  | 0 => by
    ext b₁ b₂
    simp only [encV, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (fun _ : Unit => b₁)]
    · simp [eq_comm]
    · intro f _ hf
      have : f () ≠ b₁ := fun h => hf (funext fun () => h)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | ρ + 1 => by
    have hprod :
        (Matrix.of fun (x : Fin 5 × CodeIdx ρ → Fin 2) (y : Fin 5 → Fin 2) =>
          ∏ b : Fin 5, encV ρ (fun i => x (b, i)) (y b))ᴴ *
        (Matrix.of fun (x : Fin 5 × CodeIdx ρ → Fin 2) (y : Fin 5 → Fin 2) =>
          ∏ b : Fin 5, encV ρ (fun i => x (b, i)) (y b)) = 1 := by
      let e : (Fin 5 × CodeIdx ρ → Fin 2) ≃ (Fin 5 → (CodeIdx ρ → Fin 2)) := Equiv.curry _ _ _
      ext y₁ y₂
      simp only [Matrix.mul_apply, conjTranspose_apply, of_apply]
      rw [← e.symm.sum_comp]
      change (∑ x : Fin 5 → CodeIdx ρ → Fin 2,
          star (∏ b : Fin 5, encV ρ (x b) (y₁ b)) * ∏ b : Fin 5, encV ρ (x b) (y₂ b)) =
        (1 : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ) y₁ y₂
      simp_rw [star_prod, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun b x => star (encV ρ x (y₁ b)) * encV ρ x (y₂ b))).symm.trans (by
        have hsub : ∀ b : Fin 5,
            ∑ x : CodeIdx ρ → Fin 2, star (encV ρ x (y₁ b)) * encV ρ x (y₂ b) =
            (1 : Matrix (Fin 2) (Fin 2) ℂ) (y₁ b) (y₂ b) := fun b => by
          simpa [Matrix.mul_apply, conjTranspose_apply] using
            congr_fun (congr_fun (encV_isometry ρ) (y₁ b)) (y₂ b)
        simp_rw [hsub]
        simpa [piTensorRect_apply] using congr_fun (congr_fun (piTensor_one (ι := Fin 5) (H := fun _ => Fin 2)) y₁) y₂)
    unfold encV
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ encV1, hprod, Matrix.one_mul,
      encV1_isometry]

/-- Recursive CPTP decoder index type and Kraus operators for `Dec_ρ`. -/
abbrev DecKrausIdx : ℕ → Type
  | 0 => Unit
  | ρ + 1 => ((Fin 4 → Bool) × (Fin 4 → Fin 2)) × (Fin 5 → DecKrausIdx ρ)

instance decKrausIdxFintype : ∀ ρ, Fintype (DecKrausIdx ρ)
  | 0 => inferInstanceAs (Fintype Unit)
  | ρ + 1 =>
    letI := decKrausIdxFintype ρ
    @instFintypeProd ((Fin 4 → Bool) × (Fin 4 → Fin 2)) (Fin 5 → DecKrausIdx ρ) _ _

/-- Kraus operators for `Dec_ρ : M_{2^(5^ρ)}(ℂ) → M_2(ℂ)`. -/
noncomputable def decKraus : ∀ ρ : ℕ, DecKrausIdx ρ → Matrix (Fin 2) (CodeIdx ρ → Fin 2) ℂ
  | 0, _ => Matrix.of fun b f => if b = f () then 1 else 0
  | ρ + 1, (sa, ks) =>
    dec1Kraus sa * Matrix.of fun (y : Fin 5 → Fin 2) (x : Fin 5 × CodeIdx ρ → Fin 2) =>
      ∏ b : Fin 5, decKraus ρ (ks b) (y b) (fun i => x (b, i))

lemma decKraus_TP : ∀ ρ : ℕ, ∑ k : DecKrausIdx ρ, (decKraus ρ k)ᴴ * decKraus ρ k = 1
  | 0 => by
    ext f₁ f₂
    simp only [Fintype.sum_unique, decKraus, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (f₁ ())]
    · have : (f₁ = f₂) ↔ f₁ () = f₂ () := ⟨fun h => congr_fun h (), fun h => funext fun () => h⟩
      simp [this]
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | ρ + 1 => by
    rw [Fintype.sum_prod_type]
    have hsub : ∀ (ks : Fin 5 → DecKrausIdx ρ),
        (Matrix.of fun (y : Fin 5 → Fin 2) (x : Fin 5 × CodeIdx ρ → Fin 2) =>
          ∏ b : Fin 5, decKraus ρ (ks b) (y b) (fun i => x (b, i)))ᴴ *
        (Matrix.of fun (y : Fin 5 → Fin 2) (x : Fin 5 × CodeIdx ρ → Fin 2) =>
          ∏ b : Fin 5, decKraus ρ (ks b) (y b) (fun i => x (b, i))) =
        Matrix.of fun x₁ x₂ =>
          ∏ b : Fin 5, ((decKraus ρ (ks b))ᴴ * decKraus ρ (ks b))
            (fun i => x₁ (b, i)) (fun i => x₂ (b, i)) := by
      intro ks; ext x₁ x₂
      simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, star_prod]
      have hpr : ∀ y : Fin 5 → Fin 2,
          (∏ b : Fin 5, star (decKraus ρ (ks b) (y b) (fun i => x₁ (b, i)))) *
          (∏ b : Fin 5, decKraus ρ (ks b) (y b) (fun i => x₂ (b, i))) =
          ∏ b : Fin 5, (star (decKraus ρ (ks b) (y b) (fun i => x₁ (b, i))) *
            decKraus ρ (ks b) (y b) (fun i => x₂ (b, i))) :=
        fun _ => (Finset.prod_mul_distrib).symm
      simp_rw [hpr]
      let g : Fin 5 → Fin 2 → ℂ := fun b y =>
        star (decKraus ρ (ks b) y (fun i => x₁ (b, i))) *
        decKraus ρ (ks b) y (fun i => x₂ (b, i))
      exact (Fintype.prod_sum g).symm
    have hsum_ks :
        ∑ ks : Fin 5 → DecKrausIdx ρ,
          (Matrix.of fun (y : Fin 5 → Fin 2) (x : Fin 5 × CodeIdx ρ → Fin 2) =>
            ∏ b : Fin 5, decKraus ρ (ks b) (y b) (fun i => x (b, i)))ᴴ *
          (Matrix.of fun (y : Fin 5 → Fin 2) (x : Fin 5 × CodeIdx ρ → Fin 2) =>
            ∏ b : Fin 5, decKraus ρ (ks b) (y b) (fun i => x (b, i))) = 1 := by
      simp_rw [hsub]
      ext x₁ x₂
      simp only [Matrix.sum_apply, of_apply]
      rw [← Fintype.prod_sum (fun b k =>
        ((decKraus ρ k)ᴴ * decKraus ρ k) (fun i => x₁ (b, i)) (fun i => x₂ (b, i)))]
      have h1 : ∀ b : Fin 5,
          ∑ k : DecKrausIdx ρ, ((decKraus ρ k)ᴴ * decKraus ρ k)
            (fun i => x₁ (b, i)) (fun i => x₂ (b, i)) =
          (1 : Matrix (CodeIdx ρ → Fin 2) (CodeIdx ρ → Fin 2) ℂ)
            (fun i => x₁ (b, i)) (fun i => x₂ (b, i)) := fun b => by
        simpa [Matrix.sum_apply] using congr_fun (congr_fun (decKraus_TP ρ) _) _
      simp_rw [h1]
      simp only [Matrix.one_apply]
      by_cases hx : x₁ = x₂
      · subst hx; simp
      · rw [if_neg hx]
        have ⟨⟨b, i⟩, hbi⟩ : ∃ p : Fin 5 × CodeIdx ρ, x₁ p ≠ x₂ p := by
          by_contra hall; push_neg at hall; exact hx (funext hall)
        refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
        have : (fun i => x₁ (b, i)) ≠ (fun i => x₂ (b, i)) := fun h => hbi (congr_fun h i)
        simp [this]
    let D (ks : Fin 5 → DecKrausIdx ρ) :
        Matrix (Fin 5 → Fin 2) (Fin 5 × CodeIdx ρ → Fin 2) ℂ :=
      Matrix.of fun (y : Fin 5 → Fin 2) (x : Fin 5 × CodeIdx ρ → Fin 2) =>
        ∏ b : Fin 5, decKraus ρ (ks b) (y b) (fun i => x (b, i))
    have hstep_ks : ∀ ks : Fin 5 → DecKrausIdx ρ,
        ∑ sa, (decKraus (ρ + 1) (sa, ks))ᴴ * decKraus (ρ + 1) (sa, ks) =
        (D ks)ᴴ * ((∑ sa, (dec1Kraus sa)ᴴ * dec1Kraus sa) * D ks) := by
      intro ks
      calc ∑ sa, (decKraus (ρ + 1) (sa, ks))ᴴ * decKraus (ρ + 1) (sa, ks)
          = ∑ sa, (D ks)ᴴ * (((dec1Kraus sa)ᴴ * dec1Kraus sa) * D ks) := by
            refine Finset.sum_congr rfl fun sa _ => ?_
            change (dec1Kraus sa * D ks)ᴴ * (dec1Kraus sa * D ks) = _
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (D ks)ᴴ * ∑ sa, ((dec1Kraus sa)ᴴ * dec1Kraus sa) * D ks := by
            rw [Matrix.mul_sum]
        _ = (D ks)ᴴ * ((∑ sa, (dec1Kraus sa)ᴴ * dec1Kraus sa) * D ks) := by
            rw [Matrix.sum_mul]
    calc ∑ sa, ∑ ks : Fin 5 → DecKrausIdx ρ, (decKraus (ρ + 1) (sa, ks))ᴴ * decKraus (ρ + 1) (sa, ks)
        = ∑ ks : Fin 5 → DecKrausIdx ρ, ∑ sa, (decKraus (ρ + 1) (sa, ks))ᴴ * decKraus (ρ + 1) (sa, ks) :=
          Finset.sum_comm
      _ = ∑ ks : Fin 5 → DecKrausIdx ρ, (D ks)ᴴ * D ks := by
          refine Finset.sum_congr rfl fun ks _ => ?_
          rw [hstep_ks, dec1Kraus_TP, Matrix.one_mul]
      _ = 1 := hsum_ks

/-- Recursive decoder channel `Dec_ρ : M_{2^(5^ρ)}(ℂ) → M_2(ℂ)`. -/
noncomputable def decConc (ρ : ℕ) :
    Matrix (CodeIdx ρ → Fin 2) (CodeIdx ρ → Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun σ := ∑ k : DecKrausIdx ρ, decKraus ρ k * σ * (decKraus ρ k)ᴴ
  map_add' σ₁ σ₂ := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c σ := by simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]

open Classical in
/-- Unique-branch property of `decKraus ρ` on `pauliPi Q * encV ρ`. -/
private lemma decKraus_pauli_encV_uniq :
    ∀ (ρ : ℕ) (Q' : CodeIdx ρ → Pauli),
      ∃ (k₀ : DecKrausIdx ρ) (ω : ℂ), ω * star ω = 1 ∧
        ∀ k : DecKrausIdx ρ,
          decKraus ρ k * pauliPi Q' * encV ρ =
          if k = k₀ then ω • pauliMat (Pconc ρ Q') else 0
  | 0, Q' => by
    refine ⟨(), 1, by simp, fun k => ?_⟩
    have hk : k = () := Subsingleton.elim _ _
    subst hk
    ext b₁ b₂
    simp only [↓reduceIte, one_smul, decKraus, encV, pauliPi, Matrix.mul_apply, of_apply,
      piTensorRect_apply, Fintype.prod_unique, Pconc]
    rw [Finset.sum_eq_single (fun _ : Unit => b₂)]
    · rw [Finset.sum_eq_single (fun _ : Unit => b₁)]
      · simp
      · intro f _ hf; have : b₁ ≠ f () := fun h => hf (funext fun () => h.symm); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro f _ hf; have : f () ≠ b₂ := fun h => hf (funext fun () => h); simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | m + 1, Q' => by
    choose kSub ωSub hωSub hSub using fun b : Fin 5 => decKraus_pauli_encV_uniq m (fun i => Q' (b, i))
    let Q1 : Pauli5 := fun b => Pconc m (fun i => Q' (b, i))
    obtain ⟨ω1, hω1, hdec1⟩ := dec1Kraus_mul_pauli_encV1 (syn Q1, fun _ => 0) Q1
    refine ⟨((syn Q1, fun _ => 0), kSub), ω1 * ∏ b : Fin 5, ωSub b, ?_, fun ⟨sa, ks⟩ => ?_⟩
    · rw [star_mul, star_prod]
      have hp : (∏ b : Fin 5, ωSub b) * (∏ b : Fin 5, star (ωSub b)) = 1 := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun b _ => hωSub b
      calc ω1 * (∏ b, ωSub b) * ((∏ b, star (ωSub b)) * star ω1)
          = (ω1 * star ω1) * ((∏ b, ωSub b) * (∏ b, star (ωSub b))) := by ring
        _ = 1 := by rw [hω1, hp, mul_one]
    · let Dm : Matrix (Fin 5 → Fin 2) (Fin 5 × CodeIdx m → Fin 2) ℂ :=
        Matrix.of fun (y : Fin 5 → Fin 2) (x : Fin 5 × CodeIdx m → Fin 2) =>
          ∏ b : Fin 5, decKraus m (ks b) (y b) (fun i => x (b, i))
      let Em : Matrix (Fin 5 × CodeIdx m → Fin 2) (Fin 5 → Fin 2) ℂ :=
        Matrix.of fun (x : Fin 5 × CodeIdx m → Fin 2) (y : Fin 5 → Fin 2) =>
          ∏ b : Fin 5, encV m (fun i => x (b, i)) (y b)
      have hsub_prod : Dm * pauliPi Q' * Em =
          if ks = kSub then (∏ b : Fin 5, ωSub b) • pauli5Mat Q1 else 0 := by
        ext y₁ y₂
        let e : (Fin 5 × CodeIdx m → Fin 2) ≃ (Fin 5 → CodeIdx m → Fin 2) := Equiv.curry _ _ _
        have hlhs : (Dm * pauliPi Q' * Em) y₁ y₂ =
            ∏ b : Fin 5, (decKraus m (ks b) * pauliPi (fun i => Q' (b, i)) * encV m) (y₁ b) (y₂ b) := by
          have hstep1 : ∀ x₂ : Fin 5 × CodeIdx m → Fin 2,
              ∑ x₁ : Fin 5 × CodeIdx m → Fin 2,
                (∏ b : Fin 5, decKraus m (ks b) (y₁ b) (fun i => x₁ (b, i))) *
                (∏ b : Fin 5, ∏ i : CodeIdx m, pauliMat (Q' (b, i)) (x₁ (b, i)) (x₂ (b, i))) =
              ∏ b : Fin 5, (decKraus m (ks b) * pauliPi (fun i => Q' (b, i))) (y₁ b) (fun i => x₂ (b, i)) := by
            intro x₂
            rw [← e.symm.sum_comp]
            change (∑ x : Fin 5 → CodeIdx m → Fin 2,
                (∏ b : Fin 5, decKraus m (ks b) (y₁ b) (x b)) *
                (∏ b : Fin 5, ∏ i : CodeIdx m, pauliMat (Q' (b, i)) (x b i) (x₂ (b, i)))) = _
            simp_rw [← Finset.prod_mul_distrib]
            exact (Fintype.prod_sum (fun b x =>
              decKraus m (ks b) (y₁ b) x *
              ∏ i : CodeIdx m, pauliMat (Q' (b, i)) (x i) (x₂ (b, i)))).symm
          simp only [Matrix.mul_apply, Dm, Em, of_apply, pauliPi, piTensorRect_apply, Fintype.prod_prod_type]
          simp_rw [hstep1]
          rw [← e.symm.sum_comp]
          change (∑ x : Fin 5 → CodeIdx m → Fin 2,
              (∏ b : Fin 5, (decKraus m (ks b) * pauliPi (fun i => Q' (b, i))) (y₁ b) (x b)) *
              (∏ b : Fin 5, encV m (x b) (y₂ b))) = _
          simp_rw [← Finset.prod_mul_distrib]
          exact (Fintype.prod_sum (fun b x =>
            (decKraus m (ks b) * pauliPi (fun i => Q' (b, i))) (y₁ b) x *
            encV m x (y₂ b))).symm
        rw [hlhs]
        simp_rw [hSub]
        by_cases hks : ks = kSub
        · subst hks
          simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, pauli5Mat,
            piTensorRect_apply, Q1, ← Finset.prod_mul_distrib]
        · rw [ite_eq_right hks, Matrix.zero_apply]
          have ⟨b, hb⟩ : ∃ b : Fin 5, ks b ≠ kSub b := by
            by_contra hall; push Not at hall; exact hks (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])
      change dec1Kraus sa * Dm * pauliPi Q' * (Em * encV1) = _
      rw [show dec1Kraus sa * Dm * pauliPi Q' * (Em * encV1) =
          dec1Kraus sa * (Dm * pauliPi Q' * Em) * encV1 by simp only [Matrix.mul_assoc],
          hsub_prod]
      by_cases hks : ks = kSub
      · subst hks
        rw [ite_eq_left rfl, Matrix.mul_smul, Matrix.smul_mul]
        obtain ⟨ωs, _, hdecs⟩ := dec1Kraus_mul_pauli_encV1 sa Q1
        rw [hdecs]
        by_cases hsa : sa = (syn Q1, fun _ => 0)
        · subst hsa
          simp only [and_self, ↓reduceIte, smul_smul, Pconc, Q1]
          have : ωs = ω1 := by
            have := hdecs.symm.trans hdec1
            simp only [and_self, ↓reduceIte] at this
            have hne : pauliMat (P1 Q1) ≠ 0 := by
              intro hz; have := pauliMat_mul_self (P1 Q1); rw [hz, zero_mul] at this
              have := congr_fun (congr_fun this 0) 0; simp at this
            exact smul_left_injective ℂ hne this
          rw [this, mul_comm]
        · have hne : ¬ (sa.1 = syn Q1 ∧ sa.2 = (fun _ => 0)) :=
            fun ⟨h1, h2⟩ => hsa (Prod.ext h1 h2)
          simp [hne, hsa]
      · simp [hks]

/-- **Claim of Lemma 5.1 (recursive Pauli-frame action with arbitrary reference `γ`).** -/
theorem decConc_pauli_encV {γ : Type*} [Fintype γ] [DecidableEq γ] :
    ∀ (ρ : ℕ) (Q : CodeIdx ρ → Pauli) (ψ : Matrix (γ × Fin 2) (γ × Fin 2) ℂ),
      onRight (decConc ρ)
        (tensor (1 : Matrix γ γ ℂ) (pauliPi Q * encV ρ) * ψ *
          (tensor (1 : Matrix γ γ ℂ) (pauliPi Q * encV ρ))ᴴ) =
      tensor (1 : Matrix γ γ ℂ) (pauliMat (Pconc ρ Q)) * ψ *
        (tensor (1 : Matrix γ γ ℂ) (pauliMat (Pconc ρ Q)))ᴴ := by
  intro ρ Q ψ
  classical
  obtain ⟨k₀, ω, hω, hk⟩ := decKraus_pauli_encV_uniq ρ Q
  have hsum :
      onRight (decConc ρ)
        (tensor (1 : Matrix γ γ ℂ) (pauliPi Q * encV ρ) * ψ *
          (tensor (1 : Matrix γ γ ℂ) (pauliPi Q * encV ρ))ᴴ) =
      ∑ k : DecKrausIdx ρ,
        tensor (1 : Matrix γ γ ℂ) (decKraus ρ k * pauliPi Q * encV ρ) * ψ *
          (tensor (1 : Matrix γ γ ℂ) (decKraus ρ k * pauliPi Q * encV ρ))ᴴ := by
    let X : Matrix (γ × (CodeIdx ρ → Fin 2)) (γ × (CodeIdx ρ → Fin 2)) ℂ :=
      tensor (1 : Matrix γ γ ℂ) (pauliPi Q * encV ρ) * ψ *
        (tensor (1 : Matrix γ γ ℂ) (pauliPi Q * encV ρ))ᴴ
    have h1 : onRight (decConc ρ) X =
        ∑ k : DecKrausIdx ρ,
          tensor (1 : Matrix γ γ ℂ) (decKraus ρ k) * X *
            (tensor (1 : Matrix γ γ ℂ) (decKraus ρ k))ᴴ := by
      ext ⟨u₁, c₁⟩ ⟨u₂, c₂⟩
      simp only [onRight_apply, decConc, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
        Matrix.mul_apply, tensor_apply, conjTranspose_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single u₂]
      · simp only [Matrix.one_apply_eq, mul_one]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.sum_eq_single u₁]
        · simp
        · intro g _ hg; simp [Matrix.one_apply_ne hg.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro g _ hg; simp [Matrix.one_apply_ne hg.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [show onRight (decConc ρ)
          (tensor (1 : Matrix γ γ ℂ) (pauliPi Q * encV ρ) * ψ *
            (tensor (1 : Matrix γ γ ℂ) (pauliPi Q * encV ρ))ᴴ) = onRight (decConc ρ) X from rfl, h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : tensor (1 : Matrix γ γ ℂ) (decKraus ρ k) *
          tensor (1 : Matrix γ γ ℂ) (pauliPi Q * encV ρ) =
        tensor (1 : Matrix γ γ ℂ) (decKraus ρ k * pauliPi Q * encV ρ) := by
      rw [tensor_mul, one_mul, Matrix.mul_assoc]
    have hcon : (tensor (1 : Matrix γ γ ℂ) (pauliPi Q * encV ρ))ᴴ *
          (tensor (1 : Matrix γ γ ℂ) (decKraus ρ k))ᴴ =
        (tensor (1 : Matrix γ γ ℂ) (decKraus ρ k * pauliPi Q * encV ρ))ᴴ := by
      rw [← conjTranspose_mul, hmul]
    calc tensor (1 : Matrix γ γ ℂ) (decKraus ρ k) * X *
          (tensor (1 : Matrix γ γ ℂ) (decKraus ρ k))ᴴ
        = (tensor (1 : Matrix γ γ ℂ) (decKraus ρ k) *
            tensor (1 : Matrix γ γ ℂ) (pauliPi Q * encV ρ)) * ψ *
          ((tensor (1 : Matrix γ γ ℂ) (pauliPi Q * encV ρ))ᴴ *
            (tensor (1 : Matrix γ γ ℂ) (decKraus ρ k))ᴴ) := by
          simp only [X, Matrix.mul_assoc]
      _ = tensor (1 : Matrix γ γ ℂ) (decKraus ρ k * pauliPi Q * encV ρ) * ψ *
          (tensor (1 : Matrix γ γ ℂ) (decKraus ρ k * pauliPi Q * encV ρ))ᴴ := by
          rw [hmul, hcon]
  rw [hsum, Finset.sum_eq_single k₀]
  · rw [hk k₀, ite_eq_left rfl, tensor_smul_right, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star ω) ω, hω, one_smul]
  · intro k _ hk_ne
    rw [hk k, ite_eq_right hk_ne]
    have hz : tensor (1 : Matrix γ γ ℂ) (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      ext p q; simp [tensor_apply]
    rw [hz, Matrix.zero_mul, Matrix.zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ## 4. Concatenated distillation protocol `Δ_ρ` and error recursion (Lemma 5.1) -/

/-- Exact failure probability `ε_ρ = Pr[P_ρ(Q) ≠ I]` under i.i.d. `D_q^{⊗ 5^ρ}`. -/
noncomputable def epsConc (q : ℝ) (ρ : ℕ) : ℝ :=
  ∑ Q ∈ Finset.univ.filter (fun Q : CodeIdx ρ → Pauli => Pconc ρ Q ≠ .I),
    ∏ t : CodeIdx ρ, pauliProb q (Q t)

/-- Exact Bell-diagonal weights `λ_P = Pr[P_ρ(Q) = P]` under `Δ_ρ`. -/
noncomputable def bellWeight (q : ℝ) (ρ : ℕ) (P : Pauli) : ℝ :=
  ∑ Q ∈ Finset.univ.filter (fun Q : CodeIdx ρ → Pauli => Pconc ρ Q = P),
    ∏ t : CodeIdx ρ, pauliProb q (Q t)

lemma bellWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ρ : ℕ) (P : Pauli) :
    0 ≤ bellWeight q ρ P :=
  Finset.sum_nonneg fun Q _ => Finset.prod_nonneg fun t _ => pauliProb_nonneg hq0 hq1 (Q t)

lemma bellWeight_sum_one (q : ℝ) (ρ : ℕ) :
    ∑ P : Pauli, bellWeight q ρ P = 1 := by
  unfold bellWeight
  rw [← Finset.sum_biUnion]
  · have huniv : Finset.univ.biUnion (fun P : Pauli =>
        Finset.univ.filter (fun Q : CodeIdx ρ → Pauli => Pconc ρ Q = P)) = Finset.univ := by
      ext Q; simp
    rw [huniv, ← Fintype.prod_sum (fun _ P => pauliProb q P)]
    simp [pauliProb_sum_one]
  · intro P₁ _ P₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro Q h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

lemma bellWeight_I_eq (q : ℝ) (ρ : ℕ) : bellWeight q ρ .I = 1 - epsConc q ρ := by
  have htot : bellWeight q ρ .I + epsConc q ρ = 1 := by
    unfold bellWeight epsConc
    have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (CodeIdx ρ → Pauli))
      (fun Q => Pconc ρ Q = .I) (fun Q => ∏ t : CodeIdx ρ, pauliProb q (Q t))
    rw [this, ← Fintype.prod_sum (fun _ P => pauliProb q P)]
    simp [pauliProb_sum_one]
  linarith

lemma epsConc_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ρ : ℕ) : 0 ≤ epsConc q ρ :=
  Finset.sum_nonneg fun Q _ => Finset.prod_nonneg fun t _ => pauliProb_nonneg hq0 hq1 (Q t)

lemma epsConc_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ρ : ℕ) : epsConc q ρ ≤ 1 := by
  have := bellWeight_nonneg hq0 hq1 ρ .I
  rw [bellWeight_I_eq] at this; linarith

lemma epsConc_zero (q : ℝ) : epsConc q 0 = 3 * (1 - q) / 4 := by
  unfold epsConc
  have huniv : Finset.univ.filter (fun Q : CodeIdx 0 → Pauli => Pconc 0 Q ≠ .I) =
      Finset.univ.filter (fun Q : CodeIdx 0 → Pauli => Q () ≠ .I) := rfl
  rw [huniv]
  let e : (CodeIdx 0 → Pauli) ≃ Pauli :=
    { toFun := fun Q => Q ()
      invFun := fun P _ => P
      left_inv := fun Q => funext fun () => rfl
      right_inv := fun _ => rfl }
  calc _ = ∑ P ∈ Finset.univ.filter (fun P : Pauli => P ≠ .I), pauliProb q P := by
        refine Finset.sum_bij (fun Q _ => Q ())
          (fun Q hQ => by simpa [Pconc] using hQ)
          (fun Q₁ _ Q₂ _ h => funext fun () => h)
          (fun P hP => ⟨fun _ => P, by simpa [Pconc] using hP, rfl⟩)
          (fun Q _ => by simp [Fintype.prod_unique])
    _ = 1 - pauliProb q .I := by
        have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Pauli)
          (fun P => P = .I) (pauliProb q)
        rw [pauliProb_sum_one] at this
        have hI : ∑ P ∈ Finset.univ.filter (fun P : Pauli => P = .I), pauliProb q P =
            pauliProb q .I := by
          rw [Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.sum_singleton]
        rw [hI] at this; linarith
    _ = 3 * (1 - q) / 4 := by simp [pauliProb]; ring

/-- Union-bound recursion: `ε_{ρ+1} ≤ 10 ε_ρ²`. -/
lemma epsConc_step {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ρ : ℕ) :
    epsConc q (ρ + 1) ≤ 10 * (epsConc q ρ) ^ 2 := by
  let pairs5 : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p => p.1 < p.2)
  have hpairs_card : pairs5.card = 10 := by decide
  let badAt (b : Fin 5) (Q : CodeIdx (ρ + 1) → Pauli) : Prop :=
    Pconc ρ (fun i => Q (b, i)) ≠ .I
  have hcover : ∀ Q : CodeIdx (ρ + 1) → Pauli,
      Pconc (ρ + 1) Q ≠ .I → ∃ p ∈ pairs5, badAt p.1 Q ∧ badAt p.2 Q := by
    intro Q hQ
    let Q1 : Pauli5 := fun b => Pconc ρ (fun i => Q (b, i))
    have hwt : 2 ≤ pauli5Wt Q1 := by
      by_contra hlt
      push_neg at hlt
      exact hQ (P1_eq_I_of_wt_le_one Q1 (by omega))
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (by unfold pauli5Wt at hwt; omega : 1 < (Finset.univ.filter (fun b => Q1 b ≠ .I)).card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(b₁, b₂), by simp [pairs5, hlt], hb₁, hb₂⟩
    · exact ⟨(b₂, b₁), by simp [pairs5, hgt], hb₂, hb₁⟩
  have hpair_prob : ∀ p ∈ pairs5,
      ∑ Q ∈ Finset.univ.filter (fun Q : CodeIdx (ρ + 1) → Pauli => badAt p.1 Q ∧ badAt p.2 Q),
        ∏ t : CodeIdx (ρ + 1), pauliProb q (Q t) = (epsConc q ρ) ^ 2 := by
    intro ⟨b₁, b₂⟩ hp
    have hne : b₁ ≠ b₂ := ne_of_lt (Finset.mem_filter.mp hp).2
    let e : (CodeIdx (ρ + 1) → Pauli) ≃ (Fin 5 → (CodeIdx ρ → Pauli)) := Equiv.curry _ _ _
    have hfactor :
        ∑ Q ∈ Finset.univ.filter (fun Q : CodeIdx (ρ + 1) → Pauli => badAt b₁ Q ∧ badAt b₂ Q),
          ∏ t : CodeIdx (ρ + 1), pauliProb q (Q t) =
        ∏ b : Fin 5,
          ∑ Q' ∈ (if b = b₁ ∨ b = b₂ then
            Finset.univ.filter (fun Q' : CodeIdx ρ → Pauli => Pconc ρ Q' ≠ .I)
          else Finset.univ),
            ∏ i : CodeIdx ρ, pauliProb q (Q' i) := by
      let fset (b : Fin 5) : Finset (CodeIdx ρ → Pauli) :=
        if b = b₁ ∨ b = b₂ then Finset.univ.filter (fun Q' => Pconc ρ Q' ≠ .I) else Finset.univ
      calc _ = ∑ F ∈ Fintype.piFinset fset,
              ∏ b : Fin 5, ∏ i : CodeIdx ρ, pauliProb q (F b i) := by
            refine Finset.sum_bij (fun Q _ => e Q)
              (fun Q hQ => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, badAt] at hQ
                rw [Fintype.mem_piFinset]
                intro b; simp only [fset]
                split_ifs with hb
                · rcases hb with rfl | rfl
                  · simp only [e, Equiv.curry_apply, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact hQ.1
                  · simp only [e, Equiv.curry_apply, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact hQ.2
                · simp)
              (fun Q₁ _ Q₂ _ h => e.injective h)
              (fun F hF => by
                rw [Fintype.mem_piFinset] at hF
                refine ⟨e.symm F, ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, badAt]
                have h1 := hF b₁; have h2 := hF b₂
                simp only [fset, true_or, or_true, ↓reduceIte, Finset.mem_filter,
                  Finset.mem_univ, true_and] at h1 h2
                exact ⟨h1, h2⟩)
              (fun Q _ => by
                simp only [CodeIdx, Fintype.prod_prod_type, e, Equiv.curry_apply, Function.curry])
        _ = ∏ b : Fin 5, ∑ Q' ∈ fset b, ∏ i : CodeIdx ρ, pauliProb q (Q' i) := by
            exact (Finset.prod_univ_sum fset (fun _ Q' => ∏ i, pauliProb q (Q' i))).symm
    rw [hfactor]
    have hsum1 : ∑ Q' : CodeIdx ρ → Pauli, ∏ i : CodeIdx ρ, pauliProb q (Q' i) = 1 := by
      rw [← Fintype.prod_sum (fun _ P => pauliProb q P)]; simp [pauliProb_sum_one]
    have hterm : ∀ b : Fin 5,
        ∑ Q' ∈ (if b = b₁ ∨ b = b₂ then
          Finset.univ.filter (fun Q' : CodeIdx ρ → Pauli => Pconc ρ Q' ≠ .I)
        else Finset.univ),
          ∏ i : CodeIdx ρ, pauliProb q (Q' i) =
        if b = b₁ ∨ b = b₂ then epsConc q ρ else 1 := by
      intro b; split_ifs
      · rfl
      · exact hsum1
    simp_rw [hterm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₁),
        ← Finset.mul_prod_erase (Finset.univ.erase b₁) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b₂⟩)]
    simp only [true_or, or_true, ↓reduceIte]
    have hrest : ∏ b ∈ (Finset.univ.erase b₁).erase b₂,
        (if b = b₁ ∨ b = b₂ then epsConc q ρ else 1) = 1 :=
      Finset.prod_eq_one fun b hb => by
        have hb2 : b ≠ b₂ := Finset.ne_of_mem_erase hb
        have hb1 : b ≠ b₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
        simp [hb1, hb2]
    rw [hrest, mul_one, sq]
  calc epsConc q (ρ + 1)
      ≤ ∑ Q ∈ pairs5.biUnion (fun p => Finset.univ.filter (fun Q => badAt p.1 Q ∧ badAt p.2 Q)),
          ∏ t : CodeIdx (ρ + 1), pauliProb q (Q t) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun Q _ _ => Finset.prod_nonneg fun t _ => pauliProb_nonneg hq0 hq1 (Q t))
        intro Q hQ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        obtain ⟨p, hp, hb⟩ := hcover Q hQ
        exact Finset.mem_biUnion.mpr ⟨p, hp, by simp [hb]⟩
    _ ≤ ∑ p ∈ pairs5,
          ∑ Q ∈ Finset.univ.filter (fun Q => badAt p.1 Q ∧ badAt p.2 Q),
            ∏ t : CodeIdx (ρ + 1), pauliProb q (Q t) := by
        have hbiU : ∀ (S : Finset (Fin 5 × Fin 5)),
            ∑ Q ∈ S.biUnion (fun p => Finset.univ.filter (fun Q => badAt p.1 Q ∧ badAt p.2 Q)),
              ∏ t : CodeIdx (ρ + 1), pauliProb q (Q t) ≤
            ∑ p ∈ S, ∑ Q ∈ Finset.univ.filter (fun Q => badAt p.1 Q ∧ badAt p.2 Q),
              ∏ t : CodeIdx (ρ + 1), pauliProb q (Q t) := fun S => by
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert p s hp ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hp]
            have hun := Finset.sum_union_inter
              (s₁ := Finset.univ.filter (fun Q => badAt p.1 Q ∧ badAt p.2 Q))
              (s₂ := s.biUnion (fun p => Finset.univ.filter (fun Q => badAt p.1 Q ∧ badAt p.2 Q)))
              (f := fun Q => ∏ t : CodeIdx (ρ + 1), pauliProb q (Q t))
            have hnn : 0 ≤ ∑ Q ∈ (Finset.univ.filter (fun Q => badAt p.1 Q ∧ badAt p.2 Q)) ∩
                (s.biUnion (fun p => Finset.univ.filter (fun Q => badAt p.1 Q ∧ badAt p.2 Q))),
                ∏ t : CodeIdx (ρ + 1), pauliProb q (Q t) :=
              Finset.sum_nonneg fun Q _ => Finset.prod_nonneg fun t _ => pauliProb_nonneg hq0 hq1 (Q t)
            linarith
        exact hbiU pairs5
    _ = ∑ _p ∈ pairs5, (epsConc q ρ) ^ 2 := Finset.sum_congr rfl hpair_prob
    _ = 10 * (epsConc q ρ) ^ 2 := by rw [Finset.sum_const, hpairs_card, nsmul_eq_mul]; norm_num

/-- **Error bound of Lemma 5.1:** `10 ε_ρ ≤ (10 π)^{2^ρ}` where `π = 3(1 - q)/4`. -/
theorem epsConc_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ ρ : ℕ, 10 * epsConc q ρ ≤ (10 * (3 * (1 - q) / 4)) ^ (2 ^ ρ)
  | 0 => by rw [epsConc_zero]; simp
  | ρ + 1 => by
    have ih := epsConc_bound hq0 hq1 ρ
    have hstep := epsConc_step hq0 hq1 ρ
    have hnn : 0 ≤ 10 * epsConc q ρ := by linarith [epsConc_nonneg hq0 hq1 ρ]
    calc 10 * epsConc q (ρ + 1)
        ≤ (10 * epsConc q ρ) ^ 2 := by nlinarith
      _ ≤ ((10 * (3 * (1 - q) / 4)) ^ (2 ^ ρ)) ^ 2 := by gcongr
      _ = (10 * (3 * (1 - q) / 4)) ^ (2 ^ (ρ + 1)) := by rw [← pow_mul, pow_succ]

/-- **Corollary at `q = 9/10`:** `ε_ρ ≤ (3/4)^{2^ρ} / 10`. -/
theorem epsConc_nine_tenths (ρ : ℕ) :
    epsConc (9 / 10) ρ ≤ (3 / 4 : ℝ) ^ (2 ^ ρ) / 10 := by
  have h := epsConc_bound (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (9 / 10 : ℝ) ≤ 1) ρ
  have hbase : 10 * (3 * (1 - (9 / 10 : ℝ)) / 4) = 3 / 4 := by norm_num
  rw [hbase] at h
  linarith

/-- Hilbert space for the input of `Δ_ρ`: `a` and `b` share `5^ρ` two-qubit pairs. -/
def distInSpace {V : Type} [DecidableEq V] (a b : V) (ρ : ℕ) (v : V) : Type :=
  if v = a ∨ v = b then CodeIdx ρ → Fin 2 else Unit

instance {V : Type} [DecidableEq V] (a b : V) (ρ : ℕ) (v : V) : Fintype (distInSpace a b ρ v) := by
  unfold distInSpace; split_ifs <;> infer_instance

instance {V : Type} [DecidableEq V] (a b : V) (ρ : ℕ) (v : V) : DecidableEq (distInSpace a b ρ v) := by
  unfold distInSpace; split_ifs <;> infer_instance

/-- Canonical equivalence `(∀ v, distInSpace a b ρ v) ≃ (CodeIdx ρ → Fin 2 × Fin 2)`. -/
def distInEquiv {V : Type} [DecidableEq V] {a b : V} (hab : a ≠ b) (ρ : ℕ) :
    (∀ v, distInSpace a b ρ v) ≃ (CodeIdx ρ → Fin 2 × Fin 2) where
  toFun f t := ((cast (by simp [distInSpace]) (f a) : CodeIdx ρ → Fin 2) t,
    (cast (by simp [distInSpace]) (f b) : CodeIdx ρ → Fin 2) t)
  invFun g v :=
    if ha : v = a then cast (by simp [distInSpace, ha]) (fun t => (g t).1)
    else if hb : v = b then cast (by simp [distInSpace, hb]) (fun t => (g t).2)
    else cast (by simp [distInSpace, ha, hb]) ()
  left_inv f := funext fun v => by
    by_cases ha : v = a
    · subst ha; simp
    · by_cases hb : v = b
      · subst hb; simp [hab.symm]
      · simp only [dif_neg ha, dif_neg hb]
        have : Subsingleton (distInSpace a b ρ v) := by simp [distInSpace, ha, hb]; infer_instance
        exact Subsingleton.elim _ _
  right_inv g := funext fun t => by ext <;> simp [hab.symm]

end NoisyGmeThm1
