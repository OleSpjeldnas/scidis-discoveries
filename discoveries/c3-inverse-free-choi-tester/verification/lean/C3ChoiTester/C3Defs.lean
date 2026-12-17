import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace C3

abbrev Vec (n : ℕ) := Fin n → ZMod 2
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)
abbrev QubitMat (n : ℕ) := Matrix (Vec n) (Vec n) ℂ

/-! ### Elementary `ZMod 2` and `Vec n` helpers (no `open Classical`) -/

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  interval_cases v
  · left; rfl
  · right; rfl

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · simp
  · exact zmod2_one_add_one

lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · simp
  · exact neg_eq_iff_add_eq_zero.mpr zmod2_one_add_one

lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

lemma zmod2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp

lemma zmod2_add_cancel_left (x y : ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_add_self, zero_add]

lemma zmod2_add_cancel_right (x y : ZMod 2) : (x + y) + y = x := by
  rw [add_assoc, zmod2_add_self, add_zero]

lemma zmod2_eq_iff_add_eq_zero (x y : ZMod 2) : x = y ↔ x + y = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
  simp [zmod2_one_add_one]

lemma vec_add_self {n : ℕ} (x : Vec n) : x + x = 0 := by
  funext i; exact zmod2_add_self (x i)

lemma vec_neg_eq {n : ℕ} (x : Vec n) : -x = x := by
  funext i; exact zmod2_neg_eq (x i)

lemma vec_sub_eq_add {n : ℕ} (x y : Vec n) : x - y = x + y := by
  rw [sub_eq_add_neg, vec_neg_eq]

lemma vec_add_cancel_left {n : ℕ} (x y : Vec n) : x + (x + y) = y := by
  rw [← add_assoc, vec_add_self, zero_add]

lemma vec_add_cancel_right {n : ℕ} (x y : Vec n) : (x + y) + y = x := by
  rw [add_assoc, vec_add_self, add_zero]

lemma mat_add_self {n : ℕ} (A : Mat n) : A + A = 0 := by
  ext i j; exact zmod2_add_self (A i j)

lemma mat_neg_eq {n : ℕ} (A : Mat n) : -A = A := by
  ext i j; exact zmod2_neg_eq (A i j)

lemma mat_sub_eq_add {n : ℕ} (A B : Mat n) : A - B = A + B := by
  rw [sub_eq_add_neg, mat_neg_eq]

lemma dotProduct_single_right {n : ℕ} (v : Vec n) (i : Fin n) :
    dotProduct v (Pi.single i (1 : ZMod 2)) = v i := by
  simp [dotProduct, Pi.single_apply]

lemma dotProduct_single_left {n : ℕ} (v : Vec n) (i : Fin n) :
    dotProduct (Pi.single i (1 : ZMod 2)) v = v i := by
  simp [dotProduct, Pi.single_apply]

lemma vec_eq_of_dotProduct_eq {n : ℕ} {u v : Vec n}
    (h : ∀ y : Vec n, dotProduct u y = dotProduct v y) : u = v := by
  funext i
  simpa [dotProduct_single_right] using h (Pi.single i 1)

lemma mat_eq_of_mulVec_eq {n : ℕ} {A B : Mat n}
    (h : ∀ y : Vec n, A.mulVec y = B.mulVec y) : A = B := by
  ext i j
  have hi := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct_single_right] using hi

lemma mat_eq_of_bilinear_eq {n : ℕ} {A B : Mat n}
    (h : ∀ x y : Vec n, dotProduct x (A.mulVec y) = dotProduct x (B.mulVec y)) : A = B := by
  apply mat_eq_of_mulVec_eq
  intro y
  apply vec_eq_of_dotProduct_eq
  intro x
  rw [dotProduct_comm, dotProduct_comm (B.mulVec y)]
  exact h x y

/-! ### Boolean polynomial degrees over `𝔽_2` -/

def HasDegLe0 {n : ℕ} (f : Vec n → ZMod 2) : Prop :=
  ∃ c : ZMod 2, ∀ y : Vec n, f y = c

def HasDegLe1 {n : ℕ} (f : Vec n → ZMod 2) : Prop :=
  ∃ (v : Vec n) (c : ZMod 2), ∀ y : Vec n, f y = dotProduct v y + c

def IsPolarSymZeroDiag {n : ℕ} (Q : Mat n) : Prop :=
  (∀ i j, Q i j = Q j i) ∧ (∀ i, Q i i = 0)

def quadForm {n : ℕ} (Q : Mat n) (y : Vec n) : ZMod 2 :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then Q i j * y i * y j else 0

def HasDegLe2 {n : ℕ} (f : Vec n → ZMod 2) : Prop :=
  ∃ (Q : Mat n) (ℓ : Vec n) (c : ZMod 2),
    IsPolarSymZeroDiag Q ∧ ∀ y : Vec n, f y = quadForm Q y + dotProduct ℓ y + c

lemma IsPolarSymZeroDiag.transpose_eq {n : ℕ} {Q : Mat n} (hQ : IsPolarSymZeroDiag Q) :
    Q.transpose = Q := by
  ext i j
  exact hQ.1 j i

lemma IsPolarSymZeroDiag.zero {n : ℕ} : IsPolarSymZeroDiag (0 : Mat n) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

lemma IsPolarSymZeroDiag.add {n : ℕ} {Q₁ Q₂ : Mat n}
    (h₁ : IsPolarSymZeroDiag Q₁) (h₂ : IsPolarSymZeroDiag Q₂) :
    IsPolarSymZeroDiag (Q₁ + Q₂) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp [h₁.1 i j, h₂.1 i j]
  · simp [h₁.2 i, h₂.2 i]

lemma IsPolarSymZeroDiag.self_dot_mulVec {n : ℕ} {Q : Mat n}
    (hQ : IsPolarSymZeroDiag Q) (x : Vec n) :
    dotProduct x (Q.mulVec x) = 0 := by
  have hsplit : ∀ i j : Fin n,
      x i * (Q i j * x j) =
        (if i < j then x i * (Q i j * x j) else 0) +
        (if j < i then x i * (Q i j * x j) else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp only [hlt, not_lt.mpr (le_of_lt hlt), ↓reduceIte, add_zero]
    · simp only [lt_irrefl, ↓reduceIte, hQ.2 i, zero_mul, mul_zero, add_zero]
    · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte, zero_add]
  calc
    dotProduct x (Q.mulVec x)
        = ∑ i : Fin n, ∑ j : Fin n, x i * (Q i j * x j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          ((if i < j then x i * (Q i j * x j) else 0) +
           (if j < i then x i * (Q i j * x j) else 0)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then x i * (Q i j * x j) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if j < i then x i * (Q i j * x j) else 0) := by
          simp_rw [Finset.sum_add_distrib]
    _ = (∑ i : Fin n, ∑ j : Fin n, if i < j then x i * (Q i j * x j) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if i < j then x i * (Q i j * x j) else 0) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · rw [hQ.1 j i]; ring
          · rfl
    _ = 0 := zmod2_add_self _

lemma quadForm_zero {n : ℕ} (Q : Mat n) : quadForm Q 0 = 0 := by
  simp [quadForm]

lemma quadForm_add {n : ℕ} {Q : Mat n} (hQ : IsPolarSymZeroDiag Q) (x y : Vec n) :
    quadForm Q (x + y) = quadForm Q x + quadForm Q y + dotProduct x (Q.mulVec y) := by
  have hexpand : ∀ i j : Fin n,
      (if i < j then Q i j * (x + y) i * (x + y) j else 0) =
        (if i < j then Q i j * x i * x j else 0) +
        (if i < j then Q i j * y i * y j else 0) +
        (if i < j then Q i j * x i * y j else 0) +
        (if i < j then Q i j * y i * x j else 0) := by
    intro i j
    split_ifs
    · simp only [Pi.add_apply]; ring
    · simp
  have hcross :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then Q i j * x i * y j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j then Q i j * y i * x j else 0) =
      dotProduct x (Q.mulVec y) := by
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, if i < j then Q i j * y i * x j else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if j < i then Q i j * x i * y j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [hQ.1 j i]; ring
      · rfl
    rw [hswap, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    rw [show dotProduct x (Q.mulVec y) = ∑ i : Fin n, ∑ j : Fin n, Q i j * x i * y j by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp only [hlt, not_lt.mpr (le_of_lt hlt), ↓reduceIte, add_zero]
    · simp only [lt_irrefl, ↓reduceIte, hQ.2 i, zero_mul, add_zero]
    · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte, zero_add]
  unfold quadForm
  simp_rw [hexpand, Finset.sum_add_distrib]
  rw [add_assoc, hcross]

lemma HasDegLe0.toDegLe1 {n : ℕ} {f : Vec n → ZMod 2} (hf : HasDegLe0 f) : HasDegLe1 f := by
  rcases hf with ⟨c, hc⟩
  exact ⟨0, c, fun y => by simp [hc y]⟩

lemma HasDegLe1.toDegLe2 {n : ℕ} {f : Vec n → ZMod 2} (hf : HasDegLe1 f) : HasDegLe2 f := by
  rcases hf with ⟨v, c, hv⟩
  exact ⟨0, v, c, IsPolarSymZeroDiag.zero, fun y => by simp [quadForm, hv y]⟩

lemma HasDegLe1.add {n : ℕ} {f g : Vec n → ZMod 2} (hf : HasDegLe1 f) (hg : HasDegLe1 g) :
    HasDegLe1 (fun y => f y + g y) := by
  rcases hf with ⟨v₁, c₁, hv₁⟩
  rcases hg with ⟨v₂, c₂, hv₂⟩
  refine ⟨v₁ + v₂, c₁ + c₂, fun y => ?_⟩
  dsimp only
  rw [hv₁ y, hv₂ y, add_dotProduct]
  ring

lemma HasDegLe2.add {n : ℕ} {f g : Vec n → ZMod 2} (hf : HasDegLe2 f) (hg : HasDegLe2 g) :
    HasDegLe2 (fun y => f y + g y) := by
  rcases hf with ⟨Q₁, ℓ₁, c₁, hQ₁, hf⟩
  rcases hg with ⟨Q₂, ℓ₂, c₂, hQ₂, hg⟩
  refine ⟨Q₁ + Q₂, ℓ₁ + ℓ₂, c₁ + c₂, hQ₁.add hQ₂, fun y => ?_⟩
  dsimp only
  rw [hf y, hg y, add_dotProduct]
  have hq : quadForm (Q₁ + Q₂) y = quadForm Q₁ y + quadForm Q₂ y := by
    unfold quadForm
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Matrix.add_apply]; ring
    · simp
  rw [hq]; ring

lemma hasDegLe1_of_le1 {n : ℕ} (hn : n ≤ 1) (f : Vec n → ZMod 2) : HasDegLe1 f := by
  match n with
  | 0 =>
    refine ⟨0, f 0, fun y => ?_⟩
    have hy : y = 0 := by funext i; exact Fin.elim0 i
    simp [hy]
  | 1 =>
    refine ⟨fun _ => f 0 + f (fun _ => 1), f 0, fun y => ?_⟩
    have h0 : y 0 = 0 ∨ y 0 = 1 := zmod2_eq_zero_or_one (y 0)
    rcases h0 with h | h
    · have hy : y = 0 := by funext i; fin_cases i; exact h
      simp [hy]
    · have hy : y = fun _ => 1 := by funext i; fin_cases i; exact h
      rw [hy]
      simp only [dotProduct, Fin.sum_univ_one, mul_one]
      rw [add_comm (f 0), add_assoc, zmod2_add_self, add_zero]
  | n + 2 => omega

lemma hasDegLe2_of_le2 {n : ℕ} (hn : n ≤ 2) (f : Vec n → ZMod 2) : HasDegLe2 f := by
  match n with
  | 0 => exact (hasDegLe1_of_le1 (by omega) f).toDegLe2
  | 1 => exact (hasDegLe1_of_le1 (by omega) f).toDegLe2
  | 2 =>
    let e0 : Vec 2 := Pi.single 0 1
    let e1 : Vec 2 := Pi.single 1 1
    let e01 : Vec 2 := fun _ => 1
    let c : ZMod 2 := f 0
    let a0 : ZMod 2 := f e0 + f 0
    let a1 : ZMod 2 := f e1 + f 0
    let q01 : ZMod 2 := f e01 + f e0 + f e1 + f 0
    let Q : Mat 2 := fun i j => if i ≠ j then q01 else 0
    let ℓ : Vec 2 := fun i => if i = 0 then a0 else a1
    refine ⟨Q, ℓ, c, ⟨?_, ?_⟩, fun y => ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [Q]
    · intro i; simp [Q]
    · have hy0 := zmod2_eq_zero_or_one (y 0)
      have hy1 := zmod2_eq_zero_or_one (y 1)
      rcases hy0 with h0 | h0 <;> rcases hy1 with h1 | h1
      · have hy : y = 0 := by funext i; fin_cases i <;> assumption
        rw [hy]; simp [quadForm, dotProduct, c]
      · have hy : y = e1 := by funext i; fin_cases i <;> simp [e1, h0, h1]
        rw [hy]
        simp [quadForm, dotProduct, Fin.sum_univ_two, Q, ℓ, c, a1, e1]
        rw [add_assoc, zmod2_add_self, add_zero]
      · have hy : y = e0 := by funext i; fin_cases i <;> simp [e0, h0, h1]
        rw [hy]
        simp [quadForm, dotProduct, Fin.sum_univ_two, Q, ℓ, c, a0, e0]
        rw [add_assoc, zmod2_add_self, add_zero]
      · have hy : y = e01 := by funext i; fin_cases i <;> simp [e01, h0, h1]
        rw [hy]
        simp only [quadForm, dotProduct, Fin.sum_univ_two, Q, ℓ, c, a0, a1, q01, e01]
        have hlt : (0 : Fin 2) < 1 := by decide
        have hnotlt1 : ¬((0 : Fin 2) < 0) := by decide
        have hnotlt2 : ¬((1 : Fin 2) < 0) := by decide
        have hnotlt3 : ¬((1 : Fin 2) < 1) := by decide
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [hlt, hnotlt1, hnotlt2, hnotlt3, hne10, ↓reduceIte, mul_one, zero_add, add_zero]
        rw [ite_eq_left_iff.mpr (fun h => (h hne01).elim)]
        have hring :
            (f (fun _ => 1) + f e0 + f e1 + f 0) + (f e0 + f 0 + (f e1 + f 0)) + f 0 =
              f (fun _ => 1) + (f e0 + f e0) + (f e1 + f e1) + (f 0 + f 0) + (f 0 + f 0) := by
          ring
        rw [hring, zmod2_add_self, zmod2_add_self, zmod2_add_self]
        simp
  | n + 3 => omega

/-! ### Abelian simply-transitive exponent-2 subgroups of `AGL(n, 𝔽_2)` -/

structure AbelianAffineExp2 (n : ℕ) where
  A : Vec n → Mat n
  b : Vec n → Vec n
  A_zero : A 0 = 1
  b_zero : b 0 = 0
  A_add : ∀ a c, A a * A c = A (a + c)
  b_add : ∀ a c, (A a).mulVec (b c) + b a = b (a + c)
  b_bijective : Function.Bijective b

namespace AbelianAffineExp2

def apply {n : ℕ} (G : AbelianAffineExp2 n) (a y : Vec n) : Vec n :=
  (G.A a).mulVec y + G.b a

lemma A_mul_self {n : ℕ} (G : AbelianAffineExp2 n) (a : Vec n) :
    G.A a * G.A a = 1 := by
  rw [G.A_add, vec_add_self, G.A_zero]

lemma A_comm {n : ℕ} (G : AbelianAffineExp2 n) (a c : Vec n) :
    G.A a * G.A c = G.A c * G.A a := by
  rw [G.A_add, G.A_add, add_comm]

lemma A_mulVec_b_self {n : ℕ} (G : AbelianAffineExp2 n) (a : Vec n) :
    (G.A a).mulVec (G.b a) = G.b a := by
  have h := G.b_add a a
  rw [vec_add_self, G.b_zero] at h
  calc
    (G.A a).mulVec (G.b a)
        = (G.A a).mulVec (G.b a) + G.b a + G.b a := (vec_add_cancel_right _ _).symm
    _ = 0 + G.b a := by rw [h]
    _ = G.b a := zero_add _

lemma apply_zero {n : ℕ} (G : AbelianAffineExp2 n) (y : Vec n) :
    G.apply 0 y = y := by
  simp [apply, G.A_zero, G.b_zero]

lemma apply_comp {n : ℕ} (G : AbelianAffineExp2 n) (a c y : Vec n) :
    G.apply a (G.apply c y) = G.apply (a + c) y := by
  simp only [apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, G.A_add]
  rw [add_assoc, G.b_add]

lemma apply_involutive {n : ℕ} (G : AbelianAffineExp2 n) (a y : Vec n) :
    G.apply a (G.apply a y) = y := by
  rw [G.apply_comp, vec_add_self, G.apply_zero]

lemma apply_comm {n : ℕ} (G : AbelianAffineExp2 n) (a c y : Vec n) :
    G.apply a (G.apply c y) = G.apply c (G.apply a y) := by
  rw [G.apply_comp, G.apply_comp, add_comm]

end AbelianAffineExp2

/-! ### Complex unitaries, Pauli group, Clifford hierarchy, and norms -/

def IsUnitary {n : ℕ} (U : QubitMat n) : Prop :=
  U * U.conjTranspose = 1 ∧ U.conjTranspose * U = 1

def zmod2Sign (x : ZMod 2) : ℂ :=
  if x = 0 then 1 else -1

def zmod2I (x : ZMod 2) : ℂ :=
  if x = 0 then 1 else Complex.I

lemma zmod2Sign_zero : zmod2Sign 0 = 1 := by simp [zmod2Sign]
lemma zmod2Sign_one : zmod2Sign 1 = -1 := by simp [zmod2Sign]
lemma zmod2I_zero : zmod2I 0 = 1 := by simp [zmod2I]
lemma zmod2I_one : zmod2I 1 = Complex.I := by simp [zmod2I]

lemma zmod2Sign_add (x y : ZMod 2) :
    zmod2Sign (x + y) = zmod2Sign x * zmod2Sign y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
  simp [zmod2Sign, zmod2_one_add_one]

lemma zmod2Sign_mul_self (x : ZMod 2) : zmod2Sign x * zmod2Sign x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp [zmod2Sign]

lemma star_zmod2Sign (x : ZMod 2) : star (zmod2Sign x) = zmod2Sign x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp [zmod2Sign]

lemma norm_zmod2Sign (x : ZMod 2) : ‖zmod2Sign x‖ = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp [zmod2Sign]

lemma norm_zmod2I (x : ZMod 2) : ‖zmod2I x‖ = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp [zmod2I]

lemma zmod2I_sq (x : ZMod 2) : zmod2I x * zmod2I x = zmod2Sign x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp [zmod2I, zmod2Sign]

lemma star_zmod2I_mul_zmod2Sign (x : ZMod 2) :
    star (zmod2I x) * zmod2Sign x = zmod2I x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp [zmod2I, zmod2Sign]

def pauliX {n : ℕ} (a : Vec n) : QubitMat n :=
  fun y z => if z = y + a then 1 else 0

def pauliZ {n : ℕ} (b : Vec n) : QubitMat n :=
  Matrix.diagonal (fun y => zmod2Sign (dotProduct b y))

def pauliOp {n : ℕ} (a b : Vec n) : QubitMat n :=
  zmod2I (dotProduct a b) • (pauliX a * pauliZ b)

def permMatrix {n : ℕ} (π : Equiv.Perm (Vec n)) : QubitMat n :=
  fun y z => if y = π z then 1 else 0

def InC1 {n : ℕ} (U : QubitMat n) : Prop :=
  ∃ (α : ℂ) (a b : Vec n), ‖α‖ = 1 ∧ U = α • pauliOp a b

def InC2 {n : ℕ} (U : QubitMat n) : Prop :=
  IsUnitary U ∧ ∀ a b : Vec n, InC1 (U * pauliOp a b * U.conjTranspose)

def InC3 {n : ℕ} (U : QubitMat n) : Prop :=
  IsUnitary U ∧ ∀ a b : Vec n, InC2 (U * pauliOp a b * U.conjTranspose)

def InD2 {n : ℕ} (D : QubitMat n) : Prop :=
  ∃ (α : ℂ) (p s : Vec n → ZMod 2),
    ‖α‖ = 1 ∧ HasDegLe1 p ∧ HasDegLe2 s ∧
    D = Matrix.diagonal (fun y => α * zmod2I (p y) * zmod2Sign (s y))

noncomputable def hsInner {n : ℕ} (V U : QubitMat n) : ℂ :=
  ((2 : ℝ) ^ n : ℂ)⁻¹ * Matrix.trace (V.conjTranspose * U)

noncomputable def hsDist {n : ℕ} (V U : QubitMat n) : ℝ :=
  1 - ‖hsInner V U‖

noncomputable def p3Norm8 {n : ℕ} (W : QubitMat n) : ℝ :=
  ((4 : ℝ) ^ n)⁻¹ *
    ∑ x : Vec n × Vec n, ∑ y : Vec n × Vec n,
      ‖hsInner (pauliOp y.1 y.2) (W * pauliOp x.1 x.2 * W.conjTranspose)‖ ^ 4

noncomputable def p4Norm16 {n : ℕ} (U : QubitMat n) : ℝ :=
  ((4 : ℝ) ^ n)⁻¹ *
    ∑ y : Vec n × Vec n,
      p3Norm8 (U * pauliOp y.1 y.2 * U.conjTranspose)

end C3
