import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite saturation lemma for short-clock forcing

Finite saturation gives two equality conditions.
given a finite index type `I`, positive integers `b i ≥ 1`, `w ≥ 1` with
`∑ i, (1 : ℚ) / b i = w`, and `B = 1 + ∑ i, (b i - 1)`, any
`Y : I → ℕ → ℕ` satisfying

* `∀ l < B, ∑ i, Y i l ≤ w`, and
* `∀ i j, j + b i ≤ B → 1 ≤ ∑ a : Fin (b i), Y i (j + a.val)`

must satisfy BOTH equalities:

* `∑ i, Y i 0 = w`, and
* `∀ i, ∑ a : Fin (b i), Y i a.val = 1`.

The proof avoids polynomials entirely by reindexing sums over the dependent
product `Ω = ∀ i : I, Fin (b i)` via the involutive coordinate swap
`(x, a) ↦ (Function.update x i a, x i)` on `Ω × Fin (b i)`.
-/

namespace UnaryPinwheel

section FiniteSaturation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The tuple space `Ω = ∏ i, Fin (b i)`. -/
abbrev TupleSpace (b : I → ℕ) := ∀ i : I, Fin (b i)

/-- The total offset `L(x) = ∑ i, (x i).val`. -/
def tupleSum (b : I → ℕ) (x : TupleSpace b) : ℕ :=
  ∑ i : I, (x i).val

/-- The erased offset `Jᵢ(x) = ∑ h ≠ i, (x h).val`. -/
def erasedSum (b : I → ℕ) (i : I) (x : TupleSpace b) : ℕ :=
  ∑ h ∈ Finset.univ.erase i, (x h).val

/-- The zero tuple `o : ∏ i, Fin (b i)`. -/
def zeroTuple (b : I → ℕ) (hb : ∀ i, 1 ≤ b i) : TupleSpace b :=
  fun i => ⟨0, hb i⟩

lemma tupleSum_eq_erasedSum_add (b : I → ℕ) (i : I) (x : TupleSpace b) :
    tupleSum b x = erasedSum b i x + (x i).val := by
  unfold tupleSum erasedSum
  rw [← Finset.add_sum_erase Finset.univ (fun h => (x h).val) (Finset.mem_univ i), add_comm]

lemma erasedSum_update (b : I → ℕ) (i : I) (x : TupleSpace b) (a : Fin (b i)) :
    erasedSum b i (Function.update x i a) = erasedSum b i x := by
  unfold erasedSum
  refine Finset.sum_congr rfl fun h hh => ?_
  have hne : h ≠ i := Finset.ne_of_mem_erase hh
  simp [Function.update_of_ne hne]

omit [DecidableEq I] in
lemma tupleSum_lt_B (b : I → ℕ) (x : TupleSpace b) :
    tupleSum b x < 1 + ∑ i : I, (b i - 1) := by
  have hle : tupleSum b x ≤ ∑ i : I, (b i - 1) := by
    unfold tupleSum
    refine Finset.sum_le_sum fun i _ => ?_
    omega
  omega

lemma erasedSum_add_b_le_B (b : I → ℕ) (hb : ∀ i, 1 ≤ b i) (i : I) (x : TupleSpace b) :
    erasedSum b i x + b i ≤ 1 + ∑ h : I, (b h - 1) := by
  have hle : erasedSum b i x ≤ ∑ h ∈ Finset.univ.erase i, (b h - 1) := by
    unfold erasedSum
    refine Finset.sum_le_sum fun h _ => ?_
    omega
  have hsplit : ∑ h : I, (b h - 1) = (b i - 1) + ∑ h ∈ Finset.univ.erase i, (b h - 1) := by
    rw [← Finset.add_sum_erase Finset.univ (fun h => b h - 1) (Finset.mem_univ i)]
  have hbi : 1 ≤ b i := hb i
  omega

omit [DecidableEq I] in
lemma tupleSum_zero (b : I → ℕ) (hb : ∀ i, 1 ≤ b i) :
    tupleSum b (zeroTuple b hb) = 0 := by
  simp [tupleSum, zeroTuple]

lemma erasedSum_zero (b : I → ℕ) (hb : ∀ i, 1 ≤ b i) (i : I) :
    erasedSum b i (zeroTuple b hb) = 0 := by
  simp [erasedSum, zeroTuple]

/-- The involutive coordinate swap `(x, a) ↦ (Function.update x i a, x i)`. -/
def coordSwap (b : I → ℕ) (i : I) : TupleSpace b × Fin (b i) ≃ TupleSpace b × Fin (b i) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by
    rintro ⟨x, a⟩
    ext h
    · by_cases hhi : h = i
      · subst hhi; simp
      · simp [Function.update_of_ne hhi]
    · simp
  right_inv := by
    rintro ⟨x, a⟩
    ext h
    · by_cases hhi : h = i
      · subst hhi; simp
      · simp [Function.update_of_ne hhi]
    · simp

/-- The convolution identity:
    `b i * ∑ x, Y i (L(x)) = ∑ x, ∑ a : Fin (b i), Y i (J_i(x) + a)`. -/
lemma mul_sum_tupleSum_eq (b : I → ℕ) (Y : I → ℕ → ℕ) (i : I) :
    b i * ∑ x : TupleSpace b, Y i (tupleSum b x) =
      ∑ x : TupleSpace b, ∑ a : Fin (b i), Y i (erasedSum b i x + a.val) := by
  have hcard : b i = ∑ _a : Fin (b i), (1 : ℕ) := by simp
  calc
    b i * ∑ x : TupleSpace b, Y i (tupleSum b x)
        = ∑ x : TupleSpace b, ∑ _a : Fin (b i), Y i (tupleSum b x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [Finset.sum_const]
    _ = ∑ p : TupleSpace b × Fin (b i), Y i (tupleSum b p.1) := by
            rw [Fintype.sum_prod_type]
    _ = ∑ p : TupleSpace b × Fin (b i), Y i (tupleSum b (coordSwap b i p).1) := by
            symm
            exact Equiv.sum_comp (coordSwap b i) (fun p => Y i (tupleSum b p.1))
    _ = ∑ p : TupleSpace b × Fin (b i), Y i (erasedSum b i p.1 + p.2.val) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            change Y i (tupleSum b (Function.update p.1 i p.2)) = _
            rw [tupleSum_eq_erasedSum_add b i, erasedSum_update b i]
            simp
    _ = ∑ x : TupleSpace b, ∑ a : Fin (b i), Y i (erasedSum b i x + a.val) := by
            rw [Fintype.sum_prod_type]

/-- Helper: if a sum of nonnegative terms bounded below by `c` equals `card * c`,
    then every term equals `c`. -/
private lemma eq_of_sum_eq_const {α : Type*} [Fintype α] {f : α → ℕ} {c : ℕ}
    (hge : ∀ a, c ≤ f a) (hsum : ∑ a : α, f a = Fintype.card α * c) (a : α) :
    f a = c := by
  have hzero : ∑ x : α, (f x - c) = 0 := by
    have hsplit : ∑ x : α, (f x - c) + ∑ _x : α, c = ∑ x : α, f x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hge x)
    have hconst : ∑ _x : α, c = Fintype.card α * c := by
      simp [Finset.sum_const, Finset.card_univ]
    omega
  have ha : f a - c = 0 := (Finset.sum_eq_zero_iff.mp hzero) a (Finset.mem_univ a)
  have hga := hge a
  omega

/-- Helper: if a sum of terms bounded above by `c` equals `card * c`,
    then every term equals `c`. -/
private lemma eq_of_sum_le_eq_const {α : Type*} [Fintype α] {f : α → ℕ} {c : ℕ}
    (hle : ∀ a, f a ≤ c) (hsum : ∑ a : α, f a = Fintype.card α * c) (a : α) :
    f a = c := by
  have hzero : ∑ x : α, (c - f x) = 0 := by
    have hsplit : ∑ x : α, (c - f x) + ∑ x : α, f x = ∑ _x : α, c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (hle x)
    have hconst : ∑ _x : α, c = Fintype.card α * c := by
      simp [Finset.sum_const, Finset.card_univ]
    omega
  have ha : c - f a = 0 := (Finset.sum_eq_zero_iff.mp hzero) a (Finset.mem_univ a)
  have hla := hle a
  omega

/-- **Finite saturation lemma** with both equality conclusions. -/
theorem finite_saturation
    (b : I → ℕ) (hb : ∀ i, 1 ≤ b i) (w : ℕ)
    (hrate : ∑ i : I, (1 : ℚ) / (b i : ℚ) = (w : ℚ))
    (Y : I → ℕ → ℕ)
    (hcap : ∀ l < 1 + ∑ i : I, (b i - 1), ∑ i : I, Y i l ≤ w)
    (hwin : ∀ i j, j + b i ≤ 1 + ∑ h : I, (b h - 1) →
      1 ≤ ∑ a : Fin (b i), Y i (j + a.val)) :
    (∑ i : I, Y i 0 = w) ∧ (∀ i : I, ∑ a : Fin (b i), Y i a.val = 1) := by
  let N : ℕ := Fintype.card (TupleSpace b)
  let C : I → ℕ := fun i => ∑ x : TupleSpace b, Y i (tupleSum b x)
  have hinner_ge : ∀ i (x : TupleSpace b), 1 ≤ ∑ a : Fin (b i), Y i (erasedSum b i x + a.val) :=
    fun i x => hwin i (erasedSum b i x) (erasedSum_add_b_le_B b hb i x)
  have hbC_ge : ∀ i, N ≤ b i * C i := by
    intro i
    calc
      N = ∑ _x : TupleSpace b, (1 : ℕ) := by simp [N]
      _ ≤ ∑ x : TupleSpace b, ∑ a : Fin (b i), Y i (erasedSum b i x + a.val) :=
            Finset.sum_le_sum fun x _ => hinner_ge i x
      _ = b i * C i := (mul_sum_tupleSum_eq b Y i).symm
  have hC_ge_rat : ∀ i, (N : ℚ) / (b i : ℚ) ≤ (C i : ℚ) := by
    intro i
    have hbi_pos : (0 : ℚ) < (b i : ℚ) := by exact_mod_cast (hb i)
    rw [div_le_iff₀ hbi_pos]
    have hnat : (N : ℚ) ≤ (b i : ℚ) * (C i : ℚ) := by exact_mod_cast (hbC_ge i)
    linarith
  have hsum_lower : (N * w : ℚ) ≤ ∑ i : I, (C i : ℚ) := by
    calc
      (N * w : ℚ) = (N : ℚ) * ∑ i : I, (1 : ℚ) / (b i : ℚ) := by rw [hrate]
      _ = ∑ i : I, (N : ℚ) / (b i : ℚ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : I, (C i : ℚ) := Finset.sum_le_sum fun i _ => hC_ge_rat i
  have hrow_le : ∀ x : TupleSpace b, ∑ i : I, Y i (tupleSum b x) ≤ w :=
    fun x => hcap (tupleSum b x) (tupleSum_lt_B b x)
  have hsum_C_eq : ∑ i : I, C i = ∑ x : TupleSpace b, ∑ i : I, Y i (tupleSum b x) := by
    simp only [C]
    rw [Finset.sum_comm]
  have hsum_upper_nat : ∑ i : I, C i ≤ N * w := by
    rw [hsum_C_eq]
    calc
      ∑ x : TupleSpace b, ∑ i : I, Y i (tupleSum b x)
          ≤ ∑ _x : TupleSpace b, w := Finset.sum_le_sum fun x _ => hrow_le x
      _ = N * w := by simp [N, Finset.sum_const, Finset.card_univ]
  have hsum_C_eq_Nw_rat : ∑ i : I, (C i : ℚ) = (N * w : ℚ) := by
    have hup : ∑ i : I, (C i : ℚ) ≤ (N * w : ℚ) := by exact_mod_cast hsum_upper_nat
    linarith
  have hsum_C_eq_Nw : ∑ i : I, C i = N * w := by exact_mod_cast hsum_C_eq_Nw_rat
  have hrow_eq : ∑ i : I, Y i 0 = w := by
    have h0 := eq_of_sum_le_eq_const hrow_le (by rw [← hsum_C_eq, hsum_C_eq_Nw]) (zeroTuple b hb)
    rwa [tupleSum_zero b hb] at h0
  have hC_eq_rat : ∀ i, (C i : ℚ) = (N : ℚ) / (b i : ℚ) := by
    intro i
    have hdiff_zero : ∑ j : I, ((C j : ℚ) - (N : ℚ) / (b j : ℚ)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_C_eq_Nw_rat]
      have hl : ∑ j : I, (N : ℚ) / (b j : ℚ) = (N * w : ℚ) := by
        rw [← hrate, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hnonneg : ∀ j ∈ (Finset.univ : Finset I), (0 : ℚ) ≤ (C j : ℚ) - (N : ℚ) / (b j : ℚ) :=
      fun j _ => sub_nonneg.mpr (hC_ge_rat j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero i (Finset.mem_univ i)
    linarith
  have hwin_eq : ∀ i : I, ∑ a : Fin (b i), Y i a.val = 1 := by
    intro i
    have hbi_ne : (b i : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hb i))
    have hbC_eq_rat : ((b i * C i : ℕ) : ℚ) = (N : ℚ) := by
      push_cast
      rw [hC_eq_rat i]
      exact mul_div_cancel₀ (N : ℚ) hbi_ne
    have hbC_eq : b i * C i = N := by exact_mod_cast hbC_eq_rat
    have hsum_eq : ∑ x : TupleSpace b, ∑ a : Fin (b i), Y i (erasedSum b i x + a.val) =
        Fintype.card (TupleSpace b) * 1 := by
      rw [← mul_sum_tupleSum_eq b Y i, mul_one]
      exact hbC_eq
    have h0 := eq_of_sum_eq_const (hinner_ge i) hsum_eq (zeroTuple b hb)
    simpa [erasedSum_zero b hb i] using h0
  exact ⟨hrow_eq, hwin_eq⟩

end FiniteSaturation

end UnaryPinwheel

#print axioms UnaryPinwheel.finite_saturation
