import S1Equivalence.Main

/-!
# Ingredients of the concrete witness

The rational numbers are a `LinearOrderedField`, so the class of the base library is inhabited. A noise model that applies
one given single-location fault with probability `p`, and nothing otherwise, is local stochastic with parameter `p`.
-/

namespace PaperS1

open HUFTransversalCNOT Classical

/-- The rational numbers as an ordered field of the base library. -/
instance ratField : LinearOrderedField Rat where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  le := (· ≤ ·)
  lt := (· < ·)
  add_comm := Rat.add_comm
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_neg := Rat.add_neg_cancel
  mul_comm := Rat.mul_comm
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  zero_ne_one := by decide
  mul_inv_cancel := Rat.mul_inv_cancel
  le_refl _ := Rat.le_refl
  le_trans _ _ _ := Rat.le_trans
  le_antisymm _ _ := Rat.le_antisymm
  le_total _ _ := Rat.le_total
  lt_iff _ _ := Rat.lt_iff_le_and_ne
  add_le_add_left _ _ _ h := Rat.add_le_add_left.mpr h
  mul_nonneg _ _ := Rat.mul_nonneg
  zero_lt_one := by decide

/-- One CNOT from block `0` to block `1`. -/
def oneCnot : TransversalMatching 2 where
  ctrlOf b := if b = 1 then some 0 else none
  tgtOf a := if a = 0 then some 1 else none
  ctrl_tgt_iff := by decide
  no_self := by decide
  disjoint := by decide

variable {D r m d : Nat} {layers : Fin D → TransversalMatching m}

/-- No fault. -/
def noFault : Faults r d layers := ⟨fun _ _ _ => .I, fun _ _ _ _ => (.I, .I)⟩

theorem noFault_at (ℓ : Loc r d layers) : ¬ (noFault (layers := layers)).At ℓ := by
  cases ℓ <;> simp [noFault, Faults.At]

/-- The fault pattern `F` in the outcome `true` and no fault in the outcome `false`. -/
def coin (F : Faults r d layers) (b : Bool) : Faults r d layers := if b then F else noFault

theorem exists_coin {R : Type} [K : LinearOrderedField R] {F : Faults r d layers} (hF : F.Single) {p : R}
    (h0 : K.le K.zero p) (h1 : K.le p K.one) :
    ∃ μ : FinProb Bool R, LocalStochastic μ (coin F) p ∧ prob μ (fun _ => True) = K.one ∧
      prob μ (fun b => b = true) = p := by
  let μ : FinProb Bool R := ⟨[true, false], fun b => if b then p else fSub K.one p, by
    intro b _; cases b
    · exact sub_nonneg_of_le h1
    · exact h0⟩
  have hprob : ∀ (E : Bool → Prop) [DecidablePred E], prob μ E =
      K.add (if E true then p else K.zero) (if E false then fSub K.one p else K.zero) := by
    intro E _
    simp only [prob, μ, sumList_cons, sumList_nil, add_zero, ite_true, Bool.false_eq_true, ite_false]
  have hone : K.add p (fSub K.one p) = K.one := by
    unfold fSub
    rw [K.add_comm K.one, ← K.add_assoc, K.add_neg, K.zero_add]
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro L hL
    rw [hprob]
    cases L with
    | nil => simp only [List.not_mem_nil, false_imp_iff, implies_true, ite_true, List.length_nil, fPow, hone]; exact K.le_refl _
    | cons ℓ L =>
      have hf : ¬ ∀ ℓ' ∈ ℓ :: L, (coin F false).At ℓ' := fun h => noFault_at ℓ (h ℓ (by simp))
      rw [ite_eq_right hf, add_zero]
      split
      · rename_i ht
        cases L with
        | nil => simp only [List.length_singleton, fPow, K.one_mul]; exact K.le_refl _
        | cons ℓ' L =>
          obtain ⟨ℓ0, h⟩ := hF
          have e1 := h ℓ (ht ℓ (by simp))
          have e2 := h ℓ' (ht ℓ' (by simp))
          simp [e1, e2] at hL
      · exact fPow_nonneg h0 _
  · rw [hprob]; simp only [ite_true, hone]
  · rw [hprob]; simp only [ite_true, Bool.false_eq_true, ite_false, add_zero]

end PaperS1
