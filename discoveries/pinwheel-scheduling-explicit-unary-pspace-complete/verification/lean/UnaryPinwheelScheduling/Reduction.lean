import UnaryPinwheelScheduling.Bounds
noncomputable section
open UnaryPinwheel
namespace PolyBridge
def weight {r s : ℕ} (R : CNFRelation r s) :=
  r + s + (R.clauses.map (fun cl => cl.lits.length + 3)).sum

theorem calendar_linear {r s : ℕ} (R : CNFRelation r s) :
    size (calendarOfCNF R) ≤ 600 * (weight R + 1) := by
  obtain ⟨_,_,hr,hw,hm⟩ := calendarOfCNF_size_bounds R
  unfold size weight
  rw [hr,hw]
  unfold bigL topV topU
  unfold cnfN at *
  omega

def reduce {r s : ℕ} (R : CNFRelation r s) : Word := Free.word (calendarOfCNF R)

theorem reduction :
    ∃ d : ℕ, ∀ {r s : ℕ} (R : CNFRelation r s),
      (HasBoolCycle R ↔ PW (reduce R)) ∧ (reduce R).length ≤ (weight R + 2)^d := by
  obtain ⟨e,he⟩ := word_bound
  refine ⟨11 * e, fun {r s} R => ⟨Free.cycle_iff_word _, (he _).trans ?_⟩⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have a : 2^10 ≤ (weight R + 2)^10 := Nat.pow_le_pow_left (by omega) _
  rw [show 11 = 10+1 from rfl,pow_succ]
  exact le_trans (by have := calendar_linear R; omega : size (calendarOfCNF R) + 2 ≤
    2^10 * (weight R + 2)) (Nat.mul_le_mul_right _ a)
end PolyBridge
#print axioms PolyBridge.reduction
