import UnaryPinwheelScheduling.Parameters
open UnaryPinwheel PolyBridge
namespace Loop
def deadlines (i : OrdinaryDaily) :=
  stretchedDeadlineList i.w i.m i.b i.d (computableStretchParams i).k

namespace DailyAccess
variable {f : Word → OrdinaryDaily} (p : DailyAccess f) (v : Word) {k : ℕ}
def listLen (k : ℕ) : Term Empty :=
  .op .add p.m (.op .mul (p.exponent k) p.w)
def item (k : ℕ) : Term Unit :=
  let i := Term.var ()
  let w := closed p.w
  let m := closed p.m
  let e := closed (p.exponent k)
  .cond (.op .sub m i)
    (.op .add (.op .mul (.op .mul w (twicePow e (ceiling k))) p.b) p.d)
    (.op .mul w (twicePow (plusOne (.op .quot (.op .sub i m) w)) (ceiling k)))

@[simp] lemma op_quot (a b : ℕ) : operate .quot a b = a / b := rfl
@[simp] lemma var_ok {α : Type} (v : Word) (x : α → ℕ) (i : α) : eval v x (.var i) = x i := rfl
def budget (i : OrdinaryDaily) := computableB i.b + (computableStretchParams i).T
lemma item_ok (hk : budget (f v) ≤ (v.length+2)^k) (i : ℕ) (hi : i < (deadlines (f v)).length) :
    eval v (fun _ => i) (p.item k) = (deadlines (f v))[i] := by
  have hb : computableB (f v).b ≤ (v.length+2)^k := (Nat.le_add_right ..).trans hk
  have ht : 2 ^ (computableStretchParams (f v)).k ≤ (v.length+2)^k :=
    (Nat.le_mul_of_pos_left _ (f v).hw).trans ((Nat.le_add_left ..).trans hk)
  simp only [item,ev_cond,ev_op,op_sub,op_mul,op_add,op_quot,closed_ok,p.hm,p.hw,
    twice_ok,ceiling_ok,exponent_ok p v hb,plusOne_ok,var_ok,min_eq_right ht]
  have he := stretchedDeadlineList_get_eq (f v) (computableStretchParams (f v)).k ⟨i,hi⟩
  rw [List.get_eq_getElem] at he
  refine Eq.trans ?_ he.symm
  unfold chooseNat stretchedAgentEquivList
  by_cases h : i < (f v).m
  · simp only [Equiv.coe_fn_mk,h, ↓reduceDIte,ite_eq_right (show (f v).m - i ≠ 0 by omega),stretchedDeadline]
    rw [p.hb v ⟨i,h⟩,p.hd v ⟨i,h⟩]
  · have hq : (i - (f v).m) / (f v).w < (computableStretchParams (f v)).k := by
      apply Nat.div_lt_of_lt_mul
      rw [mul_comm]
      unfold deadlines at hi
      rw [length_stretchedDeadlineList] at hi
      omega
    have hs := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hq)).trans ht
    simp only [Equiv.coe_fn_mk,h, ↓reduceDIte,ite_eq_left (show (f v).m - i = 0 by omega),stretchedDeadline,
      min_eq_right hs]

def access (k : ℕ) (hk : ∀ v, budget (f v) ≤ (v.length+2)^k) (p : DailyAccess f) :
    Access (fun v => deadlines (f v)) where
  n := p.listLen k
  item := p.item k
  n_ok v := by
    have hb : computableB (f v).b ≤ (v.length+2)^k := (Nat.le_add_right ..).trans (hk v)
    simp [listLen,p.hm,p.hw,exponent_ok p v hb,deadlines,length_stretchedDeadlineList]
  item_ok v := p.item_ok v (hk v)
end DailyAccess
end Loop
#print axioms Loop.DailyAccess.access
