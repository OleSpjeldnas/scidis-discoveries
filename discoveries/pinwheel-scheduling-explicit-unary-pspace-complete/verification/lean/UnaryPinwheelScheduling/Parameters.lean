import UnaryPinwheelScheduling.Halving
open UnaryPinwheel PolyBridge
namespace Loop
structure DailyAccess (f : Word → OrdinaryDaily) where
  m : Term Empty
  w : Term Empty
  b : Term Unit
  d : Term Unit
  hm : ∀ v, eval v Empty.elim m = (f v).m
  hw : ∀ v, eval v Empty.elim w = (f v).w
  hb : ∀ v (i : Fin (f v).m), eval v (fun _ => i.val) b = (f v).b i
  hd : ∀ v (i : Fin (f v).m), eval v (fun _ => i.val) d = (f v).d i

namespace DailyAccess
variable {f : Word → OrdinaryDaily} (p : DailyAccess f) (v : Word)
def maximum : Term Empty :=
  .loop p.m p.w (.lit 0) (.op .add acc (.op .sub (app p.d idx) acc))
def quantity (k : ℕ) : Term Empty :=
  .loop p.m (ceiling k) (.lit 1) (.op .add acc (.op .sub (app p.b idx) (.lit 1)))

lemma max_append (l : List ℕ) (n : ℕ) : listMaxAux (l ++ [n]) = max (listMaxAux l) n := by
  induction l with
  | nil => simp [listMaxAux]
  | cons a l ih => simp only [List.cons_append,listMaxAux,ih,max_assoc]

lemma maximum_ok : eval v Empty.elim p.maximum = computableD (f v).d := by
  let l := (List.finRange (f v).m).map (f v).d
  have hl : l.length = (f v).m := by simp [l]
  suffices eval v Empty.elim p.maximum = listMaxAux (l.take (eval v Empty.elim p.m)) by
    rw [p.hm,← hl,List.take_length] at this;exact this
  unfold maximum
  apply invariant _ _ _ _ _ _ (fun i z => z = listMaxAux (l.take i))
  · simp [listMaxAux]
  intro i hi z hz
  rw [p.hm] at hi
  have h : i < l.length := hl.symm ▸ hi
  have hd : l[i] = (f v).d ⟨i,hi⟩ := by simp [l]
  have le : listMaxAux (l.take i) < (f v).w := by
    apply listMaxAux_lt (f v).hw
    intro a ha
    have ha := List.mem_of_mem_take ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact (f v).hd j
  have hh := (f v).hd ⟨i,hi⟩
  have hg := p.hd v ⟨i,hi⟩
  simp only [p.hw,ev_op,op_add,op_sub,ev_acc,app_ok,ev_idx]
  rw [List.take_succ_eq_append_getElem h,max_append,hd,hg]
  omega

lemma quantity_ok {k : ℕ} (hk : computableB (f v).b ≤ (v.length+2)^k) :
    eval v Empty.elim (p.quantity k) = computableB (f v).b := by
  let l := (List.finRange (f v).m).map (fun j => (f v).b j - 1)
  have hl : l.length = (f v).m := by simp [l]
  change 1 + l.sum ≤ _ at hk
  suffices eval v Empty.elim (p.quantity k) = 1 + (l.take (eval v Empty.elim p.m)).sum by
    rw [p.hm,← hl,List.take_length] at this;exact this
  unfold quantity
  apply invariant _ _ _ _ _ _ (fun i z => z = 1 + (l.take i).sum)
  · simp only [ev_lit,ceiling_ok,List.take_zero,List.sum_nil];omega
  intro i hi z hz
  rw [p.hm] at hi
  have h : i < l.length := hl.symm ▸ hi
  have hd : l[i] = (f v).b ⟨i,hi⟩ - 1 := by simp [l]
  have hg := p.hb v ⟨i,hi⟩
  have he := congrArg List.sum (List.take_append_drop (i+1) l)
  rw [List.sum_append,List.take_succ_eq_append_getElem h,List.sum_append,List.sum_singleton,hd] at he
  simp only [ceiling_ok,ev_op,op_add,op_sub,ev_acc,ev_lit,app_ok,ev_idx]
  rw [List.take_succ_eq_append_getElem h,List.sum_append,List.sum_singleton,hd,hg]
  omega

def exponent (k : ℕ) : Term Empty :=
  let r := binaryLength p.maximum
  .op .add (.cond r r (.lit 1))
    (binaryLength (plusOne (.op .mul (.op .mul (p.quantity k) p.w) p.maximum)))

lemma exponent_ok {k : ℕ} (hk : computableB (f v).b ≤ (v.length+2)^k) :
    eval v Empty.elim (p.exponent k) = (computableStretchParams (f v)).k := by
  simp only [exponent,ev_op,op_add,op_mul,ev_cond,ev_lit,log_ok,plusOne_ok,maximum_ok,
    quantity_ok p v hk,p.hw,computableStretchParams,chooseNat]
  rw [Nat.add_comm (computableB _ * _ * _) 1]
  split <;> omega
end DailyAccess
end Loop
#print axioms Loop.DailyAccess.exponent_ok
