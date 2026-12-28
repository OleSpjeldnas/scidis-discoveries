import UnaryPinwheelScheduling.Scanner
open UnaryPinwheel
namespace Scan

abbrev Vec (ds : List ℕ) := AgeSpace ds.get
variable {ds : List ℕ} {d : ℕ}
def head (x : Vec (d::ds)) : Fin d := x 0
def tail (x : Vec (d::ds)) : Vec ds := fun i => x i.succ
def join (x : Fin d) (xs : Vec ds) : Vec (d::ds) :=
  Fin.cons (α:=fun i : Fin (ds.length+1) => Fin ((d::ds).get i)) x xs
@[simp] lemma head_join (x : Fin d) (xs : Vec ds) : head (join x xs) = x := rfl
@[simp] lemma tail_join (x : Fin d) (xs : Vec ds) : tail (join x xs) = xs := by
  funext i; exact Fin.cons_succ (α:=fun i : Fin (ds.length+1) => Fin ((d::ds).get i)) x xs i
lemma join_tail (x : Vec (d::ds)) : join (head x) (tail x) = x := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => exact congrFun (tail_join (head x) (tail x)) i

def field (d r : ℕ) := List.replicate r true ++ List.replicate (d-r+1) false
def code : (ds : List ℕ) → Vec ds → Word
  | [],_ => []
  | d::ds,x => field d (head x).val ++ code ds (tail x)

lemma field_len (x : Fin d) : (field d x.val).length = d + 1 := by simp [field];omega
lemma code_len (x : Vec ds) : (code ds x).length = (encodeUnary ds).length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [code,List.length_append,field_len,ih]
    simp [encodeUnary,encodeOne];omega

lemma inj (ds : List ℕ) : Function.Injective (code ds) := by
  induction ds with
  | nil => intro x y _; funext i;exact Fin.elim0 i
  | cons d ds ih =>
    intro x y e
    rw [code,code] at e
    obtain ⟨ha,hb⟩ := List.append_inj e ((field_len _).trans (field_len _).symm)
    have hh : head x = head y := by
      apply Fin.ext
      simpa [field,List.count_replicate] using congrArg (List.count true) ha
    exact (join_tail x).symm.trans ((congrArg₂ join hh (ih hb)).trans (join_tail y))

def Step (s : Bool) (x y : Vec ds) : Prop :=
  if s then ∀ i, (y i).val = (x i).val + 1 else ageEdge ds.get x y

lemma step_nil (s : Bool) (x y : Vec []) : Step s x y ↔ s = true := by
  cases s
  · exact ⟨fun ⟨i,_⟩ => Fin.elim0 i,fun h => by cases h⟩
  · exact ⟨fun _ => rfl,fun _ i => Fin.elim0 i⟩
lemma step_cons (s : Bool) (x y : Vec (d::ds)) :
    Step s x y ↔
    (s = false ∧ (head y).val = 0 ∧ Step true (tail x) (tail y)) ∨
    ((head y).val = (head x).val + 1 ∧ Step s (tail x) (tail y)) := by
  cases s
  · constructor
    · rintro ⟨i,hi,hh⟩
      induction i using Fin.cases with
      | zero => exact .inl ⟨rfl,hi,fun j => hh j.succ (Fin.succ_ne_zero j)⟩
      | succ i => exact .inr ⟨hh 0 (Fin.succ_ne_zero i).symm,i,hi,
          fun j hj => hh j.succ (fun he => hj (Fin.succ_injective _ he))⟩
    · rintro (⟨_,h,ht⟩|⟨h,i,hi,ht⟩)
      · refine ⟨0,h,?_⟩
        intro j
        induction j using Fin.cases with
        | zero => intro hf;exact (hf rfl).elim
        | succ j => exact fun _ => ht j
      · refine ⟨i.succ,hi,?_⟩
        intro j
        induction j using Fin.cases with
        | zero => exact fun _ => h
        | succ j => exact fun g => ht j (fun e => g (congrArg Fin.succ e))
  · constructor
    · exact fun h => .inr ⟨h 0,fun i => h i.succ⟩
    · rintro (⟨e,_⟩|⟨h,ht⟩)
      · cases e
      · intro i
        induction i using Fin.cases with
        | zero => exact h
        | succ i => exact ht i

def input (l : Row) := l.map Prod.fst
def left (l : Row) := l.map (fun c => c.2.1)
def right (l : Row) := l.map (fun c => c.2.2)
@[simp] lemma input_app (l t : Row) : input (l++t) = input l ++ input t := List.map_append
@[simp] lemma left_app (l t : Row) : left (l++t) = left l ++ left t := List.map_append
@[simp] lemma right_app (l t : Row) : right (l++t) = right l ++ right t := List.map_append

lemma rst_proj (r u : ℕ) : input (rst r u) = encodeOne (r+(u+1)) ∧
    left (rst r u) = field (r+(u+1)) r ∧ right (rst r u) = field (r+(u+1)) 0 := by
  simp only [input,left,right,rst,field,encodeOne,t0,zz,sep,List.map_append,List.map_cons,
    List.map_replicate,List.map_nil,Nat.add_sub_cancel_left,Nat.sub_zero,List.replicate_zero,List.nil_append]
  simp [List.replicate_add,List.append_assoc]
  induction u with
  | zero => simp
  | succ n ih => simpa only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] using ih
lemma inc_proj (r u : ℕ) : input (inc r u) = encodeOne (r+(u+2)) ∧
    left (inc r u) = field (r+(u+2)) r ∧ right (inc r u) = field (r+(u+2)) (r+1) := by
  simp only [input,left,right,inc,field,encodeOne,t1,up,zz,sep,List.map_append,List.map_cons,
    List.map_replicate,List.map_nil,Nat.add_sub_cancel_left,Nat.add_sub_add_left]
  simp [List.replicate_add,List.append_assoc]
  induction u with
  | zero => simp
  | succ n ih => simpa only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] using ih
end Scan
