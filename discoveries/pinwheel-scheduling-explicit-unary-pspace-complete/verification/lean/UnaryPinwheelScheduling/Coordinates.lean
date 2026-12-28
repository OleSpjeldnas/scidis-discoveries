import UnaryPinwheelScheduling.RankSelect
open UnaryPinwheel PolyBridge
namespace Loop
variable {α : Type} (v : Word) (x : α → ℕ)
def pair (a b : Term α) : Term α :=
  .cond (.op .sub b a) (.op .add (.op .mul b b) a)
    (.op .add (.op .add (.op .mul a a) a) b)
def root (a : Term α) : Term α :=
  .loop a a (.lit 0)
    (.cond (.op .sub (.op .mul (plusOne acc) (plusOne acc)) (raiseTerm a)) acc (plusOne acc))
def left (a : Term α) : Term α :=
  let s := root a
  let r := Term.op .sub a (.op .mul s s)
  .cond (.op .sub s r) r s
def right (a : Term α) : Term α :=
  let s := root a
  let r := Term.op .sub a (.op .mul s s)
  .cond (.op .sub s r) s (.op .sub r s)

lemma root_ok (a : Term α) : eval v x (root a) = (eval v x a).sqrt := by
  suffices eval v x (root a) = min (eval v x a) (eval v x a).sqrt from
    this.trans (min_eq_right (Nat.sqrt_le_self _))
  unfold root
  apply invariant _ _ _ _ _ _ (fun i z => z = min i (eval v x a).sqrt)
  · simp
  intro i hi z hz
  simp only [ev_cond,ev_op,op_sub,op_mul,ev_acc,plusOne_ok,raise_ok,chooseNat]
  have h := Nat.le_sqrt (m := z+1) (n := eval v x a)
  split <;> omega
lemma pair_ok (a b : Term α) :
    eval v x (pair a b) = Nat.pair (eval v x a) (eval v x b) := by
  simp only [pair,ev_cond,ev_op,op_add,op_mul,op_sub]
  unfold chooseNat Nat.pair
  split <;> split <;> omega
lemma left_ok (a : Term α) : eval v x (left a) = (Nat.unpair (eval v x a)).1 := by
  simp only [left,ev_cond,ev_op,op_sub,op_mul,root_ok,chooseNat,Nat.unpair]
  split_ifs <;> simp only <;> omega
lemma right_ok (a : Term α) : eval v x (right a) = (Nat.unpair (eval v x a)).2 := by
  simp only [right,ev_cond,ev_op,op_sub,op_mul,root_ok,chooseNat,Nat.unpair]
  split_ifs <;> simp only <;> omega

theorem pair_small {X : Type} {s f g : X → ℕ} (a : Small s f) (b : Small s g) :
    Small s (fun t => Nat.pair (f t) (g t)) := by
  apply ((((a.mul a).add (b.mul b)).add a).add b).mono
  intro t
  unfold Nat.pair
  split <;> omega

theorem inflate {X : Type} {s f : X → ℕ} (a : Small s f) :
    ∃ k, ∀ t : X, ∀ i j : ℕ, i ≤ f t → j ≤ f t → Nat.pair i j < (s t+2)^k := by
  obtain ⟨k,hk⟩ := (((a.mul a).add a).add a).add (Small.const 1)
  refine ⟨k,fun t i j hi hj => ?_⟩
  specialize hk t
  dsimp only at hk
  have := Nat.mul_le_mul hi hi
  have := Nat.mul_le_mul hj hj
  unfold Nat.pair
  split <;> omega
end Loop
#print axioms Loop.left_ok
#print axioms Loop.right_ok
#print axioms Loop.inflate
