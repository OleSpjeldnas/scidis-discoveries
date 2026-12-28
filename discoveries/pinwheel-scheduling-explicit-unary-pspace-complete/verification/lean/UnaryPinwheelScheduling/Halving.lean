import UnaryPinwheelScheduling.UnaryLoop
open UnaryPinwheel
namespace Loop
variable {α : Type} (v : Word) (x : α → ℕ)
def raiseTerm (a : Term α) : Term (Inner α) := rename (fun i => some (some i)) a
@[simp] lemma raise_ok (a : Term α) (i z : ℕ) :
    eval v (frame x i z) (raiseTerm a) = eval v x a :=
  rename_ok _ _ _ _ _ (fun _ => rfl)

def twicePow (a cap : Term α) : Term α :=
  .loop a cap (.lit 1) (.op .mul acc (.lit 2))
lemma twice_ok (a cap : Term α) :
    eval v x (twicePow a cap) = min (eval v x cap) (2 ^ eval v x a) := by
  apply invariant v x a cap (.lit 1) (.op .mul acc (.lit 2))
    (fun i z => z = min (eval v x cap) (2^i))
  · rfl
  intro i _ z hz
  simp only [ev_op,ev_lit,ev_acc,op_mul,pow_succ]
  omega

lemma log_le (n k : ℕ) : log2Succ n ≤ k ↔ n < 2^k := by
  constructor
  · exact fun h => (lt_two_pow_log2Succ n).trans_le (Nat.pow_le_pow_right (by decide) h)
  intro h
  by_contra! h'
  have a := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1 ≤ log2Succ n from h')
  have b := two_pow_log2Succ_le n
  rw [pow_succ] at a
  by_cases e : n = 0
  · subst n;rw [log2Succ] at h';simp at h'
  omega

def binaryLength (a : Term α) : Term α :=
  .loop (plusOne a) (plusOne a) (.lit 0)
    (.cond (.op .sub (twicePow acc (plusOne (raiseTerm a))) (raiseTerm a)) acc (plusOne acc))
lemma log_ok (a : Term α) : eval v x (binaryLength a) = log2Succ (eval v x a) := by
  let y := eval v x a
  have h : log2Succ y ≤ y+1 := (log_le _ _).mpr
    ((Nat.lt_succ_self y).trans (Nat.lt_two_pow_self (n:=y+1)))
  suffices eval v x (binaryLength a) = min (eval v x (plusOne a)) (log2Succ y) from
    this.trans (min_eq_right h)
  unfold binaryLength
  apply invariant _ _ _ _ _ _ (fun i z => z = min i (log2Succ y))
  · simp
  intro i hi z hz
  simp only [ev_cond,ev_op,op_sub,ev_acc,plusOne_ok,twice_ok,raise_ok]
  unfold chooseNat
  have : log2Succ y ≤ z ↔ y < 2^z := log_le y z
  unfold y at *
  split <;> omega
end Loop
#print axioms Loop.log_ok
