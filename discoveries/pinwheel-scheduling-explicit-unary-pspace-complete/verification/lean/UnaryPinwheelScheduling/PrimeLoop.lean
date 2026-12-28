import UnaryPinwheelScheduling.Divisors
open UnaryPinwheel PolyBridge
namespace Loop
variable {α : Type} (v : Word) (x : α → ℕ)
def plusOne (a : Term α) : Term α := .op .add a (.lit 1)
def lim (a : Term α) : Term α :=
  let b := Term.op .add a (.lit 3)
  .op .mul (.lit 2) (.op .mul b b)
@[simp] lemma plusOne_ok (a : Term α) : eval v x (plusOne a) = eval v x a + 1 := rfl
@[simp] lemma lim_ok (a : Term α) : eval v x (lim a) = limit (eval v x a) := rfl

def advance : Term (Inner α) := .cond (test acc) acc (plusOne acc)
lemma advance_ok (i z : ℕ) : eval v (frame x i z) advance = if z.Prime then z else z+1 := by
  have h := test_ok v (frame x i z) acc
  rw [ev_acc] at h
  unfold advance
  rw [ev_cond,plusOne_ok,ev_acc]
  unfold chooseNat
  split <;> split <;> simp_all

def nextP (a : Term α) : Term α :=
  .loop (lim (plusOne a)) (lim (plusOne a)) (plusOne a) advance

lemma next_ok (a : Term α) : eval v x (nextP a) = primesAfter (eval v x a) 0 := by
  let n := eval v x a
  let p := primesAfter n 0
  obtain ⟨hn,hp⟩ := (primesAfter_spec n).2 0
  have h : p ≤ limit (n+1) := prime_bound n 0
  change n < p at hn
  change p.Prime at hp
  let P := fun i z : ℕ => z = min (n+1+i) p
  have inv : P (eval v x (lim (plusOne a))) (eval v x (nextP a)) := by
    apply invariant
    · change min (limit (n+1)) (n+1) = min (n+1+0) p
      omega
    intro i _ z hz
    unfold P at hz ⊢
    rw [advance_ok,lim_ok,plusOne_ok]
    change min (limit (n+1)) _ = _
    split
    next hq =>
      have hx : p ≤ z := Nat.find_min' (Nat.exists_infinite_primes (n+1)) ⟨by omega,hq⟩
      omega
    next hq =>
      have : z ≠ p := fun e => hq (e.symm ▸ hp)
      omega
  exact inv.trans (min_eq_right (by change p ≤ n+1+limit (n+1);omega))

def nth (a i : Term α) : Term α :=
  .loop (plusOne i) (lim (.op .add (plusOne a) i)) a (nextP acc)
lemma nth_ok (a i : Term α) : eval v x (nth a i) = primesAfter (eval v x a) (eval v x i) := by
  let n := eval v x a
  let j := eval v x i
  let P : ℕ → ℕ → Prop := fun k z => match k with
    | 0 => z = n
    | t+1 => z = primesAfter n t
  change P (eval v x (plusOne i)) (eval v x (nth a i))
  apply invariant
  · change min (limit (n+1+j)) n = n
    exact min_eq_right (((primesAfter_spec n).2 j).1.le.trans (prime_bound n j))
  intro k hk z hz
  change k < j+1 at hk
  rw [next_ok,ev_acc]
  change min (limit (n+1+j)) (primesAfter z 0) = primesAfter n k
  have eq : primesAfter z 0 = primesAfter n k := by
    cases k with
    | zero => change z = n at hz;rw [hz]
    | succ t => change z = primesAfter n t at hz;rw [hz];rfl
  rw [eq]
  exact min_eq_right ((prime_bound n k).trans (limit_mono (by omega)))
end Loop
#print axioms Loop.nth_ok
