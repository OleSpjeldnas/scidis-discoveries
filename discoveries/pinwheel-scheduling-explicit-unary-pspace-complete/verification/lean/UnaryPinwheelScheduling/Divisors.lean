import UnaryPinwheelScheduling.Work
open UnaryPinwheel PolyBridge
namespace Loop
variable {α : Type} (v : Word) (x : α → ℕ)
abbrev Inner (α : Type) := Option (Option α)
def idx : Term (Inner α) := .var (some none)
def acc : Term (Inner α) := .var none
@[simp] lemma ev_acc (i a : ℕ) : eval v (frame x i a) acc = a := rfl
@[simp] lemma ev_idx (i a : ℕ) : eval v (frame x i a) idx = i := rfl
@[simp] lemma ev_lit (a : ℕ) : eval v x (.lit a) = a := rfl
@[simp] lemma ev_op (o : Op) (a b : Term α) :
    eval v x (.op o a b) = operate o (eval v x a) (eval v x b) := rfl
def chooseNat (b y n : ℕ) := if b = 0 then n else y
@[simp] lemma ev_cond (a b c : Term α) :
    eval v x (.cond a b c) = chooseNat (eval v x a) (eval v x b) (eval v x c) := rfl
lemma invariant (n c a : Term α) (body : Term (Inner α)) (P : ℕ → ℕ → Prop)
    (h0 : P 0 (min (eval v x c) (eval v x a)))
    (hs : ∀ i < eval v x n, ∀ z, P i z →
      P (i+1) (min (eval v x c) (eval v (frame x i z) body))) :
    P (eval v x n) (eval v x (.loop n c a body)) := by
  suffices ∀ k ≤ eval v x n, P k
      (iter (eval v x c) (eval v x a) (fun i z => run v (frame x i z) body) k).val from
    this _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => h0
  | succ k ih => exact fun hk => hs k hk _ (ih (by omega))

def divideTest : Term (Inner α) :=
  .cond (.op .sub idx (.lit 1)) (.cond (.op .rem acc idx) acc (.lit 0)) acc
def sieve (a : Term α) : Term α := .loop a a a divideTest
def test (a : Term α) : Term α := .cond (.op .sub a (.lit 1)) (sieve a) (.lit 0)

def EqDiv (p k z : ℕ) := (z = 0 ∨ z = p) ∧ (z = p ↔ ∀ m : ℕ, 2 ≤ m → m < k → ¬ m ∣ p)
@[simp] lemma op_sub (a b : ℕ) : operate .sub a b = a - b := rfl
@[simp] lemma op_add (a b : ℕ) : operate .add a b = a + b := rfl
@[simp] lemma op_rem (a b : ℕ) : operate .rem a b = a % b := rfl
@[simp] lemma op_mul (a b : ℕ) : operate .mul a b = a * b := rfl
lemma sieve_ok (a : Term α) (hp : 2 ≤ eval v x a) :
    EqDiv (eval v x a) (eval v x a) (eval v x (sieve a)) := by
  unfold sieve
  apply invariant v x _ _ _ _ (EqDiv (eval v x a))
  · simp [EqDiv]
  intro i hi z hz
  have eq : (∀ m : ℕ, 2 ≤ m → m < i+1 → ¬ m ∣ eval v x a) ↔
      (z = eval v x a ∧ (2 ≤ i → eval v x a % i ≠ 0)) := by
    rw [hz.2]
    constructor
    · exact fun f => ⟨fun m h hm => f m h (by omega),fun h e => f i h (Nat.lt_succ_self i) (Nat.dvd_of_mod_eq_zero e)⟩
    · rintro ⟨h,g⟩ m hm hl hd
      rcases (Nat.lt_succ_iff.mp hl).eq_or_lt with rfl | l
      · exact g hm (Nat.mod_eq_zero_of_dvd hd)
      · exact h m hm l hd
  simp only [divideTest,ev_cond,ev_op,ev_lit,ev_idx,ev_acc,op_sub,op_rem,EqDiv,eq]
  unfold chooseNat
  by_cases e : i - 1 = 0
  · rw [ite_eq_left e]
    have := hz.1
    omega
  · rw [ite_eq_right e]
    by_cases b : z % i = 0
    · rw [ite_eq_left b]
      rcases hz.1 with rfl | rfl <;> omega
    · rw [ite_eq_right b]
      rcases hz.1 with rfl | rfl <;> omega

lemma test_ok (a : Term α) : eval v x (test a) ≠ 0 ↔ (eval v x a).Prime := by
  simp only [test,ev_cond,ev_op,ev_lit,op_sub,Nat.prime_def_lt']
  unfold chooseNat
  by_cases e : eval v x a - 1 = 0
  · rw [ite_eq_left e]
    omega
  · rw [ite_eq_right e]
    have h := sieve_ok v x a (by omega)
    have := h.1
    rw [← h.2]
    omega
end Loop
#print axioms Loop.test_ok
