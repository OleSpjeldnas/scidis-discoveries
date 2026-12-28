import ScalarMpc.ScanTrace
namespace ScalarMpc.Register.Scan
open Classical
noncomputable section
variable {Q : Type} {N : ℕ} {P : Program Q N}

/-- The actual decrement operand. Zero is the inactive sentinel.
The zero branch does not move a marker. -/
def taken (v : Gaps) (d : ℕ) := if v d = 0 then 0 else d

def unitAt (i j : ℕ) := if i = j then 1 else 0

structure Counters (P : Program Q N) where
  pos : 0 < N
  q : ℕ → Q
  v : ℕ → Gaps
  start : q 0 = P.entry
  zero : ∀ i, v 0 i = 0
  dec : ∀ t, P.dec (q t) ≤ N
  inc : ∀ t, P.inc (q t) ≤ N
  next : ∀ t, P.next (q t) (decide (0 < taken (v t) (P.dec (q t)))) = q (t+1)
  change : ∀ t i, 0 < i → i ≤ N →
    v (t+1) i + unitAt i (taken (v t) (P.dec (q t))) = v t i + unitAt i (P.inc (q t))

namespace Counters
variable (D : Counters P)

def down (t : ℕ) := taken (D.v t) (P.dec (D.q t))
def up (t : ℕ) := P.inc (D.q t)
def a (t i : ℕ) := decide (i < D.down t)
def b (t i : ℕ) := decide (N-i ≤ D.up t)

def spare : ℕ → ℕ
  | 0 => 0
  | t+1 => bit (D.a t 0) + spare t + 1 - bit (D.b t (N-1))

def x (t i : ℕ) := if i = 0 then D.spare t else D.v t i

def y (t i : ℕ) := if i = N then bit (D.a t 0) + D.spare t
    else D.v t (N-i) - unitAt (N-i) (D.down t)

lemma valid_down (t : ℕ) : D.down t ≤ N := by
  unfold down taken
  split
  · omega
  · exact D.dec t

lemma possible (t i : ℕ) (hi : 0 < i) : unitAt i (D.down t) ≤ D.v t i := by
  unfold unitAt down taken
  split_ifs <;> subst_vars <;> omega

lemma y_rev (t i : ℕ) (hi : 0 < i) (hj : i ≤ N) :
    D.y t (N-i) + unitAt i (D.down t) = D.v t i := by
  rw [y,ite_eq_right (by omega),show N-(N-i)=i by omega]
  exact Nat.sub_add_cancel (D.possible t i hi)

lemma down_eq (t i : ℕ) :
    bit (D.a t i) = bit (D.a t (i+1)) + unitAt (i+1) (D.down t) := by
  simp only [a,bit,decide_eq_true_eq,unitAt]
  split_ifs <;> omega

lemma up_eq (t i : ℕ) (hi : i < N) :
    bit (D.b t (i+1)) = bit (D.b t i) + unitAt (N-i-1) (D.up t) := by
  simp only [b,bit,decide_eq_true_eq,unitAt]
  split_ifs <;> omega

lemma forward (t : ℕ) : Balance N (D.x t) (D.y t) (D.a t) := by
  constructor
  · simp [x,y]
  intro i hi
  have he := D.y_rev t (i+1) (by omega) hi
  have ha := D.down_eq t i
  rw [x,ite_eq_right (Nat.succ_ne_zero _)]
  omega

lemma backward (t : ℕ) : Balance N (D.y t) (D.x (t+1)) (D.b t) := by
  have hp := D.pos
  constructor
  · have he := D.y_rev t N hp le_rfl
    have hc := D.change t N hp le_rfl
    change D.v (t+1) N + unitAt N (D.down t) = D.v t N + unitAt N (D.up t) at hc
    have hb : bit (D.b t 0) = unitAt N (D.up t) := by
      have hu : D.up t ≤ N := D.inc t
      simp only [b,bit,Nat.sub_zero,decide_eq_true_eq,unitAt]
      split_ifs <;> omega
    rw [Nat.sub_self] at he
    rw [x,ite_eq_right hp.ne',hb]
    omega
  intro i hi
  by_cases h : i+1=N
  · rw [h,y,ite_eq_left rfl,Nat.sub_self,x,ite_eq_left rfl,spare,show N-1=i by omega]
    have ht : D.b t N = true := by simp [b]
    rw [ht,show bit true = 1 from rfl]
    have : bit (D.b t i) ≤ 1 := by cases D.b t i <;> simp [bit]
    omega
  · have he := D.y_rev t (N-(i+1)) (by omega) (by omega)
    rw [show N-(N-(i+1))=i+1 by omega] at he
    have hc := D.change t (N-(i+1)) (by omega) (by omega)
    have hb := D.up_eq t i hi
    rw [show N-i-1=N-(i+1) by omega] at hb
    unfold down at he; unfold up at hb
    rw [x,ite_eq_right (by omega)]
    omega

lemma dec_flag (t i : ℕ) (_hi : i < N) :
    (D.a t (i+1) || (decide (P.dec (D.q t) = i+1) &&
     decide (bit (D.a t (i+1)) + D.x t (i+1) ≠ 0))) = D.a t i := by
  rw [x,ite_eq_right (Nat.succ_ne_zero _)]
  by_cases h : P.dec (D.q t) = i+1
  · simp only [a,down,taken,h]
    by_cases he : D.v t (i+1) = 0 <;> simp [he,bit]
  · have e : D.a t (i+1) = D.a t i := by
      unfold a down taken
      split <;> exact decide_eq_decide.mpr (by omega)
    simp [h,e]

def trace : Trace P where
  q := D.q
  x := D.x
  y := D.y
  a := D.a
  b := D.b
  start := D.start
  zero := by intro i _; simp [x,spare,D.zero]
  initF := fun t => by simp [a,not_lt.mpr (D.valid_down t)]
  initG := fun t => by simp [b]
  forward := D.forward
  backward := D.backward
  dec := D.dec_flag
  inc := by
    intro t i hi
    unfold b up
    exact decide_eq_decide.mpr (by omega)
  next := D.next

lemma first (t : ℕ) : D.trace.x t N = D.v t N := by
  change D.x t N = _
  rw [x,ite_eq_right D.pos.ne']

end Counters
end
end ScalarMpc.Register.Scan
#print axioms ScalarMpc.Register.Scan.Counters.trace
