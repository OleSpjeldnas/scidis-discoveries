import Std

/- Unique maxima in the eleven-bamboo instance, including the entire eventual
   cycle. The state just before the growth of day 1 is the zero vector. -/
namespace Forced
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev State := List Nat
def rates : List Nat := [10567,2882,2402,2202,1001,725,333,318,262,232,209]
def initial : State := [0,0,0,0,0,0,0,0,0,0,0]
def grow (x : State) := List.zipWith (· + ·) x rates
def tallest (x : State) := (grow x).foldl max 0

/-- Reset every maximizer. On this orbit exactly one index is reset each day. -/
def step (x : State) : State :=
  (grow x).map (fun v => if v = tallest x then 0 else v)
def walk (x : State) : Nat → State
  | 0 => x
  | t+1 => step (walk x t)

def orbit := walk initial

def good (t : Nat) : Bool :=
  let x := orbit t
  x.length == 11 && (grow x).count (tallest x) == 1 &&
    (if t = 1601 then tallest x == 42268 else tallest x ≤ 2*rates.sum)

def allGood : Nat → Bool
  | 0 => true
  | t+1 => allGood t && good t

theorem verified : allGood 1902 = true ∧ orbit 1902 = orbit 935 := by decide +kernel

theorem valid {t u : Nat} (h : allGood t = true) (hu : u < t) : good u = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [allGood, Bool.and_eq_true] at h
    by_cases he : u = t
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

theorem periodic (k : Nat) : orbit (1902+k) = orbit (935+k) := by
  induction k with
  | zero => exact verified.2
  | succ k ih => exact congrArg step ih

theorem unique (t : Nat) : (grow (orbit t)).count (tallest (orbit t)) = 1 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < 1902
    · have h := valid verified.1 ht
      simp only [good, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.2
    · have e : orbit t = orbit (935+(t-1902)) := by
        conv => lhs; arg 1; rw [show t = 1902 + (t-1902) by omega]
        exact periodic _
      rw [e]
      exact ih _ (by omega)

theorem returns (k : Nat) : orbit (1601+967*k) = orbit 1601 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 1601+967*(k+1) = 1902+(666+967*k) by omega, periodic,
        show 935+(666+967*k) = 1601+967*k by omega]
    exact ih

theorem infinitely_many_peaks (k : Nat) :
    tallest (orbit (1601+967*k)) = 42268 ∧ rates.sum = 21133 ∧
    tallest (orbit (1601+967*k)) > 2*rates.sum := by
  rw [returns]
  decide +kernel

#print axioms verified
#print axioms unique
#print axioms infinitely_many_peaks
end Forced
