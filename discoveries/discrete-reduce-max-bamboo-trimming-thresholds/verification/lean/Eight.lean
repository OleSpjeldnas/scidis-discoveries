import Std

/- Unique maxima in the eight-bamboo instance, including the entire eventual
   cycle. The state just before the growth of day 1 is the zero vector. -/
namespace Eight
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev State := List Nat
def rates : List Nat := [11685,3187,2656,2274,1925,797,423,422]
def initial : State := [0,0,0,0,0,0,0,0]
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
  x.length == 8 && (grow x).count (tallest x) == 1 &&
    (if t = 58 then tallest x == 46740 else tallest x ≤ 2*rates.sum)

def allGood : Nat → Bool
  | 0 => true
  | t+1 => allGood t && good t

theorem verified : allGood 388 = true ∧ orbit 388 = orbit 260 := by decide +kernel

theorem valid {t u : Nat} (h : allGood t = true) (hu : u < t) : good u = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [allGood, Bool.and_eq_true] at h
    by_cases he : u = t
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

theorem periodic (k : Nat) : orbit (388+k) = orbit (260+k) := by
  induction k with
  | zero => exact verified.2
  | succ k ih => exact congrArg step ih

theorem unique (t : Nat) : (grow (orbit t)).count (tallest (orbit t)) = 1 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t < 388
    · have h := valid verified.1 ht
      simp only [good, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.2
    · have e : orbit t = orbit (260+(t-388)) := by
        conv => lhs; arg 1; rw [show t = 388 + (t-388) by omega]
        exact periodic _
      rw [e]
      exact ih _ (by omega)

theorem violation : tallest (orbit 58) = 46740 ∧ rates.sum = 23369 ∧
    tallest (orbit 58) > 2*rates.sum := by decide +kernel

#print axioms unique
#print axioms violation
end Eight
