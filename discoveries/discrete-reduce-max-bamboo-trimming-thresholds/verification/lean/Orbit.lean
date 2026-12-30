import Std

/- An eight-bamboo greedy orbit. Day t+1 has pre-cut age vector walk start t.
   A fixed policy uses an exception table on tied states. -/
namespace Orbit
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev Age := List Nat
def rates : List Nat := [1820,780,520,208,144,88,61,18]
def start : Age := [1,1,1,1,1,1,1,1]
def peak : Age := [4,1,2,3,5,6,9,15]
def height (a : Age) := List.zipWith (· * ·) rates a
def top (a : Age) := (height a).foldl max 0

def tie (a : Age) : Option Nat :=
  match a with
  | [2, 1, 7, 3, 16, 16, 16, 16] => some 2
  | [1, 4, 6, 10, 18, 2, 36, 36] => some 2
  | [2, 1, 7, 11, 19, 3, 24, 72] => some 2
  | [2, 3, 7, 1, 5, 10, 31, 79] => some 2
  | [1, 4, 6, 7, 11, 16, 2, 85] => some 2
  | [1, 4, 2, 15, 6, 13, 36, 119] => some 3
  | [2, 3, 6, 18, 26, 1, 4, 10] => some 4
  | [1, 5, 8, 20, 2, 3, 6, 12] => some 3
  | [2, 6, 9, 1, 3, 4, 7, 13] => some 2
  | [3, 7, 1, 2, 4, 5, 8, 14] => some 1
  | [2, 1, 7, 3, 16, 17, 20, 26] => some 2
  | [2, 1, 7, 3, 11, 30, 33, 39] => some 2
  | [1, 4, 2, 15, 6, 28, 11, 69] => some 3
  | [1, 4, 6, 2, 10, 15, 29, 87] => some 2
  | [1, 2, 3, 9, 14, 5, 22, 112] => some 7
  | [1, 4, 2, 15, 20, 11, 28, 6] => some 3
  | [1, 4, 6, 2, 9, 11, 27, 41] => some 2
  | [2, 1, 7, 16, 3, 25, 11, 55] => some 2
  | [2, 1, 7, 11, 16, 3, 24, 68] => some 2
  | [1, 4, 2, 15, 11, 20, 6, 85] => some 3
  | [1, 4, 2, 15, 6, 13, 36, 115] => some 3
  | _ => none

def cut (a : Age) := (tie a).getD ((height a).idxOf (top a))

def step (a : Age) : Age :=
  a.zipIdx.map (fun (v,i) => if i = cut a then 1 else v+1)

def legal (a : Age) : Bool :=
  a.length == rates.length && cut a < rates.length &&
  (height a)[cut a]? == some (top a)

def walk (a : Age) : Nat → Age
  | 0 => a
  | t+1 => step (walk a t)

def check (a : Age) : Nat → Bool
  | 0 => true
  | t+1 => check a t && legal (walk a t)

theorem checked {a : Age} {t : Nat} (p : check a t = true)
    {i : Nat} (h : i < t) : legal (walk a i) = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [check, Bool.and_eq_true] at p
    by_cases hi : i = t
    · exact hi.symm ▸ p.2
    · exact ih p.1 (by omega)

theorem walk_add (a : Age) (s t : Nat) :
    walk a (s+t) = walk (walk a s) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg step ih

theorem stem : check start 189 = true ∧ walk start 189 = peak := by decide +kernel
theorem period : check peak 283 = true ∧ walk peak 283 = peak := by decide +kernel

theorem returns (k : Nat) : walk start (189+283*k) = peak := by
  induction k with
  | zero => exact stem.2
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, walk_add, ih, period.2]

theorem greedy (t : Nat) : legal (walk start t) = true := by
  by_cases ht : t < 189
  · exact checked stem.1 ht
  have he : t = 189+283*((t-189)/283)+(t-189)%283 := by omega
  rw [he, walk_add, returns]
  exact checked period.1 (by omega)

theorem infinitely_many_peaks (k : Nat) :
    top (walk start (189+283*k)) = 7280 ∧ 7280 > 2*rates.sum := by
  rw [returns]
  decide +kernel

#print axioms greedy
#print axioms infinitely_many_peaks

end Orbit
