import ScalarMpc.Loop
namespace ScalarMpc.Register.Source
open Function
noncomputable section

/-- Two disjoint banks of natural counters, and a single scratch counter.
Every syntax tree addresses a fixed finite subset of both banks. -/
inductive Cmd where
  | nop
  | inc (i : ℕ)
  | tick (k : ℕ)
  | mark
  | seq (p q : Cmd)
  | consume (i : ℕ) (body : Cmd)
  | spend (k : ℕ) (body : Cmd)
  | drain (body : Cmd)

namespace Cmd
/-- A finite trace built from increments and conditional decrements only. -/
inductive Runs : Cmd → Store → Store → ℕ → Store → Store → ℕ → Prop where
  | nop : Runs nop s a r s a r
  | inc : Runs (inc i) s a r (update s i (s i + 1)) a r
  | tick : Runs (tick k) s a r s (update a k (a k + 1)) r
  | mark : Runs mark s a r s a (r+1)
  | seq : Runs p s a r t b v → Runs q t b v u c w → Runs (seq p q) s a r u c w
  | c0 (h : s i = 0) : Runs (consume i p) s a r s a r
  | c1 : Runs p (update s i n) a r t b v → Runs (consume i p) t b v u c w →
      Runs (consume i p) (update s i (n+1)) a r u c w
  | s0 (h : a k = 0) : Runs (spend k p) s a r s a r
  | s1 : Runs p s (update a k n) r t b v → Runs (spend k p) t b v u c w →
      Runs (spend k p) s (update a k (n+1)) r u c w
  | d0 : Runs (drain p) s a 0 s a 0
  | d1 : Runs p s a r t b v → Runs (drain p) t b v u c w →
      Runs (drain p) s a (r+1) u c w

lemma clear_aux (s a : Store) (i n r : ℕ) :
    Runs (consume i nop) (update s i n) a r (update s i 0) a r := by
  induction n with
  | zero => exact .c0 (update_self ..)
  | succ n ih => exact .c1 .nop ih

lemma clear (s a : Store) (i : ℕ) :
    Runs (consume i nop) s a 0 (update s i 0) a 0 := by
  simpa using clear_aux s a i (s i) 0

lemma save_aux (s a : Store) (i k n m : ℕ) :
    Runs (consume i (seq (tick k) mark)) (update s i n) (update a k m) m
      (update s i 0) (update a k (m+n)) (m+n) := by
  induction n generalizing m with
  | zero => exact .c0 (update_self ..)
  | succ n ih =>
    rw [show m+n.succ = (m+1)+n by omega]
    refine .c1 (.seq .tick .mark) ?_
    simpa using ih (m+1)

lemma restore (s a : Store) (i n m : ℕ) :
    Runs (drain (inc i)) (update s i m) a n (update s i (m+n)) a 0 := by
  induction n generalizing m with
  | zero => exact .d0
  | succ n ih =>
    rw [show m+n.succ = (m+1)+n by omega]
    refine .d1 .inc ?_
    simpa using ih (m+1)

def save (i k : ℕ) := seq (consume i (seq (tick k) mark)) (drain (inc i))

lemma save_ok (s a : Store) (i k : ℕ) (h : a k = 0) :
    Runs (save i k) s a 0 s (update a k (s i)) 0 := by
  have h₁ := save_aux s a i k (s i) 0
  have he : update a k 0 = a := by simp [h]
  rw [update_eq_self,he,zero_add] at h₁
  refine .seq h₁ ?_
  simpa using restore s (update a k (s i)) i (s i) 0

end Cmd
end
end ScalarMpc.Register.Source
