import ScalarMpc.ScanSweep
namespace ScalarMpc.Register.Scan
open Classical
noncomputable section
variable {A Q : Type} {N n K t : ℕ} {P : Program Q N}

/-- A trace certificate uses the gap order of the *next* sweep as output
order. Field a records the propagated decrement. Field b records the
propagated increment, beginning with the new cell at the endpoint. -/
structure Trace (P : Program Q N) where
  q : ℕ → Q
  x : ℕ → Gaps
  y : ℕ → Gaps
  a : ℕ → ℕ → Bool
  b : ℕ → ℕ → Bool
  start : q 0 = P.entry
  zero : ∀ i ≤ N, x 0 i = 0
  initF : ∀ t, a t N = false
  initG : ∀ t, b t N = true
  forward : ∀ t, Balance N (x t) (y t) (a t)
  backward : ∀ t, Balance N (y t) (x (t+1)) (b t)
  dec : ∀ t i, i < N →
    (a t (i+1) || (decide (P.dec (q t) = i+1) &&
     decide (bit (a t (i+1)) + x t (i+1) ≠ 0))) = a t i
  inc : ∀ t i, i < N → decide (N-(i+1) < P.inc (q t)) = b t i
  next : ∀ t, P.next (q t) (a t 0) = q (t+1)

namespace Trace
variable (D : Trace P)

def Miss (n : ℕ) := ∀ t, D.q t = P.report → D.x t N ≠ n

lemma size (t : ℕ) : sum (N+1) (D.x t) = t := by
  induction t with
  | zero =>
    have zero (i : ℕ) (hi : i ≤ N+1) : sum i (D.x 0) = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [sum,ih (by omega),D.zero i (by omega),Nat.zero_add]
    exact zero _ le_rfl
  | succ t ih =>
    rw [(D.backward t).total,(D.forward t).total,D.initG,D.initF,ih]
    simp [bit,Nat.one_add]

lemma sizeY (t : ℕ) : sum (N+1) (D.y t) = t := by
  rw [(D.forward t).total,D.initF,D.size]
  simp [bit]

variable (T : Tape Q A N)
lemma sweepF (d : Bool) (t : ℕ) :
    T.Sweep P d (fun i => F i (D.q t) (D.a t i)) (D.x t) (D.y t) (D.a t) := by
  refine ⟨D.forward t,?_⟩
  intro i hi l r hl
  rw [T.arriveF _ _ _ _ _ _ hi]
  have eq (k : ℕ) : (pad T.b k l 0 = T.b) ↔ k ≠ 0 := by
    cases k <;> simp [pad,hl,put]
  have he : T.decAt P (D.q t) (i+1) (D.a t (i+1))
      (pad T.b (bit (D.a t (i+1)) + D.x t (i+1)) l 0) = D.a t i := by
    simp only [Tape.decAt,eq, D.dec t i hi]
  rw [he]
  rfl

lemma sweepG (d : Bool) (t : ℕ) :
    T.Sweep P d (fun i => G i (D.q t) (D.a t 0)) (D.y t) (D.x (t+1)) (D.b t) := by
  refine ⟨D.backward t,?_⟩
  intro i hi l r _
  rw [T.arriveG _ _ _ _ _ _ hi,D.inc t i hi]
  rfl

def home (d : Bool) (p : Site Q N) (l r : Stream' A) (t : ℕ) : Box Q A N :=
  face d (.ready (D.q t)) (put (T.mark p) l) (T.row N (D.x t) T.dot r)

def startF (d : Bool) (p : Site Q N) (l r : Stream' A) (t : ℕ) : Box Q A N :=
  face d (.call (F N (D.q t) false)) (put (T.mark p) l) (T.row N (D.x t) T.dot r)

lemma report_pad {m : A} (hm : m ≠ T.b) (r : Stream' A) (k n : ℕ) :
    Stack.report T.b n (pad T.b k (put m r)) ↔ k = n := by
  induction n generalizing k with
  | zero => cases k <;> simp [pad,Stack.report,put,hm]
  | succ n ih =>
    cases k with
    | zero => simp [pad,Stack.report,put,hm]
    | succ k =>
      change (T.b = T.b ∧ Stack.report T.b n (pad T.b k (put m r))) ↔ k+1=n+1
      simp [ih]

lemma home_guard (n : ℕ) (d : Bool) (p : Site Q N) (l r : Stream' A) (t : ℕ) :
    T.safe P n (D.home T d p l r t) ↔ (D.q t = P.report → D.x t N ≠ n) := by
  rw [home,T.safe_face,T.row_eq]
  have he := T.wall_ne N (D.x t) T.dot_ne r
  let s := T.wall N (D.x t) T.dot r
  have hr : Stack.report T.b n (pad T.b (D.x t N) s) ↔ D.x t N = n := by
    simpa only [s,put_rest] using report_pad T he (rest s) (D.x t N) n
  rw [Mode.ready.injEq,hr]

lemma launch (n : ℕ) (d : Bool) (p : Site Q N) (l r : Stream' A) (t : ℕ) :
    T.Link P n (D.Miss n) (D.home T d p l r t) (D.startF T d p l r t) := by
  apply Tape.Link.one
  · exact T.tick_face P ..
  · exact fun hm => (D.home_guard T ..).mpr (hm t)

lemma fresh (d : Bool) (p : Site Q N) (l r : Stream' A) :
    T.tick P (face d (.call p) l (pad T.b (N+2) r)) = D.home T d p l r 0 := by
  have e (i : ℕ) (hi : i ≤ N) : T.row i (D.x 0) T.dot r = pad T.dot (i+1) r := by
    induction i with
    | zero => rw [Tape.row,D.zero 0 hi]; rfl
    | succ i ih => rw [Tape.row,D.zero _ hi,ih (by omega)]; rfl
  rw [T.call_long,home,D.start,e _ le_rfl]


end Trace
end
end ScalarMpc.Register.Scan
