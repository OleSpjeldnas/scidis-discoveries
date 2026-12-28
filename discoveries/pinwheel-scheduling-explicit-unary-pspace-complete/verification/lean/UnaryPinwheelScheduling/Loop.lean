import UnaryPinwheelScheduling.Polynomial
open UnaryPinwheel
namespace Loop
/-- A fixed register expression. The loop binds two new registers, the index and
    the clipped accumulator. No function, predicate, or oracle instructions. -/
inductive Op | add | sub | mul | rem | quot
def operate : Op → ℕ → ℕ → ℕ
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .rem => Nat.mod
  | .quot => Nat.div

inductive Term : Type → Type 1
  | lit {α} (n : ℕ) : Term α
  | var {α} (i : α) : Term α
  | len {α} : Term α
  | get {α} (i : Term α) : Term α
  | op {α} (o : Op) (x y : Term α) : Term α
  | cond {α} (test yes no : Term α) : Term α
  | loop {α} (n cap init : Term α) (body : Term (Option (Option α))) : Term α

structure Result where
  val : ℕ
  work : ℕ

def charge (v w : ℕ) : Result := ⟨v,w+v+1⟩
def frame {α : Type} (x : α → ℕ) (i a : ℕ) : Option (Option α) → ℕ
  | none => a
  | some none => i
  | some (some k) => x k

def iter (cap init : ℕ) (body : ℕ → ℕ → Result) : ℕ → Result
  | 0 => charge (min cap init) 0
  | i+1 =>
    let r := iter cap init body i
    let s := body i r.val
    charge (min cap s.val) (r.work + s.work)

/-- Every node pays for its result in unary in addition to subexpressions.
    Both alternatives are evaluated. Iteration adds all body charges. -/
def run {α : Type} (v : Word) (x : α → ℕ) : Term α → Result
  | .lit n => charge n 0
  | .var i => charge (x i) 0
  | .len => charge v.length 0
  | .get t =>
    let r := run v x t
    charge ((v[r.val]?.getD false).toNat) r.work
  | .op o t u =>
    let r := run v x t
    let s := run v x u
    charge (operate o r.val s.val) (r.work+s.work)
  | .cond t u z =>
    let r := run v x t
    let s := run v x u
    let b := run v x z
    charge (if r.val = 0 then b.val else s.val) (r.work+s.work+b.work)
  | .loop n cap init body =>
    let r := run v x n
    let s := run v x cap
    let b := run v x init
    let f := iter s.val b.val (fun i a => run v (frame x i a) body) r.val
    charge f.val (r.work+s.work+b.work+f.work)

def eval {α : Type} (v : Word) (x : α → ℕ) (t : Term α) := (run v x t).val

lemma iter_cap (c a : ℕ) (f : ℕ → ℕ → Result) (n : ℕ) :
    (iter c a f n).val ≤ c := by cases n <;> exact min_le_left ..
lemma iter_work {c a k : ℕ} {f : ℕ → ℕ → Result} (n : ℕ)
    (h : ∀ i < n, ∀ x ≤ c, (f i x).work ≤ k) :
    (iter c a f n).work ≤ (n+1)*(c+k+1) := by
  induction n with
  | zero => simp [iter,charge]
  | succ n ih =>
    have hi := ih (fun i b => h i (by omega))
    have hs := h n (by omega) _ (iter_cap c a f n)
    rw [iter, Nat.succ_mul]
    simp only [charge]
    omega

lemma cost {α : Type} (v : Word) (x : α → ℕ) (t : Term α) :
    (run v x t).val ≤ (run v x t).work := by
  cases t <;> simp only [run,charge] <;> omega

lemma calc_le (o : Op) (a b : ℕ) : operate o a b ≤ a+b+a*b := by
  cases o with
  | add => exact Nat.le_add_right ..
  | sub => exact (Nat.sub_le _ _).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  | mul => exact Nat.le_add_left ..
  | rem => exact (Nat.mod_le _ _).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  | quot => exact (Nat.div_le_self _ _).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
end Loop
