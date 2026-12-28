import ScalarMpc.ScanSafety

namespace ScalarMpc.Register.Scan
open Classical
noncomputable section

/-- Gaps are numbered N down to 1, followed by spare gap zero.
Counter zero as the *operand* means no such operation. -/
structure Program (Q : Type) (N : ℕ) where
  entry : Q
  report : Q
  dec : Q → ℕ
  inc : Q → ℕ
  next : Q → Bool → Q

variable {Q A : Type} {N : ℕ}

inductive Site (Q : Type) (N : ℕ)
  | f (i : Fin (N+1)) (q : Q) (borrow : Bool)
  | g (i : Fin (N+1)) (q : Q) (borrow : Bool)
  | c (i : Fin (N+1))
  deriving Fintype

inductive Mode (Q : Type) (N : ℕ)
  | ready (q : Q)
  | call (p : Site Q N)
  | land (p : Site Q N)
  deriving Fintype

structure Tape (Q A : Type) (N : ℕ) where
  b : A
  mark : Site Q N → A
  read : A → Site Q N
  ne : ∀ p, mark p ≠ b
  valid : ∀ p, read (mark p) = p

def ix (N i : ℕ) : Fin (N+1) := ⟨min N i,by omega⟩
lemma ix_val {i : ℕ} (hi : i ≤ N) : (ix N i).val = i := min_eq_right hi
@[simp] lemma ix_fin (i : Fin (N+1)) : ix N i.val = i := Fin.ext (ix_val (by omega))

abbrev F (i : ℕ) (q : Q) (z : Bool) : Site Q N := .f (ix N i) q z
abbrev G (i : ℕ) (q : Q) (z : Bool) : Site Q N := .g (ix N i) q z
abbrev C (i : ℕ) : Site Q N := .c (ix N i)

abbrev State (Q : Type) (N : ℕ) := Bool × Mode Q N
abbrev Box (Q A : Type) (N : ℕ) := Conf (State Q N) A

def face (d : Bool) (s : Mode Q N) (l r : Stream' A) : Box Q A N :=
  if d then ⟨(true,s),l,r⟩ else ⟨(false,s),r,l⟩

def seek (b : A) : ℕ → Stream' A → Option ℕ
  | 0, _ => none
  | k+1, s => if s 0 = b then (seek b k (rest s)).map Nat.succ else some 0

def chop {A : Type} (n : ℕ) (s : Stream' A) : Stream' A := fun j => s (n+j)
lemma chop_pad (b : A) (n : ℕ) (s : Stream' A) : chop n (pad b n s) = s := by
  induction n with
  | zero => funext i; simp [chop,pad]
  | succ n ih =>
    funext i
    simpa [chop,pad,Nat.succ_add,put] using congrFun ih i

lemma seek_short {b m : A} (hm : m ≠ b) (t k : ℕ) (h : t < k) (r : Stream' A) :
    seek b k (pad b t (put m r)) = some t := by
  induction t generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => simp [seek,pad,put,hm]
  | succ t ih =>
    cases k with
    | zero => omega
    | succ k =>
      change (if b = b then (seek b k (pad b t (put m r))).map Nat.succ else some 0) = _
      rw [ite_eq_left rfl,ih k (by omega)]
      rfl

lemma seek_long (b : A) (k : ℕ) (r : Stream' A) : seek b k (pad b k r) = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (if b = b then (seek b k (pad b k r)).map Nat.succ else some 0) = _
    rw [ite_eq_left rfl,ih]
    rfl

lemma split (b : A) (k : ℕ) (r : Stream' A) :
    (∃ t m s, m ≠ b ∧ r = pad b t (put m s) ∧ t < k) ∨ ∃ s, r = pad b k s := by
  induction k generalizing r with
  | zero => exact .inr ⟨r,rfl⟩
  | succ k ih =>
    by_cases h : r 0 = b
    · have e := put_rest r
      rw [h] at e
      rcases ih (rest r) with ⟨t,m,s,hm,hs,ht⟩|⟨s,hs⟩
      · exact .inl ⟨t+1,m,s,hm,e.symm.trans (congrArg (put b) hs),by omega⟩
      · exact .inr ⟨s,e.symm.trans (congrArg (put b) hs)⟩
    · exact .inl ⟨0,r 0,rest r,h,(put_rest r).symm,by omega⟩

def bit (z : Bool) : ℕ := if z then 1 else 0

namespace Tape
variable (T : Tape Q A N) (P : Program Q N)
def dot := T.mark (C 0)
lemma dot_ne : T.dot ≠ T.b := T.ne _

def beginCall (d : Bool) (p : Site Q N) (l r : Stream' A) : Box Q A N :=
  match seek T.b (N+2) r with
  | some t => face d (.land p) (pad T.b t l) (chop t r)
  | none => face d (.ready P.entry) (put (T.mark p) l) (pad T.dot (N+1) (chop (N+2) r))

def motion (d : Bool) (p : Site Q N) (z : Bool) (l r : Stream' A) : Box Q A N :=
  if z && decide (l 0 = T.b) then
    face d (.call p) (put T.dot (rest l)) (put T.b r)
  else face d (.call p) (put T.dot l) r

def decAt (q : Q) (i : ℕ) (z : Bool) (x : A) : Bool :=
  z || (decide (P.dec q = i) && decide (x = T.b))

def arrive (d : Bool) (p : Site Q N) (l r : Stream' A) : Box Q A N :=
  match p with
  | .f i q z =>
    match i.val with
    | j+1 =>
      let a := T.decAt P q (j+1) z (l 0)
      T.motion d (F j q a) a l (rest r)
    | 0 =>
      if (rest r) 0 = T.b then
        face (!d) (.call (G N q z)) (put T.dot (rest (rest r))) (put T.b l)
      else face (!d) (.call (C N)) (put T.b (rest r)) l
  | .g i q z =>
    match i.val with
    | j+1 => T.motion d (G j q z) (decide (N-(j+1) < P.inc q)) l (rest r)
    | 0 => face (!d) (.ready (P.next q z)) r l
  | .c i =>
    match i.val with
    | j+1 => face d (.call (C j)) (put T.b l) (rest r)
    | 0 => face (!d) (.call (T.read (r 0))) (put T.b (rest r)) l

def run (d : Bool) (s : Mode Q N) (l r : Stream' A) : Box Q A N :=
  match s with
  | .ready q => face d (.call (F N q false)) l r
  | .call p => T.beginCall P d p l r
  | .land p => T.arrive P d p l r

def tick (x : Box Q A N) : Box Q A N :=
  if x.state.1 then T.run P true x.state.2 x.left x.right
  else T.run P false x.state.2 x.right x.left

lemma tick_face (d : Bool) (s : Mode Q N) (l r : Stream' A) :
    T.tick P (face d s l r) = T.run P d s l r := by cases d <;> rfl

def safe (n : ℕ) (x : Box Q A N) :=
  (x.state = (false, .ready P.report) → ¬ Stack.report T.b n x.left) ∧
  (x.state = (true, .ready P.report) → ¬ Stack.report T.b n x.right)

def step (n : ℕ) (x y : Box Q A N) := T.safe P n x ∧ T.tick P x = y

lemma safe_face (n : ℕ) (d : Bool) (s : Mode Q N) (l r : Stream' A) :
    T.safe P n (face d s l r) ↔ (s = .ready P.report → ¬ Stack.report T.b n r) := by
  cases d <;> simp [safe,face]

lemma call_short (d : Bool) (p : Site Q N) (l r : Stream' A) {m : A} (hm : m ≠ T.b)
    (t : ℕ) (ht : t < N+2) :
    T.tick P (face d (.call p) l (pad T.b t (put m r))) =
      face d (.land p) (pad T.b t l) (put m r) := by
  simp only [tick_face,run,beginCall,seek_short hm _ _ ht,chop_pad]

lemma call_long (d : Bool) (p : Site Q N) (l r : Stream' A) :
    T.tick P (face d (.call p) l (pad T.b (N+2) r)) =
      face d (.ready P.entry) (put (T.mark p) l) (pad T.dot (N+1) r) := by
  rw [tick_face,run,beginCall,seek_long,chop_pad]

lemma arriveF (d : Bool) (q : Q) (z : Bool) (l r : Stream' A) {i} (hi : i < N) :
    T.arrive P d (F (i+1) q z) l r =
      T.motion d (F i q (T.decAt P q (i+1) z (l 0))) (T.decAt P q (i+1) z (l 0)) l (rest r) := by
  simp only [F,arrive,ix_val hi]

lemma arriveG (d : Bool) (q : Q) (z : Bool) (l r : Stream' A) {i} (hi : i < N) :
    T.arrive P d (G (i+1) q z) l r =
      T.motion d (G i q z) (decide (N-(i+1) < P.inc q)) l (rest r) := by
  simp only [G,arrive,ix_val hi]

lemma arriveC (d : Bool) (l r : Stream' A) {i} (hi : i < N) :
    T.arrive P d (C (i+1)) l r = face d (.call (C i)) (put T.b l) (rest r) := by
  simp only [C,arrive,ix_val hi]

end Tape
end
end ScalarMpc.Register.Scan
#print axioms ScalarMpc.Register.Scan.Tape.call_long
