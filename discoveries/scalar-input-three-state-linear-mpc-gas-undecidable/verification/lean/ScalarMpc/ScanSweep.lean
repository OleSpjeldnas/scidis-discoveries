import ScalarMpc.ScanLive

namespace ScalarMpc.Register.Scan
open Classical
noncomputable section
variable {A Q : Type} {N n K i : ℕ}

abbrev Gaps := ℕ → ℕ
def sum : ℕ → Gaps → ℕ
  | 0, _ => 0
  | i+1, x => sum i x + x i

lemma sum_step (j : ℕ) (g : Gaps) : sum (j+1) g = sum j g + g j := rfl

lemma gap_bound (x : Gaps) (h : i ≤ N) : x i ≤ sum (N+1) x := by
  induction N with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; simp [sum]
  | succ N ih =>
    rw [sum]
    by_cases he : i = N+1
    · subst i; omega
    · have := ih (by omega); omega

structure Balance (N : ℕ) (x y : Gaps) (a : ℕ → Bool) : Prop where
  last : y N = bit (a 0) + x 0
  move : ∀ i < N, bit (a (i+1)) + x (i+1) = bit (a i) + y (N-(i+1))

lemma Balance.total {x y : Gaps} {a : ℕ → Bool} (h : Balance N x y a) :
    sum (N+1) y = bit (a N) + sum (N+1) x := by
  have aux (i : ℕ) (hi : i ≤ N) :
      sum (N+1) y = bit (a i) + sum (i+1) x + sum (N-i) y := by
    induction i with
    | zero => simp only [Nat.sub_zero,sum,h.last]; omega
    | succ i ih =>
      have he := ih (by omega)
      have hm := h.move i hi
      rw [show N-i=N-(i+1)+1 by omega,sum_step (N-(i+1)) y] at he
      rw [sum_step (i+1) x]
      omega
  simpa [sum] using aux N le_rfl

namespace Tape
variable (T : Tape Q A N) (P : Program Q N)

def row : ℕ → Gaps → A → Stream' A → Stream' A
  | 0, x, m, r => pad T.b (x 0) (put m r)
  | i+1, x, m, r => pad T.b (x (i+1)) (put T.dot (row i x m r))

def wall : ℕ → Gaps → A → Stream' A → Stream' A
  | 0, _, m, r => put m r
  | i+1, x, m, r => put T.dot (T.row i x m r)

lemma row_eq (i : ℕ) (x : Gaps) (m : A) (r : Stream' A) :
    T.row i x m r = pad T.b (x i) (T.wall i x m r) := by cases i <;> rfl

lemma wall_ne (i : ℕ) (x : Gaps) {m : A} (hm : m ≠ T.b) (r : Stream' A) :
    T.wall i x m r 0 ≠ T.b := by cases i; exact hm; exact T.dot_ne

lemma motion_eq (d : Bool) (p : Site Q N) (z : Bool) (g : ℕ) (l r : Stream' A) :
    T.motion d p z (pad T.b (bit z + g) l) r =
      face d (.call p) (put T.dot (pad T.b g l)) (pad T.b (bit z) r) := by
  cases z <;> simp [motion,bit,Nat.one_add,pad,put]; rfl

def Short (n : ℕ) (miss : Prop) (K : ℕ) :=
  ∀ d p l r m, m ≠ T.b → ∀ k ≤ K,
    T.Link P n miss (face d (.call p) l (pad T.b k (put m r)))
      (face d (.land p) (pad T.b k l) (put m r))

def Sweep (d : Bool) (p : ℕ → Site Q N) (x y : Gaps) (a : ℕ → Bool) :=
  Balance N x y a ∧
  ∀ i < N, ∀ l r : Stream' A, l 0 ≠ T.b →
    T.arrive P d (p (i+1)) (pad T.b (bit (a (i+1)) + x (i+1)) l) (put T.dot r) =
      T.motion d (p i) (a i) (pad T.b (bit (a (i+1)) + x (i+1)) l) r

variable {T P} {miss : Prop} {x y : Gaps} {a : ℕ → Bool} {p : ℕ → Site Q N} {d : Bool}

lemma Sweep.walk (h : T.Sweep P d p x y a) (hs : T.Short P n miss K)
    (hk : ∀ j ≤ N, bit (a j) + x j ≤ K)
    {m u : A} (hm : m ≠ T.b) (hu : u ≠ T.b) (l r : Stream' A) (hi : i ≤ N) :
    T.Link P n miss
      (face d (.call (p i)) (T.wall (N-i) y m l) (pad T.b (bit (a i)) (T.row i x u r)))
      (face d (.land (p 0)) (T.row N y m l) (put u r)) := by
  induction i with
  | zero =>
    rw [row,← pad_add,Nat.sub_zero,row_eq T N,h.1.last]
    exact hs _ _ _ _ _ hu _ (hk 0 hi)
  | succ i ih =>
    rw [row,← pad_add]
    apply (hs _ _ _ _ _ T.dot_ne _ (hk (i+1) hi)).trans
    refine Link.trans (.land (h.2 i hi _ _ (T.wall_ne _ _ hm _))) ?_
    rw [h.1.move i hi,motion_eq]
    have ha := ih (by omega)
    rw [show N-i=N-(i+1)+1 by omega,wall,row_eq T (N-(i+1))] at ha
    exact ha

lemma Short.clear (hs : T.Short P n miss K) (h : ∀ j ≤ N, x j ≤ K)
    (d : Bool) (p : Site Q N) (l r : Stream' A) (hi : i ≤ N) :
    T.Link P n miss
      (face d (.call (C i)) l (T.row i x (T.mark p) r))
      (face (!d) (.call p) (put T.b r) (pad T.b (sum (i+1) x + i) l)) := by
  induction i generalizing l with
  | zero =>
    rw [row]
    apply (hs _ _ _ _ _ (T.ne p) _ (h 0 hi)).trans
    apply Link.land
    simp only [arrive,ix_val (Nat.zero_le N),sum,Nat.zero_add,Nat.add_zero]
    change face (!d) (.call (T.read (T.mark p))) (put T.b r) _ = _
    rw [T.valid]
  | succ i ih =>
    rw [row]
    apply (hs _ _ _ _ _ T.dot_ne _ (h _ hi)).trans
    refine Link.trans (.land (T.arriveC P _ _ _ hi)) ?_
    have ha := ih (put T.b (pad T.b (x (i+1)) l)) (by omega)
    rw [show sum (i+1+1) x + (i+1) = sum (i+1) x + i + (x (i+1)+1) by rw [sum_step (i+1) x]; omega,
      pad_add]
    exact ha

end Tape
end
end ScalarMpc.Register.Scan
#print axioms ScalarMpc.Register.Scan.Tape.Sweep.walk
#print axioms ScalarMpc.Register.Scan.Tape.Short.clear
