import ScalarMpc.ScanTable
namespace ScalarMpc.Register.Scan
open Classical
noncomputable section
variable {Q A : Type} {N : ℕ}

lemma pad_cat (b : A) (n : ℕ) (l : List A) (s : Stream' A) :
    pad b n (cat l s) = cat (List.replicate n b ++ l) s := by
  induction n <;> simp_all [pad,List.replicate_succ,cat]

lemma chop_cat (n : ℕ) (l : List A) (h : n ≤ l.length) (s : Stream' A) :
    chop n (cat l s) = cat (l.drop n) s := by
  induction n generalizing l with
  | zero => funext i; simp [chop]
  | succ n ih =>
    cases l with
    | nil => simp at h
    | cons a l =>
      funext i
      simpa [cat,chop,Nat.succ_add,put] using congrFun (ih l (by simpa using h)) i

lemma seek_cat (b : A) (l : List A) :
    (∀ s, seek b l.length (cat l s) = none) ∨
    ∃ t, t < l.length ∧ ∀ s, seek b l.length (cat l s) = some t := by
  induction l with
  | nil => exact .inl fun _ => rfl
  | cons a l ih =>
    by_cases ha : a = b
    · subst a
      have he (s : Stream' A) : seek b (b::l).length (cat (b::l) s) =
          (seek b l.length (cat l s)).map Nat.succ := by
        simp [cat,seek,put]
        rfl
      rcases ih with h|⟨t,ht,h⟩
      · exact .inl fun s => by rw [he,h]; rfl
      · exact .inr ⟨t+1,by simpa,fun s => by rw [he,h]; rfl⟩
    · exact .inr ⟨0,by simp,fun s => by simp [seek,cat,put,ha]⟩

def Fit (d : Bool) (k : ℕ) (f : Stream' A → Stream' A → Box Q A N) :=
  ∃ (s : State Q N) (p q : List A), p.length + q.length = k ∧
    ∀ u v, f u v = if d then ⟨s,cat p u,cat q v⟩ else ⟨s,cat q v,cat p u⟩

lemma fit_same {d : Bool} {k : ℕ} {f : Stream' A → Stream' A → Box Q A N}
    (s : Mode Q N) (p q : List A) (hk : p.length+q.length=k)
    (h : ∀ u v, f u v = face d s (cat p u) (cat q v)) : Fit d k f := by
  exact ⟨(d,s),p,q,hk,by cases d <;> exact h⟩

lemma fit_turn {d : Bool} {k : ℕ} {f : Stream' A → Stream' A → Box Q A N}
    (s : Mode Q N) (p q : List A) (hk : p.length+q.length=k)
    (h : ∀ u v, f u v = face (!d) s (cat q v) (cat p u)) : Fit d k f := by
  exact ⟨(!d,s),p,q,hk,by cases d <;> exact h⟩

namespace Tape
variable (T : Tape Q A N) (P : Program Q N)

lemma motion_fit (d : Bool) (p : Site Q N) (z : Bool) (a : A) (l r : List A) :
    Fit d ((a::l).length + (r.length+1))
      (fun u v => T.motion d p z (cat (a::l) u) (cat r v)) := by
  by_cases h : (z && decide (a = T.b)) = true
  · apply fit_same (.call p) (T.dot::l) (T.b::r) (by simp)
    intro u v
    unfold motion
    rw [show cat (a::l) u 0 = a from rfl,ite_eq_left h]
    rfl
  · apply fit_same (.call p) (T.dot::a::l) r (by simp; omega)
    intro u v
    unfold motion
    rw [show cat (a::l) u 0 = a from rfl,ite_eq_right h]
    rfl

lemma arrival_fit (d : Bool) (p : Site Q N) (a x y : A) (l r : List A) :
    Fit d ((a::l).length + (x::y::r).length)
      (fun u v => T.arrive P d p (cat (a::l) u) (cat (x::y::r) v)) := by
  cases p with
  | f i q z =>
    cases hi : i.val with
    | zero =>
      by_cases h : y = T.b
      · apply fit_turn (.call (G N q z)) (T.b::a::l) (T.dot::r) (by simp; omega)
        intro u v
        simp only [arrive,hi]
        rw [show rest (cat (x::y::r) v) 0 = y from rfl,ite_eq_left h]
        rfl
      · apply fit_turn (.call (C N)) (a::l) (T.b::y::r) (by simp)
        intro u v
        simp only [arrive,hi]
        rw [show rest (cat (x::y::r) v) 0 = y from rfl,ite_eq_right h]
        rfl
    | succ j =>
      simp only [arrive,hi]
      exact T.motion_fit d (F j q (T.decAt P q (j+1) z a)) (T.decAt P q (j+1) z a) a l (y::r)
  | g i q z =>
    cases hi : i.val with
    | zero =>
      apply fit_turn (.ready (P.next q z)) (a::l) (x::y::r) rfl
      intro u v
      simp only [arrive,hi]
    | succ j =>
      simp only [arrive,hi]
      exact T.motion_fit d (G j q z) _ a l (y::r)
  | c i =>
    cases hi : i.val with
    | zero =>
      apply fit_turn (.call (T.read x)) (a::l) (T.b::y::r) rfl
      intro u v
      simp only [arrive,hi]
      rfl
    | succ j =>
      apply fit_same (.call (C j)) (T.b::a::l) (y::r) (by simp; omega)
      intro u v
      simp only [arrive,hi]
      rfl

lemma fits (d : Bool) (s : Mode Q N) (l r : List A)
    (hl : l.length = N+2) (hr : r.length = N+2) :
    Fit d (l.length+r.length) (fun u v => T.run P d s (cat l u) (cat r v)) := by
  cases s with
  | ready q => exact fit_same (.call (F N q false)) l r rfl fun _ _ => rfl
  | land p =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      cases r with
      | nil => simp at hr
      | cons x r =>
        cases r with
        | nil => simp at hr
        | cons y r => exact T.arrival_fit P d p a x y l r
  | call p =>
    rcases seek_cat T.b r with h|⟨t,ht,h⟩
    · apply fit_same (.ready P.entry) (T.mark p::l)
        (List.replicate (N+1) T.dot ++ r.drop (N+2)) (by simp [hr]; omega)
      intro u v
      rw [hr] at h
      simp only [run,beginCall,h,chop_cat _ r hr.ge,pad_cat,cat]
    · apply fit_same (.land p) (List.replicate t T.b ++ l) (r.drop t) (by simp; omega)
      intro u v
      rw [hr] at h
      simp only [run,beginCall,h,chop_cat _ r ht.le,pad_cat]

def Realize (s : State Q N) (l r : List A) (z : Write (State Q N) A) :=
  z.left.length + z.right.length = l.length+r.length ∧
  ∀ u v, T.tick P ⟨s,cat l u,cat r v⟩ = ⟨z.next,cat z.left u,cat z.right v⟩

lemma finiteRule (s : State Q N) (l r : List A) (hl : l.length = N+2) (hr : r.length = N+2) :
    ∃ z, T.Realize P s l r z := by
  obtain ⟨d,s⟩ := s
  cases d with
  | true =>
    obtain ⟨t,p,q,h,h'⟩ := T.fits P true s l r hl hr
    exact ⟨⟨t,p,q⟩,h,h'⟩
  | false =>
    obtain ⟨t,p,q,h,h'⟩ := T.fits P false s r l hr hl
    exact ⟨⟨t,q,p⟩,by change q.length+p.length = _; omega,fun u v => h' v u⟩

variable [Fintype A]
abbrev Word (A : Type) (N : ℕ) := Fin (N+2) → A

def table (h : label T.b = 0) : Machine (State Q N) A (Word A N) (Word A N) where
  l := fullRead A (N+2)
  r := fullRead A (N+2)
  transition s i j := some (T.finiteRule P s (List.ofFn i) (List.ofFn j) (by simp) (by simp)).choose
  balance := by
    rintro s i j z hz
    obtain rfl := Option.some.inj hz
    exact (T.finiteRule P s (List.ofFn i) (List.ofFn j) (by simp) (by simp)).choose_spec.1
  blank := T.b
  hblank := h
  observeL := (false,.ready P.report)
  observeR := (true,.ready P.report)

omit [Fintype A] in
lemma cutWord (n : ℕ) (r : Stream' A) :
    ∃ (i : Fin n → A) (s : Stream' A), r = cat (List.ofFn i) s := by
  induction n generalizing r with
  | zero => exact ⟨Fin.elim0,r,by simp [cat]⟩
  | succ n ih =>
    obtain ⟨i,s,e⟩ := ih (rest r)
    exact ⟨Fin.cons (r 0) i,s,by simp [List.ofFn_succ,cat,← e,put_rest]⟩

lemma exact_table (h : label T.b = 0) (n : ℕ) : (T.table P h).Step n = T.step P n := by
  funext x y
  apply propext
  obtain ⟨s,l,r⟩ := x
  constructor
  · rintro ⟨a,b,i,j,z,u,v,hz,hl,hr,rfl⟩
    change l = cat (List.ofFn i) u at hl
    change r = cat (List.ofFn j) v at hr
    subst l r
    obtain rfl := Option.some.inj hz
    exact ⟨⟨a,b⟩,(T.finiteRule P s (List.ofFn i) (List.ofFn j) (by simp) (by simp)).choose_spec.2 u v⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨i,u,rfl⟩ := cutWord (N+2) l
    obtain ⟨j,v,rfl⟩ := cutWord (N+2) r
    exact ⟨a,b,i,j,_,u,v,rfl,rfl,rfl,
      (T.finiteRule P s (List.ofFn i) (List.ofFn j) (by simp) (by simp)).choose_spec.2 u v⟩
end Tape
end
end ScalarMpc.Register.Scan
#print axioms ScalarMpc.Register.Scan.Tape.exact_table
