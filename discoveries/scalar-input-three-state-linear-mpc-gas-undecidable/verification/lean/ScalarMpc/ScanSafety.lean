import ScalarMpc.Traversal
import ScalarMpc.Detector

namespace ScalarMpc.Register.Scan
noncomputable section
open Classical
variable {A : Type} {b : A}

def pad (b : A) : ℕ → Stream' A → Stream' A
  | 0, s => s
  | i+1, s => put b (pad b i s)

lemma pad_add (b : A) (i j : ℕ) (s : Stream' A) :
    pad b (i+j) s = pad b i (pad b j s) := by
  induction i <;> simp_all [Nat.succ_add,pad]

lemma put_inj {x y : A} {s t : Stream' A} (e : put x s = put y t) :
    x = y ∧ s = t :=
  ⟨congrFun e 0,funext fun i => congrFun e (i+1)⟩

lemma pad_inj {x y : A} (hx : x ≠ b) (hy : y ≠ b) {m n : ℕ} {s t : Stream' A}
    (e : pad b m (put x s) = pad b n (put y t)) : m = n ∧ x = y ∧ s = t := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl,put_inj e⟩
    | succ => exact (hx (put_inj e).1).elim
  | succ m ih =>
    cases n with
    | zero => exact (hy (put_inj e).1.symm).elim
    | succ n =>
      obtain ⟨rfl,h⟩ := ih (put_inj e).2
      exact ⟨rfl,h⟩

/-- A return from a surviving call crosses at most K blank cells.
The marker is stripped here so the arrival predicate can ignore its identity. -/
def Cross (b : A) (K : ℕ) (P : Stream' A → Stream' A → Prop) (l r : Stream' A) :=
  ∃ t m s, m ≠ b ∧ r = pad b t (put m s) ∧ t ≤ K ∧ P (pad b t l) s

/-- Potential of the next i gaps. On forged infinite rays it is finite too.
The cap has one unit of slack for an erased marker. -/
def splitAtMark (b : A) (s : Stream' A) (p : ℕ × Stream' A) :=
  ∃ m, m ≠ b ∧ s = pad b p.1 (put m p.2)

def w (b : A) (K : ℕ) : ℕ → Stream' A → ℕ
  | 0, _ => 0
  | i+1, s =>
    if h : ∃ p, splitAtMark b s p then
      min (K+1) h.choose.1 + w b K i h.choose.2
    else K+1

variable {K N i : ℕ} {l r : Stream' A} {m : A}

lemma w_pad (hm : m ≠ b) (K i t : ℕ) (s : Stream' A) :
    w b K (i+1) (pad b t (put m s)) = min (K+1) t + w b K i s := by
  have h : ∃ p, splitAtMark b (pad b t (put m s)) p := ⟨(t,s),m,hm,rfl⟩
  rw [w, dite_eq_left h]
  obtain ⟨x,hx,e⟩ := h.choose_spec
  obtain ⟨e₁,_,e₂⟩ := pad_inj hm hx e
  rw [← e₁,← e₂]

lemma w_bound (b : A) (K i : ℕ) (s : Stream' A) : w b K i s ≤ i*(K+1) := by
  induction i generalizing s with
  | zero => simp [w]
  | succ i ih =>
    rw [w,Nat.succ_mul]
    split
    · rename_i h
      have := ih h.choose.2
      omega
    · omega

lemma w_more (b : A) (K i t : ℕ) (s : Stream' A) :
    min (K+1) (t + w b K (i+1) s) ≤ w b K (i+1) (pad b t s) := by
  by_cases h : ∃ p, splitAtMark b s p
  · obtain ⟨⟨u,v⟩,x,hx,rfl⟩ := h
    change min _ (_ + w _ _ _ (pad b u (put x v))) ≤ w _ _ _ (pad b t (pad b u (put x v)))
    rw [← pad_add,w_pad hx,w_pad hx]
    omega
  · have hn : ¬ ∃ p, splitAtMark b (pad b t s) p := by
      rintro ⟨⟨u,v⟩,x,hx,e⟩
      change pad b t s = pad b u (put x v) at e
      induction t generalizing u with
      | zero => exact h ⟨(u,v),x,hx,e⟩
      | succ t ih =>
        cases u with
        | zero => exact hx (put_inj e).1.symm
        | succ u => exact ih u (put_inj e).2
    conv_rhs => rw [w,dite_eq_right hn]
    omega

lemma w_drop (b : A) (K i : ℕ) (s : Stream' A) :
    w b K (i+1) (put b s) ≤ 1 + w b K (i+1) s := by
  by_cases h : ∃ p, splitAtMark b s p
  · obtain ⟨⟨u,v⟩,x,hx,rfl⟩ := h
    change w _ _ _ (pad b (u+1) (put x v)) ≤ 1 + w _ _ _ (pad b u (put x v))
    rw [w_pad hx,w_pad hx]
    omega
  · have hn : ¬ ∃ p, splitAtMark b (put b s) p := by
      rintro ⟨⟨u,v⟩,x,hx,e⟩
      cases u with
      | zero => exact hx (put_inj e).1.symm
      | succ u => exact h ⟨(u,v),x,hx,(put_inj e).2⟩
    rw [w,dite_eq_right hn,w,dite_eq_right h]
    omega

abbrev Pred (A : Type) := Stream' A → Stream' A → Prop

/-- Both sweeps have the same local rule: cross a marker, optionally
shifting it back one cell into a blank, then call the next scan. -/
def Pass (b : A) (K : ℕ) (P : Pred A) (l r : Stream' A) :=
  ∃ m, m ≠ b ∧ (Cross b K P (put m l) r ∨
    ∃ s, l = put b s ∧ Cross b K P (put m s) (put b r))

structure Flow (b : A) (K N : ℕ) where
  f : ℕ → Pred A
  g : ℕ → Pred A
  c : ℕ → Pred A
  out : ∀ i l r, i < N → f (i+1) l r → Pass b K (f i) l r
  back : ∀ i l r, i < N → g (i+1) l r → Pass b K (g i) l r
  turn : ∀ l r, f 0 l r →
    (∃ m s, m ≠ b ∧ Cross b K (g N) (put m s) (put b l)) ∨
    Cross b K (c N) (put b r) l
  again : ∀ l r, g 0 l r → ∃ m, m ≠ b ∧ Cross b K (f N) (put m r) l
  erase : ∀ i l r, i < N → c (i+1) l r → Cross b K (c i) (put b l) r
  pop : ∀ l r, c 0 l r → ∃ i P, i ≤ N ∧ (P = f i ∨ P = g i ∨ P = c i) ∧
    Cross b K P (put b r) l

lemma Cross.unput {P : Pred A} (h : Cross b K P l (put b r)) :
    ∃ t x s, x ≠ b ∧ r = pad b t (put x s) ∧ t+1 ≤ K ∧ P (pad b (t+1) l) s := by
  obtain ⟨t,x,s,hx,e,ht,hp⟩ := h
  cases t with
  | zero => exact (hx (put_inj e).1.symm).elim
  | succ t => exact ⟨t,x,s,hx,(put_inj e).2,ht,hp⟩

lemma Pass.progress {P : Pred A} (h : Pass b K P l r) (j i : ℕ) :
    ∃ u v, P u v ∧ w b K (j+1) l + w b K (i+1) r ≤ w b K (j+1+1) u + w b K i v := by
  obtain ⟨a,ha,h|⟨s,rfl,h⟩⟩ := h
  · obtain ⟨t,x,s,hx,rfl,ht,hp⟩ := h
    refine ⟨_,_,hp,?_⟩
    rw [w_pad ha,w_pad hx]
    omega
  · obtain ⟨t,x,v,hx,rfl,ht,hp⟩ := h.unput
    refine ⟨_,_,hp,?_⟩
    rw [w_pad ha,w_pad hx]
    have := w_drop b K j s
    omega

namespace Flow
variable (D : Flow b K N)

def score (b : A) (K N i : ℕ) (l r : Stream' A) :=
  w b K (N-i+1) l + w b K i r

def Any (j : ℕ) := ∃ i l r, i ≤ N ∧
  (((D.f i l r ∨ D.g i l r) ∧ j ≤ score b K N i l r) ∨
   (D.c i l r ∧ j ≤ w b K 1 l + w b K i r))

lemma upper {j} (h : D.Any j) : j ≤ (N+1)*(K+1) := by
  obtain ⟨i,l,r,hi,hh⟩ := h
  have hs := w_bound b K i r
  rcases hh with ⟨_,h⟩|⟨_,h⟩
  · unfold score at h
    have he : (N+1)*(K+1) = (N-i+1)*(K+1) + i*(K+1) := by
      rw [← Nat.add_mul,show N-i+1+i=N+1 by omega]
    have := w_bound b K (N-i+1) l
    omega
  · have := w_bound b K 1 l
    have he := Nat.mul_le_mul_right (K+1) (show 1+i ≤ N+1 by omega)
    rw [Nat.add_mul] at he
    omega

lemma clean (hi : i ≤ N) (h : D.c i l r) :
    ∃ u v, D.c 0 u v ∧ w b K 1 l + w b K i r ≤ w b K 1 u ∧ w b K 1 u ≤ K := by
  induction i generalizing l r with
  | zero =>
    obtain ⟨_,_,_,_,t,x,s,hx,rfl,ht,_⟩ := D.pop l r h
    exact ⟨_,_,h,by simp [w],by rw [w_pad hx,w]; omega⟩
  | succ i ih =>
    obtain ⟨t,x,s,hx,rfl,ht,hp⟩ := D.erase i l r hi h
    obtain ⟨u,v,hu,he,hk⟩ := ih (by omega) hp
    refine ⟨u,v,hu,?_,hk⟩
    rw [w_pad hx]
    have hm := w_more b K 0 (t+1) l
    rw [Nat.zero_add 1,pad_add] at hm
    change min _ _ ≤ w b K 1 (pad b t (put b l)) at hm
    omega

lemma after_clean (hi : i ≤ N) (h : D.c i l r) {j} (hj : j ≤ w b K 1 l + w b K i r) :
    D.Any (j+1) := by
  obtain ⟨u,v,hu,he,hk⟩ := D.clean hi h
  obtain ⟨a,P,ha,hP,t,x,s,hx,rfl,ht,hp⟩ := D.pop u v hu
  rw [w_pad hx,w] at he
  have bound (k : ℕ) : j+1 ≤ w b K (k+1) (pad b t (put b v)) + w b K a s := by
    have hm := w_more b K k (t+1) v
    rw [pad_add] at hm
    change min _ _ ≤ w b K (k+1) (pad b t (put b v)) at hm
    omega
  refine ⟨a,pad b t (put b v),s,ha,?_⟩
  rcases hP with rfl|rfl|rfl
  · exact .inl ⟨.inl hp,bound _⟩
  · exact .inl ⟨.inr hp,bound _⟩
  · exact .inr ⟨hp,bound 0⟩

lemma sweep {P : ℕ → Pred A} (step : ∀ i l r, i < N → P (i+1) l r → Pass b K (P i) l r)
    (hi : i ≤ N) (h : P i l r) :
    ∃ u v, P 0 u v ∧ score b K N i l r ≤ w b K (N+1) u := by
  induction i generalizing l r with
  | zero => exact ⟨_,_,h,by simp [score,w]⟩
  | succ i ih =>
    obtain ⟨u,v,hp,hv⟩ := (step i l r hi h).progress (N-(i+1)) i
    obtain ⟨x,y,hx,hy⟩ := ih (by omega) hp
    rw [show N-(i+1)+1+1 = N-i+1 by omega] at hv
    exact ⟨_,_,hx,hv.trans hy⟩

lemma ascend (h : D.f 0 l r) {j} (hj : j ≤ w b K (N+1) l) : D.Any (j+1) := by
  rcases D.turn l r h with ⟨m,s,hm,h⟩|h
  · obtain ⟨t,x,v,hx,rfl,ht,hp⟩ := h.unput
    refine ⟨N,_,_,le_rfl,.inl ⟨.inr hp,?_⟩⟩
    unfold score
    rw [w_pad hx] at hj
    rw [w_pad hm,Nat.sub_self,w]
    omega
  · obtain ⟨t,x,v,hx,rfl,ht,hp⟩ := h
    apply D.after_clean le_rfl hp
    rw [w_pad hx] at hj
    have hm := w_more b K 0 (t+1) r
    rw [pad_add] at hm
    change min _ _ ≤ w b K 1 (pad b t (put b r)) at hm
    omega

lemma bigger {j} (h : D.Any j) : D.Any (j+1) := by
  obtain ⟨i,l,r,hi,⟨h|h,hj⟩|⟨h,hj⟩⟩ := h
  · obtain ⟨u,v,hu,he⟩ := sweep D.out hi h
    exact D.ascend hu (hj.trans he)
  · obtain ⟨u,v,hu,he⟩ := sweep D.back hi h
    obtain ⟨m,hm,t,x,s,hx,rfl,ht,hp⟩ := D.again u v hu
    obtain ⟨a,d,ha,hd⟩ := sweep D.out le_rfl hp
    apply D.ascend ha
    apply le_trans (hj.trans he)
    refine le_trans ?_ hd
    unfold score
    rw [w_pad hx,w_pad hm,Nat.sub_self,w]
    omega
  · exact D.after_clean hi h hj

theorem impossible (h : D.Any 0) : False := by
  have all (j) : D.Any j := by
    induction j with
    | zero => exact h
    | succ _ ih => exact D.bigger ih
  exact Nat.not_succ_le_self _ (D.upper (all ((N+1)*(K+1)+1)))

end Flow
end
end ScalarMpc.Register.Scan
#print axioms ScalarMpc.Register.Scan.Flow.impossible
