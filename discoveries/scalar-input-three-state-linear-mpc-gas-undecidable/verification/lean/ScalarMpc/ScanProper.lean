import ScalarMpc.ScanTrace
import ScalarMpc.ScanForged
namespace ScalarMpc.Register.Scan.Trace
open Classical
noncomputable section
variable {A Q : Type} {N n K t : ℕ} {P : Program Q N}
  (D : Trace P) (T : Tape Q A N)

def far (d : Bool) (p : Site Q N) (l r : Stream' A) (t : ℕ) : Box Q A N :=
  face d (.land (F 0 (D.q t) (D.a t 0))) (T.row N (D.y t) (T.mark p) l) (put T.dot r)

lemma bit_le (z : Bool) : bit z ≤ 1 := by cases z <;> simp [bit]

lemma out (hs : T.Short P n (D.Miss n) K) (ht : t < K)
    (d : Bool) (p : Site Q N) (l r : Stream' A) :
    T.Link P n (D.Miss n) (D.startF T d p l r t) (D.far T d p l r t) := by
  have hk (j : ℕ) (hj : j ≤ N) : bit (D.a t j) + D.x t j ≤ K := by
    have := gap_bound (D.x t) hj
    rw [D.size] at this
    have := bit_le (D.a t j)
    omega
  have h := (D.sweepF T d t).walk hs hk (T.ne p) T.dot_ne l r le_rfl
  rw [Nat.sub_self,Tape.wall,D.initF] at h
  exact h

lemma grow (hs : T.Short P n (D.Miss n) K) (ht : t < K)
    (d : Bool) (p : Site Q N) (l r : Stream' A) :
    T.Link P n (D.Miss n) (D.startF T d p l (put T.b r) t) (D.home T d p l r (t+1)) := by
  have hk (j : ℕ) (hj : j ≤ N) : bit (D.b t j) + D.y t j ≤ K := by
    have := gap_bound (D.y t) hj
    rw [D.sizeY] at this
    have := bit_le (D.b t j)
    omega
  have h := (D.sweepG T (!d) t).walk hs hk T.dot_ne (T.ne p) r l le_rfl
  rw [Nat.sub_self,Tape.wall,D.initG] at h
  apply (D.out T hs ht d p l (put T.b r)).trans
  refine Tape.Link.trans (Tape.Link.land ?_) (h.trans (Tape.Link.land ?_))
  · simp only [Tape.arrive,ix_val (Nat.zero_le N)]
    rw [ite_eq_left (show rest (put T.dot (put T.b r)) 0 = T.b from rfl)]
    rfl
  · simp only [Tape.arrive,ix_val (Nat.zero_le N),Bool.not_not,D.next,home]

lemma rewind (hs : T.Short P n (D.Miss n) K) (ht : t < K)
    (d : Bool) (p : Site Q N) (l r : Stream' A) {m : A} (hm : m ≠ T.b) :
    T.Link P n (D.Miss n) (D.startF T d p l (put m r) t)
      (face d (.call p) (put T.b l) (pad T.b (N+1+t) (put m r))) := by
  have hk (j : ℕ) (hj : j ≤ N) : D.y t j ≤ K := by
    have := gap_bound (D.y t) hj
    rw [D.sizeY] at this
    omega
  have h := hs.clear hk (!d) p (put T.b (put m r)) l le_rfl
  rw [Bool.not_not,D.sizeY] at h
  apply (D.out T hs ht d p l (put m r)).trans
  rw [show N+1+t = t+N+1 by omega,pad_add T.b (t+N) 1]
  refine Tape.Link.trans (Tape.Link.land ?_) h
  simp only [Tape.arrive,ix_val (Nat.zero_le N)]
  rw [ite_eq_right (show rest (put T.dot (put m r)) 0 ≠ T.b from hm)]
  rfl

lemma rounds (hs : T.Short P n (D.Miss n) K) (ht : t ≤ K)
    (d : Bool) (p : Site Q N) (l r : Stream' A) :
    T.Link P n (D.Miss n) (face d (.call p) l (pad T.b (N+2+t) r))
      (D.home T d p l r t) := by
  induction t generalizing r with
  | zero => exact .call (D.fresh T d p l r)
  | succ t ih =>
    rw [show N+2+(t+1) = N+2+t+1 by omega,pad_add T.b (N+2+t) 1]
    exact (ih (by omega) (put T.b r)).trans ((D.launch T ..).trans (D.grow T hs ht ..))

/-- Induction on the actual number of blanks to the next marker.
The tail call consumes one fewer blank. -/
theorem finite (n K : ℕ) : T.Short P n (D.Miss n) K := by
  intro d p l r m hm k hk
  clear hk
  induction k using Nat.strong_induction_on generalizing d p l r m with
  | ind k ih =>
    by_cases h : k < N+2
    · exact .call (T.call_short P d p l r hm k h)
    obtain ⟨t,rfl⟩ : ∃ t, k=N+2+t := ⟨k-(N+2),by omega⟩
    have hs : T.Short P n (D.Miss n) (N+1+t) :=
      fun d p l r m hm j hj => ih j (by omega) d p l r m hm
    apply (D.rounds T hs (show t ≤ N+1+t by omega) d p l (put m r)).trans
    apply (D.launch T ..).trans
    apply (D.rewind T hs (by omega) d p l r hm).trans
    rw [show N+2+t=N+1+t+1 by omega,pad_add T.b (N+1+t) 1]
    exact hs _ _ _ _ _ hm _ le_rfl

lemma bounded (h : ¬D.Miss n) : ∃ K, T.Bounded P n K := by
  unfold Miss at h
  push Not at h
  obtain ⟨t,hq,hx⟩ := h
  refine ⟨N+2+t,?_⟩
  intro d p l r hl
  have hs := D.finite T n (N+2+t)
  rcases Scan.split T.b (N+2+t) r with ⟨k,m,s,hm,rfl,hk⟩|⟨s,rfl⟩
  · have ha := (hs d p l s m hm k hk.le).live hl
    have hb := (T.live_step P n ha).2
    rw [Tape.tick_face,Tape.run] at hb
    exact ⟨k,m,s,hm,rfl,hk.le,d,m,hm,hb⟩
  · have ha := (D.rounds T hs (show t ≤ N+2+t by omega) d p l s).live hl
    exact ((D.home_guard T ..).mp (T.live_step P n ha).1 hq hx).elim

theorem immortal (h : D.Miss n) : Orbit (T.step P n) := by
  let s : Stream' A := fun _ => T.b
  have e : put T.b s = s := by funext j; cases j <;> rfl
  let p : Site Q N := C 0
  rw [T.live_iff]
  refine ⟨D.home T true p s s 0,fun k => ?_⟩
  suffices all : ∀ t, T.OK P n k (D.home T true p s s t) from all 0
  induction k with
  | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    intro t
    apply (T.ok_succ P n).mpr
    refine ⟨(D.home_guard T ..).mpr (h t),?_⟩
    have ha := D.grow T (D.finite T n (t+1)) (Nat.lt_succ_self t) true p s s
    rw [e] at ha
    rw [home,Tape.tick_face]
    exact ha.ok h k (ih (t+1))

theorem exact_orbit (n : ℕ) : Orbit (T.step P n) ↔ D.Miss n := by
  refine ⟨fun h => by_contra fun hn => ?_,D.immortal T⟩
  obtain ⟨_,hb⟩ := D.bounded T hn
  exact hb.mortal h

end
end ScalarMpc.Register.Scan.Trace
#print axioms ScalarMpc.Register.Scan.Trace.finite
#print axioms ScalarMpc.Register.Scan.Trace.exact_orbit
