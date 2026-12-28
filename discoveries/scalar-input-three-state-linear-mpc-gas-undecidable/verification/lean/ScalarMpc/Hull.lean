import ScalarMpc.Envelope
namespace ScalarMpc.Register
open GuardedSystem
noncomputable section

abbrev Weight (v : ℚ) := v ∈ Set.Icc (0:ℚ) 1
def avg (v a b : ℚ) := (1-v)*a+v*b
variable {v : ℚ} {a b c d : ℚ}
lemma avg_same (v a : ℚ) : avg v a a = a := by unfold avg; ring
lemma avg_lt (hv : Weight v) (h : a < c) (k : b < d) :
    avg v a b < avg v c d := by
  unfold avg
  rcases hv.1.eq_or_lt with he|he
  · rw [← he]; simpa
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hv.2))
    (mul_lt_mul_of_pos_left k he)
lemma avg_le (hv : Weight v) (h : a ≤ c) (k : b ≤ d) :
    avg v a b ≤ avg v c d :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hv.2))
    (mul_le_mul_of_nonneg_left k hv.1)
lemma avg_abs (hv : Weight v) (a b : ℚ) : |avg v a b| ≤ avg v |a| |b| := by
  unfold avg
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hv.2),abs_of_nonneg hv.1])

structure Hull (G E : GuardedSystem) (v : ℚ) : Prop where
  w : Weight v
  F : Cover v G.F E.F
  J : Cover v G.J E.J
  H : G.H = E.H
  P : G.P = E.P

variable {G E : GuardedSystem} {L K : List Aff2}
lemma Cover.translate (h : Cover v L K) (m : ℕ) :
    Cover v (L.map (Aff2.translate m)) (K.map (Aff2.translate m)) := by
  constructor
  · intro z hz
    obtain ⟨z,hz0,rfl⟩ := List.mem_map.mp hz
    obtain ⟨x,hx,y,hy,hs,ht,he⟩ := h.fwd z hz0
    refine ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,_,List.mem_map.mpr ⟨y,hy,rfl⟩,hs,ht,?_⟩
    simp only [Aff2.translate,hs.1,hs.2,ht.1,ht.2,he]; ring
  · intro x hx
    obtain ⟨x,hx0,rfl⟩ := List.mem_map.mp hx
    obtain ⟨z,hz,e⟩ := h.rev x hx0
    exact ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,e⟩

lemma Hull.translate (h : Hull G E v) (m : ℕ) :
    Hull (G.translate m) (E.translate m) v :=
  ⟨h.w,h.F.translate m,h.J.translate m,by simp [GuardedSystem.translate,h.H],
    by simp [GuardedSystem.translate,h.P]⟩

lemma Cover.neg (h : Cover v L K) (hv : Weight v) (hk : ∀ x ∈ K, x.c < 0) :
    ∀ z ∈ L, z.c < 0 := by
  intro z hz
  obtain ⟨x,hx,y,hy,he⟩ := h.fwd z hz
  rw [he.2.2,← avg_same v 0]
  exact avg_lt hv (hk x hx) (hk y hy)

lemma Hull.neg (h : Hull G E v) (hn : E.NegIntercepts) : G.NegIntercepts :=
  ⟨h.F.neg h.w hn.1,h.J.neg h.w hn.2.1,by rw [h.H]; exact hn.2.2⟩

def mag (p : ℚ) (r : Aff2) := (|r.a| + |r.b|) * p + |r.c|
def bound (p : ℚ) (l : List Aff2) := l.foldr (fun r x => max (mag p r) x) 0

lemma bound_iff (p : ℚ) (l : List Aff2) (x : ℚ) :
    bound p l ≤ x ↔ 0 ≤ x ∧ ∀ r ∈ l, mag p r ≤ x := by
  induction l with
  | nil => simp [bound]
  | cons r l ih =>
    change max (mag p r) (bound p l) ≤ _ ↔ _
    rw [max_le_iff,ih]
    simp only [List.forall_mem_cons]; tauto

lemma Cover.bound_le (h : Cover v L K) (hv : Weight v) {p q : ℚ} (hp : p ≤ q) :
    bound p L ≤ bound q K := by
  obtain ⟨hn,hm⟩ := (bound_iff q K _).mp le_rfl
  refine (bound_iff _ _ _).mpr ⟨hn,fun z hz => ?_⟩
  obtain ⟨x,hx,y,hy,hs,ht,he⟩ := h.fwd z hz
  have ha := avg_le hv (hm x hx) (hm y hy)
  rw [avg_same] at ha
  simp only [mag,hs.1,hs.2,ht.1,ht.2,avg] at ha
  unfold mag
  rw [he]
  have hb := avg_abs hv x.c y.c
  unfold avg at hb
  linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ |z.a|+|z.b| by positivity)]

lemma Hull.bound_le (h : Hull G E v) : G.boundP' ≤ E.boundP' := by
  have he : Cover v G.H E.H := by
    rw [h.H]
    exact ⟨fun r hr => ⟨r,hr,r,hr,⟨rfl,rfl⟩,⟨rfl,rfl⟩,by ring⟩,
      fun r hr => ⟨r,hr,rfl,rfl⟩⟩
  have hb := max_le_max h.P.le (h.F.bound_le h.w h.P.le)
  exact max_le_max hb (he.bound_le h.w hb)

end
end ScalarMpc.Register
