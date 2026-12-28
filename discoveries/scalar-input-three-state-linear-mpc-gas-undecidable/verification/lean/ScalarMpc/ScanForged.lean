import ScalarMpc.ScanLive
namespace ScalarMpc.Register.Scan.Tape
open Classical
noncomputable section
variable {Q A : Type} {N K n : ℕ} {T : Tape Q A N} {P : Program Q N}

def At (T : Tape Q A N) (P : Program Q N) (n : ℕ) (p : Site Q N) (l r : Stream' A) :=
  ∃ d m, m ≠ T.b ∧ T.Live P n (T.arrive P d p l (put m r))

def Bounded (T : Tape Q A N) (P : Program Q N) (n K : ℕ) :=
  ∀ d p l r, T.Live P n (face d (.call p) l r) → Cross T.b K (T.At P n p) l r

def af (T : Tape Q A N) (P : Program Q N) (n i : ℕ) (l r : Stream' A) :=
  ∃ q z, T.At P n (F i q z) l r
def ag (T : Tape Q A N) (P : Program Q N) (n i : ℕ) (l r : Stream' A) :=
  ∃ q z, T.At P n (G i q z) l r
def ac (T : Tape Q A N) (P : Program Q N) (n i : ℕ) := T.At P n (C i)

lemma cross_map {p : Site Q N} {l r : Stream' A} {D : Pred A}
    (f : ∀ u v, T.At P n p u v → D u v) (h : Cross T.b K (T.At P n p) l r) :
    Cross T.b K D l r := by
  obtain ⟨t,m,s,hm,e,ht,hp⟩ := h
  exact ⟨t,m,s,hm,e,ht,f _ _ hp⟩

lemma Bounded.move (H : T.Bounded P n K) {d : Bool} {p : Site Q N} {l r : Stream' A}
    {D : Pred A} {z : Bool} (h : T.Live P n (T.motion d p z l r))
    (f : ∀ u v, T.At P n p u v → D u v) : Pass T.b K D l r := by
  refine ⟨T.dot,T.dot_ne,?_⟩
  unfold motion at h
  split at h
  · rename_i e
    have he := of_decide_eq_true (Bool.and_eq_true_iff.mp e).2
    exact .inr ⟨rest l,by rw [← he,put_rest],cross_map f (H _ _ _ _ h)⟩
  · exact .inl (cross_map f (H _ _ _ _ h))

lemma wake {d : Bool} {q : Q} {l r : Stream' A}
    (h : T.Live P n (face d (.ready q) l r)) :
    T.Live P n (face d (.call (F N q false)) l r) := by
  have := (T.live_step P n h).2
  rwa [tick_face,run] at this

def flow (H : T.Bounded P n K) : Flow T.b K N where
  f := T.af P n
  g := T.ag P n
  c := T.ac P n
  out := by
    rintro i l r hi ⟨q,z,d,m,hm,h⟩
    rw [arriveF _ _ _ _ _ _ _ hi] at h
    exact H.move h (fun _ _ a => ⟨_,_,a⟩)
  back := by
    rintro i l r hi ⟨q,z,d,m,hm,h⟩
    rw [arriveG _ _ _ _ _ _ _ hi] at h
    exact H.move h (fun _ _ a => ⟨_,_,a⟩)
  turn := by
    rintro l r ⟨q,z,d,m,hm,h⟩
    simp only [arrive,ix_val (Nat.zero_le N)] at h
    split at h
    · exact .inl ⟨T.dot,_,T.dot_ne,cross_map (fun _ _ a => ⟨_,_,a⟩) (H _ _ _ _ h)⟩
    · exact .inr (H _ _ _ _ h)
  again := by
    rintro l r ⟨q,z,d,m,hm,h⟩
    simp only [arrive,ix_val (Nat.zero_le N)] at h
    exact ⟨m,hm,cross_map (fun _ _ a => ⟨_,_,a⟩) (H _ _ _ _ (wake h))⟩
  erase := by
    rintro i l r hi ⟨d,m,hm,h⟩
    rw [arriveC _ _ _ _ _ hi] at h
    exact H _ _ _ _ h
  pop := by
    rintro l r ⟨d,m,hm,h⟩
    simp only [arrive,ix_val (Nat.zero_le N)] at h
    have ha := H _ _ _ _ h
    change Cross T.b K (T.At P n (T.read m)) (put T.b r) l at ha
    cases e : T.read m with
    | f i q z =>
      rw [e,← ix_fin i] at ha
      exact ⟨i.val,T.af P n i.val,by omega,.inl rfl,cross_map (fun _ _ a => ⟨_,_,a⟩) ha⟩
    | g i q z =>
      rw [e,← ix_fin i] at ha
      exact ⟨i.val,T.ag P n i.val,by omega,.inr (.inl rfl),cross_map (fun _ _ a => ⟨_,_,a⟩) ha⟩
    | c i =>
      rw [e,← ix_fin i] at ha
      exact ⟨i.val,T.ac P n i.val,by omega,.inr (.inr rfl),ha⟩

lemma Bounded.no_call (H : T.Bounded P n K) (d : Bool) (p : Site Q N) (l r : Stream' A)
    (h : T.Live P n (face d (.call p) l r)) : False := by
  obtain ⟨t,x,s,hx,e,ht,hp⟩ := H _ _ _ _ h
  apply (flow H).impossible
  cases p with
  | f i q z =>
    rw [← ix_fin i] at hp
    exact ⟨i.val,pad T.b t l,s,by omega,.inl ⟨.inl ⟨q,z,hp⟩,Nat.zero_le _⟩⟩
  | g i q z =>
    rw [← ix_fin i] at hp
    exact ⟨i.val,pad T.b t l,s,by omega,.inl ⟨.inr ⟨q,z,hp⟩,Nat.zero_le _⟩⟩
  | c i =>
    rw [← ix_fin i] at hp
    exact ⟨i.val,pad T.b t l,s,by omega,.inr ⟨hp,Nat.zero_le _⟩⟩

theorem Bounded.mortal (H : T.Bounded P n K) : ¬Orbit (T.step P n) := by
  rw [T.live_iff]
  rintro ⟨⟨⟨d,s⟩,l,r⟩,h⟩
  suffices aux : ∀ (u v : Stream' A), T.Live P n (face d s u v) → False by
    cases d
    · exact aux r l h
    · exact aux l r h
  intro u v hu
  cases s with
  | ready => exact H.no_call _ _ _ _ (wake hu)
  | call => exact H.no_call _ _ _ _ hu
  | land p =>
    have ha := (T.live_step P n hu).2
    rw [tick_face,run] at ha
    cases p <;> simp only [arrive] at ha
    all_goals
      split at ha
      all_goals
        first
        | exact H.no_call _ _ _ _ ha
        | exact H.no_call _ _ _ _ (wake ha)
        | unfold motion at ha; split at ha <;> exact H.no_call _ _ _ _ ha
        | split at ha <;> exact H.no_call _ _ _ _ ha

end
end ScalarMpc.Register.Scan.Tape
#print axioms ScalarMpc.Register.Scan.Tape.Bounded.mortal
