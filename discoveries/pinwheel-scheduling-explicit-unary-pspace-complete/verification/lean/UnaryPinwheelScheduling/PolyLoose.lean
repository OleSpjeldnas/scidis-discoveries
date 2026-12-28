import UnaryPinwheelScheduling.PolyExpand
noncomputable section
open UnaryPinwheel
namespace PolyBridge.Cal
open scoped Classical
set_option maxHeartbeats 800000
variable {c : PrescribedCalendar}
def play0 (a : A c) (t : ℤ) := row c (tag c t) a
lemma play0_inj (t : ℤ) : Function.Injective (fun a : A c => play0 a t) := row_inj _ _
lemma play0_on (a : A c) (t : ℤ) (_ : t ≡ 0 [ZMOD 2]) :
    ∃ b, play0 a t = row c (tag c t) b := ⟨a,rfl⟩

def put0 : J c → ℤ → C c
  | .inl (.inl a) => play0 a
  | .inl (.inr g) => free g
  | .inr (.inl h) => fun _ => h.val
  | .inr (.inr p) => fun _ => p.val.2.val

lemma play0_miss {t : ℤ} {p : Miss c} {a : A c}
    (h : due t (app (.inl a))) (d : due t (mb p)) : play0 a t ≠ p.val.2.val := by
  obtain ⟨b,hb'⟩ := play0_on a t h
  intro e
  exact miss_off d (some b) ((onP ..).mpr (.inl (e.symm.trans hb')))

lemma play0_help {t : ℤ} {x : H c} {a : A c} (h : due t (app (.inl a))) :
    play0 a t ≠ x.val := by
  obtain ⟨b,hb'⟩ := play0_on a t h
  exact fun e => x.2 ⟨_,b,e.symm.trans hb'⟩

lemma distinct0 (t : ℤ) (j k : J c) (hj : due t j) (hk : due t k)
    (he : put0 j t = put0 k t) : j = k := by
  rcases j with (a|g)|(x|p) <;> rcases k with (b|f)|(y|q)
  · exact congrArg (fun a => app (c:=c) (.inl a)) (play0_inj t he)
  · exact (conflict hj hk).elim
  · exact (play0_help hj he).elim
  · exact (play0_miss hj hk he).elim
  · exact (conflict hk hj).elim
  · have e : free g t = free f t := he
    exact congrArg (fun g => app (c:=c) (.inr g)) (on_unique c _ _ (free_on g t)
      (by rw [e]; exact free_on f t))
  · exact (conflict hk hj).elim
  · exact (free_miss g hk he).elim
  · exact (play0_help hk he.symm).elim
  · exact (conflict hj hk).elim
  · exact congrArg hb (Subtype.ext he)
  · exact (x.2 ((show x.val = q.val.2.val from he).symm ▸ q.val.2.2)).elim
  · exact (play0_miss hk hj he.symm).elim
  · exact (free_miss f hj he.symm).elim
  · exact (y.2 ((show p.val.2.val = y.val from he) ▸ p.val.2.2)).elim
  · exact congrArg mb (Subtype.ext (Prod.ext (((tag_iff t p.val.1).mpr hj).symm.trans
      ((tag_iff t q.val.1).mpr hk)) (Subtype.ext he)))

def relaxed (c : PrescribedCalendar) : (board c).Schedule (fun _ => 0) where
  phase := phase
  put := put0
  atName := by
    rintro (_|(x|p)) y h t
    · cases h
    · exact Option.some.inj h
    · exact Option.some.inj h
  ascent := fun _ _ _ => Nat.zero_le _
  distinct := distinct0
  P := placement
  avoid := by
    rintro t ((a|g)|(x|p)) ⟨i,f⟩ b hj hr hv
    · exact (conflict hj ((marker_iff t i).mp hr).1).elim
    · exact free_ok g t (i,f) b hr hv
    · exact (conflict hj ((marker_iff t i).mp hr).1).elim
    · intro he
      apply miss_off (p:=p) (t:=t) hj f
      rw [((marker_iff t i).mp hr).2]
      exact ⟨b.1,he.symm⟩
  separate := by
    rintro ⟨i,g⟩ ⟨j,f⟩ hn x y e h
    have he : i = j := marker_inj (Fin.ext h)
    subst j
    exact hn (Prod.ext rfl (on_unique c i (here (i,g) x) ⟨x.1,rfl⟩ ⟨y.1,e.symm⟩))


end PolyBridge.Cal
namespace PolyBridge.Win
open Cal
open scoped Classical
variable (c : PrescribedCalendar)
def guide : (daily c).Run (fun _ => 0) where
  ph := phase (Board.toFlat (relaxed c))
  atC := assign (Board.toFlat (relaxed c))
  inj := expand_inj _
  asc := fun _ _ _ => Nat.zero_le _
  fixed := by
    rintro ((j|i)|(a|⟨l,b⟩)) x h t
    · change Option.map _ ((oldF c).fixed j) = some x at h
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
      exact congrArg (old c) ((Board.toFlat (relaxed c)).fixed j _ hy _)
    · cases h
    · exact Option.some.inj h
    · exact Option.some.inj h

def canonical : Job c → ℤ := (guide c).ph
variable {c}
lemma same_ph {P : ℕ} (s : PeriodicCalendarSchedule c P) (j : Job c) (t : ℤ) :
    (expand (Board.toFlat (construct s))).Due t j ↔
    t ≡ canonical c j [ZMOD ((daily c).b j:ℤ)] := by
  rcases j with ((j|i)|(a|⟨l,b⟩))
  · rcases j with (j|⟨l,b⟩)
    · rfl
    change t ≡ (U c:ℤ)*((construct s).allPhase (.inr ⟨l,b⟩))
        [ZMOD ((U c * ((board c).period (.inr ⟨l,b⟩)):ℕ):ℤ)] ↔
      t ≡ (U c:ℤ)*((relaxed c).allPhase (.inr ⟨l,b⟩))
        [ZMOD ((U c * ((board c).period (.inr ⟨l,b⟩)):ℕ):ℤ)]
    let a := ((construct s).linkPhase l b).choose
    let d := ((relaxed c).linkPhase l b).choose
    have h : a ≡ d [ZMOD ((board c).period (.inr ⟨l,b⟩):ℤ)] := by
      apply (((relaxed c).linkPhase l b).choose_spec a).2
      exact (((construct s).linkPhase l b).choose_spec a).1 rfl
    rw [Nat.cast_mul]
    exact ⟨fun ht => ht.trans h.mul_left',fun ht => ht.trans h.symm.mul_left'⟩
  · rfl
  · rfl
  · rfl
