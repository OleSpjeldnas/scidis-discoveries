import UnaryPinwheelScheduling.PolyRecover

noncomputable section
open UnaryPinwheel
namespace PolyBridge.Cal
open scoped Classical
set_option maxHeartbeats 800000
variable {c : PrescribedCalendar}

def tag (c : PrescribedCalendar) (t : ℤ) : I c := (drift c 0).symm (idx c t)
lemma tag_day (t : ℤ) : tag c (day 0 t) = idx c t := by
  rw [tag,← drift_apply,Equiv.symm_apply_apply]

lemma half (t : ℤ) (h : t ≡ 0 [ZMOD 2]) : tag c t = idx c (t/2) := by
  have he : t % 2 = 0 := h
  exact (congrArg (tag c) (show t = day 0 (t/2) by unfold day; omega)).trans (tag_day _)

lemma tag_iff (t : ℤ) (i : I c) :
    tag c t = i ↔ t ≡ day 0 i.val [ZMOD (c.M : ℤ)] := by
  rw [← idx_eq,tag,Equiv.symm_apply_eq]
  rfl

def marker (i : I c) : Fin (board c).m :=
  base c (crt_two_int (by decide) (mp c) (mc c) 1 (day 0 i.val)).choose

lemma marker_iff (t : ℤ) (i : I c) :
    marker i = base c t ↔ t ≡ 1 [ZMOD 2] ∧ tag c t = i := by
  let s := (crt_two_int (by decide) (mp c) (mc c) 1 (day 0 i.val)).choose
  obtain ⟨hp,hi⟩ := (crt_two_int (by decide) (mp c) (mc c) 1 (day 0 i.val)).choose_spec
  have h1 : par s = par 1 := par_eq.mpr hp
  have h2 : idx c s = idx c (day 0 i.val) := idx_eq.mpr hi
  change base c s = _ ↔ _
  rw [base_eq,h1,h2,tag_iff,← par_eq,← idx_eq]
  exact and_congr eq_comm eq_comm

lemma marker_inj : Function.Injective (marker (c:=c)) := by
  intro i j e
  exact ((marker_iff _ i).mp (e.trans (base_fin (marker j)).symm)).2.symm.trans
    ((marker_iff _ j).mp (base_fin (marker j)).symm).2

def placement (l : L c) := complementaryPlacement (spec c l) (marker l.1)
def vac (l : L c) (t : ℤ) : Fin (spec c l).k :=
  Canon.vacancy (spec c l) ((board c).V l t)
def free (g : G c) (t : ℤ) : C c :=
  endpoint c (tag c t,g) (vac (tag c t,g) t)
lemma free_on (g : G c) (t : ℤ) : On c (tag c t) g (free g t) := ⟨_,rfl⟩

lemma free_ok (g : G c) (t : ℤ) (l : L c) (x : Bid l)
    (h : (placement l).basePhase x = (board c).R l t)
    (u : (placement l).privPhase x = (board c).V l t) :
    free g t ≠ here l x := by
  intro he
  rcases l with ⟨i,f⟩
  have hi : tag c t = i := ((marker_iff _ _).mp h).2
  subst i
  have hg : g = f := on_unique c _ _ (free_on g t) ⟨x.1,he.symm⟩
  subst f
  let l := (tag c t,g)
  have hx : vac l t = x.1 := end_inj c l he
  have hmem : (board c).V l t ∈ freeSetOf (spec c l) x.1 := by
    rw [← hx]
    exact Canon.vacancy_ok (spec c l) ((board c).V l t)
  exact (complementaryPlacement_free_iff _ (marker (tag c t)) _ _).mpr hmem x.2 u

variable {P : ℕ} (U : PeriodicCalendarSchedule c P)
def per (U : PeriodicCalendarSchedule c P) := res (Nat.mul_pos U.hP (mp c))

lemma per_idx (u : ℤ) :
    (⟨(per U u).val % c.M,Nat.mod_lt _ (mp c)⟩ : I c) = idx c u := by
  rw [← idx_nat]
  apply idx_eq.mpr
  have e : ((per U u).val : ℤ) ≡ u [ZMOD (↑(P*c.M : ℕ) : ℤ)] :=
    (res_eq _).mp (res_fin _ (per U u))
  exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left ..)) e

lemma per_succ (u : ℤ) :
    per U (u+1) = ⟨((per U u).val+1)%(P*c.M),Nat.mod_lt _ (Nat.mul_pos U.hP (mp c))⟩ := by
  let h := Nat.mul_pos U.hP (mp c)
  have e : res h (u+1) = res h ((per U u).val + (1 : ℤ)) :=
    (res_eq _).mpr (((res_eq h).mp (res_fin h (per U u))).symm.add_right 1)
  rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add] at e
  refine e.trans (Fin.ext ?_)
  rw [← Int.ofNat_inj,res_cast]
  exact_mod_cast rfl

def play (a : A c) (t : ℤ) : C c :=
  match a with
  | none => tick c (idx c (t/2))
  | some j => cell c _ _ (U.hin_row j (per U (t/2)))

lemma play_on (a : A c) (t : ℤ) (h : t ≡ 0 [ZMOD 2]) :
    ∃ b, play U a t = row c (tag c t) b := by
  rw [half t h]
  cases a with
  | none => exact ⟨none,rfl⟩
  | some j =>
    let i : I c := ⟨(per U (t/2)).val % c.M,Nat.mod_lt _ (mp c)⟩
    obtain ⟨k,hk⟩ := (number c i).surjective ⟨_, U.hin_row j (per U (t/2))⟩
    refine ⟨some k,?_⟩
    rw [← per_idx U (t/2)]
    exact congrArg Sum.inl (Fin.ext (congrArg Subtype.val hk.symm))

lemma play_inj (t : ℤ) : Function.Injective (fun a => play U a t) := by
  have h (j : Fin c.rowSize) := c.hrow_lt _ _ (U.hin_row j (per U (t/2)))
  rintro (_|j) (_|k) he
  · rfl
  · have e : timer c (idx c (t/2)) = U.pos k (per U (t/2)) := congrArg (loc c) he
    have := h k; unfold timer D at e; omega
  · have e : U.pos j (per U (t/2)) = timer c (idx c (t/2)) := congrArg (loc c) he
    have := h j; unfold timer D at e; omega
  · exact congrArg some (U.hdistinct _ _ _ (congrArg (loc c) he))

lemma play_ascent (a : A c) (t : ℤ) :
    loc c (play U a (t+2)) ≤ loc c (play U a t) + asc c a := by
  have ht : (t+2)/2 = t/2+1 := by omega
  cases a with
  | none =>
    change timer c (idx c ((t+2)/2)) ≤ timer c (idx c (t/2)) + D c
    have e : idx c (t/2+1) = cyc (idx c (t/2)) := by
      rw [← idx_step]
      exact idx_eq.mpr (((idx_eq.mp (idx_fin _)).symm).add_right 1)
    rw [ht,e]
    unfold timer cyc
    have hh := Nat.mul_le_mul_right (D c) (Nat.mod_le ((idx c (t/2)).val + 1) c.M)
    rw [Nat.succ_mul] at hh
    simp only; omega
  | some j =>
    change U.pos j (per U ((t+2)/2)) ≤ U.pos j (per U (t/2)) + min c.width (c.ascents j)
    rw [ht]
    have hv := c.hrow_lt _ _ (U.hin_row j (per U (t/2+1)))
    rw [per_succ] at hv ⊢
    have := U.hascent j (per U (t/2))
    omega

def phase : J c → ℤ
  | .inl (.inr _) => 1
  | .inr (.inr p) => day 0 p.val.1.val
  | _ => 0

def put : J c → ℤ → C c
  | .inl (.inl a) => play U a
  | .inl (.inr g) => free g
  | .inr (.inl h) => fun _ => h.val
  | .inr (.inr p) => fun _ => p.val.2.val

def due (t : ℤ) (j : J c) := t ≡ phase j [ZMOD ((board c).b j : ℤ)]

lemma miss_off {t : ℤ} {p : Miss c} (h : due t (mb p)) (g : G c) :
    ¬On c (tag c t) g p.val.2.val := by
  rw [(tag_iff t p.val.1).mpr h]
  intro hg
  obtain ⟨a,ha⟩ := read_on c _ _ p.val.2.2 hg
  exact p.2 a ha

lemma play_miss {t : ℤ} {p : Miss c} {a : A c}
    (h : due t (app (.inl a))) (d : due t (mb p)) : play U a t ≠ p.val.2.val := by
  obtain ⟨b,hb'⟩ := play_on U a t h
  intro e
  exact miss_off d (some b) ((onP ..).mpr (.inl (e.symm.trans hb')))

lemma free_miss {t : ℤ} {p : Miss c} (g : G c) (d : due t (mb p)) :
    free g t ≠ p.val.2.val := fun e => miss_off d g (e ▸ free_on g t)

lemma play_help {t : ℤ} {x : H c} {a : A c} (h : due t (app (.inl a))) :
    play U a t ≠ x.val := by
  obtain ⟨b,hb'⟩ := play_on U a t h
  exact fun e => x.2 ⟨_,b,e.symm.trans hb'⟩

lemma conflict {t : ℤ} (e : t ≡ 0 [ZMOD 2]) (f : t ≡ 1 [ZMOD 2]) : False := by
  have := e.symm.trans f
  exact (by decide : ¬ (0 : ℤ) ≡ 1 [ZMOD 2]) this

lemma distinct (t : ℤ) (j k : J c) (hj : due t j) (hk : due t k)
    (he : put U j t = put U k t) : j = k := by
  rcases j with (a|g)|(x|p) <;> rcases k with (b|f)|(y|q)
  · exact congrArg (fun a => app (c:=c) (.inl a)) (play_inj U t he)
  · exact (conflict hj hk).elim
  · exact (play_help U hj he).elim
  · exact (play_miss U hj hk he).elim
  · exact (conflict hk hj).elim
  · have e : free g t = free f t := he
    exact congrArg (fun g => app (c:=c) (.inr g)) (on_unique c _ _ (free_on g t)
      (by rw [e]; exact free_on f t))
  · exact (conflict hk hj).elim
  · exact (free_miss g hk he).elim
  · exact (play_help U hk he.symm).elim
  · exact (conflict hj hk).elim
  · exact congrArg hb (Subtype.ext he)
  · exact (x.2 ((show x.val = q.val.2.val from he).symm ▸ q.val.2.2)).elim
  · exact (play_miss U hk hj he.symm).elim
  · exact (free_miss f hj he.symm).elim
  · exact (y.2 ((show p.val.2.val = y.val from he) ▸ p.val.2.2)).elim
  · exact congrArg mb (Subtype.ext (Prod.ext (((tag_iff t p.val.1).mpr hj).symm.trans
      ((tag_iff t q.val.1).mpr hk)) (Subtype.ext he)))

def construct : Sol c where
  phase := phase
  put := put U
  atName := by
    rintro (_|(x|p)) y h t
    · cases h
    · exact Option.some.inj h
    · exact Option.some.inj h
  ascent := by
    rintro ((a|g)|(x|p)) t _
    · exact play_ascent U a t
    · change loc c (free g (t+2)) ≤ loc c (free g t) + (Fintype.card (C c) - 1)
      have := loc_lt c (free g (t+2))
      omega
    · exact le_rfl
    · exact le_rfl
  distinct := distinct U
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

theorem calendar_iff_named (c : PrescribedCalendar) :
    (∃ P, 1 ≤ P ∧ Nonempty (PeriodicCalendarSchedule c P)) ↔ Nonempty (Sol c) :=
  ⟨fun ⟨_,_,⟨u⟩⟩ => ⟨construct u⟩,fun ⟨s⟩ => recover s⟩

theorem boolCycle_iff_named {r s : ℕ} (R : CNFRelation r s) :
    HasBoolCycle R ↔ Nonempty (Sol (calendarOfCNF R)) :=
  (hasBoolCycle_iff_calendar_feasible R).trans (calendar_iff_named _)

end PolyBridge.Cal
#print axioms PolyBridge.Cal.construct
#print axioms PolyBridge.Cal.calendar_iff_named
#print axioms PolyBridge.Cal.boolCycle_iff_named
