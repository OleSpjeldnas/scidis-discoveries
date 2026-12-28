import UnaryPinwheelScheduling.PolySynchronization

noncomputable section
open UnaryPinwheel
namespace PolyBridge.Cal
open scoped Classical
set_option maxHeartbeats 800000
variable {c : PrescribedCalendar} (S : Sol c)

lemma miss_phase (i : I c) (x : Reading c) (a : A c) (ha : x.val = row c i a)
    (p : Miss c) (hp : p.val.2 = x) : idx c (S.phase (mb p)) ≠ project S i := by
  obtain ⟨b,hb'⟩ := on_bid ((onP c i a x.val).mpr (.inl ha))
  intro e
  have hh : (board c).fixed (mb p) = some (here (i,some a) b) :=
    congrArg some ((congrArg Subtype.val hp).trans hb'.symm)
  apply fixed_avoid S b hh
  rw [synced]
  exact idx_eq.mp ((link_phase S i (some a)).2.trans e.symm)

lemma complement (i : I c) (x : Reading c) (h : ∀ a, x.val ≠ row c i a) :
    ∃ p : Miss c, p.val.2 = x ∧ idx c (S.phase (mb p)) = project S i := by
  let f : I c → I c := fun j =>
    if hh : ∀ a, x.val ≠ row c j a then idx c (S.phase (mb (c:=c) ⟨(j,x),hh⟩))
    else project S j
  have hinj : Function.Injective f := by
    intro j k he
    unfold f at he
    split at he <;> rename_i hj <;> split at he <;> rename_i hk
    · let p : Miss c := ⟨(j,x),hj⟩
      let q : Miss c := ⟨(k,x),hk⟩
      have e := S.distinct (S.phase (mb p)) (mb p) (mb q) (Int.ModEq.refl _)
        (idx_eq.mp he) ((S.atName (mb p) x.val rfl _).trans (S.atName (mb q) x.val rfl _).symm)
      exact congrArg (fun u : Miss c => u.val.1) (Sum.inr.inj (Sum.inr.inj e))
    · push Not at hk; obtain ⟨a,ha⟩ := hk
      exact (miss_phase S k x a ha ⟨(j,x),hj⟩ rfl he).elim
    · push Not at hj; obtain ⟨a,ha⟩ := hj
      exact (miss_phase S j x a ha ⟨(k,x),hk⟩ rfl he.symm).elim
    · exact (proj_bij S).1 he
  obtain ⟨j,hj⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,rfl⟩).2 (project S i)
  unfold f at hj; split at hj <;> rename_i he
  · exact ⟨⟨(j,x),he⟩,rfl,hj⟩
  · exact (he ((proj_bij S).1 hj ▸ h)).elim

lemma app_read {t : ℤ} (i : I c) (h : idx c t = project S i)
    (j : A c ⊕ G c) (hj : par t = par (S.phase (app j))) (hr : Read c (S.put (app j) t)) :
    ∃ a, S.put (app j) t = row c i a := by
  by_contra! hn
  obtain ⟨p,hp,he⟩ := complement S i ⟨_,hr⟩ hn
  have e := S.distinct t (app j) (mb p) (par_eq.mp hj) (idx_eq.mp (h.trans he.symm))
    (S.atName (mb p) _ (congrArg some (congrArg Subtype.val hp)) t).symm
  cases e

lemma comp_row {t : ℤ} (i : I c) (h : idx c t = project S i)
    (j : A c ⊕ G c) (hj : par t = par (S.phase (app j))) (hc : par t ≠ test S) :
    ∃ a, S.put (app j) t = row c i a := by
  apply app_read S i h j hj
  by_contra hn
  let x : H c := ⟨_,hn⟩
  have e := S.distinct t (app j) (hb x) (par_eq.mp hj)
    (par_eq.mp (par_uniq hc (helper_phase S x))) (S.atName (hb x) x.val rfl t).symm
  cases e

lemma test_on {t : ℤ} (i : I c) (h : idx c t = project S i)
    (j : A c ⊕ G c) (hj : par t = par (S.phase (app j))) :
    ∃ g, On c i g (S.put (app j) t) := by
  by_cases hr : Read c (S.put (app j) t)
  · obtain ⟨a,ha⟩ := app_read S i h j hj hr
    exact ⟨some a,(onP ..).mpr (.inl ha)⟩
  · exact helper_on c i ⟨_,hr⟩

def wantLo (i : I c) : G c → C c
  | none => lo c
  | some a => row c i a
def wantHi (i : I c) : G c → C c
  | none => hi c
  | some a => aux c i a

lemma wantLo_on (i : I c) (g : G c) : On c i g (wantLo i g) := by
  cases g with
  | none => exact lo_on c i
  | some a => exact (onP ..).mpr (.inl rfl)
lemma wantHi_on (i : I c) (g : G c) : On c i g (wantHi i g) := by
  cases g with
  | none => exact hi_on c i
  | some a => exact (onP ..).mpr (.inr rfl)

lemma force (i : I c) (w : G c → C c) (hw : ∀ g, On c i g (w g)) :
    ∃ v : G c → ℤ, ∀ t : ℤ, par t = test S → idx c t = project S i →
      (∀ g, t ≡ v g [ZMOD ((spec c (i,g)).q : ℤ)]) →
      ∀ j : A c ⊕ G c, par t = par (S.phase (app j)) → ∃ g, S.put (app j) t = w g := by
  choose e he using hw
  choose u hu using fun g => (S.P (i,g)).exists_unique_vacancy (sync S (i,g)).choose
    (sync S (i,g)).choose_spec (S.constDue (saturated c) (i,g) _) (e g)
  refine ⟨fun g => (u g).val,fun t ht hi hv j hj => ?_⟩
  obtain ⟨g,f,hf⟩ := test_on S i hi j hj
  refine ⟨g,?_⟩
  by_cases hn : f = e g
  · rw [← hf,hn,he]
  obtain ⟨a,ha⟩ := (hu g).2 f hn
  have hm : base c (time S (i,g)) = base c t :=
    base_eq.mpr ⟨(link_phase S i g).1.trans ht.symm,(link_phase S i g).2.trans hi.symm⟩
  have hb' : (S.P (i,g)).basePhase ⟨f,a⟩ = (board c).R (i,g) t :=
    ((sync S (i,g)).choose_spec _).trans ((res_fin ..).symm.trans hm)
  have he' : (board c).V (i,g) t = u g := ((res_eq _).mpr (hv g)).trans (res_fin ..)
  exact (S.avoid t (app j) (i,g) ⟨f,a⟩ (par_eq.mp hj) hb'
    (ha.trans he'.symm) hf.symm).elim

lemma idx_ne (c : PrescribedCalendar) (t : ℤ) : idx c (t+2) ≠ idx c t := by
  intro h
  have hd := Int.modEq_iff_dvd.mp (idx_eq.mp h.symm)
  rw [show t + 2 - t = 2 by ring, Int.natCast_dvd] at hd
  have hh := Nat.le_of_dvd (show 0 < (2 : ℤ).natAbs by decide) hd
  have := c.hM_ge3
  change c.M ≤ 2 at hh
  omega

theorem low_high : ∃ t : ℤ, par t = test S ∧
    ∀ j : A c ⊕ G c, par (S.phase (app j)) = test S →
      loc c (S.put (app j) t) + D c < loc c (S.put (app j) (t+2)) := by
  let i : I c := ⟨0,mp c⟩
  let s := time S (i,none)
  obtain ⟨k,hk⟩ := (proj_bij S).2 (idx c (s+2))
  have hn : k ≠ i := fun e => idx_ne c s (hk.symm.trans (congrArg (project S) e))
  obtain ⟨u,hu⟩ := force S i (wantLo i) (wantLo_on i)
  obtain ⟨v,hv⟩ := force S k (wantHi k) (wantHi_on k)
  obtain ⟨t,ht,hq⟩ := S.simultaneous s (fun l => if l.1 = i then u l.2 else v l.2 - 2)
  have hb' := base_eq.mp ((res_eq (board c).hm).mpr ht)
  have hp : par t = test S := hb'.1.trans (master_par S i)
  refine ⟨t,hp,fun j hj => ?_⟩
  obtain ⟨g,hg⟩ := hu t hp hb'.2 (fun g => by
    have := hq (i,g); simp only [↓reduceIte] at this; exact this) j (hp.trans hj.symm)
  have hp' := (par_step t).trans hp
  have hi' := (idx_eq.mpr ((idx_eq.mp hb'.2).add_right 2)).trans hk.symm
  obtain ⟨f,hf⟩ := hv (t+2) hp' hi' (fun f => by
    have := (hq (k,f)).add_right 2
    simp only [ite_eq_right hn,sub_add_cancel] at this; exact this) j (hp'.trans hj.symm)
  rw [hg,hf]
  have h1 : loc c (wantLo i g) ≤ low c := by
    cases g with
    | none => exact le_rfl
    | some a => exact (row_low c i a).le
  have h2 : high c ≤ loc c (wantHi k f) := by
    cases f with
    | none => exact le_rfl
    | some a => simp only [wantHi,aux,loc]; omega
  unfold high at h2; omega

lemma compute_phase (a : A c) : par (S.phase (app (.inl a))) ≠ test S := by
  intro he
  obtain ⟨t,ht,ha⟩ := low_high S
  have h := ha (.inl a) he
  have h' : loc c (S.put (app (.inl a)) (t+2)) ≤ loc c (S.put (app (.inl a)) t) + asc c a :=
    S.ascent _ _ (par_eq.mp (ht.trans he.symm))
  have hm : asc c a ≤ D c := by cases a <;> simp [asc,D]
  omega
end PolyBridge.Cal
#print axioms PolyBridge.Cal.low_high
