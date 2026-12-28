import UnaryPinwheelScheduling.PolyRectangle
noncomputable section
namespace PolyBridge.Free.Recovery
open UnaryPinwheel Win Solid
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {c : PrescribedCalendar} (R : Recovery c)

lemma not_anchor {x : Name c} (z : Z c x) (b : BAt x) (v : Z c x) (i : Fin (axis v-1)) :
    block z b ≠ ⟨x,v,.inl i⟩ := by
  intro e
  have g := eq_of_heq (Sigma.mk.inj e).2
  have h : z = v := (Sigma.mk.inj g).1
  subst v
  cases eq_of_heq (Sigma.mk.inj g).2

lemma sameAxis {x : Name c} (z : Z c x) (b : BAt x) (v : Z c x) (i : Fin (axis v-1))
    (e : axis v = axis z)
    (hp : R.priv x (block z b) = R.priv x ⟨x,v,.inl i⟩)
    (ha : R.S.θ (block z b) ≡ R.S.θ ⟨x,v,.inl i⟩ [ZMOD (axis z:ℤ)]) : False := by
  apply not_anchor z b v i
  apply R.S.excl ((R.blockers ..).trans (R.anchors ..).symm) (Int.ModEq.refl _)
  change _ ≡ _ [ZMOD ((P c x * axis v:ℕ):ℤ)]
  rw [mod_prod (Nat.Coprime.of_dvd_right (axis_dvd v) (pc x))]
  rw [←e] at ha
  exact ⟨(res_eq (pp c x).pos).mp hp,ha⟩

lemma crossAxis {x : Name c} (z : Z c x) (b : BAt x) (v : Z c x) (i : Fin (axis v-1))
    (e : axis v = other z) : R.priv x (block z b) ≠ R.priv x ⟨x,v,.inl i⟩ := by
  have h := (daily c).hb b.val.val
  have hd : axis v ∣ XY c := axis_dvd _
  apply R.opp ((R.blockers ..).trans (R.anchors ..).symm)
    (Nat.mul_assoc (P c x) (axis z) ((daily c).b b.val.val)) rfl
    (Nat.mul_pos (ap z) h) (ap v) _ (not_anchor z b v i)
  exact Nat.Coprime.mul_left (e.symm ▸ ac z : (axis z).Coprime (axis v))
    (Nat.Coprime.of_dvd_right hd (cop_small c h (cap_b c _)).symm)

lemma root_iff {x : Name c} {s : ℤ} (hs : R.clear x s) (z : Z c x) (b : BAt x) :
    R.priv x (block z b) = R.root x ↔ z.val = 0 := by
  constructor
  · intro h
    by_contra hn
    exact R.crossAxis z b (first (pp c x).pos) _ (by simp [axis,other,first,hn]) h
  · intro h
    by_contra hn
    obtain ⟨j,hj⟩ := R.anyY hs hn
    exact R.crossAxis z b (plus j.2) _ (by simp [axis,other,plus,h]) hj.symm

theorem onAxis {x : Name c} {s : ℤ} (hs : R.clear x s) (z : Z c x) (b : BAt x) :
    R.S.θ (block z b) ≡ s [ZMOD (axis z:ℤ)] := by
  have h := R.root_iff hs z b
  by_cases hz : z.val = 0
  · have e : axis z = X c := ite_eq_left hz
    rw [e,← res_eq (xp c).pos]
    by_contra hn
    obtain ⟨i,hi⟩ := R.xCover hs hn
    exact R.sameAxis z b (first (pp c x).pos) i e.symm
      ((h.mpr hz).trans (R.axRoot hs i).symm) (by rw [e];exact (res_eq (xp c).pos).mp hi.symm)
  · have e : axis z = Y c := ite_eq_right hz
    rw [e,←res_eq (yp c).pos]
    by_contra hn
    obtain ⟨i,hi,hj⟩ := R.yCover hs hn (mt h.mp hz)
    apply R.sameAxis z b (plus i.2) _ _ hj.symm
    · rw [e];exact (res_eq (yp c).pos).mp hi.symm
    · simp [axis,plus,hz]

abbrev Copy (x : Name c) := Z c x × BAt x
def rigidJob {x : Name c} (a : Copy x) := block a.1 a.2
def oldP {x : Name c} (a : Copy x) := (daily c).b a.2.val.val
def hitAt {x : Name c} (a : Copy x) (t : ℤ) :=
  t ≡ R.S.θ (rigidJob a) [ZMOD (oldP a:ℤ)]
def admissible (x : Name c) (r : Hue c) := ∃ s : ℤ, R.clear x s ∧ tint c s = r
lemma force {x : Name c} {t : ℤ} (ht : R.admissible x (tint c t))
    {a : Copy x} (h : R.hitAt a t) {v : ℤ} (hv : v ≡ t [ZMOD (Solid.base c:ℤ)])
    (hz : res (pp c x).pos v = R.priv x (rigidJob a)) :
    v ≡ R.S.θ (rigidJob a) [ZMOD (per (rigidJob a):ℤ)] := by
  obtain ⟨s,hs,he⟩ := ht
  have hb : 0 < oldP a := (daily c).hb _
  have hc : oldP a ≤ cap c := cap_b c _
  have hd := axis_dvd a.1
  change _ ≡ _ [ZMOD ((P c x * axis a.1 * oldP a : ℕ):ℤ)]
  rw [mod_prod ((priv_small x hb hc).mul_left (Nat.Coprime.of_dvd_left hd (cop_small c hb hc))),
    mod_prod (Nat.Coprime.of_dvd_right hd (pc x))]
  refine ⟨⟨(res_eq (pp c x).pos).mp hz,?_⟩,?_⟩
  · have hst := (res_eq (bigpos c)).mp he
    exact (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd)
      ((restrict_lay (u:=XY c) (b:=Lcm c) hv).trans hst.symm)).trans (R.onAxis hs a.1 a.2).symm
  · exact (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr
      ((divides hb hc).trans (dvd_mul_left ..))) hv).trans h

lemma meetAt {x : Name c} {t : ℤ} (ht : R.admissible x (tint c t)) {a : Copy x}
    (h : R.hitAt a t) :
    ∃ v : ℤ, v ≡ t [ZMOD (Solid.base c:ℤ)] ∧
      res (pp c x).pos v = R.priv x (rigidJob a) ∧
      v ≡ R.S.θ (rigidJob a) [ZMOD (per (rigidJob a):ℤ)] := by
  obtain ⟨v,hv,hz⟩ := crt_two_int (Nat.mul_pos (bigpos c) (lpos c)) (pp c x).pos
    (pbase x).symm t (R.S.θ (rigidJob a))
  exact ⟨v,hv,(res_eq _).mpr hz,R.force ht h hv ((res_eq _).mpr hz)⟩

lemma no_clear {x : Name c} {t : ℤ} (ht : R.clear x t) {a : Copy x} (h : R.hitAt a t) : False := by
  obtain ⟨v,hv,_,hu⟩ := R.meetAt ⟨t,ht,rfl⟩ h
  exact ht ⟨v,rigidJob a,rfl,R.blockers ..,hv,hu⟩

lemma private_inj {x : Name c} {t : ℤ} (ht : R.admissible x (tint c t)) {a b : Copy x}
    (ha : R.hitAt a t) (hb : R.hitAt b t)
    (e : R.priv x (rigidJob a) = R.priv x (rigidJob b)) : a = b := by
  obtain ⟨v,hv,hz,hu⟩ := R.meetAt ht ha
  exact b_inj x (R.S.excl ((R.blockers ..).trans (R.blockers ..).symm) hu
    (R.force ht hb hv (hz.trans e)))
end PolyBridge.Free.Recovery

#print axioms PolyBridge.Free.Recovery.private_inj
