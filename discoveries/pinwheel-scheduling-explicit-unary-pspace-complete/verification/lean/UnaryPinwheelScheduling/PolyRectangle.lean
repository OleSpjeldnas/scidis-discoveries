import UnaryPinwheelScheduling.PolyConsequence
noncomputable section
namespace PolyBridge.Free.Recovery
open UnaryPinwheel Win Solid
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {c : PrescribedCalendar} (R : Recovery c)

abbrev Hue (c : PrescribedCalendar) := Fin (XY c)
def tint (c : PrescribedCalendar) := res (bigpos c)
def clear (x : Name c) (t : ℤ) := ¬ R.S.denied R.f t x
def priv (x : Name c) (j : Hard c) := res (pp c x).pos (R.S.θ j)
def east (j : Hard c) := res (xp c).pos (R.S.θ j)
def north (j : Hard c) := res (yp c).pos (R.S.θ j)
def block {x : Name c} (z : Z c x) (b : BAt x) : Hard c :=
  ⟨x,z,.inr (.inl b)⟩
lemma b_inj (x : Name c) : Function.Injective (fun a : Z c x × BAt x => block a.1 a.2) := by
  rintro ⟨z,b⟩ ⟨w,d⟩ h
  have u := eq_of_heq (Sigma.mk.inj h).2
  have e : z = w := (Sigma.mk.inj u).1
  subst w
  exact Prod.ext rfl (Sum.inl.inj (Sum.inr.inj (eq_of_heq (Sigma.mk.inj u).2)))
lemma axcol (x : Name c) (i) : R.S.column (ax x i) = R.f x := R.anchors ..
lemma aycol (x : Name c) (i) : R.S.column (ay x i) = R.f x := R.anchors ..
lemma avoid {x : Name c} {t : ℤ} (ht : R.clear x t) {j : Hard c} {a : ℕ}
    (hj : j.1 = x) (hc : R.S.column j = R.f x) (he : per j = a * P c x)
    (ha : a ∣ XY c) (hp : 0 < a) : res hp (R.S.θ j) ≠ res hp t := by
  intro h
  obtain ⟨u,hu,hv⟩ := crt_two_int (Nat.mul_pos (bigpos c) (lpos c)) (pp c x).pos
    (pbase x).symm t (R.S.θ j)
  apply ht
  refine ⟨u,j,hj,hc,hu,?_⟩
  rw [he,mod_prod (Nat.Coprime.of_dvd_left ha (pc x).symm)]
  exact ⟨(Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (ha.trans (dvd_mul_right ..))) hu).trans
    ((res_eq hp).mp h.symm),hv⟩

lemma avoidX {x : Name c} {t : ℤ} (ht : R.clear x t) (i) :
    R.east (ax x i) ≠ res (xp c).pos t :=
  R.avoid ht rfl (R.axcol ..) (px ..) (dvd_mul_right ..) _
lemma avoidY {x : Name c} {t : ℤ} (ht : R.clear x t) (i) :
    R.north (ay x i) ≠ res (yp c).pos t :=
  R.avoid ht rfl (R.aycol ..) (py ..) (dvd_mul_left ..) _

lemma opp {x : Name c} {i j : Hard c} {a b : ℕ}
    (hc : R.S.column i = R.S.column j) (hi : per i = P c x * a)
    (hj : per j = P c x * b) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hne : i ≠ j) : R.priv x i ≠ R.priv x j := by
  intro e
  obtain ⟨v,h,g⟩ := scaledCRT (pp c x).pos ha hb hab ((res_eq _).mp e)
  rw [←hi] at h
  rw [←hj] at g
  exact hne (R.S.excl hc h g)

lemma axay (x : Name c) (i j) : R.priv x (ax x i) ≠ R.priv x (ay x j) := by
  apply R.opp ((R.axcol ..).trans (R.aycol ..).symm) ((px ..).trans (mul_comm ..))
    ((py ..).trans (mul_comm ..)) (xp c).pos (yp c).pos (xpyp c)
  intro e
  exact plus_ne (pp c x).pos _ (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e.symm).2)).1

def root (x : Name c) := R.priv x (ax x ⟨0,by have := (xp c).two_le;omega⟩)
lemma noRoot (x : Name c) (j : IY x) : R.priv x (ay x j) ≠ R.root x :=
  (R.axay x _ j).symm

lemma yCover {x : Name c} {t : ℤ} (ht : R.clear x t)
    {y : Fin (Y c)} {z : Z c x} (hy : y ≠ res (yp c).pos t) (hz : z ≠ R.root x) :
    ∃ i, R.north (ay x i) = y ∧ R.priv x (ay x i) = z := by
  let T := {u : Fin (Y c) // ¬u = res (yp c).pos t} × {u : Z c x // ¬u = R.root x}
  let g : IY x → T := fun i =>
    (⟨_,R.avoidY ht i⟩,⟨_,R.noRoot x i⟩)
  have hi : Function.Injective g := by
    intro i j he
    apply ya_inj x
    apply R.S.excl ((R.aycol ..).trans (R.aycol ..).symm) (Int.ModEq.refl _)
    rw [py,mod_prod (cop_lt (pp c x) (yp c).pos (yp_lt c x)).symm]
    exact ⟨(res_eq (yp c).pos).mp (congrArg (fun p : T => p.1.val) he),
      (res_eq (pp c x).pos).mp (congrArg (fun p : T => p.2.val) he)⟩
  have hc : Fintype.card (IY x) = Fintype.card T := by
    simp only [T,IY,Z,Fintype.card_prod,Fintype.card_subtype_compl,Fintype.card_fin,
      Fintype.card_subtype_eq]
  obtain ⟨i,e⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨hi,hc⟩).2 (⟨y,hy⟩,⟨z,hz⟩)
  exact ⟨i,congrArg (fun p : T => p.1.val) e,congrArg (fun p : T => p.2.val) e⟩

lemma anyY {x : Name c} {t : ℤ} (ht : R.clear x t) {z : Z c x} (hz : z ≠ R.root x) :
    ∃ i, R.priv x (ay x i) = z := by
  let j : IY x := (⟨0,by have := (yp c).two_le;omega⟩,⟨0,by have := (pp c x).two_le;omega⟩)
  obtain ⟨i,_,h⟩ := R.yCover ht (R.avoidY ht j) hz
  exact ⟨i,h⟩
lemma axRoot {x : Name c} {t : ℤ} (ht : R.clear x t) (i) :
    R.priv x (ax x i) = R.root x := by
  by_contra hn
  obtain ⟨j,hj⟩ := R.anyY ht hn
  exact R.axay x i j hj.symm

lemma xCover {x : Name c} {t : ℤ} (ht : R.clear x t)
    {u : Fin (X c)} (hu : u ≠ res (xp c).pos t) : ∃ i, R.east (ax x i) = u := by
  let T := {r : Fin (X c) // ¬r = res (xp c).pos t}
  let g : Fin (X c-1) → T := fun i => ⟨_,R.avoidX ht i⟩
  have hi : Function.Injective g := by
    intro i j he
    have h : ax x i = ax x j := by
      apply R.S.excl ((R.axcol ..).trans (R.axcol ..).symm) (Int.ModEq.refl _)
      rw [px,mod_prod (cop_lt (pp c x) (xp c).pos ((xy c).trans (yp_lt c x))).symm]
      exact ⟨(res_eq (xp c).pos).mp (congrArg Subtype.val he),
        (res_eq _).mp ((R.axRoot ht i).trans (R.axRoot ht j).symm)⟩
    exact Sum.inl.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)
  have hc : Fintype.card (Fin (X c-1)) = Fintype.card T := by
    simp only [T,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_subtype_eq]
  obtain ⟨i,e⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨hi,hc⟩).2 ⟨u,hu⟩
  exact ⟨i,congrArg Subtype.val e⟩

theorem oneHue {x : Name c} {t s : ℤ} (ht : R.clear x t) (hs : R.clear x s) :
    tint c t = tint c s := by
  rw [tint,res_eq,XY,mod_prod (xpyp c),←res_eq (xp c).pos,←res_eq (yp c).pos]
  constructor
  · by_contra hn
    obtain ⟨i,h⟩ := R.xCover hs hn
    exact R.avoidX ht i h
  · by_contra hn
    obtain ⟨i,h,_⟩ := R.yCover hs hn (R.noRoot x
      (⟨0,by have := (yp c).two_le;omega⟩,⟨0,by have := (pp c x).two_le;omega⟩))
    exact R.avoidY ht i h
end PolyBridge.Free.Recovery

#print axioms PolyBridge.Free.Recovery.oneHue
