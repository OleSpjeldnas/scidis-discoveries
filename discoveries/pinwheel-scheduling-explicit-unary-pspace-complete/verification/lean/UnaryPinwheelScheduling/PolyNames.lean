import UnaryPinwheelScheduling.PolyMixed
noncomputable section
namespace PolyBridge.Free.Solid
open UnaryPinwheel Win
open scoped Classical
set_option maxHeartbeats 900000
variable {c : PrescribedCalendar} (S : Solid c)

def owns (f : Name c ≃ Name c) :=
  ∀ x, (∃ r, S.A x (f x) r) ∧ (∃ s, S.B x (f x) s)
lemma opposite {f : Name c ≃ Name c} (h : S.owns f) {x : Name c} (z : Z c x)
    (y : Name c) : ∃ j : Hard c, j.1 = y ∧ S.column j = f y ∧ per j = other z * P c y := by
  unfold other;split
  · obtain ⟨_,i,hi,_⟩ := (h y).2
    exact ⟨ay y i,rfl,hi,py y i⟩
  · obtain ⟨_,i,hi,_⟩ := (h y).1
    exact ⟨ax y i,rfl,hi,px y i⟩

lemma family {f : Name c ≃ Name c} (h : S.owns f) {x : Name c} (z : Z c x)
    (l : Line z) (hd : (per ⟨x,z,l⟩ ∣ P c x * axis z) ∨
        ∃ m, 0 < m ∧ m ≤ cap c ∧ per ⟨x,z,l⟩ = P c x * axis z * m) :
    S.column ⟨x,z,l⟩ = f x := by
  obtain ⟨y,hy⟩ := f.surjective (S.column ⟨x,z,l⟩)
  suffices y = x by exact hy.symm.trans (congrArg f this)
  by_contra hn
  obtain ⟨j,hj,hcol,hper⟩ := S.opposite h z y
  have ho : other z ∣ XY c := by rw [←axes z];exact dvd_mul_left ..
  have hc : (P c x * axis z).Coprime (other z * P c y) :=
    ((Nat.Coprime.of_dvd_right ho (pc x)).mul_right (ppair (Ne.symm hn))).mul_left
      ((ac z).mul_right (Nat.Coprime.of_dvd_left (axis_dvd z) (pc y).symm))
  have he : (⟨x,z,l⟩ : Hard c) = j := by
    apply S.meet (hy.symm.trans hcol.symm)
    rw [hper]
    rcases hd with hd|⟨m,hp,hm,hd⟩
    · exact Nat.Coprime.of_dvd_left hd hc
    rw [hd]
    exact hc.mul_left (((Nat.Coprime.of_dvd_left ho (cop_small c hp hm)).symm).mul_right
      (priv_small y hp hm).symm)
  exact hn (hj.symm.trans (congrArg Sigma.fst he.symm))

theorem restored : ∃ f : Name c ≃ Name c, S.owns f ∧
    (∀ x (z : Z c x) (i : Fin (axis z-1)), S.column ⟨x,z,.inl i⟩ = f x) ∧
    (∀ x (z : Z c x) (j : BAt x), S.column ⟨x,z,.inr (.inl j)⟩ = f x) := by
  obtain ⟨f,h⟩ := S.mixed
  exact ⟨f,h,fun x z i => S.family h z (.inl i) (.inl dvd_rfl),
    fun x z j => S.family h z (.inr (.inl j))
      (.inr ⟨_,(daily c).hb j.val.val,cap_b c _,rfl⟩)⟩

end PolyBridge.Free.Solid
#print axioms PolyBridge.Free.Solid.restored
