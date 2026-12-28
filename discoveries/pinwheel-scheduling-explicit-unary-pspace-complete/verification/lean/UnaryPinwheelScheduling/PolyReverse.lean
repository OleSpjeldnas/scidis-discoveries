import UnaryPinwheelScheduling.PolyCommon
noncomputable section
namespace PolyBridge.Free.Recovery
open UnaryPinwheel Win Solid
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {c : PrescribedCalendar} (R : Recovery c)

def moment (k : ℤ) := (R.hue.val:ℤ) + XY c * k
lemma moment_tint (k : ℤ) : tint c (R.moment k) = R.hue := by
  refine Eq.trans ((res_eq (bigpos c)).mpr ?_) (res_fin _ R.hue)
  rw [moment,Int.ModEq];simp

def compress (u : ℤ) := logical c (u - R.hue.val)
lemma expand_phase (j : Job c) {k u : ℤ}
    (h : k ≡ R.compress u [ZMOD ((daily c).b j:ℤ)]) :
    R.moment k ≡ u [ZMOD ((daily c).b j:ℤ)] := by
  have g := ((logical_mod c ((daily c).hb j) (cap_b c j) (u - R.hue.val) k).mpr h.symm).symm
  simpa only [moment,add_sub_cancel] using g.add_left (R.hue.val:ℤ)

lemma expand_app (j : App c) {k : ℤ}
    (h : k ≡ R.compress (R.S.phase (.inl j)) [ZMOD ((daily c).b j.val:ℤ)]) :
    R.S.apps (R.moment k) j := by
  rw [apps,span,mod_prod (cop_small c ((daily c).hb _) (cap_b c _))]
  exact ⟨(res_eq (bigpos c)).mp ((R.moment_tint k).trans (R.common_app j).symm),R.expand_phase _ h⟩

def principal {x : Name c} (b : BAt x) : Copy x := (first (pp c x).pos,b)
lemma principal_inj {x : Name c} (b d : BAt x) {t : ℤ} (ht : tint c t = R.hue)
    (hb : R.hitAt (principal b) t) (hd : R.hitAt (principal d) t) : b = d := by
  obtain ⟨s,hs,_⟩ := R.all_admissible x
  have he (v : BAt x) : R.priv x (rigidJob (principal v)) = R.root x :=
    (R.root_iff hs _ v).mpr rfl
  exact congrArg Prod.snd (R.private_inj (by rw [ht];exact R.all_admissible x) hb hd
    ((he b).trans (he d).symm))

abbrev Roles (c : PrescribedCalendar) := App c ⊕ (Σ x : Name c, BAt x)
def restoredPhase : Roles c → ℤ
  | .inl j => R.compress (R.S.phase (.inl j))
  | .inr ⟨_,b⟩ => R.compress (R.S.θ (rigidJob (principal b)))
def restoredPlace : Roles c → ℤ → Name c
  | .inl j,k => R.f.symm (R.S.app j (R.moment k))
  | .inr ⟨x,_⟩,_ => x
def orderAt (x : Name c) := (R.f x).val
lemma restoredInj (k : ℤ) (a b : Roles c)
    (ha : k ≡ R.restoredPhase a [ZMOD ((daily c).b (jobs c a):ℤ)])
    (hb : k ≡ R.restoredPhase b [ZMOD ((daily c).b (jobs c b):ℤ)])
    (he : R.restoredPlace a k = R.restoredPlace b k) : a = b := by
  rcases a with i|⟨x,i⟩ <;> rcases b with j|⟨y,j⟩
  · exact Sum.inl.inj (R.S.inj _ (.inl i) (.inl j) (R.expand_app i ha) (R.expand_app j hb)
      (R.f.symm.injective he)) |> congrArg Sum.inl
  · exact (R.cannot_place (R.expand_app i ha) (a:=principal j)
      (R.expand_phase j.val.val hb) (R.f.symm_apply_eq.mp he)).elim
  · exact (R.cannot_place (R.expand_app j hb) (a:=principal i)
      (R.expand_phase i.val.val ha) (R.f.symm_apply_eq.mp he.symm)).elim
  · change x = y at he
    subst y
    rw [R.principal_inj i j (R.moment_tint k) (R.expand_phase i.val.val ha)
      (R.expand_phase j.val.val hb)]

def recoveredRun : (daily c).Run R.orderAt where
  ph j := R.restoredPhase ((jobs c).symm j)
  atC j := R.restoredPlace ((jobs c).symm j)
  fixed := by
    intro j x h k
    obtain ⟨a,rfl⟩ := (jobs c).surjective j
    rw [Equiv.symm_apply_apply]
    rcases a with j|⟨y,b⟩
    · cases (j.2.symm.trans h)
    · exact Option.some.inj (((fixed b.val).trans (congrArg some b.2)).symm.trans h)
  asc := by
    intro j k h
    obtain ⟨a,rfl⟩ := (jobs c).surjective j
    rw [Equiv.symm_apply_apply] at h ⊢
    rcases a with j|⟨y,b⟩
    · have g := R.S.asc j _ (R.expand_app j h)
      have e : R.moment k + (span (.inl j):ℤ) = R.moment (k + (daily c).b j.val) := by
        simp only [span,moment,Nat.cast_mul];ring
      rw [e] at g
      simp only [orderAt,restoredPlace,Equiv.apply_symm_apply]
      exact g
    · exact Nat.le_add_right ..
  inj := by
    intro k i j hi hj he
    obtain ⟨a,rfl⟩ := (jobs c).surjective i
    obtain ⟨b,rfl⟩ := (jobs c).surjective j
    simp only [Equiv.symm_apply_apply] at hi hj he
    exact congrArg _ (R.restoredInj k a b hi hj he)

include R in
theorem feasible : Feasible c :=
  ⟨R.orderAt,⟨fun _ _ h => R.f.injective (Fin.ext h),fun x => (R.f x).isLt⟩,⟨R.recoveredRun⟩⟩
end PolyBridge.Free.Recovery

namespace PolyBridge.Free
open UnaryPinwheel Win
theorem order_iff_word (c : PrescribedCalendar) : Feasible c ↔ PW (word c) := by
  refine ⟨order_emit,fun h => ?_⟩
  obtain ⟨R⟩ := necessary h
  exact R.feasible

theorem cycle_iff_word {r s : ℕ} (R : CNFRelation r s) :
    HasBoolCycle R ↔ PW (word (calendarOfCNF R)) :=
  (boolCycle_iff_freeOrder R).trans (order_iff_word _)
end PolyBridge.Free
#print axioms PolyBridge.Free.Recovery.feasible
#print axioms PolyBridge.Free.cycle_iff_word
