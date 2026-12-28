import UnaryPinwheelScheduling.PolyCapacity
noncomputable section
namespace PolyBridge.Free.Recovery
open UnaryPinwheel Win Solid
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {c : PrescribedCalendar} (R : Recovery c)

/-- Reindex via the fixed field, preserving duplicate periods. -/
def jobs (c : PrescribedCalendar) : (App c ⊕ (Σ x : Name c, BAt x)) ≃ Job c :=
  (Equiv.sumCongr (Equiv.refl (App c)) ((Equiv.sigmaFiberEquiv (name (c:=c))).trans
    (Equiv.subtypeEquivRight (fun _ => Option.isSome_iff_ne_none)))).trans
    (Equiv.sumCompl fun j => (daily c).fixed j = none)
lemma job_sum (g : Job c → ℕ) :
    ∑ j, g j = (∑ j : App c, g j.val) + ∑ x : Name c, ∑ b : BAt x, g b.val.val := by
  rw [← Equiv.sum_comp (jobs c) g,Fintype.sum_sum_type,Fintype.sum_sigma]
  rfl
lemma total_weight {N : ℕ} (hN : Total c N) :
    ∑ j : Job c, weight N j = Fintype.card (Name c) * N := by
  have h := congrArg (fun z : ℚ => z * N) (sat c)
  change (∑ j, (1:ℚ) / ((daily c).b j:ℚ)) * N = _ at h
  rw [Finset.sum_mul] at h
  have e (j : Job c) : (1:ℚ) / ((daily c).b j:ℚ) * N = weight N j := by
    have hn : ((daily c).b j:ℚ) ≠ 0 := by exact_mod_cast ((daily c).hb j).ne'
    have hd : ((daily c).b j:ℚ) * weight N j = N := by
      exact_mod_cast (Nat.mul_div_cancel' (hN j))
    rw [← hd]
    field_simp
  simp_rw [e] at h
  exact_mod_cast h

lemma total_gap {N : ℕ} (hN : Total c N) :
    ∑ j : App c, weight N j.val = ∑ x : Name c, gap N x := by
  apply Nat.add_right_cancel (m:=∑ x : Name c, fixedSum N x)
  have e := total_weight hN
  rw [job_sum] at e
  change (∑ j : App c, weight N j.val) + ∑ x : Name c, fixedSum N x = _ at e
  rw [e,←Finset.sum_add_distrib]
  simp [gap,Nat.sub_add_cancel (guide_bound hN _)]

def funds (f : Name c → Hue c) (N : ℕ) (r : Hue c) :=
  ∑ x : Name c, if f x = r then gap N x else 0

theorem balance {N : ℕ} (hN : Total c N) {f : Name c → Hue c} (hf : R.coloring f)
    (r : Hue c) : R.volume N r = funds f N r := by
  have h (v : Hue c) : R.volume N v ≤ funds f N v :=
    (R.volume_bound hN v 0).trans (Finset.sum_le_sum fun x _ => R.colored_bound hN hf v 0 x)
  have he : ∑ v : Hue c, R.volume N v = ∑ v : Hue c, funds f N v := by
    unfold volume funds
    rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=(Finset.univ : Finset (Name c)))]
    simp only [Fintype.sum_ite_eq]
    exact total_gap hN
  exact (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun v _ => h v)).mp he r (Finset.mem_univ _)

theorem exact_supply {N : ℕ} (hN : Total c N) {f : Name c → Hue c} (hf : R.coloring f)
    (x : Name c) (s : ℤ) : R.supply x (f x) N s = gap N x := by
  have h := R.colored_bound hN hf (f x) s
  have he : ∑ y, R.supply y (f x) N s = funds f N (f x) :=
    le_antisymm (Finset.sum_le_sum fun y _ => h y)
      ((R.balance hN hf _).symm.le.trans (R.volume_bound hN _ _))
  simpa using (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun y _ => h y)).mp he x
    (Finset.mem_univ _)

def paint (f : Name c → Hue c) (j : Job c) :=
  if h : (daily c).fixed j = none then R.tintApp ⟨j,h⟩ else f (((daily c).fixed j).get
    (Option.isSome_iff_ne_none.mpr h))
lemma paint_app (f : Name c → Hue c) (j : App c) : R.paint f j.val = R.tintApp j := by
  rw [paint,dite_eq_left j.2]
lemma paint_fixed (f : Name c → Hue c) (j : Job c) {x : Name c}
    (h : (daily c).fixed j = some x) : R.paint f j = f x := by
  unfold paint
  split
  · rename_i e; cases (e.symm.trans h)
  · exact congrArg f (Option.some.inj ((Option.some_get _).trans h))

theorem colored_weight {N : ℕ} (hN : Total c N) {f : Name c → Hue c} (hf : R.coloring f)
    (r : Hue c) :
    (∑ j : Job c, if R.paint f j = r then weight N j else 0) =
      ∑ x : Name c, if f x = r then N else 0 := by
  have hb (x : Name c) (b : BAt x) : R.paint f b.val.val = f x :=
    R.paint_fixed _ _ ((fixed b.val).trans (congrArg some b.2))
  rw [job_sum]
  simp_rw [paint_app,hb]
  rw [show (∑ j : App c, if R.tintApp j = r then weight N j.val else 0) = funds f N r
    from R.balance hN hf r, funds,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : f x = r
  · simp only [h,↓reduceIte]
    exact Nat.sub_add_cancel (guide_bound hN x)
  · simp [h]
end PolyBridge.Free.Recovery

#print axioms PolyBridge.Free.Recovery.colored_weight
#print axioms PolyBridge.Free.Recovery.exact_supply
