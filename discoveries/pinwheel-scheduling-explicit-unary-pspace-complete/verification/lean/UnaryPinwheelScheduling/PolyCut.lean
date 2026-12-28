import UnaryPinwheelScheduling.PolyBalance
noncomputable section
namespace PolyBridge.Free.Recovery
open UnaryPinwheel Win Solid
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {c : PrescribedCalendar} (R : Recovery c)

variable {D : LinkSpec}

/-- Clear denominators with exactly one factor of the private prime. -/
lemma bundle_weight (B : (daily c).Bundle D) (u : Job c → Hue c) (r : Hue c)
    (he : ∀ N, Total c N → D.q ∣ N →
      D.q ∣ ∑ j, if u j = r then weight N j else 0) :
    D.q ∣ ∑ b : D.BlockerIdx, if u (B.job b) = r then 1 else 0 := by
  let E := Finset.univ.filter fun j => j ∉ Set.range B.job
  let L := ∏ j ∈ E, (daily c).b j
  let N := D.m * D.q * L
  have hd : D.q ∣ N := (dvd_mul_left ..).trans (dvd_mul_right ..)
  have hc (A : Finset (Job c)) (hA : A ⊆ E) : D.q.Coprime (∏ j ∈ A, (daily c).b j) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert j a hj ih =>
      rw [Finset.prod_insert hj]
      exact (B.fresh j (Finset.mem_filter.mp (hA (Finset.mem_insert_self ..))).2).mul_right
        (ih ((Finset.subset_insert ..).trans hA))
  have ht : Total c N := by
    intro j
    by_cases h : j ∈ Set.range B.job
    · obtain ⟨b,rfl⟩ := h
      rw [B.period]
      exact dvd_mul_right ..
    · exact (Finset.dvd_prod_of_mem (daily c).b
        (show j ∈ E from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).trans (dvd_mul_left ..)
  let g := fun j => if u j = r then weight N j else 0
  have hout : D.q ∣ ∑ j ∈ E, g j := by
    apply Finset.dvd_sum
    intro j hj
    unfold g
    split
    · apply (B.fresh j (Finset.mem_filter.mp hj).2).dvd_of_dvd_mul_left
      unfold weight
      rw [Nat.mul_div_cancel' (ht j)]
      exact hd
    · exact dvd_zero _
  have hi : D.q ∣ ∑ j ∈ Finset.univ.image B.job, g j := by
    have h := he N ht hd
    change D.q ∣ ∑ j, g j at h
    rw [←Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ Set.range B.job) g] at h
    have e : Finset.univ.image B.job = Finset.univ.filter fun j => j ∈ Set.range B.job := by
      ext j; simp [Set.mem_range]
    rw [e]
    exact (Nat.dvd_add_iff_left hout).mpr h
  rw [Finset.sum_image B.inj.injOn] at hi
  apply (hc E (Finset.Subset.refl E)).dvd_of_dvd_mul_left
  rw [Finset.mul_sum]
  refine hi.trans (dvd_of_eq (Finset.sum_congr rfl ?_))
  intro b _
  have e : weight N (B.job b) = L := by
    rw [weight,B.period]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos D.hm D.hq_prime.pos)
  simp [g,e,mul_ite,L]

lemma endpoints (v : Fin D.k → Hue c)
    (hd : ∀ r, D.q ∣ ∑ b : D.BlockerIdx, if v b.1 = r then 1 else 0)
    (i j : Fin D.k) : v i = v j := by
  by_contra hn
  let S := Finset.univ.filter fun e => v e = v i
  have hp : S ≠ Finset.univ := by
    intro he
    have h : j ∈ S := he.symm ▸ Finset.mem_univ _
    exact hn (Finset.mem_filter.mp h).2.symm
  have h := hd (v i)
  rw [Fintype.sum_sigma] at h
  have he : (∑ e, ∑ _a : Fin (D.blockerCount e), if v e = v i then 1 else 0) =
      ∑ e ∈ S, D.blockerCount e := by
    unfold S
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ => by by_cases hh : v e = v i <;> simp [hh]
  have hv : D.q ∣ ∑ e ∈ S, D.blockerCount e := h.trans (dvd_of_eq he)
  apply proper_subsum_not_dvd_prime (desig:=D.desig) D.hq_prime D.hk D.hk_lt_q S
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩ hp
  have h' := Int.natCast_dvd_natCast.mpr hv
  simpa only [Nat.cast_sum,LinkSpec.blockerCount,apply_ite (Nat.cast : ℕ → ℤ)] using h'

lemma bundle_constant {f : Name c → Hue c} (hf : R.coloring f) (B : (daily c).Bundle D)
    (i j : Fin D.k) : f (B.name i) = f (B.name j) := by
  apply endpoints (D:=D) (fun e => f (B.name e)) _ i j
  intro r
  have h := bundle_weight B (R.paint f) r (by
    intro N hN hd
    rw [R.colored_weight hN hf]
    exact Finset.dvd_sum fun x _ => by split <;> first | exact hd | exact dvd_zero _)
  have he (b : D.BlockerIdx) : R.paint f (B.job b) = f (B.name b.1) :=
    R.paint_fixed _ _ (B.on b)
  simp_rw [he] at h
  exact h

lemma incident (x : Name c) : ∃ i e, win c i e = x := by
  have h := x.isLt
  unfold W at h
  by_cases hx : x.val ≤ n c
  · exact ⟨⟨0,by unfold K;omega⟩,⟨x.val,by unfold K;omega⟩,Fin.ext (zero_add _)⟩
  · exact ⟨⟨n c,by unfold K;omega⟩,⟨x.val-n c,by unfold K;omega⟩,Fin.ext (by simp [win];omega)⟩

theorem constant {f : Name c → Hue c} (hf : R.coloring f) (x : Name c) : f x = f (mid c) := by
  obtain ⟨i,e,rfl⟩ := incident x
  obtain ⟨d,hd⟩ := win_mid c i
  rw [← hd]
  exact R.bundle_constant hf (bundle c (i,⟨0,tp c⟩)) e d
end PolyBridge.Free.Recovery

#print axioms PolyBridge.Free.Recovery.constant
