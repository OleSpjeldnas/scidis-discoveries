import UnaryPinwheelScheduling.PolyConfined
noncomputable section
namespace PolyBridge.Free.Recovery
open UnaryPinwheel Win Solid
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {c : PrescribedCalendar} (R : Recovery c)

def mark (p : Prop) : ℕ := if p then 1 else 0
lemma marked {p : Prop} (h : p) : mark p = 1 := ite_eq_left h
lemma unmarked {p : Prop} (h : ¬p) : mark p = 0 := ite_eq_right h
lemma sum_mark {α : Type} [Fintype α] (p : α → Prop) [Fintype {i // p i}] :
    ∑ i, mark (p i) = Fintype.card {i // p i} := by
  rw [Fintype.card_subtype, Finset.card_filter];rfl

lemma occurrences {b N : ℕ} (hb : 0 < b) (hd : b ∣ N) (s u : ℤ) :
    ∑ i ∈ Finset.range N, mark (s + (i:ℤ) ≡ u [ZMOD (b:ℤ)]) = N / b := by
  let D := fun v : ℤ => v ≡ u [ZMOD (b:ℤ)]
  have one (t : ℤ) : countPred D t b = 1 := by
    rw [countPred_eq_one_iff]
    let j := res hb (u - t)
    have hx {i : ℕ} (hi : i < b) : D (t + i) ↔ (⟨i,hi⟩ : Fin b) = j := by
      have he : (⟨i,hi⟩ : Fin b) = res hb i := (res_fin hb ⟨i,hi⟩).symm
      rw [he,show j = res hb (u-t) from rfl,res_eq]
      unfold D
      rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
      ring_nf
    refine ⟨j.val,⟨j.isLt,(hx j.isLt).2 rfl⟩,?_⟩
    exact fun i h => congrArg Fin.val ((hx h.1).mp h.2)
  trans countPred D s N
  · unfold countPred mark
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : s + ↑i ≡ u [ZMOD ↑b] <;> simp [D,h]
  obtain ⟨m,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hb,mul_comm b,countPred_mul]
  simp [one]

def sample (r : Hue c) (k : ℤ) := (crt_two_int (bigpos c) (lpos c) (lc c) r.val k).choose
lemma sample_hue (r : Hue c) (k : ℤ) : tint c (sample r k) = r :=
  ((res_eq (bigpos c)).mpr (crt_two_int (bigpos c) (lpos c) (lc c) r.val k).choose_spec.1).trans
    (res_fin ..)
lemma sample_mod (r : Hue c) (k : ℤ) (j : Job c) :
    sample r k ≡ k [ZMOD ((daily c).b j:ℤ)] :=
  Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (divides ((daily c).hb _) (cap_b c j)))
    (crt_two_int (bigpos c) (lpos c) (lc c) r.val k).choose_spec.2

def Total (c : PrescribedCalendar) (N : ℕ) := ∀ j, (daily c).b j ∣ N
lemma total_lcm (c : PrescribedCalendar) : Total c (Lcm c) :=
  fun j => divides ((daily c).hb _) (cap_b c j)
def weight (N : ℕ) (j : Job c) := N / (daily c).b j
def fixedSum (N : ℕ) (x : Name c) := ∑ b : BAt x, weight N b.val.val
def tintApp (j : App c) := tint c (R.S.phase (.inl j))
def demand (r : Hue c) (k : ℤ) := ∑ j : App c, mark (R.S.apps (sample r k) j)
def volume (N : ℕ) (r : Hue c) :=
  ∑ j : App c, if R.tintApp j = r then weight N j.val else 0
lemma sample_app (r : Hue c) (k : ℤ) (j : App c) :
    R.S.apps (sample r k) j ↔ R.tintApp j = r ∧
      k ≡ R.S.phase (.inl j) [ZMOD ((daily c).b j.val:ℤ)] := by
  rw [apps,span,mod_prod (cop_small c ((daily c).hb _) (cap_b c _)),←res_eq (bigpos c)]
  have h := sample_mod r k j.val
  exact and_congr ⟨fun g => g.symm.trans (sample_hue ..),
    fun g => (sample_hue ..).trans g.symm⟩ ⟨fun g => h.symm.trans g,fun g => h.trans g⟩

lemma demand_sum {N : ℕ} (hN : Total c N) (r : Hue c) (s : ℤ) :
    ∑ i ∈ Finset.range N, R.demand r (s+i) = R.volume N r := by
  unfold demand volume
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R.tintApp j = r
  · rw [ite_eq_left h]
    simp_rw [R.sample_app,h,true_and]
    exact occurrences ((daily c).hb _) (hN j.val) _ _
  · simp [sample_app,h,mark]

def quantity (x : Name c) (k : ℤ) :=
  ∑ a : Copy x, mark (k ≡ R.S.θ (rigidJob a) [ZMOD (oldP a:ℤ)])
lemma hit_sample (r : Hue c) (k : ℤ) {x : Name c} (a : Copy x) :
    R.hitAt a (sample r k) ↔ k ≡ R.S.θ (rigidJob a) [ZMOD (oldP a:ℤ)] :=
  let h := sample_mod r k a.2.val.val
  ⟨fun g => h.symm.trans g,fun g => h.trans g⟩
lemma quantity_sum {N : ℕ} (hN : Total c N) (x : Name c) (s : ℤ) :
    ∑ i ∈ Finset.range N, R.quantity x (s+i) = P c x * fixedSum N x := by
  unfold quantity
  rw [Finset.sum_comm]
  have e (a : Copy x) : ∑ i ∈ Finset.range N,
      mark (s + (i:ℤ) ≡ R.S.θ (rigidJob a) [ZMOD (oldP a:ℤ)]) = weight N a.2.val.val :=
    occurrences ((daily c).hb _) (hN _) _ _
  simp_rw [e]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Z,Fintype.card_fin,smul_eq_mul]
  rfl

lemma guide_bound {N : ℕ} (hN : Total c N) (x : Name c) : fixedSum N x ≤ N := by
  let V := fun (i : ℕ) (b : BAt x) => (guide c).Due (0+i) b.val.val
  have one (i : ℕ) : ∑ b : BAt x, mark (V i b) ≤ 1 := by
    rw [sum_mark]
    apply Fintype.card_le_one_iff.mpr
    intro b d
    exact Subtype.ext (Subtype.ext (blocked_uniq b.2 d.2 (b.val.2.trans d.val.2.symm)))
  have h := Finset.sum_le_sum (s:=Finset.range N) (fun i _ => one i)
  rw [Finset.sum_comm] at h
  have he (b : BAt x) : ∑ i ∈ Finset.range N, mark (V i b) = weight N b.val.val :=
    occurrences ((daily c).hb _) (hN _) 0 _
  simpa only [fixedSum,he,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] using h
end PolyBridge.Free.Recovery

#print axioms PolyBridge.Free.Recovery.quantity_sum
