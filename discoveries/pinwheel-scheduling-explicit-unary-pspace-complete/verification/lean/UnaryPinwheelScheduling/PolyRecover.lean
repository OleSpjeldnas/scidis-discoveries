import UnaryPinwheelScheduling.PolyTestParity
import Mathlib.Data.Fintype.Pi

noncomputable section
open UnaryPinwheel
namespace PolyBridge.Cal
open scoped Classical
set_option maxHeartbeats 800000
variable {c : PrescribedCalendar}

def first (c : PrescribedCalendar) : I c := ⟨0,mp c⟩
def cyc (i : I c) : I c := ⟨(i.val+1)%c.M,Nat.mod_lt _ (mp c)⟩
def day (s : ℤ) (t : ℤ) := s + 2*t

lemma idx_nat (c : PrescribedCalendar) (n : ℕ) :
    idx c n = ⟨n % c.M,Nat.mod_lt _ (mp c)⟩ := by
  apply Fin.ext
  rw [← Int.ofNat_inj]; simp only [idx,res_cast]; exact_mod_cast rfl

lemma idx_step (i : I c) : idx c ((i.val : ℤ)+1) = cyc i := by
  rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add]
  exact idx_nat ..

lemma day_step (s t : ℤ) : day s (t+1) = day s t + 2 := by unfold day; ring
lemma day_par (s t : ℤ) : par (day s t) = par s := by
  rw [par_eq,day,Int.ModEq]; exact Int.add_mul_emod_self_left ..

lemma day_idx (s u v : ℤ) : idx c (day s u) = idx c (day s v) ↔ idx c u = idx c v := by
  simp only [idx_eq,day,Int.modEq_iff_dvd,add_sub_add_left_eq_sub,← mul_sub]
  constructor
  · intro h
    rw [Int.natCast_dvd,Int.natAbs_mul] at h
    exact Int.natCast_dvd.mpr ((mc c).symm.dvd_of_dvd_mul_left h)
  · exact fun h => dvd_mul_of_dvd_right h _

def drift (c : PrescribedCalendar) (s : ℤ) : I c ≃ I c :=
  Canon.invert (fun i => idx c (day s i.val))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j h
      exact (idx_fin i).symm.trans (((day_idx ..).mp h).trans (idx_fin j)),rfl⟩)

lemma drift_apply (s t : ℤ) : drift c s (idx c t) = idx c (day s t) :=
  (day_idx ..).mpr (idx_fin _)

lemma row_bounds (i : I c) (a : A c) : loc c (row c i a) ≤ timer c i := by
  cases a with
  | none => exact le_rfl
  | some j =>
    change (number c i j).val ≤ timer c i
    have := c.hrow_lt i _ (number c i j).2
    unfold timer D; omega

lemma jump {i j : I c} (a b : A c)
    (h : loc c (row c j none) ≤ loc c (row c i b) + asc c a) :
    b = none ∧ j.val ≤ i.val + 1 ∧ (i.val < j.val → a = none) := by
  change timer c j ≤ _ at h
  have hd : asc c a ≤ D c := by cases a <;> simp [asc,D]
  have hp : 0 < D c := by unfold D; omega
  have hl := row_bounds i b
  have ht : timer c j ≤ timer c i + D c := by omega
  refine ⟨?_,?_,?_⟩
  · cases b with
    | none => rfl
    | some k =>
      change timer c j ≤ (number c i k).val + asc c a at h
      have := c.hrow_lt i _ (number c i k).2
      unfold timer D at h; unfold D at hd; omega
  · by_contra! hu
    have := Nat.mul_lt_mul_of_pos_right hu hp
    rw [Nat.succ_mul] at this
    unfold timer at ht; omega
  · intro hu
    have := Nat.mul_le_mul_right (D c) hu
    rw [Nat.succ_mul] at this
    cases a with
    | none => rfl
    | some k =>
      have hn : asc c (some k) < D c := by simp [asc,D]
      unfold timer at h hl; omega

variable (S : Sol c)
def labels (s : ℤ) := (drift c s).trans (Equiv.ofBijective (project S) (proj_bij S)).symm
lemma proj_labels (s t : ℤ) : project S (labels S s (idx c t)) = idx c (day s t) :=
  ((Equiv.ofBijective (project S) (proj_bij S)).apply_symm_apply _).trans (drift_apply s t)

def move (s : ℤ) (t : ℕ) (a : A c) := S.put (app (.inl a)) (day s t)
variable {s : ℤ} (hs : par s ≠ test S)
include hs
lemma comp_due (t : ℕ) (a : A c) :
    par (day s t) = par (S.phase (app (.inl a))) :=
  (day_par ..).trans (par_uniq hs (compute_phase S a))

lemma move_row (t : ℕ) (a : A c) :
    ∃ b, move S s t a = row c (labels S s (idx c t)) b :=
  comp_row S _ (proj_labels S s t).symm _ (comp_due S hs t a) (fun e => hs ((day_par ..).symm.trans e))

lemma move_inj (t : ℕ) : Function.Injective (move S s t) := by
  intro a b he
  exact Sum.inl.inj (Sum.inl.inj (S.distinct _ _ _ (par_eq.mp (comp_due S hs t a))
    (par_eq.mp (comp_due S hs t b)) he))

lemma reaches (t : ℕ) : ∃ a, move S s t a = tick c (labels S s (idx c t)) := by
  choose f hf using move_row S hs t
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun a b he => move_inj S hs t (by rw [hf,hf,he]),rfl⟩
  obtain ⟨a,ha⟩ := bij.2 none
  exact ⟨a,(hf a).trans (congrArg (row c _) ha)⟩

lemma move_bound (t : ℕ) (a : A c) :
    loc c (move S s (t+1) a) ≤ loc c (move S s t a) + asc c a := by
  unfold move
  rw [Nat.cast_add,Nat.cast_one,day_step]
  exact S.ascent _ _ (par_eq.mp (comp_due S hs t a))

lemma adjacent (t : ℕ) :
    ∃ a, move S s t a = tick c (labels S s (idx c t)) ∧
      move S s (t+1) a = tick c (labels S s (idx c (t+1 : ℕ))) ∧
      (labels S s (idx c (t+1 : ℕ))).val ≤ (labels S s (idx c t)).val + 1 ∧
      ((labels S s (idx c t)).val < (labels S s (idx c (t+1 : ℕ))).val → a = none) := by
  obtain ⟨a,ha⟩ := reaches S hs (t+1)
  obtain ⟨b,hb'⟩ := move_row S hs t a
  have hm := move_bound S hs t a
  rw [ha,hb'] at hm
  obtain ⟨rfl,hj⟩ := jump (j:=labels S s (idx c (t+1 : ℕ))) a b hm
  exact ⟨a,hb',ha,hj⟩

variable (h0 : idx c s = project S (first c))
include h0
lemma labels_id (i : I c) : labels S s i = i := by
  have h : labels S s (first c) = first c := by
    apply (proj_bij S).1
    have e := proj_labels S s 0
    have hi : idx c 0 = first c := by simpa [first] using idx_fin (first c)
    rw [hi,day,mul_zero,add_zero,h0] at e
    exact e
  have step (j : I c) : (labels S s (cyc j)).val ≤ (labels S s j).val + 1 := by
    obtain ⟨_,_,_,ha,_⟩ := adjacent S hs j.val
    rw [idx_fin,Nat.cast_add,Nat.cast_one,idx_step] at ha
    exact ha
  have e := timer_cyclic_order_forced (mp c) (labels S s) (labels S s).bijective step i
  change (labels S s i).val = ((labels S s (first c)).val + i.val) % c.M at e
  rw [h] at e
  exact Fin.ext (by simpa [first,Nat.mod_eq_of_lt i.isLt] using e)

lemma timer_job (t : ℕ) : move S s t none = tick c (idx c t) := by
  induction t with
  | zero =>
    obtain ⟨a,ha,_,_,hj⟩ := adjacent S hs 0
    rw [labels_id S hs h0,labels_id S hs h0,idx_nat,idx_nat] at hj
    have hm := c.hM_ge3
    have hh := hj (by simp [Nat.mod_eq_of_lt (by omega : 1 < c.M)])
    rw [hh, labels_id S hs h0] at ha; exact ha
  | succ t ih =>
    obtain ⟨a,ha,hb',_⟩ := adjacent S hs t
    rw [labels_id S hs h0] at ha hb'
    rw [move_inj S hs t (ha.trans ih.symm)] at hb'
    exact hb'

lemma real_row (t : ℕ) (j : Fin c.rowSize) :
    loc c (move S s t (some j)) ∈ c.rows (idx c t) := by
  obtain ⟨b,hb'⟩ := move_row S hs t (some j)
  rw [labels_id S hs h0] at hb'
  cases b with
  | none =>
    have := move_inj S hs t (hb'.trans (timer_job S hs h0 t).symm)
    cases this
  | some k =>
    rw [hb']
    exact (number c _ k).2

omit hs h0 in
lemma epoch : ∃ s, par s ≠ test S ∧ idx c s = project S (first c) := by
  let p := S.phase (app (.inl none))
  let r := project S (first c)
  obtain ⟨s,h,g⟩ := crt_two_int (by decide) (mp c) (mc c) p r.val
  exact ⟨s,fun e => compute_phase S none ((par_eq.mpr h).symm.trans e),
    (idx_eq.mpr g).trans (idx_fin _)⟩

omit hs h0 in
lemma first_repeat {α : Type} [Finite α] (f : ℕ → α) :
    ∃ i p : ℕ, 1 ≤ p ∧ f (i+p) = f i := by
  obtain ⟨x,y,h,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨x,y-x,by omega,by rw [Nat.add_sub_of_le h.le,e]⟩
  · exact ⟨y,x-y,by omega,by rw [Nat.add_sub_of_le h.le,e]⟩

omit hs h0 in
include S in
theorem recover : ∃ P, 1 ≤ P ∧ Nonempty (PeriodicCalendarSchedule c P) := by
  obtain ⟨s,hs,h0⟩ := epoch S
  obtain ⟨i,P,hp,e⟩ := first_repeat (fun i => move S s (i*c.M))
  change move S s ((i+P)*c.M) = move S s (i*c.M) at e
  rw [Nat.add_mul] at e
  have plen := Nat.mul_pos hp (mp c)
  refine ⟨P,hp,⟨⟨hp,fun j t => loc c (move S s (i*c.M+t.val) (some j)),?_,?_,?_⟩⟩⟩
  · intro j t
    have hh := real_row S hs h0 (i*c.M+t.val) j
    rw [show idx c ↑(i*c.M+t.val) = idx c t.val by rw [idx_nat,idx_nat]; exact Fin.ext (by simp only; rw [Nat.mul_comm, Nat.mul_add_mod]),idx_nat] at hh
    exact hh
  · intro t j k he
    have hl : Function.Injective (loc c) := fun _ _ h => (loc_bij c).1 (Fin.ext h)
    exact Option.some.inj (move_inj S hs _ (hl he))
  · intro j t
    have hr : move S s (i*c.M + (t.val+1) % (P*c.M)) =
        move S s (i*c.M+t.val+1) := by
      by_cases h : t.val+1 = P*c.M
      · rw [h,Nat.mod_self,add_zero,add_assoc,h,e]
      · rw [Nat.mod_eq_of_lt (by have := t.isLt; omega),add_assoc]
    simp only [hr]
    exact (move_bound S hs (i*c.M+t.val) (some j)).trans
      (Nat.add_le_add_left (min_le_right _ _) _)
end PolyBridge.Cal
#print axioms PolyBridge.Cal.recover
