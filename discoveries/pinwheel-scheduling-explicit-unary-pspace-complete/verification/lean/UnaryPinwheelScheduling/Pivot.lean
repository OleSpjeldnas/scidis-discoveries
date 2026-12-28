import UnaryPinwheelScheduling.Model
open Stack
namespace Machine
variable {n : ℕ}
def val (x : Fin n → Bool) := rank (List.ofFn x)
def Pivot (x y : Fin n → Bool) (i : Fin n) :=
  x i = false ∧ y i = true ∧ ∀ j, i < j → x j = y j
lemma val_lt (x : Fin n → Bool) : val x < 2^n := by
  simpa [val] using rank_lt (List.ofFn x)
lemma val_inj {x y : Fin n → Bool} (e : val x = val y) : x = y :=
  List.ofFn_injective (rank_inj _ _ (by simp) e)

lemma val_surj (i : Fin (2^n)) : ∃ x : Fin n → Bool, val x = i.val := by
  let f := fun x : Fin n → Bool => (⟨val x,val_lt x⟩ : Fin (2^n))
  have h := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => val_inj (congrArg Fin.val h),by simp⟩
  obtain ⟨x,hx⟩ := h.2 i
  exact ⟨x,congrArg Fin.val hx⟩
noncomputable def bits (i : Fin (2^n)) : Fin n → Bool := (val_surj i).choose
lemma val_bits (i : Fin (2^n)) : val (bits i) = i.val := (val_surj i).choose_spec
lemma zero_val : val (fun _ : Fin n => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold val at *;rw [List.ofFn_succ,rank,ih];rfl

lemma pivot_iff (x y : Fin n → Bool) :
    val x < val y ↔ ∃ i, Pivot x y i := by
  induction n with
  | zero =>
    have e : x = y := by funext i;exact Fin.elim0 i
    subst y;simp
  | succ n ih =>
    let a := fun i : Fin n => x i.succ
    let b := fun i : Fin n => y i.succ
    have x' : val x = (x 0).toNat + 2 * val a := by unfold val;rw [List.ofFn_succ,rank]
    have y' : val y = (y 0).toNat + 2 * val b := by unfold val;rw [List.ofFn_succ,rank]
    rw [x',y']
    constructor
    · intro h
      by_cases ht : val a < val b
      · obtain ⟨i,hi,gi,g⟩ := (ih a b).mp ht
        refine ⟨i.succ,hi,gi,?_⟩
        intro j
        induction j using Fin.cases with
        | zero => exact fun e => (Fin.not_lt_zero _ e).elim
        | succ j => exact fun e => g j (Fin.succ_lt_succ_iff.mp e)
      · have e : val a = val b ∧ x 0 = false ∧ y 0 = true := by
          cases hx : x 0 <;> cases hy : y 0 <;> simp [hx,hy] at h ⊢ <;> omega
        refine ⟨0,e.2.1,e.2.2,?_⟩
        intro j
        induction j using Fin.cases with
        | zero => exact fun h => (lt_irrefl _ h).elim
        | succ j => exact fun _ => congrFun (val_inj e.1) j
    · rintro ⟨i,hx,hy,h⟩
      induction i using Fin.cases with
      | zero =>
        have he : a = b := funext fun j => h j.succ (Fin.succ_pos j)
        rw [he,hx,hy];simp
      | succ i =>
        have e := (ih a b).mpr ⟨i,hx,hy,fun j g => h j.succ (Fin.succ_lt_succ_iff.mpr g)⟩
        cases x 0 <;> cases y 0 <;> simp <;> omega
end Machine
#print axioms Machine.pivot_iff
