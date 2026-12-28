import UnaryPinwheelScheduling.Cycles
open UnaryPinwheel Guard
noncomputable section
namespace Machine
set_option linter.unusedSectionVars false
open scoped Classical
variable {Q A G : Type} [Fintype Q] [Fintype A] [Fintype G] {p : ℕ}
  [DecidableEq Q] [DecidableEq A] [DecidableEq G] [Canon.Indexer Q] [Canon.Indexer A] [Canon.Indexer G]
variable (M : Program Q A G) (v : Word) (hp : 0 < p)

omit [Fintype Q] [Fintype A] [Fintype G] in
lemma orbit_shift {i j : ℕ} (h : orbit M v i = orbit M v j) (k : ℕ) :
    orbit M v (i+k) = orbit M v (j+k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← add_assoc,← add_assoc,orbit,orbit,ih]

omit [Fintype Q] [Fintype A] [Fintype G] in
lemma first_accept (halt : Halts M v p true) :
    ∃ H, M.out (orbit M v H).pc = some true ∧
      (∀ i < H, M.out (orbit M v i).pc = none) ∧ ∀ i ≤ H, used (orbit M v i) ≤ p := by
  obtain ⟨t,ht,hu⟩ := halt
  have he : ∃ i, M.out (orbit M v i).pc = some true := ⟨t,ht⟩
  refine ⟨Nat.find he,Nat.find_spec he,?_,fun i hi => hu i (hi.trans (Nat.find_min' he ht))⟩
  intro i hi
  cases e : M.out (orbit M v i).pc with
  | none => rfl
  | some b =>
    rw [steady M v i e t (hi.le.trans (Nat.find_min' he ht))] at ht
    exact False.elim (Nat.find_min he hi ht)

lemma time_le {H : ℕ} (ht : M.out (orbit M v H).pc = some true)
    (hn : ∀ i < H, M.out (orbit M v i).pc = none)
    (hu : ∀ i ≤ H, used (orbit M v i) ≤ p) : H+1 ≤ 2^ticks p Q A G := by
  have sep (i j : Fin (H+1)) (h : i.val < j.val) (e : orbit M v i.val = orbit M v j.val) :
      False := by
    have a := orbit_shift M v e (H-j.val)
    rw [Nat.add_sub_of_le (show j.val ≤ H by omega)] at a
    have z := hn (i.val+(H-j.val)) (by omega)
    rw [a,ht] at z
    contradiction
  have inj : Function.Injective (fun i : Fin (H+1) => repr p (orbit M v i.val)) := by
    intro i j e
    have eq := repr_inj (hu i.val (by omega)) (hu j.val (by omega)) e
    rcases lt_trichotomy i.val j.val with lt|eq'|gt
    · exact False.elim (sep i j lt eq)
    · exact Fin.ext eq'
    · exact False.elim (sep j i gt eq.symm)
  have h := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

lemma yes_cycle (halt : Halts M v p true) : Cyclic M v hp := by
  obtain ⟨H,ht,hn,hu⟩ := first_accept M v halt
  have h := time_le M v ht hn hu
  let xs : Fin (H+1) → Bits p Q A G := fun i =>
    Sum.elim (repr p (orbit M v i.val)) (bits ⟨i.val,i.isLt.trans_le h⟩)
  have dat (i) : data (xs i) = repr p (orbit M v i.val) := rfl
  have t (i) : val (clock (xs i)) = i.val := val_bits ⟨i.val,i.isLt.trans_le h⟩
  have hP : 1 ≤ H+1 := Nat.succ_pos _
  refine ⟨H+1,hP,xs,fun i => ?_⟩
  rw [edge_repr M v hp _ _ _ (dat i) (hu i.val (by omega))]
  rcases (show i.val ≤ H by omega).eq_or_lt with he|hl
  · have a : (nxt hP i).val = 0 := by simp [nxt,he]
    rw [he,ht]
    change xs (nxt hP i) = _
    funext j
    cases j with
    | inl j =>
      have g := dat (nxt hP i)
      rw [a] at g
      exact congrFun g j
    | inr j =>
      have g : clock (xs (nxt hP i)) = fun _ => false := val_inj (by rw [t,a,zero_val])
      exact congrFun g j
  · have a : (nxt hP i).val = i.val+1 := Nat.mod_eq_of_lt (by omega)
    rw [hn _ hl]
    exact ⟨by rw [dat,a,orbit],by rw [t,t,a];omega⟩

theorem machine_cycle [Nonempty Q] {b : Bool} (h : Halts M v p b) :
    HasBoolCycle (compile (rules M v hp)) ↔ b = true := by
  rw [cyc_iff]
  cases b with
  | false => exact ⟨fun e => False.elim (no_reject M v hp h e), by simp⟩
  | true => exact iff_of_true (yes_cycle M v hp h) rfl
end Machine
#print axioms Machine.machine_cycle
