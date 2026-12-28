import UnaryPinwheelScheduling.UOrdinal
open UnaryPinwheel PolyBridge Canon Canon.Indexer
noncomputable section
namespace Loop.U
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
variable {Γ Δ Θ : Ctx}

abbrev Sheet := List (Finset ℕ)
def occ (s : Sheet) (i j : ℕ) : Prop := j ∈ (s[i]?).getD ∅
lemma occ_good {s : Sheet} {i : ℕ} (hi : i < s.length) (j : ℕ) :
    occ s i j ↔ j ∈ s[i] := by simp [occ,hi]
lemma occ_bad {s : Sheet} {i : ℕ} (hi : s.length ≤ i) (j : ℕ) :
    ¬occ s i j := by simp [occ,hi]
lemma occ_append (s t : Sheet) (i j : ℕ) :
    occ (s ++ t) i j ↔ occ s i j ∨ (¬ i < s.length ∧ occ t (i-s.length) j) := by
  by_cases h : i < s.length
  · simp only [occ,List.getElem?_append_left h,h,not_true_eq_false,false_and,or_false]
  · have he := occ_bad (not_lt.mp h) j
    simp only [he,false_or,h,not_false_eq_true,true_and]
    unfold occ
    rw [List.getElem?_append_right (not_lt.mp h)]
structure Rows (Γ : Ctx) (s : Γ.X → Sheet) : Prop where
  len : R Γ (fun x => (s x).length)
  read : ∀ {Δ} (m : Map Δ Γ) {i j : Δ.X → ℕ}, R Δ i → R Δ j →
    Tst Δ (fun x => occ (s (m x)) (i x) (j x))
lemma Tst.split {P Q : Γ.X → Prop} (p : Tst Γ P)
    (a : ∀ {Δ} (m : Map Δ Γ), (∀ x, P (m x)) → Tst Δ (fun x => Q (m x)))
    (b : ∀ {Δ} (m : Map Δ Γ), (∀ x, ¬ P (m x)) → Tst Δ (fun x => Q (m x))) :
    Tst Γ Q := by
  have t : R Γ (fun x => if Q x then 1 else 0) := by
    apply R.split p
    · intro Δ m h; exact (a m h).ite (k 1) (k 0)
    · intro Δ m h; exact (b m h).ite (k 1) (k 0)
  exact t.nz.congr fun x => by simp
lemma yes (Γ : Ctx) : Tst Γ (fun _ => True) := (k 1).nz.congr (by simp)
lemma no (Γ : Ctx) : Tst Γ (fun _ => False) := (k 0).nz.congr (by simp)
namespace Rows
variable {s t : Γ.X → Sheet}
lemma up (h : Rows Γ s) (m : Map Δ Γ) : Rows Δ (fun x => s (m x)) :=
  ⟨h.len.up m,fun u => h.read (m.comp u)⟩
lemma congr (h : Rows Γ s) (e : ∀ x, s x = t x) : Rows Γ t := funext e ▸ h
lemma split {P : Γ.X → Prop} (p : Tst Γ P)
    (a : ∀ {Δ} (m : Map Δ Γ), (∀ x, P (m x)) → Rows Δ (fun x => s (m x)))
    (b : ∀ {Δ} (m : Map Δ Γ), (∀ x, ¬ P (m x)) → Rows Δ (fun x => s (m x))) :
    Rows Γ s := by
  refine ⟨R.split p (fun m e => (a m e).len) (fun m e => (b m e).len),?_⟩
  intro Δ m i j hi hj
  apply Tst.split (p.up m)
  · intro Θ u e; exact (a (m.comp u) e).read (.refl _) (hi.up u) (hj.up u)
  · intro Θ u e; exact (b (m.comp u) e).read (.refl _) (hi.up u) (hj.up u)
lemma ofValid (hn : R Γ (fun x => (s x).length))
    (p : ∀ {Δ} (m : Map Δ Γ) {i j : Δ.X → ℕ}, R Δ i → R Δ j →
      (b : ∀ x, i x < (s (m x)).length) → Tst Δ (fun x => j x ∈ (s (m x))[i x]'(b x))) :
    Rows Γ s := by
  refine ⟨hn,?_⟩
  intro Δ m i j hi hj
  apply Tst.split (hi.lt (hn.up m))
  · intro Θ u e
    exact (p (m.comp u) (hi.up u) (hj.up u) e).congr (fun x => (occ_good (e x) _).symm)
  · intro Θ u e
    exact (no _).congr fun x => (iff_false_intro (occ_bad (not_lt.mp (e x)) _)).symm
lemma append (a : Rows Γ s) (b : Rows Γ t) : Rows Γ (fun x => s x ++ t x) := by
  refine ⟨(a.len.add b.len).congr (fun _ => List.length_append.symm),?_⟩
  intro Δ m i j hi hj
  exact ((a.read m hi hj).or ((hi.lt (a.len.up m)).not.and
    (b.read m (hi.sub (a.len.up m)) hj))).congr fun _ => (occ_append ..).symm
lemma nil (Γ : Ctx) : Rows Γ (fun _ => []) :=
  ⟨k 0,by intro Δ m i j hi hj; exact (no _).congr (by simp [occ])⟩
end Rows
end Loop.U
